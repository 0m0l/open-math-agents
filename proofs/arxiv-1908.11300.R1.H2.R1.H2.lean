import OMAReductions.R_arxiv_1908_11300_R1_H2_R1
import Mathlib
namespace HertzPicouleau
open Classical
open OMA.S_arxiv_1908_11300
abbrev PL:=PLift
abbrev BA:=Bool.and_eq_true
abbrev BO:=Bool.or_eq_true
abbrev BF:=Bool.false_eq_true
abbrev DT {p:Prop} [Decidable p]:=@decide_eq_true_eq p _
abbrev LA {α} {l:List α} {p:α->Bool}:=@List.all_eq_true α p l
abbrev LL {α} {as bs:List α}:=@List.length_append α as bs
lemma card_vert_eq_sum (ks:List ℕ) :
    Fintype.card (Vert ks)=ks.sum:=by
  simp[Vert,Fintype.card_sigma,Fin.sum_univ_def]
def zd (ks:List ℕ):Prop:=
  ∃ f:Vert ks ≃ Fin ks.sum,
    Function.Injective fun v=>((f (next v) : ℕ) : ℤ) - (f v : ℕ)
lemma hasCycleGDL_iff_hasGDL (ks:List ℕ):zd ks ↔ HasGDL ks:=by
  have hc:Fintype.card (Vert ks)=ks.sum:=card_vert_eq_sum ks
  constructor
  . rintro ⟨f,hf⟩
    refine ⟨f.trans (finCongr hc.symm),?_⟩
    intro v₁ v₂ h
    apply hf
    simpa[finCongr] using h
  . rintro ⟨f,hf⟩
    refine ⟨f.trans (finCongr hc),?_⟩
    intro v₁ v₂ h
    apply hf
    simpa[finCongr] using h
lemma za0 {ks₁ ks₂ : List ℕ} (hp:ks₁.Perm ks₂) :
    ∃ e:Vert ks₁ ≃ Vert ks₂,∀ v,e (next v)=next (e v):=by
  induction hp with
  | nil=>exact ⟨Equiv.refl _,fun _=>rfl⟩
  | @cons x l₁ l₂ _ ih=>
    rcases ih with ⟨e,he⟩
    let toF:Vert (x :: l₁)->Vert (x :: l₂):=fun ⟨i,j⟩=>
      Fin.cases (motive:=fun i=>Fin (x :: l₁)[i]->Vert (x :: l₂))
        (fun j=>⟨⟨0,by simp⟩,j⟩)
        (fun i' j=>let p:=e ⟨i',j⟩;⟨p.1.succ,p.2⟩) i j
    let invF:Vert (x :: l₂)->Vert (x :: l₁):=fun ⟨i,j⟩=>
      Fin.cases (motive:=fun i=>Fin (x :: l₂)[i]->Vert (x :: l₁))
        (fun j=>⟨⟨0,by simp⟩,j⟩)
        (fun i' j=>let p:=e.symm ⟨i',j⟩;⟨p.1.succ,p.2⟩) i j
    refine ⟨{
      toFun:=toF
      invFun:=invF
      left_inv:=by
        rintro ⟨i,j⟩
        refine Fin.cases (motive:=fun i=>∀ j,invF (toF ⟨i,j⟩)=⟨i,j⟩) ?_ ?_ i j
        . intro j;rfl
        . intro i' j
          simp only[toF,invF,Fin.cases_succ]
          have h1:(⟨(e ⟨i',j⟩).1,(e ⟨i',j⟩).2⟩:Vert l₂)=e ⟨i',j⟩:=rfl
          rw[h1,Equiv.symm_apply_apply]
      right_inv:=by
        rintro ⟨i,j⟩
        refine Fin.cases (motive:=fun i=>∀ j,toF (invF ⟨i,j⟩)=⟨i,j⟩) ?_ ?_ i j
        . intro j;rfl
        . intro i' j
          simp only[toF,invF,Fin.cases_succ]
          have h1:(⟨(e.symm ⟨i',j⟩).1,(e.symm ⟨i',j⟩).2⟩:Vert l₁)=e.symm ⟨i',j⟩:=rfl
          rw[h1,Equiv.apply_symm_apply]
    },?_⟩
    rintro ⟨i,j⟩
    refine Fin.cases (motive:=fun i=>∀ j,toF (next ⟨i,j⟩)=next (toF ⟨i,j⟩)) ?_ ?_ i j
    . intro j;rfl
    . intro i' j
      have h1:=he ⟨i',j⟩
      simp only[toF,next,Fin.cases_succ] at h1 ⊢
      exact congrArg (fun p:Vert l₂=>(⟨p.1.succ,p.2⟩:Vert (x :: l₂))) h1
  | @swap x y l=>
    let toF:Vert (y :: x :: l)->Vert (x :: y :: l):=fun ⟨i,j⟩=>
      Fin.cases (motive:=fun i=>Fin (y :: x :: l)[i]->Vert (x :: y :: l))
        (fun j=>⟨⟨1,by simp⟩,j⟩)
        (fun i₁=>Fin.cases (motive:=fun i₁=>Fin (y :: x :: l)[i₁.succ]->Vert (x :: y :: l))
          (fun j=>⟨⟨0,by simp⟩,j⟩)
          (fun i₂ j=>⟨i₂.succ.succ,j⟩) i₁) i j
    let invF:Vert (x :: y :: l)->Vert (y :: x :: l):=fun ⟨i,j⟩=>
      Fin.cases (motive:=fun i=>Fin (x :: y :: l)[i]->Vert (y :: x :: l))
        (fun j=>⟨⟨1,by simp⟩,j⟩)
        (fun i₁=>Fin.cases (motive:=fun i₁=>Fin (x :: y :: l)[i₁.succ]->Vert (y :: x :: l))
          (fun j=>⟨⟨0,by simp⟩,j⟩)
          (fun i₂ j=>⟨i₂.succ.succ,j⟩) i₁) i j
    refine ⟨{
      toFun:=toF
      invFun:=invF
      left_inv:=by
        rintro ⟨i,j⟩
        refine Fin.cases (motive:=fun i=>∀ j,invF (toF ⟨i,j⟩)=⟨i,j⟩)
          (fun _=>rfl)
          (fun i₁=>Fin.cases (motive:=fun i₁=>∀ j,invF (toF ⟨i₁.succ,j⟩)=⟨i₁.succ,j⟩)
            (fun _=>rfl) (fun _ _=>rfl) i₁) i j
      right_inv:=by
        rintro ⟨i,j⟩
        refine Fin.cases (motive:=fun i=>∀ j,toF (invF ⟨i,j⟩)=⟨i,j⟩)
          (fun _=>rfl)
          (fun i₁=>Fin.cases (motive:=fun i₁=>∀ j,toF (invF ⟨i₁.succ,j⟩)=⟨i₁.succ,j⟩)
            (fun _=>rfl) (fun _ _=>rfl) i₁) i j
    },?_⟩
    rintro ⟨i,j⟩
    refine Fin.cases (motive:=fun i=>∀ j,toF (next ⟨i,j⟩)=next (toF ⟨i,j⟩))
      (fun _=>rfl)
      (fun i₁=>Fin.cases (motive:=fun i₁=>∀ j,toF (next ⟨i₁.succ,j⟩)=next (toF ⟨i₁.succ,j⟩))
        (fun _=>rfl) (fun _ _=>rfl) i₁) i j
  | trans _ _ ih₁ ih₂=>
    rcases ih₁ with ⟨e₁,he₁⟩
    rcases ih₂ with ⟨e₂,he₂⟩
    exact ⟨e₁.trans e₂,fun v=>by simp[he₁,he₂]⟩
lemma hasCycleGDL_of_perm {ks₁ ks₂ : List ℕ} (hp:ks₁.Perm ks₂) :
    zd ks₁->zd ks₂:=by
  rintro ⟨f,hf⟩
  rcases za0 hp with ⟨e,he⟩
  have hs:ks₁.sum=ks₂.sum:=hp.sum_eq
  refine ⟨e.symm.trans (f.trans (finCongr hs)),?_⟩
  intro v₁ v₂ h
  have h1:∀ v,e.symm (next v)=next (e.symm v):=by
    intro v;apply e.injective;simp[he]
  have hf_eq:((f (next (e.symm v₁)) : ℕ) : ℤ) - (f (e.symm v₁) : ℕ)=
               ((f (next (e.symm v₂)) : ℕ) : ℤ) - (f (e.symm v₂) : ℕ):=by
    simpa[h1,finCongr] using h
  exact e.symm.injective (hf hf_eq)
def zt (ks_free ks_act:List ℕ):Prop:=
  ∃ (h2:∀ i:Fin ks_act.length,2<=ks_act[i])
    (f:Vert (ks_free++ks_act) ≃ Fin (ks_free++ks_act).sum),
    Function.Injective (fun v=>((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
    ∀ i:Fin ks_act.length,
      let idx:Fin (ks_free++ks_act).length:=⟨ks_free.length+i.1,by simp⟩
      have hgt:2<=(ks_free++ks_act)[idx]:=by
        simpa[idx,List.getElem_append_right] using h2 i
      (f ⟨idx,⟨0,by omega⟩⟩: ℕ)=i.1 ∧
      (f ⟨idx,⟨1,by omega⟩⟩: ℕ)=(ks_free++ks_act).sum - 2 - i.1
lemma finRotate_val_eq (n : ℕ) (x:Fin n) :
    (finRotate n x : ℕ)=if x.1+1 < n then x.1+1 else 0:=by
  rcases n with _ | m
  . exact Fin.elim0 x
  . by_cases h:x.1+1 < m+1
    . rw[if_pos h]
      simp only[finRotate_apply,Fin.val_add,Fin.val_one']
      rcases m with _ | m'
      . omega
      . rw[Nat.mod_eq_of_lt (by omega:1 < m'+2),Nat.mod_eq_of_lt h]
    . rw[if_neg h]
      have heq:x=Fin.last m:=by ext;simp[Fin.last];omega
      subst heq
      simp[finRotate_apply]
def zP (M first cur : ℕ) (rest:List ℕ) (vm dm : ℕ):Option (ℕ × ℕ):=
  if cur>=M||vm.testBit cur then none
  else
    let vm':=vm||| (1 <<< cur)
    match rest with
    | []=>
      let di:=first+M - cur
      if dm.testBit di then none else some (vm',dm||| (1 <<< di))
    | nxt :: tl=>
      let di:=nxt+M - cur
      if dm.testBit di then none
      else zP M first nxt tl vm' (dm||| (1 <<< di))
def Zc (M : ℕ) (cs:List (List ℕ)) (vm dm : ℕ):Bool:=
  match cs with
  | []=>true
  | [] :: _=>false
  | (h :: t) :: rest=>
    match zP M h h t vm dm with
    | none=>false
    | some (vm',dm')=>Zc M rest vm' dm'
def verifyTableBool (M : ℕ) (cs:List (List ℕ)):Bool:=
  (cs.map List.length).sum==M&&Zc M cs 0 0
def Z6 (M k : ℕ) (cs:List (List ℕ)):Bool:=
  let act:=cs.drop (cs.length - k)
  k<=cs.length&&
  (List.range k).all fun i=>
    match act[i]? with
    | some (a :: b :: _)=>a==i&&b==M - 2 - i
    | _=>false
def ZF (M k : ℕ) (cs:List (List ℕ)):Bool:=
  verifyTableBool M cs&&Z6 M k cs
lemma zj (m a b : ℕ) :
    (m||| (1 <<< a)).testBit b=(m.testBit b||decide (a=b)):=by
  rw[Nat.testBit_lor,Nat.testBit_shiftLeft]
  by_cases h:a=b
  . subst h;simp
  . by_cases hlt:a<=b
    . have hne:b - a ≠ 0:=by omega
      have htb:Nat.testBit 1 (b - a)=false:=by
        cases h1:Nat.testBit 1 (b - a)
        . rfl
        . exfalso;exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1)
      simp[h,hlt,htb]
    . simp[h,hlt]
def zf:List ℕ->List (ℕ × ℕ)
  | []=>[]
  | h :: t=>go h h t
where
  go (first cur : ℕ):List ℕ->List (ℕ × ℕ)
    | []=>[(cur,first)]
    | nxt :: tl=>(cur,nxt) :: go first nxt tl
lemma kj (M first cur : ℕ) (rest:List ℕ) (vm dm vm' dm' : ℕ)
    (hok:zP M first cur rest vm dm=some (vm',dm')) :
    (∀ b,vm.testBit b=true->vm'.testBit b=true) ∧
    (∀ b,dm.testBit b=true->dm'.testBit b=true) ∧
    (∀ p ∈ zf.go first cur rest,
      p.1 < M ∧ vm.testBit p.1=false ∧ vm'.testBit p.1=true ∧
      dm.testBit (p.2+M - p.1)=false ∧ dm'.testBit (p.2+M - p.1)=true) ∧
    ((zf.go first cur rest).map Prod.fst).Nodup ∧
    ((zf.go first cur rest).map (fun p=>p.2+M - p.1)).Nodup:=by
  induction rest generalizing cur vm dm with
  | nil=>
    unfold zP at hok
    simp only[BO,DT] at hok
    split_ifs at hok with h1 h2
    simp only[Option.some.injEq,Prod.mk.injEq] at hok
    rcases hok with ⟨rfl,rfl⟩
    push Not at h1
    have hlt:cur < M:=by omega
    have hvm:vm.testBit cur=false:=by cases h:vm.testBit cur <;> simp_all
    have hdm:dm.testBit (first+M - cur)=false:=by
      cases h:dm.testBit (first+M - cur) <;> simp_all
    refine ⟨?_,?_,?_,?_,?_⟩
    . intro b hb;rw[zj,hb];rfl
    . intro b hb;rw[zj,hb];rfl
    . intro p hp
      simp only[zf.go,List.mem_singleton] at hp
      subst hp
      refine ⟨hlt,hvm,?_,hdm,?_⟩
      . rw[zj];simp
      . rw[zj];simp
    . simp[zf.go]
    . simp[zf.go]
  | cons nxt tl ih=>
    unfold zP at hok
    simp only[BO,DT] at hok
    split_ifs at hok with h1 h2
    push Not at h1
    have hlt:cur < M:=by omega
    have hvm:vm.testBit cur=false:=by cases h:vm.testBit cur <;> simp_all
    have hdm:dm.testBit (nxt+M - cur)=false:=by
      cases h:dm.testBit (nxt+M - cur) <;> simp_all
    rcases ih nxt (vm||| (1 <<< cur)) (dm||| (1 <<< (nxt+M - cur))) hok with
      ⟨hvm_mono,hdm_mono,hmem,hnd_v,hnd_d⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    . intro b hb;apply hvm_mono;rw[zj,hb];rfl
    . intro b hb;apply hdm_mono;rw[zj,hb];rfl
    . intro p hp
      simp only[zf.go,List.mem_cons] at hp
      rcases hp with rfl | hp
      . refine ⟨hlt,hvm,hvm_mono _ (by rw[zj];simp),
                hdm,hdm_mono _ (by rw[zj];simp)⟩
      . rcases hmem p hp with ⟨hp1,hpv0,hpv1,hpd0,hpd1⟩
        refine ⟨hp1,?_,hpv1,?_,hpd1⟩
        . rw[zj] at hpv0;simpa using (Bool.or_eq_false_iff.mp hpv0).1
        . rw[zj] at hpd0;simpa using (Bool.or_eq_false_iff.mp hpd0).1
    . simp only[zf.go,List.map_cons,List.nodup_cons]
      refine ⟨?_,hnd_v⟩
      intro hmem_cur
      rw[List.mem_map] at hmem_cur
      rcases hmem_cur with ⟨p,hp,rfl⟩
      have:=(hmem p hp).2.1
      rw[zj] at this
      simp at this
    . simp only[zf.go,List.map_cons,List.nodup_cons]
      refine ⟨?_,hnd_d⟩
      intro hmem_d
      rw[List.mem_map] at hmem_d
      rcases hmem_d with ⟨p,hp,hpeq⟩
      have:=(hmem p hp).2.2.2.1
      rw[hpeq,zj] at this
      simp at this
lemma checkAllCycles_sound (M : ℕ) (cs:List (List ℕ)) (vm dm : ℕ)
    (hok:Zc M cs vm dm=true) :
    (∀ c ∈ cs,c ≠ []) ∧
    (∀ p ∈ cs.flatMap zf,p.1 < M ∧ vm.testBit p.1=false ∧ dm.testBit (p.2+M - p.1)=false) ∧
    ((cs.flatMap zf).map Prod.fst).Nodup ∧
    ((cs.flatMap zf).map (fun p=>p.2+M - p.1)).Nodup:=by
  induction cs generalizing vm dm with
  | nil=>simp
  | cons c rest ih=>
    cases c with
    | nil=>simp[Zc] at hok
    | cons h t=>
      simp only[Zc] at hok
      cases hca:zP M h h t vm dm with
      | none=>simp[hca] at hok
      | some vd=>
        rcases vd with ⟨vm',dm'⟩
        simp only[hca] at hok
        rcases kj M h h t vm dm vm' dm' hca with
          ⟨hvm_m,hdm_m,hmem1,hndv1,hndd1⟩
        rcases ih vm' dm' hok with ⟨hne2,hmem2,hndv2,hndd2⟩
        refine ⟨?_,?_,?_,?_⟩
        . intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          . exact List.cons_ne_nil _ _
          . exact hne2 x hx
        . intro p hp
          simp only[List.flatMap_cons,List.mem_append,zf] at hp
          rcases hp with hp | hp
          . rcases hmem1 p hp with ⟨h1,h2,_,h4,_⟩
            exact ⟨h1,h2,h4⟩
          . rcases hmem2 p hp with ⟨h1,h2,h3⟩
            refine ⟨h1,?_,?_⟩
            . cases hv:vm.testBit p.1
              . rfl
              . exact absurd (hvm_m _ hv) (by simp[h2])
            . cases hd:dm.testBit (p.2+M - p.1)
              . rfl
              . exact absurd (hdm_m _ hd) (by simp[h3])
        . simp only[List.flatMap_cons,List.map_append,List.nodup_append,zf]
          refine ⟨hndv1,hndv2,?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          rw[List.mem_map] at hx1 hy2
          rcases hx1 with ⟨p1,hp1,rfl⟩
          rcases hy2 with ⟨p2,hp2,hp12⟩
          have h1:=(hmem1 p1 hp1).2.2.1
          have h2:=(hmem2 p2 hp2).2.1
          rw[hp12] at h2
          simp[h1] at h2
        . simp only[List.flatMap_cons,List.map_append,List.nodup_append,zf]
          refine ⟨hndd1,hndd2,?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          rw[List.mem_map] at hx1 hy2
          rcases hx1 with ⟨p1,hp1,rfl⟩
          rcases hy2 with ⟨p2,hp2,hp12⟩
          have h1:=(hmem1 p1 hp1).2.2.2.2
          have h2:=(hmem2 p2 hp2).2.2
          rw[hp12] at h2
          simp[h1] at h2
lemma Zj (first cur : ℕ) (rest:List ℕ) :
    (zf.go first cur rest).length=rest.length+1:=by
  induction rest generalizing cur with
  | nil=>rfl
  | cons nxt tl ih=>simp[zf.go,ih]
lemma zB (c:List ℕ) :
    (zf c).length=c.length:=by
  cases c with
  | nil=>rfl
  | cons h t=>simp[zf,Zj]
lemma ZV (first cur : ℕ) (rest:List ℕ) (j : ℕ) (hj:j < rest.length+1) :
    (zf.go first cur rest)[j]'(by rw[Zj];exact hj)=
    ((cur :: rest)[j]'(by simpa using hj),
     if hlt:j+1 < rest.length+1 then (cur :: rest)[j+1]'(by simpa using hlt) else first):=by
  induction rest generalizing cur j with
  | nil=>
    have hj0:j=0:=by simp at hj;omega
    subst hj0;simp[zf.go]
  | cons nxt tl ih=>
    cases j with
    | zero=>simp[zf.go]
    | succ j'=>
      have hj':j' < tl.length+1:=by simp at hj;omega
      simp only[zf.go,List.getElem_cons_succ]
      rw[ih nxt j' hj']
      by_cases hlt:j'+1 < tl.length+1
      . have hlt2:j'+1+1 < (nxt :: tl).length+1:=by simp;omega
        rw[dif_pos hlt,dif_pos hlt2]
        rfl
      . have hlt2:¬ (j'+1+1 < (nxt :: tl).length+1):=by simp;omega
        rw[dif_neg hlt,dif_neg hlt2]
lemma Z7 (cyc:List ℕ) (j : ℕ) (hj:j < cyc.length) :
    (zf cyc)[j]'(by rw[zB];exact hj)=
    (cyc[j],cyc[(j+1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))):=by
  cases cyc with
  | nil=>simp at hj
  | cons h t=>
    simp only[zf]
    rw[ZV h h t j (by simpa using hj)]
    congr 1
    by_cases hlt:j+1 < t.length+1
    . have hmod:(j+1) % (t.length+1)=j+1:=Nat.mod_eq_of_lt hlt
      simp[hlt,hmod]
    . have heq:j+1=t.length+1:=by simp at hj ⊢;omega
      have hmod:(j+1) % (t.length+1)=0:=by rw[heq,Nat.mod_self]
      simp[hlt,hmod]
lemma Zo (M : ℕ) (cs:List (List ℕ))
    (hok:verifyTableBool M cs=true) :
    ∃ (_hsum:(cs.map List.length).sum=M)
      (f:Vert (cs.map List.length) ≃ Fin (cs.map List.length).sum),
      Function.Injective (fun v=>((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
      ∀ v:Vert (cs.map List.length),
        (f v : ℕ)=(cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2):=by
  unfold verifyTableBool at hok
  rw[BA,beq_iff_eq] at hok
  rcases hok with ⟨hsum,hall⟩
  rcases checkAllCycles_sound M cs 0 0 hall with ⟨hne,hmem,hndv,hndd⟩
  let pairs:=cs.flatMap zf
  have hplen:pairs.length=(cs.map List.length).sum:=by
    simp[pairs,List.length_flatMap,zB]
  have hflat_get:∀ (i : ℕ) (hi:i < cs.length) (j : ℕ) (hj:j < cs[i].length),
      ∃ (pidx : ℕ) (hpidx:pidx < pairs.length),
        pidx=((cs.take i).map List.length).sum+j ∧
        pairs[pidx]'hpidx=(cs[i][j],cs[i][(j+1) % cs[i].length]'(Nat.mod_lt _ (by omega))):=by
    intro i hi j hj
    have hsplit:cs=cs.take i++cs[i] :: cs.drop (i+1):=by
      have h1:cs.drop i=cs[i] :: cs.drop (i+1):=List.drop_eq_getElem_cons hi
      rw[← h1,List.take_append_drop]
    have hlt_p:((cs.take i).map List.length).sum+j < pairs.length:=by
      rw[hplen]
      conv_rhs=>rw[hsplit]
      simp only[List.map_append,List.map_cons,List.sum_append,List.sum_cons]
      omega
    refine ⟨((cs.take i).map List.length).sum+j,hlt_p,rfl,?_⟩
    have htake_len:((cs.take i).flatMap zf).length=((cs.take i).map List.length).sum:=by
      simp[List.length_flatMap,zB]
    have hp_eq:pairs=(cs.take i).flatMap zf++
        (zf cs[i]++(cs.drop (i+1)).flatMap zf):=by
      dsimp[pairs]
      conv_lhs=>rw[hsplit]
      rw[List.flatMap_append,List.flatMap_cons]
    have hle_t:((cs.take i).flatMap zf).length<=((cs.take i).map List.length).sum+j:=by
      rw[htake_len];omega
    have hsub_t:((cs.take i).map List.length).sum+j - ((cs.take i).flatMap zf).length=j:=by
      rw[htake_len];omega
    have hget1:pairs[((cs.take i).map List.length).sum+j]'hlt_p=
        (zf cs[i]++(cs.drop (i+1)).flatMap zf)[j]'(by
          rw[LL,zB];omega):=by
      simp only[hp_eq]
      rw[List.getElem_append_right hle_t]
      simp only[hsub_t]
    rw[hget1,List.getElem_append_left (by rw[zB];exact hj)]
    exact Z7 cs[i] j hj
  have hpidx_inj:∀ v₁ v₂ : Vert (cs.map List.length),
      ((cs.take v₁.1.1).map List.length).sum+v₁.2.1=
      ((cs.take v₂.1.1).map List.length).sum+v₂.2.1->v₁=v₂:=by
    rintro ⟨⟨i₁,hi₁⟩,⟨j₁,hj₁⟩⟩ ⟨⟨i₂,hi₂⟩,⟨j₂,hj₂⟩⟩ heq
    dsimp only at heq
    have hi₁':i₁ < cs.length:=by simpa using hi₁
    have hi₂':i₂ < cs.length:=by simpa using hi₂
    have hj₁':j₁ < cs[i₁].length:=by simpa using hj₁
    have hj₂':j₂ < cs[i₂].length:=by simpa using hj₂
    have hmono:∀ (a b : ℕ) (hab:a < b) (hb:b < cs.length),
        ((cs.take a).map List.length).sum+(cs[a]'(by omega)).length<=((cs.take b).map List.length).sum:=by
      intro a b hab hb
      have ha:a < cs.length:=by omega
      have h1:(cs.take b)=cs.take a++cs[a]'ha :: (cs.drop (a+1)).take (b - a - 1):=by
        have htake_add:cs.take b=cs.take a++(cs.drop a).take (b - a):=by
          have hb_eq:b=a+(b - a):=by omega
          conv_lhs=>rw[hb_eq,List.take_add]
        rw[htake_add]
        congr 1
        have hdrop:cs.drop a=cs[a]'ha :: cs.drop (a+1):=List.drop_eq_getElem_cons ha
        rw[hdrop]
        cases hba:b - a with
        | zero=>omega
        | succ d=>rfl
      rw[h1];simp
    by_cases hlt:i₁ < i₂
    . have:=hmono i₁ i₂ hlt hi₂';omega
    . by_cases hgt:i₂ < i₁
      . have:=hmono i₂ i₁ hgt hi₁';omega
      . have hi:i₁=i₂:=by omega
        subst hi
        have hj:j₁=j₂:=by omega
        subst hj;rfl
  have hg_lt:∀ v:Vert (cs.map List.length),
      (cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2) < (cs.map List.length).sum:=by
    intro v
    rcases hflat_get v.1.1 (by simpa using v.1.2) v.2.1 (by simpa using v.2.2) with ⟨pidx,hpidx,_,hpeq⟩
    have hpm:pairs[pidx]'hpidx ∈ pairs:=List.getElem_mem hpidx
    have h1:=(hmem _ hpm).1
    rw[hpeq] at h1
    omega
  let g:Vert (cs.map List.length)->Fin (cs.map List.length).sum:=
    fun v=>⟨(cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2),hg_lt v⟩
  have hg_inj:Function.Injective g:=by
    intro v₁ v₂ hgv
    rcases hflat_get v₁.1.1 (by simpa using v₁.1.2) v₁.2.1 (by simpa using v₁.2.2) with ⟨p₁,hp₁,he₁,hpe₁⟩
    rcases hflat_get v₂.1.1 (by simpa using v₂.1.2) v₂.2.1 (by simpa using v₂.2.2) with ⟨p₂,hp₂,he₂,hpe₂⟩
    have hfst:(pairs.map Prod.fst)[p₁]'(by simpa using hp₁)=(pairs.map Prod.fst)[p₂]'(by simpa using hp₂):=by
      simp only[List.getElem_map,hpe₁,hpe₂]
      exact congrArg Fin.val hgv
    have hp12:p₁=p₂:=(List.Nodup.getElem_inj_iff hndv).mp hfst
    exact hpidx_inj v₁ v₂ (by omega)
  have hg_bij:Function.Bijective g:=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj,by rw[card_vert_eq_sum,Fintype.card_fin]⟩
  let f:Vert (cs.map List.length) ≃ Fin (cs.map List.length).sum:=Equiv.ofBijective g hg_bij
  refine ⟨hsum,f,?_,fun v=>rfl⟩
  intro v₁ v₂ hdiff
  have hnext_val:∀ v:Vert (cs.map List.length),
      (f (next v) : ℕ)=(cs[v.1.1]'(by simpa using v.1.2))[(v.2.1+1) % (cs[v.1.1]'(by simpa using v.1.2)).length]'(Nat.mod_lt _ (by
        have:=v.2.2;simp at this;omega)):=by
    intro v
    simp only[f,Equiv.ofBijective_apply,g,next]
    have hfr:=finRotate_val_eq (cs.map List.length)[v.1] v.2
    congr 1
    by_cases hlt:v.2.1+1 < (cs[v.1.1]'(by simpa using v.1.2)).length
    . have hmod:(v.2.1+1) % (cs[v.1.1]'(by simpa using v.1.2)).length=v.2.1+1:=Nat.mod_eq_of_lt hlt
      rw[hfr,hmod];split_ifs <;> simp_all
    . have heq:v.2.1+1=(cs[v.1.1]'(by simpa using v.1.2)).length:=by have:=v.2.2;simp at this;omega
      have hmod:(v.2.1+1) % (cs[v.1.1]'(by simpa using v.1.2)).length=0:=by rw[heq,Nat.mod_self]
      rw[hfr,hmod];split_ifs <;> simp_all
  rcases hflat_get v₁.1.1 (by simpa using v₁.1.2) v₁.2.1 (by simpa using v₁.2.2) with ⟨p₁,hp₁,he₁,hpe₁⟩
  rcases hflat_get v₂.1.1 (by simpa using v₂.1.2) v₂.2.1 (by simpa using v₂.2.2) with ⟨p₂,hp₂,he₂,hpe₂⟩
  have hdeq:(pairs.map (fun p=>p.2+M - p.1))[p₁]'(by simpa using hp₁)=
              (pairs.map (fun p=>p.2+M - p.1))[p₂]'(by simpa using hp₂):=by
    simp only[List.getElem_map,hpe₁,hpe₂]
    dsimp only at hdiff
    rw[hnext_val v₁,hnext_val v₂] at hdiff
    have h1:=hg_lt v₁;have h2:=hg_lt v₂
    simp only[f,Equiv.ofBijective_apply,g] at hdiff
    omega
  have hp12:p₁=p₂:=(List.Nodup.getElem_inj_iff hndd).mp hdeq
  exact hpidx_inj v₁ v₂ (by omega)
lemma hasCycleGDL_of_verifyTableBool (ks:List ℕ) (cs:List (List ℕ))
    (hlen:cs.map List.length=ks) (hok:verifyTableBool ks.sum cs=true) :
    zd ks:=by
  subst hlen
  rcases Zo (cs.map List.length).sum cs hok with ⟨_,f,hf,_⟩
  exact ⟨f,hf⟩
lemma zv (ks_free ks_act:List ℕ) (cs:List (List ℕ))
    (hlen:cs.map List.length=ks_free++ks_act)
    (hok:ZF (ks_free++ks_act).sum ks_act.length cs=true) :
    zt ks_free ks_act:=by
  unfold ZF at hok
  rw[BA] at hok
  rcases hok with ⟨hvt,hsu⟩
  rcases Zo (ks_free++ks_act).sum cs hvt with ⟨hsum,f0,hf0_inj,hf0_eq⟩
  unfold Z6 at hsu
  rw[BA,DT,LA] at hsu
  rcases hsu with ⟨hk_le,hall_u⟩
  have hclen:cs.length=ks_free.length+ks_act.length:=by
    have:=congrArg List.length hlen;simpa using this
  have hdrop_eq:cs.length - ks_act.length=ks_free.length:=by omega
  have hact_check:∀ i:Fin ks_act.length,
      ∃ (h2i:2<=ks_act[i]) (hlt:ks_free.length+i.1 < cs.length)
        (h0:0 < (cs[ks_free.length+i.1]'hlt).length)
        (h1:1 < (cs[ks_free.length+i.1]'hlt).length),
        (cs[ks_free.length+i.1]'hlt)[0]'h0=i.1 ∧
        (cs[ks_free.length+i.1]'hlt)[1]'h1=(ks_free++ks_act).sum - 2 - i.1:=by
    intro i
    have hlt:ks_free.length+i.1 < cs.length:=by omega
    have hi_chk:=hall_u i.1 (List.mem_range.mpr i.2)
    rw[hdrop_eq] at hi_chk
    have hget:(cs.drop ks_free.length)[i.1]?=some (cs[ks_free.length+i.1]'hlt):=by
      simp[List.getElem?_drop]
    rw[hget] at hi_chk
    have hlen_i:(cs[ks_free.length+i.1]'hlt).length=ks_act[i]:=by
      have h1:(cs.map List.length)[ks_free.length+i.1]'(by simpa using hlt)=
          (ks_free++ks_act)[ks_free.length+i.1]'(by simp):=by
        simp only[hlen]
      simp only[List.getElem_map,List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h1
      exact h1
    cases hc:cs[ks_free.length+i.1]'hlt with
    | nil=>simp[hc] at hi_chk
    | cons a tl=>
      cases tl with
      | nil=>simp[hc] at hi_chk
      | cons b tl2=>
        simp only[hc,BA,beq_iff_eq] at hi_chk
        have hlen_ge:2<=ks_act[i]:=by rw[← hlen_i,hc];simp
        refine ⟨hlen_ge,hlt,by rw[hc];simp,by rw[hc];simp,?_,?_⟩
        . simp[hc,hi_chk.1]
        . simp[hc,hi_chk.2]
  have h2:∀ i:Fin ks_act.length,2<=ks_act[i]:=fun i=>(hact_check i).1
  have hcast:∀ l₁ l₂ : List ℕ,l₁=l₂->
      ∃ e:Vert l₁ ≃ Vert l₂,(∀ v,e (next v)=next (e v)) ∧
        ∀ v:Vert l₂,(e.symm v).1.1=v.1.1 ∧ (e.symm v).2.1=v.2.1:=by
    rintro l _ rfl
    exact ⟨Equiv.refl _,fun _=>rfl,fun _=>⟨rfl,rfl⟩⟩
  rcases hcast (cs.map List.length) (ks_free++ks_act) hlen with ⟨e,he,he_idx⟩
  let f:Vert (ks_free++ks_act) ≃ Fin (ks_free++ks_act).sum:=
    e.symm.trans (f0.trans (finCongr (congrArg List.sum hlen)))
  refine ⟨h2,f,?_,?_⟩
  . intro v₁ v₂ hdiff
    have h1:∀ v,e.symm (next v)=next (e.symm v):=fun v=>by apply e.injective;simp[he]
    have hdiff':((f0 (next (e.symm v₁)) : ℕ) : ℤ) - (f0 (e.symm v₁) : ℕ)=
                  ((f0 (next (e.symm v₂)) : ℕ) : ℤ) - (f0 (e.symm v₂) : ℕ):=by
      simpa[f,h1,finCongr] using hdiff
    exact e.symm.injective (hf0_inj hdiff')
  . intro i
    rcases hact_check i with ⟨_,hlt,h0,h1,ha0,ha1⟩
    let idx:Fin (ks_free++ks_act).length:=⟨ks_free.length+i.1,by simp⟩
    have hgt:2<=(ks_free++ks_act)[idx]:=by
      simpa[idx,List.getElem_append_right] using h2 i
    constructor
    . simp only[f,Equiv.trans_apply,finCongr_apply,Fin.val_cast]
      rw[hf0_eq]
      rcases he_idx ⟨idx,⟨0,by omega⟩⟩ with ⟨hi_eq,hj_eq⟩
      simp only[idx] at hi_eq hj_eq
      simp only[hi_eq,hj_eq]
      exact ha0
    . simp only[f,Equiv.trans_apply,finCongr_apply,Fin.val_cast]
      rw[hf0_eq]
      rcases he_idx ⟨idx,⟨1,by omega⟩⟩ with ⟨hi_eq,hj_eq⟩
      simp only[idx] at hi_eq hj_eq
      simp only[hi_eq,hj_eq]
      exact ha1
lemma zbk {α : Type*} (a : α) (l:List α) (i : ℕ)
    (hi:i < (a :: l).length) (h0:i=0):(a :: l)[i]'hi=a:=by
  subst h0;rfl
lemma zbl {α : Type*} (a : α) (l:List α) (i : ℕ)
    (hi:i < (a :: l).length) (h0:i ≠ 0) :
    (a :: l)[i]'hi=l[i - 1]'(by simp at hi;omega):=by
  cases i with
  | zero=>omega
  | succ n=>rfl
lemma zip {α : Type*} (a b : α) (l:List α) (i : ℕ)
    (hi:i < (a :: b :: l).length) (h0:i ≠ 0) (h1:i ≠ 1) :
    (a :: b :: l)[i]'hi=l[i - 2]'(by simp at hi;omega):=by
  cases i with
  | zero=>omega
  | succ n=>
    cases n with
    | zero=>omega
    | succ m=>rfl
lemma ziq {α : Type*} (a b : α) (l:List α) (i : ℕ)
    (hi:i < (a :: b :: l).length) (h1:i=1) :
    (a :: b :: l)[i]'hi=b:=by
  subst h1;rfl
lemma vert_ext {ks:List ℕ} {a b:Vert ks} (h1:a.1.1=b.1.1) (h2:a.2.1=b.2.1) :
    a=b:=by
  rcases a with ⟨⟨c₁,hc₁⟩,⟨p₁,hp₁⟩⟩
  rcases b with ⟨⟨c₂,hc₂⟩,⟨p₂,hp₂⟩⟩
  dsimp only at h1 h2
  subst h1;subst h2;rfl
lemma zn {α : Type*} (l:List α) {i j : ℕ} (hi:i < l.length)
    (hj:j < l.length) (h:i=j):l[i]'hi=l[j]'hj:=by
  subst h;rfl
lemma Zn (l:List ℕ) (c : ℕ) :
    (l.map (·+c)).sum=l.sum+c * l.length:=by
  induction l with
  | nil=>simp
  | cons a tl ih=>simp[ih];ring
lemma ZG {α : Type*} (p : α->Bool) :
    ∀ (l:List α) (z : α) (tl:List α),l.dropWhile p=z :: tl->p z=false:=by
  intro l
  induction l with
  | nil=>intro _ _ h;simp at h
  | cons a as ih=>
    intro z tl h
    simp only[List.dropWhile_cons] at h
    cases hp:p a
    . simp only[hp] at h;cases h;exact hp
    . simp only[hp] at h;exact ih z tl h
lemma Zh {α : Type*} (p : α->Bool) (l:List α) :
    (l.takeWhile p).length<=l.length:=by
  have h:=congrArg List.length (List.takeWhile_append_dropWhile (p:=p) (l:=l))
  simp only[LL] at h;omega
lemma kc {ks_free ks_act:List ℕ} (hU:zt ks_free ks_act) :
    zd (ks_free++ks_act):=by
  rcases hU with ⟨_,f,hf,_⟩
  exact ⟨f,hf⟩
lemma Z5 {ks_free ks_q ks_z:List ℕ}
    (hU:zt ks_free (ks_q++ks_z)) :
    zt (ks_free++ks_z) ks_q:=by
  rcases hU with ⟨h2,f,hf_inj,hact⟩
  have h2q:∀ i:Fin ks_q.length,2<=ks_q[i]:=fun i=>by
    have h:=h2 ⟨i.1,by simp;omega⟩
    simp only[Fin.getElem_fin,List.getElem_append_left i.2] at h ⊢
    exact h
  have hsum:((ks_free++ks_z)++ks_q).sum=(ks_free++(ks_q++ks_z)).sum:=by
    simp;omega
  let nf:=ks_free.length
  let nq:=ks_q.length
  let nz:=ks_z.length
  let idxVal : ℕ->ℕ:=fun c=>
    if c < nf then c else if c < nf+nz then c+nq else c - nz
  have hidx_lt:∀ c < ((ks_free++ks_z)++ks_q).length,
      idxVal c < (ks_free++(ks_q++ks_z)).length:=by
    intro c hc
    simp only[LL] at hc ⊢
    dsimp only[idxVal];split_ifs <;> omega
  let idxMap:Fin ((ks_free++ks_z)++ks_q).length->Fin (ks_free++(ks_q++ks_z)).length:=
    fun c=>⟨idxVal c.1,hidx_lt c.1 c.2⟩
  have hlen_eq:∀ c:Fin ((ks_free++ks_z)++ks_q).length,
      ((ks_free++ks_z)++ks_q)[c.1]'c.2=
      (ks_free++(ks_q++ks_z))[idxVal c.1]'(hidx_lt c.1 c.2):=by
    intro c
    have hc:=c.2
    simp only[LL] at hc
    by_cases h1:c.1 < nf
    . have hval:idxVal c.1=c.1:=by dsimp only[idxVal];rw[if_pos h1]
      have hl:((ks_free++ks_z)++ks_q)[c.1]'c.2=ks_free[c.1]'h1:=by
        rw[List.getElem_append_left (by simp;omega),List.getElem_append_left h1]
      have hr:(ks_free++(ks_q++ks_z))[idxVal c.1]'(hidx_lt c.1 c.2)=ks_free[c.1]'h1:=by
        have hlt1:c.1 < (ks_free++(ks_q++ks_z)).length:=by simp;omega
        rw[zn _ (hidx_lt c.1 c.2) hlt1 hval,List.getElem_append_left h1]
      exact hl.trans hr.symm
    . by_cases h2c:c.1 < nf+nz
      . have hval:idxVal c.1=c.1+nq:=by dsimp only[idxVal];rw[if_neg h1,if_pos h2c]
        have hl:((ks_free++ks_z)++ks_q)[c.1]'c.2=ks_z[c.1 - nf]'(by omega):=by
          rw[List.getElem_append_left (by simp;omega),
            List.getElem_append_right (by omega)]
        have hr:(ks_free++(ks_q++ks_z))[idxVal c.1]'(hidx_lt c.1 c.2)=
            ks_z[c.1 - nf]'(by omega):=by
          have hlt1:c.1+nq < (ks_free++(ks_q++ks_z)).length:=by
            simp only[LL];dsimp only[nf,nq,nz] at *;omega
          have hge1:ks_free.length<=c.1+nq:=by dsimp only[nf,nq] at *;omega
          have hge2:ks_q.length<=c.1+nq - ks_free.length:=by dsimp only[nf,nq] at *;omega
          rw[zn _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1,List.getElem_append_right hge2]
          exact zn ks_z _ _ (by dsimp only[nf,nq];omega)
        exact hl.trans hr.symm
      . have hval:idxVal c.1=c.1 - nz:=by dsimp only[idxVal];rw[if_neg h1,if_neg h2c]
        have hl:((ks_free++ks_z)++ks_q)[c.1]'c.2=ks_q[c.1 - (nf+nz)]'(by omega):=by
          have hge:(ks_free++ks_z).length<=c.1:=by
            simp only[LL];dsimp only[nf,nz] at *;omega
          rw[List.getElem_append_right hge]
          exact zn ks_q _ _ (by simp only[LL,nf,nz])
        have hr:(ks_free++(ks_q++ks_z))[idxVal c.1]'(hidx_lt c.1 c.2)=
            ks_q[c.1 - (nf+nz)]'(by omega):=by
          have hlt1:c.1 - nz < (ks_free++(ks_q++ks_z)).length:=by
            simp only[LL];dsimp only[nf,nq,nz] at *;omega
          have hge1:ks_free.length<=c.1 - nz:=by dsimp only[nf,nz] at *;omega
          have hlt2:c.1 - nz - ks_free.length < ks_q.length:=by dsimp only[nf,nq,nz] at *;omega
          rw[zn _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1,List.getElem_append_left hlt2]
          exact zn ks_q _ _ (by dsimp only[nf,nz];omega)
        exact hl.trans hr.symm
  let vmap:Vert ((ks_free++ks_z)++ks_q)->Vert (ks_free++(ks_q++ks_z)):=
    fun v=>⟨idxMap v.1,⟨v.2.1,by
      have hv2:=v.2.2
      simp only[Fin.getElem_fin] at hv2 ⊢
      dsimp only[idxMap]
      rw[← hlen_eq v.1];exact hv2⟩⟩
  have hvmap_inj:Function.Injective vmap:=by
    intro v₁ v₂ heq
    have h1:idxVal v₁.1.1=idxVal v₂.1.1:=
      congrArg (fun x:Vert (ks_free++(ks_q++ks_z))=>x.1.1) heq
    have h2v:v₁.2.1=v₂.2.1:=
      congrArg (fun x:Vert (ks_free++(ks_q++ks_z))=>x.2.1) heq
    have hc1:=v₁.1.2;have hc2:=v₂.1.2
    simp only[LL] at hc1 hc2
    dsimp only[idxVal] at h1
    have h1eq:v₁.1.1=v₂.1.1:=by split_ifs at h1 <;> omega
    exact vert_ext h1eq h2v
  have hvmap_next:∀ v,vmap (next v)=next (vmap v):=by
    intro v
    refine vert_ext (a:=vmap (next v)) (b:=next (vmap v)) rfl ?_
    dsimp only[vmap,next]
    simp only[finRotate_val_eq,Fin.getElem_fin,idxMap]
    by_cases hlt:v.2.1+1 < ((ks_free++ks_z)++ks_q)[v.1.1]'v.1.2
    . rw[if_pos hlt,if_pos (by rw[← hlen_eq v.1];exact hlt)]
    . rw[if_neg hlt,if_neg (by rw[← hlen_eq v.1];exact hlt)]
  have hcard:Fintype.card (Vert ((ks_free++ks_z)++ks_q))=
      Fintype.card (Vert (ks_free++(ks_q++ks_z))):=by
    rw[card_vert_eq_sum,card_vert_eq_sum,hsum]
  let eVert:Vert ((ks_free++ks_z)++ks_q) ≃ Vert (ks_free++(ks_q++ks_z)):=
    Equiv.ofBijective vmap ((Fintype.bijective_iff_injective_and_card vmap).mpr ⟨hvmap_inj,hcard⟩)
  let f':Vert ((ks_free++ks_z)++ks_q) ≃ Fin ((ks_free++ks_z)++ks_q).sum:=
    eVert.trans (f.trans (finCongr hsum.symm))
  refine ⟨h2q,f',?_,?_⟩
  . intro v₁ v₂ hdiff
    have hdiff':((f (next (vmap v₁)) : ℕ) : ℤ) - (f (vmap v₁) : ℕ)=
                  ((f (next (vmap v₂)) : ℕ) : ℤ) - (f (vmap v₂) : ℕ):=by
      simp only[f',Equiv.trans_apply,eVert,Equiv.ofBijective_apply,finCongr_apply,
        Fin.val_cast,hvmap_next] at hdiff
      exact hdiff
    exact hvmap_inj (hf_inj hdiff')
  . intro i
    have hact_i:=hact ⟨i.1,by simp;omega⟩
    let cnew:Fin ((ks_free++ks_z)++ks_q).length:=⟨(ks_free++ks_z).length+i.1,by simp;omega⟩
    let cold:Fin (ks_free++(ks_q++ks_z)).length:=⟨ks_free.length+i.1,by simp;omega⟩
    have hidx_val:idxVal cnew.1=cold.1:=by
      dsimp only[idxVal,cnew,cold]
      have hn1:¬ ((ks_free++ks_z).length+i.1 < nf):=by simp only[LL,nf];omega
      have hn2:¬ ((ks_free++ks_z).length+i.1 < nf+nz):=by simp only[LL];omega
      rw[if_neg hn1,if_neg hn2]
      simp only[LL,nz];omega
    have h2_cnew:2<=((ks_free++ks_z)++ks_q)[cnew]:=by
      have hi:=h2q i
      simp only[Fin.getElem_fin,cnew,List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have h2_cold:2<=(ks_free++(ks_q++ks_z))[cold]:=by
      have hi:=h2 ⟨i.1,by simp;omega⟩
      simp only[Fin.getElem_fin,cold,List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have hvm0:vmap ⟨cnew,⟨0,by omega⟩⟩=⟨cold,⟨0,by omega⟩⟩:=
      vert_ext hidx_val rfl
    have hvm1:vmap ⟨cnew,⟨1,by omega⟩⟩=⟨cold,⟨1,by omega⟩⟩:=
      vert_ext hidx_val rfl
    constructor
    . change (f (vmap ⟨cnew,⟨0,_⟩⟩) : ℕ)=i.1
      rw[hvm0]
      exact hact_i.1
    . change (f (vmap ⟨cnew,⟨1,_⟩⟩) : ℕ)=((ks_free++ks_z)++ks_q).sum - 2 - i.1
      rw[hvm1,hsum]
      exact hact_i.2
lemma kM
    (M K nf nm nq c1 p1 L1 c2 p2 L2 g : ℕ)
    (hK:K=nm+2 * nq) (hM:2 * (nq+nm)<=M)
    (ha:(∃ j < nm,c1=nf+j ∧ p1=1 ∧ g=M+K+(nm - 1 - j)) ∨
          (∃ j < nm,c1=nf+j ∧ p1=2 ∧ g=2 * nq+j) ∨
          (∃ i < nq,c1=nf+nm+i ∧ p1=0 ∧ g=i) ∨
          (∃ i < nq,c1=nf+nm+i ∧ p1=1 ∧ g=M+2 * K - 2 - i) ∨
          (∃ i < nq,c1=nf+nm+i ∧ p1=2 ∧ g=nq+i) ∨
          (0 < nq ∧ c1=nf+nm ∧ p1+1=L1 ∧ g=M+2 * K - 1) ∨
          (∃ i < nq,0 < i ∧ c1=nf+nm+i ∧ p1+1=L1 ∧ g=M+K+nm+(nq - 1 - i)))
    (hb:(∃ j < nm,c2=nf+j ∧ p2=1 ∧ g=M+K+(nm - 1 - j)) ∨
          (∃ j < nm,c2=nf+j ∧ p2=2 ∧ g=2 * nq+j) ∨
          (∃ i < nq,c2=nf+nm+i ∧ p2=0 ∧ g=i) ∨
          (∃ i < nq,c2=nf+nm+i ∧ p2=1 ∧ g=M+2 * K - 2 - i) ∨
          (∃ i < nq,c2=nf+nm+i ∧ p2=2 ∧ g=nq+i) ∨
          (0 < nq ∧ c2=nf+nm ∧ p2+1=L2 ∧ g=M+2 * K - 1) ∨
          (∃ i < nq,0 < i ∧ c2=nf+nm+i ∧ p2+1=L2 ∧ g=M+K+nm+(nq - 1 - i))) :
    c1=c2 ∧ (p1=p2 ∨ (p1+1=L1 ∧ p2+1=L2)):=by
  rcases ha with ⟨j1,hj1,hc1,hp1,hg1⟩|⟨j1,hj1,hc1,hp1,hg1⟩|
    ⟨i1,hi1,hc1,hp1,hg1⟩|⟨i1,hi1,hc1,hp1,hg1⟩|⟨i1,hi1,hc1,hp1,hg1⟩|
    ⟨hnq1,hc1,hp1,hg1⟩|⟨i1,hi1,hpos1,hc1,hp1,hg1⟩<;>
  rcases hb with ⟨j2,hj2,hc2,hp2,hg2⟩|⟨j2,hj2,hc2,hp2,hg2⟩|
    ⟨i2,hi2,hc2,hp2,hg2⟩|⟨i2,hi2,hc2,hp2,hg2⟩|⟨i2,hi2,hc2,hp2,hg2⟩|
    ⟨hnq2,hc2,hp2,hg2⟩|⟨i2,hi2,hpos2,hc2,hp2,hg2⟩<;> omega
lemma qW
    (M K k nf nm nq c1 p1 L1 c2 p2 L2 : ℕ) (d : ℤ)
    (hk:k=nq+nm) (hK:K=nm+2 * nq) (hM:2 * k<=M)
    (ha:(∃ a b : ℕ,a < M ∧ b < M ∧ k<=a ∧ d=(b : ℤ) - a) ∨
          (∃ j < nm,c1=nf+j ∧ p1=0 ∧ d=(M : ℤ) - k+1+2 * (nm - 1 - j)) ∨
          (∃ j < nm,c1=nf+j ∧ p1=1 ∧ d=-((M : ℤ)+1+2 * (nm - 1 - j))) ∨
          (∃ j < nm,c1=nf+j ∧ p1=2 ∧ d=(M : ℤ) - k+2 * (nm - 1 - j)) ∨
          (∃ i < nq,c1=nf+nm+i ∧ p1=0 ∧ d=(M : ℤ)+2 * K - 2 - 2 * i) ∨
          (∃ i < nq,c1=nf+nm+i ∧ p1=1 ∧ d=-((M : ℤ)+2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq,c1=nf+nm+i ∧ p1=2 ∧ d=(M : ℤ)+K - 2 - nq - 2 * i) ∨
          (∃ i < nq,0 < i ∧ c1=nf+nm+i ∧ p1+2=L1 ∧ d=(M : ℤ)+nm+nq - 1 - 2 * i) ∨
          (0 < nq ∧ c1=nf+nm ∧ p1+2=L1 ∧ d=(M : ℤ)+K - 1) ∨
          (∃ i < nq,0 < i ∧ c1=nf+nm+i ∧ p1+1=L1 ∧ d=-((M : ℤ)+K+nm+nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c1=nf+nm ∧ p1+1=L1 ∧ d=-((M : ℤ)+2 * K - 1)))
    (hb:(∃ a b : ℕ,a < M ∧ b < M ∧ k<=a ∧ d=(b : ℤ) - a) ∨
          (∃ j < nm,c2=nf+j ∧ p2=0 ∧ d=(M : ℤ) - k+1+2 * (nm - 1 - j)) ∨
          (∃ j < nm,c2=nf+j ∧ p2=1 ∧ d=-((M : ℤ)+1+2 * (nm - 1 - j))) ∨
          (∃ j < nm,c2=nf+j ∧ p2=2 ∧ d=(M : ℤ) - k+2 * (nm - 1 - j)) ∨
          (∃ i < nq,c2=nf+nm+i ∧ p2=0 ∧ d=(M : ℤ)+2 * K - 2 - 2 * i) ∨
          (∃ i < nq,c2=nf+nm+i ∧ p2=1 ∧ d=-((M : ℤ)+2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq,c2=nf+nm+i ∧ p2=2 ∧ d=(M : ℤ)+K - 2 - nq - 2 * i) ∨
          (∃ i < nq,0 < i ∧ c2=nf+nm+i ∧ p2+2=L2 ∧ d=(M : ℤ)+nm+nq - 1 - 2 * i) ∨
          (0 < nq ∧ c2=nf+nm ∧ p2+2=L2 ∧ d=(M : ℤ)+K - 1) ∨
          (∃ i < nq,0 < i ∧ c2=nf+nm+i ∧ p2+1=L2 ∧ d=-((M : ℤ)+K+nm+nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c2=nf+nm ∧ p2+1=L2 ∧ d=-((M : ℤ)+2 * K - 1))) :
    (∃ a b : ℕ,a < M ∧ b < M ∧ k<=a ∧ d=(b : ℤ) - a) ∨
    (c1=c2 ∧ (p1=p2 ∨ (p1+2=L1 ∧ p2+2=L2) ∨ (p1+1=L1 ∧ p2+1=L2))):=by
  rcases ha with ⟨a1,b1,ha1,hb1,hge1,hd1⟩|⟨j1,hj1,hc1,hp1,hd1⟩|
      ⟨j1,hj1,hc1,hp1,hd1⟩|⟨j1,hj1,hc1,hp1,hd1⟩|
      ⟨i1,hi1,hc1,hp1,hd1⟩|⟨i1,hi1,hc1,hp1,hd1⟩|
      ⟨i1,hi1,hc1,hp1,hd1⟩|⟨i1,hi1,hpos1,hc1,hp1,hd1⟩|
      ⟨hnq1,hc1,hp1,hd1⟩|⟨i1,hi1,hpos1,hc1,hp1,hd1⟩|
      ⟨hnq1,hc1,hp1,hd1⟩
  . exact Or.inl ⟨a1,b1,ha1,hb1,hge1,hd1⟩
  all_goals
    rcases hb with ⟨a2,b2,ha2,hb2,hge2,hd2⟩|⟨j2,hj2,hc2,hp2,hd2⟩|
        ⟨j2,hj2,hc2,hp2,hd2⟩|⟨j2,hj2,hc2,hp2,hd2⟩|
        ⟨i2,hi2,hc2,hp2,hd2⟩|⟨i2,hi2,hc2,hp2,hd2⟩|
        ⟨i2,hi2,hc2,hp2,hd2⟩|⟨i2,hi2,hpos2,hc2,hp2,hd2⟩|
        ⟨hnq2,hc2,hp2,hd2⟩|⟨i2,hi2,hpos2,hc2,hp2,hd2⟩|
        ⟨hnq2,hc2,hp2,hd2⟩
    . exact Or.inl ⟨a2,b2,ha2,hb2,hge2,hd2⟩
    all_goals omega
set_option maxHeartbeats 800000 in
lemma za1 {ks_free ks_q ks_m:List ℕ}
    (hU:zt ks_free (ks_q++ks_m)) :
    zt (ks_free++ks_m.map (·+2)) (ks_q.map (·+4)):=by
  rcases hU with ⟨h2,f,hf_inj,hact⟩
  let nf:=ks_free.length
  let nq:=ks_q.length
  let nm:=ks_m.length
  let k:=nq+nm
  let K:=nm+2 * nq
  let M:=(ks_free++(ks_q++ks_m)).sum
  let ks':=(ks_free++ks_m.map (·+2))++ks_q.map (·+4)
  have hM':ks'.sum=M+2 * K:=by
    have hm_sum:(ks_m.map (·+2)).sum=ks_m.sum+2 * nm:=Zn ks_m 2
    have hq_sum:(ks_q.map (·+4)).sum=ks_q.sum+4 * nq:=Zn ks_q 4
    simp only[ks',M,K,List.sum_append,hm_sum,hq_sum]
    omega
  have h2q:∀ i:Fin (ks_q.map (·+4)).length,2<=(ks_q.map (·+4))[i]:=by
    intro i;simp
  have h2_q:∀ i (hi:i < nq),2<=ks_q[i]'hi:=fun i hi=>by
    have h:=h2 ⟨i,by simp;omega⟩
    simp only[Fin.getElem_fin,List.getElem_append_left hi] at h
    exact h
  have h2_m:∀ j (hj:j < nm),2<=ks_m[j]'hj:=fun j hj=>by
    have h:=h2 ⟨nq+j,by simp[nq];omega⟩
    simp only[Fin.getElem_fin,nq,List.getElem_append_right (Nat.le_add_right ks_q.length j),
      Nat.add_sub_cancel_left] at h
    exact h
  have h2k_le_M:2 * k<=M:=by
    have hact_sum:2 * (ks_q++ks_m).length<=(ks_q++ks_m).sum:=by
      have:∀ (l:List ℕ),(∀ i:Fin l.length,2<=l[i])->2 * l.length<=l.sum:=by
        intro l hl
        induction l with
        | nil=>simp
        | cons a tl ih=>
          have h0:2<=a:=hl ⟨0,by simp⟩
          have htl:∀ i:Fin tl.length,2<=tl[i]:=fun i=>hl ⟨i.1+1,by simp⟩
          have:=ih htl
          simp at this ⊢;omega
      exact this (ks_q++ks_m) h2
    simp only[M,k,nq,nm,List.sum_append,LL] at hact_sum ⊢
    omega
  have hks'_b0:∀ (c:Fin ks'.length) (h1:c.1 < nf),
      ks'[c]=ks_free[c.1]'h1:=fun c h1=>by
    have hlt1:c.1 < (ks_free++ks_m.map (·+2)).length:=by simp;omega
    simp only[Fin.getElem_fin,ks']
    rw[List.getElem_append_left hlt1,List.getElem_append_left h1]
  have hks'_b1:∀ (c:Fin ks'.length) (h1:¬ c.1 < nf) (h2c:c.1 < nf+nm),
      ks'[c]=ks_m[c.1 - nf]'(by omega)+2:=fun c h1 h2c=>by
    have hlt1:c.1 < (ks_free++ks_m.map (·+2)).length:=by simp;omega
    have hge1:ks_free.length<=c.1:=by dsimp only[nf] at h1;omega
    simp only[Fin.getElem_fin,ks']
    rw[List.getElem_append_left hlt1,List.getElem_append_right hge1,List.getElem_map]
  have hks'_b2:∀ (c:Fin ks'.length) (h2c:¬ c.1 < nf+nm),
      ks'[c]=ks_q[c.1 - (nf+nm)]'(by have:=c.2;simp[ks'] at this;omega)+4:=by
    intro c h2c
    have hge1:(ks_free++ks_m.map (·+2)).length<=c.1:=by
      simp only[LL,List.length_map];dsimp only[nf,nm] at *;omega
    simp only[Fin.getElem_fin,ks']
    rw[List.getElem_append_right hge1,List.getElem_map]
    congr 1
    exact zn ks_q _ _ (by simp only[LL,List.length_map];dsimp only[nf,nm])
  have hold_b0:∀ (c : ℕ) (h1:c < nf),
      (ks_free++(ks_q++ks_m))[c]'(by simp;omega)=ks_free[c]'h1:=fun c h1=>
    List.getElem_append_left h1
  have hold_bm:∀ (j : ℕ) (hj:j < nm),
      (ks_free++(ks_q++ks_m))[nf+(nq+j)]'(by simp[nf,nq];omega)=ks_m[j]'hj:=fun j hj=>by
    rw[List.getElem_append_right (Nat.le_add_right ks_free.length _)]
    have hge2:ks_q.length<=nf+(nq+j) - ks_free.length:=by dsimp only[nf,nq];omega
    rw[List.getElem_append_right hge2]
    exact zn ks_m _ _ (by dsimp only[nf,nq];omega)
  have hold_bq:∀ (i : ℕ) (hi:i < nq),
      (ks_free++(ks_q++ks_m))[nf+i]'(by simp[nf];omega)=ks_q[i]'hi:=fun i hi=>by
    rw[List.getElem_append_right (Nat.le_add_right ks_free.length i)]
    have hlt2:nf+i - ks_free.length < ks_q.length:=by dsimp only[nf];omega
    rw[List.getElem_append_left hlt2]
    exact zn ks_q _ _ (by dsimp only[nf];omega)
  have hact_old:∀ (i : ℕ) (hi:i < k),
      ∃ (hc:nf+i < (ks_free++(ks_q++ks_m)).length)
        (hL:2<=(ks_free++(ks_q++ks_m))[nf+i]'hc),
        (f ⟨⟨nf+i,hc⟩,⟨0,by simp only[Fin.getElem_fin];omega⟩⟩: ℕ)=i ∧
        (f ⟨⟨nf+i,hc⟩,⟨1,by simp only[Fin.getElem_fin];omega⟩⟩: ℕ)=M - 2 - i:=by
    intro i hi
    have hi':i < (ks_q++ks_m).length:=by simp[k,nq,nm] at hi ⊢;exact hi
    have hc:nf+i < (ks_free++(ks_q++ks_m)).length:=by simp[nf];omega
    have hL:2<=(ks_free++(ks_q++ks_m))[nf+i]'hc:=by
      have h:=h2 ⟨i,hi'⟩
      simp only[Fin.getElem_fin] at h
      rw[List.getElem_append_right (Nat.le_add_right ks_free.length i)]
      rwa[zn (ks_q++ks_m) _ hi' (by simp)]
    have ha:=hact ⟨i,hi'⟩
    exact ⟨hc,hL,ha.1,ha.2⟩
  have hlt_k_eq:∀ v:Vert (ks_free++(ks_q++ks_m)),(f v : ℕ) < k->
      ∃ (hc:nf+(f v : ℕ) < (ks_free++(ks_q++ks_m)).length)
        (hL:2<=(ks_free++(ks_q++ks_m))[nf+(f v : ℕ)]'hc),
        v=⟨⟨nf+(f v : ℕ),hc⟩,⟨0,by simp only[Fin.getElem_fin];omega⟩⟩:=by
    intro v hv
    rcases hact_old (f v : ℕ) hv with ⟨hc,hL,h0,_⟩
    refine ⟨hc,hL,?_⟩
    apply f.injective
    ext;exact h0.symm
  let oldVert_of:Vert ks'->Option (Vert (ks_free++(ks_q++ks_m))):=fun v=>
    if h1:v.1.1 < nf then
      some ⟨⟨v.1.1,by simp;omega⟩,
        ⟨v.2.1,by
          have hv2:=v.2.2
          have ha:=hks'_b0 v.1 h1
          have hb:=hold_b0 v.1.1 h1
          simp only[Fin.getElem_fin] at ha hv2 ⊢;omega⟩⟩
    else if h2c:v.1.1 < nf+nm then
      let j:=v.1.1 - nf
      have hj:j < nm:=by omega
      have hLm:=h2_m j hj
      have ha:=hks'_b1 v.1 h1 h2c
      have hb:=hold_bm j hj
      if v.2.1=0 then
        some ⟨⟨nf+(nq+j),by simp[nf,nq];omega⟩,
          ⟨0,by simp only[Fin.getElem_fin];omega⟩⟩
      else if 3<=v.2.1 then
        some ⟨⟨nf+(nq+j),by simp[nf,nq];omega⟩,
          ⟨v.2.1 - 2,by have hv2:v.2.1 < ks'[v.1]:=v.2.2;simp only[Fin.getElem_fin];rw[hb];dsimp only[j] at *;omega⟩⟩
      else none
    else
      let i:=v.1.1 - (nf+nm)
      have hi:i < nq:=by have:=v.1.2;simp[ks'] at this;omega
      have hLq:=h2_q i hi
      have ha:=hks'_b2 v.1 h2c
      have hb:=hold_bq i hi
      if hp3:3<=v.2.1 ∧ v.2.1+2 < ks'[v.1] then
        some ⟨⟨nf+i,by simp[nf];omega⟩,
          ⟨v.2.1 - 2,by simp only[Fin.getElem_fin];rw[hb];dsimp only[i] at *;omega⟩⟩
      else if v.2.1+2=ks'[v.1] then
        some ⟨⟨nf+i,by simp[nf];omega⟩,
          ⟨0,by simp only[Fin.getElem_fin];omega⟩⟩
      else none
  let gVal:Vert ks'->ℕ:=fun v=>
    match oldVert_of v with
    | some u=>(f u : ℕ)+K
    | none=>
      if v.1.1 < nf+nm then
        let j:=v.1.1 - nf
        if v.2.1=1 then M+K+(nm - 1 - j)
        else 2 * nq+j
      else
        let i:=v.1.1 - (nf+nm)
        if v.2.1=0 then i
        else if v.2.1=1 then M+2 * K - 2 - i
        else if v.2.1=2 then nq+i
        else if i=0 then M+2 * K - 1
        else M+K+nm+(nq - 1 - i)
  have hK_def:K=nm+2 * nq:=rfl
  have hk_def:k=nq+nm:=rfl
  have hold_cases:∀ v:Vert ks',
      (∃ u,oldVert_of v=some u ∧
        ((v.1.1 < nf ∧ u.1.1=v.1.1 ∧ u.2.1=v.2.1) ∨
         (nf<=v.1.1 ∧ v.1.1 < nf+nm ∧ v.2.1=0 ∧ u.1.1=nf+nq+(v.1.1 - nf) ∧ u.2.1=0) ∨
         (nf<=v.1.1 ∧ v.1.1 < nf+nm ∧ 3<=v.2.1 ∧ u.1.1=nf+nq+(v.1.1 - nf) ∧ u.2.1=v.2.1 - 2) ∨
         (nf+nm<=v.1.1 ∧ v.1.1 < nf+nm+nq ∧ 3<=v.2.1 ∧ v.2.1+2 < ks'[v.1] ∧
           u.1.1=nf+(v.1.1 - (nf+nm)) ∧ u.2.1=v.2.1 - 2) ∨
         (nf+nm<=v.1.1 ∧ v.1.1 < nf+nm+nq ∧ v.2.1+2=ks'[v.1] ∧
           u.1.1=nf+(v.1.1 - (nf+nm)) ∧ u.2.1=0))) ∨
      (oldVert_of v=none ∧
        ((nf<=v.1.1 ∧ v.1.1 < nf+nm ∧ (v.2.1=1 ∨ v.2.1=2)) ∨
         (nf+nm<=v.1.1 ∧ v.1.1 < nf+nm+nq ∧
           (v.2.1=0 ∨ v.2.1=1 ∨ v.2.1=2 ∨ v.2.1+1=ks'[v.1])))):=by
    intro v
    have hv1:=v.1.2;have hv2:=v.2.2
    simp only[ks',LL,List.length_map] at hv1
    by_cases h1:v.1.1 < nf
    . left;refine ⟨_,by dsimp only[oldVert_of];rw[dif_pos h1],Or.inl ⟨h1,rfl,rfl⟩⟩
    . by_cases h2c:v.1.1 < nf+nm
      . by_cases hp0:v.2.1=0
        . left;refine ⟨_,by dsimp only[oldVert_of];rw[dif_neg h1,dif_pos h2c,if_pos hp0],
            Or.inr (Or.inl ⟨by omega,h2c,hp0,by dsimp only;omega,rfl⟩)⟩
        . by_cases hp3:3<=v.2.1
          . left;refine ⟨_,by dsimp only[oldVert_of];rw[dif_neg h1,dif_pos h2c,if_neg hp0,if_pos hp3],
              Or.inr (Or.inr (Or.inl ⟨by omega,h2c,hp3,by dsimp only;omega,rfl⟩))⟩
          . right;refine ⟨by dsimp only[oldVert_of];rw[dif_neg h1,dif_pos h2c,if_neg hp0,if_neg hp3],
              Or.inl ⟨by omega,h2c,by omega⟩⟩
      . have hv_hi:v.1.1 < nf+nm+nq:=by dsimp only[nf,nm,nq];omega
        by_cases hp3:3<=v.2.1 ∧ v.2.1+2 < ks'[v.1]
        . left;refine ⟨_,by dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_pos hp3],
            Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hv_hi,hp3.1,hp3.2,rfl,rfl⟩)))⟩
        . by_cases hpL2:v.2.1+2=ks'[v.1]
          . left;refine ⟨_,by dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg hp3,if_pos hpL2],
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,hv_hi,hpL2,rfl,rfl⟩)))⟩
          . right;refine ⟨by dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg hp3,if_neg hpL2],
              Or.inr ⟨by omega,hv_hi,by omega⟩⟩
  have hgVal_lt:∀ v:Vert ks',gVal v < M+2 * K:=by
    intro v;dsimp only[gVal]
    rcases hold_cases v with ⟨u,ho,_⟩|⟨ho,⟨ha,hb,_⟩|⟨ha,hb,_⟩⟩
    . rw[ho];dsimp only;have hu:(f u : ℕ) < M:=(f u).2;omega
    . rw[ho];dsimp only;rw[if_pos hb];split_ifs <;> omega
    . rw[ho];dsimp only;rw[if_neg (by omega)];split_ifs <;> omega
  have hold_inj:∀ v₁ v₂ u,oldVert_of v₁=some u->oldVert_of v₂=some u->v₁=v₂:=by
    intro v₁ v₂ u h₁ h₂
    rcases hold_cases v₁ with ⟨u₁,ho₁,hc₁⟩|⟨ho₁,_⟩
    . rcases hold_cases v₂ with ⟨u₂,ho₂,hc₂⟩|⟨ho₂,_⟩
      . have hu₁ : u₁=u:=Option.some.inj (ho₁.symm.trans h₁)
        have hu₂ : u₂=u:=Option.some.inj (ho₂.symm.trans h₂)
        subst hu₁;subst hu₂
        rcases hc₁ with ⟨_,_,_⟩|⟨_,_,_,_,_⟩|⟨_,_,_,_,_⟩|⟨_,_,_,_,_,_⟩|⟨_,_,_,_,_⟩<;>
        rcases hc₂ with ⟨_,_,_⟩|⟨_,_,_,_,_⟩|⟨_,_,_,_,_⟩|⟨_,_,_,_,_,_⟩|⟨_,_,_,_,_⟩
        all_goals try omega
        all_goals
          have hceq:v₁.1.1=v₂.1.1:=by omega
          have hL_eq:ks'[v₁.1]=ks'[v₂.1]:=congrArg (fun c:Fin ks'.length=>ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by omega)
      . rw[ho₂] at h₂;cases h₂
    . rw[ho₁] at h₁;cases h₁
  have hnone_val:∀ v:Vert ks',oldVert_of v=none->
      (∃ j < nm,v.1.1=nf+j ∧ v.2.1=1 ∧ gVal v=M+K+(nm - 1 - j)) ∨
      (∃ j < nm,v.1.1=nf+j ∧ v.2.1=2 ∧ gVal v=2 * nq+j) ∨
      (∃ i < nq,v.1.1=nf+nm+i ∧ v.2.1=0 ∧ gVal v=i) ∨
      (∃ i < nq,v.1.1=nf+nm+i ∧ v.2.1=1 ∧ gVal v=M+2 * K - 2 - i) ∨
      (∃ i < nq,v.1.1=nf+nm+i ∧ v.2.1=2 ∧ gVal v=nq+i) ∨
      (0 < nq ∧ v.1.1=nf+nm ∧ v.2.1+1=ks'[v.1] ∧ gVal v=M+2 * K - 1) ∨
      (∃ i < nq,0 < i ∧ v.1.1=nf+nm+i ∧ v.2.1+1=ks'[v.1] ∧
        gVal v=M+K+nm+(nq - 1 - i)):=by
    intro v hv
    rcases hold_cases v with ⟨_,ho,_⟩|⟨_,⟨ha,hb,hp | hp⟩|⟨ha,hb,hp | hp | hp | hp⟩⟩
    . rw[ho] at hv;cases hv
    . left;refine ⟨v.1.1 - nf,by omega,by omega,hp,?_⟩
      dsimp only[gVal];rw[hv,if_pos hb,if_pos hp]
    . right;left;refine ⟨v.1.1 - nf,by omega,by omega,hp,?_⟩
      dsimp only[gVal];rw[hv,if_pos hb,if_neg (by omega)]
    . right;right;left;refine ⟨v.1.1 - (nf+nm),by omega,by omega,hp,?_⟩
      dsimp only[gVal];rw[hv,if_neg (by omega),if_pos hp]
    . right;right;right;left;refine ⟨v.1.1 - (nf+nm),by omega,by omega,hp,?_⟩
      dsimp only[gVal];rw[hv,if_neg (by omega),if_neg (by omega),if_pos hp]
    . right;right;right;right;left;refine ⟨v.1.1 - (nf+nm),by omega,by omega,hp,?_⟩
      dsimp only[gVal];rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hp]
    . have hLq:=h2_q (v.1.1 - (nf+nm)) (by omega)
      have hL:=hks'_b2 v.1 (by omega)
      by_cases hi0:v.1.1 - (nf+nm)=0
      . right;right;right;right;right;left
        refine ⟨by omega,by omega,hp,?_⟩
        dsimp only[gVal]
        rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hi0]
      . right;right;right;right;right;right
        refine ⟨v.1.1 - (nf+nm),by omega,by omega,by omega,hp,?_⟩
        dsimp only[gVal]
        rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg hi0]
  have hgVal_inj:Function.Injective gVal:=by
    intro v₁ v₂ heq
    have hnone_range:∀ v,oldVert_of v=none->gVal v < K ∨ M+K<=gVal v:=by
      intro v hv
      rcases hnone_val v hv with ⟨_,_,_,_,hg⟩|⟨_,_,_,_,hg⟩|
        ⟨_,_,_,_,hg⟩|⟨_,_,_,_,hg⟩|⟨_,_,_,_,hg⟩|
        ⟨_,_,_,hg⟩|⟨_,_,_,_,_,hg⟩<;> omega
    cases ho₁ : oldVert_of v₁ with
    | some u₁=>
      cases ho₂ : oldVert_of v₂ with
      | some u₂=>
        have hgv1:gVal v₁=(f u₁ : ℕ)+K:=by dsimp only[gVal];rw[ho₁]
        have hgv2:gVal v₂=(f u₂ : ℕ)+K:=by dsimp only[gVal];rw[ho₂]
        have hu:u₁=u₂:=f.injective (by ext;omega)
        subst hu;exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      | none=>
        have hgv1:gVal v₁=(f u₁ : ℕ)+K:=by dsimp only[gVal];rw[ho₁]
        have hu1:(f u₁ : ℕ) < M:=(f u₁).2
        have hr:=hnone_range v₂ ho₂
        omega
    | none=>
      cases ho₂ : oldVert_of v₂ with
      | some u₂=>
        have hgv2:gVal v₂=(f u₂ : ℕ)+K:=by dsimp only[gVal];rw[ho₂]
        have hu2:(f u₂ : ℕ) < M:=(f u₂).2
        have hr:=hnone_range v₁ ho₁
        omega
      | none=>
        have h1:=hnone_val v₁ ho₁
        have h2:=hnone_val v₂ ho₂
        have ⟨hceq,hpeq⟩:=kM M K nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          (gVal v₁) rfl h2k_le_M h1 (by rw[heq];exact h2)
        have hL_eq:ks'[v₁.1]=ks'[v₂.1]:=congrArg (fun c:Fin ks'.length=>ks'[c]) (Fin.ext hceq)
        exact vert_ext hceq (by rcases hpeq with h |⟨h1p,h2p⟩<;> omega)
  let gFin:Vert ks'->Fin ks'.sum:=fun v=>⟨gVal v,by rw[hM'];exact hgVal_lt v⟩
  have hgFin_inj:Function.Injective gFin:=fun v₁ v₂ h=>hgVal_inj (congrArg Fin.val h)
  have hcard':Fintype.card (Vert ks')=Fintype.card (Fin ks'.sum):=by
    rw[card_vert_eq_sum,Fintype.card_fin]
  let f':Vert ks' ≃ Fin ks'.sum:=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr ⟨hgFin_inj,hcard'⟩)
  have harc:∀ v:Vert ks',
      (∃ u:Vert (ks_free++(ks_q++ks_m)),
        oldVert_of v=some u ∧ oldVert_of (next v)=some (next u) ∧
        k<=(f u : ℕ) ∧
        ((gVal (next v) : ℤ) - gVal v)=((f (next u) : ℕ) : ℤ) - (f u : ℕ)) ∨
      (∃ j < nm,v.1.1=nf+j ∧ v.2.1=0 ∧
        ((gVal (next v) : ℤ) - gVal v)=(M : ℤ) - k+1+2 * (nm - 1 - j)) ∨
      (∃ j < nm,v.1.1=nf+j ∧ v.2.1=1 ∧
        ((gVal (next v) : ℤ) - gVal v)=-((M : ℤ)+1+2 * (nm - 1 - j))) ∨
      (∃ j < nm,v.1.1=nf+j ∧ v.2.1=2 ∧
        ((gVal (next v) : ℤ) - gVal v)=(M : ℤ) - k+2 * (nm - 1 - j)) ∨
      (∃ i < nq,v.1.1=nf+nm+i ∧ v.2.1=0 ∧
        ((gVal (next v) : ℤ) - gVal v)=(M : ℤ)+2 * K - 2 - 2 * i) ∨
      (∃ i < nq,v.1.1=nf+nm+i ∧ v.2.1=1 ∧
        ((gVal (next v) : ℤ) - gVal v)=-((M : ℤ)+2 * K - 2 - nq - 2 * i)) ∨
      (∃ i < nq,v.1.1=nf+nm+i ∧ v.2.1=2 ∧
        ((gVal (next v) : ℤ) - gVal v)=(M : ℤ)+K - 2 - nq - 2 * i) ∨
      (∃ i < nq,0 < i ∧ v.1.1=nf+nm+i ∧ v.2.1+2=ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v)=(M : ℤ)+nm+nq - 1 - 2 * i) ∨
      (0 < nq ∧ v.1.1=nf+nm ∧ v.2.1+2=ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v)=(M : ℤ)+K - 1) ∨
      (∃ i < nq,0 < i ∧ v.1.1=nf+nm+i ∧ v.2.1+1=ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v)=-((M : ℤ)+K+nm+nq - 1 - 2 * i)) ∨
      (0 < nq ∧ v.1.1=nf+nm ∧ v.2.1+1=ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v)=-((M : ℤ)+2 * K - 1)):=by
    intro v
    have hv1:=v.1.2;have hv2:=v.2.2
    have hnv:(next v).2.1=if v.2.1+1 < ks'[v.1] then v.2.1+1 else 0:=finRotate_val_eq _ v.2
    have hnv1:(next v).1=v.1:=rfl
    have hnv_c:(next v).1.1=v.1.1:=rfl
    have hL_nv:ks'[(next v).1]=ks'[v.1]:=rfl
    simp only[ks',LL,List.length_map] at hv1
    by_cases h1:v.1.1 < nf
    . left
      have hc_old:v.1.1 < (ks_free++(ks_q++ks_m)).length:=by simp;omega
      have hlen_eq:ks'[v.1]=(ks_free++(ks_q++ks_m))[v.1.1]'hc_old:=
        (hks'_b0 v.1 h1).trans (hold_b0 v.1.1 h1).symm
      let u:Vert (ks_free++(ks_q++ks_m)):=
        ⟨⟨v.1.1,hc_old⟩,⟨v.2.1,by simp only[Fin.getElem_fin];omega⟩⟩
      have ho1:oldVert_of v=some u:=by
        dsimp only[oldVert_of,u];rw[dif_pos h1]
      have ho2:oldVert_of (next v)=some (next u):=by
        dsimp only[oldVert_of,u,next];rw[dif_pos h1]
        congr 1
        refine vert_ext (a:=_) (b:=_) rfl ?_
        simp only[finRotate_val_eq,Fin.getElem_fin]
        by_cases hlt:v.2.1+1 < ks'[v.1]
        . rw[if_pos (by simp only[Fin.getElem_fin] at hlt;exact hlt),
              if_pos (by rw[← hlen_eq];exact hlt)]
        . rw[if_neg (by simp only[Fin.getElem_fin] at hlt;exact hlt),
              if_neg (by rw[← hlen_eq];exact hlt)]
      have hge:k<=(f u : ℕ):=by
        by_contra hlt;push Not at hlt
        rcases hlt_k_eq u hlt with ⟨_,_,heq⟩
        have:=congrArg (fun x:Vert _=>x.1.1) heq
        dsimp only[u] at this;omega
      refine ⟨u,ho1,ho2,hge,?_⟩
      have hgv1:gVal v=(f u : ℕ)+K:=by dsimp only[gVal];rw[ho1]
      have hgv2:gVal (next v)=(f (next u) : ℕ)+K:=by dsimp only[gVal];rw[ho2]
      omega
    . by_cases h2c:v.1.1 < nf+nm
      . let j:=v.1.1 - nf
        have hj:j < nm:=by omega
        have hLm:2<=ks_m[j]'hj:=h2_m j hj
        have hc:nf+(nq+j) < (ks_free++(ks_q++ks_m)).length:=by simp[nf,nq];omega
        have hL_ks':ks'[v.1]=ks_m[j]'hj+2:=hks'_b1 v.1 h1 h2c
        have hL_old:(ks_free++(ks_q++ks_m))[nf+(nq+j)]'hc=ks_m[j]'hj:=hold_bm j hj
        rcases hact_old (nq+j) (by omega) with ⟨hc',hL',hf0,hf1⟩
        by_cases hp0:v.2.1=0
        . right;left
          have hnp:(next v).2.1=1:=by rw[hnv,if_pos (by omega)];omega
          have ho1:oldVert_of v=some ⟨⟨nf+(nq+j),hc⟩,⟨0,by simp only[Fin.getElem_fin];omega⟩⟩:=by
            dsimp only[oldVert_of];rw[dif_neg h1,dif_pos h2c,if_pos hp0]
          have ho2:oldVert_of (next v)=none:=by
            dsimp only[oldVert_of]
            rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_pos (show (next v).1.1 < nf+nm from h2c),
              if_neg (by omega),if_neg (by omega)]
          have hgv1:gVal v=(nq+j)+K:=by dsimp only[gVal];rw[ho1];dsimp only;exact congrArg (·+K) hf0
          have hgv2:gVal (next v)=M+K+(nm - 1 - j):=by
            dsimp only[gVal];rw[ho2];dsimp only
            rw[if_pos (show (next v).1.1 < nf+nm from h2c),if_pos hnp];rfl
          refine ⟨j,hj,by omega,hp0,?_⟩;omega
        . by_cases hp1:v.2.1=1
          . right;right;left
            have hnp:(next v).2.1=2:=by rw[hnv,if_pos (by omega)];omega
            have ho1:oldVert_of v=none:=by
              dsimp only[oldVert_of];rw[dif_neg h1,dif_pos h2c,if_neg hp0,if_neg (by omega)]
            have ho2:oldVert_of (next v)=none:=by
              dsimp only[oldVert_of]
              rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_pos (show (next v).1.1 < nf+nm from h2c),
                if_neg (by omega),if_neg (by omega)]
            have hgv1:gVal v=M+K+(nm - 1 - j):=by
              dsimp only[gVal];rw[ho1];dsimp only;rw[if_pos h2c,if_pos hp1]
            have hgv2:gVal (next v)=2 * nq+j:=by
              dsimp only[gVal];rw[ho2];dsimp only
              rw[if_pos (show (next v).1.1 < nf+nm from h2c),if_neg (by omega)];rfl
            refine ⟨j,hj,by omega,hp1,?_⟩;omega
          . by_cases hp2:v.2.1=2
            . right;right;right;left
              have hnp:(next v).2.1=3:=by rw[hnv,if_pos (by omega)];omega
              have ho1:oldVert_of v=none:=by
                dsimp only[oldVert_of];rw[dif_neg h1,dif_pos h2c,if_neg hp0,if_neg (by omega)]
              have ho2:oldVert_of (next v)=some ⟨⟨nf+(nq+j),hc⟩,⟨1,by simp only[Fin.getElem_fin];omega⟩⟩:=by
                dsimp only[oldVert_of]
                rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_pos (show (next v).1.1 < nf+nm from h2c),
                  if_neg (by omega),if_pos (by omega)]
                congr 1;exact vert_ext (by dsimp only;omega) (by dsimp only;omega)
              have hgv1:gVal v=2 * nq+j:=by
                dsimp only[gVal];rw[ho1];dsimp only;rw[if_pos h2c,if_neg (by omega)]
              have hgv2:gVal (next v)=(M - 2 - (nq+j))+K:=by
                dsimp only[gVal];rw[ho2];dsimp only;exact congrArg (·+K) hf1
              refine ⟨j,hj,by omega,hp2,?_⟩;omega
            . left
              have hp3:3<=v.2.1:=by omega
              let u:Vert (ks_free++(ks_q++ks_m)):=
                ⟨⟨nf+(nq+j),hc⟩,⟨v.2.1 - 2,by simp only[Fin.getElem_fin];omega⟩⟩
              have ho1:oldVert_of v=some u:=by
                dsimp only[oldVert_of,u];rw[dif_neg h1,dif_pos h2c,if_neg hp0,if_pos hp3]
              have ho2:oldVert_of (next v)=some (next u):=by
                by_cases hlast:v.2.1+1 < ks'[v.1]
                . have hnp:(next v).2.1=v.2.1+1:=by rw[hnv,if_pos hlast]
                  dsimp only[oldVert_of]
                  rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_pos (show (next v).1.1 < nf+nm from h2c),
                    if_neg (by omega),if_pos (by omega)]
                  congr 1;refine vert_ext (a:=_) (b:=_) (by dsimp only[u,next]) ?_
                  dsimp only[u,next];simp only[finRotate_val_eq,Fin.getElem_fin,hL_old]
                  rw[if_pos (by omega),if_pos (by omega)];omega
                . have hnp:(next v).2.1=0:=by rw[hnv,if_neg hlast]
                  dsimp only[oldVert_of]
                  rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_pos (show (next v).1.1 < nf+nm from h2c),
                    if_pos hnp]
                  congr 1;refine vert_ext (a:=_) (b:=_) (by dsimp only[u,next]) ?_
                  dsimp only[u,next];simp only[finRotate_val_eq,Fin.getElem_fin,hL_old]
                  rw[if_neg (by omega)]
              have hge:k<=(f u : ℕ):=by
                by_contra hlt;push Not at hlt
                rcases hlt_k_eq u hlt with ⟨_,_,heq⟩
                have:=congrArg (fun x:Vert _=>x.2.1) heq
                dsimp only[u] at this;omega
              have hgv1:gVal v=(f u : ℕ)+K:=by dsimp only[gVal];rw[ho1]
              have hgv2:gVal (next v)=(f (next u) : ℕ)+K:=by dsimp only[gVal];rw[ho2]
              refine ⟨u,ho1,ho2,hge,?_⟩;omega
      . let i:=v.1.1 - (nf+nm)
        have hi:i < nq:=by omega
        have hLq:2<=ks_q[i]'hi:=h2_q i hi
        have hc:nf+i < (ks_free++(ks_q++ks_m)).length:=by simp[nf];omega
        have hL_ks':ks'[v.1]=ks_q[i]'hi+4:=hks'_b2 v.1 h2c
        have hL_old:(ks_free++(ks_q++ks_m))[nf+i]'hc=ks_q[i]'hi:=hold_bq i hi
        rcases hact_old i (by omega) with ⟨hc',hL',hf0,hf1⟩
        by_cases hp0:v.2.1=0
        . right;right;right;right;left
          have hnp:(next v).2.1=1:=by rw[hnv,if_pos (by omega)];omega
          have ho1:oldVert_of v=none:=by
            dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg (by omega),if_neg (by omega)]
          have ho2:oldVert_of (next v)=none:=by
            dsimp only[oldVert_of]
            rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
              dif_neg (by omega),if_neg (by omega)]
          have hgv1:gVal v=i:=by dsimp only[gVal];rw[ho1];dsimp only;rw[if_neg h2c,if_pos hp0]
          have hgv2:gVal (next v)=M+2 * K - 2 - i:=by
            dsimp only[gVal];rw[ho2];dsimp only
            rw[if_neg (show ¬ (next v).1.1 < nf+nm from h2c),if_neg (by omega),if_pos hnp];rfl
          refine ⟨i,hi,by omega,hp0,?_⟩;omega
        . by_cases hp1:v.2.1=1
          . right;right;right;right;right;left
            have hnp:(next v).2.1=2:=by rw[hnv,if_pos (by omega)];omega
            have ho1:oldVert_of v=none:=by
              dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg (by omega),if_neg (by omega)]
            have ho2:oldVert_of (next v)=none:=by
              dsimp only[oldVert_of]
              rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
                dif_neg (by omega),if_neg (by omega)]
            have hgv1:gVal v=M+2 * K - 2 - i:=by
              dsimp only[gVal];rw[ho1];dsimp only;rw[if_neg h2c,if_neg (by omega),if_pos hp1]
            have hgv2:gVal (next v)=nq+i:=by
              dsimp only[gVal];rw[ho2];dsimp only
              rw[if_neg (show ¬ (next v).1.1 < nf+nm from h2c),if_neg (by omega),if_neg (by omega),if_pos hnp];rfl
            refine ⟨i,hi,by omega,hp1,?_⟩;omega
          . by_cases hp2:v.2.1=2
            . right;right;right;right;right;right;left
              have hnp:(next v).2.1=3:=by rw[hnv,if_pos (by omega)];omega
              have ho1:oldVert_of v=none:=by
                dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg (by omega),if_neg (by omega)]
              have ho2:oldVert_of (next v)=some ⟨⟨nf+i,hc⟩,⟨1,by simp only[Fin.getElem_fin];omega⟩⟩:=by
                dsimp only[oldVert_of]
                rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
                  dif_pos (by omega)]
                congr 1;exact vert_ext (by dsimp only;omega) (by dsimp only;omega)
              have hgv1:gVal v=nq+i:=by
                dsimp only[gVal];rw[ho1];dsimp only;rw[if_neg h2c,if_neg (by omega),if_neg (by omega),if_pos hp2]
              have hgv2:gVal (next v)=(M - 2 - i)+K:=by
                dsimp only[gVal];rw[ho2];dsimp only;exact congrArg (·+K) hf1
              refine ⟨i,hi,by omega,hp2,?_⟩;omega
            . by_cases hpL2:v.2.1+2=ks'[v.1]
              . have hnp:(next v).2.1=v.2.1+1:=by rw[hnv,if_pos (by omega)]
                have ho1:oldVert_of v=some ⟨⟨nf+i,hc⟩,⟨0,by simp only[Fin.getElem_fin];omega⟩⟩:=by
                  dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg (by omega),if_pos hpL2]
                have ho2:oldVert_of (next v)=none:=by
                  dsimp only[oldVert_of]
                  rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
                    dif_neg (by omega),if_neg (by omega)]
                have hgv1:gVal v=i+K:=by dsimp only[gVal];rw[ho1];dsimp only;exact congrArg (·+K) hf0
                by_cases hi0:i=0
                . right;right;right;right;right;right;right;right;left
                  have hgv2:gVal (next v)=M+2 * K - 1:=by
                    dsimp only[gVal];rw[ho2];dsimp only
                    rw[if_neg (show ¬ (next v).1.1 < nf+nm from h2c),if_neg (by omega),if_neg (by omega),if_neg (by omega),
                      if_pos (show (next v).1.1 - (nf+nm)=0 from hi0)]
                  refine ⟨by omega,by omega,hpL2,?_⟩;omega
                . right;right;right;right;right;right;right;left
                  have hgv2:gVal (next v)=M+K+nm+(nq - 1 - i):=by
                    dsimp only[gVal];rw[ho2];dsimp only
                    rw[if_neg (show ¬ (next v).1.1 < nf+nm from h2c),if_neg (by omega),if_neg (by omega),if_neg (by omega),
                      if_neg (show ¬ (next v).1.1 - (nf+nm)=0 from hi0)];rfl
                  refine ⟨i,hi,by omega,by omega,hpL2,?_⟩;omega
              . by_cases hpL3:v.2.1+1=ks'[v.1]
                . have hnp:(next v).2.1=0:=by rw[hnv,if_neg (by omega)]
                  have ho1:oldVert_of v=none:=by
                    dsimp only[oldVert_of];rw[dif_neg h1,dif_neg h2c,dif_neg (by omega),if_neg (by omega)]
                  have ho2:oldVert_of (next v)=none:=by
                    dsimp only[oldVert_of]
                    rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
                      dif_neg (by omega),if_neg (by omega)]
                  have hgv2:gVal (next v)=i:=by
                    dsimp only[gVal];rw[ho2];dsimp only
                    rw[if_neg (show ¬ (next v).1.1 < nf+nm from h2c),if_pos hnp];rfl
                  by_cases hi0:i=0
                  . right;right;right;right;right;right;right;right;right;right
                    have hgv1:gVal v=M+2 * K - 1:=by
                      dsimp only[gVal];rw[ho1];dsimp only
                      rw[if_neg h2c,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hi0]
                    refine ⟨by omega,by omega,hpL3,?_⟩;omega
                  . right;right;right;right;right;right;right;right;right;left
                    have hgv1:gVal v=M+K+nm+(nq - 1 - i):=by
                      dsimp only[gVal];rw[ho1];dsimp only
                      rw[if_neg h2c,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg hi0]
                    refine ⟨i,hi,by omega,by omega,hpL3,?_⟩;omega
                . left
                  have hp3:3<=v.2.1 ∧ v.2.1+2 < ks'[v.1]:=by omega
                  let u:Vert (ks_free++(ks_q++ks_m)):=
                    ⟨⟨nf+i,hc⟩,⟨v.2.1 - 2,by simp only[Fin.getElem_fin];omega⟩⟩
                  have ho1:oldVert_of v=some u:=by
                    dsimp only[oldVert_of,u];rw[dif_neg h1,dif_neg h2c,dif_pos hp3]
                  have ho2:oldVert_of (next v)=some (next u):=by
                    have hnp:(next v).2.1=v.2.1+1:=by rw[hnv,if_pos (by omega)]
                    by_cases hlast:v.2.1+3=ks'[v.1]
                    . dsimp only[oldVert_of]
                      rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
                        dif_neg (by omega),if_pos (by omega)]
                      congr 1;refine vert_ext (a:=_) (b:=_) (by dsimp only[u,next]) ?_
                      dsimp only[u,next];simp only[finRotate_val_eq,Fin.getElem_fin,hL_old]
                      rw[if_neg (by omega)]
                    . dsimp only[oldVert_of]
                      rw[dif_neg (show ¬ (next v).1.1 < nf from h1),dif_neg (show ¬ (next v).1.1 < nf+nm from h2c),
                        dif_pos (by omega)]
                      congr 1;refine vert_ext (a:=_) (b:=_) (by dsimp only[u,next]) ?_
                      dsimp only[u,next];simp only[finRotate_val_eq,Fin.getElem_fin,hL_old]
                      have hL_v:ks'[v.1.1]'v.1.2=ks_q[i]'hi+4:=hL_ks'
                      have hlt1:v.2.1+1 < ks'[v.1.1]'v.1.2:=by omega
                      have hlt2:v.2.1 - 2+1 < ks_q[i]'hi:=by omega
                      rw[if_pos hlt1,if_pos hlt2];omega
                  have hge:k<=(f u : ℕ):=by
                    by_contra hlt;push Not at hlt
                    rcases hlt_k_eq u hlt with ⟨_,_,heq⟩
                    have:=congrArg (fun x:Vert _=>x.2.1) heq
                    dsimp only[u] at this;omega
                  have hgv1:gVal v=(f u : ℕ)+K:=by dsimp only[gVal];rw[ho1]
                  have hgv2:gVal (next v)=(f (next u) : ℕ)+K:=by dsimp only[gVal];rw[ho2]
                  refine ⟨u,ho1,ho2,hge,?_⟩;omega
  refine ⟨h2q,f',?_,?_⟩
  . intro v₁ v₂ hdiff
    have hdiff':(gVal (next v₁) : ℤ) - gVal v₁=(gVal (next v₂) : ℤ) - gVal v₂:=by
      simp only[f',Equiv.ofBijective_apply,gFin] at hdiff;exact hdiff
    have h1:=harc v₁;have h2:=harc v₂
    rcases h1 with ⟨u₁,ho₁,_,hge₁,hd₁⟩| h1r
    . rcases h2 with ⟨u₂,ho₂,_,hge₂,hd₂⟩| h2r
      . have hu:u₁=u₂:=hf_inj (by linarith)
        subst hu;exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      . exfalso
        have ha:(∃ a b : ℕ,a < M ∧ b < M ∧ k<=a ∧ ((gVal (next v₁) : ℤ) - gVal v₁)=(b : ℤ) - a):=
          ⟨(f u₁ : ℕ),(f (next u₁) : ℕ),(f u₁).2,(f (next u₁)).2,hge₁,hd₁⟩
        rcases ha with ⟨a,b,haM,hbM,hge,hd⟩
        rcases h2r with ⟨j,hj,_,_,hd2⟩|⟨j,hj,_,_,hd2⟩|⟨j,hj,_,_,hd2⟩|
          ⟨i,hi,_,_,hd2⟩|⟨i,hi,_,_,hd2⟩|⟨i,hi,_,_,hd2⟩|
          ⟨i,hi,hpos,_,_,hd2⟩|⟨hnq,_,_,hd2⟩|⟨i,hi,hpos,_,_,hd2⟩|
          ⟨hnq,_,_,hd2⟩<;> omega
    . rcases h2 with ⟨u₂,ho₂,_,hge₂,hd₂⟩| h2r
      . exfalso
        have ha:(∃ a b : ℕ,a < M ∧ b < M ∧ k<=a ∧ ((gVal (next v₂) : ℤ) - gVal v₂)=(b : ℤ) - a):=
          ⟨(f u₂ : ℕ),(f (next u₂) : ℕ),(f u₂).2,(f (next u₂)).2,hge₂,hd₂⟩
        rcases ha with ⟨a,b,haM,hbM,hge,hd⟩
        rcases h1r with ⟨j,hj,_,_,hd1⟩|⟨j,hj,_,_,hd1⟩|⟨j,hj,_,_,hd1⟩|
          ⟨i,hi,_,_,hd1⟩|⟨i,hi,_,_,hd1⟩|⟨i,hi,_,_,hd1⟩|
          ⟨i,hi,hpos,_,_,hd1⟩|⟨hnq,_,_,hd1⟩|⟨i,hi,hpos,_,_,hd1⟩|
          ⟨hnq,_,_,hd1⟩<;> omega
      . have hres:=qW M K k nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          ((gVal (next v₁) : ℤ) - gVal v₁) rfl rfl h2k_le_M
          (Or.inr h1r) (Or.inr (by rw[hdiff'];exact h2r))
        rcases hres with ⟨a,b,haM,hbM,hge,hd⟩|⟨hceq,hpeq⟩
        . exfalso
          rcases h1r with ⟨j,hj,_,_,hd1⟩|⟨j,hj,_,_,hd1⟩|⟨j,hj,_,_,hd1⟩|
            ⟨i,hi,_,_,hd1⟩|⟨i,hi,_,_,hd1⟩|⟨i,hi,_,_,hd1⟩|
            ⟨i,hi,hpos,_,_,hd1⟩|⟨hnq,_,_,hd1⟩|⟨i,hi,hpos,_,_,hd1⟩|
            ⟨hnq,_,_,hd1⟩<;> omega
        . have hL_eq:ks'[v₁.1]=ks'[v₂.1]:=congrArg (fun c:Fin ks'.length=>ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by rcases hpeq with h |⟨h1p,h2p⟩|⟨h1p,h2p⟩<;> omega)
  . intro i
    have hi:i.1 < nq:=by simpa[nq] using i.2
    let cidx:Fin ks'.length:=⟨(ks_free++ks_m.map (·+2)).length+i.1,by have:=i.2;simp[ks'] at this ⊢;omega⟩
    have hc1:¬ (cidx.1 < nf):=by simp[cidx,nf];omega
    have hc2:¬ (cidx.1 < nf+nm):=by simp[cidx,nf,nm]
    have hL:ks'[cidx]=ks_q[i.1]'hi+4:=by
      have:=hks'_b2 cidx hc2
      have hsub:cidx.1 - (nf+nm)=i.1:=by simp[cidx,nf,nm]
      simpa[hsub] using this
    have hsub:cidx.1 - (nf+nm)=i.1:=by simp[cidx,nf,nm]
    constructor
    . change gVal ⟨cidx,⟨0,_⟩⟩=i.1
      have ho:oldVert_of ⟨cidx,⟨0,by omega⟩⟩=none:=by
        dsimp only[oldVert_of];rw[dif_neg hc1,dif_neg hc2,dif_neg (by omega),if_neg (by omega)]
      dsimp only[gVal];rw[ho];dsimp only;rw[if_neg hc2,if_pos rfl];exact hsub
    . change gVal ⟨cidx,⟨1,_⟩⟩=ks'.sum - 2 - i.1
      have ho:oldVert_of ⟨cidx,⟨1,by omega⟩⟩=none:=by
        dsimp only[oldVert_of];rw[dif_neg hc1,dif_neg hc2,dif_neg (by omega),if_neg (by omega)]
      dsimp only[gVal];rw[ho];dsimp only;rw[if_neg hc2,if_neg (by decide),if_pos rfl,hsub,hM']
lemma theorem_u_lengthen:∀ (N : ℕ) (ks_free ks_act es:List ℕ),
    es.sum<=N->
    es.length=ks_act.length->
    es.Pairwise (·>=·)->
    zt ks_free ks_act->
    zd (ks_free++List.zipWith (fun a e=>a+2 * e) ks_act es):=by
  intro N
  induction N with
  | zero=>
    intro ks_free ks_act es hsum hlen _ hU
    have hall0:∀ e ∈ es,e=0:=fun e he=>by
      have:=List.le_sum_of_mem he;omega
    have hzip:List.zipWith (fun a e=>a+2 * e) ks_act es=ks_act:=by
      apply List.ext_getElem (by simp[hlen])
      intro i hi1 hi2
      simp only[List.getElem_zipWith]
      have he0:es[i]'(by omega)=0:=hall0 _ (List.getElem_mem _)
      omega
    rw[hzip]
    exact kc hU
  | succ N ih=>
    intro ks_free ks_act es hsum hlen hsorted hU
    let es_pos:=es.takeWhile (· > 0)
    let es_zero:=es.dropWhile (· > 0)
    have he_split:es=es_pos++es_zero:=(List.takeWhile_append_dropWhile).symm
    have hzero_all:∀ e ∈ es_zero,e=0:=by
      intro e he
      cases hdw:es_zero with
      | nil=>simp[hdw] at he
      | cons z tl=>
        have hz0:z=0:=by
          have hnz:=ZG (fun x=>decide (x > 0)) es z tl hdw
          simp at hnz;exact hnz
        have hpw_dw:(z :: tl).Pairwise (·>=·):=by
          rw[← hdw];have:=hsorted;rw[he_split] at this
          exact (List.pairwise_append.mp this).2.1
        rw[hdw] at he
        rcases List.mem_cons.mp he with rfl | hmem
        . exact hz0
        . have:=(List.pairwise_cons.mp hpw_dw).1 e hmem;omega
    have hpos_all:∀ e ∈ es_pos,1<=e:=fun e he=>by
      have:=List.mem_takeWhile_imp he;simp at this;omega
    let p:=es_pos.length
    let ks_pos:=ks_act.take p
    let ks_zero:=ks_act.drop p
    have hks_split:ks_act=ks_pos++ks_zero:=(List.take_append_drop p ks_act).symm
    have hp_le:p<=ks_act.length:=by
      have:p<=es.length:=Zh _ _;omega
    have hU_pos:zt (ks_free++ks_zero) ks_pos:=by
      rw[hks_split] at hU;exact Z5 hU
    cases hpos_eq:es_pos with
    | nil=>
      have hzip:List.zipWith (fun a e=>a+2 * e) ks_act es=ks_act:=by
        apply List.ext_getElem (by simp[hlen])
        intro i hi1 hi2
        simp only[List.getElem_zipWith]
        have he0:es[i]'(by omega)=0:=by
          have:es=es_zero:=by rw[he_split,hpos_eq];rfl
          exact hzero_all _ (by rw[← this];exact List.getElem_mem _)
        omega
      rw[hzip];exact kc hU
    | cons _ _=>
      let es_q:=es_pos.takeWhile (·>=2)
      let es_m:=es_pos.dropWhile (·>=2)
      have hpos_split:es_pos=es_q++es_m:=(List.takeWhile_append_dropWhile).symm
      have hpw_pos:es_pos.Pairwise (·>=·):=by
        have:=hsorted;rw[he_split] at this
        exact (List.pairwise_append.mp this).1
      have hq_all:∀ e ∈ es_q,2<=e:=fun e he=>by
        have:=List.mem_takeWhile_imp he;simp at this;omega
      have hm_all:∀ e ∈ es_m,e=1:=by
        intro e he
        have hge1:1<=e:=hpos_all e (by rw[hpos_split];exact List.mem_append_right _ he)
        cases hdw:es_m with
        | nil=>simp[hdw] at he
        | cons z tl=>
          have hz_le1:z<=1:=by
            have hnz:=ZG (fun x=>decide (x>=2)) es_pos z tl hdw
            simp at hnz;omega
          have hpw_m:(z :: tl).Pairwise (·>=·):=by
            rw[← hdw];rw[hpos_split] at hpw_pos
            exact (List.pairwise_append.mp hpw_pos).2.1
          rw[hdw] at he
          rcases List.mem_cons.mp he with rfl | hmem
          . omega
          . have:=(List.pairwise_cons.mp hpw_m).1 e hmem;omega
      let q:=es_q.length
      let ks_q:=ks_pos.take q
      let ks_m:=ks_pos.drop q
      have hks_pos_split:ks_pos=ks_q++ks_m:=(List.take_append_drop q ks_pos).symm
      have hlen_pos:ks_pos.length=es_pos.length:=by simp[ks_pos,p,hp_le]
      have hlen_q:ks_q.length=es_q.length:=by
        have:q<=es_pos.length:=Zh _ _
        simp[ks_q,q];omega
      have hlen_m:ks_m.length=es_m.length:=by
        have:es_pos.length=es_q.length+es_m.length:=by
          rw[hpos_split,LL]
        simp[ks_m,q];omega
      have hU_next:zt ((ks_free++ks_zero)++ks_m.map (·+2)) (ks_q.map (·+4)):=by
        rw[hks_pos_split] at hU_pos;exact za1 hU_pos
      let es_q':=es_q.map (· - 2)
      have hlen_q':es_q'.length=(ks_q.map (·+4)).length:=by simp[es_q',hlen_q]
      have hpw_q':es_q'.Pairwise (·>=·):=by
        have hpw_q:es_q.Pairwise (·>=·):=by
          rw[hpos_split] at hpw_pos;exact (List.pairwise_append.mp hpw_pos).1
        exact List.Pairwise.map _ (fun {a b} hab=>by omega) hpw_q
      have hsum_q':es_q'.sum<=N:=by
        have hsum_pos:es_pos.sum<=es.sum:=by
          rw[he_split,List.sum_append];omega
        have hq_drop:es_q'.sum+2 * es_q.length=es_q.sum:=by
          have:∀ l:List ℕ,(∀ e ∈ l,2<=e)->(l.map (· - 2)).sum+2 * l.length=l.sum:=by
            intro l hl
            induction l with
            | nil=>simp
            | cons a tl ih=>
              have ha:=hl a List.mem_cons_self
              have:=ih (fun x hx=>hl x (List.mem_cons_of_mem _ hx))
              simp at this ⊢;omega
          exact this es_q hq_all
        have hpos_sum_eq:es_pos.sum=es_q.sum+es_m.sum:=by
          rw[hpos_split,List.sum_append]
        have hm_sum_eq:es_m.sum=es_m.length:=by
          have:∀ l:List ℕ,(∀ e ∈ l,e=1)->l.sum=l.length:=by
            intro l hl
            induction l with
            | nil=>simp
            | cons a tl ih=>
              have ha:=hl a List.mem_cons_self
              have:=ih (fun x hx=>hl x (List.mem_cons_of_mem _ hx))
              simp[ha,this];omega
          exact this es_m hm_all
        have hne_both:1<=es_q.length+es_m.length:=by
          have:es_pos.length=es_q.length+es_m.length:=by
            rw[hpos_split,LL]
          rw[hpos_eq] at this;simp at this;omega
        omega
      have hGDL_next:=ih ((ks_free++ks_zero)++ks_m.map (·+2)) (ks_q.map (·+4)) es_q'
        hsum_q' hlen_q' hpw_q' hU_next
      have hzip_q:List.zipWith (fun a e=>a+2 * e) (ks_q.map (·+4)) es_q'=
          List.zipWith (fun a e=>a+2 * e) ks_q es_q:=by
        apply List.ext_getElem (by simp[hlen_q,es_q'])
        intro i hi1 hi2
        have hiq:i < es_q.length:=by simp[es_q',hlen_q] at hi1;exact hi1
        simp only[List.getElem_zipWith,List.getElem_map,es_q']
        have:=hq_all _ (List.getElem_mem hiq)
        omega
      have hzip_m:List.zipWith (fun a e=>a+2 * e) ks_m es_m=ks_m.map (·+2):=by
        apply List.ext_getElem (by simp[hlen_m])
        intro i hi1 hi2
        have him:i < es_m.length:=by simp[hlen_m] at hi1;exact hi1
        simp only[List.getElem_zipWith,List.getElem_map]
        have:=hm_all _ (List.getElem_mem him)
        omega
      have hzip_z:List.zipWith (fun a e=>a+2 * e) ks_zero es_zero=ks_zero:=by
        have hlen_z:ks_zero.length=es_zero.length:=by
          have:es.length=es_pos.length+es_zero.length:=by rw[he_split,LL]
          simp[ks_zero,p];omega
        apply List.ext_getElem (by simp[hlen_z])
        intro i hi1 hi2
        have hiz:i < es_zero.length:=by simp[hlen_z] at hi1;exact hi1
        simp only[List.getElem_zipWith]
        have:=hzero_all _ (List.getElem_mem hiz)
        omega
      have hzip_all:List.zipWith (fun a e=>a+2 * e) ks_act es=
          List.zipWith (fun a e=>a+2 * e) ks_q es_q++ks_m.map (·+2)++ks_zero:=by
        conv_lhs=>rw[hks_split,he_split]
        rw[List.zipWith_append hlen_pos,hks_pos_split,hpos_split,
          List.zipWith_append hlen_q,hzip_m,hzip_z]
      have hperm:List.Perm
          (((ks_free++ks_zero)++ks_m.map (·+2))++
            List.zipWith (fun a e=>a+2 * e) (ks_q.map (·+4)) es_q')
          (ks_free++List.zipWith (fun a e=>a+2 * e) ks_act es):=by
        rw[hzip_q,hzip_all]
        simp only[List.append_assoc]
        apply List.Perm.append_left
        have h1:List.Perm (ks_zero++(ks_m.map (·+2)++List.zipWith (fun a e=>a+2 * e) ks_q es_q))
            ((ks_m.map (·+2)++List.zipWith (fun a e=>a+2 * e) ks_q es_q)++ks_zero):=
          List.perm_append_comm
        have h2:List.Perm (ks_m.map (·+2)++List.zipWith (fun a e=>a+2 * e) ks_q es_q)
            (List.zipWith (fun a e=>a+2 * e) ks_q es_q++ks_m.map (·+2)):=
          List.perm_append_comm
        simpa only [List.append_assoc] using h1.trans (h2.append_right ks_zero)
      exact hasCycleGDL_of_perm hperm hGDL_next
lemma hbase_4333:zd [4,3,3,3]:=hasCycleGDL_of_verifyTableBool [4,3,3,3] [[3,10,5,9],[0,11,2],[1,6,12],[4,7,8]] (by decide) (by decide)
lemma zej:zt [4,3,3] [5]:=zv [4,3,3] [5] [[1,10,6,12],[2,4,11],[8,9,14],[0,13,3,7,5]] (by decide) (by decide)
lemma zek:zt [4,3] [5,5]:=zv [4,3] [5,5] [[2,12,7,16],[3,9,10],[0,15,4,8,6],[1,14,11,13,5]] (by decide) (by decide)
lemma zel:zt [4] [5,5,5]:=zv [4] [5,5,5] [[6,9,13,14],[0,17,5,4,18],[1,16,10,7,12],[2,15,8,3,11]] (by decide) (by decide)
lemma hasCycleGDL_nil:zd []:=by
  let f:Vert [] ≃ Fin ([]:List ℕ).sum:=
    { toFun:=fun v=>Fin.elim0 v.1
      invFun:=fun i=>Fin.elim0 i
      left_inv:=fun v=>Fin.elim0 v.1
      right_inv:=fun i=>Fin.elim0 i}
  exact ⟨f,fun v=>Fin.elim0 v.1⟩
def Zi (x : ℕ):List ℕ->List ℕ
  | []=>[x]
  | y :: ys=>if y<=x then x :: y :: ys else y :: Zi x ys
def sortDesc:List ℕ->List ℕ
  | []=>[]
  | x :: xs=>Zi x (sortDesc xs)
lemma ZH (x : ℕ) (l:List ℕ):(Zi x l).Perm (x :: l):=by
  induction l with
  | nil=>simp[Zi]
  | cons y ys ih=>
    simp only[Zi]
    split_ifs
    . exact List.Perm.refl _
    . exact (ih.cons y).trans (List.Perm.swap x y ys)
lemma sortDesc_perm (l:List ℕ):(sortDesc l).Perm l:=by
  induction l with
  | nil=>simp[sortDesc]
  | cons x xs ih=>exact (ZH x (sortDesc xs)).trans (ih.cons x)
lemma ko (x : ℕ) {l:List ℕ} (hl:l.Pairwise (·>=·)) :
    (Zi x l).Pairwise (·>=·):=by
  induction l with
  | nil=>simp[Zi]
  | cons y ys ih=>
    simp only[Zi]
    rw[List.pairwise_cons] at hl
    split_ifs with h
    . rw[List.pairwise_cons]
      refine ⟨?_,List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      . exact h
      . exact le_trans (hl.1 z hz') h
    . rw[List.pairwise_cons]
      refine ⟨?_,ih hl.2⟩
      intro z hz
      have hz':z ∈ x :: ys:=(ZH x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      . omega
      . exact hl.1 z hzy
lemma sortDesc_pairwise (l:List ℕ):(sortDesc l).Pairwise (·>=·):=by
  induction l with
  | nil=>simp[sortDesc]
  | cons x xs ih=>exact ko x ih
lemma Qf (os:List ℕ) (hodd:∀ k ∈ os,5<=k ∧ k % 2=1) :
    List.zipWith (fun a e=>a+2 * e) (List.replicate os.length 5) (os.map (fun k=>(k - 5) / 2))=os:=by
  induction os with
  | nil=>simp
  | cons a tl ih=>
    have ha:=hodd a List.mem_cons_self
    have htl:∀ k ∈ tl,5<=k ∧ k % 2=1:=fun k hk=>hodd k (List.mem_cons_of_mem a hk)
    simp only[List.length_cons,List.replicate_succ,List.map_cons,List.zipWith_cons_cons]
    congr 1
    . omega
    . exact ih htl
lemma lengthen_odds5 {ks_free odds5:List ℕ}
    (hodd:∀ k ∈ odds5,5<=k ∧ k % 2=1)
    (hU:zt ks_free (List.replicate odds5.length 5)) :
    zd (ks_free++odds5):=by
  let os:=sortDesc odds5
  have hperm:os.Perm odds5:=sortDesc_perm odds5
  have hlen:os.length=odds5.length:=hperm.length_eq
  have hodd_os:∀ k ∈ os,5<=k ∧ k % 2=1:=fun k hk=>hodd k (hperm.subset hk)
  let es:=os.map (fun k=>(k - 5) / 2)
  have hpw:es.Pairwise (·>=·):=by
    have hpw0:os.Pairwise (·>=·):=sortDesc_pairwise odds5
    rw[List.pairwise_map]
    exact hpw0.imp (fun {a b} hab=>by omega)
  have hU':zt ks_free (List.replicate os.length 5):=by rwa[hlen]
  have hG:=theorem_u_lengthen es.sum ks_free (List.replicate os.length 5) es
    (le_refl _) (by simp[es]) hpw hU'
  rw[Qf os hodd_os] at hG
  exact hasCycleGDL_of_perm (List.Perm.append_left ks_free hperm) hG
structure APPiece where
  lo : ℕ
  hi : ℕ
  sl : ℤ
  off : ℤ
def APPiece.minVal (p:APPiece) : ℤ:=
  if 0<=p.sl then p.sl * (p.lo : ℤ)+p.off else p.sl * ((p.hi : ℤ) - 1)+p.off
def APPiece.maxVal (p:APPiece) : ℤ:=
  if 0<=p.sl then p.sl * ((p.hi : ℤ) - 1)+p.off else p.sl * (p.lo : ℤ)+p.off
def APPiece.mem (p:APPiece) (d : ℤ):Prop:=
  ∃ j : ℕ,p.lo<=j ∧ j < p.hi ∧ d=p.sl * (j : ℤ)+p.off
def APPiece.separated (p q:APPiece):Prop:=
  (p.maxVal < q.minVal) ∨
  (q.maxVal < p.minVal) ∨
  (2 ∣ p.sl ∧ 2 ∣ q.sl ∧ p.off % 2 ≠ q.off % 2) ∨
  (3 ∣ p.sl ∧ 3 ∣ q.sl ∧ p.off % 3 ≠ q.off % 3)
def APPiece.absGe (p:APPiece) (h : ℕ):Prop:=
  ((h : ℤ)<=p.minVal ∧ 1<=p.minVal) ∨ (p.maxVal<=-(h : ℤ) ∧ p.maxVal<=-1)
def APPiece.injectiveOn (p:APPiece):Prop:=
  p.sl ≠ 0 ∨ p.hi<=p.lo+1
lemma APPiece.bounds_of_mem {p:APPiece} {d : ℤ} (h:p.mem d) :
    p.minVal<=d ∧ d<=p.maxVal:=by
  rcases h with ⟨j,hlo,hhi,rfl⟩
  simp only[APPiece.minVal,APPiece.maxVal]
  split_ifs with hsl
  . constructor <;> nlinarith
  . constructor <;> nlinarith
lemma APPiece.disjoint_of_separated {p q:APPiece} (hsep:p.separated q)
    { d : ℤ} (hp:p.mem d) (hq:q.mem d):False:=by
  have hb1:=p.bounds_of_mem hp
  have hb2:=q.bounds_of_mem hq
  rcases hsep with hlt | hgt |⟨⟨a,ha⟩,⟨b,hb⟩,hmod⟩|⟨⟨a,ha⟩,⟨b,hb⟩,hmod⟩
  . omega
  . omega
  . rcases hp with ⟨j1,_,_,hd1⟩;rcases hq with ⟨j2,_,_,hd2⟩
    rw[ha] at hd1;rw[hb] at hd2
    have hm1:(2 * a * (j1 : ℤ)) % 2=0:=by rw[mul_assoc];exact Int.mul_emod_right 2 _
    have hm2:(2 * b * (j2 : ℤ)) % 2=0:=by rw[mul_assoc];exact Int.mul_emod_right 2 _
    omega
  . rcases hp with ⟨j1,_,_,hd1⟩;rcases hq with ⟨j2,_,_,hd2⟩
    rw[ha] at hd1;rw[hb] at hd2
    have hm1:(3 * a * (j1 : ℤ)) % 3=0:=by rw[mul_assoc];exact Int.mul_emod_right 3 _
    have hm2:(3 * b * (j2 : ℤ)) % 3=0:=by rw[mul_assoc];exact Int.mul_emod_right 3 _
    omega
lemma APPiece.abs_ge_of_absGe {p:APPiece} {h : ℕ} (ha:p.absGe h)
    { d : ℤ} (hp:p.mem d):(h : ℤ)<=|d| ∧ d ≠ 0:=by
  have hb:=p.bounds_of_mem hp
  rcases ha with ⟨h1,h2⟩|⟨h1,h2⟩
  . constructor
    . rw[abs_of_nonneg (by omega)];omega
    . omega
  . constructor
    . rw[abs_of_neg (by omega)];omega
    . omega
lemma APPiece.index_eq_of_eval_eq {p:APPiece} (hinj:p.injectiveOn)
    { j1 j2 : ℕ} (h1lo:p.lo<=j1) (h1hi:j1 < p.hi)
    (h2lo:p.lo<=j2) (h2hi:j2 < p.hi)
    (heq:p.sl * (j1 : ℤ)+p.off=p.sl * (j2 : ℤ)+p.off):j1=j2:=by
  rcases hinj with hsl | hsing
  . have:p.sl * (j1 : ℤ)=p.sl * (j2 : ℤ):=by omega
    have hjeq:(j1 : ℤ)=(j2 : ℤ):=mul_left_cancel₀ hsl this
    omega
  . omega
def ZI (p j : ℕ) : ℕ:=
  let h:=p / 2
  if j < h then 2 * j+1 else 2 * (j - h)
lemma zir {p j : ℕ} (hj:j < p):ZI p j < p:=by
  simp only[ZI];split_ifs <;> omega
lemma zez {p j1 j2 : ℕ}
    (heq:ZI p j1=ZI p j2):j1=j2:=by
  simp only[ZI] at heq;split_ifs at heq <;> omega
def zA (p j : ℕ) : ℕ:=
  let m:=p / 2
  let c:=m / 2+1
  if j < c then 2 * j+(m - 1)
  else if j < m then 2 * j - (m+1)
  else if j < p - c then 2 * j+2 - m
  else 2 * j+2 - 3 * m
lemma Zw {p j : ℕ} (_hp:8<=p) (hmod:p % 6=2) (hj:j < p) :
    zA p j < p:=by
  simp only[zA];split_ifs <;> omega
lemma Z8 {p j1 j2 : ℕ} (hp:8<=p) (hmod:p % 6=2)
    (h1:j1 < p) (h2:j2 < p) (heq:zA p j1=zA p j2):j1=j2:=by
  let m:=p / 2
  let c:=m / 2+1
  have hm2:p=2 * m:=by omega
  have hcm:m+1<=2 * c:=by omega
  have hpc:3 * m<=2 * (p - c)+2:=by omega
  have heq':(if j1 < c then 2 * j1+(m - 1)
               else if j1 < m then 2 * j1 - (m+1)
               else if j1 < p - c then 2 * j1+2 - m
               else 2 * j1+2 - 3 * m)=
              (if j2 < c then 2 * j2+(m - 1)
               else if j2 < m then 2 * j2 - (m+1)
               else if j2 < p - c then 2 * j2+2 - m
               else 2 * j2+2 - 3 * m):=heq
  split_ifs at heq' <;> omega
def zV (p j : ℕ) : ℕ:=
  if j < p - 1 then zA (p - 1) j else p - 1
lemma zbm {p j : ℕ} (hp:9<=p) (hmod:p % 6=3) (hj:j < p) :
    zV p j < p:=by
  simp only[zV]
  split_ifs with h
  . have:=Zw (p:=p - 1) (by omega) (by omega) h;omega
  . omega
lemma za4 {p j1 j2 : ℕ} (hp:9<=p) (hmod:p % 6=3)
    (h1:j1 < p) (h2:j2 < p) (heq:zV p j1=zV p j2):j1=j2:=by
  simp only[zV] at heq
  by_cases ha:j1 < p - 1 <;> by_cases hb:j2 < p - 1
  . rw[if_pos ha,if_pos hb] at heq
    exact Z8 (p:=p - 1) (by omega) (by omega) ha hb heq
  . rw[if_pos ha,if_neg hb] at heq
    have:=Zw (p:=p - 1) (by omega) (by omega) ha;omega
  . rw[if_neg ha,if_pos hb] at heq
    have:=Zw (p:=p - 1) (by omega) (by omega) hb;omega
  . omega
def zl (p j : ℕ) : ℕ:=
  if p % 6=2 then zA p j
  else if p % 6=3 then zV p j
  else ZI p j
lemma zx {p j : ℕ} (hp2:p % 6=2->8<=p)
    (hp3:p % 6=3->9<=p) (hj:j < p):zl p j < p:=by
  simp only[zl]
  split_ifs with h2 h3
  . exact Zw (hp2 h2) h2 hj
  . exact zbm (hp3 h3) h3 hj
  . exact zir hj
lemma zW {p j1 j2 : ℕ} (hp2:p % 6=2->8<=p)
    (hp3:p % 6=3->9<=p) (h1:j1 < p) (h2:j2 < p)
    (heq:zl p j1=zl p j2):j1=j2:=by
  simp only[zl] at heq
  split_ifs at heq with h2m h3m
  . exact Z8 (hp2 h2m) h2m h1 h2 heq
  . exact za4 (hp3 h3m) h3m h1 h2 heq
  . exact zez heq
def zC (p : ℕ) (s:Fin 4) (j : ℕ) : ℕ:=
  match s.1 with
  | 0=>zl p j
  | 1=>p - 1 - zl p j
  | 2=>zl p (p - 1 - j)
  | _=>p - 1 - zl p (p - 1 - j)
lemma Zx {p j : ℕ} (s:Fin 4) (hp2:p % 6=2->8<=p)
    (hp3:p % 6=3->9<=p) (hj:j < p):zC p s j < p:=by
  have hlt1:=zx hp2 hp3 hj
  have hlt2:=zx hp2 hp3 (j:=p - 1 - j) (by omega)
  rcases s with ⟨sv,hsv⟩
  match sv with
  | 0=>exact hlt1
  | 1=>simp only[zC];omega
  | 2=>exact hlt2
  | 3=>simp only[zC];omega
  | n+4=>omega
lemma ZJ {p j1 j2 : ℕ} (s:Fin 4) (hp2:p % 6=2->8<=p)
    (hp3:p % 6=3->9<=p) (h1:j1 < p) (h2:j2 < p)
    (heq:zC p s j1=zC p s j2):j1=j2:=by
  have hlt1:=zx hp2 hp3 h1
  have hlt2:=zx hp2 hp3 h2
  have hlt1':=zx hp2 hp3 (j:=p - 1 - j1) (by omega)
  have hlt2':=zx hp2 hp3 (j:=p - 1 - j2) (by omega)
  rcases s with ⟨sv,hsv⟩
  match sv with
  | 0=>exact zW hp2 hp3 h1 h2 heq
  | 1=>simp only[zC] at heq;exact zW hp2 hp3 h1 h2 (by omega)
  | 2=>
    simp only[zC] at heq
    have:=zW hp2 hp3 (j1:=p - 1 - j1) (j2:=p - 1 - j2) (by omega) (by omega) heq
    omega
  | 3=>
    simp only[zC] at heq
    have:=zW hp2 hp3 (j1:=p - 1 - j1) (j2:=p - 1 - j2) (by omega) (by omega) (by omega)
    omega
  | n+4=>omega
def bandMap (p : ℕ) (md:Fin 3) (s:Fin 4) (j : ℕ) : ℕ:=
  match md.1 with
  | 0=>j
  | 1=>p - 1 - j
  | _=>zC p s j
lemma bandMap_lt {p j : ℕ} (md:Fin 3) (s:Fin 4) (hp2:p % 6=2->8<=p)
    (hp3:p % 6=3->9<=p) (hj:j < p):bandMap p md s j < p:=by
  rcases md with ⟨mv,hmv⟩
  match mv with
  | 0=>exact hj
  | 1=>simp only[bandMap];omega
  | 2=>exact Zx s hp2 hp3 hj
  | n+3=>omega
lemma bandMap_inj {p j1 j2 : ℕ} (md:Fin 3) (s:Fin 4) (hp2:p % 6=2->8<=p)
    (hp3:p % 6=3->9<=p) (h1:j1 < p) (h2:j2 < p)
    (heq:bandMap p md s j1=bandMap p md s j2):j1=j2:=by
  rcases md with ⟨mv,hmv⟩
  match mv with
  | 0=>exact heq
  | 1=>simp only[bandMap] at heq;omega
  | 2=>exact ZJ s hp2 hp3 h1 h2 heq
  | n+3=>omega
def zw (p L Mm1 : ℕ) (isLast m1End:Bool) (md:Fin 3) (s:Fin 4) (j : ℕ) : ℕ:=
  if !isLast then L+bandMap p md s j
  else match md.1 with
  | 2=>
    let v:=zC p s j
    if v=p - 1 then Mm1 else L+v
  | 0=>
    if m1End then (if j=p - 1 then Mm1 else L+j)
    else (if j=0 then Mm1 else L+(j - 1))
  | _=>
    if m1End then (if j=p - 1 then Mm1 else L+(p - 2 - j))
    else (if j=0 then Mm1 else L+(p - 1 - j))
lemma Qg {p L Mm1 j : ℕ} {isLast m1End:Bool} {md:Fin 3} {s:Fin 4}
    (hp2:p % 6=2->8<=p) (hp3:p % 6=3->9<=p) (hj:j < p) :
    (isLast=false ∧ L<=zw p L Mm1 isLast m1End md s j ∧ zw p L Mm1 isLast m1End md s j < L+p) ∨
    (isLast=true ∧ ((L<=zw p L Mm1 isLast m1End md s j ∧ zw p L Mm1 isLast m1End md s j < L+p - 1) ∨
                      zw p L Mm1 isLast m1End md s j=Mm1)):=by
  cases isLast with
  | false=>
    left
    have hlt:=bandMap_lt md s hp2 hp3 hj
    simp only[zw,Bool.not_false,↓reduceIte]
    exact ⟨trivial,by omega,by omega⟩
  | true=>
    right;refine ⟨rfl,?_⟩
    rcases md with ⟨mv,hmv⟩
    match mv with
    | 0=>
      simp only[zw,Bool.not_true,BF,↓reduceIte]
      cases m1End <;> split_ifs <;> omega
    | 1=>
      simp only[zw,Bool.not_true,BF,↓reduceIte]
      cases m1End <;> split_ifs <;> omega
    | 2=>
      have hlt:=Zx s hp2 hp3 hj
      simp only[zw,Bool.not_true,BF,↓reduceIte]
      split_ifs <;> omega
    | n+3=>omega
lemma zis {p L Mm1 j1 j2 : ℕ} {isLast m1End:Bool} {md:Fin 3} {s:Fin 4}
    (hp2:p % 6=2->8<=p) (hp3:p % 6=3->9<=p)
    (hMm1:L+p - 1<=Mm1)
    (h1:j1 < p) (h2:j2 < p)
    (heq:zw p L Mm1 isLast m1End md s j1=zw p L Mm1 isLast m1End md s j2) :
    j1=j2:=by
  cases isLast with
  | false=>
    simp only[zw,Bool.not_false,↓reduceIte] at heq
    exact bandMap_inj md s hp2 hp3 h1 h2 (by omega)
  | true=>
    rcases md with ⟨mv,hmv⟩
    match mv with
    | 0=>
      simp only[zw,Bool.not_true,BF,↓reduceIte] at heq
      cases m1End <;> split_ifs at heq <;> omega
    | 1=>
      simp only[zw,Bool.not_true,BF,↓reduceIte] at heq
      cases m1End <;> split_ifs at heq <;> omega
    | 2=>
      have hlt1:=Zx s hp2 hp3 h1
      have hlt2:=Zx s hp2 hp3 h2
      simp only[zw,Bool.not_true,BF,↓reduceIte] at heq
      split_ifs at heq with ha hb
      . exact ZJ s hp2 hp3 h1 h2 (by omega)
      . omega
      . omega
      . exact ZJ s hp2 hp3 h1 h2 (by omega)
    | n+3=>omega
lemma inj_of_tag {α β γ : Type*} (f : α->β) (tag : α->γ) (reg : β->γ)
    (hreg:∀ a,reg (f a)=tag a)
    (hloc:∀ a₁ a₂,tag a₁=tag a₂->f a₁=f a₂->a₁=a₂) :
    Function.Injective f:=fun a₁ a₂ h=>
  hloc a₁ a₂ (by rw[← hreg a₁,← hreg a₂,h]) h
lemma pair_idx_eq_of_pairwise_separated {α : Type*} {l:List (α × APPiece)}
    (hpw:(l.map Prod.snd).Pairwise APPiece.separated)
    { i j:Fin l.length} {d : ℤ}
    (hi:(l[i]).2.mem d) (hj:(l[j]).2.mem d):i=j:=by
  have hpw':=List.pairwise_iff_getElem.mp hpw
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  . exact APPiece.disjoint_of_separated (by simpa using hpw' i.1 j.1 (by simp) (by simp) hlt) hi hj
  . exact APPiece.disjoint_of_separated (by simpa using hpw' j.1 i.1 (by simp) (by simp) hgt) hj hi
def Zp (M p1 : ℕ) (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ->ℕ) (kind:Fin 13) (j : ℕ) : ℤ:=
  match kind.1 with
  | 0=>((M - 2 - j : ℕ) : ℤ) - (j : ℤ)
  | 1=>(x1 j : ℤ) - ((M - 2 - j : ℕ) : ℤ)
  | 2=>(y1 j : ℤ) - (x1 j : ℤ)
  | 3=>(z1 j : ℤ) - (y1 j : ℤ)
  | 4=>(j : ℤ) - (z1 j : ℤ)
  | 5=>((M - 2 - (p1+j) : ℕ) : ℤ) - ((p1+j : ℕ) : ℤ)
  | 6=>(x2 j : ℤ) - ((M - 2 - (p1+j) : ℕ) : ℤ)
  | 7=>(y2 j : ℤ) - (x2 j : ℤ)
  | 8=>(z2 j : ℤ) - (y2 j : ℤ)
  | 9=>((p1+j : ℕ) : ℤ) - (z2 j : ℤ)
  | 10=>(y3 j : ℤ) - (x3 j : ℤ)
  | 11=>(z3 j : ℤ) - (y3 j : ℤ)
  | _=>(x3 j : ℤ) - (z3 j : ℤ)
set_option maxHeartbeats 800000 in
lemma ke
    { ks_H:List ℕ} (hG:zd ks_H)
    (a p1 p2 L_H : ℕ)
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ->ℕ)
    (hLH_lo:p1+p2<=L_H)
    (hLH_hi:L_H+ks_H.sum+(p1+p2)+1<=3 * a+5 * (p1+p2)+ks_H.sum)
    (reg : ℕ->Fin 12)
    (hreg_bot:∀ i < p1+p2,reg i=0)
    (hreg_top:∀ i < p1+p2,reg (3 * a+5 * (p1+p2)+ks_H.sum - 2 - i)=1)
    (hreg_H:∀ u < ks_H.sum,reg (L_H+u)=2)
    (hx1_lt:∀ j < p1,x1 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hx1_reg:∀ j < p1,reg (x1 j)=3)
    (hx1_inj:∀ j1 < p1,∀ j2 < p1,x1 j1=x1 j2->j1=j2)
    (hy1_lt:∀ j < p1,y1 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hy1_reg:∀ j < p1,reg (y1 j)=4)
    (hy1_inj:∀ j1 < p1,∀ j2 < p1,y1 j1=y1 j2->j1=j2)
    (hz1_lt:∀ j < p1,z1 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hz1_reg:∀ j < p1,reg (z1 j)=5)
    (hz1_inj:∀ j1 < p1,∀ j2 < p1,z1 j1=z1 j2->j1=j2)
    (hx2_lt:∀ j < p2,x2 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hx2_reg:∀ j < p2,reg (x2 j)=6)
    (hx2_inj:∀ j1 < p2,∀ j2 < p2,x2 j1=x2 j2->j1=j2)
    (hy2_lt:∀ j < p2,y2 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hy2_reg:∀ j < p2,reg (y2 j)=7)
    (hy2_inj:∀ j1 < p2,∀ j2 < p2,y2 j1=y2 j2->j1=j2)
    (hz2_lt:∀ j < p2,z2 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hz2_reg:∀ j < p2,reg (z2 j)=8)
    (hz2_inj:∀ j1 < p2,∀ j2 < p2,z2 j1=z2 j2->j1=j2)
    (hx3_lt:∀ j < a,x3 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hx3_reg:∀ j < a,reg (x3 j)=9)
    (hx3_inj:∀ j1 < a,∀ j2 < a,x3 j1=x3 j2->j1=j2)
    (hy3_lt:∀ j < a,y3 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hy3_reg:∀ j < a,reg (y3 j)=10)
    (hy3_inj:∀ j1 < a,∀ j2 < a,y3 j1=y3 j2->j1=j2)
    (hz3_lt:∀ j < a,z3 j < 3 * a+5 * (p1+p2)+ks_H.sum) (hz3_reg:∀ j < a,reg (z3 j)=11)
    (hz3_inj:∀ j1 < a,∀ j2 < a,z3 j1=z3 j2->j1=j2)
    (pcs:List (Fin 13 × APPiece))
    (hpcs_sep:(pcs.map Prod.snd).Pairwise APPiece.separated)
    (hpcs_abs:∀ kp ∈ pcs,kp.2.absGe ks_H.sum)
    (hpcs_inj:∀ kp ∈ pcs,kp.2.injectiveOn)
    (hcov:∀ (kind:Fin 13) (j : ℕ),
      (kind.1 < 5->j < p1)->(5<=kind.1->kind.1 < 10->j < p2)->(10<=kind.1->j < a)->
      ∃ idx:Fin pcs.length,
        (pcs[idx]).1=kind ∧ (pcs[idx]).2.lo<=j ∧ j < (pcs[idx]).2.hi ∧
        Zp (3 * a+5 * (p1+p2)+ks_H.sum) p1 x1 y1 z1 x2 y2 z2 x3 y3 z3 kind j=
          (pcs[idx]).2.sl * (j : ℤ)+(pcs[idx]).2.off) :
    zt (ks_H++List.replicate a 3) (List.replicate (p1+p2) 5):=by
  rcases hG with ⟨fH,hfH_inj⟩
  let h:=ks_H.sum;let b:=p1+p2;let M:=3 * a+5 * b+h;let nH:=ks_H.length
  let ks':=(ks_H++List.replicate a 3)++List.replicate b 5
  have hsum':ks'.sum=M:=by simp only[ks',M,h,b,List.sum_append,List.sum_replicate,smul_eq_mul];omega
  have hks'_H:∀ (c:Fin ks'.length) (hc:c.1 < nH),ks'[c]=ks_H[c.1]'hc:=fun c hc=>by
    simp only[Fin.getElem_fin,ks'];rw[List.getElem_append_left (by simp;omega),List.getElem_append_left hc]
  have hks'_3:∀ (c:Fin ks'.length) (h1:¬ c.1 < nH) (h2:c.1 < nH+a),ks'[c]=3:=fun c h1 h2=>by
    simp only[Fin.getElem_fin,ks'];rw[List.getElem_append_left (by simp;omega),List.getElem_append_right (by dsimp only[nH] at h1;omega),List.getElem_replicate]
  have hks'_5:∀ (c:Fin ks'.length) (h2:¬ c.1 < nH+a),ks'[c]=5:=fun c h2=>by
    simp only[Fin.getElem_fin,ks'];rw[List.getElem_append_right (by simp;omega),List.getElem_replicate]
  let gVal:Vert ks'->ℕ:=fun v=>
    if h1:v.1.1 < nH then
      L_H+(fH ⟨⟨v.1.1,h1⟩,⟨v.2.1,by have hv:=v.2.2;have hL:=hks'_H v.1 h1;simp only[Fin.getElem_fin] at hv hL ⊢;omega⟩⟩: ℕ)
    else if v.1.1 < nH+a then
      let j:=v.1.1 - nH
      if v.2.1=0 then x3 j else if v.2.1=1 then y3 j else z3 j
    else
      let i:=v.1.1 - (nH+a)
      if v.2.1=0 then i else if v.2.1=1 then M - 2 - i
      else if i < p1 then (if v.2.1=2 then x1 i else if v.2.1=3 then y1 i else z1 i)
      else (if v.2.1=2 then x2 (i - p1) else if v.2.1=3 then y2 (i - p1) else z2 (i - p1))
  let vTag:Vert ks'->Fin 12:=fun v=>
    if v.1.1 < nH then 2
    else if v.1.1 < nH+a then (if v.2.1=0 then 9 else if v.2.1=1 then 10 else 11)
    else if v.2.1=0 then 0 else if v.2.1=1 then 1
    else if v.1.1 - (nH+a) < p1 then (if v.2.1=2 then 3 else if v.2.1=3 then 4 else 5)
    else (if v.2.1=2 then 6 else if v.2.1=3 then 7 else 8)
  have hgVal_lt:∀ v:Vert ks',gVal v < M:=by
    intro v;have hv1:=v.1.2;simp only[ks',LL,List.length_replicate] at hv1;dsimp only[gVal]
    by_cases h1:v.1.1 < nH
    . rw[dif_pos h1];exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fH _).2 L_H) (by omega)
    . rw[dif_neg h1];by_cases h2:v.1.1 < nH+a
      . rw[if_pos h2];split_ifs
        . exact hx3_lt _ (by omega)
        . exact hy3_lt _ (by omega)
        . exact hz3_lt _ (by omega)
      . rw[if_neg h2];by_cases p0:v.2.1=0
        . rw[if_pos p0];omega
        . rw[if_neg p0];by_cases p1':v.2.1=1
          . rw[if_pos p1'];omega
          . rw[if_neg p1'];by_cases hp:v.1.1 - (nH+a) < p1
            . rw[if_pos hp];split_ifs
              . exact hx1_lt _ hp
              . exact hy1_lt _ hp
              . exact hz1_lt _ hp
            . rw[if_neg hp];split_ifs
              . exact hx2_lt _ (by omega)
              . exact hy2_lt _ (by omega)
              . exact hz2_lt _ (by omega)
  have hreg_eq:∀ v:Vert ks',reg (gVal v)=vTag v:=by
    intro v;have hv1:=v.1.2;simp only[ks',LL,List.length_replicate] at hv1;dsimp only[gVal,vTag]
    by_cases h1:v.1.1 < nH
    . rw[dif_pos h1,if_pos h1];exact hreg_H _ (fH _).2
    . rw[dif_neg h1,if_neg h1]
      by_cases h2:v.1.1 < nH+a
      . rw[if_pos h2,if_pos h2];split_ifs
        . exact hx3_reg _ (by omega)
        . exact hy3_reg _ (by omega)
        . exact hz3_reg _ (by omega)
      . rw[if_neg h2,if_neg h2]
        by_cases p0:v.2.1=0
        . rw[if_pos p0,if_pos p0];exact hreg_bot _ (by omega)
        . rw[if_neg p0,if_neg p0];by_cases p1':v.2.1=1
          . rw[if_pos p1',if_pos p1'];exact hreg_top _ (by omega)
          . rw[if_neg p1',if_neg p1'];by_cases hp:v.1.1 - (nH+a) < p1
            . rw[if_pos hp,if_pos hp];split_ifs
              . exact hx1_reg _ hp
              . exact hy1_reg _ hp
              . exact hz1_reg _ hp
            . rw[if_neg hp,if_neg hp];split_ifs
              . exact hx2_reg _ (by omega)
              . exact hy2_reg _ (by omega)
              . exact hz2_reg _ (by omega)
  have hgVal_inj:Function.Injective gVal:=by
    refine inj_of_tag gVal vTag reg hreg_eq ?_
    intro v₁ v₂ htag heq
    have hv1:=v₁.1.2;have hv2:=v₂.1.2;simp only[ks',LL,List.length_replicate] at hv1 hv2
    have hp1v:=v₁.2.2;have hp2v:=v₂.2.2
    dsimp only[vTag] at htag;dsimp only[gVal] at heq
    by_cases h1:v₁.1.1 < nH <;> by_cases k1:v₂.1.1 < nH
    . rw[dif_pos h1,dif_pos k1] at heq
      let u₁ : Vert ks_H:=⟨⟨v₁.1.1,h1⟩,⟨v₁.2.1,by have hL:=hks'_H v₁.1 h1;simp only[Fin.getElem_fin] at hp1v hL ⊢;omega⟩⟩
      let u₂ : Vert ks_H:=⟨⟨v₂.1.1,k1⟩,⟨v₂.2.1,by have hL:=hks'_H v₂.1 k1;simp only[Fin.getElem_fin] at hp2v hL ⊢;omega⟩⟩
      change L_H+(fH u₁ : ℕ)=L_H+(fH u₂ : ℕ) at heq
      have hu:u₁=u₂:=fH.injective (Fin.ext (by omega))
      exact vert_ext (congrArg (fun x=>x.1.1) hu) (congrArg (fun x=>x.2.1) hu)
    . rw[if_pos h1,if_neg k1] at htag;split_ifs at htag <;> exact absurd htag (by decide)
    . rw[if_neg h1,if_pos k1] at htag;split_ifs at htag <;> exact absurd htag (by decide)
    . rw[dif_neg h1,dif_neg k1] at heq;rw[if_neg h1,if_neg k1] at htag
      by_cases h2:v₁.1.1 < nH+a <;> by_cases k2:v₂.1.1 < nH+a
      . rw[if_pos h2,if_pos k2] at heq htag
        have hl1:=hks'_3 v₁.1 h1 h2;have hl2:=hks'_3 v₂.1 k1 k2;simp only[Fin.getElem_fin] at hp1v hp2v hl1 hl2
        split_ifs at heq htag <;> try exact absurd htag (by decide)
        . have:=hx3_inj _ (by omega) _ (by omega) heq;exact vert_ext (by omega) (by omega)
        . have:=hy3_inj _ (by omega) _ (by omega) heq;exact vert_ext (by omega) (by omega)
        . have:=hz3_inj _ (by omega) _ (by omega) heq;exact vert_ext (by omega) (by omega)
      . rw[if_pos h2,if_neg k2] at htag;split_ifs at htag <;> exact absurd htag (by decide)
      . rw[if_neg h2,if_pos k2] at htag;split_ifs at htag <;> exact absurd htag (by decide)
      . rw[if_neg h2,if_neg k2] at heq htag
        have hl1:=hks'_5 v₁.1 h2;have hl2:=hks'_5 v₂.1 k2;simp only[Fin.getElem_fin] at hp1v hp2v hl1 hl2
        by_cases p01:v₁.2.1=0 <;> by_cases p02:v₂.2.1=0
        . rw[if_pos p01,if_pos p02] at heq;exact vert_ext (by omega) (by omega)
        . rw[if_pos p01,if_neg p02] at htag;split_ifs at htag <;> exact absurd htag (by decide)
        . rw[if_neg p01,if_pos p02] at htag;split_ifs at htag <;> exact absurd htag (by decide)
        . rw[if_neg p01,if_neg p02] at heq htag
          by_cases p11:v₁.2.1=1 <;> by_cases p12:v₂.2.1=1
          . rw[if_pos p11,if_pos p12] at heq;exact vert_ext (by omega) (by omega)
          . rw[if_pos p11,if_neg p12] at htag;split_ifs at htag <;> exact absurd htag (by decide)
          . rw[if_neg p11,if_pos p12] at htag;split_ifs at htag <;> exact absurd htag (by decide)
          . rw[if_neg p11,if_neg p12] at heq htag
            by_cases f1:v₁.1.1 - (nH+a) < p1 <;> by_cases f2:v₂.1.1 - (nH+a) < p1
            . rw[if_pos f1,if_pos f2] at heq htag;split_ifs at heq htag <;> try exact absurd htag (by decide)
              . have:=hx1_inj _ f1 _ f2 heq;exact vert_ext (by omega) (by omega)
              . have:=hy1_inj _ f1 _ f2 heq;exact vert_ext (by omega) (by omega)
              . have:=hz1_inj _ f1 _ f2 heq;exact vert_ext (by omega) (by omega)
            . rw[if_pos f1,if_neg f2] at htag;split_ifs at htag <;> exact absurd htag (by decide)
            . rw[if_neg f1,if_pos f2] at htag;split_ifs at htag <;> exact absurd htag (by decide)
            . rw[if_neg f1,if_neg f2] at heq htag;split_ifs at heq htag <;> try exact absurd htag (by decide)
              . have:=hx2_inj _ (by omega) _ (by omega) heq;exact vert_ext (by omega) (by omega)
              . have:=hy2_inj _ (by omega) _ (by omega) heq;exact vert_ext (by omega) (by omega)
              . have:=hz2_inj _ (by omega) _ (by omega) heq;exact vert_ext (by omega) (by omega)
  let gFin:Vert ks'->Fin ks'.sum:=fun v=>⟨gVal v,by rw[hsum'];exact hgVal_lt v⟩
  let f':Vert ks' ≃ Fin ks'.sum:=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr
      ⟨fun _ _ h=>hgVal_inj (congrArg Fin.val h),by rw[card_vert_eq_sum,Fintype.card_fin]⟩)
  have harc:∀ v:Vert ks',
      (∃ u:Vert ks_H,v.1.1=u.1.1 ∧ v.2.1=u.2.1 ∧
        ((gVal (next v) : ℤ) - gVal v)=((fH (next u) : ℕ) : ℤ) - (fH u : ℕ)) ∨
      (∃ (kind:Fin 13) (j : ℕ),
        (kind.1 < 5->j < p1 ∧ v.1.1=nH+a+j ∧ v.2.1=kind.1) ∧
        (5<=kind.1->kind.1 < 10->j < p2 ∧ v.1.1=nH+a+p1+j ∧ v.2.1=kind.1 - 5) ∧
        (10<=kind.1->j < a ∧ v.1.1=nH+j ∧ v.2.1=kind.1 - 10) ∧
        ((gVal (next v) : ℤ) - gVal v)=Zp M p1 x1 y1 z1 x2 y2 z2 x3 y3 z3 kind j):=by
    intro v;have hv1:=v.1.2;have hv2:=v.2.2;simp only[ks',LL,List.length_replicate] at hv1
    have hnv:(next v).2.1=if v.2.1+1 < ks'[v.1] then v.2.1+1 else 0:=finRotate_val_eq _ v.2
    by_cases h1:v.1.1 < nH
    . left;have hL:=hks'_H v.1 h1
      let u:Vert ks_H:=⟨⟨v.1.1,h1⟩,⟨v.2.1,by simp only[Fin.getElem_fin] at hv2 hL ⊢;omega⟩⟩
      refine ⟨u,rfl,rfl,?_⟩
      have hg1:gVal v=L_H+(fH u : ℕ):=by dsimp only[gVal];rw[dif_pos h1]
      have hg2:gVal (next v)=L_H+(fH (next u) : ℕ):=by
        dsimp only[gVal];rw[dif_pos (show (next v).1.1 < nH from h1)]
        congr 1;apply congrArg (fun x:Vert ks_H=>(fH x : ℕ))
        refine vert_ext (a:=_) (b:=_) rfl ?_
        dsimp only[u,next];simp only[finRotate_val_eq,Fin.getElem_fin]
        by_cases hlt:v.2.1+1 < ks'[v.1.1]'v.1.2
        . rw[if_pos hlt,if_pos (by simp only[Fin.getElem_fin] at hL;omega)]
        . rw[if_neg hlt,if_neg (by simp only[Fin.getElem_fin] at hL;omega)]
      omega
    . right;by_cases h2:v.1.1 < nH+a
      . have hL:=hks'_3 v.1 h1 h2;simp only[Fin.getElem_fin] at hv2 hL
        have hgv:∀ w:Vert ks',w.1=v.1->gVal w=if w.2.1=0 then x3 (v.1.1 - nH) else if w.2.1=1 then y3 (v.1.1 - nH) else z3 (v.1.1 - nH):=fun w hw=>by
          have hw1:=congrArg Fin.val hw;dsimp only[gVal];rw[dif_neg (by omega),if_pos (by omega),hw1]
        have hg1:=hgv v rfl;have hg2:=hgv (next v) rfl
        rcases (show v.2.1=0 ∨ v.2.1=1 ∨ v.2.1=2 by omega) with vp | vp | vp
        . refine ⟨10,v.1.1 - nH,fun h=>by omega,fun h=>by omega,fun _=>⟨by omega,by omega,by omega⟩,?_⟩
          have hnp:(next v).2.1=1:=by rw[hnv,if_pos (by simp only[Fin.getElem_fin];omega)];omega
          rw[hg1,hg2,vp,hnp];rfl
        . refine ⟨11,v.1.1 - nH,fun h=>by omega,fun h=>by omega,fun _=>⟨by omega,by omega,by omega⟩,?_⟩
          have hnp:(next v).2.1=2:=by rw[hnv,if_pos (by simp only[Fin.getElem_fin];omega)];omega
          rw[hg1,hg2,vp,hnp];rfl
        . refine ⟨12,v.1.1 - nH,fun h=>by omega,fun h=>by omega,fun _=>⟨by omega,by omega,by omega⟩,?_⟩
          have hnp:(next v).2.1=0:=by rw[hnv,if_neg (by simp only[Fin.getElem_fin];omega)]
          rw[hg1,hg2,vp,hnp];rfl
      . have hL:=hks'_5 v.1 h2;simp only[Fin.getElem_fin] at hv2 hL
        by_cases hp1i:v.1.1 - (nH+a) < p1
        . have hgv:∀ w:Vert ks',w.1=v.1->gVal w=if w.2.1=0 then v.1.1 - (nH+a) else if w.2.1=1 then M - 2 - (v.1.1 - (nH+a))
              else if w.2.1=2 then x1 (v.1.1 - (nH+a)) else if w.2.1=3 then y1 (v.1.1 - (nH+a)) else z1 (v.1.1 - (nH+a)):=fun w hw=>by
            have hw1:=congrArg Fin.val hw;dsimp only[gVal];rw[dif_neg (by omega),if_neg (by omega),hw1];split_ifs <;> rfl
          have hg1:=hgv v rfl;have hg2:=hgv (next v) rfl
          have hnp:(next v).2.1=(v.2.1+1) % 5:=by rw[hnv];simp only[Fin.getElem_fin];split_ifs <;> omega
          refine ⟨⟨v.2.1,by omega⟩,v.1.1 - (nH+a),fun _=>⟨hp1i,by omega,rfl⟩,fun h=>by dsimp only at h;omega,fun h=>by dsimp only at h;omega,?_⟩
          rcases (show v.2.1=0 ∨ v.2.1=1 ∨ v.2.1=2 ∨ v.2.1=3 ∨ v.2.1=4 by omega) with vp | vp | vp | vp | vp <;>
            (simp only[hg1,hg2,hnp,vp,Zp];rfl)
        . have hgv:∀ w:Vert ks',w.1=v.1->gVal w=if w.2.1=0 then p1+(v.1.1 - (nH+a) - p1) else if w.2.1=1 then M - 2 - (p1+(v.1.1 - (nH+a) - p1))
              else if w.2.1=2 then x2 (v.1.1 - (nH+a) - p1) else if w.2.1=3 then y2 (v.1.1 - (nH+a) - p1) else z2 (v.1.1 - (nH+a) - p1):=fun w hw=>by
            have hw1:=congrArg Fin.val hw;have hi_eq:p1+(v.1.1 - (nH+a) - p1)=v.1.1 - (nH+a):=by omega
            dsimp only[gVal];rw[dif_neg (by omega),if_neg (by omega),hw1];split_ifs <;> first | exact hi_eq.symm | (rw[hi_eq]) | rfl
          have hg1:=hgv v rfl;have hg2:=hgv (next v) rfl
          have hnp:(next v).2.1=(v.2.1+1) % 5:=by rw[hnv];simp only[Fin.getElem_fin];split_ifs <;> omega
          refine ⟨⟨5+v.2.1,by omega⟩,v.1.1 - (nH+a) - p1,fun h=>by dsimp only at h;omega,fun _ _=>⟨by omega,by omega,by dsimp only;omega⟩,fun h=>by dsimp only at h;omega,?_⟩
          rcases (show v.2.1=0 ∨ v.2.1=1 ∨ v.2.1=2 ∨ v.2.1=3 ∨ v.2.1=4 by omega) with vp | vp | vp | vp | vp <;>
            (simp only[hg1,hg2,hnp,vp,Zp];rfl)
  refine ⟨fun i=>by simp,f',?_,fun i=>?_⟩
  . intro v₁ v₂ hdiff
    have hdiff':(gVal (next v₁) : ℤ) - gVal v₁=(gVal (next v₂) : ℤ) - gVal v₂:=hdiff
    rcases harc v₁ with ⟨u₁,hc₁,hp₁,hd₁⟩|⟨k₁,j₁,hk₁a,hk₁b,hk₁c,hd₁⟩<;>
    rcases harc v₂ with ⟨u₂,hc₂,hp₂,hd₂⟩|⟨k₂,j₂,hk₂a,hk₂b,hk₂c,hd₂⟩
    . have hu:u₁=u₂:=hfH_inj (by linarith);exact vert_ext (by rw[hc₁,hc₂,hu]) (by rw[hp₁,hp₂,hu])
    . rcases hcov k₂ j₂ (fun c=>(hk₂a c).1) (fun c1 c2=>(hk₂b c1 c2).1) (fun c=>(hk₂c c).1) with ⟨idx,_,hlo,hhi,hev⟩
      have habs:=APPiece.abs_ge_of_absGe (hpcs_abs _ (List.getElem_mem idx.2)) ⟨j₂,hlo,hhi,hd₂.trans hev⟩
      have ha:=(fH u₁).2;have hb:=(fH (next u₁)).2;have : |((gVal (next v₂) : ℤ) - gVal v₂)| < (h : ℤ):=by rw[← hdiff',hd₁,abs_lt];omega
      omega
    . rcases hcov k₁ j₁ (fun c=>(hk₁a c).1) (fun c1 c2=>(hk₁b c1 c2).1) (fun c=>(hk₁c c).1) with ⟨idx,_,hlo,hhi,hev⟩
      have habs:=APPiece.abs_ge_of_absGe (hpcs_abs _ (List.getElem_mem idx.2)) ⟨j₁,hlo,hhi,hd₁.trans hev⟩
      have ha:=(fH u₂).2;have hb:=(fH (next u₂)).2;have : |((gVal (next v₁) : ℤ) - gVal v₁)| < (h : ℤ):=by rw[hdiff',hd₂,abs_lt];omega
      omega
    . rcases hcov k₁ j₁ (fun c=>(hk₁a c).1) (fun c1 c2=>(hk₁b c1 c2).1) (fun c=>(hk₁c c).1) with ⟨idx₁,hkind₁,hlo₁,hhi₁,hev₁⟩
      rcases hcov k₂ j₂ (fun c=>(hk₂a c).1) (fun c1 c2=>(hk₂b c1 c2).1) (fun c=>(hk₂c c).1) with ⟨idx₂,hkind₂,hlo₂,hhi₂,hev₂⟩
      have hidx:=pair_idx_eq_of_pairwise_separated hpcs_sep ⟨j₁,hlo₁,hhi₁,hd₁.trans hev₁⟩ ⟨j₂,hlo₂,hhi₂,hdiff'.trans (hd₂.trans hev₂)⟩
      subst hidx;have hkeq:=hkind₁.symm.trans hkind₂;subst hkeq
      have hjeq:=APPiece.index_eq_of_eval_eq (hpcs_inj _ (List.getElem_mem idx₁.2)) hlo₁ hhi₁ hlo₂ hhi₂
        (by simp only[Fin.getElem_fin] at hev₁ hev₂ ⊢;rw[← hev₁,← hd₁,hdiff',hd₂,hev₂])
      subst hjeq
      by_cases c1:k₁.1 < 5
      . have:=hk₁a c1;have:=hk₂a c1;exact vert_ext (by omega) (by omega)
      . by_cases c2:k₁.1 < 10
        . have:=hk₁b (by omega) c2;have:=hk₂b (by omega) c2;exact vert_ext (by omega) (by omega)
        . have:=hk₁c (by omega);have:=hk₂c (by omega);exact vert_ext (by omega) (by omega)
  . have hi:i.1 < b:=by simpa[b] using i.2
    let cidx:Fin ks'.length:=⟨(ks_H++List.replicate a 3).length+i.1,by simp[ks',b];omega⟩
    have hc1:¬ (cidx.1 < nH):=by simp[cidx,nH];omega
    have hc2:¬ (cidx.1 < nH+a):=by simp[cidx,nH]
    have hsub:cidx.1 - (nH+a)=i.1:=by simp[cidx,nH]
    exact ⟨by change gVal ⟨cidx,⟨0,_⟩⟩=i.1;dsimp only[gVal];rw[dif_neg hc1,if_neg hc2,if_pos rfl,hsub],
           by change gVal ⟨cidx,⟨1,_⟩⟩=ks'.sum - 2 - i.1;dsimp only[gVal];rw[dif_neg hc1,if_neg hc2,hsum',if_neg (by decide),if_pos rfl,hsub]⟩
structure Aff3 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
deriving DecidableEq
def Aff3.eval (L:Aff3) (k m : ℤ) : ℤ:=L.c0+L.c1 * k+L.c2 * m
def aC (c : ℤ):Aff3:=⟨c,0,0⟩
def aAdd (x y:Aff3):Aff3:=⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2⟩
def aSub (x y:Aff3):Aff3:=⟨x.c0 - y.c0,x.c1 - y.c1,x.c2 - y.c2⟩
def aNeg (x:Aff3):Aff3:=⟨-x.c0,-x.c1,-x.c2⟩
def aSc (c : ℤ) (x:Aff3):Aff3:=⟨c * x.c0,c * x.c1,c * x.c2⟩
lemma Aff3.eval_aC (c k m : ℤ):(aC c).eval k m=c:=by simp[Aff3.eval,aC]
lemma Aff3.eval_aAdd (x y:Aff3) (k m : ℤ):(aAdd x y).eval k m=x.eval k m+y.eval k m:=by
  simp only[Aff3.eval,aAdd];ring
lemma Aff3.eval_aSub (x y:Aff3) (k m : ℤ):(aSub x y).eval k m=x.eval k m - y.eval k m:=by
  simp only[Aff3.eval,aSub];ring
lemma Aff3.eval_aNeg (x:Aff3) (k m : ℤ):(aNeg x).eval k m=-x.eval k m:=by
  simp only[Aff3.eval,aNeg];ring
lemma Aff3.eval_aSc (c : ℤ) (x:Aff3) (k m : ℤ):(aSc c x).eval k m=c * x.eval k m:=by
  simp only[Aff3.eval,aSc];ring
def kq (x:Aff3) (rem2 : ℤ):Aff3:=
  ⟨(x.c0 - rem2) / 2,x.c1 / 2,x.c2 / 2⟩
def zX (x:Aff3) (rem2 : ℤ):Bool:=
  decide ((x.c0 - rem2) % 2=0)&&decide (x.c1 % 2=0)&&decide (x.c2 % 2=0)
lemma Aff3.eval_aHalf {x:Aff3} {rem2 k m : ℤ} (hv:zX x rem2=true) :
    2 * (kq x rem2).eval k m+rem2=x.eval k m:=by
  simp only[zX,BA,DT] at hv
  rcases hv with ⟨⟨h0,h1⟩,h2⟩
  have h0':2 * ((x.c0 - rem2) / 2)+rem2=x.c0:=by omega
  have h1':2 * (x.c1 / 2)=x.c1:=by omega
  have h2':2 * (x.c2 / 2)=x.c2:=by omega
  have h1k:2 * (x.c1 / 2 * k)=x.c1 * k:=by rw[← mul_assoc,h1']
  have h2m:2 * (x.c2 / 2 * m)=x.c2 * m:=by rw[← mul_assoc,h2']
  simp only[Aff3.eval,kq]
  linarith
def zm (L:Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  if L.c2==0 then
    if L.c1==0 then decide (rhs<=L.c0)
    else decide (0<=L.c1)&&decide (rhs<=L.c0+kmin * L.c1)
  else
    let c0:=L.c0 - rhs
    if 0<=L.c2 then
      let sl:=L.c1 * qlo+L.c2 * plo
      decide (0<=sl)&&decide (0<=c0 * qlo+L.c2 * dlo+kmin * sl)
    else
      let sl:=L.c1 * qhi+L.c2 * phi
      decide (0<=sl)&&decide (0<=c0 * qhi+L.c2 * dhi+kmin * sl)
lemma zo {L:Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hb:zm L rhs kmin plo qlo dlo phi qhi dhi=true) :
    rhs<=L.eval k m:=by
  simp only[zm] at hb
  split_ifs at hb with hc20 hc10 hc2
  . have h2:L.c2=0:=beq_iff_eq.mp hc20
    have h1:L.c1=0:=beq_iff_eq.mp hc10
    simp only[Aff3.eval,h1,h2,zero_mul,add_zero];exact of_decide_eq_true hb
  . have h2:L.c2=0:=beq_iff_eq.mp hc20
    simp only[BA,DT] at hb
    have hmul:kmin * L.c1<=k * L.c1:=Int.mul_le_mul_of_nonneg_right hk hb.1
    simp only[Aff3.eval,h2,zero_mul,add_zero];linarith [hb.2]
  . simp only[BA,DT] at hb
    rcases hb with ⟨hsl,h0⟩
    have h1:0<=(L.eval k m - rhs) * qlo:=by
      have hmul:L.c2 * (plo * k+dlo)<=L.c2 * (qlo * m):=
        Int.mul_le_mul_of_nonneg_left hlo hc2
      have hksl:kmin * (L.c1 * qlo+L.c2 * plo)<=k * (L.c1 * qlo+L.c2 * plo):=
        Int.mul_le_mul_of_nonneg_right hk hsl
      have hid:(L.eval k m - rhs) * qlo=
          (L.c0 - rhs) * qlo+k * (L.c1 * qlo+L.c2 * plo)+(L.c2 * (qlo * m) - L.c2 * (plo * k)):=by
        simp only[Aff3.eval];ring
      linarith
    nlinarith
  . simp only[BA,DT] at hb
    rcases hb with ⟨hsl,h0⟩
    have hc2_neg:0<=-L.c2:=by omega
    have h1:0<=(L.eval k m - rhs) * qhi:=by
      have hmul:(-L.c2) * (qhi * m)<=(-L.c2) * (phi * k+dhi):=
        Int.mul_le_mul_of_nonneg_left hhi hc2_neg
      have hksl:kmin * (L.c1 * qhi+L.c2 * phi)<=k * (L.c1 * qhi+L.c2 * phi):=
        Int.mul_le_mul_of_nonneg_right hk hsl
      have hid:(L.eval k m - rhs) * qhi=
          (L.c0 - rhs) * qhi+k * (L.c1 * qhi+L.c2 * phi)+((-L.c2) * (phi * k) - (-L.c2) * (qhi * m)):=by
        simp only[Aff3.eval];ring
      linarith
    nlinarith
def zp (A B:Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  let c2:=A.c2 - B.c2
  if c2==0 then
    let c1:=A.c1 - B.c1
    if c1==0 then decide (rhs<=A.c0 - B.c0)
    else decide (0<=c1)&&decide (rhs<=A.c0 - B.c0+kmin * c1)
  else
    let c0:=A.c0 - B.c0 - rhs
    if 0<=c2 then
      let sl:=(A.c1 - B.c1) * qlo+c2 * plo
      decide (0<=sl)&&decide (0<=c0 * qlo+c2 * dlo+kmin * sl)
    else
      let sl:=(A.c1 - B.c1) * qhi+c2 * phi
      decide (0<=sl)&&decide (0<=c0 * qhi+c2 * dhi+kmin * sl)
lemma zG {A B:Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hb:zp A B rhs kmin plo qlo dlo phi qhi dhi=true) :
    rhs<=A.eval k m - B.eval k m:=by
  have h:=zo hqlo hqhi hk hlo hhi (L:=aSub A B) hb
  rwa[Aff3.eval_aSub] at h
def zJ (L:Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  zm (aNeg L) (-rhs) kmin plo qlo dlo phi qhi dhi
lemma zE {L:Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hb:zJ L rhs kmin plo qlo dlo phi qhi dhi=true) :
    L.eval k m<=rhs:=by
  have h:=zo hqlo hqhi hk hlo hhi hb
  rw[Aff3.eval_aNeg] at h;omega
structure SymPiece where
  lo:Aff3
  hi:Aff3
  sl : ℤ
  off:Aff3
deriving DecidableEq
def SymPiece.toAP (sp:SymPiece) (k m : ℤ):APPiece:=
  ⟨(sp.lo.eval k m).toNat,(sp.hi.eval k m).toNat,sp.sl,sp.off.eval k m⟩
def SymPiece.minAff (sp:SymPiece):Aff3:=
  if 0<=sp.sl then aAdd (aSc sp.sl sp.lo) sp.off
  else aAdd (aSc sp.sl (aSub sp.hi (aC 1))) sp.off
def SymPiece.maxAff (sp:SymPiece):Aff3:=
  if 0<=sp.sl then aAdd (aSc sp.sl (aSub sp.hi (aC 1))) sp.off
  else aAdd (aSc sp.sl sp.lo) sp.off
lemma SymPiece.toAP_min_max {sp:SymPiece} {k m : ℤ}
    (hlo0:0<=sp.lo.eval k m) (hdiff:1<=sp.hi.eval k m - sp.lo.eval k m) :
    (sp.toAP k m).minVal=sp.minAff.eval k m ∧
    (sp.toAP k m).maxVal=sp.maxAff.eval k m:=by
  have hloN:((sp.lo.eval k m).toNat : ℤ)=sp.lo.eval k m:=Int.toNat_of_nonneg hlo0
  have hhi0:0<=sp.hi.eval k m:=by omega
  have hhiN:((sp.hi.eval k m).toNat : ℤ)=sp.hi.eval k m:=Int.toNat_of_nonneg hhi0
  simp only[SymPiece.toAP,APPiece.minVal,APPiece.maxVal,SymPiece.minAff,SymPiece.maxAff,hloN,hhiN]
  split_ifs with hsl <;>
    simp only[Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aSub,Aff3.eval_aC,and_self]
def SymPiece.normSingleton (sp:SymPiece):SymPiece:=
  if sp.minAff==sp.maxAff then ⟨sp.lo,sp.hi,0,sp.minAff⟩ else sp
lemma SymPiece.normSingleton_eval {sp:SymPiece} {k m : ℤ} {j : ℕ}
    (hlo0:0<=sp.lo.eval k m) (hdiff:1<=sp.hi.eval k m - sp.lo.eval k m)
    (hlo:(sp.lo.eval k m).toNat<=j) (hhi:j < (sp.hi.eval k m).toNat) :
    sp.sl * (j : ℤ)+sp.off.eval k m=
      sp.normSingleton.sl * (j : ℤ)+sp.normSingleton.off.eval k m ∧
    sp.normSingleton.lo=sp.lo ∧ sp.normSingleton.hi=sp.hi:=by
  simp only[SymPiece.normSingleton]
  split_ifs with hEq
  . have hEq':sp.minAff=sp.maxAff:=beq_iff_eq.mp hEq
    have hmn:=SymPiece.toAP_min_max hlo0 hdiff
    have hloN:((sp.lo.eval k m).toNat : ℤ)=sp.lo.eval k m:=Int.toNat_of_nonneg hlo0
    have hhiN:((sp.hi.eval k m).toNat : ℤ)=sp.hi.eval k m:=Int.toNat_of_nonneg (by omega)
    have hj_ge:sp.lo.eval k m<=(j : ℤ):=by omega
    have hj_le:(j : ℤ)<=sp.hi.eval k m - 1:=by omega
    have hmeq:(sp.toAP k m).minVal=(sp.toAP k m).maxVal:=by rw[hmn.1,hmn.2,hEq']
    simp only[SymPiece.toAP,APPiece.minVal,APPiece.maxVal,hloN,hhiN] at hmeq
    have hval:sp.sl * (j : ℤ)+sp.off.eval k m=(sp.toAP k m).minVal:=by
      simp only[SymPiece.toAP,APPiece.minVal,hloN,hhiN]
      split_ifs at hmeq ⊢ with hsl
      . by_cases hsz:sp.sl=0
        . rw[hsz];simp
        . have hlh:sp.lo.eval k m=sp.hi.eval k m - 1:=by
            have h0:sp.sl * (sp.lo.eval k m - (sp.hi.eval k m - 1))=0:=by linarith
            rcases mul_eq_zero.mp h0 with h | h <;> omega
          have hjeq:(j : ℤ)=sp.lo.eval k m:=by omega
          rw[hjeq]
      . have hlh:sp.lo.eval k m=sp.hi.eval k m - 1:=by
          have h0:sp.sl * (sp.lo.eval k m - (sp.hi.eval k m - 1))=0:=by linarith
          rcases mul_eq_zero.mp h0 with h | h <;> omega
        have hjeq:(j : ℤ)=sp.hi.eval k m - 1:=by omega
        rw[hjeq]
    refine ⟨?_,rfl,rfl⟩
    simp only[zero_mul,zero_add]
    rw[hval,hmn.1]
  . exact ⟨rfl,rfl,rfl⟩
def ZR (sp:SymPiece) (hAff:Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  let spn:=sp.normSingleton
  let mn:=spn.minAff
  let mx:=spn.maxAff
  zm sp.lo 0 kmin plo qlo dlo phi qhi dhi&&
  zm (aSub sp.hi sp.lo) 1 kmin plo qlo dlo phi qhi dhi&&
  (decide (spn.sl ≠ 0)||zJ (aSub sp.hi sp.lo) 1 kmin plo qlo dlo phi qhi dhi)&&
  ((zm (aSub mn hAff) 0 kmin plo qlo dlo phi qhi dhi&&
    zm mn 1 kmin plo qlo dlo phi qhi dhi)||
   (zJ (aAdd mx hAff) 0 kmin plo qlo dlo phi qhi dhi&&
    zJ mx (-1) kmin plo qlo dlo phi qhi dhi))
structure PrePiece where
  sl : ℤ
  off:Aff3
  mn:Aff3
  mx:Aff3
def Zu (sp:SymPiece):PrePiece:=
  let p:=sp.normSingleton
  ⟨p.sl,p.off,p.minAff,p.maxAff⟩
def zL (p1 p2:PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  zp p1.mn p2.mx 1 kmin plo qlo dlo phi qhi dhi||
  (decide (p1.sl % 2=0)&&decide (p2.sl % 2=0)&&
   decide ((p1.off.c1 - p2.off.c1) % 2=0)&&decide ((p1.off.c2 - p2.off.c2) % 2=0)&&
   decide ((p1.off.c0 - p2.off.c0) % 2 ≠ 0))||
  (decide (p1.sl % 3=0)&&decide (p2.sl % 3=0)&&
   decide ((p1.off.c1 - p2.off.c1) % 3=0)&&decide ((p1.off.c2 - p2.off.c2) % 3=0)&&
   decide ((p1.off.c0 - p2.off.c0) % 3 ≠ 0))
def Zk (p1 p2:PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  zp p2.mn p1.mx 1 kmin plo qlo dlo phi qhi dhi||
  zL p1 p2 kmin plo qlo dlo phi qhi dhi
def qZ (sp1 sp2:SymPiece) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  Zk (Zu sp1) (Zu sp2) kmin plo qlo dlo phi qhi dhi
def zR (pcs:List PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  match pcs with
  | []=>true
  | p :: rest=>
    rest.all (fun q=>Zk p q kmin plo qlo dlo phi qhi dhi)&&
    zR rest kmin plo qlo dlo phi qhi dhi
def Qc (x : ℤ × PrePiece):List (ℤ × PrePiece)->List (ℤ × PrePiece)
  | []=>[x]
  | y :: ys=>if decide (x.1<=y.1) then x :: y :: ys else y :: Qc x ys
def zbn:List (ℤ × PrePiece)->List (ℤ × PrePiece)
  | []=>[]
  | x :: xs=>Qc x (zbn xs)
def zit (k0 m0 : ℤ) (xs:List PrePiece):List PrePiece:=
  (zbn (xs.map fun p=>(p.mn.eval k0 m0,p))).map Prod.snd
def ZK (kmin plo qlo dlo phi qhi dhi : ℤ):List PrePiece->Bool
  | []=>true
  | [_]=>true
  | p :: q :: rest=>zp q.mn p.mn 0 kmin plo qlo dlo phi qhi dhi&&ZK kmin plo qlo dlo phi qhi dhi (q :: rest)
def Qd (p:PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ):List PrePiece->Bool
  | []=>true
  | q :: rest=>
    if zp q.mn p.mx 1 kmin plo qlo dlo phi qhi dhi then true
    else zL p q kmin plo qlo dlo phi qhi dhi&&Qd p kmin plo qlo dlo phi qhi dhi rest
def Qe (kmin plo qlo dlo phi qhi dhi : ℤ):List PrePiece->Bool
  | []=>true
  | p :: rest=>Qd p kmin plo qlo dlo phi qhi dhi rest&&Qe kmin plo qlo dlo phi qhi dhi rest
def Zg (pcs:List PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  let sp:=zit kmin ((plo * kmin+dlo+qlo - 1) / qlo) pcs
  if ZK kmin plo qlo dlo phi qhi dhi sp then Qe kmin plo qlo dlo phi qhi dhi sp
  else zR pcs kmin plo qlo dlo phi qhi dhi
def checkTrapezoidBool (pcs:List SymPiece) (hAff:Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ):Bool:=
  pcs.all (fun p=>ZR p hAff kmin plo qlo dlo phi qhi dhi)&&
  Zg (pcs.map Zu) kmin plo qlo dlo phi qhi dhi
lemma checkPieceBool_sound {sp:SymPiece} {hAff:Aff3} {kmin plo qlo dlo phi qhi dhi k m : ℤ} {h : ℕ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hh:hAff.eval k m=(h : ℤ))
    (hb:ZR sp hAff kmin plo qlo dlo phi qhi dhi=true) :
    0<=sp.lo.eval k m ∧
    1<=sp.hi.eval k m - sp.lo.eval k m ∧
    (sp.normSingleton.toAP k m).injectiveOn ∧
    (sp.normSingleton.toAP k m).absGe h:=by
  simp only[ZR,BA,BO,DT] at hb
  rcases hb with ⟨⟨⟨hb_lo,hb_hi⟩,hb_inj⟩,hb_abs⟩
  have hlo0:0<=sp.lo.eval k m:=zo hqlo hqhi hk hlo hhi hb_lo
  have hdiff:1<=sp.hi.eval k m - sp.lo.eval k m:=by
    have:=zo hqlo hqhi hk hlo hhi hb_hi
    rwa[Aff3.eval_aSub] at this
  have hloN_eq:sp.normSingleton.lo=sp.lo:=by
    simp only[SymPiece.normSingleton];split_ifs <;> rfl
  have hhiN_eq:sp.normSingleton.hi=sp.hi:=by
    simp only[SymPiece.normSingleton];split_ifs <;> rfl
  have hlo0':0<=sp.normSingleton.lo.eval k m:=by rw[hloN_eq];exact hlo0
  have hdiff':1<=sp.normSingleton.hi.eval k m - sp.normSingleton.lo.eval k m:=by
    rw[hloN_eq,hhiN_eq];exact hdiff
  have hmn:=SymPiece.toAP_min_max hlo0' hdiff'
  refine ⟨hlo0,hdiff,?_,?_⟩
  . rcases hb_inj with hsl | hle1
    . left;exact hsl
    . right
      have h1:=zE hqlo hqhi hk hlo hhi hle1
      rw[Aff3.eval_aSub] at h1
      simp only[SymPiece.toAP,hloN_eq,hhiN_eq]
      omega
  . rcases hb_abs with ⟨h1,h2⟩|⟨h1,h2⟩
    . left
      have ha:=zo hqlo hqhi hk hlo hhi h1
      have hb':=zo hqlo hqhi hk hlo hhi h2
      rw[Aff3.eval_aSub,hh] at ha
      rw[hmn.1];omega
    . right
      have ha:=zE hqlo hqhi hk hlo hhi h1
      have hb':=zE hqlo hqhi hk hlo hhi h2
      rw[Aff3.eval_aAdd,hh] at ha
      rw[hmn.2];omega
def kk (k m : ℤ) (p1 p2:PrePiece):Prop:=
  p1.mx.eval k m < p2.mn.eval k m ∨ p2.mx.eval k m < p1.mn.eval k m ∨
  (2 ∣ p1.sl ∧ 2 ∣ p2.sl ∧ p1.off.eval k m % 2 ≠ p2.off.eval k m % 2) ∨
  (3 ∣ p1.sl ∧ 3 ∣ p2.sl ∧ p1.off.eval k m % 3 ≠ p2.off.eval k m % 3)
lemma ziu {k m : ℤ} {p1 p2:PrePiece} (h:kk k m p1 p2):kk k m p2 p1:=by
  rcases h with h | h |⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  . exact Or.inr (Or.inl h)
  . exact Or.inl h
  . exact Or.inr (Or.inr (Or.inl ⟨h2,h1,h3.symm⟩))
  . exact Or.inr (Or.inr (Or.inr ⟨h2,h1,h3.symm⟩))
lemma Qh {p1 p2:PrePiece} {k m d : ℤ}
    (hs1:p1.sl % d=0) (hs2:p2.sl % d=0)
    (hc1:(p1.off.c1 - p2.off.c1) % d=0) (hc2:(p1.off.c2 - p2.off.c2) % d=0)
    (hc0:(p1.off.c0 - p2.off.c0) % d ≠ 0) :
    d ∣ p1.sl ∧ d ∣ p2.sl ∧ p1.off.eval k m % d ≠ p2.off.eval k m % d:=by
  simp only[Aff3.eval]
  refine ⟨Int.dvd_of_emod_eq_zero hs1,Int.dvd_of_emod_eq_zero hs2,fun hmeq=>?_⟩
  rcases Int.dvd_of_emod_eq_zero hc1 with ⟨q1,hq1⟩
  rcases Int.dvd_of_emod_eq_zero hc2 with ⟨q2,hq2⟩
  have hsub:(p1.off.c0+p1.off.c1 * k+p1.off.c2 * m) - (p2.off.c0+p2.off.c1 * k+p2.off.c2 * m)=
      (p1.off.c0 - p2.off.c0)+d * (q1 * k+q2 * m):=by linear_combination k * hq1+m * hq2
  have hd0:((p1.off.c0+p1.off.c1 * k+p1.off.c2 * m) - (p2.off.c0+p2.off.c1 * k+p2.off.c2 * m)) % d=0:=by
    rw[Int.sub_emod,hmeq,sub_self,Int.zero_emod]
  rw[hsub,Int.add_mul_emod_self_left] at hd0;exact hc0 hd0
lemma Zd {p1 p2:PrePiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hb:zL p1 p2 kmin plo qlo dlo phi qhi dhi=true) :
    kk k m p1 p2:=by
  dsimp only[zL] at hb
  simp only[BO,BA] at hb
  rcases hb with (h21 |⟨⟨⟨⟨hs1,hs2⟩,hc1⟩,hc2⟩,hc0⟩) |⟨⟨⟨⟨hs1,hs2⟩,hc1⟩,hc2⟩,hc0⟩
  . right;left
    have h:=zG hqlo hqhi hk hlo hhi h21;omega
  . right;right;left;exact Qh (of_decide_eq_true hs1) (of_decide_eq_true hs2) (of_decide_eq_true hc1) (of_decide_eq_true hc2) (of_decide_eq_true hc0)
  . right;right;right;exact Qh (of_decide_eq_true hs1) (of_decide_eq_true hs2) (of_decide_eq_true hc1) (of_decide_eq_true hc2) (of_decide_eq_true hc0)
lemma Zy {p1 p2:PrePiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hb:Zk p1 p2 kmin plo qlo dlo phi qhi dhi=true) :
    kk k m p1 p2:=by
  simp only[Zk,BO] at hb
  rcases hb with h12 | hrest
  . left;have h:=zG hqlo hqhi hk hlo hhi h12;omega
  . exact Zd hqlo hqhi hk hlo hhi hrest
lemma zey {sp1 sp2:SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (h1lo:0<=sp1.lo.eval k m) (h1d:1<=sp1.hi.eval k m - sp1.lo.eval k m)
    (h2lo:0<=sp2.lo.eval k m) (h2d:1<=sp2.hi.eval k m - sp2.lo.eval k m)
    (hb:qZ sp1 sp2 kmin plo qlo dlo phi qhi dhi=true) :
    APPiece.separated (sp1.normSingleton.toAP k m) (sp2.normSingleton.toAP k m):=by
  have hps:=Zy hqlo hqhi hk hlo hhi hb
  have hlo1':0<=sp1.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact h1lo
  have hd1':1<=sp1.normSingleton.hi.eval k m - sp1.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact h1d
  have hlo2':0<=sp2.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact h2lo
  have hd2':1<=sp2.normSingleton.hi.eval k m - sp2.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact h2d
  have hmn1:=SymPiece.toAP_min_max hlo1' hd1'
  have hmn2:=SymPiece.toAP_min_max hlo2' hd2'
  dsimp only[kk,Zu] at hps
  dsimp only[APPiece.separated]
  rw[hmn1.1,hmn1.2,hmn2.1,hmn2.2];exact hps
lemma zbo (x : ℤ × PrePiece) (xs:List (ℤ × PrePiece)) :
    (Qc x xs).Perm (x :: xs):=by
  induction xs with
  | nil=>exact List.Perm.refl _
  | cons y ys ih=>
    dsimp only[Qc];split_ifs
    . exact List.Perm.refl _
    . exact (ih.cons y).trans (List.Perm.swap x y ys)
lemma zbp (xs:List (ℤ × PrePiece)):(zbn xs).Perm xs:=by
  induction xs with
  | nil=>exact List.Perm.refl _
  | cons x xs ih=>exact (zbo x _).trans (ih.cons x)
lemma zeA (k0 m0 : ℤ) (xs:List PrePiece) :
    (zit k0 m0 xs).Perm xs:=by
  simpa[zit,List.map_map,Function.comp_def] using (zbp (xs.map fun p=>(p.mn.eval k0 m0,p))).map Prod.snd
lemma kD {kmin plo qlo dlo phi qhi dhi : ℤ} {p:PrePiece} {rest:List PrePiece}
    (hm:ZK kmin plo qlo dlo phi qhi dhi (p :: rest)=true) :
    ZK kmin plo qlo dlo phi qhi dhi rest=true:=by
  cases rest with
  | nil=>rfl
  | cons q tl=>simp only[ZK,BA] at hm;exact hm.2
lemma zbq {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi) :
    ∀ {p:PrePiece} {rest:List PrePiece},
    ZK kmin plo qlo dlo phi qhi dhi (p :: rest)=true->
    ∀ q ∈ rest,p.mn.eval k m<=q.mn.eval k m:=by
  intro p rest
  induction rest generalizing p with
  | nil=>intro _ q hq;simp at hq
  | cons r tl ih=>
    intro hm q hq
    simp only[ZK,BA] at hm
    have hpr:p.mn.eval k m<=r.mn.eval k m:=by
      have h:=zG hqlo hqhi hk hlo hhi hm.1;omega
    rcases List.mem_cons.mp hq with rfl | htl
    . exact hpr
    . exact le_trans hpr (ih hm.2 q htl)
lemma za5 {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    { p:PrePiece}:∀ {rest:List PrePiece},
    ZK kmin plo qlo dlo phi qhi dhi rest=true->
    Qd p kmin plo qlo dlo phi qhi dhi rest=true->
    ∀ q ∈ rest,kk k m p q:=by
  intro rest
  induction rest with
  | nil=>intro _ _ q hq;simp at hq
  | cons r tl ih=>
    intro hm hs q hq
    simp only[Qd] at hs
    split_ifs at hs with hcut
    . have hpr:p.mx.eval k m < r.mn.eval k m:=by
        have h:=zG hqlo hqhi hk hlo hhi hcut;omega
      rcases List.mem_cons.mp hq with rfl | htl
      . exact Or.inl hpr
      . exact Or.inl (lt_of_lt_of_le hpr (zbq hqlo hqhi hk hlo hhi hm q htl))
    . simp only[BA] at hs
      rcases List.mem_cons.mp hq with rfl | htl
      . exact Zd hqlo hqhi hk hlo hhi hs.1
      . exact ih (kD hm) hs.2 q htl
lemma za6 {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi) :
    ∀ {pcs:List PrePiece},
    ZK kmin plo qlo dlo phi qhi dhi pcs=true->
    Qe kmin plo qlo dlo phi qhi dhi pcs=true->
    pcs.Pairwise (kk k m):=by
  intro pcs
  induction pcs with
  | nil=>intro _ _;simp
  | cons p rest ih=>
    intro hm hs
    simp only[Qe,BA] at hs
    have hmt:=kD hm
    exact List.pairwise_cons.mpr ⟨za5 hqlo hqhi hk hlo hhi hmt hs.1,ih hmt hs.2⟩
lemma ZW {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi) :
    ∀ {pcs:List PrePiece},
    zR pcs kmin plo qlo dlo phi qhi dhi=true->
    pcs.Pairwise (kk k m):=by
  intro pcs
  induction pcs with
  | nil=>intro _;simp
  | cons p rest ih=>
    intro hs
    simp only[zR,BA,LA] at hs
    exact List.pairwise_cons.mpr ⟨fun q hq=>Zy hqlo hqhi hk hlo hhi (hs.1 q hq),ih hs.2⟩
lemma checkAllPairSepFast_sound_sym {pcs:List SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hbnds:∀ sp ∈ pcs,0<=sp.lo.eval k m ∧ 1<=sp.hi.eval k m - sp.lo.eval k m)
    (hsep:Zg (pcs.map Zu) kmin plo qlo dlo phi qhi dhi=true) :
    (pcs.map (fun sp=>sp.normSingleton.toAP k m)).Pairwise APPiece.separated:=by
  have hpw_pre:(pcs.map Zu).Pairwise (kk k m):=by
    simp only[Zg] at hsep
    split_ifs at hsep with hmono
    . exact ((zeA _ _ _).pairwise_iff (fun h=>ziu h)).mp (za6 hqlo hqhi hk hlo hhi hmono hsep)
    . exact ZW hqlo hqhi hk hlo hhi hsep
  rw[List.pairwise_map] at hpw_pre ⊢
  refine List.Pairwise.imp_of_mem ?_ hpw_pre
  intro sp1 sp2 hm1 hm2 hps
  have hb1:=hbnds sp1 hm1;have hb2:=hbnds sp2 hm2
  have hlo1':0<=sp1.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact hb1.1
  have hd1':1<=sp1.normSingleton.hi.eval k m - sp1.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact hb1.2
  have hlo2':0<=sp2.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact hb2.1
  have hd2':1<=sp2.normSingleton.hi.eval k m - sp2.normSingleton.lo.eval k m:=by simp only[SymPiece.normSingleton];split_ifs <;> exact hb2.2
  have hmn1:=SymPiece.toAP_min_max hlo1' hd1'
  have hmn2:=SymPiece.toAP_min_max hlo2' hd2'
  dsimp only[kk,Zu] at hps
  dsimp only[APPiece.separated]
  rw[hmn1.1,hmn1.2,hmn2.1,hmn2.2]
  exact hps
def SymCov (pcs:List SymPiece) (k m : ℤ) (p : ℕ) (f : ℕ->ℤ):Prop:=
  ∀ j < p,∃ sp ∈ pcs,
    0<=sp.lo.eval k m ∧
    (sp.lo.eval k m).toNat<=j ∧ j < (sp.hi.eval k m).toNat ∧
    f j=sp.sl * (j : ℤ)+sp.off.eval k m
def zz (p:Aff3) (r6 r12 : ℕ):Option (List SymPiece):=
  if r6=2 then
    if zX p 0 then
      let m:=kq p 0
      let rem : ℤ:=(((r12 / 2) % 2 : ℕ) : ℤ)
      if zX m rem then
        let c:=aAdd (kq m rem) (aC 1)
        some [
          ⟨aC 0,c,2,aSub m (aC 1)⟩,
          ⟨c,m,2,aSub (aNeg m) (aC 1)⟩,
          ⟨m,aSub p c,2,aAdd (aNeg m) (aC 2)⟩,
          ⟨aSub p c,p,2,aAdd (aSc (-3) m) (aC 2)⟩
        ]
      else none
    else none
  else if r6=3 then
    let pm1:=aSub p (aC 1)
    if zX pm1 0 then
      let m:=kq pm1 0
      let r12':=(r12+11) % 12
      let rem : ℤ:=(((r12' / 2) % 2 : ℕ) : ℤ)
      if zX m rem then
        let c:=aAdd (kq m rem) (aC 1)
        some [
          ⟨aC 0,c,2,aSub m (aC 1)⟩,
          ⟨c,m,2,aSub (aNeg m) (aC 1)⟩,
          ⟨m,aSub pm1 c,2,aAdd (aNeg m) (aC 2)⟩,
          ⟨aSub pm1 c,pm1,2,aAdd (aSc (-3) m) (aC 2)⟩,
          ⟨pm1,p,0,pm1⟩
        ]
      else none
    else none
  else
    let rem:=((r6 % 2 : ℕ) : ℤ)
    if zX p rem then
      let h:=kq p rem
      some [
        ⟨aC 0,h,2,aC 1⟩,
        ⟨h,p,2,aSc (-2) h⟩
      ]
    else none
lemma Z9 {pAff:Aff3} {r12 : ℕ} {k m : ℤ} {p : ℕ}
    (hp:pAff.eval k m=(p : ℤ)) (hr6:p % 6=2) (hr12:p % 12=r12) (h8:8<=p)
    (hv1:zX pAff 0=true)
    (hv2:zX (kq pAff 0) (((r12 / 2) % 2 : ℕ) : ℤ)=true) :
    let mA:=kq pAff 0
    let cA:=aAdd (kq mA (((r12 / 2) % 2 : ℕ) : ℤ)) (aC 1)
    SymCov [⟨aC 0,cA,2,aSub mA (aC 1)⟩,
            ⟨cA,mA,2,aSub (aNeg mA) (aC 1)⟩,
            ⟨mA,aSub pAff cA,2,aAdd (aNeg mA) (aC 2)⟩,
            ⟨aSub pAff cA,pAff,2,aAdd (aSc (-3) mA) (aC 2)⟩]
      k m p (fun j=>(zA p j : ℤ)):=by
  intro mA cA j hj
  have hmE:=Aff3.eval_aHalf (k:=k) (m:=m) hv1
  have hcE:=Aff3.eval_aHalf (k:=k) (m:=m) hv2
  have hm_eq:mA.eval k m=((p / 2 : ℕ) : ℤ):=by dsimp only[mA];omega
  have hremN:(r12 / 2) % 2=(p / 2) % 2:=by omega
  have hcE':2 * (kq mA (((r12 / 2) % 2 : ℕ) : ℤ)).eval k m+(((r12 / 2) % 2 : ℕ) : ℤ)=((p / 2 : ℕ) : ℤ):=by
    rw[← hm_eq];exact hcE
  have hc_eq:cA.eval k m=(((p / 2) / 2+1 : ℕ) : ℤ):=by
    dsimp only[cA];rw[Aff3.eval_aAdd,Aff3.eval_aC]
    have hrem:(((r12 / 2) % 2 : ℕ) : ℤ)=(((p / 2) % 2 : ℕ) : ℤ):=by exact_mod_cast hremN
    omega
  by_cases h1:j < p / 2 / 2+1
  . refine ⟨⟨aC 0,cA,2,aSub mA (aC 1)⟩,by simp,by simp[Aff3.eval_aC],?_,?_,?_⟩
    . simp[Aff3.eval_aC]
    . rw[hc_eq];omega
    . simp only[zA,if_pos h1,Aff3.eval_aSub,Aff3.eval_aC,hm_eq];omega
  . by_cases h2:j < p / 2
    . refine ⟨⟨cA,mA,2,aSub (aNeg mA) (aC 1)⟩,by simp,by dsimp only;omega,?_,?_,?_⟩
      . rw[hc_eq];omega
      . rw[hm_eq];omega
      . simp only[zA,if_neg h1,if_pos h2,Aff3.eval_aSub,Aff3.eval_aNeg,Aff3.eval_aC,hm_eq];omega
    . by_cases h3:j < p - (p / 2 / 2+1)
      . refine ⟨⟨mA,aSub pAff cA,2,aAdd (aNeg mA) (aC 2)⟩,by simp,by dsimp only;omega,?_,?_,?_⟩
        . rw[hm_eq];omega
        . rw[Aff3.eval_aSub,hp,hc_eq];omega
        . simp only[zA,if_neg h1,if_neg h2,if_pos h3,Aff3.eval_aAdd,Aff3.eval_aNeg,Aff3.eval_aC,hm_eq];omega
      . refine ⟨⟨aSub pAff cA,pAff,2,aAdd (aSc (-3) mA) (aC 2)⟩,by simp,?_,?_,?_,?_⟩
        . rw[Aff3.eval_aSub,hp,hc_eq];omega
        . rw[Aff3.eval_aSub,hp,hc_eq];omega
        . rw[hp];omega
        . simp only[zA,if_neg h1,if_neg h2,if_neg h3,Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aC,hm_eq];omega
lemma kr {pAff:Aff3} {r6 r12 : ℕ} {pcs:List SymPiece} {k m : ℤ} {p : ℕ}
    (hp:pAff.eval k m=(p : ℤ)) (hr6:p % 6=r6) (hr12:(p % 6=2 ∨ p % 6=3)->p % 12=r12)
    (hp2:p % 6=2->8<=p) (hp3:p % 6=3->9<=p)
    (hopt:zz pAff r6 r12=some pcs) :
    SymCov pcs k m p (fun j=>(zl p j : ℤ)):=by
  simp only[zz] at hopt
  split_ifs at hopt with h2 hv1 hv2 h3 hv3 hv4 hvp
  . cases hopt
    intro j hj
    have hq:zl p j=zA p j:=by simp[zl,hr6,h2]
    rcases Z9 hp (by omega) (hr12 (Or.inl (by omega))) (hp2 (by omega)) hv1 hv2 j hj with ⟨sp,hm,h0,hlo,hhi,hev⟩
    exact ⟨sp,hm,h0,hlo,hhi,by dsimp only;rw[hq];exact hev⟩
  . cases hopt
    intro j hj
    have hq:zl p j=zV p j:=by simp[zl,hr6,h3]
    have h9:9<=p:=hp3 (by omega)
    have hr12_3:p % 12=r12:=hr12 (Or.inr (by omega))
    by_cases hlt:j < p - 1
    . have hpm1:(aSub pAff (aC 1)).eval k m=((p - 1 : ℕ) : ℤ):=by
        rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega
      have hr6':(p - 1) % 6=2:=by omega
      have hr12':(p - 1) % 12=(r12+11) % 12:=by omega
      rcases Z9 hpm1 hr6' hr12' (by omega) hv3 hv4 j hlt with ⟨sp,hmem,h0,hlo,hhi,hev⟩
      refine ⟨sp,?_,h0,hlo,hhi,by dsimp only;rw[hq,zV,if_pos hlt];exact hev⟩
      simp only[List.mem_cons,List.not_mem_nil,or_false] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl <;> simp
    . refine ⟨⟨aSub pAff (aC 1),pAff,0,aSub pAff (aC 1)⟩,by simp,?_,?_,?_,?_⟩
      . rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega
      . rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega
      . rw[hp];omega
      . dsimp only;rw[hq,zV,if_neg hlt,Aff3.eval_aSub,Aff3.eval_aC,hp];omega
  . cases hopt
    intro j hj
    have hq:zl p j=ZI p j:=by simp[zl,hr6,h2,h3]
    have hhE:=Aff3.eval_aHalf (k:=k) (m:=m) hvp
    have hh_eq:(kq pAff ((r6 % 2 : ℕ) : ℤ)).eval k m=((p / 2 : ℕ) : ℤ):=by omega
    by_cases hlt:j < p / 2
    . refine ⟨⟨aC 0,kq pAff ((r6 % 2 : ℕ) : ℤ),2,aC 1⟩,by simp,by simp[Aff3.eval_aC],?_,?_,?_⟩
      . simp[Aff3.eval_aC]
      . rw[hh_eq];omega
      . dsimp only;rw[hq,ZI,if_pos hlt,Aff3.eval_aC];omega
    . refine ⟨⟨kq pAff ((r6 % 2 : ℕ) : ℤ),pAff,2,aSc (-2) (kq pAff ((r6 % 2 : ℕ) : ℤ))⟩,by simp,?_,?_,?_,?_⟩
      . rw[hh_eq];omega
      . rw[hh_eq];omega
      . rw[hp];omega
      . dsimp only;rw[hq,ZI,if_neg hlt,Aff3.eval_aSc,hh_eq];omega
def symQueensAff (p:Aff3) (r6 r12 : ℕ) (s:Fin 4):Option (List SymPiece):=
  match zz p r6 r12 with
  | none=>none
  | some raw=>
    let pm1:=aSub p (aC 1)
    match s.1 with
    | 0=>some raw
    | 1=>some (raw.map fun sp=>⟨sp.lo,sp.hi,-sp.sl,aSub pm1 sp.off⟩)
    | 2=>some (raw.reverse.map fun sp=>⟨aSub p sp.hi,aSub p sp.lo,-sp.sl,aAdd (aSc sp.sl pm1) sp.off⟩)
    | _=>some (raw.reverse.map fun sp=>⟨aSub p sp.hi,aSub p sp.lo,sp.sl,aSub pm1 (aAdd (aSc sp.sl pm1) sp.off)⟩)
lemma symQueensAff_cov {pAff:Aff3} {r6 r12 : ℕ} {s:Fin 4} {pcs:List SymPiece} {k m : ℤ} {p : ℕ}
    (hp:pAff.eval k m=(p : ℤ)) (hr6:p % 6=r6) (hr12:(p % 6=2 ∨ p % 6=3)->p % 12=r12)
    (hp2:p % 6=2->8<=p) (hp3:p % 6=3->9<=p)
    (hhi_le:∀ raw,zz pAff r6 r12=some raw->∀ sp ∈ raw,sp.hi.eval k m<=(p : ℤ))
    (hopt:symQueensAff pAff r6 r12 s=some pcs) :
    SymCov pcs k m p (fun j=>(zC p s j : ℤ)):=by
  simp only[symQueensAff] at hopt
  cases hraw:zz pAff r6 r12 with
  | none=>rw[hraw] at hopt;cases hopt
  | some raw=>
    rw[hraw] at hopt
    have hcovR:=kr hp hr6 hr12 hp2 hp3 hraw
    have hleR:=hhi_le raw hraw
    rcases s with ⟨sv,hsv⟩
    match sv with
    | 0=>
      cases hopt;exact hcovR
    | 1=>
      cases hopt;intro j hj
      rcases hcovR j hj with ⟨sp,hmem,h0,hlo,hhi,hev⟩
      dsimp only at hev
      have hlt:=zx hp2 hp3 hj
      refine ⟨⟨sp.lo,sp.hi,-sp.sl,aSub (aSub pAff (aC 1)) sp.off⟩,
        List.mem_map.mpr ⟨sp,hmem,rfl⟩,h0,hlo,hhi,?_⟩
      dsimp only;simp only[zC,Aff3.eval_aSub,Aff3.eval_aC,hp]
      have:((p - 1 - zl p j : ℕ) : ℤ)=(p : ℤ) - 1 - (zl p j : ℤ):=by omega
      linarith
    | 2=>
      cases hopt;intro j hj
      have hj':p - 1 - j < p:=by omega
      rcases hcovR (p - 1 - j) hj' with ⟨sp,hmem,h0,hlo,hhi,hev⟩
      dsimp only at hev
      have hsp_le:=hleR sp hmem
      refine ⟨⟨aSub pAff sp.hi,aSub pAff sp.lo,-sp.sl,aAdd (aSc sp.sl (aSub pAff (aC 1))) sp.off⟩,
        List.mem_map.mpr ⟨sp,List.mem_reverse.mpr hmem,rfl⟩,?_,?_,?_,?_⟩
      . rw[Aff3.eval_aSub,hp];omega
      . rw[Aff3.eval_aSub,hp];omega
      . rw[Aff3.eval_aSub,hp];omega
      . dsimp only;simp only[zC,Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aSub,Aff3.eval_aC,hp]
        have hsub:((p - 1 - j : ℕ) : ℤ)=(p : ℤ) - 1 - (j : ℤ):=by omega
        rw[hsub] at hev;rw[hev];ring
    | 3=>
      cases hopt;intro j hj
      have hj':p - 1 - j < p:=by omega
      rcases hcovR (p - 1 - j) hj' with ⟨sp,hmem,h0,hlo,hhi,hev⟩
      dsimp only at hev
      have hsp_le:=hleR sp hmem
      have hlt:=zx hp2 hp3 hj'
      refine ⟨⟨aSub pAff sp.hi,aSub pAff sp.lo,sp.sl,aSub (aSub pAff (aC 1)) (aAdd (aSc sp.sl (aSub pAff (aC 1))) sp.off)⟩,
        List.mem_map.mpr ⟨sp,List.mem_reverse.mpr hmem,rfl⟩,?_,?_,?_,?_⟩
      . rw[Aff3.eval_aSub,hp];omega
      . rw[Aff3.eval_aSub,hp];omega
      . rw[Aff3.eval_aSub,hp];omega
      . dsimp only;simp only[zC,Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aSub,Aff3.eval_aC,hp]
        have hsub:((p - 1 - j : ℕ) : ℤ)=(p : ℤ) - 1 - (j : ℤ):=by omega
        have hsub2:((p - 1 - zl p (p - 1 - j) : ℕ) : ℤ)=(p : ℤ) - 1 - (zl p (p - 1 - j) : ℤ):=by omega
        rw[hsub] at hev;rw[hsub2,hev];ring
    | n+4=>omega
lemma Zz {pAff:Aff3} {r6 r12 : ℕ} {raw:List SymPiece} {k m : ℤ} {p : ℕ}
    (hp:pAff.eval k m=(p : ℤ)) (hr6:p % 6=r6) (_hr12:(p % 6=2 ∨ p % 6=3)->p % 12=r12)
    (hp2:p % 6=2->8<=p) (hp3:p % 6=3->9<=p)
    (hopt:zz pAff r6 r12=some raw) :
    ∀ sp ∈ raw,sp.hi.eval k m<=(p : ℤ):=by
  simp only[zz] at hopt
  split_ifs at hopt with h2 hv1 hv2 h3 hv3 hv4 hvp
  . cases hopt
    have hmE:=Aff3.eval_aHalf (k:=k) (m:=m) hv1
    have hcE:=Aff3.eval_aHalf (k:=k) (m:=m) hv2
    have h8:8<=p:=hp2 (by omega)
    have hrem_0:(0 : ℤ)<=(((r12 / 2) % 2 : ℕ) : ℤ):=by omega
    have hrem_1:(((r12 / 2) % 2 : ℕ) : ℤ)<=1:=by omega
    intro sp hmem
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    . dsimp only;simp only[Aff3.eval_aAdd,Aff3.eval_aC];omega
    . dsimp only;omega
    . dsimp only;simp only[Aff3.eval_aSub,Aff3.eval_aAdd,Aff3.eval_aC,hp];omega
    . dsimp only;omega
  . cases hopt
    have hmE:=Aff3.eval_aHalf (k:=k) (m:=m) hv3
    have hcE:=Aff3.eval_aHalf (k:=k) (m:=m) hv4
    have h9:9<=p:=hp3 (by omega)
    have hrem_0:(0 : ℤ)<=((((r12+11) % 12 / 2) % 2 : ℕ) : ℤ):=by omega
    have hrem_1:((((r12+11) % 12 / 2) % 2 : ℕ) : ℤ)<=1:=by omega
    intro sp hmem
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    . dsimp only;simp only[Aff3.eval_aAdd,Aff3.eval_aC,Aff3.eval_aSub,hp] at hmE hcE ⊢;omega
    . dsimp only;simp only[Aff3.eval_aSub,Aff3.eval_aC,hp] at hmE ⊢;omega
    . dsimp only;simp only[Aff3.eval_aSub,Aff3.eval_aAdd,Aff3.eval_aC,hp] at hmE hcE ⊢;omega
    . dsimp only;simp only[Aff3.eval_aSub,Aff3.eval_aC,hp];omega
    . dsimp only;omega
  . cases hopt
    have hhE:=Aff3.eval_aHalf (k:=k) (m:=m) hvp
    have hrem_le:((r6 % 2 : ℕ) : ℤ)<=1:=by omega
    intro sp hmem
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hmem
    have hrem_0:(0 : ℤ)<=((r6 % 2 : ℕ) : ℤ):=by omega
    rcases hmem with rfl | rfl <;> (dsimp only;omega)
def Zb (p L Mm1:Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) (sp:SymPiece) :
    Option (List SymPiece):=
  let pm1:=aSub p (aC 1)
  let rhs:=aSub pm1 sp.off
  if sp.sl=0 then
    if rhs==aC 0 then some [⟨sp.lo,sp.hi,0,Mm1⟩]
    else if zm rhs 1 kmin plo qlo dlo phi qhi dhi||
            zJ rhs (-1) kmin plo qlo dlo phi qhi dhi then
      some [⟨sp.lo,sp.hi,0,aAdd L sp.off⟩]
    else none
  else if decide (rhs.c0 % sp.sl=0)&&decide (rhs.c1 % sp.sl=0)&&decide (rhs.c2 % sp.sl=0) then
    let js:Aff3:=⟨rhs.c0 / sp.sl,rhs.c1 / sp.sl,rhs.c2 / sp.sl⟩
    if zm (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi&&
       zm (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi then
      let pre:=if zm (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi
                 then [⟨sp.lo,js,sp.sl,aAdd L sp.off⟩]
                 else if zJ (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi then []
                 else []
      let mid:=[⟨js,aAdd js (aC 1),0,Mm1⟩]
      let post:=if zm (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi
                  then [⟨aAdd js (aC 1),sp.hi,sp.sl,aAdd L sp.off⟩]
                  else []
      if (zm (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi||
          zJ (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi)&&
         (zm (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi||
          zJ (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi) then
        some (pre++mid++post)
      else none
    else if zJ (aSub js sp.lo) (-1) kmin plo qlo dlo phi qhi dhi||
            zm (aSub js sp.hi) 0 kmin plo qlo dlo phi qhi dhi then
      some [⟨sp.lo,sp.hi,sp.sl,aAdd L sp.off⟩]
    else none
  else
    if (decide (sp.sl % 2=0)&&decide (rhs.c1 % 2=0)&&decide (rhs.c2 % 2=0)&&decide (rhs.c0 % 2 ≠ 0)) then
      some [⟨sp.lo,sp.hi,sp.sl,aAdd L sp.off⟩]
    else none
def Zq {α β : Type*} (f : α->Option (List β)):List α->Option (List β)
  | []=>some []
  | a :: as=>
    match f a,Zq f as with
    | some xs,some ys=>some (xs++ys)
    | _,_=>none
def ki (isLast m1End:Bool) (md:Fin 3) (p:Aff3) (r6 r12 : ℕ) (s:Fin 4)
    (L Mm1:Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ):Option (List SymPiece):=
  if !isLast then
    match md.1 with
    | 0=>some [⟨aC 0,p,1,L⟩]
    | 1=>some [⟨aC 0,p,-1,aAdd L (aSub p (aC 1))⟩]
    | _=>
      match symQueensAff p r6 r12 s with
      | none=>none
      | some qp=>some (qp.map fun sp=>⟨sp.lo,sp.hi,sp.sl,aAdd L sp.off⟩)
  else
    match md.1 with
    | 0=>
      if m1End then some [⟨aC 0,aSub p (aC 1),1,L⟩,⟨aSub p (aC 1),p,0,Mm1⟩]
      else some [⟨aC 0,aC 1,0,Mm1⟩,⟨aC 1,p,1,aSub L (aC 1)⟩]
    | 1=>
      if m1End then some [⟨aC 0,aSub p (aC 1),-1,aAdd L (aSub p (aC 2))⟩,⟨aSub p (aC 1),p,0,Mm1⟩]
      else some [⟨aC 0,aC 1,0,Mm1⟩,⟨aC 1,p,-1,aAdd L (aSub p (aC 1))⟩]
    | _=>
      match symQueensAff p r6 r12 s with
      | none=>none
      | some qp=>Zq (Zb p L Mm1 kmin plo qlo dlo phi qhi dhi) qp
def zbi (kmin plo qlo dlo phi qhi dhi : ℤ) (p1 p2:SymPiece):Option (List SymPiece):=
  let loOpt:Option Aff3:=
    if p1.lo==p2.lo then some p1.lo
    else if zp p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi then some p1.lo
    else if zp p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi then some p2.lo
    else none
  let hiOpt:Option Aff3:=
    if p1.hi==p2.hi then some p1.hi
    else if zp p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi then some p1.hi
    else if zp p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi then some p2.hi
    else none
  match loOpt,hiOpt with
  | some lo,some hi=>
    if zp lo hi 0 kmin plo qlo dlo phi qhi dhi then some []
    else some [⟨lo,hi,p1.sl - p2.sl,aSub p1.off p2.off⟩]
  | _,_=>none
def subAff (pa pb:List SymPiece) (kmin plo qlo dlo phi qhi dhi : ℤ):Option (List SymPiece):=
  Zq (fun p1=>Zq (zbi kmin plo qlo dlo phi qhi dhi p1) pb) pa
lemma ZS {α β : Type*} {f : α->Option (List β)} {l:List α} {out:List β}
    (h:Zq f l=some out) {a : α} (ha:a ∈ l) :
    ∃ xs,f a=some xs ∧ ∀ b ∈ xs,b ∈ out:=by
  induction l generalizing out with
  | nil=>cases ha
  | cons x xs ih=>
    simp only[Zq] at h
    cases hfx:f x with
    | none=>rw[hfx] at h;cases h
    | some ys=>
      rw[hfx] at h
      cases hfr:Zq f xs with
      | none=>rw[hfr] at h;cases h
      | some zs=>
        rw[hfr] at h;cases h
        rcases List.mem_cons.mp ha with rfl | hmem
        . exact ⟨ys,hfx,fun b hb=>List.mem_append_left zs hb⟩
        . rcases ih hfr hmem with ⟨ws,hfw,hsub⟩
          exact ⟨ws,hfw,fun b hb=>List.mem_append_right ys (hsub b hb)⟩
lemma subAff_cov {pa pb out:List SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ} {p : ℕ}
    { fa fb : ℕ->ℤ}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hca:SymCov pa k m p fa) (hcb:SymCov pb k m p fb)
    (hopt:subAff pa pb kmin plo qlo dlo phi qhi dhi=some out) :
    SymCov out k m p (fun j=>fa j - fb j):=by
  intro j hj
  rcases hca j hj with ⟨p1,hm1,h01,hlo1,hhi1,hev1⟩
  rcases hcb j hj with ⟨p2,hm2,h02,hlo2,hhi2,hev2⟩
  rcases ZS hopt hm1 with ⟨row,hrow,hrow_sub⟩
  rcases ZS hrow hm2 with ⟨cell,hcell,hcell_sub⟩
  simp only[zbi] at hcell
  generalize hL:(if (p1.lo==p2.lo)=true then some p1.lo
    else if zp p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi=true then some p1.lo
    else if zp p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi=true then some p2.lo
    else none)=loOpt at hcell
  generalize hH:(if (p1.hi==p2.hi)=true then some p1.hi
    else if zp p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi=true then some p1.hi
    else if zp p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi=true then some p2.hi
    else none)=hiOpt at hcell
  cases loOpt with
  | none=>cases hcell
  | some lo=>
    cases hiOpt with
    | none=>cases hcell
    | some hi=>
      have hlo_ok:0<=lo.eval k m ∧ (lo.eval k m).toNat<=j:=by
        by_cases c0:(p1.lo==p2.lo)=true
        . rw[if_pos c0] at hL;cases hL;exact ⟨h01,hlo1⟩
        . rw[if_neg c0] at hL
          by_cases c1:zp p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi=true
          . rw[if_pos c1] at hL;cases hL;exact ⟨h01,hlo1⟩
          . rw[if_neg c1] at hL
            by_cases c2:zp p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi=true
            . rw[if_pos c2] at hL;cases hL;exact ⟨h02,hlo2⟩
            . rw[if_neg c2] at hL;cases hL
      have hhi_ok:j < (hi.eval k m).toNat:=by
        by_cases c0:(p1.hi==p2.hi)=true
        . rw[if_pos c0] at hH;cases hH;exact hhi1
        . rw[if_neg c0] at hH
          by_cases c1:zp p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi=true
          . rw[if_pos c1] at hH;cases hH;exact hhi1
          . rw[if_neg c1] at hH
            by_cases c2:zp p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi=true
            . rw[if_pos c2] at hH;cases hH;exact hhi2
            . rw[if_neg c2] at hH;cases hH
      by_cases hemp:zp lo hi 0 kmin plo qlo dlo phi qhi dhi=true
      . exfalso
        have hle:=zG hqlo hqhi hk hlo hhi hemp;omega
      . dsimp only at hcell;rw[if_neg hemp] at hcell;cases hcell
        refine ⟨⟨lo,hi,p1.sl - p2.sl,aSub p1.off p2.off⟩,
          hrow_sub _ (hcell_sub _ (by simp)),hlo_ok.1,hlo_ok.2,hhi_ok,?_⟩
        dsimp only;rw[Aff3.eval_aSub,hev1,hev2];ring
lemma ZX {pAff L Mm1:Aff3} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    { p Lnat Mm1nat j : ℕ} {sp:SymPiece} {out:List SymPiece}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hp:pAff.eval k m=(p : ℤ)) (hL:L.eval k m=(Lnat : ℤ)) (hM:Mm1.eval k m=(Mm1nat : ℤ))
    (hp_pos:1<=p)
    (h0:0<=sp.lo.eval k m) (hjlo:(sp.lo.eval k m).toNat<=j) (hjhi:j < (sp.hi.eval k m).toNat)
    (hopt:Zb pAff L Mm1 kmin plo qlo dlo phi qhi dhi sp=some out) :
    ∃ sp' ∈ out,0<=sp'.lo.eval k m ∧ (sp'.lo.eval k m).toNat<=j ∧ j < (sp'.hi.eval k m).toNat ∧
      (if sp.sl * (j : ℤ)+sp.off.eval k m=((p - 1 : ℕ) : ℤ) then (Mm1nat : ℤ)
       else (Lnat : ℤ)+(sp.sl * (j : ℤ)+sp.off.eval k m))=
      sp'.sl * (j : ℤ)+sp'.off.eval k m:=by
  simp only[Zb] at hopt
  have hpm1:(aSub pAff (aC 1)).eval k m=((p - 1 : ℕ) : ℤ):=by
    rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega
  by_cases hsl0:sp.sl=0
  . rw[if_pos hsl0] at hopt
    by_cases hrhs0:(aSub (aSub pAff (aC 1)) sp.off==aC 0)=true
    . rw[if_pos hrhs0] at hopt;cases hopt
      have hEq:aSub (aSub pAff (aC 1)) sp.off=aC 0:=beq_iff_eq.mp hrhs0
      have hval:sp.off.eval k m=((p - 1 : ℕ) : ℤ):=by
        have:=congrArg (fun x=>Aff3.eval x k m) hEq
        rw[Aff3.eval_aSub,hpm1,Aff3.eval_aC] at this;omega
      refine ⟨⟨sp.lo,sp.hi,0,Mm1⟩,by simp,h0,hjlo,hjhi,?_⟩
      dsimp only;rw[hsl0,zero_mul,zero_add,hval,if_pos rfl,hM];simp
    . rw[if_neg hrhs0] at hopt
      by_cases hrhs_ne:(zm (aSub (aSub pAff (aC 1)) sp.off) 1 kmin plo qlo dlo phi qhi dhi||
          zJ (aSub (aSub pAff (aC 1)) sp.off) (-1) kmin plo qlo dlo phi qhi dhi)=true
      . rw[if_pos hrhs_ne] at hopt;cases hopt
        have hne:sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ):=by
          simp only[BO] at hrhs_ne
          rcases hrhs_ne with h1 | h2
          . have:=zo hqlo hqhi hk hlo hhi h1
            rw[Aff3.eval_aSub,hpm1] at this;omega
          . have:=zE hqlo hqhi hk hlo hhi h2
            rw[Aff3.eval_aSub,hpm1] at this;omega
        refine ⟨⟨sp.lo,sp.hi,0,aAdd L sp.off⟩,by simp,h0,hjlo,hjhi,?_⟩
        dsimp only;rw[hsl0,zero_mul,zero_add,if_neg hne,Aff3.eval_aAdd,hL];ring
      . rw[if_neg hrhs_ne] at hopt;cases hopt
  . rw[if_neg hsl0] at hopt
    let rhs:=aSub (aSub pAff (aC 1)) sp.off
    by_cases hdiv:(decide (rhs.c0 % sp.sl=0)&&decide (rhs.c1 % sp.sl=0)&&decide (rhs.c2 % sp.sl=0))=true
    . rw[if_pos hdiv] at hopt
      simp only[BA,DT] at hdiv
      rcases hdiv with ⟨⟨hd0,hd1⟩,hd2⟩
      let js:Aff3:=⟨rhs.c0 / sp.sl,rhs.c1 / sp.sl,rhs.c2 / sp.sl⟩
      have hjs_mul:sp.sl * js.eval k m=((p - 1 : ℕ) : ℤ) - sp.off.eval k m:=by
        have h0':sp.sl * (rhs.c0 / sp.sl)=rhs.c0:=Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd0)
        have h1':sp.sl * (rhs.c1 / sp.sl)=rhs.c1:=Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd1)
        have h2':sp.sl * (rhs.c2 / sp.sl)=rhs.c2:=Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd2)
        have h1k:sp.sl * (rhs.c1 / sp.sl * k)=rhs.c1 * k:=by rw[← mul_assoc,h1']
        have h2m:sp.sl * (rhs.c2 / sp.sl * m)=rhs.c2 * m:=by rw[← mul_assoc,h2']
        have hev:sp.sl * js.eval k m=rhs.eval k m:=by
          simp only[js,Aff3.eval];rw[mul_add,mul_add,h0',h1k,h2m]
        rw[hev];dsimp only[rhs];rw[Aff3.eval_aSub,hpm1]
      by_cases hin:(zm (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi&&
          zm (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi)=true
      . rw[if_pos hin] at hopt
        by_cases hdec:((zm (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi||
            zJ (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi)&&
            (zm (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi||
            zJ (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi))=true
        . rw[if_pos hdec] at hopt;cases hopt
          simp only[BA,BO] at hin hdec
          have hjs_ge:sp.lo.eval k m<=js.eval k m:=by
            have:=zo hqlo hqhi hk hlo hhi hin.1;rw[Aff3.eval_aSub] at this;omega
          have hjs_lt:js.eval k m+1<=sp.hi.eval k m:=by
            have:=zo hqlo hqhi hk hlo hhi hin.2;rw[Aff3.eval_aSub] at this;omega
          have hjs0:0<=js.eval k m:=by omega
          by_cases hlt:(j : ℤ) < js.eval k m
          . have hpre_t:zm (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi=true:=by
              rcases hdec.1 with h1 | h2
              . exact h1
              . exfalso;have:=zE hqlo hqhi hk hlo hhi h2;rw[Aff3.eval_aSub] at this;omega
            have hne:sp.sl * (j : ℤ)+sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ):=by
              intro heq
              have h0z:sp.sl * ((j : ℤ) - js.eval k m)=0:=by
                have:=hjs_mul;linarith
              rcases mul_eq_zero.mp h0z with h | h <;> omega
            refine ⟨⟨sp.lo,js,sp.sl,aAdd L sp.off⟩,?_,h0,hjlo,by dsimp only;omega,?_⟩
            . dsimp only[js,rhs] at hpre_t ⊢;simp[hpre_t]
            . dsimp only;rw[if_neg hne,Aff3.eval_aAdd,hL];ring
          . by_cases heq:(j : ℤ)=js.eval k m
            . refine ⟨⟨js,aAdd js (aC 1),0,Mm1⟩,by dsimp only[js,rhs];simp,hjs0,by dsimp only;omega,by dsimp only;rw[Aff3.eval_aAdd,Aff3.eval_aC];omega,?_⟩
              dsimp only;rw[heq,hjs_mul];simp[hM]
            . have hpost_t:zm (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi=true:=by
                rcases hdec.2 with h1 | h2
                . exact h1
                . exfalso;have:=zE hqlo hqhi hk hlo hhi h2;rw[Aff3.eval_aSub] at this;omega
              have hne:sp.sl * (j : ℤ)+sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ):=by
                intro hq
                have h0z:sp.sl * ((j : ℤ) - js.eval k m)=0:=by
                  have:=hjs_mul;linarith
                rcases mul_eq_zero.mp h0z with h | h <;> omega
              refine ⟨⟨aAdd js (aC 1),sp.hi,sp.sl,aAdd L sp.off⟩,?_,
                by dsimp only;rw[Aff3.eval_aAdd,Aff3.eval_aC];omega,by dsimp only;rw[Aff3.eval_aAdd,Aff3.eval_aC];omega,hjhi,?_⟩
              . dsimp only[js,rhs] at hpost_t ⊢;simp[hpost_t]
              . dsimp only;rw[if_neg hne,Aff3.eval_aAdd,hL];ring
        . rw[if_neg hdec] at hopt;cases hopt
      . rw[if_neg hin] at hopt
        by_cases hout:(zJ (aSub js sp.lo) (-1) kmin plo qlo dlo phi qhi dhi||
            zm (aSub js sp.hi) 0 kmin plo qlo dlo phi qhi dhi)=true
        . rw[if_pos hout] at hopt;cases hopt
          have hne:sp.sl * (j : ℤ)+sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ):=by
            intro hq
            have hjeq:(j : ℤ)=js.eval k m:=by
              have h0z:sp.sl * ((j : ℤ) - js.eval k m)=0:=by
                have:=hjs_mul;linarith
              rcases mul_eq_zero.mp h0z with h | h <;> omega
            simp only[BO] at hout
            rcases hout with h1 | h2
            . have:=zE hqlo hqhi hk hlo hhi h1;rw[Aff3.eval_aSub] at this;omega
            . have:=zo hqlo hqhi hk hlo hhi h2;rw[Aff3.eval_aSub] at this;omega
          refine ⟨⟨sp.lo,sp.hi,sp.sl,aAdd L sp.off⟩,by simp,h0,hjlo,hjhi,?_⟩
          dsimp only;rw[if_neg hne,Aff3.eval_aAdd,hL];ring
        . rw[if_neg hout] at hopt;cases hopt
    . rw[if_neg hdiv] at hopt
      by_cases hpar:(decide (sp.sl % 2=0)&&decide (rhs.c1 % 2=0)&&decide (rhs.c2 % 2=0)&&decide (rhs.c0 % 2 ≠ 0))=true
      . rw[if_pos hpar] at hopt;cases hopt
        simp only[BA,DT] at hpar
        rcases hpar with ⟨⟨⟨hsl2,hc1⟩,hc2⟩,hc0⟩
        have hne:sp.sl * (j : ℤ)+sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ):=by
          intro hq
          have hrhs_eq:rhs.eval k m=sp.sl * (j : ℤ):=by
            dsimp only[rhs];rw[Aff3.eval_aSub,hpm1];omega
          have hmul_j:(sp.sl * (j : ℤ)) % 2=0:=by rw[Int.mul_emod,hsl2];simp
          have hmul1:(rhs.c1 * k) % 2=0:=by rw[Int.mul_emod,hc1];simp
          have hmul2:(rhs.c2 * m) % 2=0:=by rw[Int.mul_emod,hc2];simp
          simp only[Aff3.eval] at hrhs_eq
          omega
        refine ⟨⟨sp.lo,sp.hi,sp.sl,aAdd L sp.off⟩,by simp,h0,hjlo,hjhi,?_⟩
        dsimp only;rw[if_neg hne,Aff3.eval_aAdd,hL];ring
      . rw[if_neg hpar] at hopt;cases hopt
lemma zy {isLast m1End:Bool} {md:Fin 3} {pAff L Mm1:Aff3} {r6 r12 : ℕ} {s:Fin 4}
    { kmin plo qlo dlo phi qhi dhi k m : ℤ} {p Lnat Mm1nat : ℕ} {pcs:List SymPiece}
    (hqlo:0 < qlo) (hqhi:0 < qhi)
    (hk:kmin<=k) (hlo:plo * k+dlo<=qlo * m) (hhi:qhi * m<=phi * k+dhi)
    (hp:pAff.eval k m=(p : ℤ)) (hL:L.eval k m=(Lnat : ℤ)) (hM:Mm1.eval k m=(Mm1nat : ℤ))
    (hr6:p % 6=r6) (hr12:(p % 6=2 ∨ p % 6=3)->p % 12=r12)
    (hp2:p % 6=2->8<=p) (hp3:p % 6=3->9<=p)
    (hopt:ki isLast m1End md pAff r6 r12 s L Mm1 kmin plo qlo dlo phi qhi dhi=some pcs) :
    SymCov pcs k m p (fun j=>(zw p Lnat Mm1nat isLast m1End md s j : ℤ)):=by
  have hhi_le:∀ raw,zz pAff r6 r12=some raw->∀ sp ∈ raw,sp.hi.eval k m<=(p : ℤ):=
    fun raw hr=>Zz hp hr6 hr12 hp2 hp3 hr
  cases isLast with
  | false=>
    simp only[ki,Bool.not_false,↓reduceIte] at hopt
    rcases md with ⟨mv,hmv⟩
    match mv with
    | 0=>
      cases hopt;intro j hj
      refine ⟨⟨aC 0,pAff,1,L⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by rw[hp];omega,?_⟩
      simp only[zw,bandMap,Bool.not_false,↓reduceIte,hL];omega
    | 1=>
      cases hopt;intro j hj
      refine ⟨⟨aC 0,pAff,-1,aAdd L (aSub pAff (aC 1))⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by rw[hp];omega,?_⟩
      simp only[zw,bandMap,Bool.not_false,↓reduceIte,Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,hL,hp];omega
    | 2=>
      cases hq:symQueensAff pAff r6 r12 s with
      | none=>rw[hq] at hopt;cases hopt
      | some qp=>
        rw[hq] at hopt;cases hopt
        have hcovQ:=symQueensAff_cov hp hr6 hr12 hp2 hp3 hhi_le hq
        intro j hj
        rcases hcovQ j hj with ⟨sp,hmem,h0,hjlo,hjhi,hev⟩
        dsimp only at hev
        refine ⟨⟨sp.lo,sp.hi,sp.sl,aAdd L sp.off⟩,List.mem_map.mpr ⟨sp,hmem,rfl⟩,h0,hjlo,hjhi,?_⟩
        dsimp only;simp only[zw,bandMap,Bool.not_false,↓reduceIte,Aff3.eval_aAdd,hL]
        omega
    | n+3=>omega
  | true=>
    simp only[ki,Bool.not_true,BF,↓reduceIte] at hopt
    rcases md with ⟨mv,hmv⟩
    match mv with
    | 0=>
      cases m1End with
      | true=>
        cases hopt;intro j hj
        by_cases he:j=p - 1
        . refine ⟨⟨aSub pAff (aC 1),pAff,0,Mm1⟩,by simp,by rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega,
            by rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega,by rw[hp];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_pos he,hM];omega
        . refine ⟨⟨aC 0,aSub pAff (aC 1),1,L⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],
            by rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_neg he,hL];omega
      | false=>
        cases hopt;intro j hj
        by_cases he:j=0
        . refine ⟨⟨aC 0,aC 1,0,Mm1⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by simp[Aff3.eval_aC];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_pos he,hM];omega
        . refine ⟨⟨aC 1,pAff,1,aSub L (aC 1)⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC];omega,
            by rw[hp];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_neg he,Aff3.eval_aSub,Aff3.eval_aC,hL];omega
    | 1=>
      cases m1End with
      | true=>
        cases hopt;intro j hj
        by_cases he:j=p - 1
        . refine ⟨⟨aSub pAff (aC 1),pAff,0,Mm1⟩,by simp,by rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega,
            by rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega,by rw[hp];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_pos he,hM];omega
        . refine ⟨⟨aC 0,aSub pAff (aC 1),-1,aAdd L (aSub pAff (aC 2))⟩,by simp,by simp[Aff3.eval_aC],
            by simp[Aff3.eval_aC],by rw[Aff3.eval_aSub,Aff3.eval_aC,hp];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_neg he,Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,hL,hp];omega
      | false=>
        cases hopt;intro j hj
        by_cases he:j=0
        . refine ⟨⟨aC 0,aC 1,0,Mm1⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by simp[Aff3.eval_aC];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_pos he,hM];omega
        . refine ⟨⟨aC 1,pAff,-1,aAdd L (aSub pAff (aC 1))⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC];omega,
            by rw[hp];omega,?_⟩
          simp only[zw,Bool.not_true,BF,↓reduceIte,if_neg he,Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,hL,hp];omega
    | 2=>
      cases hq:symQueensAff pAff r6 r12 s with
      | none=>rw[hq] at hopt;cases hopt
      | some qp=>
        rw[hq] at hopt
        have hcovQ:=symQueensAff_cov hp hr6 hr12 hp2 hp3 hhi_le hq
        intro j hj
        rcases hcovQ j hj with ⟨sp,hmem,h0,hjlo,hjhi,hev⟩
        dsimp only at hev
        rcases ZS hopt hmem with ⟨sub,hsub,hsub_in⟩
        rcases ZX hqlo hqhi hk hlo hhi hp hL hM (by omega) h0 hjlo hjhi hsub with
          ⟨sp',hsp'm,h0',hjlo',hjhi',hev'⟩
        refine ⟨sp',hsub_in sp' hsp'm,h0',hjlo',hjhi',?_⟩
        dsimp only;simp only[zw,Bool.not_true,BF,↓reduceIte]
        by_cases hv:zC p s j=p - 1
        . rw[if_pos hv]
          have hcond:sp.sl * (j : ℤ)+sp.off.eval k m=((p - 1 : ℕ) : ℤ):=by rw[← hev,hv]
          rw[if_pos hcond] at hev';exact hev'
        . rw[if_neg hv]
          have hcond:sp.sl * (j : ℤ)+sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ):=by rw[← hev];omega
          rw[if_neg hcond,← hev] at hev';push_cast;exact hev'
    | n+3=>omega
structure BandSpec where
  aAff:Aff3
  p1Aff:Aff3
  p2Aff:Aff3
  hAff:Aff3
  ra6 : ℕ
  ra12 : ℕ
  rp1_6 : ℕ
  rp1_12 : ℕ
  rp2_6 : ℕ
  rp2_12 : ℕ
  nBands : ℕ
  hs : ℕ
  m1End:Bool
  g1:Fin 3->ℕ
  g2:Fin 3->ℕ
  g3:Fin 3->ℕ
  m1:Fin 3->Fin 3
  m2:Fin 3->Fin 3
  m3:Fin 3->Fin 3
  s1:Fin 4
  s2:Fin 4
  s3:Fin 4
  kmin : ℤ
  plo : ℤ
  qlo : ℤ
  dlo : ℤ
  phi : ℤ
  qhi : ℤ
  dhi : ℤ
def BandSpec.use1 (sp:BandSpec):Bool:=sp.p1Aff !=aC 0
def BandSpec.use2 (sp:BandSpec):Bool:=sp.p2Aff !=aC 0
def BandSpec.use3 (sp:BandSpec):Bool:=sp.aAff !=aC 0
def BandSpec.roleSlot (sp:BandSpec) (r:Fin 9) : ℕ:=
  match r.1 with
  | 0=>sp.g1 0 | 1=>sp.g1 1 | 2=>sp.g1 2
  | 3=>sp.g2 0 | 4=>sp.g2 1 | 5=>sp.g2 2
  | 6=>sp.g3 0 | 7=>sp.g3 1 | _=>sp.g3 2
def BandSpec.roleActive (sp:BandSpec) (r:Fin 9):Bool:=
  if r.1 < 3 then sp.use1 else if r.1 < 6 then sp.use2 else sp.use3
def BandSpec.roleSizeAff (sp:BandSpec) (r:Fin 9):Aff3:=
  if r.1 < 3 then sp.p1Aff else if r.1 < 6 then sp.p2Aff else sp.aAff
def fin9List:List (Fin 9):=[0,1,2,3,4,5,6,7,8]
lemma qY (r:Fin 9):r ∈ fin9List:=by
  fin_cases r <;> simp[fin9List]
def BandSpec.slotRole (sp:BandSpec) (bi : ℕ):Option (Fin 9):=
  fin9List.find? fun r=>sp.roleActive r&&decide (sp.roleSlot r=bi)
def BandSpec.slotSizeAff (sp:BandSpec) (bi : ℕ):Aff3:=
  match sp.slotRole bi with
  | some r=>sp.roleSizeAff r
  | none=>aC 0
def BandSpec.slotStartAff (sp:BandSpec) : ℕ->Aff3
  | 0=>if sp.hs=0 then aAdd (aAdd sp.p1Aff sp.p2Aff) sp.hAff else aAdd sp.p1Aff sp.p2Aff
  | bi+1=>
    let prev:=sp.slotStartAff bi
    let sz:=sp.slotSizeAff bi
    let nxt:=aAdd prev sz
    if bi+1=sp.hs then aAdd nxt sp.hAff else nxt
def BandSpec.LHAff (sp:BandSpec):Aff3:=
  if sp.hs=0 then aAdd sp.p1Aff sp.p2Aff
  else if sp.hs=sp.nBands then aAdd (sp.slotStartAff (sp.nBands - 1)) (aSub (sp.slotSizeAff (sp.nBands - 1)) (aC 1))
  else aAdd (sp.slotStartAff (sp.hs - 1)) (sp.slotSizeAff (sp.hs - 1))
def BandSpec.MAff (sp:BandSpec):Aff3:=
  aAdd (aAdd (aSc 3 sp.aAff) (aSc 5 (aAdd sp.p1Aff sp.p2Aff))) sp.hAff
def BandSpec.buildTaggedPcs (sp:BandSpec):Option (List (Fin 13 × SymPiece)):=
  let MAff:=sp.MAff
  let Mm1:=aSub MAff (aC 1)
  let Mm2:=aSub MAff (aC 2)
  let lastB:=sp.nBands - 1
  let sub:=fun pa pb=>subAff pa pb sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let mkBand:=fun (bi : ℕ) (md:Fin 3) (pA:Aff3) (r6 r12 : ℕ) (s:Fin 4)=>
    ki (decide (bi=lastB)) sp.m1End md pA r6 r12 s (sp.slotStartAff bi) Mm1
      sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let g1Opt:Option (List (Fin 13 × SymPiece)):=
    if !sp.use1 then some []
    else do
      let x1 ← mkBand (sp.g1 0) (sp.m1 0) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let y1 ← mkBand (sp.g1 1) (sp.m1 1) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let z1 ← mkBand (sp.g1 2) (sp.m1 2) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let i1:=[⟨aC 0,sp.p1Aff,1,aC 0⟩]
      let t1:=[⟨aC 0,sp.p1Aff,-1,Mm2⟩]
      let d1 ← sub x1 t1
      let d2 ← sub y1 x1
      let d3 ← sub z1 y1
      let d4 ← sub i1 z1
      some ([(0,⟨aC 0,sp.p1Aff,-2,Mm2⟩)]++
            d1.map (1,·)++d2.map (2,·)++d3.map (3,·)++d4.map (4,·))
  let g2Opt:Option (List (Fin 13 × SymPiece)):=
    if !sp.use2 then some []
    else do
      let x2 ← mkBand (sp.g2 0) (sp.m2 0) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let y2 ← mkBand (sp.g2 1) (sp.m2 1) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let z2 ← mkBand (sp.g2 2) (sp.m2 2) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let i2:=[⟨aC 0,sp.p2Aff,1,sp.p1Aff⟩]
      let t2:=[⟨aC 0,sp.p2Aff,-1,aSub Mm2 sp.p1Aff⟩]
      let d6 ← sub x2 t2
      let d7 ← sub y2 x2
      let d8 ← sub z2 y2
      let d9 ← sub i2 z2
      some ([(5,⟨aC 0,sp.p2Aff,-2,aSub Mm2 (aSc 2 sp.p1Aff)⟩)]++
            d6.map (6,·)++d7.map (7,·)++d8.map (8,·)++d9.map (9,·))
  let g3Opt:Option (List (Fin 13 × SymPiece)):=
    if !sp.use3 then some []
    else do
      let x3 ← mkBand (sp.g3 0) (sp.m3 0) sp.aAff sp.ra6 sp.ra12 sp.s3
      let y3 ← mkBand (sp.g3 1) (sp.m3 1) sp.aAff sp.ra6 sp.ra12 sp.s3
      let z3 ← mkBand (sp.g3 2) (sp.m3 2) sp.aAff sp.ra6 sp.ra12 sp.s3
      let d10 ← sub y3 x3
      let d11 ← sub z3 y3
      let d12 ← sub x3 z3
      some (d10.map (10,·)++d11.map (11,·)++d12.map (12,·))
  match g1Opt,g2Opt,g3Opt with
  | some p1s,some p2s,some p3s=>some (p1s++p2s++p3s)
  | _,_,_=>none
def BandSpec.preOk (sp:BandSpec):Bool:=
  let ge:=fun L rhs=>zm L rhs sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let activeRoles:=fin9List.filter sp.roleActive
  let slotsOk:=
    decide (0 < sp.nBands)&&decide (sp.hs<=sp.nBands)&&
    decide (activeRoles.length=sp.nBands)&&
    activeRoles.all (fun r=>decide (sp.roleSlot r < sp.nBands))&&
    (List.range sp.nBands).all (fun bi=>
      match sp.slotRole bi with
      | some r=>decide (sp.roleSlot r=bi)
      | none=>false)&&
    activeRoles.all (fun r1=>activeRoles.all (fun r2=>
      decide (r1=r2)||decide (sp.roleSlot r1 ≠ sp.roleSlot r2)))
  let sizesOk:=
    decide (0 < sp.qlo)&&decide (0 < sp.qhi)&&
    ge sp.aAff 0&&ge sp.p1Aff 0&&ge sp.p2Aff 0&&ge sp.hAff 0&&
    (!sp.use1||(ge sp.p1Aff 1&&(decide (sp.rp1_6 ≠ 2)||ge sp.p1Aff 8)&&(decide (sp.rp1_6 ≠ 3)||ge sp.p1Aff 9)))&&
    (!sp.use2||(ge sp.p2Aff 1&&(decide (sp.rp2_6 ≠ 2)||ge sp.p2Aff 8)&&(decide (sp.rp2_6 ≠ 3)||ge sp.p2Aff 9)))&&
    (!sp.use3||(ge sp.aAff 1&&(decide (sp.ra6 ≠ 2)||ge sp.aAff 8)&&(decide (sp.ra6 ≠ 3)||ge sp.aAff 9)))
  let endOk:=
    let lastStart:=sp.slotStartAff (sp.nBands - 1)
    let lastSz:=sp.slotSizeAff (sp.nBands - 1)
    let endPos:=aAdd lastStart (aSub lastSz (aC 1))
    let endPosH:=if sp.hs=sp.nBands then aAdd endPos sp.hAff else endPos
    let bAff:=aAdd sp.p1Aff sp.p2Aff
    endPosH==aSub (aSub sp.MAff (aC 1)) bAff
  slotsOk&&sizesOk&&endOk
def Zl (sp:BandSpec):Bool:=
  if sp.preOk then
    match sp.buildTaggedPcs with
    | some tpcs=>checkTrapezoidBool (tpcs.map Prod.snd) sp.hAff sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
    | none=>false
  else false
set_option maxHeartbeats 800000 in
lemma Za (sp:BandSpec) (hcheck:Zl sp=true)
    { ks_H:List ℕ} (hG:zd ks_H)
    (k m : ℤ) (a p1 p2 : ℕ)
    (hk:sp.kmin<=k)
    (hlo:sp.plo * k+sp.dlo<=sp.qlo * m)
    (hhi:sp.qhi * m<=sp.phi * k+sp.dhi)
    (ha_eq:sp.aAff.eval k m=(a : ℤ))
    (hp1_eq:sp.p1Aff.eval k m=(p1 : ℤ))
    (hp2_eq:sp.p2Aff.eval k m=(p2 : ℤ))
    (hh_eq:sp.hAff.eval k m=(ks_H.sum : ℤ))
    (hra6:a ≠ 0->a % 6=sp.ra6) (hra12:a ≠ 0->(a % 6=2 ∨ a % 6=3)->a % 12=sp.ra12)
    (hrp1_6:p1 ≠ 0->p1 % 6=sp.rp1_6) (hrp1_12:p1 ≠ 0->(p1 % 6=2 ∨ p1 % 6=3)->p1 % 12=sp.rp1_12)
    (hrp2_6:p2 ≠ 0->p2 % 6=sp.rp2_6) (hrp2_12:p2 ≠ 0->(p2 % 6=2 ∨ p2 % 6=3)->p2 % 12=sp.rp2_12) :
    zt (ks_H++List.replicate a 3) (List.replicate (p1+p2) 5):=by
  simp only[Zl] at hcheck
  by_cases hpre:sp.preOk=true
  . rw[if_pos hpre] at hcheck
    cases htp:sp.buildTaggedPcs with
    | none=>rw[htp] at hcheck;cases hcheck
    | some tpcs=>
      rw[htp] at hcheck
      simp only[BandSpec.preOk,BA] at hpre
      rcases hpre with ⟨⟨hslots,hsizes⟩,hendOk⟩
      simp only[BA,DT,LA,BO] at hslots hsizes
      rcases hslots with ⟨⟨⟨⟨⟨hnB_pos,hhs_le⟩,hact_len⟩,hact_lt⟩,hslot_bi⟩,hact_inj⟩
      rcases hsizes with ⟨⟨⟨⟨⟨⟨⟨⟨hqlo,hqhi⟩,ha0⟩,hp10⟩,hp20⟩,hh0⟩,hu1⟩,hu2⟩,hu3⟩
      have hge:=fun {L rhs} (hb:zm L rhs sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true)=>
        zo hqlo hqhi hk hlo hhi hb
      have hu1_pos:sp.use1=true->1<=p1:=by
        intro hu;rcases hu1 with h | h
        . rw[hu] at h;cases h
        . have:=hge h.1.1;omega
      have hu2_pos:sp.use2=true->1<=p2:=by
        intro hu;rcases hu2 with h | h
        . rw[hu] at h;cases h
        . have:=hge h.1.1;omega
      have hu3_pos:sp.use3=true->1<=a:=by
        intro hu;rcases hu3 with h | h
        . rw[hu] at h;cases h
        . have:=hge h.1.1;omega
      have hu1_zero:sp.use1=false->p1=0:=by
        intro hu;simp only[BandSpec.use1,bne_eq_false_iff_eq] at hu
        rw[hu,Aff3.eval_aC] at hp1_eq;omega
      have hu2_zero:sp.use2=false->p2=0:=by
        intro hu;simp only[BandSpec.use2,bne_eq_false_iff_eq] at hu
        rw[hu,Aff3.eval_aC] at hp2_eq;omega
      have hu3_zero:sp.use3=false->a=0:=by
        intro hu;simp only[BandSpec.use3,bne_eq_false_iff_eq] at hu
        rw[hu,Aff3.eval_aC] at ha_eq;omega
      have h23_aux:∀ {A:Aff3} {u:Bool} {r6 v : ℕ},A.eval k m=(v : ℤ)->(v ≠ 0->v % 6=r6)->
          (u=false->v=0)->
          ((!u)=true ∨ ((zm A 1 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true ∧
            (r6 ≠ 2 ∨ zm A 8 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true)) ∧
            (r6 ≠ 3 ∨ zm A 9 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true)))->
          (v % 6=2->8<=v) ∧ (v % 6=3->9<=v):=by
        intro A u r6 v heq hr6 hz hu
        have hnz:∀ hne:v ≠ 0,(r6 ≠ 2 ∨ zm A 8 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true) ∧
            (r6 ≠ 3 ∨ zm A 9 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true):=fun hne=>by
          have ht:u=true:=by cases h:u;exact absurd (hz h) hne;rfl
          rcases hu with hf |⟨⟨_,h2⟩,h3⟩;rw[ht] at hf;cases hf;exact ⟨h2,h3⟩
        exact ⟨fun h2=>by rcases (hnz (by omega)).1 with h | h;exact absurd ((hr6 (by omega)).symm.trans h2) h;have:=hge h;omega,
               fun h3=>by rcases (hnz (by omega)).2 with h | h;exact absurd ((hr6 (by omega)).symm.trans h3) h;have:=hge h;omega⟩
      have ⟨hp1_2,hp1_3⟩:=h23_aux hp1_eq hrp1_6 hu1_zero hu1
      have ⟨hp2_2,hp2_3⟩:=h23_aux hp2_eq hrp2_6 hu2_zero hu2
      have ⟨ha_2,ha_3⟩:=h23_aux ha_eq hra6 hu3_zero hu3
      let h:=ks_H.sum
      let b:=p1+p2
      let M:=3 * a+5 * b+h
      have hMAff:sp.MAff.eval k m=(M : ℤ):=by
        simp only[BandSpec.MAff,Aff3.eval_aAdd,Aff3.eval_aSc,ha_eq,hp1_eq,hp2_eq,hh_eq,M,b,h];push_cast;ring
      have hslot_sz_nonneg:∀ bi,0<=(sp.slotSizeAff bi).eval k m:=by
        intro bi;simp only[BandSpec.slotSizeAff]
        cases sp.slotRole bi with
        | none=>simp[Aff3.eval_aC]
        | some r=>
          simp only[BandSpec.roleSizeAff]
          split_ifs <;> omega
      have hslot_st_ge_b:∀ bi,(b : ℤ)<=(sp.slotStartAff bi).eval k m:=by
        intro bi
        induction bi with
        | zero=>
          simp only[BandSpec.slotStartAff]
          split_ifs <;> simp only[Aff3.eval_aAdd,hp1_eq,hp2_eq,hh_eq,b] <;> omega
        | succ n ih=>
          simp only[BandSpec.slotStartAff]
          have hs:=hslot_sz_nonneg n
          split_ifs <;> simp only[Aff3.eval_aAdd,hh_eq] <;> omega
      have hslot_st_mono:∀ bi1 bi2,bi1 < bi2->
          (sp.slotStartAff bi1).eval k m+(sp.slotSizeAff bi1).eval k m<=(sp.slotStartAff bi2).eval k m:=by
        intro bi1 bi2 hlt
        induction bi2 with
        | zero=>omega
        | succ n ih=>
          by_cases he:bi1=n
          . subst he
            simp only[BandSpec.slotStartAff]
            split_ifs <;> simp only[Aff3.eval_aAdd,hh_eq] <;> omega
          . have ih':=ih (by omega)
            have hs:=hslot_sz_nonneg n
            simp only[BandSpec.slotStartAff]
            split_ifs <;> simp only[Aff3.eval_aAdd,hh_eq] <;> omega
      have hrole_bi:∀ r:Fin 9,sp.roleActive r=true->
          sp.roleSlot r < sp.nBands ∧ sp.slotRole (sp.roleSlot r)=some r:=by
        intro r hr
        have hmem:r ∈ fin9List.filter sp.roleActive:=List.mem_filter.mpr ⟨qY r,hr⟩
        have hlt:=hact_lt r hmem
        refine ⟨hlt,?_⟩
        have hsr:=hslot_bi (sp.roleSlot r) (List.mem_range.mpr hlt)
        cases hq:sp.slotRole (sp.roleSlot r) with
        | none=>rw[hq] at hsr;cases hsr
        | some r'=>
          rw[hq] at hsr
          simp only[DT] at hsr
          have hr'_in:r' ∈ fin9List.filter sp.roleActive:=by
            have hf:=List.find?_some hq
            simp only[BA,DT] at hf
            exact List.mem_filter.mpr ⟨qY r',hf.1⟩
          have hinj:=hact_inj r hmem r' hr'_in
          rcases hinj with rfl | hne
          . rfl
          . exact absurd hsr.symm hne
      have hlast_sz_pos:1<=(sp.slotSizeAff (sp.nBands - 1)).eval k m:=by
        have hsr:=hslot_bi (sp.nBands - 1) (List.mem_range.mpr (by omega))
        cases hq:sp.slotRole (sp.nBands - 1) with
        | none=>rw[hq] at hsr;cases hsr
        | some r=>
          have hf:=List.find?_some hq
          simp only[BA,DT] at hf
          simp only[BandSpec.slotSizeAff,hq,BandSpec.roleSizeAff]
          simp only[BandSpec.roleActive] at hf
          split_ifs at hf ⊢
          . have:=hu1_pos hf.1;omega
          . have:=hu2_pos hf.1;omega
          . have:=hu3_pos hf.1;omega
      have hendEq:(if sp.hs=sp.nBands then
            (sp.slotStartAff (sp.nBands - 1)).eval k m+((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1)+(h : ℤ)
          else (sp.slotStartAff (sp.nBands - 1)).eval k m+((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1))=
          (M : ℤ) - 1 - (b : ℤ):=by
        have hEq:=beq_iff_eq.mp hendOk
        by_cases htop:sp.hs=sp.nBands
        . rw[if_pos htop] at hEq ⊢
          have hv:=congrArg (fun x=>Aff3.eval x k m) hEq
          simp only[Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,hMAff,hp1_eq,hp2_eq,hh_eq] at hv
          omega
        . rw[if_neg htop] at hEq ⊢
          have hv:=congrArg (fun x=>Aff3.eval x k m) hEq
          simp only[Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,hMAff,hp1_eq,hp2_eq] at hv
          omega
      have hM_pos:1<=M:=by
        have:=hslot_st_ge_b (sp.nBands - 1);omega
      let L_H : ℕ:=(sp.LHAff.eval k m).toNat
      have hLH_eval:sp.LHAff.eval k m=(L_H : ℤ):=by
        have hge_b:(b : ℤ)<=sp.LHAff.eval k m:=by
          simp only[BandSpec.LHAff]
          split_ifs with hz htop
          . simp only[Aff3.eval_aAdd,hp1_eq,hp2_eq,b];omega
          . have:=hslot_st_ge_b (sp.nBands - 1)
            simp only[Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC];omega
          . have:=hslot_st_ge_b (sp.hs - 1);have:=hslot_sz_nonneg (sp.hs - 1)
            simp only[Aff3.eval_aAdd];omega
        dsimp only[L_H];exact (Int.toNat_of_nonneg (by omega)).symm
      have hLH_lo:b<=L_H:=by
        have:(b : ℤ)<=sp.LHAff.eval k m:=by
          simp only[BandSpec.LHAff]
          split_ifs with hz htop
          . simp only[Aff3.eval_aAdd,hp1_eq,hp2_eq,b];omega
          . have:=hslot_st_ge_b (sp.nBands - 1)
            simp only[Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC];omega
          . have:=hslot_st_ge_b (sp.hs - 1);have:=hslot_sz_nonneg (sp.hs - 1)
            simp only[Aff3.eval_aAdd];omega
        omega
      have hLH_vs_slot:∀ bi < sp.nBands,
          (bi < sp.hs->(if bi=sp.nBands - 1 then (sp.slotStartAff bi).eval k m+(sp.slotSizeAff bi).eval k m - 1
                         else (sp.slotStartAff bi).eval k m+(sp.slotSizeAff bi).eval k m)<=(L_H : ℤ)) ∧
          (sp.hs<=bi->(L_H : ℤ)+(h : ℤ)<=(sp.slotStartAff bi).eval k m):=by
        intro bi hbi
        constructor
        . intro hlt
          by_cases htop:sp.hs=sp.nBands
          . have h1:sp.LHAff.eval k m=
                (sp.slotStartAff (sp.nBands - 1)).eval k m+((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1):=by
              simp only[BandSpec.LHAff,if_neg (by omega:sp.hs ≠ 0),if_pos htop,Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC]
            by_cases he:bi=sp.nBands - 1
            . subst he;rw[if_pos rfl];omega
            . rw[if_neg he];have hm:=hslot_st_mono bi (sp.nBands - 1) (by omega);omega
          . have hne0:sp.hs ≠ 0:=by omega
            have h1:sp.LHAff.eval k m=(sp.slotStartAff (sp.hs - 1)).eval k m+(sp.slotSizeAff (sp.hs - 1)).eval k m:=by
              simp only[BandSpec.LHAff,if_neg hne0,if_neg htop,Aff3.eval_aAdd]
            rw[if_neg (by omega:bi ≠ sp.nBands - 1)]
            by_cases he:bi=sp.hs - 1
            . subst he;omega
            . have hm:=hslot_st_mono bi (sp.hs - 1) (by omega);have hs0:=hslot_sz_nonneg (sp.hs - 1);omega
        . intro hge'
          have htop:sp.hs ≠ sp.nBands:=by omega
          have hst_hs:(L_H : ℤ)+(h : ℤ)<=(sp.slotStartAff sp.hs).eval k m:=by
            rcases Nat.eq_zero_or_pos sp.hs with hz | hpos
            . simp only[BandSpec.slotStartAff,BandSpec.LHAff,hz,↓reduceIte,Aff3.eval_aAdd,hp1_eq,hp2_eq,hh_eq,h] at hLH_eval ⊢
              omega
            . have hsucc:sp.hs=(sp.hs - 1)+1:=by omega
              have h1:(sp.slotStartAff sp.hs).eval k m=
                  (sp.slotStartAff (sp.hs - 1)).eval k m+(sp.slotSizeAff (sp.hs - 1)).eval k m+(h : ℤ):=by
                conv_lhs=>rw[hsucc]
                simp only[BandSpec.slotStartAff,show (sp.hs - 1)+1=sp.hs by omega,↓reduceIte,Aff3.eval_aAdd,hh_eq,h]
              have h2:sp.LHAff.eval k m=
                  (sp.slotStartAff (sp.hs - 1)).eval k m+(sp.slotSizeAff (sp.hs - 1)).eval k m:=by
                simp only[BandSpec.LHAff,if_neg (by omega:sp.hs ≠ 0),if_neg htop,Aff3.eval_aAdd]
              omega
          by_cases he:bi=sp.hs
          . subst he;exact hst_hs
          . have hm:=hslot_st_mono sp.hs bi (by omega)
            have hs0:=hslot_sz_nonneg sp.hs
            omega
      have hLH_hi:L_H+h+b+1<=M:=by
        by_cases he:sp.hs=sp.nBands
        . have h1:sp.LHAff.eval k m=
              (sp.slotStartAff (sp.nBands - 1)).eval k m+((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1):=by
            simp only[BandSpec.LHAff,if_neg (by omega:sp.hs ≠ 0),if_pos he,Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC]
          rw[if_pos he] at hendEq
          omega
        . have h1:=(hLH_vs_slot (sp.nBands - 1) (by omega)).2 (by omega)
          rw[if_neg he] at hendEq
          omega
      let Lslot : ℕ->ℕ:=fun bi=>((sp.slotStartAff bi).eval k m).toNat
      have hLslot_eq:∀ bi,(sp.slotStartAff bi).eval k m=(Lslot bi : ℤ):=fun bi=>by
        have:=hslot_st_ge_b bi;dsimp only[Lslot];exact (Int.toNat_of_nonneg (by omega)).symm
      let mkFn : ℕ->Fin 3->Fin 4->ℕ->(ℕ->ℕ):=fun bi md s p=>
        zw p (Lslot bi) (M - 1) (decide (bi=sp.nBands - 1)) sp.m1End md s
      let x1:=mkFn (sp.g1 0) (sp.m1 0) sp.s1 p1
      let y1:=mkFn (sp.g1 1) (sp.m1 1) sp.s1 p1
      let z1:=mkFn (sp.g1 2) (sp.m1 2) sp.s1 p1
      let x2:=mkFn (sp.g2 0) (sp.m2 0) sp.s2 p2
      let y2:=mkFn (sp.g2 1) (sp.m2 1) sp.s2 p2
      let z2:=mkFn (sp.g2 2) (sp.m2 2) sp.s2 p2
      let x3:=mkFn (sp.g3 0) (sp.m3 0) sp.s3 a
      let y3:=mkFn (sp.g3 1) (sp.m3 1) sp.s3 a
      let z3:=mkFn (sp.g3 2) (sp.m3 2) sp.s3 a
      let lastRoleFin:Fin 12:=
        match sp.slotRole (sp.nBands - 1) with
        | some r=>⟨3+r.1,by omega⟩
        | none=>3
      let slotAt : ℕ->Fin 12:=fun v=>
        match (List.range sp.nBands).find? (fun bi=>
          let hi:=if bi=sp.nBands - 1 then Lslot bi+((sp.slotSizeAff bi).eval k m).toNat - 1
                    else Lslot bi+((sp.slotSizeAff bi).eval k m).toNat
          decide (Lslot bi<=v ∧ v < hi)) with
        | some bi=>
          match sp.slotRole bi with
          | some r=>⟨3+r.1,by omega⟩
          | none=>3
        | none=>3
      let reg : ℕ->Fin 12:=fun v=>
        if v < b then 0
        else if M - 1 - b<=v ∧ v < M - 1 then 1
        else if v=M - 1 then lastRoleFin
        else if L_H<=v ∧ v < L_H+h then 2
        else slotAt v
      have hslot_upper:∀ bi < sp.nBands,
          (if bi=sp.nBands - 1 then (Lslot bi : ℤ)+(sp.slotSizeAff bi).eval k m - 1
           else (Lslot bi : ℤ)+(sp.slotSizeAff bi).eval k m)<=(M : ℤ) - 1 - (b : ℤ):=by
        intro bi hbi
        by_cases hl:bi=sp.nBands - 1
        . rw[if_pos hl,hl,← hLslot_eq]
          split_ifs at hendEq <;> omega
        . rw[if_neg hl,← hLslot_eq]
          have hm:=hslot_st_mono bi (sp.nBands - 1) (by omega)
          split_ifs at hendEq <;> omega
      have hband_ok:∀ (r:Fin 9) (md:Fin 3) (s:Fin 4) (p : ℕ),
          (p ≠ 0->sp.roleActive r=true)->
          (sp.roleSizeAff r).eval k m=(p : ℤ)->
          (p % 6=2->8<=p)->(p % 6=3->9<=p)->
          (∀ j < p,mkFn (sp.roleSlot r) md s p j < M) ∧
          (∀ j < p,reg (mkFn (sp.roleSlot r) md s p j)=⟨3+r.1,by omega⟩) ∧
          (∀ j1 < p,∀ j2 < p,mkFn (sp.roleSlot r) md s p j1=mkFn (sp.roleSlot r) md s p j2->j1=j2):=by
        intro r md s p hact hp_sz hp2 hp3
        refine ⟨?_,?_,?_⟩
        . intro j hj
          have hrA:=hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt,hsr⟩
          have hsz_eq:(sp.slotSizeAff (sp.roleSlot r)).eval k m=(p : ℤ):=by
            simp only[BandSpec.slotSizeAff,hsr,hp_sz]
          have hup:=hslot_upper (sp.roleSlot r) hbi_lt
          have hmem:=Qg (L:=Lslot (sp.roleSlot r)) (Mm1:=M - 1)
            (isLast:=decide (sp.roleSlot r=sp.nBands - 1)) (m1End:=sp.m1End) (md:=md) (s:=s) hp2 hp3 hj
          rcases hmem with ⟨hf,h1,h2⟩|⟨ht,h12 | hm1⟩
          . have hne:sp.roleSlot r ≠ sp.nBands - 1:=by simpa using hf
            rw[if_neg hne,hsz_eq] at hup;dsimp only[mkFn];omega
          . have heq:sp.roleSlot r=sp.nBands - 1:=by simpa using ht
            rw[if_pos heq,hsz_eq] at hup;dsimp only[mkFn];omega
          . dsimp only[mkFn];omega
        . intro j hj
          have hrA:=hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt,hsr⟩
          have hsz_eq:(sp.slotSizeAff (sp.roleSlot r)).eval k m=(p : ℤ):=by
            simp only[BandSpec.slotSizeAff,hsr,hp_sz]
          have hup:=hslot_upper (sp.roleSlot r) hbi_lt
          have hge_b:=hslot_st_ge_b (sp.roleSlot r)
          have hLs:=hLslot_eq (sp.roleSlot r)
          have hvsH:=hLH_vs_slot (sp.roleSlot r) hbi_lt
          have hmem:=Qg (L:=Lslot (sp.roleSlot r)) (Mm1:=M - 1)
            (isLast:=decide (sp.roleSlot r=sp.nBands - 1)) (m1End:=sp.m1End) (md:=md) (s:=s) hp2 hp3 hj
          let v:=mkFn (sp.roleSlot r) md s p j
          have hv_def:v=zw p (Lslot (sp.roleSlot r)) (M - 1) (decide (sp.roleSlot r=sp.nBands - 1)) sp.m1End md s j:=rfl
          have hslot_hit:∀ (h1:Lslot (sp.roleSlot r)<=v)
              (h2:v < if sp.roleSlot r=sp.nBands - 1 then Lslot (sp.roleSlot r)+p - 1 else Lslot (sp.roleSlot r)+p),
              reg v=⟨3+r.1,by omega⟩:=fun h1 h2=>by
            have hnotH:¬ (L_H<=v ∧ v < L_H+h):=by
              by_cases hlt:sp.roleSlot r < sp.hs
              . have:=hvsH.1 hlt;split_ifs at h2 this <;> omega
              . have:=hvsH.2 (by omega);omega
            have hup':(if sp.roleSlot r=sp.nBands - 1 then (Lslot (sp.roleSlot r) : ℤ)+(p : ℤ) - 1
                else (Lslot (sp.roleSlot r) : ℤ)+(p : ℤ))<=(M : ℤ) - 1 - (b : ℤ):=by rwa[hsz_eq] at hup
            dsimp only[reg]
            rw[if_neg (by omega),if_neg (by split_ifs at h2 hup' <;> omega),if_neg (by split_ifs at h2 hup' <;> omega),if_neg hnotH]
            dsimp only[slotAt]
            have hfind:(List.range sp.nBands).find? (fun bi=>
                let hi:=if bi=sp.nBands - 1 then Lslot bi+((sp.slotSizeAff bi).eval k m).toNat - 1
                          else Lslot bi+((sp.slotSizeAff bi).eval k m).toNat
                decide (Lslot bi<=v ∧ v < hi))=some (sp.roleSlot r):=by
              cases hfnd:(List.range sp.nBands).find? (fun bi=>
                let hi:=if bi=sp.nBands - 1 then Lslot bi+((sp.slotSizeAff bi).eval k m).toNat - 1
                          else Lslot bi+((sp.slotSizeAff bi).eval k m).toNat
                decide (Lslot bi<=v ∧ v < hi)) with
              | none=>
                have hnone:=List.find?_eq_none.mp hfnd (sp.roleSlot r) (List.mem_range.mpr hbi_lt)
                simp only[DT,show ((sp.slotSizeAff (sp.roleSlot r)).eval k m).toNat=p by omega] at hnone
                exact absurd ⟨h1,h2⟩ hnone
              | some bi'=>
                have hbi'_in:=List.mem_range.mp (List.mem_of_find?_eq_some hfnd)
                have hbi'_p:=List.find?_some hfnd;simp only[DT] at hbi'_p
                have hbi'_eq:bi'=sp.roleSlot r:=by
                  by_contra hneq;rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
                  . have hm:=hslot_st_mono bi' (sp.roleSlot r) hlt;have hLs':=hLslot_eq bi';have hsz':=hslot_sz_nonneg bi'
                    split_ifs at hbi'_p <;> omega
                  . have hm:=hslot_st_mono (sp.roleSlot r) bi' hgt;have hLs':=hLslot_eq bi'
                    split_ifs at h2 <;> omega
                rw[hbi'_eq]
            rw[hfind];dsimp only;rw[hsr]
          rcases hmem with ⟨hf,h1,h2⟩|⟨ht,⟨h1,h2⟩| hm1⟩
          . have hne:sp.roleSlot r ≠ sp.nBands - 1:=by simpa using hf
            exact hslot_hit h1 (by rw[if_neg hne];exact h2)
          . have heq:sp.roleSlot r=sp.nBands - 1:=by simpa using ht
            exact hslot_hit h1 (by rw[if_pos heq];exact h2)
          . have heq:sp.roleSlot r=sp.nBands - 1:=by simpa using ht
            dsimp only[reg];rw[if_neg (by omega),if_neg (by omega),if_pos hm1];dsimp only[lastRoleFin];rw[← heq,hsr]
        . intro j1 h1 j2 h2 heq
          have hrA:=hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt,hsr⟩
          have hsz_eq:(sp.slotSizeAff (sp.roleSlot r)).eval k m=(p : ℤ):=by
            simp only[BandSpec.slotSizeAff,hsr,hp_sz]
          have hup:=hslot_upper (sp.roleSlot r) hbi_lt
          have hMm1:Lslot (sp.roleSlot r)+p - 1<=M - 1:=by
            split_ifs at hup <;> omega
          exact zis hp2 hp3 hMm1 h1 h2 heq
      simp only[checkTrapezoidBool,BA,LA] at hcheck
      rcases hcheck with ⟨hchk_pcs,hchk_sep⟩
      have hpc_snd:∀ tp ∈ tpcs,
          0<=tp.2.lo.eval k m ∧ 1<=tp.2.hi.eval k m - tp.2.lo.eval k m ∧
          (tp.2.normSingleton.toAP k m).injectiveOn ∧ (tp.2.normSingleton.toAP k m).absGe h:=by
        intro tp htp_mem
        exact checkPieceBool_sound hqlo hqhi hk hlo hhi hh_eq (hchk_pcs tp.2 (List.mem_map.mpr ⟨tp,htp_mem,rfl⟩))
      let apPcs:List (Fin 13 × APPiece):=tpcs.map fun tp=>(tp.1,tp.2.normSingleton.toAP k m)
      have hap_sep:(apPcs.map Prod.snd).Pairwise APPiece.separated:=by
        have hmap:apPcs.map Prod.snd=(tpcs.map Prod.snd).map (fun s=>s.normSingleton.toAP k m):=by
          simp[apPcs,Function.comp]
        rw[hmap]
        exact checkAllPairSepFast_sound_sym hqlo hqhi hk hlo hhi
          (fun s hs=>by
            rcases List.mem_map.mp hs with ⟨tp,htm,rfl⟩
            exact ⟨(hpc_snd tp htm).1,(hpc_snd tp htm).2.1⟩) hchk_sep
      have hap_abs:∀ kp ∈ apPcs,kp.2.absGe h:=by
        intro kp hkp
        rcases List.mem_map.mp hkp with ⟨tp,htm,rfl⟩
        exact (hpc_snd tp htm).2.2.2
      have hap_inj:∀ kp ∈ apPcs,kp.2.injectiveOn:=by
        intro kp hkp
        rcases List.mem_map.mp hkp with ⟨tp,htm,rfl⟩
        exact (hpc_snd tp htm).2.2.1
      have hlift:∀ (kd:Fin 13) (sub:List SymPiece) (j : ℕ) (val : ℤ),
          (∀ s ∈ sub,(kd,s) ∈ tpcs)->
          (∃ s ∈ sub,0<=s.lo.eval k m ∧ (s.lo.eval k m).toNat<=j ∧ j < (s.hi.eval k m).toNat ∧
            val=s.sl * (j : ℤ)+s.off.eval k m)->
          ∃ idx:Fin apPcs.length,
            (apPcs[idx]).1=kd ∧ (apPcs[idx]).2.lo<=j ∧ j < (apPcs[idx]).2.hi ∧
            val=(apPcs[idx]).2.sl * (j : ℤ)+(apPcs[idx]).2.off:=by
        intro kd sub j val hsub ⟨s,hsm,h0,hjlo,hjhi,hev⟩
        have hmem_t:(kd,s) ∈ tpcs:=hsub s hsm
        rcases List.mem_iff_getElem.mp hmem_t with ⟨i,hi_lt,hget⟩
        have hbn:=hpc_snd (kd,s) hmem_t
        have hnorm:=SymPiece.normSingleton_eval hbn.1 hbn.2.1 hjlo hjhi
        refine ⟨⟨i,by simp[apPcs,hi_lt]⟩,?_,?_,?_,?_⟩
        . simp[apPcs,hget]
        . simp[apPcs,hget,SymPiece.toAP,hnorm.2.1,hjlo]
        . simp[apPcs,hget,SymPiece.toAP,hnorm.2.2,hjhi]
        . simp only[apPcs,List.getElem_map,Fin.getElem_fin,hget,SymPiece.toAP]
          rw[hev,hnorm.1]
      have hb0:=hband_ok 0 (sp.m1 0) sp.s1 p1 (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use1;exact absurd (hu1_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,hp1_eq]) hp1_2 hp1_3
      have hb1:=hband_ok 1 (sp.m1 1) sp.s1 p1 (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use1;exact absurd (hu1_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,hp1_eq]) hp1_2 hp1_3
      have hb2:=hband_ok 2 (sp.m1 2) sp.s1 p1 (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use1;exact absurd (hu1_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,hp1_eq]) hp1_2 hp1_3
      have hb3:=hband_ok 3 (sp.m2 0) sp.s2 p2 (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use2;exact absurd (hu2_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,hp2_eq]) hp2_2 hp2_3
      have hb4:=hband_ok 4 (sp.m2 1) sp.s2 p2 (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use2;exact absurd (hu2_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,hp2_eq]) hp2_2 hp2_3
      have hb5:=hband_ok 5 (sp.m2 2) sp.s2 p2 (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use2;exact absurd (hu2_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,hp2_eq]) hp2_2 hp2_3
      have hb6:=hband_ok 6 (sp.m3 0) sp.s3 a (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use3;exact absurd (hu3_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,ha_eq]) ha_2 ha_3
      have hb7:=hband_ok 7 (sp.m3 1) sp.s3 a (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use3;exact absurd (hu3_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,ha_eq]) ha_2 ha_3
      have hb8:=hband_ok 8 (sp.m3 2) sp.s3 a (fun hne=>by simp only[BandSpec.roleActive];cases h:sp.use3;exact absurd (hu3_zero h) hne;rfl) (by simp[BandSpec.roleSizeAff,ha_eq]) ha_2 ha_3
      refine ke hG a p1 p2 L_H x1 y1 z1 x2 y2 z2 x3 y3 z3
        hLH_lo hLH_hi reg
        (fun i hi=>by dsimp only[reg];rw[if_pos hi])
        (fun i hi=>by dsimp only[reg];rw[if_neg (by omega),if_pos (by omega)])
        (fun u hu=>by dsimp only[reg];rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)])
        hb0.1 hb0.2.1 hb0.2.2 hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2
        hb3.1 hb3.2.1 hb3.2.2 hb4.1 hb4.2.1 hb4.2.2 hb5.1 hb5.2.1 hb5.2.2
        hb6.1 hb6.2.1 hb6.2.2 hb7.1 hb7.2.1 hb7.2.2 hb8.1 hb8.2.1 hb8.2.2
        apPcs hap_sep hap_abs hap_inj ?_
      intro kind j h1k h2k h3k
      simp only[BandSpec.buildTaggedPcs] at htp
      have hMm1_eq:(aSub sp.MAff (aC 1)).eval k m=((M - 1 : ℕ) : ℤ):=by
        rw[Aff3.eval_aSub,Aff3.eval_aC,hMAff];omega
      have hMm2_eq:(aSub sp.MAff (aC 2)).eval k m=(M : ℤ) - 2:=by
        rw[Aff3.eval_aSub,Aff3.eval_aC,hMAff]
      generalize hg1:(if !sp.use1 then some [] else _)=g1Opt at htp
      generalize hg2:(if !sp.use2 then some [] else _)=g2Opt at htp
      generalize hg3:(if !sp.use3 then some [] else _)=g3Opt at htp
      cases g1Opt with
      | none=>cases htp
      | some p1s=>
        cases g2Opt with
        | none=>cases htp
        | some p2s=>
          cases g3Opt with
          | none=>cases htp
          | some p3s=>
            cases htp
            rcases kind with ⟨kv,hkv⟩
            dsimp only at h1k h2k h3k
            by_cases hk1:kv < 5
            . have hj:j < p1:=h1k hk1
              have hu1t:sp.use1=true:=by cases h:sp.use1;exact absurd (hu1_zero h) (by omega);rfl
              simp only[hu1t,Bool.not_true,BF,↓reduceIte,bind,Option.bind_eq_some_iff] at hg1
              rcases hg1 with ⟨px1,hx1,py1,hy1,pz1,hz1,pd1,hd1,pd2,hd2,pd3,hd3,pd4,hd4,hret⟩;cases hret
              have hcx1:=zy hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 0)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hx1
              have hcy1:=zy hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 1)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hy1
              have hcz1:=zy hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 2)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hz1
              have hci1:SymCov [⟨aC 0,sp.p1Aff,1,aC 0⟩] k m p1 (fun i=>(i : ℤ)):=fun i hi=>
                ⟨⟨aC 0,sp.p1Aff,1,aC 0⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[hp1_eq];omega,by simp[Aff3.eval_aC]⟩
              have hct1:SymCov [⟨aC 0,sp.p1Aff,-1,aSub sp.MAff (aC 2)⟩] k m p1 (fun i=>((M - 2 - i : ℕ) : ℤ)):=fun i hi=>
                ⟨⟨aC 0,sp.p1Aff,-1,aSub sp.MAff (aC 2)⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[hp1_eq];omega,by dsimp only;rw[hMm2_eq];have:M=3 * a+5 * (p1+p2)+h:=rfl;omega⟩
              match kv with
              | 0=>
                exact hlift ⟨0,hkv⟩ [⟨aC 0,sp.p1Aff,-2,aSub sp.MAff (aC 2)⟩] j _
                  (fun s hs=>by simp only[List.mem_singleton] at hs;subst hs;simp)
                  ⟨⟨aC 0,sp.p1Aff,-2,aSub sp.MAff (aC 2)⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[hp1_eq];omega,
                    by dsimp only;simp only[Zp,hMm2_eq];have:M=3 * a+5 * (p1+p2)+h:=rfl;omega⟩
              | 1=>exact hlift ⟨1,hkv⟩ pd1 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx1 hct1 hd1 j hj)
              | 2=>exact hlift ⟨2,hkv⟩ pd2 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy1 hcx1 hd2 j hj)
              | 3=>exact hlift ⟨3,hkv⟩ pd3 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz1 hcy1 hd3 j hj)
              | 4=>exact hlift ⟨4,hkv⟩ pd4 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hci1 hcz1 hd4 j hj)
              | n+5=>omega
            . by_cases hk2:kv < 10
              . have hj:j < p2:=h2k (by omega) hk2
                have hu2t:sp.use2=true:=by cases h:sp.use2;exact absurd (hu2_zero h) (by omega);rfl
                simp only[hu2t,Bool.not_true,BF,↓reduceIte,bind,Option.bind_eq_some_iff] at hg2
                rcases hg2 with ⟨px2,hx2,py2,hy2,pz2,hz2,pd6,hd6,pd7,hd7,pd8,hd8,pd9,hd9,hret⟩;cases hret
                have hcx2:=zy hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 0)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hx2
                have hcy2:=zy hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 1)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hy2
                have hcz2:=zy hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 2)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hz2
                have hci2:SymCov [⟨aC 0,sp.p2Aff,1,sp.p1Aff⟩] k m p2 (fun i=>((p1+i : ℕ) : ℤ)):=fun i hi=>
                  ⟨⟨aC 0,sp.p2Aff,1,sp.p1Aff⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[hp2_eq];omega,by dsimp only;rw[hp1_eq];omega⟩
                have hct2:SymCov [⟨aC 0,sp.p2Aff,-1,aSub (aSub sp.MAff (aC 2)) sp.p1Aff⟩] k m p2 (fun i=>((M - 2 - (p1+i) : ℕ) : ℤ)):=fun i hi=>
                  ⟨⟨aC 0,sp.p2Aff,-1,aSub (aSub sp.MAff (aC 2)) sp.p1Aff⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[hp2_eq];omega,by dsimp only;rw[Aff3.eval_aSub,hMm2_eq,hp1_eq];have:M=3 * a+5 * (p1+p2)+h:=rfl;omega⟩
                match kv with
                | 5=>
                  exact hlift ⟨5,hkv⟩ [⟨aC 0,sp.p2Aff,-2,aSub (aSub sp.MAff (aC 2)) (aSc 2 sp.p1Aff)⟩] j _
                    (fun s hs=>by simp only[List.mem_singleton] at hs;subst hs;simp)
                    ⟨⟨aC 0,sp.p2Aff,-2,aSub (aSub sp.MAff (aC 2)) (aSc 2 sp.p1Aff)⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[hp2_eq];omega,
                      by dsimp only;simp only[Zp,Aff3.eval_aSub,Aff3.eval_aSc,hMm2_eq,hp1_eq];have:M=3 * a+5 * (p1+p2)+h:=rfl;omega⟩
                | 6=>exact hlift ⟨6,hkv⟩ pd6 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx2 hct2 hd6 j hj)
                | 7=>exact hlift ⟨7,hkv⟩ pd7 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy2 hcx2 hd7 j hj)
                | 8=>exact hlift ⟨8,hkv⟩ pd8 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz2 hcy2 hd8 j hj)
                | 9=>exact hlift ⟨9,hkv⟩ pd9 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hci2 hcz2 hd9 j hj)
                | 0 | 1 | 2 | 3 | 4 | n+10=>omega
              . have hj:j < a:=h3k (by omega)
                have hu3t:sp.use3=true:=by cases h:sp.use3;exact absurd (hu3_zero h) (by omega);rfl
                simp only[hu3t,Bool.not_true,BF,↓reduceIte,bind,Option.bind_eq_some_iff] at hg3
                rcases hg3 with ⟨px3,hx3,py3,hy3,pz3,hz3,pd10,hd10,pd11,hd11,pd12,hd12,hret⟩;cases hret
                have hcx3:=zy hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 0)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hx3
                have hcy3:=zy hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 1)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hy3
                have hcz3:=zy hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 2)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hz3
                match kv with
                | 10=>exact hlift ⟨10,hkv⟩ pd10 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy3 hcx3 hd10 j hj)
                | 11=>exact hlift ⟨11,hkv⟩ pd11 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz3 hcy3 hd11 j hj)
                | 12=>exact hlift ⟨12,hkv⟩ pd12 j _ (fun s hs=>by simp[List.mem_map.mpr ⟨s,hs,rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx3 hcz3 hd12 j hj)
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | n+13=>omega
  . rw[if_neg hpre] at hcheck;cases hcheck
structure zk where
  a : ℕ
  p1 : ℕ
  p2 : ℕ
  h : ℕ
  tplId : ℕ
  hs : ℕ
  m1End:Bool
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
def getTpl0D (id : ℕ) : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ):=
  match id with
  | 0=>(6,(0,1,5),(2,4,3),(0,0,0),(0,2,1),(0,2,1),(0,0,0))
  | 1=>(6,(0,4,5),(1,3,2),(0,0,0),(0,2,1),(2,0,1),(0,0,0))
  | 2=>(9,(1,6,7),(2,5,4),(3,0,8),(0,2,1),(2,0,1),(0,2,1))
  | 3=>(9,(1,2,8),(3,6,4),(0,5,7),(0,2,1),(0,2,1),(0,2,1))
  | 4=>(6,(3,2,5),(0,0,0),(4,0,1),(2,0,1),(0,0,0),(0,2,1))
  | 5=>(6,(2,1,5),(0,0,0),(0,3,4),(0,2,1),(0,0,0),(0,2,1))
  | 6=>(6,(1,5,4),(0,0,0),(2,3,0),(0,2,1),(0,0,0),(0,2,1))
  | 7=>(6,(1,5,4),(0,0,0),(0,2,3),(0,2,1),(0,0,0),(0,2,1))
  | 8=>(6,(1,3,2),(0,0,0),(0,4,5),(0,2,1),(0,0,0),(0,2,1))
  | 9=>(6,(0,3,4),(0,0,0),(1,5,2),(0,2,1),(0,0,0),(0,2,1))
  | 10=>(6,(1,3,5),(2,0,4),(0,0,0),(0,2,1),(0,2,1),(0,0,0))
  | 11=>(6,(0,5,1),(3,2,4),(0,0,0),(2,0,1),(0,2,1),(0,0,0))
  | 12=>(6,(0,1,5),(3,2,4),(0,0,0),(0,2,1),(0,2,1),(0,0,0))
  | 13=>(6,(3,2,4),(0,0,0),(0,1,5),(2,0,1),(0,0,0),(0,2,1))
  | 14=>(9,(0,7,2),(5,4,6),(1,3,8),(2,0,1),(0,2,1),(0,2,1))
  | 15=>(6,(0,2,3),(0,0,0),(1,5,4),(0,2,1),(0,0,0),(0,2,1))
  | 16=>(6,(2,3,5),(0,0,0),(0,4,1),(0,2,1),(0,0,0),(2,0,1))
  | 17=>(9,(2,5,7),(3,1,6),(8,4,0),(0,2,1),(0,2,1),(0,2,1))
  | 18=>(6,(0,5,3),(0,0,0),(1,2,4),(2,0,1),(0,0,0),(0,2,1))
  | _=>(9,(0,7,8),(2,5,3),(4,1,6),(0,2,1),(2,0,1),(0,2,1))
def f3N (t : ℕ × ℕ × ℕ):Fin 3->ℕ:=fun i=>match i.1 with | 0=>t.1 | 1=>t.2.1 | _=>t.2.2
def toF3' : ℕ->Fin 3 | 0=>⟨0,by decide⟩| 1=>⟨1,by decide⟩| _=>⟨2,by decide⟩
def toF4' : ℕ->Fin 4 | 0=>⟨0,by decide⟩| 1=>⟨1,by decide⟩| 2=>⟨2,by decide⟩| _=>⟨3,by decide⟩
def f3F (t : ℕ × ℕ × ℕ):Fin 3->Fin 3:=fun i=>match i.1 with | 0=>toF3' t.1 | 1=>toF3' t.2.1 | _=>toF3' t.2.2
def zk.toBS (sp:zk):BandSpec:=
  let (nB,g1,g2,g3,m1,m2,m3):=getTpl0D sp.tplId
  { aAff:=aC sp.a,p1Aff:=aC sp.p1,p2Aff:=aC sp.p2,hAff:=aC sp.h,
    ra6:=sp.a % 6,ra12:=sp.a % 12,rp1_6:=sp.p1 % 6,rp1_12:=sp.p1 % 12,
    rp2_6:=sp.p2 % 6,rp2_12:=sp.p2 % 12,
    nBands:=nB,hs:=sp.hs,m1End:=sp.m1End,
    g1:=f3N g1,g2:=f3N g2,g3:=f3N g3,
    m1:=f3F m1,m2:=f3F m2,m3:=f3F m3,
    s1:=toF4' sp.s1,s2:=toF4' sp.s2,s3:=toF4' sp.s3,
    kmin:=0,plo:=0,qlo:=1,dlo:=0,phi:=0,qhi:=1,dhi:=0}
def zu (sp:zk):Bool:=Zl sp.toBS
lemma ZL (sp:zk) (hchk:zu sp=true)
    { ks_H:List ℕ} (hG:zd ks_H) (hHsum:ks_H.sum=sp.h) :
    zt (ks_H++List.replicate sp.a 3) (List.replicate (sp.p1+sp.p2) 5):=
  Za sp.toBS hchk hG 0 0 sp.a sp.p1 sp.p2
    (by simp[zk.toBS]) (by simp[zk.toBS]) (by simp[zk.toBS])
    (by simp[zk.toBS,Aff3.eval_aC]) (by simp[zk.toBS,Aff3.eval_aC])
    (by simp[zk.toBS,Aff3.eval_aC]) (by simp[zk.toBS,Aff3.eval_aC,hHsum])
    (fun _=>rfl) (fun _ _=>rfl) (fun _=>rfl) (fun _ _=>rfl) (fun _=>rfl) (fun _ _=>rfl)
inductive BTree (α : Type) where
  | nil:BTree α
  | leaf : α->BTree α
  | node:BTree α->BTree α->BTree α
def BTree.get? {α : Type}:BTree α->ℕ->Option α
  | .nil,_=>none
  | .leaf a,0=>some a
  | .leaf _,_+1=>none
  | .node l r,n=>if n % 2=0 then l.get? (n / 2) else r.get? (n / 2)
def BTree.all {α : Type} (p : α->Bool):BTree α->Bool
  | .nil=>true
  | .leaf a=>p a
  | .node l r=>l.all p&&r.all p
lemma BTree.all_get? {α : Type} {t:BTree α} {p : α->Bool} (h:t.all p=true)
    { n : ℕ} {a : α} (hg:t.get? n=some a):p a=true:=by
  induction t generalizing n with
  | nil=>simp[BTree.get?] at hg
  | leaf x=>
    cases n with
    | zero=>simp[BTree.get?] at hg;subst hg;simpa[BTree.all] using h
    | succ _=>simp[BTree.get?] at hg
  | node l r ihl ihr=>
    simp only[BTree.all,BA] at h
    simp only[BTree.get?] at hg
    split_ifs at hg with hev
    . exact ihl h.1 hg
    . exact ihr h.2 hg
def CoreGoal (c t3 : ℕ) (odd5:List ℕ):Prop:=
  if c=1 then zd (List.replicate t3 3++odd5)
  else zd (4 :: (List.replicate t3 3++odd5))
def validH (c : ℕ) (h : ℤ):Bool:=
  if c==1 then decide (h=0)||(decide (6<=h)&&decide (h % 3=0))
  else decide (4<=h)&&decide ((h - 4) % 3=0)
lemma ZC
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { c : ℕ} (hc:c=1 ∨ c=2) {h : ℕ} (hv:validH c (h : ℤ)=true) :
    ∃ ks_H:List ℕ,zd ks_H ∧ (∀ L ∈ ks_H,2<=L) ∧ ks_H.sum=h ∧
      (∀ a,(if c=1 then List.replicate (h / 3+a) 3 else 4 :: List.replicate ((h - 4) / 3+a) 3)=
            ks_H++List.replicate a 3):=by
  rcases hc with rfl | rfl
  . simp only[validH,beq_self_eq_true,↓reduceIte,BO,BA,DT] at hv
    refine ⟨List.replicate (h / 3) 3,?_,?_,?_,?_⟩
    . rcases hv with h0 |⟨h6,hm⟩
      . have:h / 3=0:=by omega
        rw[this,List.replicate_zero];exact hasCycleGDL_nil
      . exact hC1 (h / 3) (by omega)
    . intro L hL;rw[(List.mem_replicate.mp hL).2];omega
    . simp only[List.sum_replicate,smul_eq_mul];omega
    . intro a;simp only[↓reduceIte,List.replicate_add]
  . simp only[validH,show (2==1)=false by decide,BF,↓reduceIte,BA,DT] at hv
    refine ⟨4 :: List.replicate ((h - 4) / 3) 3,?_,?_,?_,?_⟩
    . by_cases h0:(h - 4) / 3=0
      . rw[h0,List.replicate_zero];exact h4
      . exact hC2 ((h - 4) / 3) (by omega)
    . intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      . omega
      . rw[(List.mem_replicate.mp hL').2];omega
    . simp only[List.sum_cons,List.sum_replicate,smul_eq_mul];omega
    . intro a;simp only[show (2 : ℕ) ≠ 1 by decide,↓reduceIte,List.cons_append,List.replicate_add]
def BandSpec.resOk (sp:BandSpec):Bool:=
  decide (sp.p1Aff.c2=0)&&decide (sp.p2Aff.c2=0)&&
  (!sp.use3||(decide (sp.aAff.c0 % 6=(sp.ra6 : ℤ))&&decide (sp.aAff.c1 % 6=0)&&decide (sp.aAff.c2 % 6=0)&&
    ((decide (sp.ra6 ≠ 2)&&decide (sp.ra6 ≠ 3))||
     (decide (sp.aAff.c0 % 12=(sp.ra12 : ℤ))&&decide (sp.aAff.c1 % 12=0)&&decide (sp.aAff.c2 % 12=0)))))&&
  (!sp.use1||(decide (sp.p1Aff.c0 % 6=(sp.rp1_6 : ℤ))&&decide (sp.p1Aff.c1 % 6=0)&&
    ((decide (sp.rp1_6 ≠ 2)&&decide (sp.rp1_6 ≠ 3))||
     (decide (sp.p1Aff.c0 % 12=(sp.rp1_12 : ℤ))&&decide (sp.p1Aff.c1 % 12=0)))))&&
  (!sp.use2||(decide (sp.p2Aff.c0 % 6=(sp.rp2_6 : ℤ))&&decide (sp.p2Aff.c1 % 6=0)&&
    ((decide (sp.rp2_6 ≠ 2)&&decide (sp.rp2_6 ≠ 3))||
     (decide (sp.p2Aff.c0 % 12=(sp.rp2_12 : ℤ))&&decide (sp.p2Aff.c1 % 12=0)))))
def zh (sp:BandSpec):Bool:=
  Zl sp&&sp.resOk
lemma zM {L:Aff3} {k m : ℤ} {v d r : ℕ} (hd:0 < d)
    (heq:L.eval k m=(v : ℤ))
    (h0:L.c0 % (d : ℤ)=(r : ℤ)) (h1:L.c1 % (d : ℤ)=0) (h2:L.c2 % (d : ℤ)=0) :
    v % d=r:=by
  have hd0:(d : ℤ) ≠ 0:=by omega
  have hrlt:(r : ℤ) < (d : ℤ):=by rw[← h0];exact Int.emod_lt_of_pos L.c0 (by omega)
  have h1d:(d : ℤ) ∣ L.c1:=Int.dvd_of_emod_eq_zero h1
  have h2d:(d : ℤ) ∣ L.c2:=Int.dvd_of_emod_eq_zero h2
  rcases h1d with ⟨q1,hq1⟩;rcases h2d with ⟨q2,hq2⟩
  have hv:(v : ℤ)=L.c0+(d : ℤ) * (q1 * k+q2 * m):=by
    rw[← heq];simp only[Aff3.eval,hq1,hq2];ring
  have hmod:(v : ℤ) % (d : ℤ)=(r : ℤ):=by
    rw[hv,Int.add_mul_emod_self_left,h0]
  have hnat:((v % d : ℕ) : ℤ)=(v : ℤ) % (d : ℤ):=Int.natCast_emod v d
  omega
lemma Zr
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    (sp:BandSpec) (hchk:zh sp=true)
    { c t3 : ℕ} (hc:c=1 ∨ c=2) {odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (k m : ℤ)
    (hk:sp.kmin<=k)
    (hlo:sp.plo * k+sp.dlo<=sp.qlo * m)
    (hhi:sp.qhi * m<=sp.phi * k+sp.dhi)
    (hr_eq:sp.p1Aff.eval k m+sp.p2Aff.eval k m=(odd5.length : ℤ))
    (ht3_eq:3 * sp.aAff.eval k m+sp.hAff.eval k m=3 * (t3 : ℤ)+(if c=1 then 0 else 4))
    (hH_ok:validH c (sp.hAff.eval k m)=true) :
    CoreGoal c t3 odd5:=by
  simp only[zh,BA] at hchk
  rcases hchk with ⟨hbs,hres⟩
  have hpre:sp.preOk=true:=by
    simp only[Zl] at hbs;split_ifs at hbs with hp;exact hp
  have hsizes:0 < sp.qlo ∧ 0 < sp.qhi ∧
      zm sp.aAff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true ∧
      zm sp.p1Aff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true ∧
      zm sp.p2Aff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true ∧
      zm sp.hAff 0 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi=true:=by
    simp only[BandSpec.preOk,BA,DT] at hpre
    exact ⟨hpre.1.2.1.1.1.1.1.1.1.1,hpre.1.2.1.1.1.1.1.1.1.2,hpre.1.2.1.1.1.1.1.1.2,
           hpre.1.2.1.1.1.1.1.2,hpre.1.2.1.1.1.1.2,hpre.1.2.1.1.1.2⟩
  rcases hsizes with ⟨hqlo,hqhi,ha0b,hp10b,hp20b,hh0b⟩
  have ha0:=zo hqlo hqhi hk hlo hhi ha0b
  have hp10:=zo hqlo hqhi hk hlo hhi hp10b
  have hp20:=zo hqlo hqhi hk hlo hhi hp20b
  have hh0:=zo hqlo hqhi hk hlo hhi hh0b
  let a:=(sp.aAff.eval k m).toNat
  let p1:=(sp.p1Aff.eval k m).toNat
  let p2:=(sp.p2Aff.eval k m).toNat
  let h:=(sp.hAff.eval k m).toNat
  have ha_eq:sp.aAff.eval k m=(a : ℤ):=(Int.toNat_of_nonneg ha0).symm
  have hp1_eq:sp.p1Aff.eval k m=(p1 : ℤ):=(Int.toNat_of_nonneg hp10).symm
  have hp2_eq:sp.p2Aff.eval k m=(p2 : ℤ):=(Int.toNat_of_nonneg hp20).symm
  have hh_eq:sp.hAff.eval k m=(h : ℤ):=(Int.toNat_of_nonneg hh0).symm
  rw[hh_eq] at hH_ok
  rcases ZC h4 hC1 hC2 hc hH_ok with ⟨ks_H,hG,_,hHsum,hHcat⟩
  simp only[BandSpec.resOk,BA,BO,Bool.not_eq_true',DT] at hres
  rcases hres with ⟨⟨⟨⟨hp1c2,hp2c2⟩,hru3⟩,hru1⟩,hru2⟩
  have ha_nz:a ≠ 0->sp.use3=true:=fun hne=>by
    cases hu:sp.use3
    . simp only[BandSpec.use3,bne_eq_false_iff_eq] at hu;rw[hu,Aff3.eval_aC] at ha_eq;omega
    . rfl
  have hp1_nz:p1 ≠ 0->sp.use1=true:=fun hne=>by
    cases hu:sp.use1
    . simp only[BandSpec.use1,bne_eq_false_iff_eq] at hu;rw[hu,Aff3.eval_aC] at hp1_eq;omega
    . rfl
  have hp2_nz:p2 ≠ 0->sp.use2=true:=fun hne=>by
    cases hu:sp.use2
    . simp only[BandSpec.use2,bne_eq_false_iff_eq] at hu;rw[hu,Aff3.eval_aC] at hp2_eq;omega
    . rfl
  have hU:=Za sp hbs hG k m a p1 p2 hk hlo hhi ha_eq hp1_eq hp2_eq (by rw[hHsum];exact hh_eq)
    (fun hne=>by
      rcases hru3 with hf |⟨⟨⟨h0,h1⟩,h2⟩,_⟩;· rw[ha_nz hne] at hf;cases hf
      exact zM (d:=6) (by omega) ha_eq h0 h1 h2)
    (fun hne h23=>by
      rcases hru3 with hf |⟨⟨⟨h0,h1⟩,h2⟩,⟨hne2,hne3⟩|⟨⟨h0',h1'⟩,h2'⟩⟩
      . rw[ha_nz hne] at hf;cases hf
      . have hm6:=zM (d:=6) (by omega) ha_eq h0 h1 h2;omega
      . exact zM (d:=12) (by omega) ha_eq h0' h1' h2')
    (fun hne=>by
      rcases hru1 with hf |⟨⟨h0,h1⟩,_⟩;· rw[hp1_nz hne] at hf;cases hf
      exact zM (d:=6) (by omega) hp1_eq h0 h1 (by rw[hp1c2];rfl))
    (fun hne h23=>by
      rcases hru1 with hf |⟨⟨h0,h1⟩,⟨hne2,hne3⟩|⟨h0',h1'⟩⟩
      . rw[hp1_nz hne] at hf;cases hf
      . have hm6:=zM (d:=6) (by omega) hp1_eq h0 h1 (by rw[hp1c2];rfl);omega
      . exact zM (d:=12) (by omega) hp1_eq h0' h1' (by rw[hp1c2];rfl))
    (fun hne=>by
      rcases hru2 with hf |⟨⟨h0,h1⟩,_⟩;· rw[hp2_nz hne] at hf;cases hf
      exact zM (d:=6) (by omega) hp2_eq h0 h1 (by rw[hp2c2];rfl))
    (fun hne h23=>by
      rcases hru2 with hf |⟨⟨h0,h1⟩,⟨hne2,hne3⟩|⟨h0',h1'⟩⟩
      . rw[hp2_nz hne] at hf;cases hf
      . have hm6:=zM (d:=6) (by omega) hp2_eq h0 h1 (by rw[hp2c2];rfl);omega
      . exact zM (d:=12) (by omega) hp2_eq h0' h1' (by rw[hp2c2];rfl))
  have hlen:p1+p2=odd5.length:=by omega
  rw[hlen] at hU
  have hGDL:=lengthen_odds5 hodd hU
  have ht3_cat:(if c=1 then List.replicate t3 3 else 4 :: List.replicate t3 3)=ks_H++List.replicate a 3:=by
    have h1:=hHcat a
    rcases hc with rfl | rfl
    . simp only[↓reduceIte] at h1 ht3_eq ⊢
      have:h / 3+a=t3:=by omega
      rwa[← this]
    . simp only[validH,show (2==1)=false by decide,BF,↓reduceIte,BA,DT] at hH_ok
      simp only[show (2 : ℕ) ≠ 1 by decide,↓reduceIte] at h1 ht3_eq ⊢
      have:(h - 4) / 3+a=t3:=by omega
      rwa[← this]
  unfold CoreGoal
  rcases hc with rfl | rfl
  . simp only[↓reduceIte] at ht3_cat ⊢;rwa[ht3_cat]
  . simp only[show (2 : ℕ) ≠ 1 by decide,↓reduceIte] at ht3_cat ⊢
    rw[← List.cons_append,ht3_cat];exact hGDL
lemma kt
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    (sp:zk) (hchk:zu sp=true)
    { c t3 : ℕ} (hc:c=1 ∨ c=2) {odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hr_eq:sp.p1+sp.p2=odd5.length)
    (hH_ok:validH c (sp.h : ℤ)=true)
    (ht3_eq:3 * sp.a+sp.h=3 * t3+(if c=1 then 0 else 4)) :
    CoreGoal c t3 odd5:=by
  rcases ZC h4 hC1 hC2 hc hH_ok with ⟨ks_H,hG,_,hHsum,hHcat⟩
  have hU:=ZL sp hchk hG hHsum
  rw[hr_eq] at hU
  have hGDL:=lengthen_odds5 hodd hU
  have ht3_cat:(if c=1 then List.replicate t3 3 else 4 :: List.replicate t3 3)=ks_H++List.replicate sp.a 3:=by
    have h1:=hHcat sp.a
    rcases hc with rfl | rfl
    . simp only[↓reduceIte] at h1 ht3_eq ⊢
      have:sp.h / 3+sp.a=t3:=by omega
      rwa[← this]
    . simp only[validH,show (2==1)=false by decide,BF,↓reduceIte,BA,DT] at hH_ok
      simp only[show (2 : ℕ) ≠ 1 by decide,↓reduceIte] at h1 ht3_eq ⊢
      have:(sp.h - 4) / 3+sp.a=t3:=by omega
      rwa[← this]
  unfold CoreGoal
  rcases hc with rfl | rfl
  . simp only[↓reduceIte] at ht3_cat ⊢;rwa[ht3_cat]
  . simp only[show (2 : ℕ) ≠ 1 by decide,↓reduceIte] at ht3_cat ⊢
    rw[← List.cons_append,ht3_cat];exact hGDL
structure InfLink where
  coreIdx : ℕ
  ck1 : ℤ
  ck0 : ℤ
  cm1 : ℤ
  cm0 : ℤ
def zi (sp:BandSpec) (lk:InfLink):(ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ):=
  let aL:=sp.plo * lk.ck1
  let bL:=sp.plo * lk.ck0+sp.dlo - sp.qlo * lk.cm0
  let dL:=sp.qlo * lk.cm1
  let aU:=sp.phi * lk.ck1
  let bU:=sp.phi * lk.ck0+sp.dhi - sp.qhi * lk.cm0
  let dU:=sp.qhi * lk.cm1
  ((aL,bL,dL),(aU,bU,dU))
def kg (aU bU dU aL bL dL kInf : ℤ):Bool:=
  let sl:=aU * dL - aL * dU
  let c0:=(bU+1) * dL - (bL+dL - 1) * dU
  decide (0 < dU)&&decide (0 < dL)&&decide (0<=sl)&&decide (0<=sl * kInf+c0)
def zoa (a d : ℤ) : ℤ:=(a+d - 1) / d
def kO (aU bU dU aL bL dL : ℤ) (k0 cnt : ℕ):Bool:=
  decide (0 < dU)&&decide (0 < dL)&&
  (List.range cnt).all fun dk=>
    let k : ℤ:=(k0+dk : ℕ)
    decide (zoa (aL * k+bL) dL<=(aU * k+bU) / dU+1)
lemma za7 {aU bU dU aL bL dL k0 k q : ℤ}
    (hk:k0<=k) (hinf:kg aU bU dU aL bL dL k0=true)
    (hq_gt:aU * k+bU < dU * q):aL * k+bL<=dL * q:=by
  simp only[kg,BA,DT] at hinf
  rcases hinf with ⟨⟨⟨hdU,hdL⟩,hsl⟩,hc0⟩
  have hmul:k0 * (aU * dL - aL * dU)<=k * (aU * dL - aL * dU):=
    Int.mul_le_mul_of_nonneg_right hk hsl
  have h1:(aU * k+bU+1) * dL>=(aL * k+bL+dL - 1) * dU:=by nlinarith
  have h2:aU * k+bU+1<=dU * q:=by omega
  have h3:(aU * k+bU+1) * dL<=(dU * q) * dL:=Int.mul_le_mul_of_nonneg_right h2 (by omega)
  nlinarith
lemma ziv {aU bU dU aL bL dL : ℤ} {k0 cnt : ℕ} {k q : ℤ}
    (hk:(k0 : ℤ)<=k)
    (hinf:kg aU bU dU aL bL dL ((k0+cnt : ℕ) : ℤ)=true)
    (hrng:kO aU bU dU aL bL dL k0 cnt=true)
    (hq_gt:aU * k+bU < dU * q) :
    aL * k+bL<=dL * q:=by
  simp only[kg,BA,DT] at hinf
  rcases hinf with ⟨⟨⟨hdU,hdL⟩,hsl⟩,hc0⟩
  by_cases hbig:((k0+cnt : ℕ) : ℤ)<=k
  . have hmul:((k0+cnt : ℕ) : ℤ) * (aU * dL - aL * dU)<=k * (aU * dL - aL * dU):=
      Int.mul_le_mul_of_nonneg_right hbig hsl
    have h1:(aU * k+bU+1) * dL>=(aL * k+bL+dL - 1) * dU:=by nlinarith
    have h2:aU * k+bU+1<=dU * q:=by omega
    have h3:(aU * k+bU+1) * dL<=(dU * q) * dL:=Int.mul_le_mul_of_nonneg_right h2 (by omega)
    nlinarith
  . simp only[kO,BA,DT,LA] at hrng
    let dk : ℕ:=(k - (k0 : ℤ)).toNat
    have hdk:dk < cnt:=by omega
    have hk_eq:((k0+dk : ℕ) : ℤ)=k:=by omega
    have hr:=hrng.2 dk (List.mem_range.mpr hdk)
    rw[hk_eq] at hr
    have hq_ge:(aU * k+bU) / dU+1<=q:=by
      have hdiv:=Int.mul_ediv_add_emod (aU * k+bU) dU
      have hmod0:=Int.emod_nonneg (aU * k+bU) (b:=dU) (by omega)
      by_contra hlt;push Not at hlt
      have hle:q<=(aU * k+bU) / dU:=by omega
      have hmul:=Int.mul_le_mul_of_nonneg_left hle (by omega:0<=dU)
      linarith
    have hceil:aL * k+bL<=dL * zoa (aL * k+bL) dL:=by
      unfold zoa
      have hdiv:=Int.mul_ediv_add_emod (aL * k+bL+dL - 1) dL
      have hmod:=Int.emod_lt_of_pos (aL * k+bL+dL - 1) hdL
      nlinarith
    have hmul:dL * zoa (aL * k+bL) dL<=dL * q:=
      Int.mul_le_mul_of_nonneg_left (le_trans hr hq_ge) (by omega)
    exact le_trans hceil hmul
def zO (coreTree:BTree BandSpec) (c r24 : ℕ) (kT stepT remT : ℤ) (lk:InfLink):Bool:=
  match coreTree.get? lk.coreIdx with
  | none=>false
  | some sp=>
    let rA:=aAdd sp.p1Aff sp.p2Aff
    let t3A:=aAdd (aSc 3 sp.aAff) sp.hAff
    let c4 : ℤ:=if c==1 then 0 else 4
    let hA:=sp.hAff
    let kOk:=decide (0<=lk.ck1)&&decide (sp.kmin<=lk.ck1 * 39+lk.ck0)&&decide (0 < lk.cm1)
    let rOk:=decide (rA.c2=0)&&decide (rA.c1 * lk.ck1=24)&&decide (rA.c0+rA.c1 * lk.ck0=(r24 : ℤ))
    let t3Ok:=
      decide (t3A.c1 * lk.ck1=3 * kT)&&
      decide (t3A.c2 * lk.cm1=3 * stepT)&&
      decide (t3A.c0+t3A.c1 * lk.ck0+t3A.c2 * lk.cm0=3 * remT+c4)
    let hc0:=hA.c0+hA.c1 * lk.ck0+hA.c2 * lk.cm0
    let hc1:=hA.c1 * lk.ck1
    let hc2:=hA.c2 * lk.cm1
    let qMin : ℤ:=if c==1&&decide (kT=0)&&decide (remT < 2) then 1 else 0
    let hMin:=hc0+hc1 * 39+hc2 * qMin
    let hOk:=
      decide (0<=hc1)&&decide (0<=hc2)&&
      decide (hc1 % 3=0)&&decide (hc2 % 3=0)&&
      (if c==1 then
        (decide (hc0=0)&&decide (hc1=0)&&decide (hc2=0))||
        (decide (6<=hMin)&&decide (hc0 % 3=0))
       else
        decide (4<=hMin)&&decide ((hc0 - 4) % 3=0))
    kOk&&rOk&&t3Ok&&hOk
lemma zQ
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { coreTree:BTree BandSpec} (hTree:coreTree.all zh=true)
    { c r24 : ℕ} (hc:c=1 ∨ c=2) {kT stepT remT : ℤ} {lk:InfLink}
    (hmeta:zO coreTree c r24 kT stepT remT lk=true)
    { k24 q : ℕ} (hk39:39<=k24)
    (hq_min:(if c=1 ∧ kT=0 ∧ remT < 2 then 1 else 0)<=(q : ℤ))
    { t3 : ℕ} (ht3:(t3 : ℤ)=kT * (k24 : ℤ)+stepT * (q : ℤ)+remT)
    { odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hr:odd5.length=24 * k24+r24) :
    ∀ sp,coreTree.get? lk.coreIdx=some sp->
      let bnd:=zi sp lk
      bnd.1.1 * (k24 : ℤ)+bnd.1.2.1<=bnd.1.2.2 * (q : ℤ)->
      bnd.2.2.2 * (q : ℤ)<=bnd.2.1 * (k24 : ℤ)+bnd.2.2.1->
      CoreGoal c t3 odd5:=by
  intro sp hget bnd hL hU
  have hchk:=BTree.all_get? hTree hget
  simp only[zO,hget,BA,DT] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨hk1_nn,hkmin⟩,hcm1_pos⟩,⟨⟨hr_c2,hr_c1⟩,hr_c0⟩⟩,⟨⟨ht_c1,ht_c2⟩,ht_c0⟩⟩,⟨⟨⟨⟨hhc1_nn,hhc2_nn⟩,hhc1_m3⟩,hhc2_m3⟩,hh_base⟩⟩
  let k : ℤ:=lk.ck1 * (k24 : ℤ)+lk.ck0
  let m : ℤ:=lk.cm1 * (q : ℤ)+lk.cm0
  have hk_ge:sp.kmin<=k:=by dsimp only[k];nlinarith
  have hlo:sp.plo * k+sp.dlo<=sp.qlo * m:=by
    dsimp only[bnd,zi] at hL;dsimp only[k,m];linarith
  have hhi:sp.qhi * m<=sp.phi * k+sp.dhi:=by
    dsimp only[bnd,zi] at hU;dsimp only[k,m];linarith
  have hr_eq:sp.p1Aff.eval k m+sp.p2Aff.eval k m=(odd5.length : ℤ):=by
    have h1:(aAdd sp.p1Aff sp.p2Aff).eval k m=sp.p1Aff.eval k m+sp.p2Aff.eval k m:=Aff3.eval_aAdd _ _ k m
    rw[← h1];simp only[Aff3.eval,hr_c2,zero_mul,add_zero]
    have:(aAdd sp.p1Aff sp.p2Aff).c0+(aAdd sp.p1Aff sp.p2Aff).c1 * (lk.ck1 * (k24 : ℤ)+lk.ck0)=
           ((aAdd sp.p1Aff sp.p2Aff).c0+(aAdd sp.p1Aff sp.p2Aff).c1 * lk.ck0)+((aAdd sp.p1Aff sp.p2Aff).c1 * lk.ck1) * (k24 : ℤ):=by ring
    dsimp only[k];rw[this,hr_c0,hr_c1,hr];push_cast;ring
  have ht3_eq:3 * sp.aAff.eval k m+sp.hAff.eval k m=3 * (t3 : ℤ)+(if c=1 then 0 else 4):=by
    have h1:(aAdd (aSc 3 sp.aAff) sp.hAff).eval k m=3 * sp.aAff.eval k m+sp.hAff.eval k m:=by
      rw[Aff3.eval_aAdd,Aff3.eval_aSc]
    rw[← h1]
    have h2:(aAdd (aSc 3 sp.aAff) sp.hAff).eval k m=
        ((aAdd (aSc 3 sp.aAff) sp.hAff).c0+(aAdd (aSc 3 sp.aAff) sp.hAff).c1 * lk.ck0+(aAdd (aSc 3 sp.aAff) sp.hAff).c2 * lk.cm0)+
        ((aAdd (aSc 3 sp.aAff) sp.hAff).c1 * lk.ck1) * (k24 : ℤ)+
        ((aAdd (aSc 3 sp.aAff) sp.hAff).c2 * lk.cm1) * (q : ℤ):=by
      simp only[Aff3.eval,k,m];ring
    rw[h2,ht_c0,ht_c1,ht_c2,ht3]
    rcases hc with rfl | rfl <;> simp <;> ring
  have hH_ok:validH c (sp.hAff.eval k m)=true:=by
    have hev:sp.hAff.eval k m=(sp.hAff.c0+sp.hAff.c1 * lk.ck0+sp.hAff.c2 * lk.cm0)+
        (sp.hAff.c1 * lk.ck1) * (k24 : ℤ)+(sp.hAff.c2 * lk.cm1) * (q : ℤ):=by
      simp only[Aff3.eval,k,m];ring
    rw[hev]
    rcases Int.dvd_of_emod_eq_zero hhc1_m3 with ⟨q1,hq1⟩
    rcases Int.dvd_of_emod_eq_zero hhc2_m3 with ⟨q2,hq2⟩
    rcases hc with rfl | rfl
    . simp only[validH,beq_self_eq_true,↓reduceIte,BO,BA,DT] at hh_base ⊢
      rcases hh_base with ⟨⟨hz0,hz1⟩,hz2⟩|⟨hge6,hm0⟩
      . left;rw[hz0,hz1,hz2];ring
      . right;refine ⟨?_,?_⟩
        . have hqm:(if (True ∧ kT=0) ∧ remT < 2 then (1 : ℤ) else 0)<=(q : ℤ):=by
            by_cases h1:kT=0 <;> by_cases h2:remT < 2
            . simp only[h1,h2,and_self,↓reduceIte];simpa[h1,h2] using hq_min
            . simp[h1,h2]
            . simp[h1,h2]
            . simp[h1,h2]
          have h1m:=Int.mul_le_mul_of_nonneg_left (show (39 : ℤ)<=(k24 : ℤ) by omega) hhc1_nn
          have h2m:=Int.mul_le_mul_of_nonneg_left hqm hhc2_nn
          linarith
        . have:sp.hAff.c0+sp.hAff.c1 * lk.ck0+sp.hAff.c2 * lk.cm0+
              sp.hAff.c1 * lk.ck1 * (k24 : ℤ)+sp.hAff.c2 * lk.cm1 * (q : ℤ)=
              (sp.hAff.c0+sp.hAff.c1 * lk.ck0+sp.hAff.c2 * lk.cm0)+3 * (q1 * (k24 : ℤ)+q2 * (q : ℤ)):=by
            rw[hq1,hq2];ring
          rw[this,Int.add_mul_emod_self_left,hm0]
    . simp only[validH,show (2==1)=false by decide,BF,↓reduceIte,
        BA,DT] at hh_base ⊢
      rcases hh_base with ⟨hge4,hm0⟩
      simp only[false_and,↓reduceIte] at hge4
      refine ⟨?_,?_⟩
      . have h1m:=Int.mul_le_mul_of_nonneg_left (show (39 : ℤ)<=(k24 : ℤ) by omega) hhc1_nn
        have h2m:=Int.mul_le_mul_of_nonneg_left (show (0 : ℤ)<=(q : ℤ) by omega) hhc2_nn
        linarith
      . have:sp.hAff.c0+sp.hAff.c1 * lk.ck0+sp.hAff.c2 * lk.cm0+
            sp.hAff.c1 * lk.ck1 * (k24 : ℤ)+sp.hAff.c2 * lk.cm1 * (q : ℤ) - 4=
            (sp.hAff.c0+sp.hAff.c1 * lk.ck0+sp.hAff.c2 * lk.cm0 - 4)+3 * (q1 * (k24 : ℤ)+q2 * (q : ℤ)):=by
          rw[hq1,hq2];ring
        rw[this,Int.add_mul_emod_self_left,hm0]
  exact Zr h4 hC1 hC2 sp hchk hc hodd k m hk_ge hlo hhi hr_eq ht3_eq hH_ok
def zT (coreTree:BTree BandSpec) (c r24 : ℕ) (kT stepT remT : ℤ)
    (endOk : ℤ->ℤ->ℤ->Bool) (aU0 bU0 dU0 : ℤ):List InfLink->Bool
  | []=>endOk aU0 bU0 dU0
  | lk :: rest=>
    zO coreTree c r24 kT stepT remT lk&&
    match coreTree.get? lk.coreIdx with
    | none=>false
    | some sp=>
      let ((aL,bL,dL),(aU,bU,dU)):=zi sp lk
      (kg aU0 bU0 dU0 aL bL dL 39||
       (kg aU0 bU0 dU0 aL bL dL 80&&kO aU0 bU0 dU0 aL bL dL 39 41))&&
      zT coreTree c r24 kT stepT remT endOk aU bU dU rest
lemma ZA
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { coreTree:BTree BandSpec} (hTree:coreTree.all zh=true)
    { c r24 : ℕ} (hc:c=1 ∨ c=2) {kT stepT remT : ℤ}
    { endOk : ℤ->ℤ->ℤ->Bool}
    { k24 q : ℕ} (hk39:39<=k24)
    (hq_min:(if c=1 ∧ kT=0 ∧ remT < 2 then 1 else 0)<=(q : ℤ))
    { t3 : ℕ} (ht3:(t3 : ℤ)=kT * (k24 : ℤ)+stepT * (q : ℤ)+remT)
    { odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hr:odd5.length=24 * k24+r24)
    (hend:∀ aU bU dU,endOk aU bU dU=true->dU * (q : ℤ)<=aU * (k24 : ℤ)+bU) :
    ∀ (lks:List InfLink) (aU0 bU0 dU0 : ℤ),
      zT coreTree c r24 kT stepT remT endOk aU0 bU0 dU0 lks=true->
      aU0 * (k24 : ℤ)+bU0 < dU0 * (q : ℤ)->
      CoreGoal c t3 odd5:=by
  intro lks
  induction lks with
  | nil=>
    intro aU0 bU0 dU0 hchk hgt
    exact absurd (hend aU0 bU0 dU0 hchk) (by omega)
  | cons lk rest ih=>
    intro aU0 bU0 dU0 hchk hgt
    simp only[zT,BA] at hchk
    rcases hchk with ⟨hmeta,hrest⟩
    cases hget:coreTree.get? lk.coreIdx with
    | none=>rw[hget] at hrest;cases hrest
    | some sp=>
      rw[hget] at hrest
      simp only[BA,BO] at hrest
      rcases hrest with ⟨hgap,htail⟩
      have hL:(zi sp lk).1.1 * (k24 : ℤ)+(zi sp lk).1.2.1<=(zi sp lk).1.2.2 * (q : ℤ):=by
        rcases hgap with h39 |⟨hinf,hrng⟩
        . exact za7 (k0:=39) (by omega) h39 hgt
        . exact ziv (k0:=39) (cnt:=41) (by omega) hinf hrng hgt
      by_cases hU:(zi sp lk).2.2.2 * (q : ℤ)<=(zi sp lk).2.1 * (k24 : ℤ)+(zi sp lk).2.2.1
      . exact zQ h4 hC1 hC2 hTree hc hmeta hk39 hq_min ht3 hodd hr sp hget hL hU
      . exact ih _ _ _ htail (by dsimp only[zi] at hU ⊢;omega)
def Zm (coreTree:BTree BandSpec) (c r24 t3m6 : ℕ) (lks:List InfLink):Bool:=
  match lks with
  | []=>false
  | lk0 :: rest=>
    zO coreTree c r24 0 6 (t3m6 : ℤ) lk0&&
    match coreTree.get? lk0.coreIdx with
    | none=>false
    | some sp0=>
      let ((aL,bL,dL),(aU,bU,dU)):=zi sp0 lk0
      let qStart : ℤ:=if c==1&&decide (t3m6 < 2) then 1 else 0
      let startOk:=decide (0 < dL)&&decide (aL<=0)&&decide (aL * 39+bL<=dL * qStart)
      let endFn:=fun aUe bUe dUe=>
        decide (0 < dUe)&&
        decide (15 * dUe<=6 * aUe)&&
        decide (0<=(6 * aUe - 15 * dUe) * 39+6 * bUe+(t3m6 : ℤ) * dUe)
      startOk&&zT coreTree c r24 0 6 (t3m6 : ℤ) endFn aU bU dU rest
lemma ZM
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { coreTree:BTree BandSpec} (hTree:coreTree.all zh=true)
    { c r24 t3m6 : ℕ} (hc:c=1 ∨ c=2) {lks:List InfLink}
    (hchk:Zm coreTree c r24 t3m6 lks=true)
    { k24 t3 : ℕ} (hk39:39<=k24) (ht3_m6:t3 % 6=t3m6)
    (ht3_lo:c=1->2<=t3) (ht3_hi:t3<=15 * k24)
    { odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hr:odd5.length=24 * k24+r24) :
    CoreGoal c t3 odd5:=by
  cases lks with
  | nil=>simp[Zm] at hchk
  | cons lk0 rest=>
    simp only[Zm,BA] at hchk
    rcases hchk with ⟨hmeta0,hrest⟩
    cases hget0:coreTree.get? lk0.coreIdx with
    | none=>rw[hget0] at hrest;cases hrest
    | some sp0=>
      rw[hget0] at hrest
      simp only[BA,DT] at hrest
      rcases hrest with ⟨⟨⟨hdL,haL⟩,hst⟩,hchain⟩
      let q:=t3 / 6
      have ht3_eq:(t3 : ℤ)=0 * (k24 : ℤ)+6 * (q : ℤ)+(t3m6 : ℤ):=by omega
      have hq_min:(if c=1 ∧ (0 : ℤ)=0 ∧ (t3m6 : ℤ) < 2 then (1 : ℤ) else 0)<=(q : ℤ):=by
        split_ifs with hcond
        . have:=ht3_lo hcond.1;omega
        . omega
      have hL0:(zi sp0 lk0).1.1 * (k24 : ℤ)+(zi sp0 lk0).1.2.1<=
          (zi sp0 lk0).1.2.2 * (q : ℤ):=by
        have hqst:(if c=1 ∧ t3m6 < 2 then (1 : ℤ) else 0)<=(q : ℤ):=by
          by_cases hc1:c=1 <;> by_cases ht:t3m6 < 2
          . simp only[hc1,ht,and_self,↓reduceIte];have:=ht3_lo hc1;omega
          . simp[hc1,ht]
          . simp[hc1]
          . simp[hc1]
        have hqeq:(if (c==1)=true ∧ t3m6 < 2 then (1 : ℤ) else 0)=
            (if c=1 ∧ t3m6 < 2 then (1 : ℤ) else 0):=by
          by_cases hc1:c=1 <;> by_cases ht:t3m6 < 2 <;> simp[hc1,ht]
        dsimp only[zi] at hdL haL hst ⊢
        rw[hqeq] at hst
        have h1m:=Int.mul_le_mul_of_nonneg_right (show (39 : ℤ)<=(k24 : ℤ) by omega) (show 0<=-(sp0.plo * lk0.ck1) by omega)
        have h2m:=Int.mul_le_mul_of_nonneg_left hqst (by omega:0<=sp0.qlo * lk0.cm1)
        linarith
      by_cases hU0:(zi sp0 lk0).2.2.2 * (q : ℤ)<=
          (zi sp0 lk0).2.1 * (k24 : ℤ)+(zi sp0 lk0).2.2.1
      . exact zQ h4 hC1 hC2 hTree hc hmeta0 hk39 hq_min ht3_eq hodd hr sp0 hget0 hL0 hU0
      . refine ZA h4 hC1 hC2 hTree hc hk39 hq_min ht3_eq hodd hr ?_ rest _ _ _ hchain (by dsimp only[zi] at hU0 ⊢;omega)
        intro aUe bUe dUe he
        simp only[BA,DT] at he
        rcases he with ⟨⟨hdUe,hsl⟩,h39⟩
        have:6 * (q : ℤ)+(t3m6 : ℤ)<=15 * (k24 : ℤ):=by omega
        nlinarith
def ZB (coreTree:BTree BandSpec) (c r24 um24 : ℕ) (lks:List InfLink):Bool:=
  match lks with
  | []=>false
  | lk0 :: rest=>
    zO coreTree c r24 2 24 (um24 : ℤ) lk0&&
    match coreTree.get? lk0.coreIdx with
    | none=>false
    | some sp0=>
      let ((aL,bL,dL),(aU,bU,dU)):=zi sp0 lk0
      let startOk:=
        decide (0 < dL)&&
        decide (0<=13 * dL - 24 * aL)&&
        decide (0<=(13 * dL - 24 * aL) * 39 - (um24 : ℤ) * dL - 24 * bL)
      let endFn:=fun aUe bUe dUe=>
        decide (0 < dUe)&&
        decide (0<=24 * aUe - 22 * dUe)&&
        (decide (0<=(24 * aUe - 22 * dUe) * 39+24 * bUe - ((r24 : ℤ)+36 - (um24 : ℤ)) * dUe)||
         (decide (0<=(24 * aUe - 22 * dUe) * 80+24 * bUe - ((r24 : ℤ)+36 - (um24 : ℤ)) * dUe)&&
          (List.range 41).all (fun dk=>
            let k : ℤ:=(39+dk : ℕ)
            decide ((22 * k+(r24 : ℤ)+35 - (um24 : ℤ)) / 24<=(aUe * k+bUe) / dUe))))
      startOk&&zT coreTree c r24 2 24 (um24 : ℤ) endFn aU bU dU rest
lemma ZQ
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { coreTree:BTree BandSpec} (hTree:coreTree.all zh=true)
    { c r24 um24 : ℕ} (hc:c=1 ∨ c=2) {lks:List InfLink}
    (hchk:ZB coreTree c r24 um24 lks=true)
    { k24 t3 : ℕ} (hk39:39<=k24)
    (ht3_lo:15 * k24<=t3) (ht3_hi:t3 < 24 * k24+r24+36)
    (hu_m24:(t3 - 2 * k24) % 24=um24)
    { odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hr:odd5.length=24 * k24+r24) :
    CoreGoal c t3 odd5:=by
  cases lks with
  | nil=>simp[ZB] at hchk
  | cons lk0 rest=>
    simp only[ZB,BA] at hchk
    rcases hchk with ⟨hmeta0,hrest⟩
    cases hget0:coreTree.get? lk0.coreIdx with
    | none=>rw[hget0] at hrest;cases hrest
    | some sp0=>
      rw[hget0] at hrest
      simp only[BA,DT] at hrest
      rcases hrest with ⟨⟨⟨hdL,hsl0⟩,h39s⟩,hchain⟩
      let u:=t3 - 2 * k24
      let q:=u / 24
      have ht3_eq:(t3 : ℤ)=2 * (k24 : ℤ)+24 * (q : ℤ)+(um24 : ℤ):=by omega
      have hq_min:(if c=1 ∧ (2 : ℤ)=0 ∧ (um24 : ℤ) < 2 then (1 : ℤ) else 0)<=(q : ℤ):=by simp
      have hL0:(zi sp0 lk0).1.1 * (k24 : ℤ)+(zi sp0 lk0).1.2.1<=
          (zi sp0 lk0).1.2.2 * (q : ℤ):=by
        have hq_ge:13 * (k24 : ℤ) - (um24 : ℤ)<=24 * (q : ℤ):=by omega
        dsimp only[zi] at hdL hsl0 h39s ⊢;nlinarith
      by_cases hU0:(zi sp0 lk0).2.2.2 * (q : ℤ)<=
          (zi sp0 lk0).2.1 * (k24 : ℤ)+(zi sp0 lk0).2.2.1
      . exact zQ h4 hC1 hC2 hTree hc hmeta0 hk39 hq_min ht3_eq hodd hr sp0 hget0 hL0 hU0
      . refine ZA h4 hC1 hC2 hTree hc hk39 hq_min ht3_eq hodd hr ?_ rest _ _ _ hchain (by dsimp only[zi] at hU0 ⊢;omega)
        intro aUe bUe dUe he
        simp only[BA,BO,DT,LA] at he
        rcases he with ⟨⟨hdUe,hsl⟩,h39 |⟨h80,hrng⟩⟩
        . have hq_hi:24 * (q : ℤ)<=22 * (k24 : ℤ)+(r24 : ℤ)+35 - (um24 : ℤ):=by omega
          nlinarith
        . have hq_hi:24 * (q : ℤ)<=22 * (k24 : ℤ)+(r24 : ℤ)+35 - (um24 : ℤ):=by omega
          by_cases hbig:80<=k24
          . nlinarith
          . have hr1:=hrng (k24 - 39) (List.mem_range.mpr (by omega))
            have hk_eq:((39+(k24 - 39) : ℕ) : ℤ)=(k24 : ℤ):=by omega
            rw[hk_eq] at hr1
            have hq_le_f:(q : ℤ)<=(22 * (k24 : ℤ)+(r24 : ℤ)+35 - (um24 : ℤ)) / 24:=by omega
            have hq_le:(q : ℤ)<=(aUe * (k24 : ℤ)+bUe) / dUe:=le_trans hq_le_f hr1
            have hdiv:=Int.mul_ediv_add_emod (aUe * (k24 : ℤ)+bUe) dUe
            have hmod:=Int.emod_nonneg (aUe * (k24 : ℤ)+bUe) (b:=dUe) (by omega)
            have hmul:=Int.mul_le_mul_of_nonneg_left hq_le (by omega:0<=dUe)
            linarith
structure zK where
  c : ℕ
  t3 : ℕ
  r : ℕ
  cs:List (List ℕ)
def zI (ft:zK):Bool:=
  let ksFree:=if ft.c==1 then List.replicate ft.t3 3 else 4 :: List.replicate ft.t3 3
  let ks:=ksFree++List.replicate ft.r 5
  (ft.cs.map List.length==ks)&&ZF ks.sum ft.r ft.cs
def kl (bsTree:BTree BandSpec):Bool:=
  (List.range 36).all fun r36=>
    (List.range 18).any fun idx=>
      match bsTree.get? idx with
      | none=>false
      | some sp=>
        let r0:=sp.p1Aff.c0+sp.p2Aff.c0
        let r1:=sp.p1Aff.c1+sp.p2Aff.c1
        decide (0 < r1)&&decide ((36 : ℤ) % r1=0)&&
        decide (((r36 : ℤ) - r0) % r1=0)&&
        decide (sp.kmin * r1<=936+(r36 : ℤ) - r0)&&
        decide (sp.aAff=aC 0)&&decide (sp.hAff=aC 0)&&
        decide (sp.plo=0)&&decide (sp.dlo=0)&&decide (sp.phi=0)&&decide (sp.dhi=0)
lemma ziw
    (h4:zd [4])
    (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { bsTree:BTree BandSpec} (hTree:bsTree.all zh=true)
    (hInf:kl bsTree=true)
    { odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) (hr:936<=odd5.length) :
    CoreGoal 1 0 odd5:=by
  simp only[kl,LA,List.any_eq_true] at hInf
  rcases hInf (odd5.length % 36) (List.mem_range.mpr (Nat.mod_lt _ (by omega))) with ⟨idx,_,hok⟩
  cases hget:bsTree.get? idx with
  | none=>rw[hget] at hok;cases hok
  | some sp=>
    rw[hget] at hok
    simp only[BA,DT] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1_pos,h36_div⟩,hr36_div⟩,hkmin⟩,ha0⟩,hh0⟩,hplo⟩,hdlo⟩,hphi⟩,hdhi⟩
    have hchk:=BTree.all_get? hTree hget
    have hres:sp.resOk=true:=(BA _ _).mp hchk |>.2
    have hp1c2:sp.p1Aff.c2=0:=by simp only[BandSpec.resOk,BA,DT] at hres;exact hres.1.1.1.1
    have hp2c2:sp.p2Aff.c2=0:=by simp only[BandSpec.resOk,BA,DT] at hres;exact hres.1.1.1.2
    let r0:=sp.p1Aff.c0+sp.p2Aff.c0
    let r1:=sp.p1Aff.c1+sp.p2Aff.c1
    have hdiv_r:r1 ∣ ((odd5.length : ℤ) - r0):=by
      have h1:(odd5.length : ℤ) - r0=36 * ((odd5.length / 36 : ℕ) : ℤ)+((odd5.length % 36 : ℕ) : ℤ) - r0:=by omega
      rw[h1]
      rcases Int.dvd_of_emod_eq_zero h36_div with ⟨q1,hq1⟩
      rcases Int.dvd_of_emod_eq_zero hr36_div with ⟨q2,hq2⟩
      refine ⟨q1 * ((odd5.length / 36 : ℕ) : ℤ)+q2,?_⟩
      have:36 * ((odd5.length / 36 : ℕ) : ℤ)+((odd5.length % 36 : ℕ) : ℤ) - r0=
          36 * ((odd5.length / 36 : ℕ) : ℤ)+(((odd5.length % 36 : ℕ) : ℤ) - r0):=by ring
      rw[this,hq1,hq2];ring
    let k : ℤ:=((odd5.length : ℤ) - r0) / r1
    have hmul:r1 * k=(odd5.length : ℤ) - r0:=Int.mul_ediv_cancel' hdiv_r
    have hk_ge:sp.kmin<=k:=by
      have:(936 : ℤ)+((odd5.length % 36 : ℕ) : ℤ)<=(odd5.length : ℤ):=by omega
      nlinarith
    refine Zr h4 hC1 hC2 sp hchk (Or.inl rfl) hodd k 0 hk_ge
      (by rw[hplo,hdlo];simp) (by rw[hphi,hdhi];simp) ?_ ?_ ?_
    . simp only[Aff3.eval,hp1c2,hp2c2,mul_zero,add_zero]
      have:sp.p1Aff.c0+sp.p1Aff.c1 * k+(sp.p2Aff.c0+sp.p2Aff.c1 * k)=r0+r1 * k:=by dsimp only[r0,r1];ring
      rw[this,hmul];omega
    . rw[ha0,hh0,Aff3.eval_aC];simp
    . rw[hh0,Aff3.eval_aC];decide
abbrev nA:=Nat.add
abbrev nS:=Nat.sub
abbrev nM:=Nat.mul
abbrev nD:=Nat.div
abbrev nR:=Nat.mod
abbrev nL:=Nat.ble
abbrev nE:=Nat.beq
abbrev nH:=Nat.shiftLeft
def zm4 (s : ℕ) : ℕ:=match s with | 0=>1 | _=>nS (Nat.pow 2 s) 1
def kE (a2 a2div cnt t0 : ℕ) : ℕ:=
  match a2 with
  | 0=>nH 1 t0
  | _=>nH (nD (nS (Nat.pow 2 (nM a2 cnt)) 1) a2div) t0
def nMax (a b : ℕ) : ℕ:=match nL a b with | true=>b | false=>a
def zm5 (a b d : ℕ) : ℕ:=match nL a b with | true=>0 | false=>nD (nS (nA a (nS d 1)) b) d
def nXor (a m : ℕ) : ℕ:=Nat.xor a (Nat.land a m)
def onNN {α : Type} (z : ℤ) (d : α) (f : ℕ->α) : α:=match z with | Int.ofNat n=>f n | Int.negSucc _=>d
def zou {α : Type} (z : ℤ) (d : α) (f : ℕ->α) : α:=match z with | Int.ofNat (n+1)=>f (n+1) | _=>d
def gd {α : Type} (b:Bool) (d x : α) : α:=match b with | true=>x | false=>d
def bIf {α : Type} (b:Bool) (x y : α) : α:=match b with | true=>x | false=>y
abbrev bE:=@Nat.eq_of_beq_eq_true
abbrev bL:=@Nat.le_of_ble_eq_true
abbrev t1:=@Nat.testBit_one_eq_true_iff_self_eq_zero
abbrev tS:=@Nat.testBit_shiftLeft
lemma zoH {a b : ℕ} (h:a<=b):nL a b=true:=Nat.ble_eq_true_of_le h
lemma zov {a b : ℕ} (h:nL a b=false):b < a:=by
  by_contra hle;rw[zoH (by omega)] at h;cases h
lemma kP (a b : ℕ):nMax a b=max a b:=by
  dsimp only[nMax];cases h:nL a b
  . exact (max_eq_left (Nat.le_of_lt (zov h))).symm
  . exact (max_eq_right (bL h)).symm
lemma max4_le {a b c d : ℕ} :
    let k:=nMax (nMax a b) (nMax c d);a<=k ∧ b<=k ∧ c<=k ∧ d<=k:=by
  dsimp only;rw[kP,kP,kP];omega
lemma zm6 {a d : ℕ} (hd:0 < d):a<=d * ((a+d - 1) / d):=by
  have:=Nat.div_add_mod (a+d - 1) d;have:=Nat.mod_lt (a+d - 1) hd;omega
lemma zob {a b d k : ℕ} (hd:0 < d) (hk:zm5 a b d<=k):a<=b+d * k:=by
  dsimp only[zm5] at hk;cases h:nL a b <;> rw[h] at hk
  . have:=zov h;have:=@zm6 (a - b) d hd;change (a+(d - 1) - b) / d<=k at hk
    rw[show a - b+d - 1=a+(d - 1) - b by omega] at this
    have:=Nat.mul_le_mul_left d hk;omega
  . have:=bL h;omega
lemma zly {a b c t : ℕ} {P:Prop} (ha:a.testBit t=true) (hc:c.testBit t=false)
    (h1:a.testBit t=true->b.testBit t=false->P)
    (h2:b.testBit t=true->c.testBit t=false->P):P:=
  match hb:b.testBit t with | true=>h2 hb hc | false=>h1 ha hb
lemma mbT {a b x t : ℕ} (h:(match nL a b with | false=>0 | true=>x).testBit t=true) :
    a<=b ∧ x.testBit t=true:=by
  cases hb:nL a b <;> rw[hb] at h
  . simp at h
  . exact ⟨bL hb,h⟩
lemma mbF {a b x t : ℕ} (h:(match nL a b with | true=>0 | false=>x).testBit t=true) :
    b < a ∧ x.testBit t=true:=by
  cases hb:nL a b <;> rw[hb] at h
  . exact ⟨zov hb,h⟩
  . simp at h
lemma zop {sh t : ℕ} (h:(nH 1 sh).testBit t=true):t=sh:=by
  change (1 <<< sh).testBit t=true at h;rw[tS,BA,DT] at h
  have:=t1.mp h.2;omega
lemma zoq {rem m t : ℕ} (hr:rem.testBit t=true) (hs:(nXor rem m).testBit t=false) :
    m.testBit t=true:=by
  change (rem ^^^ (rem&&& m)).testBit t=false at hs
  rw[Nat.testBit_xor,Nat.testBit_land,hr] at hs;cases hm:m.testBit t <;> simp[hm] at hs;rfl
lemma zlz {rem sh t : ℕ} (h1:rem.testBit t=true) (h2:(nXor rem (nH 1 sh)).testBit t=false) :
    t=sh:=zop (zoq h1 h2)
lemma zoI {rem m t : ℕ} {f : ℕ->ℕ} {P:Prop} (hr:rem.testBit t=true)
    (hs:(match nE rem 0 with | true=>0 | false=>match nE m 0 with | true=>f rem | false=>f (nXor rem m)).testBit t=false)
    (h1:m.testBit t=true->P) (h2:∀ r',r'.testBit t=true->(f r').testBit t=false->P):P:=by
  cases hz:nE rem 0 <;> rw[hz] at hs
  . cases hm:nE m 0 <;> rw[hm] at hs
    . exact zly hr hs (fun a b=>h1 (zoq a b)) (h2 _)
    . exact h2 _ hr hs
  . have:=bE hz;subst this;simp at hr
lemma geo_tb (s : ℕ) (hs:0 < s) :
    ∀ n,(2 ^ s - 1) ∣ (2 ^ (s * n) - 1) ∧ ∀ y,((2 ^ (s * n) - 1) / (2 ^ s - 1)).testBit y=true->∃ j < n,y=s * j
  | 0=>⟨by simp,fun _ h=>by simp at h⟩
  | n+1=>by
    have h2s:2<=2 ^ s:=Nat.pow_le_pow_right (by omega:0 < 2) hs
    rcases geo_tb s hs n with ⟨⟨q,hq⟩,ih⟩
    have hst:2 ^ (s * (n+1)) - 1=(2 ^ s - 1) * (2 ^ s * q+1):=by
      have:=@Nat.one_le_two_pow (s * n)
      have h1:2 ^ (s * (n+1))=2 ^ s * 2 ^ (s * n):=by rw[Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_comm]
      have:=Nat.le_mul_of_pos_right (2 ^ s) (by omega:0 < 2 ^ (s * n))
      have h2:2 ^ (s * (n+1)) - 1=2 ^ s * (2 ^ (s * n) - 1)+(2 ^ s - 1):=by
        rw[h1,Nat.mul_sub_left_distrib,Nat.mul_one];omega
      rw[h2,hq];ring
    refine ⟨⟨2 ^ s * q+1,hst⟩,fun y h=>?_⟩
    rw[hst,Nat.mul_div_cancel_left _ (by omega),Nat.testBit_two_pow_mul_add q (by omega:1 < 2 ^ s)] at h
    split_ifs at h with hlt
    . have:=t1.mp h;exact ⟨0,by omega,by omega⟩
    . rw[← Nat.mul_div_cancel_left q (by omega:0 < 2 ^ s - 1),← hq] at h
      rcases ih (y - s) h with ⟨j,hj,hyj⟩
      exact ⟨j+1,by omega,by rw[Nat.mul_add,Nat.mul_one];omega⟩
lemma ka {s cnt t0 x : ℕ} (hc:0 < cnt)
    (hb:(kE s (zm4 s) cnt t0).testBit x=true) :
    ∃ j < cnt,x=t0+s * j:=by
  cases s with
  | zero=>exact ⟨0,hc,by have:=zop hb;omega⟩
  | succ s=>
    change (((2 ^ ((s+1) * cnt) - 1) / (2 ^ (s+1) - 1)) <<< t0).testBit x=true at hb
    rw[tS,BA,DT] at hb
    rcases (geo_tb (s+1) (Nat.succ_pos s) cnt).2 (x - t0) hb.2 with ⟨j,hj,hxj⟩;exact ⟨j,hj,by omega⟩
lemma zlL {r t : ℕ} (h1:4<=t+r) (h2:t < max (r+36) (74 - r)) :
    (nS (nH 1 (max (r+36) (74 - r))) (nH 1 (4 - r))).testBit t=true:=by
  set hi:=max (r+36) (74 - r);set lo:=4 - r
  have hf:nS (nH 1 hi) (nH 1 lo)=(2 ^ (hi - lo) - 1) <<< lo:=by
    change 1 <<< hi - 1 <<< lo=_;simp only[Nat.shiftLeft_eq,one_mul]
    rw[show 2 ^ hi=2 ^ (hi - lo) * 2 ^ lo by rw[← Nat.pow_add,Nat.sub_add_cancel (by omega)],Nat.sub_mul,one_mul]
  rw[hf,tS,decide_eq_true (by omega),Bool.true_and,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
lemma Zs {α : Type} {P : α->Prop} {z : ℤ} {d : α} {f : ℕ->α} (hd:P d)
    (hf:∀ n : ℕ,z=(n : ℤ)->P (f n)):P (onNN z d f):=by
  cases z with | ofNat n=>exact hf n rfl | negSucc _=>exact hd
lemma zlA {α : Type} {P : α->Prop} {z : ℤ} {d : α} {f : ℕ->α} (hd:P d)
    (hf:∀ n : ℕ,0 < n->z=(n : ℤ)->P (f n)):P (zou z d f):=by
  cases z with
  | ofNat n=>cases n with | zero=>exact hd | succ m=>exact hf (m+1) (Nat.succ_pos m) rfl
  | negSucc _=>exact hd
lemma zoc {α : Type} {P : α->Prop} {b:Bool} {d x : α} (hd:P d) (hx:b=true->P x):P (gd b d x):=by
  cases b;exact hd;exact hx rfl
lemma zor {α : Type} {P : α->Prop} {b:Bool} {x y : α} (hx:b=true->P x) (hy:b=false->P y) :
    P (bIf b x y):=by
  cases b;exact hy rfl;exact hx rfl
inductive MiniTail where
  | ap (tC0 tC1 a2 a2div h0P h1 : ℕ)
  | h2 (a1 a0P h0P h1 : ℕ)
inductive MiniBS where
  | mk (r0 r1 rMin plo qlo dloA phi qhi dhiP : ℕ) (tl:MiniTail)
def kF (isC1:Bool) (tLim k mLo mHi : ℕ):MiniTail->ℕ
  | .ap tC0 tC1 a2 a2div h0P h1=>
    let hP:=nA h0P (nM h1 k)
    match (match isC1 with | true=>nL 306 hP||nE hP 300 | false=>nL 304 hP) with
    | false=>0
    | true=>
      let t0P:=nA (nA tC0 (nM tC1 k)) (nM a2 mLo)
      match nL 7600 t0P with
      | false=>0
      | true=>
        let t0:=nS t0P 7600
        match nL tLim t0 with
        | true=>0 | false=>kE a2 a2div (nA (nS mHi mLo) 1) t0
  | .h2 a1 a0P h0P h1=>
    let h0k:=nA h0P (nM h1 k)
    let (hReq,cOff):=match isC1 with | true=>(906,0) | false=>(904,4)
    let m1v:=nMax mLo (zm5 hReq h0k 2)
    let h0kc:=nS h0k cOff
    let m2v:=nA m1v (nR (nA h0kc (nM 2 m1v)) 3)
    match nL m2v mHi with
    | false=>0
    | true=>
      let t0P:=nA (nA a0P (nM a1 k)) (nD (nA h0kc (nM 2 m2v)) 3)
      match nL 600 t0P with
      | false=>0
      | true=>
        let t0:=nS t0P 600
        match nL tLim t0 with
        | true=>0 | false=>kE 2 3 (nA (nD (nS mHi m2v) 3) 1) t0
def kG (isC1:Bool) (r tLim : ℕ):MiniBS->ℕ
  | .mk r0 r1 rMin plo qlo dloA phi qhi dhiP tl=>
    match nL rMin r with
    | false=>0
    | true=>
      match (match r1 with | 0=>nE r r0 | _=>nE (nR (nS r r0) r1) 0) with
      | false=>0
      | true=>
        let k:=match r1 with | 0=>0 | _=>nD (nS r r0) r1
        let mLo:=nD (nA (nM plo k) dloA) qlo
        let mHi:=nD (nA (nM phi k) dhiP) qhi
        match nL mLo mHi with
        | false=>0
        | true=>kF isC1 tLim k mLo mHi tl
def kH (isC1:Bool) (r tLim : ℕ):List MiniBS->ℕ->ℕ
  | [],rem=>rem
  | mb :: tl,rem=>
    match nE rem 0 with
    | true=>0
    | false=>
      let m:=kG isC1 r tLim mb
      match nE m 0 with
      | true=>kH isC1 r tLim tl rem
      | false=>kH isC1 r tLim tl (nXor rem m)
inductive BSIdx where
  | mk (e1 o1 e2 o2:List MiniBS)
def okM (r1 r0 m24 r12 : ℕ):Bool:=
  match nE r1 12 with | true=>nE (nR r0 12) r12 | false=>match nE r1 24 with | true=>nE (nR r0 24) m24 | false=>true
def zod (r1 r0 e24 o24 r12 : ℕ) (c1 c2:Bool) (mb:MiniBS):BSIdx->BSIdx
  | .mk e1 o1 e2 o2=>
    let okE:=okM r1 r0 e24 r12;let okO:=okM r1 r0 o24 r12
    .mk (if c1&&okE then mb :: e1 else e1) (if c1&&okO then mb :: o1 else o1)
        (if c2&&okE then mb :: e2 else e2) (if c2&&okO then mb :: o2 else o2)
def zow (rLo rHi e24 o24 r12 : ℕ) (sp:BandSpec) (idx:BSIdx):BSIdx:=
  onNN (sp.p1Aff.c0+sp.p2Aff.c0) idx fun r0=>
  onNN (sp.p1Aff.c1+sp.p2Aff.c1) idx fun r1=>
  onNN sp.kmin idx fun km=>
  onNN sp.plo idx fun plo=>
  zou sp.qlo idx fun qlo=>
  onNN (sp.dlo+300 * sp.qlo) idx fun dloP=>
  onNN sp.phi idx fun phi=>
  zou sp.qhi idx fun qhi=>
  onNN (sp.dhi+300 * sp.qhi) idx fun dhiP=>
  onNN sp.aAff.c1 idx fun a1=>
  onNN sp.aAff.c2 idx fun a2=>
  onNN (sp.hAff.c0+300) idx fun h0P=>
  onNN sp.hAff.c1 idx fun h1=>
  let rMin:=nA r0 (nM r1 km)
  gd (nL rMin rHi&&(match r1 with | 0=>nE km 0&&nL rLo r0&&nL r0 rHi | _=>true)) idx (
    let dloA:=nS (nA dloP qlo) 1
    bIf (sp.hAff.c2==0)
      (onNN (sp.aAff.c0+7500 - 300 * sp.aAff.c2) idx fun a0P=>
       gd (nE (nR h1 3) 0) idx (
         let a2div:=zm4 a2
         bIf (nE (nR h0P 3) 0)
           (zod r1 r0 e24 o24 r12 true false
             (.mk r0 r1 rMin plo qlo dloA phi qhi dhiP (.ap (nA (nD h0P 3) a0P) (nA (nD h1 3) a1) a2 a2div h0P h1)) idx)
           (gd (nE (nR h0P 3) 1&&nL 4 h0P) idx
             (zod r1 r0 e24 o24 r12 false true
               (.mk r0 r1 rMin plo qlo dloA phi qhi dhiP (.ap (nA (nD (nS h0P 4) 3) a0P) (nA (nD h1 3) a1) a2 a2div h0P h1)) idx))))
      (gd (sp.hAff.c2==2&&nE a2 0&&nL 4 h0P) idx
        (onNN (sp.aAff.c0+300) idx fun a0P=>
          zod r1 r0 e24 o24 r12 true true (.mk r0 r1 rMin plo qlo dloA phi qhi dhiP (.h2 a1 a0P h0P h1)) idx)))
def kI (rLo rHi e24 o24 r12 : ℕ):List BandSpec->BSIdx
  | []=>.mk [] [] [] []
  | sp :: tl=>zow rLo rHi e24 o24 r12 sp (kI rLo rHi e24 o24 r12 tl)
def zY (r : ℕ):List zk->ℕ->ℕ->ℕ × ℕ × List zk
  | [],r1,r2=>(r1,r2,[])
  | sp :: tl,r1,r2=>
    let sr:=nA sp.p1 sp.p2
    match nL r sr with
    | false=>zY r tl r1 r2
    | true=>match nE sr r with
      | false=>(r1,r2,sp :: tl)
      | true=>
        if validH 1 (sp.h : ℤ) then zY r tl (nXor r1 (nH 1 (nA sp.a (nD sp.h 3)))) r2
        else if validH 2 (sp.h : ℤ) then zY r tl r1 (nXor r2 (nH 1 (nA sp.a (nD (nS sp.h 4) 3))))
        else zY r tl r1 r2
def subTU (c r : ℕ):List zK->ℕ->ℕ
  | [],rem=>rem
  | ft :: tl,rem=>
    if ft.r==r&&ft.c==c then subTU c r tl (nXor rem (nH 1 ft.t3))
    else subTU c r tl rem
def Zv (isC1:Bool):List (ℕ × ℕ):=
  if isC1 then [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)] else [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
def InRC24 (isC1:Bool) (t3 r : ℕ):Prop:=
  let p:=(Zv isC1).getD ((t3+r) % 12) (74,36)
  p.1<=t3+r ∧ r+p.2<=t3
lemma zS (isC1:Bool) (r12 : ℕ) :
    let p:=(Zv isC1).getD r12 (74,36)
    p.1<=74 ∧ p.2<=36:=by
  by_cases h12:r12 < 12
  . revert isC1 r12;decide
  . have hlen:(Zv isC1).length<=r12:=by cases isC1 <;> (simp[Zv];omega)
    simp only[List.getD,List.getElem?_eq_none hlen,Option.getD_none];decide
def rc24C1:List (ℕ × ℕ × ℕ):=[(0,48,22),(1,25,5),(2,74,36),(3,51,11),(4,40,22),(5,29,9),(6,42,16),(7,43,11),(8,68,30),(9,33,5),(10,46,16),(11,35,7)]
def rc24C2:List (ℕ × ℕ × ℕ):=[(0,48,14),(1,25,5),(2,38,6),(3,27,5),(4,28,6),(5,41,7),(6,54,8),(7,31,5),(8,32,6),(9,33,5),(10,34,6),(11,47,7)]
def zZ (r tLim : ℕ):List (ℕ × ℕ × ℕ)->ℕ->ℕ
  | [],rem=>rem
  | (m12,n0,dmin) :: tl,rem=>
    match nE rem 0 with
    | true=>0
    | false=>
      let lo:=nMax (nS n0 r) (nA r dmin)
      let t0:=nA lo (nR (nS (nA 12 m12) (nR (nA lo r) 12)) 12)
      let m:=match nL tLim t0 with | true=>0 | false=>kE 12 4095 (nA (nD (nS (nS tLim 1) t0) 12) 1) t0
      match nE m 0 with
      | true=>zZ r tLim tl rem
      | false=>zZ r tLim tl (nXor rem m)
def zbr (isC1:Bool) (r rem : ℕ) : ℕ:=
  if isC1&&nL 24 r&&!(nE r 28)&&!(nE r 32) then nXor rem 2 else rem
def zm7 (isC1:Bool) (r tLim : ℕ) (tbls:List zK) (mbs:List MiniBS) (rem : ℕ) : ℕ:=
  let r1:=match nL r 28 with | true=>subTU (if isC1 then 1 else 2) r tbls rem | false=>rem
  let r2:=zbr isC1 r r1
  kH isC1 r tLim mbs (zZ r tLim (if isC1 then rc24C1 else rc24C2) r2)
def zH (idx:BSIdx) (rLo : ℕ) (tbls:List zK) :
    ℕ->ℕ->List zk->Bool
  | _,0,_=>true
  | dq,left+1,s0s=>
    let r:=nA rLo (nM 12 dq)
    match nL r 935 with
    | false=>zH idx rLo tbls (nA dq 1) left s0s
    | true=>
      let tLim:=nMax (nA r 36) (nS 74 r)
      let tgt:=nS (nH 1 tLim) (nH 1 (nS 4 r))
      let (r1_0,r2_0,s0_rest):=zY r s0s tgt tgt
      let isEv:=nE (nR dq 2) 0
      match idx with
      | .mk e1 o1 e2 o2=>
        nE (zm7 false r tLim tbls (match isEv with | true=>e2 | false=>o2) r2_0) 0&&
        zH idx rLo tbls (nA dq 1) left s0_rest
def zc (rem q0 cnt : ℕ) (bsList:List BandSpec) (sps0D:List zk) (tbls:List zK):Bool:=
  let rLo:=12 * q0+(if rem==0 then 12 else rem)
  let rHi:=min 935 (rLo+12 * cnt)
  zH (kI rLo rHi (nR rLo 24) (nR (nA rLo 12) 24) (nR rLo 12) bsList) rLo tbls 0 cnt sps0D
def zD (c : ℕ) (mb:MiniBS):Prop:=
  ∀ {r tLim t3 : ℕ} {odd5:List ℕ},odd5.length=r->
    (∀ L ∈ odd5,5<=L ∧ L % 2=1)->(kG (c==1) r tLim mb).testBit t3=true->CoreGoal c t3 odd5
def IdxOk:BSIdx->Prop
  | .mk e1 o1 e2 o2=>
    (∀ mb ∈ e1,zD 1 mb) ∧ (∀ mb ∈ o1,zD 1 mb) ∧
    (∀ mb ∈ e2,zD 2 mb) ∧ (∀ mb ∈ o2,zD 2 mb)
lemma zbs {r1 r0 e24 o24 r12 : ℕ} {c1 c2:Bool} {mb:MiniBS} {idx:BSIdx}
    (hidx:IdxOk idx) (h1:c1=true->zD 1 mb) (h2:c2=true->zD 2 mb) :
    IdxOk (zod r1 r0 e24 o24 r12 c1 c2 mb idx):=by
  have hs:∀ {c : ℕ} {b k:Bool} {l:List MiniBS},(∀ x ∈ l,zD c x)->(b=true->zD c mb)->
      ∀ x ∈ (if b&&k then mb :: l else l),zD c x:=fun hl hm x hx=>by
    split_ifs at hx with h;swap;exact hl x hx
    rcases List.mem_cons.mp hx with rfl | h';exact hm ((BA _ _).mp h).1;exact hl x h'
  cases idx;exact ⟨hs hidx.1 h1,hs hidx.2.1 h1,hs hidx.2.2.1 h2,hs hidx.2.2.2 h2⟩
lemma zix {isC1:Bool} {r tLim r0 r1 km plo qlo dloP phi qhi dhiP t3 : ℕ} {tl:MiniTail}
    (h0:r1=0->km=0)
    (hb:(kG isC1 r tLim (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP tl)).testBit t3=true) :
    ∃ k mLo mHi,km<=k ∧ r0+r1 * k=r ∧ mLo=(plo * k+(dloP+qlo - 1)) / qlo ∧
      mHi=(phi * k+dhiP) / qhi ∧ mLo<=mHi ∧ (kF isC1 tLim k mLo mHi tl).testBit t3=true:=by
  dsimp only[kG] at hb;rcases mbT hb with ⟨hmin,hb⟩
  cases r1 with
  | zero=>
    cases he:nE r r0 <;> rw[he] at hb
    . simp at hb
    . rcases mbT hb with ⟨hmlh,hb⟩;exact ⟨0,_,_,(by rw[h0 rfl]),(by have:=bE he;omega),rfl,rfl,hmlh,hb⟩
  | succ m=>
    cases he:nE (nR (nS r r0) (m+1)) 0 <;> rw[he] at hb
    . simp at hb
    . rcases mbT hb with ⟨hmlh,hb⟩;have hm:(r - r0) % (m+1)=0:=bE he
      have hdm:=Nat.div_add_mod (r - r0) (m+1)
      change r0+(m+1) * km<=r at hmin
      have hkm_le:km<=(r - r0) / (m+1):=Nat.le_of_mul_le_mul_left (by rw[hm,Nat.add_zero] at hdm;omega) (by omega:0 < m+1)
      exact ⟨(r - r0) / (m+1),_,_,hkm_le,(by omega),rfl,rfl,hmlh,hb⟩
lemma kn {isC1:Bool} {r tLim t : ℕ} {P:Prop} :
    ∀ {l:List MiniBS} {rem : ℕ},(∀ x ∈ l,(kG isC1 r tLim x).testBit t=true->P)->
      rem.testBit t=true->(kH isC1 r tLim l rem).testBit t=false->P
  | [],_,_,hr,hs=>by dsimp only[kH] at hs;rw[hr] at hs;cases hs
  | x :: tl,_,hall,hr,hs=>zoI hr hs (hall x List.mem_cons_self) fun _=>kn fun y hy=>hall y (List.mem_cons_of_mem _ hy)
lemma kB {c r t3 : ℕ} {odd5:List ℕ} (hc:c=1 ∨ c=2)
    (hlen:odd5.length=r) (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) :
    ∀ {l:List zK} {rem : ℕ},l.all zI=true->
      rem.testBit t3=true->(subTU c r l rem).testBit t3=false->CoreGoal c t3 odd5
  | [],_,_,hr,hs=>by dsimp only[subTU] at hs;rw[hr] at hs;cases hs
  | ft :: tl,_,hTU,hr,hs=>by
    simp only[List.all_cons,BA] at hTU;dsimp only[subTU] at hs
    split_ifs at hs with h;swap;exact kB hc hlen hodd hTU.2 hr hs
    refine zly hr hs (fun ha hb=>?_) (kB hc hlen hodd hTU.2)
    simp only[BA,beq_iff_eq] at h;have ht:=zlz ha hb
    have hc':=hTU.1;simp only[zI,BA,beq_iff_eq] at hc'
    have hU:=zv _ (List.replicate ft.r 5) ft.cs hc'.1 (by simpa using hc'.2)
    rw[show ft.r=odd5.length by omega] at hU;have hG:=lengthen_odds5 hodd hU;unfold CoreGoal
    rcases hc with rfl | rfl <;> simpa[h.2,ht,List.cons_append] using hG
lemma Z1 {r : ℕ} :
    ∀ {l:List zk} {r1 r2 : ℕ},l.all zu=true->(zY r l r1 r2).2.2.all zu=true
  | [],_,_,_=>rfl
  | sp :: tl,_,_,h=>by
    have h':=h;simp only[List.all_cons,BA] at h;dsimp only[zY]
    cases nL r (nA sp.p1 sp.p2);exact Z1 h.2
    cases nE (nA sp.p1 sp.p2) r;exact h'
    split_ifs <;> exact Z1 h.2
lemma zbt {isC1:Bool} {r t rem : ℕ}
    (hr:rem.testBit t=true) (hs:(zbr isC1 r rem).testBit t=false) :
    isC1=true ∧ t=1 ∧ 24<=r ∧ r ≠ 28 ∧ r ≠ 32:=by
  dsimp only[zbr] at hs
  split_ifs at hs with hc
  . simp only[BA,Bool.not_eq_true'] at hc
    have ht1:t=1:=zlz hr hs
    have h24:24<=r:=bL hc.1.1.2
    have h28:r ≠ 28:=fun h=>by subst h;cases hc.1.2
    have h32:r ≠ 32:=fun h=>by subst h;cases hc.2
    exact ⟨hc.1.1.1,ht1,h24,h28,h32⟩
  . rw[hr] at hs;cases hs
lemma ZN {isC1:Bool} {r tLim t : ℕ} :
    ∀ {l:List (ℕ × ℕ × ℕ)} {rem : ℕ},
      (∀ e ∈ l,e.1 < 12 ∧ (Zv isC1).getD e.1 (74,36)=(e.2.1,e.2.2))->
      rem.testBit t=true->(zZ r tLim l rem).testBit t=false->InRC24 isC1 t r
  | [],_,_,hr,hs=>by dsimp only[zZ] at hs;rw[hr] at hs;cases hs
  | (m12,n0,dmin) :: tl,_,hall,hr,hs=>
    zoI hr hs
      (fun hm=>by
        have hhd:=hall (m12,n0,dmin) List.mem_cons_self
        rcases mbF hm with ⟨_,hm⟩
        rcases ka (by change 0 < _+1;omega) hm with ⟨j,_,htj⟩
        have hlo:nMax (nS n0 r) (nA r dmin)=max (n0 - r) (r+dmin):=kP _ _
        change t=nMax (nS n0 r) (nA r dmin)+(12+m12 - (nMax (nS n0 r) (nA r dmin)+r) % 12) % 12+12 * j at htj
        have hm12:(t+r) % 12=m12:=by omega
        unfold InRC24;rw[hm12,hhd.2];dsimp only;omega)
      (fun _=>ZN fun e he=>hall e (List.mem_cons_of_mem _ he))
lemma zlv (isC1:Bool) :
    ∀ e ∈ (if isC1 then rc24C1 else rc24C2),e.1 < 12 ∧ (Zv isC1).getD e.1 (74,36)=(e.2.1,e.2.2):=by
  cases isC1 <;> intro e he <;> simp only[↓reduceIte,BF,rc24C1,rc24C2,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
lemma zeB {c r tLim t3 rem : ℕ} {odd5:List ℕ}
    { tbls:List zK} {mbs:List MiniBS}
    (hc:c=1 ∨ c=2) (hlen:odd5.length=r) (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hTU:tbls.all zI=true) (hMB:∀ m ∈ mbs,zD c m)
    (hNotRC:¬ InRC24 (c==1) t3 r)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=r ∧ r ≠ 28 ∧ r ≠ 32))
    (hrem:rem.testBit t3=true) (hz:zm7 (c==1) r tLim tbls mbs rem=0):CoreGoal c t3 odd5:=by
  have he:=congrArg (fun x=>x.testBit t3) hz;rw[Nat.zero_testBit] at he;dsimp only[zm7] at he
  set r1:=match nL r 28 with | true=>subTU (if (c==1) then 1 else 2) r tbls rem | false=>rem
  set r2:=zbr (c==1) r r1
  set r3:=zZ r tLim (if (c==1) then rc24C1 else rc24C2) r2
  cases hr1:r1.testBit t3
  . dsimp only[r1] at hr1
    cases h28:nL r 28 <;> rw[h28] at hr1
    . rw[hrem] at hr1;cases hr1
    . have hc':(if (c==1)=true then 1 else 2)=c:=by rcases hc with rfl | rfl <;> rfl
      rw[hc'] at hr1;exact kB hc hlen hodd hTU hrem hr1
  . cases hr2:r2.testBit t3
    . have hsw:=zbt hr1 hr2
      exact absurd ⟨beq_iff_eq.mp hsw.1,hsw.2⟩ hNotSW
    . cases hr3:r3.testBit t3
      . exact absurd (ZN (zlv (c==1)) hr2 hr3) hNotRC
      . exact kn (fun mb hm h=>hMB mb hm hlen hodd h) hr3 he
section FinRemSound
variable (h4:zd [4]) (hC1:∀ n,2<=n->zd (List.replicate n 3))
  (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
include h4 hC1 hC2
lemma Ze {r : ℕ} (t3 : ℕ) {odd5:List ℕ}
    (hlen:odd5.length=r) (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) :
    ∀ {l:List zk} (r1 r2 : ℕ),l.all zu=true->
      (r1.testBit t3=true->(zY r l r1 r2).1.testBit t3=false->CoreGoal 1 t3 odd5) ∧
      (r2.testBit t3=true->(zY r l r1 r2).2.1.testBit t3=false->CoreGoal 2 t3 odd5)
  | [],_,_,_=>⟨(fun a b=>by dsimp only[zY] at b;rw[a] at b;cases b),(fun a b=>by dsimp only[zY] at b;rw[a] at b;cases b)⟩
  | sp :: tl,r1,r2,h0D=>by
    simp only[List.all_cons,BA] at h0D;dsimp only[zY]
    cases nL r (nA sp.p1 sp.p2);exact Ze t3 hlen hodd r1 r2 h0D.2
    cases heq:nE (nA sp.p1 sp.p2) r
    . exact ⟨(fun a b=>by rw[a] at b;cases b),(fun a b=>by rw[a] at b;cases b)⟩
    . have hre:sp.p1+sp.p2=odd5.length:=by have:sp.p1+sp.p2=r:=bE heq;omega
      have h1:∀ {c : ℕ} (hc:c=1 ∨ c=2) (hv:validH c (sp.h : ℤ)=true),
          t3=sp.a+(if c=1 then sp.h / 3 else (sp.h - 4) / 3)->CoreGoal c t3 odd5:=fun hc hv ht=>
        kt h4 hC1 hC2 sp h0D.1 hc hodd hre hv (by
          rcases hc with rfl | rfl <;> (simp[validH] at hv;simp at ht ⊢;omega))
      split_ifs with hc1 hc2
      . have ih:=Ze t3 hlen hodd (nXor r1 (nH 1 (nA sp.a (nD sp.h 3)))) r2 h0D.2
        exact ⟨fun hb hs=>zly hb hs (fun a b=>h1 (Or.inl rfl) hc1 (zlz a b)) ih.1,ih.2⟩
      . have ih:=Ze t3 hlen hodd r1 (nXor r2 (nH 1 (nA sp.a (nD (nS sp.h 4) 3)))) h0D.2
        exact ⟨ih.1,fun hb hs=>zly hb hs (fun a b=>h1 (Or.inr rfl) hc2 (zlz a b)) ih.2⟩
      . exact Ze t3 hlen hodd r1 r2 h0D.2
lemma zoe {rLo rHi e24 o24 r12 : ℕ} {sp:BandSpec} (hchk:zh sp=true)
    { idx:BSIdx} (hidx:IdxOk idx):IdxOk (zow rLo rHi e24 o24 r12 sp idx):=by
  dsimp only[zow]
  refine Zs hidx fun r0 hr0=>Zs hidx fun r1 hr1=>Zs hidx fun km hkm=>
    Zs hidx fun plo hplo=>zlA hidx fun qlo hqlop hqlo=>Zs hidx fun dloP hdlo=>
    Zs hidx fun phi hphi=>zlA hidx fun qhi _ hqhi=>Zs hidx fun dhiP hdhi=>
    Zs hidx fun a1 ha1=>Zs hidx fun a2 ha2=>Zs hidx fun h0P hh0=>
    Zs hidx fun h1 hh1=>zoc hidx fun hlive=>?_
  have hr1_0:r1=0->km=0:=fun h0=>by simp only[h0,BA] at hlive;exact bE hlive.2.1.1
  have hpre:∀ {c : ℕ} {tl:MiniTail},(c=1 ∨ c=2)->
      (∀ k mLo mHi tLim t3,mLo<=mHi->(kF (c==1) tLim k mLo mHi tl).testBit t3=true->
        ∃ mv,mLo<=mv ∧ mv<=mHi ∧
          3 * sp.aAff.eval (k : ℤ) ((mv : ℤ) - 300)+sp.hAff.eval (k : ℤ) ((mv : ℤ) - 300)=3 * (t3 : ℤ)+(if c=1 then 0 else 4) ∧
          validH c (sp.hAff.eval (k : ℤ) ((mv : ℤ) - 300))=true)->
      zD c (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP tl):=by
    intro c tl hc htl r tLim t3 odd5 hlen hodd hbit
    rcases zix hr1_0 hbit with ⟨k,mLo,mHi,hk_ge,hreq,hmLo,hmHi,hmlh,hbit⟩
    rcases htl k mLo mHi tLim t3 hmlh hbit with ⟨mv,hlo,hhi,ht3_z,hh_ok⟩
    have hres:=((BA _ _).mp hchk).2
    have hp12:sp.p1Aff.c2=0 ∧ sp.p2Aff.c2=0:=by simp only[BandSpec.resOk,BA,DT] at hres;exact ⟨hres.1.1.1.1,hres.1.1.1.2⟩
    have hcd:plo * k+dloP<=qlo * mv:=by
      have hc1:plo * k+dloP<=qlo * ((plo * k+dloP+qlo - 1) / qlo):=zm6 hqlop
      rw[show plo * k+dloP+qlo - 1=plo * k+(dloP+qlo - 1) by omega] at hc1
      exact le_trans hc1 (Nat.mul_le_mul_left qlo (hmLo ▸ hlo))
    have hhi':qhi * mv<=phi * k+dhiP:=le_trans (Nat.mul_le_mul_left qhi (hmHi ▸ hhi)) (Nat.mul_div_le _ _)
    refine Zr h4 hC1 hC2 sp hchk hc hodd (k : ℤ) ((mv : ℤ) - 300) (by rw[hkm];exact_mod_cast hk_ge)
      (by have h1z:(plo : ℤ) * k+dloP<=(qlo : ℤ) * mv:=by exact_mod_cast hcd
          rw[hplo,hqlo];linarith [hdlo,hqlo])
      (by have h2z:(qhi : ℤ) * mv<=(phi : ℤ) * k+dhiP:=by exact_mod_cast hhi'
          rw[hphi,hqhi];linarith [hdhi,hqhi])
      ?_ ht3_z hh_ok
    simp only[Aff3.eval,hp12.1,hp12.2,zero_mul,add_zero]
    have hr_z:(r0 : ℤ)+r1 * k=odd5.length:=by exact_mod_cast hreq.trans hlen.symm
    rw[show sp.p1Aff.c0+sp.p1Aff.c1 * (k : ℤ)+(sp.p2Aff.c0+sp.p2Aff.c1 * (k : ℤ))=(sp.p1Aff.c0+sp.p2Aff.c0)+(sp.p1Aff.c1+sp.p2Aff.c1) * (k : ℤ) by ring,hr0,hr1]
    exact hr_z
  refine zor (fun hh2=>Zs hidx fun a0P ha0=>zoc hidx fun hh1m3=>?_) (fun _=>zoc hidx fun hh2=>Zs hidx fun a0P ha0=>?_)
  . have hh2':sp.hAff.c2=0:=beq_iff_eq.mp hh2;have hh1':h1 % 3=0:=bE hh1m3
    have hap:∀ c tC0,(c=1 ∨ c=2)->h0P % 3=(if c=1 then 0 else 1)->
        3 * tC0+(if c=1 then 0 else 4)=3 * a0P+h0P->
        zD c (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP
          (.ap tC0 (nA (nD h1 3) a1) a2 (zm4 a2) h0P h1)):=by
      intro c tC0 hc hm3 h3t
      refine hpre hc fun k mLo mHi tLim t3 hmlh hbit=>?_
      dsimp only[kF] at hbit
      cases hhok:(match (c==1) with | true=>nL 306 (nA h0P (nM h1 k))||nE (nA h0P (nM h1 k)) 300 | false=>nL 304 (nA h0P (nM h1 k))) <;> rw[hhok] at hbit
      . simp at hbit
      ·
        rcases mbT hbit with ⟨ht0,hbit⟩;rcases mbF hbit with ⟨_,hbit⟩
        rcases ka (show 0 < nA (nS mHi mLo) 1 by change 0 < mHi - mLo+1;omega) hbit with ⟨j,hj,htj⟩
        change 7600<=tC0+(h1 / 3+a1) * k+a2 * mLo at ht0
        change j < mHi - mLo+1 at hj
        change t3=tC0+(h1 / 3+a1) * k+a2 * mLo - 7600+a2 * j at htj
        have hh_ev:sp.hAff.eval (k : ℤ) ((mLo+j : ℕ) - 300 : ℤ)=(h0P+h1 * k : ℕ) - 300:=by
          simp only[Aff3.eval,hh2',zero_mul,add_zero,hh1];push_cast;linarith [hh0]
        refine ⟨mLo+j,by omega,by omega,?_,?_⟩
        . rw[hh_ev];simp only[Aff3.eval,ha1,ha2]
          have ht3n:t3+7600=tC0+(h1 / 3+a1) * k+a2 * (mLo+j):=by rw[Nat.mul_add];omega
          have ht3i:(t3 : ℤ)+7600=(tC0 : ℤ)+((h1 / 3 : ℕ)+a1) * k+a2 * (mLo+j : ℕ):=by exact_mod_cast ht3n
          have h3t':(3 : ℤ) * tC0+(if c=1 then 0 else 4)=3 * a0P+h0P:=by rcases hc with rfl | rfl <;> (simp at h3t ⊢;omega)
          have h3h1:(3 : ℤ) * (h1 / 3 : ℕ)=h1:=by omega
          have hkh1:(3 : ℤ) * ((h1 / 3 : ℕ) : ℤ) * (k : ℤ)=(h1 : ℤ) * (k : ℤ):=congrArg (fun x=>x * (k : ℤ)) h3h1
          rw[ha2] at ha0;push_cast at ht3i hkh1 ⊢;ring_nf at ha0 ht3i h3t' hkh1 ⊢;linarith [ha0,ht3i,h3t',hkh1]
        . have h1k3:(h1 * k) % 3=0:=by rw[show h1=3 * (h1 / 3) by omega,Nat.mul_assoc,Nat.mul_mod_right]
          rw[hh_ev];rcases hc with rfl | rfl
          . simp only[beq_self_eq_true,BO] at hhok;simp at hm3;simp[validH]
            rcases hhok with h6 | h0
            . right;have:306<=h0P+h1 * k:=bL h6;omega
            . left;have:h0P+h1 * k=300:=bE h0;omega
          . simp only[show (2==1)=false by decide] at hhok;simp at hm3;simp[validH]
            have:304<=h0P+h1 * k:=bL hhok;omega
    refine zor (fun hm0=>zbs hidx (fun _=>hap 1 (nA (nD h0P 3) a0P) (Or.inl rfl) (bE hm0) (by have hmod:h0P % 3=0:=bE hm0;change 3 * (h0P / 3+a0P)+0=_;omega)) (by simp))
      (fun _=>zoc hidx fun hm1=>?_)
    rw[BA] at hm1;have h1':=bE hm1.1;have h4':=bL hm1.2
    exact zbs hidx (by simp) (fun _=>hap 2 (nA (nD (nS h0P 4) 3) a0P) (Or.inr rfl) h1' (by have h1m:h0P % 3=1:=h1';change 3 * ((h0P - 4) / 3+a0P)+4=_;omega))
  . simp only[BA,beq_iff_eq] at hh2
    have ha2z:sp.aAff.c2=0:=by rw[ha2,bE hh2.1.2];rfl
    have hh4:=bL hh2.2
    have hh2_ok:∀ c,(c=1 ∨ c=2)->zD c (.mk r0 r1 (nA r0 (nM r1 km)) plo qlo (nS (nA dloP qlo) 1) phi qhi dhiP (.h2 a1 a0P h0P h1)):=by
      intro c hc;refine hpre hc fun k mLo mHi tLim t3 _ hbit=>?_
      dsimp only[kF] at hbit
      set h0k:=nA h0P (nM h1 k)
      set hReq:=(match (c==1) with | true=>(906,0) | false=>(904,4)).1
      set cOff:=(match (c==1) with | true=>(906,0) | false=>(904,4)).2
      set m1v:=nMax mLo (zm5 hReq h0k 2)
      set m2v:=nA m1v (nR (nA (nS h0k cOff) (nM 2 m1v)) 3)
      rcases mbT hbit with ⟨hm2h,hbit⟩;rcases mbT hbit with ⟨ht0,hbit⟩;rcases mbF hbit with ⟨_,hbit⟩
      rcases ka (show 0 < nA (nD (nS mHi m2v) 3) 1 by change 0 < (mHi - m2v) / 3+1;omega) hbit with ⟨j,hj,htj⟩
      have hm1:m1v=max mLo (zm5 hReq h0k 2):=kP _ _
      have h2m:hReq<=h0k+2 * m1v:=zob (by omega) (by omega)
      have hm2e:m2v=m1v+(h0k - cOff+2 * m1v) % 3:=rfl
      have hh0e:h0k=h0P+h1 * k:=rfl
      change 600<=a0P+a1 * k+(h0k - cOff+2 * m2v) / 3 at ht0
      change j < (mHi - m2v) / 3+1 at hj
      change t3=a0P+a1 * k+(h0k - cOff+2 * m2v) / 3 - 600+2 * j at htj
      have hh_ev:sp.hAff.eval (k : ℤ) ((m2v+3 * j : ℕ) - 300 : ℤ)=(h0k : ℤ)+2 * m2v+6 * j - 900:=by
        simp only[Aff3.eval,hh1,hh2.1.1];rw[hh0e];push_cast;linarith [hh0]
      refine ⟨m2v+3 * j,by omega,by omega,?_,?_⟩
      . rw[hh_ev];simp only[Aff3.eval,ha1,ha2z,zero_mul,add_zero]
        have hcO:(cOff : ℤ)=(if c=1 then 0 else 4) ∧ cOff<=h0k:=by
          rcases hc with rfl | rfl;exact ⟨rfl,Nat.zero_le _⟩;exact ⟨rfl,by show 4<=h0k;omega⟩
        have ht3i:(3 : ℤ) * (t3+600 : ℕ)=(3 * (a0P+a1 * k)+(h0k - cOff+2 * m2v)+6 * j : ℕ):=by exact_mod_cast (by omega:3 * (t3+600)=_)
        push_cast [Nat.cast_sub hcO.2] at ht3i ⊢;linarith
      . rw[hh_ev];rcases hc with rfl | rfl
        . have:hReq=906 ∧ cOff=0:=⟨rfl,rfl⟩;simp[validH];omega
        . have:hReq=904 ∧ cOff=4:=⟨rfl,rfl⟩;simp[validH];omega
    exact zbs hidx (fun _=>hh2_ok 1 (Or.inl rfl)) (fun _=>hh2_ok 2 (Or.inr rfl))
lemma zbj (rLo rHi e24 o24 r12 : ℕ) :
    ∀ {bs:List BandSpec},bs.all zh=true->IdxOk (kI rLo rHi e24 o24 r12 bs)
  | [],_=>⟨(fun _ h=>nomatch h),(fun _ h=>nomatch h),(fun _ h=>nomatch h),(fun _ h=>nomatch h)⟩
  | sp :: tl,h=>by simp only[List.all_cons,BA] at h;exact zoe h4 hC1 hC2 h.1 (zbj rLo rHi e24 o24 r12 h.2)
lemma zF {rem q0 cnt : ℕ}
    { bsList:List BandSpec} {sps0D:List zk} {tbls:List zK}
    (hBS:bsList.all zh=true)
    (h0D:sps0D.all zu=true) (hTU:tbls.all zI=true)
    (hrows:zc rem q0 cnt bsList sps0D tbls=true)
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hbig:4<=t3+odd5.length) (hhi:t3 < max (odd5.length+36) (74 - odd5.length))
    (hr935:odd5.length<=935)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    { dq : ℕ} (hdq:dq < cnt)
    (hr_eq:12 * (q0+dq)+(if rem==0 then 12 else rem)=odd5.length):CoreGoal c t3 odd5:=by
  dsimp only[zc] at hrows;set rLo:=12 * q0+(if rem==0 then 12 else rem)
  set idx:=kI rLo (min 935 (rLo+12 * cnt)) (nR rLo 24) (nR (nA rLo 12) 24) (nR rLo 12) bsList
  have hidx:IdxOk idx:=zbj h4 hC1 hC2 rLo _ _ _ _ hBS
  have hgo:∀ left dq0 s0s,s0s.all zu=true->
      zH idx rLo tbls dq0 left s0s=true->
      dq0<=dq->dq < dq0+left->CoreGoal c t3 odd5:=by
    intro left;induction left with
    | zero=>intro _ _ _ _ _ _;omega
    | succ left ih=>
      intro dq0 s0s h0s hgo hlo hlt;simp only[zH] at hgo
      set r:=nA rLo (nM 12 dq0)
      rw[zoH (by change rLo+12 * dq0<=935;omega)] at hgo;dsimp only at hgo
      rcases idx with ⟨e1,o1,e2,o2⟩;simp only[BA] at hgo
      set tgtM:=nS (nH 1 (nMax (nA r 36) (nS 74 r))) (nH 1 (nS 4 r))
      set p0:=zY r s0s tgtM tgtM
      by_cases hcur:dq=dq0
      . subst hcur
        have hlen:odd5.length=r:=by change odd5.length=rLo+12 * dq;omega
        have htgt:tgtM.testBit t3=true:=by
          dsimp only[tgtM];rw[kP];exact zlL (by omega) (by omega)
        have h0Ds:=Ze h4 hC1 hC2 t3 hlen hodd tgtM tgtM h0s
        have hmb:∀ {c' : ℕ} {a b:List MiniBS} {isE:Bool},(∀ m ∈ a,zD c' m)->(∀ m ∈ b,zD c' m)->
            ∀ m ∈ (match isE with | true=>a | false=>b),zD c' m:=by intro c' a b isE ha hb;cases isE;exact hb;exact ha
        subst hc
        cases h2:p0.2.1.testBit t3
        . exact h0Ds.2 htgt h2
        . exact zeB (Or.inr rfl) hlen hodd hTU (hmb hidx.2.2.1 hidx.2.2.2) (hlen ▸ hNotRC) (hlen ▸ hNotSW) h2 (bE hgo.1)
      . exact ih (dq0+1) p0.2.2 (Z1 h0s) hgo.2 (by omega) (by omega)
  exact hgo cnt 0 sps0D h0D hrows (Nat.zero_le _) (by omega)
end FinRemSound
def kQ {α : Type}:List α->List α × List α
  | []=>([],[])
  | [a]=>([a],[])
  | a :: b :: t=>let (l,r):=kQ t;(a :: l,b :: r)
def BTree.ofListGo {α : Type} : ℕ->List α->BTree α
  | _,[]=>.nil
  | _,[a]=>.leaf a
  | 0,a :: _=>.leaf a
  | f+1,l=>let (e,o):=kQ l;.node (BTree.ofListGo f e) (BTree.ofListGo f o)
def BTree.ofList {α : Type} (l:List α):BTree α:=BTree.ofListGo 12 l
def ZT {α : Type} (bits : ℕ) (dec : ℕ->α) : ℕ->ℕ->List α
  | 0,_=>[]
  | n+1,w=>dec (w % (1 <<< bits)) :: ZT bits dec n (w >>> bits)
def zoW : ℕ->ℤ | 0=>0 | 1=>6 | 2=>12 | _=>18
def zoJ : ℕ->ℤ | 0=>0 | 1=>6 | 2=>12 | _=>24
def zoK : ℕ->ℤ | 0=>0 | 1=>6 | 2=>12 | 3=>18 | _=>24
def kN (tree:BTree BandSpec) (c r24 : ℕ) (stepT remT : ℤ) (idx : ℕ):InfLink:=
  match tree.get? idx with
  | none=>⟨idx,0,0,0,0⟩
  | some sp=>
    let rA0:=sp.p1Aff.c0+sp.p2Aff.c0
    let rA1:=sp.p1Aff.c1+sp.p2Aff.c1
    let t3A0:=3 * sp.aAff.c0+sp.hAff.c0
    let t3A1:=3 * sp.aAff.c1+sp.hAff.c1
    let t3A2:=3 * sp.aAff.c2+sp.hAff.c2
    let c4 : ℤ:=if c==1 then 0 else 4
    let ck1:=24 / rA1
    let ck0:=((r24 : ℤ) - rA0) / rA1
    let cm1:=(3 * stepT) / t3A2
    let cm0:=(3 * remT+c4 - t3A0 - t3A1 * ck0) / t3A2
    ⟨idx,ck1,ck0,cm1,cm0⟩
def kh (hc : ℕ) : ℕ:=
  if hc==0 then 0 else if hc % 2==0 then 3 * (hc / 2) else 3 * (hc / 2)+4
def qX (pi:List ℕ) (start : ℕ) : ℕ->ℕ->List ℕ
  | 0,_=>[]
  | fuel+1,cur=>
    let nxt:=pi.getD cur 0
    if nxt==start then [cur] else cur :: qX pi start fuel nxt
def Z3 (pi:List ℕ) (M : ℕ) : ℕ->ℕ->List (List ℕ)
  | 0,_=>[]
  | n+1,vis=>
    let i:=M - 1 - n
    if vis.testBit i then Z3 pi M n vis
    else
      let cyc:=qX pi i M i
      let vis':=cyc.foldl (fun acc x=>acc||| (1 <<< x)) vis
      cyc :: Z3 pi M n vis'
def zim (avail:List ℕ) : ℕ->ℕ->List ℕ × ℕ
  | 0,w=>([],w)
  | n+1,w=>
    let len:=avail.length
    let idx:=w % len
    let (rest,w'):=zim (avail.eraseIdx idx) n (w / len)
    (avail.getD idx 0 :: rest,w')
def kR (c t3 r w : ℕ):zK × ℕ:=
  let M:=(if c==1 then 0 else 4)+3 * t3+5 * r
  let head:=(List.range r).map (fun i=>M - 2 - i)
  let avail:=(List.range M).filter (fun x=>!(M - 1 - r<=x&&x < M - 1))
  let (tail,w'):=zim avail (M - r) w
  let pi:=head++tail
  let actCyc:=(List.range r).map (fun i=>qX pi i M i)
  let vis0:=actCyc.foldl (fun acc cyc=>cyc.foldl (fun a x=>a||| (1 <<< x)) acc) 0
  let freeCyc:=Z3 pi M M vis0
  let c4s:=freeCyc.filter (fun cyc=>cyc.length==4)
  let c3s:=freeCyc.filter (fun cyc=>cyc.length !=4)
  (⟨c,t3,r,c4s++c3s++actCyc⟩,w')
lemma Qi {α : Type} {p : α->Bool} :
    ∀ l:List α,l.all p=true->(kQ l).1.all p=true ∧ (kQ l).2.all p=true
  | [],_=>⟨rfl,rfl⟩
  | [a],h=>by simpa[kQ] using h
  | a :: b :: t,h=>by
    simp only[List.all_cons,BA] at h
    have ih:=Qi t h.2.2
    simp only[kQ,List.all_cons,BA]
    exact ⟨⟨h.1,ih.1⟩,⟨h.2.1,ih.2⟩⟩
lemma BTree.all_ofListGo {α : Type} {p : α->Bool} :
    ∀ (f : ℕ) (l:List α),l.all p=true->(BTree.ofListGo f l).all p=true
  | _,[],_=>by simp[BTree.ofListGo,BTree.all]
  | _,[a],h=>by simpa[BTree.ofListGo,BTree.all] using h
  | 0,a :: _ :: _,h=>by simp only[List.all_cons,BA] at h;simpa[BTree.ofListGo,BTree.all] using h.1
  | f+1,a :: b :: t,h=>by
    have hs:=Qi (a :: b :: t) h
    simp only[BTree.ofListGo,BTree.all,BA]
    exact ⟨BTree.all_ofListGo f _ hs.1,BTree.all_ofListGo f _ hs.2⟩
lemma BTree.all_ofList {α : Type} {p : α->Bool} {l:List α} (h:l.all p=true) :
    (BTree.ofList l).all p=true:=BTree.all_ofListGo 12 l h
lemma za {α : Type} {p : α->Bool} {a b:List α}
    (ha:a.all p=true) (hb:b.all p=true):(a++b).all p=true:=by
  simp[ha,hb]
def kJ (b : ℕ) : ℕ->ℕ->List ℕ × ℕ
  | 0,w=>([],w)
  | n+1,w=>let (rest,w'):=kJ b n (w / b);(w % b :: rest,w')
def Zf (base : ℕ) : ℕ->ℕ->List (List ℕ)
  | 0,_=>[]
  | n+1,w=>
    let len:=w % 7+1;let (idxs,w'):=kJ base len (w / 7)
    idxs :: Zf base n w'
def ze (c t3 r w : ℕ):zK:=⟨c,t3,r,(kR c t3 r w).1.cs⟩
def zoX : ℕ->ℤ | 0=>0 | 1=>2 | 2=>3 | _=>6
def Z2 (n w : ℕ):List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ):=
  ZT 27 (fun v=>
    let a1:=zoW (v % 4);let v:=v >>> 2;let a2:=zoJ (v % 4);let v:=v >>> 2
    let p11:=zoJ (v % 4);let v:=v >>> 2;let p21:=zoK (v % 8);let v:=v >>> 3
    let h1:=zoX (v % 4);let v:=v >>> 2
    let h2 : ℤ:=if v % 2==1 then 2 else 0;let v:=v >>> 1
    let tpl:=v % 32;let v:=v >>> 5;let hs:=v % 8;let v:=v >>> 3
    let m1e:=v % 2==1;let v:=v >>> 1
    (a1,a2,p11,p21,h1,h2,tpl,hs,m1e,v % 4,(v >>> 2) % 4,(v >>> 4) % 4)) n w
def kS (slTbl:List (ℤ × ℤ × ℤ × ℤ))
    (cfgs:BTree (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ))
    (ao : ℤ) (ab : ℕ) (p1o : ℤ) (p1b : ℕ) (p2o : ℤ) (p2b : ℕ) (ho : ℤ) (hb kmB : ℕ)
    (d1o : ℤ) (d1b : ℕ) (d2o : ℤ) (d2b : ℕ) : ℕ->ℕ->List BandSpec
  | 0,_=>[]
  | n+1,w=>
    let a0 : ℤ:=((w % ab : ℕ) : ℤ) - ao;let w:=w / ab
    let p10 : ℤ:=((w % p1b : ℕ) : ℤ) - p1o;let w:=w / p1b
    let p20 : ℤ:=((w % p2b : ℕ) : ℤ) - p2o;let w:=w / p2b
    let h0 : ℤ:=((w % hb : ℕ) : ℤ) - ho;let w:=w / hb
    let kmin : ℤ:=((w % kmB : ℕ) : ℤ);let w:=w / kmB
    let sid:=w % 44;let w:=w / 44
    let dlo : ℤ:=((w % d1b : ℕ) : ℤ) - d1o;let w:=w / d1b
    let dhi : ℤ:=((w % d2b : ℕ) : ℤ) - d2o;let w:=w / d2b
    let cid:=w % 151;let w:=w / 151
    let (plo,qlo,phi,qhi):=slTbl.getD sid (0,1,0,1)
    let (a1,a2,p11,p21,h1,h2,tpl,hs,m1e,s1,s2,s3):=(cfgs.get? cid).getD (0,0,0,0,0,0,0,0,false,0,0,0)
    let (nB,g1,g2,g3,m1,m2,m3):=getTpl0D tpl
    { aAff:=⟨a0,a1,a2⟩,p1Aff:=⟨p10,p11,0⟩,p2Aff:=⟨p20,p21,0⟩,hAff:=⟨h0,h1,h2⟩,
      ra6:=(a0 % 6).toNat,ra12:=(a0 % 12).toNat,rp1_6:=(p10 % 6).toNat,rp1_12:=(p10 % 12).toNat,
      rp2_6:=(p20 % 6).toNat,rp2_12:=(p20 % 12).toNat,nBands:=nB,hs:=hs,m1End:=m1e,
      g1:=f3N g1,g2:=f3N g2,g3:=f3N g3,m1:=f3F m1,m2:=f3F m2,m3:=f3F m3,
      s1:=toF4' s1,s2:=toF4' s2,s3:=toF4' s3,kmin:=kmin,plo:=plo,qlo:=qlo,dlo:=dlo,phi:=phi,qhi:=qhi,dhi:=dhi} ::
      kS slTbl cfgs ao ab p1o p1b p2o p2b ho hb kmB d1o d1b d2o d2b n w
def kb (n w : ℕ):List (ℕ × ℕ × Bool × ℕ × ℕ × ℕ):=
  ZT 15 (fun v=>(v % 32,(v >>> 5) % 8,(v >>> 8) % 2==1,(v >>> 9) % 4,(v >>> 11) % 4,(v >>> 13) % 4)) n w
def zbu (step base mask : ℕ) (mk : ℕ->zk):List zk:=
  ((List.range 6).filter fun i=>mask.testBit i).map fun i=>mk (base+step * i)
def Zt (cfg : ℕ × ℕ × Bool × ℕ × ℕ × ℕ) (a p1 p2 h : ℕ):zk:=
  let (tpl,hs,m1e,s1,s2,s3):=cfg;⟨a,p1,p2,h,tpl,hs,m1e,s1,s2,s3⟩
def zeC (dec : ℕ->List zk × ℕ) : ℕ->ℕ->List zk × ℕ
  | 0,w=>([],w)
  | n+1,w=>let (xs,w1):=dec w;let (ys,w2):=zeC dec n w1;(xs++ys,w2)
def ZY (dec : ℕ->List zk × ℕ) (on:Bool) (w : ℕ):List zk × ℕ:=
  if !on then ([],w) else zeC dec (w % 63+1) (w / 63)
def cfg6Tree:BTree (ℕ × ℕ × Bool × ℕ × ℕ × ℕ):=BTree.ofList (kb 154 0x21a2c068051a01c81c2e2a8430b0122334218486d102942b4078588d105a1027e164891089b53b22664434b013e132800dc6d086211144024021a10921442288c510019a0920028c8cc08a10430288411a059038682a804480c913342104428e86c0023224f491e9da0042a7a5050a85a13d82388451e80a12480365028c99100c2a56841211d113c82690408a89a013941440e9a89bd3a2c644489109a20a2818d411096210c864688cca9996114444846d081c102420a54c488d91096a7240c48821501227704e8901920b2008d009a8511132224884910111022046840c889c23b2626806c80995037a68500d209900328466025b02163920124c0d000b5092002400ce19910b2226648cd1a143b6a46800c80db4136826800da81a0133016d)
def cfgMTree:BTree (ℕ × ℕ × Bool × ℕ × ℕ × ℕ):=BTree.ofList (kb 36 0x2d610b02308faa0f54408053089aa18c205a833500aa035402289101faa0100498411606aa104066a8c550aaa04c22180125834b144022a8135086a08d401a84308061)
def cfg9Tree:BTree (ℕ × ℕ × Bool × ℕ × ℕ × ℕ):=BTree.ofList (kb 53 0x49c34145068e148a1914923ae880c891ae8386870d261a163055c8e88129827300e6a28e1d701c3011c228c06190aec544820f0510aa24723f6b88d120c3035c068c45701a2c7442e88dd120a30146668905705a3015c0a881d110a21144268815180a2)
def zb (r : ℕ) : ℕ->ℕ->List zk
  | 0,_=>[]
  | k+1,w=>
    if w % 2==0 then zb (r+12) k (w / 2)
    else
      let w:=w / 2;let pm:=w % 63+1;let w:=w / 63
      let (l0,w):=ZY (fun w=>
        let cid:=w % 154;let w:=w / 154;let hc:=w % 83;let w:=w / 83;let a:=w % 414
        ([Zt ((cfg6Tree.get? cid).getD (0,0,false,0,0,0)) a r 0 (kh hc)],w / 414)) (pm.testBit 0) w
      let (l1,w):=ZY (fun w=>
        let cid:=w % 154;let w:=w / 154;let hc:=w % 83;let w:=w / 83;let a0:=w % 414;let w:=w / 414;let mk:=w % 64
        (zbu 6 a0 mk fun a=>Zt ((cfg6Tree.get? cid).getD (0,0,false,0,0,0)) a r 0 (kh hc),w / 64)) (pm.testBit 1) w
      let (l2,w):=ZY (fun w=>
        let cid:=w % 36;let w:=w / 36;let hc:=w % 83;let w:=w / 83;let dp1:=w % 128;let p1:=r / 2+dp1 - 118
        ([Zt ((cfgMTree.get? cid).getD (0,0,false,0,0,0)) 0 p1 (r - p1) (kh hc)],w / 128)) (pm.testBit 2) w
      let (l3,w):=ZY (fun w=>
        let cid:=w % 36;let w:=w / 36;let dp1:=w % 128;let w:=w / 128;let hc0:=w % 83;let w:=w / 83;let mk:=w % 64;let p1:=r / 2+dp1 - 118
        (zbu 3 (kh hc0) mk fun h=>Zt ((cfgMTree.get? cid).getD (0,0,false,0,0,0)) 0 p1 (r - p1) h,w / 64)) (pm.testBit 3) w
      let (l4,w):=ZY (fun w=>
        let cid:=w % 53;let w:=w / 53;let hc:=w % 83;let w:=w / 83;let dp1:=w % 128;let w:=w / 128;let a:=w % 414;let p1:=r / 2+dp1 - 118
        ([Zt ((cfg9Tree.get? cid).getD (0,0,false,0,0,0)) a p1 (r - p1) (kh hc)],w / 414)) (pm.testBit 4) w
      let (l5,w):=ZY (fun w=>
        let cid:=w % 53;let w:=w / 53;let hc:=w % 83;let w:=w / 83;let dp1:=w % 128;let w:=w / 128;let a0:=w % 414;let w:=w / 414;let mk:=w % 64;let p1:=r / 2+dp1 - 118
        (zbu 6 a0 mk fun a=>Zt ((cfg9Tree.get? cid).getD (0,0,false,0,0,0)) a p1 (r - p1) (kh hc),w / 64)) (pm.testBit 5) w
      l0++l1++l2++l3++l4++l5++zb (r+12) k w
lemma hbase_4:zd [4]:=hasCycleGDL_of_verifyTableBool [4] [[0,2,3,1]] (by decide) (by decide)
def slopeTbl:List (ℤ × ℤ × ℤ × ℤ):=[(0,1,0,1),(0,1,1,1),(0,1,1,2),(0,1,1,3),(0,1,1,4),(0,1,1,5),(0,1,2,1),(0,1,2,5),(0,1,3,1),(0,1,3,2),(0,1,5,4),(0,1,6,2),(0,1,9,10),(1,1,6,5),(1,1,13,10),(1,2,3,2),(1,5,4,5),(1,10,17,50),(2,1,2,1),(2,1,12,5),(2,1,13,5),(2,3,12,5),(2,25,17,50),(3,10,17,25),(31,15,8,3),(31,25,64,25),(31,50,32,25),(31,100,16,25),(37,15,236,75),(109,150,29,30),(109,150,293,300),(109,150,299,300),(161,75,209,75),(182,75,61,15),(191,75,46,15),(209,300,257,300),(218,75,58,15),(218,75,287,75),(218,75,293,75),(218,75,299,75),(221,300,281,300),(239,75,287,75),(239,300,287,300),(251,75,293,75)]
def zin:BTree (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ):=BTree.ofList (Z2 38 0x122431a4448634c7440a88e8815075102a0aa20540d010a082158f11a4b1e0146634428ec680d198d08d102a22486340544d491a158d239231a10a205411440a80a881501d13521ba26a413440a880918d109231a402463433440a806881501d102a1ba205404c30a002021401008280a0112020022402004480d008280000050++Z2 38 0x15102847640248f0904484900920120024044004424800880900108d105083a205880c804905100910a201200806a0c5440a00e881410320120365024430804885900910c24117ba26a401440a98a89a921a3b1a63466340a8cc68828da90bd102a0a208d010411a18a88151342b1e4147634c28cc6909218d31d13520aa26a4++Z2 38 0x630b5063a20584ec800881100110a2002408500405440089a14088530b5002616a043110662288140340350274400447440a03a881401510522145028f7440a881220010d28024144004409000826881410244199ba2050405106681940a045100210a205004cd0008920010451028882080042c80440a8816102201263a2050++Z2 37 0x4724004f7440a119100910120124024024c5440b1112001133200210a20a1374500101900111c441980a2004849000819b11431d105200a20a4c5441426e8816055105088a20a18d0a0480d94089133010c0440244490042099808705100268a20a404c24a1a28801305105202650244c88008912001055100202a20a1)
def uBSP:=kS slopeTbl zin 0 22 2 26 5 25 17 34 76 111 114 1 113
def uBSE:=kS slopeTbl zin 53 197 2 300 5 300 17 93 39 111 260 189 301
abbrev zr (l:List BandSpec):=l.all zh=true
abbrev zg (l:List zk):=l.all zu=true
abbrev zq (l:List zK):=l.all zI=true
def bsH0:=uBSP 18 0x3c162d8256f59e0a922d1962e5f95d7fe31aefbb58066a90b9014262e4f1f9fa3419544dd68afd93e70bb0a685eea939e2bdbdd00ab0bf16354f827311acdf824845f209e552b5dca637c2fdb739912e8816384f6286ba2266c46810ab6281e0dbe416a77d60f7299267de0b4ff4ac51c1771d2
def zoV:=BTree.ofList bsH0
def bsH0_d:PL (bsH0.all zh=true):=⟨by decide +kernel⟩
namespace H3P
def ziy:=uBSP 29 0x2f27a8c0806640df6dd68a695b41e2d1cf28fef8c14dafb5bb77cb59cc461d0ead4ddc5765c0956e9c7248c19d1043e5c13c62520cb063a9c27ab0b5aab6fb3ba87340c1634c944cec26a54760c87e61cdd6b82285a7f49d6f2e5dba4a34df957539735d2ff1de2383efd511857e6d06507ff0dc9dd168be1dd596a479a0c0be3e257a448ab21b5850d9ecf43250663a32cb5d23fd5dae33795c553239352eed6daa5530456713dff9790c182fc3cc0b70d06c8871143e1f84572
def ziz:=uBSP 29 0x23621e03e5e6f79da7fc0f9f97ab7070d1dae1d7bb95970606c334bb0718ce904d95a7d63f868b380310e3435411b547bf3ecb548b6418aef66cc8f38c6805cb023fe2acd1773f3d52efa5729cdd60f0de0bbcc0c0c8b4d776598db43e1eb68c17ba644c97a99b238c36d0412a2e8d1e94d1631563a486736a237ac1449c50be79b2869b71663073b415283ec447839f6e990a4c974cceaf51564670dc27acf9e4e69f4a769af9dbb383f51c41e78f9f341d6d9943c924fe6aafc
def ziA:=uBSP 28 0x5f168f47202ce1ce1eabd14de7e17ff30c676b1d566eeada7bf40d94e7097b327c065159b8183553cc0bdf14a34e349881f9b4c4313310939c3248a295c73af22cbd80841e688d2736377533615c340c0eb26741cba5bf011b5816327a51b115a54fef6abc29385e1cae2433c203c472e26a699376902c5f761b3ec663000cd739d61dcd807535c5989b43b3b6f5ee1b88ad4670fd5b1534163b42cf88e4cf8c566079aba047c2e505f50a8bd528b831de5a620a
def zox:=ziy++ziz++ziA
def ziB:=uBSE 24 0x9b20d0965d51737ae5f185a998aba68edde0e5c67f52ffca7659007629ccca3e9545694a13dc33878c19e5a8bc28599a57f5955e9ccbc801f3477c7250ac55396bab7329abaac5b576b7528850f7291e263d60b0ccd120995ad357df70a95e1d0d7ec0d8d95761feefae3ce5e56efa1cdef2b1ded552b8a99503af8044262f1ff3f63eec1f5964f9da90327f0a86626611a77c53feb7124001a751cf7e7daf3dfb8bec7e13b9933e4ffee46adaf03ec052c926676ab244b82ea8c3079c69fdf11af1b
def ziC:=uBSE 23 0x5619da1684341d27ccefedef75f0f82a200947d4b384446938483b7acb488334630dd59052ffeecac0886300679b6a5850b0ba573929873d327a8d7113bdb2c5f4a42e7773c014a27f414d190816888ef4395a1d9b1771fae476a1239805d15e257610676f971d2e352f35c8233ed8d613cb2aff2bbd405da32e21cd7c482faa22545ba96143111df59e24d13e0184c7509c8c936450fc1e4e3a9347b5fb3b069a5fcf1408e9c97753f0b1978167077a956cde8d057d7a6d4e1d4
def zoL:=ziB++ziC
def Qj:=bsH0++zox++zoL
def ziD:=uBSP 30 0x43c211dfa64da2b04eb9fb3cab1b2e1e030e400122135f06256e8b1db0b145a46a376188e3a2bbf74d446495d96a17a85fa3a370acf97fded31d4e2f5f3b9db5fdcf52d834674667cbb0b450fba6951571cd5c904aa6d258f4a60532864552aa78d4e7bf300e4e5d0cab37f8551356efd0f9526adc10963ba53daae237030418092d9a31ce919672eb8553cbd54a09a23e5320d5ff440bf0ece0cbbd111cde38b7489a4c9610603dd844cbf19be1e2a14a919359f5b3d997471c0b8d626749a69e
def ziE:=uBSP 30 0x422de5bedc32139593434b2ff9c2cd516c5644d034694308f76c2a5b4420559621abf50000871a8e6f21f0fa11cf0c6cb3341d653570476d46d67e75a3bf7366db7ab5c181f80d37f2316a21fe1fc0159e8e1c41dc3a1f371a0bc91e0d02796f8d9bde29a870414eff2b0511e76286608eb775db58d851a1ec1d90942f80ed46c1e5664081d8090de2295f241132af9491ebea43fb870a5d4e3cd00cd2d47ebf9cf97582317c1ce768dbd9af12127783c2ef4036dea23a5bc27cf571f524762322
def ziF:=uBSP 30 0x2ef041b9ed18ca5404a77cf3e92a607443ff7781290bb03c657e847dfe1666db864a39b6f29dda57fe94cbf5337531fc8e19c1db660f500024b83a3cf7a6e949fffa445fac92db344405cb87c2ffeb337561dd2c573bee1225fc72f8ddce1f793c9b360c9abc106561db398f89b7e79e015cd8e0e3dab69777eb12c2b7a38638f0f3272589e2599111df0ff620dff6e26095eb252c5876e6e790a4e6cf7ae215ad4f67eb5dea2b7a9cc4b97a2e4ae311610769db1dcc5e0dc303bfd00e71ea4464
def ziG:=uBSP 30 0x54c17c9e2578c74d511aa519add63f351b144107b38754f499ac7d46751a7323332e1305cc30e33a070eb9e7c495fede99d27e7e0ae8b01eab6fd1461ec2dcd098b2f06a476408c711822d90faaf7398b62cc222d3b586c01335e854d5c848b7c3132e6ad40d760fb8501bc65596208a3b8eea2cb62a40035090fb7104867dd82111efc0e568fae0b9cac8afd6219200e9f561c7f25845b57137d45c22183a84a99adf26584da9b1f153503870f498f80076aaeedcaf2543540d59933f90bc267e
def ziH:=uBSP 26 0x15420a370933daa7dc7778d7a66e3cfbfa646212fcfcab844184014169b1af56bd94f36984cbf173b903613fe4fc960bc220cffc4316bd76f96b6b841479393503525e48f006087da07b0b469c8b02766343e2d14a535838abb768eb784e4e3f68c943792554c0d10a327519be50726a942a5bedf80d594a4a2c15170eddd3ff8f12e84df88ac34c51ed812261696c942802710e29466ca6a38a9f179ccf4629fa70856eba344ea
def zoy:=ziD++ziE++ziF++ziG++ziH
def ziI:=uBSE 32 0x1cb152536110c7bdbba0857a77003b858b7acf6549b7f8d2703636372151dfffd862d22d3252efe26906f6f44e706ff18d5446474ebf93a35e97d9bb8194b503e96e7f8c36970f8513b3b8a3bbfdf8ceae5979d0aa517feccf5c4ff89a7df0137e67543f2fe571dc960651c8c6734dd81151e84538e052f2be53e1e546559c59e88d0ee4875170e9a85b963c6f1beddccf58b119fca915b194a0cdd704f4fb1234a4f7389cc5bf2fefafb9fabfa6b304fd37da55f41fc0168314f4e3e59624502e422810c5cc79e822d3bd20c4b29202ddab1798d2996c5d4c31994091ecfc03c418548c6a0312d3e785b3b60b71abeb2a16f83adaaf65e4e8768de2a901c6fa29cee2d
def ziJ:=uBSE 32 0x1f592cc583d55172226ff944a2690b0884e960580bf52e8db97f338c39c6c10977424938cd70b977dcceaf2b99f415716d2446924b98beb45a257a231e855b24243413c0adec9aa880754bbc22eebe50168ad1c1bfeb92be6e48efa9960b9d559c4c1ff5c7729753db5b923201c6e3536b48e9376366699ac2a25f5c6f9b189816de713eae960740466b543838f0f3f34ea4a335bb17be90e7f1c0dc0a49ecc05d30fa1bf90a3d906b91355329640c62f8e4a3539132eac6ba8afe993922b6ce3ff443c199647144afaddebd93d9688ccdc44d44f58e4990a5bff9eddf956e7570408ae4cb2d057a25e196b6417fa291918d9d6f1af16f508c695af2294d1b334013148
def zoM:=ziI++ziJ
def Qk:=bsH0++zoy++zoM
def ziK:=uBSP 29 0x3736790fc3ff272e41f291cd0dabd4dfaa12051fdbca0f3eeb87af872f9b1a7f8346a8f11dabab4546160bc0c50a17ba6889ffb9e01935155fcee18dbebe28170a0f68dad02e8d579fb284927f05186a19b82a83d9ccf1072a0d1fb36701fb7bbbf5f95dd635fe1d37ede90c5f8b5cefde211fd60dbb908030971e2eebf8026c40e4393b4fa0e058dd221c17c9fad6809635c25bcd0ef5a6353703d756aec13c9b234f453731f88431d844536f226b9bb0182b54447d46272122e
def ziL:=uBSP 29 0x46b2ab0f89c26e89e47214b27aa68795a96741e57471a5258c7f1ab7f5bb89789eda3f8ea19e0ed1c67b44c8ebf4216273112fbfbffca75edde67c1d51a3d9a8f152934c5bf979ad82563537eb2f71982fc7d13cea4f5e58fd4627d567b87d381e70f6991b54bbd0219afabaf6a9d297a850206842b86b45e305d38537cf010529387278e4b4d0192eb4892b99e3b755d74c841c925ea549abaa746c1db93bc0ecc0b52b31840c0fdf7b854283a16a82386ee371717faa2de958e
def ziM:=uBSP 28 0x64acff8bdf2a093ce38566501f94b68b20897c5a064e9ef34f85d46ba81f001860dbf13cf8907cb54f4714661cc013438df777869e83e2e63d37f78c64ce35d6947103ebd043dc1c3a555441436892037103bc60486f842cf66d98120f71f5b835bf736b30b6844a225cce813b0784de8f64f5e41b779eb2e1d8538b1e19e680a1bcd95b48c40edcd8b631e8856e1ec16b485096186358fba40767cdf88e4e0a4bfd81bbfa4e1e133204f68cffb3d2a634b4e83f
def zoz:=ziK++ziL++ziM
def ziN:=uBSE 31 0x30d5008b1fde0c59d5ae6d1c50ac2e76e78b5309ec47f2f35f5f6985283faf67ddd449f2ea701fa918e2227f56626482d3a9ff6da15586b152a5fd027bfc387793a7ad9d30bde0eddebf734b53306dcd3726e3869e6d0829c171b632dad16cd9b2bfd05713c62cfebd38ca26927c8c2f000d6c525121c051471a1df62745d8a166a827d53bec2119c626632e29d26ff65cb8bcd5029401d6d07963bc7ec13483a7d9a678820e81be22e876f09c9ac1b709bf542b1050b4316269b48ffd5b37c111bff6a195885827e42e146923321792310e574e2ea1b9201301cb057577eccb55f197639f859347e3531fbc2ce443391dd07f9ca2a0a9a1c9de04b
def ziO:=uBSE 30 0x1af0a8dd930ed5c1e48cfda400e1a42bcc64c3e2b72f391821b6021b63b0fc2c3926e15cce261287e8af63e2cafdde615ef138cf68d7afcd59d7de923bf1aadbc28d6026865cf7259b055d6854b90c5fc7f45d201e2a247fe32ead07392b1f3f592091e9c49d92a143374ed0c4c71a5aafc491b6d46066ad986eedd9bd3df6563fe4eb012f1fff6a7d012349a49d8f7b0794f81ee05a3f02d3cce4a2d898996ab46fbf07a4ccc37db1a4e460de6d9a2446d6f67bb2b963e890480894df575196baa15aa52ce9d97e91cbd0dbc7b222eed63daaa7c4e1951297f5cce817dbaf8558d6007edfb19d4bf274044a078a9359a6a9709
def zoN:=ziN++ziO
def Ql:=bsH0++zoz++zoN
def ziP:=uBSP 29 0x331429f68f159983d1426f2155b71e4b15f160b7dafa8a0e7318ecb3ae3079f3cd667ddd5d0ed5a86817fd19dc5eff3972d91cca16ed3cec1bfd431813fc51e05bf341072a9b75fbf9e6efac99a680aff2e9812e647283c873f8ba1754e7a26de2b8f11b19ed51d771cfde8003d8166f7676e7f9638bd3ef34f1d1dc7ced7ef77173d0a446fe738eec4e2d12d96fd89835a99f7967e9e97336b68f90a7eaf621ba6ce857875f6b9d0f91ef1e8f96e1a7ce88c94887a3b6f9169a6
def ziQ:=uBSP 29 0x4a9f2c31f4e632132d254e94e7a89efd9a2dab8902a02802b04c139432e65f2ff18e23f72c1e158762034a37a528e910a5febbaac5d7f867339cc677949b9c95b092dd99a39f6943c099ba02f67282c282f4ad0981d04bdbe9b0d9d2597bdd6a39f35bfa986a75526284637b9097778b8231489cc5c1ff4ea6ae6994d9745d77caa759065bc9158e82f0198fe05f03dc32739a5e87b375fd2602c54aee3254e888e059a441dd057b1b436c7e70d2f0319b4fc09c37229fe8819e2
def ziR:=uBSP 28 0x64acffaeb2db9653faad91c70340fc6505414bfbf66f9e787cd0e2b5583c9441add61f4ca83cd50606febaf3f92b29790537529ed45efa526d8edb742931f5783fb700c3f25a54e24be486d566a280ed11e0add3d4bb65d3c6ab7a81fc5c5feeef9c6461c456c8c8ec5196c66ec98ac3e399d0bbf0acbbf8ffbc291328f0ffa4c1d6f7daf3740c4d9e90d2143f9301d8e18cbd9b52c12c1a026a4b005e509b99a5a3034e1fec4f5b4c1093767e0aec9d3ea0155f
def zoA:=ziP++ziQ++ziR
def ziS:=uBSE 28 0x17eb4e9f7cf58a2e3180db430fdb7c2ed3dd1151c32d5ab5716386781806a4af35f05fd99080692af49f6c1b405956512e44b48cd663c6e58a178f20b644b0d33f4777453259f941ef5583b60f61a7ce2147520a70b6313f80e4259f508bf6c7238fd6e44988fe31c88010233bf232b6a57e5d6f18da4394dc19e89a7a4b0f369d36336ced8bbc0ac26c27a241e9c750b63a7810bfbc0d209421d5c1d054719d434038c4d118f5d59958f346cfea3cd43e262ff94f196b4fff76e2e1751c54066fe3a0197e8f36c9ddf120e3eb04416727353a61b7d912115b1670cb1f972a87f3ee10
def ziT:=uBSE 28 0xb49eb0a1f940879e168a31b3c4bc1058805ae3a0ee28f3344948f99c9fe4beead15c0d9adcaf23a22c27167b132df2a720be3566d7a973f5c70eedf248f430ac6f8a573adac4090597d7dd3fa6432e03f25a33d988fd4215ec2b9c64adb420e196a246fd5acb5dba46923777c5a02b284b8c987cf0c8051f98e184505f051af14ff1aa5f70a1c97a33bb7afe1ec95e4bfe1592eb4bc7d461c1db040a1843480b148b11b57bb5bb3e0e92608ba0eecb7feb2f383ab6dfb13ff62c7853907bd178e882b52b5b989a36d858abb08e65d3226892681a29f9ffca590b8c92f598b2f6e4f13a
def ziU:=uBSE 26 0x48d8a4557f3b854a2f04943f5f67204d273f04e0da81bc2b07f0ed9dbd035375d5d17e9eed24a91db194b7cefe0253eb019960f07cc2cc1f0e8f713078b2f494f59c9fb9bff4a87a9cc134a1d1d4310ebcfec2d4122b225e1c104326213136213df9a764608cd990d772932845682f991b02d17343af87b30abb917cd0feaa27a02c53b657ed3b4c951f4da4bdcd3fa0fe728691ceaf87501b4e1cb4fefec659a075d9e7d93ed9d0925ddf98d4756ab6014452c93b2c5d7b0bbb2a4d159d712a89f7b863d718d4c0ef5d2cda8239a2b06b935e
def zoO:=ziS++ziT++ziU
def Qm:=bsH0++zoA++zoO
def ziV:=uBSP 28 0xce604a23e5dca5c4ddc1bd04cf4495950133d1f8e578bbe640b9ae0029d3d84b69658d38188a3107c6754b42757d4afe9c097197d93dcbfd9fc2ee61a09440592e80d13b688a9f07dacd334e0849c3f559b486c2329685c9a2dad8bf1c45ef0f2b4f12e045d0440081823570ebec0fa7ec755af105efdb17cae2cd480c2110b42774db2b12ea7b63c71ceb8557a23664a98e8b9f46670a0415ea32776b7118a943239c2416249d6610f0147f258d6e7d7412f072
def ziW:=uBSP 28 0xc940fe4bca6588b0417a7c6de23841921ba982a0d4f893ae8267febe16d6c4d43882a1b43dc391a623069b7caca6ef2b4f889473cf98505de06b4bc2ec3e0511cf84d9e34ffc818d470520954030982ca105bbb56a5a2105c0a0df493033963bc25ed298230e010b4113abfc5f059386c2e5f83777b4fe3340b9330bc21fbea425fb16bcdcba8b93c35515cdd6b7940dacaa3d79a61af995c07716509f869282d5b8f8281798a5f1be41f8fd159de6f67ac66a2b
def ziX:=uBSP 28 0x80cea00497202a01873a4f966cfd93529198914577d697f4ce7abc6bf9d7799b6fdc8dbc43861cacbe504d9b338746e4a93dda1f386c6f53671a1a949efdb11b3691ba5d67dffc22aac512f384afe9a787dc406f118b33e1aef62bb416f63296e8e063447d6542a82eed777069955354e18bc9eb0d5bbc1baf4fb38c6aad1642d504a9f36a3fda9944642a73b352b7e8113e145d8af55b6bc121bc5c8ea1663db9b9a46004d8a84b611f9c0ff2182417c21f00e1
def ziY:=uBSP 26 0x104cf83282f723b0eaa0b58747342a17696093dd014e6ffbb35561b2b8cabc6b5f649f82926cc61c259006da9aaee99ddc33f0c1d760a8dea6525f573c36c012af9bab58f94f9ab939b74229fa210bb999b5ed97778930bf79751aa101f852c5e94823d03e215e544bacac9fafbde3ef0b5f7466dba40bed213b0eba213be9ce94690c7e0f7748736b88fd6151a174ac3c7e53f2a6fe2eecd54813ca8065ab963c58a97c39d613b
def zoB:=ziV++ziW++ziX++ziY
def ziZ:=uBSE 28 0x2028e411023c7a8e6a800b394847e55df475ff3073e56d0ea7a7ddeea2643c7f8d23a3f3a4ffc6a6fcb6aee5a12b81c30c7b9833ffd54396e73539a441eb75c59931e61565cc653cbd1bf5abff409a81d613e6502ab4c13c6995322108f79a725a92d63a13bcbf2be47cf692bb0a4bfc4701f59e415a16446b5490ee4e038efa706bd44752673f5daf3aad02a27f0680acfd330b3fc1af6a00442515271b252cfda8ca96908675c65c946e87b8da63c090b1ee72b6decd1d9e0c3fe2df0aadfa4d15ae4eb541ac21d4f688b15faf260d72fda4fb401605a88b66fe97a5d41749bbef3a
def zi0:=uBSE 28 0xa372f68bf0c833c93d2d0c86d3f6d2ed51cba3b29a94d2099b65154def63973ce42e04c7abd1f60359ec2aec065f9852726a357e18777ae8ae3766bd6a3f00279fd8bb8a3a3df82395fdf7832cb0e53fc41d0e9ed9709f4455a556fda32d6cca3bd8cff4bbf7cbc55b7aa4893d92366c48e4cc9f05307e808b12489a5c01b0a946829d6bf026b80f6b2c55e2d13f33de997f617cb182f7fcb8f74f985a18be03a348ffc961c513ded5137ece9a617249135eb47cf8599222246002879323cae3e31574fa297ddc4d8ab52405297ab8f6ad30469d4b45b01178de2416e671f3fb1c0fb9
def zi1:=uBSE 28 0x2028e41092a1324e99a91f6729b2525cec29411a0a01f65e1482a122fb69c6367f04ee6fd9a04e5afd9c2318e43da24f2823d0540201481e8b0579c4dd43b8c466e8df13da0c7fc63542254863f28d0a74c7c345b3b6ee1809dbfa812be400b65c33555e291eadc3f2b19521c4c58b0b7fa5e15ddd3f861bf49bd841f25ee0a43f4fb25a4a22288d0d8b8fbf8d44cc1eaabf14674e7a7eb28388cdf7244eb6cf79c1080cedbf27e3f6af0caff3f1719e5c331f286d345a273dbd5c5c0efef0a38e32f6be195f0192d3d5d6cb3a992d581715c519ba7dcc112595046756b6005a762277
def zoP:=ziZ++zi0++zi1
def Qn:=bsH0++zoB++zoP
def zbv:=uBSP 29 0x3402b25587bde2cf9c6ae27b1b65e5240c01b3bfe6bbcb013e901e55890873f7a9aa37301a962055b830aae3c3e83f2e52c327a9ed0c4206ef06d20777a4b0e3af3333ca1a9b416a04fc24153cc856d4270d22ee8fe28569b22f63d89372ed331a3c38528d9f08837d981e5218c61a5f8e9e4532220a0a3fc0f99f96a86e7cc86f28173d5405fd302789687cb0d70d811f326873f3b72718976afedc50f42feb788df8795066492784a9e75c9cd3c6b7cc2eeb69296bc4d0ea944
def zbw:=uBSP 29 0x46b2a8b6f4dac012ba0409fd1677ad5abed23934fbc00d0bd119a36ae8384abec00d5370e8533e6b84d63e0e3052e33db0e3795068b52d0cbdd29242743dfaaa014cfa165e8ab9004eb4eef1d73b05475f808866cdd6acebfe388c89714c183cd8b762e4c26b6aebe5f2cfa8dcacc4436b1dd5b93849d45f2bdb5813ff354afddc97664c5843994dd5e33002e089047b1c2dfeffefe787bac0df14b0ab0fd19d6962c9c189be8c41e5b06b0065977b6509702c5c82472c38b99bf
def zbx:=uBSP 28 0x809d36335184d7f967702ca0865b10e8df8c063f334694a93390c704e75de5c237ff927f4466d7d85832a69e60edae18c80c408589005c2d12bf857cb26734244f71ba1bbb758fe383f9994cdbf0aedbd45451c25856a41e8d09cee0463554e1e983520c663e8f8bf3bc8a7832f4d804821d024c36e31bda929cfa7746f9059024dac3f91292e680878fdf0b0b7ab655a3859ff3e4b92e789cf1360830905f6f106d92cd29d7ef971b84fd71b7be21d09318a073
def zm8:=zbv++zbw++zbx
def zby:=uBSE 19 0x9eff8e2676fb38778e088e6d283233802ff0a7a3295cd51bd2f247a02314b5e3e013783ef33e21c5c6e9daf4b7164ae46c954397236d2929ec552b0ebc10145cdb863c45998f94c6d3609eb488ebec7b3cf6a8f7666079b24cbfb8e0110f738c73574ccdba3d322a2cde47c5bd5988c6fd3a2f0b2159ad8a77d32a5de4b3da44b18e2cf207d2b5206b00d3cd730bf9a2888357196e305e7111bd
def zbz:=uBSE 19 0x26f9dfa78a95fe77b0f3d59b899fa2826ccae4ec83c1eaa9d246a8adfd6f984385d062872cd690689a3ffff0fa518ffde93b9c21895664c611bc58293be19ddfacc7ce2a021c795a5fb9285439903d6ada4e22776b4dc37cd72f03224a751adad1bb45b18b62a2a22d495d0332e49e33fd7c79e86810336c6a99b0716804336d0d338af5e8998acf6f9396d2bff535f49320bdb61b464db6f3f2
def zos:=zby++zbz
def kK:=bsH0++zm8++zos
def zU:=BTree.ofList (zox++zoy++zoz++zoA++zoB++zm8)
def r24At (s : ℕ) : ℕ:=([0,12,2,14,5,17,7,19,9,21,11,23]).getD s 0
def ZD:BTree (List InfLink):=
  BTree.ofList ((Zf 600 144 0xe93fecc6ae6b508156af70ffdf76efd56565fb079ae7a132f86a8ce6ba10230e67959155f1bf280cc1240883719ffa8329a78f145927c4e0d96be5b647ec09692e023e5472a44819429c127fe9e817fb38801a55cde41e21f344473feb37f569ada654b1524f3300e4b4fb6c01797af608be11e5ee51af3ed0560ab3f3fed472eaf1f303ad5ba821127d79e990a3675eb1df239efb7ece04f4d7ea4adeae2a6978ba008f5f7e58535d9a40b5cf100cf0448fef05fd64388e56afe553feba299c75cddc8aea44a61c2dc514d4c7bc5a6e43afaa5c152b0aa91cdd8f69b013343e903fa7d48daf5a0966c7e2f981b5c81fe602e66620bf9e4ebc4c13751436f8b9056858b8934ee006299044cd71c9a21a4f5d5194cc89383be942254aad30aa4966155083a0a4d7910f88bf2b3b4dd777b80bd1e6dacd208dccf330dfc871532204362809c760c760cc7165b8257af0a810663cbbfd25dff13bf03499e8689ece5a88fada4b0e3b8349ba897cb4aa62a667abdf7f206c5a4d46e78b92af5f4b65f977b48471e225f125dd086821de68a4a39cbbc3be673c7f5d5cac50dc793a755fe845ae67c50e92db02b57a3a7b04f150e2d494aca196950d083a326034fd90eec8ca20e8380945ebff21361409ba46fbcf97f363fe6b2b346ce5c59f96a782369c300501e8f5af3ea08c14972d3d8021fa34d3ae38becbb158bc2c2d2ee860aa2db2c43f848370d6b86d396afc2f028dd114fa0319d222e02daa5439fb6e06e90b027a2a841f188d49aa86fbd18c728f10e01d3ec7194fa4cef5016dfd91d38f6ea4834bd7c2accbc6a935d7a874c4192dfbafb0dafad2abc018594320d160d4c0bf4dbfea170f6881b2c3c3d4d1789c4025e92cce3b5c16c11b80c3507541130345f20cdf7742b16e0b9292ece1ad0e8ccdb8d04ebf90a9088b03d331955d7e99ee688315f746f756669239697400d6a0d24f0a7a844ff357cde2d16a0bac5c7237af30f61109b01373).zipIdx.map fun (idxs,k)=>
    idxs.map (kN zU (k / 72+1) (r24At ((k % 72) / 6)) 6 (k % 6)))
def ZO:BTree (List InfLink):=
  BTree.ofList (
    List.replicate 288 []++
    ((Zf 600 288 0x470f31f67a13e03ecc7f7980b9ea81b5eed466f51f21d5e44bbf1866cba5165d4ab36265abf00e762be92344db639551e896fb3d75606a1dbb8fc8e6ebdb4b02b6447e37068e057c9a5b2172f3a628a8b7f008b9482bb0582de59a3b5224b22dd6a0617f1a9e3c0890cfa2dd7681250939339335b80f6375b59f9e2be0e4ebf1abea6d2bb4d80ce6fe46fed1b5d3457e90b09ba660c6d5d8c43d243c35fb503ea01e270976996974f43fb273b54f1d706407b987f69396e46f9b8841eb9d43196e3797a493dba3c744219ab5418becde70d29c4ec7e1e356dc11c49340f19755ba4b517a6791ce05ea56120ffbbdb21a2bc050246ff4a084dd147c86b06a5e933f2f26a1a1d40295f60df0db4dcbbe697d9ee815ab7f773fe8c430ddf488dd5dc9f1df2f55cc2d65e7e125dbf7f0a69735e09b7f3001591148f0c68f604663eb28daafe1ae506798e987a9a9fb995cf0ba00c3bf42e622e05ab1b26bab023622a7172395ffca6ce89bb72d6961b012a6a8fc1cd799bd0cb8b3014701640cde29377f9acccf4086835ad08c4d5dd170c4824c8dcae9d14c64027368de7bdbdb989b6b9c8c6c9fc66361dc17703d20fce44ddb17a40d13936460bf3c8ad4f74952734e711a95f100a26ecd4f8d52b6da34f64d7470347c7f7d71f74242185caca2169ddd174a1f8821d033c0f524604f5a760bead80fa30c205437820ff1d1e782fa15c881fe399f9dd49fb8232cf9dae02ec4d0a70368230a2aafde988458dc7b3f3a013bedec8db075cf14bb61536cd9de25d07055cdd1efc9d280f05661cfd83a3d5b3b704ef82229f052fccb825a1f6b00a8de8fa8adbefb8d99eb203edaaa3fdf7f6d3b5071f31a1d86f5bbb5f32cb9948ebb6d54c3212bdf9f14fb0bd207609cf39b4037b258716bd0c293c794829cce493001c8209b34a3f771579d9690db5956748e5cb4cc741bbb765942f3285c7a5242ae7df2f8bd4ff952c72015e64cdb2c7292ff53aa3cc685e9469d1c592db471317f00db7be50b7d2f0a4070dfb8a155012e0b1fc8f3cfda2c8244f7ed6d3ee7ed8dc5a210f736725e3812e3c40992ed4e262da8a4a3ef38919b5e3e0e409cd9b1c321289c8683179085c46d6a0003bdd5ecdcbd6ea7fe74c5aa7725d417f3a914cd43163b3fb1eb8ba6dc74204a525304ab53235165cbc5b22aed35146996e360e9811cecaf7cb2f8a2ca1196d8fb906c63b5a06cf01cab5a6).zipIdx.map fun (idxs,k)=>idxs.map (kN zU 2 (r24At (k / 24)) 24 (k % 24))))
abbrev Z0:Bool:=(List.range 12).all fun s=>(List.range 6).all fun t3m6=>
  match ZD.get? (72+s * 6+t3m6) with | none=>false | some lks=>Zm zU 2 (r24At s) t3m6 lks
abbrev ZP:Bool:=(List.range 12).all fun s=>(List.range 24).all fun um24=>
  match ZO.get? (288+s * 24+um24) with | none=>false | some lks=>ZB zU 2 (r24At s) um24 lks
def Qo:=[ze 2 23 12 0x81d5eedd9f783b69e0de16c691c52ee6eade98d02735b2de4ab5180a7c486725dacf122792f81f30efb5866347d78d98615d2a4cecdc114bcead429ee4aec111cab38afea18c828de0722573cab16c6a56b06b0]
def Qp:=[ze 2 2 12 0x1260dc55da13fb3de3a2a14b8462f738607945bbd7a9236ef5347352a684640fc8]
def Qq:=[ze 2 30 12 0x7399326363e77d46074b2a2f071e1a9ddf925ebc70de547c30502f55235a73acc2eef0207037b7ff43980258202cc63715071fa9591ed749941bd4c5d25ba280690c3e9a476e7610e5401f089433c4dd2a9cefb6c6a2c1ae0981ccda31c4f3b0fcb5f88290e9]
def zbA:=Qo++Qp++Qq
def Qr:=zb 12 1 0x5325d6814831037107729db9154e32f3a6d7c1f7ecb28939020cafef9aa32c753384cd566aa31e66c42c13fcb6870f5d64e6c980575ff2620d9159b0eaf90d16ba11da3e7c26539d2ea0b7868c1a9b16c7fc811ca5cb2914551b299
def Qs:=zb 24 1 0x4e767452fb8e0c585704d4c0b7f151ff321a85ecb44d052cfa2f5e4bb3f9bb37b14a6b0b98a0ea92fc0ed645c8d9148c5bea6fff5a631f96a88ce23a6db7a2df67c01a99b5beb75df750aad652961c38c005c90cb
def Qt:=zb 36 1 0x40de95319f82a0c2fd1b1f6463bd4ee4680807cbb1d1367639e037f3cc5f66a5400daa3f2cccabd97cc505239a1ef210e3b6665fe7637b095c476af942f9
def Qu:=zb 48 4 0x7be29264990eda42a06a6c69ecaded1bc5d38c163c06be9114f8ddcbae04bf9c87aea07763484d7ceba78dc1cd822cbc79d87640fd138acc8880640283855c2937aebcc989852a6667784ec7dd587
def Qv:=zb 96 8 0x3f7f689ccbadfb4482609402eabe031d862b36f569389045ae28e58165e84f736abd2d70d8d94e025dda74c955468c2763a64ffe1dfbe2fd61ddf1d2639f53fa401187452ad
def zbB:=Qr++Qs++Qt++Qu++Qv
def kU:=[ze 2 10 2 0x251a8925d5632aba2a946f9a99287496ba344466f7d,ze 2 11 2 0xe62f027753298a53752179fd06ac6121df56842a2c19e1,ze 2 12 2 0x4a0a1f32a45cdec2bc9845e0149a752e96db40b45744e2575a2,ze 2 13 2 0xd10b59319455e72689e659d2557dea61d51e78dcbf583802e0c6bdf]
def kV:=[ze 2 14 2 0x1dcfbd862b00898791c717ec438ebb70e9b2cbc2e488c448db0869f53085,ze 2 15 2 0x46137f8e5730d9b725c55dd668c6ccd11f2eb7f060e269fa22badb347138583c,ze 2 16 2 0xb2bb9ee917fac40f59cd47937ec1b6eb8102112bc32f264ad83c15919196c47b103a,ze 2 17 2 0x121ae632b8d01398ee5ee7c231500a6f6b3ef1e359d18439d8f51b6744e8297f7a5f0f9a3]
def kW:=[ze 2 18 2 0x4afa17bb39f2b561daee5879167cec08b37b4024869710e1e4686bc363945276b8a5e4710a66b,ze 2 19 2 0x32a3289a210cb892339d80d62eff474d411a79e61017f503b369d82e9d4cb78fa09a71c7883cdca60c,ze 2 20 2 0x1659b84f989aeb7259d506caf2d3c004aa1fd13e6d6707b164f5bb6a4213a15b1d7e3453a126b00238da672,ze 2 21 2 0x1342ca67c90f38a5464b9543d195633c58b638e0fe87170d7f45151167bd910eb50116fb1fa21c562f3cc4efe53]
def kX:=[ze 2 22 2 0x329ddad0cbfebe2a94e8649248fac59c8d8d008bbb49340a2513d046068dd4e8b1e3b53381b02a751eaae20276496709,ze 2 24 2 0x51c94302fa1fe1690d443bd2191f49f88b67bdad2d8acf83ef91660bd4dca63121c8240ef997b3e71253450dc56ab259367aab1ae]
def kY:=[ze 2 27 2 0x5d9d68b260581b25742c73b9b4dfe3f788954eb9e1ea5d10238ddb29e86ca9b87ba304095d3e357c63957804e5b9caf4bb075f5ca472d55373bf7427,ze 2 28 2 0x49d21925b2aea20d8d064d74532eea972efce580e2e99f5875f51f479e56b3a739ab16d4a8d91c13030222a9a041d041e93c979536790ce241bbc6f0f5570,ze 2 2 2 0x13514c161fbf2a]
def kZ:=[ze 2 33 2 0x13aea7ab6d0fba91787d1f4834b9a78e9c53c9a0267d2297f6b958f5a7bf32d00c1fc8dd9b4fa496184e0a120a0c424555bb2e350f7f1804657b8ca1302ba9b8610c32a34518b262bc1fac,ze 2 34 2 0x6e12cb71086aa3861759da004e85a02f60f6f52a782fb488d44c0ec8a79039970caf219bc07fd764c002d3c2ed927f21a5b2894c26a387488a34700c4f6da6d2542745f44484c7d0858933bad56,ze 2 3 2 0x27d5eb0a30afb5a12]
def Ka:=[ze 2 40 2 0x8e9bd977dbd540892cd168d6b52ef80a7c4c203916fa525cb2c2c216d31ad1c80f87f06e0b9f7e57c0b1795ef77ae9ae2a823dc8817f00cd0697537d9ee9e8b8500e915abee8decc2a69bc14eceb8266f165f6daeedeb549fea719f844]
def Kb:=[ze 2 4 2 0x198fcf9c9f1d1091d616,ze 2 5 2 0x1e7d82778319cd6c46d10532,ze 2 6 2 0x1ed53d4ae0d493793d9c359334f,ze 2 7 2 0x6cf1e4d6a2f4c1dc79cadc44b64ec4]
def Kc:=[ze 2 8 2 0x437e642a40bc6a4f91d17347f63ec01d0ce,ze 2 9 2 0x1f5413e3579df789735cf82cdd07aeff4e1b4ce]
def zbC:=kU++kV++kW++kX++kY++kZ++Ka++Kb++Kc
def Qw:=zb 14 1 0x18ed2f24d47977a16ea87f5b8f3022cd31541bde676bfb98f1b6bf1476ad79536b958838e096616faf569b1f70481aeeace0e4999105d3925ed712e32d80f9aab3d6df62174f8417e57152a70e9fc2e979ff97abed7708cbafaed28e7ab0c20f454a9a225f85a7fe2ee3f
def Qx:=zb 26 1 0xaf34d53beb5402ef8f4a6ce73e8ae75210225e37a8571c32fee611ad928150f21f955744627357e6d4ea6becc1a517d9c2f168ef1a323e1ef74c53b498808356e812449c741eb35a16678b2abb3a7b84c9b7c00dc3291abd74deb3455071d70e232cf826645161fb
def Qy:=zb 38 1 0x566ac27b9d6c21fe437c638b75d3996c39f2c2e3caa7743d1f3eb00fc4519ee56195f9b07071b9ea5d9036591684653feb6ab32843a0c171caa52d77e5f1bba4fe01e9c93e85a0ff90bcc6f6df83221b4d55aa6fc2baced356df50a0f
def Qz:=zb 50 1 0x11f55ab06723525d5c7ca6519978ea50e06941cb2e6561213ec0d959b1e2f25497923a92248593b8b4f03874203efdb471774305ad665a2ea0f6d5bf7beb1132175560698e939d3a7b6c1a5cff4e925bb74610a98ef99376666a6a29e683d
def QA:=zb 62 1 0x3bd7b78b7f0f904453638663e61b5a7a18b00168ee8c84b75f94987553df391963af29d83c584811af5f3866c5a5a47f5b5cabffd8ee4bd2affe9605e6b07ddff669a54f2aaa3178824836beb44cb008006ef
def QB:=zb 74 1 0x4976edc619e08d2ec85d04447ecddcc528d67d4e45352072d3f1e0cbe593422b6da6395a141820c84d996d481732af01a5561785261ec86db41f12014402f2ac268e0fb2ae03cd
def QC:=zb 86 1 0x1ab8bac72dfccd0a437cf627736402a943a07be89f5ff8da1460c0318e4a611542be70a2848ab508a65d2ab286ad3a19677f4b792fac892728b6c5ee6cf8ab59372d69823ea862f250f262b1bd86466536643307f1
def QD:=zb 98 1 0x3fa86389b541016bcc433eed3153b4b7c88eebf086058f411c6bbbfd2c03cc0db956cf013d8c871ec838cca3d7394e08a4bf5
def QE:=zb 110 2 0xbbd40d4cfa60a436cc370f5b5046ea2389c21a032df2d3eaa6b184c727f7b176685af91c123598999a2b202612824350b37bc05a4cdade98766bccce8a76c5528ff4e3eda767f4fd1f381d44a37a495
def QF:=zb 134 2 0x61daf293260ef636802243a90f5d5712f6e9f4130b9c61a7acf7e1a9dbb4944977181a8f42f2a96fabbfc34eb01a8d4e947eee7cb102a9422c2e8e5809282eaf
def Kd:=zb 158 3 0x847f1216d60398f3e37e9bc32eaf24be3cd7c3fe66a59af1c9a15379d8c20a9a56aa37cd5f1294b42578252b6bd64a94e9e10a61343a0dd2d433e22b22d35b8bc64ad1a0fb7ea7efff44f
def Ke:=zb 194 6 0x747ad907124d5f8c2e4a092be2cfda774151c3194a2a3587f13d50f812b1104134594ca1b071aabe2312de2160068f8958b78657d0e088e806b62b873f3e8f8932f141b252486978ee82fbf48fdd8e796fbc47f
def Kf:=zb 266 11 0x5853a9902a870b59b835f182fd631497d9d35be47121f9bc30d15e83c6f135cf7d1459d6181757f0248c541fdb9c94c7cb75d5f18decc7a17
def zbD:=Qw++Qx++Qy++Qz++QA++QB++QC++QD++QE++QF++Kd++Ke++Kf
def Kg:=[ze 2 10 5 0x4df667f09c448a569e8ad82bacd56ec5213824e4c439f77ee14cf79474c,ze 2 11 5 0x48d87aa2f63f0ad834e68cfc6270cbf926409543003f7682b90f3c7959fa8e99]
def Kh:=[ze 2 12 5 0xd369772b72daaccfaf81010168d0f9b87391d9316b0729f4d0cb7b26ce02c0acba95,ze 2 13 5 0x3113e4bf9552a5993b3bb12084008bfe67951da8218c36a2624981c836b5c8454132a0d09,ze 2 14 5 0xdef004f9384790c15a40b5cf93b5915796475e284d814c02895e4c87a4a3e9cc4b1a4cc9e4936,ze 2 15 5 0x1e2dcc4cb960f1fdd7a1df22571edf6c4a0e98eb66b21546f30fc33cc4183632d0892d4be7bda0c340]
def Ki:=[ze 2 16 5 0x199ea844a1b93683b224934033506323197685e27f622ea258279b1cafea33c1509bcf27b6a7e9d934961c0,ze 2 17 5 0x9c7ed4aa5efb558345dd277411eed98a1760b7ce22ac10bf56678f3f00fb02ec2713ec8f2cf18758115ff70d343,ze 2 18 5 0x5b1b025301d3f0c6a88083a842cdee8a7f0b8be608d03be4fdf1e75ebcc26eb86d2e2b603690d1a566db64f4421b197,ze 2 19 5 0x2f276daab0452523229b6c14fc4606c88476b706a1db9152870c929f1a65f344b4721443a75c73b60ef8807efa55f6dd1830]
def Kj:=[ze 2 1 5 0x221bf109c48ec5545fcf79c9,ze 2 21 5 0x9dc6a4403c64aecfdb5d66e1e53df85eaf56bb944fd6017c2f1493d5fd72ff05acbc0e81c1725ebaadb37b4017818464145c4f1420809c]
def Kk:=[ze 2 24 5 0x1a2cb1a73e56532381f807de73ad2a900d3441f9148d9966fffdeaa88579cbed2c93513d249cef60945f6d59662286e354aefb0a944e904b971570ba0207d,ze 2 25 5 0xa3a6f4a3f4e345e0cd9e69b0710c952a0a5f57e3fd4e71776c3c259b569abfc42808f63ca6f4669db548a3370873b35ecb75da1fe80ccdd19f34672f5f33664b7,ze 2 2 5 0xbebcc2fc490f5b0d26640546ac5]
def Kl:=[ze 2 30 5 0x41ccd2e25bd7e4c7b30c3ee8881d865a9e54cf6c87808287b0495f07e681e27c20c14fec0d412647620d7e62204c8f06d087d97a91ca0656903074b99febb80c7247496f193d9ff98ef4f4ebf63,ze 2 31 5 0x8a8381a8dc10a8231410e5d59d77446640350e821531e72cd522e00c9014604ad88111b8896de99df87232ec9517a0ba3982cab5be3455a0ea8a4f6cb593e69d8f2f7f1fe2a8c5b99a2909d81d8bb542]
def Km:=[ze 2 37 5 0x12e157990e60a074d83ad8a2931e9eb64fafcd7138fc6c175ee77a36906ddb87cbf38d0c55e25100cf8ea41fb6baef7b02760c8c9485bfaa09d0358e8eb223fa1d55152fb9ff7e088b204ce6045c34a0ee8c0f6a0a78cd9733678ecdcf3f6e05]
def Kn:=[ze 2 3 5 0x63ab97d334986bf08957d01384d2f2b,ze 2 4 5 0x36e2de594c41a6dec9b9a4f7f4543d45c4b,ze 2 5 5 0x327c5dc139d0c4e992486fe399e49977ac2bfc7,ze 2 6 5 0x14a3fe9463510347ab632b5bc11acf732365b4303eb]
def Ko:=[ze 2 3 17 0x2171548fbd3c14fec3aabc73fc1a117581a8995c1c96891580d7e9a9901dc203a2287b9de2d46441812ca2f986d1ab19494d]
def zbE:=Kg++Kh++Ki++Kj++Kk++Kl++Km++Kn++Ko
def QG:=zb 5 1 0x12e53c5a7b5e2c249a31085214aa9337143e6ed964efd69cfdad41
def QH:=zb 17 1 0xe0645bdc79c8addcf29a3f2eebef28cff0f66bda06fe4861fa2e39e042bd8641e2050504cee74433635d312e6a8d2eddc5f3379ea81eb8f5283a173d22d4f3c195767b47ee92ee530bf1b19512f859cd25d8d210d93a23b303ab717774f7022692040f3d5b63b3
def QI:=zb 29 1 0x3ec06d391501bde9078658570caf89f879de2dc37bc43a32a558220564607f3073048d2ceb91cef6ffeab235bffd62f996c5ca808241015d0797e6fc916cb6d7d82e2a8c015250e9f8819dcb459859a438f2c9170687ff2895a40fd
def QJ:=zb 41 1 0x38ccd656617eb7953d09fb1c22e35993ba7637713b1ec790f4a066db38650f1b3090067b3b295a6b157566a0a570b9a7c8a6034d51173f764fb14b457ca0a39752781c4ba2faeae90e9dec5b51269c857313a252ec64dd61989d07508e40dee987
def QK:=zb 53 1 0x128d6c446b85cfb2c7d10dbd08f9fc8c4eab1325cc7f474c685ffa46ecd7b286ad801172a2725af896ee3d15c663958d99631014c18f343ad4affa7
def QL:=zb 65 1 0x15865d7241520453cdca09b1b652900a27245418caee5a052b3974dab7df5723634c1c8a04607
def QM:=zb 77 2 0x86be382020c67274c1848126319e42c9fee012eae123c623a1544ce33a68f7f28877b83cd6a6a0408b4bea4ca5aece33622a51552b087ff31fd61e26439
def QN:=zb 101 2 0x422cafc49410c33a748fc3dcc7768a020764314b7785f7e03680fbd6178834e5ead074ef1cb5d20a3d7789f90876513a73a7525903c88a956277
def QO:=zb 125 4 0xc86299424ed6bee033b95986049a437b68189d36fa470f053376b3e1f0aa28e1dfe895cfc88a5c084cd487b762ed6bc0e59f20fadfb46b55cc5875888a8e09fd8bb8e20c11c6308c9d
def QP:=zb 173 8 0x265e884098a57d1912539d96ab3de96a8164ff42f46c950772d71261a74f962b9cf5d910b7dfcafd65bd1549b26e0dd554ef997f2a0cc40629b3b8a025039cb09aa67ce88b80d05683bf3f98755bfab2a080b7fb3b
def Kp:=zb 269 6 0x9283af36421686ea7a7a9d0c4732aacb18785f3655777fd
def zbF:=QG++QH++QI++QJ++QK++QL++QM++QN++QO++QP++Kp
def Kq:=[ze 2 12 7 0x986d13914284e4930c9b98d17a09b48ba1b46f9b5919759257b511a8cceb8559d5e125232a73ba86,ze 2 14 7 0x1a5cb7127618e26f786c40090e51204db09616aeffa80842e18b415ad61755a35e5c2199f6452e96520f6b0707,ze 2 15 7 0xd1f8b444109ad5aee82858a48374cc8e64a898c7354e5bc76d05176f3680ce1457a28815008df033e55d8d537f7f48,ze 2 16 7 0x7002a2926c57d1502d6e826c0ba9d5f6b854d7977b08cd29c7019a0a8385ed9aa4d1ffc3812fa759796abac5c4328762611]
def Kr:=[ze 2 17 7 0x1b233e3cc05d2de8cb7f42eeabab8da58700e5840179aebee1c00dd9984fcb74ef0b49437a8bdfc6bbef10258dc5484cc156461f,ze 2 19 7 0x1067a2900aa6e7e3b7d3fba12765627a61d0517795e016404b5f9bd0f4a8bbb0441af78a7f0beefda6c23a5e2f37adf7e3f7a128a725c8d2be]
def Ks:=[ze 2 22 7 0x57c723a1d33897683a456ed59c8e1929a02d48666af101fb2a1394acda2aa0c4f9806f46e7dc483d83ee5b8eb30e0ffe67a1504bdda750b51a59d94bd4d715d8,ze 2 23 7 0x6e0900976936435aaaa1f23a71a3b52bc2cff6b0dd7e01fed8eeb10d9e6bb6c0b825170ef1ec89430d9c166e8ab28efea6c5211e1866b41c9b7601ddd0dc8af9fc320]
def Kt:=[ze 2 28 7 0xa921771529e99ba00f7cc16415691e1f0b00ad9847370dfacda482badd5d233cedcf05f1fa291f3a0a8f94bf9c233e5ca52deb1397ccd7e5f162143d8d1d4ee45a12a8274bb2796cd808d21b45ea7e,ze 2 29 7 0x17b088d824188e96147d73ff57c084ddf413d2f91dab3f7a077244627d52834c24a6cd502462f8aec971d63c0f87ca29a46a3b5b2d803e1f219282bead6577990f1fbe9f2c78a2b9ae7b110f6a7b622b4348,ze 2 2 7 0x1c6c5a9030fd691831e56336f85c8956fe7e2]
def Ku:=[ze 2 35 7 0x3f7b4a9e5d2cf5b8d5718e58ecc9ea8aa7de4e865345d0664a3ce6a04f5397e4dddbc28147635e0daec3c9b1560e2bf256ce3e1b095ca9db379ac3b69656574734f6ed91be9abe49e8a3d28b42863fe44765ffa879f7cd390abf1188c35b0be3377]
def Kv:=[ze 2 3 7 0x4e0729d2f27cc2e9cf001022da74ec3c1dcd36ca9]
def zbG:=Kq++Kr++Ks++Kt++Ku++Kv
def QQ:=zb 7 1 0x3c61a044ffab8d5f8731cf95bc34692b399c2cc4559c61a1766144db8537a5ffb4ef5e101db7ec058dd9ead352c22f3227baa35d3660347a57b
def QR:=zb 19 1 0x13c7919b13d0c9b8574b0c110ae7d0590ea2e97c1eabe7114df03fb9ecf3994952e6020f52a980df28abd13e5ce5180e87e29d35f1cd4921fa8f77cd8f39d3f7608ec9ff17b65a8dee1d8737c11bbd800b669644d194ede0b8e2cf0deb2bbb823ff91c4cbfcc19ed65606acca61c44eb8f08939a7
def QS:=zb 31 1 0x53902d2331c659b7b4e1f5dcd529ddb4a1b2cea17c4daaf0a7bbe76ad600c5a2e45789517b4175a5fb2caa4e1fbc5e6210e50f93569cb57281f853b84e1860ebede25168abf90bf437eac76b8f3183d45bef8ed0b143
def QT:=zb 43 1 0x1965832c24f19b123e6ea9652227ff20eef2dae84f1bb22ade6eb97ee23d8c0d05720bc516bd9cc3e9a04b827819910ef93755ed6a662f2d7dcef1376f3d3d
def QU:=zb 55 2 0x2fad91fcb5c5287a78ca8e54125c66f330d6141575f4cdf11a9d44d9f1da3a84e747fd7a728c668790583db709cb3bfec3e305d8f0fde2e08d8287a8dd6156855093b0db9384da6d3116106dc4fce08c35
def QV:=zb 79 5 0x59adf26491473289c68b45be3ae1e675a498b5baca8ca12e2647dc4bf24b7d3b5b579c8745ec58f27df1b44ddff02f10e73d7ac680a62177bb7e6dc4d785c28e22b00746925dabb6e5d81d69a299bda4b68ecc9f8c91e384497931982c134c048e58d0cb
def QW:=zb 139 7 0xaabe2978150d0d595b35354f7c8e5e22126d24d6b4b1915d468d0bbe101799db0f15677660bf7a98229710d41289d3d3f27fb691cfd1d81a567f727a1d633317e2e3ec6f1a4f4ab3981f211ae8b3826e4839b690833a160949ae40e757
def QX:=zb 223 9 0x40be37a90e6476611a4695e13d2bf2a26f619a31f83fb78e16c40be181a158ca0e44a851ff56dccdcd147bd861c431b5d3befe744d29edbf95165da476fb4b81b76d19197bb82f9460ca1d5c2744d6968dbf405804633165571613a877e1b15cc56ebfacc2720eee52b
def QY:=zb 331 13 0x32201771113ec885e69692573bd00b1244e0bfd3537fe3b416440a1008fd8773023d32a9e9c12c42c66a2083df39c6eb5272c0604aee5cd4bad6e58e2a4683a163eb6cdeaa9ea648f043974d593
def zbH:=QQ++QR++QS++QT++QU++QV++QW++QX++QY
def Kw:=[ze 2 20 9 0x963d9021a62c56f360cf76e61dfce6fdb32e85736369dfb30cc4bd408a4d27875db508dd8f673a60413b35b265685c9543253368b3b211646e472a164c4c2696547,ze 2 26 9 0x5c29a4e5b9e1ffd0f5e3ab194401008463db5b4d702eb90c180acb7baeb77d8a619a8d61361c5c387a8c983e749c950345a832f55ffbaa4c2c94e2ce16bd891b7425cdca8eca9c09e4293623b10bd99dbc]
def Kx:=[ze 2 27 9 0x51027648293cac428656f7832f74a9dd5abceb540ece83b3987562168c7d561348f237a2160ccd3f3bc491b946daf0d83de9b2e91f7c48526788694635a477a8ee52e4b3228e5569b480dcc2c607a2b13c91131]
def Ky:=[ze 2 33 9 0x3a6bb6afc20fe87d91e81c43b5c6fb0f32df2e4a9edf2ffcca217cb438efc3a7d90d333c9eac0134a2f9bca4b3b5b970a4eb6c2cf9a058f7e6c94cb33e2b5e66d8a736bb204a77403a0db1a49a8d1654c75a109031bd67d5f5bf613ade591b215514c29]
def Kz:=[ze 2 3 9 0x86d91cfa178f24cf1b1dbc800da65672ab1e88812f2fb53a97ff]
def zbI:=Kw++Kx++Ky++Kz
def QZ:=zb 9 1 0xbab5233533ba388c261b1cb5bba461837ee237b6811bb2db6758f90118b050eab1442dabb179d5e216151671a54f10e4ace3266af66569c7de4ba316a971ccbbfb9e0f068c7bbe708d11c6a44926ad0aa40fcd5fbc4df3d2f14bb
def Q0:=zb 21 1 0x112fccc2b2c7e5b88a6621c248b2f175eba0404652f136c8cadc5c07a38cd2da5729a254d2f8e97088c6e9ed24029b372ee6db71931034b8dc565f21b78fd351d9bee7cd262f12d4ae3cdb247f311c0f657ddc4574193d0f2eb942ffb8565c19b7f12aa258128dafb249592bece3f75c7b0a8b642e4d3c57392359f5482707337e1ffbdf9e627
def Q1:=zb 33 1 0x1d57bf2c1389dbc26d101ede688a8c0bf1d50ec4d0ed5008ccabe7363dfd8972355f8e912c030b98749b5da2456b0963c96043c7ba8631417cfff32a2d7537d8f2b23c0f49c2cdecde33199d1a36547324c8dec1e7ea3e3262702c808f9bd10b4f0d60c32375ff515114ff0510b32e87b39723d2570beb39c5b34a719e1415bfd
def Q2:=zb 45 1 0x3073855b26b042980481802020cae86b7d615291af5795290fe3fe69c750ca4ad04fec9ebbd707c07ad42fe19ca98696cf4dcdbf37dae4006f09289b1b74e4e958da51cdd83e541e304d13c2445f8c112bb5a5bcd4d7759336da0e38062f791a9011f9ef729b67768bb4b1a8ebd0f1d72c2021d280b4c20c10799abd3677c7db236f9930219
def Q3:=zb 57 1 0xd9cddc56f579e31a2c0e087c785e9c9c9c0de8c8c53e1d6b187989bac47b2b243b626507170a39d32fcf335becefdc3784cde16b18fc96850e9606fd7b6e4abd9e4f8c12799bd323962a94e1b0a139b8a077d7f22272fb02031eaad60b1627ee3d4bb8d983c7544c9edd
def Q4:=zb 69 1 0xdff3c74c0baa4c5c0e341fe536e382659f34c83f7ed87e4c64218cedd6e39abd0493777d49fcb416d06046c6065cbd533de4df3b9d7778dd604e983c57a2a4f4a277bb28a25d379782b2bfe14d66b0f481a6d74a9f6e03010e7041105c51b637bac6589ce310b7b7c4792b7c9e7ffdc75c87abc1faf3ee0af03e53
def Q5:=zb 81 1 0x13b2ad9d9246566f91d49bce087412869109e25c99f85ccdd3f961c068dbc16f02cf369e8b0d79a3f87405982f5a4752067df6f16a569556c98b496a5fb86806b9b50f421cac08335dbc1abdf38ee8b51b51ea753eea889751a59
def Q6:=zb 93 1 0xe79d5a885996f71e592d394acd2718bd942a1a729f2fc7ebfbb3e9826bff6b42a2da8212a6208fbf08f208a2dfcfe04e125f4525f194bc0172656f282c2dda1c5a5420faadbc24ec71da34d44669
def Q7:=zb 105 1 0x51abc06ffb65e90592bc45a9203409decbf2fa0715049b97c24e1851f6b92ec22633dd4a55d85f950c05ef7fb1a4eac59892b2049e24d0c46fc12e0494ca9fb832982d699e5776bb3d27211ac0da146b0f3a813c1f6e8164d9c5d24766015
def Q8:=zb 117 1 0xb258f162cc89ccbc9d943a9b9506e7960919e1797d6009c7ee34f3e7c5eb59d8754eb2560de239e0b690b516b73e0c5cac4bde3ed1b375285990dc8f9af9ef2ab1453f2804f93f4b7c08123a85e0d79
def KA:=zb 129 1 0x4028e4e88f10c7ddb7714ce66ce5cfe0a648b47be4917548bd45a52beb28cc67c798d94c9293c611bd7380be8eda5369fce91beefe3f2d
def KB:=zb 141 1 0x94013b5605380ceb15a36f33991b048d90d9e9b0f85b943648d03e2a69098cfb444631789f86860c784fd70e39bb2993dfc6b209ebbaad5758e5cdc49
def KC:=zb 153 1 0x968c17b490db0e34790477f701c7a2f79c0b697a92d7356cc4e9cda8fb7ec59a7b50a4cffc7803e697700268f604defe5ad5
def KD:=zb 165 1 0xc2659c27d0c22c2e41d17641e035355f677548e656e60397033291dc0575db7be23480c6574ad4220eb8c4c0c7dd9949a86fa58384d932b1
def KE:=zb 177 1 0x5faf165e79f1720f413eae1f2e1c5c330be2d0ac9382cf1ed328334233103719e54cb90b1beca333de0483def17c07991
def KF:=zb 189 1 0x69c92cca735117a3d28de65662a5f939d7882d934d30cf5d37815fd31f9047334fd5d6309e717
def KG:=zb 201 2 0x2189612b2ffb30df2c3b216d09b5cfb3cd44f61b0f2630356697dd2b1578adb7667c46238ebd09e6ff24a614713bc4157cf7d59a244a13cc3ffa88fc127ff5822edeedd79465d
def KH:=zb 225 3 0x63afd9eb072a6419993e0ed9711c0252a7a03a7402359d5f7578c0606750b456642c13c531f503b91167bb3e841e9b3c76e3ea8788d5c4ae7246c915a766965175eef09a0f7ac9c1afa7
def KI:=zb 261 4 0x2ddeff2306beb92845762f58c4f872163fb0303cbcca789a1032b4b1d4934a3c1506507ef02380727c3469db3e033af916f7f2726f73077bcb7557f32a13e301ba4ab91c8e5d64539d6edd3f
def KJ:=zb 309 12 0x89b88409bff4e8eb79f97c6b9819f9459c0cb8624b6e3fd714727690f821b5ecf0584f86e7a7bd6ae74b8319b1130af5837e37a37c2f59516ae32a19ad3087ffcebe791a9d469966782c2235b45
def zbJ:=QZ++Q0++Q1++Q2++Q3++Q4++Q5++Q6++Q7++Q8++KA++KB++KC++KD++KE++KF++KG++KH++KI++KJ
def KK:=[ze 2 24 11 0x13d1c81b4595a4e9014dc6cebd0c795c5b05d49223c59142b638387d92c42dc19a01d3049b5df809f5fc2d51061d347569ec1e6f17d6f99410f68be14a65f6b277d537c530147aec51f2797c199670be9b342d]
def KL:=[ze 2 25 11 0x263457326e02824580ecb0a6b46f8b16a80ac5a3f688bee545ac68593da1e7ba973a657f5d434bb2d52a6c2d4c91d158128c4e28417ad7fc80f3ecb54477671c8990a6e53c6aca712953fecdb1e75d7cc9a9aadfdf9]
def ku:=[ze 2 31 11 0xe94401d015be9f7053ecf8d8ee4f751baf86ac2e4b6b7869a55a241f676990e3cc89b40c4e531d1b5101c58d8eec5553e96a7aeb1f0cc391dbd1614c2e607946f3fc17e63aa481fcc991daabcb19434107fdcf28e6c8f22f2829a16fff2b8c138adb1fe621]
def kw:=[ze 2 3 11 0x44e6d47589319b77772e8a9f4a5980670121708c0a040f7def39b954b45e094e]
def Q9:=KK++KL++ku++kw
def KM:=zb 11 1 0x1ad70f18175367003e955fcb9c43c9c6ee87d73a04ff80620cf6cff3a0b24e43c6b76e8f794474c28a8601fa4ca8886fe96c15485b70d568ae5fa26a430bc5d929bf4c123b83bb297ba2383ed3d2b4fe44bfa8cbbffca2562f9f8fd
def KN:=zb 23 1 0xdce8587d86e2cdefafe6fb6d4f43c8237aff824a3d6d40a13275a3f5d578a42f90b9294627593aa2f9ef51d5ac024f09477d8f4e117023d032fc7095fc51aa883d2be839fd95b37eab9e45ddec0c3a3f683a6c1dc35359bbec00dd091
def KO:=zb 35 1 0xcc02d06a881ac0335ec13e4ae8d653da8a7989b76fc9e21728597da1a0865529f6270bdcdc79d54a3891a734f6b93257ccb381b692c920907
def KP:=zb 47 2 0x189a541e911d67ea6a8657526a76aadf7e83a003259382cb87f594385a7453e3e17e1770ab306feeeb1244a71f0e5b2d2a775892cf3927c96b10acf766d24e6ae468f80450f3c4a2187306cb
def KQ:=zb 71 2 0xfa28adfcd1ba8bcbec1086e0fd75ebfd69eeabef8ae881d6bf0e7d0da9837d87f790595db5efad819f313203abb368e53fb8369076e444ecd618a1462a2115bf3302f
def KR:=zb 95 14 0x5e8a09cb851af3cd4d74f49c9399c7ae2fbc9174b1ce74908c35b07dd9353dd101f0fa5fb6acb58c7e35742e5a78284fdd638708072ac50eee9f47b554d9d35d3fbcdcfe08c5b740a880a2498e065f59f123ca7224a3ae50b3e1ab3c5f917f07271e1c5
def zaa:=KM++KN++KO++KP++KQ++KR
def zm9:PL (zr ziy):=⟨by decide +kernel⟩
def zna:PL (zr ziz):=⟨by decide +kernel⟩
def znb:PL (zr ziA):=⟨by decide +kernel⟩
def znc:PL (zr ziB):=⟨by decide +kernel⟩
def znd:PL (zr ziC):=⟨by decide +kernel⟩
def zne:PL (zr ziD):=⟨by decide +kernel⟩
def znf:PL (zr ziE):=⟨by decide +kernel⟩
def zng:PL (zr ziF):=⟨by decide +kernel⟩
def znh:PL (zr ziG):=⟨by decide +kernel⟩
def zni:PL (zr ziH):=⟨by decide +kernel⟩
def znj:PL (zr ziI):=⟨by decide +kernel⟩
def znk:PL (zr ziJ):=⟨by decide +kernel⟩
def znl:PL (zr ziK):=⟨by decide +kernel⟩
def znm:PL (zr ziL):=⟨by decide +kernel⟩
def znn:PL (zr ziM):=⟨by decide +kernel⟩
def zno:PL (zr ziN):=⟨by decide +kernel⟩
def znp:PL (zr ziO):=⟨by decide +kernel⟩
def znq:PL (zr ziP):=⟨by decide +kernel⟩
def znr:PL (zr ziQ):=⟨by decide +kernel⟩
def zns:PL (zr ziR):=⟨by decide +kernel⟩
def znt:PL (zr ziS):=⟨by decide +kernel⟩
def znu:PL (zr ziT):=⟨by decide +kernel⟩
def znv:PL (zr ziU):=⟨by decide +kernel⟩
def znw:PL (zr ziV):=⟨by decide +kernel⟩
def znx:PL (zr ziW):=⟨by decide +kernel⟩
def zny:PL (zr ziX):=⟨by decide +kernel⟩
def znz:PL (zr ziY):=⟨by decide +kernel⟩
def znA:PL (zr ziZ):=⟨by decide +kernel⟩
def znB:PL (zr zi0):=⟨by decide +kernel⟩
def znC:PL (zr zi1):=⟨by decide +kernel⟩
def zlM:PL (zr zbv):=⟨by decide +kernel⟩
def zlN:PL (zr zbw):=⟨by decide +kernel⟩
def zlO:PL (zr zbx):=⟨by decide +kernel⟩
def zlP:PL (zr zby):=⟨by decide +kernel⟩
def zlQ:PL (zr zbz):=⟨by decide +kernel⟩
def kC:PL (Z0=true):=⟨by decide +kernel⟩
def Z4:PL (ZP=true):=⟨by decide +kernel⟩
def zi2:PL (zq Qo):=⟨by decide +kernel⟩
def zi3:PL (zq Qp):=⟨by decide +kernel⟩
def zi4:PL (zq Qq):=⟨by decide +kernel⟩
def zi5:PL (zg Qr):=⟨by decide +kernel⟩
def zi6:PL (zg Qs):=⟨by decide +kernel⟩
def zi7:PL (zg Qt):=⟨by decide +kernel⟩
def zi8:PL (zg Qu):=⟨by decide +kernel⟩
def zi9:PL (zg Qv):=⟨by decide +kernel⟩
def zeD:PL (zc 0 0 40 Qj zbB zbA=true):=⟨by decide +kernel⟩
def zeE:PL (zc 0 40 38 Qj [] []=true):=⟨by decide +kernel⟩
def zeF:PL (zq kU):=⟨by decide +kernel⟩
def zeG:PL (zq kV):=⟨by decide +kernel⟩
def zeH:PL (zq kW):=⟨by decide +kernel⟩
def zeI:PL (zq kX):=⟨by decide +kernel⟩
def zeJ:PL (zq kY):=⟨by decide +kernel⟩
def zeK:PL (zq kZ):=⟨by decide +kernel⟩
def zeL:PL (zq Ka):=⟨by decide +kernel⟩
def zeM:PL (zq Kb):=⟨by decide +kernel⟩
def zeN:PL (zq Kc):=⟨by decide +kernel⟩
def zja:PL (zg Qw):=⟨by decide +kernel⟩
def zjb:PL (zg Qx):=⟨by decide +kernel⟩
def zjc:PL (zg Qy):=⟨by decide +kernel⟩
def zjd:PL (zg Qz):=⟨by decide +kernel⟩
def zje:PL (zg QA):=⟨by decide +kernel⟩
def zjf:PL (zg QB):=⟨by decide +kernel⟩
def zjg:PL (zg QC):=⟨by decide +kernel⟩
def zjh:PL (zg QD):=⟨by decide +kernel⟩
def zji:PL (zg QE):=⟨by decide +kernel⟩
def zjj:PL (zg QF):=⟨by decide +kernel⟩
def zeO:PL (zg Kd):=⟨by decide +kernel⟩
def zeP:PL (zg Ke):=⟨by decide +kernel⟩
def zeQ:PL (zg Kf):=⟨by decide +kernel⟩
def zeR:PL (zc 2 0 40 Qk zbD zbC=true):=⟨by decide +kernel⟩
def zeS:PL (zc 2 40 38 Qk [] []=true):=⟨by decide +kernel⟩
def zeT:PL (zq Kg):=⟨by decide +kernel⟩
def zeU:PL (zq Kh):=⟨by decide +kernel⟩
def zeV:PL (zq Ki):=⟨by decide +kernel⟩
def zeW:PL (zq Kj):=⟨by decide +kernel⟩
def zeX:PL (zq Kk):=⟨by decide +kernel⟩
def zeY:PL (zq Kl):=⟨by decide +kernel⟩
def zeZ:PL (zq Km):=⟨by decide +kernel⟩
def ze0:PL (zq Kn):=⟨by decide +kernel⟩
def ze1:PL (zq Ko):=⟨by decide +kernel⟩
def zjk:PL (zg QG):=⟨by decide +kernel⟩
def zjl:PL (zg QH):=⟨by decide +kernel⟩
def zjm:PL (zg QI):=⟨by decide +kernel⟩
def zjn:PL (zg QJ):=⟨by decide +kernel⟩
def zjo:PL (zg QK):=⟨by decide +kernel⟩
def zjp:PL (zg QL):=⟨by decide +kernel⟩
def zjq:PL (zg QM):=⟨by decide +kernel⟩
def zjr:PL (zg QN):=⟨by decide +kernel⟩
def zjs:PL (zg QO):=⟨by decide +kernel⟩
def zjt:PL (zg QP):=⟨by decide +kernel⟩
def ze2:PL (zg Kp):=⟨by decide +kernel⟩
def ze3:PL (zc 5 0 40 Ql zbF zbE=true):=⟨by decide +kernel⟩
def ze4:PL (zc 5 40 38 Ql [] []=true):=⟨by decide +kernel⟩
def ze5:PL (zq Kq):=⟨by decide +kernel⟩
def ze6:PL (zq Kr):=⟨by decide +kernel⟩
def ze7:PL (zq Ks):=⟨by decide +kernel⟩
def ze8:PL (zq Kt):=⟨by decide +kernel⟩
def ze9:PL (zq Ku):=⟨by decide +kernel⟩
def zfa:PL (zq Kv):=⟨by decide +kernel⟩
def zju:PL (zg QQ):=⟨by decide +kernel⟩
def zjv:PL (zg QR):=⟨by decide +kernel⟩
def zjw:PL (zg QS):=⟨by decide +kernel⟩
def zjx:PL (zg QT):=⟨by decide +kernel⟩
def zjy:PL (zg QU):=⟨by decide +kernel⟩
def zjz:PL (zg QV):=⟨by decide +kernel⟩
def zjA:PL (zg QW):=⟨by decide +kernel⟩
def zjB:PL (zg QX):=⟨by decide +kernel⟩
def zjC:PL (zg QY):=⟨by decide +kernel⟩
def zfb:PL (zc 7 0 40 Qm zbH zbG=true):=⟨by decide +kernel⟩
def zfc:PL (zc 7 40 38 Qm [] []=true):=⟨by decide +kernel⟩
def zfd:PL (zq Kw):=⟨by decide +kernel⟩
def zfe:PL (zq Kx):=⟨by decide +kernel⟩
def zff:PL (zq Ky):=⟨by decide +kernel⟩
def zfg:PL (zq Kz):=⟨by decide +kernel⟩
def zjD:PL (zg QZ):=⟨by decide +kernel⟩
def zjE:PL (zg Q0):=⟨by decide +kernel⟩
def zjF:PL (zg Q1):=⟨by decide +kernel⟩
def zjG:PL (zg Q2):=⟨by decide +kernel⟩
def zjH:PL (zg Q3):=⟨by decide +kernel⟩
def zjI:PL (zg Q4):=⟨by decide +kernel⟩
def zjJ:PL (zg Q5):=⟨by decide +kernel⟩
def zjK:PL (zg Q6):=⟨by decide +kernel⟩
def zjL:PL (zg Q7):=⟨by decide +kernel⟩
def zjM:PL (zg Q8):=⟨by decide +kernel⟩
def zfh:PL (zg KA):=⟨by decide +kernel⟩
def zfi:PL (zg KB):=⟨by decide +kernel⟩
def zfj:PL (zg KC):=⟨by decide +kernel⟩
def zfk:PL (zg KD):=⟨by decide +kernel⟩
def zfl:PL (zg KE):=⟨by decide +kernel⟩
def zfm:PL (zg KF):=⟨by decide +kernel⟩
def zfn:PL (zg KG):=⟨by decide +kernel⟩
def zfo:PL (zg KH):=⟨by decide +kernel⟩
def zfp:PL (zg KI):=⟨by decide +kernel⟩
def zfq:PL (zg KJ):=⟨by decide +kernel⟩
def zfr:PL (zc 9 0 40 Qn zbJ zbI=true):=⟨by decide +kernel⟩
def zfs:PL (zc 9 40 38 Qn [] []=true):=⟨by decide +kernel⟩
def zft:PL (zq KK):=⟨by decide +kernel⟩
def zfu:PL (zq KL):=⟨by decide +kernel⟩
def zbK:PL (zq ku):=⟨by decide +kernel⟩
def zbL:PL (zq kw):=⟨by decide +kernel⟩
def zfv:PL (zg KM):=⟨by decide +kernel⟩
def zfw:PL (zg KN):=⟨by decide +kernel⟩
def zfx:PL (zg KO):=⟨by decide +kernel⟩
def zfy:PL (zg KP):=⟨by decide +kernel⟩
def zfz:PL (zg KQ):=⟨by decide +kernel⟩
def zfA:PL (zg KR):=⟨by decide +kernel⟩
def zbM:PL (zc 11 0 40 kK zaa Q9=true):=⟨by decide +kernel⟩
def zbN:PL (zc 11 40 38 kK [] []=true):=⟨by decide +kernel⟩
lemma zlB:zr zox:=za (za (zm9.down) (zna.down)) (znb.down)
lemma zof:zr zoL:=za (znc.down) (znd.down)
lemma zlC:zr zoy:=za (za (za (za (zne.down) (znf.down)) (zng.down)) (znh.down)) (zni.down)
lemma zog:zr zoM:=za (znj.down) (znk.down)
lemma zlD:zr zoz:=za (za (znl.down) (znm.down)) (znn.down)
lemma zoh:zr zoN:=za (zno.down) (znp.down)
lemma zlE:zr zoA:=za (za (znq.down) (znr.down)) (zns.down)
lemma zoi:zr zoO:=za (za (znt.down) (znu.down)) (znv.down)
lemma zlF:zr zoB:=za (za (za (znw.down) (znx.down)) (zny.down)) (znz.down)
lemma zoj:zr zoP:=za (za (znA.down) (znB.down)) (znC.down)
lemma zfB:zr zm8:=za (za (zlM.down) (zlN.down)) (zlO.down)
lemma znD:zr zos:=za (zlP.down) (zlQ.down)
lemma kf:Z0=true:=kC.down
lemma ZU:ZP=true:=Z4.down
lemma zjS:zq zbA:=za (za (zi2.down) (zi3.down)) (zi4.down)
lemma zjT:zg zbB:=za (za (za (za (zi5.down) (zi6.down)) (zi7.down)) (zi8.down)) (zi9.down)
lemma zjU:zq zbC:=za (za (za (za (za (za (za (za (zeF.down) (zeG.down)) (zeH.down)) (zeI.down)) (zeJ.down)) (zeK.down)) (zeL.down)) (zeM.down)) (zeN.down)
lemma zjV:zg zbD:=za (za (za (za (za (za (za (za (za (za (za (za (zja.down) (zjb.down)) (zjc.down)) (zjd.down)) (zje.down)) (zjf.down)) (zjg.down)) (zjh.down)) (zji.down)) (zjj.down)) (zeO.down)) (zeP.down)) (zeQ.down)
lemma zjW:zq zbE:=za (za (za (za (za (za (za (za (zeT.down) (zeU.down)) (zeV.down)) (zeW.down)) (zeX.down)) (zeY.down)) (zeZ.down)) (ze0.down)) (ze1.down)
lemma zjX:zg zbF:=za (za (za (za (za (za (za (za (za (za (zjk.down) (zjl.down)) (zjm.down)) (zjn.down)) (zjo.down)) (zjp.down)) (zjq.down)) (zjr.down)) (zjs.down)) (zjt.down)) (ze2.down)
lemma zjY:zq zbG:=za (za (za (za (za (ze5.down) (ze6.down)) (ze7.down)) (ze8.down)) (ze9.down)) (zfa.down)
lemma zjZ:zg zbH:=za (za (za (za (za (za (za (za (zju.down) (zjv.down)) (zjw.down)) (zjx.down)) (zjy.down)) (zjz.down)) (zjA.down)) (zjB.down)) (zjC.down)
lemma zj0:zq zbI:=za (za (za (zfd.down) (zfe.down)) (zff.down)) (zfg.down)
lemma zj1:zg zbJ:=za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (zjD.down) (zjE.down)) (zjF.down)) (zjG.down)) (zjH.down)) (zjI.down)) (zjJ.down)) (zjK.down)) (zjL.down)) (zjM.down)) (zfh.down)) (zfi.down)) (zfj.down)) (zfk.down)) (zfl.down)) (zfm.down)) (zfn.down)) (zfo.down)) (zfp.down)) (zfq.down)
lemma zgn:zq Q9:=za (za (za (zft.down) (zfu.down)) (zbK.down)) (zbL.down)
lemma zgo:zg zaa:=za (za (za (za (za (zfv.down) (zfw.down)) (zfx.down)) (zfy.down)) (zfz.down)) (zfA.down)
lemma zml:zr Qj:=za (za bsH0_d.down zlB) zof
lemma zmm:zr Qk:=za (za bsH0_d.down zlC) zog
lemma zmn:zr Ql:=za (za bsH0_d.down zlD) zoh
lemma zmo:zr Qm:=za (za bsH0_d.down zlE) zoi
lemma zmp:zr Qn:=za (za bsH0_d.down zlF) zoj
lemma zj2:zr kK:=za (za bsH0_d.down zfB) znD
lemma ZE:zU.all zh=true:=BTree.all_ofList (za (za (za (za (za (zlB) (zlC)) (zlD)) (zlE)) (zlF)) (zfB))
lemma solve_large_r (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ}
    (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) (hr:936<=odd5.length)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem:odd5.length % 12=0 ∨ odd5.length % 12=2 ∨ odd5.length % 12=5 ∨ odd5.length % 12=7 ∨ odd5.length % 12=9 ∨ odd5.length % 12=11):CoreGoal c t3 odd5:=by
  have hlt36:t3 < odd5.length+36:=by
    by_contra hge
    have hbd:=zS (c==1) ((t3+odd5.length) % 12)
    exact hNotRC ⟨by omega,by omega⟩
  by_cases hc10:c=1 ∧ t3=0
  . omega
  . by_cases hc11:c=1 ∧ t3=1
    . omega
    . let k24:=odd5.length / 24;let r24:=odd5.length % 24
      have hk39:39<=k24:=by omega
      have hr_eq:odd5.length=24 * k24+r24:=by omega
      have hslot:∃ s,s < 12 ∧ r24At s=r24:=by
        have hr24_cases:r24=0 ∨ r24=12 ∨ r24=2 ∨ r24=14 ∨ r24=5 ∨ r24=17 ∨ r24=7 ∨ r24=19 ∨ r24=9 ∨ r24=21 ∨ r24=11 ∨ r24=23:=by omega
        rcases hr24_cases with h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24
        . exact ⟨0,by decide,h24.symm⟩
        . exact ⟨1,by decide,h24.symm⟩
        . exact ⟨2,by decide,h24.symm⟩
        . exact ⟨3,by decide,h24.symm⟩
        . exact ⟨4,by decide,h24.symm⟩
        . exact ⟨5,by decide,h24.symm⟩
        . exact ⟨6,by decide,h24.symm⟩
        . exact ⟨7,by decide,h24.symm⟩
        . exact ⟨8,by decide,h24.symm⟩
        . exact ⟨9,by decide,h24.symm⟩
        . exact ⟨10,by decide,h24.symm⟩
        . exact ⟨11,by decide,h24.symm⟩
      rcases hslot with ⟨s,hs12,hrs⟩
      by_cases hlow:t3<=15 * k24
      . have hlo2:c=1->2<=t3:=fun hc1=>by omega
        subst hc;have hok:=LA.mp (LA.mp kf s (List.mem_range.mpr hs12)) (t3 % 6) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        rw[hrs] at hok
        cases hget:ZD.get? (72+s * 6+t3 % 6) with
        | none=>rw[hget] at hok;cases hok
        | some lks=>rw[hget] at hok;exact ZM hbase_4 hC1 hC2 ZE (Or.inr rfl) hok hk39 rfl hlo2 hlow hodd hr_eq
      . have hum24_lt:(t3 - 2 * k24) % 24 < 24:=Nat.mod_lt _ (by omega)
        subst hc
        have hok:=LA.mp (LA.mp ZU s (List.mem_range.mpr hs12)) ((t3 - 2 * k24) % 24) (List.mem_range.mpr hum24_lt)
        rw[hrs] at hok
        cases hget:ZO.get? (288+s * 24+(t3 - 2 * k24) % 24) with
        | none=>rw[hget] at hok;cases hok
        | some lks=>rw[hget] at hok;exact ZQ hbase_4 hC1 hC2 ZE (Or.inr rfl) hok hk39 (by omega) (by omega) rfl hodd hr_eq
lemma solve_fin_rem (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { rem : ℕ} {bsList:List BandSpec} {sps0D:List zk} {tbls:List zK}
    (hBS:bsList.all zh=true)
    (h0D:sps0D.all zu=true) (hTU:tbls.all zI=true)
    (hrows0:zc rem 0 40 bsList sps0D tbls=true)
    (hrows1:zc rem 40 38 bsList [] []=true)
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hbig:4<=t3+odd5.length) (hhi:t3 < max (odd5.length+36) (74 - odd5.length))
    (hr1:1<=odd5.length) (hr935:odd5.length<=935)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem:odd5.length % 12=rem):CoreGoal c t3 odd5:=by
  let q:=if rem=0 then odd5.length / 12 - 1 else odd5.length / 12
  have hq78:q < 78:=by dsimp only[q];split_ifs <;> omega
  have hr_eq:12 * q+(if rem==0 then 12 else rem)=odd5.length:=by
    dsimp only[q];by_cases h0:rem=0 <;> simp[h0] <;> omega
  by_cases hq40:q < 40
  . exact zF hbase_4 hC1 hC2 hBS h0D hTU hrows0 hc hodd hbig hhi hr935 hNotRC hNotSW hq40 (by simpa using hr_eq)
  . exact zF hbase_4 hC1 hC2 hBS rfl rfl hrows1 hc hodd hbig hhi hr935 hNotRC hNotSW (dq:=q - 40) (by omega) (by rw[show 40+(q - 40)=q by omega];exact hr_eq)
lemma solve_small_r (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ}
    (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) (hbig:4<=t3+odd5.length)
    (hr1:1<=odd5.length) (hr935:odd5.length<=935)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem:odd5.length % 12=0 ∨ odd5.length % 12=2 ∨ odd5.length % 12=5 ∨ odd5.length % 12=7 ∨ odd5.length % 12=9 ∨ odd5.length % 12=11):CoreGoal c t3 odd5:=by
  have hhi:t3 < max (odd5.length+36) (74 - odd5.length):=by
    by_contra hge
    have hbd:=zS (c==1) ((t3+odd5.length) % 12)
    exact hNotRC ⟨by omega,by omega⟩
  rcases hrem with h | h | h | h | h | h
  . exact solve_fin_rem hC1 hC2 zml zjT zjS zeD.down zeE.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zmm zjV zjU zeR.down zeS.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zmn zjX zjW ze3.down ze4.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zmo zjZ zjY zfb.down zfc.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zmp zj1 zj0 zfr.down zfs.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zj2 zgo zgn zbM.down zbN.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
end H3P
namespace H4P
def zj3:=uBSP 29 0x3700ab22979693893f2533de278668c9df4e660dfbe612a87b3311636cf757ae474ee6ca030947a799991bf35f6b876dd344e69afbe30c7147cd4bfe1325077811c0ad2be40a4d09ae630f47f5c2ab830d42fe34d43f56f644d269f8adeb2a939e380a9beb53b5f38a7b854c3e86f8d5aa9ce167e305d5c3bfc2217c5d5ab9dbf88c82375441a0b606317d6212b92e7885949c96fbda2e561a3269e35b65f385cf1db5ac71e893cacdf2f42a631ca21eb39e73a05034928f68462
def zj4:=uBSP 29 0x5a77f2f7671df6013e0eac7a01c17701c6a55955c38d55baefb26c78c4702ff83fcfff5be906612674c0e29489faa9639bf4417580784119c42690d332cca58d0757604cc219cf75be81fb1da7e542e073317b10445152052b312f53139215462aed6da3f845ecc8ea080476788a1778281c959a67fe1664c1c6b767892e8c1e41a1fa8ed2013933a8befa15507fcd4861ea772a1f0730005e11ed9df5107d1f0acc1105efb01b21b3449d3079997e07a001ab874fa5ca97b215f
def zj5:=uBSP 28 0x809d3636df9e9bac8ec42213e80aa65a516a6d4e0465874305f63ce5224c386785831dd49b7aa796ebb2418a8013cdb07b14fc802ff98daf628c31d37551edc8f96339a2f200ae2b9c590e27447e9af5fdb15f9aa27266712042c0b12ede554c597849462c1aee0404b030033006f716786082a1d4babb0a85395dd7bacf8003386c30254d6dee294942cb1f11560203e9c77e234c7d2517d940aad2d18c51a5d50f05ba9f0fd416bcc5d408afcf7bd8c42ed6d9
def zoC:=zj3++zj4++zj5
def zj6:=uBSE 25 0x56666d424db6e436357af5700887c1e20b606905125ad7ec5bf1dab32abdca803522f6a6d2d2e913d5df1350848618b892e29d437df78779787bc216876303a5053b2e9df6ffb966f675d44cecc471c673da0e7736bc1d19460b2bdbc21ae46c8cdb97929a4a4720e6061b273dd89f3a30a7893aeee98880c8fdcd9c0f56a9eca9990435a5ff2c20358180b7d1586eb8f3ac9f38e59e49460a7ca05c2666c2250682514ac9829cdc801b76dbc623ad24cbd3b6f134e06afeacdcd4f09cc8f73fd4f57377bb4313285bc91
def zj7:=uBSE 24 0xdb2752a64934758b463c1ee3685c484f7889f4878d672ca52ae8b3945144628783ce743a8bf2c61d793e5d3d62f44d02b922d4c2ba3a1edf17399b3008482b7f0a20fd5b859a965cbc97ee8048fa9efca72407d9b15cd47321cb0c8fa06710f089f9181f5c4ae67ca6d0d0047e67a5894bae6332650381748b472a333d4b5b18b58f0d458fb7bc5963d7ac711a8964101498aac708a72e88a8e4ebc310e4a94185be9cfc1e119155aaa63d388252578f25b8ca194e7e2022ac709055c39de6d8f61ec
def zoQ:=zj6++zj7
def zab:=bsH0++zoC++zoQ
def zj8:=uBSP 32 0x33822077ccb2fe69bb4a65c5b53fd94249746744b7d4049812b767f541bd3e87da30b4053ec6c8857572924ddcb566f7153b5e89a226b9dc45263d7c19877589a37e21012962fec90bee83e97bac3452ea92bfa7417f1b318216c276b95632b62e5ce49eb67e7c921e095bf4bb58f104e8a6b837e8bee2d5c58e06d26254779a594cb8151da18bdf9eb094966a6e9c4e3e877c3d457de0523537d4900249dd061aa9418371497e9e023b0e2530bcf48661afe791a72043587a71cf4370099a65e67ab59e0c10cc40163bfd452d3a
def zj9:=uBSP 32 0x21df7f6bd893f1ed98f09e98a94c4dc39fb8f3ae048ab795cd539026c46a36a04a6baac57b4ddd3d24b64bdb9ee35e6c0652b1c5dac48daa67cbddf89f02d2efaa01bb13fe8ad8803d44b7eaee96711218f298c4c8ee8e142d69796df534efac9587ec7a889879783bcf8ede4d512ca93f28ef4fdc9f2a3a22f52e757df1f79fa41b7e0fdc628d2234bf083b27cd65bd764762229fe330f952c2150e7e7d6e7d35ae63aa076d2f2cc751af800843bf03d6a68c30667ce4507c97b725363449b8663e5ced5b90036fbcc1bcbb0357
def zka:=uBSP 32 0x20a296dfcdde8c242a1e21dcc6eecff9c5ef60ca1bb4f45f4907a138fcf153f66066573efe5adc924646af970115e6e4d3b08013cc968366f4b51a9b1a6923f4955314cc08c388b1322687f1d466b27651e32fcfa7bfb64ad4793dcbe0e430f14abe168d2fce7324d00d66b0b92afe4d646d69c3910f35db7487a3ead440f9a7b5e4d486d1bddbf19e2312a2eb85d1f9ef42020818b8ea26552ec8368eb08df4203e992ce72e2cd092b222b10d0bdd6ce5d19647a99c067bce4c084d9115a49c35d640cd1766bd356f939cd50d21
def zkb:=uBSP 32 0x187b764c11b144ddea18563da9428bf279db722db355d0c99490e74e4551ccd26ac999a473c976e8b6b0b1bce0a51e71dde161c58cf651989f58a9994a58136f11b0a8f98a029fcd6877dbe5f2e01bbf1b251844f59e520627fac71589aff6334d8df2e021f19542efd539c115a6aeecebbaf9660ed2092c1d590379d496174ad1280c8eba15b5bcf662b8afc1ee532e6fcb7d3ba4753cea0615bd09ba104eb46ffb19b99806266f5a863c872cab02fdf4bf005a7216ca2f570d864950be7bf29c9fba759310a34fb058392af777
def zoD:=zj8++zj9++zka++zkb
def zkc:=uBSE 34 0x17599ff56fdfb48346bf933e25b39f6fc7c2a70274e7f4035ffa053c76ab73cec086f4f7c3a245ba4037e4ee5e03537fdd507af5dcf5151f4d23ae080113371ceafae81db62338a6a6e771b1ab7211040cb7c01e74e3a19612425c83214e9156e3ad4092de566b3acde8f2538f3658866e8967f6783e833b15ede18e3cf60312e05c0bfc32bac9cb7c3ce52b4a345f6e9e2ce2cf8bdf07856655de7d5098b974c212c94af318161ed998c1214c1544a614c1fbc8520858e9de695828d6c8d3c54cea246eac76855e727df3eb4aa6ab7d0914603d8af4b532b39207e2ef73cb3da304d98bb3cdd1cc43537a9449db9c7170ef9e7ee67a9d95561507227ce18a89e0973dbf50d89222a65f8f2272649540acc990ce
def zkd:=uBSE 34 0x1906380799fc1d0c98908204ec7ffbd47de3297d832216c6c65a6f2d010e92674129790bc193e7983570402c4a2d10d00efac783a6e88c07516b098b4daaafd7695d4ac0cb356d487ad4a243202ccec46429e94cc61b2afb76c42f8e95e5f2df13f795decb14be43f8c1022792ff565ceb118ce0de07ff83144e6264aa6fde6f627ce7919d7e9075377436163a0522338b10fd6e48e2c27f1e33ddc12f747d9d7b79c876799f666d9f8d380e0fd422a7c0b069133aed69e49eaaf056a34b17bf4faf4c87d9ebdff2657d7708adacd74dea8651973bf17d825cfa07919b305af51b120f8d5e6561a595399108b9156f988cbee9c4c85739d9f609bc7f7b42c97f766e4535fe9a7ef5044ffce3fef092c90c0fd6c9
def zke:=uBSE 34 0x13c4a2d30e6abb6926ed42862f8035e462156c53917a96eaa3a0ea6d2582333095d2140cbe508cf7b5071e491d129183d6f2ffba0ae07ace58b9ba3e4464f9b1b125a2f09002e0b13a3fd5fced79eb2f90abee79c186f1ef088b04742d04bfc15842ba02e495e75d2de95c175d5dffd18df2235e2d16787d52eeec018b59131d1933140907aededd713b149194398daec52e8370164f5a3c4f3d4b35c2fc6961f452b6f1a61e8374a6c3e0777e6651637f69cca54b1651ae7bce663a7015c80c9a871cc36cd732ada6f7398f3758e33b5e742c0ba9dc00c1714dd08e63e783d65e1f3c50d4b429bad8574630fa5f97767c8b51b321030f4773b371580cfac0dc20ac5505a47314eff4feacac84650cf99d2b737f
def zkf:=uBSE 33 0xf86d2da422604865bc299c8603b1c7568dadbc6ff6d9b51ab2a178b68782cc112be6b27b6147884cf13ff1f23806e98e0ab7ccbb7adee808af7e569152225a2c2a0534407505cc579e96d1cb9d487e00259259841f313717a2b4ef7622e0d55ee8f54c74be78f3ec7a5289f8ef7b090b2f234528a2134d87e996f1ae53a2f53f2f4bac6df7f5f311a33dd91f971fb0305f7bc00551351f70389106b7a24d70f187ba5e3b926c4df4d65f8c279b6821f614dbb319e3d8747e9b3f02369a615fa179d198e59ca8f757cea1d0a96dc2765b1deb5a5019d76e4d2c741569e0e67ec8d035fa357ad2cd2fe0f9fadbb7e8e7c5c3714f633a664fc1edab1eb94078706e1449ad7086aa9c9a7fd9867
def zoR:=zkc++zkd++zke++zkf
def zac:=bsH0++zoD++zoR
def zkg:=uBSP 29 0x3700ab2104eaec517f00e40bc12480f260281eb2d2e75ae7824c1487ec5d928d5a4f3b4e2719b4e3df5c79a783da835866d0fd25a33c4087ca2d3e1f3935370b03fab2760c3c5d9377aaab53044642150c316b2b2e6879fecfc31856ec42db950353a958698e1c08be3de7f86fb1a844b369fe8fc732501b5b922bb826d547a6fdd0f91aedc1fb5419e84a18afd9117a921f7cf4f05f84ad4a03bec9cff464699e2ddf3ef52ab34895431b56fb7c1389f5d248d7cf6fa775787a9
def zkh:=uBSP 29 0x23622054c28600adb49de3d851306ad7465ff22dfbbf5167e82f3419be0bab486d99be9234496c3fc16733937f519886181b6f9d051d529bc2aad8f1bb59dc3d008e8346a3414a669e54e27cc9c32f0412c8fff8c6a50fc0a3554a0198f5b5adf2e0abaa470e3992434c351531f8b7b73d411cdbf8ec199225e89e416864ef9734a5021d72b4b90336f57262be2eb366df8430ec045db26340557928ba6b490d2b31adaee1893b09793a133808c17a8a3a40088344ee7f94910ed
def zki:=uBSP 29 0x42c62aabb318efe130bfd086a1a3bf946787d2cc1b642d152c7101c258f7c147a15522e051e6550b9d1f9c1acf59ff39e1d8ae833fb795759874effee47c6b671ebde11c25616c31f62760a00c11992b48b71bae5f1ce4f2975899ec1f06a302892fe419421bb0776cb2d58919cfacfc3233e3d6f28f50eecc5d70d52e21752426dc90234abcfbaac6ff0255dbdbc95c3a3ea667f89190bf754d382f3c3ca3f3bf06297d8457e19faa8452640132c8ed5e9a47be15075d24c5421
def zoE:=zkg++zkh++zki
def zkj:=uBSE 33 0x100c7980f72ba6530a77bb533aa26dfa15f1f567c0e816837a55b14d7254df34ed266075d4f2b65b65897e875929fc0c1ba24e9401fadb6cb671ff10156a53aa8ab4360807af4917278119a9ec162c2b59db597618c33aa1bd09e1a262bf94c9581daa80c26112f44187d3e341c2ca9da298fd6b236bf0c756716551a758757546fa9b90f23844ed7366edd131021ef9ed101e58e58495b570f5dedc60b5dce1ab618744b42fd8e18b2f5b39082da402e9b907ae81bdd3e15d3ad920dd3d7de9286eb66e5adcad37ec07d6d12a5e729c625e5b66e23096a0ff98d35d3169db571040128785717c27286a5771f75ff8d89ee13a70d31e954de50b4e3afef0a3829dc07d0e2418b84ac90660cf
def zkk:=uBSE 33 0x82e2a0848c2642b6766f6c20daf1192e16169f410d988c2c8ead0ae51b4f91546909c4ff622bcc711b8d8be99bc22571ec8cebc86c192271b431e1ff6657cbfc70efac8712ba2a2f5de6e649bb1fba2d3843512e6f5d2872dc624cbdb2c80008eb1521359e8eefe644e2aeeb2b1179d52e3a1d1ce0f92cbb5334807c50b97378ed8cbb65689cb5d6f65b21f028c4515046df3f1145fd3c56e152758b9962b05538e4b4762d87cf982a67af5fee5189d14f6927d2f45105a6502cb0ec0e1d3d8eb18a32fd5525998cae5a66f01ff1ea8d0cb21ab30ef8a75c857a03753f97a07526fd524a8507a4f8f6f2852c120034fbc03e03b2a676aaaaf4a9b6c3190f0b62629034e6612279a9bbdc122
def zoS:=zkj++zkk
def zad:=bsH0++zoE++zoS
def zkl:=uBSP 29 0x2f27a8c38ef2a712074336e5955aa2c1a677bb02700961ac8c6b3eee71f73f4d96202646bb6e53338e4506434027f2705b8f3a735a34a88d9ae3f7a58adf06892186428e887fd1754362026808afb95babef62ca98a88ca336117522743364b4dd5325f9af3d0fa2cdfa534f29995f9f17a0dce3d0dd1a7e6226b80d58a34d61f28f72f1d3c51860c70f46f0642ca1f4c3c50fa0b6cebab238fb65b54175ff5a89e5748ca1e139e946975bfb9bf60018b1c13d612c29ad393838e
def zkm:=uBSP 29 0x23622054c3005c6cd77ae4377a46904e88a9bf316212036bdf73b96fc3d0d1e142d165ef989e542ae141e79b9e8ed3313965300ea86ae71afe161ef8474cf155cd75464812409d4597d1d061599b4ab34fde4ef01ce91f10ccc951cfb19723ff95318969816737ab96f50ec0613dceb5f34c9503922ca15f502090ac1ff43f505585105e422bc01dd55f1223ac644860d6cc5fbf9684a6e6d109ad3e64817f21b77c3ab1a34ca1f1362a9fe0e4a96a40886164bb1ec0ccfeb2fc1
def zkn:=uBSP 28 0x5f168f4785ca84f21128f2c904a3f9ee5e9f7cd81ae00107fd4a3d9ac8fb9bb407c151f0c905d96948b2d94c6a23d0386ba7e48053ecb4be60e1b7a71bebce872a9d7f7b5f768b54cb52233d26d8a8bd52deb426d397dd57eb1452607fe1d87d8de680a4be7043211e55109c56b9410a85cf38aef8b95fac4696a18e08afc929a7682aaba91494467c64c5ed06c76ab4fb4edad9cddf4b8a71eddd4891fe07f34be01ec987c5ad0fb196f2425b869c37c8884e9b
def zoF:=zkl++zkm++zkn
def zko:=uBSE 25 0x40483454305de9c6e182b7b0873c2d28110b203a1cae29f5563a7121327ae2d4c37e84909568b69ad82c4732aa5536f9bf29335eb9077f337c5f8afac0ebc0dc6cdf92b4e731d9b619937fc228d2d904321008702f058096c2ae6d9df71cfaade886f61942d96f8479be6b682edbd7cf442930115442b4c540e435d8d23bafef22e06b362220d55cbc32d0f110dcd4874c4b71ad414c13ddcd45d362a4e5176d7a9b8f6df0b158a8e50f283dc6167733c9f90327550ee37fd36be8b6768a3bd9ecb402ee2cf2b277c37af
def zkp:=uBSE 25 0x3636f7d9e14865f115ef709dd7d90b4574abeb5ce54c14cb5b835f4a2d0c9254db2dd3b5968e07404aa10f158a1fe92de8d583f0f4b3eab804eb0166f2ef9828c4ad1b77211092d34650dfb9155c5ac14d08cb917edf5e5d6f3c690b00088621748a07540087be06aa5fca575e0111a7841805df2ea73e8011092a7c2b1bd44151edc6f6365b519aa85fa48a3eeca40016f8a1adb7fd8673b33c9275f7f77a65624564782a0c6a3306a3f9eec075583513720881d94e2f16cda279658089963cc1d3dc38e323fe08a19d6
def zoT:=zko++zkp
def zae:=bsH0++zoF++zoT
def zkq:=uBSP 30 0x44b5406cfaf5856c359509aea651c2416e83737301851402a32c75aeb89bbba61b7e15415cd288c63e9043c389eeaa721320e09deb58cb14a6c77575afdef4085a0e549ab7f00c308943f2b434a9580e4a5eda147b2d79c7ad24278f0e928ee9c845020155d038901bd80bb20c9148ca11ae70a74e8dd24010fd40e2f37a24275e5eebd0f1c960ae55483c34f9a5bae1bebefadcb9434e4cb40d269df3fb5e49b0beef360f2bae901e68246ca221f7d609bdce99d231c24288377528a440ea4638
def zkr:=uBSP 30 0x2c6750c813fe18df7ac6a907f333ff34833993811cfd768541070d8070114c55f35c7b0ac9b29f9ffa2dd144a03eb84cfff2e00f14aad422c750b1a2b826b60b17e2ccba60e341b67220962f9b411b5cf30c96690f6cba7a9ca6cffc779a852c3e137bd7b56d4b8fe7f054cc569c89863b64f1c89bb5cecdf1387064f46150543e9e284043159171faf457282c39bae1e44af51c2313f997e3e1bfb263ce2cd3477d477d4cdeca0893ee4ad780e96034c8e744b0b6a096d5d4784728978efd76ec
def zks:=uBSP 30 0x2f9702272a39418040b5bb706aaa0bc320ab6fd33d6208d6ac94d219698c45bd4cd940775959a65f468e7fdd44037412684e3055167663858f0d89284fc08baedf0b5fc01b9f11f3a41eeb0ddc3fc80033bdee269f3d74591f2f2a77056442c7835e2e6eb0fd4e2bcff7433b229805de094ae106f400fffc21b9936663413e45f181b34cd9824b617e409c01c875ad78bb8dd3deeb70bcdeae47cdd4efd4e50f588e4b1ab8f3994f8083201e7d354c6733893849823c2c21ec75a43b9ea3b098ea
def zkt:=uBSP 30 0x556af6c73fc571b141053ec983f79872626ac2cf1c3e40ce9aced319ccc9782af19c3d458ebed5c9858757a90c5d2859bd91ff425765a221408116cf90ca7e6eb934d2408a295b9a9d1609deb8640ee18661e3e2bb27e3d9f733f0fe8dce9200a70e0a9bbe9d38b58e2679908a8781c90b5b8a62fdf4d82d025d70fd6106f02f9a5db18856b252eedc6749a3a7a15ff266d5c9fdda250becc6194ed24f21c22e405afc96ac0e3ec50dca7835886d681860f2aba4aa63fc40ece503ea2be3dc2037
def zku:=uBSP 27 0xeed95832426d8d56e8638c1c683a548d518be90028827b028b8bc543fe4ab8e14ca44fb9312db4f413f7f0451862192e736f790aab9f5aaae4a7d337ec018e15dd0610fc2d72919d4b54e6bb15448904922b4f96fe2e8d72374db1c4208ec587fec12d679a44b050bb770a6b727002a85a2ba68140e9ae50db013acbdafa4f1c9700fbb8b1c02d5597ab67b7c357c6037f6073c91c1ec965699bbb8114e94df7bf6531cf004e2c68f38c5f4b258
def zoG:=zkq++zkr++zks++zkt++zku
def zkv:=uBSE 34 0x24d9718ee239942c4e5918572e370cc8b5a2c8228177e6dbcb9d350eca900cdb150934bded22e7edab53cf9a696841c6ce9685da525dfe7ace80d99eb1bc5145ceb100704535a8f449812ea6268fe6b84a8f6ed1a5362d9c33fb88a843d256cb22192649cf9398612035e36841ce6e3cd969447b96c6132edc2c7947e05187dd4f34fc8dc5cb72466fff4c5c22f322652688ac85ba56435e95e4dd7e7a09d4fba8f2e5f2b3e550e1decca57d918047dd6c6dd40a14792aba2a20a10bb233a883bd823d5bb6b2d760e3d87e0fbfa9289cad232a3b3e7874414572b1e549f78e8f062154e2a4e88d6c1c269efc45f6f4734bb22e0c50488b316549296b333e9218286daa7c85d5b332615554223a65669d733ca05
def zkw:=uBSE 33 0x7fffa13fac90f9ab4b537752dae008d293a750cf2f72fb42ec45b11742d167a1484c1e6e54466bab7f705f560bce12196f3f9096943dc7a1f6779158bc5cdf40f33757bf07a617d084d4b7c7f1d2a62ac30b060222c41524ac96319343ac3dff209ba2e2b6b9b7270fd11e12b1b36a506f2d34aec9c3ee0c132e1370801eef3f67c33f81f81c747a109efcd2c9f9c5bc7ba78e7cf9cea0150af5abdec77b348c58cd16cb7679b9c3cd875f9357d74e2344160be1e7dbd106b307672dc40db455491f1c2afe3f93621b31feb3e8b846f10918dc185083c13914e6914455c73b29283ab23bb838189f314485c18306a9d617bb31c1e08d93eaf853be90d2ba9cb54c359799cf8693a3a89afe0
def zoU:=zkv++zkw
def zaf:=bsH0++zoG++zoU
def zcM:=uBSP 29 0x23c3ad5c09a329cd90aead160096c2054b5fd225073ed30a901c66c4d3bc507a2d61ca441890cb492b4ff1f4939415802fd4d14a9d0020b1d82d58a81e8146cfca2de8f07e45fb111bcb80be335e9bde686a661799fc79a7e8c8476f0e1bc1bdef57c1dcbe7b913fd9d3491ac2f1cdb20c6f752792915a1a8b3085479d6e13b517182d7fe1bec9a552c1a9f207cd2039e04ffd2dba24cef2c2f8f51e1338d94ecccbb041b2aa4c66c78570c65c40bc6f7aa88867c8fbc075f12ae
def zcN:=uBSP 29 0x23621df91ebb332d9a6c576d0d7f679154d30ea414045f4cb07463da7ebf53feb259721f16aa0574cdf5bcd6f5be01466467d338a418289136dec023b2519acfd112354b953699e54ee380b54048f9be660ebeddfbe565e8133c1874a2b0b71517d23451524b09cdf7bac171a631889a2469b5d252d8d28d6b99691fdd77d87d9c125b00b68bb6f87c10fed72c6ac588d1cf722f306e73bb2bc237cb3a7b3ecf11d2d892949b398cafb0e7dfe5e64f4a765f8434d84e4e729d972
def zcO:=uBSP 28 0x59801e1b9cf12b947f7ee1cd73a7b511180df3e13136b4670df31fcc9f0fb86e42bca7eaa07bdcd60fea64d1c2a7cf6685f027fa4a6dc3150780421acc4309528ce6529ec2bc2cca54279647afd46320ca43ee78b1896071fa78e3a3a814f99dcf8c9e7102b99f71a7be1a318c2eebeffaa37b7f519bdb4881b1129b9c115ac8333bcca8b49cbb3797dccd69ab4ff53c30ac58cfd647079ea8dd8b34422fce82326aed9b5f7c2c4b12b4220dc4272f2fceb6188f
def znE:=zcM++zcN++zcO
def zcP:=uBSE 22 0xa03a527833d075ee567a846626aab0fcda3198643f3194a1c4c78affbdb3649e89dcbc34ee32694d31c92a6bc790da71b3d1024f290182c0a3ef4a35bb5ee8422dc9c9b4b1876e4488f31cade072cfd1d9807a3b346abf8e4e6632c500de4957f380699eca40142f3b2e757b2f038af441403b34bd50be058650c11d6be3890b1370a00a75a59068326f2c43570df5a792469540fcb9fd9d55c629bbbd51eca40241c114d11863f710ab6fd91f7104e89ff7
def zcQ:=uBSE 21 0x724fb9f2636d959f1c2285b242d49d43e4d03be5d5fc30d1c2dac072ae56e6476a2c127bbc7eeb2788aeb4fe2a9161fdf59314ce47ddcf671d865ea0e625dbbfa910db40b282265deafff8f33f3bd49969e5601cf311cd79b20da024bdb3619850b79af925d9901fe5c316bbfd1414d295e959a7f8df4f4bbed92722b76564bf708a28b44b4f8cf3f905583b10323ccf0d8b54adeb3c121b315e9abe88670847e9f2b9337942fd0feb55
def zot:=zcP++zcQ
def kL:=bsH0++znE++zot
def zU:=BTree.ofList (zoC++zoD++zoE++zoF++zoG++znE)
def r24At (s : ℕ) : ℕ:=([1,13,3,15,4,16,6,18,8,20,10,22]).getD s 0
def ZD:BTree (List InfLink):=
  BTree.ofList ((Zf 620 144 0x8b25e40373f6878f3bd7ebe7159d77fd05021df6e24e1032d677547cb3cb927de148c45ed454149eb54b91b434c561f4f4edc8a3e99bb7584122628efa2452c5289e44865bee4093bd0cb54d70440fefdd084d1d3e80a310a120da14433c244ab1285b9058b226bdf307ebcb8e41dc6cc86d21795582538938174a97e79b4b2c557c66a6d6f7f4d3c4c6fa9f1d31a5b847a2ceee9ce655ae3790242b09a246980fb051b33fe4fa9ce15b1280cb18a1340dcd9799b734c5b7cc7ccf4625cd956aec8aa7e2404ed99c4137f81f351398f7478caf72279982df12ed987135b4d3c45279103ae5e5858011716839502201b23e723ec9c3dcbfc3877d20cf2d31828637bb0757477859b94430d8a959c2caf2efd5dc8362dd1bbf29ac344a18d03e4f4b2cfa15ea684afd6e6f1a60eb092c65214da7601c3735d78d4b0312d8aed152185878af269f0b1e848e6200384b84490d9fdfb280f944cbad3a5ca976ee0639a8ced9948310c6f870c52582d588d94b639c7c32d02c24b7a60601d8119a2210f20b8576922a13d26d304e8e38ef702ce63a2b581f3b3437685fb99093768fa18930f0cac80c2cbdadd12d47686b1c86019b1a2180c734a3ebbe12b26edd1b1df4aff8f201f522d33fdc8c9196bfd26ed772e4248467149e1405be5d10c0071c44359920c43586a886feacb3f2e796d26914fdb44db21aa8b374a9d316143f8a9af485a73cbe39282fc1ecd6b6209acd48869ca23d3ae5ae1993be00f7cecbee0be12d16dc4e59cd1c358425cb8ad3b7809da2fe1c769770ad088c1a38814a7ad7ca5ca556eb88f27e6c93cb24d53ea664bbbb10506d8cf48c823ff14668067011cc1d14bf536905d6a5378b252eec1fb77fc7ebe2e075690097c1272363be14af92f46be9e5472d252a170cc9c8d5549b7600eefe75a2fe4d370a7d4bcd48c2fa65c33e11a71654a5b9c65f62e55ff315ad62f26e6197021235ff087d015da697501f5ad33e3852dbf5f12fc7e8f).zipIdx.map fun (idxs,k)=>
    idxs.map (kN zU (k / 72+1) (r24At ((k % 72) / 6)) 6 (k % 6)))
def ZO:BTree (List InfLink):=
  BTree.ofList (
    List.replicate 288 []++
    ((Zf 620 288 0x3c6735256b7881ce9f7fc877a688ce7c75e4b1e3a8a02139828bbba52c4b542a95dbd072e9150aa3c1f45c9151c3743806fa59872faa2451ce14d764d213de5a28482fd65bd75fb2d2f69d76b92924b9cdf09db0ea2641b3bc8ed2360b2fbf601abc0fdc6e55ee35fc8cb42af68ef5148e8ce76d42178c2120ee814a36f8bd01a03590e510879eae4412a6fa69636024f840a3749257a5ca57dbbc9809fbfcc381758de8eeea653a1f12d0ce5cf0194425ae6c77e76929ef9ba515025bf7d9853246eceeb9a2fdfd26daaf27ec59d9a60ed250fab35055842d72ad320fd2cee4b37c7e18fd3a51ed2e7ffe46ee694971c0ff292ccb966dc615841778226c32269f4f7cac992f8d623a9f0ed7260cfcda030ac98580fedb6a593b47b9a4ba92e1f57d6e4ac43e15f48031dd016c294073389e610d8683953266927c81b38e3d6d7b4a8976d081acbb4b7fc22e55767b32f6ae458ed14513d15dbf078ea13aac345ed18b507f8f73326489e165887700f7fed770d6ec1a2f2f6c915df63c4ecddfca4082f88c9408eb3e5c3ddc3eb905fe4643ef499a6350e1768bf64a3005783a5a91942790be6ed6bd9a621c49763794521b05a069959fe44dec51741bb94a194997c8e4aefeeae4e750c39bf375090a7513b5959f62d998449e623dbfd3aa6ab715720655924d97db6da52f2270e15c4f1b27528adb179ea6a274a6c8c838aad124e36b6f5cb5a41eb0a42ca770fb3e45235717f64c74a004857bed5ac22def170b8642ad151904bf3cec41922ca949d038578882fb51933817d37bb73caa2eab39a4f9a58242451147f67b009c21c7f635d0816d9e5e3163073fe5fe25ce275b068c46d47a79a40dff6085df4c0bbcb5d150b8ecadb538dae5d692a5488267a8c56f054a9063e069e4b810c9f14f52de1439327d6b75789df7ac9ea1f1bb4deab5993d4075843eabad82fa3dbb9ee8e19e6e326bb40c34fafed5523aeab26c42c22535d3774483c47c7768acac140e6c89e486845e188cd9335f8036d3f6a041860a618bf1d3dfc52482c6d0176abfebbedbf2aa4cba379795986613ee44c222d6243b88b0fc930d3df6c027df8c05436d1d1efdc449279e14664d30c7d70277964a77e01e2772ccd96f63a379f185675f21efc19168185d75859a19891420efa9a6029c500e80a645a5bbfdee02f0653563d99b833cff60ed81ae7326d8d688cbfba512f2a7dcffc0b053afd52a7eb).zipIdx.map fun (idxs,k)=>idxs.map (kN zU 2 (r24At (k / 24)) 24 (k % 24))))
abbrev Z0:Bool:=(List.range 12).all fun s=>(List.range 6).all fun t3m6=>
  match ZD.get? (72+s * 6+t3m6) with | none=>false | some lks=>Zm zU 2 (r24At s) t3m6 lks
abbrev ZP:Bool:=(List.range 12).all fun s=>(List.range 24).all fun um24=>
  match ZO.get? (288+s * 24+um24) with | none=>false | some lks=>ZB zU 2 (r24At s) um24 lks
def KS:=[ze 2 10 1 0xa8562d6f557ec5a27caecffd801f9efa498ec,ze 2 11 1 0xe977da1ed5ef700236796521d02a9f7dec10da795,ze 2 12 1 0x1a1a3ba7a6d1f1032ae5d1fa0243e0cecfb28843f8b0bb,ze 2 13 1 0x1198e3292faa016326df86f0f71d6943894af5915ddeca173]
def KT:=[ze 2 14 1 0x18849a3a8d92826fdcc491a3450cad313c43d9b17b8e277aa5f3a4,ze 2 15 1 0x990d36a11a5dfc2192221122123d6b1f7892d495dd86dae2b2b50c06d8,ze 2 16 1 0xac88a498bbedceb5b3a474c7e0126e6065561d63e33535cc47ff05d3198cdf,ze 2 17 1 0x22e3624e00221fd3f0e0eb80ad7ba5cd86b03ae52ec35fab687c4a3262d77e4663c]
def KU:=[ze 2 18 1 0x9c6ddaa6c9c55ed95c05da34fea50fcec93d44fd56b1c6b9b4fa2e0fed4178e92681280,ze 2 19 1 0x5c48b3655ba927267623f0da121147807900b1b09f963c790ae986808b2b352b11cc6701262,ze 2 20 1 0x2f605cb084d33490bda1c14ce97cd57bbe75177bd93dcad1f102f242352891ea4dd4f82ffd7942e7,ze 2 21 1 0x30d90333f5301789eec214c6326db7c4debf2fc684ce1fe2c98d2cfd877f5602bbfcd1282727179cf9194]
def KV:=[ze 2 22 1 0x1d093f24e915caf29f9c74a60b41f0332e5c3e26d92d31433ff888925a9891db35f330da5ddb3a71bfa664a828,ze 2 23 1 0x41c69f21be8451f0630a62624829298db4ddaa2b67f29e320eb9b6b816bda510ec4d615bed8e31f7768aa3d1e83661,ze 2 25 1 0x37c499fc5b1fa0d9c81efec965f03be67ca0dae95bd1dc4f6666f037c2ec4453b28aba059d2d375974f1f8466348d88c027c5ce9]
def KW:=[ze 2 28 1 0x4b302011427a9a8f7e404cfff40af321384a5c07ee1d9b384f9f5db3f174a89c156077e1a91b20d5832056bb683b302a5245845d2db51f805fe905,ze 2 29 1 0x547f64c7d1bf6d3fffb608adf24ff79c521d5cc93cb9280dc1f59e19eb33463a40fda0236efe336f5784996c4fdf53ea04df21c2454b5fd96999d3f7e8]
def KX:=[ze 2 34 1 0x1dbae2bdf6dab2ac6a0cd1d0ac3eadb8c887a256dcec27b7fd747dc21c745a2c185385dccc996202ead4fecd0d1760d17887a8271207579f350642db8a0ead29e30b4c0a905b8d9dcd13,ze 2 35 1 0x4c8bed6b832237429cb32d858cd40f5328e0857ccfc9c1b534df3b71d0d432370d57378063202c603bc63d2f245825ad9f2d7f1b5989ad95a8f58324dc5e7b85e4db4e35c74d3963c45787ebd,ze 2 3 1 0xdf6f6c62e030]
def KY:=[ze 2 41 1 0x1e88d74a5409c209539e5c887b5f61f692a3b958a5061143aac30b23d4a664616ff7ad657086969397ac64ffbff84e196dd5836f86ac87d8facd7d43024e965f0a4a3f264075878e46c0625229123540e91e3efca1c06560631fd38af]
def KZ:=[ze 2 4 1 0x76e9af4a1d8902,ze 2 5 1 0x21ff31601d838f3ea73,ze 2 6 1 0x4d69d879c6f2b762417c36,ze 2 7 1 0x6e8498b2cce4324b19defcb646]
def K0:=[ze 2 8 1 0x2eb8167ccf226963bb001cf8ce9dca,ze 2 9 1 0x4be2f472628db31b066630f86df52ab7b]
def K1:=[ze 2 29 13 0x15a3252bf53cf196bbd217a9be10e76904cd66df361f82e7af574d2ad1e9a243e682e876975d48dd244ac611eb8e1aa82e0e22aa282d24a6a6c49e9d0df7946e2c1baf9dcbe9a807fec5b277c5694ba8daef768af20d05cd73efad8559f40b04456dd2f6ee7444]
def K2:=[ze 2 3 13 0x32303db15dd620a07fcf7b1ee4c7361420de9f7b365dfb372ec82b18b019db20ece69916c3d2]
def zcR:=KS++KT++KU++KV++KW++KX++KY++KZ++K0++K1++K2
def zag:=zb 13 1 0xaa31d75fb1997eb2f563a940a94dfb9795ff7172d2841d0348246dd212008619119d5b2c467cecbe8d5f7cde821079f2c21f1afd88f8e70d8e43437dc986c75ece9320f6777ffe378dc93a419fd7451fa6140a852f49053d9d48f597f00e25b3
def zah:=zb 25 1 0x6dd462574ba4a0dc899bcb801f955c7c422d2050bcce68e2557e419bc05d5991a7c68edf0de387bb8655f9e57961c94430871f909a6d63d1314a272739c8324c69ca6b7ae786f929d6f18d
def zai:=zb 37 1 0x3f95473aa85f7702ede0b925ea5284b6f028117349d5ebdb06193d9e8975c7a9c73b48aa58d38337341b8a78ad20029ad7c9a271129bc383b648b764df48fde74df8fadadde6fe393eff1f59
def zaj:=zb 49 1 0x3a53eefab88f5872548a584c93f1ef68e283d91c5a45ad30e7261d3b2844582614424c8cd220b3570f2ccd1bad81f067
def zak:=zb 61 1 0x1a433a2d72e10769260fabf87fe466415824f620723e1044bc23786efd4a9ef5321e9894a92b406c751f6d4f8f1060da27
def zal:=zb 73 2 0x27106590acecba4fe0c6c8518393a4b87c4a3e45a48dc1017db49386bdcbda3e12b8578786c8ae7da4ab1fdb40733e00d49f21ecc86e0c00e6a026b77
def zam:=zb 97 4 0x9f712d6215180649466b71e150ab1698ece02ac62bca8202484ccd8287c8e165421f7bef0b6c91b3f5acc278a3c9ad6aed572cc51b8f33204b2e694661e3d21f5456609d27b784982bd1bcfb2ab
def zan:=zb 145 20 0x2a50b33680dff4e15735fe62877ae278b2053e7eac46e24c275ccbdde35b8816b86e317b380ed5b22c2a3e5b2906a4aa161a3ea8581c49401a7e8b5564552c9f9b69c5a623d8caad1b1ca7e2d57fc54933cc73d709ad9f27
def zao:=zb 385 1 0x202e1cc291
def zcS:=zag++zah++zai++zaj++zak++zal++zam++zan++zao
def K3:=[ze 2 10 3 0x218cc63e93d757beda61f8d3abc27f629c68374a25dc47ae,ze 2 11 3 0xecb5c303ea3ca93fe217a1dad7301b851e0869b0cb42488d25c8,ze 2 12 3 0x2640cf98392ea84a6489de61fd7e2bb00d3bd5eab70fbd1cdc0670ca9]
def K4:=[ze 2 13 3 0x198b1df1e5937ecdbb27c7f90f1851b5a802bcf49a2261745e76bb6ed6b7c,ze 2 14 3 0x9099f8c3c56b6ca9a2959ba365ebe63797cc23d688cd0285596df432bc9630b34,ze 2 15 3 0x17a9f709b7d720b7604d297df90744ee3884877ba6a8a73d94cfe837085a1e59d34f96,ze 2 16 3 0xabefef061ae456b9610b16f3d5d103949c0a6c580e53a0417f87d4c5770c7b7db3b013def8]
def K5:=[ze 2 17 3 0x3fffcdc100202ae43347a51007b242802e5dd3222d3e660b2106637ea1d6ee71d3529ebe0318e44,ze 2 18 3 0x1562ef4b286db83a245380dbec22002b23ee6a9d8efe6b1319806be3d5392a88593baacea852e6e904d2,ze 2 19 3 0x1b6273fca6cc6f4035f3a6fabe3441a2ca892f7659afadd566364fa10aa3e5b05d4d6af473a0688665023f45,ze 2 1 3 0x15a58b749520a2c]
def K6:=[ze 2 20 3 0x2b54aec72b6ff331ebecded1301003d48837fe8aa106ba5689a2eb5810c55293743544c3b81039d61c6f3617b1c56,ze 2 21 3 0x8637f7ad6469b4e43bd134a8fcedabe3e1885bb7978cf2f398ebba9cd6f1f1e306111030739fe39ae21b4c20a155be626,ze 2 23 3 0x59f8af1854ff8f4d0b9df9eb12124b2ed79c69fe6ce1f6fcca6131efe612535e76884fbd97bad47d2022976007a57fd34a43ce3632d]
def K7:=[ze 2 26 3 0x1373397d7c11676910cd68129bb5e1f96e10ca8d34cdd1ad3b08c6ae34ff30130f1dfe2732d7f54f7b790e8f3458a7f0e4e7b4e19445c050f5688cb3e6,ze 2 27 3 0xf3ca88341c085900eea499f222860858f8c4af5bbb6187dbcdc37ece5560d50617fc7489fb256c2230c71cddf827c7b895750ce54cf3defb538349fd337bd1,ze 2 2 3 0x17ea199a02e183ae7a]
def K8:=[ze 2 32 3 0xb1832d2a4a919c820de97028debe2d2932c15e4b65dca928ded1f40343bcf20e81b5954dcc1eb7df2ab63a7d4365b79d0b55f01201fa063da5a5436003bf1ba8b994bc28b0870af9ca6ffbb,ze 2 33 3 0x328284608bf716dd0eed51d36f106830868b48a8bf9a82f5fef02913f957555cafb12e970689596ec29b86028201fa7b2a03510164d56851cc606d3f3343d84bba5d6d90f5b4a3571593d6e751574]
def K9:=[ze 2 39 3 0x7fa79e5dfced8a0375ec326b5fd1b59e2d79742f829eaccb25b1786b0df97f6cc589e02b2c0e497707e8a3d0f419b57c7531c8e9ab112f1a1e648de0e94b1f8c666b5d804065fa9ba6d95318b91878d14786dd8c4cbc9af7e38bcd18ac9c]
def qa:=[ze 2 3 3 0xa3c41e76b416e8ecb0f6d,ze 2 4 3 0x39476d6549eaa72b3b693fc66,ze 2 5 3 0x6ddbfbaf56a79719c9353d2163e2,ze 2 6 3 0xdd210dd4b338350acad0971ef05d8de5]
def qb:=[ze 2 7 3 0x91f0791268734826829a11d1cc6c1f10b726,ze 2 8 3 0x8d5f5d5d3e46fb37526f30a9663e2b9a686b8d5d,ze 2 9 3 0x47b1a736359428047fa2500be53e42066162b8b2fd72]
def zcT:=K3++K4++K5++K6++K7++K8++K9++qa++qb
def zap:=zb 15 1 0x2e7873bddd37ea17d1ae2c87158806f575fbeeefe3a49b15c8038ba806388ccfd38ea80f9b7e8ecd17c53a67656a31c4e4997332b210a41e021b4d82a9623bffad4305028393030c6d91867ef38f7ca9aff041a8815f2f29b36e0d3b88b727e25977f5cd428b700d425050ec92e35377fa85a595bed0c15846297374e87c570b70e53
def zaq:=zb 27 1 0x1695ee43f32ceb8b8e44e4d9f55e44c07acde017ef1e207541a3b7f58aca86f2629aaf142debf864ae48d1df6a4e6d647d5d5f5a28a90d508f0402d18f3bf6b8d85eb370c559c63b45bced1a52d4343565d8576bd84aa4032f0c2c2e6d4ffa837109351aa929d598532d42181f260cb061e0eb43f0921f3e25aa955d8cebeaf5e908618a3fd3dbad80ed2d7
def zar:=zb 39 1 0x149d44e3651d11daaecf6f75e896e09d0013ee0235abd96829604955e7cee359f5c2075d01b0f19afade9dd19132ccb4f381dd2abd289f9b81131b1b782df431c17cf8224ec18f30985c2b919001053c6b29f487e1f0de7b4d9cfeab10f9c9d71fbd087afc076a5587862c00f50ac069bcd3b00993ad422d38fc735a73c2e150edc5fe427
def zas:=zb 51 1 0x2668dba83165f686670b63692d8df1e60c64e1ae0d3236a23d680f472e22532d66acfb301b5ea9e86ae03c74a5d3ce5dc154712d827e3d5e775b9e4e69f61cf588ee205fda507fe9b7009a48fcba5585f35f3589c5b4edc21b4afed37a459bd317c50ab
def zat:=zb 63 1 0x2fd7d9e5b665d6897fe0c1b7463e74f5f1edcfbe4685d8871d0d8165c3c8a47e7ba6f9c897168f4faa615a3879fd561da908b39c4139b49a5592913f97566312531abf35a5ee63e0a44e86596b326fe2cbb00777f6906a80b3b9d04d0015726e09d394c9c131c02ed084f75
def zau:=zb 75 1 0x128192b04a93b9f53d9e09b735334ea745781e8a2f621a27eddf0ee5de2ceadbbe6316ec0ff1e23006271c23e0eee6f285759a7e7d1f901bb3ab7f7d89640f031256c1393e6615bc7e29864155a8087933058d6ac741c2a88aff1
def zav:=zb 87 1 0x1353012f8c023e4c12008b6225789009f07fbcd6f604930d37024744c463d1509e9f32a23007030e64fe818c0ea2376a1a4933005895ef49ce30af
def zaw:=zb 99 1 0x26ced24abf6c3261c3ddbee3a09d847f4581993536155b9926d9c7333cab0cde37693aad82113160ca4729c3cf2d2708551339a7b83007ff09d6763d8cc05786dafba86b
def zax:=zb 111 1 0x46d9603168f24ca56cbba81a4bfcd0b6cdc0b12b8da75a4c9df7e680849f38fd9d8f0e13ab96181916fdca94b3099706e272280e8203f8b
def zay:=zb 123 1 0xee309f12f0ef148843cb52f2573d6d7c79b552084f0cd9123ce0bd7487e02749b38776fa8567da17c3e312572e4e0314ed73
def qc:=zb 135 1 0xc2c412ffd39ab6943fd90d66fa5abc42aeb2839a68c74e1bad41e0aba05a3438850450f953ed669522827200fa0b967153dd725
def qd:=zb 147 2 0x55d32794fdd332ca3b2b4378cfa6c91470c76b6d04e01dfdcd1737471d560261ec316a853b19f90498119ad480e04fea652b6da6a4a06d5b3dbf5f3a49abad822620e75ad16305eaf58e81e316f2473d
def qe:=zb 171 2 0x1d7913a44a29f4d6ccd90f35693c171f792eec1f2e9537c693d5895136ca87561e63dfcfc8555fa62c4b4cfed043115cbdc640f56c508586b064165b3b04766bb80ccb
def qf:=zb 195 2 0x83dc71c11e1fa611a4df2d13be93579fca9625daa23b418c9e359e4cfd0f5430fcbf6ef72ee34c0f59625033aa16385fedb8d4a51f488d33186dd688e775a93c9ff
def qg:=zb 219 3 0x2b08b5550c0a7c4a0d08bd496f81fb94198e879a0cfc58c5fa1d16cf5d3aacaf89619b2673285b25bcc21fa119dc961654c28dc8ea3432170e250a67e8f55111ce9533c1d75b5109e2ebfd4e0b462bfa84476f55e11b24d
def qh:=zb 255 4 0x2130fbe9354bdc7594ad38e88896b0366ffd33779cb027c1157e7a9533de8ffb7dad1e7b2b05fb5d2b7a3d48c86bf8dfb8624a52f656cb37d3d0ca5c6a54043d3d93bae7f6b0910cf42bd72066bb8d5ce5e5
def qi:=zb 303 5 0x8482c4e4961096bf3d3f153d24d7a4d8c615fc287779def4e41c618c2a6ab56438ef0bbe4f7e15ac054b0b72d0b6c03d9d0003537458c6fe8551f98f5b8f35c2a8a37d5166b870cf5d4283c66702edeb
def qj:=zb 363 10 0x40a84b3e5b4715191c5f73090ca84ebd8ec87affabadadec5a237ad5ebf02ea4f9f5d92e1c9c67ae17e48f3531272b7d04263846899a068d6c8e1f99ee6e6a4d0db966d11cb3
def zcU:=zap++zaq++zar++zas++zat++zau++zav++zaw++zax++zay++qc++qd++qe++qf++qg++qh++qi++qj
def qk:=[ze 2 0 4 0x20bab115a5da633d]
def ql:=[ze 2 10 4 0x62b1532aaf80ddb156fa2f8f0672002aad2f5d9d354741c3017e5,ze 2 11 4 0x3c316de462bc443ace82059246d2fe953a2184fcc4ac1e57863c61b921,ze 2 12 4 0x810930fea33969cd1f808e4da88954448e63c2f7135e911c80e4f9261a92f9,ze 2 13 4 0x3199d89ad7d765e2d497ba1c586d5e7c8c0ee81f6582363599580e1aa2a41e641cb]
def qm:=[ze 2 14 4 0x3d0babce1807640b5c6d5f669e629aee288f779ed8e1f0ac51c78f3edb990229d70b947,ze 2 15 4 0x27b09f1515f56ff874ff190c0b99b9633cc53a8f3455ce2b5316c522880e011710b821db9ba7,ze 2 16 4 0xadf287b11e93f0e713318daf2a3c3c6d19f5d4f04d6e2ba5e75834fa55f344eb27b094b6e8d4b0c6,ze 2 17 4 0x200eec9481f31d25d426676762373540182b7e6c9408e9219b933f855a65256fe1f40980eee73905d1c5a]
def qn:=[ze 2 18 4 0x3e2ec4e7a8870f315a1a9f97abb2dc76d2e777d705f79d0bde2b58d8059f313c450ebccef1f4a5d9ce4815042,ze 2 19 4 0x82bd6183e47adb1a91f4ad3851d812fe117559464f1861967ce4a0f29b583da1d60a98e08b572175ff6274f2176880,ze 2 1 4 0x4fdb4733048dde431d2,ze 2 20 4 0x5175a2bb0574e2cc5a6e346d345aab9a1b680e94ba00f2f7ba78fdce0fdeb31f63f64881de959a9ad6762ed23a66f008a05]
def qo:=[ze 2 22 4 0x21e458d279ae0ce5955c84ba87876dcd3120baf79a8f0757a9bf95f656552d140120cc7e2750c1b0781a239f70f37115300409dcf9d74,ze 2 25 4 0xa6e782e7e21edb04ac2ceab52c8254d8ec564c28d5d89a3b9c775f3a509c01d432a7ff7ff1dc6137745ec5f4051f85927ffd27e50425a5ce1b625ea1d5d]
def qq:=[ze 2 26 4 0xaf0885091f3005adcc1dda5f5d39c08819c54d692808a03dd8112d2b39bb6771d6aefaff3a149104c583985f90c2e370fc6cf185cf943f0cafbbbcbb300613e6,ze 2 2 4 0x14cc24cb8698b3a05543eea]
def qr:=[ze 2 31 4 0x106ea63dc8d69c43474d82cd766beb15f1c84da9f2216508966b06abe88bc35a9bb9a1299c4a8b30abede919bdd00673429254c05b4c322c819ed127b5ea4556ff7d6d9c98297dc3f07d1dc866,ze 2 32 4 0x1460108bb463bb78f2f686a7b03da12dec943dd94b7396dc018dbe5edf636c572fa4df3ae832f634a3931c4eb12ca355077635aec88128bf48aefe8074ac8e87e55d482dddd3e1a36740799e29c0351]
def qt:=[ze 2 38 4 0x4b0a3cb23fe99d013c1128d23e47a598c222794c0e7b008e504cb3636c98866ba972a45d8372eed9b1e399e1605ccc8aa507a2f308ad20df7d88ca33120eb3fa5d5e7db29d98fd0557e78f34e843d328ee99de47f316ec7fd26ce081d0e9f9]
def qu:=[ze 2 3 4 0x3e5a64b587d18b9774d66ba126,ze 2 4 4 0x22395bf24c5c1e21eb8fc07b996d72,ze 2 5 4 0x1e6f79089c31ed46d401c367b801797c2,ze 2 6 4 0x15e0e0725c8f73e979567c9f6b1beb911f355e]
def qv:=[ze 2 9 4 0xb9a529e0d94a6ffd14824265f3efa6c4eb85ebeef0a2e725b]
def zcV:=qk++ql++qm++qn++qo++qq++qr++qt++qu++qv
def zaz:=zb 4 1 0xd61eb32f4fba1
def zaA:=zb 16 1 0x20d92ddd86fba12f64ec161793dbfebb6b4288bc798e996263970ee44bf4f43f4867aace57fa044332cf5d8a5403f694e6b97f0079818ba9b066f06b46ed7eda1150940e97d16579a8f32f1ae5a46de6e49a5818967db3829d5d5ca74be9da076c3e70f8796c80b43ec5be11c2a19cc49b521fad95ec1
def zaB:=zb 28 1 0x81d98650a37ac546269d3c7ecbf0c7796da0e312136c49ac781fa145ecdd1e8636c28b4b0e1e5d8927ca581866667f8b7c6e85e87871656778fdc0878cfca7f72936bfe845c27b065238eb1ef3e68c60484a6780f
def zaC:=zb 40 1 0x1c8a5d68847ffc183729872785853e02573f1e227f082c4572df9b0a647515a35b7521b7c20ac50d08a112645f1ed705338e2a96725a1db0a80ef03b86ce000c43f21228699835536bee2e743d2d7bb5f1
def zaD:=zb 52 1 0xb63bf1a74612bca38f5a55efa73a5864394bc4baa3d4025ab8831ae167507e6ea7862266a1d84d5d9ef69dd7e0abb7ba0a79ed539c20b318734e877844f5d3125251d2e7e4003d381f8f3681869
def zaE:=zb 64 1 0x133dc09b4d05465cbf0ef7ba669d29141be1df4f24089c18af09cd2b33e5ddca1073004dca91a15b0453925
def zaF:=zb 76 2 0x7a36f943be8cfdefb10a27ba0aceb2fc011844eeb4788e0e5e932f066b0fb976dc58f73af14e9c7d1e1b94d74092f821b154ea41abb27dd0b0041849ec49398b5f1bd416545245e9ab7c00c6d209e99db7
def zaG:=zb 100 7 0x120db7bc5b0622260a4fdb8328570c32b694b96aae948c8c3d3d830ae14a0baedba1000462b95e9f5766bcadf83010c59bbe7f1686938b87ce5c48564b5f41f3c919ec402c8852dab8b2105637e7daffb98b360eee174845ac4385766d79
def zaH:=zb 184 12 0xaa40fdf86e7d12922df12b524ee842c1864d023fd410ab6e965ea051870d911e0e13072abaee81
def zcW:=zaz++zaA++zaB++zaC++zaD++zaE++zaF++zaG++zaH
def qw:=[ze 2 0 6 0x2da8ebd6dd686810ac36df9ef,ze 2 11 6 0x1dde6d4e5539d09d25c1e6cba0d5c918f9b6df6fbfad04e4b7ca6cec3cca994c120716,ze 2 12 6 0x3bf70234577852ec076573fd61615dd7129b12d241647776cb54fae08ab80f5ec044375c2d,ze 2 13 6 0x2541c0aed71b10de3c317a99fe6eb258cc0679af96c36e78fe3020189b805f20d67a848b77cb521]
def qx:=[ze 2 15 6 0x26901d6b90235fd6c2d6b83fd483cbef2ba4984cefde88ac402b048aacde9befc0d1dbcb7f5d11e06ed14cc1,ze 2 16 6 0x1d30c9b8f441eece17ec2d0799c5d5a2bbc623688a7f8638020b45d0d64e0ba87f0be2a8826c13fcf24d8e02b2a6a,ze 2 17 6 0xfd8ded1d6f37c92bb2490c5ddc5c92ddbed22785236b4e6a8569065d8ba265fc027153f8e29561e979fe788cce2dd7de2,ze 2 18 6 0x5cecee92b275fcbf0245ee4c235f14dcc3a6dda2404f66ebb44f39549f72df48763231180c08385dc6536e50b02c83399ec2f5]
def qy:=[ze 2 20 6 0x2cd38617ba944903fb5dff0bfb13ecacd4c555027f02a5899afcdd3271cc29bfb12362c4c4cf4c2dfcc972c10c19aec1bd5cf34cb4946f72,ze 2 23 6 0x159b5a9d7c6a181c036fb3563ed0d6e3318cba9cb7fa93a4717807bcda76d98d4e2a8e82fc763d3bd4eccabe1bc19267d8b628f04ac245be8ad93823c0bcd64]
def qz:=[ze 2 24 6 0xab9835234c8b8f13b36d86768e11ba1fc089ea0295e957f1bc5822e0d9d2b03ab3e9e3424ca9e3efc2b9d4dcc46a32c0694c512e715f0710bb16347a141f3df8a81,ze 2 29 6 0x1396c7246b7a6baae4844b04e0845c1c53d1896e4cf8df7c52bd890e49c30a94092a3bff00bb26aa72dc19297facba314a45e812c259d306f6f97a3ea7a6608b1ddb56a8f16fa41b9273a48046715,ze 2 2 6 0xda5d05a13e304c59c841c4b4817e28bf]
def qA:=[ze 2 30 6 0x459c7a3b628370e814da8e69dd5a80fedb0b94f5d55a37ad498b1ff09611e0e87e79943d53c22a0a2d063ea945361946e3959dc64635c5ab5b06c1c38d89b8469ce841a7acde4dcbbd85b904b5e742b21a]
def qB:=[ze 2 36 6 0xee5d579ffd6c2a4ffb9730b65fad0c5f163f878bbc4d4e9a5ec6a4a0ed8d69a59db4f9bdef1d42a5a1c9e46e605de2ffab245e38f2c6191a88e594ca56ed8106b463639aaccd3762cfd6f2bab634a55286847f58d6dc3146be7fd0c42c7075c90]
def qC:=[ze 2 3 6 0x160a63037e1f9ea98686fe15894a438ec0eb,ze 2 4 6 0x7f65a6cb1bb5b51b08f3794d47680aaddd088b39,ze 2 6 6 0x2c7ec96620f5946a82893ba75e583bd8ea7c770da22ece70,ze 2 9 6 0x554048a683be692956707279cfd7a756d426eb08360f5c2a7a67037c6617d]
def zcX:=qw++qx++qy++qz++qA++qB++qC
def zaI:=zb 6 1 0xc2cdeb903ddb79b2c0dedbf591c74c41bafc0ad039f38ca655b5026358b0390d9d2b
def zaJ:=zb 18 1 0x1028f81a248ab6128000efa8fb6791c78841d4744ad55f6cd9b7eb63aa06672fd3c18a84568d1c80b29d4f6dd746c28267563360fb6e17a99d4307f235c9d9d2a983d36b593c830ad212b92b933302f87c67c6a442667067ac61653fb044fbe3040b43e26f15c1
def zaK:=zb 30 1 0x3d7999e8eb1e8d9e258812d193662aa6a2dc05fbdbaade6c9497722268c25c5871e4e5ee1dfc7cac73e4bfc87422afd764e9ea06ee5df57d9fe8d08e8a4045effd9299c0089e757694ae550725
def zaL:=zb 42 1 0xaf7ae7c06a30e4ffa09ddc877d83fe7d44d9e267ac9e50303717e91c5b4b7b8777b493a657c029a85e6d43ebd6ab72507703973d
def zaM:=zb 54 2 0x10f3c45de3a5c381c9617640a2f664736f6ab273d960366370e9a29161147a2f24b80075f17d4d241171599e288ab8cc60d017396bb547b65fb6b59589d6ec20181e38c99a749e7d78b8c8a0122417
def zaN:=zb 78 4 0x2294483d98ae49f3753152a72204b751a23bbaa8d5849b0f67d6e518cc6d6e8a188a14f4e1a9b094a23cb15b30d0bf6ed0caef27fc5
def zcY:=zaI++zaJ++zaK++zaL++zaM++zaN
def qD:=[ze 2 0 8 0x32409169e6e1635f461cff2baa71657d98d,ze 2 15 8 0x21efc3ea090ab74866806ba0ab5577c626ef48ef937eadd70bd6c19a61c56b20038d62dc8bfffefab0dd8f743d117242b80b8]
def qE:=[ze 2 16 8 0xed4d789835d2e4fd986564aed385776bb7905412f8b571baa2e33d48a20973e2cc561c81e6d981e669c57fe94adbc4ffd2bd24831,ze 2 18 8 0x2aa4a19d0758b0bcace5559b3543eef0768bdca974055b30c5b69fcb74d81d4d0eb6ac05c7c17820f23a27b5241c7b5b50e907b40d2e32b0bb9]
def qF:=[ze 2 21 8 0x3a51357fc300503c117d9dceaa63fc0d173abf4a7fab914dff8f6673c042425195e39859de47818ef0bc325391cfa6419ab9767401c483a6b82103ee8b5253bab7,ze 2 22 8 0x19ee5fd65bbcecf6897460253fa2424873a8feecb41779ca2c10da6cfa8af68c6631d406bf376d4f4833a5ee1724628327cde3819f057f3d4c3f3d36450a8d19c1b44df]
def qG:=[ze 2 27 8 0x831527806b2e6b49a2acc5204df614b9a7db323f2921024636c20a87a9fca44ddcc0f85a6603ad8edfcc1946dcbddb08dc50b897fc655b04bc4ba932caf93d41228093eed8279025eb01d5d01cea3a0,ze 2 28 8 0xd33837b31191d0e312b247295a4ca20a449c85a8703c5b274fc438f1ffcd111aba3fa8fa00aa7ffda14946e1cfbf2cef740837b24cd0de25f5ceb33cfb52bc8cc33e4ed4e5b9d8032e2c2116fb9dc3df7d3d3,ze 2 2 8 0x36843949627c88f000e33fede76220c261ccd974e11]
def qH:=[ze 2 34 8 0x50a1e2756287b617fba59116fb5cf4a91b536ca644577536f68ba4f8321db16e53e1fcd3843af29314c403aecd5d5198a9614d9fe098a62549580318c45870b6c44a75e4ed0865ea076f6571adbdf8d941b33611a588a9c188904c2eb373afb2c4dad]
def qI:=[ze 2 3 8 0x327320af00f4afb5c1059f29a135cb74738df286afe9168]
def zcZ:=qD++qE++qF++qG++qH++qI
def zaO:=zb 8 1 0x30c8cbecddfb269e2fc9cb4a511f02cc516b5ec57e1b84ce81180597edc48a76e6579baf4ff917fd3ed86269a5a942b1d9f2804b4a50afc3eeeffe1aa48df05fddbab16c37035f83c7
def zaP:=zb 20 1 0x1fb3777764e69df8c8a1f228c8a263c683b346084becd461b399989280ddafcf4a3f288683e28efe7e35ae0810021a16737169b6d3a82cb0eac0f15a1ce4da6738d40d19e64cdc30f89a35f8b2470857016c50e8062b59fd0cd2a3d1dc5714dae6e8605ff9d4f5736ad606fc170f63fab19591ae6c9d46f6244559446334d6f35172a85af
def zaQ:=zb 32 1 0x196618d5387f3043ed0168a5300e328b42d79af76795c8468a6742080ac165cbc9282de4470183c0234f1d784af4240fccb2807de75aed5a3589ac5e74edf74537654be3d0001f002074d4198c05ed99bdb9e90be68130bb824c8d59e9544eb3cc073abbd2d7241b3f2b642fa3285440f3aaf92c03087
def zaR:=zb 44 1 0x1a4b14426d4de7b33ce974c842d8f1f01637d7e50a8763550bc452067f12cd954c9b82a917e265d7893d571fb381ba22ef8a3c4602c1973275a0d6389d82abe9a5ac296975930ce5d5a3793
def zaS:=zb 56 1 0x46ddbce45d1afa2b8ea36f6f4706338a5094deddcc1f608dc1e9c9b22d1666f31ac6a41a065c9a8209ea87809eee218c1ceaab932e73ffa7eb4089b5d005f2551d57aa7c94712865e6e2d905fe4eebab831431f
def zaT:=zb 68 1 0x664e6144f64bf2937f43cad018fdb7bfb49adc43cd89deb4a094ba36dd236b8f91dc3d202e618b56b6aa6a3180593f0eb7287a1785ee24aa3b900f2704c016bb07f29b2f7c501133d0e13e2da9a8e6f68f2827dca7a8a9d0232fb828029f9e05
def zaU:=zb 80 1 0x1c5b008fadd9fd96b091de95746fe8e5b29c8fb3432a4310dd556254c426c74316d60e1d1e55f5552fba6a56ffbbbf8ca73a6309deb0f60f42444f6d71993c035789f069fb11155dbfda39cff6a3fa422f7cbbe72e7
def zaV:=zb 92 1 0x17a9e8eecdfe6d11f15cc8f5db3f613c3d5dad2dc1b1b021c50ca142259fab50832f5bb1350de12926e8a021e6e29b014395593c36f486b4772ae7ac6c30b5d69e3f35f6e61f7cb67f47bed1
def zaW:=zb 104 1 0x27ae73ff5651af684ed17338ecf0a34a55b740009fa3bfff8f86cc1c2abb10a5ce1daab2b57cfa4d7f9c8eabd98809b1a90c2d0603f2c772bc8bd2eb849d1
def zaX:=zb 116 1 0xa82b7ff64f68b803a7fda41b83b84ada8914cbd22c0f4006c931925c2276a76db0a978ff464fc3142746e42b8e5b80840dbdc13068e0ff6505016b81
def qJ:=zb 128 2 0x4205c228b7b3e7eaa29bff6a157e3633aaa2b554f91ea4b63a43cebe51f301897855e91f2f7d3e8376c508d67d164e305432558adb23c6e1d4adf34b422bfafc89b550bf9e29e45fa825591f20e5852befcc8e9
def qK:=zb 152 2 0x1ca159e6af40703d1a086872f0cad762cba31e382b25b18f1c04bea5f6e833fe4035371d0260360e6063625428a796bd181f1acee8140f2057f51c768c1c0bf37c379
def qL:=zb 176 4 0x553b581ae58b710fd4cfda1a6911662ca7e19bdfca03d447adac815ee8c3bf702be84f70e92459b85156d43d47309bb84204a3520b5355198774f7b63d7ea20c57bf246677
def qM:=zb 224 11 0x1056c57e1cb9d5ad7bcbd86e6e58bf230fdc6d2b00e32a46cdc7cac9805df68c56fbbc0b6c1b576dc19295160992b7ebd452661482375ce126f7913bb0e6cc0e1daee8cd8f39d60de5b587181a2d82a89d5e1277b61f4d2cc1c0bcf9ca2d4ad4521b5cd
def qN:=zb 368 1 0x818c8b2bf
def zc0:=zaO++zaP++zaQ++zaR++zaS++zaT++zaU++zaV++zaW++zaX++qJ++qK++qL++qM++qN
def qO:=[ze 2 25 10 0x29d381c52ddca2efa08c649b20e3475755d32a04463f057435c369f00e206e80dbaf81e38a0bcec15c15c228817838e2320df199b7092ada65ffbadc672e4583e1064a777e0aab48ff0780d43b4e30947b94]
def kx:=[ze 2 26 10 0x4bcfdfc6de42162e75957f1c8fbde0a300e0278abceb61a9289973b850e556ada49eed9a98d3390d400603fea0ceaec5ea16c28bc05b1f1dd146a100facf7946ad4148b04570eb73005b44f414df16f71c5ddaebe]
def ky:=[ze 2 2 10 0x447843b2d6f6b5790d9e363d62063522409022d29fb1bad80bb6d1]
def kz:=[ze 2 32 10 0xe1fdf96976ff32dcd26639c1a13a87a6e4390073a9a242e517ada6f43cfcc15a4fd2d4ca757ffab8f5fca5390342c1a60d8d4c96b293fb0d7c3c04c5e47646764dc934e4f9e7e044d1ee48bfb5ce5c461e516f18121c78dd062812b4ee0685a03bed2cf4]
def kA:=[ze 2 3 10 0x555ff19feee6ae685374d2c6d36799e4d1c3260669ee8fd2f4c7c78329]
def zaY:=qO++kx++ky++kz++kA
def qP:=zb 10 1 0x6d2186ab8f6f632027be638b5341ca8342f3cf0aeef3b3ace48103d3111c9c5d86b881f4eaf78759d25a4f11684212a5721d582d98499c1891935dacfc4ef6a8984e54aebf5d54ba0431c4a09781f33
def qQ:=zb 22 1 0x9d1416ec4a9e1a7744fd711870bb2ae8e00116d6b46dc7018601ccb8f1139019a587e078c1afb356bceb0acb42412b68e5b622eaa79378fb396dd3b0e0a4d51087fc9ef7564589bd8a47c193d9fc4e8d6267a501504e067754f7805bbfce004a48eb48cef1490318c1127f
def qR:=zb 34 1 0x102bf2df0d762315a3e0fe2fbc4dbb5956227e13a43fc57abedb13ab97d762f15c934b3303dc2ea045cb2afe88c596ceeb0c020dfd374cee70a39b8976864f
def qS:=zb 46 1 0x19efff4f27d629587a1fd964abaedf66d323915cd20327c35151beed5200f7c5daae5022831aef1bd71c39a384ea9740b3e9d88748bf
def qT:=zb 58 2 0x142e4bcdbfccdab42a2531876a6b7052a36343f1c25699538500476fb94935403ff8af7d643bc17a531c5f228566100fd842bcfaad65cc3daef1f034708b3e937b4a880529b3a28c24eedf
def qU:=zb 82 5 0x246852d0d3318106e9540c12aeb5c387f1cfb2d5e10ac34fc7cbf4c6746e204f36d7de9f04256e1f3215651d7caf4930f0192097709dc1c9c44e7dcaa2a72e956915566c927e3d3dc7135560ab802e58f702c32c85d587
def qV:=zb 142 5 0x755ba9ca12780847f500678ec594f596cd1a3ff645fc9b5548a8b21c91179c93a1ceea826d6cc83
def zaZ:=qP++qQ++qR++qS++qT++qU++qV
def znF:PL (zr zj3):=⟨by decide +kernel⟩
def znG:PL (zr zj4):=⟨by decide +kernel⟩
def znH:PL (zr zj5):=⟨by decide +kernel⟩
def znI:PL (zr zj6):=⟨by decide +kernel⟩
def znJ:PL (zr zj7):=⟨by decide +kernel⟩
def znK:PL (zr zj8):=⟨by decide +kernel⟩
def znL:PL (zr zj9):=⟨by decide +kernel⟩
def znM:PL (zr zka):=⟨by decide +kernel⟩
def znN:PL (zr zkb):=⟨by decide +kernel⟩
def znO:PL (zr zkc):=⟨by decide +kernel⟩
def znP:PL (zr zkd):=⟨by decide +kernel⟩
def znQ:PL (zr zke):=⟨by decide +kernel⟩
def znR:PL (zr zkf):=⟨by decide +kernel⟩
def znS:PL (zr zkg):=⟨by decide +kernel⟩
def znT:PL (zr zkh):=⟨by decide +kernel⟩
def znU:PL (zr zki):=⟨by decide +kernel⟩
def znV:PL (zr zkj):=⟨by decide +kernel⟩
def znW:PL (zr zkk):=⟨by decide +kernel⟩
def znX:PL (zr zkl):=⟨by decide +kernel⟩
def znY:PL (zr zkm):=⟨by decide +kernel⟩
def znZ:PL (zr zkn):=⟨by decide +kernel⟩
def zn0:PL (zr zko):=⟨by decide +kernel⟩
def zn1:PL (zr zkp):=⟨by decide +kernel⟩
def zn2:PL (zr zkq):=⟨by decide +kernel⟩
def zn3:PL (zr zkr):=⟨by decide +kernel⟩
def zn4:PL (zr zks):=⟨by decide +kernel⟩
def zn5:PL (zr zkt):=⟨by decide +kernel⟩
def zn6:PL (zr zku):=⟨by decide +kernel⟩
def zn7:PL (zr zkv):=⟨by decide +kernel⟩
def zn8:PL (zr zkw):=⟨by decide +kernel⟩
def zmq:PL (zr zcM):=⟨by decide +kernel⟩
def zmr:PL (zr zcN):=⟨by decide +kernel⟩
def zms:PL (zr zcO):=⟨by decide +kernel⟩
def zmt:PL (zr zcP):=⟨by decide +kernel⟩
def zmu:PL (zr zcQ):=⟨by decide +kernel⟩
def kC:PL (Z0=true):=⟨by decide +kernel⟩
def Z4:PL (ZP=true):=⟨by decide +kernel⟩
def zgp:PL (zq KS):=⟨by decide +kernel⟩
def zgq:PL (zq KT):=⟨by decide +kernel⟩
def zgr:PL (zq KU):=⟨by decide +kernel⟩
def zgs:PL (zq KV):=⟨by decide +kernel⟩
def zgt:PL (zq KW):=⟨by decide +kernel⟩
def zgu:PL (zq KX):=⟨by decide +kernel⟩
def zgv:PL (zq KY):=⟨by decide +kernel⟩
def zgw:PL (zq KZ):=⟨by decide +kernel⟩
def zgx:PL (zq K0):=⟨by decide +kernel⟩
def zgy:PL (zq K1):=⟨by decide +kernel⟩
def zgz:PL (zq K2):=⟨by decide +kernel⟩
def zkx:PL (zg zag):=⟨by decide +kernel⟩
def zky:PL (zg zah):=⟨by decide +kernel⟩
def zkz:PL (zg zai):=⟨by decide +kernel⟩
def zkA:PL (zg zaj):=⟨by decide +kernel⟩
def zkB:PL (zg zak):=⟨by decide +kernel⟩
def zkC:PL (zg zal):=⟨by decide +kernel⟩
def zkD:PL (zg zam):=⟨by decide +kernel⟩
def zkE:PL (zg zan):=⟨by decide +kernel⟩
def zkF:PL (zg zao):=⟨by decide +kernel⟩
def zgA:PL (zc 1 0 40 zab zcS zcR=true):=⟨by decide +kernel⟩
def zgB:PL (zc 1 40 38 zab [] []=true):=⟨by decide +kernel⟩
def zgC:PL (zq K3):=⟨by decide +kernel⟩
def zgD:PL (zq K4):=⟨by decide +kernel⟩
def zgE:PL (zq K5):=⟨by decide +kernel⟩
def zgF:PL (zq K6):=⟨by decide +kernel⟩
def zgG:PL (zq K7):=⟨by decide +kernel⟩
def zgH:PL (zq K8):=⟨by decide +kernel⟩
def zgI:PL (zq K9):=⟨by decide +kernel⟩
def zgJ:PL (zq qa):=⟨by decide +kernel⟩
def zgK:PL (zq qb):=⟨by decide +kernel⟩
def zkG:PL (zg zap):=⟨by decide +kernel⟩
def zkH:PL (zg zaq):=⟨by decide +kernel⟩
def zkI:PL (zg zar):=⟨by decide +kernel⟩
def zkJ:PL (zg zas):=⟨by decide +kernel⟩
def zkK:PL (zg zat):=⟨by decide +kernel⟩
def zkL:PL (zg zau):=⟨by decide +kernel⟩
def zkM:PL (zg zav):=⟨by decide +kernel⟩
def zkN:PL (zg zaw):=⟨by decide +kernel⟩
def zkO:PL (zg zax):=⟨by decide +kernel⟩
def zkP:PL (zg zay):=⟨by decide +kernel⟩
def zgL:PL (zg qc):=⟨by decide +kernel⟩
def zgM:PL (zg qd):=⟨by decide +kernel⟩
def zgN:PL (zg qe):=⟨by decide +kernel⟩
def zgO:PL (zg qf):=⟨by decide +kernel⟩
def zgP:PL (zg qg):=⟨by decide +kernel⟩
def zgQ:PL (zg qh):=⟨by decide +kernel⟩
def zgR:PL (zg qi):=⟨by decide +kernel⟩
def zgS:PL (zg qj):=⟨by decide +kernel⟩
def zgT:PL (zc 3 0 40 zac zcU zcT=true):=⟨by decide +kernel⟩
def zgU:PL (zc 3 40 38 zac [] []=true):=⟨by decide +kernel⟩
def zgV:PL (zq qk):=⟨by decide +kernel⟩
def zgW:PL (zq ql):=⟨by decide +kernel⟩
def zgX:PL (zq qm):=⟨by decide +kernel⟩
def zgY:PL (zq qn):=⟨by decide +kernel⟩
def zgZ:PL (zq qo):=⟨by decide +kernel⟩
def zg0:PL (zq qq):=⟨by decide +kernel⟩
def zg1:PL (zq qr):=⟨by decide +kernel⟩
def zg2:PL (zq qt):=⟨by decide +kernel⟩
def zg3:PL (zq qu):=⟨by decide +kernel⟩
def zg4:PL (zq qv):=⟨by decide +kernel⟩
def zkQ:PL (zg zaz):=⟨by decide +kernel⟩
def zkR:PL (zg zaA):=⟨by decide +kernel⟩
def zkS:PL (zg zaB):=⟨by decide +kernel⟩
def zkT:PL (zg zaC):=⟨by decide +kernel⟩
def zkU:PL (zg zaD):=⟨by decide +kernel⟩
def zkV:PL (zg zaE):=⟨by decide +kernel⟩
def zkW:PL (zg zaF):=⟨by decide +kernel⟩
def zkX:PL (zg zaG):=⟨by decide +kernel⟩
def zkY:PL (zg zaH):=⟨by decide +kernel⟩
def zg5:PL (zc 4 0 40 zad zcW zcV=true):=⟨by decide +kernel⟩
def zg6:PL (zc 4 40 38 zad [] []=true):=⟨by decide +kernel⟩
def zg7:PL (zq qw):=⟨by decide +kernel⟩
def zg8:PL (zq qx):=⟨by decide +kernel⟩
def zg9:PL (zq qy):=⟨by decide +kernel⟩
def zha:PL (zq qz):=⟨by decide +kernel⟩
def zhb:PL (zq qA):=⟨by decide +kernel⟩
def zhc:PL (zq qB):=⟨by decide +kernel⟩
def zhd:PL (zq qC):=⟨by decide +kernel⟩
def zkZ:PL (zg zaI):=⟨by decide +kernel⟩
def zk0:PL (zg zaJ):=⟨by decide +kernel⟩
def zk1:PL (zg zaK):=⟨by decide +kernel⟩
def zk2:PL (zg zaL):=⟨by decide +kernel⟩
def zk3:PL (zg zaM):=⟨by decide +kernel⟩
def zk4:PL (zg zaN):=⟨by decide +kernel⟩
def zhe:PL (zc 6 0 40 zae zcY zcX=true):=⟨by decide +kernel⟩
def zhf:PL (zc 6 40 38 zae [] []=true):=⟨by decide +kernel⟩
def zhg:PL (zq qD):=⟨by decide +kernel⟩
def zhh:PL (zq qE):=⟨by decide +kernel⟩
def zhi:PL (zq qF):=⟨by decide +kernel⟩
def zhj:PL (zq qG):=⟨by decide +kernel⟩
def zhk:PL (zq qH):=⟨by decide +kernel⟩
def zhl:PL (zq qI):=⟨by decide +kernel⟩
def zk5:PL (zg zaO):=⟨by decide +kernel⟩
def zk6:PL (zg zaP):=⟨by decide +kernel⟩
def zk7:PL (zg zaQ):=⟨by decide +kernel⟩
def zk8:PL (zg zaR):=⟨by decide +kernel⟩
def zk9:PL (zg zaS):=⟨by decide +kernel⟩
def zla:PL (zg zaT):=⟨by decide +kernel⟩
def zlb:PL (zg zaU):=⟨by decide +kernel⟩
def zlc:PL (zg zaV):=⟨by decide +kernel⟩
def zld:PL (zg zaW):=⟨by decide +kernel⟩
def zle:PL (zg zaX):=⟨by decide +kernel⟩
def zhm:PL (zg qJ):=⟨by decide +kernel⟩
def zhn:PL (zg qK):=⟨by decide +kernel⟩
def zho:PL (zg qL):=⟨by decide +kernel⟩
def zhp:PL (zg qM):=⟨by decide +kernel⟩
def zhq:PL (zg qN):=⟨by decide +kernel⟩
def zhr:PL (zc 8 0 40 zaf zc0 zcZ=true):=⟨by decide +kernel⟩
def zhs:PL (zc 8 40 38 zaf [] []=true):=⟨by decide +kernel⟩
def zht:PL (zq qO):=⟨by decide +kernel⟩
def zc1:PL (zq kx):=⟨by decide +kernel⟩
def zc2:PL (zq ky):=⟨by decide +kernel⟩
def zc3:PL (zq kz):=⟨by decide +kernel⟩
def zc4:PL (zq kA):=⟨by decide +kernel⟩
def zhu:PL (zg qP):=⟨by decide +kernel⟩
def zhv:PL (zg qQ):=⟨by decide +kernel⟩
def zhw:PL (zg qR):=⟨by decide +kernel⟩
def zhx:PL (zg qS):=⟨by decide +kernel⟩
def zhy:PL (zg qT):=⟨by decide +kernel⟩
def zhz:PL (zg qU):=⟨by decide +kernel⟩
def zhA:PL (zg qV):=⟨by decide +kernel⟩
def zc5:PL (zc 10 0 40 kL zaZ zaY=true):=⟨by decide +kernel⟩
def zc6:PL (zc 10 40 38 kL [] []=true):=⟨by decide +kernel⟩
lemma zlG:zr zoC:=za (za (znF.down) (znG.down)) (znH.down)
lemma zok:zr zoQ:=za (znI.down) (znJ.down)
lemma zlH:zr zoD:=za (za (za (znK.down) (znL.down)) (znM.down)) (znN.down)
lemma zol:zr zoR:=za (za (za (znO.down) (znP.down)) (znQ.down)) (znR.down)
lemma zlI:zr zoE:=za (za (znS.down) (znT.down)) (znU.down)
lemma zom:zr zoS:=za (znV.down) (znW.down)
lemma zlJ:zr zoF:=za (za (znX.down) (znY.down)) (znZ.down)
lemma zon:zr zoT:=za (zn0.down) (zn1.down)
lemma zlK:zr zoG:=za (za (za (za (zn2.down) (zn3.down)) (zn4.down)) (zn5.down)) (zn6.down)
lemma zoo:zr zoU:=za (zn7.down) (zn8.down)
lemma zhB:zr znE:=za (za (zmq.down) (zmr.down)) (zms.down)
lemma zn9:zr zot:=za (zmt.down) (zmu.down)
lemma kf:Z0=true:=kC.down
lemma ZU:ZP=true:=Z4.down
lemma zlk:zq zcR:=za (za (za (za (za (za (za (za (za (za (zgp.down) (zgq.down)) (zgr.down)) (zgs.down)) (zgt.down)) (zgu.down)) (zgv.down)) (zgw.down)) (zgx.down)) (zgy.down)) (zgz.down)
lemma zll:zg zcS:=za (za (za (za (za (za (za (za (zkx.down) (zky.down)) (zkz.down)) (zkA.down)) (zkB.down)) (zkC.down)) (zkD.down)) (zkE.down)) (zkF.down)
lemma zlm:zq zcT:=za (za (za (za (za (za (za (za (zgC.down) (zgD.down)) (zgE.down)) (zgF.down)) (zgG.down)) (zgH.down)) (zgI.down)) (zgJ.down)) (zgK.down)
lemma zln:zg zcU:=za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (za (zkG.down) (zkH.down)) (zkI.down)) (zkJ.down)) (zkK.down)) (zkL.down)) (zkM.down)) (zkN.down)) (zkO.down)) (zkP.down)) (zgL.down)) (zgM.down)) (zgN.down)) (zgO.down)) (zgP.down)) (zgQ.down)) (zgR.down)) (zgS.down)
lemma zlo:zq zcV:=za (za (za (za (za (za (za (za (za (zgV.down) (zgW.down)) (zgX.down)) (zgY.down)) (zgZ.down)) (zg0.down)) (zg1.down)) (zg2.down)) (zg3.down)) (zg4.down)
lemma zlp:zg zcW:=za (za (za (za (za (za (za (za (zkQ.down) (zkR.down)) (zkS.down)) (zkT.down)) (zkU.down)) (zkV.down)) (zkW.down)) (zkX.down)) (zkY.down)
lemma zlq:zq zcX:=za (za (za (za (za (za (zg7.down) (zg8.down)) (zg9.down)) (zha.down)) (zhb.down)) (zhc.down)) (zhd.down)
lemma zlr:zg zcY:=za (za (za (za (za (zkZ.down) (zk0.down)) (zk1.down)) (zk2.down)) (zk3.down)) (zk4.down)
lemma zls:zq zcZ:=za (za (za (za (za (zhg.down) (zhh.down)) (zhi.down)) (zhj.down)) (zhk.down)) (zhl.down)
lemma zlt:zg zc0:=za (za (za (za (za (za (za (za (za (za (za (za (za (za (zk5.down) (zk6.down)) (zk7.down)) (zk8.down)) (zk9.down)) (zla.down)) (zlb.down)) (zlc.down)) (zld.down)) (zle.down)) (zhm.down)) (zhn.down)) (zho.down)) (zhp.down)) (zhq.down)
lemma zik:zq zaY:=za (za (za (za (zht.down) (zc1.down)) (zc2.down)) (zc3.down)) (zc4.down)
lemma zil:zg zaZ:=za (za (za (za (za (za (zhu.down) (zhv.down)) (zhw.down)) (zhx.down)) (zhy.down)) (zhz.down)) (zhA.down)
lemma zmZ:zr zab:=za (za bsH0_d.down zlG) zok
lemma zm0:zr zac:=za (za bsH0_d.down zlH) zol
lemma zm1:zr zad:=za (za bsH0_d.down zlI) zom
lemma zm2:zr zae:=za (za bsH0_d.down zlJ) zon
lemma zm3:zr zaf:=za (za bsH0_d.down zlK) zoo
lemma zlu:zr kL:=za (za bsH0_d.down zhB) zn9
lemma ZE:zU.all zh=true:=BTree.all_ofList (za (za (za (za (za (zlG) (zlH)) (zlI)) (zlJ)) (zlK)) (zhB))
lemma solve_large_r (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ}
    (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) (hr:936<=odd5.length)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem:odd5.length % 12=1 ∨ odd5.length % 12=3 ∨ odd5.length % 12=4 ∨ odd5.length % 12=6 ∨ odd5.length % 12=8 ∨ odd5.length % 12=10):CoreGoal c t3 odd5:=by
  have hlt36:t3 < odd5.length+36:=by
    by_contra hge
    have hbd:=zS (c==1) ((t3+odd5.length) % 12)
    exact hNotRC ⟨by omega,by omega⟩
  by_cases hc10:c=1 ∧ t3=0
  . omega
  . by_cases hc11:c=1 ∧ t3=1
    . omega
    . let k24:=odd5.length / 24;let r24:=odd5.length % 24
      have hk39:39<=k24:=by omega
      have hr_eq:odd5.length=24 * k24+r24:=by omega
      have hslot:∃ s,s < 12 ∧ r24At s=r24:=by
        have hr24_cases:r24=1 ∨ r24=13 ∨ r24=3 ∨ r24=15 ∨ r24=4 ∨ r24=16 ∨ r24=6 ∨ r24=18 ∨ r24=8 ∨ r24=20 ∨ r24=10 ∨ r24=22:=by omega
        rcases hr24_cases with h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24
        . exact ⟨0,by decide,h24.symm⟩
        . exact ⟨1,by decide,h24.symm⟩
        . exact ⟨2,by decide,h24.symm⟩
        . exact ⟨3,by decide,h24.symm⟩
        . exact ⟨4,by decide,h24.symm⟩
        . exact ⟨5,by decide,h24.symm⟩
        . exact ⟨6,by decide,h24.symm⟩
        . exact ⟨7,by decide,h24.symm⟩
        . exact ⟨8,by decide,h24.symm⟩
        . exact ⟨9,by decide,h24.symm⟩
        . exact ⟨10,by decide,h24.symm⟩
        . exact ⟨11,by decide,h24.symm⟩
      rcases hslot with ⟨s,hs12,hrs⟩
      by_cases hlow:t3<=15 * k24
      . have hlo2:c=1->2<=t3:=fun hc1=>by omega
        subst hc;have hok:=LA.mp (LA.mp kf s (List.mem_range.mpr hs12)) (t3 % 6) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        rw[hrs] at hok
        cases hget:ZD.get? (72+s * 6+t3 % 6) with
        | none=>rw[hget] at hok;cases hok
        | some lks=>rw[hget] at hok;exact ZM hbase_4 hC1 hC2 ZE (Or.inr rfl) hok hk39 rfl hlo2 hlow hodd hr_eq
      . have hum24_lt:(t3 - 2 * k24) % 24 < 24:=Nat.mod_lt _ (by omega)
        subst hc
        have hok:=LA.mp (LA.mp ZU s (List.mem_range.mpr hs12)) ((t3 - 2 * k24) % 24) (List.mem_range.mpr hum24_lt)
        rw[hrs] at hok
        cases hget:ZO.get? (288+s * 24+(t3 - 2 * k24) % 24) with
        | none=>rw[hget] at hok;cases hok
        | some lks=>rw[hget] at hok;exact ZQ hbase_4 hC1 hC2 ZE (Or.inr rfl) hok hk39 (by omega) (by omega) rfl hodd hr_eq
lemma solve_fin_rem (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { rem : ℕ} {bsList:List BandSpec} {sps0D:List zk} {tbls:List zK}
    (hBS:bsList.all zh=true)
    (h0D:sps0D.all zu=true) (hTU:tbls.all zI=true)
    (hrows0:zc rem 0 40 bsList sps0D tbls=true)
    (hrows1:zc rem 40 38 bsList [] []=true)
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ} (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1)
    (hbig:4<=t3+odd5.length) (hhi:t3 < max (odd5.length+36) (74 - odd5.length))
    (hr1:1<=odd5.length) (hr935:odd5.length<=935)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem:odd5.length % 12=rem):CoreGoal c t3 odd5:=by
  let q:=if rem=0 then odd5.length / 12 - 1 else odd5.length / 12
  have hq78:q < 78:=by dsimp only[q];split_ifs <;> omega
  have hr_eq:12 * q+(if rem==0 then 12 else rem)=odd5.length:=by
    dsimp only[q];by_cases h0:rem=0 <;> simp[h0] <;> omega
  by_cases hq40:q < 40
  . exact zF hbase_4 hC1 hC2 hBS h0D hTU hrows0 hc hodd hbig hhi hr935 hNotRC hNotSW hq40 (by simpa using hr_eq)
  . exact zF hbase_4 hC1 hC2 hBS rfl rfl hrows1 hc hodd hbig hhi hr935 hNotRC hNotSW (dq:=q - 40) (by omega) (by rw[show 40+(q - 40)=q by omega];exact hr_eq)
lemma solve_small_r (hC1:∀ n,2<=n->zd (List.replicate n 3))
    (hC2:∀ n,1<=n->zd (4 :: List.replicate n 3))
    { c t3 : ℕ} (hc:c=2) {odd5:List ℕ}
    (hodd:∀ L ∈ odd5,5<=L ∧ L % 2=1) (hbig:4<=t3+odd5.length)
    (hr1:1<=odd5.length) (hr935:odd5.length<=935)
    (hNotRC:¬ InRC24 (c==1) t3 odd5.length)
    (hNotSW:¬ (c=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32))
    (hrem:odd5.length % 12=1 ∨ odd5.length % 12=3 ∨ odd5.length % 12=4 ∨ odd5.length % 12=6 ∨ odd5.length % 12=8 ∨ odd5.length % 12=10):CoreGoal c t3 odd5:=by
  have hhi:t3 < max (odd5.length+36) (74 - odd5.length):=by
    by_contra hge
    have hbd:=zS (c==1) ((t3+odd5.length) % 12)
    exact hNotRC ⟨by omega,by omega⟩
  rcases hrem with h | h | h | h | h | h
  . exact solve_fin_rem hC1 hC2 zmZ zll zlk zgA.down zgB.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zm0 zln zlm zgT.down zgU.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zm1 zlp zlo zg5.down zg6.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zm2 zlr zlq zhe.down zhf.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zm3 zlt zls zhr.down zhs.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
  . exact solve_fin_rem hC1 hC2 zlu zil zik zc5.down zc6.down hc hodd hbig hhi hr1 hr935 hNotRC hNotSW h
end H4P
namespace H1B
abbrev _IJ {α β : Sort _}:=@Function.Injective α β
abbrev _A (a b:Bool):=Bool.and_eq_true a b
abbrev _O (a b:Bool):=Bool.or_eq_true a b
abbrev _F:=Bool.false_eq_true
abbrev _N:=Bool.not_true
abbrev _D {p:Prop} [inst:Decidable p]:=@decide_eq_true_eq p inst
abbrev _G {α} {l:List α} {n:Nat} {i:Fin n} {h:i.1 < l.length}:=Fin.getElem_fin (a:=l) (i:=i) (h:=h)
abbrev _LA {α} {as bs:List α}:=@List.length_append α as bs
abbrev _LR {α} {n:Nat} {a : α}:=@List.length_replicate α n a
abbrev _GR {α} {l₁ l₂ : List α} {i:Nat} (h:l₁.length<=i) {h':i < (l₁++l₂).length}:=@List.getElem_append_right α l₁ l₂ i h h'
abbrev _GL {α} {l₁ l₂ : List α} {i:Nat} (h:i < l₁.length) {h':i < (l₁++l₂).length}:=@List.getElem_append_left α i l₁ l₂ h h'
abbrev _GE {α} {a : α} {n i:Nat} {h:i < (List.replicate n a).length}:=@List.getElem_replicate α a n i h
abbrev _GZ {α} {a : α} {l:List α} {h:0 < (a :: l).length}:=@List.getElem_cons_zero α a l h
abbrev _MM {α β} {f : α->β} {b : β} {l:List α}:=@List.mem_map α β b f l
abbrev _MR {m n:Nat}:=@List.mem_range m n
abbrev _AA {α} (l₁ l₂ l₃ : List α):=List.append_assoc l₁ l₂ l₃
abbrev _AL {α} {l:List α} {p : α->Bool}:=@List.all_eq_true α p l
abbrev _SC (n m:Nat):=Nat.add_sub_cancel_left n m
abbrev _GM {α} {l:List α} {n:Nat} (h:n < l.length):=@List.getElem_mem α l n h
abbrev _SA {α} [Add α] [Zero α] [Std.Associative (α:=α) (·+·)] [Std.LawfulIdentity (α:=α) (·+·) 0] {l₁ l₂ : List α}:=@List.sum_append α _ _ _ _ l₁ l₂
abbrev _SR {α} [AddMonoid α] {n:Nat} {a : α}:=@List.sum_replicate α _ n a
abbrev _BE {α} [BEq α] [LawfulBEq α] {a b : α}:=@beq_iff_eq α _ _ a b
abbrev _BS {α} [BEq α] [ReflBEq α] {a : α}:=@beq_self_eq_true α _ _ a
abbrev _IN {c:Prop} [inst:Decidable c] {α} {a b : α} (h:¬ c):=@if_neg c inst h α a b
abbrev _IP {c:Prop} [inst:Decidable c] {α} {a b : α} (h:c):=@if_pos c inst h α a b
abbrev _DN {c:Prop} [inst:Decidable c] {α} {t:c->α} {e:¬ c->α} (h:¬ c):=@dif_neg c inst h α t e
abbrev _DP {c:Prop} [inst:Decidable c] {α} {t:c->α} {e:¬ c->α} (h:c):=@dif_pos c inst h α t e
abbrev _CA {α β} {a₁ a₂ : α} (f : α->β) (h:a₁=a₂):=@congrArg α β a₁ a₂ f h
abbrev _d0:=card_vert_eq_sum
abbrev _CG:=zd
abbrev _c1:=hasCycleGDL_iff_hasGDL
abbrev _a9:=@hasCycleGDL_of_perm
abbrev _SU:=zt
abbrev _j:=@finRotate_val_eq
abbrev _a0:=verifyTableBool
abbrev _v:=hasCycleGDL_of_verifyTableBool
abbrev _s:=@vert_ext
abbrev _e1:=theorem_u_lengthen
abbrev _f7:=hasCycleGDL_nil
abbrev _e0:=sortDesc
abbrev _h4:=sortDesc_perm
abbrev _e8:=sortDesc_pairwise
abbrev _AP2:=APPiece
abbrev _i:=zC
abbrev _b3:=@Zx
abbrev _b8:=@ZJ
abbrev _r9:=@inj_of_tag
abbrev _c0:=@pair_idx_eq_of_pairwise_separated
abbrev _A3:=Aff3
abbrev _d6:=aAdd
abbrev _y:=aSub
abbrev _SP:=SymPiece
abbrev _e2:=checkTrapezoidBool
abbrev _g2:=@checkPieceBool_sound
abbrev _d1:=@checkAllPairSepFast_sound_sym
abbrev _f2:=SymCov
abbrev _b2:=symQueensAff
abbrev _f0:=@symQueensAff_cov
abbrev _c8:=@Zz
abbrev _t1:=subAff
abbrev _d5:=@subAff_cov
def _l3 (d b:List ℕ):Prop:=
 ∃ (h2:∀ i:Fin b.length,2<=b[i])
  (f:Vert (d++b) ≃ Fin (d++b).sum),
  _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)) ∧
  ∀ i:Fin b.length,
   let e:Fin (d++b).length:=⟨d.length+i.1,by simp⟩
   have hgt:2<=(d++b)[e]:=by
    simpa[e,_GR] using h2 i
   (f ⟨e,⟨0,by omega⟩⟩:ℕ)=i.1+1 ∧
   (f ⟨e,⟨1,by omega⟩⟩:ℕ)=(d++b).sum-1 - i.1
def _f5 (n:ℕ) (hn:2<=n) (j:Fin n):Fin n:=
 if h0:j.1=0 then ⟨1,by omega⟩
 else if h1:j.1=1 then ⟨0,by omega⟩
 else ⟨n+1-j.1,by omega⟩
lemma _e7 (n:ℕ) (f:2<=n) (j:Fin n) :
   _f5 n f (_f5 n f j)=j:=by
 ext;unfold _f5
 by_cases e:j.1=0
 . simp[e]
 . by_cases g:j.1=1
   . simp[g]
   . have hj:2<=j.1:=(by omega);have hlt:=j.2;have b:n+1-j.1≠0:=(by omega);have d:n+1-j.1≠1:=(by omega);simp[e,g,b,d];omega
lemma _i4 (n:ℕ) (o:2<=n) (j:Fin n) :
   finRotate n (_f5 n o (finRotate n j))=_f5 n o j:=by
 have hjlt:j.1 < n:=j.2
 have g:∀ x:Fin n,(_f5 n o x:ℕ)=
     if x.1=0 then 1 else if x.1=1 then 0 else n+1-x.1:=by
   intro x;unfold _f5;split_ifs<;>rfl
 ext;rw[_j,g (finRotate n j),g j]
 by_cases d:j.1=0
 . have f:(finRotate n j).1=1:=(by rw[_j];simp[d,show 1 < n by omega])
   have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=0:=by
     rw[f];simp
   rw[e];simp[d,show 1 < n by omega]
 . by_cases hlast:j.1+1=n
   . have f:(finRotate n j).1=0:=(by rw[_j];simp[show ¬ j.1+1 < n by omega])
     have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=1:=by
       rw[f];simp
     rw[e]
     by_cases l:n=2
     . have b:j.1=1:=(by omega);simp[b,l]
     . have b:j.1≠1:=(by omega);simp[d,b,show 2 < n by omega];omega
   . by_cases b:j.1=1
     . have f:(finRotate n j).1=2:=(by rw[_j];simp[b,show 2 < n by omega])
       have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=n-1:=by
        rw[f];simp
       rw[e];simp[b,show ¬ (n-1+1 < n) by omega]
     . have f:(finRotate n j).1=j.1+1:=(by rw[_j];simp[show j.1+1 < n by omega])
       have e:(if (finRotate n j).1=0 then 1 else if (finRotate n j).1=1 then 0 else n+1-(finRotate n j).1)=n-j.1:=by
        rw[f];simp;omega
       rw[e];simp[d,b,show n-j.1+1 < n by omega];omega
lemma _i3 {b d:List ℕ}
   (v3:∀ L ∈ b,2<=L) (hd:_l3 b d) :
   _SU b d:=by
 rcases hd with ⟨h2,f,o,y⟩
 have e:∀ c:Fin (b++d).length,2<=(b++d)[c]:=by
   intro c
   by_cases hc:c.1 < b.length
   . have l:(b++d)[c]=b[c.1]:=_GL hc;rw[l];exact v3 _ (_GM _)
   . have v0:c.1-b.length < d.length:=(by have:=c.2;simp at this;omega)
     have l:(b++d)[c]=d[c.1-b.length]:=
      _GR (by omega)
     rw[l];exact h2 ⟨c.1-b.length,v0⟩
 let M:=(b++d).sum
 let n:Vert (b++d) ≃ Vert (b++d):={
   toFun:=fun ⟨c,j⟩=>⟨c,_f5 _ (e c) j⟩
   invFun:=fun ⟨c,j⟩=>⟨c,_f5 _ (e c) j⟩
   left_inv:=fun ⟨c,j⟩=>by simp[_e7]
   right_inv:=fun ⟨c,j⟩=>by simp[_e7]
 }
 let z:Fin M ≃ Fin M:={
   toFun:=fun x=>⟨M-1 - x.1,by omega⟩
   invFun:=fun x=>⟨M-1 - x.1,by omega⟩
   left_inv:=fun x=>by ext;dsimp;omega
   right_inv:=fun x=>by ext;dsimp;omega
 }
 let f':Vert (b++d) ≃ Fin M:=n.trans (f.trans z);refine ⟨h2,f',?_,?_⟩
 . intro q r g;dsimp only at g
   have u:∀ v:Vert (b++d),
      ((f' (next v):ℕ):ℤ)-(f' v:ℕ)=
      ((f (next (n (next v))):ℕ):ℤ)-(f (n (next v)):ℕ):=by
     rintro ⟨c,j⟩
     have s:next (n (next ⟨c,j⟩))=n ⟨c,j⟩:=by
      simp only[next,n,Equiv.coe_fn_mk];exact _CA (Sigma.mk c) (_i4 _ (e c) j)
     rw[s];simp only[f',z,Equiv.trans_apply,Equiv.coe_fn_mk];have b1:=(f (n ⟨c,j⟩)).2;have b2:=(f (n (next ⟨c,j⟩))).2;omega
   rw[u q,u r] at g;have h1:=n.injective (o g);rcases q with ⟨w,j₁⟩;rcases r with ⟨c₂,j₂⟩;simp only[next,Sigma.mk.inj_iff] at h1;rcases h1 with ⟨rfl,hj⟩;rw[heq_eq_eq] at hj;exact _CA (Sigma.mk w) ((finRotate _).injective hj)
 . intro i;let t:Fin (b++d).length:=⟨b.length+i.1,by simp⟩
   have hgt:2<=(b++d)[t]:=by
     simpa[t,_GR] using h2 i
   rcases y i with ⟨v1,v2⟩
   have hi_lt:i.1+1 < M:=by
     have:=(f ⟨t,⟨0,by omega⟩⟩).2
     omega
   constructor
   . simp only[f',n,z,Equiv.trans_apply,Equiv.coe_fn_mk,_f5,dite_true];rw[v2];omega
   . simp only[f',n,z,Equiv.trans_apply,Equiv.coe_fn_mk,_f5];simp only[Nat.one_ne_zero,dite_false,dite_true];rw[v1];omega
def _d (x1 y1 z1 x2 y2 z2:ℕ->ℕ) (b:Fin 6) (j:ℕ):ℤ:=
 match b.1 with
 | 0=>(y1 j:ℤ)-(x1 j:ℤ)
 | 1=>(z1 j:ℤ)-(y1 j:ℤ)
 | 2=>(x1 j:ℤ)-(z1 j:ℤ)
 | 3=>(y2 j:ℤ)-(x2 j:ℤ)
 | 4=>(z2 j:ℤ)-(y2 j:ℤ)
 | _=>(x2 j:ℤ)-(z2 j:ℤ)
structure RegCBase (ks_H:List ℕ) (p1 p2 L_H x0:ℕ) where
 x1:ℕ->ℕ
 y1:ℕ->ℕ
 z1:ℕ->ℕ
 x2:ℕ->ℕ
 y2:ℕ->ℕ
 z2:ℕ->ℕ
 hp1_ge:6<=p1
 hp2_ge:6<=p2
 hx0_even:x0%2=0
 hx0_ge:p1<=x0
 hx0_le:x0+p2<=3*p1+3*p2+ks_H.sum
 hLH_hi:L_H+ks_H.sum<=3*p1+3*p2+ks_H.sum
 hx2_eq:∀ r < p2,x2 r=x0+r
 hz2_eq:∀ r < p2,z2 r=3*p1+3*p2+ks_H.sum-1 - r
 reg:ℕ->Fin 7
 hreg_H:∀ u < ks_H.sum,reg (L_H+u)=0
 hx1_lt:∀ j < p1,x1 j < 3*p1+3*p2+ks_H.sum
 hx1_reg:∀ j < p1,reg (x1 j)=1
 hx1_inj:∀ j1 < p1,∀ j2 < p1,x1 j1=x1 j2->j1=j2
 hy1_lt:∀ j < p1,y1 j < 3*p1+3*p2+ks_H.sum
 hy1_reg:∀ j < p1,reg (y1 j)=2
 hy1_inj:∀ j1 < p1,∀ j2 < p1,y1 j1=y1 j2->j1=j2
 hz1_lt:∀ j < p1,z1 j < 3*p1+3*p2+ks_H.sum
 hz1_reg:∀ j < p1,reg (z1 j)=3
 hz1_inj:∀ j1 < p1,∀ j2 < p1,z1 j1=z1 j2->j1=j2
 hx2_lt:∀ r < p2,x2 r < 3*p1+3*p2+ks_H.sum
 hx2_reg:∀ r < p2,reg (x2 r)=4
 hy2_lt:∀ r < p2,y2 r < 3*p1+3*p2+ks_H.sum
 hy2_reg:∀ r < p2,reg (y2 r)=5
 hy2_inj:∀ r1 < p2,∀ r2 < p2,y2 r1=y2 r2->r1=r2
 hz2_lt:∀ r < p2,z2 r < 3*p1+3*p2+ks_H.sum
 hz2_reg:∀ r < p2,reg (z2 r)=6
 harc_abs:∀ (k:Fin 6) (j:ℕ),(k.1 < 3->j < p1)->(3<=k.1->j < p2)->
  (ks_H.sum:ℤ)<=|_d x1 y1 z1 x2 y2 z2 k j|∧_d x1 y1 z1 x2 y2 z2 k j≠0
 harc_inj:∀ (k1 k2:Fin 6) (j1 j2:ℕ),
  (k1.1 < 3->j1 < p1)->(3<=k1.1->j1 < p2)->(k2.1 < 3->j2 < p1)->(3<=k2.1->j2 < p2)->
  _d x1 y1 z1 x2 y2 z2 k1 j1=_d x1 y1 z1 x2 y2 z2 k2 j2->k1=k2∧j1=j2
 hneg_ge:∀ (k:Fin 6) (j:ℕ),k.1 < 5->(k.1 < 3->j < p1)->(3<=k.1->j < p2)->
  -((3*p1+3*p2+ks_H.sum-1 - (p1+p2):ℕ):ℤ)<=_d x1 y1 z1 x2 y2 z2 k j
structure _RC where
 f84:ℕ
 f85:ℕ
 h:ℕ
 hs:ℕ
 s1:Fin 4
 s2:Fin 4
 step:ℕ:=6
def _RC.f1 (d:_RC) (l:ℕ):_A3:=
 let e:_A3:=⟨d.f84,d.step,0⟩;let f:_A3:=⟨d.f85,d.step,0⟩;let g:_A3:=aC d.h;let b:=fun (x:_A3) (thr:ℕ)=>if d.hs<=thr then _d6 x g else x
 match l with
 | 0=>aC 0 | 1=>b e 1 | 2=>b (_d6 e f) 2
 | 3=>b (_d6 e (aSc 2 f)) 3 | 4=>b (_d6 (aSc 2 e) (aSc 2 f)) 4
 | _=>b (_d6 (aSc 3 e) (aSc 2 f)) 5
def _RC.f7 (b:_RC):Option (List (Fin 6 × _SP)):=do
 let f:_A3:=⟨b.f84,b.step,0⟩;let e:_A3:=⟨b.f85,b.step,0⟩;let d:=fun g l=>_t1 g l 0 0 1 0 0 1 0;let x1:=[⟨aC 0,f,1,b.f1 0⟩];let z1:=[⟨aC 0,f,-1,_d6 (b.f1 3) (_y f (aC 1))⟩];let qp1 <- _b2 f (b.f84%6) (b.f84%12) b.s1;let y1:=qp1.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (b.f1 4) q.off⟩;let x2:=[⟨aC 0,e,1,b.f1 1⟩];let z2:=[⟨aC 0,e,-1,_d6 (b.f1 5) (_y e (aC 1))⟩];let qp2 <- _b2 e (b.f85%6) (b.f85%12) b.s2;let y2:=qp2.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (b.f1 2) q.off⟩;let d0 <- d y1 x1;let d1 <- d z1 y1;let d2 <- d x1 z1;let d3 <- d y2 x2;let d4 <- d z2 y2;let d5 <- d x2 z2
 some (d0.map (0,·)++d1.map (1,·)++d2.map (2,·)++d3.map (3,·)++d4.map (4,·)++d5.map (5,·))
def _b (b:_RC):Bool:=
 let d:=
  decide (1<=b.hs)&&decide (b.hs<=5)&&decide (6<=b.f84)&&decide (6<=b.f85)&&
  (decide (b.step=0)||decide (b.step=6))&&
  (decide (b.step=0)||(decide (b.f84%6≠2)&&decide (b.f84%6≠3)&&decide (b.f85%6≠2)&&decide (b.f85%6≠3)))&&
  (decide (b.f84%6≠2)||decide (8<=b.f84))&&(decide (b.f84%6≠3)||decide (9<=b.f84))&&
  (decide (b.f85%6≠2)||decide (8<=b.f85))&&(decide (b.f85%6≠3)||decide (9<=b.f85))&&
  decide ((if b.hs<=1 then b.f84+b.h else b.f84)%2=0)
 if d then match b.f7 with | some tpcs=>_e2 (tpcs.map Prod.snd) (aC b.h) 0 0 1 0 0 1 0 | none=>false
 else false
set_option maxHeartbeats 800000 in
lemma _e6 (d:_RC) (x:_b d=true)
  { l:List ℕ} (k6:l.sum=d.h) (k:ℕ) :
  let p1:=d.f84+d.step*k;let g:=d.f85+d.step*k;let L_H:=match d.hs with | 1=>p1 | 2=>p1+g | 3=>p1+2*g | 4=>2*p1+2*g | _=>3*p1+2*g;let x0:=if d.hs<=1 then p1+d.h else p1
  Nonempty (RegCBase l p1 g L_H x0):=by
 intro p1 g L_H x0;simp only[_b] at x
 generalize hpre_eq:(decide (1<=d.hs)&&decide (d.hs<=5)&&decide (6<=d.f84)&&decide (6<=d.f85)&&
  (decide (d.step=0)||decide (d.step=6))&&
  (decide (d.step=0)||(decide (d.f84%6≠2)&&decide (d.f84%6≠3)&&decide (d.f85%6≠2)&&decide (d.f85%6≠3)))&&
  (decide (d.f84%6≠2)||decide (8<=d.f84))&&(decide (d.f84%6≠3)||decide (9<=d.f84))&&
  (decide (d.f85%6≠2)||decide (8<=d.f85))&&(decide (d.f85%6≠3)||decide (9<=d.f85))&&
  decide ((if d.hs<=1 then d.f84+d.h else d.f84)%2=0))=pre at x
 cases pre with
 | false=>simp at x
 | true=>
  simp only[↓reduceIte] at x;simp only[_A,_O,_D] at hpre_eq;rcases hpre_eq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhs1,j6⟩,hp10⟩,hp20⟩,u3⟩,u4⟩,z6⟩,q2⟩,z3⟩,z0⟩,z8⟩
  cases o:d.f7 with | none=>rw[o] at x;cases x | some tpcs=>
  rw[o] at x;let p5:=0;let v7:=p1+(if d.hs<=1 then d.h else 0);let w5:=p1+g+(if d.hs<=2 then d.h else 0);let w4:=p1+2*g+(if d.hs<=3 then d.h else 0);let w2:=2*p1+2*g+(if d.hs<=4 then d.h else 0);let w7:=3*p1+2*g+(if d.hs<=5 then d.h else 0);have v0:(⟨d.f84,d.step,0⟩:_A3).eval (k:ℤ) 0=(p1:ℤ):=(by simp only[Aff3.eval,p1];push_cast;ring);have v3:(⟨d.f85,d.step,0⟩:_A3).eval (k:ℤ) 0=(g:ℤ):=(by simp only[Aff3.eval,g];push_cast;ring);have hhA:(aC d.h).eval (k:ℤ) 0=(l.sum:ℤ):=(by simp only[Aff3.eval_aC,k6]);have k0:(d.f1 0).eval (k:ℤ) 0=(p5:ℤ):=(by simp[_RC.f1,Aff3.eval_aC,p5]);have j0:(d.f1 1).eval (k:ℤ) 0=(v7:ℤ):=(by simp only[_RC.f1,v7];split_ifs<;>simp only[Aff3.eval_aAdd,Aff3.eval_aC,v0]<;>omega);have j3:(d.f1 2).eval (k:ℤ) 0=(w5:ℤ):=(by simp only[_RC.f1,w5];split_ifs<;>simp only[Aff3.eval_aAdd,Aff3.eval_aC,v0,v3]<;>omega);have k3:(d.f1 3).eval (k:ℤ) 0=(w4:ℤ):=(by simp only[_RC.f1,w4];split_ifs<;>simp only[Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aC,v0,v3]<;>omega);have j8:(d.f1 4).eval (k:ℤ) 0=(w2:ℤ):=(by simp only[_RC.f1,w2];split_ifs<;>simp only[Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aC,v0,v3]<;>omega);have j5:(d.f1 5).eval (k:ℤ) 0=(w7:ℤ):=(by simp only[_RC.f1,w7,_IP j6,Aff3.eval_aAdd,Aff3.eval_aSc,Aff3.eval_aC,v0,v3];omega);let x1:ℕ->ℕ:=fun j=>j;let y1:ℕ->ℕ:=fun j=>w2+_i p1 d.s1 j;let z1:ℕ->ℕ:=fun j=>w4+(p1-1 - j);let x2:ℕ->ℕ:=fun r=>v7+r;let y2:ℕ->ℕ:=fun r=>w5+_i g d.s2 r;let z2:ℕ->ℕ:=fun r=>w7+(g-1 - r);have u1:p1%6=d.f84%6:=(by rcases u3 with h | h<;>simp only[p1,h]<;>omega);have u0:g%6=d.f85%6:=(by rcases u3 with h | h<;>simp only[g,h]<;>omega)
  have w8:(p1%6=2∨p1%6=3)->p1%12=d.f84%12:=fun h23=>by rcases u4 with p4 |⟨⟨⟨a,b⟩,_⟩,_⟩;simp[p1,p4];omega
  have w6:(g%6=2∨g%6=3)->g%12=d.f85%12:=fun h23=>by rcases u4 with p4 |⟨⟨⟨_,_⟩,a⟩,b⟩;simp[g,p4];omega
  have y:p1%6=2->8<=p1:=fun h=>by rcases z6 with ha | hb<;>omega
  have v2:p1%6=3->9<=p1:=fun h=>by rcases q2 with ha | hb<;>omega
  have z:g%6=2->8<=g:=fun h=>by rcases z3 with ha | hb<;>omega
  have v1:g%6=3->9<=g:=fun h=>by rcases z0 with ha | hb<;>omega
  have w0:∀ j < p1,_i p1 d.s1 j < p1:=fun j hj=>_b3 d.s1 y v2 hj;have w1:∀ r < g,_i g d.s2 r < g:=fun r hr=>_b3 d.s2 z v1 hr
  have z4:∀ j1 < p1,∀ j2 < p1,_i p1 d.s1 j1=_i p1 d.s1 j2->j1=j2:=
   fun j1 h1 j2 h2 he=>_b8 d.s1 y v2 h1 h2 he
  have q7:∀ r1 < g,∀ r2 < g,_i g d.s2 r1=_i g d.s2 r2->r1=r2:=
   fun r1 h1 r2 h2 he=>_b8 d.s2 z v1 h1 h2 he
  let reg:ℕ->Fin 7:=fun v=>
   if v < p1 then 1 else if L_H<=v∧v < L_H+l.sum then 0
   else if v7<=v∧v < v7+g then 4 else if w5<=v∧v < w5+g then 5
   else if w4<=v∧v < w4+p1 then 3 else if w2<=v∧v < w2+p1 then 2 else 6
  simp only[_e2,checkTrapezoidBool,_A,_AL] at x;have f:(0:ℤ) < 1:=(by omega);have u2:(0:ℤ)<=(k:ℤ):=(by omega);have v4:(0:ℤ)*(k:ℤ)+0<=1*(0:ℤ):=(by omega);have v6:(1:ℤ)*(0:ℤ)<=0*(k:ℤ)+0:=(by omega)
  have t:∀ tp ∈ tpcs,0<=tp.2.lo.eval (k:ℤ) 0∧1<=tp.2.hi.eval (k:ℤ) 0-tp.2.lo.eval (k:ℤ) 0 ∧
    (tp.2.normSingleton.toAP (k:ℤ) 0).injectiveOn∧(tp.2.normSingleton.toAP (k:ℤ) 0).absGe l.sum:=fun tp u5=>
   _g2 f f u2 v4 v6 hhA (x.1 tp.2 (_MM.mpr ⟨tp,u5,rfl⟩))
  let e:List (Fin 6 × _AP2):=tpcs.map fun tp=>(tp.1,tp.2.normSingleton.toAP (k:ℤ) 0)
  have u9:(e.map Prod.snd).Pairwise APPiece.separated:=by
   simpa[e,List.map_map,Function.comp_def] using _d1 f f u2 v4 v6
    (fun s hs=>by rcases _MM.mp hs with ⟨tp,u5,rfl⟩;exact ⟨(t tp u5).1,(t tp u5).2.1⟩) x.2
  simp only[_RC.f7,bind,Option.bind] at o;rcases Option.bind_eq_some_iff.mp o with ⟨qp1,vv0,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨qp2,p8,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd0,hd0,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd1,hd1,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd2,hd2,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd3,hd3,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd4,hd4,o⟩;rcases Option.bind_eq_some_iff.mp o with ⟨pd5,hd5,o⟩;have w:=Option.some.inj o;have y0:=_f0 v0 u1 w8 y v2 (fun raw hr=>_c8 v0 u1 w8 y v2 hr) vv0;have u8:=_f0 v3 u0 w6 z v1 (fun raw hr=>_c8 v3 u0 w6 z v1 hr) p8
  have q8:_f2 [⟨aC 0,⟨d.f84,d.step,0⟩,1,d.f1 0⟩] (k:ℤ) 0 p1 (fun j=>(x1 j:ℤ)):=fun j hj=>
   ⟨⟨aC 0,⟨d.f84,d.step,0⟩,1,d.f1 0⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[v0];omega,by dsimp only;rw[k0];simp[x1,p5]⟩
  have q0:_f2 [⟨aC 0,⟨d.f84,d.step,0⟩,-1,_d6 (d.f1 3) (_y ⟨d.f84,d.step,0⟩ (aC 1))⟩] (k:ℤ) 0 p1 (fun j=>(z1 j:ℤ)):=fun j hj=>
   ⟨⟨aC 0,⟨d.f84,d.step,0⟩,-1,_d6 (d.f1 3) (_y ⟨d.f84,d.step,0⟩ (aC 1))⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[v0];omega,by dsimp only;rw[Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,k3,v0];simp only[z1];omega⟩
  have q3:_f2 (qp1.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (d.f1 4) q.off⟩) (k:ℤ) 0 p1 (fun j=>(y1 j:ℤ)):=fun j hj=>by
   rcases y0 j hj with ⟨q,p3,h0,q5,z5,y3⟩;exact ⟨_,_MM.mpr ⟨q,p3,rfl⟩,h0,q5,z5,by dsimp only at y3 ⊢;rw[Aff3.eval_aAdd,j8];simp only[y1,_i] at y3 ⊢;omega⟩
  have q4:_f2 [⟨aC 0,⟨d.f85,d.step,0⟩,1,d.f1 1⟩] (k:ℤ) 0 g (fun r=>(x2 r:ℤ)):=fun r hr=>
   ⟨⟨aC 0,⟨d.f85,d.step,0⟩,1,d.f1 1⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[v3];omega,by dsimp only;rw[j0];simp only[x2];omega⟩
  have q9:_f2 [⟨aC 0,⟨d.f85,d.step,0⟩,-1,_d6 (d.f1 5) (_y ⟨d.f85,d.step,0⟩ (aC 1))⟩] (k:ℤ) 0 g (fun r=>(z2 r:ℤ)):=fun r hr=>
   ⟨⟨aC 0,⟨d.f85,d.step,0⟩,-1,_d6 (d.f1 5) (_y ⟨d.f85,d.step,0⟩ (aC 1))⟩,by simp,by simp[Aff3.eval_aC],by simp[Aff3.eval_aC],by dsimp only;rw[v3];omega,by dsimp only;rw[Aff3.eval_aAdd,Aff3.eval_aSub,Aff3.eval_aC,j5,v3];simp only[z2];omega⟩
  have q6:_f2 (qp2.map fun q=>⟨q.lo,q.hi,q.sl,_d6 (d.f1 2) q.off⟩) (k:ℤ) 0 g (fun r=>(y2 r:ℤ)):=fun r hr=>by
   rcases u8 r hr with ⟨q,p3,h0,q5,z5,y3⟩;exact ⟨_,_MM.mpr ⟨q,p3,rfl⟩,h0,q5,z5,by dsimp only at y3 ⊢;rw[Aff3.eval_aAdd,j3];simp only[y2,_i] at y3 ⊢;omega⟩
  have v5:∀ (kd:Fin 6) (j:ℕ),(kd.1 < 3->j < p1)->(3<=kd.1->j < g)->
    ∃ v8:Fin e.length,(e[v8]).1=kd∧(e[v8]).2.lo<=j∧j < (e[v8]).2.hi ∧
     _d x1 y1 z1 x2 y2 z2 kd j=(e[v8]).2.sl*(j:ℤ)+(e[v8]).2.off:=by
   have v9:∀ (kd:Fin 6) (sub:List _SP) (j:ℕ) (val:ℤ),(∀ s ∈ sub,(kd,s) ∈ tpcs)->
     (∃ s ∈ sub,0<=s.lo.eval (k:ℤ) 0∧(s.lo.eval (k:ℤ) 0).toNat<=j∧j < (s.hi.eval (k:ℤ) 0).toNat∧val=s.sl*(j:ℤ)+s.off.eval (k:ℤ) 0)->
     ∃ v8:Fin e.length,(e[v8]).1=kd∧(e[v8]).2.lo<=j∧j < (e[v8]).2.hi ∧
      val=(e[v8]).2.sl*(j:ℤ)+(e[v8]).2.off:=fun kd sub j val hsub ⟨s,hsm,h0,hjlo,hjhi,y3⟩=>by
    rcases List.mem_iff_getElem.mp (hsub s hsm) with ⟨i,k7,y6⟩;have p9:=t (kd,s) (hsub s hsm);have y5:=SymPiece.normSingleton_eval p9.1 p9.2.1 hjlo hjhi
    exact ⟨⟨i,by simp[e,k7]⟩,by simp[e,y6],by simp[e,y6,SymPiece.toAP,y5.2.1,hjlo],
     by simp[e,y6,SymPiece.toAP,y5.2.2,hjhi],by simp only[e,List.getElem_map,_G,y6,SymPiece.toAP];rw[y3,y5.1]⟩
   intro ⟨kv,y4⟩ j w3 w9;dsimp only at w3 w9
   match kv with
   | 0=>exact v9 ⟨0,y4⟩ pd0 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q3 q8 hd0 j (w3 (by omega)))
   | 1=>exact v9 ⟨1,y4⟩ pd1 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q0 q3 hd1 j (w3 (by omega)))
   | 2=>exact v9 ⟨2,y4⟩ pd2 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q8 q0 hd2 j (w3 (by omega)))
   | 3=>exact v9 ⟨3,y4⟩ pd3 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q6 q4 hd3 j (w9 (by omega)))
   | 4=>exact v9 ⟨4,y4⟩ pd4 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q9 q6 hd4 j (w9 (by omega)))
   | 5=>exact v9 ⟨5,y4⟩ pd5 j _ (fun s hs=>by rw[<- w];simp[_MM.mpr ⟨s,hs,rfl⟩]) (_d5 f f u2 v4 v6 q4 q9 hd5 j (w9 (by omega)))
   | n+6=>omega
  have k5:d.hs=1∨d.hs=2∨d.hs=3∨d.hs=4∨d.hs=5:=(by omega)
  have u6:∀ (kd:Fin 6) (j:ℕ),(kd.1 < 3->j < p1)->(3<=kd.1->j < g)->
    (l.sum:ℤ)<=|_d x1 y1 z1 x2 y2 z2 kd j|∧_d x1 y1 z1 x2 y2 z2 kd j≠0:=by
   intro kd j w3 w9;rcases v5 kd j w3 w9 with ⟨v8,_,q5,z5,y3⟩;rcases _MM.mp (_GM v8.2) with ⟨tp,u5,q1⟩;rw[y3];exact APPiece.abs_ge_of_absGe (by simp only[_G];rw[<- _CA Prod.snd q1];exact (t tp u5).2.2.2) ⟨j,q5,z5,rfl⟩
  have u7:∀ (k1 k2:Fin 6) (j1 j2:ℕ),
    (k1.1 < 3->j1 < p1)->(3<=k1.1->j1 < g)->(k2.1 < 3->j2 < p1)->(3<=k2.1->j2 < g)->
    _d x1 y1 z1 x2 y2 z2 k1 j1=_d x1 y1 z1 x2 y2 z2 k2 j2->k1=k2∧j1=j2:=by
   intro k1 k2 j1 j2 h11 h12 h21 h22 heq;rcases v5 k1 j1 h11 h12 with ⟨i1,hk1,j7,j4,p6⟩;rcases v5 k2 j2 h21 h22 with ⟨i2,hk2,k4,j9,p7⟩;have y7:(e[i1]).2.sl*(j1:ℤ)+(e[i1]).2.off=(e[i2]).2.sl*(j2:ℤ)+(e[i2]).2.off:=(by rw[<- p6,<- p7,heq]);have p0:=_c0 u9 ⟨j1,j7,j4,rfl⟩ ⟨j2,k4,j9,y7⟩;subst p0;rcases _MM.mp (_GM i1.2) with ⟨tp,u5,q1⟩;exact ⟨hk1.symm.trans hk2,APPiece.index_eq_of_eval_eq (by simp only[_G];rw[<- _CA Prod.snd q1];exact (t tp u5).2.2.1) j7 j4 k4 j9 y7⟩
  have z9:x0%2=0:=(by rcases u3 with h | h<;>(dsimp only[x0,p1];rw[h];split_ifs at z8 ⊢<;>omega))
  clear v5 q6 q9 q4 q3 q0 q8 u8 y0 w u9 e t v6 v4 u2 f x
   hhA j5 j8 k3 j3 j0 k0 v3 v0 w6 w8 u0 u1 v1 z v2 y
   z8 z0 z3 q2 z6 u4 u3
  have k8:6<=p1:=(by omega);have k9:6<=g:=(by omega)
  have hst_ord:p1<=v7∧v7+g<=w5∧w5+g<=w4∧w4+p1<=w2∧w2+p1<=w7∧w7+g=3*p1+3*g+l.sum:=by
   dsimp only[v7,w5,w4,w2,w7];split_ifs<;>omega
  have y8:p1<=L_H∧L_H+l.sum<=3*p1+3*g+l.sum ∧
    (L_H+l.sum<=v7∨v7+g<=L_H)∧(L_H+l.sum<=w5∨w5+g<=L_H) ∧
    (L_H+l.sum<=w4∨w4+p1<=L_H)∧(L_H+l.sum<=w2∨w2+p1<=L_H) ∧
    (L_H+l.sum<=w7∨w7+g<=L_H):=by
   dsimp only[L_H,v7,w5,w4,w2,w7];rcases k5 with h | h | h | h | h<;>(simp only[h,Nat.reduceLeDiff,↓reduceIte];omega)
  have z7:w7=3*p1+2*g+d.h:=(by dsimp only[w7];rw[_IP j6]);have y9:v7=x0:=(by dsimp only[v7,x0];split_ifs<;>omega)
  refine ⟨{
   x1:=x1,y1:=y1,z1:=z1,x2:=x2,y2:=y2,z2:=z2,
   hp1_ge:=k8,hp2_ge:=k9,hx0_even:=z9,
   hx0_ge:=by omega,hx0_le:=by omega,hLH_hi:=y8.2.1,
   hx2_eq:=fun r hr=>by dsimp only[x2];rw[y9],
   hz2_eq:=fun r hr=>by dsimp only[z2];rw[z7];omega,
   reg:=reg,
   hreg_H:=fun u hu=>by dsimp only[reg];rw[_IN (by omega),_IP (by omega)],
   hx1_lt:=fun j hj=>by dsimp only[x1];omega,
   hx1_reg:=fun j hj=>by dsimp only[reg,x1];rw[_IP hj],
   hx1_inj:=fun _ _ _ _ h=>h,
   hy1_lt:=fun j hj=>by have:=w0 j hj;dsimp only[y1];omega,
   hy1_reg:=fun j hj=>by have:=w0 j hj;dsimp only[reg,y1];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IP (by omega)],
   hy1_inj:=fun j1 h1 j2 h2 he=>z4 j1 h1 j2 h2 (by dsimp only[y1] at he;omega),
   hz1_lt:=fun j hj=>by dsimp only[z1];omega,
   hz1_reg:=fun j hj=>by dsimp only[reg,z1];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IP (by omega)],
   hz1_inj:=fun j1 h1 j2 h2 he=>by dsimp only[z1] at he;omega,
   hx2_lt:=fun r hr=>by dsimp only[x2];omega,
   hx2_reg:=fun r hr=>by dsimp only[reg,x2];rw[_IN (by omega),_IN (by omega),_IP (by omega)],
   hy2_lt:=fun r hr=>by have:=w1 r hr;dsimp only[y2];omega,
   hy2_reg:=fun r hr=>by have:=w1 r hr;dsimp only[reg,y2];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IP (by omega)],
   hy2_inj:=fun r1 h1 r2 h2 he=>q7 r1 h1 r2 h2 (by dsimp only[y2] at he;omega),
   hz2_lt:=fun r hr=>by dsimp only[z2];omega,
   hz2_reg:=fun r hr=>by dsimp only[reg,z2];rw[_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega),_IN (by omega)],
   harc_abs:=u6,harc_inj:=u7,
   hneg_ge:=fun ⟨kv,y4⟩ j hlt5 w3 w9=>by
    dsimp only at hlt5 w3 w9
    match kv with
    | 0=>have:=w0 j (w3 (by omega));simp only[_d,x1,y1];omega
    | 1=>have:=w0 j (w3 (by omega));simp only[_d,y1,z1];omega
    | 2=>have:=w3 (by omega);simp only[_d,x1,z1];omega
    | 3=>have:=w1 j (w9 (by omega));simp only[_d,x2,y2];omega
    | 4=>have:=w1 j (w9 (by omega));simp only[_d,y2,z2];omega
    | n+5=>omega
  }⟩
lemma _c5 {b d:List ℕ} (h:b=d) (v:Vert b) :
  Equiv.cast (_CA Vert h) (next v)=next (Equiv.cast (_CA Vert h) v):=by
 subst h;rfl
lemma _f1 {b d:List ℕ} (h:b=d) (v:Vert b) :
  (Equiv.cast (_CA Vert h) v).1.1=v.1.1 ∧
  (Equiv.cast (_CA Vert h) v).2.1=v.2.1:=by
 subst h;exact ⟨rfl,rfl⟩
set_option maxHeartbeats 1200000 in
lemma RegCBase.f53 {v0:List ℕ} {p1 p2 L_H x0:ℕ}
  (B:RegCBase v0 p1 p2 L_H x0) (hG:_CG v0)
  (K s:ℕ) (hs_le:s<=p2) (d:Fin p2 ≃ Fin p2)
  (os:List ℕ) (v9:os.length=s)
  (j9:∀ i (hi:i < os.length),5<=os[i]'hi)
  (j0:os.sum=3*s+2*K)
  (w3:ℕ->ℕ->ℕ)
  (u8:∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3->p≠4->
    w3 i p < K∨(3*p1+3*p2+v0.sum+K<=w3 i p∧w3 i p < 3*p1+3*p2+v0.sum+2*K))
  (z6:∀ i₁ (p0:i₁ < s) p₁,p₁ < os[i₁]'(by omega)->p₁≠2->p₁≠3->p₁≠4->
    ∀ i₂ (p5:i₂ < s) p₂,p₂ < os[i₂]'(by omega)->p₂≠2->p₂≠3->p₂≠4->
    w3 i₁ p₁=w3 i₂ p₂->i₁=i₂∧p₁=p₂)
  (v1 :
    let N0:=3*p1+3*p2+v0.sum
    let u0:=fun (i:ℕ) (hi:i < s) (p:ℕ)=>
      if p=2 then K+B.x2 (d ⟨i,by omega⟩).1
      else if p=3 then K+B.y2 (d ⟨i,by omega⟩).1
      else if p=4 then K+B.z2 (d ⟨i,by omega⟩).1
      else w3 i p
    let u4:=fun (i:ℕ) (hi:i < s) (p:ℕ)=>
      let L:=os[i]'(by omega)
      (u0 i hi ((p+1)%L):ℤ)-(u0 i hi p:ℤ)
    (∀ i₁ (p0:i₁ < s) p₁,p₁ < os[i₁]'(by omega)->p₁≠2->p₁≠3->
      ∀ i₂ (p5:i₂ < s) p₂,p₂ < os[i₂]'(by omega)->p₂≠2->p₂≠3->
      u4 i₁ p0 p₁=u4 i₂ p5 p₂->i₁=i₂∧p₁=p₂) ∧
    (∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3->
      (u4 i hi p > (N0-1:ℕ) ∨
       u4 i hi p < -((N0-1 - (p1+p2):ℕ):ℤ)) ∧
      (∀ u (_hu:s<=u) (k0:u < p2),
        u4 i hi p≠(B.x2 (d ⟨u,k0⟩).1:ℤ)-(B.z2 (d ⟨u,k0⟩).1:ℤ)))) :
  let ks':=v0++List.replicate (p1+(p2-s)) 3++os;let y:=v0.length;let e:=p1+(p2-s)
  let o:Vert ks'->ℕ:=fun v=>
    if h1:v.1.1 < y then
      K+L_H+(hG.choose ⟨⟨v.1.1,h1⟩,⟨v.2.1,by
        have v6:=v.2.2;simp only[_G] at v6 ⊢
        have hL:ks'[v.1.1]'v.1.2=v0[v.1.1]'h1:=by
          simp only[ks'];rw[_GL (by simp;omega),_GL h1]
        omega⟩⟩:ℕ)
    else if h2:v.1.1 < y+e then
      let z5:=v.1.1-y
      if hidx:z5 < p1 then K+(if v.2.1=0 then B.x1 z5 else if v.2.1=1 then B.y1 z5 else B.z1 z5)
      else let r:=(d ⟨s+(z5-p1),by dsimp only[z5,e] at h2 hidx ⊢;omega⟩).1
        K+(if v.2.1=0 then B.x2 r else if v.2.1=1 then B.y2 r else B.z2 r)
    else
      let i:=v.1.1-(y+e)
      if v.2.1=2 then K+B.x2 (d ⟨i,by have:=v.1.2;simp[ks',v9] at this;omega⟩).1
      else if v.2.1=3 then K+B.y2 (d ⟨i,by have:=v.1.2;simp[ks',v9] at this;omega⟩).1
      else if v.2.1=4 then K+B.z2 (d ⟨i,by have:=v.1.2;simp[ks',v9] at this;omega⟩).1
      else w3 i v.2.1
  ∃ f:Vert ks' ≃ Fin ks'.sum,(∀ v,(f v:ℕ)=o v) ∧
    _IJ (fun v=>((f (next v):ℕ):ℤ)-(f v:ℕ)):=by
 intro ks' y e o;let fH:=hG.choose;have k3:=hG.choose_spec;let h:=v0.sum;let N0:=3*p1+3*p2+h;let M:=N0+2*K
 have vv4:ks'.sum=M:=by
  simp only[ks',M,N0,h,_SA,_SR,smul_eq_mul,j0];omega
 have hlen_ks':ks'.length=y+e+s:=by
  simp only[ks',y,e,_LA,_LR,v9]
 have w7:∀ c (hc:c < y),ks'[c]'(by omega)=v0[c]'hc:=fun c hc=>by
  simp only[ks'];rw[_GL (by simp;omega),_GL hc]
 have q9:∀ c (h1:¬ c < y) (h2:c < y+e),ks'[c]'(by omega)=3:=fun c h1 h2=>by
  simp only[ks'];rw[_GL (by simp;omega),_GR (by omega),_GE]
 have w0:∀ c (h2:¬ c < y+e) (hc:c < ks'.length),ks'[c]'hc=os[c-(y+e)]'(by omega):=fun c h2 hc=>by
  simp only[ks'];rw[_GR (by simp;omega)];congr 1;simp[y,e]
 have z4:∀ v:Vert ks',o v < M:=by
  intro v;have q8:=v.1.2;have v6:=v.2.2;dsimp only[o]
  by_cases h1:v.1.1 < y
  . rw[_DP h1];have y3:(fH ⟨⟨v.1.1,h1⟩,⟨v.2.1,by have hL:=w7 v.1.1 h1;simp only[_G] at v6 ⊢;omega⟩⟩:ℕ) < h:=(fH _).2
    have:=B.hLH_hi;omega
  . rw[_DN h1];by_cases h2:v.1.1 < y+e
    . rw[_DP h2];by_cases hp:v.1.1-y < p1
      . rw[_DP hp];split_ifs
        . have:=B.hx1_lt _ hp;omega
        . have:=B.hy1_lt _ hp;omega
        . have:=B.hz1_lt _ hp;omega
      . rw[_DN hp];have hr:=(d ⟨s+(v.1.1-y-p1),by omega⟩).2;split_ifs
        . have:=B.hx2_lt _ hr;omega
        . have:=B.hy2_lt _ hr;omega
        . have:=B.hz2_lt _ hr;omega
    . rw[_DN h2];have hi:v.1.1-(y+e) < s:=by omega
      have hr:=(d ⟨v.1.1-(y+e),by omega⟩).2
      have p7:v.2.1 < os[v.1.1-(y+e)]'(by omega):=by
        have:=w0 v.1.1 h2 q8;simp only[_G] at v6;omega
      split_ifs with p2' p3' p4'
      . have:=B.hx2_lt _ hr;omega
      . have:=B.hy2_lt _ hr;omega
      . have:=B.hz2_lt _ hr;omega
      . rcases u8 _ hi v.2.1 p7 p2' p3' p4' with y3 |⟨_,y3⟩<;>omega
 let y6:ℕ->ℕ:=fun x=>if x < K∨N0+K<=x then 0 else 1+(B.reg (x-K)).1
 let z3:Vert ks'->ℕ:=fun v=>
  if v.1.1 < y then 1
  else if v.1.1 < y+e then
    if v.1.1-y < p1 then (if v.2.1=0 then 2 else if v.2.1=1 then 3 else 4)
    else (if v.2.1=0 then 5 else if v.2.1=1 then 6 else 7)
  else if v.2.1=2 then 5 else if v.2.1=3 then 6 else if v.2.1=4 then 7 else 0
 have z:∀ x,x < N0->y6 (K+x)=1+(B.reg x).1:=fun x hx=>by
  dsimp only[y6];rw[_IN (by omega),_SC]
 have j8:∀ v:Vert ks',y6 (o v)=z3 v:=by
  intro v;have q8:=v.1.2;have v6:=v.2.2;dsimp only[o,z3]
  by_cases h1:v.1.1 < y
  . rw[_DP h1,_IP h1];have hf:(fH ⟨⟨v.1.1,h1⟩,⟨v.2.1,by have hL:=w7 v.1.1 h1;simp only[_G] at v6 ⊢;omega⟩⟩:ℕ) < h:=(fH _).2
    have:=B.hLH_hi;rw[Nat.add_assoc,z _ (by omega),B.hreg_H _ hf];rfl
  . rw[_DN h1,_IN h1];by_cases h2:v.1.1 < y+e
    . rw[_DP h2,_IP h2];by_cases hp:v.1.1-y < p1
      . rw[_DP hp,_IP hp]
        by_cases q0:v.2.1=0
        . rw[_IP q0,_IP q0,z _ (B.hx1_lt _ hp),B.hx1_reg _ hp];rfl
        . rw[_IN q0,_IN q0];by_cases q1:v.2.1=1
          . rw[_IP q1,_IP q1,z _ (B.hy1_lt _ hp),B.hy1_reg _ hp];rfl
          . rw[_IN q1,_IN q1,z _ (B.hz1_lt _ hp),B.hz1_reg _ hp];rfl
      . rw[_DN hp,_IN hp];have hr:=(d ⟨s+(v.1.1-y-p1),by omega⟩).2
        by_cases q0:v.2.1=0
        . rw[_IP q0,_IP q0,z _ (B.hx2_lt _ hr),B.hx2_reg _ hr];rfl
        . rw[_IN q0,_IN q0];by_cases q1:v.2.1=1
          . rw[_IP q1,_IP q1,z _ (B.hy2_lt _ hr),B.hy2_reg _ hr];rfl
          . rw[_IN q1,_IN q1,z _ (B.hz2_lt _ hr),B.hz2_reg _ hr];rfl
    . rw[_DN h2,_IN h2];have hi:v.1.1-(y+e) < s:=by omega
      have hr:=(d ⟨v.1.1-(y+e),by omega⟩).2
      have p7:v.2.1 < os[v.1.1-(y+e)]'(by omega):=by
        have:=w0 v.1.1 h2 q8;simp only[_G] at v6;omega
      by_cases q2:v.2.1=2
      . rw[_IP q2,_IP q2,z _ (B.hx2_lt _ hr),B.hx2_reg _ hr];rfl
      . rw[_IN q2,_IN q2];by_cases q3:v.2.1=3
        . rw[_IP q3,_IP q3,z _ (B.hy2_lt _ hr),B.hy2_reg _ hr];rfl
        . rw[_IN q3,_IN q3];by_cases q4:v.2.1=4
          . rw[_IP q4,_IP q4,z _ (B.hz2_lt _ hr),B.hz2_reg _ hr];rfl
          . rw[_IN q4,_IN q4];dsimp only[y6];rcases u8 _ hi v.2.1 p7 q2 q3 q4 with y3 |⟨hge,_⟩
            . rw[_IP (Or.inl y3)]
            . rw[_IP (Or.inr hge)]
 have y9:_IJ o:=by
  refine _r9 o z3 y6 j8 ?_;intro g l t q;have q8:=g.1.2;have v6:=l.1.2;have k5:=g.2.2;have j7:=l.2.2
  have n:∀ {a b:ℕ} (ha:a < p2) (hb:b < p2),
      (d ⟨a,ha⟩).1=(d ⟨b,hb⟩).1->a=b:=fun ha hb h=>
    _CA Fin.val (d.injective (Fin.ext h))
  dsimp only[z3] at t;dsimp only[o] at q
  by_cases h1:g.1.1 < y<;>by_cases k1:l.1.1 < y
  . rw[_DP h1,_DP k1] at q;let y0:Vert v0:=⟨⟨g.1.1,h1⟩,⟨g.2.1,by have hL:=w7 g.1.1 h1;simp only[_G] at k5 ⊢;omega⟩⟩;let y4:Vert v0:=⟨⟨l.1.1,k1⟩,⟨l.2.1,by have hL:=w7 l.1.1 k1;simp only[_G] at j7 ⊢;omega⟩⟩;change K+L_H+(fH y0:ℕ)=K+L_H+(fH y4:ℕ) at q;have hu:y0=y4:=fH.injective (Fin.ext (by omega));exact _s (_CA (fun x=>x.1.1) hu) (_CA (fun x=>x.2.1) hu)
  . rw[_IP h1,_IN k1] at t;split_ifs at t<;>omega
  . rw[_IN h1,_IP k1] at t;split_ifs at t<;>omega
  . rw[_DN h1,_DN k1] at q;rw[_IN h1,_IN k1] at t
    by_cases h2:g.1.1 < y+e<;>by_cases k2:l.1.1 < y+e
    . rw[_DP h2,_DP k2] at q;rw[_IP h2,_IP k2] at t;have hl1:=q9 g.1.1 h1 h2;have hl2:=q9 l.1.1 k1 k2;simp only[_G] at k5 j7
      by_cases v5':g.1.1-y < p1<;>by_cases v4':l.1.1-y < p1
      . rw[_DP v5',_DP v4'] at q;rw[_IP v5',_IP v4'] at t;split_ifs at q t<;>try omega
        . have:=B.hx1_inj _ v5' _ v4' (by omega);exact _s (by omega) (by omega)
        . have:=B.hy1_inj _ v5' _ v4' (by omega);exact _s (by omega) (by omega)
        . have:=B.hz1_inj _ v5' _ v4' (by omega);exact _s (by omega) (by omega)
      . rw[_IP v5',_IN v4'] at t;split_ifs at t<;>omega
      . rw[_IN v5',_IP v4'] at t;split_ifs at t<;>omega
      . rw[_DN v5',_DN v4'] at q;rw[_IN v5',_IN v4'] at t;have ha:s+(g.1.1-y-p1) < p2:=(by omega);have hb:s+(l.1.1-y-p1) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;split_ifs at q t<;>try omega
        . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
        . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;exact _s (by omega) (by omega)
        . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
    . rw[_DP h2,_DN k2] at q;rw[_IP h2,_IN k2] at t
      by_cases v5':g.1.1-y < p1
      . rw[_IP v5'] at t;split_ifs at t<;>omega
      . rw[_DN v5'] at q;rw[_IN v5'] at t;have ha:s+(g.1.1-y-p1) < p2:=(by omega);have hb:l.1.1-(y+e) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;split_ifs at q t<;>try omega
        . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);omega
        . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;omega
        . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);omega
    . rw[_DN h2,_DP k2] at q;rw[_IN h2,_IP k2] at t
      by_cases v4':l.1.1-y < p1
      . rw[_IP v4'] at t;split_ifs at t<;>omega
      . rw[_DN v4'] at q;rw[_IN v4'] at t;have ha:g.1.1-(y+e) < p2:=(by omega);have hb:s+(l.1.1-y-p1) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;split_ifs at q t<;>try omega
        . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);omega
        . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;omega
        . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);omega
    . rw[_DN h2,_DN k2] at q;rw[_IN h2,_IN k2] at t;have hi1:g.1.1-(y+e) < s:=(by omega);have hi2:l.1.1-(y+e) < s:=(by omega);have ha:g.1.1-(y+e) < p2:=(by omega);have hb:l.1.1-(y+e) < p2:=(by omega);have v8:=(d ⟨_,ha⟩).2;have v7:=(d ⟨_,hb⟩).2;have y5:g.2.1 < os[g.1.1-(y+e)]'(by omega):=(by have:=w0 g.1.1 h2 q8;simp only[_G] at k5;omega);have u9:l.2.1 < os[l.1.1-(y+e)]'(by omega):=(by have:=w0 l.1.1 k2 v6;simp only[_G] at j7;omega);split_ifs at q t<;>try omega
      . have:=B.hx2_eq _ v8;have:=B.hx2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
      . have:=B.hy2_inj _ v8 _ v7 (by omega);have:=n ha hb this;exact _s (by omega) (by omega)
      . have:=B.hz2_eq _ v8;have:=B.hz2_eq _ v7;have:=n ha hb (by omega);exact _s (by omega) (by omega)
      . have ⟨vv2,y8⟩:=z6 _ hi1 _ y5 (by omega) (by omega) (by omega) _ hi2 _ u9 (by omega) (by omega) (by omega) q;exact _s (by omega) y8
 have k9:∀ v:Vert ks',
    (∃ u:Vert v0,v.1.1=u.1.1∧v.2.1=u.2.1 ∧
      ((o (next v):ℕ):ℤ)-(o v:ℕ)=((fH (next u):ℕ):ℤ)-(fH u:ℕ)) ∨
    (∃ (kd:Fin 6) (j:ℕ),
      (kd.1 < 3->j < p1∧v.1.1=y+j∧v.2.1=kd.1) ∧
      (3<=kd.1->∃ u:Fin p2,j=(d u).1 ∧
        ((s<=u.1∧v.1.1=y+p1+(u.1-s)∧v.2.1=kd.1-3) ∨
         (u.1 < s∧kd.1 < 5∧v.1.1=y+e+u.1∧v.2.1=kd.1-1))) ∧
      ((o (next v):ℕ):ℤ)-(o v:ℕ)=_d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j) ∨
    (∃ h2:¬ v.1.1 < y+e,v.2.1≠2∧v.2.1≠3 ∧
      let i:=v.1.1-(y+e);let hi:i < s:=(by have:=v.1.2;omega);let L:=os[i]'(by omega)
      let u0:=fun p=>if p=2 then K+B.x2 (d ⟨i,by omega⟩).1
        else if p=3 then K+B.y2 (d ⟨i,by omega⟩).1
        else if p=4 then K+B.z2 (d ⟨i,by omega⟩).1 else w3 i p
      v.2.1 < L∧((o (next v):ℕ):ℤ)-(o v:ℕ)=(u0 ((v.2.1+1)%L):ℤ)-(u0 v.2.1:ℤ)):=by
  intro v;have q8:=v.1.2;have v6:=v.2.2
  have u3:(next v).2.1=(v.2.1+1)%ks'[v.1.1]'v.1.2:=by
    dsimp only[next];rw[_j];simp only[_G] at v6 ⊢;split_ifs with y3
    . exact (Nat.mod_eq_of_lt y3).symm
    . have:v.2.1+1=ks'[v.1.1]'v.1.2:=by omega
      rw[this,Nat.mod_self]
  by_cases h1:v.1.1 < y
  . left;have hL:=w7 v.1.1 h1;simp only[_G] at v6;let u:Vert v0:=⟨⟨v.1.1,h1⟩,⟨v.2.1,by simp only[_G];omega⟩⟩;refine ⟨u,rfl,rfl,?_⟩
    have vv1:(next v).2.1=(next u).2.1:=by
      have k0:=u.2.2;simp only[_G] at k0;rw[u3,hL];dsimp only[next];rw[_j];simp only[_G];split_ifs with y3
      . exact Nat.mod_eq_of_lt y3
      . have:u.2.1+1=v0[u.1.1]'u.1.2:=by omega
        rw[show v.2.1=u.2.1 from rfl,this,Nat.mod_self]
    have hg1:o v=K+L_H+(fH u:ℕ):=(by dsimp only[o];rw[_DP h1])
    have hg2:o (next v)=K+L_H+(fH (next u):ℕ):=by
      dsimp only[o];rw[_DP (show (next v).1.1 < y from h1)]
      have v2:(⟨⟨(next v).1.1,h1⟩,⟨(next v).2.1,by
          have v6':=(next v).2.2;simp only[_G] at v6' ⊢;have hL':ks'[(next v).1.1]'(next v).1.2=v0[(next v).1.1]'h1:=w7 (next v).1.1 h1
          omega⟩⟩:Vert v0)=next u:=_s rfl vv1
      rw[v2]
    rw[hg1,hg2];push_cast;ring
  . by_cases h2:v.1.1 < y+e
    . right;left;have hL:=q9 v.1.1 h1 h2;simp only[_G] at v6;have hv2_3:v.2.1 < 3:=(by omega);have w6:(next v).1.1=v.1.1:=rfl;have w4:(next v).2.1=(v.2.1+1)%3:=(by rw[u3,hL])
      by_cases hp:v.1.1-y < p1
      . refine ⟨⟨v.2.1,by omega⟩,v.1.1-y,fun _=>⟨hp,by omega,rfl⟩,fun h=>by dsimp only at h;omega,?_⟩
        have hg:∀ w:Vert ks',w.1.1=v.1.1->
            o w=K+(if w.2.1=0 then B.x1 (v.1.1-y) else if w.2.1=1 then B.y1 (v.1.1-y) else B.z1 (v.1.1-y)):=fun w hw=>by
          dsimp only[o];rw[_DN (by omega),_DP (by omega),_DP (by omega),hw]
        rw[hg v rfl,hg (next v) w6,w4]
        have:v.2.1=0∨v.2.1=1∨v.2.1=2:=by omega
        rcases this with vp | vp | vp<;>simp[vp,_d]
      . let u:Fin p2:=⟨s+(v.1.1-y-p1),by omega⟩;refine ⟨⟨3+v.2.1,by omega⟩,(d u).1,fun h=>by dsimp only at h;omega,fun _=>⟨u,rfl,Or.inl ⟨by dsimp only[u];omega,by dsimp only[u];omega,by dsimp only;omega⟩⟩,?_⟩
        have hg:∀ w:Vert ks',w.1.1=v.1.1->
            o w=K+(if w.2.1=0 then B.x2 (d u).1 else if w.2.1=1 then B.y2 (d u).1 else B.z2 (d u).1):=fun w hw=>by
          dsimp only[o];rw[_DN (by omega),_DP (by omega),_DN (by omega)];simp only[hw,u]
        rw[hg v rfl,hg (next v) w6,w4]
        have:v.2.1=0∨v.2.1=1∨v.2.1=2:=by omega
        rcases this with vp | vp | vp<;>simp[vp,_d]
    . have hi:v.1.1-(y+e) < s:=(by omega);have hL:=w0 v.1.1 h2 q8;simp only[_G] at v6;have hL5:5<=os[v.1.1-(y+e)]'(by omega):=j9 _ (by omega);have w6:(next v).1.1=v.1.1:=rfl;have w4:(next v).2.1=(v.2.1+1)%os[v.1.1-(y+e)]'(by omega):=(by rw[u3,hL])
      have hg:∀ w:Vert ks',w.1.1=v.1.1->
          o w=(if w.2.1=2 then K+B.x2 (d ⟨v.1.1-(y+e),by omega⟩).1
            else if w.2.1=3 then K+B.y2 (d ⟨v.1.1-(y+e),by omega⟩).1
            else if w.2.1=4 then K+B.z2 (d ⟨v.1.1-(y+e),by omega⟩).1
            else w3 (v.1.1-(y+e)) w.2.1):=fun w hw=>by
        dsimp only[o];rw[_DN (by omega),_DN (by omega)];simp only[hw]
      by_cases vp2:v.2.1=2
      . right;left;let u:Fin p2:=⟨v.1.1-(y+e),by omega⟩;refine ⟨⟨3,by decide⟩,(d u).1,fun h=>by dsimp only at h;omega,fun _=>⟨u,rfl,Or.inr ⟨by dsimp only[u];omega,by decide,by dsimp only[u];omega,by dsimp only;omega⟩⟩,?_⟩;rw[hg v rfl,hg (next v) w6,w4,vp2,Nat.mod_eq_of_lt (by omega)];simp[_d,u]
      . by_cases vp3:v.2.1=3
        . right;left;let u:Fin p2:=⟨v.1.1-(y+e),by omega⟩;refine ⟨⟨4,by decide⟩,(d u).1,fun h=>by dsimp only at h;omega,fun _=>⟨u,rfl,Or.inr ⟨by dsimp only[u];omega,by decide,by dsimp only[u];omega,by dsimp only;omega⟩⟩,?_⟩;rw[hg v rfl,hg (next v) w6,w4,vp3,Nat.mod_eq_of_lt (by omega)];simp[_d,u]
        . right;right;refine ⟨h2,vp2,vp3,by omega,?_⟩;rw[hg v rfl,hg (next v) w6,w4]
 have q6:_IJ (fun v:Vert ks'=>((o (next v):ℕ):ℤ)-(o v:ℕ)):=by
  intro g l q;dsimp only[] at q
  have w9:∀ u:Vert v0,|((fH (next u):ℕ):ℤ)-(fH u:ℕ)| < (h:ℤ):=fun u=>by
    have h1:=(fH u).2;have h2:=(fH (next u)).2;rw[abs_lt];constructor<;>omega
  have v3:∀ (kd:Fin 6) (j:ℕ),(kd.1 < 3->j < p1)->(3<=kd.1->j < p2)->
      (h:ℤ)<=|_d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j| ∧
      _d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j<=(N0-1:ℕ) ∧
      (kd.1 < 5->-((N0-1 - (p1+p2):ℕ):ℤ)<=_d B.x1 B.y1 B.z1 B.x2 B.y2 B.z2 kd j):=by
    intro kd j w1 w2;have ha:=B.harc_abs kd j w1 w2;refine ⟨ha.1,?_,fun h5=>B.hneg_ge kd j h5 w1 w2⟩;fin_cases kd<;>simp only[_d]
    . have:=B.hy1_lt j (w1 (by decide));omega
    . have:=B.hz1_lt j (w1 (by decide));omega
    . have:=B.hx1_lt j (w1 (by decide));omega
    . have:=B.hy2_lt j (w2 (by decide));omega
    . have:=B.hz2_lt j (w2 (by decide));omega
    . have:=B.hx2_lt j (w2 (by decide));omega
  rcases k9 g with ⟨y0,vv9,vv6,u5⟩|⟨w5,j1,k7,z8,u5⟩|⟨h1o,j4,j6,y5,u5⟩<;>
  rcases k9 l with ⟨y4,vv3,vv8,u6⟩|⟨w8,j2,k8,k4,u6⟩|⟨h2o,j3,k6,u9,u6⟩
  . rw[u5,u6] at q;have hu:=k3 q;exact _s (by rw[vv9,vv3,hu]) (by rw[vv6,vv8,hu])
  . rw[u5,u6] at q;have w1:w8.1 < 3->j2 < p1:=fun h=>(k8 h).1
    have w2:3<=w8.1->j2 < p2:=fun h=>by rcases k4 h with ⟨u,rfl,_⟩;exact (d u).2
    have h1:=w9 y0;have h2:=(v3 w8 j2 w1 w2).1;rw[abs_lt] at h1;rw[le_abs] at h2;dsimp only[h] at h1 h2;omega
  . rw[u5,u6] at q;have h1:=w9 y0;have ho:=(v1.2 (l.1.1-(y+e)) (by have:=l.1.2;omega) l.2.1 u9 j3 k6).1;dsimp only[] at ho;rw[<- q] at ho;have v5:=B.hp1_ge;have v4:=B.hp2_ge;rw[abs_lt] at h1;dsimp only[N0,h] at h1 ho;rcases ho with ho | ho<;>omega
  . rw[u5,u6] at q;have w1:w5.1 < 3->j1 < p1:=fun h=>(k7 h).1
    have w2:3<=w5.1->j1 < p2:=fun h=>by rcases z8 h with ⟨u,rfl,_⟩;exact (d u).2
    have h2:=w9 y4;have h1:=(v3 w5 j1 w1 w2).1;rw[abs_lt] at h2;rw[le_abs] at h1;dsimp only[h] at h1 h2;omega
  . rw[u5,u6] at q;have z0:w5.1 < 3->j1 < p1:=fun h=>(k7 h).1
    have q5:3<=w5.1->j1 < p2:=fun h=>by rcases z8 h with ⟨u,rfl,_⟩;exact (d u).2
    have q7:w8.1 < 3->j2 < p1:=fun h=>(k8 h).1
    have y7:3<=w8.1->j2 < p2:=fun h=>by rcases k4 h with ⟨u,rfl,_⟩;exact (d u).2
    have ⟨vv0,vv7⟩:=B.harc_inj w5 w8 j1 j2 z0 q5 q7 y7 q;subst vv0;subst vv7
    by_cases h3:w5.1 < 3
    . have ⟨_,hc1,v5⟩:=k7 h3;have ⟨_,hc2,v4⟩:=k8 h3;exact _s (by omega) (by omega)
    . rcases z8 (by omega) with ⟨u1,hu1,hc1 | hc1⟩<;>rcases k4 (by omega) with ⟨u2,k0,hc2 | hc2⟩
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;exact _s (by omega) (by omega)
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;omega
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;omega
      . have v2:u1=u2:=d.injective (Fin.ext (by omega));subst v2;exact _s (by omega) (by omega)
  . rw[u5,u6] at q;have z0:w5.1 < 3->j1 < p1:=fun h=>(k7 h).1
    have q5:3<=w5.1->j1 < p2:=fun h=>by rcases z8 h with ⟨u,rfl,_⟩;exact (d u).2
    have hb:=v3 w5 j1 z0 q5;have ho:=v1.2 (l.1.1-(y+e)) (by have:=l.1.2;omega) l.2.1 u9 j3 k6;dsimp only[] at ho
    by_cases h5:w5.1 < 5
    . have z9:=hb.2.2 h5;have u7:=ho.1;rw[<- q] at u7;rcases u7 with u7 | u7<;>(dsimp only[N0,h] at hb z9 u7 ⊢;omega)
    . have j5:w5=⟨5,by decide⟩:=Fin.ext (by have:=w5.2;dsimp only;omega);rcases z8 (by omega) with ⟨u,rfl,⟨p8,_,_⟩|⟨_,vv5,_,_⟩⟩
      . have p6:=ho.2 u.1 p8 u.2;rw[j5] at q;simp only[_d] at q;exact absurd q.symm p6
      . omega
  . rw[u5,u6] at q;have h2:=w9 y4;have ho:=(v1.2 (g.1.1-(y+e)) (by have:=g.1.2;omega) g.2.1 y5 j4 j6).1;dsimp only[] at ho;rw[q] at ho;have v5:=B.hp1_ge;have v4:=B.hp2_ge;rw[abs_lt] at h2;dsimp only[N0,h] at h2 ho;rcases ho with ho | ho<;>omega
  . rw[u5,u6] at q;have q7:w8.1 < 3->j2 < p1:=fun h=>(k8 h).1
    have y7:3<=w8.1->j2 < p2:=fun h=>by rcases k4 h with ⟨u,rfl,_⟩;exact (d u).2
    have hb:=v3 w8 j2 q7 y7;have ho:=v1.2 (g.1.1-(y+e)) (by have:=g.1.2;omega) g.2.1 y5 j4 j6;dsimp only[] at ho
    by_cases h5:w8.1 < 5
    . have z9:=hb.2.2 h5;have u7:=ho.1;rw[q] at u7;rcases u7 with u7 | u7<;>(dsimp only[N0,h] at hb z9 u7 ⊢;omega)
    . have j5:w8=⟨5,by decide⟩:=Fin.ext (by have:=w8.2;dsimp only;omega);rcases k4 (by omega) with ⟨u,rfl,⟨p8,_,_⟩|⟨_,vv5,_,_⟩⟩
      . have p6:=ho.2 u.1 p8 u.2;rw[j5] at q;simp only[_d] at q;exact absurd q p6
      . omega
  . rw[u5,u6] at q
    have ⟨vv2,y8⟩:=v1.1 (g.1.1-(y+e)) (by have:=g.1.2;omega) g.2.1 y5 j4 j6
      (l.1.1-(y+e)) (by have:=l.1.2;omega) l.2.1 u9 j3 k6 q
    exact _s (by omega) y8
 let z7:Vert ks'->Fin ks'.sum:=fun v=>⟨o v,by rw[vv4];exact z4 v⟩;have p9:Fintype.card (Vert ks')=Fintype.card (Fin ks'.sum):=(by rw[_d0,Fintype.card_fin])
 refine ⟨Equiv.ofBijective z7 ((Fintype.bijective_iff_injective_and_card z7).mpr
  ⟨fun _ _ h=>y9 (_CA Fin.val h),p9⟩),fun v=>rfl,?_⟩
 intro g l he;exact q6 (by simpa[z7] using he)
def _h0 (e s q:ℕ) (hq:q<=s) (hs:s<=e):Fin e ≃ Fin e where
 toFun x:=
  if b:x.1 < s-q then ⟨q+x.1,by omega⟩
  else if d:x.1 < s then ⟨x.1-(s-q),by omega⟩
  else x
 invFun x:=
  if b:x.1 < q then ⟨s-q+x.1,by omega⟩
  else if d:x.1 < s then ⟨x.1-q,by omega⟩
  else x
 left_inv x:=by
  ext;by_cases b:x.1 < s-q
  . simp only[_DP b,_DN (by omega:¬ q+x.1 < q),_DP (by omega:q+x.1 < s)];omega
  . by_cases d:x.1 < s
    . simp only[_DN b,_DP d,_DP (by omega:x.1-(s-q) < q)];omega
    . simp only[_DN b,_DN (by omega:¬ x.1 < q),_DN (by omega:¬ x.1 < s)]
 right_inv x:=by
  ext;by_cases b:x.1 < q
  . simp only[_DP b,_DN (by omega:¬ s-q+x.1 < s-q),_DP (by omega:s-q+x.1 < s)];omega
  . by_cases d:x.1 < s
    . simp only[_DN b,_DP d,_DP (by omega:x.1-q < s-q)];omega
    . simp only[_DN b,_DN (by omega:¬ x.1 < s-q),_DN (by omega:¬ x.1 < s)]
lemma RegCBase.toGDL {b:List ℕ} {g e L_H n:ℕ}
  (B:RegCBase b g e L_H n) (o:_CG b) :
  _CG (b++List.replicate (g+e) 3):=by
 have ⟨f,_,d⟩:=B.f53 o 0 0 (Nat.zero_le _) (Equiv.refl _) [] rfl
  (fun _ h=>by simp at h) (by simp) (fun _ _=>0)
  (fun _ h=>by omega) (fun _ h=>by omega)
  ⟨fun _ h=>by omega,fun _ h=>by omega⟩
 have l:b++List.replicate (g+(e-0)) 3++[]=b++List.replicate (g+e) 3:=(by simp);rw[<- l];exact ⟨f,d⟩
set_option maxHeartbeats 2400000 in
lemma RegCBase.f54 {n:List ℕ} {p1 p2 L_H x0:ℕ}
   (B:RegCBase n p1 p2 L_H x0) (hG:_CG n)
   (s q:ℕ) (u1:q<=s) (v7:s<=p2) (Bo To:ℕ->ℕ)
   (d:∀ r < s,1<=Bo r∧Bo r<=s) (e:∀ r < s,1<=To r∧To r<=s)
   (w3:∀ y < s,∀ z < s,Bo y=Bo z->y=z)
   (v9:∀ y < s,∀ z < s,To y=To z->y=z)
   (u3:∀ r < q,Bo r=s-r∧To r=s-1 - r)
   (w5:∀ y < s,∀ z < s,Bo y+To y=Bo z+To z->y=z)
   (w0:∀ y < s,∀ z < s,(y:ℤ)-(Bo y:ℤ)=(z:ℤ)-(Bo z:ℤ)->y=z)
   (v8:∀ y < s,∀ z < s,(y:ℤ)-(To y:ℤ)=(z:ℤ)-(To z:ℤ)->y=z)
   (v2:∀ y < s,∀ z < s,(y:ℤ)-(Bo y:ℤ)≠(x0:ℤ)+(z:ℤ)-(To z:ℤ))
   (v0:∀ r < s,(x0:ℤ)+(r:ℤ)-(To r:ℤ) < ((p1+p2:ℕ):ℤ))
   (w9:∀ r < s,(r:ℤ)-(To r:ℤ) < 2*(s:ℤ)) :
   _SU (n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5) (List.replicate q 5):=by
 let N0:=3*p1+3*p2+n.sum;let t:=_h0 p2 s q u1 v7;let o:ℕ->ℕ:=fun i=>if i < s-q then q+i else i-(s-q)
 have v3:∀ i (hi:i < s),(t ⟨i,by omega⟩).1=o i:=fun i hi=>by
   dsimp only[t,_h0,Equiv.coe_fn_mk,o]
   by_cases h1:i < s-q
   . rw[_DP h1,_IP h1]
   . rw[_DN h1,_DP hi,_IN h1]
 have b:∀ i < s,o i < s:=fun i hi=>by dsimp only[o];split_ifs<;>omega
 have l:∀ i1 < s,∀ i2 < s,o i1=o i2->i1=i2:=fun i1 h1 i2 h2 he=>by
   dsimp only[o] at he;split_ifs at he<;>omega
 have v5:∀ u (hu:s<=u) (v4:u < p2),(t ⟨u,v4⟩).1=u:=fun u hu v4=>by
   dsimp only[t,_h0,Equiv.coe_fn_mk];rw[_DN (by omega),_DN (by omega)]
 let os:=List.replicate (s-q) 5++List.replicate q 5;have v1:os=List.replicate s 5:=(by dsimp only[os];rw[<- List.replicate_add,show s-q+q=s by omega]);have v6:os.length=s:=(by rw[v1,_LR])
 have g:∀ i (hi:i < os.length),os[i]'hi=5:=fun i hi=>by simp[v1]
 let x:ℕ->ℕ->ℕ:=fun i p=>if p=0 then s-Bo (o i) else N0+s-1+To (o i);have w4:=B.hp1_ge;have w2:=B.hp2_ge;have hx0:=B.hx0_ge
 have ⟨f,w6,w7⟩:=B.f53 hG s s v7 t os v6
   (fun i hi=>by rw[g i hi]) (by rw[v1,_SR,smul_eq_mul];omega) x
   (fun i hi p hp p2' p3' p4'=>by
     rw[g i (by omega)] at hp;have:=d _ (b i hi);have:=e _ (b i hi)
     dsimp only[x];split_ifs<;>omega)
   (fun i1 h1 p1' w4' a1 b1 c1 i2 h2 p2' w2' a2 b2 c2 he=>by
     rw[g i1 (by omega)] at w4';rw[g i2 (by omega)] at w2'
     have:=d _ (b i1 h1);have:=e _ (b i1 h1)
     have:=d _ (b i2 h2);have:=e _ (b i2 h2)
     dsimp only[x] at he;split_ifs at he<;>try omega
     . exact ⟨l i1 h1 i2 h2 (w3 _ (b i1 h1) _ (b i2 h2) (by omega)),by omega⟩
     . exact ⟨l i1 h1 i2 h2 (v9 _ (b i1 h1) _ (b i2 h2) (by omega)),by omega⟩)
   (by
     have hd:∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3->
         ((if (p+1)%os[i]'(by omega)=2 then s+B.x2 (t ⟨i,by omega⟩).1
          else if (p+1)%os[i]'(by omega)=3 then s+B.y2 (t ⟨i,by omega⟩).1
          else if (p+1)%os[i]'(by omega)=4 then s+B.z2 (t ⟨i,by omega⟩).1
          else x i ((p+1)%os[i]'(by omega)):ℕ):ℤ) -
         ((if p=2 then s+B.x2 (t ⟨i,by omega⟩).1
          else if p=3 then s+B.y2 (t ⟨i,by omega⟩).1
          else if p=4 then s+B.z2 (t ⟨i,by omega⟩).1 else x i p:ℕ):ℤ)=
         if p=0 then ((N0-1:ℕ):ℤ)+(Bo (o i):ℤ)+(To (o i):ℤ)
         else if p=1 then -((N0-1:ℕ):ℤ)+(x0:ℤ)+(o i:ℤ)-(To (o i):ℤ)
         else -((N0-1:ℕ):ℤ)+(o i:ℤ)-(Bo (o i):ℤ):=by
       intro i hi p hp p2' p3';rw[g i (by omega)] at hp ⊢;have hr:=b i hi;have u6:=v3 i hi;have hx:=B.hx2_eq (o i) (by omega);have hz:=B.hz2_eq (o i) (by omega)
       have:=d _ hr;have:=e _ hr
       have u2:p=0∨p=1∨p=4:=(by omega)
       rcases u2 with rfl | rfl | rfl <;>
         simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,u6,x,hx,hz]<;>dsimp only[N0]<;>omega
     constructor
     . intro i1 h1 p1' w4' a1 b1 i2 h2 p2' w2' a2 b2 he;dsimp only[] at he;rw[hd i1 h1 p1' w4' a1 b1,hd i2 h2 p2' w2' a2 b2] at he;rw[g i1 (by omega)] at w4';rw[g i2 (by omega)] at w2';have y:=b i1 h1;have z:=b i2 h2
       have:=d _ y;have:=e _ y;have:=d _ z;have:=e _ z
       have h1_hi:=v0 _ y;have h2_hi:=v0 _ z;split_ifs at he<;>try omega
       . exact ⟨l i1 h1 i2 h2 (w5 _ y _ z (by omega)),by omega⟩
       . exact ⟨l i1 h1 i2 h2 (v8 _ y _ z (by omega)),by omega⟩
       . exact absurd (by omega) (v2 _ z _ y)
       . exact absurd (by omega) (v2 _ y _ z)
       . exact ⟨l i1 h1 i2 h2 (w0 _ y _ z (by omega)),by omega⟩
     . intro i hi p hp p2' p3';dsimp only[];rw[hd i hi p hp p2' p3'];rw[g i (by omega)] at hp;have hr:=b i hi
       have:=d _ hr;have:=e _ hr;have hhi:=v0 _ hr;have htu:=w9 _ hr
       constructor
       . split_ifs<;>dsimp only[N0]<;>omega
       . intro u hu v4;rw[v5 u hu v4,B.hx2_eq u v4,B.hz2_eq u v4];split_ifs<;>dsimp only[N0]<;>omega)
 have v:n++List.replicate (p1+(p2-s)) 3++os=
     (n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 5:=by
   simp[os]
 have w1:((n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 5).sum=
     N0+2*s:=by simp[N0,smul_eq_mul];omega
 let f':=Equiv.trans (Equiv.cast (_CA Vert v.symm))
   (Equiv.trans f (finCongr (_CA List.sum v)))
 refine ⟨fun i=>by simp,f',?_,?_⟩
 . intro v₁ v₂ he;dsimp only[f'] at he;simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast] at he;rw[_c5 v.symm,_c5 v.symm] at he;exact (Equiv.cast _).injective (w7 he)
 . intro j;have u0:j.1 < q:=(by simpa using j.2)
   have hv:∀ (p:ℕ) (hp:p < 2),
       (f' ⟨⟨(n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by simp;omega⟩,
           ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩:ℕ)=x (s-q+j.1) p:=by
     intro p hp;dsimp only[f'];simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast,w6]
     let w:=(Equiv.cast (_CA Vert v.symm)) ⟨⟨(n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by simp;omega⟩,
           ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
     have ⟨hc,hp'⟩:=_f1 v.symm ⟨⟨(n++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by simp;omega⟩,
           ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
     change w.1.1=_ at hc;change w.2.1=p at hp';simp only[_LA,_LR] at hc
     change (if h1:w.1.1 < n.length then _ else if h2:w.1.1 < n.length+(p1+(p2-s)) then _
       else if w.2.1=2 then _ else if w.2.1=3 then _ else if w.2.1=4 then _ else x (w.1.1-(n.length+(p1+(p2-s)))) w.2.1)=_
     rw[_DN (by omega),_DN (by omega),hp',_IN (by omega),_IN (by omega),_IN (by omega),hc];congr 1;omega
   have w8:o (s-q+j.1)=j.1:=(by dsimp only[o];rw[_IN (by omega)];omega);have ⟨u4,u5⟩:=u3 j.1 u0;constructor
   . rw[hv 0 (by decide)];simp only[x,w8,u4,↓reduceIte];omega
   . rw[hv 1 (by decide),w1];simp only[x,w8,u5,Nat.reduceEqDiff,↓reduceIte];omega
set_option maxHeartbeats 2400000 in
lemma RegCBase.f55 {v0:List ℕ} {p1 p2 L_H x0:ℕ}
   (B:RegCBase v0 p1 p2 L_H x0) (hG:_CG v0) (q6:∀ L ∈ v0,2<=L)
   (s q:ℕ) (hq_pos:1<=q) (y7:q<=s) (u7:s<=p2) (z:Bool)
   (b:Fin p2 ≃ Fin p2) (Bo To:ℕ->ℕ)
   (l:∀ i < s,1<=Bo i∧Bo i<=s+q) (o:∀ i < s,1<=To i∧To i<=s+q)
   (v2:∀ i1 < s,∀ i2 < s,Bo i1=Bo i2->i1=i2)
   (v1:∀ i1 < s,∀ i2 < s,To i1=To i2->i1=i2)
   (v6:∀ i < s,∀ j < q,Bo i≠(if z then s+q-1 - j else s+q-j))
   (v8:∀ i < s,∀ j < q,To i≠(if z then s+q-j else s+q-1 - j))
   (u5:∀ i1 < s,∀ i2 < s,Bo i1+To i1=Bo i2+To i2->i1=i2)
   (v9:∀ i < s,∀ j < q,Bo i+To i≠2*(s+q)-1 - 2*j)
   (u4:∀ j1 < q,∀ j2 < q,
     To j1+(if z then s+q-1 - j1 else s+q-j1)=
     To j2+(if z then s+q-1 - j2 else s+q-j2)->j1=j2)
   (w7:∀ i1 (h1:i1 < s),∀ i2 (h2:i2 < s),
     ((b ⟨i1,by omega⟩).1:ℤ)-(Bo i1:ℤ)=((b ⟨i2,by omega⟩).1:ℤ)-(Bo i2:ℤ)->i1=i2)
   (w6:∀ i1 (h1:i1 < s),∀ i2 (h2:i2 < s),
     ((b ⟨i1,by omega⟩).1:ℤ)-((if i1 < q then (if z then s+q-i1 else s+q-1 - i1) else To i1:ℕ):ℤ)=
     ((b ⟨i2,by omega⟩).1:ℤ)-((if i2 < q then (if z then s+q-i2 else s+q-1 - i2) else To i2:ℕ):ℤ)->i1=i2)
   (w2:∀ j < q,∀ i (hi:i < s),
     -((To j+(if z then s+q-1 - j else s+q-j):ℕ):ℤ)≠((b ⟨i,by omega⟩).1:ℤ)-(Bo i:ℤ))
   (w5:∀ j < q,∀ i (hi:i < s),
     -((To j+(if z then s+q-1 - j else s+q-j):ℕ):ℤ) ≠
       (x0:ℤ)+((b ⟨i,by omega⟩).1:ℤ)-((if i < q then (if z then s+q-i else s+q-1 - i) else To i:ℕ):ℤ))
   (w3:∀ i1 (h1:i1 < s),∀ i2 (h2:i2 < s),
     ((b ⟨i1,by omega⟩).1:ℤ)-(Bo i1:ℤ) ≠
       (x0:ℤ)+((b ⟨i2,by omega⟩).1:ℤ)-((if i2 < q then (if z then s+q-i2 else s+q-1 - i2) else To i2:ℕ):ℤ))
   (w1:∀ i (hi:i < s),((b ⟨i,by omega⟩).1:ℤ)-(Bo i:ℤ) < ((p1+p2:ℕ):ℤ))
   (w0:∀ i (hi:i < s),
     (x0:ℤ)+((b ⟨i,by omega⟩).1:ℤ)-((if i < q then (if z then s+q-i else s+q-1 - i) else To i:ℕ):ℤ) < ((p1+p2:ℕ):ℤ))
   (u8:∀ i (hi:i < s),∀ u (_hu:s<=u) (r:u < p2),
     ((b ⟨i,by omega⟩).1:ℤ)-(Bo i:ℤ)≠(x0:ℤ)+2*((b ⟨u,r⟩).1:ℤ))
   (u6:∀ i (hi:i < s),∀ u (_hu:s<=u) (r:u < p2),
     ((b ⟨i,by omega⟩).1:ℤ)-((if i < q then (if z then s+q-i else s+q-1 - i) else To i:ℕ):ℤ) ≠
       2*((b ⟨u,r⟩).1:ℤ)) :
   _SU (v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5) (List.replicate q 7):=by
 let N0:=3*p1+3*p2+v0.sum;let K:=s+q;let b':=(_h0 p2 s q y7 u7).trans b;let g:ℕ->ℕ:=fun i=>if i < s-q then q+i else i-(s-q)
 have n:∀ i < s,g i < s:=fun i hi=>by dsimp only[g];split_ifs<;>omega
 have y:∀ i1 < s,∀ i2 < s,g i1=g i2->i1=i2:=fun i1 h1 i2 h2 e=>by
   dsimp only[g] at e;split_ifs at e<;>omega
 have v5:∀ i (hi:i < s),(b' ⟨i,by omega⟩).1=(b ⟨g i,by have:=n i hi;omega⟩).1:=fun i hi=>by
   have z4:_h0 p2 s q y7 u7 ⟨i,by omega⟩=⟨g i,by have:=n i hi;omega⟩:=by
     ext;dsimp only[_h0,Equiv.coe_fn_mk,g]
     by_cases h1:i < s-q
     . rw[_DP h1,_IP h1]
     . rw[_DN h1,_DP hi,_IN h1]
   simp only[b',Equiv.trans_apply,z4]
 have t:∀ u (hu:s<=u) (r:u < p2),(b' ⟨u,r⟩).1=(b ⟨u,r⟩).1:=fun u hu r=>by
   dsimp only[b',Equiv.trans_apply,_h0,Equiv.coe_fn_mk];rw[_DN (by omega),_DN (by omega)]
 let os:=List.replicate (s-q) 5++List.replicate q 7;have y4:os.length=s:=(by simp[os];omega)
 have v4:∀ i (hi:i < os.length),os[i]'hi=if i < s-q then 5 else 7:=fun i hi=>by
   dsimp only[os];split_ifs with h
   . rw[_GL (by simp;omega),_GE]
   . rw[_GR (by simp;omega),_GE]
 let b2:ℕ->ℕ:=fun j=>if z then K-1 - j else K-j;let t2:ℕ->ℕ:=fun j=>if z then K-j else K-1 - j
 let x:ℕ->ℕ->ℕ:=fun i p=>
   if i < s-q then
     if p=0 then K-Bo (g i) else N0+K-1+To (g i)
   else
     let j:=i-(s-q)
     if p=0 then K-b2 j else if p=1 then N0+K-1+t2 j
     else if p=5 then K-Bo j else N0+K-1+To j
 have u3:=B.hp1_ge;have u1:=B.hp2_ge;have hx0:=B.hx0_ge
 have ⟨f,q0,q5⟩:=B.f53 hG K s u7 b' os y4
   (fun i hi=>by rw[v4 i hi];split_ifs<;>omega)
   (by simp[os,K,smul_eq_mul];omega) x
   (fun i hi p hp p2' p3' p4'=>by
     rw[v4 i (by omega)] at hp;have:=l _ (n i hi);have:=o _ (n i hi)
     by_cases fi:i < s-q
     . dsimp only[x];rw[_IP fi];split_ifs<;>dsimp only[N0,K]<;>omega
     . have hj:i-(s-q) < q:=(by omega)
       have:=l _ (by omega:i-(s-q) < s);have:=o _ (by omega:i-(s-q) < s)
       dsimp only[x,b2,t2];rw[_IN fi];split_ifs<;>dsimp only[N0,K]<;>omega)
   (fun i1 h1 p1' u3' a1 b1 c1 i2 h2 p2' u1' a2 b2' c2 e=>by
     clear B hG q6 v5 t b' b u5 v9 u4 w7 w6 w2 w5 w3 w1 w0 u8 u6;rw[v4 i1 (by omega)] at u3';rw[v4 i2 (by omega)] at u1';have o1:=n i1 h1;have o2:=n i2 h2
     have:=l _ o1;have:=o _ o1;have:=l _ o2;have:=o _ o2
     dsimp only[x] at e
     by_cases f1:i1 < s-q<;>by_cases f2:i2 < s-q
     . rw[_IP f1] at e u3';rw[_IP f2] at e u1';split_ifs at e<;>try (dsimp only[N0,K] at e;omega)
       . exact ⟨y i1 h1 i2 h2 (v2 _ o1 _ o2 (by omega)),by omega⟩
       . exact ⟨y i1 h1 i2 h2 (v1 _ o1 _ o2 (by omega)),by omega⟩
     . rw[_IP f1] at e u3';rw[_IN f2] at e u1';have j2:i2-(s-q) < q:=(by omega)
       have:=l _ (by omega:i2-(s-q) < s);have:=o _ (by omega:i2-(s-q) < s)
       have z0:1<=b2 (i2-(s-q))∧b2 (i2-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y0:1<=t2 (i2-(s-q))∧t2 (i2-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have w9:p1'=0∨p1'=1:=(by omega);have u2:p2'=0∨p2'=1∨p2'=5∨p2'=6:=(by omega)
       rcases w9 with rfl | rfl<;>rcases u2 with rfl | rfl | rfl | rfl <;>
         simp only[Nat.reduceEqDiff,↓reduceIte] at e
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 _ o1 _ j2)
       . dsimp only[N0,K] at e;omega
       . have z6:=v2 (g i1) o1 (i2-(s-q)) (by omega) (by dsimp only[K] at e;omega)
         have:g i1=q+i1:=by simp[g,f1]
         omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 _ o1 _ j2)
       . dsimp only[N0,K] at e;omega
       . have z3:=v1 (g i1) o1 (i2-(s-q)) (by omega) (by dsimp only[N0,K] at e;omega)
         have:g i1=q+i1:=by simp[g,f1]
         omega
     . rw[_IN f1] at e u3';rw[_IP f2] at e u1';have j1:i1-(s-q) < q:=(by omega)
       have:=l _ (by omega:i1-(s-q) < s);have:=o _ (by omega:i1-(s-q) < s)
       have q9:1<=b2 (i1-(s-q))∧b2 (i1-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y3:1<=t2 (i1-(s-q))∧t2 (i1-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have w9:p1'=0∨p1'=1∨p1'=5∨p1'=6:=(by omega);have u2:p2'=0∨p2'=1:=(by omega)
       rcases w9 with rfl | rfl | rfl | rfl<;>rcases u2 with rfl | rfl <;>
         simp only[Nat.reduceEqDiff,↓reduceIte] at e
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 _ o2 _ j1)
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 _ o2 _ j1)
       . have z6:=v2 (i1-(s-q)) (by omega) (g i2) o2 (by dsimp only[K] at e;omega)
         have:g i2=q+i2:=by simp[g,f2]
         omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . have z3:=v1 (i1-(s-q)) (by omega) (g i2) o2 (by dsimp only[N0,K] at e;omega)
         have:g i2=q+i2:=by simp[g,f2]
         omega
     . rw[_IN f1] at e u3';rw[_IN f2] at e u1';have j1:i1-(s-q) < q:=(by omega);have j2:i2-(s-q) < q:=(by omega)
       have:=l _ (by omega:i1-(s-q) < s);have:=o _ (by omega:i1-(s-q) < s)
       have:=l _ (by omega:i2-(s-q) < s);have:=o _ (by omega:i2-(s-q) < s)
       have q9:1<=b2 (i1-(s-q))∧b2 (i1-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y3:1<=t2 (i1-(s-q))∧t2 (i1-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have z0:1<=b2 (i2-(s-q))∧b2 (i2-(s-q))<=K:=(by dsimp only[b2,K];split_ifs<;>omega);have y0:1<=t2 (i2-(s-q))∧t2 (i2-(s-q))<=K:=(by dsimp only[t2,K];split_ifs<;>omega);have w9:p1'=0∨p1'=1∨p1'=5∨p1'=6:=(by omega);have u2:p2'=0∨p2'=1∨p2'=5∨p2'=6:=(by omega)
       rcases w9 with rfl | rfl | rfl | rfl<;>rcases u2 with rfl | rfl | rfl | rfl <;>
         simp only[Nat.reduceEqDiff,↓reduceIte] at e
       . exact ⟨by dsimp only[b2,K] at e;split_ifs at e<;>omega,rfl⟩
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 (i2-(s-q)) (by omega) _ j1)
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact ⟨by dsimp only[t2,N0,K] at e;split_ifs at e<;>omega,rfl⟩
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 (i2-(s-q)) (by omega) _ j1)
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (v6 (i1-(s-q)) (by omega) _ j2)
       . dsimp only[N0,K] at e;omega
       . exact ⟨by have:=v2 (i1-(s-q)) (by omega) (i2-(s-q)) (by omega) (by dsimp only[K] at e;omega);omega,rfl⟩
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[t2,N0,K] at e ⊢;split_ifs at e ⊢<;>omega) (v8 (i1-(s-q)) (by omega) _ j2)
       . dsimp only[N0,K] at e;omega
       . exact ⟨by have:=v1 (i1-(s-q)) (by omega) (i2-(s-q)) (by omega) (by dsimp only[N0,K] at e;omega);omega,rfl⟩)
   (by
     have u9:∀ i (hi:i < s) p,p < os[i]'(by omega)->p≠2->p≠3->
         let y5:=fun p'=>if p'=2 then K+B.x2 (b' ⟨i,by omega⟩).1
           else if p'=3 then K+B.y2 (b' ⟨i,by omega⟩).1
           else if p'=4 then K+B.z2 (b' ⟨i,by omega⟩).1 else x i p'
         let d:=(y5 ((p+1)%os[i]'(by omega)):ℤ)-(y5 p:ℤ);let oi:=g i;have q8:oi < s:=n i hi;let rv:=(b ⟨oi,by omega⟩).1
         (¬ i < s-q∧p=0∧d=((N0-1:ℕ):ℤ)+(2*K-1 - 2*(i-(s-q)):ℕ)) ∨
         (((i < s-q∧p=0)∨(¬ i < s-q∧p=5))∧d=((N0-1:ℕ):ℤ)+(Bo oi:ℤ)+(To oi:ℤ)) ∨
         (¬ i < s-q∧p=6∧d=-((N0-1:ℕ):ℤ)-((To (i-(s-q))+b2 (i-(s-q)):ℕ):ℤ)) ∨
         (p=4∧d=-((N0-1:ℕ):ℤ)+(rv:ℤ)-(Bo oi:ℤ)) ∨
         (p=1∧d=-((N0-1:ℕ):ℤ)+(x0:ℤ)+(rv:ℤ)-((if oi < q then t2 oi else To oi:ℕ):ℤ)):=by
       intro i hi p hp p2' p3';rw[v4 i (by omega)] at hp ⊢;have q8:=n i hi;have q4:=v5 i hi;have y8:=(b ⟨g i,by omega⟩).2;have hx:=B.hx2_eq _ y8;have hz:=B.hz2_eq _ y8
       have:=l _ q8;have:=o _ q8
       by_cases fi:i < s-q
       . rw[_IP fi] at hp ⊢;have y9:¬ g i < q:=(by dsimp only[g];rw[_IP fi];omega);have y6:p=0∨p=1∨p=4:=(by omega);rcases y6 with rfl | rfl | rfl
         . right;left;refine ⟨Or.inl ⟨fi,rfl⟩,?_⟩;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,x,_IP fi];dsimp only[N0,K];omega
         . right;right;right;right;refine ⟨rfl,?_⟩;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,x,_IP fi,q4,hx,_IN y9];dsimp only[N0,K];omega
         . right;right;right;left;refine ⟨rfl,?_⟩;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,x,_IP fi,q4,hz];dsimp only[N0,K];omega
       . rw[_IN fi] at hp ⊢;have w4:g i=i-(s-q):=(by dsimp only[g];rw[_IN fi]);have q3:g i < q:=(by omega)
         have:=l _ (by omega:i-(s-q) < s);have:=o _ (by omega:i-(s-q) < s)
         have y6:p=0∨p=1∨p=4∨p=5∨p=6:=(by omega);rcases y6 with rfl | rfl | rfl | rfl | rfl
         . left;refine ⟨fi,rfl,?_⟩;dsimp only[x];rw[_IN fi,_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte];dsimp only[b2,t2,N0,K];split_ifs<;>omega
         . right;right;right;right;refine ⟨rfl,?_⟩;dsimp only[x];rw[_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,q4];rw[hx,_IP q3,_CA t2 w4];dsimp only[t2,N0,K];split_ifs<;>omega
         . right;right;right;left;refine ⟨rfl,?_⟩;dsimp only[x];rw[_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,q4];rw[hz,_CA Bo w4];dsimp only[N0,K];omega
         . right;left;refine ⟨Or.inr ⟨fi,rfl⟩,?_⟩;dsimp only[x];rw[_IN fi,_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,w4];dsimp only[N0,K];omega
         . right;right;left;refine ⟨fi,rfl,?_⟩;dsimp only[x];rw[_IN fi,_IN fi];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte];dsimp only[b2,N0,K];split_ifs<;>omega
     constructor
     . intro i1 h1 p1' u3' a1 b1 i2 h2 p2' u1' a2 b2' e;have o1:=n i1 h1;have o2:=n i2 h2
       have:=l _ o1;have:=o _ o1;have:=l _ o2;have:=o _ o2
       have q9:=w1 _ o1;have z0:=w1 _ o2;have y3:=w0 _ o1;have y0:=w0 _ o2
       rcases u9 i1 h1 p1' u3' a1 b1 with ⟨f1,q1,d1⟩|⟨q1,d1⟩|⟨f1,q1,d1⟩|⟨q1,d1⟩|⟨q1,d1⟩<;>
       rcases u9 i2 h2 p2' u1' a2 b2' with ⟨f2,q2,d2⟩|⟨q2,d2⟩|⟨f2,q2,d2⟩|⟨q2,d2⟩|⟨q2,d2⟩
       all_goals (dsimp only[] at e;rw[d1,d2] at e;clear d1 d2 u9 B hG q6 v4 x v5 t b' v2 v1 v6 v8 u8 u6)
       . exact ⟨by dsimp only[K] at e;omega,by omega⟩
       . exact absurd (by dsimp only[K] at e;omega) (v9 _ o2 (i1-(s-q)) (by omega))
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[t2,N0,K] at e y0;split_ifs at e y0<;>omega
       . exact absurd (by dsimp only[K] at e;omega) (v9 _ o1 (i2-(s-q)) (by omega))
       . have:=y i1 h1 i2 h2 (u5 _ o1 _ o2 (by omega))
         exact ⟨this,by rcases q1 with ⟨_,_⟩|⟨_,_⟩<;>rcases q2 with ⟨_,_⟩|⟨_,_⟩<;>omega⟩
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . dsimp only[N0,K] at e;omega
       . dsimp only[t2,N0,K] at e y0;split_ifs at e y0<;>omega
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . dsimp only[b2,N0,K] at e;split_ifs at e<;>omega
       . have:=u4 (i1-(s-q)) (by omega) (i2-(s-q)) (by omega) (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega)
         exact ⟨by omega,by omega⟩
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w2 (i1-(s-q)) (by omega) _ o2)
       . exact absurd (by dsimp only[b2,t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w5 (i1-(s-q)) (by omega) _ o2)
       . dsimp only[N0,K] at e;omega
       . dsimp only[N0,K] at e;omega
       . exact absurd (by dsimp only[b2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w2 (i2-(s-q)) (by omega) _ o1)
       . exact ⟨y i1 h1 i2 h2 (w7 _ o1 _ o2 (by omega)),by omega⟩
       . exact absurd (by dsimp only[t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w3 _ o1 _ o2)
       . dsimp only[t2,N0,K] at e y3;split_ifs at e y3<;>omega
       . dsimp only[t2,N0,K] at e y3;split_ifs at e y3<;>omega
       . exact absurd (by dsimp only[b2,t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w5 (i2-(s-q)) (by omega) _ o1)
       . exact absurd (by dsimp only[t2,K] at e ⊢;split_ifs at e ⊢<;>omega) (w3 _ o2 _ o1)
       . exact ⟨y i1 h1 i2 h2 (w6 _ o1 _ o2 (by dsimp only[t2,K] at e ⊢;split_ifs at e ⊢<;>omega)),by omega⟩
     . intro i hi p hp p2' p3';have oi:=n i hi
       have:=l _ oi;have:=o _ oi;have hb:=w1 _ oi;have ht:=w0 _ oi
       rcases u9 i hi p hp p2' p3' with ⟨fi,_,hd⟩|⟨_,hd⟩|⟨fi,_,hd⟩|⟨_,hd⟩|⟨_,hd⟩
       . dsimp only[];rw[hd];refine ⟨Or.inl (by dsimp only[K] at *;omega),fun u hu r=>?_⟩;have q7:=B.hx2_lt _ (b ⟨u,r⟩).2;rw[B.hx2_eq _ (b ⟨u,r⟩).2] at q7;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];dsimp only[N0,K] at *;omega
       . dsimp only[];rw[hd];refine ⟨Or.inl (by omega),fun u hu r=>?_⟩;have q7:=B.hx2_lt _ (b ⟨u,r⟩).2;rw[B.hx2_eq _ (b ⟨u,r⟩).2] at q7;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];dsimp only[N0] at *;omega
       . dsimp only[];rw[hd];refine ⟨Or.inr (by dsimp only[b2,K] at *;split_ifs<;>omega),fun u hu r=>?_⟩;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];dsimp only[b2,N0,K] at *;split_ifs<;>omega
       . dsimp only[];rw[hd];refine ⟨Or.inr (by omega),fun u hu r=>?_⟩;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2];have hzu:=u8 _ oi u hu r;dsimp only[N0] at *;omega
       . dsimp only[];rw[hd];refine ⟨Or.inr (by dsimp only[t2,K] at *;split_ifs at ht ⊢<;>omega),fun u hu r=>?_⟩;rw[t u hu r,B.hx2_eq _ (b ⟨u,r⟩).2,B.hz2_eq _ (b ⟨u,r⟩).2]
         have z5:=u6 _ oi u hu r;dsimp only[t2,N0,K] at *;split_ifs at z5 ⊢<;>omega)
 have v3:v0++List.replicate (p1+(p2-s)) 3++os=
     (v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 7:=by
   simp[os]
 have w8:((v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5)++List.replicate q 7).sum=
     N0+2*K:=by simp[N0,K,smul_eq_mul];omega
 let f':=Equiv.trans (Equiv.cast (_CA Vert v3.symm))
   (Equiv.trans f (finCongr (_CA List.sum v3)))
 have u0:_IJ (fun v=>((f' (next v):ℕ):ℤ)-(f' v:ℕ)):=by
   intro v₁ v₂ e;dsimp only[f'] at e;simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast] at e;rw[_c5 v3.symm,_c5 v3.symm] at e;exact (Equiv.cast _).injective (q5 e)
 have v7:∀ (j:Fin (List.replicate q 7).length) (p:ℕ) (hp:p < 2),
     (f' ⟨⟨(v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by have:=j.2;simp at this ⊢;omega⟩,
          ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩:ℕ)=x (s-q+j.1) p:=by
   intro j p hp;dsimp only[f'];simp only[Equiv.trans_apply,finCongr_apply,Fin.val_cast,q0]
   let w:=(Equiv.cast (_CA Vert v3.symm)) ⟨⟨(v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by have:=j.2;simp at this ⊢;omega⟩,
          ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
   have ⟨hc,hp'⟩:=_f1 v3.symm ⟨⟨(v0++List.replicate (p1+(p2-s)) 3++List.replicate (s-q) 5).length+j.1,by have:=j.2;simp at this ⊢;omega⟩,
          ⟨p,by rw[_G,_GR (Nat.le_add_right _ _)];simp only[_SC,_GE];omega⟩⟩
   change w.1.1=_ at hc;change w.2.1=p at hp';simp only[_LA,_LR] at hc
   change (if h1:w.1.1 < v0.length then _ else if h2:w.1.1 < v0.length+(p1+(p2-s)) then _
     else if w.2.1=2 then _ else if w.2.1=3 then _ else if w.2.1=4 then _ else x (w.1.1-(v0.length+(p1+(p2-s)))) w.2.1)=_
   rw[_DN (by omega),_DN (by omega),hp',_IN (by omega),_IN (by omega),_IN (by omega),hc];congr 1;omega
 cases hdual:z
 . refine ⟨fun i=>by simp,f',u0,fun j=>?_⟩;have hj:j.1 < q:=(by simpa using j.2);constructor
   . rw[v7 j 0 (by decide)];simp only[x,b2,hdual,K];rw[_IN (by omega)];simp;omega
   . rw[v7 j 1 (by decide),w8];simp only[x,t2,hdual,K];rw[_IN (by omega)];simp;omega
 . refine _i3 (fun L hL=>by
     simp only[List.mem_append,List.mem_replicate] at hL
     rcases hL with (hL |⟨_,rfl⟩) |⟨_,rfl⟩;exact q6 L hL;decide;decide)
     ⟨fun i=>by simp,f',u0,fun j=>?_⟩
   have hj:j.1 < q:=(by simpa using j.2);constructor
   . rw[v7 j 0 (by decide)];simp only[x,b2,hdual,K];rw[_IN (by omega)];simp;omega
   . rw[v7 j 1 (by decide),w8];simp only[x,t2,hdual,K];rw[_IN (by omega)];simp;omega
lemma RegCBase.f56 {e:List ℕ} {q o L_H y:ℕ}
  (B:RegCBase e q o L_H y) (hG:_CG e) (hx0_hi:y+1<=q+o) :
  _CG (e++List.replicate (q+(o-1)) 3++[7]):=by
 let N0:=3*q+3*o+e.sum;have g:=B.hp1_ge;have l:=B.hp2_ge;have hx0:=B.hx0_ge;let d:ℕ->ℕ->ℕ:=fun _ p=>match p with | 0=>0 | 1=>N0+3 | 5=>1 | _=>N0+2
 have ⟨f,_,s⟩:=B.f53 hG 2 1 (by omega) (Equiv.refl _) [7] rfl
  (fun i hi=>by cases i;simp;simp at hi) (by simp) d
  (fun _ hi p v a b c=>by simp at v;match p with | 0 | 1 | 5 | 6=>simp only[d,N0];try omega | 2 | 3 | 4=>omega | n+7=>omega)
  (fun i1 h1 q' g' a1 b1 c1 w h2 o' l' a2 b2 c2 r=>by
   simp at g' l';have:i1=0∧w=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
   match q',o' with
   | 0,0 | 1,1 | 5,5 | 6,6=>exact ⟨rfl,rfl⟩
   | 0,1 | 0,5 | 0,6 | 1,0 | 1,5 | 1,6 | 5,0 | 5,1 | 5,6 | 6,0 | 6,1 | 6,5=>simp only[d,N0] at r;omega
   | 2,_ | 3,_ | 4,_ | _,2 | _,3 | _,4=>omega | n+7,_ | _,n+7=>omega)
  (by
   have hx:=B.hx2_eq 0 (by omega);have hz:=B.hz2_eq 0 (by omega)
   have z:∀ p < 7,p≠2->p≠3->
      ((if (p+1)%7=2 then 2+B.x2 0 else if (p+1)%7=3 then 2+B.y2 0 else if (p+1)%7=4 then 2+B.z2 0 else d 0 ((p+1)%7):ℕ):ℤ) -
      ((if p=2 then 2+B.x2 0 else if p=3 then 2+B.y2 0 else if p=4 then 2+B.z2 0 else d 0 p:ℕ):ℤ)=
      if p=0 then (N0:ℤ)+3 else if p=1 then (y:ℤ)-(N0:ℤ)-1 else if p=4 then -(N0:ℤ) else if p=5 then (N0:ℤ)+1 else -(N0:ℤ)-2:=by
     intro p v a b
     match p with | 0 | 1 | 4 | 5 | 6=>simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,d,hx,hz];dsimp only[N0];omega | 2 | 3=>omega | n+7=>omega
   constructor
   . intro i1 h1 q' g' a1 b1 w h2 o' l' a2 b2 r
     have:i1=0∧w=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
     simp only[_GZ,Equiv.refl_apply] at r g' l';rw[z q' g' a1 b1,z o' l' a2 b2] at r
     match q',o' with
     | 0,0 | 1,1 | 4,4 | 5,5 | 6,6=>exact ⟨rfl,rfl⟩
     | 0,1 | 0,4 | 0,5 | 0,6 | 1,0 | 1,4 | 1,5 | 1,6 | 4,0 | 4,1 | 4,5 | 4,6
     | 5,0 | 5,1 | 5,4 | 5,6 | 6,0 | 6,1 | 6,4 | 6,5=>simp only[Nat.reduceEqDiff,↓reduceIte,N0] at r;omega
     | 2,_ | 3,_ | _,2 | _,3=>omega | n+7,_ | _,n+7=>omega
   . intro i hi p v a b;have x:i=0:=by omega
     subst x;simp only[_GZ,Equiv.refl_apply] at v ⊢;rw[z p v a b]
     refine ⟨by match p with | 0 | 1 | 4 | 5 | 6=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+7=>omega,fun u hu t=>?_⟩
     rw[B.hx2_eq u t,B.hz2_eq u t]
     match p with | 0 | 1 | 4 | 5 | 6=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+7=>omega)
 exact ⟨f,s⟩
lemma RegCBase.f57 {e:List ℕ} {r q L_H x0:ℕ}
   (B:RegCBase e r q L_H x0) (hG:_CG e) (hx0_hi:x0+1<=r+q) :
   _SU (e++List.replicate (r+(q-1)) 3) [9]:=by
 let N0:=3*r+3*q+e.sum;have l:=B.hp1_ge;have o:=B.hp2_ge;have hx0:=B.hx0_ge;let d:ℕ->ℕ->ℕ:=fun _ p=>match p with | 0=>0 | 1=>N0+4 | 5=>2 | 6=>N0+5 | 7=>1 | _=>N0+3
 have ⟨f,g,t⟩:=B.f53 hG 3 1 (by omega) (Equiv.refl _) [9] rfl
   (fun i hi=>by cases i;simp;simp at hi) (by simp) d
   (fun _ hi p y a b c=>by simp at y;match p with | 0 | 1 | 5 | 6 | 7 | 8=>simp only[d,N0];try omega | 2 | 3 | 4=>omega | n+9=>omega)
   (fun i1 h1 r' l' a1 b1 c1 i2 h2 q' o' a2 b2 c2 s=>by
    simp at l' o';have:i1=0∧i2=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
    match r',q' with
    | 0,0 | 1,1 | 5,5 | 6,6 | 7,7 | 8,8=>exact ⟨rfl,rfl⟩
    | 0,1 | 0,5 | 0,6 | 0,7 | 0,8 | 1,0 | 1,5 | 1,6 | 1,7 | 1,8
    | 5,0 | 5,1 | 5,6 | 5,7 | 5,8 | 6,0 | 6,1 | 6,5 | 6,7 | 6,8
    | 7,0 | 7,1 | 7,5 | 7,6 | 7,8 | 8,0 | 8,1 | 8,5 | 8,6 | 8,7=>simp only[d,N0] at s;omega
    | 2,_ | 3,_ | 4,_ | _,2 | _,3 | _,4=>omega | n+9,_ | _,n+9=>omega)
   (by
    have hx:=B.hx2_eq 0 (by omega);have hz:=B.hz2_eq 0 (by omega)
    have hd:∀ p < 9,p≠2->p≠3->
       ((if (p+1)%9=2 then 3+B.x2 0 else if (p+1)%9=3 then 3+B.y2 0 else if (p+1)%9=4 then 3+B.z2 0 else d 0 ((p+1)%9):ℕ):ℤ) -
       ((if p=2 then 3+B.x2 0 else if p=3 then 3+B.y2 0 else if p=4 then 3+B.z2 0 else d 0 p:ℕ):ℤ)=
       if p=0 then (N0:ℤ)+4 else if p=1 then (x0:ℤ)-(N0:ℤ)-1 else if p=4 then -(N0:ℤ) else if p=5 then (N0:ℤ)+3 else if p=6 then -(N0:ℤ)-4 else if p=7 then (N0:ℤ)+2 else -(N0:ℤ)-3:=by
      intro p y a b
      match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8=>simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,d,hx,hz];dsimp only[N0];omega | 2 | 3=>omega | n+9=>omega
    constructor
    . intro i1 h1 r' l' a1 b1 i2 h2 q' o' a2 b2 s
      have:i1=0∧i2=0:=⟨by omega,by omega⟩;rcases this with ⟨rfl,rfl⟩
      simp only[_GZ,Equiv.refl_apply] at s l' o';rw[hd r' l' a1 b1,hd q' o' a2 b2] at s
      match r',q' with
      | 0,0 | 1,1 | 4,4 | 5,5 | 6,6 | 7,7 | 8,8=>exact ⟨rfl,rfl⟩
      | 0,1 | 0,4 | 0,5 | 0,6 | 0,7 | 0,8 | 1,0 | 1,4 | 1,5 | 1,6 | 1,7 | 1,8
      | 4,0 | 4,1 | 4,5 | 4,6 | 4,7 | 4,8 | 5,0 | 5,1 | 5,4 | 5,6 | 5,7 | 5,8
      | 6,0 | 6,1 | 6,4 | 6,5 | 6,7 | 6,8 | 7,0 | 7,1 | 7,4 | 7,5 | 7,6 | 7,8
      | 8,0 | 8,1 | 8,4 | 8,5 | 8,6 | 8,7=>simp only[Nat.reduceEqDiff,↓reduceIte,N0] at s;omega
      | 2,_ | 3,_ | _,2 | _,3=>omega | n+9,_ | _,n+9=>omega
    . intro i hi p y a b;have v0:i=0:=by omega
      subst v0;simp only[_GZ,Equiv.refl_apply] at y ⊢;rw[hd p y a b]
      refine ⟨by match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+9=>omega,fun u hu x=>?_⟩
      rw[B.hx2_eq u x,B.hz2_eq u x]
      match p with | 0 | 1 | 4 | 5 | 6 | 7 | 8=>simp only[Nat.reduceEqDiff,↓reduceIte,N0];omega | 2 | 3=>omega | n+9=>omega)
 have z:(e++List.replicate (r+(q-1)) 3++[9]).sum=N0+6:=by
   simp[N0,smul_eq_mul];omega
 refine ⟨fun i=>by rcases i with ⟨v,w⟩;simp at w;subst w;simp only[_G,_GZ];omega,f,t,fun i=>?_⟩;rcases i with ⟨v,w⟩;simp at w;subst w;constructor
 . rw[g];simp[d]
 . rw[g,z];simp[d]
lemma RegCBase.f58 {d:List ℕ} {t u L_H v:ℕ}
   (B:RegCBase d t u L_H v) (w:_CG d)
   (s q:ℕ) (hs_pos:1<=s) (e:q<=s) (hs1:s<=t-2) (hs2:v+s<=t+u)
   (hcond:q=0∨q+2<=s∨(q+1=s∧s%2=1)) :
   _SU (d++List.replicate (t+(u-s)) 3++List.replicate (s-q) 5) (List.replicate q 5):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let Bo:ℕ->ℕ:=fun r=>s-r
 let To:ℕ->ℕ:=fun r=>
   if s=1 then 1
   else if s=2 then 2-r
   else if s%2=1 then (if r+1 < s then s-1 - r else s)
   else (if r+2 < s then s-1 - r else if r+2=s then s else 1)
 refine B.f54 w s q e (by omega) Bo To ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear B w d L_H
 . intro r o;dsimp only[Bo];omega
 . intro r o;dsimp only[To];split_ifs<;>omega
 . intro n l f g b;dsimp only[Bo] at b;omega
 . intro n l f g b;dsimp only[To] at b;split_ifs at b<;>omega
 . intro r o;dsimp only[Bo,To];split_ifs<;>omega
 . intro n l f g b;dsimp only[Bo,To] at b;split_ifs at b<;>omega
 . intro n l f g b;dsimp only[Bo] at b;omega
 . intro n l f g b;dsimp only[To] at b;split_ifs at b<;>omega
 . intro n l f g b;dsimp only[Bo,To] at b;split_ifs at b<;>omega
 . intro r o;dsimp only[To];split_ifs<;>omega
 . intro r o;dsimp only[To];split_ifs<;>omega
lemma RegCBase.f59 {g:List ℕ} {p1 r L_H x0:ℕ}
   (B:RegCBase g p1 r L_H x0) (hG:_CG g) (v0:∀ L ∈ g,2<=L)
   (hs2:x0+2<=p1+r) :
   _SU (g++List.replicate (p1+(r-2)) 3++List.replicate 1 5) (List.replicate 1 7):=by
 have e:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let b:Fin r ≃ Fin r:=Equiv.swap ⟨1,by omega⟩ ⟨2,by omega⟩;have f:(b ⟨0,by omega⟩).1=0:=(by simp[b,Equiv.swap_apply_of_ne_of_ne]);have e':(b ⟨1,by omega⟩).1=2:=(by simp[b])
 have w:∀ u (v:2<=u) (d:u < r),1<=(b ⟨u,d⟩).1:=by
   intro u v d;by_cases s:u=2
   . subst s;simp[b]
   . have x:(⟨u,d⟩:Fin r)≠⟨1,by omega⟩:=fun h=>by have:=_CA Fin.val h;dsimp only at this;omega
     have y:(⟨u,d⟩:Fin r)≠⟨2,by omega⟩:=fun h=>by have:=_CA Fin.val h;dsimp only at this;omega
     have:b ⟨u,d⟩=⟨u,d⟩:=Equiv.swap_apply_of_ne_of_ne x y
     rw[this];dsimp only;omega
 let Bo:ℕ->ℕ:=fun i=>if i=0 then 2 else 1;let To:ℕ->ℕ:=fun i=>if i=0 then 1 else 3;refine B.f55 hG v0 2 1 (by omega) (by omega) (by omega) false b Bo To ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 . intro i hi;match i with | 0 | 1=>decide | n+2=>omega
 . intro i hi;match i with | 0 | 1=>decide | n+2=>omega
 . intro o t l s q;match o,l with | 0,0 | 1,1=>rfl | 0,1 | 1,0=>simp[Bo] at q | n+2,_ | _,n+2=>omega
 . intro o t l s q;match o,l with | 0,0 | 1,1=>rfl | 0,1 | 1,0=>simp[To] at q | n+2,_ | _,n+2=>omega
 . intro i hi j z;match i,j with | 0,0 | 1,0=>decide | n+2,_ | _,n+1=>omega
 . intro i hi j z;match i,j with | 0,0 | 1,0=>decide | n+2,_ | _,n+1=>omega
 . intro o t l s q;match o,l with | 0,0 | 1,1=>rfl | 0,1 | 1,0=>simp[Bo,To] at q | n+2,_ | _,n+2=>omega
 . intro i hi j z;match i,j with | 0,0 | 1,0=>decide | n+2,_ | _,n+1=>omega
 . intro j1 t j2 s _;omega
 . intro o t l s q;match o,l with
   | 0,0 | 1,1=>rfl
   | 0,1 | 1,0=>simp[f,e',Bo] at q
   | n+2,_ | _,n+2=>omega
 . intro o t l s q;match o,l with
   | 0,0 | 1,1=>rfl
   | 0,1 | 1,0=>simp[f,e',To] at q
   | n+2,_ | _,n+2=>omega
 . intro j z i hi;match j,i with
   | 0,0 | 0,1=>simp[f,e',Bo,To]
   | n+1,_ | _,n+2=>omega
 . intro j z i hi;match j,i with
   | 0,0 | 0,1=>simp[f,e',To];try omega
   | n+1,_ | _,n+2=>omega
 . intro o t l s;match o,l with
   | 0,0 | 0,1 | 1,0 | 1,1=>simp[f,e',Bo,To];omega
   | n+2,_ | _,n+2=>omega
 . intro i hi;match i with | 0 | 1=>simp[f,e',Bo];omega | n+2=>omega
 . intro i hi;match i with | 0 | 1=>simp[f,e',To];omega | n+2=>omega
 . intro i hi u v d;have:=w u v d;match i with | 0 | 1=>simp[f,e',Bo];omega | n+2=>omega
 . intro i hi u v d;have:=w u v d;match i with | 0 | 1=>simp[f,e',To];omega | n+2=>omega
lemma RegCBase.f60 {b:List ℕ} {o r L_H v:ℕ}
   (B:RegCBase b o r L_H v) (w:_CG b) (l:∀ L ∈ b,2<=L)
   (s:ℕ) (hs2:2<=s) (hsev:s%2=0) (_hs_p1:s<=o-2) (hs_p2:v+s<=o+r) :
   _SU (b++List.replicate (o+(r-s)) 3++List.replicate 0 5) (List.replicate s 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let Bo:ℕ->ℕ:=fun i=>s-i;let To:ℕ->ℕ:=fun i=>if i=0 then 2*s else s-i;rw[<- Nat.sub_self s]
 refine B.f55 w l s s (by omega) (le_refl s) (by omega) false (Equiv.refl _) Bo To
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear B w l b L_H
 . intro i hi;dsimp only[Bo];omega
 . intro i hi;dsimp only[To];split_ifs<;>omega
 . intro n f g e d;dsimp only[Bo] at d;omega
 . intro n f g e d;dsimp only[To] at d;split_ifs at d<;>omega
 . intro i hi j q;dsimp only[Bo];simp;omega
 . intro i hi j q;dsimp only[To];simp;split_ifs<;>omega
 . intro n f g e d;dsimp only[Bo,To] at d;split_ifs at d<;>omega
 . intro i hi j q;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j1 f j2 e d;dsimp only[To] at d;simp at d;split_ifs at d<;>omega
 . intro n f g e d;dsimp only[Bo] at d;simp at d;omega
 . intro n f g e d;simp[f,e] at d;omega
 . intro j q i hi;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j q i hi;dsimp only[To];simp[hi];split_ifs<;>omega
 . intro n f g e;dsimp only[Bo];simp[e];omega
 . intro i hi;dsimp only[Bo];simp;omega
 . intro i hi;simp[hi];omega
 . intro i hi u x t;dsimp only[Bo];simp;omega
 . intro i hi u x t;simp[hi];omega
lemma RegCBase.f61 {b:List ℕ} {o r L_H v:ℕ}
   (B:RegCBase b o r L_H v) (w:_CG b) (l:∀ L ∈ b,2<=L)
   (s:ℕ) (hs3:3<=s) (hsod:s%2=1) (hs_p1:s<=o-2) (hs_p2:v+s<=o+r) :
   _SU (b++List.replicate (o+(r-s)) 3++List.replicate 0 5) (List.replicate s 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let Bo:ℕ->ℕ:=fun i=>if i=0 then s-1 else if i=1 then 2*s else s-i;let To:ℕ->ℕ:=fun i=>s-i;rw[<- Nat.sub_self s]
 refine B.f55 w l s s (by omega) (le_refl s) (by omega) true (Equiv.refl _) Bo To
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear B w l b L_H
 . intro i hi;dsimp only[Bo];split_ifs<;>omega
 . intro i hi;dsimp only[To];omega
 . intro n f g e d;dsimp only[Bo] at d;split_ifs at d<;>omega
 . intro n f g e d;dsimp only[To] at d;omega
 . intro i hi j q;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi j q;dsimp only[To];simp;omega
 . intro n f g e d;dsimp only[Bo,To] at d;split_ifs at d<;>omega
 . intro i hi j q;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j1 f j2 e d;dsimp only[To] at d;simp at d;omega
 . intro n f g e d;dsimp only[Bo] at d;simp at d;split_ifs at d<;>omega
 . intro n f g e d;simp[f,e] at d;omega
 . intro j q i hi;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j q i hi;dsimp only[To];simp[hi];omega
 . intro n f g e;dsimp only[Bo];simp[e];split_ifs<;>omega
 . intro i hi;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi;simp[hi];omega
 . intro i hi u x t;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi u x t;simp[hi];omega
def _f8:ℕ->ℕ | 0=>1 | 1=>3 | 2=>0 | 3=>2 | n=>n
def _s2:ℕ->ℕ | 0=>2 | 1=>0 | 2=>3 | 3=>1 | n=>n
def _q5:ℕ->ℕ | 0=>2 | 1=>7 | 2=>3 | _=>1
def _l7:ℕ->ℕ | 0=>2 | 1=>1 | 2=>3 | _=>4
lemma _u4:∀ i < 4,1<=_q5 i∧_q5 i<=4+3:=by decide
lemma _t8:∀ i < 4,1<=_l7 i∧_l7 i<=4+3:=by decide
lemma _u0:∀ i1 < 4,∀ i2 < 4,_q5 i1=_q5 i2->i1=i2:=by decide
lemma _u2:∀ i1 < 4,∀ i2 < 4,_l7 i1=_l7 i2->i1=i2:=by decide
lemma _u7:∀ i < 4,∀ j < 3,_q5 i≠(if true then 4+3-1 - j else 4+3-j):=by decide
lemma _t4:∀ i < 4,∀ j < 3,_l7 i≠(if true then 4+3-j else 4+3-1 - j):=by decide
lemma _u1:∀ i1 < 4,∀ i2 < 4,_q5 i1+_l7 i1=_q5 i2+_l7 i2->i1=i2:=by decide
lemma _t9:∀ i < 4,∀ j < 3,_q5 i+_l7 i≠2*(4+3)-1 - 2*j:=by decide
lemma _t5:∀ j1 < 3,∀ j2 < 3,_l7 j1+(if true then 4+3-1 - j1 else 4+3-j1)=_l7 j2+(if true then 4+3-1 - j2 else 4+3-j2)->j1=j2:=by decide
lemma _u5:∀ i1 < 4,∀ i2 < 4,(_f8 i1:ℤ)-(_q5 i1:ℤ)=(_f8 i2:ℤ)-(_q5 i2:ℤ)->i1=i2:=by decide
lemma _t7:∀ i1 < 4,∀ i2 < 4,(_f8 i1:ℤ)-((if i1 < 3 then (if true then 4+3-i1 else 4+3-1 - i1) else _l7 i1:ℕ):ℤ)=(_f8 i2:ℤ)-((if i2 < 3 then (if true then 4+3-i2 else 4+3-1 - i2) else _l7 i2:ℕ):ℤ)->i1=i2:=by decide
lemma _u6:∀ j < 3,∀ i < 4,-((_l7 j+(if true then 4+3-1 - j else 4+3-j):ℕ):ℤ)≠(_f8 i:ℤ)-(_q5 i:ℤ):=by decide
lemma _t6:∀ j < 3,∀ i < 4,-((_l7 j+(if true then 4+3-1 - j else 4+3-j):ℕ):ℤ) < 8+(_f8 i:ℤ)-((if i < 3 then (if true then 4+3-i else 4+3-1 - i) else _l7 i:ℕ):ℤ):=by decide
lemma _u3:∀ i1 < 4,∀ i2 < 4,(_f8 i1:ℤ)-(_q5 i1:ℤ) < 8+(_f8 i2:ℤ)-((if i2 < 3 then (if true then 4+3-i2 else 4+3-1 - i2) else _l7 i2:ℕ):ℤ):=by decide
lemma _t2:∀ i < 4,(_f8 i:ℤ)-(_q5 i:ℤ)<=1:=by decide
lemma _t3:∀ i < 4,(_f8 i:ℤ)-((if i < 3 then (if true then 4+3-i else 4+3-1 - i) else _l7 i:ℕ):ℤ)<=0:=by decide
lemma RegCBase.f62 {e:List ℕ} {w g L_H z:ℕ}
  (B:RegCBase e w g L_H z) (hG:_CG e) (v0:∀ L ∈ e,2<=L)
  (hx0_8:8<=z) (_hs_p1:4<=w-2) (hs_p2:z+4<=w+g) :
  _SU (e++List.replicate (w+(g-4)) 3++List.replicate 1 5) (List.replicate 3 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge
 let d:Fin g ≃ Fin g:=
  { toFun:=fun x=>⟨_f8 x.1,by cases hx:x.1 with | zero=>simp[_f8];omega | succ n=>cases n with | zero=>simp[_f8];omega | succ n=>cases n with | zero=>simp[_f8];omega | succ n=>cases n with | zero=>simp[_f8];omega | succ n=>have:=x.2;simp[_f8];omega⟩
    invFun:=fun x=>⟨_s2 x.1,by cases hx:x.1 with | zero=>simp[_s2];omega | succ n=>cases n with | zero=>simp[_s2];omega | succ n=>cases n with | zero=>simp[_s2];omega | succ n=>cases n with | zero=>simp[_s2];omega | succ n=>have:=x.2;simp[_s2];omega⟩
    left_inv:=fun ⟨v,hv⟩=>by ext;cases v with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>rfl
    right_inv:=fun ⟨v,hv⟩=>by ext;cases v with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>cases n with | zero=>rfl | succ n=>rfl}
 have b:∀ i (hi:i < g),(d ⟨i,hi⟩).1=_f8 i:=fun _ _=>rfl
 have t:∀ u (q:4<=u) (f:u < g),(d ⟨u,f⟩).1=u:=fun u q f=>by
  rw[b];cases u with | zero=>omega | succ n=>cases n with | zero=>omega | succ n=>cases n with | zero=>omega | succ n=>cases n with | zero=>omega | succ n=>rfl
 refine B.f55 hG v0 4 3 (by decide) (by decide) (by omega) true d _q5 _l7
  _u4 _t8 _u0 _u2 _u7 _t4 _u1 _t9 _t5
  (fun s r l o y=>_u5 s r l o (by simpa only[b] using y))
  (fun s r l o y=>_t7 s r l o (by simpa only[b] using y))
  (fun j hj i hi=>by simpa only[b] using _u6 j hj i hi)
  (fun j hj i hi=>by have:=_t6 j hj i hi;rw[b];omega)
  (fun s r l o=>by have:=_u3 s r l o;rw[b,b];omega)
  (fun i hi=>by have:=_t2 i hi;rw[b];omega)
  (fun i hi=>by have:=_t3 i hi;rw[b];omega)
  (fun i hi u q f=>by have:=_t2 i hi;rw[b,t u q f];omega)
  (fun i hi u q f=>by have:=_t3 i hi;rw[b,t u q f];omega)
set_option maxHeartbeats 800000 in
lemma RegCBase.f63 {e:List ℕ} {v x L_H z:ℕ}
   (B:RegCBase e v x L_H z) (hG:_CG e) (r:∀ L ∈ e,2<=L)
   (s:ℕ) (hs6:6<=s) (hsev:s%2=0) (hs_p1:s<=v-2) (hs_p2:z+s<=v+x) :
   _SU (e++List.replicate (v+(x-s)) 3++List.replicate 1 5) (List.replicate (s-1) 7):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;have hx0e:=B.hx0_even;let q:=s-1;let d:=if s%4=2 then s/2-1 else s/2
 have hsrc_rng:2<=d∧d<=s-2∧(s%4=2->2*d+2=s)∧(s%4≠2->2*d=s)∧(2*d+1≠s):=by
   dsimp only[d];split_ifs<;>omega
 clear_value d;let Bo:ℕ->ℕ:=fun i=>if i=0 then 2*s-1 else s-i
 let To:ℕ->ℕ:=fun i=>
   if i=0 then s-1 - d
   else if i<=d then s-i
   else if i < q then s-1 - i
   else s
 have hsq:s+q=2*s-1:=(by omega);have o:s-q=1:=(by omega);have f:=B.f55 hG r s q (by omega) (by omega) (by omega) true (Equiv.refl _) Bo To;rw[o] at f;refine f ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals clear f B hG r e L_H
 . intro i hi;dsimp only[Bo];split_ifs<;>omega
 . intro i hi;dsimp only[To];split_ifs<;>omega
 . intro t l n g b;dsimp only[Bo] at b;split_ifs at b<;>omega
 . intro t l n g b;dsimp only[To] at b;split_ifs at b<;>omega
 . intro i hi j w;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi j w;dsimp only[To];simp;split_ifs<;>omega
 . intro t l n g b;dsimp only[Bo,To] at b;split_ifs at b<;>omega
 . intro i hi j w;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j1 l j2 g b;dsimp only[To] at b;simp at b;split_ifs at b<;>omega
 . intro t l n g b;dsimp only[Bo] at b;simp at b;split_ifs at b<;>omega
 . intro t l n g b;dsimp only[To] at b;simp at b;split_ifs at b<;>omega
 . intro j w i hi;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro j w i hi;dsimp only[To];simp;split_ifs<;>omega
 . intro t l n g;dsimp only[Bo,To];simp;split_ifs<;>omega
 . intro i hi;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi;dsimp only[To];simp;split_ifs<;>omega
 . intro i hi u hu y;dsimp only[Bo];simp;split_ifs<;>omega
 . intro i hi u hu y;dsimp only[To];simp;split_ifs<;>omega
lemma _m {d qs:List ℕ} (L0:ℕ)
  (v:∀ k ∈ qs,L0<=k∧(k-L0)%2=0)
  (x:_SU d (List.replicate qs.length L0)) :
  _CG (d++qs):=by
 let g:=_e0 qs;have f:g.Perm qs:=_h4 qs;have r:g.length=qs.length:=f.length_eq;have n:∀ k ∈ g,L0<=k∧(k-L0)%2=0:=fun k u=>v k (f.subset u);let o:=g.map (fun k=>(k-L0)/2)
 have s:o.Pairwise (·>=·):=by
  rw[List.pairwise_map];exact (_e8 qs).imp (fun {a b} hab=>by omega)
 have q:List.zipWith (fun a e=>a+2*e) (List.replicate g.length L0) o=g:=by
  suffices ∀ l:List ℕ,(∀ k ∈ l,L0<=k∧(k-L0)%2=0)->
    List.zipWith (fun a e=>a+2*e) (List.replicate l.length L0) (l.map fun k=>(k-L0)/2)=l from
   this g n
  intro l
  induction l with
  | nil=>intro _;simp
  | cons a tl ih=>
   intro y;have ha:=y a List.mem_cons_self;have t:∀ k ∈ tl,L0<=k∧(k-L0)%2=0:=fun k u=>y k (List.mem_cons_of_mem a u);simp only[List.length_cons,List.replicate_succ,List.map_cons,List.zipWith_cons_cons];exact congrArg₂ List.cons (by omega) (ih t)
 have x':_SU d (List.replicate g.length L0):=(by rwa[r]);have w:=_e1 o.sum d (List.replicate g.length L0) o (le_refl _) (by simp[o]) s x';rw[q] at w;exact _a9 (List.Perm.append_left d f) w
lemma RegCBase.f64 {g:List ℕ} {z p2 L_H x0:ℕ}
   (B:RegCBase g z p2 L_H x0) (hG:_CG g) (v:∀ L ∈ g,2<=L)
   (v6:8<=x0) (e:List ℕ) (v5:∀ L ∈ e,5<=L∧L%2=1)
   (v3:e.length<=z-2) (v2:x0+e.length<=z+p2) :
   _CG (g++List.replicate (z+p2-e.length) 3++e):=by
 have hp1:=B.hp1_ge;have hp2:=B.hp2_ge;have hx0:=B.hx0_ge;let s:=e.length;have w0:z+p2-s=z+(p2-s):=(by omega);rw[w0]
 by_cases w9:s=0
 . have w6:e=[]:=List.eq_nil_of_length_eq_zero w9;subst w6;simpa[s] using B.toGDL hG
 .
   let qs:=e.filter (fun L=>decide (7<=L));let u:=e.filter (fun L=>!decide (7<=L))
   have f:e.Perm (u++qs):=by
     suffices ∀ l:List ℕ,l.Perm (l.filter (fun L=>!decide (7<=L))++l.filter (fun L=>decide (7<=L))) from
       this e
     intro l;induction l with
     | nil=>simp
     | cons a tl ih=>
       by_cases h7:7<=a
       . simp only[List.filter_cons,decide_eq_true h7,_N,_F,↓reduceIte];exact (List.Perm.cons a ih).trans (List.perm_middle.symm)
       . simp only[List.filter_cons,decide_eq_false h7,Bool.not_false,↓reduceIte,List.cons_append];exact List.Perm.cons a ih
   have w:u=List.replicate u.length 5:=by
     apply List.eq_replicate_iff.mpr;refine ⟨rfl,fun x hx=>?_⟩;rcases List.mem_filter.mp hx with ⟨r,v9⟩
     have:=v5 x r;simp at v9;omega
   have d:∀ L ∈ qs,7<=L∧L%2=1:=fun L hL=>by
     rcases List.mem_filter.mp hL with ⟨r,h7⟩
     have:=v5 L r;simp at h7;omega
   let q:=qs.length
   have hlen_sum:u.length+q=s:=by
     have:=f.length_eq;simp at this;omega
   have y:u.length=s-q:=(by omega)
   have b:_CG (g++List.replicate (z+(p2-s)) 3++List.replicate (s-q) 5++qs)->
       _CG (g++List.replicate (z+(p2-s)) 3++e):=by
     intro w1
     have hp:(g++List.replicate (z+(p2-s)) 3++List.replicate (s-q) 5++qs).Perm
         (g++List.replicate (z+(p2-s)) 3++e):=by
       rw[_AA,<- y,<- w];exact List.Perm.append_left _ f.symm
     exact _a9 hp w1
   by_cases v1:q=0∨q+2<=s∨(q+1=s∧s%2=1)
   . apply b
     exact _m 5 (fun L hL=>by have:=d L hL;omega)
       (B.f58 hG s q (by omega) (by omega) v3 v2 v1)
   .
     by_cases w3:s=1
     . have v8:q=1:=(by omega)
       have o:∃ L,qs=[L]:=by
         cases hq:qs with | nil=>simp[q,hq] at v8 | cons L tl=>
           cases tl with | nil=>exact ⟨L,rfl⟩| cons _ _=>simp[q,hq] at v8
       rcases o with ⟨L,n⟩;have hL7:=d L (by rw[n];simp);apply b;rw[show s-q=0 by omega,List.replicate_zero,List.append_nil,w3]
       by_cases h7:L=7
       . rw[n,h7];exact B.f56 hG (by omega)
       . have w7:=B.f57 hG (by omega);have hG9:=_m 9 (qs:=[L]) (fun x hx=>by simp at hx;subst hx;omega) (by simpa using w7);rwa[n]
     . by_cases v7:s=2∧q=1
       . rcases v7 with ⟨w5,v4⟩;apply b;rw[w5,v4];have hU:=B.f59 hG v (by omega);exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,v4] using hU)
       . by_cases w4:q=s
         . apply b;rw[show s-q=0 by omega]
           by_cases t:s%2=0
           . have hU:=B.f60 hG v s (by omega) t v3 v2;exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,w4] using hU)
           . have hU:=B.f61 hG v s (by omega) (by omega) v3 v2;exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,w4] using hU)
         .
           have v0:q=s-1:=(by omega);have t:s%2=0:=(by omega);have hs4:4<=s:=(by omega);apply b;rw[show s-q=1 by omega]
           by_cases w2:s=4
           . rw[w2];have w8:qs.length=3:=(by omega);have hU:=B.f62 hG v v6 (by omega) (by omega);exact _m 7 (fun L hL=>by have:=d L hL;omega) (by rwa[w8])
           . have hU:=B.f63 hG v s (by omega) t v3 v2;exact _m 7 (fun L hL=>by have:=d L hL;omega) (by simpa[q,v0] using hU)
def _C0 (c d:ℕ) (b:List ℕ):Prop:=
 if c=1 then _CG (List.replicate d 3++b)
 else _CG (4::(List.replicate d 3++b))
def _g6 (c:ℕ) (h:ℤ):Bool:=
 if c==1 then decide (h=0)||(decide (6<=h)&&decide (h%3=0))
 else decide (4<=h)&&decide ((h-4)%3=0)
lemma _f9
   (l:_CG [4])
   (d:∀ n,2<=n->_CG (List.replicate n 3))
   (f:∀ n,1<=n->_CG (4::List.replicate n 3))
   { c:ℕ} (o:c=1∨c=2) {h:ℕ} (e:_g6 c (h:ℤ)=true) :
   ∃ ks_H:List ℕ,_CG ks_H∧(∀ L ∈ ks_H,2<=L)∧ks_H.sum=h ∧
     (∀ a,(if c=1 then List.replicate (h/3+a) 3 else 4::List.replicate ((h-4)/3+a) 3)=
        ks_H++List.replicate a 3):=by
 rcases o with rfl | rfl
 . simp only[_g6,_BS,↓reduceIte,_O,_A,_D] at e;refine ⟨List.replicate (h/3) 3,?_,?_,?_,?_⟩
   . rcases e with g |⟨h6,hm⟩
     . have:h/3=0:=by omega
       rw[this,List.replicate_zero];exact _f7
     . exact d (h/3) (by omega)
   . intro L b;rw[(List.mem_replicate.mp b).2];omega
   . simp only[_SR,smul_eq_mul];omega
   . intro a;simp only[↓reduceIte,List.replicate_add]
 . simp only[_g6,show (2==1)=false by decide,_F,↓reduceIte,_A,_D] at e;refine ⟨4::List.replicate ((h-4)/3) 3,?_,?_,?_,?_⟩
   . by_cases g:(h-4)/3=0
     . rw[g,List.replicate_zero];exact l
     . exact f ((h-4)/3) (by omega)
   . intro L b;rcases List.mem_cons.mp b with rfl | b'
     . omega
     . rw[(List.mem_replicate.mp b').2];omega
   . simp only[List.sum_cons,_SR,smul_eq_mul];omega
   . intro a;simp only[show (2:ℕ)≠1 by decide,↓reduceIte,List.cons_append,List.replicate_add]
lemma _k7
   (h4:_CG [4])
   (w:∀ n,2<=n->_CG (List.replicate n 3))
   (v:∀ n,1<=n->_CG (4::List.replicate n 3))
   (b:_RC) (s:_b b=true)
   { c u:ℕ} (hc:c=1∨c=2) {d:List ℕ} (t:∀ L ∈ d,5<=L∧L%2=1)
   (q:_g6 c (b.h:ℤ)=true)
   (k:ℕ)
   (f:u+d.length=b.f84+b.f85+2*b.step*k+(if c=1 then b.h/3 else (b.h-4)/3))
   (o:8<=(if b.hs<=1 then b.f84+b.step*k+b.h else b.f84+b.step*k))
   (z:d.length<=b.f84+b.step*k-2)
   (y:(if b.hs<=1 then b.f84+b.step*k+b.h else b.f84+b.step*k)+d.length<=(b.f84+b.step*k)+(b.f85+b.step*k)) :
   _C0 c u d:=by
 rcases _f9 h4 w v hc q with ⟨ks_H,hG,x,l,g⟩;rcases _e6 b s l k with ⟨B⟩;have r:=B.f64 hG x o d t z y;have e:=g ((b.f84+b.step*k)+(b.f85+b.step*k)-d.length);unfold _C0;have h2sk:b.step*k+b.step*k=2*b.step*k:=(by ring);rcases hc with rfl | rfl
 . simp only[↓reduceIte] at e f ⊢
   have:b.h/3+(b.f84+b.step*k+(b.f85+b.step*k)-d.length)=u:=by omega
   rw[this] at e;rwa[e]
 . simp only[show (2:ℕ)≠1 by decide,↓reduceIte] at e f ⊢
   have:(b.h-4)/3+(b.f84+b.step*k+(b.f85+b.step*k)-d.length)=u:=by omega
   rw[this] at e;rw[<- List.cons_append,e];exact r
def _n (b:List _RC):Bool:=
 decide (b.length=24)&&
 (List.range 2).all (fun g=>
  let c:=g+1
  (List.range 12).all fun d=>
   match b[g*12+d]? with
   | none=>false
   | some sp=>
    let l:=if c==1 then sp.h/3 else (sp.h-4)/3;let f:=sp.f84+sp.f85+l;let e:=if sp.hs<=1 then sp.h else 0
    _g6 c (sp.h:ℤ)&&
    decide (sp.step=6)&&
    decide (f<=74)&&
    decide (f%12=d)&&
    decide (8<=sp.f84+e)&&
    decide (f+4<=2*sp.f84+36)&&
    decide (f+2*e<=2*sp.f85+36))
def _a (c:ℕ) (b:List (ℕ × List (List ℕ))):Bool:=
 b.all fun p=>
  let d:=if c==1 then List.replicate p.1 3 else 4::List.replicate p.1 3
  (p.2.map List.length==d)&&_a0 d.sum p.2
def _c4 (c:ℕ) (e:List (ℕ × List (List ℕ))) (b:List _RC):Bool:=
 let l:=c-1;let d:=if c==1 then 2 else 1
 decide (b.length=24)&&
 (List.range 12).all (fun g=>
  match b[l*12+g]? with
  | none=>false
  | some sp=>
   let f:=if c==1 then sp.h/3 else (sp.h-4)/3
   _g6 c (sp.h:ℤ)&&
   decide ((sp.f84+sp.f85+f)%12=g)&&
   (decide (f=0)||e.any (fun p=>p.1==f)))&&
 (List.range (74-d)).all (fun o=>
  let n:=d+o
  e.any (fun p=>p.1==n)||
  match b[l*12+n%12]? with
  | none=>false
  | some sp=>
   let f:=if c==1 then sp.h/3 else (sp.h-4)/3
   decide (sp.f84+sp.f85+f<=n))
lemma _b4 {c:ℕ} {b:List (ℕ × List (List ℕ))}
   (g:_a c b=true) {n:ℕ} (e:b.any (fun p=>p.1==n)=true) :
   _CG (if c=1 then List.replicate n 3 else 4::List.replicate n 3):=by
 rcases List.any_eq_true.mp e with ⟨⟨m,r⟩,d,f⟩;have t:m=n:=_BE.mp f;subst t;have q:=_AL.mp g (m,r) d;simp only[_A,_BE] at q;have s:=_v _ r q.1 q.2
 by_cases l:c=1
 . subst l;simpa using s
 . have o:(c==1)=false:=beq_false_of_ne l;simpa[l,o] using s
lemma _a6
   (h4:_CG [4])
   { c:ℕ} (hc:c=1∨c=2)
   { v5:List (ℕ × List (List ℕ))} (v3:_a c v5=true)
   { d:List _RC} (w2:d.all _b=true)
   (l:_n d=true)
   (v2:_c4 c v5 d=true)
   { n:ℕ} (hn:(if c=1 then 2 else 1)<=n) :
   _CG (if c=1 then List.replicate n 3 else 4::List.replicate n 3):=by
 simp only[_c4,_A,_D,_AL] at v2;rcases v2 with ⟨⟨hlen,v1⟩,s⟩
 have u:∀ e:_RC,_b e=true->
     let y:=if c==1 then e.h/3 else (e.h-4)/3
     _g6 c (e.h:ℤ)=true->
     (y=0∨v5.any (fun p=>p.1==y)=true)->
     (e.f84+e.f85+y)%12=n%12->
     e.step=6->e.f84+e.f85+y<=n->
     _CG (if c=1 then List.replicate n 3 else 4::List.replicate n 3):=by
   intro e w1 y w g v r hle;let f:=if c=1 then List.replicate y 3 else 4::List.replicate y 3
   have hG:_CG f:=by
     rcases g with h0 | v8
     . rcases hc with rfl | rfl
       . simp[f,h0];exact _f7
       . simp[f,h0];exact h4
     . exact _b4 v3 v8
   have v6:f.sum=e.h:=by
     rcases hc with rfl | rfl
     . simp only[_g6,_BS,↓reduceIte,_O,_A,_D] at w;simp only[f,y,_BS,↓reduceIte,_SR,smul_eq_mul];omega
     . simp only[_g6,show (2==1)=false by decide,_F,↓reduceIte,_A,_D] at w;simp only[f,y,show (2:ℕ)≠1 by decide,show (2==1)=false by decide,_F,↓reduceIte,List.sum_cons,_SR,smul_eq_mul];omega
   let k:=(n-(e.f84+e.f85+y))/12;rcases _e6 e w1 v6 k with ⟨B⟩;have t:=B.toGDL hG;have v0:y+(e.f84+e.step*k+(e.f85+e.step*k))=n:=(by rw[r];omega);rcases hc with rfl | rfl
   . simp only[f,↓reduceIte,<- List.replicate_add] at t ⊢;rwa[v0] at t
   . simp only[f,show (2:ℕ)≠1 by decide,↓reduceIte,List.cons_append,<- List.replicate_add] at t ⊢;rwa[v0] at t
 let ci:=c-1;have v9:ci < 2:=(by omega);have z:n%12 < 12:=Nat.mod_lt _ (by omega);have b:ci*12+n%12 < d.length:=(by omega);have o:=v1 (n%12) (_MR.mpr z);rw[List.getElem?_eq_getElem b] at o;simp only[_A,_O,_D] at o;rcases o with ⟨⟨w,v⟩,g⟩;set e:=d[ci*12+n%12]'b;have q:=_AL.mp w2 e (_GM b)
 by_cases h74:74<=n
 . simp only[_n,_A,_D,_AL] at l;have hu:=l.2 ci (_MR.mpr v9) (n%12) (_MR.mpr z);rw[show ci+1=c by omega,List.getElem?_eq_getElem b] at hu;simp only[_A,_D] at hu;have r:e.step=6:=hu.1.1.1.1.1.2;have hle74:e.f84+e.f85+(if c==1 then e.h/3 else (e.h-4)/3)<=74:=hu.1.1.1.1.2;exact u e q w g v r (by omega)
 . have hmin_eq:(if c==1 then 2 else 1)=(if c=1 then 2 else 1):=(by rcases hc with rfl | rfl<;>rfl);have w0:n-(if c==1 then 2 else 1) < 74-(if c==1 then 2 else 1):=(by omega);have v7:=s (n-(if c==1 then 2 else 1)) (_MR.mpr w0);have v4:(if c==1 then 2 else 1)+(n-(if c==1 then 2 else 1))=n:=(by omega);rw[v4] at v7;simp only[_O] at v7;rcases v7 with v8 | x
   . exact _b4 v3 v8
   . rw[List.getElem?_eq_getElem b] at x;simp only[_D] at x
     have r:e.step=6:=by
       simp only[_n,_A,_D,_AL] at l;have hu:=l.2 ci (_MR.mpr v9) (n%12) (_MR.mpr z);rw[show ci+1=c by omega,List.getElem?_eq_getElem b] at hu;simp only[_A,_D] at hu;exact hu.1.1.1.1.1.2
     exact u e q w g v r x
def _g7 {α:Type} (bits:ℕ) (dec:ℕ->α):ℕ->ℕ->List α
 | 0,_=>[]
 | n+1,w=>dec (w%(1<<<bits))::_g7 bits dec n (w >>> bits)
def _j7 (d:List ℕ) (b:ℕ):ℕ->ℕ->List ℕ
 | 0,_=>[]
 | fuel+1,cur=>
  let nxt:=d.getD cur 0
  if nxt==b then [cur] else cur::_j7 d b fuel nxt
def _e9 (d:List ℕ) (M:ℕ):ℕ->ℕ->List (List ℕ)
 | 0,_=>[]
 | n+1,vis=>
  let i:=M-1 - n
  if vis.testBit i then _e9 d M n vis
  else
   let b:=_j7 d i M i;let vis':=b.foldl (fun e x=>e|||(1<<<x)) vis
   b::_e9 d M n vis'
def _m2 (b:List ℕ):ℕ->ℕ->List ℕ × ℕ
 | 0,w=>([],w)
 | n+1,w=>
  let len:=b.length;let d:=w%len;let (rest,w'):=_m2 (b.eraseIdx d) n (w/len)
  (b.getD d 0::rest,w')
def _i9 (c n w:ℕ):(ℕ × List (List ℕ)) × ℕ:=
 let M:=(if c==1 then 0 else 4)+3*n;let (pi,w'):=_m2 (List.range M) M w;let b:=_e9 pi M M 0;let e:=b.filter (fun d=>d.length==4);let f:=b.filter (fun d=>d.length !=4)
 ((n,e++f),w')
def toF4':ℕ->Fin 4 | 0=>⟨0,by decide⟩| 1=>⟨1,by decide⟩| 2=>⟨2,by decide⟩| _=>⟨3,by decide⟩
def _r (n w:ℕ):List _RC:=
 _g7 29 (fun v=>
  let d:=v%256;let v:=v >>> 8;let b:=v%256;let v:=v >>> 8;let h:=v%32;let v:=v >>> 5;let hs:=v%8;let v:=v >>> 3;let s1:=v%4;let v:=v >>> 2;let s2:=v%4
  { f84:=d,f85:=b,h:=h,hs:=hs,s1:=toF4' s1,s2:=toF4' s2,step:=if (v >>> 2)%2==1 then 6 else 0}) n w
def _s9 (c n w:ℕ):List (List ℕ):=(_i9 c n w).1.2
def uN1 (n w:ℕ):=_s9 1 n w
def uN2 (n w:ℕ):=_s9 2 n w
lemma _h {α:Type} {p:α->Bool} {a b:List α}
  (d:a.all p=true) (e:b.all p=true):(a++b).all p=true:=by
 simp[d,e]
def _i1 (c:ℕ):List (ℕ × ℕ):=
 if c==1 then [(48,22),(25,5),(74,36),(51,11),(40,22),(29,9),(42,16),(43,11),(68,30),(33,5),(46,16),(35,7)] else [(48,14),(25,5),(38,6),(27,5),(28,6),(41,7),(54,8),(31,5),(32,6),(33,5),(34,6),(47,7)]
def _a7 (b:List _RC):Bool:=
 decide (b.length=24)&&
 (List.range 2).all fun g=>
  let c:=g+1
  (List.range 12).all fun d=>
   match b[g*12+d]? with
   | none=>false
   | some sp=>
    let p:=(_i1 c).getD d (74,36);let l:=if c==1 then sp.h/3 else (sp.h-4)/3;let f:=sp.f84+sp.f85+l;let e:=if sp.hs<=1 then sp.h else 0
    _g6 c (sp.h:ℤ)&&
    decide (sp.step=6)&&
    decide (f=p.1)&&
    decide (f%12=d)&&
    decide (8<=sp.f84+e)&&
    decide (f+4<=2*sp.f84+p.2)&&
    decide (f+2*e<=2*sp.f85+p.2)
lemma _d7
  (h4:_CG [4])
  (v9:∀ n,2<=n->_CG (List.replicate n 3))
  (v7:∀ n,1<=n->_CG (4::List.replicate n 3))
  { d:List _RC} (w1:d.all _b=true)
  (v0:_a7 d=true)
  { c u:ℕ} (hc:c=1∨c=2) {b:List ℕ} (v3:∀ L ∈ b,5<=L∧L%2=1)
  (g:let p:=(_i1 c).getD ((u+b.length)%12) (74,36);p.1<=u+b.length∧b.length+p.2<=u) :
  _C0 c u b:=by
 simp only[_a7,_A,_D,_AL] at v0;rcases v0 with ⟨hlen,z⟩;let ci:=c-1;have w0:ci < 2:=(by omega);have v4:ci+1=c:=(by omega);let o:=(u+b.length)%12;have v2:o < 12:=Nat.mod_lt _ (by omega);have l:ci*12+o < d.length:=(by omega);have f:=z ci (_MR.mpr w0) o (_MR.mpr v2);rw[v4,List.getElem?_eq_getElem l] at f;dsimp only at f g;change ((_i1 c).getD o (74,36)).1<=u+b.length∧b.length+((_i1 c).getD o (74,36)).2<=u at g;simp only[_A,_D] at f;rcases f with ⟨⟨⟨⟨⟨⟨v8,e⟩,t⟩,s⟩,x⟩,y⟩,w⟩;set q:=d[ci*12+o]'l;have v1:=_AL.mp w1 q (_GM l);let sh:=if c==1 then q.h/3 else (q.h-4)/3;let n0:=q.f84+q.f85+sh;let k:=(u+b.length-n0)/12
 have v:sh=(if c=1 then q.h/3 else (q.h-4)/3):=by
  rcases hc with rfl | rfl<;>simp[sh]
 have hk12:n0+12*k=u+b.length:=by
  have h1:=g.1;dsimp only[n0,k,sh,o] at t s h1 ⊢;omega
 have h1m:n0+4<=2*q.f84+((_i1 c).getD o (74,36)).2:=y
 have r:(if q.hs<=1 then q.f84+6*k+q.h else q.f84+6*k)+b.length<=
   (q.f84+6*k)+(q.f85+6*k):=by
  have v5:n0+2*(if q.hs<=1 then q.h else 0)<=2*q.f85+((_i1 c).getD o (74,36)).2:=w;have h2:=g.2
  by_cases v6:q.hs<=1<;>simp only[v6,↓reduceIte] at v5 ⊢<;>omega
 refine _k7 h4 v9 v7 q v1 hc v3 v8 k (by rw[e,<- v];omega)
  (by rw[e];split_ifs at x ⊢<;>omega) (by rw[e];have h2:=g.2;omega) (by rw[e];exact r)
lemma _l0:_CG [4]:=_v [4] [[0,2,3,1]] (by decide) (by decide)
def zem:=_r 2 0x29001a191291617
def zen:=_r 2 0x29003a2d12f2223
def zeo:=_r 2 0x290022191291213
def zep:=_r 2 0x290032251291611
def zeq:=_r 2 0x2900222112f221d
def zer:=_r 2 0x290026211291813
def zes:=_r 2 0x22881a1914d111c
def zet:=_r 2 0x228816211471312
def zeu:=_r 2 0x2294222d1470b10
def zev:=_r 2 0x22881a2514d171c
def za2:=_r 2 0x228822211470d12
def za3:=_r 2 0x22942e2d1471110
def zN:List _RC:=zem++zen++zeo++zep++zeq++zer++zes++zet++zeu++zev++za2++za3
def _o8:=[(2,uN1 2 0x67),(3,uN1 3 0x528e6),(4,uN1 4 0x3feef63),(5,uN1 5 0x7e89f558ae)]
def _q4:=[(6,uN1 6 0x1225e962e54208),(7,uN1 7 0x16c9de8478ae6ad8e),(8,uN1 8 0x490a6ee9d89ddab81e52),(9,uN1 9 0x232d334cec05b3f4fef29ac7)]
def _p9:=[(10,uN1 10 0xd13e040706c476514eafcf895a1),(11,uN1 11 0x56cfbfa5575410fa537a0b571e0bef2),(12,uN1 12 0x445309886e6664039981a63df59f861f061),(13,uN1 13 0x392ab8ba810c2bc839696e214e49e35e902d6f5)]
def _o2:=[(14,uN1 14 0x3c1580ba8647485c463b47fb98113861c725630e78f),(15,uN1 15 0x4e0ea0ad8059bbaf52f7ea5441e1a9afd59e265f7862ab3),(16,uN1 16 0x7b9a69defc2166b5086acdbc089b1f768e098848fcd259ee7f1),(17,uN1 17 0xeba8f8b98ad088cd3a349fe517b6a5e7523d90144475251c4bfef93)]
def _p1:=[(18,uN1 18 0x217277f64d211358817317578f108d3ecaafd0dd169d88c77b28267c0be5),(19,uN1 19 0x59996c6eb6d4398d5d17f0aa50bdef5e9c6f402df5973dd4ac9d4c0077017973)]
def _m7:=[(20,uN1 20 0x118b5727ef29e8174841a0bcfa6fb3d1fe4cbb65a62125a1ed4c4a1d901bc734e6a9f),(21,uN1 21 0x3fc8f1dc3c9e259131b0f0b6352a3331dad8356b88a9ab311a0d44e1ac7c7a9ed575aee7d)]
def _o9:=[(22,uN1 22 0x10b395943e5fa40e6ba77f44a0279b52e567685f0568863fd9c54c262d046d5250910ca3d1e8b1),(23,uN1 23 0x501d2eb4c4a232120a1273fb292df93c45d91e88b60f8ac65deeae410d11394bc1d3a91ec2b7f88e63)]
def _n8:=[(24,uN1 24 0x1b5705796694440f95b9fb44b2886f27c624502bb82f97de061034aa2237a15f0dbf2b3d689de35aac1af39),(26,uN1 26 0x49934972874022a578a4b81452bf2005a41b1960f71d2cd47dc85e7869add7e3ab7d49451cdff9086a9d2a2e1a6fcadb)]
def _m6:=[(27,uN1 27 0xa472132f2bd8408352e2546b72e608f4fa6e8ba29db5c4deca2b2a6436daebc4066240a792ee8c76a8570981694fb3f28bb0),(28,uN1 28 0x13958df4743d859ee98d847b75642fc1ca35eb1a3e6fdd3c53f30702da33ef939c10dfbb0f8b9f7c739da0e06eaf769a71e931859c)]
def _o4:=[(30,uN1 30 0x7fc144aa2685478f182faeb5dc272e014eb498e76ec5e0af295727a6a56914d81d965b3f125c7be09f132fcf533eaf955f9a1143cb9bfec818f),(31,uN1 31 0x1b41ab5b4f02e588621822efd792a17fabd3d04056638bbe83521430ff9c6acff4db7c517ded7ef85b92ee83998d5542a8d042b3fc666302130359d2)]
def _k0:=[(32,uN1 32 0x11761fb7c64b061de7188e4a9907dde70c8351f4d3fb74b35d82bb6c416430712ec637b6729b80794238b8a6ffcf4704e724e48a55158aae9c4cc80ff5464),(34,uN1 34 0x4462d40b5a2c8b0f1c0de26ac03e8c4061bbab0f514f455d31f94a4776e9dfd2136f432c24bcfa1267980f3bf9798e37121b1e6b15bec41527d9e700504c37c7e2dfa63)]
def _k9:=[(36,uN1 36 0x55b12f7bc10c533589468e4abdf2cffb2753b7917cc8c80678360a837c640267e5257cfca1d3a8aa70eab4716dea0a96c471102df7906654980feea5da7b527e56fee09cf4282114a),(38,uN1 38 0x95a71835276a3e603b2e3fee983e93dd4ffd8794f9ffc0e358477cc17877515102f129851cd570c67749fcb035178ff586cb72f1699a2a1d1b16e93eda0160f98a942be1362adf3d11802f88337)]
def _k1:=[(39,uN1 39 0x316449307b31bae099b1952a618c82653884f45ecc8109a934160319e000eb4c3b685e3ab526e28a964524c0333089d97bf8b660d2046d1c379791c4194d42a317e80b8840432b9edc715a228df04339)]
def _k6:=[(44,uN1 44 0x1355bb04be109de4326575ed27c75c15a524891f0144d8b564bdf6748571b23153c2a39131331281258a39b15557be72abdc220981251440f88f4eb68f98ed3c7bf4bba2e9beff7bb860826b7b0f70639144a66a67a8a3f862830acefdd)]
def _j9:=[(50,uN1 50 0x1d07da7ecb62cbddc2a166afb4cb7e402db5f32a6735a71fbdef62a8877697397f08d28515d98de29683b6af785ba3f9ce57a4ed325dd380f4975c917779b6b2608e588c33786aa04373971bf45262c6d53c0d2f29d1f8e4c38c133a089134e134fc3b76e33ddb3d69fe35ec9eb)]
def _l4:=[(56,uN1 56 0x17932fa79d3a42e8ec378d7be336a6db71f89745d530ac65ddbb380237b46ec66964b7952902147fd2e23475cfa0f57ccc6a1b25c4fae49adfa3b63cbaecc48aedcf222e805750c59d07820c95315aefb434d82293b310c67dec6243ee0c87bb9410982f39037efa0c7387414015ec76e914d43931f3b10a8b088bc77819)]
def _k5:=[(62,uN1 62 0x83700bbaa0017902770e4bd2ff7bb23a9882cd48db517d3fce6c27dcbe23041f37bcc59b46f260eadaef3af01b35c8f65747d795ac5e2e96257cb59f6e54854ff437fcf51bafc56093abe36ae816985c169efbc88ebb346aec5a8c929a0147b5650384532d6e58c9a90664a7af168dec06b4c3254dd991e2dba3b600045cf9e6dab298454de38cea89ee91e57354f)]
def _h7:=_o8++_q4++_p9++_o2++_p1++_m7++_o9++_n8++_m6++_o4++_k0++_k9++_k1++_k6++_j9++_l4++_k5
def _p6:=[(1,uN2 1 0xb77),(2,uN2 2 0x20faa1),(3,uN2 3 0x16096c391),(4,uN2 4 0xf801204d92c)]
def _o0:=[(5,uN2 5 0xad7028d01da62e),(6,uN2 6 0x37d84cf8d063172b39),(7,uN2 7 0x5d46068f9669ea33be13d),(8,uN2 8 0x2fc98db66fe4063f92f8f7ddf)]
def _n4:=[(9,uN2 9 0x13a7ce4017e21991e79a44f7481ef),(10,uN2 10 0xb492e964aded107d5d315743eaafb19a),(11,uN2 11 0x744416a022de03aadca4c42e6e9597b2e322),(12,uN2 12 0x8eeacaf8f4b043371eb6d1c0dd646fb15c4856c0)]
def _o6:=[(13,uN2 13 0x5667666b76a8e6b7f4d58b00e852f920871c0ac560d6),(14,uN2 14 0xe06a0e4a69b8612e39f15f35d851b34928a803e11e8b7fcd),(15,uN2 15 0x17a88e3a72468fc8c236dc1a5a6dc0b3876975bfa0d9a26d4b697),(16,uN2 16 0x2fde5283fe1aaa943cabd95e81da0fa31cb3ec8fd99cd60ebdfa6772e)]
def _n7:=[(17,uN2 17 0x72f97c317e9e549ac3c08b45b0524c3bfa1c05637ddc58ce10c120a73a7d4),(18,uN2 18 0x144cc2911469db81a92249612ccf73d8891ac459fba533ce4dc9b1f23889b01b8a),(19,uN2 19 0x281369361461474f0bcfa75e4858cea13e75286241f2ef16d1538be872d84987f49d7)]
def _n2:=[(20,uN2 20 0xff23c771a33be9297c7a2429d55dfc52153e63261ac3fb4d9d8f57f9f06266a2e7ec23abb2),(21,uN2 21 0x45f0025cbe060f71bca8305d5ee63fbe99133ab42d91102a62db00646940854e0dc9c0d61f8239e)]
def _o1:=[(22,uN2 22 0x15e7fac56b9726f36c7f49eaed7d99d322f043e4eb194fcfb5002ee4e74cb8617d0d38b4556d9eb4f228),(23,uN2 23 0x7cbd08f9e40aac117146bf30d3a892bd45c694f71c9997ab82fb3d71b08d25b8fd304edab7ca0d3a08bfaf2b)]
def _q3:=[(24,uN2 24 0x322d608cd9620ad5d3c7f05758d9d9babd6ad5e9246fcb020203cced1e54e4e6da19faed5f59341b4bcbfa4028b9b),(26,uN2 26 0xb816d64dff9e0c5776e41e6def10e90946d68cd203138509dc44b0b4d21df4a2f701129f6014d97368736711c92eb824899c99)]
def _n0:=[(29,uN2 29 0x2d69b3687bb15e6f650e4bf536ea8a7f989f8552815ec14bf772b7223d6d1621485f31008b33e29d92de1c3446d53e826072948c23c60fd2c57d1),(30,uN2 30 0x22d4fb39eb2388092754d8932ae1da4c5d4f4cc7074be25350c523f7fbc0d0d75c988463db3d9b7a4835d80bfb74f9a3c71610b4d8ef0eea89ee3f5963)]
def _q1:=[(35,uN2 35 0x247c7137b1323f6dcb72c62015c90a4669ff8f081016f0df6c4b8c3af42c17c4f894bf77b32b51c8bf181c2afe81dcfdfbd851648205fa457724b27b18d61b1723a51261c6649096306),(36,uN2 36 0x2f95832f9fca0614d2db1288113abec817f0e4297c7788db285dacfcd2883fae583115fbcbac4b8206e29af342b2f00fbf798f0624cadf5818cc4865b15f80e832aec2f4b0e99c437c355c52)]
def _l5:=[(42,uN2 42 0x494748bb19c4de7c46609396cbd0f588478c048403224bf626a7af8064bfd93b2a144adb48d04f716909eda1cc7d0188b031ab92d8b8dbeb70a3889b750a39b2a123a4468b769268ac65e43638ff1ec71e6664d026625b07c8c38f0)]
def _i0:=_p6++_o0++_n4++_o6++_n7++_n2++_o1++_q3++_n0++_q1++_l5
def regC24_0_d:PL (zem.all _b=true):=⟨by decide +kernel⟩
def regC24_1_d:PL (zen.all _b=true):=⟨by decide +kernel⟩
def regC24_2_d:PL (zeo.all _b=true):=⟨by decide +kernel⟩
def regC24_3_d:PL (zep.all _b=true):=⟨by decide +kernel⟩
def regC24_4_d:PL (zeq.all _b=true):=⟨by decide +kernel⟩
def regC24_5_d:PL (zer.all _b=true):=⟨by decide +kernel⟩
def regC24_6_d:PL (zes.all _b=true):=⟨by decide +kernel⟩
def regC24_7_d:PL (zet.all _b=true):=⟨by decide +kernel⟩
def regC24_8_d:PL (zeu.all _b=true):=⟨by decide +kernel⟩
def regC24_9_d:PL (zev.all _b=true):=⟨by decide +kernel⟩
def zlw:PL (za2.all _b=true):=⟨by decide +kernel⟩
def zlx:PL (za3.all _b=true):=⟨by decide +kernel⟩
def nc3_1_0_d:PL (_a 1 _o8=true):=⟨by decide +kernel⟩
def nc3_1_1_d:PL (_a 1 _q4=true):=⟨by decide +kernel⟩
def nc3_1_2_d:PL (_a 1 _p9=true):=⟨by decide +kernel⟩
def nc3_1_3_d:PL (_a 1 _o2=true):=⟨by decide +kernel⟩
def nc3_1_4_d:PL (_a 1 _p1=true):=⟨by decide +kernel⟩
def nc3_1_5_d:PL (_a 1 _m7=true):=⟨by decide +kernel⟩
def nc3_1_6_d:PL (_a 1 _o9=true):=⟨by decide +kernel⟩
def nc3_1_7_d:PL (_a 1 _n8=true):=⟨by decide +kernel⟩
def nc3_1_8_d:PL (_a 1 _m6=true):=⟨by decide +kernel⟩
def nc3_1_9_d:PL (_a 1 _o4=true):=⟨by decide +kernel⟩
def nc3_1_10_d:PL (_a 1 _k0=true):=⟨by decide +kernel⟩
def nc3_1_11_d:PL (_a 1 _k9=true):=⟨by decide +kernel⟩
def nc3_1_12_d:PL (_a 1 _k1=true):=⟨by decide +kernel⟩
def nc3_1_13_d:PL (_a 1 _k6=true):=⟨by decide +kernel⟩
def nc3_1_14_d:PL (_a 1 _j9=true):=⟨by decide +kernel⟩
def nc3_1_15_d:PL (_a 1 _l4=true):=⟨by decide +kernel⟩
def nc3_1_16_d:PL (_a 1 _k5=true):=⟨by decide +kernel⟩
def nc3_2_0_d:PL (_a 2 _p6=true):=⟨by decide +kernel⟩
def nc3_2_1_d:PL (_a 2 _o0=true):=⟨by decide +kernel⟩
def nc3_2_2_d:PL (_a 2 _n4=true):=⟨by decide +kernel⟩
def nc3_2_3_d:PL (_a 2 _o6=true):=⟨by decide +kernel⟩
def nc3_2_4_d:PL (_a 2 _n7=true):=⟨by decide +kernel⟩
def nc3_2_5_d:PL (_a 2 _n2=true):=⟨by decide +kernel⟩
def nc3_2_6_d:PL (_a 2 _o1=true):=⟨by decide +kernel⟩
def nc3_2_7_d:PL (_a 2 _q3=true):=⟨by decide +kernel⟩
def nc3_2_8_d:PL (_a 2 _n0=true):=⟨by decide +kernel⟩
def nc3_2_9_d:PL (_a 2 _q1=true):=⟨by decide +kernel⟩
def nc3_2_10_d:PL (_a 2 _l5=true):=⟨by decide +kernel⟩
def zio:PL (_n zN=true):=⟨by decide +kernel⟩
def zew:PL (_a7 zN=true):=⟨by decide +kernel⟩
def Qa:PL (_c4 1 _h7 zN=true):=⟨by decide +kernel⟩
def Qb:PL (_c4 2 _i0 zN=true):=⟨by decide +kernel⟩
lemma _c7:zN.all _b=true:=_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (regC24_0_d.down) (regC24_1_d.down)) (regC24_2_d.down)) (regC24_3_d.down)) (regC24_4_d.down)) (regC24_5_d.down)) (regC24_6_d.down)) (regC24_7_d.down)) (regC24_8_d.down)) (regC24_9_d.down)) (zlw.down)) (zlx.down)
lemma _l1:_a 1 _h7=true:=_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (nc3_1_0_d.down) (nc3_1_1_d.down)) (nc3_1_2_d.down)) (nc3_1_3_d.down)) (nc3_1_4_d.down)) (nc3_1_5_d.down)) (nc3_1_6_d.down)) (nc3_1_7_d.down)) (nc3_1_8_d.down)) (nc3_1_9_d.down)) (nc3_1_10_d.down)) (nc3_1_11_d.down)) (nc3_1_12_d.down)) (nc3_1_13_d.down)) (nc3_1_14_d.down)) (nc3_1_15_d.down)) (nc3_1_16_d.down)
lemma _k2:_a 2 _i0=true:=_h (_h (_h (_h (_h (_h (_h (_h (_h (_h (nc3_2_0_d.down) (nc3_2_1_d.down)) (nc3_2_2_d.down)) (nc3_2_3_d.down)) (nc3_2_4_d.down)) (nc3_2_5_d.down)) (nc3_2_6_d.down)) (nc3_2_7_d.down)) (nc3_2_8_d.down)) (nc3_2_9_d.down)) (nc3_2_10_d.down)
lemma _g5:_a7 zN=true:=zew.down
lemma _d8 (n:ℕ) (b:2<=n):_CG (List.replicate n 3):=by
 simpa using _a6 _l0 (Or.inl rfl) _l1 _c7 zio.down Qa.down (by simpa using b)
lemma _b7 (n:ℕ) (b:1<=n):_CG (4::List.replicate n 3):=by
 simpa using _a6 _l0 (Or.inr rfl) _k2 _c7 zio.down Qb.down (by simpa using b)
end H1B
lemma ZZ (ks:List ℕ) :
    ks.Perm (List.replicate (ks.count 3) 3++ks.filter (·!=3)):=by
  induction ks with
  | nil=>simp
  | cons a tl ih=>
    by_cases ha:a=3
    . subst ha
      simpa[List.count_cons,List.replicate_succ] using ih.cons 3
    . have hb:(a !=3)=true:=by simp[ha]
      have hcnt:(a :: tl).count 3=tl.count 3:=by simp[List.count_cons,ha]
      rw[hcnt,List.filter_cons,if_pos hb]
      exact (ih.cons a).trans List.perm_middle.symm
lemma zex (t3 : ℕ) (odd5:List ℕ)
    (hodd:∀ k ∈ odd5,5<=k ∧ k % 2=1) (hlen:t3+odd5.length=3) :
    zd (4 :: (List.replicate t3 3++odd5)):=by
  have hleng:∀ (ks_free:List ℕ) (os:List ℕ),
      (∀ k ∈ os,5<=k ∧ k % 2=1)->
      zt ks_free (List.replicate os.length 5)->
      zd (ks_free++os):=by
    intro ks_free os ho hU
    exact lengthen_odds5 ho hU
  match ho_len:odd5.length with
  | 0=>
    have hnil:odd5=[]:=List.eq_nil_of_length_eq_zero ho_len
    have ht3:t3=3:=by omega
    subst hnil;subst ht3
    exact hbase_4333
  | 1=>
    have ht3:t3=2:=by omega
    subst ht3
    have hU:zt [4,3,3] (List.replicate odd5.length 5):=by simpa[ho_len] using zej
    simpa using hleng [4,3,3] odd5 hodd hU
  | 2=>
    have ht3:t3=1:=by omega
    subst ht3
    have hU:zt [4,3] (List.replicate odd5.length 5):=by simpa[ho_len] using zek
    simpa using hleng [4,3] odd5 hodd hU
  | 3=>
    have ht3:t3=0:=by omega
    subst ht3
    have hU:zt [4] (List.replicate odd5.length 5):=by simpa[ho_len] using zel
    simpa using hleng [4] odd5 hodd hU
  | n+4=>omega
lemma main_h2:OMA.R_arxiv_1908_11300_R1_H2_R1.H2:=by
  intro ks hlen hodd
  let t3:=ks.count 3
  let odd5:=ks.filter (·!=3)
  have hperm:ks.Perm (List.replicate t3 3++odd5):=ZZ ks
  have hlen_eq:t3+odd5.length=ks.length:=by
    have:=hperm.length_eq;simp at this;omega
  have hodd5:∀ k ∈ odd5,5<=k ∧ k % 2=1:=by
    intro k hk
    rcases List.mem_filter.mp hk with ⟨hm,hne⟩
    have:=hodd k hm
    have hne3:k ≠ 3:=by simpa using hne
    omega
  rw[← hasCycleGDL_iff_hasGDL]
  apply hasCycleGDL_of_perm (hperm.symm.cons 4)
  by_cases h3:t3+odd5.length=3
  . exact zex t3 odd5 hodd5 h3
  . have hbig:4<=t3+odd5.length:=by omega
    by_cases hnil:odd5=[]
    . rw[hnil]
      simpa using H1B._b7 t3 (by rw[hnil] at hbig;simp at hbig;omega)
    . have hr1:1<=odd5.length:=by
        cases h:odd5 with | nil=>exact absurd h hnil | cons _ _=>simp
      by_cases hrc:InRC24 (2==1) t3 odd5.length
      . have hres:=H1B._d7 H1B._l0 H1B._d8 H1B._b7 H1B._c7 H1B._g5 (c:=2) (Or.inr rfl) hodd5 hrc
        simpa[H1B._C0] using hres
      . have hNSW:¬ (2=1 ∧ t3=1 ∧ 24<=odd5.length ∧ odd5.length ≠ 28 ∧ odd5.length ≠ 32):=
          fun h=>by omega
        by_cases hr936:936<=odd5.length
        . match hr:odd5.length % 12 with
          | 0=>simpa[CoreGoal] using H3P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inl hr)
          | 2=>simpa[CoreGoal] using H3P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inl hr))
          | 5=>simpa[CoreGoal] using H3P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inl hr)))
          | 7=>simpa[CoreGoal] using H3P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          | 9=>simpa[CoreGoal] using H3P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
          | 11=>simpa[CoreGoal] using H3P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
          | 1=>simpa[CoreGoal] using H4P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inl hr)
          | 3=>simpa[CoreGoal] using H4P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inl hr))
          | 4=>simpa[CoreGoal] using H4P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inl hr)))
          | 6=>simpa[CoreGoal] using H4P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          | 8=>simpa[CoreGoal] using H4P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
          | 10=>simpa[CoreGoal] using H4P.solve_large_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hr936 hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
          | _+12=>omega
        . match hr:odd5.length % 12 with
          | 0=>simpa[CoreGoal] using H3P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inl hr)
          | 2=>simpa[CoreGoal] using H3P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inl hr))
          | 5=>simpa[CoreGoal] using H3P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inl hr)))
          | 7=>simpa[CoreGoal] using H3P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          | 9=>simpa[CoreGoal] using H3P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
          | 11=>simpa[CoreGoal] using H3P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
          | 1=>simpa[CoreGoal] using H4P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inl hr)
          | 3=>simpa[CoreGoal] using H4P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inl hr))
          | 4=>simpa[CoreGoal] using H4P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inl hr)))
          | 6=>simpa[CoreGoal] using H4P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          | 8=>simpa[CoreGoal] using H4P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
          | 10=>simpa[CoreGoal] using H4P.solve_small_r H1B._d8 H1B._b7 (c:=2) (t3:=t3) rfl hodd5 hbig hr1 (by omega) hrc hNSW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
          | _+12=>omega
end HertzPicouleau
theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H2_R1.H2 := HertzPicouleau.main_h2
