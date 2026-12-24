import OMAStatements.S_mo_271397
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.ZFC.Ordinal
open OMA.S_mo_271397
open _root_ renaming ZFSet→Z,dif_pos→W0,dif_neg→W1,if_pos→W2,if_neg→W3,congrArg₂→Yr,congrArg→W4
open _root_ renaming and_congr_right→W5,exists_congr→W6,imp_congr_right→W7,forall₂_congr→W8
open _root_ renaming and_congr→YO,or_congr_right→YP,forall_congr'→YR,not_congr→YS,iff_of_eq→YV
open _root_ renaming lt_of_lt_of_le→Wo,lt_trichotomy→Wp,insert→YW,absurd→YX,and_iff_right→YY
open ZFSet renaming sep→K,omega→Q,pair→O,sUnion→U,ext→Qx,mem_sep→Qs,pair_inj→Qi,mem_union→Qu
open ZFSet renaming mem_sUnion→Qg,mem_insert_iff→Qn,notMem_empty→Qe,mem_sdiff→Qd,mem_inter→Qm
open ZFSet renaming mem_singleton→Q1,mem_irrefl→Qr,mem_powerset→Qw,mem_wf→Qf,omega_zero→QZ
open ZFSet renaming mem_asymm→Qh,mem_pair→Qv,range→Qc,mem_range→Qa,IsOrdinal→Xq,mk→Xr
open OMA.S_mo_271397 renaming SetFormula→QF,IsCountableIn→QC,IsForcingPoset→QP,IsPosetFilter→QG
open OMA.S_mo_271397 renaming IsGeneric→QJ,IsDense→QD,IsProperIn→QR,IsClubIn→QL,IsTransitiveSet→QV
open OMA.S_mo_271397 renaming IsCTM→QT,PosetMem→QM,PosetLe→QK,EvalNameRel→Wt,GenExt→QO,IsPName→QI
open OMA.S_mo_271397 renaming IsFunc→Qq,IsCountableSubsetIn→QX
open Classical renaming propDecidable→Q0,choose_spec→Q2,choose→Q3,byContradiction→Q4,decEq→Q5
open Or renaming inl→Q8,inr→Q9
open False renaming elim→Q7
open Fin renaming cons→W9,cases→Wk,forall_fin_one→Wj,ext→Wx,cons_zero→Wy,cons_succ→Wz,succ→Z7
open Iff renaming symm→Yt,rfl→Yu
open Subtype renaming ext→Ys,val→YB
open Function renaming iterate_add_apply→Wa,Surjective→Wb,Injective→Wc,iterate_succ_apply→Wd
open Set renaming Finite→Ye,finite_empty→WG,univ→WH,range→WI,mem_iUnion→WJ,mem_univ→WK
open Set renaming countable_range→WM,countable_coe_iff→WN
open Finset renaming le_card_sdiff→Yg,le_sup→Yh,card_range→Yj,mem_singleton→Yw,mem_insert_of_mem→We
open Finset renaming mem_insert_self→Wf,mem_image→Wg,mem_sdiff→Wh,mem_filter→Wi,mem_toList→Wl
open Finset renaming range→WP,univ→WQ,mem_range→WR,mem_univ→WS,mem_insert→WT,mem_coe→WU
open Nat renaming eq_or_lt_of_le→Yk,eq_zero_or_pos→Yl,lt_irrefl→Ym,not_lt_zero→Yn,zero_le→Yo
open Nat renaming le_refl→Yq,le_sub_one_of_lt→YE,lt_of_not_le→YF,lt_of_lt_of_le→Wn,le_max_left→Wq
open Nat renaming le_max_right→Wr,lt_succ_self→Ws,pair→WY,lt_succ_of_lt→WZ,lt_succ_iff_lt_or_eq→X0
open Nat renaming le_of_succ_le→X1,lt_succ_of_le→X3,rec→X5,exists_eq_succ_of_ne_zero→Xs
open Nat renaming pair_eq_pair→Xt,lt_trans→XK,le_of_lt→XL
open List renaming Nodup→YN,get_mem→X6,mem_iff_get→X7,mem_cons_self→X8,mem_cons_of_mem→X9,Perm→Xb
open List renaming pairwise_cons→XQ
open SetFormula renaming Holds→Xc
open WellFounded renaming fix_eq→Xd
open Quotient renaming sound→Xf,inductionOn→Xg
open PSet renaming Mem→Xu,Equiv→Xv,omega→Xw
open ULift renaming up→XD
open And renaming right→XH
open IsPName renaming intro→Z0
universe u
private lemma Xh{p:Z.{u}→Prop}{x y:Z.{u}}:y∈K p x→y∈x∧p y:=Qs.mp
private lemma Xi{p:Z.{u}→Prop}{x y:Z.{u}}:y∈x∧p y→y∈K p x:=Qs.mpr
private lemma Xj{a b c d:Z.{u}}:O a b=O c d→a=c∧b=d:=Qi.mp
private lemma Xk{x y z:Z.{u}}:z∈x∪y→z∈x∨z∈y:=Qu.mp
private lemma Xl{x y z:Z.{u}}:z∈x∨z∈y→z∈x∪y:=Qu.mpr
private lemma Xn{x y:Z.{u}}:(∃z∈x,y∈z)→y∈U x:=Qg.mpr
private lemma Y0{x y z:Z.{u}}:x=y∨x∈z→x∈YW y z:=Qn.mpr
private lemma Y1{x y z:Z.{u}}:x∈YW y z→x=y∨x∈z:=Qn.mp
private lemma Y2{x y z:Z.{u}}:z∈x∧z∉y→z∈x\y:=Qd.mpr
private lemma Y3{x y z:Z.{u}}:z∈x\y→z∈x∧z∉y:=Qd.mp
private lemma Y6{x y:Z.{u}}:x=y→x∈({y}:Z.{u}):=Q1.mpr
private lemma Ya{p:Fin 1→Prop}:p 0→∀i,p i:=Wj.mpr
private lemma V1{M:Set Z.{u}}{a0:Z.{u}}(h0:a0∈M):∀i,![a0] i∈M
 | ⟨0,_⟩=>h0
private lemma V2{M:Set Z.{u}}{a0 a1:Z.{u}}(h0:a0∈M)(h1:a1∈M):∀i,![a0,a1] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
private lemma V3{M:Set Z.{u}}{a0 a1 a2:Z.{u}}(h0:a0∈M)(h1:a1∈M)(h2:a2∈M):∀i,![a0,a1,a2] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
 | ⟨2,_⟩=>h2
private lemma V4{M:Set Z.{u}}{a0 a1 a2 a3:Z.{u}}(h0:a0∈M)(h1:a1∈M)(h2:a2∈M)(h3:a3∈M):∀i,![a0,a1,a2,
 a3] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
 | ⟨2,_⟩=>h2
 | ⟨3,_⟩=>h3
private lemma V5{M:Set Z.{u}}{a0 a1 a2 a3 a4:Z.{u}}(h0:a0∈M)(h1:a1∈M)(h2:a2∈M)(h3:a3∈M)(h4:a4∈M):∀i,
 ![a0,a1,a2,a3,a4] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
 | ⟨2,_⟩=>h2
 | ⟨3,_⟩=>h3
 | ⟨4,_⟩=>h4
private lemma V6{M:Set Z.{u}}{a0 a1 a2 a3 a4
 a5:Z.{u}}(h0:a0∈M)(h1:a1∈M)(h2:a2∈M)(h3:a3∈M)(h4:a4∈M)(h5:a5∈M):∀i,![a0,a1,a2,a3,a4,a5] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
 | ⟨2,_⟩=>h2
 | ⟨3,_⟩=>h3
 | ⟨4,_⟩=>h4
 | ⟨5,_⟩=>h5
private lemma V7{M:Set Z.{u}}{a0 a1 a2 a3 a4 a5
 a6:Z.{u}}(h0:a0∈M)(h1:a1∈M)(h2:a2∈M)(h3:a3∈M)(h4:a4∈M)(h5:a5∈M)(h6:a6∈M):∀i,![a0,a1,a2,a3,a4,a5,
 a6] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
 | ⟨2,_⟩=>h2
 | ⟨3,_⟩=>h3
 | ⟨4,_⟩=>h4
 | ⟨5,_⟩=>h5
 | ⟨6,_⟩=>h6
private lemma V8{M:Set Z.{u}}{a0 a1 a2 a3 a4 a5 a6
 a7:Z.{u}}(h0:a0∈M)(h1:a1∈M)(h2:a2∈M)(h3:a3∈M)(h4:a4∈M)(h5:a5∈M)(h6:a6∈M)(h7:a7∈M):∀i,![a0,a1,a2,a3,
 a4,a5,a6,a7] i∈M
 | ⟨0,_⟩=>h0
 | ⟨1,_⟩=>h1
 | ⟨2,_⟩=>h2
 | ⟨3,_⟩=>h3
 | ⟨4,_⟩=>h4
 | ⟨5,_⟩=>h5
 | ⟨6,_⟩=>h6
 | ⟨7,_⟩=>h7
private noncomputable def bt(f:Z.{u}→Z.{u})(a:Z.{u}):Z.{u}:=by
 classical
 exact Quot.liftOn a (fun p=>Qc (fun i:p.Type=>f (Xr (p.Func i)))) (fun p q c=>by
  ext y;simp only[Qa];rcases(PSet.equiv_iff.mp c)with⟨e,d⟩;constructor
  · rintro⟨i,rfl⟩;obtain⟨j,b⟩:=e i;exact⟨j,W4 f (Xf b.symm)⟩
  · rintro⟨j,rfl⟩;obtain⟨i,b⟩:=d j;exact⟨i,W4 f (Xf b)⟩)
private lemma a8{f:Z.{u}→Z.{u}}{a y:Z.{u}} :y∈bt f a↔∃x∈a,f x=y:=by
 induction a using Xg with
 | h p=>
  change y∈Qc (fun i:p.Type=>f (Xr (p.Func i)))↔_;rw[Qa];constructor
  · rintro⟨i,rfl⟩;exact⟨Xr (p.Func i),show Xu p (p.Func i)from⟨i,Xv.refl _⟩,rfl⟩
  · rintro⟨x,b,rfl⟩;induction x using Xg with
    | h q=>rcases b with⟨i,c⟩;exact⟨i,W4 f (Xf c.symm)⟩
private lemma jq{f:Z.{u}→Z.{u}}{a y:Z.{u}}:(∃x∈a,f x=y)→y∈bt f a:=a8.mpr
private lemma jr{f:Z.{u}→Z.{u}}{a y:Z.{u}}:y∈bt f a→∃x∈a,f x=y:=a8.mp
private noncomputable def ga(S:Set Z.{u})(a:S.Countable):Z.{u}:=by
 classical
 exact if hne:S.Nonempty then Qc (fun k:ULift.{u} ℕ=>(Q3 (a.exists_eq_range hne)) k.down)
 else ∅
private lemma iC{S:Set Z.{u}}(c:S.Countable)(x:Z.{u}) :x∈ga S c↔x∈S:=by
 classical
 unfold ga;split_ifs with b
 · set g:=Q3 (c.exists_eq_range b);have a:S=WI g:=Q2 (c.exists_eq_range b);rw[Qa,a]
   exact⟨fun⟨k,hk⟩=>hk▸⟨k.down,rfl⟩,fun⟨n,hn⟩=>⟨XD n,hn⟩⟩
 · simp[Set.not_nonempty_iff_eq_empty.mp b]
private def aS:ℕ→Z.{u}
 | 0=>∅
 | n+1=>YW (aS n) (aS n)
private lemma gL(n:ℕ):aS n=Xr (PSet.ofNat n):=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[aS,ih];rfl
private lemma bL(x:Z.{u}) :x∈Q↔∃n,x=aS n:=by
 change x∈Xr Xw↔_;constructor
 · intro b;induction x using Xg with
   | h a=>change Xu Xw a at b;rcases b with⟨⟨n⟩,c⟩;refine⟨n,?_⟩;rw[gL];exact Xf c
 · rintro⟨n,rfl⟩;rw[gL];exact⟨XD n,Xv.refl _⟩
private lemma bc(n:ℕ):aS n∈Q:=(bL _).mpr ⟨n,rfl⟩
private lemma cd{n:ℕ}{x:Z.{u}} :x∈aS n↔∃k<n,x=aS k:=by
 induction n with
 | zero=>simp[aS]
 | succ n ih=>
  simp only[aS,Qn,ih];constructor
  · rintro(rfl|⟨k,b,rfl⟩)
    · exact⟨n,Ws n,rfl⟩
    · exact⟨k,WZ b,rfl⟩
  · rintro⟨k,b,rfl⟩;rcases X0.mp b with a|rfl
    · exact Q9 ⟨k,a,rfl⟩
    · exact Q8 rfl
private lemma jC{m:ℕ}{x:Z.{u}}:x∈aS m→∃k<m,x=aS k:=cd.mp
private lemma eo(x:Z.{u}):x∉x:=Qf.induction (C:=fun a=>a∉a) x fun a c b=>c a b b
private lemma bH{m n:ℕ}:aS m∈aS n↔m<n:=by
 constructor
 · intro h;induction n generalizing m with
   | zero=>simp[aS]at h
   | succ n ih=>
    rcases Y1 h with c|f
    · by_contra b;have d:n<m:=Nat.lt_of_not_ge (fun e=>b (X3 e));have a:aS n∈aS m:=by
       clear c h b;induction d with
       | refl=>exact Y0 (Q8 rfl)
       | step _ ih2=>exact Y0 (Q9 ih2)
      exact eo (aS n) (c▸a)
    · exact WZ (ih f)
 · intro h;induction h with
   | refl=>exact Y0 (Q8 rfl)
   | step _ ih=>exact Y0 (Q9 ih)
private lemma dy:Wc aS:=by
 intro m n h;rcases Wp m n with a|rfl|b
 · exact YX (h▸(bH (m:=m) (n:=n)).mpr a) (bH.not.mpr (Ym n))
 · rfl
 · exact YX (h.symm▸(bH (m:=n) (n:=m)).mpr b) (bH.not.mpr (Ym m))
private lemma ek(n:ℕ):(aS n).IsOrdinal:=by
 refine⟨fun y g z f=>?_,fun b a c=>?_⟩
 · obtain⟨m,h,rfl⟩:=jC g;obtain⟨j,i,rfl⟩:=jC f;exact bH.mpr (XK i h)
 · obtain⟨kw,_,rfl⟩:=jC c;obtain⟨kz,d,rfl⟩:=jC a;obtain⟨ky,e,rfl⟩:=jC b;exact bH.mpr (XK e d)
private lemma dH:(Q:Z.{u}).IsOrdinal:=by
 refine⟨fun y g z f=>?_,fun b a c=>?_⟩
 · obtain⟨_,rfl⟩:=(bL y).mp g;obtain⟨k,_,rfl⟩:=jC f;exact bc k
 · obtain⟨_,rfl⟩:=(bL _).mp c;obtain⟨nz,d,rfl⟩:=jC a;obtain⟨ny,e,rfl⟩:=jC b;exact bH.mpr (XK e d)
private lemma bq{g f:Z.{u}}(a:g.IsOrdinal)(b:f∈g) :f.IsOrdinal:=⟨fun _ i _ h=>a.mem_trans' h i b,
 fun d c e=>a.mem_trans' d c (Xq.isTransitive a f b e)⟩
private lemma iD:IsZFCModel (WH:Set Z.{u}):=by
 refine⟨trivial,fun _ _ _ _=>trivial,fun _ _=>trivial,
  fun x _=>⟨x.powerset,trivial,fun z=>by simp⟩,
  trivial,?_,?_,?_⟩
 · intro k m c _ a _;exact⟨K (fun x=>m.Holds WH (W9 x c)) a,trivial,fun x=>Qs⟩
 · intro k m c _ a _ j
   classical
   let P:Z.{u}→Z.{u}→Prop:=fun x y=>m.Holds WH (W9 x (W9 y c));let a':=K (fun x=>∃y,P x y) a
   let f:=fun x:Z.{u}=>if h:∃y,P x y then Q3 h else ∅;refine⟨bt f a',trivial,fun y=>?_⟩
   simp only[WK,true_and,a8,Qs,a'];constructor
   · rintro⟨x,⟨e,d⟩,rfl⟩;exact⟨x,e,by simpa only[f,W0 d] using Q2 d⟩
   · rintro⟨x,e,p⟩;have d:∃z,P x z:=⟨y,p⟩;refine⟨x,⟨e,d⟩,?_⟩;simp only[f,W0 d]
     exact j x e _ trivial _ trivial (Q2 d) p
 · intro a _ q l
   classical
   let b:=fun x:Z.{u}=>if h:∃z,z∈x then Q3 h else ∅;refine⟨bt b a,trivial,fun x e=>?_⟩
   have d:∃z,z∈x:=by by_contra h;apply q x e;ext z;simp only[Qe,iff_false];exact fun hz=>h ⟨z,hz⟩
   have L:b x∈x:=by simpa only[b,W0 d] using Q2 d
   refine⟨b x,⟨L,jq ⟨x,e,rfl⟩⟩,?_⟩;rintro z ⟨s,I⟩;obtain⟨n,g,rfl⟩:=jr I;have i:∃w,w∈n:=by
    by_contra h;apply q n g;ext w;exact⟨fun V=>Q7 (h ⟨w,V⟩),fun V=>(Qe w V).elim⟩
   have o:b n∈n:=by simpa only[b,W0 i] using Q2 i
   by_cases hxx:x=n
   · subst hxx;rfl
   · exact Q7 (l x e n g hxx (b n) ⟨s,o⟩)
private def d7:{n:ℕ}→QF n→ℕ
 | _,.eq i j=>WY 0 (WY i.1 j.1)
 | _,.mem i j=>WY 1 (WY i.1 j.1)
 | _,.not phi=>WY 2 (d7 phi)
 | _,.imp phi psi=>WY 3 (WY (d7 phi) (d7 psi))
 | _,.all phi=>WY 4 (d7 phi)
private lemma iX(n:ℕ) :Wc (d7 (n:=n)):=by
 intro b a h;induction b with
 | eq i₁ j₁=>
  cases a <;> simp[d7,Xt]at h
  rcases h with⟨d,c⟩;exact Yr SetFormula.eq (Wx d) (Wx c)
 | mem i₁ j₁=>
  cases a <;> simp[d7,Xt]at h
  rcases h with⟨d,c⟩;exact Yr SetFormula.mem (Wx d) (Wx c)
 | not p₁ ih=>
  cases a <;> simp[d7,Xt]at h
  exact W4 SetFormula.not (ih h)
 | imp p₁ q₁ ihp ihq=>
  cases a <;> simp[d7,Xt]at h
  exact Yr SetFormula.imp (ihp h.1) (ihq h.2)
 | all p₁ ih=>
  cases a <;> simp[d7,Xt]at h
  exact W4 SetFormula.all (ih h)
private lemma iZ(n:ℕ):Countable (QF n):=Wc.countable (iX n)
private noncomputable def fH{n:ℕ}(a:QF (n+1)) (b:Fin n→Z.{u}):Z.{u}:=
 @dite _ (∃x:Z.{u},¬a.Holds WH (W9 x b)) (Q0 _) (fun h=>Q3 h) (fun _=>∅)
private lemma ia{n:ℕ}{a:QF (n+1)} {b:Fin n→Z.{u}} (c:∃x:Z.{u},¬a.Holds WH (W9 x b)) :
 ¬a.Holds WH (W9 (fH a b) b):=by
 classical
 unfold fH;convert Q2 c;exact W0 c
private noncomputable def gB(S:Set Z.{u}):Set Z.{u}:=S∪⋃ (n:ℕ),⋃ (a:QF (n+1)),
 WI (fun b:Fin n→S=>fH a (fun i=>(b i).1))
private lemma iY{S:Set Z.{u}}(e:S.Countable) :(gB S).Countable:=by
 refine e.union (Set.countable_iUnion fun n=>?_);have b:Countable (QF (n+1)):=iZ (n+1)
 refine @Set.countable_iUnion _ _ _ b fun c=>?_
 have d:Countable S:=WN.mp e;have a:Countable (Fin n→S):=by
  clear c b;induction n with
  | zero=>exact Subsingleton.to_countable
  | succ m ihm=>
   have h:Countable (S × (Fin m→S)):=@instCountableProd _ _ d ihm
   exact Wb.countable (f:=fun p:S × (Fin m→S)=>W9 p.1 p.2)
    fun g=>⟨(g 0,Fin.tail g),Fin.cons_self_tail g⟩
 exact @WM _ _ a _
private noncomputable def e9:ℕ→Set Z.{u}
 | 0=>{∅,Q}
 | k+1=>gB (e9 k)
private lemma ie{j k:ℕ}(h:j≤k) :e9.{u} j⊆e9.{u} k:=by
 induction h with
 | refl=>exact Set.Subset.rfl
 | step _ ih=>exact ih.trans Set.subset_union_left
private noncomputable def bI:Set Z.{u}:=⋃ k:ℕ,e9.{u} k
private lemma g6:(bI.{u}).Countable:=by
 refine Set.countable_iUnion fun k=>?_
 induction k with
 | zero=>exact(Set.countable_singleton _).insert _
 | succ k ih=>exact iY ih
private lemma g5:(∅:Z.{u})∈bI.{u}:=WJ.mpr ⟨0,Q8 rfl⟩
private lemma gK:(Q:Z.{u})∈bI.{u}:=WJ.mpr ⟨0,Q9 rfl⟩
private lemma iP{n:ℕ}{a:Fin n→Z.{u}} (b:∀i,a i∈bI.{u}) :∃k:ℕ,∀i,a i∈e9.{u} k:=by
 have c:∀i,∃k:ℕ,a i∈e9.{u} k:=fun i=>WJ.mp (b i);choose ks hks using c;exact⟨WQ.sup ks,fun i=>
  ie (Yh (f:=ks) (WS i)) (hks i)⟩
private lemma b3{S:Set Z.{u}}{n:ℕ}{x:Z.{u}} {b:Fin n→Z.{u}}(c:x∈S)(a:∀i,b i∈S)
 (j:Fin (n+1)):@W9 n (fun _=>Z.{u}) x b j∈S:=by
 rcases Fin.eq_zero_or_eq_succ j with rfl|⟨i,rfl⟩
 · exact c
 · exact a i
private lemma dX :∀{n:ℕ}(b:QF n)(a:Fin n→Z.{u}),(∀i,a i∈bI.{u})→(b.Holds bI.{u} a↔b.Holds WH a)
 | _,.eq _ _,_,_=>Yu
 | _,.mem _ _,_,_=>Yu
 | _,.not b,a,henv=>YS (dX b a henv)
 | _,.imp b psi,a,henv=>imp_congr (dX b a henv) (dX psi a henv)
 | n,.all b,a,henv=>by
  constructor
  · intro e x _;by_contra g;obtain⟨k,l⟩:=iP henv;have h:∃y:Z.{u},¬b.Holds WH (W9 y a):=⟨x,g⟩
    let w:=fH b a;have d:w∈bI.{u}:=by
     refine WJ.mpr ⟨k+1,Q9 ?_⟩;refine WJ.mpr ⟨n,WJ.mpr ⟨b,?_⟩⟩
     exact⟨fun i=>⟨a i,l i⟩,rfl⟩
    have f:¬b.Holds WH (W9 w a):=ia h;have c:=b3 d henv;exact f ((dX b (W9 w a) c).mp (e w d))
  · intro e x j;have c:=b3 j henv;exact(dX b (W9 x a) c).mpr (e x trivial)
private lemma eF{n:ℕ}(a:QF (n+1)) (b:Fin n→Z.{u})(c:∀i,b i∈bI.{u})
 (k:∃x:Z.{u},a.Holds WH (W9 x b)) :
 ∃x∈bI.{u},a.Holds WH (W9 x b):=by
 by_contra j;have f:(SetFormula.all (SetFormula.not a)).Holds bI.{u} b:=by
  intro x g h;have e:=b3 g c;exact j ⟨x,g,(dX a _ e).mp h⟩
 have d:=(dX (SetFormula.all (SetFormula.not a)) b c).mp f;rcases k with⟨x,g⟩;exact d x trivial g
private lemma ic{x y:Z.{u}}(hx:x∈bI.{u}) (hy:y∈bI.{u}) (h:∀z∈bI.{u},z∈x↔z∈y):x=y:=by
 by_contra n;have e:∃z:Z.{u},(z∈x∧z∉y)∨(z∈y∧z∉x):=by
  by_contra d;apply n;ext z;exact⟨fun g=>Q4 fun f=>d ⟨z,Q8 ⟨g,f⟩⟩,fun f=>Q4 fun g=>d ⟨z,Q9 ⟨f,g⟩⟩⟩
 let k:Fin 2→Z.{u}:=![x,y]
 have c:∀i,k i∈bI.{u}:=(fun i=>by match i with |⟨0,_⟩=>assumption|⟨1,_⟩=>assumption)
 rcases e with⟨z,⟨b,a⟩|⟨b,a⟩⟩
 · let m:QF 3:=.not (.imp (.mem 0 1) (.mem 0 2));obtain⟨w,o,j⟩:=eF m k c ⟨z,fun p=>a (p b)⟩
   exact j (h w o).mp
 · let l:QF 3:=.not (.imp (.mem 0 2) (.mem 0 1));obtain⟨w,o,j⟩:=eF l k c ⟨z,fun p=>a (p b)⟩
   exact j (h w o).mpr
private lemma gC :WellFounded (fun a b:bI.{u}=>a.1∈b.1):=InvImage.wf YB Qf
private noncomputable def b4:bI.{u}→Z.{u}:=gC.fix fun x rec=>
 let S:Set Z.{u}:=WI (fun y:{y:bI.{u} // y.1∈x.1}=>rec y.1 y.2)
 have b:S.Countable:=by
  have c:Countable bI.{u}:=WN.mp g6;have a:Countable {y:bI.{u} // y.1∈x.1}:=@Subtype.countable _ c _
  exact @WM _ _ a _
 ga S b
private lemma c9(x:bI.{u})(z:Z.{u}) :z∈b4 x↔∃y:bI.{u},y.1∈x.1∧b4 y=z:=by
 unfold b4;rw[Xd,iC];constructor
 · rintro⟨⟨y,a⟩,rfl⟩;exact⟨y,a,rfl⟩
 · rintro⟨y,a,rfl⟩;exact⟨⟨y,a⟩,rfl⟩
private lemma gM:Wc b4.{u}:=by
 intro a;refine gC.induction (C:=fun a=>∀b,b4 a=b4 b→a=b) a fun a l b h=>Ys ?_
 refine ic a.2 b.2 fun z e=>?_
 constructor
 · intro f;have k:b4 ⟨z,e⟩∈b4 b:=h▸(c9 a _).mpr ⟨⟨z,e⟩,f,rfl⟩;obtain⟨y,j,d⟩:=(c9 b _).mp k
   have c:z=y.1:=W4 YB (l ⟨z,e⟩ f y d.symm);exact c.symm▸j
 · intro i;have k:b4 ⟨z,e⟩∈b4 a:=h.symm▸(c9 b _).mpr ⟨⟨z,e⟩,i,rfl⟩;obtain⟨y,g,d⟩:=(c9 a _).mp k
   have c:y.1=z:=W4 YB (l y g ⟨z,e⟩ d);exact c▸g
private lemma d3(a b:bI.{u}) :b4 a∈b4 b↔a.1∈b.1:=by
 rw[c9];exact⟨fun⟨y,hy,heq⟩=>gM heq▸hy,fun h=>⟨a,h,rfl⟩⟩
private noncomputable def d8:Set Z.{u}:=WI b4.{u}
private lemma eW :∀{n:ℕ}(d:QF n)(a:Fin n→bI.{u}),d.Holds d8.{u} (fun i=>b4 (a i))↔
 d.Holds WH (fun i=>(a i).1):=by
 intro n d a;rw[←dX d (fun i=>(a i).1) (fun i=>(a i).2)];induction d with
 | eq i j=>exact gM.eq_iff.trans Subtype.ext_iff
 | mem i j=>exact d3 _ _
 | not p ih=>exact YS (ih _)
 | imp p q ihp ihq=>exact imp_congr (ihp _) (ihq _)
 | all p ih=>
  constructor
  · intro h x e;have c:(fun j=>b4 (W9 (α:=fun _=>bI.{u}) ⟨x,e⟩ a j)) =
     W9 (b4 ⟨x,e⟩) (fun i=>b4 (a i)):=by
     funext j;refine Wk rfl (fun _=>rfl) j
    have b:(fun j=>(W9 (α:=fun _=>bI.{u}) ⟨x,e⟩ a j).1) =W9 x (fun i=>(a i).1):=by
     funext j;refine Wk rfl (fun _=>rfl) j
    rw[←b,←ih (W9 (α:=fun _=>bI.{u}) ⟨x,e⟩ a),c];exact h (b4 ⟨x,e⟩) ⟨⟨x,e⟩,rfl⟩
  · intro h z f;rcases f with⟨y,rfl⟩;have c:W9 (b4 y) (fun i=>b4 (a i)) =
     (fun j=>b4 (W9 (α:=fun _=>bI.{u}) y a j)):=by
     funext j;refine Wk rfl (fun _=>rfl) j
    have b:(fun j=>(W9 (α:=fun _=>bI.{u}) y a j).1)=W9 y.1 (fun i=>(a i).1):=by
     funext j;refine Wk rfl (fun _=>rfl) j
    rw[c,ih (W9 (α:=fun _=>bI.{u}) y a),b];exact h y.1 y.2
private def bu{n:ℕ}(p q:QF n):QF n:=.not (.imp p (.not q))
private def dm{n:ℕ}(p q:QF n):QF n:=.imp (.not p) q
private def cH{n:ℕ}(p q:QF n):QF n:=bu (.imp p q) (.imp q p)
private def bG{n:ℕ}(p:QF (n+1)):QF n:=.not (.all (.not p))
private def cO{m n:ℕ}(r:Fin m→Fin n):QF m→QF n
 | .eq i j=>.eq (r i) (r j)
 | .mem i j=>.mem (r i) (r j)
 | .not p=>.not (cO r p)
 | .imp p q=>.imp (cO r p) (cO r q)
 | .all p=>.all (cO (Wk 0 (fun i=>(r i).succ)) p)
private def cq{n:ℕ}(a:Fin n)(p:QF (n+1)):QF n:=.all (.imp (.mem 0 a.succ) p)
private def b8{n:ℕ}(a:Fin n)(p:QF (n+1)):QF n:=bG (bu (.mem 0 a.succ) p)
private lemma a7{M:Set Z.{u}}{n:ℕ}(p q:QF n) (a:Fin n→Z.{u}) :
 (bu p q).Holds M a↔p.Holds M a∧q.Holds M a:=by
 simp only[bu,Xc];exact⟨fun h=>⟨Q4 fun d=>h fun b _=>d b,Q4 fun c=>h fun _=>c⟩,fun⟨d,c⟩ h=>h d c⟩
private lemma cK{M:Set Z.{u}}{n:ℕ}(p q:QF n) (a:Fin n→Z.{u}) :
 (dm p q).Holds M a↔p.Holds M a∨q.Holds M a:=by
 simp only[dm,Xc];exact⟨fun h=>Classical.byCases Q8 (fun c=>Q9 (h c)),
  fun h c=>h.elim (fun b=>YX b c) id⟩
private lemma bO{M:Set Z.{u}}{n:ℕ}(p q:QF n) (a:Fin n→Z.{u}) :
 (cH p q).Holds M a↔(p.Holds M a↔q.Holds M a):=by
 rw[cH,a7];exact⟨fun⟨h₁,h₂⟩=>⟨h₁,h₂⟩,fun h=>⟨h.mp,h.mpr⟩⟩
private lemma br{M:Set Z.{u}}{n:ℕ}(p:QF (n+1)) (b:Fin n→Z.{u}) :
 (bG p).Holds M b↔∃x∈M,p.Holds M (W9 x b):=by
 simp only[bG,Xc];exact⟨fun h=>Q4 fun c=>h fun x d a=>c ⟨x,d,a⟩,fun⟨x,d,a⟩ h=>h x d a⟩
private lemma cB{M:Set Z.{u}}{m n:ℕ}(r:Fin m→Fin n) (p:QF m)(a:Fin n→Z.{u}) :
 (cO r p).Holds M a↔p.Holds M (a ∘ r):=by
 induction p generalizing n with
 | eq i j=>rfl
 | mem i j=>rfl
 | not p ih=>exact YS (ih r a)
 | imp p q ihp ihq=>exact imp_congr (ihp r a) (ihq r a)
 | all p ih=>
  simp only[cO,Xc];refine W8 fun x _=>?_
  rw[ih];have b:(W9 x a ∘ Wk 0 (fun i=>(r i).succ))=W9 x (a ∘ r):=by
   funext j;refine Wk rfl (fun _=>rfl) j
  rw[b]
private lemma b5{M:Set Z.{u}}{n:ℕ}(b:Fin n)(p:QF (n+1)) (a:Fin n→Z.{u}) :
 (cq b p).Holds M a↔∀x∈M,x∈a b→p.Holds M (W9 x a):=by
 simp only[cq,Xc,Wz,Wy]
private lemma bN{M:Set Z.{u}}{n:ℕ}(b:Fin n)(p:QF (n+1)) (a:Fin n→Z.{u}) :
 (b8 b p).Holds M a↔∃x∈M,x∈a b∧p.Holds M (W9 x a):=by
 simp only[b8,br,a7,Xc,Wz,Wy]
private def dA{n:ℕ}(a b:Fin n):QF n:=cq a (.mem 0 b.succ)
private lemma dt{M:Set Z.{u}}(f:QV M){n:ℕ} (a b:Fin n)(c:Fin n→Z.{u})(e:c a∈M) :
 (dA a b).Holds M c↔c a⊆c b:=by
 rw[dA,b5];exact⟨fun h x d=>h x (f _ e _ d) d,fun h x _ d=>h d⟩
private def dS{n:ℕ}(a:Fin n):QF n:=.all (.not (.mem 0 a.succ))
private def fk{n:ℕ}(p a b:Fin n):QF n:=.all (cH (.mem 0 p.succ) (dm (.eq 0 a.succ) (.eq 0 b.succ)))
private def cL{n:ℕ}(c a b:Fin n):QF n:=bG (bG (bu (fk 1 (Z7 (Z7 a)) (Z7 (Z7 a)))
 (bu (fk 0 (Z7 (Z7 a)) (Z7 (Z7 b))) (fk (Z7 (Z7 c)) 1 0))))
private lemma dJ{M:Set Z.{u}}(e:QV M){n:ℕ} (a:Fin n)(b:Fin n→Z.{u})(d:b a∈M) :
 (dS a).Holds M b↔b a=∅:=by
 simp only[dS,Xc,Wz,Wy];exact⟨fun h=>Qx fun x=>⟨fun c=>Q7 (h x (e _ d _ c) c),fun c=>(Qe x c).elim⟩,
  fun h x _ c=>Qe x (h▸c)⟩
private lemma eJ{M:Set Z.{u}}(i:QV M){n:ℕ} (p a b:Fin n)(c:Fin n→Z.{u})
 (e:c p∈M)(g:c a∈M)(f:c b∈M) :
 (fk p a b).Holds M c↔c p=({c a,c b}:Z.{u}):=by
 simp only[fk,Xc,bO,cK,Wz,Wy];constructor
 · intro h;ext x;rw[Qv];exact⟨fun d=>(h x (i _ e _ d)).mp d,
    fun d=>d.elim (fun k=>k▸(h _ g).mpr (Q8 rfl)) (fun j=>j▸(h _ f).mpr (Q9 rfl))⟩
 · intro h x _;rw[h,Qv]
private lemma bR{M:Set Z.{u}}(i:QV M) (k:∀x∈M,∀y∈M,({x,y}:Z.{u})∈M)
 {n:ℕ}(e a b:Fin n)(c:Fin n→Z.{u})
 (l:c e∈M)(d:c a∈M)(p:c b∈M) :
 (cL e a b).Holds M c↔c e=O (c a) (c b):=by
 simp only[cL,br,a7];constructor
 · rintro⟨u,g,v,f,w,s,q⟩;have o:u={c a,c a}:=(eJ i 1 (Z7 (Z7 a)) (Z7 (Z7 a)) _ g d d).mp w
   have m:v={c a,c b}:=(eJ i 0 (Z7 (Z7 a)) (Z7 (Z7 b)) _ f d p).mp s;have j:c e={u,v}:=
    (eJ i (Z7 (Z7 e)) 1 0 _ l g f).mp q
   rw[j,o,m];change _=({{c a},{c a,c b}}:Z.{u});congr 1;ext z;simp
 · intro h;have g:({c a,c a}:Z.{u})∈M:=k _ d _ d;have f:({c a,c b}:Z.{u})∈M:=k _ d _ p
   refine⟨{c a,c a},g,{c a,c b},f,?_,?_,?_⟩
   · exact(eJ i 1 (Z7 (Z7 a)) (Z7 (Z7 a)) _ g d d).mpr rfl
   · exact(eJ i 0 (Z7 (Z7 a)) (Z7 (Z7 b)) _ f d p).mpr rfl
   · refine(eJ i (Z7 (Z7 e)) 1 0 _ l g f).mpr ?_
     simp only[Wz,Wy,h];change ({{c a},{c a,c b}}:Z.{u})=_;congr 1;ext z;simp
private lemma jm:(d8.{u}).Countable:=by have a:Countable bI.{u}:=WN.mp g6;exact @WM _ _ a _
private lemma e7:QV d8.{u}:=by
 intro w b y a;rcases b with⟨x,rfl⟩;obtain⟨z,_,rfl⟩:=(c9 x y).mp a;exact⟨z,rfl⟩
private lemma ib{x y:Z.{u}} (hx:x∈bI.{u})(hy:y∈bI.{u}) :YW x y∈bI.{u}:=by
 let b:QF 3:=.all (cH (.mem 0 1) (dm (.eq 0 2) (.mem 0 3)));obtain⟨w,e,c⟩:=eF b ![x,y]
  ((fun i=>by match i with |⟨0,_⟩=>assumption|⟨1,_⟩=>assumption))
  ⟨YW x y,fun z _=>by simp only[bO,cK,Xc];exact⟨fun h=>Y1 h,fun h=>Y0 h⟩⟩
 have a:w=YW x y:=by ext z;have d:=c z trivial;simp only[bO,cK,Xc]at d;exact d.trans Qn.symm
 exact a▸e
private lemma fr(n:ℕ):aS n∈bI.{u}:=by
 induction n with
 | zero=>exact g5
 | succ n ih=>exact ib ih ih
private lemma gl(n:ℕ) :b4 ⟨aS n,fr n⟩=aS n:=by
 induction n with
 | zero=>ext z;rw[c9];simp[aS]
 | succ n ih=>
  ext z;rw[c9];have b:aS (n+1)=YW (aS n) (aS n):=rfl;constructor
  · rintro⟨y,f,rfl⟩;obtain⟨k,g,e⟩:=(cd (n:=n+1)).mp f;have a:y=⟨aS k,fr k⟩:=Ys e;rw[b,Qn]
    rcases X0.mp g with d|rfl
    · right;rw[←ih,a,d3];exact bH.mpr d
    · left;rw[a,ih]
  · intro c;rw[b,Qn]at c;rcases c with rfl|c
    · exact⟨⟨aS n,fr n⟩,bH.mpr (Ws n),ih⟩
    · rw[←ih,c9]at c;rcases c with⟨y,f,rfl⟩
      exact⟨y,by change y.1∈YW (aS n) (aS n);exact Y0 (Q9 f),rfl⟩
private lemma iB :b4 ⟨Q,gK.{u}⟩=Q:=by
 ext z;rw[c9,bL];constructor
 · rintro⟨y,b,rfl⟩;obtain⟨n,c⟩:=(bL y.1).mp b;have a:y=⟨aS n,fr n⟩:=Ys c;exact⟨n,by rw[a,gl]⟩
 · rintro⟨n,rfl⟩;exact⟨⟨aS n,fr n⟩,bc n,gl n⟩
private lemma iU:∃M:Set Z.{u},QT M:=by
 refine⟨d8.{u},jm,e7,?_⟩;have hZ:=iD.{u};rcases hZ with⟨_,_,_,_,_,c2,dv,ev⟩
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · exact⟨⟨∅,g5⟩,gl 0⟩
 · intro xa d xb e3;rcases d with⟨a,rfl⟩;rcases e3 with⟨b,rfl⟩;let m:QF 3:=fk 0 1 2
   obtain⟨w,p,s⟩:=eF m ![a.1,b.1] ((V2 a.2 b.2))
    ⟨{a.1,b.1},(eJ (fun _ _ _ _=>trivial) 0 1 2 _ trivial trivial trivial).mpr rfl⟩
   have el:w={a.1,b.1}:=(eJ (M:=WH) (fun _ _ _ _=>trivial) 0 1 2
    (W9 w ![a.1,b.1]) trivial trivial trivial).mp s
   have bi:b4 ⟨w,p⟩={b4 a,b4 b}:=by
    ext z;rw[c9,Qv]
    conv_lhs=>arg 1;ext y;rw[show (⟨w,p⟩:bI.{u}).1=w from rfl,el]
    constructor
    · rintro⟨y,hy,rfl⟩;rcases Qv.mp hy with h1|h2
      · exact Q8 (W4 b4 (Ys h1))
      · exact Q9 (W4 b4 (Ys h2))
    · rintro(rfl|rfl)
      · exact⟨a,Qv.mpr (Q8 rfl),rfl⟩
      · exact⟨b,Qv.mpr (Q9 rfl),rfl⟩
   exact bi▸⟨⟨w,p⟩,rfl⟩
 · intro xa d;rcases d with⟨a,rfl⟩;let m:QF 2:=.all (cH (.mem 0 1) (b8 2 (.mem 1 0)))
   obtain⟨w,p,s⟩:=eF m ![a.1] ((V1 a.2)) ⟨a.1.sUnion,fun z _=>by
    rw[bO,bN];exact Qg.trans ⟨fun⟨t,L,bn⟩=>⟨t,trivial,L,bn⟩,fun⟨t,_,L,bn⟩=>⟨t,L,bn⟩⟩⟩
   have bi:b4 ⟨w,p⟩=(b4 a).sUnion:=by
    ext z;rw[c9,Qg];constructor
    · rintro⟨y,hy,rfl⟩;have n:=s y.1 trivial;rw[bO,bN]at n;simp only[Xc,WK,true_and]at n
      have er:(b8 1 (.mem 1 0)).Holds WH ![y.1,a.1]:=by
       rw[bN];rcases n.mp hy with⟨t,L,eb⟩;exact⟨t,trivial,L,eb⟩
      have ai:=(dX (b8 1 (.mem 1 0)) ![y.1,a.1] (V2 y.2 a.2)).mpr er
      rw[bN]at ai;simp only[Xc]at ai;rcases ai with⟨t,ht,L,eb⟩
      exact⟨b4 ⟨t,ht⟩,(d3 ⟨t,ht⟩ a).mpr L,(d3 y ⟨t,ht⟩).mpr eb⟩
    · rintro⟨t,L,bn⟩;obtain⟨ty,en,rfl⟩:=(c9 a t).mp L;obtain⟨zy,ei,rfl⟩:=(c9 ty z).mp bn
      refine⟨zy,?_,rfl⟩;have n:=s zy.1 trivial;rw[bO,bN]at n;simp only[Xc,WK,true_and]at n
      exact n.mpr ⟨ty.1,en,ei⟩
   exact bi▸⟨⟨w,p⟩,rfl⟩
 · intro xa d;rcases d with⟨a,rfl⟩;let m:QF 2:=.all (cH (.mem 0 1) (dA 0 2))
   obtain⟨w,p,s⟩:=eF m ![a.1] ((V1 a.2)) ⟨a.1.powerset,fun z _=>by
    rw[bO,dt (M:=WH) (fun _ _ _ _=>trivial) 0 2 _ trivial];exact Qw⟩
   refine⟨b4 ⟨w,p⟩,⟨⟨w,p⟩,rfl⟩,fun z=>?_⟩;constructor
   · intro n;obtain⟨y,ea,rfl⟩:=(c9 ⟨w,p⟩ z).mp n;refine⟨⟨y,rfl⟩,fun t ht=>?_⟩
     obtain⟨ty,eg,rfl⟩:=(c9 y t).mp ht;have aL:=s y.1 trivial
     rw[bO,dt (M:=WH) (fun _ _ _ _=>trivial) 0 2 _ trivial]at aL;exact(d3 ty a).mpr ((aL.mp ea) eg)
   · rintro⟨a1,aL⟩;rcases a1 with⟨y,rfl⟩;rw[d3];have cu:y.1⊆a.1:=by
      have hf:(dA 0 1).Holds bI.{u} ![y.1,a.1]:=by
       unfold dA;rw[b5];intro t ht eg;exact(d3 ⟨t,ht⟩ a).mp (aL ((d3 ⟨t,ht⟩ y).mpr eg))
      have fn:=(dX (dA 0 1) ![y.1,a.1] (Wk y.2 ((V1 a.2)))).mp hf
      exact(dt (M:=WH) (fun _ _ _ _=>trivial) 0 1 ![y.1,a.1] trivial).mp fn
     have n:=s y.1 trivial;rw[bO,dt (M:=WH) (fun _ _ _ _=>trivial) 0 2 _ trivial]at n;exact n.mpr cu
 · exact iB.{u}▸⟨⟨Q,gK⟩,rfl⟩
 · intro k m f q xa d;rcases d with⟨a,rfl⟩;choose penv hpenv using q;let bj:QF (k+2):=
    .all (cH (.mem 0 1) (bu (.mem 0 2) (cO (Wk 0 (fun i=>(Z7 (Z7 (Z7 i))))) m)))
   let e:Fin (k+1)→Z.{u}:=W9 a.1 (fun i=>(penv i).1)
   have eh:∀i,e i∈bI.{u}:=by intro j;refine Wk ?_ ?_ j;exact a.2;exact fun i=>(penv i).2
   obtain⟨ch,_,cs⟩:=c2 k m (fun i=>(penv i).1) (fun _=>trivial) a.1 trivial
   obtain⟨w,p,s⟩:=eF bj e eh ⟨ch,fun z _=>by
    rw[bO,a7,cB];have bo:(W9 z (W9 ch e) ∘ Wk 0 (fun i=>(Z7 (Z7 (Z7 i))))) =
     W9 z (fun i=>(penv i).1):=by
     funext j;refine Wk rfl (fun _=>rfl) j
    rw[bo];exact cs z⟩
   refine⟨b4 ⟨w,p⟩,⟨⟨w,p⟩,rfl⟩,fun x=>?_⟩;constructor
   · intro hx;obtain⟨y,ea,rfl⟩:=(c9 ⟨w,p⟩ x).mp hx;have n:=s y.1 trivial;rw[bO,a7,cB]at n
     have bo:(W9 y.1 (W9 w e) ∘ Wk 0 (fun i=>(Z7 (Z7 (Z7 i))))) =W9 y.1 (fun i=>(penv i).1):=by
      funext j;refine Wk rfl (fun _=>rfl) j
     rw[bo]at n;rcases n.mp ea with⟨aj,e8⟩;refine⟨(d3 y a).mpr aj,?_⟩;have a2:W9 (b4 y) f =
      (fun j=>b4 (W9 (α:=fun _=>bI.{u}) y penv j)):=by
      funext j;refine Wk rfl (fun i=>(hpenv i).symm) j
     have P:(fun j=>(W9 (α:=fun _=>bI.{u}) y penv j).1) =W9 y.1 (fun i=>(penv i).1):=by
      funext j;refine Wk rfl (fun _=>rfl) j
     rw[a2,eW,P];exact e8
   · rintro⟨d,av⟩;obtain⟨y,aj,rfl⟩:=(c9 a x).mp d;rw[d3];have n:=s y.1 trivial;rw[bO,a7,cB]at n
     have bo:(W9 y.1 (W9 w e) ∘ Wk 0 (fun i=>(Z7 (Z7 (Z7 i))))) =W9 y.1 (fun i=>(penv i).1):=by
      funext j;refine Wk rfl (fun _=>rfl) j
     rw[bo]at n;refine n.mpr ⟨aj,?_⟩;have a2:W9 (b4 y) f =
      (fun j=>b4 (W9 (α:=fun _=>bI.{u}) y penv j)):=by
      funext j;refine Wk rfl (fun i=>(hpenv i).symm) j
     have P:(fun j=>(W9 (α:=fun _=>bI.{u}) y penv j).1) =W9 y.1 (fun i=>(penv i).1):=by
      funext j;refine Wk rfl (fun _=>rfl) j
     rw[a2,eW,P]at av;exact av
 · intro k m f q xa d cp;rcases d with⟨a,rfl⟩;choose penv hpenv using q
   have b1:∀x∈a.1,∀l∈(WH:Set Z.{u}),∀g∈(WH:Set Z.{u}),m.Holds WH (W9 x (W9 l (fun i=>(penv i).1)))→
    m.Holds WH (W9 x (W9 g (fun i=>(penv i).1)))→l=g:=by
    let I:QF (k+1):=cq 0 (.all (.all (.imp (cO (Wk 2 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) m)
     (.imp (cO (Wk 2 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) m) (.eq 1 0)))))
    have e4:I.Holds d8.{u} (fun j=>b4 (W9 (α:=fun _=>bI.{u}) a penv j)):=by
     simp only[I,b5,Xc,cB,Wy];intro x _ d l cn g cm aJ aF;have ab:(W9 g (W9 l (W9 x
      (fun j=>b4 (W9 (α:=fun _=>bI.{u}) a penv j)))) ∘
      Wk 2 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
      W9 x (W9 l f):=by
      funext j;refine Wk rfl (Wk rfl (fun i=>hpenv i)) j
     have V:(W9 g (W9 l (W9 x (fun j=>b4 (W9 (α:=fun _=>bI.{u}) a penv j)))) ∘
      Wk 2 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
      W9 x (W9 g f):=by
      funext j;refine Wk rfl (Wk rfl (fun i=>hpenv i)) j
     rw[ab]at aJ;rw[V]at aF;exact cp x d l cn g cm aJ aF
    have ew:=(eW I (W9 (α:=fun _=>bI.{u}) a penv)).mp e4;simp only[I,b5,Xc,cB,Wy]at ew
    intro x d l _ g _ aJ aF;refine ew x trivial d l trivial g trivial ?_ ?_
    · have ab:(W9 g (W9 l (W9 x (fun j=>(W9 (α:=fun _=>bI.{u}) a penv j).1))) ∘
       Wk 2 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
       W9 x (W9 l (fun i=>(penv i).1)):=by
       funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
      rw[ab];exact aJ
    · have V:(W9 g (W9 l (W9 x (fun j=>(W9 (α:=fun _=>bI.{u}) a penv j).1))) ∘
       Wk 2 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
       W9 x (W9 g (fun i=>(penv i).1)):=by
       funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
      rw[V];exact aF
   obtain⟨a0,_,cy⟩:=dv k m (fun i=>(penv i).1) (fun _=>trivial) a.1 trivial b1;let bj:QF (k+2):=
    .all (cH (.mem 0 1) (b8 2 (cO (Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) m)))
   let e:Fin (k+1)→Z.{u}:=W9 a.1 (fun i=>(penv i).1)
   have eh:∀i,e i∈bI.{u}:=by intro j;refine Wk ?_ ?_ j;exact a.2;exact fun i=>(penv i).2
   obtain⟨w,p,s⟩:=eF bj e eh ⟨a0,fun y _=>by
    rw[bO,bN];have cv:(∃x∈(WH:Set Z.{u}),x∈a.1∧
     (cO (Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) m).Holds WH (W9 x (W9 y (W9 a0 e))))↔
     ∃x∈a.1,m.Holds WH (W9 x (W9 y (fun i=>(penv i).1))):=by
     refine⟨fun⟨x,_,d,hp⟩=>⟨x,d,?_⟩,fun⟨x,d,hp⟩=>⟨x,trivial,d,?_⟩⟩
     · rw[cB]at hp;have he:(W9 x (W9 y (W9 a0 e)) ∘ Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
        W9 x (W9 y (fun i=>(penv i).1)):=by
        funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
       rwa[he]at hp
     · rw[cB];have he:(W9 x (W9 y (W9 a0 e)) ∘ Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
        W9 x (W9 y (fun i=>(penv i).1)):=by
        funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
       rwa[he]
    exact((cy y).trans (YY trivial)).trans cv.symm⟩
   have ci:bj.Holds d8.{u} (fun j=>b4 (W9 (α:=fun _=>bI.{u}) ⟨w,p⟩ (W9 (α:=fun _=>bI.{u}) a penv)
    j)):=
    (eW bj (W9 (α:=fun _=>bI.{u}) ⟨w,p⟩ (W9 (α:=fun _=>bI.{u}) a penv))).mpr (by
     have he:(fun j=>(W9 (α:=fun _=>bI.{u}) ⟨w,p⟩ (W9 (α:=fun _=>bI.{u}) a penv) j).1) =W9 w e:=by
      funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
     rwa[he])
   refine⟨b4 ⟨w,p⟩,⟨⟨w,p⟩,rfl⟩,fun y=>?_⟩;constructor
   · intro hy;have a1:y∈d8.{u}:=e7 _ ⟨⟨w,p⟩,rfl⟩ y hy;have n:=ci y a1;rw[bO,bN]at n
     rcases n.mp hy with⟨x,_,d,av⟩;rw[cB]at av;have he:(W9 x (W9 y
      (fun j=>b4 (W9 (α:=fun _=>bI.{u}) ⟨w,p⟩ (W9 (α:=fun _=>bI.{u}) a penv) j))) ∘
      Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
      W9 x (W9 y f):=by
      funext j;refine Wk rfl (Wk rfl (fun i=>hpenv i)) j
     rw[he]at av;exact⟨a1,x,d,av⟩
   · rintro⟨a1,x,d,av⟩;have n:=ci y a1;rw[bO,bN]at n;refine n.mpr ⟨x,e7 _ ⟨a,rfl⟩ x d,d,?_⟩;rw[cB]
     have he:(W9 x (W9 y
      (fun j=>b4 (W9 (α:=fun _=>bI.{u}) ⟨w,p⟩ (W9 (α:=fun _=>bI.{u}) a penv) j))) ∘
      Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) =
      W9 x (W9 y f):=by
      funext j;refine Wk rfl (Wk rfl (fun i=>hpenv i)) j
     rwa[he]
 · intro xa d fa cx;rcases d with⟨a,rfl⟩;let o:QF 1:=bG (cq 1 (bG (bu (bu (.mem 0 1) (.mem 0 2))
    (.all (.imp (bu (.mem 0 2) (.mem 0 3)) (.eq 0 1))))))
   have fE:o.Holds WH ![a.1]:=by
    have ep:∀x∈a.1,x≠∅:=by
     let nf:QF 1:=cq 0 (bG (.mem 0 1));have fb:nf.Holds d8.{u} ![b4 a]:=by
      rw[b5];intro x _ d;rw[br];have ej:=fa x d;have fs:∃z,z∈x:=Q4 fun h=>
       ej (Qx fun z=>⟨fun n=>Q7 (h ⟨z,n⟩),fun n=>(Qe z n).elim⟩)
      rcases fs with⟨z,n⟩;exact⟨z,e7 _ (e7 _ ⟨a,rfl⟩ x d) z n,n⟩
     have ez:=(eW nf ![a]).mp fb;rw[b5]at ez;intro x d e2
     rcases(br _ _).mp (ez x trivial d)with⟨z,_,n⟩;exact Qe z (e2▸n)
    have b2:∀x∈a.1,∀y∈a.1,x≠y→∀z,¬(z∈x∧z∈y):=by
     let df:QF 1:=cq 0 (cq 1 (.imp (.not (.eq 1 0)) (.all (.not (bu (.mem 0 2) (.mem 0 1))))))
     have fv:df.Holds d8.{u} ![b4 a]:=by
      simp only[df,b5,Xc,a7];intro x _ d y _ aj ee z _ ⟨bm,hzy⟩;exact cx x d y aj ee z ⟨bm,hzy⟩
     have eR:=(eW df ![a]).mp fv;simp only[df,b5,Xc,a7]at eR;intro x d y aj ee z c1
     exact eR x trivial d y trivial aj ee z trivial c1
    obtain⟨c,_,hc⟩:=ev a.1 trivial ep b2;simp only[o,br,b5,a7,Xc,WK,true_and]
    refine⟨c,fun x _ d=>?_⟩;obtain⟨z,⟨bm,d2⟩,d1⟩:=hc x d;exact⟨z,⟨bm,d2⟩,fun w _ p=>d1 w p⟩
   have e1:o.Holds d8.{u} ![b4 a]:=(eW o ![a]).mpr fE;simp only[o,br,b5,a7,Xc]at e1
   rcases e1 with⟨c,e0,hc⟩;refine⟨c,e0,fun x d=>?_⟩
   obtain⟨z,_,⟨bm,d2⟩,d1⟩:=hc x (e7 _ ⟨a,rfl⟩ x d) d
   exact⟨z,⟨bm,d2⟩,fun w ⟨hwx,hwc⟩=>d1 w (e7 _ e0 w hwc) ⟨hwx,hwc⟩⟩
private structure ZM(M:Set Z.{u}):Prop where
 t:QV M
 z:IsZFCModel M
private lemma ZM.T{M:Set Z.{u}}(h:ZM M){a x:Z.{u}}(c:a∈M)(b:x∈a):x∈M:=h.t a c x b
private lemma ZM.g{M:Set Z.{u}}(a:ZM M):(∅:Z.{u})∈M:=a.z.1
private lemma ZM.y{M:Set Z.{u}}(c:ZM M){x y:Z.{u}} (b:x∈M)(a:y∈M):({x,y}:Z.{u})∈M:=c.z.2.1 x b y a
private lemma ZM.x{M:Set Z.{u}}(b:ZM M){x:Z.{u}} (a:x∈M):({x}:Z.{u})∈M:=by
 have h:({x}:Z.{u})={x,x}:=by ext z;simp
 exact h▸b.y a a
private lemma ZM.f{M:Set Z.{u}}(a:ZM M){x y:Z.{u}} (b:x∈M)(c:y∈M):O x y∈M:=a.y (a.x b) (a.y b c)
private lemma ZM.a{M:Set Z.{u}}(c:ZM M){x y:Z.{u}} (h:O x y∈M):x∈M∧y∈M:=by
 have b:({x,y}:Z.{u})∈M:=c.T h (Y0 (Q9 (Y6 rfl)));exact⟨c.T b (Y0 (Q8 rfl)),
  c.T b (Y0 (Q9 (Y6 rfl)))⟩
private lemma ZM.h{M:Set Z.{u}}(b:ZM M){x:Z.{u}} (a:x∈M):x.sUnion∈M:=b.z.2.2.1 x a
private lemma ZM.s{M:Set Z.{u}}(a:ZM M){x y:Z.{u}} (c:x∈M)(b:y∈M):x∪y∈M:=by
 have h:x∪y=({x,y}:Z.{u}).sUnion:=by ext z;simp
 exact h▸a.h (a.y c b)
private lemma ZM.o{M:Set Z.{u}}(a:ZM M){x y:Z.{u}} (c:x∈M)(b:y∈M):YW x y∈M:=by
 have h:YW x y={x}∪y:=by ext z;simp
 exact h▸a.s (a.x c) b
private lemma ZM.b{M:Set Z.{u}}(a:ZM M) :(Q:Z.{u})∈M:=a.z.2.2.2.2.1
private lemma ZM.i{M:Set Z.{u}}(a:ZM M)(n:ℕ) :aS n∈M:=a.t _ a.b _ (bc n)
private noncomputable def bZ(M:Set Z.{u})(x:Z.{u}):Z.{u}:=K (fun z=>z∈M) x.powerset
private lemma bv{M:Set Z.{u}}{x z:Z.{u}} :z∈bZ M x↔z∈M∧z⊆x:=by rw[bZ,Qs,Qw,and_comm]
private lemma ju{M:Set Z.{u}}{x z:Z.{u}}:z∈M∧z⊆x→z∈bZ M x:=bv.mpr
private lemma jv{M:Set Z.{u}}{x z:Z.{u}}:z∈bZ M x→z∈M∧z⊆x:=bv.mp
private lemma ZM.q{M:Set Z.{u}}(e:ZM M){x:Z.{u}} (c:x∈M):bZ M x∈M:=by
 obtain⟨p,a,d⟩:=e.z.2.2.2.1 x c;have b:bZ M x=p:=Qx fun z=>bv.trans (d z).symm;exact b▸a
private lemma ZM.k{M:Set Z.{u}}(m:ZM M){a:Z.{u}} (l:a∈M)(P:Z.{u}→Prop)
 (f:∃(k:ℕ)(e:QF (k+1))(b:Fin k→Z.{u}),(∀i,b i∈M)∧∀x∈a,P x↔e.Holds M (W9 x b)) :
 K P a∈M:=by
 rcases f with⟨k,e,b,c,d⟩;obtain⟨s,g,j⟩:=m.z.2.2.2.2.2.1 k e b c a l;have h:K P a=s:=by
  ext x;rw[Qs,j];exact⟨fun⟨hx,hp⟩=>⟨hx,(d x hx).mp hp⟩,fun⟨hx,hp⟩=>⟨hx,(d x hx).mpr hp⟩⟩
 exact h▸g
private lemma ZM.W{M:Set Z.{u}}(hM:ZM M){a:Z.{u}} (ha:a∈M)(f:Z.{u}→Z.{u})(s:∀x∈a,f x∈M)
 (q:∃(k:ℕ)(l:QF (k+2))(c:Fin k→Z.{u}),(∀i,c i∈M)∧∀x∈a,∀y∈M,l.Holds M (W9 x (W9 y c))↔y=f x) :
 bt f a∈M:=by
 rcases q with⟨k,l,c,g,e⟩;obtain⟨b,P,V⟩:=hM.z.2.2.2.2.2.2.1 k l c g a ha (fun x d n j m h p o=>
  ((e x d n j).mp p).trans ((e x d m h).mp o).symm)
 have L:bt f a=b:=by
  ext y;rw[a8,V];constructor
  · rintro⟨x,d,rfl⟩;exact⟨s x d,x,d,(e x d _ (s x d)).mpr rfl⟩
  · rintro⟨w,x,d,I⟩;exact⟨x,d,((e x d y w).mp I).symm⟩
 exact L▸P
private lemma ZM.N{M:Set Z.{u}}(f:ZM M){a b:Z.{u}} (e:a∈M)(d:b∈M):a\b∈M:=by
 have c:a\b=K (fun x=>x∉b) a:=by ext x;simp
 rw[c];exact f.k e _ ⟨1,.not (.mem 0 1),![b],(V1 d),fun _ _=>Yu⟩
private lemma ZM.ak{M:Set Z.{u}}(f:ZM M){a b:Z.{u}} (e:a∈M)(d:b∈M):a∩b∈M:=by
 have c:a∩b=K (fun x=>x∈b) a:=by ext x;simp
 rw[c];exact f.k e _ ⟨1,.mem 0 1,![b],(V1 d),fun _ _=>Yu⟩
private noncomputable def bf(a b:Z.{u}):Z.{u}:=(bt (fun x=>bt (fun y=>O x y) b) a).sUnion
private lemma a5{a b z:Z.{u}} :z∈bf a b↔∃x∈a,∃y∈b,z=O x y:=by
 unfold bf;rw[Qg];constructor
 · rintro⟨w,f,e⟩;obtain⟨x,d,rfl⟩:=jr f;obtain⟨y,c,rfl⟩:=jr e;exact⟨x,d,y,c,rfl⟩
 · rintro⟨x,d,y,c,rfl⟩;exact⟨_,jq ⟨x,d,rfl⟩,jq ⟨y,c,rfl⟩⟩
private lemma js{A B z:Z.{u}}:(∃a∈A,∃b∈B,z=O a b)→z∈bf A B:=a5.mpr
private lemma jt{A B z:Z.{u}}:z∈bf A B→∃a∈A,∃b∈B,z=O a b:=a5.mp
private lemma ZM.d{M:Set Z.{u}}(l:ZM M){a b:Z.{u}} (L:a∈M)(I:b∈M):bf a b∈M:=by
 have m:bZ M (bZ M (a∪b))∈M:=l.q (l.q (l.s L I));have V:bf a b=K (fun z=>∃x∈a,∃y∈b,z=O x y)
  (bZ M (bZ M (a∪b))):=by
  ext z;rw[Qs,a5];refine⟨fun h=>⟨?_,h⟩,fun⟨_,h⟩=>h⟩;rcases h with⟨x,c,y,i,rfl⟩;have e:x∈M:=l.T L c
  have j:y∈M:=l.T I i;rw[bv];refine⟨l.f e j,fun u hu=>?_⟩;rw[bv];change u∈({{x},{x,y}}:Z.{u})at hu
  rcases Y1 hu with rfl|P
  · refine⟨l.x e,fun v w=>?_⟩
    rw[Q1]at w;exact w▸Xl (Q8 c)
  · rw[Q1]at P;subst u;refine⟨l.y e j,fun v w=>?_⟩;rcases Y1 w with rfl|p
    · exact Xl (Q8 c)
    · rw[Q1]at p;exact p▸Xl (Q9 i)
 rw[V];let n:QF 3:=b8 1 (b8 3 (cL 2 1 0));refine l.k m _ ⟨2,n,![a,b],(V2 L I),?_⟩;intro z hz
 have o:z∈M:=(jv hz).1;simp only[n,bN];constructor
 · rintro⟨x,c,y,i,g⟩;have e:=l.T L c;have j:=l.T I i;exact⟨x,e,c,y,j,i,
    (bR l.t l.z.2.1 2 1 0 _ o e j).mpr g⟩
 · rintro⟨x,e,c,y,j,i,g⟩;exact⟨x,c,y,i,(bR l.t l.z.2.1 2 1 0 _ o e j).mp g⟩
private noncomputable def eA(s:Finset Z.{u}):Z.{u}:=s.toList.foldr (fun x a=>YW x a) ∅
private lemma eH{s:Finset Z.{u}}{x:Z.{u}} :x∈eA s↔x∈s:=by
 unfold eA;rw[←Wl];induction s.toList with
 | nil=>simp
 | cons a l ih=>simp[ih]
private lemma ZM.aE{M:Set Z.{u}}(d:ZM M) {s:Finset Z.{u}}(e:∀x∈s,x∈M):eA s∈M:=by
 unfold eA;have c:∀x∈s.toList,x∈M:=fun x b=>e x (Wl.mp b)
 generalize s.toList=l at c ⊢
 induction l with
 | nil=>exact d.g
 | cons a l ih=>exact d.o (c a X8) (ih fun x b=>c x (X9 a b))
private lemma ZM.I{M:Set Z.{u}}(e:ZM M) {x:Z.{u}}(b:∀z∈x,z∈M)(a:{z:Z.{u}|z∈x}.Finite) :x∈M:=by
 have c:x=eA a.toFinset:=by ext z;rw[eH,Ye.mem_toFinset];rfl
 exact c▸e.aE fun z d=>b z ((Ye.mem_toFinset a).mp d)
private noncomputable def Y(f a:Z.{u}):Z.{u}:=@dite _ (∃b,O a b∈f) (Q0 _) (fun h=>Q3 h) (fun _=>∅)
private lemma a4{f A B a b:Z.{u}}(l:Qq f A B)(n:a∈A) :O a b∈f↔b=Y f a:=by
 obtain⟨i,e,d⟩:=l.2 a n;have g:∃c,O a c∈f:=⟨i,e⟩;have j:O a (Y f a)∈f:=by
  classical
  have k:Y f a=Q3 g:=W0 g;exact k▸Q2 g
 exact⟨fun m=>(d b m).trans (d _ j).symm,fun h=>h▸j⟩
private lemma jG{f A B a b:Z.{u}}(h:Qq f A B)(c:a∈A):O a b∈f→b=Y f a:=(a4 h c).mp
private lemma a6{f A B a:Z.{u}}(b:Qq f A B)(c:a∈A) :O a (Y f a)∈f:=((a4 b) c).mpr rfl
private lemma aX{f A B a:Z.{u}}(d:Qq f A B)(e:a∈A) :Y f a∈B:=by
 obtain⟨a',_,b',c,b⟩:=d.1 _ ((a6 d) e);exact(Xj b).2▸c
private lemma gO{f A B:Z.{u}}(d:Qq f A B) :f⊆bf A B:=by
 intro z c;obtain⟨a,g,b,e,rfl⟩:=d.1 z c;exact js ⟨a,g,b,e,rfl⟩
private lemma iF{f g A B j:Z.{u}}(i:Qq f A B) (e:Qq g A j)(h:∀a∈A,Y f a=Y g a):f=g:=by
 ext z;constructor
 · intro c;obtain⟨a,d,b,_,rfl⟩:=i.1 z c;rw[(a4 i) d,h a d]at c;exact c▸(a6 e) d
 · intro c;obtain⟨a,d,b,_,rfl⟩:=e.1 z c;rw[(a4 e) d,←h a d]at c;exact c▸(a6 i) d
private noncomputable def aV(A:Z.{u})(g:Z.{u}→Z.{u}):Z.{u}:=bt (fun a=>O a (g a)) A
private lemma a3{A:Z.{u}}{g:Z.{u}→Z.{u}}{z:Z.{u}} :z∈aV A g↔∃a∈A,z=O a (g a):=by
 simp only[aV,a8,eq_comm]
private lemma jo{A z:Z.{u}}{g:Z.{u}→Z.{u}}:(∃a∈A,z=O a (g a))→z∈aV A g:=a3.mpr
private lemma jp{A z:Z.{u}}{g:Z.{u}→Z.{u}}:z∈aV A g→∃a∈A,z=O a (g a):=a3.mp
private lemma bA{A B:Z.{u}}{g:Z.{u}→Z.{u}} (f:∀a∈A,g a∈B):Qq (aV A g) A B:=by
 refine⟨fun z e=>?_,fun a c=>⟨g a,jo ⟨a,c,rfl⟩,fun b h=>?_⟩⟩
 · obtain⟨a,c,rfl⟩:=jp e;exact⟨a,c,g a,f a c,rfl⟩
 · obtain⟨a',_,d⟩:=jp h;rcases Xj d with⟨rfl,rfl⟩;rfl
private lemma bw{A:Z.{u}}{g:Z.{u}→Z.{u}}{a:Z.{u}} (b:a∈A):Y (aV A g) a=g a:=by
 have d:Qq (aV A g) A (bt g A):=bA fun x c=>jq ⟨x,c,rfl⟩;exact(((a4 d) b).mp (jo ⟨a,b,rfl⟩)).symm
private def eM{n:ℕ}(f A B:Fin n):QF n:=bu (cq f (b8 A.succ (b8 (Z7 (Z7 B)) (cL 2 1 0))))
 (cq A (b8 B.succ (bu (bG (bu (cL 0 2 1) (.mem 0 (Z7 (Z7 (Z7 f))))))
  (cq (Z7 (Z7 B)) (.imp (bG (bu (cL 0 3 1) (.mem 0 (Z7 (Z7 (Z7 (Z7 f))))))) (.eq 0 1))))))
private lemma d5{M:Set Z.{u}}(c:ZM M){n:ℕ} (f A B:Fin n)(i:Fin n→Z.{u})
 (hf:i f∈M)(hA:i A∈M)(hB:i B∈M) :
 (eM f A B).Holds M i↔Qq (i f) (i A) (i B):=by
 simp only[eM,a7,b5,bN,br,Xc,Wy,Wz];constructor
 · rintro⟨h1,h2⟩;refine⟨fun z V=>?_,fun a ha=>?_⟩
   · obtain⟨x,_,s,y,_,q,hp⟩:=h1 z (c.T hf V) V;exact⟨x,s,y,q,(bR c.t c.z.2.1 2 1 0 _
      (c.T hf V) (c.T hA s) (c.T hB q)).mp hp⟩
   · have d:=c.T hA ha;obtain⟨b,j,hb,⟨pr,k,o,I⟩,g⟩:=h2 a d ha;have h:pr=O a b:=
      (bR c.t c.z.2.1 0 2 1 _ k d j).mp o
     refine⟨b,by dsimp only;rwa[←h],fun b' m=>?_⟩
     obtain⟨x',_,ai,y',_,l,p⟩:=h1 _ (c.T hf m) m;have w:=c.T hA ai;have e:=c.T hB l
     have L:=(bR c.t c.z.2.1 2 1 0 _ (c.T hf m) w e).mp p;rcases Xj L with⟨rfl,rfl⟩
     exact g b' e l ⟨O a b',c.f d e,(bR c.t c.z.2.1 0 3 1 _ (c.f d e) d e).mpr rfl,m⟩
 · rintro⟨h1,h2⟩;refine⟨fun z ab V=>?_,fun a d ha=>?_⟩
   · obtain⟨x,s,y,q,rfl⟩:=h1 z V;exact⟨x,c.T hA s,s,y,c.T hB q,q,(bR c.t c.z.2.1 2 1 0 _ ab
      (c.T hA s) (c.T hB q)).mpr rfl⟩
   · obtain⟨b,P,g⟩:=h2 a ha;obtain⟨x',_,y',l,p⟩:=h1 _ P;rcases Xj p with⟨rfl,rfl⟩;have j:=c.T hB l
     refine⟨b,j,l,⟨O a b,c.f d j,(bR c.t c.z.2.1 0 2 1 _ (c.f d j) d j).mpr rfl,P⟩,
      fun b' hb'M _ ⟨pr,k,o,I⟩=>?_⟩
     have h:pr=O a b':=(bR c.t c.z.2.1 0 3 1 _ k d hb'M).mp o;exact g b' (by dsimp only;rwa[←h])
private noncomputable def dq(M:Set Z.{u})(A B:Z.{u}):Z.{u}:=K (fun f=>Qq f A B) (bZ M (bf A B))
private lemma cG{M:Set Z.{u}}{A B f:Z.{u}} :f∈dq M A B↔f∈M∧Qq f A B:=by
 rw[dq,Qs,bv];exact⟨fun⟨⟨hfM,_⟩,hf⟩=>⟨hfM,hf⟩,fun⟨hfM,hf⟩=>⟨⟨hfM,(gO hf)⟩,hf⟩⟩
private lemma ZM.R{M:Set Z.{u}}(a:ZM M){A B:Z.{u}} (c:A∈M)(b:B∈M):dq M A B∈M:=by
 refine a.k (a.q (a.d c b)) _ ⟨2,eM 0 1 2,![A,B],(V2 c b),
  fun f e=>(d5 a 0 1 2 ![f,A,B] (jv e).1 c b).symm⟩
private def bU{n:ℕ}(f a b:Fin n):QF n:=bG (bu (cL 0 a.succ b.succ) (.mem 0 f.succ))
private lemma bd{M:Set Z.{u}}(e:ZM M){n:ℕ} (f a b:Fin n)(c:Fin n→Z.{u}) (i:c a∈M)(h:c b∈M) :
 (bU f a b).Holds M c↔O (c a) (c b)∈c f:=by
 simp only[bU,br,a7,Xc];constructor
 · rintro⟨pr,g,j,d⟩;exact(bR e.t e.z.2.1 0 a.succ b.succ _ g i h).mp j▸d
 · intro d;exact⟨O (c a) (c b),e.f i h,(bR e.t e.z.2.1 0 a.succ b.succ _ (e.f i h) i h).mpr rfl,d⟩
private lemma ZM.C{M:Set Z.{u}}(h:ZM M){A B:Z.{u}} (L:A∈M)(I:B∈M)(g:Z.{u}→Z.{u})(hg:∀a∈A,g a∈B)
 (w:∃(k:ℕ)(p:QF (k+2))(c:Fin k→Z.{u}),(∀i,c i∈M)∧∀a∈A,∀b∈B,p.Holds M (W9 a (W9 b c))↔b=g a) :
 aV A g∈M:=by
 rcases w with⟨k,p,c,f,o⟩;have P:aV A g=K (fun z=>∃a∈A,∃b∈B,z=O a b∧b=g a) (bf A B):=by
  ext z;rw[Qs,a3,a5];constructor
  · rintro⟨a,e,rfl⟩;exact⟨⟨a,e,g a,hg a e,rfl⟩,a,e,g a,hg a e,rfl,rfl⟩
  · rintro⟨_,a,e,b,_,rfl,rfl⟩;exact⟨a,e,rfl⟩
 rw[P];let x:QF (k+3):=b8 1 (b8 3 (bu (cL 2 1 0)
  (cO (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) p)))
 refine h.k (h.d L I) _ ⟨k+2,x,W9 A (W9 B c),
  (by intro j;refine Wk ?_ ?_ j;exact L;intro j';refine Wk ?_ ?_ j';exact I;exact fun i=>f i),fun z
   hz=>?_⟩
 have y:=h.T (h.d L I) hz;simp only[x,bN,a7,cB];constructor
 · rintro⟨a,e,b,s,q,l⟩;have n:=h.T L e;have m:=h.T I s;refine⟨a,n,e,b,m,s,
    (bR h.t h.z.2.1 2 1 0 _ y n m).mpr q,?_⟩
   have V:(W9 b (W9 a (W9 z (W9 A (W9 B c)))) ∘ Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) =
    W9 a (W9 b c):=by
    funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
   rw[V];exact(o a e b s).mpr l
 · rintro⟨a,n,e,b,m,s,q,l⟩;refine⟨a,e,b,s,(bR h.t h.z.2.1 2 1 0 _ y n m).mp q,?_⟩
   have V:(W9 b (W9 a (W9 z (W9 A (W9 B c)))) ∘ Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) =
    W9 a (W9 b c):=by
    funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
   rw[V]at l;exact(o a e b s).mp l
private lemma ZM.aa{M:Set Z.{u}}(m:ZM M){A:Z.{u}} (o:A∈M)(g:Z.{u}→Z.{u})(j:∀a∈A,g a∈M)
 (e:∃(k:ℕ)(f:QF (k+2))(c:Fin k→Z.{u}),(∀i,c i∈M)∧∀a∈A,∀b∈M,f.Holds M (W9 a (W9 b c))↔b=g a) :
 aV A g∈M:=by
 have n:bt g A∈M:=m.W o g j e;rcases e with⟨k,f,c,d,h⟩;exact m.C o n g (fun a l=>jq ⟨a,l,rfl⟩)
  ⟨k,f,c,d,fun a l b p=>h a l b (m.T n p)⟩
private lemma ZM.S{M:Set Z.{u}}(j:ZM M) {A:Z.{u}}(hA:A∈M)(bj:∀x∈A,x≠∅) :
 ∃ch∈M,Qq ch A A.sUnion∧∀x∈A,Y ch x∈x:=by
 let p:=bt (fun x=>bf {x} x) A;have I:p∈M:=by
  have aF:p=K (fun u=>∃x∈A,∀z,z∈u↔∃y∈x,z=O x y) (bZ M (bf A A.sUnion)):=by
   ext u;rw[Qs,bv,a8];constructor
   · rintro⟨x,b,rfl⟩;have i:=j.T hA b;refine⟨⟨j.d (j.x i) i,fun z hz=>?_⟩,x,b,fun z=>?_⟩
     · obtain⟨x',a2,y,s,rfl⟩:=jt hz;rw[Q1]at a2;subst x';exact js ⟨x,b,y,Xn ⟨x,b,s⟩,rfl⟩
     · simp[a5]
   · rintro⟨_,x,b,L⟩;refine⟨x,b,Qx fun z=>?_⟩;rw[L z,a5];simp
  rw[aF];let a0:QF 2:=b8 1 (.all (cH (.mem 0 2) (b8 1 (cL 1 2 0))))
  refine j.k (j.q (j.d hA (j.h hA))) _ ⟨1,a0,![A],(V1 hA),fun u L=>?_⟩;have bi:=(jv L).1
  simp only[a0,bN,Xc,bO];constructor
  · rintro⟨x,b,o⟩;have i:=j.T hA b;refine⟨x,i,b,fun z m=>?_⟩
    exact(o z).trans ⟨fun⟨y,g,hp⟩=>⟨y,j.T i g,g,(bR j.t j.z.2.1 1 2 0 _ m i (j.T i g)).mpr hp⟩,
     fun⟨y,n,g,hp⟩=>⟨y,g,(bR j.t j.z.2.1 1 2 0 _ m i n).mp hp⟩⟩
  · rintro⟨x,i,b,o⟩;refine⟨x,b,fun z=>?_⟩;constructor
    · intro l;have m:=j.T bi l;obtain⟨y,n,g,hp⟩:=(o z m).mp l
      exact⟨y,g,(bR j.t j.z.2.1 1 2 0 _ m i n).mp hp⟩
    · rintro⟨y,g,rfl⟩;have n:=j.T i g;have m:=j.f i n;exact(o _ m).mpr ⟨y,n,g,
       (bR j.t j.z.2.1 1 2 0 _ m i n).mpr rfl⟩
 have w:∀u∈p,u≠∅:=by
  intro u L;obtain⟨x,b,rfl⟩:=jr L;have bm:∃y,y∈x:=Q4 fun h=>
   bj x b (Qx fun y=>⟨fun s=>Q7 (h ⟨y,s⟩),fun s=>(Qe y s).elim⟩)
  rcases bm with⟨y,s⟩;intro he;exact Qe (O x y) (he▸js ⟨x,Y6 rfl,y,s,rfl⟩)
 obtain⟨c,bo,hc⟩:=j.z.2.2.2.2.2.2.2 p I w (by
  intro u L v hv huv z ⟨hz₁,hz₂⟩;obtain⟨b2,_,rfl⟩:=jr L;obtain⟨b1,_,rfl⟩:=jr hv
  obtain⟨cm,ha₁,_,_,rfl⟩:=jt hz₁;obtain⟨ci,ha₂,_,_,bn⟩:=jt hz₂;rw[Q1]at ha₁ ha₂
  subst ha₁;subst ha₂;exact huv (by rw[(Xj bn).1]))
 let ch:=c∩p.sUnion;have aL:ch∈M:=j.ak bo (j.h I);have e:∀z,z∈U p↔∃x∈A,∃y∈x,z=O x y:=by
  intro z;rw[Qg];constructor
  · rintro⟨u,L,l⟩;obtain⟨x,b,rfl⟩:=jr L;obtain⟨a,ha,y,g,rfl⟩:=jt l;rw[Q1]at ha;subst a
    exact⟨x,b,y,g,rfl⟩
  · rintro⟨x,b,y,g,rfl⟩;exact⟨_,jq ⟨x,b,rfl⟩,js ⟨x,Y6 rfl,y,g,rfl⟩⟩
 have P:Qq ch A A.sUnion:=by
  refine⟨fun z hz=>?_,fun x b=>?_⟩
  · obtain⟨x,b,y,g,rfl⟩:=(e z).mp (Qm.mp hz).2;exact⟨x,b,y,Xn ⟨x,b,g⟩,rfl⟩
  · obtain⟨z,⟨l,ab⟩,V⟩:=hc (bf {x} x) (jq ⟨x,b,rfl⟩);obtain⟨a,ha,y,s,rfl⟩:=jt l
    rw[Q1]at ha;subst a;refine⟨y,Qm.mpr ⟨ab,(e _).mpr ⟨x,b,y,s,rfl⟩⟩,fun y' a1=>?_⟩
    rcases Qm.mp a1 with⟨av,aj⟩;obtain⟨x',_,y'',ai,hp⟩:=(e _).mp aj;rcases Xj hp with⟨rfl,rfl⟩
    have:=V (O x y') ⟨js ⟨x,Y6 rfl,y',ai,rfl⟩,av⟩;exact(Xj this).2
 exact⟨ch,aL,P,fun x b=>by
  obtain⟨z,⟨l,ab⟩,_⟩:=hc (bf {x} x) (jq ⟨x,b,rfl⟩);obtain⟨a,ha,y,s,rfl⟩:=jt l;rw[Q1]at ha;subst a
  have aJ:O x y∈ch:=Qm.mpr ⟨ab,(e _).mpr ⟨x,b,y,s,rfl⟩⟩;exact((a4 P) b).mp aJ▸s⟩
private lemma ZM.ar{M:Set Z.{u}}(l:ZM M) {A L V:Z.{u}}(hA:A∈M)(aJ:L∈A)(ch:V∈M) (aF:Qq V A A) :
 ∃P∈M,Qq P Q A∧Y P ∅=L∧∀n,Y P (aS (n+1))=Y V (Y P (aS n)):=by
 let c:ℕ→Z.{u}:=fun n=>X5 L (fun _ c2=>Y V c2) n;have w:∀n:ℕ,c n∈A:=by
  intro n;induction n with
  | zero=>exact aJ
  | succ n ih=>exact(aX aF) ih
 let P:=aV Q (fun x=>@dite _ (x∈Q) (Q0 _) (fun h=>c (Q3 ((bL x).mp h))) (fun _=>∅))
 have a2:∀n,Y P (aS n)=c n:=by
  intro n
  classical
  rw[bw (bc n),W0 (bc n)];have cp:=Q2 ((bL (aS n)).mp (bc n));rw[dy cp.symm]
 have cu:Qq P Q A:=bA fun x hx=>by
  classical rw[W0 hx];exact w _
 have bi:∀(x y:Z.{u}),x∈Q→y∈A→(y=Y P x↔∃t∈M,Qq t (YW x x) A∧O.{u} ∅ L∈t∧
  (∀k∈x,∀u v,O k u∈t→O (YW k k) v∈t→O u v∈V)∧
  O x y∈t):=by
  intro x y hx hy;obtain⟨n,rfl⟩:=(bL x).mp hx;rw[a2 n];constructor
  · rintro rfl
    classical
    let s:Finset Z.{u}:=(WP (n+1)).image (fun k=>O (aS k) (c k));let t:=eA s
    have aL:t∈M:=l.aE fun z hz=>by
     rcases Wg.mp (show z∈s from hz)with⟨k,_,rfl⟩;exact l.f (l.i k) (l.T hA (w k))
    have p:∀k≤n,∀v,O (aS k) v∈t↔v=c k:=by
     intro k hk v;simp only[t,s,eH,Wg,WR,Qi];constructor
     · rintro⟨j,_,hj,rfl⟩;rw[dy hj]
     · rintro rfl;exact⟨k,X3 hk,rfl,rfl⟩
    have ai:Qq t (aS (n+1)) A:=by
     refine⟨fun z hz=>?_,fun a ha=>?_⟩
     · rw[eH]at hz;rcases Wg.mp (show z∈s from hz)with⟨k,hk,rfl⟩;exact⟨aS k,bH.mpr (WR.mp hk),
        c k,w k,rfl⟩
     · obtain⟨k,hk,rfl⟩:=jC ha;exact⟨c k,(p k (Nat.le_of_lt_succ hk) _).mpr rfl,
        fun v hv=>(p k (Nat.le_of_lt_succ hk) v).mp hv⟩
    refine⟨t,aL,ai,(p 0 (Yo n) L).mpr rfl,?_,(p n (Yq n) _).mpr rfl⟩;intro k hk u v hu hv
    obtain⟨j,hj,rfl⟩:=jC hk;have hu':=(p j (XL hj) u).mp hu;have hv':=(p (j+1) hj v).mp hv
    subst hu';subst hv';exact(a6 aF) (w j)
  · rintro⟨t,_,ai,h0,bn,hn⟩;have d1:∀k≤n,O (aS k) (c k)∈t:=by
     intro k hk;induction k with
     | zero=>exact h0
     | succ k ih=>
      have cv:=ih (X1 hk);have a1:aS (k+1)∈YW (aS n) (aS n):=bH.mpr (X3 hk);have hv:=(a6 ai) a1
      have ei:=bn (aS k) (bH.mpr hk) _ _ cv hv;have el:=((a4 aF) (w k)).mp ei;rwa[el]at hv
    have c1:=d1 n (Yq n);have a1:aS n∈YW (aS n) (aS n):=Y0 (Q8 rfl)
    exact(((a4 ai) a1).mp hn).trans (((a4 ai) a1).mp c1).symm
 have cs:P∈M:=by
  let q:∀{m:ℕ},Fin m→Fin m→QF m:=fun s k=>
   .all (cH (.mem 0 s.succ) (dm (.eq 0 k.succ) (.mem 0 k.succ)))
  let cy:QF 5:=bG (bu (q 0 1) (bG (bu (eM 0 1 4) (bu (bG (bu (dS 0) (bU 1 0 6))) (bu (cq 2 (bG
   (bu (q 0 1) (cq 6 (cq 7 (.imp (bU 4 3 1) (.imp (bU 4 2 0) (bU 10 1 0))))))))
   (bU 0 2 3))))))
  refine l.C l.b hA (fun x=>@dite _ (x∈Q) (Q0 _) (fun h=>c (Q3 ((bL x).mp h))) (fun _=>∅))
   (fun x hx=>by classical rw[W0 hx];exact w _)
   ⟨3,cy,![A,L,V],(V3 hA (l.T hA aJ) ch),fun x hx y hy=>?_⟩
  have ab:=l.t _ l.b x hx;have eb:=l.T hA hy;have a0:=l.T hA aJ;have b1:Y P x =
   (@dite _ (x∈Q) (Q0 _) (fun h=>c (Q3 ((bL x).mp h))) (fun _=>∅)):=
   bw hx
  rw[←b1,bi x y hx hy];have d:∀{m:ℕ}(s k:Fin m)(e:Fin m→Z.{u}),
   e s∈M→e k∈M→((q s k).Holds M e↔e s=YW (e k) (e k)):=by
   intro m s k e ej I;simp only[q,Xc,bO,cK,Wy,Wz];constructor
   · intro h;ext z;rw[Qn];exact⟨fun hz=>(h z (l.T ej hz)).mp hz,
      fun hz=>hz.elim (fun h1=>h1▸(h _ I).mpr (Q8 rfl)) (fun ea=>(h z (l.T I ea)).mpr (Q9 ea))⟩
   · intro h z _;rw[h,Qn]
  constructor
  · intro h;simp only[cy,br,a7]at h;rcases h with⟨sx,aj,eh,t,aL,ai,⟨d2,ci,cx,h0⟩,bn,hn⟩
    have hsx':sx=YW x x:=(d 0 1 _ aj ab).mp eh;subst hsx';have b2:Qq t (YW x x) A:=
     (d5 l 0 1 4 _ aL (l.o ab ab) hA).mp ai
    have he₀':d2=∅:=(dJ l.t 0 _ ci).mp cx;subst he₀';have en:O.{u} ∅ L∈t:=
     (bd l 1 0 6 _ l.g a0).mp h0
    have c1:O x y∈t:=(bd l 0 2 3 _ ab eb).mp hn;refine⟨t,aL,b2,en,fun k hk u v hu hv=>?_,c1⟩
    have I:=l.T ab hk;have eg:u∈A:=by obtain⟨_,_,b,hb,hp⟩:=b2.1 _ hu;exact(Xj hp).2▸hb
    have ee:v∈A:=by obtain⟨_,_,b,hb,hp⟩:=b2.1 _ hv;exact(Xj hp).2▸hb
    have bm:=l.T hA eg;have bj:=l.T hA ee;rw[b5]at bn;obtain⟨sk,av,bo⟩:=(br _ _).mp (bn k I hk)
    rcases(a7 _ _ _).mp bo with⟨dv,cn⟩;have hsk':sk=YW k k:=(d 0 1 _ av I).mp dv;subst hsk'
    rw[b5]at cn;have cm:=cn u bm eg;rw[b5]at cm;have df:=cm v bj ee;exact(bd l 10 1 0 _ bm bj).mp
     (df ((bd l 4 3 1 _ I bm).mpr hu) ((bd l 4 2 0 _ (l.o I I) bj).mpr hv))
  · rintro⟨t,aL,ai,h0,bn,hn⟩;have aj:=l.o ab ab;simp only[cy,br,a7]
    refine⟨YW x x,aj,(d 0 1 _ aj ab).mpr rfl,t,aL,(d5 l 0 1 4 _ aL aj hA).mpr ai,
     ⟨∅,l.g,(dJ l.t 0 _ l.g).mpr rfl,(bd l 1 0 6 _ l.g a0).mpr h0⟩,?_,
     (bd l 0 2 3 _ ab eb).mpr hn⟩
    rw[b5];intro k I hk;have av:=l.o I I;rw[br]
    refine⟨YW k k,av,(a7 _ _ _).mpr ⟨(d 0 1 _ av I).mpr rfl,?_⟩⟩;rw[b5];intro u bm _
    rw[b5];intro v bj _ hu hv;exact(bd l 10 1 0 _ bm bj).mpr
     (bn k hk u v ((bd l 4 3 1 _ I bm).mp hu) ((bd l 4 2 0 _ av bj).mp hv))
 exact⟨P,cs,cu,a2 0,fun n=>by rw[a2 (n+1),a2 n]⟩
private def eL{n:ℕ}(f A B:Fin n):QF n:=bu (eM f A B) (cq B (b8 A.succ (bU (Z7 (Z7 f)) 0 1)))
private def f3{n:ℕ}(b a:Fin n):QF n:=dm (dS a) (bG (eL 0 b.succ a.succ))
private lemma dz{M:Set Z.{u}}(e:ZM M){n:ℕ} (f A B:Fin n)(a:Fin n→Z.{u})
 (m:a f∈M)(l:a A∈M)(k:a B∈M) :
 (eL f A B).Holds M a↔Qq (a f) (a A) (a B)∧∀y∈a B,∃x∈a A,O x y∈a f:=by
 rw[eL,a7,d5 e f A B a m l k,b5];refine W5 fun _=>⟨fun h y g=>?_,fun h y b g=>?_⟩
 · have b:=e.T k g;obtain⟨x,c,i,d⟩:=(bN _ _ _).mp (h y b g)
   exact⟨x,i,(bd e (Z7 (Z7 f)) 0 1 _ c b).mp d⟩
 · obtain⟨x,i,j⟩:=h y g;have c:=e.T l i
   exact(bN _ _ _).mpr ⟨x,c,i,(bd e (Z7 (Z7 f)) 0 1 _ c b).mpr j⟩
private lemma gY{M:Set Z.{u}}(g:ZM M){n:ℕ} (h a:Fin n)(c:Fin n→Z.{u}) (d:c h=Q)(i:c a∈M) :
 (f3 h a).Holds M c↔QC M (c a):=by
 rw[f3,cK,dJ g.t a c i,br];refine YP ⟨fun⟨f,hfM,hs⟩=>?_,fun⟨f,hfM,hf,hs⟩=>?_⟩
 · have e:=(dz g 0 h.succ a.succ (W9 f c) hfM
    (by simp[d,g.b]) i).mp hs
   simp only[Wy,Wz,d]at e;exact⟨f,hfM,e.1,e.2⟩
 · refine⟨f,hfM,(dz g 0 h.succ a.succ (W9 f c) hfM
    (by simp[d,g.b]) i).mpr ?_⟩
   simp only[Wy,Wz,d];exact⟨hf,hs⟩
private lemma gp{M N:Set Z.{u}}(b:M⊆N){a:Z.{u}} (g:QC M a):QC N a:=by
 rcases g with rfl|⟨f,c,e,d⟩
 · exact Q8 rfl
 · exact Q9 ⟨f,b c,e,d⟩
private lemma ZM.D{M:Set Z.{u}}(c:ZM M) :QC M Q:=by
 refine Q9 ⟨aV Q id,?_,bA fun _ a=>a,fun y d=>⟨y,d,jo ⟨y,d,rfl⟩⟩⟩;exact c.C c.b c.b id (fun _ a=>a)
  ⟨0,.eq 1 0,![],fun i=>Fin.elim0 i,fun _ _ _ _=>Yu⟩
private lemma ZM.H{M:Set Z.{u}}(j:ZM M) {a b:Z.{u}}(ha:a∈M)(m:a⊆b)(hb:QC M b) :QC M a:=by
 by_cases aj:a=∅
 · exact Q8 aj
 · right;have aL:∃c,c∈a:=Q4 fun h=>aj (Qx fun z=>⟨fun hz=>Q7 (h ⟨z,hz⟩),fun hz=>(Qe z hz).elim⟩)
   rcases aL with⟨c,d⟩;rcases hb with rfl|⟨f,aJ,hf,q⟩
   · exact Q7 (Qe c (m d))
   · let g:=fun n:Z.{u}=>@dite _ (Y f n∈a) (Q0 _) (fun _=>Y f n) (fun _=>c)
     have x:∀n∈Q,g n∈a:=fun n _=>by
      classical dsimp only[g];split_ifs with h;exact h;exact d
     have aF:aV Q g∈M:=by
      let ab:QF 5:=dm (bu (.mem 1 2) (bU 4 0 1)) (bu (.eq 1 3) (.not (b8 2 (bU 5 1 0))))
      refine j.C j.b ha g x ⟨3,ab,![a,c,f],
       fun i=>by match i with
        | ⟨0,_⟩=>exact ha|⟨1,_⟩=>exact j.T ha d|⟨2,_⟩=>exact aJ,
       fun n k y hy=>?_⟩
      have l:=j.t _ j.b n k;have ai:=j.T ha hy;simp only[ab,cK,a7,bN,Xc]
      classical
      dsimp only[g];constructor
      · rintro(⟨hya,V⟩|⟨L,av⟩)
        · have s:=(bd j 4 0 1 _ l ai).mp V;have I:y=Y f n:=jG hf k s;rw[←I,W0 hy]
        · split_ifs with e
          · exfalso;have o:=j.T ha e;exact av ⟨Y f n,o,e,(bd j 5 1 0 _ l o).mpr (a6 hf k)⟩
          · exact L
      · intro p;split_ifs at p with e
        · subst y;exact Q8 ⟨e,(bd j 4 0 1 _ l ai).mpr (a6 hf k)⟩
        · subst y;refine Q9 ⟨rfl,fun⟨w,hwM,hwa,hnw⟩=>e ?_⟩;have P:=(bd j 5 1 0 _ l hwM).mp hnw
          exact jG hf k P▸hwa
     refine⟨aV Q g,aF,bA x,fun y hy=>?_⟩;obtain⟨n,k,s⟩:=q y (m hy);refine⟨n,k,?_⟩
     rw[a4 (bA x) k,bw k];have I:=jG hf k s
     classical dsimp only[g];rw[←I,W0 hy]
private lemma ZM.E{M:Set Z.{u}}(e:ZM M) {a b f:Z.{u}}(ha:QC M a)(aj:f∈M)(hf:Qq f a b)
 (s:∀y∈b,∃x∈a,O x y∈f):QC M b:=by
 by_cases a1:b=∅
 · exact Q8 a1
 · rcases ha with rfl|⟨g,a0,hg,a2⟩
   · exfalso;have bi:∃y,y∈b:=Q4 fun h=>a1 (Qx fun z=>⟨fun hz=>Q7 (h ⟨z,hz⟩),fun hz=>(Qe z hz).elim⟩)
     rcases bi with⟨y,hy⟩;obtain⟨x,hx,_⟩:=s y hy;exact Qe x hx
   · right;let I:=K (fun z=>∃n∈Q,∃x,∃y,z=O n y∧O n x∈g∧O x y∈f) (bf Q ((U (U f))));have L:I∈M:=by
      have hU:(U (U f))∈M:=e.h (e.h aj);let aJ:QF 4:=b8 1 (bG (bG (bu (cL 3 2 0)
       (bu (bU 5 2 1) (bU 6 1 0)))))
      refine e.k (e.d e.b hU) _ ⟨3,aJ,![Q,g,f],
       fun i=>by match i with
        | ⟨0,_⟩=>exact e.b|⟨1,_⟩=>exact a0|⟨2,_⟩=>exact aj,
       fun z hz=>?_⟩
      have aL:=e.T (e.d e.b hU) hz;simp only[aJ,bN,br,a7];constructor
      · rintro⟨n,l,x,y,ab,p,j⟩;have q:=e.t _ e.b n l;have o:=(e.a (e.T a0 p)).2
        have m:=(e.a (e.T aj j)).2;exact⟨n,q,l,x,o,y,m,(bR e.t e.z.2.1 3 2 0 _ aL q m).mpr ab,
         (bd e 5 2 1 _ q o).mpr p,
         (bd e 6 1 0 _ o m).mpr j⟩
      · rintro⟨n,q,l,x,o,y,m,ab,p,j⟩;exact⟨n,l,x,y,(bR e.t e.z.2.1 3 2 0 _ aL q m).mp ab,
         (bd e 5 2 1 _ q o).mp p,
         (bd e 6 1 0 _ o m).mp j⟩
     have c:∀{x y w:Z.{u}},O x y∈w→y∈w.sUnion.sUnion:=by
      intro x y w h;refine Xn ⟨{x,y},?_,by simp⟩
      exact Xn ⟨O x y,h,by change {x,y}∈({{x},{x,y}}:Z.{u});simp⟩
     have P:Qq I Q b:=by
      refine⟨fun z hz=>?_,fun n l=>?_⟩
      · obtain⟨n,l,x,y,rfl,_,j⟩:=(Xh hz).2;obtain⟨_,_,y',ai,hp⟩:=hf.1 _ j
        exact⟨n,l,y,(Xj hp).2▸ai,rfl⟩
      · have V:=aX hg l;have hyb:=aX hf V;refine⟨Y f (Y g n),Xi ⟨js ⟨n,l,_,c (a6 hf V),rfl⟩,
         n,l,Y g n,_,rfl,a6 hg l,a6 hf V⟩,
         fun y' ai=>?_⟩
        obtain⟨n',_,x',y'',hp,aF,av⟩:=(Xh ai).2;rcases Xj hp with⟨rfl,rfl⟩;have hx':=jG hg l aF
        subst x';exact jG hf V av
     refine⟨I,L,P,fun y hy=>?_⟩;obtain⟨x,hx,j⟩:=s y hy;obtain⟨n,l,p⟩:=a2 x hx;exact⟨n,l,Xi
      ⟨js ⟨n,l,y,c j,rfl⟩,n,l,x,y,rfl,p,j⟩⟩
private lemma ZM.L{M:Set Z.{u}}(j:ZM M) {a b f:Z.{u}}(ha:a∈M)(hb:QC M b)(av:f∈M) (hf:Qq f a b)
 (aJ:∀P∈a,∀I∈a,Y f P=Y f I→P=I) :
 QC M a:=by
 by_cases a2:a=∅
 · exact Q8 a2
 · let m:=K (fun y=>∃x∈a,O x y∈f) ((U (U f)));have q:∀{x y w:Z.{u}},O x y∈w→y∈w.sUnion.sUnion:=by
    intro x y w h;refine Xn ⟨{x,y},?_,by simp⟩
    exact Xn ⟨O x y,h,by change {x,y}∈({{x},{x,y}}:Z.{u});simp⟩
   have g:m∈M:=by
    have hU:=j.h (j.h av);refine j.k hU _ ⟨2,b8 1 (bU 3 0 1),![a,f],
     fun i=>by match i with |⟨0,_⟩=>exact ha|⟨1,_⟩=>exact av,
     fun y o=>?_⟩
    have l:=j.T hU o;rw[bN];exact⟨fun⟨x,e,c⟩=>⟨x,j.T ha e,e,(bd j 3 0 1 _ (j.T ha e) l).mpr c⟩,
     fun⟨x,n,e,c⟩=>⟨x,e,(bd j 3 0 1 _ n l).mp c⟩⟩
   have p:m⊆b:=by intro y o;obtain⟨x,e,c⟩:=(Xh o).2;exact(jG hf e c).symm▸aX hf e
   have V:QC M m:=j.H g p hb;let inv:=K (fun z=>∃x∈a,∃y∈m,z=O y x∧O x y∈f) (bf m a)
   have ab:inv∈M:=by
    let aL:QF 4:=b8 1 (b8 3 (bu (cL 2 0 1) (bU 5 1 0)));refine j.k (j.d g ha) _ ⟨3,aL,![a,m,f],
     fun i=>by match i with |⟨0,_⟩=>exact ha|⟨1,_⟩=>exact g|⟨2,_⟩=>exact av,
     fun z hz=>?_⟩
    have a0:=j.T (j.d g ha) hz;simp only[aL,bN,a7];constructor
    · rintro⟨x,e,y,o,aj,c⟩;have n:=j.T ha e;have l:=j.T g o;exact⟨x,n,e,y,l,o,
       (bR j.t j.z.2.1 2 0 1 _ a0 l n).mpr aj,
       (bd j 5 1 0 _ n l).mpr c⟩
    · rintro⟨x,n,e,y,l,o,aj,c⟩;exact⟨x,e,y,o,(bR j.t j.z.2.1 2 0 1 _ a0 l n).mp aj,
       (bd j 5 1 0 _ n l).mp c⟩
   have ai:Qq inv m a:=by
    refine⟨fun z hz=>jt (Xh hz).1,fun y o=>?_⟩;obtain⟨x,e,c⟩:=(Xh o).2
    refine⟨x,Xi ⟨js ⟨y,o,x,e,rfl⟩,x,e,y,o,rfl,c⟩,fun x' a1=>?_⟩
    obtain⟨x'',s,y',_,hp,aF⟩:=(Xh a1).2;rcases Xj hp with⟨rfl,rfl⟩;exact aJ x' s x e
     ((jG hf s aF).symm.trans (jG hf e c))
   refine j.E V ab ai fun x e=>?_
   have o:Y f x∈m:=Xi ⟨q (a6 hf e),x,e,a6 hf e⟩;exact⟨Y f x,o,Xi
    ⟨js ⟨_,o,x,e,rfl⟩,x,e,_,o,rfl,a6 hf e⟩⟩
private lemma ZM.aD{M:Set Z.{u}}(p:ZM M) :QC M (bf Q Q):=by
 let om:=(Q:Z.{u});have cy:om∈M:=p.b;let l:=fun x:Z.{u}=>YW x x;let bi:=bf om om
 have ai:bi∈M:=p.d cy cy;let I:=fun z:Z.{u}=>@dite _ (∃b∈om,z=O.{u} ∅ b) (Q0 _)
  (fun h=>(l (Q3 h)).pair ∅)
  (fun _=>@dite _ (∃k∈om,∃b∈om,z=O (l k) b) (Q0 _) (fun h=>
   let k:=Q3 h;let b:=Q3 (Q2 h).2
   O k (l b))
   (fun _=>O.{u} ∅ ∅))
 have j:∀b:ℕ,I (O (aS 0) (aS b))=(aS (b+1)).pair (aS 0):=by
  intro b;classical
  have av:∃y∈om,O (aS 0) (aS b)=O.{u} ∅ y:=⟨aS b,bc b,rfl⟩;dsimp only[I];rw[W0 av]
  have eg:aS b=Q3 av:=(Xj (Q2 av).2).2;exact W4 (fun t=>O (l t) ∅) eg.symm
 have c:∀k b:ℕ,I ((aS (k+1)).pair (aS b))=O (aS k) (aS (b+1)):=by
  intro k b;classical
  have ej:¬ ∃y∈om,(aS (k+1)).pair (aS b)=O.{u} ∅ y:=by
   rintro⟨y,_,hp⟩;exact YX (@dy (k+1) 0 (Xj hp).1) (by omega)
  have av:∃k'∈om,∃b'∈om,(aS (k+1)).pair (aS b)=O (l k') b':=⟨aS k,bc k,aS b,bc b,rfl⟩
  change dite _ _ _=_;rw[W1 ej,W0 av];set k':=Q3 av;have bj:=Q2 av;set b':=Q3 bj.2
  have eb:=Q2 bj.2;rcases Xj eb.2 with⟨c2,df⟩;obtain⟨nk,ea⟩:=(bL k').mp bj.1
  have ep:k+1=nk+1:=dy (c2.trans (W4 l ea));have ci:k'=aS k:=by rw[ea,show nk=k by omega]
  have cp:b'=aS b:=df.symm;change O k' (l b')=_;rw[ci,cp];rfl
 have V:∀z∈bi,I z∈bi:=by
  intro z hz;obtain⟨a,ha,b,hb,rfl⟩:=jt hz;obtain⟨na,rfl⟩:=(bL a).mp ha;obtain⟨L,rfl⟩:=(bL b).mp hb
  cases na with
  | zero=>rw[j];exact js ⟨_,bc _,_,bc _,rfl⟩
  | succ k=>rw[c];exact js ⟨_,bc _,_,bc _,rfl⟩
 have aJ:aV bi I∈M:=by
  let P:∀{m:ℕ},Fin m→Fin m→QF m:=fun s x=>
   .all (cH (.mem 0 s.succ) (dm (.eq 0 x.succ) (.mem 0 x.succ)))
  let ee:QF 3:=dm (b8 2 (bG (bu (dS 0) (bu (cL 2 0 1) (bG (bu (P 0 2) (cL 4 0 1)))))))
   (b8 2 (b8 3 (bG (bu (P 0 2) (bu (cL 3 0 1) (bG (bu (P 0 2) (cL 5 3 0))))))))
  refine p.C ai ai I V
   ⟨1,ee,![om],fun i=>by match i with |⟨0,_⟩=>exact cy,fun z hz w hw=>?_⟩
  have bn:=p.T ai hz;have d2:=p.T ai hw;have q:∀{m:ℕ}(s x:Fin m)(e:Fin m→Z.{u}),
   e s∈M→e x∈M→((P s x).Holds M e↔e s=YW (e x) (e x)):=by
   intro m s x e ei d1;simp only[P,Xc,bO,cK];exact⟨fun h=>Qx fun t=>
    ⟨fun ht=>Y0 ((h t (p.T ei ht)).mp ht),fun ht=>(Y1 ht).elim (fun h1=>h1▸(h _ d1).mpr (Q8 rfl))
     (fun h2=>(h t (p.T d1 h2)).mpr (Q9 h2))⟩,
    fun h t _=>by change t∈e s↔t=e x∨t∈e x;rw[h];exact Qn⟩
  obtain⟨a,ha,b,hb,rfl⟩:=jt hz;obtain⟨na,rfl⟩:=(bL a).mp ha;obtain⟨L,rfl⟩:=(bL b).mp hb;rw[cK]
  constructor
  · rintro(h1|h2)
    · rw[bN]at h1;rcases h1 with⟨b',aj,eb,h1⟩;obtain⟨dv,bm,h1⟩:=(br _ _).mp h1
      rcases(a7 _ _ _).mp h1 with⟨cm,h1⟩;rcases(a7 _ _ _).mp h1 with⟨cu,h1⟩
      obtain⟨sb,o,h1⟩:=(br _ _).mp h1;rcases(a7 _ _ _).mp h1 with⟨cx,cv⟩
      have he₀':dv=∅:=(dJ p.t 0 _ bm).mp cm;subst he₀'
      have a1:=(bR p.t p.z.2.1 2 0 1 _ bn p.g aj).mp cu
      rcases Xj (show O (aS na) (aS L)=O.{u} ∅ b' from a1)with⟨c1,hnb⟩
      have hna0:na=0:=dy c1;subst hna0;subst hnb
      have hsb':sb=YW (aS L) (aS L):=(q 0 2 _ o aj).mp cx;subst hsb'
      have a2:w=(YW (aS L) (aS L)).pair ∅:=(bR p.t p.z.2.1 4 0 1 _ d2 o p.g).mp cv;rw[a2,j];rfl
    · rw[bN]at h2;rcases h2 with⟨k',b1,bj,h2⟩;rw[bN]at h2;rcases h2 with⟨b',aj,_,h2⟩
      obtain⟨sk,ab,h2⟩:=(br _ _).mp h2;rcases(a7 _ _ _).mp h2 with⟨eh,h2⟩
      rcases(a7 _ _ _).mp h2 with⟨cu,h2⟩;obtain⟨sb,o,h2⟩:=(br _ _).mp h2
      rcases(a7 _ _ _).mp h2 with⟨cx,cv⟩;have hsk':sk=YW k' k':=(q 0 2 _ ab b1).mp eh;subst hsk'
      have hsb':sb=YW b' b':=(q 0 2 _ o aj).mp cx;subst hsb'
      have a1:O (aS na) (aS L)=O (YW k' k') b':=(bR p.t p.z.2.1 3 0 1 _ bn ab aj).mp cu
      have a2:w=O k' (YW b' b'):=(bR p.t p.z.2.1 5 3 0 _ d2 b1 o).mp cv;rcases Xj a1 with⟨c1,hnb⟩
      obtain⟨nk,rfl⟩:=(bL k').mp bj;have hnak:na=nk+1:=dy c1;subst hnak;subst hnb;rw[a2,c];rfl
  · rintro rfl;have aF:=p.i L;have o:=p.i (L+1);cases na with
    | zero=>
     left;rw[j,bN];refine⟨aS L,aF,bc L,(br _ _).mpr ⟨∅,p.g,(a7 _ _ _).mpr
      ⟨(dJ p.t 0 _ p.g).mpr rfl,(a7 _ _ _).mpr ⟨(bR p.t p.z.2.1 2 0 1 _ bn p.g aF).mpr rfl,
       (br _ _).mpr ⟨aS (L+1),o,(a7 _ _ _).mpr ⟨(q 0 2 _ o aF).mpr rfl,
        (bR p.t p.z.2.1 4 0 1 _ (p.f o p.g) o p.g).mpr rfl⟩⟩⟩⟩⟩⟩
    | succ nk=>
     right;rw[c,bN];have bo:=p.i nk;have ab:=p.i (nk+1);refine⟨aS nk,bo,bc nk,(bN _ _ _).mpr
      ⟨aS L,aF,bc L,(br _ _).mpr ⟨aS (nk+1),ab,(a7 _ _ _).mpr
       ⟨(q 0 2 _ ab bo).mpr rfl,(a7 _ _ _).mpr ⟨(bR p.t p.z.2.1 3 0 1 _ bn ab aF).mpr rfl,
        (br _ _).mpr ⟨aS (L+1),o,(a7 _ _ _).mpr ⟨(q 0 2 _ o aF).mpr rfl,
         (bR p.t p.z.2.1 5 3 0 _ (p.f bo o) bo o).mpr rfl⟩⟩⟩⟩⟩⟩⟩
 have en:O (aS 0) (aS 0)∈bi:=js ⟨_,bc 0,_,bc 0,rfl⟩;obtain⟨cs,b2,a0,ch,aL⟩:=p.ar ai en aJ (bA V)
 refine Q9 ⟨cs,b2,a0,fun z hz=>?_⟩;obtain⟨a,ha,b,hb,rfl⟩:=jt hz;obtain⟨na,rfl⟩:=(bL a).mp ha
 obtain⟨L,rfl⟩:=(bL b).mp hb
 suffices ∀s na L:ℕ,na+L=s→∃n,Y cs (aS n)=O (aS na) (aS L) by
  obtain⟨n,hn⟩:=this (na+L) na L rfl;exact⟨aS n,bc n,(a4 a0 (bc n)).mpr hn.symm⟩
 intro s;induction s with
 | zero=>
  intro na L hs;have ha0:na=0:=by omega
  have hb0:L=0:=by omega
  subst ha0;subst hb0;exact⟨0,ch⟩
 | succ s ihs=>
  intro na L hs;have cn:∀b a:ℕ,a+b=s+1→∃n,Y cs (aS n)=O (aS a) (aS b):=by
   intro b;induction b with
   | zero=>
    intro a el;have has:a=s+1:=by omega
    subst has;obtain⟨n,hn⟩:=ihs 0 s (by omega)
    refine⟨n+1,?_⟩;rw[aL n,hn,bw (js ⟨_,bc 0,_,bc s,rfl⟩),j]
   | succ b ihb=>
    intro a el;obtain⟨n,hn⟩:=ihb (a+1) (by omega)
    refine⟨n+1,?_⟩;rw[aL n,hn,bw (js ⟨_,bc (a+1),_,bc b,rfl⟩),c]
  exact cn L na hs
private lemma ZM.P{M:Set Z.{u}}(e:ZM M) {F:Z.{u}}(fn:F∈M)(fs:QC M F) (eh:∀x∈F,QC M x) :
 QC M F.sUnion:=by
 let F':=F\{∅};have I:F'∈M:=e.N fn (e.x e.g);have a0:F.sUnion=F'.sUnion:=by
  ext y;simp only[F',Qg,Qd,Q1];exact⟨fun⟨x,w,hy⟩=>⟨x,⟨w,fun he=>Qe y (he▸hy)⟩,hy⟩,
   fun⟨x,⟨w,_⟩,hy⟩=>⟨x,w,hy⟩⟩
 rw[a0];have ei:QC M F':=e.H I (fun _ h=>(Y3 h).1) fs;rcases ei with he|⟨c,bi,j,a2⟩
 · left;ext y;simp only[Qg,he,Qe,false_and,exists_false]
 ·
  let aF:=U F';have c2:aF∈M:=e.h I;let sp:=dq M Q aF;have aL:sp∈M:=e.R e.b c2;let a:=fun x:Z.{u}=>
   K (fun g=>Qq g Q x∧∀y∈x,∃n∈Q,O n y∈g) sp
  have bn:∀x∈F',a x∈M:=by
   intro x w;have l:=e.T I w;refine e.k aL _ ⟨2,eL 0 1 2,![Q,x],
    fun i=>by match i with |⟨0,_⟩=>exact e.b|⟨1,_⟩=>exact l,
    fun g hg=>(dz e 0 1 2 ![g,Q,x] (cG.mp hg).1 e.b l).symm⟩
  have a1:∀x∈F',a x≠∅:=by
   intro x w;rcases Y3 w with⟨e0,df⟩;rcases eh x e0 with rfl|⟨g,f,cx,fa⟩
   · exact YX rfl (Q1.not.mp df)
   · have e4:Qq g Q aF:=⟨fun z hz=>by
      obtain⟨n,hn,y,hy,rfl⟩:=cx.1 z hz;exact⟨n,hn,y,Xn ⟨x,w,hy⟩,rfl⟩,cx.2⟩
     intro he;exact Qe g (he▸Xi ⟨cG.mpr ⟨f,e4⟩,cx,fa⟩)
  let ev:=bt a F';have cm:ev∈M:=by
   let cp:QF 4:=.all (cH (.mem 0 2) (bu (.mem 0 3) (eL 0 4 1)));refine e.W I a bn ⟨2,cp,![sp,Q],
    fun i=>by match i with |⟨0,_⟩=>exact aL|⟨1,_⟩=>exact e.b,
    fun x w s e1=>?_⟩
   have l:=e.T I w;constructor
   · intro h;ext g;rw[Qs];constructor
     · intro er;have f:=e.T e1 er;have h1:=(bO _ _ _).mp (h g f)
       rcases(a7 _ _ _).mp (h1.mp er)with⟨aj,L⟩;exact⟨aj,(dz e 0 4 1 _ f e.b l).mp L⟩
     · rintro⟨aj,L⟩;have f:=(cG.mp aj).1;exact((bO _ _ _).mp (h g f)).mpr ((a7 _ _ _).mpr
        ⟨aj,(dz e 0 4 1 _ f e.b l).mpr L⟩)
   · rintro rfl g f;refine(bO _ _ _).mpr ⟨fun hg=>(a7 _ _ _).mpr ?_,fun hg=>?_⟩
     · rcases Xh (show g∈a x from hg)with⟨h1,h2⟩;exact⟨h1,(dz e 0 4 1 _ f e.b l).mpr h2⟩
     · rcases(a7 _ _ _).mp hg with⟨h1,h2⟩;have cs:=(dz e 0 4 1 _ f e.b l).mp h2
       exact(show g∈a x from Xi ⟨h1,cs⟩)
  obtain⟨ch,eg,b2,c1⟩:=e.S cm fun s hs=>by obtain⟨x,w,rfl⟩:=jr hs;exact a1 x w
  let ej:=bf Q Q;let av:=fun z:Z.{u}=>@dite _ (∃m∈Q,∃n∈Q,z=O m n) (Q0 _) (fun h=>
   let m:=Q3 h;let n:=Q3 (Q2 h).2
   Y (Y ch (a (Y c m))) n)
   (fun _=>∅)
  have q:∀m∈Q,∀n∈Q,av (O m n)=Y (Y ch (a (Y c m))) n:=by
   intro m hm n hn;classical
   have cy:∃m'∈Q,∃n'∈Q,O m n=O m' n':=⟨m,hm,n,hn,rfl⟩;change dite _ _ _=_;rw[W0 cy];set m':=Q3 cy
   have ep:m'∈Q∧∃n'∈Q,O m n=O m' n':=Q2 cy;set n':=Q3 ep.2;have e2:n'∈Q∧O m n=O m' n':=Q2 ep.2
   rcases Xj e2.2 with⟨h1,h2⟩;change Y (Y ch (a (Y c m'))) n'=_;rw[←h1,←h2]
  have V:∀z∈ej,av z∈aF:=by
   intro z hz;obtain⟨m,hm,n,hn,rfl⟩:=jt hz;rw[q m hm n hn];have w:=aX j hm
   have ai:Y ch (a (Y c m))∈a (Y c m):=c1 _ (jq ⟨_,w,rfl⟩);exact Xn ⟨_,w,aX (Xh ai).2.1 hn⟩
  have cn:aV ej av∈M:=by
   let cp:QF 6:=b8 2 (b8 3 (bu (cL 2 1 0) (bG (bu (bU 6 2 0)
    (bG (bu (.all (cH (.mem 0 1) (bu (.mem 0 9) (eL 0 7 2)))) (bG (bu (bU 10 1 0) (bU 0 3 6)))))))))
   refine e.C (e.d e.b e.b) c2 av V ⟨4,cp,![Q,c,sp,ch],
    fun i=>by match i with
     | ⟨0,_⟩=>exact e.b|⟨1,_⟩=>exact bi
     | ⟨2,_⟩=>exact aL|⟨3,_⟩=>exact eg,
    fun z hz y hy=>?_⟩
   have el:=e.T (e.d e.b e.b) hz;have en:=e.T c2 hy;obtain⟨m,hm,n,hn,rfl⟩:=jt hz
   have bm:=e.t _ e.b m hm;have bj:=e.t _ e.b n hn;rw[q m hm n hn];have w:=aX j hm
   have l:=e.T I w;have o:a (Y c m)∈ev:=jq ⟨_,w,rfl⟩;have p:=bn _ w
   have ai:Y ch (a (Y c m))∈a (Y c m):=c1 _ o;have b1:=(Xh ai).2.1;have bo:=(cG.mp (Xh ai).1).1
   constructor
   · intro h;rw[bN]at h;rcases h with⟨m',eb,_,h⟩;rw[bN]at h;rcases h with⟨n',d2,_,h⟩
     rcases(a7 _ _ _).mp h with⟨ez,h⟩;have d1:O m n=O m' n':=(bR e.t e.z.2.1 2 1 0 _ el eb d2).mp ez
     rcases Xj d1 with⟨hmm,hnn⟩;subst hmm;subst hnn;obtain⟨x',dv,h⟩:=(br _ _).mp h
     rcases(a7 _ _ _).mp h with⟨cv,h⟩;have ea:O m x'∈c:=(bd e 6 2 0 _ bm dv).mp cv
     have hx':x'=Y c m:=jG j hm ea;subst hx';obtain⟨ss,ci,h⟩:=(br _ _).mp h
     rcases(a7 _ _ _).mp h with⟨ab,h⟩;have ew:ss=a (Y c m):=by
      ext g;rw[Qs];constructor
      · intro hg;have f:=e.T ci hg;rcases(a7 _ _ _).mp (((bO _ _ _).mp (ab g f)).mp hg)with⟨h1,h2⟩
        exact⟨h1,(dz e 0 7 2 _ f e.b l).mp h2⟩
      · rintro⟨h1,h2⟩;have f:=(cG.mp h1).1;exact((bO _ _ _).mp (ab g f)).mpr ((a7 _ _ _).mpr
         ⟨h1,(dz e 0 7 2 _ f e.b l).mpr h2⟩)
     subst ss;obtain⟨gv,ee,h⟩:=(br _ _).mp h;rcases(a7 _ _ _).mp h with⟨fb,e3⟩;have hgv:=jG b2 o
      ((bd e 10 1 0 _ p ee).mp fb)
     subst hgv;exact jG b1 hn ((bd e 0 3 6 _ bj en).mp e3)
   · intro aJ;rw[bN];refine⟨m,bm,hm,?_⟩;rw[bN];refine⟨n,bj,hn,(a7 _ _ _).mpr
      ⟨(bR e.t e.z.2.1 2 1 0 _ el bm bj).mpr rfl,?_⟩⟩
     rw[br];refine⟨Y c m,l,(a7 _ _ _).mpr ⟨(bd e 6 2 0 _ bm l).mpr (a6 j hm),?_⟩⟩
     rw[br];refine⟨a (Y c m),p,(a7 _ _ _).mpr ⟨?_,?_⟩⟩
     · intro g f;refine(bO _ _ _).mpr ⟨fun hg=>(a7 _ _ _).mpr ?_,fun hg=>?_⟩
       · rcases Xh (show g∈a (Y c m)from hg)with⟨h1,h2⟩;exact⟨h1,(dz e 0 7 2 _ f e.b l).mpr h2⟩
       · rcases(a7 _ _ _).mp hg with⟨h1,h2⟩;have cs:=(dz e 0 7 2 _ f e.b l).mp h2
         exact(show g∈a (Y c m)from Xi ⟨h1,cs⟩)
     · let e8:Fin 11→Z.{u}:=W9 (Y ch (a (Y c m))) (W9 (a (Y c m)) (W9 (Y c m)
        (W9 n (W9 m (W9 (O m n) (W9 y ![Q,c,sp,ch]))))))
       have cu:O n y∈Y ch (a (Y c m)):=by rw[aJ];exact a6 b1 hn
       refine(br _ _).mpr ⟨Y ch (a (Y c m)),bo,(a7 _ _ _).mpr ⟨(bd e 10 1 0 e8 p bo).mpr (a6 b2 o),
        (bd e 0 3 6 e8 bj en).mpr cu⟩⟩
  refine e.E e.aD cn (bA V) ?_
  intro y hy;obtain⟨x,w,eR⟩:=Qg.mp hy;obtain⟨m,hm,cv⟩:=a2 x w;have fv:=jG j hm cv;subst x
  have ai:=c1 _ (jq ⟨_,w,rfl⟩);obtain⟨n,hn,cu⟩:=(Xh ai).2.2 y eR
  have aJ:=(a4 (Xh ai).2.1 hn).mp cu;refine⟨O m n,js ⟨m,hm,n,hn,rfl⟩,?_⟩
  rw[a4 (bA V) (js ⟨m,hm,n,hn,rfl⟩),bw (js ⟨m,hm,n,hn,rfl⟩),q m hm n hn,aJ]
private lemma ZM.V{M:Set Z.{u}}(m:ZM M) {I f:Z.{u}}(p:I∈M)(L:QC M I)(l:f∈M)
 (q:∀z∈f,∃i∈I,∃b,z=O i b)(d:∀i∈I,∃! b,O i b∈f)
 (o:∀i∈I,QC M (Y f i)) :
 QC M (bt (Y f) I).sUnion:=by
 have hB:bt (Y f) I∈M:=by
  refine m.W p (Y f) (fun i g=>by
   obtain⟨b,hb,_⟩:=d i g;have h:Qq f I f.sUnion.sUnion:=⟨fun z k=>by
    obtain⟨c,j,e,rfl⟩:=q z k;exact⟨c,j,e,Xn ⟨{c,e},
     Xn ⟨O c e,k,by change {c,e}∈({{c},{c,e}}:Z.{u});simp⟩,
     by simp⟩,rfl⟩,d⟩
   have x:=jG h g hb;exact x▸(m.a (m.T l hb)).2)
   ⟨1,bU 2 0 1,![f],fun i=>by match i with |⟨0,_⟩=>exact l,fun i g y s=>?_⟩
  have h:Qq f I f.sUnion.sUnion:=⟨fun z k=>by
   obtain⟨c,j,e,rfl⟩:=q z k;exact⟨c,j,e,Xn ⟨{c,e},
    Xn ⟨O c e,k,by change {c,e}∈({{c},{c,e}}:Z.{u});simp⟩,
    by simp⟩,rfl⟩,d⟩
  exact(bd m 2 0 1 _ (m.T p g) s).trans (a4 h g)
 have h:Qq f I (bt (Y f) I):=⟨fun z k=>by
  obtain⟨i,g,b,rfl⟩:=q z k;have n:Qq f I f.sUnion.sUnion:=⟨fun w hw=>by
   obtain⟨c,j,e,rfl⟩:=q w hw;exact⟨c,j,e,Xn ⟨{c,e},
    Xn ⟨O c e,hw,by change {c,e}∈({{c},{c,e}}:Z.{u});simp⟩,
    by simp⟩,rfl⟩,d⟩
  exact⟨i,g,b,(jG n g k).symm▸jq ⟨i,g,rfl⟩,rfl⟩,
  d⟩
 have ab:QC M (bt (Y f) I):=m.E L l h fun y hy=>by obtain⟨i,g,rfl⟩:=jr hy;exact⟨i,g,a6 h g⟩
 refine m.P hB ab fun y hy=>?_
 obtain⟨i,g,rfl⟩:=jr hy;exact o i g
private lemma ZM.ah{M:Set Z.{u}}(c:ZM M) {a b:Z.{u}}(aj:a∈M)(ai:b∈M) (ha:QC M a)(hb:QC M b) :
 QC M (bf a b):=by
 rcases ha with rfl|⟨fa,a2,f,a1⟩
 · left;ext z;simp[a5]
 · rcases hb with rfl|⟨fb,a0,e,aL⟩
   · left;ext z;simp[a5]
   · let V:=bf Q Q;let g:=fun z:Z.{u}=>@dite _ (∃m∈Q,∃n∈Q,z=O m n) (Q0 _)
      (fun h=>(Y fa (Q3 h)).pair (Y fb (Q3 (Q2 h).2)))
      (fun _=>∅)
     have j:∀m∈Q,∀n∈Q,g (O m n)=O (Y fa m) (Y fb n):=by
      intro m l n k;classical
      have ab:∃m'∈Q,∃L∈Q,O m n=O m' L:=⟨m,l,n,k,rfl⟩;change dite _ _ _=_;rw[W0 ab];set m':=Q3 ab
      have bm:m'∈Q∧∃L∈Q,O m n=O m' L:=Q2 ab;set L:=Q3 bm.2;have cn:L∈Q∧O m n=O m' L:=Q2 bm.2
      rcases Xj cn.2 with⟨h1,h2⟩;change O (Y fa m') (Y fb L)=_;rw[←h1,←h2]
     have q:∀z∈V,g z∈bf a b:=by
      intro z P;obtain⟨m,l,n,k,rfl⟩:=jt P;rw[j m l n k];exact js ⟨_,aX f l,_,aX e k,rfl⟩
     have cu:aV V g∈M:=by
      let bn:QF 5:=b8 2 (b8 3 (bu (cL 2 1 0) (bG (bG (bu (bU 7 3 1) (bu (bU 8 2 0) (cL 5 1 0)))))))
      refine c.C (c.d c.b c.b) (c.d aj ai) g q ⟨3,bn,![Q,fa,fb],
       fun i=>by match i with
        | ⟨0,_⟩=>exact c.b|⟨1,_⟩=>exact a2|⟨2,_⟩=>exact a0,
       fun z P w hw=>?_⟩
      have bi:=c.T (c.d c.b c.b) P;have bj:=c.T (c.d aj ai) hw;obtain⟨m,l,n,k,rfl⟩:=jt P
      have I:=c.t _ c.b m l;have s:=c.t _ c.b n k;rw[j m l n k];constructor
      · intro h;rw[bN]at h;rcases h with⟨m',aJ,_,h⟩;rw[bN]at h;rcases h with⟨L,aF,_,h⟩
        rcases(a7 _ _ _).mp h with⟨bo,h⟩;rcases Xj
         ((bR c.t c.z.2.1 2 1 0 _ bi aJ aF).mp bo)with⟨rfl,rfl⟩
        obtain⟨u,p,h⟩:=(br _ _).mp h;obtain⟨v,o,h⟩:=(br _ _).mp h;rcases(a7 _ _ _).mp h with⟨cs,h⟩
        rcases(a7 _ _ _).mp h with⟨cm,av⟩;have b1:w=O u v:=(bR c.t c.z.2.1 5 1 0 _ bj p o).mp av
        have ch:u=Y fa m:=jG f l ((bd c 7 3 1 _ I p).mp cs)
        have b2:v=Y fb n:=jG e k ((bd c 8 2 0 _ s o).mp cm);rw[b1,ch,b2]
      · rintro rfl;have p:=c.T aj (aX f l);have o:=c.T ai (aX e k);rw[bN]
        exact⟨m,I,l,(bN _ _ _).mpr ⟨n,s,k,(a7 _ _ _).mpr ⟨(bR c.t c.z.2.1 2 1 0 _ bi I s).mpr rfl,
         (br _ _).mpr ⟨_,p,(br _ _).mpr ⟨_,o,(a7 _ _ _).mpr ⟨(bd c 7 3 1 _ I p).mpr (a6 f l),
          (a7 _ _ _).mpr ⟨(bd c 8 2 0 _ s o).mpr (a6 e k),
           (bR c.t c.z.2.1 5 1 0 _ bj p o).mpr rfl⟩⟩⟩⟩⟩⟩⟩
     refine c.E c.aD cu (bA q) fun w hw=>?_
     obtain⟨x,hx,y,hy,rfl⟩:=jt hw;obtain⟨m,l,cp⟩:=a1 x hx;obtain⟨n,k,ci⟩:=aL y hy
     have P:O m n∈V:=js ⟨m,l,n,k,rfl⟩;refine⟨O m n,P,?_⟩;rw[a4 (bA q) P,bw P,j m l n k,
      jG f l cp,jG e k ci]
private noncomputable def bk(A:Z.{u}):Z.{u}:=
 (bt (fun n=>K (fun u=>Qq u n A) (bf n A).powerset) Q).sUnion
private lemma ck{A u:Z.{u}} :u∈bk A↔∃n,Qq u (aS n) A:=by
 simp only[bk,Qg,a8];constructor
 · rintro⟨_,⟨x,b,rfl⟩,a⟩;obtain⟨n,rfl⟩:=(bL x).mp b;exact⟨n,(Xh a).2⟩
 · rintro⟨n,a⟩;exact⟨_,⟨aS n,bc n,rfl⟩,Xi ⟨Qw.mpr (gO a),a⟩⟩
private lemma fg{M:Set Z.{u}}(d:ZM M){n:ℕ} {A u:Z.{u}}(l:A∈M)(e:Qq u (aS n) A):u∈M:=by
 refine d.I (fun z b=>?_) ?_
 · obtain⟨k,c,a,h,rfl⟩:=e.1 z b;obtain⟨j,_,rfl⟩:=jC c;exact d.f (d.i j) (d.T l h)
 · classical
   refine(Finset.finite_toSet (WQ.image fun j:Fin n=>O (aS j.1) (Y u (aS j.1)))).subset fun z b=>?_
   obtain⟨k,c,a,_,rfl⟩:=e.1 z b;obtain⟨j,g,rfl⟩:=jC c;rw[jG e c b]
   exact WU.mpr (Wg.mpr ⟨⟨j,g⟩,WS _,rfl⟩)
private lemma ZM.G{M:Set Z.{u}}(c:ZM M){A:Z.{u}} (g:A∈M):bk A∈M:=by
 have h:bk A =K (fun u=>∃n∈Q,Qq u n A) (bZ M (bf Q A)):=by
  ext u;rw[Qs,bv,ck];constructor
  · rintro⟨n,e⟩;refine⟨⟨fg c g e,fun z l=>?_⟩,aS n,bc n,e⟩;obtain⟨k,o,a,p,rfl⟩:=e.1 z l
    obtain⟨j,_,rfl⟩:=jC o;exact js ⟨aS j,bc j,a,p,rfl⟩
  · rintro⟨_,x,m,e⟩;obtain⟨n,rfl⟩:=(bL x).mp m;exact⟨n,e⟩
 rw[h];refine c.k (c.q (c.d c.b g)) _ ⟨2,b8 1 (eM 1 0 3),![Q,A],
  fun i=>by match i with |⟨0,_⟩=>exact c.b|⟨1,_⟩=>exact g,
  fun u e=>?_⟩
 have f:=(jv e).1;rw[bN];exact⟨fun⟨n,hn,hf⟩=>⟨n,c.t _ c.b n hn,hn,
  (d5 c 1 0 3 _ f (c.t _ c.b n hn) g).mpr hf⟩,
  fun⟨n,hnM,hn,hf⟩=>⟨n,hn,(d5 c 1 0 3 _ f hnM g).mp hf⟩⟩
private lemma ZM.aO{M:Set Z.{u}}(c:ZM M) {A:Z.{u}}(hA:A∈M)(c2:QC M A)(n:ℕ) :
 QC M (dq M (aS n) A):=by
 induction n with
 | zero=>
  have h0:dq M (aS 0) A={∅}:=by
   ext f;rw[cG,Q1];refine⟨fun⟨_,hf⟩=>Qx fun z=>⟨fun P=>?_,fun P=>(Qe z P).elim⟩,
    fun h=>h▸⟨c.g,fun z P=>(Qe z P).elim,fun a q=>(Qe a q).elim⟩⟩
   obtain⟨a,q,_,_,_⟩:=hf.1 z P;exact(Qe a q).elim
  rw[h0];refine Q9 ⟨aV Q (fun _=>∅),?_,bA fun _ _=>Y6 rfl,fun y hy=>⟨∅,QZ,by
   rw[Q1.mp hy];exact jo ⟨∅,QZ,rfl⟩⟩⟩
  exact c.C c.b (c.x c.g) (fun _=>∅) (fun _ _=>Y6 rfl) ⟨0,dS 1,![],fun i=>Fin.elim0 i,
   fun _ _ b hb=>dJ c.t 1 _ (Q1.mp hb▸c.g)⟩
 | succ n ih=>
  let j:=dq M (aS n) A;let cm:=dq M (aS (n+1)) A;have L:j∈M:=c.R (c.i n) hA
  have bo:cm∈M:=c.R (c.i (n+1)) hA;have av:QC M (bf j A):=c.ah L hA ih c2;let m:=fun z:Z.{u}=>
   @dite _ (∃f∈j,∃a∈A,z=O f a) (Q0 _) (fun h=>YW (O (aS n) (Q3 (Q2 h).2)) (Q3 h)) (fun _=>∅)
  have e:∀f∈j,∀a∈A,m (O f a)=YW (O (aS n) a) f:=by
   intro f hf a q;classical
   have bm:∃f'∈j,∃a'∈A,O f a=O f' a':=⟨f,hf,a,q,rfl⟩;change dite _ _ _=_;rw[W0 bm];set f':=Q3 bm
   have cp:f'∈j∧∃a'∈A,O f a=O f' a':=Q2 bm;set a':=Q3 cp.2;have c1:a'∈A∧O f a=O f' a':=Q2 cp.2
   rcases Xj c1.2 with⟨h1,h2⟩;change YW (O (aS n) a') f'=_;rw[←h1,←h2]
  have l:∀z∈bf j A,m z∈cm:=by
   intro z P;obtain⟨f,hf,a,q,rfl⟩:=jt P;rw[e f hf a q];rcases cG.mp hf with⟨I,V⟩
   refine cG.mpr ⟨c.o (c.f (c.i n) (c.T hA q)) I,fun w hw=>?_,fun k hk=>?_⟩
   · rcases Y1 hw with rfl|aL
     · exact⟨aS n,bH.mpr (Ws n),a,q,rfl⟩
     · obtain⟨k,hk,b,hb,rfl⟩:=V.1 w aL;exact⟨k,Y0 (Q9 hk),b,hb,rfl⟩
   · rcases Y1 hk with rfl|ab
     · refine⟨a,Y0 (Q8 rfl),fun b hb=>?_⟩
       rcases Y1 hb with hp|bn
       · exact(Xj hp).2
       · obtain⟨k',cy,_,_,hp⟩:=V.1 _ bn;exact Q7 (eo (aS n) ((Xj hp).1▸cy))
     · refine⟨Y f k,Y0 (Q9 (a6 V ab)),fun b hb=>?_⟩
       rcases Y1 hb with hp|bn
       · exact Q7 (eo (aS n) ((Xj hp).1▸ab))
       · exact jG V ab bn
  have aF:aV (bf j A) m∈M:=by
   let cs:QF 5:=b8 2 (b8 4 (bu (cL 2 1 0) (bG (bu (cL 0 7 1)
    (.all (cH (.mem 0 5) (dm (.eq 0 1) (.mem 0 3))))))))
   refine c.C (c.d L hA) bo m l ⟨3,cs,![j,A,aS n],
    fun i=>by match i with
     | ⟨0,_⟩=>exact L|⟨1,_⟩=>exact hA|⟨2,_⟩=>exact c.i n,
    fun z P g hg=>?_⟩
   have cn:=c.T (c.d L hA) P;have bj:=(cG.mp hg).1;obtain⟨f,hf,a,q,rfl⟩:=jt P
   have I:=(cG.mp hf).1;have ai:=c.T hA q;have a1:=c.i n;rw[e f hf a q];constructor
   · intro h;rw[bN]at h;rcases h with⟨f',b2,_,h⟩;rw[bN]at h;rcases h with⟨a',ci,_,h⟩
     rcases(a7 _ _ _).mp h with⟨cu,h⟩;have b1:O f a=O f' a':=(bR c.t c.z.2.1 2 1 0 _ cn b2 ci).mp cu
     rcases Xj b1 with⟨hff,haa⟩;subst hff;subst haa;obtain⟨pr,p,h⟩:=(br _ _).mp h
     rcases(a7 _ _ _).mp h with⟨cx,ch⟩
     have hpreq:pr=O (aS n) a:=(bR c.t c.z.2.1 0 7 1 _ p a1 ai).mp cx;subst hpreq;ext t;rw[Qn]
     have a0:∀t∈M,t∈g↔t=O (aS n) a∨t∈f:=fun t cv=>by simpa[bO,cK,Xc] using ch t cv
     exact⟨fun ht=>(a0 t (c.T bj ht)).mp ht,fun ht=>ht.elim (fun h1=>h1▸(a0 _ p).mpr (Q8 rfl))
      (fun h2=>(a0 t (c.T I h2)).mpr (Q9 h2))⟩
   · rintro rfl;have p:=c.f a1 ai;rw[bN];refine⟨f,I,hf,(bN _ _ _).mpr ⟨a,ai,q,(a7 _ _ _).mpr
      ⟨(bR c.t c.z.2.1 2 1 0 _ cn I ai).mpr rfl,(br _ _).mpr ⟨O (aS n) a,p,(a7 _ _ _).mpr
       ⟨(bR c.t c.z.2.1 0 7 1 _ p a1 ai).mpr rfl,
        fun t _=>by simp[bO,cK,Xc]⟩⟩⟩⟩⟩
  refine c.E av aF (bA l) fun g hg=>?_
  rcases cG.mp hg with⟨bj,s⟩;let f:=g∩bf (aS n) A;have I:f∈M:=c.ak bj (c.d (c.i n) hA)
  have V:Qq f (aS n) A:=⟨fun w hw=>jt (Qm.mp hw).2,fun k hk=>by
   have bi:k∈aS (n+1):=Y0 (Q9 hk);exact⟨Y g k,Qm.mpr ⟨a6 s bi,js ⟨k,hk,_,aX s bi,rfl⟩⟩,
    fun b hb=>jG s bi (Qm.mp hb).1⟩⟩
  have aj:f∈j:=cG.mpr ⟨I,V⟩;have a2:aS n∈aS (n+1):=Y0 (Q8 rfl);have q:Y g (aS n)∈A:=aX s a2
  have P:O f (Y g (aS n))∈bf j A:=js ⟨f,aj,_,q,rfl⟩;refine⟨_,P,?_⟩;rw[a4 (bA l) P,bw P,e f aj _ q]
  ext w;rw[Qn];constructor
  · intro aJ;obtain⟨k,hk,b,hb,hw_eq⟩:=s.1 w aJ;subst hw_eq;rcases(Y1 hk:k=aS n∨k∈aS n)with rfl|ab
    · exact Q8 (W4 ((aS n).pair ·) (jG s a2 aJ))
    · exact Q9 (Qm.mpr ⟨aJ,js ⟨k,ab,b,hb,rfl⟩⟩)
  · rintro(rfl|aL)
    · exact a6 s a2
    · exact(Qm.mp aL).1
private lemma ZM.ax{M:Set Z.{u}}(a:ZM M) {A:Z.{u}}(k:A∈M)(I:QC M A) :QC M (bk A):=by
 let g:=fun n:Z.{u}=>dq M n A;have q:∀n∈Q,g n∈M:=fun n L=>a.R (a.t _ a.b n L) k;let fn:=aV Q g
 have l:fn∈M:=by
  let p:QF 3:=.all (cH (.mem 0 2) (eM 0 1 3));refine a.aa a.b g q
   ⟨1,p,![A],fun i=>by match i with |⟨0,_⟩=>exact k,fun n L y e=>?_⟩
  have j:=a.t _ a.b n L;constructor
  · intro h;ext f;rw[cG];exact⟨fun d=>⟨a.T e d,(d5 a 0 1 3 _ (a.T e d) j k).mp
     (((bO _ _ _).mp (h f (a.T e d))).mp d)⟩,
     fun⟨c,d⟩=>((bO _ _ _).mp (h f c)).mpr ((d5 a 0 1 3 _ c j k).mpr d)⟩
  · rintro rfl f c;rw[bO,d5 a 0 1 3 _ c j k];exact cG.trans ⟨fun⟨_,d⟩=>d,fun d=>⟨c,d⟩⟩
 have s:bk A=(bt (Y fn) Q).sUnion:=by
  ext u;rw[ck,Qg];constructor
  · rintro⟨n,o⟩;refine⟨g (aS n),jq ⟨aS n,bc n,bw (bc n)⟩,cG.mpr ⟨fg a k o,o⟩⟩
  · rintro⟨w,hw,o⟩;obtain⟨x,m,rfl⟩:=jr hw;rw[bw m]at o;obtain⟨n,rfl⟩:=(bL x).mp m
    exact⟨n,(cG.mp o).2⟩
 rw[s];refine a.V a.b a.D l
  (fun z hz=>by obtain⟨i,P,rfl⟩:=jp hz;exact⟨i,P,g i,rfl⟩)
  (fun i P=>⟨g i,jo ⟨i,P,rfl⟩,
   fun b hb=>by obtain⟨_,_,hp⟩:=jp hb;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩)
  fun x m=>?_
 rw[bw m];obtain⟨n,rfl⟩:=(bL x).mp m;exact a.aO k I n
private noncomputable def cP(A:Z.{u}):Z.{u}:=bt (fun u=>bt (Y u) (K (fun k=>∃b,O k b∈u) Q)) (bk A)
private lemma bS{A s:Z.{u}} :s∈cP A↔s⊆A∧{x:Z.{u}|x∈s}.Finite:=by
 unfold cP;rw[a8];constructor
 · rintro⟨u,hu,rfl⟩;obtain⟨n,a⟩:=ck.mp hu;have q:K (fun k=>∃b,O k b∈u) Q=aS n:=by
    ext k;rw[Qs];constructor
    · rintro⟨_,b,g⟩;obtain⟨V,i,_,_,P⟩:=a.1 _ g;exact(Xj P).1▸i
    · intro f;obtain⟨j,_,rfl⟩:=jC f;exact⟨bc j,Y u (aS j),a6 a f⟩
   rw[q];refine⟨fun y w=>?_,?_⟩
   · obtain⟨k,f,rfl⟩:=jr w;exact aX a f
   · classical
     refine(Finset.finite_toSet (WQ.image fun j:Fin n=>Y u (aS j.1))).subset fun y w=>?_
     obtain⟨k,f,rfl⟩:=jr w;obtain⟨j,m,rfl⟩:=jC f;exact WU.mpr (Wg.mpr ⟨⟨j,m⟩,WS _,rfl⟩)
 · rintro⟨o,c⟩;let l:=c.toFinset.toList;let u:=aV (aS l.length) (fun k=>
    @dite _ (∃j:Fin l.length,k=aS j.1) (Q0 _) (fun h=>l.get (Q3 h)) (fun _=>∅))
   have d:∀j:Fin l.length,Y u (aS j.1)=l.get j:=by
    intro j;classical
    rw[bw (bH.mpr j.2)];have e:∃L:Fin l.length,aS j.1=aS L.1:=⟨j,rfl⟩;rw[W0 e];have p:Q3 e=j:=
     Wx (dy (Q2 e).symm)
    rw[p]
   have a:Qq u (aS l.length) A:=bA fun k f=>by
    classical
    obtain⟨j,m,rfl⟩:=jC f;have e:∃L:Fin l.length,aS j=aS L.1:=⟨⟨j,m⟩,rfl⟩;rw[W0 e]
    exact o ((Ye.mem_toFinset c).mp (Wl.mp (X6 l _)))
   refine⟨u,ck.mpr ⟨l.length,a⟩,?_⟩;ext y;rw[a8];constructor
   · rintro⟨k,f,rfl⟩;obtain⟨b,g⟩:=(Xh f).2;obtain⟨V,i,_,_,P⟩:=a.1 _ g;rcases Xj P with⟨rfl,rfl⟩
     obtain⟨j,m,rfl⟩:=jC i;rw[d ⟨j,m⟩];exact(Ye.mem_toFinset c).mp (Wl.mp (X6 l ⟨j,m⟩))
   · intro w;have I:y∈l:=Wl.mpr ((Ye.mem_toFinset c).mpr w);obtain⟨j,rfl⟩:=X7.mp I
     refine⟨aS j.1,Xi ⟨bc j.1,_,a6 a (bH.mpr j.2)⟩,d j⟩
private lemma jJ{A s:Z.{u}}:s∈cP A→s⊆A∧Ye {z|z∈s}:=bS.mp
private lemma ZM.F{M:Set Z.{u}}(c:ZM M) {A:Z.{u}}(P:A∈M) :cP A∈M∧(QC M A→QC M (cP A)):=by
 let a:=fun u:Z.{u}=>bt (Y u) (K (fun k=>∃b,O k b∈u) Q);have w:∀u∈bk A,a u∈M:=by
  intro u j;have L:a u∈cP A:=jq ⟨u,j,rfl⟩;rcases jJ L with⟨V,ai⟩
  exact c.I (fun x hx=>c.T P (V hx)) ai
 have m:aV (bk A) a∈M:=by
  let aF:QF 3:=.all (cH (.mem 0 2) (b8 3 (bU 2 0 1)));refine c.aa (c.G P) a w
   ⟨1,aF,![Q],fun i=>by match i with |⟨0,_⟩=>exact c.b,fun u j s q=>?_⟩
  obtain⟨n,o⟩:=ck.mp j;have f:∀y,y∈a u↔∃k∈Q,O k y∈u:=by
   intro y;simp only[a,a8,Qs];constructor
   · rintro⟨k,⟨d,b,a0⟩,rfl⟩;obtain⟨_,hk,_,_,p⟩:=o.1 _ a0;exact⟨k,d,a6 o ((Xj p).1▸hk)⟩
   · rintro⟨k,d,e⟩;obtain⟨_,hk,_,_,p⟩:=o.1 _ e;exact⟨k,⟨d,y,e⟩,((a4 o ((Xj p).1▸hk)).mp e).symm⟩
  constructor
  · intro h;ext y;rw[f];constructor
    · intro av;have g:=c.T q av;obtain⟨k,l,d,e⟩:=(bN _ _ _).mp (((bO _ _ _).mp (h y g)).mp av)
      exact⟨k,d,(bd c 2 0 1 _ l g).mp e⟩
    · rintro⟨k,d,e⟩;obtain⟨_,_,b,hb,p⟩:=o.1 _ e;have g:=c.T P ((Xj p).2▸hb);have l:=c.t _ c.b k d
      exact((bO _ _ _).mp (h y g)).mpr ((bN _ _ _).mpr ⟨k,l,d,(bd c 2 0 1 _ l g).mpr e⟩)
  · rintro rfl y g;rw[bO,bN];change y∈a u↔_;rw[f];exact⟨fun⟨k,d,e⟩=>⟨k,c.t _ c.b k d,d,
     (bd c 2 0 1 _ (c.t _ c.b k d) g).mpr e⟩,
     fun⟨k,l,d,e⟩=>⟨k,d,(bd c 2 0 1 _ l g).mp e⟩⟩
 have ab:cP A∈M:=by
  have a1:cP A=K (fun s=>∃u∈bk A,O u s∈aV (bk A) a) ((aV (bk A) a).sUnion.sUnion):=by
   ext s;rw[Qs];constructor
   · intro L;obtain⟨u,j,rfl⟩:=jr L;have p:O u (a u)∈aV (bk A) a:=jo ⟨u,j,rfl⟩;refine⟨Xn ⟨{u,a u},Xn
      ⟨_,p,by change {u,a u}∈({{u},{u,a u}}:Z.{u});simp⟩,Y0 (Q9 (Y6 rfl))⟩,
      u,j,p⟩
   · rintro⟨_,u,_,p⟩;obtain⟨u',aJ,aj⟩:=jp p;rcases Xj aj with⟨huu,aL⟩;exact aL▸jq ⟨u',aJ,rfl⟩
  rw[a1];have hU:=c.h (c.h m);refine c.k hU _ ⟨2,b8 1 (bU 3 0 1),![bk A,aV (bk A) a],
   fun i=>by match i with |⟨0,_⟩=>exact c.G P|⟨1,_⟩=>exact m,
   fun s L=>?_⟩
  have q:=c.T hU L;rw[bN];exact⟨fun⟨u,j,hus⟩=>⟨u,c.T (c.G P) j,j,
   (bd c 3 0 1 _ (c.T (c.G P) j) q).mpr hus⟩,
   fun⟨u,huM,j,hus⟩=>⟨u,j,(bd c 3 0 1 _ huM q).mp hus⟩⟩
 refine⟨ab,fun a2=>c.E (c.ax P a2) m (bA fun u j=>jq ⟨u,j,rfl⟩)
  fun s L=>by obtain⟨u,j,rfl⟩:=jr L;exact⟨u,j,jo ⟨u,j,rfl⟩⟩⟩
private noncomputable def bX(A B:Z.{u}):Z.{u}:=K (fun p=>∀d c b a:Z.{u},O d b∈p→O c a∈p→d=c→b=a)
 (cP (bf A B))
private lemma ca{A B p:Z.{u}} :p∈bX A B↔p⊆bf A B∧{z:Z.{u}|z∈p}.Finite∧
 ∀x b a:Z.{u},O x b∈p→O x a∈p→b=a:=by
 rw[bX,Qs,bS];exact⟨fun⟨⟨h1,h2⟩,h3⟩=>⟨h1,h2,fun x b a d c=>h3 x x b a d c rfl⟩,
  fun⟨h1,h2,h3⟩=>⟨⟨h1,h2⟩,fun e _ b a d c f=>h3 e b a d (f▸c)⟩⟩
private lemma ZM.A{M:Set Z.{u}}(n:ZM M) {A B:Z.{u}}(hA:A∈M)(hB:B∈M) :bX A B∈M∧
 (QC M A→QC M B→QC M (bX A B)):=by
 rcases n.F (n.d hA hB)with⟨V,ab⟩;have P:bX A B∈M:=by
  let ai:QF 3:=cq 1 (cq 3 (cq 4 (.imp (bU 3 2 1) (.imp (bU 3 2 0) (.eq 1 0)))))
  refine n.k V _ ⟨2,ai,![A,B],
   fun i=>by match i with |⟨0,_⟩=>exact hA|⟨1,_⟩=>exact hB,fun p hp=>?_⟩
  have L:=(jJ hp).1;constructor
  · intro h;rw[b5];intro x m _;rw[b5];intro l b _;rw[b5];intro j a _ h1 h2
    exact h x x l j ((bd n 3 2 1 _ m b).mp h1) ((bd n 3 2 0 _ m a).mp h2) rfl
  · intro h I _ l j q o hxx;subst hxx;obtain⟨_,aj,_,w,g⟩:=jt (L q);obtain⟨_,_,_,s,y⟩:=jt (L o)
    have f:I∈A:=(Xj g).1▸aj;have e:l∈B:=(Xj g).2▸w;have c:j∈B:=(Xj y).2▸s;have m:=n.T hA f
    have b:=n.T hB e;have a:=n.T hB c;rw[b5]at h;have h:=h I m f;rw[b5]at h;have h:=h l b e
    rw[b5]at h;exact h j a c ((bd n 3 2 1 _ m b).mpr q) ((bd n 3 2 0 _ m a).mpr o)
 exact⟨P,fun aF av=>n.H P (fun _ h=>(Xh h).1) (ab (n.ah hA hB aF av))⟩
private def bD(a:Z.{u}):Z.{u}:=YW a a
private lemma dg{g:Z.{u}}(a:g.IsOrdinal):(bD g).IsOrdinal:=by
 refine⟨fun y i z h=>?_,fun {y z w} c b e=>?_⟩
 · rcases Y1 i with rfl|d
   · exact Y0 (Q9 h)
   · exact Y0 (Q9 (Xq.isTransitive a y d h))
 · rcases Y1 e with rfl|f
   · exact Xq.isTransitive a z b c
   · exact a.mem_trans' c b f
private lemma fx{S:Z.{u}}(h:∀b∈S,b.IsOrdinal) :S.sUnion.IsOrdinal:=by
 refine⟨fun y j z i=>?_,fun {y z w} f e g=>?_⟩
 · obtain⟨b,a,c⟩:=Qg.mp j;exact Xn ⟨b,a,Xq.isTransitive (h b a) y c i⟩
 · obtain⟨b,a,d⟩:=Qg.mp g;exact(h b a).mem_trans' f e d
private lemma cA{b a:Z.{u}}(d:b.IsOrdinal)(c:a.IsOrdinal) :b∈a∨b=a∨a∈b:=Xq.mem_trichotomous d c
private lemma dd{b a:Z.{u}}(d:b.IsOrdinal)(c:a.IsOrdinal) :b⊆a↔b=a∨b∈a:=
 Xq.subset_iff_eq_or_mem d c
private lemma fq{P:Z.{u}→Prop}{b:Z.{u}} (d:b.IsOrdinal)(g:P b) :∃h,h.IsOrdinal∧P h∧∀e∈h,¬P e:=by
 refine(Qf.induction (C:=fun a=>a.IsOrdinal→P a→∃h,h.IsOrdinal∧P h∧∀e∈h,¬P e) b fun a m l k=>?_) d g
 by_cases i:∃e∈a,P e
 · rcases i with⟨e,f,c⟩;exact m e f (bq l f) c
 · exact⟨a,l,k,fun e j c=>i ⟨e,j,c⟩⟩
private def f0{n:ℕ}(a:Fin n):QF n:=bu (cq a (cq 0 (.mem 0 (Z7 (Z7 a)))))
 (cq a (cq 0 (cq 0 (.mem 0 2))))
private lemma gX{M:Set Z.{u}}(l:QV M){n:ℕ} (a:Fin n)(g:Fin n→Z.{u})(q:g a∈M) :
 (f0 a).Holds M g↔(g a).IsOrdinal:=by
 rw[f0,a7,b5,b5];constructor
 · rintro⟨x,s⟩;refine⟨fun y o z m=>?_,fun {y z w} d b f=>?_⟩
   · have e:=l _ q y o;have c:=l y e z m;have k:=x y e o;rw[b5]at k;exact k z c m
   · have h:=l _ q w f;have c:=l w h z b;have e:=l z c y d;have j:=s w h f;rw[b5]at j
     have i:=j z c b;rw[b5]at i;exact i y e d
 · intro p;refine⟨fun y _ o=>?_,fun w _ f=>?_⟩
   · rw[b5];intro z _ m;exact Xq.isTransitive p y o m
   · rw[b5];intro z _ b;rw[b5];intro y _ d;exact p.mem_trans' d b f
private noncomputable def be(f d:Z.{u}):Z.{u}:=K (fun z=>∃x∈d,∃y,z=O x y) f
private lemma bJ{f d z:Z.{u}} :z∈be f d↔z∈f∧∃x∈d,∃y,z=O x y:=Qs
private lemma ZM.p{M:Set Z.{u}}(g:ZM M) {f d:Z.{u}}(l:f∈M)(m:d∈M):be f d∈M:=by
 refine g.k l _ ⟨1,b8 1 (bG (cL 2 1 0)),![d],
  fun i=>by match i with |⟨0,_⟩=>exact m,fun z n=>?_⟩
 have j:=g.T l n;rw[bN];constructor
 · rintro⟨x,c,y,rfl⟩;have e:=g.T m c;have b:=(g.a j).2;exact⟨x,e,c,(br _ _).mpr ⟨y,b,
    (bR g.t g.z.2.1 2 1 0 _ j e b).mpr rfl⟩⟩
 · rintro⟨x,e,c,h⟩;obtain⟨y,b,o⟩:=(br _ _).mp h;exact⟨x,c,y,(bR g.t g.z.2.1 2 1 0 _ j e b).mp o⟩
private lemma fV{A d:Z.{u}}{g:Z.{u}→Z.{u}} (c:d⊆A):be (aV A g) d=aV d g:=by
 ext z;rw[bJ,a3,a3];constructor
 · rintro⟨⟨a,_,rfl⟩,x,b,_,e⟩;rcases Xj e with⟨rfl,_⟩;exact⟨a,b,rfl⟩
 · rintro⟨x,b,rfl⟩;exact⟨⟨x,c b,rfl⟩,x,b,g x,rfl⟩
private def fF{n:ℕ}(t d:Fin n):QF n:=bu (cq t (b8 d.succ (bG (cL 2 1 0))))
 (cq d (bG (bu (bU (Z7 (Z7 t)) 1 0) (.all (.imp (bU (Z7 (Z7 (Z7 t))) 2 0) (.eq 0 1))))))
private lemma fU{M:Set Z.{u}}(e:ZM M){n:ℕ} (t d:Fin n)(g:Fin n→Z.{u})(s:g t∈M)(L:g d∈M) :
 (fF t d).Holds M g↔(∀z∈g t,∃x∈g d,∃y,z=O x y)∧(∀x∈g d,∃! y,O x y∈g t):=by
 rw[fF,a7,b5,b5];constructor
 · rintro⟨I,w⟩;refine⟨fun z o=>?_,fun x p=>?_⟩
   · have j:=e.T s o;obtain⟨x,b,m,h⟩:=(bN _ _ _).mp (I z j o);obtain⟨y,c,P⟩:=(br _ _).mp h
     exact⟨x,m,y,(bR e.t e.z.2.1 2 1 0 _ j b c).mp P⟩
   · have b:=e.T L p;obtain⟨y,c,h⟩:=(br _ _).mp (w x b p);rcases(a7 _ _ _).mp h with⟨l,f⟩
     refine⟨y,(bd e (Z7 (Z7 t)) 1 0 _ b c).mp l,fun q k=>?_⟩;have i:=(e.a (e.T s k)).2
     exact f q i ((bd e (Z7 (Z7 (Z7 t))) 2 0 _ b i).mpr k)
 · rintro⟨I,w⟩;refine⟨fun z j o=>?_,fun x b p=>?_⟩
   · obtain⟨x,m,y,rfl⟩:=I z o;have b:=e.T L m;have c:=(e.a j).2
     exact(bN _ _ _).mpr ⟨x,b,m,(br _ _).mpr ⟨y,c,(bR e.t e.z.2.1 2 1 0 _ j b c).mpr rfl⟩⟩
   · obtain⟨y,l,f⟩:=w x p;have c:=(e.a (e.T s l)).2;exact(br _ _).mpr ⟨y,c,(a7 _ _ _).mpr
      ⟨(bd e (Z7 (Z7 t)) 1 0 _ b c).mpr l,fun q i k=>f q ((bd e (Z7 (Z7 (Z7 t))) 2 0 _ b i).mp k)⟩⟩
private def fZ{n:ℕ}(r t d:Fin n):QF n:=
 .all (cH (.mem 0 r.succ) (bu (.mem 0 t.succ) (b8 d.succ (bG (cL 2 1 0)))))
private lemma fz{M:Set Z.{u}}(i:ZM M){n:ℕ} (r t d:Fin n)(g:Fin n→Z.{u})
 (I:g r∈M)(w:g t∈M)(s:g d∈M) :
 (fZ r t d).Holds M g↔g r=be (g t) (g d):=by
 constructor
 · intro h;ext z;rw[bJ];constructor
   · intro l;have b:=i.T I l;rcases(a7 _ _ _).mp (((bO _ _ _).mp (h z b)).mp l)with⟨j,o⟩
     obtain⟨x,f,e,p⟩:=(bN _ _ _).mp o;obtain⟨y,c,q⟩:=(br _ _).mp p
     exact⟨j,x,e,y,(bR i.t i.z.2.1 2 1 0 _ b f c).mp q⟩
   · rintro⟨j,x,e,y,m⟩;have b:=i.T w j;rw[m]at j b ⊢;have f:=i.T s e;have c:=(i.a b).2
     exact((bO _ _ _).mp (h _ b)).mpr ((a7 _ _ _).mpr ⟨j,(bN _ _ _).mpr ⟨x,f,e,(br _ _).mpr
      ⟨y,c,(bR i.t i.z.2.1 2 1 0 _ b f c).mpr rfl⟩⟩⟩)
 · intro k z b;rw[bO,a7];change z∈g r↔_;rw[k,bJ];refine W5 fun _=>?_
   rw[bN];constructor
   · rintro⟨x,e,y,rfl⟩;have f:=i.T s e;have c:=(i.a b).2;exact⟨x,f,e,(br _ _).mpr ⟨y,c,
      (bR i.t i.z.2.1 2 1 0 _ b f c).mpr rfl⟩⟩
   · rintro⟨x,f,e,p⟩;obtain⟨y,c,q⟩:=(br _ _).mp p;exact⟨x,e,y,(bR i.t i.z.2.1 2 1 0 _ b f c).mp q⟩
private lemma ZM.X{M:Set Z.{u}}(hM:ZM M) {Γ:Z.{u}}(cp:Γ∈M)(bo:Γ.IsOrdinal)
 (ai:Z.{u}→Z.{u})(b1:∀t∈M,ai t∈M)
 (df:∃(k:ℕ)(ch:QF (k+2))(e:Fin k→Z.{u}),(∀i,e i∈M)∧∀t∈M,∀y∈M,ch.Holds M (W9 t (W9 y e))↔y=ai t) :
 ∃F∈M,(∀z∈F,∃α∈Γ,∃y∈M,z=O α y)∧(∀α∈Γ,∃! y,O α y∈F)∧(∀α∈Γ,Y F α=ai (be F α)):=by
 rcases df with⟨k,ch,e,av,a1⟩;let c:Z.{u}→Z.{u}:=Qf.fix fun α rec=>ai (aV α (fun f=>
  @dite _ (f∈α) (Q0 _) (fun h=>rec f h) (fun _=>∅)))
 have m:∀α:Z.{u},c α=ai (aV α c):=by
  intro α;dsimp only[c];rw[Xd];congr 1;ext z;simp only[a3];refine W6 fun f=>W5 fun g=>?_
  classical rw[W0 g]
 let ab:=fun δ t:Z.{u}=>t∈M∧(∀z∈t,∃f∈δ,∃y,z=O f y)∧(∀f∈δ,∃! y,O f y∈t)∧∀f∈δ,∀y,O f y∈t→y=ai (be t f)
 have q:∀δ t,δ.IsOrdinal→ab δ t→t=aV δ c:=by
  intro δ t hδ ⟨_,aF,P,cv⟩;have d2:∀f∈δ,O f (c f)∈t:=by
   intro f;refine Qf.induction (C:=fun b=>b∈δ→O b (c b)∈t) f fun b ih hb=>?_
   obtain⟨y,a0,_⟩:=P b hb;have hy:=cv b hb y a0;have b2:be t b=aV b c:=by
    ext z;rw[bJ,a3];constructor
    · rintro⟨ci,s,I,w,rfl⟩;have bm:=Xq.isTransitive hδ b hb I
      have hw:=(P s bm).unique ci (ih s I bm);exact⟨s,I,W4 (s.pair ·) hw⟩
    · rintro⟨s,I,rfl⟩;exact⟨ih s I (Xq.isTransitive hδ b hb I),s,I,c s,rfl⟩
   rw[m b,←b2,←hy];exact a0
  ext z;rw[a3];constructor
  · intro ci;obtain⟨f,g,y,rfl⟩:=aF z ci;exact⟨f,g,W4 (f.pair ·) ((P f g).unique ci (d2 f g))⟩
  · rintro⟨f,g,rfl⟩;exact d2 f g
 let o:QF (k+2):=bu (fF 1 0) (cq 0 (.all (.imp (bU 3 1 0) (bG (bu (fZ 0 4 2)
  (cO (Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) ch))))))
 have l:∀δ∈M,∀t∈M,o.Holds M (W9 δ (W9 t e))↔ab δ t:=by
  intro δ cn t x;rw[a7,fU hM 1 0 _ x cn,b5];constructor
  · rintro⟨⟨aF,P⟩,d1⟩;refine⟨x,aF,P,fun f g y a0=>?_⟩;have n:=hM.T cn g
    have aL:=(hM.a (hM.T x a0)).2;have h1:=d1 f n g y aL ((bd hM 3 1 0 _ n aL).mpr a0)
    obtain⟨r,a2,h2⟩:=(br _ _).mp h1;rcases(a7 _ _ _).mp h2 with⟨hr,cx⟩
    have hreq:r=be t f:=(fz hM 0 4 2 _ a2 x n).mp hr;subst hreq;rw[cB]at cx;have he:(W9 (be t f)
     (W9 y (W9 f (W9 δ (W9 t e)))) ∘
     Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) =
     W9 (be t f) (W9 y e):=by
     funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
    rw[he]at cx;exact(a1 _ a2 y aL).mp cx
  · rintro⟨_,aF,P,cv⟩;refine⟨⟨aF,P⟩,fun f n g y aL a0=>?_⟩;have dv:=(bd hM 3 1 0 _ n aL).mp a0
    have a2:=hM.p x n;rw[br];refine⟨be t f,a2,(a7 _ _ _).mpr ⟨(fz hM 0 4 2 _ a2 x n).mpr rfl,?_⟩⟩
    rw[cB];have he:(W9 (be t f) (W9 y (W9 f (W9 δ (W9 t e)))) ∘
     Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) =
     W9 (be t f) (W9 y e):=by
     funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
    rw[he];exact(a1 _ a2 y aL).mpr (cv f g y dv)
 have cs:∀δ:Z.{u},δ.IsOrdinal→δ∈M→aV δ c∈M∧c δ∈M:=by
  intro δ;refine Qf.induction (C:=fun d=>d.IsOrdinal→d∈M→aV d c∈M∧c d∈M) δ fun d ih cm bi=>?_
  have cu:aV d c∈M:=by
   have c2:bt (fun f=>aV f c) d∈M:=hM.W bi (fun f=>aV f c)
    (fun f g=>(ih f g (bq cm g) (hM.T bi g)).1)
    ⟨k,o,e,av,fun f g t x=>by
     have L:=bq cm g;have n:=hM.T bi g;rw[l f n t x];refine⟨q f t L,?_⟩;rintro rfl
     refine⟨x,fun z hz=>?_,fun s V=>?_,fun s V y bn=>?_⟩
     · obtain⟨s,V,rfl⟩:=jp hz;exact⟨s,V,c s,rfl⟩
     · exact⟨c s,jo ⟨s,V,rfl⟩,fun y hy=>by obtain⟨_,_,hp⟩:=jp hy;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩
     · obtain⟨ea,_,hp⟩:=jp bn;rcases Xj hp with⟨h1,h2⟩;subst h1;subst h2
       rw[fV (fun u hu=>Xq.isTransitive L s V hu),←m s]⟩
   let _:=c2;let bj:QF (k+2):=bG (bu (cO (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) o)
    (cO (Wk 0 (Wk 2 (fun i=>(Z7 (Z7 (Z7 i)))))) ch))
   refine hM.aa bi c (fun f g=>(ih f g (bq cm g) (hM.T bi g)).2) ⟨k,bj,e,av,fun f g y aL=>?_⟩
   have L:=bq cm g;have n:=hM.T bi g;have aj:=(ih f g L n).1;rw[br];constructor
   · rintro⟨t,x,h⟩;rcases(a7 _ _ _).mp h with⟨ha,hp⟩;rw[cB]at ha hp
     have c1:(W9 t (W9 f (W9 y e)) ∘ Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) =W9 f (W9 t e):=by
      funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
     have cy:(W9 t (W9 f (W9 y e)) ∘ Wk 0 (Wk 2 (fun i=>(Z7 (Z7 (Z7 i)))))) =W9 t (W9 y e):=by
      funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
     rw[c1,l f n t x]at ha;rw[cy,a1 t x y aL]at hp;rw[hp,q f t L ha,←m f]
   · rintro rfl;refine⟨aV f c,aj,(a7 _ _ _).mpr ⟨?_,?_⟩⟩
     · rw[cB];have c1:(W9 (aV f c) (W9 f (W9 (c f) e)) ∘ Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) =
        W9 f (W9 (aV f c) e):=by
        funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
       rw[c1,l f n _ aj];refine⟨aj,fun z hz=>?_,fun s V=>?_,fun s V y bn=>?_⟩
       · obtain⟨s,V,rfl⟩:=jp hz;exact⟨s,V,c s,rfl⟩
       · exact⟨c s,jo ⟨s,V,rfl⟩,fun y hy=>by obtain⟨_,_,hp⟩:=jp hy;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩
       · obtain⟨ea,_,hp⟩:=jp bn;rcases Xj hp with⟨h1,h2⟩;subst h1;subst h2
         rw[fV (fun u hu=>Xq.isTransitive L s V hu),←m s]
     · rw[cB];have cy:(W9 (aV f c) (W9 f (W9 (c f) e)) ∘ Wk 0 (Wk 2 (fun i=>(Z7 (Z7 (Z7 i)))))) =
        W9 (aV f c) (W9 (c f) e):=by
        funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
       rw[cy,a1 _ aj _ (ih f g L n).2];exact m f
  exact⟨cu,(m d).symm▸b1 _ cu⟩
 have eb:=(cs Γ bo cp).1;refine⟨aV Γ c,eb,fun z hz=>?_,fun α aJ=>?_,fun α aJ=>?_⟩
 · obtain⟨α,aJ,rfl⟩:=jp hz;exact⟨α,aJ,c α,(cs α (bq bo aJ) (hM.T cp aJ)).2,rfl⟩
 · exact⟨c α,jo ⟨α,aJ,rfl⟩,fun y hy=>by obtain⟨_,_,hp⟩:=jp hy;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩
 · rw[bw aJ,fV (fun u hu=>Xq.isTransitive bo α aJ hu),m α]
private lemma ZM.al{M:Set Z.{u}}(I:ZM M) {X:Z.{u}}(hX:X∈M) :∃α∈M,α.IsOrdinal∧∃f∈M,Qq f α X∧
 (∀n∈α,∀l∈α,Y f n=Y f l→n=l)∧
 (∀x∈X,∃V∈α,Y f V=x):=by
 let e4:=bZ M (bf X X);have jD:e4∈M:=I.q (I.d hX hX);let j3:=fun R:Z.{u}=>∃S∈bZ M X,R⊆bf S S∧
  (∀a∈S,O a a∉R)∧
  (∀a∈S,∀b∈S,∀c∈S,O a b∈R→O b c∈R→O a c∈R)∧
  (∀a∈S,∀b∈S,O a b∈R∨a=b∨O b a∈R)∧
  (∀T∈bZ M S,T≠∅→∃m∈T,∀y∈T,O y m∉R)
 let cn:=fun R:Z.{u}=>K (fun x=>∃y,O x y∈R∨O y x∈R) X;let cs:=fun R α f:Z.{u}=>
  α.IsOrdinal∧Qq f α (cn R)∧(∀y∈cn R,∃V∈α,O V y∈f)∧(∀n∈α,∀l∈α,n∈l↔O (Y f n) (Y f l)∈R)
 have g0:∀R ab eb a1 bo,cs R ab eb→cs R a1 bo→ab=a1∧eb=bo:=by
  intro R ab eb a1 bo ⟨fn,hf₁,hs₁,hm₁⟩ ⟨fb,hf₂,hs₂,hm₂⟩;have jL:∀V∈ab,V∈a1∧Y eb V=Y bo V:=by
   intro V;refine Qf.induction (C:=fun a=>a∈ab→a∈a1∧Y eb a=Y bo a) V fun a ih a2=>?_
   obtain⟨b,ev,kp⟩:=hs₂ (Y eb a) (aX hf₁ a2);have hQ:Y bo b=Y eb a:=(jG hf₂ ev kp).symm
   have iv:a=b:=by
    rcases cA (bq fn a2) (bq fb ev)with
     aJ|cy|hgt
    · exfalso;have cm:=Xq.isTransitive fb b ev aJ;have ea:=(hm₂ a cm b ev).mp aJ;rw[hQ]at ea
      obtain⟨a',hj,j1⟩:=hs₁ (Y bo a) (aX hf₂ cm);have hJ:=(jG hf₁ hj j1).symm;rw[←hJ]at ea
      have fs:=(hm₁ a' hj a a2).mpr ea;have ⟨_,hsame⟩:=ih a' fs (Xq.isTransitive fn a a2 fs)
      have h6:Y bo a'=Y bo a:=hsame.symm.trans hJ
      have hG:=(hm₂ a' (Xq.isTransitive fb a cm fs) a cm).mp fs;rw[h6]at hG
      exact eo a ((hm₂ a cm a cm).mpr hG)
    · exact cy
    · exfalso;have hH:=Xq.isTransitive fn a a2 hgt;rcases ih b hgt hH with⟨_,ez⟩
      have ea:=(hm₁ b hH a a2).mp hgt;rw[ez,hQ]at ea;exact eo a ((hm₁ a a2 a a2).mpr ea)
   subst b;exact⟨ev,hQ.symm⟩
  have fR:ab⊆a1:=fun V L=>(jL V L).1;have hα:ab=a1:=by
   rcases(dd fn fb).mp fR with cy|aJ
   · exact cy
   · exfalso;obtain⟨V,e,jQ⟩:=hs₁ (Y bo ab) (aX hf₂ aJ);have h1:=(jG hf₁ e jQ).symm
     rw[(jL V e).2]at h1;have ea:=(hm₂ V (fR e) ab aJ).mp e;rw[h1]at ea
     exact eo ab ((hm₂ ab aJ ab aJ).mpr ea)
  subst hα;exact⟨rfl,iF hf₁ hf₂ fun V L=>(jL V L).2⟩
 let e3:∀{m:ℕ},Fin m→Fin m→Fin m→QF m:=fun x R Xv=>
  bu (.mem x Xv) (bG (dm (bU R.succ x.succ 0) (bU R.succ 0 x.succ)))
 let fE:QF 3:=bu (f0 1) (bG (bu (.all (cH (.mem 0 1) (e3 0 2 4))) (bG (bu (eL 0 3 1) (cq 3 (cq 4
  (cH (.mem 1 0) (bG (bG (bu (bU 4 3 1) (bu (bU 4 2 0) (bU 6 1 0))))))))))))
 have jK:∀R∈M,cn R∈M:=by
  intro R eR;refine I.k hX _ ⟨2,e3 0 1 2,![R,X],
   fun i=>by match i with |⟨0,_⟩=>exact eR|⟨1,_⟩=>exact hX,fun x hx=>?_⟩
  have ai:=I.T hX hx;rw[a7,br];refine⟨fun h=>⟨hx,?_⟩,fun⟨_,y,_,h⟩=>⟨y,?_⟩⟩
  · rcases h with⟨y,h1|h2⟩
    · have aj:=(I.a (I.T eR h1)).2;exact⟨y,aj,(cK _ _ _).mpr (Q8 ((bd I 2 1 0 _ ai aj).mpr h1))⟩
    · have aj:=(I.a (I.T eR h2)).1;exact⟨y,aj,(cK _ _ _).mpr (Q9 ((bd I 2 0 1 _ aj ai).mpr h2))⟩
  · rcases(cK _ _ _).mp h with h1|h2
    · exact Q8 ((bd I 2 1 0 _ ai ‹y∈M›).mp h1)
    · exact Q9 ((bd I 2 0 1 _ ‹y∈M› ai).mp h2)
 have aL:∀R∈e4,∀α∈M,fE.Holds M ![R,α,X]↔∃f∈M,cs R α f:=by
  intro R hR α el;have eR:=(jv hR).1;have gR:=jK R eR;rw[a7,gX I.t 1 _ el,br];have hk:∀D∈M,
   (SetFormula.all (cH (.mem 0 1) (e3 0 2 4))).Holds M ![D,R,α,X]↔D=cn R:=by
   intro D hS;constructor
   · intro h;ext x;rw[Qs];constructor
     · intro j7;have ai:=I.T hS j7;have h1:=((bO _ _ _).mp (h x ai)).mp j7
       rcases(a7 _ _ _).mp h1 with⟨en,ep⟩;obtain⟨y,aj,fv⟩:=(br _ _).mp ep;refine⟨en,y,?_⟩
       rcases(cK _ _ _).mp fv with ha|hb
       · exact Q8 ((bd I 3 1 0 _ ai aj).mp ha)
       · exact Q9 ((bd I 3 0 1 _ aj ai).mp hb)
     · rintro⟨en,y,fv⟩;have ai:=I.T hX en
       refine((bO _ _ _).mp (h x ai)).mpr ((a7 _ _ _).mpr ⟨en,(br _ _).mpr ?_⟩);rcases fv with ha|hb
       · have aj:=(I.a (I.T eR ha)).2;exact⟨y,aj,(cK _ _ _).mpr (Q8 ((bd I 3 1 0 _ ai aj).mpr ha))⟩
       · have aj:=(I.a (I.T eR hb)).1;exact⟨y,aj,(cK _ _ _).mpr (Q9 ((bd I 3 0 1 _ aj ai).mpr hb))⟩
   · rintro rfl x ai;rw[bO,a7,br];change x∈cn R↔_;rw[Qs]
     refine W5 fun _=>⟨fun⟨y,fv⟩=>?_,fun⟨y,aj,fv⟩=>⟨y,?_⟩⟩
     · rcases fv with ha|hb
       · have aj:=(I.a (I.T eR ha)).2;exact⟨y,aj,(cK _ _ _).mpr (Q8 ((bd I 3 1 0 _ ai aj).mpr ha))⟩
       · have aj:=(I.a (I.T eR hb)).1;exact⟨y,aj,(cK _ _ _).mpr (Q9 ((bd I 3 0 1 _ aj ai).mpr hb))⟩
     · rcases(cK _ _ _).mp fv with ha|hb
       · exact Q8 ((bd I 3 1 0 _ ai aj).mp ha)
       · exact Q9 ((bd I 3 0 1 _ aj ai).mp hb)
  constructor
  · rintro⟨ho,D,hS,h1⟩;rcases(a7 _ _ _).mp h1 with⟨j2,h2⟩;have kd:D=cn R:=(hk D hS).mp j2;subst D
    obtain⟨f,gF,h3⟩:=(br _ _).mp h2;rcases(a7 _ _ _).mp h3 with⟨kn,hl⟩
    rcases(dz I 0 3 1 _ gF el gR).mp kn with⟨b1,jN⟩;refine⟨f,gF,ho,b1,jN,fun n e l j=>?_⟩
    have bj:=I.T el e;have bi:=I.T el j;rw[b5]at hl;have ka:=hl n bj e
    rw[b5]at ka;have km:=(bO _ _ _).mp (ka l bi j);refine km.trans ⟨fun h=>?_,fun h=>?_⟩
    · obtain⟨u,eh,h⟩:=(br _ _).mp h;obtain⟨v,eg,h⟩:=(br _ _).mp h;rcases(a7 _ _ _).mp h with⟨h1,h⟩
      rcases(a7 _ _ _).mp h with⟨h2,h3⟩;have hu:u=Y f n:=jG b1 e ((bd I 4 3 1 _ bj eh).mp h1)
      have hv:v=Y f l:=jG b1 j ((bd I 4 2 0 _ bi eg).mp h2);rw[←hu,←hv]
      exact(bd I 6 1 0 _ eh eg).mp h3
    · have eh:=I.T gR (aX b1 e);have eg:=I.T gR (aX b1 j)
      exact(br _ _).mpr ⟨_,eh,(br _ _).mpr ⟨_,eg,(a7 _ _ _).mpr
       ⟨(bd I 4 3 1 _ bj eh).mpr (a6 b1 e),(a7 _ _ _).mpr ⟨(bd I 4 2 0 _ bi eg).mpr (a6 b1 j),
        (bd I 6 1 0 _ eh eg).mpr h⟩⟩⟩⟩
  · rintro⟨f,gF,ho,b1,jN,hl⟩;refine⟨ho,cn R,gR,(a7 _ _ _).mpr ⟨(hk _ gR).mpr rfl,
     (br _ _).mpr ⟨f,gF,(a7 _ _ _).mpr ⟨(dz I 0 3 1 _ gF el gR).mpr ⟨b1,jN⟩,?_⟩⟩⟩⟩
    rw[b5];intro n bj e;rw[b5];intro l bi j;rw[bO];refine(hl n e l j).trans ⟨fun h=>?_,fun h=>?_⟩
    · have eh:=I.T gR (aX b1 e);have eg:=I.T gR (aX b1 j)
      exact(br _ _).mpr ⟨_,eh,(br _ _).mpr ⟨_,eg,(a7 _ _ _).mpr
       ⟨(bd I 4 3 1 _ bj eh).mpr (a6 b1 e),(a7 _ _ _).mpr ⟨(bd I 4 2 0 _ bi eg).mpr (a6 b1 j),
        (bd I 6 1 0 _ eh eg).mpr h⟩⟩⟩⟩
    · obtain⟨u,eh,h⟩:=(br _ _).mp h;obtain⟨v,eg,h⟩:=(br _ _).mp h;rcases(a7 _ _ _).mp h with⟨h1,h⟩
      rcases(a7 _ _ _).mp h with⟨h2,h3⟩;have hu:u=Y f n:=jG b1 e ((bd I 4 3 1 _ bj eh).mp h1)
      have hv:v=Y f l:=jG b1 j ((bd I 4 2 0 _ bi eg).mp h2);rw[←hu,←hv]
      exact(bd I 6 1 0 _ eh eg).mp h3
 let _:=j3;obtain⟨B,kc,hB⟩:=I.z.2.2.2.2.2.2.1 1 fE ![X] (V1 hX) e4 jD
  (fun R hR ab hZ a1 hW jP jO=>by
   obtain⟨eb,_,jF⟩:=(aL R hR ab hZ).mp jP;obtain⟨bo,_,jE⟩:=(aL R hR a1 hW).mp jO
   exact(g0 R ab eb a1 bo jF jE).1)
 let Γ:=bD (bD B.sUnion);have ks:∀α∈B,α.IsOrdinal:=by
  intro α hα;obtain⟨_,R,hR,h⟩:=(hB α).mp hα;obtain⟨_,_,hi⟩:=(aL R hR α (I.T kc hα)).mp h;exact hi.1
 have a0:Γ.IsOrdinal:=dg (dg (fx ks));have cp:Γ∈M:=by
  have hs:=I.h kc;have j9:=I.o hs hs;exact I.o j9 j9
 have hn:∀g∈M,Qq g Γ X→¬(∀n∈Γ,∀l∈Γ,Y g n=Y g l→n=l):=by
  intro g kb bn jx;let e2:=U B;let c1:=bD e2;have hF:e2∈Γ:=Y0 (Q9 (Y0 (Q8 rfl)))
  have ci:c1∈Γ:=Y0 (Q8 rfl);let R:=K (fun z=>∃n∈Γ,∃l∈Γ,n∈l∧z=O (Y g n) (Y g l)) (bf X X)
  have eR:R∈M:=by
   let ke:QF 3:=b8 1 (b8 2 (bu (.mem 1 0) (bG (bG (bu (bU 6 3 1) (bu (bU 6 2 0) (cL 4 1 0)))))))
   refine I.k (I.d hX hX) _ ⟨2,ke,![Γ,g],
    fun i=>by match i with |⟨0,_⟩=>exact cp|⟨1,_⟩=>exact kb,fun z hz=>?_⟩
   have j5:=I.T (I.d hX hX) hz;rw[bN];constructor
   · rintro⟨n,e,l,j,aJ,rfl⟩;have fa:=I.T cp e;have e8:=I.T cp j;have cv:=I.T hX (aX bn e)
     have cu:=I.T hX (aX bn j);exact⟨n,fa,e,(bN _ _ _).mpr ⟨l,e8,j,(a7 _ _ _).mpr ⟨aJ,
      (br _ _).mpr ⟨_,cv,(br _ _).mpr ⟨_,cu,(a7 _ _ _).mpr ⟨(bd I 6 3 1 _ fa cv).mpr (a6 bn e),
       (a7 _ _ _).mpr ⟨(bd I 6 2 0 _ e8 cu).mpr (a6 bn j),
        (bR I.t I.z.2.1 4 1 0 _ j5 cv cu).mpr rfl⟩⟩⟩⟩⟩⟩⟩
   · rintro⟨n,fa,e,h⟩;obtain⟨l,e8,j,h⟩:=(bN _ _ _).mp h;rcases(a7 _ _ _).mp h with⟨aJ,h⟩
     obtain⟨i0,cv,h⟩:=(br _ _).mp h;obtain⟨iz,cu,h⟩:=(br _ _).mp h
     rcases(a7 _ _ _).mp h with⟨a2,h⟩;rcases(a7 _ _ _).mp h with⟨cm,kf⟩
     have jT:z=O i0 iz:=(bR I.t I.z.2.1 4 1 0 _ j5 cv cu).mp kf
     have h4:i0=Y g n:=jG bn e ((bd I 6 3 1 _ fa cv).mp a2)
     have h0:iz=Y g l:=jG bn j ((bd I 6 2 0 _ e8 cu).mp cm);rw[jT,h4,h0];exact⟨n,e,l,j,aJ,rfl⟩
  have jy:R∈e4:=ju ⟨eR,fun _ h=>(Xh h).1⟩;have gs:cn R=bt (Y g) Γ:=by
   ext y;rw[Qs,a8];constructor
   · rintro⟨_,w,h|h⟩
     · obtain⟨n,e,_,_,_,hp⟩:=(Xh h).2;exact⟨n,e,(Xj hp).1.symm⟩
     · obtain⟨_,_,l,j,_,hp⟩:=(Xh h).2;exact⟨l,j,(Xj hp).2.symm⟩
   · rintro⟨V,L,rfl⟩;refine⟨aX bn L,?_⟩;by_cases hξ1:V=c1
     · subst hξ1;have aJ:e2∈c1:=Y0 (Q8 rfl);exact⟨Y g e2,Q9 (Xi ⟨js ⟨_,aX bn hF,_,aX bn ci,rfl⟩,
        e2,hF,c1,ci,aJ,rfl⟩)⟩
     · rcases cA (bq a0 L) (bq a0 ci)with
        aJ|cy|hgt
       · exact⟨Y g c1,Q8 (Xi ⟨js ⟨_,aX bn L,_,aX bn ci,rfl⟩,V,L,c1,ci,aJ,rfl⟩)⟩
       · exact YX cy hξ1
       · exact⟨Y g c1,Q9 (Xi ⟨js ⟨_,aX bn ci,_,aX bn L,rfl⟩,c1,ci,V,L,hgt,rfl⟩)⟩
  have jX:cs R Γ g:=by
   refine⟨a0,⟨fun z hz=>?_,bn.2⟩,fun y hy=>?_,fun n e l j=>?_⟩
   · obtain⟨V,L,y,_,rfl⟩:=bn.1 z hz;rw[gs];exact⟨V,L,y,(jG bn L hz).symm▸jq ⟨V,L,rfl⟩,rfl⟩
   · rw[gs]at hy;obtain⟨V,L,rfl⟩:=jr hy;exact⟨V,L,a6 bn L⟩
   · rw[Qs];refine⟨fun aJ=>⟨js ⟨_,aX bn e,_,aX bn j,rfl⟩,n,e,l,j,aJ,rfl⟩,?_⟩
     rintro⟨_,jB,hU,jA,hT,aJ,hp⟩;rcases Xj hp with⟨h1,h2⟩
     rw[jx n e jB hU h1,jx l j jA hT h2];exact aJ
  have jS:Γ∈B:=(hB Γ).mpr ⟨cp,R,jy,(aL R jy Γ cp).mpr ⟨g,kb,jX⟩⟩;have hD:c1∈Γ:=ci
  have hC:Γ⊆e2:=fun z hz=>Xn ⟨Γ,jS,hz⟩;exact eo c1 (Y0 (Q9 (hC hD)))
 let bm:=bZ M X\{∅};have f2:bm∈M:=I.N (I.q hX) (I.x I.g);obtain⟨ch,jZ,hO,hq⟩:=I.S f2
  fun s hs=>Q1.not.mp (Y3 hs).2
 let done:=X;have g1:done∉X:=eo X;let c2:=fun t:Z.{u}=>
  let j4:=K (fun x=>¬ ∃V,O V x∈t) X
  @dite _ (j4=∅) (Q0 _) (fun _=>done) (fun _=>Y ch j4)
 have d1:∀t∈M,K (fun x=>¬ ∃V,O V x∈t) X∈M:=by
  intro t e0;refine I.k hX _ ⟨1,.not (bG (bU 2 0 1)),![t],
   fun i=>by match i with |⟨0,_⟩=>exact e0,fun x hx=>?_⟩
  have ai:=I.T hX hx;change (¬ ∃V,O V x∈t)↔¬(bG (bU 2 0 1)).Holds M ![x,t];refine YS ?_
  rw[br];exact⟨fun⟨V,L⟩=>⟨V,(I.a (I.T e0 L)).1,(bd I 2 0 1 _ (I.a (I.T e0 L)).1 ai).mpr L⟩,
   fun⟨V,ej,L⟩=>⟨V,(bd I 2 0 1 _ ej ai).mp L⟩⟩
 have h5:∀t∈M,c2 t∈M:=by
  intro t e0;classical
  dsimp only[c2];split_ifs with he
  · exact hX
  · have av:K (fun x=>¬ ∃V,O V x∈t) X∈bm:=Y2 ⟨ju ⟨d1 t e0,fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩
    exact I.T hX (Xh (hq _ av)).1
 let er:QF 4:=bG (bu (.all (cH (.mem 0 1) (bu (.mem 0 4) (.not (bG (bU 3 0 1))))))
  (dm (bu (dS 0) (.eq 2 3)) (bu (.not (dS 0)) (bU 4 0 2))))
 suffices hstepRep:∀t∈M,∀y∈M,er.Holds M (W9 t (W9 y ![X,ch]))↔y=c2 t by
  obtain⟨F,ht,hL,d2,ew⟩:=I.X cp a0 c2 h5
   ⟨2,er,![X,ch],fun i=>by match i with |⟨0,_⟩=>exact hX|⟨1,_⟩=>exact jZ,hstepRep⟩
  have df:∀α∈Γ,∀x∈X,x∈K (fun x=>¬ ∃V,O V x∈be F α) X↔∀V∈α,Y F V≠x:=by
   intro α hα x hx;rw[Qs];refine(YY hx).trans ⟨fun h V L cy=>h ⟨V,bJ.mpr ?_⟩,fun h ⟨V,L⟩=>?_⟩
   · obtain⟨w,hw,_⟩:=d2 V (Xq.isTransitive a0 α hα L);have kr:Qq F Γ (YW done X):=⟨fun z hz=>by
      obtain⟨η,ee,v,_,rfl⟩:=hL z hz
      exact⟨η,ee,v,by
       obtain⟨_,kj,j8⟩:=d2 η ee
       have hv:v=Y F η:=(j8 v hz).trans (j8 _ (by
        classical
        have ep:∃c,O η c∈F:=⟨_,kj⟩;change O η (dite _ _ _)∈F;rw[W0 ep];exact Q2 ep)).symm
       rw[hv,ew η ee];classical dsimp only[c2];split_ifs with he
       · exact Y0 (Q8 rfl)
       · have av:K (fun x=>¬ ∃V,O V x∈be F η) X∈bm:=Y2 ⟨ju ⟨d1 _ (I.p ht (I.T cp ee)),
          fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩
         exact Y0 (Q9 (Xh (hq _ av)).1),rfl⟩,d2⟩
     rw[←cy];exact⟨a6 kr (Xq.isTransitive a0 α hα L),V,L,_,rfl⟩
   · rcases bJ.mp L with⟨i1,kt,hd,y',hp⟩;rcases Xj hp with⟨rfl,rfl⟩
     have b2:=Xq.isTransitive a0 α hα hd;have ep:∃c,O V c∈F:=⟨x,i1⟩;have hP:O V (Y F V)∈F:=by
      classical change O V (dite _ _ _)∈F;rw[W0 ep];exact Q2 ep
     exact h V hd ((d2 V b2).unique hP i1)
  have aF:Qq F Γ (YW done X):=⟨fun z hz=>by
   obtain⟨η,ee,v,_,rfl⟩:=hL z hz;have ep:∃c,O η c∈F:=⟨v,hz⟩;have hP:O η (Y F η)∈F:=by
    classical change O η (dite _ _ _)∈F;rw[W0 ep];exact Q2 ep
   have hv:v=Y F η:=(d2 η ee).unique hz hP;refine⟨η,ee,v,?_,rfl⟩
   rw[hv,ew η ee];classical dsimp only[c2];split_ifs with he
   · exact Y0 (Q8 rfl)
   · have av:K (fun x=>¬ ∃V,O V x∈be F η) X∈bm:=Y2 ⟨ju ⟨d1 _ (I.p ht (I.T cp ee)),
      fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩
     exact Y0 (Q9 (Xh (hq _ av)).1),d2⟩
  have jY:∃hE∈Γ,Y F hE=done:=by
   by_contra gv;have kq:Qq F Γ X:=⟨fun z hz=>by
    obtain⟨η,ee,v,hv,rfl⟩:=aF.1 z hz;have jW:=jG aF ee hz;rcases Y1 hv with rfl|kk
    · exact Q7 (gv ⟨η,ee,jW.symm⟩)
    · exact⟨η,ee,v,kk,rfl⟩,d2⟩
   refine hn F ht kq fun n e l j cy=>?_
   have hg:∀a∈Γ,∀b∈Γ,a∈b→Y F a≠Y F b:=by
    intro a _ b hb iv
    have ez:=ew b hb;classical dsimp only[c2]at ez
    split_ifs at ez with he
    · exact Q7 (gv ⟨b,hb,ez⟩)
    · have av:K (fun x=>¬ ∃V,O V x∈be F b) X∈bm:=Y2 ⟨ju ⟨d1 _ (I.p ht (I.T cp hb)),
       fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩
      have gu:=ez.symm▸hq _ av;exact((df b hb _ (Xh gu).1).mp gu) a iv
   rcases cA (bq a0 e) (bq a0 j)with
    aJ|h|hgt
   · exact YX cy (hg n e l j aJ)
   · exact h
   · exact YX cy.symm (hg l j n e hgt)
  rcases jY with⟨hE,e1,hA⟩;obtain⟨α,hN,⟨dv,jR⟩,hf⟩:=fq (P:=fun a=>a∈Γ∧Y F a=done) (bq a0 e1) ⟨e1,hA⟩
  have el:=I.T cp dv;let f:=be F α;have gF:f∈M:=I.p ht el;have b1:Qq f α X:=by
   refine⟨fun z hz=>?_,fun V L=>?_⟩
   · rcases bJ.mp hz with⟨kg,V,L,y,rfl⟩;have b2:=Xq.isTransitive a0 α dv L;have hy:=jG aF b2 kg
     rcases Y1 (hy▸aX aF b2)with kh|ki
     · exact Q7 (hf V L ⟨b2,hy.symm.trans kh⟩)
     · exact⟨V,L,y,ki,rfl⟩
   · have b2:=Xq.isTransitive a0 α dv L;exact⟨Y F V,bJ.mpr ⟨a6 aF b2,V,L,_,rfl⟩,
      fun y hy=>jG aF b2 (bJ.mp hy).1⟩
  have g2:∀V∈α,Y f V=Y F V:=fun V L=>(jG b1 L (bJ.mpr
   ⟨a6 aF (Xq.isTransitive a0 α dv L),V,L,_,rfl⟩)).symm
  refine⟨α,el,hN,f,gF,b1,fun n e l j cy=>?_,fun x hx=>?_⟩
  · rw[g2 n e,g2 l j]at cy;have hh:∀a∈α,∀b∈α,a∈b→Y F a≠Y F b:=by
     intro a _ b hb iv;have hm:=Xq.isTransitive a0 α dv hb
     have ez:=ew b hm;classical dsimp only[c2]at ez
     split_ifs at ez with he
     · exact Q7 (hf b hb ⟨hm,ez⟩)
     · have av:K (fun x=>¬ ∃V,O V x∈be F b) X∈bm:=Y2 ⟨ju ⟨d1 _ (I.p ht (I.T cp hm)),
        fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩
       have gu:=ez.symm▸hq _ av;exact((df b hm _ (Xh gu).1).mp gu) a iv
    rcases cA (bq hN e) (bq hN j)with
     aJ|h|hgt
    · exact YX cy (hh n e l j aJ)
    · exact h
    · exact YX cy.symm (hh l j n e hgt)
  · have jM:=ew α dv;classical dsimp only[c2]at jM
    split_ifs at jM with he
    · by_contra gv;have jV:x∈K (fun x=>¬ ∃V,O V x∈be F α) X:=
       (df α dv x hx).mpr fun V L cy=>gv ⟨V,L,(g2 V L).trans cy⟩
      exact Qe x (he▸jV)
    · exfalso;have av:K (fun x=>¬ ∃V,O V x∈be F α) X∈bm:=Y2 ⟨ju
       ⟨d1 _ gF,fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩
      have en:=(Xh (hq _ av)).1;rw[←jM,jR]at en;exact g1 en
 intro t e0 y aj;let ei:=K (fun x=>¬ ∃V,O V x∈t) X;have cx:=d1 t e0;have f1:∀r∈M,
  (SetFormula.all (cH (.mem 0 1) (bu (.mem 0 4) (.not (bG (bU 3 0 1)))))).Holds M ![r,t,y,X,ch]↔
  r=ei:=by
  intro r hc;constructor
  · intro h;ext x;rw[Qs];constructor
    · intro j6;have ai:=I.T hc j6;rcases(a7 _ _ _).mp (((bO _ _ _).mp (h x ai)).mp j6)with⟨en,gv⟩
      refine⟨en,fun⟨V,L⟩=>gv ((br _ _).mpr ?_)⟩;have ej:=(I.a (I.T e0 L)).1
      exact⟨V,ej,(bd I 3 0 1 _ ej ai).mpr L⟩
    · rintro⟨en,gv⟩;have ai:=I.T hX en
      refine((bO _ _ _).mp (h x ai)).mpr ((a7 _ _ _).mpr ⟨en,fun ep=>?_⟩)
      obtain⟨V,ej,L⟩:=(br _ _).mp ep;exact gv ⟨V,(bd I 3 0 1 _ ej ai).mp L⟩
  · rintro rfl x ai;rw[bO,a7];change x∈ei↔_;rw[Qs];refine W5 fun _=>YS ?_
    rw[br];exact⟨fun⟨V,L⟩=>⟨V,(I.a (I.T e0 L)).1,(bd I 3 0 1 _ (I.a (I.T e0 L)).1 ai).mpr L⟩,
     fun⟨V,ej,L⟩=>⟨V,(bd I 3 0 1 _ ej ai).mp L⟩⟩
 dsimp only[er];rw[br]
 classical dsimp only[c2]
 constructor
 · rintro⟨r,hc,h⟩;rcases(a7 _ _ _).mp h with⟨hr,fv⟩;have:=(f1 r hc).mp hr;subst r
   rcases(cK _ _ _).mp fv with h1|h2
   · rcases(a7 _ _ _).mp h1 with⟨he,jU⟩;have ko:ei=∅:=(dJ I.t 0 _ hc).mp he;rw[W0 ko];exact jU
   · rcases(a7 _ _ _).mp h2 with⟨kl,j0⟩;have jw:ei≠∅:=fun he=>kl ((dJ I.t 0 _ hc).mpr he);rw[W1 jw]
     have av:ei∈bm:=Y2 ⟨ju ⟨hc,fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) jw⟩
     exact jG hO av ((bd I 4 0 2 _ hc aj).mp j0)
 · rintro rfl;refine⟨ei,cx,(a7 _ _ _).mpr ⟨(f1 ei cx).mpr rfl,(cK _ _ _).mpr ?_⟩⟩;split_ifs with he
   · exact Q8 ((a7 _ _ _).mpr ⟨(dJ I.t 0 _ cx).mpr he,rfl⟩)
   · have av:ei∈bm:=Y2 ⟨ju ⟨cx,fun _ h=>(Xh h).1⟩,fun h=>YX (Q1.mp h) he⟩;exact Q9 ((a7 _ _ _).mpr
      ⟨fun h=>he ((dJ I.t 0 _ cx).mp h),(bd I 4 0 2 _ cx (I.T (I.h f2) (aX hO av))).mpr (a6 hO av)⟩)
private noncomputable def a9(M:Set Z.{u}):Z.{u}:=@dite _ (∃W∈M,∀a,a∈W↔a∈M∧a.IsOrdinal∧QC M a)
 (Q0 _) (fun h=>Q3 h) (fun _=>∅)
private lemma ZM.aG{M:Set Z.{u}}(d:ZM M) :∃W∈M,∀x,x∈W↔x∈M∧x.IsOrdinal∧QC M x:=by
 let pw:=bZ M Q;have ab:pw∈M:=d.q d.b;have l:¬QC M pw:=by
  rintro(he|⟨f,V,e,P⟩)
  · have h0:(∅:Z.{u})∈pw:=ju ⟨d.g,fun _ h=>(Qe _ h).elim⟩;rw[he]at h0;exact Qe ∅ h0
  ·
   let D:=K (fun n=>n∉Y f n) Q;have bi:D∈M:=by
    refine d.k d.b _ ⟨1,.not (bG (bu (bU 2 1 0) (.mem 1 0))),![f],
     fun i=>by match i with |⟨0,_⟩=>exact V,fun n hn=>?_⟩
    have aj:=d.t _ d.b n hn;change (n∉Y f n)↔¬(bG _).Holds M _;refine YS ?_;rw[br];constructor
    · intro h;have w:=(jv (aX e hn)).1;exact⟨Y f n,w,(a7 _ _ _).mpr
       ⟨(bd d 2 1 0 _ aj w).mpr (a6 e hn),h⟩⟩
    · rintro⟨s,w,h⟩;rcases(a7 _ _ _).mp h with⟨aF,bm⟩;rwa[←jG e hn ((bd d 2 1 0 _ aj w).mp aF)]
   obtain⟨n,hn,aJ⟩:=P D (ju ⟨bi,fun _ h=>(Xh h).1⟩);have a1:=jG e hn aJ;have o:n∈D↔n∉D:=by
    conv_lhs=>rw[Qs]
    rw[YY hn,←a1]
   exact(fun p=>o.mp p p) (o.mpr fun p=>o.mp p p)
 obtain⟨Γ,j,L,f,V,e,_,P⟩:=d.al ab;have a:¬QC M Γ:=fun hC=>l (d.E hC V e fun y hy=>by
  obtain⟨ξ,ai,rfl⟩:=P y hy;exact⟨ξ,ai,a6 e ai⟩)
 let W:=K (fun x=>QC M x) Γ;have a2:W∈M:=d.k j _
  ⟨1,f3 1 0,![Q],fun i=>by match i with |⟨0,_⟩=>exact d.b,
   fun x av=>(gY d 1 0 ![x,Q] rfl (d.T j av)).symm⟩
 refine⟨W,a2,fun x=>?_⟩;rw[Qs];constructor
 · rintro⟨m,c⟩;exact⟨d.T j m,bq L m,c⟩
 · rintro⟨bj,I,c⟩;refine⟨?_,c⟩;rcases cA I L with aL|rfl|a0
   · exact aL
   · exact Q7 (a c)
   · exact Q7 (a (d.H j (fun z hz=>Xq.isTransitive I Γ a0 hz) c))
private lemma ZM.c{M:Set Z.{u}}(e:ZM M){b:Z.{u}} :b∈a9 M↔b∈M∧b.IsOrdinal∧QC M b:=by
 classical
 have a:=e.aG;have d:a9 M=Q3 a:=W0 a;rw[d];exact(Q2 a).2 b
private lemma ZM.j{M:Set Z.{u}}(c:ZM M):a9 M∈M:=by
 classical
 have a:=c.aG;have b:a9 M=Q3 a:=W0 a;rw[b];exact(Q2 a).1
private lemma ZM.n{M:Set Z.{u}}(h:ZM M) :(a9 M).IsOrdinal:=by
 refine⟨fun α i m d=>?_,fun k j l=>?_⟩
 · rcases h.c.mp i with⟨f,b,g⟩;have a:=h.T f d;have e:=bq b d;exact h.c.mpr ⟨a,e,
    h.H a (fun z o=>Xq.isTransitive b m d o) g⟩
 · exact(h.c.mp l).2.1.isTransitive _ j k
private lemma ZM.af{M:Set Z.{u}}(a:ZM M) :¬QC M (a9 M):=fun b=>eo (a9 M) (a.c.mpr ⟨a.j,a.n,b⟩)
private lemma ZM.B{M:Set Z.{u}}(e:ZM M) {d:Z.{u}}(s:d∈a9 M):bD d∈a9 M:=by
 rcases e.c.mp s with⟨a,l,m⟩;have w:=e.o a a;refine e.c.mpr ⟨w,dg l,?_⟩;have f:QC M ({d}:Z.{u}):=by
  refine Q9 ⟨aV Q (fun _=>d),?_,bA fun _ _=>Y6 rfl,fun y V=>⟨∅,QZ,Q1.mp V▸jo ⟨∅,QZ,rfl⟩⟩⟩
  exact e.C e.b (e.x a) (fun _=>d) (fun _ _=>Y6 rfl)
   ⟨1,.eq 1 2,![d],fun i=>by match i with |⟨0,_⟩=>exact a,fun _ _ _ _=>Yu⟩
 have L:bD d=({({d}:Z.{u}),d}:Z.{u}).sUnion:=by ext z;simp[bD]
 rw[L];refine e.P (e.y (e.x a) a) ?_ ?_
 · let g:=fun n:Z.{u}=>@dite _ (n=∅) (Q0 _) (fun _=>{d}) (fun _=>d)
   have j:∀n∈Q,g n∈({({d}:Z.{u}),d}:Z.{u}):=fun n _=>by
    classical dsimp only[g];split_ifs <;> simp
   refine Q9 ⟨aV Q g,?_,bA j,fun y V=>?_⟩
   · let q:QF 4:=dm (bu (dS 0) (.eq 1 2)) (bu (.not (dS 0)) (.eq 1 3))
     refine e.C e.b (e.y (e.x a) a) g j ⟨2,q,![{d},d],
      fun i=>by match i with |⟨0,_⟩=>exact e.x a|⟨1,_⟩=>exact a,
      fun n hn y _=>?_⟩
     have I:=e.t _ e.b n hn;have k:=dJ e.t 0 (W9 n (W9 y ![{d},d])) I;rw[cK,a7,a7,k]
     classical dsimp only[g];split_ifs with p
     · exact⟨fun h=>h.elim XH (fun h2=>Q7 (h2.1 (k.mpr p))),fun h=>Q8 ⟨p,h⟩⟩
     · exact⟨fun h=>h.elim (fun h1=>YX h1.1 p) XH,fun h=>Q9 ⟨fun h1=>p (k.mp h1),h⟩⟩
   · rcases(by simpa using V:y={d}∨y=d)with rfl|rfl
     · refine⟨∅,QZ,jo ⟨∅,QZ,?_⟩⟩
       classical dsimp only[g];rw[W0 rfl]
     · refine⟨aS 1,bc 1,jo ⟨_,bc 1,?_⟩⟩
       classical dsimp only[g]
       rw[W1 (fun h=>by have:=@dy 1 0 h;omega)]
 · intro x hx;rcases(by simpa using hx:x={d}∨x=d)with rfl|rfl
   · exact f
   · exact m
private lemma ZM.ae{M:Set Z.{u}}(e:ZM M) {S:Z.{u}}(d:S∈M)(a:S⊆a9 M)(f:QC M S) :S.sUnion∈a9 M:=
 e.c.mpr ⟨e.h d,fx fun _ b=>(e.c.mp (a b)).2.1,e.P d f fun _ b=>(e.c.mp (a b)).2.2⟩
private lemma ZM.ao{M:Set Z.{u}}(m:ZM M) {I C f:Z.{u}}(p:I∈M)(aF:¬QC M I)
 (w:C∈M)(aJ:QC M C)(L:f∈M)(j:Qq f I C) :
 ∃c∈C,K (fun x=>Y f x=c) I∈M∧¬QC M (K (fun x=>Y f x=c) I):=by
 have n:∀c∈C,K (fun x=>Y f x=c) I∈M:=by
  intro c g;have e:=m.T w g;refine m.k p _ ⟨2,bU 1 0 2,![f,c],
   fun i=>by match i with |⟨0,_⟩=>exact L|⟨1,_⟩=>exact e,
   fun x P=>?_⟩
  exact⟨fun h=>(bd m 1 0 2 _ (m.T p P) e).mpr ((a4 j P).mpr h.symm),fun h=>(jG j P
   ((bd m 1 0 2 _ (m.T p P) e).mp h)).symm⟩
 by_contra av;let l:=fun c:Z.{u}=>K (fun x=>Y f x=c) I;have y:aV C l∈M:=by
  let ab:QF 4:=.all (cH (.mem 0 2) (bu (.mem 0 3) (bU 4 0 1)));refine m.aa w l n
   ⟨2,ab,![I,f],fun i=>by match i with |⟨0,_⟩=>exact p|⟨1,_⟩=>exact L,fun c g s aj=>?_⟩
  have e:=m.T w g;constructor
  · intro h;ext x;rw[Qs];constructor
    · intro o;have d:=m.T aj o;rcases(a7 _ _ _).mp (((bO _ _ _).mp (h x d)).mp o)with⟨a,ai⟩
      exact⟨a,(jG j a ((bd m 4 0 1 _ d e).mp ai)).symm⟩
    · rintro⟨a,rfl⟩;have d:=m.T p a;exact((bO _ _ _).mp (h x d)).mpr ((a7 _ _ _).mpr
       ⟨a,(bd m 4 0 1 _ d e).mpr (a6 j a)⟩)
  · rintro rfl x d;rw[bO,a7];change x∈l c↔_;rw[Qs];refine W5 fun a=>
     ⟨fun h=>(bd m 4 0 1 _ d e).mpr ((a4 j a).mpr h.symm),fun h=>(jG j a
      ((bd m 4 0 1 _ d e).mp h)).symm⟩
 have q:I=(bt (Y (aV C l)) C).sUnion:=by
  ext x;rw[Qg];constructor
  · intro a;have g:=aX j a;exact⟨l (Y f x),jq ⟨_,g,bw g⟩,Xi ⟨a,rfl⟩⟩
  · rintro⟨s,hs,o⟩;obtain⟨c,g,rfl⟩:=jr hs;rw[bw g]at o;exact(Xh o).1
 apply aF;rw[q]
 refine m.V w aJ y
  (fun z hz=>by obtain⟨c,g,rfl⟩:=jp hz;exact⟨c,g,l c,rfl⟩)
  (fun c g=>⟨l c,jo ⟨c,g,rfl⟩,
   fun b hb=>by obtain⟨_,_,hp⟩:=jp hb;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩)
  fun c g=>?_
 rw[bw g];exact Q4 fun hU=>av ⟨c,g,n c g,hU⟩
private noncomputable def dW(M:Set Z.{u})(t:Z.{u}):Z.{u}:=(K (fun p=>∃a v:Z.{u},O a v∈t∧p=bZ M v)
 (bZ M (bZ M t.sUnion.sUnion.sUnion))).sUnion
private lemma ff{M:Set Z.{u}}(l:ZM M){t:Z.{u}}(k:t∈M) {y:Z.{u}} :
 y∈dW M t↔y∈M∧∃c v:Z.{u},O c v∈t∧y⊆v:=by
 unfold dW;rw[Qg];constructor
 · rintro⟨p,o,g⟩;obtain⟨c,v,b,rfl⟩:=(Xh o).2;rcases jv g with⟨e,d⟩;exact⟨e,c,v,b,d⟩
 · rintro⟨e,c,v,b,d⟩;have j:=(l.a (l.T k b)).2;have f:bZ M v∈bZ M (bZ M t.sUnion.sUnion.sUnion):=by
    refine ju ⟨l.q j,fun w m=>?_⟩;rcases jv m with⟨i,h⟩;refine ju ⟨i,fun u n=>Xn ⟨v,
     Xn ⟨{c,v},Xn ⟨O c v,b,
      by change {c,v}∈({{c},{c,v}}:Z.{u});simp⟩,by simp⟩,h n⟩⟩
   exact⟨bZ M v,Xi ⟨f,c,v,b,rfl⟩,ju ⟨e,d⟩⟩
private def fY:QF 2:=.all (cH (.mem 0 2) (bG (bG (bu (bU 3 1 0) (dA 2 0)))))
private lemma fT{M:Set Z.{u}}(g:ZM M){t w:Z.{u}} (i:t∈M)(l:w∈M) :fY.Holds M ![t,w]↔w=dW M t:=by
 constructor
 · intro h;ext y;rw[ff g i];constructor
   · intro k;have e:=g.T l k;obtain⟨j,c,n⟩:=(br _ _).mp (((bO _ _ _).mp (h y e)).mp k)
     obtain⟨v,f,m⟩:=(br _ _).mp n;rcases(a7 _ _ _).mp m with⟨b,d⟩
     exact⟨e,j,v,(bd g 3 1 0 _ c f).mp b,(dt g.t 2 0 _ e).mp d⟩
   · rintro⟨e,j,v,b,d⟩;rcases g.a (g.T i b)with⟨c,f⟩
     exact((bO _ _ _).mp (h y e)).mpr ((br _ _).mpr ⟨j,c,(br _ _).mpr ⟨v,f,(a7 _ _ _).mpr
      ⟨(bd g 3 1 0 _ c f).mpr b,(dt g.t 2 0 _ e).mpr d⟩⟩⟩)
 · rintro rfl y e;rw[bO,br];change y∈dW M t↔_;rw[ff g i,YY e];constructor
   · rintro⟨j,v,b,d⟩;rcases g.a (g.T i b)with⟨c,f⟩;exact⟨j,c,(br _ _).mpr ⟨v,f,(a7 _ _ _).mpr
      ⟨(bd g 3 1 0 _ c f).mpr b,(dt g.t 2 0 _ e).mpr d⟩⟩⟩
   · rintro⟨j,c,n⟩;obtain⟨v,f,m⟩:=(br _ _).mp n;rcases(a7 _ _ _).mp m with⟨b,d⟩
     exact⟨j,v,(bd g 3 1 0 _ c f).mp b,(dt g.t 2 0 _ e).mp d⟩
private lemma ZM.an{M:Set Z.{u}}(b:ZM M){t:Z.{u}} (l:t∈M):dW M t∈M:=by
 have w:=b.q (b.q (b.h (b.h (b.h l))));refine b.h (b.k w _
  ⟨1,bG (bG (bu (bU 3 1 0) (.all (cH (.mem 0 3) (dA 0 1))))),![t],
   fun i=>by match i with |⟨0,_⟩=>exact l,fun p s=>?_⟩)
 have m:=(jv s).1;rw[br];constructor
 · rintro⟨n,v,c,rfl⟩;rcases b.a (b.T l c)with⟨d,g⟩;refine⟨n,d,(br _ _).mpr ⟨v,g,(a7 _ _ _).mpr
    ⟨(bd b 3 1 0 _ d g).mpr c,fun z e=>?_⟩⟩⟩
   exact(bO _ _ _).mpr ⟨fun o=>(dt b.t 0 1 _ e).mpr (jv o).2,fun o=>ju ⟨e,(dt b.t 0 1 _ e).mp o⟩⟩
 · rintro⟨n,d,y⟩;obtain⟨v,g,x⟩:=(br _ _).mp y;rcases(a7 _ _ _).mp x with⟨c,j⟩
   refine⟨n,v,(bd b 3 1 0 _ d g).mp c,Qx fun z=>?_⟩;rw[bv]
   exact⟨fun f=>⟨b.T m f,(dt b.t 0 1 _ (b.T m f)).mp (((bO _ _ _).mp (j z (b.T m f))).mp f)⟩,
    fun⟨e,hzv⟩=>((bO _ _ _).mp (j z e)).mpr ((dt b.t 0 1 _ e).mpr hzv)⟩
private noncomputable def bB:(Set Z.{u})→Z.{u}→Z.{u}:=fun M=>Qf.fix fun b rec=>K (fun y=>y∈M∧∃a∈b,y⊆
 @dite _ (a∈b) (Q0 _) (fun h=>rec a h) (fun _=>∅))
 (dW M (aV b fun a=>@dite _ (a∈b) (Q0 _) (fun h=>rec a h) (fun _=>∅)))
private lemma cQ(M:Set Z.{u})(I:ZM M)(x:Z.{u}) (m:x.IsOrdinal)(n:x∈M) :
 bB M x∈M∧(∀y,y∈bB M x↔y∈M∧∃a∈x,y⊆bB M a):=by
 obtain⟨F,aF,_,f,q⟩:=I.X (I.o n n) (dg m) (dW M) (fun t ht=>I.an ht)
  ⟨0,fY,![],fun i=>Fin.elim0 i,fun t a0 y L=>fT I a0 L⟩
 have h:∀γ∈bD x,Y F γ=bB M γ∧Y F γ∈M:=by
  intro γ;refine Qf.induction (C:=fun g=>g∈bD x→Y F g=bB M g∧Y F g∈M) γ fun g ih hg=>?_
  have bi:=I.T (I.o n n) hg;have a2:=bq (dg m) hg;have V:=I.p aF bi
  have ab:Y F g∈M:=(q g hg).symm▸I.an V;have ai:Y F g=bB M g:=by
   rw[q g hg];have a1:be F g=aV g (fun a=>@dite _ (a∈g) (Q0 _) (fun _=>bB M a) (fun _=>∅)):=by
    ext z;rw[bJ,a3];constructor
    · rintro⟨aj,a,d,v,rfl⟩;have b:=Xq.isTransitive (dg m) g hg d;have e:∃c,O a c∈F:=⟨v,aj⟩
      have k:O a (Y F a)∈F:=by
       classical change O a (dite _ _ _)∈F;rw[W0 e];exact Q2 e
      have hv:v=bB M a:=((f a b).unique aj k).trans (ih a d b).1
      exact⟨a,d,by classical rw[W0 d,hv]⟩
    · rintro⟨a,d,rfl⟩;have b:=Xq.isTransitive (dg m) g hg d
      classical rw[W0 d,←(ih a d b).1]
      obtain⟨w,hw,hu⟩:=f a b;have e:∃c,O a c∈F:=⟨w,hw⟩;have k:O a (Y F a)∈F:=by
       classical change O a (dite _ _ _)∈F;rw[W0 e];exact Q2 e
      exact⟨k,a,d,_,rfl⟩
   have aL:bB M g=K (fun y=>y∈M∧∃a∈g,y⊆@dite _ (a∈g) (Q0 _) (fun _=>bB M a) (fun _=>∅))
    (dW M (aV g fun a=>@dite _ (a∈g) (Q0 _) (fun _=>bB M a) (fun _=>∅))):=by
    unfold bB;exact Xd _ _ g
   rw[aL,←a1];ext y;rw[Qs,ff I V];constructor
   · intro⟨L,a,v,hβv,hyv⟩;rcases bJ.mp hβv with⟨l,aJ,j,_,hp⟩;rcases Xj hp with⟨rfl,_⟩
     have b:=Xq.isTransitive (dg m) g hg j;have e:∃c,O a c∈F:=⟨v,l⟩;have k:O a (Y F a)∈F:=by
      classical change O a (dite _ _ _)∈F;rw[W0 e];exact Q2 e
     have hv:v=bB M a:=((f a b).unique l k).trans (ih a j b).1;refine⟨⟨L,a,v,hβv,hyv⟩,L,a,j,?_⟩
     classical rw[W0 j];exact hv▸hyv
   · exact And.left
  let _:=a2;exact⟨ai,ab⟩
 have P:x∈bD x:=Y0 (Q8 rfl);rcases h x P with⟨av,hm⟩;refine⟨av▸hm,fun y=>?_⟩
 rw[←av,q x P,ff I (I.p aF n)];refine W5 fun _=>⟨fun⟨a,v,hβv,hyv⟩=>?_,fun⟨a,hβ,hyv⟩=>?_⟩
 · rcases bJ.mp hβv with⟨l,aJ,s,_,hp⟩;rcases Xj hp with⟨rfl,_⟩;have b:a∈bD x:=Y0 (Q9 s)
   have e:∃c,O a c∈F:=⟨v,l⟩;have k:O a (Y F a)∈F:=by
    classical change O a (dite _ _ _)∈F;rw[W0 e];exact Q2 e
   have hv:=((f a b).unique l k).trans (h a b).1;exact⟨a,s,hv▸hyv⟩
 · have b:a∈bD x:=Y0 (Q9 hβ);obtain⟨w,hw,_⟩:=f a b;have e:∃c,O a c∈F:=⟨w,hw⟩
   have k:O a (Y F a)∈F:=by
    classical change O a (dite _ _ _)∈F;rw[W0 e];exact Q2 e
   exact⟨a,Y F a,bJ.mpr ⟨k,a,hβ,_,rfl⟩,(h a b).1.symm▸hyv⟩
private def fD:QF 2:=bu (f0 0) (bG (bu (.all (cH (.mem 0 1) (dm (.eq 0 2) (.mem 0 2)))) (bG
 (bu (fF 0 1) (bu (cq 1 (.all (.imp (bU 2 1 0) (bG (bu (fZ 0 3 2)
  (cO (fun i=>by match i with |⟨0,_⟩=>exact 0|⟨1,_⟩=>exact 1) fY))))))
  (bU 0 2 3))))))
private lemma fj{M:Set Z.{u}}(k:ZM M){I V:Z.{u}} (m:I∈M)(b2:V∈M) :
 fD.Holds M ![I,V]↔I.IsOrdinal∧V=bB M I:=by
 rw[fD,a7,gX k.t 0 _ m,br];have L:∀s∈M,
  (SetFormula.all (cH (.mem 0 1) (dm (.eq 0 2) (.mem 0 2)))).Holds M ![s,I,V]↔s=bD I:=by
  intro s cs;exact⟨fun h=>Qx fun z=>⟨fun hz=>Y0 (((cK _ _ _).mp
   (((bO _ _ _).mp (h z (k.T cs hz))).mp hz))),
   fun hz=>((bO _ _ _).mp (h z ((Y1 hz).elim (fun h1=>h1▸m) (k.T m)))).mpr
    ((cK _ _ _).mpr (Y1 hz))⟩,
   fun h z _=>by subst h;rw[bO,cK];exact Qn⟩
 constructor
 · rintro⟨d,sα,b,h1⟩;rcases(a7 _ _ _).mp h1 with⟨bj,h2⟩;have ch:sα=bD I:=(L sα b).mp bj;subst sα
   obtain⟨F,P,h3⟩:=(br _ _).mp h2;rcases(a7 _ _ _).mp h3 with⟨a0,h4⟩
   rcases(a7 _ _ _).mp h4 with⟨ab,bo⟩;rcases(fU k 0 1 _ P b).mp a0 with⟨_,n⟩
   have a1:∀γ∈bD I,∀w,O γ w∈F→w=bB M γ:=by
    intro γ;refine Qf.induction (C:=fun g=>g∈bD I→∀w,O g w∈F→w=bB M g) γ fun g ih hg w aF=>?_
    have q:=k.T b hg;have a2:=bq (dg d) hg;have av:=(k.a (k.T P aF)).2;rw[b5]at ab
    obtain⟨r,ai,cu⟩:=(br _ _).mp (ab g q hg w av ((bd k 2 1 0 _ q av).mpr aF))
    rcases(a7 _ _ _).mp cu with⟨bm,b1⟩;have ci:r=be F g:=(fz k 0 3 2 _ ai P q).mp bm;subst r
    rw[cB]at b1
    have bi:=(fT k ai av).mp (by
     convert b1 using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)
    rw[bi];ext y;rw[ff k ai,(cQ M k g a2 q).2]
    refine W5 fun _=>⟨fun⟨β,v,hβv,hyv⟩=>?_,fun⟨β,hβg,hyv⟩=>?_⟩
    · rcases bJ.mp hβv with⟨f,cm,e,_,hp⟩;rcases Xj hp with⟨rfl,_⟩
      have hv:=ih β e (Xq.isTransitive (dg d) g hg e) v f;exact⟨β,e,hv▸hyv⟩
    · have l:=Xq.isTransitive (dg d) g hg hβg;obtain⟨v,f,_⟩:=n β l
      exact⟨β,v,bJ.mpr ⟨f,β,hβg,v,rfl⟩,(ih β hβg l v f).symm▸hyv⟩
   exact⟨d,a1 I (Y0 (Q8 rfl)) V ((bd k 0 2 3 _ m b2).mp bo)⟩
 · rintro⟨d,rfl⟩;have b:=k.o m m;obtain⟨F,P,bn,n,ab⟩:=k.X b (dg d) (dW M) (fun t ht=>k.an ht)
    ⟨0,fY,![],fun i=>Fin.elim0 i,fun t cp y cn=>fT k cp cn⟩
   have a1:∀γ∈bD I,Y F γ=bB M γ:=by
    intro γ;refine Qf.induction (C:=fun g=>g∈bD I→Y F g=bB M g) γ fun g ih hg=>?_
    have q:=k.T b hg;have a2:=bq (dg d) hg;rw[ab g hg];ext y;rw[ff k (k.p P q),(cQ M k g a2 q).2]
    refine W5 fun _=>⟨fun⟨β,v,hβv,hyv⟩=>?_,fun⟨β,hβg,hyv⟩=>?_⟩
    · rcases bJ.mp hβv with⟨f,cm,e,_,hp⟩;rcases Xj hp with⟨rfl,_⟩
      have l:=Xq.isTransitive (dg d) g hg e;have x:∃c,O β c∈F:=⟨v,f⟩;have aj:O β (Y F β)∈F:=by
       classical change O β (dite _ _ _)∈F;rw[W0 x];exact Q2 x
      have hv:v=bB M β:=((n β l).unique f aj).trans (ih β e l);exact⟨β,e,hv▸hyv⟩
    · have l:=Xq.isTransitive (dg d) g hg hβg;obtain⟨v,f,_⟩:=n β l;have x:∃c,O β c∈F:=⟨v,f⟩
      have aj:O β (Y F β)∈F:=by
       classical change O β (dite _ _ _)∈F;rw[W0 x];exact Q2 x
      exact⟨β,Y F β,bJ.mpr ⟨aj,β,hβg,_,rfl⟩,(ih β hβg l).symm▸hyv⟩
   refine⟨d,bD I,b,(a7 _ _ _).mpr ⟨(L _ b).mpr rfl,(br _ _).mpr ⟨F,P,(a7 _ _ _).mpr
    ⟨(fU k 0 1 _ P b).mpr
     ⟨fun z hz=>by obtain⟨g,hg,y,_,rfl⟩:=bn z hz;exact⟨g,hg,y,rfl⟩,n⟩,
     (a7 _ _ _).mpr ⟨?_,?_⟩⟩⟩⟩⟩
   · rw[b5];intro g q hg w av aF;have aL:=(bd k 2 1 0 _ q av).mp aF;have x:∃c,O g c∈F:=⟨w,aL⟩
     have aj:O g (Y F g)∈F:=by
      classical change O g (dite _ _ _)∈F;rw[W0 x];exact Q2 x
     have hw:w=dW M (be F g):=((n g hg).unique aL aj).trans (ab g hg);have ai:=k.p P q
     refine(br _ _).mpr ⟨be F g,ai,(a7 _ _ _).mpr ⟨(fz k 0 3 2 _ ai P q).mpr rfl,?_⟩⟩;rw[cB]
     have hv:=(fT k ai av).mpr hw
     convert hv using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl
   · have aJ:I∈bD I:=Y0 (Q8 rfl);obtain⟨w,hw,_⟩:=n I aJ;have x:∃c,O I c∈F:=⟨w,hw⟩
     have aj:O I (Y F I)∈F:=by
      classical change O I (dite _ _ _)∈F;rw[W0 x];exact Q2 x
     exact(bd k 0 2 3 _ m b2).mpr (a1 I aJ▸aj)
private lemma gb{M:Set Z.{u}}(k:ZM M){i h:Z.{u}} (b:h.IsOrdinal)(c:h∈M)(a:i∈h) :bB M i⊆bB M h:=by
 intro y m;have e:=bq b a;have f:=k.T c a;rcases((cQ M k i e f).2 y).mp m with⟨j,l,d,g⟩
 exact((cQ M k h b c).2 y).mpr ⟨j,l,Xq.isTransitive b i a d,g⟩
private lemma ZM.ac{M:Set Z.{u}}(m:ZM M) :∀x∈M,∃k∈M,k.IsOrdinal∧x∈bB M k:=by
 intro x;refine Qf.induction (C:=fun x=>x∈M→∃k∈M,k.IsOrdinal∧x∈bB M k) x fun a ih a1=>?_
 let ab:QF 2:=
  bu (bG (bu (cO (fun i=>by match i with |⟨0,_⟩=>exact 2|⟨1,_⟩=>exact 0) fD) (.mem 1 0)))
   (cq 1 (.not (bG (bu (cO (fun i=>by match i with |⟨0,_⟩=>exact 1|⟨1,_⟩=>exact 0) fD)
    (.mem 2 0)))))
 have c:∀y∈M,∀k∈M,ab.Holds M ![y,k]↔k.IsOrdinal∧y∈bB M k∧∀p∈k,y∉bB M p:=by
  intro y q k e;rw[a7,br,b5];constructor
  · rintro⟨⟨V,bj,h1⟩,df⟩;rcases(a7 _ _ _).mp h1 with⟨hv,cn⟩;rw[cB]at hv
    rcases(fj m e bj).mp (by
     convert hv using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)with⟨d,rfl⟩
    refine⟨d,cn,fun p g aL=>?_⟩;have f:=m.T e g;have bm:=bq d g;have av:=(cQ M m p bm f).1
    refine df p f g ((br _ _).mpr ⟨bB M p,av,(a7 _ _ _).mpr ⟨?_,aL⟩⟩);rw[cB]
    have cx:=(fj m f av).mpr ⟨bm,rfl⟩
    convert cx using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl
  · rintro⟨d,l,a0⟩;have bj:=(cQ M m k d e).1
    refine⟨⟨bB M k,bj,(a7 _ _ _).mpr ⟨?_,l⟩⟩,fun p f g d1=>?_⟩
    · rw[cB];have hv:=(fj m e bj).mpr ⟨d,rfl⟩
      convert hv using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl
    · obtain⟨V,c1,h1⟩:=(br _ _).mp d1;rcases(a7 _ _ _).mp h1 with⟨hv,cn⟩;rw[cB]at hv
      rcases(fj m f c1).mp (by
       convert hv using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)with⟨_,rfl⟩
      exact a0 p g cn
 obtain⟨B,ea,hB⟩:=m.z.2.2.2.2.2.2.1 0 ab ![] (fun i=>Fin.elim0 i) a a1 (fun y n L bi I a2 cu cs=>by
  have q:=m.T a1 n;rcases(c y q L bi).mp cu with⟨ch,bo,cm⟩
  rcases(c y q I a2).mp cs with⟨b2,bn,ci⟩;rcases cA ch b2 with cp|h|dv
  · exact Q7 (ci L cp bo)
  · exact h
  · exact Q7 (cm I dv bn))
 have d2:∀p∈B,p.IsOrdinal:=fun p g=>by
  obtain⟨f,y,n,h⟩:=(hB p).mp g;exact((c y (m.T a1 n) p f).mp h).1
 let γ:=U B;have aF:γ.IsOrdinal:=fx d2;have aJ:γ∈M:=m.h ea;have ai:(bD γ).IsOrdinal:=dg aF
 have aj:bD γ∈M:=m.o aJ aJ;refine⟨bD γ,aj,ai,((cQ M m (bD γ) ai aj).2 a).mpr
  ⟨a1,γ,Y0 (Q8 rfl),fun y n=>?_⟩⟩
 have q:=m.T a1 n;obtain⟨c2,w,s,b1⟩:=ih y n q;obtain⟨k,d,⟨e,l⟩,a0⟩:=
  fq (P:=fun b=>b∈M∧y∈bB M b) s ⟨w,b1⟩
 have cv:k∈B:=(hB k).mpr ⟨e,y,n,(c y q k e).mpr ⟨d,l,fun p g aL=>a0 p g ⟨m.T e g,aL⟩⟩⟩
 have cy:k⊆γ:=fun z hz=>Xn ⟨k,cv,hz⟩;rcases(dd d aF).mp cy with rfl|cp
 · exact l
 · exact gb m aF aJ cp l
private lemma ZM.aR{M:Set Z.{u}}(p:ZM M) {k:ℕ}(o:QF (k+2))(c:Fin k→Z.{u})
 (L:∀i,c i∈M){a:Z.{u}}(ha:a∈M) :
 ∃B∈M,∀x∈a,(∃y∈M,o.Holds M (W9 x (W9 y c)))→∃y∈B,o.Holds M (W9 x (W9 y c)):=by
 let f:QF (k+2):=bG
  (bu (cO (fun i=>by match i with |⟨0,_⟩=>exact 2|⟨1,_⟩=>exact 0) fD)
   (b8 0 (cO (Wk 2 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 i))))))) o)))
 have cn:∀x∈M,∀g∈M,f.Holds M (W9 x (W9 g c))↔g.IsOrdinal∧∃y∈bB M g,o.Holds M (W9 x (W9 y c)):=by
  intro x _ g d;rw[br];constructor
  · rintro⟨V,aJ,h⟩;rcases(a7 _ _ _).mp h with⟨hv,cy⟩;rw[cB]at hv
    rcases(fj p d aJ).mp (by
     convert hv using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)with⟨e,rfl⟩
    obtain⟨y,_,m,hp⟩:=(bN _ _ _).mp cy;rw[cB]at hp;refine⟨e,y,m,?_⟩
    convert hp using 1;funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
  · rintro⟨e,y,m,hp⟩;have aJ:=(cQ M p g e d).1;refine⟨bB M g,aJ,(a7 _ _ _).mpr ⟨?_,?_⟩⟩
    · rw[cB];have hv:=(fj p d aJ).mpr ⟨e,rfl⟩
      convert hv using 1;funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl
    · refine(bN _ _ _).mpr ⟨y,p.T aJ m,m,?_⟩
      rw[cB];convert hp using 1;funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
 let q:QF (k+2):=bu f (cq 1 (.not (cO (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) f)))
 have a2:∀x∈M,∀g∈M,q.Holds M (W9 x (W9 g c))↔g.IsOrdinal∧(∃y∈bB M g,o.Holds M (W9 x (W9 y c)))∧
  ∀β∈g,¬ ∃y∈bB M β,o.Holds M (W9 x (W9 y c)):=by
  intro x n g d;rw[a7,cn x n g d,b5];constructor
  · rintro⟨⟨e,aF⟩,df⟩;refine⟨e,aF,fun β l bj=>df β (p.T d l) l ?_⟩;rw[cB]
    have h1:=(cn x n β (p.T d l)).mpr ⟨bq e l,bj⟩
    convert h1 using 1;funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
  · rintro⟨e,aF,av⟩;refine⟨⟨e,aF⟩,fun β cu l h1=>?_⟩;rw[cB]at h1
    have h2:f.Holds M (W9 x (W9 β c)):=by
     convert h1 using 1;funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
    exact av β l ((cn x n β cu).mp h2).2
 obtain⟨R,d2,hR⟩:=p.z.2.2.2.2.2.2.1 k q c L a ha (fun x s ai a0 ab aL cs cp=>by
  have n:=p.T ha s;rcases(a2 x n ai a0).mp cs with⟨bn,ch,b1⟩
  rcases(a2 x n ab aL).mp cp with⟨bm,b2,bo⟩;rcases cA bn bm with cm|h|dv
  · exact Q7 (bo ai cm ch)
  · exact h
  · exact Q7 (b1 ab dv b2))
 have d1:∀g∈R,g.IsOrdinal:=fun g c2=>by
  obtain⟨d,x,s,h⟩:=(hR g).mp c2;exact((a2 x (p.T ha s) g d).mp h).1
 let γ:=U R;have aj:γ.IsOrdinal:=fx d1;have bi:γ∈M:=p.h d2
 refine⟨bB M γ,(cQ M p γ aj bi).1,fun x s ⟨y₀,hy₀M,hp₀⟩=>?_⟩;have n:=p.T ha s
 obtain⟨c1,I,w,a1⟩:=p.ac y₀ hy₀M;obtain⟨g,e,⟨d,y,m,ci⟩,av⟩:=
  fq (P:=fun b=>b∈M∧∃y∈bB M b,o.Holds M (W9 x (W9 y c))) w ⟨I,y₀,a1,hp₀⟩
 have cv:g∈R:=(hR g).mpr ⟨d,x,s,(a2 x n g d).mpr ⟨e,⟨y,m,ci⟩,fun β l aF=>av β l ⟨p.T d l,aF⟩⟩⟩
 have cx:g⊆γ:=fun z hz=>Xn ⟨g,cv,hz⟩;rcases(dd e aj).mp cx with rfl|cm
 · exact⟨y,m,ci⟩
 · exact⟨y,gb p aj bi cm m,ci⟩
private def bs(M:Set Z.{u}){n:ℕ}(P:(Fin n→Z.{u})→Prop):Prop:=
 ∃a:QF n,∀e:Fin n→Z.{u},(∀i,e i∈M)→(a.Holds M e↔P e)
private lemma cJ{M:Set Z.{u}}{n:ℕ}(i j:Fin n) :bs M (fun e=>e i=e j):=⟨.eq i j,fun _ _=>Yu⟩
private lemma aZ{M:Set Z.{u}}{n:ℕ}(i j:Fin n) :bs M (fun e=>e i∈e j):=⟨.mem i j,fun _ _=>Yu⟩
private lemma bM{M:Set Z.{u}}{n:ℕ}{P:(Fin n→Z.{u})→Prop} (b:bs M P):bs M (fun e=>¬P e):=by
 rcases b with⟨p,hp⟩;exact⟨.not p,fun e a=>YS (hp e a)⟩
private lemma bE{M:Set Z.{u}}{n:ℕ}{P a:(Fin n→Z.{u})→Prop}
 (g:bs M P)(f:bs M a):bs M (fun e=>P e→a e):=by
 rcases g with⟨p,d⟩;rcases f with⟨q,c⟩;exact⟨.imp p q,fun e b=>imp_congr (d e b) (c e b)⟩
private lemma aT{M:Set Z.{u}}{n:ℕ}{P a:(Fin n→Z.{u})→Prop}
 (g:bs M P)(f:bs M a):bs M (fun e=>P e∧a e):=by
 rcases g with⟨p,d⟩;rcases f with⟨q,c⟩;exact⟨bu p q,fun e b=>(a7 p q e).trans (YO (d e b) (c e b))⟩
private lemma b7{M:Set Z.{u}}{n:ℕ}{P a:(Fin n→Z.{u})→Prop}
 (g:bs M P)(f:bs M a):bs M (fun e=>P e∨a e):=by
 rcases g with⟨p,d⟩;rcases f with⟨q,c⟩
 exact⟨dm p q,fun e b=>(cK p q e).trans (or_congr (d e b) (c e b))⟩
private lemma bQ{M:Set Z.{u}}{n:ℕ}{P a:(Fin n→Z.{u})→Prop}
 (g:bs M P)(f:bs M a):bs M (fun e=>P e↔a e):=by
 rcases g with⟨p,d⟩;rcases f with⟨q,c⟩
 exact⟨cH p q,fun e b=>(bO p q e).trans (iff_congr (d e b) (c e b))⟩
private lemma bl{M:Set Z.{u}}{n:ℕ}{P:(Fin (n+1)→Z.{u})→Prop}
 (d:bs M P):bs M (fun e=>∀x∈M,P (W9 x e)):=by
 rcases d with⟨p,b⟩;exact⟨.all p,fun e c=>W8 fun x a=>b _ (b3 a c)⟩
private lemma aU{M:Set Z.{u}}{n:ℕ}{P:(Fin (n+1)→Z.{u})→Prop}
 (d:bs M P):bs M (fun e=>∃x∈M,P (W9 x e)):=by
 rcases d with⟨p,b⟩;exact⟨bG p,fun e c=>(br p e).trans (W6 fun x=>W5 fun a=>b _ (b3 a c))⟩
private lemma bT{M:Set Z.{u}}(g:ZM M){n:ℕ}(b:Fin n) {P:(Fin (n+1)→Z.{u})→Prop}(i:bs M P) :
 bs M (fun e=>∀x∈e b,P (W9 x e)):=by
 rcases i with⟨p,f⟩;refine⟨cq b p,fun e c=>(b5 b p e).trans
  ⟨fun h x a=>(f _ (b3 (g.T (c b) a) c)).mp (h x (g.T (c b) a) a),
   fun h x d a=>(f _ (b3 d c)).mpr (h x a)⟩⟩
private lemma bp{M:Set Z.{u}}(d:ZM M){n:ℕ}(b:Fin n) {P:(Fin (n+1)→Z.{u})→Prop}(f:bs M P) :
 bs M (fun e=>∃x∈e b,P (W9 x e)):=by
 rcases f with⟨p,c⟩;refine⟨b8 b p,fun e a=>(bN b p e).trans
  ⟨fun⟨x,hxM,hx,h⟩=>⟨x,hx,(c _ (b3 hxM a)).mp h⟩,fun⟨x,hx,h⟩=>⟨x,d.T (a b) hx,hx,
   (c _ (b3 (d.T (a b) hx) a)).mpr h⟩⟩⟩
private lemma b0{M:Set Z.{u}}{m n:ℕ}(r:Fin m→Fin n) {P:(Fin m→Z.{u})→Prop}(c:bs M P) :
 bs M (fun e=>P (e ∘ r)):=by
 rcases c with⟨p,a⟩;exact⟨cO r p,fun e b=>(cB r p e).trans (a _ fun i=>b (r i))⟩
private lemma cN{M:Set Z.{u}}{n:ℕ}{P a:(Fin n→Z.{u})→Prop}
 (c:bs M P)(h:∀e,(∀i,e i∈M)→(P e↔a e)):bs M a:=by
 rcases c with⟨p,hp⟩;exact⟨p,fun e b=>(hp e b).trans (h e b)⟩
private lemma da{M:Set Z.{u}}(d:ZM M){n:ℕ}(a b:Fin n) :bs M (fun e=>e a⊆e b):=
 ⟨dA a b,fun e c=>dt d.t a b e (c a)⟩
private lemma c4{M:Set Z.{u}}(c:ZM M){n:ℕ}(a:Fin n) :bs M (fun e=>e a=∅):=
 ⟨dS a,fun e b=>dJ c.t a e (b a)⟩
private lemma eX{M:Set Z.{u}}(d:ZM M){n:ℕ}(s a:Fin n) :bs M (fun e=>e s=YW (e a) (e a)):=
 cN (bl (bQ (aZ 0 s.succ) (b7 (cJ 0 a.succ) (aZ 0 a.succ)))) fun e c=>
  ⟨fun h=>Qx fun z=>⟨fun b=>Y0 ((h z (d.T (c s) b)).mp b),
   fun b=>(Y1 b).elim (fun g=>g▸(h _ (c a)).mpr (Q8 rfl)) (fun f=>(h z (d.T (c a) f)).mpr (Q9 f))⟩,
   fun h z _=>by change z∈e s↔z=e a∨z∈e a;rw[h];exact Qn⟩
private lemma bx{M:Set Z.{u}}(f:ZM M){n:ℕ}(c a b:Fin n) :bs M (fun e=>e c=O (e a) (e b)):=
 ⟨cL c a b,fun e d=>bR f.t f.z.2.1 c a b e (d c) (d a) (d b)⟩
private lemma aY{M:Set Z.{u}}(d:ZM M){n:ℕ}(f a b:Fin n) :bs M (fun e=>O (e a) (e b)∈e f):=
 ⟨bU f a b,fun e c=>bd d f a b e (c a) (c b)⟩
private lemma eI{M:Set Z.{u}}(b:ZM M){n:ℕ}(f A B:Fin n) :bs M (fun e=>Qq (e f) (e A) (e B)):=
 ⟨eM f A B,fun e a=>d5 b f A B e (a f) (a A) (a B)⟩
private lemma fh{M:Set Z.{u}}(b:ZM M){n:ℕ}(f A B:Fin n) :
 bs M (fun e=>Qq (e f) (e A) (e B)∧∀y∈e B,∃x∈e A,O x y∈e f):=
 ⟨eL f A B,fun e a=>dz b f A B e (a f) (a A) (a B)⟩
private lemma gQ{M:Set Z.{u}}(b:ZM M){n:ℕ}(t d:Fin n) :bs M (fun e=>(∀z∈e t,∃x∈e d,∃y,z=O x y)∧
 ∀x∈e d,∃! y,O x y∈e t):=
 ⟨fF t d,fun e a=>fU b t d e (a t) (a d)⟩
private lemma iH{M:Set Z.{u}}(b:ZM M){n:ℕ}(r t d:Fin n) :bs M (fun e=>e r=be (e t) (e d)):=
 ⟨fZ r t d,fun e a=>fz b r t d e (a r) (a t) (a d)⟩
private lemma ZM.e{M:Set Z.{u}}(m:ZM M){k:ℕ} {a:Z.{u}}(l:a∈M)(b:Fin k→Z.{u})(j:∀i,b i∈M)
 {c:Z.{u}→Prop}{P:(Fin (k+1)→Z.{u})→Prop}(n:bs M P)
 (f:∀x∈a,c x↔P (W9 x b)):K c a∈M:=by
 rcases n with⟨g,d⟩;exact m.k l c ⟨k,g,b,j,fun x h=>(f x h).trans (d _ (b3 (m.T l h) j)).symm⟩
private lemma ZM.l{M:Set Z.{u}}(o:ZM M){k:ℕ} {a:Z.{u}}(n:a∈M)(b:Fin k→Z.{u})(m:∀i,b i∈M)
 (g:Z.{u}→Z.{u})(f:∀x∈a,g x∈M)
 {P:(Fin (k+2)→Z.{u})→Prop}(p:bs M P)
 (d:∀x∈a,∀y∈M,P (W9 x (W9 y b))↔y=g x) :
 bt g a∈M:=by
 rcases p with⟨e,c⟩;exact o.W n g f ⟨k,e,b,m,fun x j y h=>
  (c _ (b3 (o.T n j) (b3 h m))).trans (d x j y h)⟩
private lemma ZM.m{M:Set Z.{u}}(l:ZM M){k:ℕ} {A:Z.{u}}(n:A∈M)(a:Fin k→Z.{u})(j:∀i,a i∈M)
 (g:Z.{u}→Z.{u})(e:∀x∈A,g x∈M)
 {P:(Fin (k+2)→Z.{u})→Prop}(o:bs M P)
 (c:∀x∈A,∀y∈M,P (W9 x (W9 y a))↔y=g x) :
 aV A g∈M:=by
 rcases o with⟨d,b⟩;exact l.aa n g e ⟨k,d,a,j,fun x h y f=>
  (b _ (b3 (l.T n h) (b3 f j))).trans (c x h y f)⟩
private lemma ZM.aQ{M:Set Z.{u}}(l:ZM M){k:ℕ} {a:Z.{u}}(p:a∈M)(b:Fin k→Z.{u})(o:∀i,b i∈M)
 {R:Z.{u}→Z.{u}→Prop}
 {P:(Fin (k+2)→Z.{u})→Prop}(q:bs M P)
 (f:∀x∈a,∀y∈M,P (W9 x (W9 y b))↔R x y) :
 ∃B∈M,∀x∈a,(∃y∈M,R x y)→∃y∈B,R x y:=by
 rcases q with⟨g,e⟩;obtain⟨B,h,s⟩:=l.aR g b o p;refine⟨B,h,fun x hx ⟨y,hyM,hxy⟩=>?_⟩
 have d:∀z∈M,g.Holds M (W9 x (W9 z b))↔R x z:=fun z n=>
  (e _ (b3 (l.T p hx) (b3 n o))).trans (f x hx z n)
 obtain⟨m,c,j⟩:=s x hx ⟨y,hyM,(d y hyM).mpr hxy⟩;exact⟨m,c,(d m (l.T h c)).mp j⟩
private noncomputable def bW(P:Z.{u}):Z.{u}:=@dite _ (∃X le:Z.{u},P=O X le) (Q0 _)
 (fun h=>Q3 h) (fun _=>∅)
private noncomputable def fJ(P:Z.{u}):Z.{u}:=@dite _ (∃X le:Z.{u},P=O X le) (Q0 _)
 (fun h=>Q3 (Q2 h)) (fun _=>∅)
private lemma gd{P:Z.{u}}(c:QP P) :P=O (bW P) (fJ P):=by
 classical
 rcases c with⟨X,le,b,_⟩;have a:∃X' le':Z.{u},P=O X' le':=⟨X,le,b⟩;have e:bW P=Q3 a:=W0 a
 have d:fJ P=Q3 (Q2 a):=W0 a;rw[e,d];exact Q2 (Q2 a)
private lemma bC{P p:Z.{u}}(c:QP P) :QM P p↔p∈bW P:=by
 constructor
 · rintro⟨X,le,a,b⟩;rcases Xj (a.symm.trans (gd c))with⟨rfl,_⟩;exact b
 · exact fun b=>⟨bW P,fJ P,gd c,b⟩
private lemma jH{P p:Z.{u}}(h:QP P):QM P p→p∈bW P:=(bC h).mp
private lemma jI{P p:Z.{u}}(h:QP P):p∈bW P→QM P p:=(bC h).mpr
private lemma c7{M:Set Z.{u}}(d:ZM M){P:Z.{u}} (b:P∈M)(c:QP P):bW P∈M∧fJ P∈M:=d.a (gd c▸b)
private lemma bY{P p q:Z.{u}}(h:QK P p q):QM P p:=by
 rcases h with⟨X,le,heq,hp,_,_⟩;exact⟨X,le,heq,hp⟩
private lemma dG{P p q:Z.{u}}(h:QK P p q):QM P q:=by
 rcases h with⟨X,le,heq,_,hq,_⟩;exact⟨X,le,heq,hq⟩
private lemma c0{P p:Z.{u}}(f:QP P)(e:QM P p) :QK P p p:=by
 rcases f with⟨X,le,rfl,_,a,_,_,_⟩;rcases e with⟨X',d,c,b⟩;rcases Xj c with⟨rfl,rfl⟩
 exact⟨X,le,rfl,b,b,a p b⟩
private lemma cF{P p q r:Z.{u}}(i:QP P) (b:QK P p q)(a:QK P q r):QK P p r:=by
 rcases i with⟨X,le,rfl,_,_,e,_,_⟩;rcases b with⟨_,_,d,g,h,b⟩;rcases Xj d with⟨rfl,rfl⟩
 rcases a with⟨_,_,c,_,f,a⟩;rcases Xj c with⟨rfl,rfl⟩;exact⟨X,le,rfl,g,f,e p g q h r f b a⟩
private lemma ig{P:Z.{u}}(c:QP P) :∃top,QM P top∧∀p,QM P p→QK P p top:=by
 rcases c with⟨X,le,rfl,_,_,_,_,top,a,b⟩;refine⟨top,⟨X,le,rfl,a⟩,fun p ⟨_,_,e,hp⟩=>?_⟩
 rcases Xj e with⟨rfl,rfl⟩;exact⟨X,le,rfl,hp,a,b p hp⟩
private noncomputable def b9(P:Z.{u}):Z.{u}:=@dite _ (∃top,QM P top∧∀p,QM P p→QK P p top)
 (Q0 _) (fun h=>Q3 h) (fun _=>∅)
private lemma dZ{P:Z.{u}}(c:QP P) :QM P (b9 P)∧∀p,QM P p→QK P p (b9 P):=by
 classical
 have a:=ig c;have b:b9 P=Q3 a:=W0 a;rw[b];exact Q2 a
private lemma eu{M:Set Z.{u}}(c:ZM M){n:ℕ}(P p:Fin n) :bs M (fun e=>QM (e P) (e p)):=
 cN (aU (aU (aT (bx c (Z7 (Z7 P)) 1 0) (aZ (Z7 (Z7 p)) 1)))) fun e d=>
  ⟨fun⟨X,_,le,_,h1,h2⟩=>⟨X,le,h1,h2⟩,fun⟨X,le,h1,h2⟩=>by
   rcases c.a (h1▸d P)with⟨f,b⟩;exact⟨X,f,le,b,h1,h2⟩⟩
private lemma cl{M:Set Z.{u}}(c:ZM M){n:ℕ}(P p q:Fin n) :bs M (fun e=>QK (e P) (e p) (e q)):=
 cN (aU (aU (aT (bx c (Z7 (Z7 P)) 1 0) (aT (aZ (Z7 (Z7 p)) 1) (aT (aZ (Z7 (Z7 q)) 1)
  (aY c 0 (Z7 (Z7 p)) (Z7 (Z7 q)))))))) fun e d=>
  ⟨fun⟨X,_,le,_,h1,h2,h3,h4⟩=>⟨X,le,h1,h2,h3,h4⟩,fun⟨X,le,h1,h2,h3,h4⟩=>by
   rcases c.a (h1▸d P)with⟨f,b⟩;exact⟨X,f,le,b,h1,h2,h3,h4⟩⟩
private lemma g4{M:Set Z.{u}}(hC:M.Countable) {P c:Z.{u}}(e:QP P)(b:QM P c) :∃G,QJ M P G∧c∈G:=by
 let DS:Set Z.{u}:={D∈M|QD P D};have aJ:DS.Countable:=hC.mono fun _ h=>h.1;by_cases aL:DS.Nonempty
 · obtain⟨g,x⟩:=aJ.exists_eq_range aL;have hd:∀n:ℕ,QD P (g n):=fun n=>by
    have:g n∈DS:=x▸⟨n,rfl⟩;exact this.2
   have o:∀p,QM P p→∀n:ℕ,∃q∈g n,QK P q p:=fun p hp n=>(hd n).2 p hp
   let a:ℕ→{p:Z.{u} // QM P p}:=fun n=>X5 ⟨c,b⟩ (fun k L=>
    let a0:=o L.1 L.2 k;let q:=Q3 a0
    ⟨q,bY (Q2 a0).2⟩) n
   have d:∀{i j:ℕ},i≤j→QK P (a j).1 (a i).1:=by
    intro i j a2;induction a2 with
    | refl=>exact c0 e (a i).2
    | @step m _ ih=>exact cF e (Q2 (o (a m).1 (a m).2 m)).2 ih
   have l:∀k:ℕ,(a (k+1)).1∈g k:=fun k=>(Q2 (o (a k).1 (a k).2 k)).1
   let G:=K (fun q=>∃n:ℕ,QK P (a n).1 q) (bW P);refine⟨G,⟨⟨fun q hq=>jI e (Xh hq).1,
    ⟨c,Xi ⟨jH e b,0,c0 e b⟩⟩,
    fun q hq r hr ai=>Xi ⟨jH e hr,by
     obtain⟨n,hn⟩:=(Xh hq).2;exact⟨n,cF e hn ai⟩⟩,
    fun aF w av s=>by
     obtain⟨I,ab⟩:=(Xh w).2;obtain⟨y,V⟩:=(Xh s).2;let m:=max I y;exact⟨(a m).1,Xi ⟨jH e (a m).2,
      m,c0 e (a m).2⟩,
      cF e (d (Wq I y)) ab,
      cF e (d (Wr I y)) V⟩⟩,
    fun D aj hD=>by
     have a1:D∈DS:=⟨aj,hD⟩;rw[x]at a1;rcases a1 with⟨k,rfl⟩;exact⟨(a (k+1)).1,Xi
      ⟨jH e (a (k+1)).2,k+1,c0 e (a (k+1)).2⟩,
      l k⟩⟩,
    Xi ⟨jH e b,0,c0 e b⟩⟩
 · let G:=K (fun q=>QK P c q) (bW P);have f:c∈G:=Xi ⟨jH e b,c0 e b⟩
   exact⟨G,⟨⟨fun q hq=>jI e (Xh hq).1,⟨c,f⟩,fun q hq r hr ai=>Xi ⟨jH e hr,cF e (Xh hq).2 ai⟩,
    fun aF w av s=>⟨c,f,(Xh w).2,(Xh s).2⟩⟩,
    fun D aj hD=>Q7 (aL ⟨D,aj,hD⟩)⟩,f⟩
private lemma fm{M:Set Z.{u}}(h:ZM M) {P p D G:Z.{u}}(m:P∈M)(d:QP P)(hp:QM P p)
 (I:D∈M)(f:∀q∈D,QM P q)
 (y:∀q,QK P q p→∃r∈D,QK P r q)
 (hG:QJ M P G)(x:p∈G):∃r∈G,r∈D:=by
 have L:=(c7 h m d).1;let V:=K (fun r=>r∈D∨¬ ∃s,QK P s r∧QK P s p) (bW P)
 have k:V∈M:=h.e L ![D,P,p] (V3 I m (h.T L (jH d hp))) (b7 (aZ 0 1)
  (bM (aU (aT (cl h 3 0 1) (cl h 3 0 4)))))
  fun _ _=>YP (YS ⟨fun⟨s,h1,h2⟩=>⟨s,h.T L (jH d (bY h1)),h1,h2⟩,fun⟨s,_,h1,h2⟩=>⟨s,h1,h2⟩⟩)
 have j:QD P V:=⟨fun r hr=>jI d (Xh hr).1,fun q hq=>by
  by_cases b:∃s,QK P s q∧QK P s p
  · rcases b with⟨s,o,g⟩;obtain⟨r,c,w⟩:=y s g;exact⟨r,Xi ⟨jH d (f r c),Q8 c⟩,cF d w o⟩
  · exact⟨q,Xi ⟨jH d hq,Q9 b⟩,c0 d hq⟩⟩
 obtain⟨r,l,i⟩:=hG.2 V k j;rcases(Xh i).2 with c|a
 · exact⟨r,l,c⟩
 · obtain⟨s,_,n,g⟩:=hG.1.2.2.2 r l p x;exact Q7 (a ⟨s,n,g⟩)
private lemma ed :WellFounded (fun a b:Z.{u}=>∃p,O a p∈b):=by
 refine Subrelation.wf (r:=Relation.TransGen (·∈·)) (fun {a b} ⟨p,hp⟩=>?_) Qf.transGen
 have d:a∈({a}:Z.{u}):=Y6 rfl;have c:({a}:Z.{u})∈O a p:=by change {a}∈({{a},{a,p}}:Z.{u});simp
 exact Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single d) c) hp
private noncomputable def bb(G:Z.{u}):Z.{u}→Z.{u}:=ed.fix fun b rec=>bt (fun z=>
 @dite _ (z∈b∧∃a,∃p∈G,z=O a p) (Q0 _) (fun h=>rec (Q3 h.2) (let ⟨p,_,hz⟩:=Q2 h.2;⟨p,hz▸h.1⟩))
  (fun _=>∅))
 (K (fun z=>∃a,∃p∈G,z=O a p) b)
private lemma cc{G c y:Z.{u}} :y∈bb G c↔∃a,∃p∈G,O a p∈c∧y=bb G a:=by
 classical
 have l:bb G c=bt (fun z=>if h:z∈c∧∃a,∃p∈G,z=O a p then bb G (Q3 h.2)
  else ∅) (K (fun z=>∃a,∃p∈G,z=O a p) c):=by
  let F:(t:Z.{u})→((s:Z.{u})→(∃p,O s p∈t)→Z.{u})→Z.{u}:=
   fun t rec=>bt (fun z=>@dite _ (z∈t∧∃a,∃p∈G,z=O a p) (Q0 _) (fun h=>rec (Q3 h.2) ⟨Q3 (Q2 h.2),
    (Q2 (Q2 h.2)).2▸h.1⟩) (fun _=>∅))
    (K (fun z=>∃a,∃p∈G,z=O a p) t)
  simpa only[bb,F] using (Xd ed F c)
 rw[l,a8];constructor
 · rintro⟨z,m,rfl⟩;rcases Xh m with⟨b,g⟩;have i:z∈c∧∃a,∃p∈G,z=O a p:=⟨b,g⟩;rw[W0 i]
   obtain⟨p,f,e⟩:=Q2 i.2;exact⟨Q3 i.2,p,f,e▸b,rfl⟩
 · rintro⟨a,p,f,j,rfl⟩;have g:∃d,∃k∈G,O a p=O d k:=⟨a,p,f,rfl⟩
   have i:O a p∈c∧∃d,∃k∈G,O a p=O d k:=⟨j,g⟩;refine⟨O a p,Xi i,?_⟩;rw[W0 i];obtain⟨k,_,e⟩:=Q2 i.2
   exact W4 (bb G) (Xj e).1.symm
private lemma fl{G g v:Z.{u}} :Wt G g v↔v=bb G g:=by
 constructor
 · rintro⟨R,f,j⟩;refine(ed.induction (C:=fun t=>∀w,R t w→w=bb G t) g fun t i w c=>?_) v f
   rcases j t w c with⟨d,e⟩;ext y;rw[e y,cc]
   exact⟨fun⟨b,p,hpG,hst,hσy⟩=>⟨b,p,hpG,hst,i b ⟨p,hst⟩ y hσy⟩,fun⟨b,p,hpG,hst,hy⟩=>by
    obtain⟨h,a⟩:=d b p hpG hst;have k:h=bb G b:=i b ⟨p,hst⟩ h a;rw[hy,←k];exact⟨b,p,hpG,hst,a⟩⟩
 · rintro rfl;exact⟨fun t w=>w=bb G t,rfl,fun t w c=>⟨fun b _ _ _=>⟨bb G b,rfl⟩,fun y=>c▸cc⟩⟩
private lemma cb{M:Set Z.{u}}{P G x:Z.{u}} :x∈QO M P G↔∃a∈M,QI P a∧x=bb G a:=
 W6 fun _=>W5 fun _=>W5 fun _=>fl
private lemma et{P a:Z.{u}} :QI P a↔(∀z∈a,∃b p:Z.{u},QM P p∧z=O b p)∧(∀b p:Z.{u},O b p∈a→QI P b):=
 ⟨fun h=>by cases h with |intro _ d c=>exact⟨d,c⟩,fun⟨d,c⟩=>Z0 a d c⟩
private lemma iM{M:Set Z.{u}}(d:M.Countable)(P G:Z.{u}) :(QO M P G).Countable:=
 (d.image (bb G)).mono fun _ c=>by obtain⟨b,a,_,rfl⟩:=cb.mp c;exact⟨b,a,rfl⟩
private lemma fA{M:Set Z.{u}}(f:ZM M)(P G:Z.{u}) :QV (QO M P G):=by
 intro x h y g;obtain⟨τ,c,b,rfl⟩:=cb.mp h;obtain⟨e,p,_,d,rfl⟩:=cc.mp g
 exact cb.mpr ⟨e,(f.a (f.T c d)).1,(et.mp b).2 e p d,rfl⟩
private lemma gf{P G:Z.{u}}(c:QP P) (b:QG P G):b9 P∈G:=by
 rcases b.2.1 with⟨p,a⟩;exact b.2.2.1 p a _ (dZ c).1 ((dZ c).2 p (b.1 p a))
private noncomputable def aW(P:Z.{u}):Z.{u}→Z.{u}:=Qf.fix fun x rec=>bt (fun y=>@dite _ (y∈x) (Q0 _)
 (fun h=>O (rec y h) (b9 P)) (fun _=>∅)) x
private lemma es{P x z:Z.{u}} :z∈aW P x↔∃y∈x,z=O (aW P y) (b9 P):=by
 classical
 have a:aW P x=bt (fun y=>if _:y∈x then O (aW P y) (b9 P) else ∅) x:=by unfold aW;exact Xd _ _ x
 rw[a,a8]
 exact⟨fun⟨y,hy,hz⟩=>⟨y,hy,by rw[W0 hy]at hz;exact hz.symm⟩,
  fun⟨y,hy,hz⟩=>⟨y,hy,by rw[W0 hy];exact hz.symm⟩⟩
private lemma dE{P:Z.{u}}(f:QP P)(x:Z.{u}) :QI P (aW P x):=
 Qf.induction (C:=fun a=>QI P (aW P a)) x fun a c=>Z0 _ (fun z d=>by
  obtain⟨y,_,rfl⟩:=es.mp d;exact⟨aW P y,b9 P,(dZ f).1,rfl⟩)
  (fun σ p h=>by obtain⟨y,e,b⟩:=es.mp h;exact(Xj b).1▸c y e)
private lemma du{P G:Z.{u}}(f:QP P) (g:QG P G)(x:Z.{u}):bb G (aW P x)=x:=
 Qf.induction (C:=fun a=>bb G (aW P a)=a) x fun a c=>by
  ext y;rw[cc];constructor
  · rintro⟨σ,p,_,h,rfl⟩;obtain⟨w,e,b⟩:=es.mp h;rcases Xj b with⟨rfl,_⟩;exact(c w e).symm▸e
  · intro d;exact⟨aW P y,b9 P,gf f g,es.mpr ⟨y,d,rfl⟩,(c y d).symm⟩
private lemma eS{M:Set Z.{u}}(i:ZM M){h:Z.{u}} (c:h.IsOrdinal)(d:h∈M):(bB M h).IsTransitive:=by
 refine(Qf.induction (C:=fun a=>a.IsOrdinal→a∈M→(bB M a).IsTransitive) h fun a ih f g=>?_) c d
 intro x k y j;rcases((cQ M i a f g).2 x).mp k with⟨_,β,b,e⟩;exact gb i f g b (e j)
private lemma i6{M:Set Z.{u}}(c:ZM M){P α:Z.{u}} (ee:P∈M)(hP:QP P)(ci:α.IsOrdinal)(cm:α∈M) :
 aV (bB M α) (aW P)∈M:=by
 have hX:=(c7 c ee hP).1;have p:=c.T hX (jH hP (dZ hP).1);have cv:∀β:Z.{u},β.IsOrdinal→β∈M→
  aV (bB M β) (aW P)∈M:=by
  intro β;refine Qf.induction (C:=fun a=>a.IsOrdinal→a∈M→aV (bB M a) (aW P)∈M) β fun a ih a2 bi=>?_
  have c1:=(cQ M c a a2 bi).1;have df:∀u∈bB M a,aW P u∈M:=by
   intro u hu;rcases((cQ M c a a2 bi).2 u).mp hu with⟨bj,β,n,g⟩
   have aL:=ih β n (bq a2 n) (c.T bi n);have b1:aW P u=bt (fun y=>(Y (aV (bB M β) (aW P)) y).pair
    (b9 P)) u:=by
    ext z;rw[es,a8]
    exact⟨fun⟨y,L,j⟩=>⟨y,L,by rw[bw (g L),j]⟩,
     fun⟨y,L,j⟩=>⟨y,L,by rw[bw (g L)]at j;exact j.symm⟩⟩
   rw[b1];exact c.l bj ![aV (bB M β) (aW P),b9 P] (V2 aL p)
    (fun y=>(Y (aV (bB M β) (aW P)) y).pair (b9 P))
    (fun y L=>by rw[bw (g L)];exact c.f ((c.a (c.T aL (jo ⟨y,g L,rfl⟩))).2) p)
    (aU (aT (aY c 3 1 0) (bx c 2 0 4)))
    fun y L z _=>⟨fun⟨cy,_,h1,h2⟩=>by
     obtain⟨w,_,hp⟩:=jp h1;have d1:y=w:=(Xj hp).1;have eb:cy=aW P w:=(Xj hp).2
     change z=O cy (b9 P)at h2;rw[h2,eb,←d1,bw (g L)],
     fun j=>⟨aW P y,(c.a (c.T aL (jo ⟨y,g L,rfl⟩))).2,
      jo ⟨y,g L,rfl⟩,by rwa[bw (g L)]at j⟩⟩
  have aj:∀u∈bB M a,∃T∈M,∃F∈M,u∈T∧T.IsTransitive∧(∀z∈F,∃w∈T,∃v,z=O w v)∧(∀w∈T,∃! v,O w v∈F)∧
   (∀w∈T,∀v,O w v∈F→∀z,z∈v↔∃b∈w,∃I,O b I∈F∧z=O I (b9 P)):=by
   intro u hu;rcases((cQ M c a a2 bi).2 u).mp hu with⟨bj,β,n,g⟩
   have aF:=bq a2 n;have aJ:=c.T bi n;let T:=YW u (bB M β);have b2:T∈M:=c.o bj (cQ M c β aF aJ).1
   have d:T.IsTransitive:=fun w hw y L=>by
    rcases Y1 hw with rfl|cn
    · exact Y0 (Q9 (g L))
    · exact Y0 (Q9 (eS c aF aJ w cn L))
   have bm:aV T (aW P)∈M:=by
    have b1:aV T (aW P) =YW (O u (aW P u)) (aV (bB M β) (aW P)):=by
     ext z;simp only[T,a3,Qn];exact⟨fun⟨w,hw,j⟩=>hw.elim (fun h=>Q8 (h▸j)) (fun h=>Q9 ⟨w,h,j⟩),
      fun h=>h.elim (fun j=>⟨u,Q8 rfl,j⟩) (fun⟨w,h,j⟩=>⟨w,Q9 h,j⟩)⟩
    rw[b1];exact c.o (c.f bj (df u hu)) (ih β n aF aJ)
   refine⟨T,b2,aV T (aW P),bm,Y0 (Q8 rfl),d,
    fun z j=>by obtain⟨w,hw,rfl⟩:=jp j;exact⟨w,hw,_,rfl⟩,
    fun w hw=>⟨aW P w,jo ⟨w,hw,rfl⟩,fun v hv=>by
     obtain⟨_,_,hp⟩:=jp hv;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩,
    fun w hw v ea z=>?_⟩
   obtain⟨_,_,hp⟩:=jp ea;rcases Xj hp with⟨rfl,rfl⟩;rw[es];exact W6 fun b=>W5 fun e=>
    ⟨fun j=>⟨aW P b,jo ⟨b,d w hw e,rfl⟩,j⟩,fun⟨I,hbF,j⟩=>by
     obtain⟨_,_,d2⟩:=jp hbF;rcases Xj d2 with⟨rfl,rfl⟩;exact j⟩
  refine c.m c1 ![b9 P] (V1 p) (aW P) df (aU (aU (aT (aZ 2 1) (aT (bT c 1 (da c 0 2))
   (aT (gQ c 0 1) (aT (aY c 0 2 3) (bT c 1 (bl (bE (aY c 2 1 0) (bl (bQ (aZ 0 1)
    (bp c 2 (aU (aT (aY c 5 1 0) (bx c 2 0 9))))))))))))))) ?_
  intro u hu cu _;constructor
  · rintro⟨T,_,F,_,a1,d,⟨_,s⟩,cp,q⟩;have V:∀w∈T,∀v,O w v∈F→v=aW P w:=fun w=>
     Qf.induction (C:=fun w=>w∈T→∀v,O w v∈F→v=aW P w) w fun w a0 k v ab=>Qx fun z=>by
      have bo:=(c.a (c.t F ‹F∈M› _ ab)).2;rw[es];constructor
      · intro c2;obtain⟨b,e,I,_,i,dv⟩:=(q w k v bo ab z (c.T bo c2)).mp c2
        exact⟨b,e,by rwa[a0 b e (d w k e) I i]at dv⟩
      · rintro⟨b,e,rfl⟩;obtain⟨I,i,_⟩:=s b (d w k e);have bn:=(c.a (c.t F ‹F∈M› _ i)).2
        have av:=a0 b e (d w k e) I i;have cs:O (aW P b) (b9 P)∈M:=c.f (av▸bn) p
        exact(q w k v bo ab _ cs).mpr ⟨b,e,I,bn,i,W4 (fun x=>O x (b9 P)) av.symm⟩
    exact V u a1 cu cp
  · rintro rfl;obtain⟨T,b2,F,bm,a1,d,cx,s,q⟩:=aj u hu;have V:∀w∈T,∀v,O w v∈F→v=aW P w:=fun w=>
     Qf.induction (C:=fun w=>w∈T→∀v,O w v∈F→v=aW P w) w fun w a0 k v ab=>Qx fun z=>by
      rw[q w k v ab z,es];exact W6 fun b=>W5 fun e=>
       ⟨fun⟨I,i,j⟩=>by rwa[a0 b e (d w k e) I i]at j,fun j=>by
        obtain⟨I,i,_⟩:=s b (d w k e);exact⟨I,i,by rwa[a0 b e (d w k e) I i]⟩⟩
    obtain⟨ch,ai,_⟩:=s u a1;refine⟨T,b2,F,bm,a1,d,⟨cx,s⟩,V u a1 ch ai▸ai,
     fun w k v _ ab z _=>(q w k v ab z).trans (W6 fun b=>W5 fun _=>
      ⟨fun⟨I,i,j⟩=>⟨I,(c.a (c.T bm i)).2,i,j⟩,fun⟨I,_,i,j⟩=>⟨I,i,j⟩⟩)⟩
 exact cv α ci cm
private lemma f5{M:Set Z.{u}}(d:ZM M){P A:Z.{u}} (i:P∈M)(o:QP P)(m:A∈M) :aV A (aW P)∈M:=by
 obtain⟨n,c,b,j⟩:=d.ac A m;have f:=eS d b c;have q:=i6 d i o b c
 have g:aV A (aW P)=be (aV (bB M n) (aW P)) A:=by
  ext z;rw[a3,bJ,a3];constructor
  · rintro⟨a,l,rfl⟩;exact⟨⟨a,f A j l,rfl⟩,a,l,aW P a,rfl⟩
  · rintro⟨⟨a,_,k⟩,a',h,_,e⟩;exact⟨a,(Xj (k.symm.trans e)).1.symm▸h,k⟩
 rw[g];exact d.p q m
private lemma cf{M:Set Z.{u}}(b:ZM M){P x:Z.{u}} (c:P∈M)(e:QP P)(d:x∈M):aW P x∈M:=by
 have f:=f5 b c e (b.x d);exact(b.a (b.T f (jo ⟨x,Y6 rfl,rfl⟩))).2
private lemma de{M:Set Z.{u}}(d:ZM M){P G x:Z.{u}} (a:P∈M)(b:QP P)(e:QG P G)(c:x∈M) :x∈QO M P G:=
 cb.mpr ⟨aW P x,cf d a b c,dE b x,(du b e x).symm⟩
private lemma iL{M:Set Z.{u}}(b:ZM M){P G:Z.{u}} (c:P∈M)(d:QP P)(x:QG P G) :G∈QO M P G:=by
 have m:=(c7 b c d).1;have hF:=f5 b c d m;let k:=bt (fun p=>O (aW P p) p) (bW P)
 have g:QI P k:=Z0 k (fun z hz=>by
  obtain⟨p,e,rfl⟩:=jr hz;exact⟨aW P p,p,jI d e,rfl⟩)
  (fun V p h=>by obtain⟨L,_,a⟩:=jr h;exact(Xj a).1▸dE d L)
 have o:bb G k=G:=by
  ext p;rw[cc];exact⟨fun⟨V,q,hqG,h,hpeq⟩=>by
   obtain⟨L,_,a⟩:=jr h;rcases Xj a with⟨I,y⟩;rw[hpeq,←I,y,du d x q];exact hqG,
   fun j=>⟨aW P p,p,j,jq ⟨p,jH d (x.1 p j),rfl⟩,(du d x p).symm⟩⟩
 have i:k∈M:=b.l m ![aV (bW P) (aW P)] (V1 hF) (fun p=>O (aW P p) p)
  (fun p e=>b.f (cf b c d (b.T m e)) (b.T m e))
  (aU (aT (aY b 3 1 0) (bx b 2 0 1)))
  fun p e _ _=>⟨fun⟨cp,_,I,y⟩=>by
   obtain⟨w,_,a⟩:=jp I;have n:p=w:=(Xj a).1;have s:cp=aW P w:=(Xj a).2
   exact y.trans (by change O cp p=_;rw[s,←n]),
   fun hy=>⟨aW P p,cf b c d (b.T m e),jo ⟨p,e,rfl⟩,hy⟩⟩
 exact cb.mpr ⟨k,i,g,o.symm⟩
private noncomputable def dx(P b a:Z.{u}):Z.{u}:={O b (b9 P),O a (b9 P)}
private lemma dP{M:Set Z.{u}}(k:ZM M){P b a:Z.{u}} (l:P∈M)(j:QP P)(i:b∈M)(e:a∈M)
 (g:QI P b)(d:QI P a) :
 dx P b a∈M∧QI P (dx P b a):=by
 have c:=k.t _ (c7 k l j).1 _ (jH j (dZ j).1);refine⟨k.y (k.f i c) (k.f e c),
  Z0 _ (fun z m=>?_) (fun n p m=>?_)⟩
 · rcases(by simpa[dx] using m:z=O b _∨z=O a _)with rfl|rfl
   · exact⟨b,b9 P,(dZ j).1,rfl⟩
   · exact⟨a,b9 P,(dZ j).1,rfl⟩
 · rcases(by simpa[dx] using m:O n p=O b _∨O n p=O a _)with h|h
   · exact(Xj h).1▸g
   · exact(Xj h).1▸d
private lemma f4{P G b a:Z.{u}}(g:QP P) (i:QG P G) :bb G (dx P b a)={bb G b,bb G a}:=by
 ext y;rw[cc];have d:=gf g i;constructor
 · rintro⟨c,p,_,e,rfl⟩;rcases(by simpa[dx] using e:O c p=O b _∨O c p=O a _)with h|h
   · rw[(Xj h).1];simp
   · rw[(Xj h).1];simp
 · intro f;rcases(by simpa using f:y=bb G b∨y=bb G a)with rfl|rfl
   · exact⟨b,b9 P,d,by simp[dx],rfl⟩
   · exact⟨a,b9 P,d,by simp[dx],rfl⟩
private noncomputable def eV(P a b:Z.{u}):Z.{u}:=dx P (dx P a a) (dx P a b)
private lemma fM{M:Set Z.{u}}(o:ZM M){P a b:Z.{u}} (g:P∈M)(h:QP P)(d:a∈M)(f:b∈M)
 (c:QI P a)(e:QI P b) :
 eV P a b∈M∧QI P (eV P a b)∧∀G,QG P G→bb G (eV P a b)=O (bb G a) (bb G b):=by
 rcases dP o g h d d c c with⟨n,m⟩;rcases dP o g h d f c e with⟨l,k⟩
 rcases dP o g h n l m k with⟨j,i⟩;refine⟨j,i,fun G p=>?_⟩;simp only[eV,f4 h p]
 change _=({{bb G a},{bb G a,bb G b}}:Z.{u});congr 1;ext z;simp
private lemma fP{M:Set Z.{u}}(c:ZM M){n:ℕ}(P t:Fin n) :bs M (fun e=>QI (e P) (e t)):=by
 refine cN (aU (aT (aZ t.succ 0) (bT c 0 (bT c 0 (bp c 2 (aU
  (aT (eu c (Z7 (Z7 (Z7 (Z7 (Z7 P))))) 0) (bx c 2 1 0)))))))) ?_
 intro e he;constructor
 · rintro⟨S,_,ci,I⟩;have a1:∀u,u∈S→QI (e P) u:=fun u=>
    ed.induction (C:=fun u=>u∈S→QI (e P) u) u fun u ih ab=>Z0 u (fun z L=>by
     obtain⟨d,_,p,_,hp,g⟩:=I u ab z L;exact⟨d,p,hp,g⟩)
     (fun d p x=>by obtain⟨bi,f,_,_,_,g⟩:=I u ab _ x;exact ih d ⟨p,x⟩ ((Xj g).1.symm▸f))
   exact a1 (e t) ci
 · intro hN;have a0:∀V:Z.{u},V.IsOrdinal→V∈M→K (QI (e P)) (bB M V)∈M:=fun V=>
    Qf.induction (C:=fun a=>a.IsOrdinal→a∈M→K (QI (e P)) (bB M a)∈M) V fun a ih aF aJ=>by
     refine c.e (cQ M c a aF aJ).1 ![e P] (V1 (he P)) (aU (aT (aZ 1 0) (bT c 0 (bT c 0
      (bp c 2 (aU (aT (eu c 6 0) (bx c 2 1 0))))))))
      fun u hu=>⟨fun ai=>by
       rcases((cQ M c a aF aJ).2 u).mp hu with⟨b2,β,k,aL⟩;have l:=bq aF k;have m:=c.T aJ k
       have h:=eS c l m;let S:=YW u (K (QI (e P)) (bB M β));have cm:=c.o b2 (ih β k l m)
       refine⟨S,cm,Y0 (Q8 rfl),fun w hw z L=>?_⟩;have i:QI (e P) w∧(∀y∈w,y∈bB M β):=by
        rcases Y1 hw with rfl|bo
        · exact⟨ai,fun y hy=>aL hy⟩
        · rcases Xh bo with⟨bm,bn⟩;exact⟨bn,fun y hy=>h w bm hy⟩
       rcases et.mp i.1 with⟨hp,hr⟩;obtain⟨d,p,aj,rfl⟩:=hp z L;have b:=i.2 _ L
       have j:d∈bB M β:=h _ (h _ b (by
        change {d}∈({{d},{d,p}}:Z.{u});simp)) (by simp)
       have av:=(c.a (c.t _ (cQ M c β l m).1 _ b)).2;exact⟨d,Y0 (Q9 (Xi ⟨j,hr d p L⟩)),p,av,aj,rfl⟩,
       fun⟨S,_,ab,I⟩=>(ed.induction (C:=fun w=>w∈S→QI (e P) w) u fun w bj a2=>Z0 w
        (fun z L=>by obtain⟨d,_,p,_,hp,g⟩:=I w a2 z L;exact⟨d,p,hp,g⟩)
        (fun d p x=>by obtain⟨bi,f,_,_,_,g⟩:=I w a2 _ x;exact bj d ⟨p,x⟩ ((Xj g).1.symm▸f))) ab⟩
   obtain⟨V,s,q,ch⟩:=c.ac (e t) (he t);have h:=eS c q s;let S:=K (QI (e P)) (bB M V)
   refine⟨S,a0 V q s,Xi ⟨ch,hN⟩,fun u hu z L=>?_⟩;rcases Xh hu with⟨b1,ai⟩
   rcases et.mp ai with⟨hp,hr⟩;obtain⟨d,p,aj,rfl⟩:=hp z L;have b:=h u b1 L
   have j:d∈bB M V:=h _ (h _ b (by
    change {d}∈({{d},{d,p}}:Z.{u});simp)) (by simp)
   have av:=(c.a (c.t _ (cQ M c V q s).1 _ b)).2;exact⟨d,Xi ⟨j,hr d p L⟩,p,av,aj,rfl⟩
private noncomputable def cz(P:Z.{u}) :Z.{u}→Z.{u}→Z.{u}→Prop:=ed.fix fun f rec e p=>QM P p∧
 (∀b c:Z.{u},∀g:O b c∈f,∀q,QK P q p→QK P q c→∃r,QK P r q∧∃a d:Z.{u},O a d∈e∧QK P r d∧
  rec b ⟨c,g⟩ a r)∧
 (∀a d:Z.{u},O a d∈e→∀q,QK P q p→QK P q d→∃r,QK P r q∧∃b c:Z.{u},∃g:O b c∈f,QK P r c∧
  rec b ⟨c,g⟩ a r)
private lemma ey{P i g p:Z.{u}} :cz P i g p↔QM P p∧(∀d e:Z.{u},O d e∈i→∀q,QK P q p→QK P q e→
 ∃r,QK P r q∧∃c f:Z.{u},O c f∈g∧QK P r f∧cz P d c r)∧
 (∀c f:Z.{u},O c f∈g→∀q,QK P q p→QK P q f→∃r,QK P r q∧∃d e:Z.{u},O d e∈i∧QK P r e∧cz P d c r):=by
 let F:(t:Z.{u})→((s:Z.{u})→(∃p,O s p∈t)→Z.{u}→Z.{u}→Prop)→Z.{u}→Z.{u}→Prop:=fun i rec g p=>QM P p∧
  (∀d e:Z.{u},∀j:O d e∈i,∀q,QK P q p→QK P q e→∃r,QK P r q∧∃c f:Z.{u},O c f∈g∧QK P r f∧
   rec d ⟨e,j⟩ c r)∧
  (∀c f:Z.{u},O c f∈g→∀q,QK P q p→QK P q f→∃r,QK P r q∧∃d e:Z.{u},∃j:O d e∈i,QK P r e∧
   rec d ⟨e,j⟩ c r)
 have k:=congrFun (congrFun (Xd (C:=fun _=>Z.{u}→Z.{u}→Prop) ed F i) g) p
 exact(YV k).trans (W5 fun _=>YO Yu (YR fun _=>YR fun _=>W7 fun _=>YR fun _=>W7 fun _=>W7 fun _=>
  W6 fun _=>W5 fun _=>W6 fun _=>W6 fun _=>⟨fun⟨h,a,b⟩=>⟨h,a,b⟩,fun⟨h,a,b⟩=>⟨h,a,b⟩⟩))
private def fC(P c b p:Z.{u}):Prop:=QM P p∧∀q,QK P q p→∃r,QK P r q∧∃a q₂:Z.{u},O a q₂∈b∧QK P r q₂∧
 cz P c a r
private lemma fW{P b a p m:Z.{u}}(n:QP P) (i:QK P m p)(h:cz P b a p):cz P b a m:=by
 rcases ey.mp h with⟨_,s,o⟩;exact ey.mpr ⟨bY i,fun g k l q c e=>s g k l q (cF n c i) e,
  fun f j l q c d=>o f j l q (cF n c i) d⟩
private lemma iN{P b a p e:Z.{u}}(f:QP P) (d:QK P e p)(h:fC P b a p):fC P b a e:=
 ⟨bY d,fun q c=>h.2 q (cF f c d)⟩
private def eP(P R f e p:Z.{u}):Prop:=QM P p∧(∀b d:Z.{u},O b d∈f→∀q,QK P q p→QK P q d→
 ∃r,QK P r q∧∃a c:Z.{u},O a c∈e∧QK P r c∧O (O b a) r∈R)∧
 (∀a c:Z.{u},O a c∈e→∀q,QK P q p→QK P q c→∃r,QK P r q∧∃b d:Z.{u},O b d∈f∧QK P r d∧O (O b a) r∈R)
private lemma gU{M:Set Z.{u}}(l:ZM M) :
 bs M (fun e:Fin 5→Z.{u}=>eP (e 0) (e 1) (e 2) (e 3) (e 4)):=by
 have aj:∀{m:ℕ}(Rv a b r:Fin m),bs M (fun e:Fin m→Z.{u}=>(O (e a) (e b)).pair (e r)∈e Rv):=
  fun Rv a b r=>cN (aU (aT (bx l 0 a.succ b.succ) (aY l Rv.succ 0 r.succ)))
   fun e he=>⟨fun⟨ab,_,h1,h2⟩=>h1▸h2,fun h=>⟨O (e a) (e b),l.f (he a) (he b),rfl,h⟩⟩
 have aJ:bs M (fun e:Fin 5→Z.{u}=>∀d i:Z.{u},O d i∈e 2→∀q,QK (e 0) q (e 4)→QK (e 0) q i→
  ∃r,QK (e 0) r q∧∃c g:Z.{u},O c g∈e 3∧QK (e 0) r g∧O (O d c) r∈e 1):=by
  refine cN (bl (bl (bE (aY l 4 1 0) (bl (bE (cl l 3 0 7) (bE (cl l 3 0 1) (aU (aT (cl l 4 0 1)
   (aU (aU (aT (aY l 9 1 0) (aT (cl l 6 2 0) (aj 7 5 1 2))))))))))))) ?_
  intro e he;have av:∀{x y},QK (e 0) x y→x∈M:=by
   rintro x _ ⟨X,_,hp,hx,_,_⟩;exact l.t X (l.a (hp▸he 0)).1 x hx
  constructor
  · intro h d i k q ai P;rcases l.a (l.T (he 2) k)with⟨o,I⟩;obtain⟨r,_,V,c,_,g,_,j,p,hR⟩:=
     h d o i I k q (av ai) ai P
    exact⟨r,V,c,g,j,p,hR⟩
  · intro h d _ i _ k q _ ai P;obtain⟨r,V,c,g,j,p,hR⟩:=h d i k q ai P
    rcases l.a (l.T (he 3) j)with⟨n,w⟩;exact⟨r,av V,V,c,n,g,w,j,p,hR⟩
 have aF:bs M (fun e:Fin 5→Z.{u}=>∀c g:Z.{u},O c g∈e 3→∀q,QK (e 0) q (e 4)→QK (e 0) q g→
  ∃r,QK (e 0) r q∧∃d i:Z.{u},O d i∈e 2∧QK (e 0) r i∧O (O d c) r∈e 1):=by
  refine cN (bl (bl (bE (aY l 5 1 0) (bl (bE (cl l 3 0 7) (bE (cl l 3 0 1) (aU (aT (cl l 4 0 1)
   (aU (aU (aT (aY l 8 1 0) (aT (cl l 6 2 0) (aj 7 1 5 2))))))))))))) ?_
  intro e he;have av:∀{x y},QK (e 0) x y→x∈M:=by
   rintro x _ ⟨X,_,hp,hx,_,_⟩;exact l.t X (l.a (hp▸he 0)).1 x hx
  constructor
  · intro h c g j q ai L;rcases l.a (l.T (he 3) j)with⟨n,w⟩;obtain⟨r,_,V,d,_,i,_,k,s,hR⟩:=
     h c n g w j q (av ai) ai L
    exact⟨r,V,d,i,k,s,hR⟩
  · intro h c _ g _ j q _ ai L;obtain⟨r,V,d,i,k,s,hR⟩:=h c g j q ai L
    rcases l.a (l.T (he 2) k)with⟨o,I⟩;exact⟨r,av V,V,d,o,i,I,k,s,hR⟩
 exact aT (eu l 0 4) (aT aJ aF)
private lemma eY{M:Set Z.{u}}(L:ZM M) :bs M (fun e:Fin 4→Z.{u}=>cz (e 0) (e 2) (e 3) (e 1)):=by
 have c:∀{T t σ q:Z.{u}},T.IsTransitive→t∈T→O σ q∈t→σ∈T:=by
  intro T t σ q hT ht h
  exact hT {σ} (hT _ (hT t ht h) (by change {σ}∈({{σ},{σ,q}}:Z.{u});simp)) (Y6 rfl)
 let aF:=fun P i g R:Z.{u}=>i.IsTransitive∧g.IsTransitive∧∀a∈i,∀b∈g,∀q,QM P q→
  (O (O a b) q∈R↔eP P R a b q)
 have aL:∀P i g R,aF P i g R→∀a∈i,∀b∈g,∀q,QM P q→(O (O a b) q∈R↔cz P a b q):=by
  intro P i g R ⟨hT₁,hT₂,hiff⟩ a;refine ed.induction (C:=fun a=>a∈i→∀b∈g,∀q,QM P q→
   (O (O a b) q∈R↔cz P a b q))
   a fun a ih ha b hb q hq=>(hiff a ha b hb q hq).trans ?_
  rw[ey];unfold eP;refine W5 fun _=>YO (YR fun j=>YR fun av=>W7 fun k=>
   YR fun q'=>W7 fun _=>W7 fun _=>W6 fun r=>W5 fun ei=>W6 fun l=>
    W6 fun bm=>W5 fun n=>W5 fun _=>ih j ⟨av,k⟩ (c hT₁ ha k) l (c hT₂ hb n) r (bY ei))
   (YR fun l=>YR fun bm=>W7 fun n=>YR fun q'=>W7 fun _=>W7 fun _=>W6 fun r=>W5 fun ei=>W6 fun j=>
    W6 fun av=>W5 fun k=>W5 fun _=>ih j ⟨av,k⟩ (c hT₁ ha k) l (c hT₂ hb n) r (bY ei))
 have cn:bs M (fun e:Fin 4→Z.{u}=>QM (e 0) (e 1)∧∃i∈M,∃g∈M,∃R∈M,
  e 2∈i∧e 3∈g∧aF (e 0) i g R∧(O (e 2) (e 3)).pair (e 1)∈R):=by
  have c1:∀{m:ℕ}(Rv a b r:Fin m),bs M (fun e:Fin m→Z.{u}=>(O (e a) (e b)).pair (e r)∈e Rv):=
   fun Rv a b r=>cN (aU (aT (bx L 0 a.succ b.succ) (aY L Rv.succ 0 r.succ)))
    fun e he=>⟨fun⟨ab,_,h1,h2⟩=>h1▸h2,fun h=>⟨O (e a) (e b),L.f (he a) (he b),rfl,h⟩⟩
  have c2:bs M (fun e:Fin 4→Z.{u}=>aF (e 0) (e 1) (e 2) (e 3)):=cN (aT (bT L 1 (da L 0 2))
   (aT (bT L 2 (da L 0 3)) (bT L 1 (bT L 3 (bl (bE (eu L 3 0) (bQ (c1 6 2 1 0)
    (b0 (![3,6,2,1,0]) (gU L)))))))))
   fun e he=>W5 fun _=>W5 fun _=>W8 fun a _=>W8 fun b _=>⟨fun h q hq=>by
    have e0:q∈M:=by obtain⟨X,_,gs,df⟩:=hq;exact L.t X (L.a (gs▸he 0)).1 q df
    exact h q e0 hq,
    fun h q _ hq=>h q hq⟩
  exact aT (eu L 0 1) (aU (aU (aU (aT (aZ 5 2) (aT (aZ 6 1)
   (aT (b0 (![3,2,1,0]) c2) (c1 0 5 6 4)))))))
 refine cN cn fun e he=>?_
 constructor
 · rintro⟨hp,i,_,g,_,R,_,h2,h3,cu,ej⟩;exact(aL (e 0) i g R cu (e 2) h2 (e 3) h3 (e 1) hp).mp ej
 · intro hf;have hp:QM (e 0) (e 1):=(ey.mp hf).1;rcases hp with⟨X,le,cv,_⟩
   have er:=(L.a (cv▸he 0)).1;have p:∀q,QM (e 0) q↔q∈X:=fun q=>
    ⟨fun⟨X',_,h',hq⟩=>(Xj (h'.symm.trans cv)).1▸hq,fun hq=>⟨X,le,cv,hq⟩⟩
   obtain⟨d2,cm,ci,fv⟩:=L.ac (e 3) (he 3);let g:=bB M d2;have ai:=(cQ M L d2 ci cm).1
   have y:=eS L ci cm;have en:∀aj:Z.{u},aj.IsOrdinal→aj∈M→K (fun z=>∃a∈bB M aj,∃b∈g,∃q∈X,
    z=O (O a b) q∧cz (e 0) a b q)
    (bf (bf (bB M aj) g) X)∈M:=fun aj=>
    Qf.induction (C:=fun bn=>bn.IsOrdinal→bn∈M→K (fun z=>∃a∈bB M bn,∃b∈g,∃q∈X,
     z=O (O a b) q∧cz (e 0) a b q)
     (bf (bf (bB M bn) g) X)∈M) aj
     fun bn ih bo b1=>by
      have cp:=(cQ M L bn bo b1).1;have fb:=L.d (L.d cp ai) er;refine L.e fb ![e 0,g] (V2 (he 0) ai)
       (aU (aU (aU (aT (aU (aT (bx L 0 3 2) (bx L 4 0 1))) (b0 (![4,0,2,1]) cn)))))
       fun z hz=>by
        obtain⟨ab,gv,q,df,rfl⟩:=jt hz;obtain⟨a,e2,b,ep,rfl⟩:=jt gv
        have dv:=L.T cp e2;have fs:=L.T ai ep;have e0:=L.T er df;constructor
        · rintro⟨a',_,b',_,q',_,e1,fa⟩;rcases Xj e1 with⟨el,rfl⟩;rcases Xj el with⟨rfl,rfl⟩
          rcases((cQ M L bn bo b1).2 a).mp e2 with⟨_,β,a2,ev⟩
          have eg:=bq bo a2;have eh:=L.T b1 a2;have ew:=(cQ M L β eg eh).1;have b2:=eS L eg eh
          have fn:=ih β a2 eg eh;let d1:=K (fun w=>∃u∈bB M β,∃v∈g,∃r∈X,
           w=O (O u v) r∧cz (e 0) u v r) (bf (bf (bB M β) g) X)
          have ee:d1∈M:=fn;let sl:=K (fun w=>∃v∈g,∃r∈X,w=O (O a v) r∧eP (e 0) d1 a v r)
           (bf (bf {a} g) X)
          have e8:sl∈M:=L.e (L.d (L.d (L.x dv) ai) er) ![e 0,d1,a,g,X] (V5 (he 0) ee dv ai er)
           (bp L 4 (bp L 6 (aT (aU (aT (bx L 0 6 2) (bx L 3 0 1)))
            (b0 (![3,4,5,1,0]:Fin 5→Fin 8) (gU L)))))
           fun w _=>W6 fun v=>W5 fun hv=>W6 fun r=>W5 fun _=>and_congr_left fun _=>
            ⟨fun hw=>⟨O a v,L.f dv (L.T ai hv),rfl,hw⟩,fun⟨_,_,h1,h2⟩=>h1▸h2⟩
          have aJ:∀u∈bB M β,∀v∈g,∀r,QM (e 0) r→
           (O (O u v) r∈d1↔cz (e 0) u v r):=fun u hu v hv r hr=>by
           rw[Qs];exact⟨fun⟨_,_,_,_,_,_,_,cx,a0⟩=>by
            rcases Xj cx with⟨h1,rfl⟩;rcases Xj h1 with⟨rfl,rfl⟩;exact a0,
            fun a0=>⟨js ⟨_,js ⟨u,hu,v,hv,rfl⟩,r,(p r).mp hr,rfl⟩,u,hu,v,hv,r,(p r).mp hr,rfl,a0⟩⟩
          have a1:∀u,(∀σ cs,O σ cs∈u→σ∈bB M β)→∀v∈g,∀r,QM (e 0) r→
           (eP (e 0) d1 u v r↔cz (e 0) u v r):=fun u ea v hv r _=>by
           rw[ey];unfold eP;exact W5 fun _=>YO (YR fun j=>YR fun av=>W7 fun k=>
            YR fun q'=>W7 fun _=>W7 fun _=>W6 fun r'=>W5 fun cy=>W6 fun l=>
             W6 fun bm=>W5 fun n=>W5 fun _=>aJ j (ea j av k) l (c y hv n) r' (bY cy))
            (YR fun l=>YR fun bm=>W7 fun n=>YR fun q'=>W7 fun _=>W7 fun _=>
             W6 fun r'=>W5 fun cy=>W6 fun j=>W6 fun av=>W5 fun k=>W5 fun _=>
              aJ j (ea j av k) l (c y hv n) r' (bY cy))
          let i:=YW a (bB M β);have ch:=L.o dv ew;have V:i.IsTransitive:=fun u hu w hw=>
           (Y1 hu).elim (fun h=>Y0 (Q9 (ev (h▸hw)))) (fun h=>Y0 (Q9 (b2 u h hw)))
          let R:=d1∪sl;have e3:=L.s ee e8;have I:∀u∈i,∀v∈g,∀r,QM (e 0) r→
           (O (O u v) r∈R↔cz (e 0) u v r):=fun u hu v hv r hr=>by
           have eb:∀σ cs,O σ cs∈a→σ∈bB M β:=fun σ cs hm=>
            b2 _ (b2 _ (ev hm) (by change {σ}∈({{σ},{σ,cs}}:Z.{u});simp)) (by simp)
           rw[Qu];constructor
           · rintro(h1|h2)
             · obtain⟨u',_,v',_,r',_,cx,a0⟩:=(Xh h1).2;rcases Xj cx with⟨eR,rfl⟩
               rcases Xj eR with⟨rfl,rfl⟩;exact a0
             · obtain⟨v',fR,r',_,cx,f1⟩:=(Xh h2).2;rcases Xj cx with⟨eR,hrr⟩
               rcases Xj eR with⟨hua,hvv⟩;subst hua;subst hvv;subst hrr
               exact(a1 _ eb _ fR _ hr).mp f1
           · intro a0;rcases Y1 hu with rfl|e4
             · exact Q9 (Xi
                ⟨js ⟨_,js ⟨u,by simp,v,hv,rfl⟩,r,(p r).mp hr,rfl⟩,
                 v,hv,r,(p r).mp hr,rfl,(a1 u eb v hv r hr).mpr a0⟩)
             · exact Q8 ((aJ u e4 v hv r hr).mpr a0)
          have cu:aF (e 0) i g R:=⟨V,y,fun u hu v hv r hr=>(I u hu v hv r hr).trans (by
           rw[ey];unfold eP;exact W5 fun _=>YO (YR fun j=>YR fun av=>W7 fun k=>
            YR fun q'=>W7 fun _=>W7 fun _=>W6 fun r'=>W5 fun cy=>W6 fun l=>
             W6 fun bm=>W5 fun n=>W5 fun _=>(I j (c V hu k) l (c y hv n) r' (bY cy)).symm)
            (YR fun l=>YR fun bm=>W7 fun n=>YR fun q'=>W7 fun _=>W7 fun _=>
             W6 fun r'=>W5 fun cy=>W6 fun j=>W6 fun av=>W5 fun k=>W5 fun _=>
              (I j (c V hu k) l (c y hv n) r' (bY cy)).symm))⟩
          exact⟨a,dv,b,fs,q,e0,⟨O a b,L.f dv fs,rfl,rfl⟩,(p q).mpr df,i,ch,g,ai,R,e3,
           Y0 (Q8 rfl),ep,cu,
           (I a (Y0 (Q8 rfl)) b ep q ((p q).mpr df)).mpr fa⟩
        · rintro⟨a',_,b',_,q',_,⟨_,_,h1,h2⟩,f2,i,_,ez,_,R,_,gF,gu,cu,ej⟩;rw[h1]at h2
          rcases Xj h2 with⟨el,rfl⟩;rcases Xj el with⟨rfl,rfl⟩;exact⟨a,e2,b,ep,q,df,rfl,
           (aL (e 0) i ez R cu a gF b gu q f2).mp ej⟩
   obtain⟨aj,bj,bi,fE⟩:=L.ac (e 2) (he 2);let i:=bB M aj;have ch:=(cQ M L aj bi bj).1
   have V:=eS L bi bj;let R:=K (fun z=>∃a∈i,∃b∈g,∃q∈X,z=O (O a b) q∧cz (e 0) a b q) (bf (bf i g) X)
   have e3:R∈M:=en aj bi bj;have I:∀a∈i,∀b∈g,∀q,QM (e 0) q→
    (O (O a b) q∈R↔cz (e 0) a b q):=fun a ha b hb q hq=>
    Qs.trans ⟨fun⟨_,_,_,_,_,_,_,e1,a0⟩=>by
     rcases Xj e1 with⟨h1,rfl⟩;rcases Xj h1 with⟨rfl,rfl⟩;exact a0,
     fun a0=>⟨js ⟨_,js ⟨a,ha,b,hb,rfl⟩,q,(p q).mp hq,rfl⟩,a,ha,b,hb,q,(p q).mp hq,rfl,a0⟩⟩
   refine⟨⟨X,le,cv,‹e 1∈X›⟩,i,ch,g,ai,R,e3,fE,fv,
    ⟨V,y,fun a ha b hb q hq=>(I a ha b hb q hq).trans ?_⟩,
    (I (e 2) fE (e 3) fv (e 1) ⟨X,le,cv,‹e 1∈X›⟩).mpr hf⟩
   rw[ey];unfold eP;exact W5 fun _=>YO (YR fun j=>YR fun av=>W7 fun k=>
    YR fun q'=>W7 fun _=>W7 fun _=>W6 fun r=>W5 fun hr=>W6 fun l=>
     W6 fun bm=>W5 fun n=>W5 fun _=>(I j (c V ha k) l (c y hb n) r (bY hr)).symm)
    (YR fun l=>YR fun bm=>W7 fun n=>YR fun q'=>W7 fun _=>W7 fun _=>W6 fun r=>W5 fun hr=>W6 fun j=>
     W6 fun av=>W5 fun k=>W5 fun _=>(I j (c V ha k) l (c y hb n) r (bY hr)).symm)
private lemma gT{M:Set Z.{u}}(i:ZM M) :bs M (fun e:Fin 4→Z.{u}=>fC (e 0) (e 2) (e 3) (e 1)):=by
 refine cN (aT (eu i 0 1) (bl (bE (cl i 1 0 2) (aU (aT (cl i 2 0 1) (aU (aU (aT (aY i 7 1 0)
  (aT (cl i 4 2 0) (b0 (![4,2,6,1]) (eY i))))))))))) ?_
 intro e o;have m:∀{x y},QK (e 0) x y→x∈M:=by
  rintro x _ ⟨X,_,s,p,_,_⟩;exact i.t X (i.a (s▸o 0)).1 x p
 exact W5 fun _=>⟨fun h q l=>by
  obtain⟨r,_,k,d,_,g,_,c,b,n⟩:=h q (m l) l;exact⟨r,k,d,g,c,b,n⟩,
  fun h q _ l=>by
   obtain⟨r,k,d,g,c,b,n⟩:=h q l;rcases i.a (i.T (o 3) c)with⟨f,j⟩;exact⟨r,m k,k,d,f,g,j,c,b,n⟩⟩
private noncomputable def bF(M:Set Z.{u})(P:Z.{u}) :{n:ℕ}→QF n→Z.{u}→(Fin n→Z.{u})→Prop
 | _,.eq i j,p,env=>cz P (env i) (env j) p
 | _,.mem i j,p,env=>fC P (env i) (env j) p
 | _,.not psi,p,env=>QM P p∧∀q,QK P q p→¬bF M P psi q env
 | _,.imp psi chi,p,env=>QM P p∧∀q,QK P q p→bF M P psi q env→
  ∀b,QK P b q→∃r,QK P r b∧bF M P chi r env
 | _,.all psi,p,env=>QM P p∧∀a∈M,QI P a→
  ∀q,QK P q p→∃r,QK P r q∧bF M P psi r (W9 a env)
private lemma ex{M:Set Z.{u}}{P:Z.{u}}(f:QP P) :∀{n:ℕ}(d:QF n){p g:Z.{u}}(e:Fin n→Z.{u}),
 QK P g p→bF M P d p e→bF M P d g e
 | _,.eq _ _,_,_,_,hle,h=>fW f hle h
 | _,.mem _ _,_,_,_,hle,h=>iN f hle h
 | _,.not _,_,_,_,hle,h=>⟨bY hle,fun q a=>h.2 q (cF f a hle)⟩
 | _,.imp _ _,_,_,_,hle,h=>⟨bY hle,fun q a=>h.2 q (cF f a hle)⟩
 | _,.all _,_,_,_,hle,h=>⟨bY hle,fun i c b q a=>h.2 i c b q (cF f a hle)⟩
private lemma dD{M:Set Z.{u}}(c:ZM M) :∀{n:ℕ}(I:QF n),bs M (fun e:Fin (n+2)→Z.{u}=>
 bF M (e 0) I (e 1) (fun i=>e (Z7 (Z7 i))))
 | _,.eq i j=>b0 (![0,1,(Z7 (Z7 i)),(Z7 (Z7 j))]) (eY c)
 | _,.mem i j=>b0 (![0,1,(Z7 (Z7 i)),(Z7 (Z7 j))]) (gT c)
 | _,.not psi=>
  cN (aT (eu c 0 1) (bl (bE (cl c 1 0 2) (bM (b0
   (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) (dD c psi))))))
   fun e s=>W5 fun _=>⟨fun h q b f=>by
    have L:q∈M:=by rcases b with⟨X,_,p,hq,_,_⟩;exact c.t X (c.a (p▸s 0)).1 q hq
    exact h q L b (by convert f using 1 <;> rfl),
    fun h q _ b f=>h q b (by convert f using 1 <;> rfl)⟩
 | _,.imp psi chi=>
  cN (aT (eu c 0 1) (bl (bE (cl c 1 0 2) (bE (b0 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) (dD c psi))
   (bl (bE (cl c 2 0 1) (aU (aT (cl c 3 0 1)
    (b0 (Wk 3 (Wk 0 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))) (dD c chi))))))))))
   fun e s=>by
    have l:∀{x y},QK (e 0) x y→x∈M:=by rintro x _ ⟨X,_,p,V,_,_⟩;exact c.t X (c.a (p▸s 0)).1 x V
    exact W5 fun _=>⟨fun h q b f P k=>by
     obtain⟨r,_,g,d⟩:=h q (l b) b f P (l k) k;exact⟨r,g,d⟩,
     fun h q _ b f P _ k=>by obtain⟨r,g,d⟩:=h q b f P k;exact⟨r,l g,g,d⟩⟩
 | _,.all psi=>
  cN (aT (eu c 0 1) (bl (bE (fP c 1 0) (bl (bE (cl c 2 0 3) (aU (aT (cl c 3 0 1) (b0
   (Wk 3 (Wk 0 (Wk 2 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i)))))))))
   (dD c psi)))))))))
   fun e s=>by
    have l:∀{x y},QK (e 0) x y→x∈M:=by rintro x _ ⟨X,_,p,V,_,_⟩;exact c.t X (c.a (p▸s 0)).1 x V
    refine W5 fun _=>W8 fun w _=>W7 fun _=>?_
    constructor
    · intro h q b;obtain⟨r,_,o,d⟩:=h q (l b) b;have m:(fun i=>(W9 r (W9 q (W9 w e)):Fin (_+5)→Z.{u})
       (Wk 2 (fun j=>(Z7 (Z7 (Z7 (Z7 (Z7 j)))))) i)) =
       W9 w (fun j=>e (Z7 (Z7 j))):=by
       funext i;refine Wk rfl (fun _=>rfl) i
      exact⟨r,o,m▸(show bF M (e 0) psi r _ from d)⟩
    · intro h q _ b;obtain⟨r,o,d⟩:=h q b;have m:(fun i=>(W9 r (W9 q (W9 w e)):Fin (_+5)→Z.{u})
       (Wk 2 (fun j=>(Z7 (Z7 (Z7 (Z7 (Z7 j)))))) i)) =
       W9 w (fun j=>e (Z7 (Z7 j))):=by
       funext i;refine Wk rfl (fun _=>rfl) i
      exact⟨r,l o,o,show bF M (e 0) psi r _ from m.symm▸d⟩
private lemma gr{M:Set Z.{u}}(l:ZM M){P G:Z.{u}} (c1:P∈M)(hP:QP P)(hG:QJ M P G) :
 ∀{aj ci:Z.{u}},aj∈M→ci∈M→(bb G aj=bb G ci↔∃p∈G,cz P aj ci p):=by
 have hX:=(c7 l c1 hP).1;intro aj;refine ed.induction (C:=fun n=>∀{m},n∈M→m∈M→
  (bb G n=bb G m↔∃p∈G,cz P n m p))
  aj fun n ih {m} x o=>?_
 constructor
 · intro fn;let cu:=fun r:Z.{u}=>∃b d:Z.{u},O b d∈n∧QK P r d∧
    ∀r',QK P r' r→∀c f:Z.{u},O c f∈m→QK P r' f→¬cz P b c r'
   let cs:=fun r:Z.{u}=>∃c f:Z.{u},O c f∈m∧QK P r f∧∀r',QK P r' r→∀b d:Z.{u},O b d∈n→QK P r' d→
    ¬cz P b c r'
   let D:=K (fun r=>cz P n m r∨cu r∨cs r) (bW P);have bm:∀(cx cv:Fin 4)(av:Bool),
    bs M (fun e:Fin 4→Z.{u}=>∃cp qa:Z.{u},O cp qa∈e cx∧QK (e 1) (e 0) qa∧
     ∀r',QK (e 1) r' (e 0)→∀cn qb:Z.{u},O cn qb∈e cv→QK (e 1) r' qb→
      ¬cz (e 1) (if av then cn else cp) (if av then cp else cn) r'):=by
    intro cx cv av;refine cN (aU (aU (aT (aY l cx.succ.succ 1 0) (aT (cl l 3 2 0)
     (bl (bE (cl l 4 0 3) (bl (bl (bE (aY l cv.succ.succ.succ.succ.succ 1 0) (bE (cl l 6 2 0)
       (bM (b0 (fun k:Fin 4=>by match k with
        | ⟨0,_⟩=>exact 6|⟨1,_⟩=>exact 2
        | ⟨2,_⟩=>exact if av then 1 else 4
        | ⟨3,_⟩=>exact if av then 4 else 1) (eY l))))))))))))) ?_
    intro e he;constructor
    · rintro⟨cp,_,qa,_,ej,d2,aJ⟩;refine⟨cp,qa,ej,d2,fun r' bn cn qb ei cm=>?_⟩
      rcases l.a (l.T (he cv) ei)with⟨el,e8⟩;have e4:r'∈M:=by
       rcases bn with⟨X,_,hp,e3,_,_⟩;exact l.t X (l.a (hp▸he 1)).1 r' e3
      have h1:=aJ r' e4 bn cn el qb e8 ei cm
      cases av <;> exact h1
    · rintro⟨cp,qa,ej,d2,aJ⟩;rcases l.a (l.T (he cx) ej)with⟨en,fa⟩
      refine⟨cp,en,qa,fa,ej,d2,fun r' _ bn cn _ qb _ ei cm=>?_⟩;have h1:=aJ r' bn cn qb ei cm
      cases av <;> exact h1
   have fE:D∈M:=l.e hX ![P,n,m] (V3 c1 x o) (b7 (b0 (![1,0,2,3]) (eY l))
    (b7 (bm 2 3 false) (bm 3 2 true)))
    fun _ _=>Yu
   have fv:QD P D:=⟨fun r hr=>jI hP (Xh hr).1,fun p hp=>by
    by_cases hf:cz P n m p
    · exact⟨p,Xi ⟨jH hP hp,Q8 hf⟩,c0 hP hp⟩
    · have fb:=mt ey.mpr hf;by_cases h1:∀b d:Z.{u},O b d∈n→∀q,QK P q p→QK P q d→
       ∃r,QK P r q∧∃c f:Z.{u},O c f∈m∧QK P r f∧cz P b c r
      · have h2:¬ ∀c f:Z.{u},O c f∈m→∀q,QK P q p→QK P q f→
         ∃r,QK P r q∧∃b d:Z.{u},O b d∈n∧QK P r d∧cz P b c r:=
         fun h2=>fb ⟨hp,h1,h2⟩
        have e0:∃q,QK P q p∧cs q:=Q4 fun aJ=>h2 fun c f h q a2 eg=>Q4 fun ew=>
         aJ ⟨q,a2,c,f,h,eg,fun r' bn b d g df eR=>ew ⟨r',bn,b,d,g,df,eR⟩⟩
        rcases e0 with⟨q,a2,e1⟩;exact⟨q,Xi ⟨jH hP (bY a2),Q9 (Q9 e1)⟩,a2⟩
      · have e0:∃q,QK P q p∧cu q:=Q4 fun aJ=>h1 fun b d g q a2 eh=>Q4 fun ew=>
         aJ ⟨q,a2,b,d,g,eh,fun r' bn c f h c2 eR=>ew ⟨r',bn,c,f,h,c2,eR⟩⟩
        rcases e0 with⟨q,a2,e1⟩;exact⟨q,Xi ⟨jH hP (bY a2),Q9 (Q8 e1)⟩,a2⟩⟩
   obtain⟨r,aF,fs⟩:=hG.2 D fE fv;rcases(Xh fs).2 with hf|⟨b,d,g,j,aJ⟩|⟨c,f,h,i,aJ⟩
   · exact⟨r,aF,hf⟩
   · exfalso;have V:=hG.1.2.2.1 r aF d (dG j) j;have ea:bb G b∈bb G m:=fn▸cc.mpr ⟨b,d,V,g,rfl⟩
     obtain⟨c,f,L,h,er⟩:=cc.mp ea;obtain⟨p,cy,ee⟩:=(ih b ⟨d,g⟩ (l.a (l.T x g)).1
      (l.a (l.T o h)).1).mp er
     obtain⟨dv,a0,aL,bo⟩:=hG.1.2.2.2 r aF f L;obtain⟨s,_,I,ep⟩:=hG.1.2.2.2 dv a0 p cy
     exact aJ s (cF hP I aL) c f h (cF hP I bo) (fW hP ep ee)
   · exfalso;have L:=hG.1.2.2.1 r aF f (dG i) i;have ea:bb G c∈bb G n:=fn.symm▸cc.mpr ⟨c,f,L,h,rfl⟩
     obtain⟨b,d,V,g,er⟩:=cc.mp ea;obtain⟨p,cy,ee⟩:=(ih b ⟨d,g⟩ (l.a (l.T x g)).1
      (l.a (l.T o h)).1).mp er.symm
     obtain⟨dv,a0,aL,b1⟩:=hG.1.2.2.2 r aF d V;obtain⟨s,_,I,ep⟩:=hG.1.2.2.2 dv a0 p cy
     exact aJ s (cF hP I aL) b d g (cF hP I b1) (fW hP ep ee)
 · rintro⟨p,cy,ee⟩;rcases ey.mp ee with⟨_,h1,h2⟩;ext y;rw[cc,cc];constructor
   · rintro⟨b,d,V,g,rfl⟩;obtain⟨d1,ai,a1,ch⟩:=hG.1.2.2.2 p cy d V;have bj:=(l.a (l.T x g)).1
     let E:=K (fun r=>∃c f:Z.{u},O c f∈m∧QK P r f∧cz P b c r) (bW P);have e2:E∈M:=l.e hX ![P,b,m]
      (V3 c1 bj o)
      (aU (aU (aT (aY l 5 1 0) (aT (cl l 3 2 0) (b0 (![3,2,4,1]:Fin 4→Fin 6) (eY l))))))
      fun _ _=>⟨fun⟨c,f,h,i,hf⟩=>by
       rcases l.a (l.T o h)with⟨ha,hb⟩;exact⟨c,ha,f,hb,h,i,hf⟩,
       fun⟨c,_,f,_,h,i,hf⟩=>⟨c,f,h,i,hf⟩⟩
     obtain⟨r,aF,ev⟩:=fm l c1 hP (hG.1.1 d1 ai) e2 (fun r hr=>jI hP (Xh hr).1) (fun q ab=>by
      obtain⟨r,eb,w⟩:=h1 b d g q (cF hP ab a1) (cF hP ab ch);exact⟨r,Xi ⟨jH hP (bY eb),w⟩,eb⟩)
      hG ai
     obtain⟨c,f,h,i,ez⟩:=(Xh ev).2;exact⟨c,f,hG.1.2.2.1 r aF f (dG i) i,h,
      (ih b ⟨d,g⟩ bj (l.a (l.T o h)).1).mpr ⟨r,aF,ez⟩⟩
   · rintro⟨c,f,L,h,rfl⟩;obtain⟨d1,ai,a1,b2⟩:=hG.1.2.2.2 p cy f L;have bi:=(l.a (l.T o h)).1
     let E:=K (fun r=>∃b d:Z.{u},O b d∈n∧QK P r d∧cz P b c r) (bW P);have e2:E∈M:=l.e hX ![P,c,n]
      (V3 c1 bi x)
      (aU (aU (aT (aY l 5 1 0) (aT (cl l 3 2 0) (b0 (![3,2,1,4]:Fin 4→Fin 6) (eY l))))))
      fun _ _=>⟨fun⟨b,d,g,j,hf⟩=>by
       rcases l.a (l.T x g)with⟨ha,hb⟩;exact⟨b,ha,d,hb,g,j,hf⟩,
       fun⟨b,_,d,_,g,j,hf⟩=>⟨b,d,g,j,hf⟩⟩
     obtain⟨r,aF,ev⟩:=fm l c1 hP (hG.1.1 d1 ai) e2 (fun r hr=>jI hP (Xh hr).1) (fun q ab=>by
      obtain⟨r,eb,w⟩:=h2 c f h q (cF hP ab a1) (cF hP ab b2);exact⟨r,Xi ⟨jH hP (bY eb),w⟩,eb⟩)
      hG ai
     obtain⟨b,d,g,j,ez⟩:=(Xh ev).2;exact⟨b,d,hG.1.2.2.1 r aF d (dG j) j,g,
      ((ih b ⟨d,g⟩ (l.a (l.T x g)).1 bi).mpr ⟨r,aF,ez⟩).symm⟩
private lemma dh{M:Set Z.{u}}(hM:ZM M){P G:Z.{u}} (aj:P∈M)(L:QP P)(hG:QJ M P G) :
 ∀{n:ℕ}(ch:QF n)(c:Fin n→Z.{u}),(∀i,c i∈M)→(ch.Holds (QO M P G) (fun i=>bb G (c i))↔
  ∃p∈G,bF M P ch p c):=by
 have hX:=(c7 hM aj L).1;have g:∀{n:ℕ}(k:QF n)(c:Fin n→Z.{u}),
  (∀i,c i∈M)→K (fun r=>bF M P k r c) (bW P)∈M:=
  fun k c d=>hM.e hX (W9 P c) (b3 aj d) (b0 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 i))))) (dD hM k))
   fun _ _=>Yu
 intro n ch;induction ch with
 | eq i j=>exact fun c d=>gr hM aj L hG (d i) (d j)
 | mem i j=>
  intro c d;constructor
  · intro dv;obtain⟨m,I,b2,o,eg⟩:=cc.mp dv;obtain⟨p,aF,cx⟩:=(gr hM aj L hG (d i)
     (hM.a (hM.T (d j) o)).1).mp eg
    obtain⟨r,y,cp,l⟩:=hG.1.2.2.2 p aF I b2;exact⟨r,y,hG.1.1 r y,fun q cs=>⟨q,c0 L (bY cs),
     m,I,o,cF L cs l,fW L (cF L cs cp) cx⟩⟩
  · rintro⟨p,aF,hp,b1⟩;let E:=K (fun r=>∃m I:Z.{u},O m I∈c j∧QK P r I∧cz P (c i) m r) (bW P)
    have eh:E∈M:=hM.e hX ![P,c i,c j] (V3 aj (d i) (d j))
     (aU (aU (aT (aY hM 5 1 0) (aT (cl hM 3 2 0) (b0 (![3,2,4,1]:Fin 4→Fin 6) (eY hM))))))
     fun _ _=>⟨fun⟨m,I,o,l,hf⟩=>by
      rcases hM.a (hM.T (d j) o)with⟨ha,hb⟩;exact⟨m,ha,I,hb,o,l,hf⟩,
      fun⟨m,_,I,_,o,l,hf⟩=>⟨m,I,o,l,hf⟩⟩
    obtain⟨r,y,bm⟩:=fm hM aj L hp eh (fun r hr=>jI L (Xh hr).1) (fun q V=>by
     obtain⟨r,a0,w⟩:=b1 q V;exact⟨r,Xi ⟨jH L (bY a0),w⟩,a0⟩) hG aF
    obtain⟨m,I,o,l,bo⟩:=(Xh bm).2;exact cc.mpr ⟨m,I,hG.1.2.2.1 r y I (dG l) l,o,
     (gr hM aj L hG (d i) (hM.a (hM.T (d j) o)).1).mpr ⟨r,y,bo⟩⟩
 | not k ih=>
  intro c d;change ¬k.Holds _ _↔_;rw[ih c d];have hD:K (fun r=>bF M P k r c∨bF M P (.not k) r c)
   (bW P)∈M:=by
   have hu:=hM.s (g k c d) (g (.not k) c d);convert hu using 1;ext r;simp only[Qs,Qu]
   exact⟨fun⟨a,b⟩=>b.elim (fun h=>Q8 ⟨a,h⟩) (fun h=>Q9 ⟨a,h⟩),
    fun h=>h.elim (fun⟨a,b⟩=>⟨a,Q8 b⟩) (fun⟨a,b⟩=>⟨a,Q9 b⟩)⟩
  constructor
  · intro a2;obtain⟨r,y,bn⟩:=hG.2 _ hD ⟨fun r hr=>jI L (Xh hr).1,fun p hp=>by
     by_cases bi:∃q,QK P q p∧bF M P k q c
     · rcases bi with⟨q,V,ab⟩;exact⟨q,Xi ⟨jH L (bY V),Q8 ab⟩,V⟩
     · exact⟨p,Xi ⟨jH L hp,Q9 ⟨hp,fun q V ab=>bi ⟨q,V,ab⟩⟩⟩,c0 L hp⟩⟩
    exact⟨r,y,(Xh bn).2.resolve_left fun hf=>a2 ⟨r,y,hf⟩⟩
  · rintro⟨p,aF,_,a2⟩ ⟨q,a1,ab⟩;obtain⟨r,_,cp,a0⟩:=hG.1.2.2.2 p aF q a1
    exact a2 r cp (ex L k c a0 ab)
 | imp k chi ihp ihq=>
  intro c d;change (k.Holds _ _→chi.Holds _ _)↔_;rw[ihp c d,ihq c d];constructor
  · intro d1;let D:=K (fun r=>bF M P (.imp k chi) r c∨(bF M P k r c∧bF M P (.not chi) r c)) (bW P)
    have c1:D∈M:=by
     have hu:=hM.s (g (.imp k chi) c d) (hM.ak (g k c d) (g (.not chi) c d))
     convert hu using 1;ext r
     simp only[D,Qs,Qu,Qm];exact⟨fun⟨a,b⟩=>b.elim (fun h=>Q8 ⟨a,h⟩) (fun⟨h1,h2⟩=>Q9 ⟨⟨a,h1⟩,a,h2⟩),
      fun h=>h.elim (fun⟨a,b⟩=>⟨a,Q8 b⟩) (fun⟨⟨a,h1⟩,_,h2⟩=>⟨a,Q9 ⟨h1,h2⟩⟩)⟩
    obtain⟨r,y,bn⟩:=hG.2 D c1 ⟨fun r hr=>jI L (Xh hr).1,fun p hp=>by
     by_cases hf:bF M P (.imp k chi) p c
     · exact⟨p,Xi ⟨jH L hp,Q8 hf⟩,c0 L hp⟩
     · have bi:∃q',QK P q' p∧bF M P k q' c∧bF M P (.not chi) q' c:=
        Q4 fun a2=>hf ⟨hp,fun q V ab q' bj=>Q4 fun cu=>a2 ⟨q',cF L bj V,ex L k c bj ab,bY bj,
         fun s c2 cv=>cu ⟨s,c2,cv⟩⟩⟩
       rcases bi with⟨q',cm,h1,h2⟩;exact⟨q',Xi ⟨jH L (bY cm),Q9 ⟨h1,h2⟩⟩,cm⟩⟩
    rcases(Xh bn).2 with hf|⟨cx,cy⟩
    · exact⟨r,y,hf⟩
    · obtain⟨q,a1,ab⟩:=d1 ⟨r,y,cx⟩;obtain⟨s,_,cn,aL⟩:=hG.1.2.2.2 r y q a1
      exact Q7 (cy.2 s cn (ex L chi c aL ab))
  · rintro⟨p,aF,_,b1⟩ ⟨q,a1,ab⟩;obtain⟨s,eb,ee,aL⟩:=hG.1.2.2.2 p aF q a1
    obtain⟨r,y,bm⟩:=fm hM aj L (hG.1.1 s eb) (g chi c d) (fun r hr=>jI L (Xh hr).1) (fun q' df=>by
     obtain⟨r,ci,bo⟩:=b1 s ee (ex L k c aL ab) q' df;exact⟨r,Xi ⟨jH L (bY ci),bo⟩,ci⟩)
     hG eb
    exact⟨r,y,(Xh bm).2⟩
 | all k ih=>
  intro c d;constructor
  · intro ea;let D:=K (fun r=>bF M P (.all k) r c∨∃σ∈M,QI P σ∧bF M P (.not k) r (W9 σ c)) (bW P)
    have c1:D∈M:=hM.e hX (W9 P c) (b3 aj d) (b7
     (b0 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 i))))) (dD hM (.all k)))
     (aU (aT (fP hM 2 0) (b0 (Wk 2 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i))))))) (dD hM (.not k))))))
     fun r _=>YP (W6 fun σ=>W5 fun _=>W5 fun _=>by
      have d2:(fun j=>(W9 σ (W9 r (W9 P c)):Fin (_+3)→Z.{u})
       (Wk 2 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 (Z7 i)))))) j)) =
       W9 P (W9 r (W9 σ c)):=by
       funext j;refine Wk rfl (Wk rfl (Wk rfl (fun _=>rfl))) j
      exact YV (W4 (fun f=>bF M (f 0) (.not k) (f 1) (fun i=>f (Z7 (Z7 i)))) d2.symm))
    obtain⟨r,y,bn⟩:=hG.2 D c1 ⟨fun r hr=>jI L (Xh hr).1,fun p hp=>by
     by_cases hf:bF M P (.all k) p c
     · exact⟨p,Xi ⟨jH L hp,Q8 hf⟩,c0 L hp⟩
     · have bi:∃q,QK P q p∧∃σ∈M,QI P σ∧bF M P (.not k) q (W9 σ c):=
        Q4 fun a2=>hf ⟨hp,fun σ ai aJ q V=>Q4 fun cu=>a2 ⟨q,V,σ,ai,aJ,
         bY V,fun s aL cv=>cu ⟨s,aL,cv⟩⟩⟩
       rcases bi with⟨q,V,w⟩;exact⟨q,Xi ⟨jH L (bY V),Q9 w⟩,V⟩⟩
    rcases(Xh bn).2 with hf|⟨σ,ai,aJ,cy⟩
    · exact⟨r,y,hf⟩
    · exfalso;have av:k.Holds (QO M P G) (fun j=>bb G ((W9 σ c:Fin (_+1)→Z.{u}) j)):=by
       convert ea (bb G σ) (cb.mpr ⟨σ,ai,aJ,rfl⟩) using 1
       funext j;refine Wk rfl (fun _=>rfl) j
      obtain⟨q,a1,ab⟩:=(ih (W9 σ c) (b3 ai d)).mp av;obtain⟨s,_,cn,aL⟩:=hG.1.2.2.2 r y q a1
      exact cy.2 s cn (ex L k (W9 σ c) aL ab)
  · rintro⟨p,aF,hp,b1⟩ x hx;obtain⟨σ,ai,aJ,rfl⟩:=cb.mp hx;obtain⟨r,y,bm⟩:=fm hM aj L hp
     (g k (W9 σ c) (b3 ai d))
     (fun r hr=>jI L (Xh hr).1)
     (fun q V=>by obtain⟨r,a0,bo⟩:=b1 σ ai aJ q V;exact⟨r,Xi ⟨jH L (bY a0),bo⟩,a0⟩)
     hG aF
    have av:=(ih (W9 σ c) (b3 ai d)).mpr ⟨r,y,(Xh bm).2⟩
    convert av using 1;funext j;refine Wk rfl (fun _=>rfl) j
private noncomputable def dr(a:Z.{u}):Z.{u}:=K (fun b=>∃p,O b p∈a) (U (U a))
private lemma dk{b a:Z.{u}} :a∈dr b↔∃p,O a p∈b:=Qs.trans ⟨XH,fun⟨p,hp⟩=>⟨Xn ⟨{a},Xn ⟨O a p,hp,
 by change {a}∈({{a},{a,p}}:Z.{u});simp⟩,by simp⟩,p,hp⟩⟩
private lemma eG{M:Set Z.{u}}(c:ZM M){d:Z.{u}} (b:d∈M):dr d∈M:=c.e (c.h (c.h b)) ![d] (V1 b)
 (aU (aY c 2 1 0))
 fun _ _=>⟨fun⟨p,hp⟩=>⟨p,(c.a (c.T b hp)).2,hp⟩,fun⟨p,_,hp⟩=>⟨p,hp⟩⟩
private lemma dQ{P d c:Z.{u}}(a:QI P d)(b:c∈dr d) :QI P c:=by
 obtain⟨p,e⟩:=dk.mp b;exact(et.mp a).2 c p e
private lemma eZ{M:Set Z.{u}}(jN:QT M){P G:Z.{u}} (I:P∈M)(V:QP P)(hG:QJ M P G) :QT (QO M P G):=by
 have n:ZM M:=⟨jN.2.1,jN.2.2⟩;have hX:=(c7 n I V).1;have g0:=(dZ V).1;have kf:=gf V hG.1
 have bm:=n.T hX (jH V g0);have hD:=fun {x} hx=>de n I V hG.1 (x:=x) hx
 refine⟨iM jN.1 P G,fA n P G,hD n.g,?_,?_,?_,hD n.b,?_,?_,?_⟩
 ·
  intro lu kd ls kc;obtain⟨k2,j8,j7,rfl⟩:=cb.mp kd;obtain⟨k1,j6,j5,rfl⟩:=cb.mp kc
  rcases dP n I V j8 j6 j7 j5 with⟨el,jQ⟩;exact cb.mpr ⟨_,el,jQ,(f4 V hG.1).symm⟩
 ·
  intro x hx;obtain⟨τ,av,ej,rfl⟩:=cb.mp hx;let jO:=dr τ;have a2:=eG n av;let ch:=(bt dr jO).sUnion
  have df:ch∈M:=n.h (n.l a2 ![] (fun i=>Fin.elim0 i) dr (fun L ew=>eG n (n.T a2 ew))
   (bl (bQ (aZ 0 2) (aU (aY n 2 1 0))))
   fun L ew y hO=>by
    have ab:=n.T a2 ew
    exact⟨fun h=>Qx fun π=>⟨fun fb=>dk.mpr (by
     obtain⟨q,_,hq⟩:=(h π (n.T hO fb)).mp fb;exact⟨q,hq⟩),
     fun fb=>by
      obtain⟨q,hq⟩:=dk.mp fb;rcases n.a (n.T ab hq)with⟨f1,ko⟩;exact(h π f1).mpr ⟨q,ko,hq⟩⟩,
     fun hy π _=>by
      subst hy;exact dk.trans ⟨fun⟨q,hq⟩=>⟨q,(n.a (n.T ab hq)).2,hq⟩,fun⟨q,_,hq⟩=>⟨q,hq⟩⟩⟩)
  let υ:=K (fun z=>∃π∈ch,∃r∈bW P,z=O π r∧∃L p q:Z.{u},O L p∈τ∧O π q∈L∧QK P r p∧QK P r q)
   (bf ch (bW P))
  have jA:υ∈M:=n.e (n.d df hX) ![ch,bW P,τ,P] (V4 df hX av I) (bp n 1 (bp n 3 (aT (bx n 2 1 0)
   (aU (aU (aU (aT (aY n 8 2 1) (aT (aY n 2 4 0) (aT (cl n 9 3 1) (cl n 9 3 0))))))))))
   fun _ _=>W6 fun _=>W5 fun _=>W6 fun _=>W5 fun _=>W5 fun _=>⟨fun⟨L,p,q,h1,h2,h3,h4⟩=>by
    rcases n.a (n.T av h1)with⟨ab,kp⟩;exact⟨L,ab,p,kp,q,(n.a (n.T ab h2)).2,h1,h2,h3,h4⟩,
    fun⟨L,_,p,_,q,_,h1,h2,h3,h4⟩=>⟨L,p,q,h1,h2,h3,h4⟩⟩
  have jy:QI P υ:=Z0 υ (fun z hz=>by
   obtain⟨π,_,r,hr,rfl,_⟩:=(Xh hz).2;exact⟨π,r,jI V hr,rfl⟩)
   (fun π r hz=>by
    obtain⟨_,_,_,_,fs,L,p,q,h1,h2,_,_⟩:=(Xh hz).2;rcases Xj fs with⟨rfl,_⟩
    exact(et.mp ((et.mp ej).2 L p h1)).2 π q h2)
  refine cb.mpr ⟨υ,jA,jy,Qx fun w=>?_⟩;rw[Qg,cc];constructor
  · rintro⟨y,hy,hQ⟩;obtain⟨L,p,dv,h1,rfl⟩:=cc.mp hy;obtain⟨π,q,ep,h2,rfl⟩:=cc.mp hQ
    obtain⟨r,aj,d2,bo⟩:=hG.1.2.2.2 p dv q ep;have b2:π∈ch:=Xn
     ⟨dr L,jq ⟨L,dk.mpr ⟨p,h1⟩,rfl⟩,dk.mpr ⟨q,h2⟩⟩
    have ci:=jH V (hG.1.1 r aj);exact⟨π,r,aj,Xi ⟨js ⟨π,b2,r,ci,rfl⟩,
     π,b2,r,ci,rfl,L,p,q,h1,h2,d2,bo⟩,rfl⟩
  · rintro⟨π,r,aj,hz,rfl⟩;obtain⟨_,_,_,_,fs,L,p,q,h1,h2,d2,bo⟩:=(Xh hz).2
    rcases Xj fs with⟨rfl,rfl⟩;exact⟨bb G L,cc.mpr ⟨L,p,hG.1.2.2.1 r aj p (dG d2) d2,h1,rfl⟩,
     cc.mpr ⟨π,q,hG.1.2.2.1 r aj q (dG bo) bo,h2,rfl⟩⟩
 ·
  intro x hx;obtain⟨τ,av,ej,rfl⟩:=cb.mp hx;let D:=dr τ;have ea:=eG n av;let S:=bZ M (bf D (bW P))
  have kY:=n.q (n.d ea hX);let π:=K (fun z=>∃L∈S,∃r∈bW P,z=O L r∧
   bF M P (dA 0 1) r ![L,τ]) (bf S (bW P))
  have f1:π∈M:=n.e (n.d kY hX) ![S,bW P,P,τ] (V4 kY hX I av) (bp n 1 (bp n 3 (aT (bx n 2 1 0)
   (b0 (![5,0,1,6]) (dD n (dA 0 1))))))
   fun _ _=>W6 fun L=>W5 fun _=>W6 fun r=>W5 fun _=>W5 fun _=>by
    have he:![L,τ]=(fun i:Fin 2=>by match i with |⟨0,_⟩=>exact L|⟨1,_⟩=>exact τ):=by
     funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl
    rw[he];rfl
  have kt:∀L∈S,QI P L:=fun L ew=>Z0 L (fun z hz=>by
   obtain⟨o,_,p,hp,rfl⟩:=jt ((jv ew).2 hz);exact⟨o,p,jI V hp,rfl⟩)
   (fun o p hz=>by obtain⟨kj,f2,_,_,hp⟩:=jt ((jv ew).2 hz);exact dQ ej ((Xj hp).1▸f2))
  have kA:QI P π:=Z0 π (fun z hz=>by
   obtain⟨L,_,r,hr,rfl,_⟩:=(Xh hz).2;exact⟨L,r,jI V hr,rfl⟩)
   (fun L r hz=>by obtain⟨kN,hn,_,_,hp,_⟩:=(Xh hz).2;exact(Xj hp).1▸kt kN hn)
  refine⟨bb G π,cb.mpr ⟨π,f1,kA,rfl⟩,fun z=>?_⟩;rw[cc];constructor
  · rintro⟨L,r,aj,hz,rfl⟩;obtain⟨kN,hn,r',_,hp,er⟩:=(Xh hz).2;rcases Xj hp with⟨rfl,rfl⟩
    have ab:=(jv hn).1;have kX:bb G L∈QO M P G:=cb.mpr ⟨L,ab,kt L hn,rfl⟩
    have c2:=(dh n I V hG (dA 0 1) ![L,τ] (V2 ab av)).mpr ⟨r,aj,er⟩
    exact⟨kX,(dt (fA n P G) 0 1 _ kX).mp c2⟩
  · rintro⟨k6,i1⟩;obtain⟨ρ,jE,_,rfl⟩:=cb.mp k6;let L:=K (fun w=>∃o∈D,∃p∈bW P,w=O o p∧
     fC P o ρ p) (bf D (bW P))
    have ab:L∈M:=n.e (n.d ea hX) ![D,bW P,P,ρ] (V4 ea hX I jE) (bp n 1 (bp n 3 (aT (bx n 2 1 0)
     (b0 (![5,0,1,6]) (gT n)))))
     fun _ _=>Yu
    have jB:L∈S:=ju ⟨ab,fun _ h=>(Xh h).1⟩;have i0:bb G L=bb G ρ:=by
     ext y;rw[cc];constructor
     · rintro⟨o,p,dv,hw,rfl⟩;obtain⟨_,ai,_,_,hp,kq⟩:=(Xh hw).2;rcases Xj hp with⟨rfl,rfl⟩
       exact(dh n I V hG (.mem 0 1) ![o,ρ] (V2 (n.T ea ai) jE)).mpr
        ⟨p,dv,show bF M P (.mem 0 1) p ![o,ρ]from kq⟩
     · intro j0;obtain⟨o,_,_,cs,rfl⟩:=cc.mp (i1 j0);have ai:o∈D:=dk.mpr ⟨_,cs⟩
       obtain⟨p,dv,kq⟩:=(dh n I V hG (.mem 0 1) (![o,ρ]:Fin 2→Z.{u}) (V2 (n.T ea ai) jE)).mp
        (show (SetFormula.mem 0 1).Holds (QO M P G) (fun i=>bb G (![o,ρ] i))from j0)
       have kW:=jH V (hG.1.1 p dv);exact⟨o,p,dv,Xi ⟨js ⟨o,ai,p,kW,rfl⟩,o,ai,p,kW,rfl,kq⟩,rfl⟩
    have kz:bb G L∈QO M P G:=cb.mpr ⟨L,ab,kt L jB,rfl⟩
    have c2:(dA 0 1).Holds (QO M P G) (fun i=>bb G (![L,τ] i)):=by
     refine(dt (fA n P G) 0 1 (fun i=>bb G (![L,τ] i)) kz).mpr ?_
     intro y hy;exact i1 (i0▸hy)
    obtain⟨r,aj,er⟩:=(dh n I V hG (dA 0 1) ![L,τ] (V2 ab av)).mp c2;have ci:=jH V (hG.1.1 r aj)
    exact⟨L,r,aj,Xi ⟨js ⟨L,jB,r,ci,rfl⟩,L,jB,r,ci,rfl,er⟩,i0.symm⟩
 ·
  intro k a1 e2 eh a ha;choose aL hpτ using fun i=>cb.mp (eh i);obtain⟨τ,av,ej,rfl⟩:=cb.mp ha
  let D:=dr τ;have ea:=eG n av;let L:=K (fun z=>∃o∈D,∃r∈bW P,z=O o r∧
   (∃q,O o q∈τ∧QK P r q)∧bF M P a1 r (W9 o aL))
   (bf D (bW P))
  have ab:L∈M:=n.e (n.d ea hX) (W9 D (W9 (bW P) (W9 τ (W9 P aL))))
   (b3 ea (b3 hX (b3 av (b3 I fun i=>(hpτ i).1))))
   (bp n 1 (bp n 3 (aT (bx n 2 1 0) (aT (aU (aT (aY n 6 2 0) (cl n 7 1 0)))
    (b0 (Wk 6 (Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 (Z7 (Z7 i))))))))))) (dD n a1))))))
   fun _ _=>W6 fun o=>W5 fun _=>W6 fun r=>W5 fun _=>W5 fun _=>YO
    ⟨fun⟨q,h1,h2⟩=>⟨q,(n.a (n.T av h1)).2,h1,h2⟩,fun⟨q,_,h1,h2⟩=>⟨q,h1,h2⟩⟩
    (by
     have he:(W9 o aL:Fin (_+1)→Z.{u}) =(fun j=>(W9 r (W9 o (W9 P aL)):Fin (_+3)→Z.{u})
      (Wk 1 (fun i=>(Z7 (Z7 (Z7 i)))) j)):=by
      funext j;refine Wk rfl (fun _=>rfl) j
     exact Iff.of_eq (W4 (bF M P a1 r) (by
      funext j;refine Wk rfl (fun _=>rfl) j)))
  have jD:QI P L:=Z0 L (fun z hz=>by
   obtain⟨o,_,r,hr,rfl,_⟩:=(Xh hz).2;exact⟨o,r,jI V hr,rfl⟩)
   (fun o r hz=>by obtain⟨kj,f2,_,_,hp,_⟩:=(Xh hz).2;exact(Xj hp).1▸dQ ej f2)
  refine⟨bb G L,cb.mpr ⟨L,ab,jD,rfl⟩,fun x=>?_⟩;rw[cc];constructor
  · rintro⟨o,r,aj,hz,rfl⟩;obtain⟨_,ai,_,_,hp,⟨q,cs,bo⟩,er⟩:=(Xh hz).2;rcases Xj hp with⟨rfl,rfl⟩
    have c2:=(dh n I V hG a1 (W9 o aL) (b3 (n.T ea ai) fun i=>(hpτ i).1)).mpr ⟨r,aj,er⟩
    refine⟨cc.mpr ⟨o,q,hG.1.2.2.1 r aj q (dG bo) bo,cs,rfl⟩,?_⟩
    convert c2 using 1;funext j;refine Wk rfl (fun i=>(hpτ i).2.2) j
  · rintro⟨bn,lf⟩;obtain⟨o,q,ep,cs,rfl⟩:=cc.mp bn;have ai:o∈D:=dk.mpr ⟨q,cs⟩
    have kJ:a1.Holds (QO M P G) (fun j=>bb G ((W9 o aL:Fin (_+1)→Z.{u}) j)):=by
     convert lf using 1;funext j;refine Wk rfl (fun i=>(hpτ i).2.2.symm) j
    obtain⟨p,dv,jR⟩:=(dh n I V hG a1 (W9 o aL) (b3 (n.T ea ai) fun i=>(hpτ i).1)).mp kJ
    obtain⟨r,aj,bo,d2⟩:=hG.1.2.2.2 q ep p dv;have ci:=jH V (hG.1.1 r aj)
    exact⟨o,r,aj,Xi ⟨js ⟨o,ai,r,ci,rfl⟩,o,ai,r,ci,rfl,⟨q,cs,bo⟩,ex V a1 _ d2 jR⟩,rfl⟩
 ·
  intro k a1 e2 eh a ha ke;choose aL hpτ using fun i=>cb.mp (eh i);obtain⟨τ,av,ej,rfl⟩:=cb.mp ha
  let D:=dr τ;have ea:=eG n av;let idx:=bf D (bW P);have jw:=n.d ea hX
  obtain⟨B,lo,hB⟩:=n.aQ jw (W9 P aL) (b3 I fun i=>(hpτ i).1)
   (R:=fun z ν=>QI P ν∧∃o r:Z.{u},z=O o r∧bF M P a1 r (W9 o (W9 ν aL)))
   (aT (fP n 2 1) (aU (aU (aT (bx n 2 1 0) (b0 (Wk 4 (Wk 0 (Wk 1 (Wk 3
    (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i))))))))))
    (dD n a1))))))
   fun z hz ν _=>W5 fun _=>⟨fun⟨o,_,r,_,hzp,hf⟩=>⟨o,r,hzp,by
    have kr:(fun j=>(W9 r (W9 o (W9 z (W9 ν (W9 P aL)))) :Fin (_+5)→Z.{u}) (Wk 1 (Wk 3
     (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i))))))) j)) =
     W9 o (W9 ν aL):=by
     funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
    exact kr▸(show bF M P a1 r _ from hf)⟩,
    fun⟨o,r,hzp,hf⟩=>by
     rcases n.a (hzp▸n.T jw hz)with⟨hA,ld⟩
     have kr:(fun j=>(W9 r (W9 o (W9 z (W9 ν (W9 P aL)))) :Fin (_+5)→Z.{u}) (Wk 1 (Wk 3
      (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 i))))))) j)) =
      W9 o (W9 ν aL):=by
      funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j
     exact⟨o,hA,r,ld,hzp,show bF M P a1 r _ from kr.symm▸hf⟩⟩
  let B':=K (QI P) B;have e1:B'∈M:=n.e lo ![P] (V1 I) (fP n 1 0) fun _ _=>Yu
  let ky:=bt (fun ν=>O ν (b9 P)) B';have ki:ky∈M:=n.l e1 ![b9 P] (V1 bm)
   (fun ν=>O ν (b9 P)) (fun ν k5=>n.f (n.T e1 k5) bm)
   (bx n 1 0 2) fun _ _ _ _=>Yu
  have kh:QI P ky:=Z0 ky
   (fun z hz=>by obtain⟨ν,_,rfl⟩:=jr hz;exact⟨ν,_,g0,rfl⟩)
   (fun ν _ hz=>by obtain⟨k4,jF,hp⟩:=jr hz;exact(Xj hp).1▸(Xh jF).2)
  let L:=K (fun z=>∃ν∈B',∃r∈bW P,z=O ν r∧bF M P (b8 1 (cO
   (Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 i)))))) a1))
   r (W9 ν (W9 τ aL)))
   (bf B' (bW P))
  let cv:QF (k+2):=b8 1 (cO (Wk 0 (Wk 1 (fun i=>(Z7 (Z7 (Z7 i)))))) a1)
  have ab:L∈M:=n.e (n.d e1 hX) (W9 B' (W9 (bW P) (W9 P (W9 τ aL))))
   (b3 e1 (b3 hX (b3 I (b3 av fun i=>(hpτ i).1))))
   (bp n 1 (bp n 3 (aT (bx n 2 1 0) (b0 (Wk 5 (Wk 0 (Wk 1 (Wk 6
    (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 (Z7 (Z7 i))))))))))))
    (dD n cv)))))
   fun _ _=>W6 fun ν=>W5 fun _=>W6 fun r=>W5 fun _=>W5 fun _=>Iff.of_eq (W4 (bF M P cv r)
    (by funext j;refine Wk rfl (Wk rfl (fun _=>rfl)) j))
  let _:=ki;let _:=kh;have jD:QI P L:=Z0 L (fun z hz=>by
   obtain⟨ν,_,r,hr,rfl,_⟩:=(Xh hz).2;exact⟨ν,r,jI V hr,rfl⟩)
   (fun ν _ hz=>by obtain⟨k4,jF,_,_,hp,_⟩:=(Xh hz).2;exact(Xj hp).1▸(Xh jF).2)
  have eg:∀ν∈M,cv.Holds (QO M P G) (fun j=>bb G ((W9 ν (W9 τ aL):Fin (_+2)→Z.{u}) j))↔
   ∃x∈bb G τ,a1.Holds (QO M P G) (W9 x (W9 (bb G ν) e2)):=by
   intro ν _;simp only[cv,bN,cB];refine⟨fun⟨x,_,bn,hp⟩=>⟨x,bn,?_⟩,
    fun⟨x,bn,hp⟩=>⟨x,fA n P G _ (cb.mpr ⟨τ,av,ej,rfl⟩) x bn,bn,?_⟩⟩
   · convert hp using 1;funext j
     refine Wk rfl (Wk rfl (fun i=>?_)) j;exact(hpτ i).2.2
   · convert hp using 1;funext j
     refine Wk rfl (Wk rfl (fun i=>?_)) j;exact(hpτ i).2.2.symm
  refine⟨bb G L,cb.mpr ⟨L,ab,jD,rfl⟩,fun y=>?_⟩;rw[cc];constructor
  · rintro⟨ν,r,aj,hz,rfl⟩;obtain⟨_,d1,_,_,hp,er⟩:=(Xh hz).2;rcases Xj hp with⟨rfl,rfl⟩
    have eb:=n.T e1 d1;have hh:=(dh n I V hG cv (W9 ν (W9 τ aL))
     (b3 eb (b3 av fun i=>(hpτ i).1))).mpr ⟨r,aj,er⟩
    exact⟨cb.mpr ⟨ν,eb,(Xh d1).2,rfl⟩,(eg ν eb).mp hh⟩
  · rintro⟨kT,x,bn,kU⟩;obtain⟨o,q,ep,cs,rfl⟩:=cc.mp bn;obtain⟨e8,fE,h0,rfl⟩:=cb.mp kT
    have ai:o∈D:=dk.mpr ⟨q,cs⟩;have hA:=n.T ea ai
    have kG:a1.Holds (QO M P G) (fun j=>bb G ((W9 o (W9 e8 aL):Fin (_+2)→Z.{u}) j)):=by
     convert kU using 1;funext j;refine Wk rfl (Wk rfl (fun i=>(hpτ i).2.2.symm)) j
    obtain⟨p,dv,jR⟩:=(dh n I V hG a1 (W9 o (W9 e8 aL)) (b3 hA (b3 fE fun i=>(hpτ i).1))).mp kG
    obtain⟨s,kV,hsq,kn⟩:=hG.1.2.2.2 q ep p dv;have lc:=jH V (hG.1.1 s kV)
    obtain⟨ν,kD,jY,kj,r',fs,lh⟩:=hB (O o s) (js ⟨o,ai,s,lc,rfl⟩) ⟨e8,fE,h0,o,s,rfl,ex V a1 _ kn jR⟩
    rcases Xj fs with⟨rfl,rfl⟩;have d1:ν∈B':=Xi ⟨kD,jY⟩;have eb:=n.T e1 d1
    have hl:a1.Holds (QO M P G) (W9 (bb G o) (W9 (bb G ν) e2)):=by
     have h1:=(dh n I V hG a1 (W9 o (W9 ν aL)) (b3 hA (b3 eb fun i=>(hpτ i).1))).mpr ⟨s,kV,lh⟩
     convert h1 using 1;funext j;refine Wk rfl (Wk rfl (fun i=>(hpτ i).2.2)) j
    have kF:bb G e8=bb G ν:=ke (bb G o) (cc.mpr ⟨o,q,ep,cs,rfl⟩) _ kT _ (cb.mpr ⟨ν,eb,jY,rfl⟩) kU hl
    have kM:cv.Holds (QO M P G) (fun j=>bb G ((W9 ν (W9 τ aL):Fin (_+2)→Z.{u}) j)):=
     (eg ν eb).mpr ⟨bb G o,cc.mpr ⟨o,q,ep,cs,rfl⟩,hl⟩
    obtain⟨r,aj,er⟩:=(dh n I V hG cv (W9 ν (W9 τ aL)) (b3 eb (b3 av fun i=>(hpτ i).1))).mp kM
    have ci:=jH V (hG.1.1 r aj);exact⟨ν,r,aj,Xi ⟨js ⟨ν,d1,r,ci,rfl⟩,ν,d1,r,ci,rfl,er⟩,kF⟩
 ·
  intro a ha lg kg;obtain⟨gv,ei,iz,rfl⟩:=cb.mp ha;have ln:(bb G gv).sUnion∈QO M P G:=by
   let jO:=dr gv;have a2:=eG n ei;let ch:=(bt dr jO).sUnion
   have df:ch∈M:=n.h (n.l a2 ![] (fun i=>Fin.elim0 i) dr (fun L ew=>eG n (n.T a2 ew))
    (bl (bQ (aZ 0 2) (aU (aY n 2 1 0))))
    fun L ew y hO=>by
     have ab:=n.T a2 ew
     exact⟨fun h=>Qx fun π=>⟨fun fb=>dk.mpr (by
      obtain⟨q,_,hq⟩:=(h π (n.T hO fb)).mp fb;exact⟨q,hq⟩),
      fun fb=>by
       obtain⟨q,hq⟩:=dk.mp fb;rcases n.a (n.T ab hq)with⟨f1,ko⟩;exact(h π f1).mpr ⟨q,ko,hq⟩⟩,
      fun hy π _=>by
       subst hy;exact dk.trans ⟨fun⟨q,hq⟩=>⟨q,(n.a (n.T ab hq)).2,hq⟩,fun⟨q,_,hq⟩=>⟨q,hq⟩⟩⟩)
   let υ:=K (fun z=>∃π∈ch,∃r∈bW P,z=O π r∧∃L p q:Z.{u},O L p∈gv∧O π q∈L∧QK P r p∧QK P r q)
    (bf ch (bW P))
   have jA:υ∈M:=n.e (n.d df hX) ![ch,bW P,gv,P] (V4 df hX ei I) (bp n 1 (bp n 3 (aT (bx n 2 1 0)
    (aU (aU (aU (aT (aY n 8 2 1) (aT (aY n 2 4 0) (aT (cl n 9 3 1) (cl n 9 3 0))))))))))
    fun _ _=>W6 fun _=>W5 fun _=>W6 fun _=>W5 fun _=>W5 fun _=>⟨fun⟨L,p,q,h1,h2,h3,h4⟩=>by
     rcases n.a (n.T ei h1)with⟨ab,kp⟩;exact⟨L,ab,p,kp,q,(n.a (n.T ab h2)).2,h1,h2,h3,h4⟩,
     fun⟨L,_,p,_,q,_,h1,h2,h3,h4⟩=>⟨L,p,q,h1,h2,h3,h4⟩⟩
   have jy:QI P υ:=Z0 υ
    (fun z hz=>by obtain⟨π,_,r,hr,rfl,_⟩:=(Xh hz).2;exact⟨π,r,jI V hr,rfl⟩)
    (fun π _ hz=>by
     obtain⟨kO,_,_,_,fs,L,p,q,h1,h2,_,_⟩:=(Xh hz).2
     exact(Xj fs).1▸(et.mp ((et.mp iz).2 L p h1)).2 kO q h2)
   refine cb.mpr ⟨υ,jA,jy,Qx fun w=>?_⟩;rw[Qg,cc];exact⟨fun⟨y,hy,hQ⟩=>by
    obtain⟨L,p,dv,h1,rfl⟩:=cc.mp hy;obtain⟨π,q,ep,h2,rfl⟩:=cc.mp hQ
    obtain⟨r,aj,d2,bo⟩:=hG.1.2.2.2 p dv q ep;have b2:π∈ch:=Xn
     ⟨dr L,jq ⟨L,dk.mpr ⟨p,h1⟩,rfl⟩,dk.mpr ⟨q,h2⟩⟩
    have ci:=jH V (hG.1.1 r aj);exact⟨π,r,aj,Xi ⟨js ⟨π,b2,r,ci,rfl⟩,
     π,b2,r,ci,rfl,L,p,q,h1,h2,d2,bo⟩,rfl⟩,
    fun⟨π,r,aj,hz,hweq⟩=>by
     subst hweq;obtain⟨kO,_,_,_,fs,L,p,q,h1,h2,d2,bo⟩:=(Xh hz).2;rcases Xj fs with⟨rfl,rfl⟩
     exact⟨bb G L,cc.mpr ⟨L,p,hG.1.2.2.1 r aj p (dG d2) d2,h1,rfl⟩,
      cc.mpr ⟨π,q,hG.1.2.2.1 r aj q (dG bo) bo,h2,rfl⟩⟩⟩
  obtain⟨jP,gF,bi,hg⟩:=cb.mp ln;let DU:=dr jP;have b1:=eG n gF
  obtain⟨α,cp,ee,f,lk,cy,_,lj⟩:=n.al b1;let a0:=bt (fun ξ=>(eV P (aW P ξ) (Y f ξ)).pair (b9 P)) α
  have k0:QI P a0:=Z0 a0
   (fun z hz=>by obtain⟨ξ,_,rfl⟩:=jr hz;exact⟨_,_,g0,rfl⟩)
   (fun L _ hz=>by
    obtain⟨ξ,aF,hp⟩:=jr hz;exact(Xj hp).1▸(fM n I V (cf n I V (n.T cp aF)) (n.T b1 (aX cy aF))
     (dE V ξ) (dQ bi (aX cy aF))).2.1)
  obtain⟨aJ,jV,_,cn,hJ⟩:=n.X cp ee (fun t=>K (fun w=>∃u v:Z.{u},O u v∈t∧w=O v (b9 P))
   (bf (U (U t)) {b9 P}))
   (fun t hd=>n.e (n.d (n.h (n.h hd)) (n.x bm)) ![t,b9 P] (V2 hd bm)
    (aU (aU (aT (aY n 3 1 0) (bx n 2 0 4))))
    fun _ _=>⟨fun⟨u,v,h1,h2⟩=>by
     rcases n.a (n.T hd h1)with⟨el,hR⟩;exact⟨u,el,v,hR,h1,h2⟩,
     fun⟨u,_,v,_,h1,h2⟩=>⟨u,v,h1,h2⟩⟩)
   ⟨1,Q3 (bl (bQ (aZ 0 2) (aU (aU (aT (aY n 3 1 0) (bx n 2 0 5))))) :
    bs M (fun e:Fin 3→Z.{u}=>∀w∈M,w∈e 1↔∃u∈M,∃v∈M,O u v∈e 0∧w=O v (e 2))),
    ![b9 P],fun i=>by match i with |⟨0,_⟩=>exact bm,
    fun t hd y hO=>by
     have kn:=Q2 (bl (bQ (aZ 0 2) (aU (aU (aT (aY n 3 1 0) (bx n 2 0 5))))) :
      bs M (fun e:Fin 3→Z.{u}=>∀w∈M,w∈e 1↔∃u∈M,∃v∈M,O u v∈e 0∧w=O v (e 2)))
      ![t,y,b9 P] (V3 hd hO bm)
     refine kn.trans ⟨fun h=>Qx fun w=>?_,fun hy w _=>?_⟩
     · rw[Qs];constructor
       · intro hQ;obtain⟨u,_,v,_,h1,hw⟩:=(h w (n.T hO hQ)).mp hQ
         change w=O v (b9 P)at hw;rw[hw];exact⟨js ⟨v,Xn ⟨{u,v},Xn
          ⟨_,h1,by change {u,v}∈({{u},{u,v}}:Z.{u});simp⟩,by simp⟩,
          _,by simp,rfl⟩,u,v,h1,rfl⟩
       · rintro⟨_,u,v,h1,hw⟩;rw[hw];rcases n.a (n.T hd h1)with⟨el,hR⟩
         exact(h _ (n.f hR bm)).mpr ⟨u,el,v,hR,h1,rfl⟩
     · subst hy;exact⟨fun hw=>by
        have kl:w∈K (fun w=>∃u v:Z.{u},O u v∈t∧w=O v (b9 P)) (bf (U (U t)) {b9 P}):=hw
        rcases Xh kl with⟨_,u,v,h1,h2⟩;rcases n.a (n.T hd h1)with⟨el,hR⟩;exact⟨u,el,v,hR,h1,h2⟩,
        fun⟨u,_,v,_,h1,hw⟩=>by
         have kl:w=O v (b9 P):=hw;rw[kl];have hH:O v (b9 P)∈K
          (fun w=>∃u v:Z.{u},O u v∈t∧w=O v (b9 P))
          (bf (U (U t)) {b9 P}):=
          Xi ⟨js ⟨v,Xn ⟨{u,v},Xn ⟨_,h1,by
           change {u,v}∈({{u},{u,v}}:Z.{u});simp⟩,
           by simp⟩,_,by simp,rfl⟩,u,v,h1,rfl⟩
         exact hH⟩⟩
  have hL:∀ξ∈α,Y aJ ξ=aW P ξ:=fun ξ=>Qf.induction (C:=fun x=>x∈α→Y aJ x=aW P x) ξ fun x ih hx=>by
   rw[hJ x hx];ext w;rw[Qs,es];constructor
   · rintro⟨_,u,v,lb,rfl⟩;rcases bJ.mp lb with⟨j1,u',jL,_,hp⟩;rcases Xj hp with⟨rfl,_⟩
     have gs:=Xq.isTransitive ee x hx jL;have ez:∃c,O u c∈aJ:=⟨v,j1⟩;have hU:O u (Y aJ u)∈aJ:=by
      classical change O u (dite _ _ _)∈aJ;rw[W0 ez];exact Q2 ez
     have hv:=((cn u gs).unique j1 hU).trans (ih u jL gs);exact⟨u,jL,by rw[hv]⟩
   · rintro⟨u,km,rfl⟩;have gs:=Xq.isTransitive ee x hx km;obtain⟨jx,gR,_⟩:=cn u gs
     have ez:∃c,O u c∈aJ:=⟨jx,gR⟩;have hU:O u (Y aJ u)∈aJ:=by
      classical change O u (dite _ _ _)∈aJ;rw[W0 ez];exact Q2 ez
     have hH:O u (aW P u)∈be aJ x:=bJ.mpr ⟨ih u km gs▸hU,u,km,_,rfl⟩
     exact⟨js ⟨aW P u,Xn ⟨{u,aW P u},
      Xn ⟨_,hH,by change {_,_}∈({{_},{_,_}}:Z.{u});simp⟩,
      by simp⟩,_,by simp,rfl⟩,u,aW P u,hH,rfl⟩
  have jU:a0∈M:=by
   have e3:∀{m:ℕ}(r a b top:Fin m),bs M (fun e:Fin m→Z.{u}=>e r={O (e a) (e top),O (e b) (e top)}):=
    fun r a b top=>cN (aU (aU (aT (bx n 1 (Z7 (Z7 a)) (Z7 (Z7 top)))
     (aT (bx n 0 (Z7 (Z7 b)) (Z7 (Z7 top))) (bl (bQ (aZ 0 (Z7 (Z7 (Z7 r))))
      (b7 (cJ 0 2) (cJ 0 1))))))))
     fun e he=>⟨fun⟨p₁,hp₁M,p₂,hp₂M,h1,h2,hall⟩=>Qx fun z=>⟨fun hz=>by
      rcases(hall z (n.T (he r) hz)).mp hz with kS|kR
      · change z=p₁ at kS;change p₁=O (e a) (e top)at h1;rw[kS,h1];simp
      · change z=p₂ at kR;change p₂=O (e b) (e top)at h2;rw[kR,h2];simp,
      fun hz=>by
       rcases(by simpa using hz:z=_∨z=_)with rfl|rfl
       · change p₁=O (e a) (e top)at h1;rw[←h1];exact(hall p₁ hp₁M).mpr (Q8 rfl)
       · change p₂=O (e b) (e top)at h2;rw[←h2];exact(hall p₂ hp₂M).mpr (Q9 rfl)⟩,
      fun hr=>⟨_,n.f (he a) (he top),_,n.f (he b) (he top),rfl,rfl,
       fun z _=>by change z∈e r↔z=O (e a) (e top)∨z=O (e b) (e top);rw[hr];exact Qn.trans (YP Q1)⟩⟩
   refine n.l cp ![aJ,f,b9 P] (V3 jV lk bm) (fun ξ=>(eV P (aW P ξ) (Y f ξ)).pair (b9 P))
    (fun ξ aF=>n.f (fM n I V (cf n I V (n.T cp aF)) (n.T b1 (aX cy aF))
     (dE V ξ) (dQ bi (aX cy aF))).1 bm)
    (aU (aU (aU (aU (aU (aT (aY n 7 5 4) (aT (aY n 8 5 3) (aT (e3 2 4 4 9) (aT (e3 1 4 3 9)
     (aT (e3 0 2 1 9) (bx n 6 0 9)))))))))))
    fun ξ aF y _=>by
     have kC:=n.T cp aF;have cu:=cf n I V kC;have g2:=n.T b1 (aX cy aF)
     have j3:=(dP n I V cu cu (dE V ξ) (dE V ξ)).1;have j2:=(dP n I V cu g2 (dE V ξ)
      (dQ bi (aX cy aF))).1
     have kK:=(dP n I V j3 j2 (dP n I V cu cu (dE V ξ) (dE V ξ)).2 (dP n I V cu g2 (dE V ξ)
      (dQ bi (aX cy aF))).2).1
     obtain⟨jx,gR,_⟩:=cn ξ aF;have ez:∃c,O ξ c∈aJ:=⟨jx,gR⟩
     have hU:O ξ (aW P ξ)∈aJ:=hL ξ aF▸by
      classical change O ξ (dite _ _ _)∈aJ;rw[W0 ez];exact Q2 ez
     constructor
     · rintro⟨jX,_,kZ,_,u1,_,u2,_,op,_,h1,h2,h3,h4,h5,h6⟩;have hc:=(cn ξ aF).unique h1 hU
       have ll:=jG cy aF h2;have lp:op=dx P u1 u2:=h5;have lr:u1=dx P jX jX:=h3
       have lq:u2=dx P jX kZ:=h4;have lm:jX=aW P ξ:=hc;have li:kZ=Y f ξ:=ll
       exact(show y=O op (b9 P)from h6).trans
        (by rw[lp,lq,lr,lm,li];rfl)
     · intro hy;exact⟨_,cu,_,g2,_,j3,_,j2,_,kK,hU,a6 cy aF,rfl,rfl,rfl,hy⟩
  let en:=bb G a0;have c1:∀z,z∈en↔∃ξ∈α,z=O ξ (bb G (Y f ξ)):=by
   intro z;rw[cc];constructor
   · rintro⟨L,_,_,hz,rfl⟩;obtain⟨ξ,aF,hp⟩:=jr hz;rcases Xj hp with⟨rfl,_⟩;refine⟨ξ,aF,?_⟩
     rw[(fM n I V (cf n I V (n.T cp aF)) (n.T b1 (aX cy aF)) (dE V ξ)
      (dQ bi (aX cy aF))).2.2 G hG.1,
      du V hG.1 ξ]
   · rintro⟨ξ,aF,rfl⟩;exact⟨eV P (aW P ξ) (Y f ξ),b9 P,kf,jq ⟨ξ,aF,rfl⟩,by
      rw[(fM n I V (cf n I V (n.T cp aF)) (n.T b1 (aX cy aF)) (dE V ξ)
       (dQ bi (aX cy aF))).2.2 G hG.1,
       du V hG.1 ξ]⟩
  let cx:QF 4:=b8 1 (bu (.mem 1 0) (b8 3 (bu (bU 5 0 2)
   (cq 0 (.all (.imp (bU 7 1 0) (.not (.mem 0 3))))))))
  let e0:Fin 3→Z.{u}:=![gv,aW P α,a0];have g1:∀i,e0 i∈M:=fun i=>by match i with
   | ⟨0,_⟩=>exact ei|⟨1,_⟩=>exact cf n I V cp|⟨2,_⟩=>exact jU
  let hN:=K (fun z=>∃o∈DU,∃r∈bW P,z=O o r∧(∃q,O o q∈jP∧QK P r q)∧bF M P cx r (W9 o e0))
   (bf DU (bW P))
  have ka:hN∈M:=n.e (n.d b1 hX) (W9 DU (W9 (bW P) (W9 jP (W9 P e0))))
   (b3 b1 (b3 hX (b3 gF (b3 I g1))))
   (bp n 1 (bp n 3 (aT (bx n 2 1 0) (aT (aU (aT (aY n 6 2 0) (cl n 7 1 0))) (b0 (Wk 6 (Wk 0 (Wk 1
    (fun i=>(Z7 (Z7 (Z7 (Z7 (Z7 (Z7 (Z7 i)))))))))))
    (dD n cx))))))
   fun _ _=>W6 fun o=>W5 fun _=>W6 fun r=>W5 fun _=>W5 fun _=>YO
    ⟨fun⟨q,h1,h2⟩=>⟨q,(n.a (n.T gF h1)).2,h1,h2⟩,fun⟨q,_,h1,h2⟩=>⟨q,h1,h2⟩⟩
    (Iff.of_eq (W4 (bF M P cx r)
     (by funext j;refine Wk rfl (fun _=>rfl) j)))
  have j9:QI P hN:=Z0 hN
   (fun z hz=>by obtain⟨o,_,r,hr,rfl,_⟩:=(Xh hz).2;exact⟨o,r,jI V hr,rfl⟩)
   (fun o _ hz=>by obtain⟨kj,f2,_,_,hp,_⟩:=(Xh hz).2;exact(Xj hp).1▸dQ bi f2)
  have hm:∀w,w∈bb G hN↔w∈bb G jP∧∃x∈bb G gv,w∈x∧∃ξ∈α,bb G (Y f ξ)=w∧∀ζ∈ξ,bb G (Y f ζ)∉x:=by
   intro w;have jM:=fA n P G
   have fR:∀o∈DU,cx.Holds (QO M P G) (fun j=>bb G ((W9 o e0:Fin (_+1)→Z.{u}) j))↔
    ∃x∈bb G gv,bb G o∈x∧∃ξ∈α,bb G (Y f ξ)=bb G o∧∀ζ∈ξ,bb G (Y f ζ)∉x:=by
    intro o kQ;have jZ:bb G o∈QO M P G:=cb.mpr ⟨o,n.T b1 kQ,dQ bi kQ,rfl⟩
    have cm:∀{m:ℕ}(fv a b:Fin m)(ev:Fin m→Z.{u}),ev a∈QO M P G→ev b∈QO M P G→
     ((bU fv a b).Holds (QO M P G) ev↔O (ev a) (ev b)∈ev fv):=
     fun fv a b ev jS ks=>(br _ _).trans ⟨fun⟨pr,hE,h⟩=>by
      rcases(a7 _ _ _).mp h with⟨h1,h2⟩;have hS:∀u∈QO M P G,∀v∈QO M P G,({u,v}:Z.{u})∈QO M P G:=by
       intro u hu v hv;obtain⟨t1,kx,kw,rfl⟩:=cb.mp hu;obtain⟨t2,kv,ku,rfl⟩:=cb.mp hv
       rcases dP n I V kx kv kw ku with⟨el,jQ⟩;exact cb.mpr ⟨_,el,jQ,(f4 V hG.1).symm⟩
      exact(bR jM hS 0 a.succ b.succ _ hE jS ks).mp h1▸h2,
      fun h2=>by
       have hS:∀u∈QO M P G,∀v∈QO M P G,({u,v}:Z.{u})∈QO M P G:=by
        intro u hu v hv;obtain⟨t1,kx,kw,rfl⟩:=cb.mp hu;obtain⟨t2,kv,ku,rfl⟩:=cb.mp hv
        rcases dP n I V kx kv kw ku with⟨el,jQ⟩;exact cb.mpr ⟨_,el,jQ,(f4 V hG.1).symm⟩
       have hE:O (ev a) (ev b)∈QO M P G:=
        hS _ (by have hs:({ev a}:Z.{u})={ev a,ev a}:=by ext z;simp
                 exact hs▸hS _ jS _ jS) _ (hS _ jS _ ks)
       exact⟨_,hE,(a7 _ _ _).mpr ⟨(bR jM hS 0 a.succ b.succ _ hE jS ks).mpr rfl,h2⟩⟩⟩
    have j4:bb G (aW P α)=α:=du V hG.1 α;rw[bN];constructor
    · rintro⟨x,_,bn,h⟩;rcases(a7 _ _ _).mp h with⟨fn,h⟩;obtain⟨ξ,ht,bj,h⟩:=(bN _ _ _).mp h
      have hi:ξ∈α:=j4▸(show ξ∈bb G (aW P α)from bj);rcases(a7 _ _ _).mp h with⟨kB,hF⟩
      have kb:O ξ (bb G o)∈en:=(cm 5 0 2 _ ht jZ).mp kB;obtain⟨_,_,hp⟩:=(c1 _).mp kb
      rcases Xj hp with⟨rfl,gu⟩;refine⟨x,bn,fn,ξ,hi,gu.symm,fun ζ hb jK=>?_⟩
      have fa:=Xq.isTransitive ee ξ hi hb;have hC:=hD (n.T cp fa)
      have jW:bb G (Y f ζ)∈QO M P G:=cb.mpr ⟨_,n.T b1 (aX cy fa),dQ bi (aX cy fa),rfl⟩
      rw[b5]at hF;exact hF ζ hC hb _ jW ((cm 7 1 0 _ hC jW).mpr ((c1 _).mpr ⟨ζ,fa,rfl⟩)) jK
    · rintro⟨x,bn,fn,ξ,bj,gu,hF⟩;have k7:=jM _ (cb.mpr ⟨gv,ei,iz,rfl⟩) x bn
      have ht:=hD (n.T cp bj);refine⟨x,k7,bn,(a7 _ _ _).mpr ⟨fn,(bN _ _ _).mpr
       ⟨ξ,ht,show ξ∈bb G (aW P α)from j4.symm▸bj,(a7 _ _ _).mpr
        ⟨(cm 5 0 2 _ ht jZ).mpr ((c1 _).mpr ⟨ξ,bj,W4 (ξ.pair ·) gu.symm⟩),?_⟩⟩⟩⟩
      rw[b5];intro ζ hC hb v jW kE;obtain⟨kP,_,hp⟩:=(c1 _).mp ((cm 7 1 0 _ hC jW).mp kE)
      have hζ':ζ=kP:=(Xj hp).1;have la:v=bb G (Y f kP):=(Xj hp).2
      subst hζ';intro k9;exact hF ζ hb (la▸k9)
   rw[cc];constructor
   · rintro⟨o,r,aj,hz,rfl⟩;obtain⟨_,ai,_,_,hp,⟨q,hT,bo⟩,er⟩:=(Xh hz).2;rcases Xj hp with⟨rfl,rfl⟩
     exact⟨cc.mpr ⟨o,q,hG.1.2.2.1 r aj q (dG bo) bo,hT,rfl⟩,
      (fR o ai).mp ((dh n I V hG cx (W9 o e0) (b3 (n.T b1 ai) g1)).mpr ⟨r,aj,er⟩)⟩
   · rintro⟨kk,ez⟩;obtain⟨o,q,ep,hT,rfl⟩:=cc.mp kk;have ai:o∈DU:=dk.mpr ⟨q,hT⟩
     obtain⟨p,dv,jR⟩:=(dh n I V hG cx (W9 o e0) (b3 (n.T b1 ai) g1)).mp ((fR o ai).mpr ez)
     obtain⟨r,aj,bo,d2⟩:=hG.1.2.2.2 q ep p dv;have ci:=jH V (hG.1.1 r aj)
     exact⟨o,r,aj,Xi ⟨js ⟨o,ai,r,ci,rfl⟩,o,ai,r,ci,rfl,⟨q,hT,bo⟩,ex V cx _ d2 jR⟩,rfl⟩
  refine⟨bb G hN,cb.mpr ⟨hN,ka,j9,rfl⟩,fun x bn=>?_⟩;have iv:∃e4∈α,bb G (Y f e4)∈x:=by
   have hw:∃w,w∈x:=Q4 fun h=>lg x bn (Qx fun z=>⟨fun hz=>Q7 (h ⟨z,hz⟩),fun hz=>(Qe z hz).elim⟩)
   rcases hw with⟨w,fn⟩;have kk:w∈bb G jP:=hg▸Xn ⟨x,bn,fn⟩;obtain⟨o,_,_,hT,rfl⟩:=cc.mp kk
   obtain⟨e4,jT,gu⟩:=lj o (dk.mpr ⟨_,hT⟩);exact⟨e4,jT,gu.symm▸fn⟩
  rcases iv with⟨e4,eR,hW⟩;obtain⟨ξ,_,⟨bj,ho⟩,hj⟩:=fq (P:=fun b=>b∈α∧bb G (Y f b)∈x)
   (bq ee eR) ⟨eR,hW⟩
  refine⟨bb G (Y f ξ),⟨ho,(hm _).mpr ⟨hg▸Xn ⟨x,bn,ho⟩,x,bn,ho,ξ,bj,rfl,
   fun ζ hb jK=>hj ζ hb ⟨Xq.isTransitive ee ξ bj hb,jK⟩⟩⟩,?_⟩
  rintro w ⟨fn,k8⟩;obtain⟨_,x',kH,kI,k3,hk,rfl,hZ⟩:=(hm w).mp k8;have hxx:x'=x:=Q4 fun kL=>
   kg x' kH x bn kL _ ⟨kI,fn⟩
  subst hxx;rcases cA (bq ee hk) (bq ee bj)with
   hlt|rfl|hgt
  · exact Q7 (hj k3 hlt ⟨hk,fn⟩)
  · rfl
  · exact Q7 (hZ ξ hgt ho)
private def f9(M:Set Z.{u})(P:Z.{u}):Prop:=∀A∈M,(∀p∈A,QM P p)→
 (∀p∈A,∀q∈A,p≠q→¬ ∃r,QK P r p∧QK P r q)→
 QC M A
private noncomputable def dn(M:Set Z.{u})(X:Z.{u}):Z.{u}:=K (fun a=>QC M a) (bZ M X)
private lemma b6{M:Set Z.{u}}{X a:Z.{u}} :a∈dn M X↔QX M X a:=by rw[dn,Qs,bv];exact and_assoc
private lemma jz{M:Set Z.{u}}{X a:Z.{u}}:a∈dn M X→a∈M∧a⊆X∧QC M a:=b6.mp
private lemma ZM.ay{M:Set Z.{u}}(c:ZM M) {X:Z.{u}}(e:X∈M):dn M X∈M:=c.k (c.q e) _ ⟨1,f3 1 0,![Q],
 fun i=>by match i with |⟨0,_⟩=>exact c.b,
 fun a d=>(gY c 1 0 ![a,Q] rfl (jv d).1).symm⟩
private lemma iE{M:Set Z.{u}}(c:ZM M) {X:Z.{u}}(e:X∈M):IsStationaryIn M X (dn M X):=
 ⟨c.ay e,fun _ h=>jz h,fun C d=>by
  obtain⟨b,a,_⟩:=d.2.2.1 ∅ ⟨c.g,fun _ h=>(Qe _ h).elim,Q8 rfl⟩;exact⟨b,b6.mpr (d.2.1 b a),a⟩⟩
private lemma gN{W:Set Z.{u}}(m:QT W) {R X J:Z.{u}}(j:R∈W)(P:QP R)(g:QR W R)
 (i:X∈W)(k:¬QC W X)(o:QJ W R J) :
 ¬QC (QO W R J) X:=by
 intro w;have y:ZM (QO W R J):=⟨(eZ m j P o).2.1,(eZ m j P o).2.2⟩;have l:ZM W:=⟨m.2.1,m.2.2⟩
 have d:=de l j P o.1 i;have e:=g X i k _ (iE l i) J o;have f:QL (QO W R J) X {X}:=⟨y.x d,
  fun b L=>by rw[Q1.mp L];exact⟨d,fun _ h=>h,w⟩,
  fun _ ha=>⟨X,Y6 rfl,ha.2.1⟩,
  fun V _ c _=>⟨X,Y6 rfl,fun x=>⟨fun I=>⟨∅,QZ,X,Q1.mp (aX c QZ)▸a6 c QZ,I⟩,fun⟨n,hn,bn,hnb,I⟩=>by
   have L:=jG c hn hnb;have p:=Q1.mp (aX c hn);rwa[L,p]at I⟩⟩⟩
 obtain⟨a,q,s⟩:=e.2.2 {X} f;exact k (jz (Q1.mp s▸q)).2.2
private lemma i5{W:Set Z.{u}}(q:ZM W) {X C:Z.{u}}(ep:X∈W)(aL:QL W X C) :∃g∈W,Qq g (bk X) (dn W X)∧
 ∀d,QX W X d→(∀u∈bk d,Y g u⊆d)→d∈C:=by
 let cs:=dn W X;have gR:=q.ay ep;have cn:=aL.1;let aF:=fun a:Z.{u}=>K (fun b=>a⊆b) C
 have ew:∀a∈cs,aF a∈W:=fun a ha=>q.e cn ![a] (V1 ((jz ha).1)) (da q 1 0) fun _ _=>Yu
 let j9:=bt aF cs;have hg:j9∈W:=q.l gR ![C] (V1 cn)
  aF ew (bl (bQ (aZ 0 2) (aT (aZ 0 3) (da q 1 0))))
  fun a _ y i1=>⟨fun h=>Qx fun b=>⟨fun iv=>Xi ((h b (q.T i1 iv)).mp iv),
   fun hb=>(h b (q.T cn (Xh hb).1)).mpr (Xh hb)⟩,
   fun hy b _=>by subst hy;exact Qs⟩
 obtain⟨ch,hN,g0,jZ⟩:=q.S hg fun s hs=>by
  obtain⟨a,ha,rfl⟩:=jr hs;obtain⟨b,hC,j4⟩:=aL.2.2.1 a (jz ha);exact fun he=>Qe b (he▸Xi ⟨hC,j4⟩)
 let en:=fun a:Z.{u}=>Y ch (aF a);have gv:∀a∈cs,en a∈C∧a⊆en a:=fun a ha=>Xh (jZ _ (jq ⟨a,ha,rfl⟩))
 let fs:=bk X;have hL:=q.G ep;let ai:ℕ→Z.{u}→Z.{u}:=fun n=>X5 (fun _=>en ∅)
  (fun k ih u=>en (bt (Y u) (aS (k+1))∪ih (be u (aS k)))) n
 have fa:(∅:Z.{u})∈cs:=b6.mpr ⟨q.g,fun _ h=>(Qe _ h).elim,Q8 rfl⟩;have ci:∀n,∀u,Qq u (aS n) X→
  bt (Y u) (aS n)∈cs:=fun n u hu=>by
  have gu:bt (Y u) (aS n)⊆X:=fun y hy=>by obtain⟨k,o,rfl⟩:=jr hy;exact aX hu o
  have ej:{y:Z.{u}|y∈bt (Y u) (aS n)}.Finite:=by
   classical
   exact(Finset.finite_toSet (WQ.image fun j:Fin n=>Y u (aS j.1))).subset fun y hy=>by
    obtain⟨k,o,rfl⟩:=jr hy;obtain⟨j,hj,rfl⟩:=jC o;exact WU.mpr (Wg.mpr ⟨⟨j,hj⟩,WS _,rfl⟩)
  have hn:=q.I (fun y hy=>q.T ep (gu hy)) ej;refine b6.mpr ⟨hn,gu,?_⟩
  by_cases hX:∃y,y∈bt (Y u) (aS n)
  · rcases hX with⟨f2,ev⟩;let h:=fun k:Z.{u}=>@dite _ (k∈aS n) (Q0 _) (fun _=>Y u k) (fun _=>f2)
    have gF:∀k∈Q,h k∈bt (Y u) (aS n):=fun k _=>by
     classical dsimp only[h];split_ifs with o
     · exact jq ⟨k,o,rfl⟩
     · exact ev
    have jx:=fg q ep hu;have jW:aV Q h∈W:=q.m q.b ![aS n,u,f2] (V3 (q.i n) jx (q.T hn ev))
     h (fun k o=>q.T hn (gF k o))
     (b7 (aT (aZ 0 2) (aY q 3 0 1)) (aT (bM (aZ 0 2)) (cJ 1 4)))
     fun k _ y _=>by
      classical dsimp only[h];split_ifs with o
      · exact⟨fun h1=>h1.elim (fun h2=>jG hu o h2.2) (fun h2=>YX o h2.1),fun hy=>Q8 ⟨o,hy▸a6 hu o⟩⟩
      · exact⟨fun h1=>h1.elim (fun h2=>YX h2.1 o) XH,fun hy=>Q9 ⟨o,hy⟩⟩
    exact Q9 ⟨aV Q h,jW,bA gF,fun y hy=>by
     obtain⟨k,o,rfl⟩:=jr hy;obtain⟨j,hj,rfl⟩:=jC o;exact⟨aS j,bc j,jo ⟨_,bc j,
      by classical dsimp only[h];rw[W0 (bH.mpr hj)]⟩⟩⟩
  · exact Q8 (Qx fun y=>⟨fun hy=>Q7 (hX ⟨y,hy⟩),fun hy=>(Qe y hy).elim⟩)
 have aJ:∀{a b},a∈cs→b∈cs→a∪b∈cs:=fun {a b} ha hb=>by
  rcases jz ha with⟨f1,j5,j6⟩;rcases jz hb with⟨fR,j2,hC⟩
  have hB:a∪b=({a,b}:Z.{u}).sUnion:=by ext z;simp
  refine b6.mpr ⟨q.s f1 fR,fun z hz=>(Xk hz).elim (fun h=>j5 h) (fun h=>j2 h),hB▸?_⟩
  let fn:=fun k:Z.{u}=>@dite _ (k=∅) (Q0 _) (fun _=>a) (fun _=>b)
  have e4:∀k∈Q,fn k∈({a,b}:Z.{u}):=fun _ _=>by
   classical dsimp only[fn];split_ifs <;> simp
  have hM:aV Q fn∈W:=q.m q.b ![a,b] (V2 f1 fR) fn (fun k o=>q.T (q.y f1 fR) (e4 k o))
   (b7 (aT (c4 q 0) (cJ 1 2)) (aT (bM (c4 q 0)) (cJ 1 3)))
   fun k _ y _=>by
    classical dsimp only[fn];split_ifs with o
    · exact⟨fun h=>h.elim XH (fun h2=>YX o h2.1),fun h=>Q8 ⟨o,h⟩⟩
    · exact⟨fun h=>h.elim (fun h1=>YX h1.1 o) XH,fun h=>Q9 ⟨o,h⟩⟩
  exact q.P (q.y f1 fR) (Q9 ⟨aV Q fn,hM,bA e4,fun y hy=>by
   rcases(by simpa using hy:y=a∨y=b)with rfl|rfl
   · exact⟨∅,QZ,jo ⟨∅,QZ,by classical dsimp only[fn];rw[W0 rfl]⟩⟩
   · exact⟨aS 1,bc 1,jo ⟨_,bc 1,
      by classical dsimp only[fn];rw[W1 fun h=>by have:=@dy 1 0 h;omega]⟩⟩⟩)
   fun y hy=>(by simpa using hy:y=a∨y=b).elim (fun h=>h▸j6) (fun h=>h▸hC)
 have cv:∀n:ℕ,∀u,Qq u (aS (n+1)) X→Qq (be u (aS n)) (aS n) X:=fun n u hu=>⟨fun z hz=>by
  rcases bJ.mp hz with⟨cp,k,o,y,rfl⟩;obtain⟨_,_,y',hl,hp⟩:=hu.1 _ cp;exact⟨k,o,y,(Xj hp).2▸hl,rfl⟩,
  fun k o=>by
   have h0:k∈aS (n+1):=Y0 (Q9 o);exact⟨Y u k,bJ.mpr ⟨a6 hu h0,k,o,_,rfl⟩,
    fun y hy=>jG hu h0 (bJ.mp hy).1⟩⟩
 have c:∀n,∀u,Qq u (aS n) X→ai n u∈C∧bt (Y u) (aS n)⊆ai n u∧
  ∀n':ℕ,n=n'+1→ ai n' (be u (aS n'))⊆ai n u:=by
  intro n;induction n with
  | zero=>
   intro u _;exact⟨(gv ∅ fa).1,fun y hy=>by
    obtain⟨k,o,_⟩:=jr hy;exact(Qe k o).elim,
    fun _ h=>by omega⟩
  | succ n ih=>
   intro u hu;have d1:=(ih _ (cv n u hu)).1;have hP:bt (Y u) (aS (n+1))∪ai n (be u (aS n))∈cs:=
    aJ (ci (n+1) u hu) (b6.mpr (aL.2.1 _ d1))
   rcases gv _ hP with⟨j7,eR⟩;exact⟨j7,fun _ h=>eR (Xl (Q8 h)),
    fun n' jS=>by cases Nat.succ.inj jS;exact fun _ h=>eR (Xl (Q9 h))⟩
 let b2:=fun u:Z.{u}=>@dite _ (∃n,Qq u (aS n) X) (Q0 _) (fun h=>ai (Q3 h) u) (fun _=>∅)
 have w:∀n,∀u,Qq u (aS n) X→b2 u=ai n u:=fun n u hu=>by
  classical
  have cu:∃m,Qq u (aS m) X:=⟨n,hu⟩;dsimp only[b2];rw[W0 cu];have hm:=Q2 cu;have hq:Q3 cu=n:=by
   rcases Wp (Q3 cu) n with ht|h|hA
   · obtain⟨y,hy,_⟩:=hu.2 _ (bH.mpr ht);obtain⟨k,o,_,_,hp⟩:=hm.1 _ hy
     rw[←(Xj hp).1]at o;exact YX o (Qr _)
   · exact h
   · obtain⟨y,hy,_⟩:=hm.2 _ (bH.mpr hA);obtain⟨k,o,_,_,hp⟩:=hu.1 _ hy
     rw[←(Xj hp).1]at o;exact YX o (Qr _)
  rw[hq]
 have ei:∀u∈fs,b2 u∈cs:=fun u hu=>by
  obtain⟨n,bj⟩:=ck.mp hu;rw[w n u bj];exact b6.mpr (aL.2.1 _ (c n u bj).1)
 have h5:aV fs b2∈W:=by
  let c2:(Fin 4→Z.{u})→Prop:=fun e=>∃s∈W,(∀z∈W,z∈s↔z∈e 2∧e 0⊆z)∧O s (e 1)∈e 3
  have e2:bs W c2:=aU (aT (bl (bQ (aZ 0 1) (aT (aZ 0 4) (da q 2 0)))) (aY q 4 0 2))
  have av:∀a∈cs,∀b∈W,c2 ![a,b,C,ch]↔b=en a:=fun a ha b _=>by
   constructor
   · rintro⟨s,jK,hs,jF⟩;have hseq:s=aF a:=Qx fun z=>⟨fun hz=>Xi ((hs z (q.T jK hz)).mp hz),
      fun hz=>(hs z (q.T cn (Xh hz).1)).mpr (Xh hz)⟩
     subst hseq;exact(a4 g0 (jq ⟨a,ha,rfl⟩)).mp jF
   · rintro rfl;exact⟨aF a,ew a ha,fun _ _=>Qs,a6 g0 (jq ⟨a,ha,rfl⟩)⟩
  refine q.m hL ![Q,X,C,ch] (V4 q.b ep cn hN) b2 (fun u hu=>q.T gR (ei u hu))
   (bp q 2 (aT (eI q 1 0 4) (aU (aT (eX q 0 1) (aU (aT (eI q 0 1 7) (aT (aY q 0 2 4) (aT
    (aU (aU (aT (c4 q 1) (aT (aY q 2 1 0) (b0 (![1,0,9,10]) e2)))))
    (bT q 2 (aU (aT (eX q 0 1) (aU (aU (aU (aT (aY q 5 4 2) (aT (aY q 5 3 1)
     (aT (bl (bQ (aZ 0 1) (b7 (aZ 0 3) (bp q 4 (aY q 10 0 1)))))
      (b0 (![0,1,12,13]) e2)))))))))))))))))) ?_
  intro u hu y _;obtain⟨n,bj⟩:=ck.mp hu;rw[w n u bj];have f:∀k:ℕ,k≤n→Qq (be u (aS k)) (aS k) X∧
   (∀j≤k,be (be u (aS k)) (aS j)=be u (aS j)):=by
   intro k o;refine⟨⟨fun z hz=>by
    rcases bJ.mp hz with⟨cp,a,ha,b,rfl⟩;obtain⟨_,_,b',j3,hp⟩:=bj.1 _ cp
    exact⟨a,ha,b,(Xj hp).2▸j3,rfl⟩,
    fun a ha=>by
     obtain⟨j,hj,rfl⟩:=jC ha;have h4:aS j∈aS n:=bH.mpr (Wn hj o)
     exact⟨Y u (aS j),bJ.mpr ⟨a6 bj h4,_,ha,_,rfl⟩,fun b hb=>jG bj h4 (bJ.mp hb).1⟩⟩,
    fun j hj=>Qx fun z=>by
     simp only[bJ];refine⟨fun⟨⟨cp,_⟩,h2⟩=>⟨cp,h2⟩,fun⟨cp,a,ha,b,hzp⟩=>⟨⟨cp,a,?_,b,hzp⟩,a,ha,b,hzp⟩⟩
     obtain⟨i,hi,rfl⟩:=jC ha;exact bH.mpr (Wn hi hj)⟩
  have e1:be u (aS n)=u:=Qx fun z=>bJ.trans
   ⟨And.left,fun cp=>by obtain⟨a,ha,b,_,rfl⟩:=bj.1 z cp;exact⟨cp,a,ha,b,rfl⟩⟩
  constructor
  · rintro⟨nv,jN,gs,sn,_,jD,t,_,b1,hD,⟨e0,_,t0,eh,he0,j8,jR⟩,jB⟩;obtain⟨n',rfl⟩:=(bL _).mp jN
    have jO:n'=n:=by
     rcases Wp n' n with ht|h|hA
     · obtain⟨b,hb,_⟩:=bj.2 _ (bH.mpr ht);obtain⟨a,ha,_,_,hp⟩:=gs.1 _ hb
       rw[←(Xj hp).1]at ha;exact YX ha (Qr _)
     · exact h
     · obtain⟨b,hb,_⟩:=gs.2 _ (bH.mpr hA);obtain⟨a,ha,_,_,hp⟩:=bj.1 _ hb
       rw[←(Xj hp).1]at ha;exact YX ha (Qr _)
    cases jO;have hG:sn=aS (n+1):=jD;rw[hG]at b1;subst he0
    have hJ:∀k≤n,O (aS k) (ai k (be u (aS k)))∈t:=by
     intro k o;induction k with
     | zero=>have g2:t0=en ∅:=(av ∅ fa t0 eh).mp jR;have hQ:O.{u} ∅ t0∈t:=j8;rwa[g2]at hQ
     | succ k ih=>
      obtain⟨sk,_,jE,tk,_,hR,cy,arg,hh,jT,hH,bo,jQ⟩:=jB (aS k) (bH.mpr o)
      have e8:sk=aS (k+1):=jE;have ea:=(a4 b1 (bH.mpr (WZ o))).mp jT
      have d1:=(a4 b1 (bH.mpr (WZ o))).mp (ih (X1 o))
      have hT:tk=ai k (be u (aS k)):=ea.trans d1.symm;have bi:=(f (k+1) o).1
      have ee:arg=bt (Y (be u (aS (k+1)))) (aS (k+1))∪tk:=by
       ext z;rw[Qu,a8];constructor
       · intro hS;rcases(bo z (q.T hh hS)).mp hS with eg|⟨i,dv,hw⟩
         · exact Q9 eg
         · have cm:i∈aS (k+1):=e8▸dv;exact Q8 ⟨i,cm,(jG bi cm (bJ.mpr ⟨hw,i,cm,z,rfl⟩)).symm⟩
       · rintro(⟨i,cm,rfl⟩|eg)
         · have jU:=(bJ.mp (a6 bi cm)).1;exact(bo _ (q.T ep (aX bi cm))).mpr (Q9 ⟨i,e8.symm▸cm,jU⟩)
         · exact(bo z (q.t _ (q.T cn ((show tk=_ from ea).symm▸aX b1
            (bH.mpr (WZ o)))) z eg)).mpr (Q8 eg)
      have a1:arg∈cs:=ee▸aJ (ci (k+1) _ bi) (b6.mpr (aL.2.1 _ (hT▸(c k _ (f k (X1 o)).1).1)))
      have hF:=(av arg a1 hR cy).mp jQ;have hc:O sk hR∈t:=hH
      rwa[e8,hF,ee,hT,←(f (k+1) o).2 k (Nat.le_succ k)]at hc
    have fv:=e1▸hJ n (Yq n);have hU:aS n∈YW (aS n) (aS n):=Y0 (Q8 rfl)
    exact(jG b1 hU hD).trans (jG b1 hU fv).symm
  · rintro rfl;let aj:ℕ→Z.{u}:=fun k=>ai k (be u (aS k));let t:=aV (aS (n+1)) (fun kv=>
     @dite _ (∃k≤n,kv=aS k) (Q0 _) (fun h=>aj (Q3 h)) (fun _=>∅))
    have c1:∀k≤n,Y t (aS k)=aj k:=fun k o=>by
     classical
     rw[bw (bH.mpr (X3 o))];have cu:∃j≤n,aS k=aS j:=⟨k,o,rfl⟩;rw[W0 cu,dy (Q2 cu).2.symm]
    have b1:Qq t (aS (n+1)) C:=bA fun kv hv=>by
     classical
     obtain⟨k,o,rfl⟩:=jC hv;have cu:∃j≤n,aS k=aS j:=⟨k,Nat.le_of_lt_succ o,rfl⟩;rw[W0 cu]
     exact(c _ _ (f _ (Q2 cu).1).1).1
    have jA:t∈W:=fg q cn b1;have eh:=q.T cn (c 0 _ (f 0 (Yo n)).1).1
    refine⟨aS n,bc n,bj,aS (n+1),q.i (n+1),rfl,t,jA,b1,by
     have hp:=a6 b1 (bH.mpr (Ws n));rwa[c1 n (Yq n),show aj n=ai n u by dsimp only[aj];rw[e1]]at hp,
     ⟨∅,q.g,aj 0,eh,rfl,by
      have hp:=a6 b1 (bH.mpr (Nat.zero_lt_succ n))
      rwa[c1 0 (Yo n)]at hp,(av ∅ fa (aj 0) eh).mpr rfl⟩,
     fun kv hv=>?_⟩
    obtain⟨k,o,rfl⟩:=jC hv;have bi:=(f (k+1) o).1
    let arg:=bt (Y (be u (aS (k+1)))) (aS (k+1))∪aj k;have a1:arg∈cs:=aJ (ci (k+1) _ bi)
     (b6.mpr (aL.2.1 _ (c k _ (f k (X1 o)).1).1))
    have hE:=q.T cn (c k _ (f k (X1 o)).1).1;have cy:=q.T cn (c (k+1) _ bi).1
    refine⟨aS (k+1),q.i (k+1),rfl,aj k,hE,aj (k+1),cy,arg,(jz a1).1,
     c1 k (XL o)▸a6 b1 (bH.mpr (WZ o)),
     c1 (k+1) o▸a6 b1 (bH.mpr (X3 o)),
     fun z _=>Qu.trans (or_comm.trans (YP ?_)),
     (av arg a1 (aj (k+1)) cy).mpr
      (by dsimp only[aj,ai,arg];rw[(f (k+1) o).2 k (Nat.le_succ k)])⟩
    rw[a8];exact⟨fun⟨i,dv,hiz⟩=>⟨i,dv,hiz▸(bJ.mp (a6 bi dv)).1⟩,fun⟨i,dv,hw⟩=>⟨i,dv,(jG bi dv
     (bJ.mpr ⟨hw,i,dv,z,rfl⟩)).symm⟩⟩
 refine⟨aV fs b2,h5,bA ei,fun d hd df=>?_⟩;rcases hd with⟨hdW,h6,jY⟩
 have er:∀u∈bk d,u∈fs:=fun u hu=>by
  obtain⟨n,bj⟩:=ck.mp hu;exact ck.mpr ⟨n,⟨fun z hz=>by
   obtain⟨k,o,a,ha,rfl⟩:=bj.1 z hz;exact⟨k,o,a,h6 ha,rfl⟩,bj.2⟩⟩
 rcases jY with rfl|⟨V,eb,cx,fE⟩
 ·
  have g1:(∅:Z.{u})∈bk ∅:=ck.mpr ⟨0,fun _ h=>(Qe _ h).elim,fun _ h=>(Qe _ h).elim⟩
  have iz:Qq (∅:Z.{u}) (aS 0) X:=⟨fun _ h=>(Qe _ h).elim,fun _ h=>(Qe _ h).elim⟩;have ez:=df ∅ g1
  rw[bw (er ∅ g1),w 0 ∅ iz]at ez;have hB:(∅:Z.{u})=ai 0 ∅:=Qx fun z=>
   ⟨fun h=>(Qe z h).elim,fun h=>ez h⟩
  exact hB▸(c 0 ∅ iz).1
 ·
  let ab:=fun nv:Z.{u}=>Y (aV fs b2) (be V nv);have d2:∀n,Qq (be V (aS n)) (aS n) d:=fun n=>
   ⟨fun z hz=>by
    rcases bJ.mp hz with⟨i0,k,o,y,rfl⟩;obtain⟨_,_,y',hl,hp⟩:=cx.1 _ i0
    exact⟨k,o,y,(Xj hp).2▸hl,rfl⟩,
    fun k o=>by
     obtain⟨j,_,rfl⟩:=jC o;have h3:=bc j;exact⟨Y V (aS j),bJ.mpr ⟨a6 cx h3,_,o,_,rfl⟩,
      fun y hy=>jG cx h3 (bJ.mp hy).1⟩⟩
  have L:∀n,Qq (be V (aS n)) (aS n) X:=fun n=>
   ⟨fun z hz=>by obtain⟨k,o,y,hy,rfl⟩:=(d2 n).1 z hz;exact⟨k,o,y,h6 hy,rfl⟩,(d2 n).2⟩
  have a2:∀nv∈Q,ab nv∈C:=fun nv a0=>by
   obtain⟨n,rfl⟩:=(bL _).mp a0;dsimp only[ab];rw[bw (ck.mpr ⟨n,L n⟩),w n _ (L n)]
   exact(c n _ (L n)).1
  have hf:aV Q ab∈W:=q.m q.b ![V,aV fs b2] (V2 eb h5) ab (fun nv a0=>q.T cn (a2 nv a0))
   (aU (aT (iH q 0 3 1) (aY q 4 0 2)))
   fun nv a0 y _=>by
    obtain⟨n,rfl⟩:=(bL _).mp a0;have ej:be V (aS n)∈fs:=ck.mpr ⟨n,L n⟩;exact⟨fun⟨r,_,hr,hry⟩=>by
     change r=be V (aS n)at hr;rw[hr]at hry;exact(a4 (bA ei) ej).mp hry,
     fun hy=>⟨_,q.p eb (q.i n),rfl,hy▸a6 (bA ei) ej⟩⟩
  have e3:∀n,ab (aS n)⊆ab (aS (n+1)):=fun n=>by
   dsimp only[ab];rw[bw (ck.mpr ⟨n,L n⟩),w n _ (L n),bw (ck.mpr ⟨n+1,L (n+1)⟩),w (n+1) _ (L (n+1))]
   have jL:be (be V (aS (n+1))) (aS n) =be V (aS n):=Qx fun z=>by
    simp only[bJ];exact⟨fun⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩,fun⟨h1,k,o,y,h2⟩=>⟨⟨h1,k,Y0 (Q9 o),y,h2⟩,k,o,y,h2⟩⟩
   simpa only[jL] using (c (n+1) _ (L (n+1))).2.2 n rfl
  have el:∀{i j:ℕ},i<j→ab (aS i)⊆ab (aS j):=by
   intro i j jV;induction jV with
   | refl=>exact e3 i
   | @step m _ ih=>exact ih.trans (e3 m)
  obtain⟨u,jy,fb⟩:=aL.2.2.2 (aV Q ab) hf (bA a2) fun mv ho nv a0 hq bm bn j1 j0=>by
   obtain⟨i,rfl⟩:=(bL mv).mp ho;obtain⟨j,rfl⟩:=(bL _).mp a0;rw[(a4 (bA a2) ho).mp j1,
    (a4 (bA a2) a0).mp j0,
    bw ho,bw a0]
   exact el (bH.mp hq)
  have jX:d=u:=by
   ext x;rw[fb x];constructor
   · intro jw;obtain⟨nv,a0,jM⟩:=fE x jw;obtain⟨n,rfl⟩:=(bL _).mp a0;have hZ:=bc (n+1)
     refine⟨aS (n+1),hZ,ab (aS (n+1)),jo ⟨_,hZ,rfl⟩,?_⟩;dsimp only[ab]
     rw[bw (ck.mpr ⟨n+1,L (n+1)⟩),w (n+1) _ (L (n+1))];refine(c (n+1) _ (L (n+1))).2.1 (jq
      ⟨aS n,bH.mpr (Ws n),?_⟩)
     exact((a4 (L (n+1)) (bH.mpr (Ws n))).mp (bJ.mpr ⟨jM,aS n,bH.mpr (Ws n),x,rfl⟩)).symm
   · rintro⟨nv,a0,bn,jP,hx⟩;obtain⟨n,rfl⟩:=(bL _).mp a0;have hO:bn=ab (aS n):=by
      rw[(a4 (bA a2) a0).mp jP,bw a0]
     rw[hO]at hx;exact df (be V (aS n)) (ck.mpr ⟨n,d2 n⟩) hx
  exact jX▸jy
private lemma iQ{M:Set Z.{u}}(q:ZM M) {X:Z.{u}}(e:Z.{u}→Z.{u}) (I:∀u∈bk X,e u∈dn M X)
 (av:aV (bk X) e∈M)
 (b2:dn M X∈M)
 (ez:K (fun d=>∀u∈bk d,e u⊆d) (dn M X)∈M) :
 QL M X (K (fun d=>∀u∈bk d,e u⊆d) (dn M X)):=by
 let fs:=bk X;let ai:=aV fs e;let cs:=dn M X;let D:=K (fun d=>∀u∈bk d,e u⊆d) cs
 refine⟨ez,fun b hb=>jz (Xh hb).1,fun a ha=>?_,fun g aJ c cy=>?_⟩
 ·
  let L:=fun b:Z.{u}=>b∪(bt e (bk b)).sUnion;have a2:∀b∈cs,L b∈cs:=fun b hb=>by
   rcases jz hb with⟨a1,cp,el⟩;have a0:∀u∈bk b,u∈fs:=fun u hu=>by
    obtain⟨n,o⟩:=ck.mp hu;exact ck.mpr ⟨n,⟨fun z hz=>by
     obtain⟨k,hk,y,hy,rfl⟩:=o.1 z hz;exact⟨k,hk,y,cp hy,rfl⟩,o.2⟩⟩
   have bi:=q.G a1;have c1:=q.ax a1 el;have ev:=q.p av bi;have cx:be ai (bk b)=aV (bk b) e:=fV a0
   have er:QC M (bt e (bk b)).sUnion:=by
    have d1:bt e (bk b)=bt (Y (aV (bk b) e)) (bk b):=by
     ext z;simp only[a8];exact W6 fun u=>W5 fun hu=>
      by rw[bw hu]
    rw[d1];exact q.V bi c1 (cx▸ev)
     (fun z hz=>by obtain⟨u,hu,rfl⟩:=jp hz;exact⟨u,hu,_,rfl⟩)
     (fun u hu=>⟨e u,jo ⟨u,hu,rfl⟩,fun y hy=>by
      obtain⟨_,_,hp⟩:=jp hy;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩)
     fun u hu=>(bw hu).symm▸(jz (I u (a0 u hu))).2.2
   have cn:(bt e (bk b)).sUnion∈M:=q.h (q.l bi ![ai] (V1 av) e (fun u hu=>(jz (I u (a0 u hu))).1)
    (aY q 2 0 1) fun u hu y _=>⟨fun h=>by
     obtain⟨w,_,hp⟩:=jp (show O u y∈ai from h);exact(Xj hp).2.trans (W4 e (Xj hp).1.symm),
     fun hy=>hy.symm▸jo ⟨u,a0 u hu,rfl⟩⟩)
   have ch:=q.s a1 cn;have eh:L b⊆X:=fun x hx=>(Xk hx).elim (fun h=>cp h) fun h=>by
    obtain⟨_,hs,ep⟩:=Qg.mp h;obtain⟨u,hu,rfl⟩:=jr hs;exact(jz (I u (a0 u hu))).2.1 ep
   let u2:=(bt e (bk b)).sUnion;have cm:QC M (b∪u2):=by
    have d1:b∪u2=({b,u2}:Z.{u}).sUnion:=by ext z;simp
    rw[d1];let fn:=fun k:Z.{u}=>@dite _ (k=∅) (Q0 _) (fun _=>b) (fun _=>u2)
    have b1:∀k∈Q,fn k∈({b,u2}:Z.{u}):=fun _ _=>by
     classical dsimp only[fn];split_ifs <;> simp
    have eg:aV Q fn∈M:=q.m q.b ![b,u2] (V2 a1 cn) fn (fun k hk=>q.T (q.y a1 cn) (b1 k hk))
     (b7 (aT (c4 q 0) (cJ 1 2)) (aT (bM (c4 q 0)) (cJ 1 3)))
     fun k _ y _=>by
      change (k=∅∧y=b)∨(k≠∅∧y=u2)↔y=fn k
      classical dsimp only[fn];split_ifs with hk
      · exact⟨fun h=>h.elim XH fun h2=>YX hk h2.1,fun h=>Q8 ⟨hk,h⟩⟩
      · exact⟨fun h=>h.elim (fun h1=>YX h1.1 hk) XH,fun h=>Q9 ⟨hk,h⟩⟩
    exact q.P (q.y a1 cn) (Q9 ⟨aV Q fn,eg,bA b1,fun y hy=>by
     rcases(by simpa using hy:y=b∨y=u2)with rfl|rfl
     · exact⟨∅,QZ,jo ⟨∅,QZ,by classical dsimp only[fn];rw[W0 rfl]⟩⟩
     · exact⟨aS 1,bc 1,jo ⟨_,bc 1,
        by classical dsimp only[fn];rw[W1 fun h=>by have:=@dy 1 0 h;omega]⟩⟩⟩)
     fun y hy=>(by simpa using hy:y=b∨y=u2).elim (fun h=>h▸el) (fun h=>h▸er)
   exact b6.mpr ⟨ch,eh,cm⟩
  have ch:aV cs L∈M:=q.m b2 ![Q,ai] (V2 q.b av) L (fun b hb=>(jz (a2 b hb)).1)
   (bl (bQ (aZ 0 2) (b7 (aZ 0 1) (aU (aT (bp q 4 (eI q 1 0 3)) (aU (aT (aY q 6 1 0) (aZ 2 0))))))))
   fun b hb y en=>by
    rcases jz hb with⟨a1,cp,_⟩;have aF:∀x,x∈L b↔x∈b∨∃u∈M,(∃nv∈Q,Qq u nv b)∧
     ∃hu∈M,O u hu∈ai∧x∈hu:=fun x=>by
     simp only[L,Qu,Qg,a8];refine YP ⟨fun⟨_,⟨u,hu,rfl⟩,hx⟩=>?_,fun⟨u,_,⟨nv,ci,o⟩,hv,_,huh,hx⟩=>?_⟩
     · obtain⟨n,o⟩:=ck.mp hu;have cu:u∈fs:=ck.mpr ⟨n,⟨fun z hz=>by
        obtain⟨k,hk,w,hw,rfl⟩:=o.1 z hz;exact⟨k,hk,w,cp hw,rfl⟩,o.2⟩⟩
       exact⟨u,fg q a1 o,⟨aS n,bc n,o⟩,e u,(jz (I u cu)).1,jo ⟨u,cu,rfl⟩,hx⟩
     · obtain⟨_,_,hp⟩:=jp huh;rcases Xj hp with⟨rfl,rfl⟩;obtain⟨n,rfl⟩:=(bL _).mp ci
       exact⟨e u,⟨u,ck.mpr ⟨n,o⟩,rfl⟩,hx⟩
    exact⟨fun h=>Qx fun x=>⟨fun ei=>(aF x).mpr ((h x (q.T en ei)).mp ei),
     fun ej=>(h x (q.t _ (jz (a2 b hb)).1 x ej)).mpr ((aF x).mp ej)⟩,
     fun hy x _=>by subst hy;exact aF x⟩
  obtain⟨g,aJ,c,cv,bo⟩:=q.ar b2 (b6.mpr ha) ch (bA a2);let d:=(bt (Y g) Q).sUnion
  have aL:∀{i j:ℕ},i≤j→Y g (aS i)⊆Y g (aS j):=by
   intro i j dv;induction dv with
   | refl=>exact fun _ h=>h
   | @step k _ ih=>
    refine ih.trans ?_
    rw[bo k,bw (aX c (bc k))];exact fun _ h=>Xl (Q8 h)
  have eb:d∈M:=q.h (q.l q.b ![g] (V1 aJ) (Y g) (fun n hn=>(jz (aX c hn)).1)
   (aY q 2 0 1) fun n hn _ _=>a4 c hn)
  have ea:d⊆X:=fun x hx=>by
   obtain⟨b,hb,bj⟩:=Qg.mp hx;obtain⟨n,hn,rfl⟩:=jr hb;exact(jz (aX c hn)).2.1 bj
  have ee:QC M d:=q.V q.b q.D
   aJ (fun z hz=>by obtain⟨n,hn,b,_,rfl⟩:=c.1 z hz;exact⟨n,hn,b,rfl⟩)
   c.2 fun n hn=>(jz (aX c hn)).2.2
  refine⟨d,Xi ⟨b6.mpr ⟨eb,ea,ee⟩,fun u hu=>?_⟩,fun x hx=>Xn ⟨a,jq ⟨∅,QZ,cv⟩,hx⟩⟩
  obtain⟨m,o⟩:=ck.mp hu;have aj:∀j,j<m→∃k,Y u (aS j)∈Y g (aS k):=fun j hj=>by
   obtain⟨b,hb,bj⟩:=Qg.mp (aX o (bH.mpr hj));obtain⟨nv,ci,rfl⟩:=jr hb
   obtain⟨k,rfl⟩:=(bL _).mp ci;exact⟨k,bj⟩
  let ks:ℕ→ℕ:=fun j=>@dite _ (j<m) (Q0 _) (fun hj=>Q3 (aj j hj)) (fun _=>0)
  have df:∀j,j<m→Y u (aS j)∈Y g (aS (ks j)):=fun j hj=>by
   dsimp only[ks];rw[@W0 _ (Q0 _) hj];exact Q2 (aj j hj)
  let ab:=(WP m).sup ks;have c2:u∈bk (Y g (aS ab)):=ck.mpr ⟨m,⟨fun z hz=>by
   obtain⟨kv,bm,y,_,rfl⟩:=o.1 z hz;obtain⟨j,hj,rfl⟩:=jC bm;rw[jG o bm hz]
   exact⟨_,bm,_,aL (Yh (f:=ks) (WR.mpr hj)) (df j hj),rfl⟩,
   o.2⟩⟩
  intro x hx;refine Xn ⟨Y g (aS (ab+1)),jq ⟨_,bc (ab+1),rfl⟩,?_⟩;rw[bo ab,bw (aX c (bc ab))]
  exact Xl (Q9 (Xn ⟨e u,jq ⟨u,c2,rfl⟩,hx⟩))
 ·
  let d:=(bt (Y g) Q).sUnion;have d2:∀n∈Q,QX M X (Y g n):=fun n hn=>jz (Xh (aX c hn)).1
  have eb:d∈M:=q.h (q.l q.b ![g] (V1 aJ) (Y g)
   (fun n hn=>(d2 n hn).1) (aY q 2 0 1) fun n hn _ _=>a4 c hn)
  have ea:d⊆X:=fun x hx=>by obtain⟨_,hb,bj⟩:=Qg.mp hx;obtain⟨n,hn,rfl⟩:=jr hb;exact(d2 n hn).2.1 bj
  have ee:QC M d:=q.V q.b q.D
   aJ (fun z hz=>by obtain⟨n,hn,b,_,rfl⟩:=c.1 z hz;exact⟨n,hn,b,rfl⟩)
   c.2 fun n hn=>(d2 n hn).2.2
  have aL:∀{i j:ℕ},i≤j→Y g (aS i)⊆Y g (aS j):=by
   intro i j dv;rcases Yk dv with rfl|ew
   · exact fun _ h=>h
   · exact cy _ (bc i) _ (bc j) (bH.mpr ew) _ _ (a6 c (bc i)) (a6 c (bc j))
  refine⟨d,Xi ⟨b6.mpr ⟨eb,ea,ee⟩,fun u hu=>?_⟩,fun x=>by
   simp only[d,Qg,a8];exact⟨fun⟨_,⟨n,hn,rfl⟩,hx⟩=>⟨n,hn,_,a6 c hn,hx⟩,
    fun⟨n,hn,bn,hnb,hx⟩=>⟨bn,⟨n,hn,(jG c hn hnb).symm⟩,hx⟩⟩⟩
  obtain⟨m,o⟩:=ck.mp hu;have aj:∀j,j<m→∃k,Y u (aS j)∈Y g (aS k):=fun j hj=>by
   obtain⟨_,hb,bj⟩:=Qg.mp (aX o (bH.mpr hj));obtain⟨nv,ci,rfl⟩:=jr hb
   obtain⟨k,rfl⟩:=(bL _).mp ci;exact⟨k,bj⟩
  let ks:ℕ→ℕ:=fun j=>@dite _ (j<m) (Q0 _) (fun hj=>Q3 (aj j hj)) (fun _=>0)
  have df:∀j,j<m→Y u (aS j)∈Y g (aS (ks j)):=fun j hj=>by
   dsimp only[ks];rw[@W0 _ (Q0 _) hj];exact Q2 (aj j hj)
  let ab:=(WP m).sup ks;have c2:u∈bk (Y g (aS ab)):=ck.mpr ⟨m,⟨fun z hz=>by
   obtain⟨kv,bm,y,_,rfl⟩:=o.1 z hz;obtain⟨j,hj,rfl⟩:=jC bm;rw[jG o bm hz]
   exact⟨_,bm,_,aL (Yh (f:=ks) (WR.mpr hj)) (df j hj),rfl⟩,
   o.2⟩⟩
  intro x hx;exact Xn ⟨Y g (aS ab),jq ⟨_,bc ab,rfl⟩,(Xh (aX c (bc ab))).2 u c2 hx⟩
private lemma iT{W:Set Z.{u}}(h:ZM W) {X g:Z.{u}}(ab:X∈W)(a0:g∈W) (m:Qq g (bk X) (dn W X)) :
 ∃R∈W,(∀a w q:Z.{u},O a w∈R→O a q∈R→w=q)∧(∀u∈bk X,∀x,x∈Y g u↔∃n∈Q,O (O u n) x∈R):=by
 let fs:=bk X;have cu:=h.G ab;let sp:=dq (W) Q X;have L:=h.R h.b ab;let k:=K (fun u=>Y g u≠∅) fs
 have j:k∈W:=h.e cu ![g] (V1 a0) (aU (aT (aY h 2 1 0) (bM (c4 h 0))))
  fun u p=>⟨fun V=>⟨Y g u,(jz (aX m p)).1,a6 m p,V⟩,fun⟨y,_,huy,V⟩=>(jG m p huy)▸V⟩
 let c:=fun u:Z.{u}=>K (fun f=>Qq f Q (Y g u)∧∀y∈Y g u,∃n∈Q,O n y∈f) sp
 have aF:∀u∈k,c u∈W:=fun u p=>by
  have a1:=(jz (aX m (Xh p).1)).1;exact h.e L ![Q,Y g u] (V2 h.b a1) (fh h 0 1 2) fun _ _=>Yu
 have bi:∀u∈k,c u≠∅:=fun u p=>by
  rcases Xh p with⟨i,V⟩;rcases jz (aX m i)with⟨_,d2,ea⟩;rcases ea with he|⟨f,eb,I,er⟩
  · exact YX he V
  · have ep:Qq f Q X:=⟨fun z hz=>by
     obtain⟨n,hn,y,hy,rfl⟩:=I.1 z hz;exact⟨n,hn,y,d2 hy,rfl⟩,I.2⟩
    exact fun he=>Qe f (he▸Xi ⟨cG.mpr ⟨eb,ep⟩,I,er⟩)
 let ei:=bt c k;have bn:ei∈W:=h.l j ![sp,Q,g] (V3 L h.b a0) c aF (aU (aT (aY h 5 1 0)
  (bl (bQ (aZ 0 3) (aT (aZ 0 4) (fh h 0 5 1))))))
  fun u p y d1=>by
   have i:=(Xh p).1;have a1:=(jz (aX m i)).1;exact⟨fun⟨gu,_,hug,hall⟩=>by
    have o:gu=Y g u:=jG m i hug;refine Qx fun f=>⟨fun eh=>?_,fun hf=>?_⟩
    · rcases(hall f (h.T d1 eh)).mp eh with⟨bo,c2⟩;exact Xi ⟨bo,o▸c2⟩
    · rcases Xh hf with⟨bo,c2⟩;exact(hall f (cG.mp bo).1).mpr ⟨bo,o.symm▸c2⟩,
    fun hy=>by
     subst hy;exact⟨Y g u,a1,a6 m i,fun f _=>⟨fun hf=>Xh (show f∈c u from hf),
      fun⟨h1,h2⟩=>show f∈c u from Xi ⟨h1,h2⟩⟩⟩⟩
 obtain⟨ch,cv,b2,b1⟩:=h.S bn fun s hs=>by obtain⟨u,p,rfl⟩:=jr hs;exact bi u p
 let R:=K (fun z=>∃u∈k,∃n∈Q,∃x∈X,z=O (O u n) x∧O n x∈Y ch (c u)) (bf (bf k Q) X);have ee:R∈W:=h.e
  (h.d (h.d j h.b) ab)
  ![k,Q,X,sp,g,ch]
  (V6 j h.b ab L a0 cv)
  (bp h 1 (bp h 3 (bp h 5 (aT (aU (aT (bx h 0 3 2) (bx h 4 0 1))) (aU (aT (aY h 9 3 0)
   (aU (aT (bl (bQ (aZ 0 1) (aT (aZ 0 10) (fh h 0 8 2))))
    (aU (aT (aY h 12 1 0) (aY h 0 4 3)))))))))))
  fun _ _=>W6 fun u=>W5 fun p=>W6 fun n=>W5 fun hn=>W6 fun x=>W5 fun _=>⟨fun⟨hzp,P⟩=>by
   have i:=(Xh p).1;have a1:=(jz (aX m i)).1;have el:=aF u p;have aJ:c u∈ei:=jq ⟨u,p,rfl⟩
   have c1:=b1 _ aJ;have cs:=(cG.mp (Xh c1).1).1;exact⟨⟨O u n,h.f (h.T j p)
    (h.t _ h.b n hn),rfl,hzp⟩,
    Y g u,a1,a6 m i,
    c u,el,fun f _=>⟨fun hf=>Xh (show f∈c u from hf),fun⟨aj,a2⟩=>show f∈c u from Xi ⟨aj,a2⟩⟩,
    Y ch (c u),cs,a6 b2 aJ,P⟩,
   fun⟨⟨_,_,h1,h2⟩,gu,_,hug,ss,hssW,hss,fv,_,hcf,P⟩=>by
    have i:=(Xh p).1;have o:gu=Y g u:=jG m i hug;have ci:ss=c u:=Qx fun f=>⟨fun hf=>by
     rcases(hss f (h.T hssW hf)).mp hf with⟨aj,a2⟩;exact Xi ⟨aj,o▸a2⟩,
     fun hf=>by rcases Xh hf with⟨aj,a2⟩;exact(hss f (cG.mp aj).1).mpr ⟨aj,o.symm▸a2⟩⟩
    have cp:fv=Y ch (c u):=(a4 b2 (jq ⟨u,p,rfl⟩)).mp (ci▸hcf);exact⟨h1▸h2,cp▸P⟩⟩
 have av:∀a w q:Z.{u},O a w∈R→O a q∈R→w=q:=by
  intro a w q dv df;obtain⟨u,p,n,hn,_,_,cn,bm⟩:=(Xh dv).2;obtain⟨u',_,n',_,_,_,cm,bj⟩:=(Xh df).2
  rcases Xj cn with⟨rfl,rfl⟩;rcases Xj cm with⟨cy,rfl⟩;rcases Xj cy with⟨rfl,rfl⟩
  have I:=(Xh (b1 _ (jq ⟨u,p,rfl⟩))).2.1;exact(jG I hn bm).trans (jG I hn bj).symm
 have ai:∀u∈fs,∀x,x∈Y g u↔∃n∈Q,O (O u n) x∈R:=by
  intro u p x;constructor
  · intro cx;have V:Y g u≠∅:=fun he=>Qe x (he▸cx);have aL:u∈k:=Xi ⟨p,V⟩
    have c1:=Xh (b1 _ (jq ⟨u,aL,rfl⟩));obtain⟨n,hn,P⟩:=c1.2.2 x cx;have eg:=(jz (aX m p)).2.1 cx
    exact⟨n,hn,Xi ⟨js ⟨_,js ⟨u,aL,n,hn,rfl⟩,x,eg,rfl⟩,u,aL,n,hn,x,eg,rfl,P⟩⟩
  · rintro⟨n,_,hr⟩;obtain⟨u',ej,n',_,_,_,hp,P⟩:=(Xh hr).2;rcases Xj hp with⟨cy,rfl⟩
    rcases Xj cy with⟨rfl,rfl⟩;have I:=(Xh (b1 _ (jq ⟨u,ej,rfl⟩))).2.1
    obtain⟨_,_,y,hy,en⟩:=I.1 _ P;exact(Xj en).2▸hy
 exact⟨R,ee,av,ai⟩
private def cM:QF 4:=bG (bu (cL 0 1 2) (bU 4 0 3))
private lemma fQ{M:Set Z.{u}}(a:ZM M) :@bs M 6 (fun e=>bF M (e 0) cM (e 1) ![e 2,e 3,e 4,e 5]):=
 cN (dD a cM) fun e _=>Iff.of_eq (W4 (bF M (e 0) cM (e 1)) (by
  funext j;rcases j with⟨_|_|_|_|_,hj⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Q7 (by omega)))
private lemma go{M:Set Z.{u}}(a:ZM M) :@bs M 7 (fun e=>∃c∈M,∃d∈M,∃b∈M,
 O (e 0) c∈e 6∧O (e 1) d∈e 6∧O (e 2) b∈e 6∧
 ∃q∈M,QK (e 3) q (e 4)∧bF M (e 3) cM q ![c,d,b,e 5]):=
 aU (aU (aU (aT (aY a 9 3 2) (aT (aY a 9 4 1) (aT (aY a 9 5 0) (aU (aT (cl a 7 0 8)
  (b0 (![7,0,3,2,1,9]) (fQ a)))))))))
private lemma i9{M:Set Z.{u}}(k:ZM M) {P X e u n s j b:Z.{u}}{f a:Z.{u}→Z.{u}}
 (V:P∈M)(hP:QP P)(aL:X∈M)(o:e∈M)
 (aj:aW P u∈M)(av:aW P n∈M)(w:s∈M)
 {g:Z.{u}}(aF:∀x∈X,x∈g)
 (p:aV g (aW P)∈M)
 (y:j∈M)(i:Qq j (bt a b) (bt a b).sUnion)
 (a0:b∈M)(I:∀x∈b,x∈X)
 (ab:∀x∈b,a x∈M)
 (d:∀x∈b,a x=K (fun r=>QK P r e∧bF M P cM r ![aW P u,aW P n,aW P x,s]) (bW P))
 (h:∀x∈b,QM P (f x))
 (c:∀x∈b,f x=Y j (a x)) :
 aV b f∈M:=by
 have L:=(c7 k V hP).1;refine k.m a0 ![bW P,P,e,aW P u,aW P n,s,aV g (aW P),j]
  (V8 L V o aj av w p y)
  f (fun x l=>k.T L (jH hP (h x l)))
  (aU (aT (aY k 9 1 0) (aU (aT (bl (bQ (aZ 0 1) (aT (aZ 0 5) (aT (cl k 6 0 7)
   (b0 (![6,0,8,9,2,10]) (fQ k))))))
   (aY k 11 0 3)))))
  fun x l q _=>by
   have aJ:=I x l;have ai:=cf k V hP (k.T aL aJ);exact⟨fun⟨cx,_,hxcx,qs,hqsM,hqs,hcq⟩=>by
    obtain⟨_,_,hp⟩:=jp (show O x cx∈aV g (aW P)from hxcx);rcases Xj hp with⟨rfl,rfl⟩
    have hqseq:qs=a x:=(d x l).symm▸Qx fun r=>⟨fun h1=>Xi ((hqs r (k.T hqsM h1)).mp h1),
     fun h2=>(hqs r (k.T L (Xh h2).1)).mpr (Xh h2)⟩
    subst hqseq;exact((a4 i (jq ⟨x,l,rfl⟩)).mp (show O (a x) q∈j from hcq)).trans (c x l).symm,
    fun hq=>by
     subst hq;refine⟨aW P x,ai,jo ⟨x,aF x aJ,rfl⟩,a x,ab x l,fun r _=>by
      have h1:r∈a x↔r∈bW P∧QK P r e∧bF M P cM r ![aW P u,aW P n,aW P x,s]:=by rw[d x l];exact Qs
      exact⟨fun hr=>h1.mp hr,fun hr=>h1.mpr hr⟩,
      by rw[c x l];exact a6 i (jq ⟨x,l,rfl⟩)⟩⟩
private lemma i8{M:Set Z.{u}}(j:ZM M) {P a u n x d:Z.{u}}(i:P∈M)(k:QP P)(b:a∈M)
 (g:aW P u∈M)(h:aW P n∈M)
 (f:aW P x∈M)(c:d∈M) :
 K (fun r=>QK P r a∧bF M P cM r ![aW P u,aW P n,aW P x,d]) (bW P)∈M:=
 j.e (c7 j i k).1 ![P,a,aW P u,aW P n,aW P x,d] (V6 i b g h f c) (aT (cl j 1 0 2)
  (b0 (![1,0,3,4,5,6]) (fQ j)))
  fun _ _=>Yu
private lemma jf{M:Set Z.{u}}(g:ZM M) {P X a b i u n:Z.{u}}(c:P∈M)(o:QP P) (m:X∈M)(d:b∈M)(h:i∈M)
 (f:aV a (aW P)∈M)
 (k:u∈M)(p:u∈a)(l:n∈M)(s:n∈a)
 (j:∀x∈X,x∈a) :
 K (fun x=>∃q,QK P q b∧bF M P cM q ![aW P u,aW P n,aW P x,i]) X∈M:=
 g.e m ![u,n,P,b,i,aV a (aW P)] (V6 k l c d h f) (b0 (![1,2,0,3,4,5,6]) (go g))
  fun x w=>Yt ⟨fun⟨cu,_,cn,_,cx,_,h1,h2,h3,q,_,hle,hf⟩=>by
   obtain⟨_,_,L⟩:=jp (show O u cu∈aV a (aW P)from h1)
   obtain⟨_,_,I⟩:=jp (show O n cn∈aV a (aW P)from h2)
   obtain⟨_,_,y⟩:=jp (show O x cx∈aV a (aW P)from h3);rcases Xj L with⟨rfl,rfl⟩
   rcases Xj I with⟨rfl,rfl⟩;rcases Xj y with⟨rfl,rfl⟩;exact Exists.intro q (And.intro hle hf),
   fun⟨q,hle,hf⟩=>Exists.intro (aW P u) ⟨cf g c o k,Exists.intro (aW P n)
    ⟨cf g c o l,Exists.intro (aW P x) ⟨cf g c o (g.T m w),jo ⟨u,p,rfl⟩,jo ⟨n,s,rfl⟩,
     jo ⟨x,j x w,rfl⟩,
     q,g.t _ (c7 g c o).1 q (jH o (bY hle)),
     hle,hf⟩⟩⟩⟩
private lemma je{M:Set Z.{u}}(d:ZM M) {P X a g l u:Z.{u}}(f:P∈M)(i:QP P) (o:X∈M)(j:g∈M)(I:l∈M)
 (k:aV a (aW P)∈M)
 (L:u∈M)(ab:u∈a)(h:∀n∈Q,n∈a)(s:∀x∈X,x∈a)
 (E:Z.{u}→Z.{u})
 (aj:∀n∈Q,E n∈M)
 (w:∀n,E n=K (fun x=>∃q,QK P q g∧bF M P cM q ![aW P u,aW P n,aW P x,l]) X) :
 aV Q E∈M:=
 d.m d.b ![X,u,P,g,l,aV a (aW P)] (V6 o L f j I k) E aj (bl (bQ (aZ 0 2) (aT (aZ 0 3)
  (b0 (![4,1,0,5,6,7,8]) (go d)))))
  fun n hn y hy=>⟨fun p=>(w n).symm▸Qx fun x=>⟨fun hx=>by
   rcases(p x (d.T hy hx)).mp hx with⟨c,cu,_,cn,_,cx,_,h1,h2,h3,q,_,e,hf⟩
   obtain⟨_,_,p1⟩:=jp (show O u cu∈aV a (aW P)from h1)
   obtain⟨_,_,p2⟩:=jp (show O n cn∈aV a (aW P)from h2)
   obtain⟨_,_,p3⟩:=jp (show O x cx∈aV a (aW P)from h3);rcases Xj p1 with⟨rfl,rfl⟩
   rcases Xj p2 with⟨rfl,rfl⟩;rcases Xj p3 with⟨rfl,rfl⟩;exact Xi ⟨c,q,e,hf⟩,
   fun hx=>by
    rcases Xh hx with⟨c,q,e,hf⟩;have V:=d.t _ d.b n hn;exact(p x (d.T o c)).mpr ⟨c,
     aW P u,cf d f i L,
     aW P n,cf d f i V,
     aW P x,cf d f i (d.T o c),
     jo ⟨u,ab,rfl⟩,jo ⟨n,h n hn,rfl⟩,
     jo ⟨x,s x c,rfl⟩,
     q,d.t _ (c7 d f i).1 q (jH i (bY e)),
     e,hf⟩⟩,
   fun hyE=>by
    subst hyE;intro x _;have ai:x∈E n↔x∈X∧∃q,QK P q g∧bF M P cM q ![aW P u,aW P n,aW P x,l]:=by
     rw[w n];exact Qs
    refine⟨fun hx=>?_,fun⟨c,cu,_,cn,_,cx,_,h1,h2,h3,q,_,e,hf⟩=>?_⟩
    · rcases ai.mp hx with⟨c,q,e,hf⟩;have V:=d.t _ d.b n hn;exact⟨c,aW P u,cf d f i L,
       aW P n,cf d f i V,
       aW P x,cf d f i (d.T o c),
       jo ⟨u,ab,rfl⟩,jo ⟨n,h n hn,rfl⟩,
       jo ⟨x,s x c,rfl⟩,
       q,d.t _ (c7 d f i).1 q (jH i (bY e)),
       e,hf⟩
    · obtain⟨_,_,p1⟩:=jp (show O u cu∈aV a (aW P)from h1)
      obtain⟨_,_,p2⟩:=jp (show O n cn∈aV a (aW P)from h2)
      obtain⟨_,_,p3⟩:=jp (show O x cx∈aV a (aW P)from h3);rcases Xj p1 with⟨rfl,rfl⟩
      rcases Xj p2 with⟨rfl,rfl⟩;rcases Xj p3 with⟨rfl,rfl⟩;exact ai.mpr ⟨c,q,e,hf⟩⟩
private lemma jd{M:Set Z.{u}}(d:ZM M) {P X a fs i L:Z.{u}}(g:P∈M)(p:QP P)
 (V:X∈M)(l:fs∈M)(s:i∈M)(aj:L∈M)
 (I:aV a (aW P)∈M)
 (k:∀u∈fs,u∈a)(j:∀n∈Q,n∈a)(ai:∀x∈X,x∈a)
 (h:Z.{u}→Z.{u})(w:∀u∈fs,h u∈M)
 (e:∀u,h u=K (fun x=>∃n∈Q,∃q,QK P q i∧bF M P cM q ![aW P u,aW P n,aW P x,L]) X) :
 aV fs h∈M:=
 d.m l ![X,Q,P,i,L,aV a (aW P)] (V6 V d.b g s aj I) h w (bl (bQ (aZ 0 2) (aT (aZ 0 3)
  (bp d 4 (b0 (![2,0,1,6,7,8,9]) (go d))))))
  fun u hu y hy=>⟨fun ab=>(e u).symm▸Qx fun x=>⟨fun hx=>by
   rcases(ab x (d.T hy hx)).mp hx with⟨c,n,o,cu,_,cn,_,cx,_,h1,h2,h3,q,_,f,hf⟩
   obtain⟨_,_,p1⟩:=jp (show O u cu∈aV a (aW P)from h1)
   obtain⟨_,_,p2⟩:=jp (show O n cn∈aV a (aW P)from h2)
   obtain⟨_,_,p3⟩:=jp (show O x cx∈aV a (aW P)from h3);rcases Xj p1 with⟨rfl,rfl⟩
   rcases Xj p2 with⟨rfl,rfl⟩;rcases Xj p3 with⟨rfl,rfl⟩;exact Xi ⟨c,n,o,q,f,hf⟩,
   fun hx=>by
    rcases Xh hx with⟨c,n,o,q,f,hf⟩;exact(ab x (d.T V c)).mpr ⟨c,n,o,aW P u,cf d g p (d.T l hu),
     aW P n,cf d g p (d.t _ d.b n o),
     aW P x,cf d g p (d.T V c),
     jo ⟨u,k u hu,rfl⟩,jo ⟨n,j n o,rfl⟩,
     jo ⟨x,ai x c,rfl⟩,
     q,d.t _ (c7 d g p).1 q (jH p (bY f)),
     f,hf⟩⟩,
   fun hyE=>by
    subst hyE;intro x _;have av:x∈h u↔x∈X∧∃n∈Q,∃q,QK P q i∧bF M P cM q ![aW P u,aW P n,aW P x,L]:=by
     rw[e u];exact Qs
    refine⟨fun hx=>?_,fun⟨c,n,o,cu,_,cn,_,cx,_,h1,h2,h3,q,_,f,hf⟩=>?_⟩
    · rcases av.mp hx with⟨c,n,o,q,f,hf⟩;exact⟨c,n,o,aW P u,cf d g p (d.T l hu),
       aW P n,cf d g p (d.t _ d.b n o),
       aW P x,cf d g p (d.T V c),
       jo ⟨u,k u hu,rfl⟩,jo ⟨n,j n o,rfl⟩,
       jo ⟨x,ai x c,rfl⟩,
       q,d.t _ (c7 d g p).1 q (jH p (bY f)),
       f,hf⟩
    · obtain⟨_,_,p1⟩:=jp (show O u cu∈aV a (aW P)from h1)
      obtain⟨_,_,p2⟩:=jp (show O n cn∈aV a (aW P)from h2)
      obtain⟨_,_,p3⟩:=jp (show O x cx∈aV a (aW P)from h3);rcases Xj p1 with⟨rfl,rfl⟩
      rcases Xj p2 with⟨rfl,rfl⟩;rcases Xj p3 with⟨rfl,rfl⟩;exact av.mpr ⟨c,n,o,q,f,hf⟩⟩
private lemma jh{M:Set Z.{u}}(m:ZM M) {X:Z.{u}}(c:Z.{u}→Z.{u}) (l:dn M X∈M) (i:∀u∈bk X,c u∈M)
 (f:aV (bk X) c∈M) :
 K (fun d=>∀u∈bk d,c u⊆d) (dn M X)∈M:=
 m.e l ![Q,aV (bk X) c] (V2 m.b f) (bl (bE (bp m 2 (eI m 1 0 2)) (bl (bE (aY m 4 1 0) (da m 0 2)))))
  fun d q=>by
   have o:=(jz q).2.1;have p:=(jz q).1;refine⟨fun h u _ ⟨nv,hnv,g⟩ hu' _ huh=>?_,fun h u w=>?_⟩
   · obtain⟨_,_,x⟩:=jp (show O u hu'∈aV (bk X) c from huh);rcases Xj x with⟨rfl,rfl⟩
     obtain⟨n,rfl⟩:=(bL _).mp hnv;exact h u (ck.mpr ⟨n,g⟩)
   · obtain⟨n,g⟩:=ck.mp w;have j:u∈bk X:=ck.mpr ⟨n,⟨fun z s=>by
      obtain⟨k,y,a,I,rfl⟩:=g.1 z s;exact⟨k,y,a,o I,rfl⟩,g.2⟩⟩
     exact h u (fg m p g) ⟨aS n,bc n,g⟩ (c u) (i u j) (jo ⟨u,j,rfl⟩)
private lemma i7{M:Set Z.{u}}(e:ZM M) {P X c b u n i k:Z.{u}}(j:P∈M)(hP:QP P)
 (aj:X∈M)(f:b∈M)(y:aW P u∈M)(I:aW P n∈M)
 (m:i∈M)(g:aV c (aW P)∈M)(L:∀x∈X,x∈c)
 (o:k∈M)(p:∀x∈k,x∈X)
 (a:Z.{u}→Z.{u})(w:∀x∈k,a x∈M)
 (d:∀x,a x=K (fun q=>QK P q b∧bF M P cM q ![aW P u,aW P n,aW P x,i]) (bW P)) :
 bt a k∈M:=
 e.l o ![bW P,P,b,aW P u,aW P n,i,aV c (aW P)] (V7 ((c7 e j hP).1) j f y I m g) a w
  (aU (aT (aY e 9 1 0) (bl (bQ (aZ 0 3) (aT (aZ 0 4) (aT (cl e 5 0 6)
   (b0 (![5,0,7,8,1,9]) (fQ e))))))))
  fun x hx s ai=>by
   have V:=p x hx;refine⟨fun⟨cx,_,hxcx,hall⟩=>?_,fun hs=>?_⟩
   · obtain⟨_,_,hp⟩:=jp (show O x cx∈aV c (aW P)from hxcx);rcases Xj hp with⟨rfl,rfl⟩;rw[d x]
     exact Qx fun q=>⟨fun h1=>Xi ((hall q (e.T ai h1)).mp h1),
      fun h2=>(hall q (e.t _ (c7 e j hP).1 q (Xh h2).1)).mpr (Xh h2)⟩
   · subst hs;refine⟨aW P x,cf e j hP (e.T aj V),jo ⟨x,L x V,rfl⟩,fun q _=>?_⟩
     have ab:q∈a x↔q∈bW P∧QK P q b∧bF M P cM q ![aW P u,aW P n,aW P x,i]:=by rw[d x];exact Qs
     exact⟨fun h=>ab.mp h,fun h=>ab.mpr h⟩
private def fo:QF 1:=.all (.all (.all (.imp (bU 3 2 1) (.imp (bU 3 2 0) (.eq 1 0)))))
private lemma ji{M:Set Z.{u}}(p:ZM M){P G d:Z.{u}} (n:P∈M)(o:QP P)(q:QJ M P G)(g:d∈M)
 (m:ZM (QO M P G))
 (h:∀a c b:Z.{u},O a c∈bb G d→O a b∈bb G d→c=b) :
 ∃i∈G,bF M P fo i ![d]:=
 (dh p n o q fo ![d] (V1 g)).mp fun a l c f b e k j=>h a c b ((bd m 3 2 1 _ l f).mp k)
  ((bd m 3 2 0 _ l e).mp j)
private lemma jj{M:Set Z.{u}}(w:ZM M){P i e f a c b:Z.{u}} (p:P∈M)(s:QP P)(q:QJ M P i)(j:f∈M)
 (h:ZM (QO M P i))
 (d:e∈i)(g:bF M P fo e ![f])
 (m:a∈QO M P i)(o:c∈QO M P i)(n:b∈QO M P i)
 (l:O a c∈bb i f)(k:O a b∈bb i f):c=b:=
 ((dh w p s q fo ![f] (V1 j)).mpr ⟨e,d,g⟩) a m c o b n ((bd h 3 2 1 _ m o).mpr l)
  ((bd h 3 2 0 _ m n).mpr k)
private lemma jk{M:Set Z.{u}}(i:ZM M){P G c u n x:Z.{u}}
 (a:P∈M)(d:QP P)(j:QJ M P G)(b:ZM (QO M P G))
 (m:u∈M)(o:n∈M)(l:x∈M)(e:c∈M)
 (w:O (O u n) x∈bb G c) :
 ∃k∈G,bF M P cM k ![aW P u,aW P n,aW P x,c]:=by
 have g:=de i a d j.1 m;have h:=de i a d j.1 o;have y:=de i a d j.1 l
 have q:bb G (aW P u)=u:=du d j.1 u;have s:bb G (aW P n)=n:=du d j.1 n
 have p:bb G (aW P x)=x:=du d j.1 x;exact(dh i a d j cM ![aW P u,aW P n,aW P x,c]
  (V4 (cf i a d m) (cf i a d o) (cf i a d l) e)).mp
  ((br _ _).mpr ⟨O u n,b.f g h,(a7 _ _ _).mpr ⟨(bR b.t b.z.2.1 0 1 2 _ (b.f g h)
   (by change bb G (aW P u)∈_;rwa[q])
   (by change bb G (aW P n)∈_;rwa[s])).mpr
   (by change O u n=(bb G (aW P u)).pair (bb G (aW P n));rw[q,s]),
   (bd b 4 0 3 _ (b.f g h)
    (by change bb G (aW P x)∈_;rwa[p])).mpr
    (by change O (O u n) (bb G (aW P x))∈bb G c;rwa[p])⟩⟩)
private lemma g9{M:Set Z.{u}}(l:ZM M){P c q g u n x:Z.{u}}
 (a:P∈M)(h:QP P)(b:QJ M P c)(f:ZM (QO M P c))
 (s:u∈M)(w:n∈M)(p:x∈M)(i:g∈M)
 (m:q∈c)(ab:bF M P cM q ![aW P u,aW P n,aW P x,g]) :
 O (O u n) x∈bb c g:=by
 obtain⟨pr,d,k⟩:=(br _ _).mp ((dh l a h b cM ![aW P u,aW P n,aW P x,g]
  (V4 (cf l a h s) (cf l a h w) (cf l a h p) i)).mpr ⟨q,m,ab⟩)
 rcases(a7 _ _ _).mp k with⟨V,o⟩;have huG:=de l a h b.1 s;have hnG:=de l a h b.1 w
 have hxG:=de l a h b.1 p;have I:bb c (aW P u)=u:=du h b.1 u;have L:bb c (aW P n)=n:=du h b.1 n
 have y:bb c (aW P x)=x:=du h b.1 x;have j:pr=O u n:=by
  have h1:=(bR f.t f.z.2.1 0 1 2 _ d
   (by change bb c (aW P u)∈_;rwa[I])
   (by change bb c (aW P n)∈_;rwa[L])).mp V
  change pr=(bb c (aW P u)).pair (bb c (aW P n))at h1;rwa[I,L]at h1
 have e:=(bd f 4 0 3 _ d
  (by change bb c (aW P x)∈_;rwa[y])).mp o
 change O pr (bb c (aW P x))∈bb c g at e;rwa[j,y]at e
private lemma jb{M:Set Z.{u}}(d:ZM M){D:Z.{u}} (c:D∈M)(f:Z.{u}→Z.{u})(b:aV D f∈M)
 (a:∀x∈D,f x∈M):bt f D∈M:=
 d.l c ![aV D f] (V1 b) f a (aY d 2 0 1) fun x g y _=>⟨fun h=>by
  obtain⟨_,_,i⟩:=jp (show O x y∈aV D f from h);rcases Xj i with⟨rfl,j⟩;exact j,
  fun e=>e▸jo ⟨x,g,rfl⟩⟩
private lemma ja{M:Set Z.{u}}(h:QT M) {P b w u n k j m l:Z.{u}}(c:P∈M)(p:QP P)
 (q:QM P b)(d:w∈M)(V:u∈M)(ab:n∈M)
 (av:k∈M)(aj:j∈M)(s:bF M P fo b ![w])
 (i:QK P m b)(L:bF M P cM m ![aW P u,aW P n,aW P k,w])
 (y:QK P l b)(I:bF M P cM l ![aW P u,aW P n,aW P j,w])
 (aF:k≠j):¬ ∃r,QK P r m∧QK P r l:=by
 rintro⟨r,e,x⟩;have hM:ZM M:=⟨h.2.1,h.2.2⟩;obtain⟨G',a,o⟩:=g4 h.1 p (bY e);have ai:=eZ h c p a
 have g:ZM (QO M P G'):=⟨ai.2.1,ai.2.2⟩;exact aF (jj hM c p a d g (a.1.2.2.1 r o b q (cF p e i)) s
  (g.f (de hM c p a.1 V) (de hM c p a.1 ab))
  (de hM c p a.1 av) (de hM c p a.1 aj)
  (g9 hM c p a g V ab av d (a.1.2.2.1 r o _ (bY i) e) L)
  (g9 hM c p a g V ab aj d (a.1.2.2.1 r o _ (bY y) x) I))
private lemma jg{M:Set Z.{u}}(ai:QT M) {P X bj j aj u n g:Z.{u}}(V:P∈M)(hP:QP P)(cn:f9 M P)
 (aL:X∈M)(aF:QM P j)(w:j∈M)(o:aj∈M)
 (I:aV bj (aW P)∈M)(bi:∀x∈X,x∈bj)
 (cp:u∈M)(cu:n∈M)(aJ:bF M P fo j ![aj])(k:g∈M)
 (l:∀x∈g,x∈X)
 (b:Z.{u}→Z.{u})(a0:∀x∈g,b x∈M)
 (bn:∀x∈g,b x≠∅)
 (bm:∀x∈g,∀q∈b x,QK P q j∧bF M P cM q ![aW P u,aW P n,aW P x,aj])
 (ab:∀x,b x=K (fun q=>QK P q j∧bF M P cM q ![aW P u,aW P n,aW P x,aj]) (bW P)) :
 QC M g:=by
 have hM:ZM M:=⟨ai.2.1,ai.2.2⟩;have cx:=(c7 hM V hP).1;have a1:=cf hM V hP cp
 have a2:=cf hM V hP cu;have av:bt b g∈M:=i7 hM V hP aL w a1 a2 o I bi k l b a0 ab
 obtain⟨i,b2,ch,cm⟩:=hM.S av fun s hs=>by obtain⟨x,hx,rfl⟩:=jr hs;exact bn x hx
 have a:∀x∈g,QK P (Y i (b x)) j∧bF M P cM (Y i (b x)) ![aW P u,aW P n,aW P x,aj]:=
  fun x hx=>bm x hx (Y i (b x)) (cm _ (jq ⟨x,hx,rfl⟩))
 have m:∀e∈g,∀f∈g,e≠f→¬ ∃r,QK P r (Y i (b e))∧QK P r (Y i (b f)):=
  fun e c f d=>ja ai V hP aF o cp cu (hM.T aL (l e c)) (hM.T aL (l f d)) aJ
   (a e c).1 (a e c).2 (a f d).1 (a f d).2
 have y:aV g (fun x=>Y i (b x))∈M:=i9 hM V hP aL w a1 a2 o bi I b2 ch k l a0
  (fun x _=>ab x) (fun x hx=>bY (a x hx).1) (fun _ _=>rfl)
 have cy:bt (fun x=>Y i (b x)) g∈M:=jb hM k (fun x=>Y i (b x)) y
  fun x hx=>hM.T cx (jH hP (bY (a x hx).1))
 have c1:QC M (bt (fun x=>Y i (b x)) g):=cn _ cy
  (fun p hp=>by obtain⟨x,hx,rfl⟩:=jr hp;exact bY (a x hx).1)
  (fun df b1 c2 bo ci=>by
   obtain⟨e,c,rfl⟩:=jr b1;obtain⟨f,d,rfl⟩:=jr bo
   exact m e c f d (fun h=>ci (W4 (fun x=>Y i (b x)) h)))
 exact hM.L k c1 y (bA fun x hx=>jq ⟨x,hx,rfl⟩) fun e c f d cv=>Q4 fun ci=>by
  rw[bw c,bw d]at cv;have cs:=bY (a e c).1;exact m e c f d ci ⟨_,c0 hP cs,cv▸c0 hP cs⟩
private lemma jc{M:Set Z.{u}}(d:ZM M) (f:Z.{u}→Z.{u})(c:aV Q f∈M) (e:∀n∈Q,f n∈M) :
 (bt (Y (aV Q f)) Q).sUnion∈M:=
 d.h (d.l d.b ![aV Q f] (V1 c) (Y (aV Q f)) (fun n a=>(bw a).symm▸e n a) (aY d 2 0 1) fun n a y _=>
  ⟨fun h=>by
   obtain⟨_,_,p⟩:=jp (show O n y∈aV Q f from h);rcases Xj p with⟨rfl,rfl⟩;exact(bw a).symm,
   fun g=>by rw[g,bw a];exact jo ⟨n,a,rfl⟩⟩)
private lemma gW{M:Set Z.{u}}(a0:QT M){P:Z.{u}} (j:P∈M)(hP:QP P)(eg:f9 M P) :QR M P:=by
 have c:ZM M:=⟨a0.2.1,a0.2.2⟩;have e8:=(c7 c j hP).1;intro X ab _ S bi G hG
 have cu:ZM (QO M P G):=⟨(eZ a0 j hP hG).2.1,(eZ a0 j hP hG).2.2⟩
 have p:∀{z},z∈M→z∈QO M P G:=fun hz=>de c j hP hG.1 hz;refine⟨p bi.1,fun a ha=>by
  rcases bi.2.1 a ha with⟨e3,e2,e4⟩;exact⟨p e3,e2,gp (fun _ h=>p h) e4⟩,fun C cy=>?_⟩
 obtain⟨g,d1,en,d2⟩:=i5 cu (p ab) cy;let fs:=bk X;have w:=c.G ab;have ev:=p w
 obtain⟨R,ee,bn,bm⟩:=iT cu (p ab) d1 en;obtain⟨eh,i,_,av⟩:=cb.mp ee
 obtain⟨aL,aF,cp⟩:=ji c j hP hG i cu fun a df c2 h1 h2=>bn a df c2 (av▸h1) (av▸h2);let aJ:QF 4:=cM
 let E:=fun u n:Z.{u}=>K (fun x=>∃q,QK P q aL∧bF M P aJ q ![aW P u,aW P n,aW P x,eh]) X
 let aj:=(X∪fs)∪Q;have fb:aj∈M:=c.s (c.s ab w) c.b;have L:aV aj (aW P)∈M:=f5 c j hP fb
 let fR:=aV aj (aW P);have bj:∀x∈X,x∈aj:=fun _ h=>Xl (Q8 (Xl (Q8 h)))
 have a2:∀u∈fs,u∈aj:=fun _ h=>Xl (Q8 (Xl (Q9 h)));have a1:∀n∈Q,n∈aj:=fun _ h=>Xl (Q9 h)
 have l:=c.T e8 (jH hP (hG.1.1 aL aF));have c1:∀u∈fs,∀n∈Q,E u n∈M:=fun u hu n I=>
  jf c j hP ab l i L (c.T w hu) (a2 u hu) (c.t _ c.b n I) (a1 n I) bj
 have fn:∀u∈fs,∀n∈Q,QC M (E u n):=fun u hu n I=>jg a0 j hP eg ab (hG.1.1 aL aF) l i L bj
  (c.T w hu) (c.t _ c.b n I) cp (c1 u hu n I)
  (fun _ h=>(Xh h).1)
  (fun x=>K (fun q=>QK P q aL∧bF M P cM q ![aW P u,aW P n,aW P x,eh]) (bW P))
  (fun x hx=>i8 c j hP l (cf c j hP (c.T w hu)) (cf c j hP (c.t _ c.b n I))
   (cf c j hP (c.T ab (Xh hx).1)) i)
  (fun x hx he=>by obtain⟨q,hq,hf⟩:=(Xh hx).2;exact Qe q (he▸Xi ⟨jH hP (bY hq),hq,hf⟩))
  (fun _ _ _ hq=>(Xh hq).2) (fun _=>rfl)
 let e:=fun u:Z.{u}=>(bt (E u) Q).sUnion;have f:∀u x,x∈e u↔∃n∈Q,x∈E u n:=fun u x=>by
  simp only[e,Qg,a8];exact⟨fun⟨_,⟨n,I,rfl⟩,hx⟩=>⟨n,I,hx⟩,fun⟨n,I,hx⟩=>⟨_,⟨n,I,rfl⟩,hx⟩⟩
 have o:∀u∈fs,e u∈dn M X:=fun u hu=>by
  have cv:aV Q (E u)∈M:=je c j hP ab l i L (c.T w hu) (a2 u hu) a1 bj (E u) (c1 u hu) (fun _=>rfl)
  have ep:e u=(bt (Y (aV Q (E u))) Q).sUnion:=W4 U (Qx fun s=>a8.trans
   ((W6 fun n=>W5 fun I=>by rw[bw I]).trans a8.symm))
  have hC:QC M (e u):=ep▸c.V c.b c.D cv
   (fun z hz=>by obtain⟨n,I,rfl⟩:=jp hz;exact⟨n,I,_,rfl⟩)
   (fun n I=>⟨E u n,jo ⟨n,I,rfl⟩,fun b hb=>by obtain⟨_,_,hp⟩:=jp hb;rcases Xj hp with⟨rfl,rfl⟩;rfl⟩)
   fun n I=>(bw I).symm▸fn u hu n I
  have fa:e u∈M:=ep.symm▸jc c (E u) cv (c1 u hu);exact b6.mpr ⟨fa,fun x hx=>by
   obtain⟨_,_,ew⟩:=(f u x).mp hx;exact(Xh ew).1,hC⟩
 let b2:=aV fs e;have ai:b2∈M:=jd c j hP ab w l i L a2 a1 bj e (fun u hu=>(jz (o u hu)).1)
  (fun u=>Qx fun x=>((f u x).trans ⟨fun⟨n,I,hx⟩=>⟨(Xh hx).1,n,I,(Xh hx).2⟩,
   fun⟨hx,n,I,h⟩=>⟨n,I,Xi ⟨hx,h⟩⟩⟩).trans Qs.symm)
 let fE:=dn M X;have bo:=c.ay ab;let D:=K (fun d=>∀u∈bk d,e u⊆d) fE
 have fv:D∈M:=jh c e bo (fun u hu=>(jz (o u hu)).1) ai;have cs:QL M X D:=iQ c e o ai bo fv
 obtain⟨d,ez,e0⟩:=bi.2.2 D cs;rcases Xh e0 with⟨ea,eb⟩;rcases jz ea with⟨eR,er,e1⟩
 refine⟨d,ez,d2 d ⟨p eR,er,gp (fun _ h=>p h) e1⟩ fun u hu x ei=>?_⟩;have b1:u∈fs:=by
  obtain⟨m,el⟩:=ck.mp hu;exact ck.mpr ⟨m,⟨fun z hz=>by
   obtain⟨k,hk,y,hy,rfl⟩:=el.1 z hz;exact⟨k,hk,y,er hy,rfl⟩,el.2⟩⟩
 obtain⟨n,I,cx⟩:=(bm u b1 x).mp ei;have ej:=(jz (aX en b1)).2.1 ei
 obtain⟨dv,cm,cn⟩:=jk c j hP hG cu (c.T w b1) (c.t _ c.b n I) (c.T ab ej) i (av.symm▸cx)
 obtain⟨q,_,ci,ch⟩:=hG.1.2.2.2 aL aF dv cm;exact eb u hu ((f u x).mpr ⟨n,I,Xi
  ⟨ej,q,ci,ex hP aJ _ ch cn⟩⟩)
private lemma c3{a x:Z.{u}}:x∈bD a↔x=a∨x∈a:=Qn
private lemma d0{s:Z.{u}}(h:s≠∅):∃x,x∈s:=Q4 fun a=>h (Qx fun x=>
 ⟨fun b=>Q7 (a ⟨x,b⟩),fun b=>(Qe x b).elim⟩)
private noncomputable def bK(x:Z.{u}):ℕ:=@dite _ (∃n,x=aS n) (Q0 _) (fun h=>Q3 h) (fun _=>0)
private lemma cI(n:ℕ):bK (aS n)=n:=by
 classical
 have a:∃m,aS n=aS m:=⟨n,rfl⟩;change dite _ _ _=n;rw[W0 a];exact dy (Q2 a).symm
private lemma cR{x:Z.{u}}(a:x∈Q) :aS (bK x)=x:=by obtain⟨n,rfl⟩:=(bL _).mp a;rw[cI]
private lemma ZM.aq{M:Set Z.{u}}(q:ZM M){k:ℕ} {j:Z.{u}}(f:j∈M)(e:j.IsOrdinal)
 (a:Fin k→Z.{u})(o:∀i,a i∈M)
 (b:Z.{u}→Z.{u})(c:∀t∈M,b t∈M)
 {P:(Fin (k+2)→Z.{u})→Prop}(p:bs M P)
 (h:∀t∈M,∀y∈M,P (W9 t (W9 y a))↔y=b t) :
 ∃F∈M,(∀z∈F,∃d∈j,∃y∈M,z=O d y)∧(∀d∈j,∃! y,O d y∈F)∧(∀d∈j,Y F d=b (be F d)):=by
 rcases p with⟨l,g⟩;exact q.X f e b c ⟨k,l,a,o,fun t n y m=>(g _ (b3 n (b3 m o))).trans (h t n y m)⟩
private lemma ZM.aM{M:Set Z.{u}}(q:ZM M){k:ℕ} {A g:Z.{u}}(s:A∈M)(l:g∈A)
 (b:Fin k→Z.{u})(w:∀i,b i∈M)
 (c:Z.{u}→Z.{u})(d:∀a∈A,c a∈A)
 {P:(Fin (k+2)→Z.{u})→Prop}(I:bs M P)
 (o:∀a∈A,∀y∈M,P (W9 a (W9 y b))↔y=c a) :
 ∃e∈M,Qq e Q A∧Y e ∅=g∧∀n,Y e (aS (n+1))=c (Y e (aS n)):=by
 have p:aV A c∈M:=q.m s b w c (fun a x=>q.T s (d a x)) I o;obtain⟨e,j,f,L,h⟩:=q.ar s l p (bA d)
 exact⟨e,j,f,L,fun n=>(h n).trans (bw (aX f (bc n)))⟩
private lemma iA{M W:Set Z.{u}}(l:ZM M)(k:ZM W) (a:M⊆W)(f:¬QC W (a9 M)):a9 W=a9 M:=by
 have i:a9 M⊆a9 W:=fun α g=>by rcases l.c.mp g with⟨d,b,e⟩;exact k.c.mpr ⟨a d,b,gp a e⟩
 rcases(dd l.n k.n).mp i with j|h
 · exact j.symm
 · exact YX (k.c.mp h).2.2 f
private def dF(P:Z.{u}→Prop)(k:Z.{u}):Prop:=k∈Q∧P k∧∀j∈k,¬P j
private lemma iR{P:Z.{u}→Prop}(c:∃k∈Q,P k) :∃k,dF P k:=by
 rcases c with⟨f,a,b⟩;obtain⟨m,rfl⟩:=(bL _).mp a
 classical
 have e:∃n,P (aS n):=⟨m,b⟩;refine⟨aS (Nat.find e),bc _,Nat.find_spec e,fun j g d=>?_⟩
 obtain⟨i,h,rfl⟩:=jC g;exact Nat.find_min e h d
private lemma ft{P:Z.{u}→Prop}{b a:Z.{u}} (d:dF P b)(c:dF P a):b=a:=by
 rcases cA (bq dH d.1) (bq dH c.1)with h|h|h
 · exact YX d.2.1 (c.2.2 b h)
 · exact h
 · exact YX c.2.1 (d.2.2 a h)
private noncomputable def cW(P:Z.{u}→Prop):Z.{u}:=@dite _ (∃k,dF P k) (Q0 _)
 (fun h=>Q3 h) (fun _=>∅)
private lemma dp{P:Z.{u}→Prop}(a:∃k∈Q,P k) :dF P (cW P):=by
 classical
 have h:=iR a;change dF P (dite _ _ _);rw[W0 h];exact Q2 h
private def dU(f A:Z.{u}):Prop:=∀b∈A,∀a∈A,Y f b=Y f a→b=a
private def gx(f A:Z.{u})(w:Z.{u}):Prop:=∃x∈A,O x w∈f
private def eN(f A:Z.{u}):Prop:={m:ℕ|¬gx f A (aS m)}.Infinite
private lemma iy{f A:Z.{u}}(g:eN f A) (fin:Finset ℕ)(a:ℕ) :∃m,a≤m∧m∉fin∧¬gx f A (aS m):=by
 have c:({m:ℕ|¬gx f A (aS m)} \((↑fin:Set ℕ)∪↑(WP a))).Nonempty:=
  (g.sdiff (fin.finite_toSet.union (WP a).finite_toSet)).nonempty
 rcases c with⟨m,e,b⟩;refine⟨m,?_,fun h=>b (Q8 h),e⟩
 by_contra d;exact b (Q9 (WU.mpr (WR.mpr (by omega))))
private def dL(e b c:Z.{u}):Set Z.{u}:={a:Z.{u}|a∈b∧Y (Y e b) a≠Y (Y e c) a}
private def c6(M:Set Z.{u})(e:Z.{u}):Prop:=e∈M∧Qq e (a9 M) (bZ M (bf (a9 M) Q))∧
 (∀a∈a9 M,Qq (Y e a) a Q∧dU (Y e a) a∧eN (Y e a) a)∧
 (∀a∈a9 M,∀b∈a9 M,a⊆b→(dL e a b).Finite)
private def eO(s a r:Z.{u}):Prop:=dF (fun k=>O k a∈s) r
private def dT(C H s g:Z.{u}):Prop:=(∀z∈g,∃a∈C,∃w∈H,z=O a w)∧(∀a∈C,∃! w,O a w∈g)∧
 ∀a∈C,∀b w:Z.{u},eO s a b→O a w∈g→dF (fun v=>v∈H∧∀d∈C,∀c u:Z.{u},eO s d c→ c∈b→O d u∈g→u∈v) w
private lemma gm{C H s y x:Z.{u}} (hs:∀i∈C,∃r∈Q,O r i∈s) (w:dT C H s y)(q:dT C H s x):y=x:=by
 have aJ:∀n,∀i∈C,∀p,eO s i p→ p=aS n→∀b a,O i b∈y→O i a∈x→b=a:=by
  intro n;refine Nat.strong_induction_on n fun n ih i c p aj hn b a l k=>?_
  have av:=w.2.2 i c p b aj l;have o:=q.2.2 i c p a aj k
  have I:∀v,(v∈H∧∀P∈C,∀g u,eO s P g→ g∈p→O P u∈y→u∈v)↔(v∈H∧∀P∈C,∀g u,eO s P g→ g∈p→O P u∈x→u∈v):=by
   intro v;refine W5 fun _=>YR fun P=>W7 fun V=>YR fun g=>?_
   constructor
   · intro h u f L d;obtain⟨m,hm,aF⟩:=jC (hn▸L);obtain⟨ai,e,_⟩:=w.2.1 P V
     rw[←ih m hm P V g f aF ai u e d];exact h ai f L e
   · intro h u f L e;obtain⟨m,hm,aF⟩:=jC (hn▸L);obtain⟨ab,d,_⟩:=q.2.1 P V
     rw[ih m hm P V g f aF u ab e d];exact h ab f L d
  exact ft av ⟨o.1,(I a).mpr o.2.1,fun j hj aL=>o.2.2 j hj ((I j).mp aL)⟩
 ext z;constructor
 · intro hz;obtain⟨i,c,b,_,rfl⟩:=w.1 z hz;obtain⟨a,k,_⟩:=q.2.1 i c;have hr:=dp (hs i c)
   obtain⟨n,hn⟩:=(bL _).mp hr.1;rwa[aJ n i c _ hr hn b a hz k]
 · intro hz;obtain⟨i,c,a,_,rfl⟩:=q.1 z hz;obtain⟨b,l,_⟩:=w.2.1 i c;have hr:=dp (hs i c)
   obtain⟨n,hn⟩:=(bL _).mp hr.1;rwa[←aJ n i c _ hr hn b a l hz]
private lemma g3{M:Set Z.{u}}(hM:ZM M){C H s:Z.{u}} (cy:∀x∈C,x∈M)(a2:{x:Z.{u}|x∈C}.Finite)
 (_hHsub:H⊆Q)(a1:{m:ℕ|aS m∈H}.Infinite)
 (hs:∀i∈C,∃r∈Q,O r i∈s)
 (aL:∀r∈Q,∀av x₂,O r av∈s→ O r x₂∈s→av=x₂) :
 ∃g∈M,dT C H s g∧dU g C∧{z:Z.{u}|z∈g}.Finite:=by
 let a:Z.{u}→ℕ:=fun i=>bK (cW (fun k=>O k i∈s));have d:∀i∈C,eO s i (aS (a i)):=fun i o=>by
  have h:=dp (hs i o);dsimp only[a];rwa[cR h.1]
 let val:ℕ→Z.{u}:=fun n=>Nat.strongRecOn n fun n rec=>cW (fun v=>v∈H∧
  ∀p∈C,∀m:ℕ,(hm:m<n)→a p=m→ rec m hm∈v)
 have V:∀n:ℕ,val n=cW (fun v=>v∈H∧∀p∈C,∀m:ℕ,m<n→a p=m→val m∈v):=
  fun n=>by dsimp only[val,Nat.strongRecOn];rw[Xd]
 have c:∀n:ℕ,dF (fun v=>v∈H∧∀p∈C,∀m:ℕ,m<n→a p=m→val m∈v) (val n):=by
  intro n;refine Nat.strong_induction_on n fun n ih=>?_
  rw[V n];apply dp;let bm:ℕ:=((WP n).sup fun m=>bK (val m))+1
  have cs:({k:ℕ|aS k∈H} \ ↑(WP bm)).Nonempty:=(a1.sdiff (WP bm).finite_toSet).nonempty
  rcases cs with⟨k,cu,b2⟩;have hkb:bm≤k:=by
   by_contra aj;exact b2 (WU.mpr (WR.mpr (by omega)))
  refine⟨aS k,bc k,cu,fun p _ m hm _=>?_⟩;have ci:val m∈Q:=(ih m hm).1;rw[←cR ci,bH]
  have hle:bK (val m)≤(WP n).sup fun j=>bK (val j):=Yh (f:=fun j=>bK (val j)) (WR.mpr hm);omega
 let g:=aV C (fun i=>val (a i));have ab:{z:Z.{u}|z∈g}.Finite:=by
  refine(a2.image (fun i=>O i (val (a i)))).subset fun z hz=>?_
  obtain⟨i,o,rfl⟩:=jp hz;exact⟨i,o,rfl⟩
 have cx:g∈M:=hM.I (fun z hz=>by
  obtain⟨i,o,rfl⟩:=jp hz;exact hM.f (cy i o) (hM.t _ hM.b _ (c (a i)).1)) ab
 have a0:dT C H s g:=by
  refine⟨fun z hz=>?_,fun i o=>?_,fun i o ch w bn hw=>?_⟩
  · obtain⟨i,o,rfl⟩:=jp hz;exact⟨i,o,_,(c (a i)).2.1.1,rfl⟩
  · refine⟨val (a i),jo ⟨i,o,rfl⟩,fun w hw=>?_⟩
    obtain⟨_,_,hp⟩:=jp hw;rcases Xj hp with⟨rfl,rfl⟩;rfl
  · obtain⟨_,_,hp⟩:=jp hw;rcases Xj hp with⟨rfl,rfl⟩;have aF:ch=aS (a i):=ft bn (d i o)
    have bi:=c (a i);have aJ:∀v,(v∈H∧∀p∈C,∀m<a i,a p=m→val m∈v)↔
     (v∈H∧∀p∈C,∀ai u,eO s p ai→ ai∈ch→O p u∈g→u∈v):=
     fun v=>W5 fun _=>⟨fun h p P ai u bo aj cm=>by
      have cn:ai=aS (a p):=ft bo (d p P);have b1:a p<a i:=bH.mp (aF▸cn▸aj)
      obtain⟨_,_,cp⟩:=jp cm;rcases Xj cp with⟨rfl,rfl⟩;exact h p P (a p) b1 rfl,
      fun h p P m hm hid=>by subst hid;exact h p P _ _ (d p P) (aF.symm▸bH.mpr hm) (jo ⟨p,P,rfl⟩)⟩
    exact⟨bi.1,(aJ _).mp bi.2.1,fun j hj h1=>bi.2.2 j hj ((aJ j).mpr h1)⟩
 refine⟨g,cx,a0,fun e y l q bj=>?_,ab⟩;rw[bw y,bw q]at bj;rcases Wp (a e) (a l)with aj|hid|cv
 · have L:=(c (a l)).2.1.2 e y (a e) aj rfl;rw[bj]at L;exact YX L (Qr _)
 · exact aL _ (bc (a e)) e l (d e y).2.1 (hid▸(d l q).2.1)
 · have L:=(c (a e)).2.1.2 l q (a l) cv rfl;rw[←bj]at L;exact YX L (Qr _)
private noncomputable def bg(z:Z.{u}):Z.{u}:=@dite _ (∃a b:Z.{u},z=O a b) (Q0 _)
 (fun h=>Q3 h) (fun _=>∅)
private noncomputable def cj(z:Z.{u}):Z.{u}:=@dite _ (∃a b:Z.{u},z=O a b) (Q0 _)
 (fun h=>Q3 (Q2 h)) (fun _=>∅)
private lemma bh(a b:Z.{u}):bg (O a b)=a:=by
 classical
 have h:∃c b':Z.{u},O a b=O c b':=⟨a,b,rfl⟩;change dite _ _ _=a;rw[W0 h]
 exact(Xj (Q2 (Q2 h))).1.symm
private lemma co(a b:Z.{u}):cj (O a b)=b:=by
 classical
 have h:∃c b':Z.{u},O a b=O c b':=⟨a,b,rfl⟩;change dite _ _ _=b;rw[W0 h]
 exact(Xj (Q2 (Q2 h))).2.symm
private lemma fO{M:Set Z.{u}}(d:ZM M){n:ℕ} (b k:Fin n){P:(Fin (n+1)→Z.{u})→Prop}(c:bs M P) :
 bs M (fun e=>e k∈e b∧P (W9 (e k) e)∧∀j∈e k,¬P (W9 j e)):=
 cN (aT (aZ k b) (aT (b0 (Wk k id) c) (bT d k (bM (b0 (Wk 0 (fun i=>i.succ)) c)))))
  fun e _=>W5 fun _=>YO (by
   have a:(e ∘ Wk k id)=W9 (e k) e:=by funext i;refine Wk rfl (fun _=>rfl) i
   rw[a])
   (W8 fun j _=>YS (by
    have a:((W9 j e:Fin (n+1)→Z.{u}) ∘ Wk 0 (fun i=>i.succ))=W9 j e:=by
     funext i;refine Wk rfl (fun _=>rfl) i
    rw[a]))
private lemma iI{M:Set Z.{u}}(k:ZM M) :∃ai:(Fin 5→Z.{u})→Prop,bs M ai∧
 ∀e:Fin 5→Z.{u},(∀i,e i∈M)→e 4=Q→e 1⊆Q→(ai e↔dT (e 0) (e 1) (e 2) (e 3)):=by
 have aJ:∀{m:ℕ}(aj sv ab rv:Fin m),bs M (fun e:Fin m→Z.{u}=>
  e rv∈e aj∧O (e rv) (e ab)∈e sv∧∀j∈e rv,¬O j (e ab)∈e sv):=
  fun aj sv ab rv=>fO k aj rv (aY k sv.succ 0 ab.succ)
 refine⟨_,aT (bT k 3 (bp k 1 (bp k 3 (bx k 2 1 0)))) (aT (bT k 0 (bp k 2 (aT (aY k 5 1 0)
  (bT k 3 (bE (aY k 6 2 0) (cJ 0 1))))))
  (bT k 0 (bT k 5 (bT k 3 (bE (aJ 7 5 2 1) (bE (aY k 6 2 0) (fO k 7 0 (aT (aZ 0 5)
   (bT k 4 (bT k 9 (bT k 7 (bE (aJ 11 9 2 1) (bE (aZ 1 5)
    (bE (aY k 10 2 0) (aZ 0 3))))))))))))))),?_⟩
 intro e _ f a0;have V:∀{g x y:Z.{u}},(∀z∈g,∃ξ∈e 0,∃w∈e 1,z=O ξ w)→O x y∈g→y∈e 1:=by
  intro g x y hd a1;obtain⟨_,_,w,hw,hp⟩:=hd _ a1;exact(Xj hp).2▸hw
 refine W5 fun n=>YO ⟨fun hu ξ p=>by
  obtain⟨w,_,l,av⟩:=hu ξ p;exact⟨w,l,fun w' I=>av w' (V n I) I⟩,
  fun hu ξ p=>by obtain⟨w,l,av⟩:=hu ξ p;exact⟨w,V n l,l,fun w' _ I=>av w' I⟩⟩
  ⟨fun P ξ p o w d l=>by
   have aF:o∈e 4:=by rw[f];exact d.1
   have hm:=P ξ p o aF w (V n l) ⟨aF,d.2.1,d.2.2⟩ l;have aL:∀v,(v∈e 1∧∀L∈e 0,∀b∈e 4,∀u∈e 1,
    (b∈e 4∧O b L∈e 2∧∀j∈b,O j L∉e 2)→b∈o→O L u∈e 3→u∈v)↔
    (v∈e 1∧∀L∈e 0,∀b u,eO (e 2) L b→ b∈o→O L u∈e 3→u∈v):=
    fun v=>W5 fun _=>⟨fun h L q b u a s c=>h L q b (f.symm▸a.1) u (V n c)
     ⟨f.symm▸a.1,a.2.1,a.2.2⟩ s c,
     fun h L q b _ u _ a s c=>h L q b u ⟨f▸a.1,a.2.1,a.2.2⟩ s c⟩
   exact⟨f▸hm.1,(aL w).mp hm.2.1,fun j hj h1=>hm.2.2 j hj ((aL j).mpr h1)⟩,
   fun P ξ p o _ w _ d l=>by
    have hm:=P ξ p o w ⟨f▸(show o∈e 4 from d.1),d.2.1,d.2.2⟩ l
    exact⟨show w∈e 4 from f.symm▸hm.1,⟨hm.2.1.1,fun L q b _ u _ a s c=>
     hm.2.1.2 L q b u ⟨f▸(show b∈e 4 from a.1),a.2.1,a.2.2⟩ s c⟩,
     fun j hj ⟨hjH,hj2⟩=>hm.2.2 j hj ⟨hjH,fun L q b u a s c=>
      hj2 L q b (show b∈e 4 from f.symm▸a.1) u (V n c)
       ⟨show b∈e 4 from f.symm▸a.1,a.2.1,a.2.2⟩ s c⟩⟩⟩
private lemma gj{i e d:Z.{u}}(f:i.IsOrdinal) (j:∀n∈i,bD n∈i)(l:e∈i)(k:d∈i) :
 bD (e∪d)∈i∧e∈bD (e∪d)∧d∈bD (e∪d):=by
 have b:=bq f l;have a:=bq f k;have g:e∪d=e∨e∪d=d:=by
  rcases cA b a with h|rfl|h
  · exact Q9 (Qx fun z=>⟨fun c=>(Xk c).elim (fun m=>Xq.isTransitive a e h m) id,fun c=>Xl (Q9 c)⟩)
  · exact Q8 (by ext z;simp)
  · exact Q8 (Qx fun z=>⟨fun c=>(Xk c).elim id (fun m=>Xq.isTransitive b d h m),fun c=>Xl (Q8 c)⟩)
 have o:e∪d∈i:=g.elim (fun h=>h.symm▸l) (fun h=>h.symm▸k);refine⟨j _ o,?_,?_⟩
 · rcases g with h|h
   · rw[h];exact(c3.mpr (Q8 rfl))
   · rw[h];rcases(dd b a).mp (fun z c=>h▸Xl (Q8 c))with rfl|hlt
     · exact(c3.mpr (Q8 rfl))
     · exact Y0 (Q9 hlt)
 · rcases g with h|h
   · rw[h];rcases(dd a b).mp (fun z c=>h▸Xl (Q9 c))with rfl|hlt
     · exact(c3.mpr (Q8 rfl))
     · exact Y0 (Q9 hlt)
   · rw[h];exact(c3.mpr (Q8 rfl))
private lemma gI{c:Z.{u}}(a:c.IsOrdinal)(q:c≠∅) :(U c∈c∧c=bD c.sUnion)∨
 (c.sUnion∉c∧∅∈c∧∀n∈c,bD n∈c):=by
 by_cases h:c.sUnion∈c
 · refine Q8 ⟨h,Qx fun z=>?_⟩
   rw[bD,Qn];refine⟨fun j=>?_,fun j=>j.elim (fun e=>e.symm▸h) (fun I=>Xq.isTransitive a _ h I)⟩
   have o:=bq a j;have m:z⊆c.sUnion:=fun w y=>Xn ⟨z,j,y⟩;exact(dd o (bq a h)).mp m
 · refine Q9 ⟨h,?_,fun n d=>?_⟩
   · obtain⟨f,b⟩:=d0 q;rcases cA (ek 0) (bq a b)with k|k|k
     · exact Xq.isTransitive a f b k
     · change ∅=f at k;exact k.symm▸b
     · exact YX k (Qe _)
   · have x:=dg (bq a d);rcases cA x a with g|i|s
     · exact g
     · exfalso;apply h;have p:c.sUnion=n:=by
        rw[←i];ext z;rw[Qg];exact⟨fun⟨w,y,hzw⟩=>(Y1 y).elim (fun e=>e▸hzw)
         (fun l=>Xq.isTransitive (bq a d) w l hzw),
         fun j=>⟨n,(c3.mpr (Q8 rfl)),j⟩⟩
       exact p.symm▸d
     · rcases Y1 s with i|g
       · exact YX (i▸d) (Qr _)
       · exact YX d (Qh g)
private noncomputable def dM(M:Set Z.{u})(l t s j:Z.{u}):Z.{u}:=
 let n:=bg (bg j);let i:=cj (bg j)
 let f:=bg (cj j);let c:=cj (cj j)
 let a:=bD (i∪Y s n)
 let k:=Y t a
 let h:=K (fun w=>w∈c∨∃b∈i,O b w∈f) Q
 let C:=K (fun b=>b∉i∧∃w∈h,O b w∈k) a
 let H:=K (fun w=>w∉h∧¬ ∃b∈a,O b w∈k) Q
 let e:=O (O.{u} ∅ ∅) (O.{u} ∅ ∅)
 @dite _ (a∈l∧∃g∈M,dT C H s g) (Q0 _) (fun m=>
  let g:=Q3 m.2
  let d:=K (fun z=>∃b∈a,b∉i∧b∉C∧∃w∈Q,z=O b w∧O b w∈k) (bf a Q)
  let o:=(f∪d)∪g
  let z:=cW (fun w=>w∈H∧(¬ ∃b∈C,O b w∈g)∧∀u∈c,u∈w)
  (O (bD n) a).pair (O o (YW z c)))
  (fun _=>e)
private lemma g8{M:Set Z.{u}}(i:ZM M) {j f a d n:Z.{u}}(k:j∈M)(o:f∈M)(p:a∈M) (g:d∈M)(l:n∈M) :
 let m:=K (fun w=>w∈a∨∃c∈j,O c w∈f) Q;let C:=K (fun c=>c∉j∧∃w∈m,O c w∈n) d
 let H:=K (fun w=>w∉m∧¬ ∃c∈d,O c w∈n) Q
 m∈M∧C∈M∧H∈M:=by
 have h:K (fun w=>w∈a∨∃c∈j,O c w∈f) Q∈M:=i.e i.b ![a,j,f] (V3 p k o)
  (b7 (aZ 0 1) (bp i 2 (aY i 4 0 1))) fun _ _=>Yu
 have s:K (fun c=>c∉j∧∃w∈K (fun w=>w∈a∨∃c∈j,O c w∈f) Q,O c w∈n) d∈M:=i.e g ![j,_,n] (V3 k h l)
  (aT (bM (aZ 0 1)) (bp i 2 (aY i 4 1 0))) fun _ _=>Yu
 have q:K (fun w=>w∉K (fun w=>w∈a∨∃c∈j,O c w∈f) Q∧¬ ∃c∈d,O c w∈n) Q∈M:=i.e i.b ![_,d,n] (V3 h g l)
  (aT (bM (aZ 0 1)) (bM (bp i 2 (aY i 4 0 1)))) fun _ _=>Yu
 exact⟨h,s,q⟩
private lemma gV{M:Set Z.{u}}(i:ZM M) :∃ha:(Fin 7→Z.{u})→Prop,bs M ha∧
 ∀α t s st y:Z.{u},α∈M→α.IsOrdinal→∅∈α→(∀δ∈α,bD δ∈α)→t∈M→(∀β∈α,∀ei c₂,O β ei∈t→O β c₂∈t→ei=c₂)→
  s∈M→Qq s Q α→(∀p∈α,∃r∈Q,O r p∈s)→
  st∈bf (bf Q α) (bf (bZ M (bf α Q)) (bZ M Q))→
  y∈M→
  (ha ![st,y,α,t,s,Q,O (O.{u} ∅ ∅) (O.{u} ∅ ∅)]↔y=dM M α t s st):=by
 let gs:=O (O.{u} ∅ ∅) (O.{u} ∅ ∅)
 have f2:=fun δ f j l e' (h1:δ∈M)(h2:f∈M)(h3:j∈M)(h4:l∈M)(h5:e'∈M)=>g8 i h1 h2 h3 h4 h5
 obtain⟨ej,cy,en⟩:=iI i;have e0:∀{m:ℕ}(Cv Hv sv gv ci:Fin m),bs M (fun e:Fin m→Z.{u}=>
  ej ![e Cv,e Hv,e sv,e gv,e ci]):=fun Cv Hv sv gv ci=>
  cN (b0 (![Cv,Hv,sv,gv,ci]) cy) fun e _=>by
   have hf:(e ∘ ![Cv,Hv,sv,gv,ci])=![e Cv,e Hv,e sv,e gv,e ci]:=by
    funext ⟨k,hk⟩;rcases k with _|_|_|_|_|k;rfl;rfl;rfl;rfl;rfl;exact Q7 (by omega)
   rw[hf]
 let bn:@bs M 13 _:=aU (aU (aU (aT (bl (bQ (aZ 0 3) (aT (aZ 0 15)
  (b7 (aZ 0 6) (bp i 8 (aY i 8 0 1))))))
  (aT (bl (bQ (aZ 0 2) (aT (aZ 0 5) (aT (bM (aZ 0 8)) (bp i 3 (aY i 5 1 0)))))) (aT
   (bl (bQ (aZ 0 1) (aT (aZ 0 15) (aT (bM (aZ 0 3)) (bM (bp i 5 (aY i 5 0 1)))))))
   (b7 (aT (aT (aZ 4 11) (aU (e0 2 1 14 0 15))) (aU (aT (e0 2 1 14 0 15) (aU (aU (aU (aT
    (bl (bQ (aZ 0 3) (b7 (aZ 0 11) (b7 (aZ 0 4) (bp i 9 (aT (bM (aZ 0 13))
     (aT (bM (aZ 0 7)) (bp i 20 (aT (bx i 2 1 0) (aY i 10 1 0))))))))))
    (aT (b7 (fO i 18 1 (aT (aZ 0 5) (aT (bM (bp i 6 (aY i 5 0 1))) (bT i 10 (aZ 0 1)))))
     (aT (c4 i 1) (bM (bp i 18 (aT (aZ 0 5) (aT (bM (bp i 6 (aY i 5 0 1))) (bT i 10 (aZ 0 1))))))))
     (aT (bl (bQ (aZ 0 1) (b7 (cJ 0 2) (aZ 0 10)))) (aU (aU (aU (aT (eX i 2 15)
      (aT (bx i 1 2 11) (aT (bx i 0 5 3) (bx i 17 1 0))))))))))))))))
    (aT (bM (aT (aZ 4 11) (aU (e0 2 1 14 0 15)))) (cJ 10 15))))))))
 let bm:@bs M 7 _:=aU (aU (aU (aU (aT (aU (aU (aT (bx i 1 5 4) (aT (bx i 0 3 2) (bx i 6 1 0)))))
  (aU (aT (aU (aU (aT (aY i 11 6 1) (aT (bl (bQ (aZ 0 1) (b7 (aZ 0 6) (aZ 0 2)))) (eX i 2 0)))))
   (aU (aT (b7 (aY i 9 1 0) (aT (c4 i 0) (bM (aU (aY i 10 2 0))))) bn))))))))
 refine⟨_,bm,fun α t s st y ch dv hB fn hi el ho c1 hl hj _=>?_⟩;have bj:∀x:Z.{u},Y t x∈M:=fun x=>by
  classical dsimp only[Y];split_ifs with q
  · exact(i.a (i.T hi (Q2 q))).2
  · exact i.g
 obtain⟨p1,ht,p2,hs,rfl⟩:=jt hj;obtain⟨n,hn,δ,gu,rfl⟩:=jt ht;obtain⟨f,hf,j,hZ,rfl⟩:=jt hs
 have c2:=i.t _ i.b n hn;have aF:=i.T ch gu;have cn:=(jv hf).1;have cp:=(jv hZ).1
 have fb:=i.f c2 aF;have fa:=i.f cn cp;let sn:=Y s n;have eb:=i.T ch (aX c1 hn)
 let u0:=δ∪sn;have ea:=i.s aF eb;let l:=bD u0;have ai:=(gj dv fn gu (aX c1 hn)).1;have I:=i.T ch ai
 let e':=Y t l;have aJ:=bj l;have av:∀v∈M,(O l v∈t∨(v=∅∧¬ ∃c∈M,O l c∈t))↔v=e':=by
  intro v _;classical
  by_cases q:∃c,O l c∈t
  · have eR:O l e'∈t:=by
     change O l (dite _ _ _)∈t;rw[W0 q];exact Q2 q
    exact⟨fun h=>h.elim (fun hv=>el l ai v e' hv eR) (fun h2=>Q7 (h2.2 ⟨e',aJ,eR⟩)),
     fun hv=>Q8 (hv▸eR)⟩
  · have h0:e'=∅:=W1 q;exact⟨fun h=>h.elim (fun h1=>Q7 (q ⟨v,h1⟩)) (fun h2=>h2.1.trans h0.symm),
     fun h=>Q9 ⟨h.trans h0,fun⟨c,_,hc⟩=>q ⟨c,hc⟩⟩⟩
 rcases f2 δ f j l e' aF cn cp I aJ with⟨b2,df,e3⟩;let bi:=K (fun w=>w∈j∨∃p∈δ,O p w∈f) Q
 let C:=K (fun p=>p∉δ∧∃w∈bi,O p w∈e') l;let H:=K (fun w=>w∉bi∧¬ ∃p∈l,O p w∈e') Q
 have er:H⊆Q:=fun _ h=>(Xh h).1;have L:∀gv∈M,ej ![C,H,s,gv,Q]↔dT C H s gv:=fun gv fs=>
  en ![C,H,s,gv,Q] (V5 df e3 ho fs i.b) rfl er
 have aj:∀{A B:Z.{u}},A∈M→B∈M→((∀x∈M,x∈A↔x∈B)↔A=B):=fun hA hz=>⟨fun h=>Qx fun x=>
  ⟨fun q=>(h x (i.T hA q)).mp q,fun q=>(h x (i.T hz q)).mpr q⟩,
  fun h x _=>by rw[h]⟩
 classical
 have cv:dM M α t s (O (O n δ) (O f j)) =@dite _ (l∈α∧∃g∈M,dT C H s g) (Q0 _) (fun hg=>
  let g:=Q3 hg.2;let a0:=K (fun z=>∃p∈l,p∉δ∧p∉C∧∃w∈Q,z=O p w∧O p w∈e') (bf l Q)
  let z:=cW (fun w=>w∈H∧(¬ ∃p∈C,O p w∈g)∧∀u∈j,u∈w)
  (O (bD n) l).pair (((f∪a0)∪g).pair (YW z j)))
  (fun _=>gs):=by
  dsimp only[dM];simp only[bh,co];convert rfl
 rw[cv];constructor
 · rintro⟨n1,_,hC,_,f1,_,Z1,_,⟨q1,_,q2,_,hr,hq,e8⟩,
    δ1',_,⟨sn1,_,u1,hu1M,hsn1,hu1,hδ1'⟩,e1',he1'M,he1',
    bad1,hbad1M,C1,hC1M,H1,hH1M,hbad1,hC1,hH1,hbr⟩
   rcases Xj (e8.trans (Yr O hr hq))with⟨e1,e2⟩;rcases Xj e1 with⟨rfl,rfl⟩
   rcases Xj e2 with⟨rfl,rfl⟩;have hsn1':sn1=sn:=jG c1 hn hsn1;subst hsn1'
   have e4:u1=u0:=(aj hu1M ea).mp fun x q=>(hu1 x q).trans Qu.symm
   have hδ1'':δ1'=l:=hδ1'.trans (W4 bD e4);subst hδ1''
   have he1'':e1'=e':=(av e1' he1'M).mp he1';subst he1''
   have hbad1':bad1=bi:=(aj hbad1M b2).mp fun x q=>
    ⟨fun h=>Xi ((hbad1 x q).mp h),fun h=>(hbad1 x q).mpr (Xh h)⟩
   subst hbad1';have hC1':C1=C:=(aj hC1M df).mp fun x q=>
    ⟨fun h=>Xi ((hC1 x q).mp h),fun h=>(hC1 x q).mpr (Xh h)⟩
   subst hC1';have hH1':H1=H:=(aj hH1M e3).mp fun x q=>
    ⟨fun h=>Xi ((hH1 x q).mp h),fun h=>(hH1 x q).mpr (Xh h)⟩
   subst hH1';rcases hbr with⟨⟨fR,g0,eh,fE⟩,g1,eg,fv,
    f',a1,zv,_,Z',a2,hf',hzv,hZ',n',_,p1',_,p2',_,hn',hp1',hp2',hy⟩|⟨hno,hy⟩
   · have V:l∈α∧∃g∈M,dT C H s g:=⟨fR,g0,eh,(L g0 eh).mp fE⟩;rw[W0 V];have bo:g1=Q3 V.2:=
      gm (fun p ab=>hl p (Xq.isTransitive dv l ai (Xh ab).1)) ((L g1 eg).mp fv) (Q2 V.2).2
     have cu:f'=(f∪K (fun z=>∃p∈l,p∉δ∧p∉C∧∃w∈Q,z=O p w∧O p w∈e') (bf l Q))∪Q3 V.2:=by
      rw[←bo];ext x;constructor
      · intro d2;rcases(hf' x (i.T a1 d2)).mp d2 with h1|h2|⟨p,ab,ez,ew,w,hw,cm,ev⟩
        · exact Xl (Q8 (Xl (Q8 h1)))
        · exact Xl (Q9 h2)
        · exact Xl (Q8 (Xl (Q9 (Xi
           ⟨by have ep:x=O p w:=cm;rw[ep];exact js ⟨p,ab,w,hw,rfl⟩,p,ab,ez,ew,w,hw,cm,ev⟩))))
      · intro q;rcases Xk q with hh|gF
        · rcases Xk hh with gR|hb
          · exact(hf' x (i.T cn gR)).mpr (Q8 gR)
          · rcases(Xh hb).2 with⟨p,ab,ez,ew,w,hw,cm,ev⟩
            exact(hf' x (cm▸i.f (i.T I ab) (i.t _ i.b w hw))).mpr (Q9 (Q9 ⟨p,ab,ez,ew,w,hw,cm,ev⟩))
        · exact(hf' x (i.T eg gF)).mpr (Q9 (Q8 gF))
     let zP:=fun w:Z.{u}=>w∈H∧(¬ ∃p∈C,O p w∈g1)∧∀u∈j,u∈w;have aL:zv=cW (fun w=>w∈H∧
      (¬ ∃p∈C,O p w∈Q3 V.2)∧∀u∈j,u∈w):=by
      rw[←bo];rcases hzv with hm|⟨h0,hu⟩
      · exact ft (show dF zP zv from hm) (dp ⟨zv,(show dF zP zv from hm).1,(show dF zP zv from
        hm).2.1⟩)
      · refine(show zv=∅ from h0).trans ?_
        unfold cW;rw[W1];rintro⟨k,hk⟩;exact(show ¬ ∃w∈Q,zP w from hu) ⟨k,hk.1,hk.2.1⟩
     have cx:Z'=YW zv j:=Qx fun x=>⟨fun q=>Y0 ((hZ' x (i.T a2 q)).mp q),fun q=>(Y1 q).elim
      (fun e=>e▸(hZ' zv (by
       rw[aL];by_cases h1:∃w∈Q,w∈H∧(¬ ∃p∈C,O p w∈Q3 V.2)∧∀u∈j,u∈w
       · exact i.t _ i.b _ (dp h1).1
       · have h0:cW _=(∅:Z.{u}):=W1 fun⟨k,hk⟩=>h1 ⟨k,hk.1,hk.2.1⟩;rw[h0];exact i.g)).mpr (Q8 rfl))
      (fun g2=>(hZ' x (i.T cp g2)).mpr (Q9 g2))⟩
     change y=O p1' p2' at hy;change p1'=O n' l at hp1'
     change p2'=O f' Z' at hp2';change n'=bD n at hn';rw[hy,hp1',hp2',hn',cu,cx,aL]
   · rw[W1 fun⟨hd,g,P,hg⟩=>hno ⟨hd,g,P,(L g P).mpr hg⟩];exact hy
 · rintro rfl;refine⟨n,c2,δ,aF,f,cn,j,cp,⟨O n δ,fb,O f j,fa,rfl,rfl,rfl⟩,
    l,I,⟨sn,eb,u0,ea,a6 c1 hn,fun _ _=>Qu,rfl⟩,
    e',aJ,(av e' aJ).mpr rfl,
    bi,b2,C,df,H,e3,
    fun x _=>⟨fun h=>Xh (show x∈bi from h),fun h=>(show x∈bi from Xi h)⟩,
    fun x _=>⟨fun h=>Xh (show x∈C from h),fun h=>(show x∈C from Xi h)⟩,
    fun x _=>⟨fun h=>Xh (show x∈H from h),fun h=>(show x∈H from Xi h)⟩,?_⟩
   split_ifs with V
   · set g:=Q3 V.2;rcases Q2 V.2 with⟨P,b1⟩;let a0:=K (fun z=>∃p∈l,p∉δ∧p∉C∧
      ∃w∈Q,z=O p w∧O p w∈e') (bf l Q)
     have cs:a0∈M:=i.e (i.d I i.b) ![l,δ,C,Q,e'] (V5 I aF df i.b aJ) (bp i 1 (aT (bM (aZ 0 3))
      (aT (bM (aZ 0 4)) (bp i 5 (aT (bx i 2 1 0) (aY i 7 1 0))))))
      fun _ _=>Yu
     let f':=(f∪a0)∪g;have a1:=i.s (i.s cn cs) P;let zv:=cW (fun w=>w∈H∧(¬ ∃p∈C,O p w∈g)∧∀u∈j,u∈w)
     have d1:zv∈M:=by
      by_cases h1:∃w∈Q,w∈H∧(¬ ∃p∈C,O p w∈g)∧∀u∈j,u∈w
      · exact i.t _ i.b _ (dp h1).1
      · have h0:zv=∅:=W1 fun⟨k,hk⟩=>h1 ⟨k,hk.1,hk.2.1⟩;rw[h0];exact i.g
     have a2:=i.o d1 cp;have ee:=(i.o c2 c2);refine Q8 ⟨⟨V.1,g,P,(L g P).mpr b1⟩,g,P,(L g P).mpr b1,
      f',a1,zv,d1,YW zv j,a2,fun x _=>?_,?_,fun x _=>⟨fun h=>Y1 (show x∈YW zv j from h),fun h=>
       (show x∈YW zv j from Y0 h)⟩,
      bD n,ee,O (bD n) l,i.f ee I,
      O f' (YW zv j),i.f a1 a2,rfl,rfl,rfl,rfl⟩
     · refine⟨fun h=>?_,fun h=>?_⟩
       · rcases Xk (show x∈f' from h)with h1|h2
         · rcases Xk h1 with h3|h4
           · exact Q8 h3
           · exact Q9 (Q9 (Xh h4).2)
         · exact Q9 (Q8 h2)
       · change x∈f';rcases h with h1|h2|⟨p,ab,n1,n2,w,hw,hp,he⟩
         · exact Xl (Q8 (Xl (Q8 h1)))
         · exact Xl (Q9 h2)
         · have ep:x=O p w:=hp;exact Xl (Q8 (Xl (Q9 (Xi
            ⟨ep.symm▸js ⟨p,ab,w,hw,rfl⟩,p,ab,n1,n2,w,hw,ep,he⟩))))
     · by_cases h1:∃w∈Q,w∈H∧(¬ ∃p∈C,O p w∈g)∧∀u∈j,u∈w
       · exact Q8 (dp h1)
       · exact Q9 ⟨by dsimp only[cW];exact W1 fun h:∃k,dF _ k=>(let ⟨k,hk⟩:=h;h1 ⟨k,hk.1,hk.2.1⟩),
         h1⟩
   · exact Q9 ⟨fun⟨hd,g,P,hQ⟩=>V ⟨hd,g,P,(L g P).mp hQ⟩,rfl⟩
private lemma i4{M:Set Z.{u}}(i:ZM M){P t s:Z.{u}} (I:P∈M)(aF:P.IsOrdinal)(bm:(∅:Z.{u})∈P)
 (a2:∀δ∈P,bD δ∈P)
 (cn:t∈M)(b1:∀β∈P,∀bn c₂,O β bn∈t→O β c₂∈t→bn=c₂)
 (df:s∈M)(dv:Qq s Q P)
 (el:∀p∈P,∃r∈Q,O r p∈s) :
 ∃a0∈M,Qq a0 Q (bf (bf Q P) (bf (bZ M (bf P Q)) (bZ M Q)))∧Y a0 ∅=O (O.{u} ∅ ∅) (O.{u} ∅ ∅)∧
  (∀m,Y a0 (aS (m+1))=dM M P t s (Y a0 (aS m))):=by
 let P1:=bZ M (bf P Q);let P2:=bZ M Q;let St:=bf (bf Q P) (bf P1 P2);have c1:=i.q (i.d I i.b)
 have cy:=i.q i.b;have bj:St∈M:=i.d (i.d i.b I) (i.d c1 cy);let bo:=O (O.{u} ∅ ∅) (O.{u} ∅ ∅)
 have ai:bo∈St:=js ⟨_,js ⟨∅,bc 0,∅,bm,rfl⟩,_,js ⟨∅,ju ⟨i.g,fun _ h=>(Qe _ h).elim⟩,
  ∅,ju ⟨i.g,fun _ h=>(Qe _ h).elim⟩,rfl⟩,rfl⟩
 have cu:=fun δ f l j e' (h1:δ∈M)(h2:f∈M)(h3:l∈M)(h4:j∈M)(h5:e'∈M)=>g8 i h1 h2 h3 h4 h5
 have av:∀x:Z.{u},Y t x∈M:=fun x=>by
  classical
  by_cases hx:∃c,O x c∈t
  · have hc:O x (Y t x)∈t:=by
     change O x (dite _ _ _)∈t;rw[W0 hx];exact Q2 hx
    exact(i.a (i.T cn hc)).2
  · have hc:Y t x=∅:=W1 hx;rw[hc];exact i.g
 have aJ:∀st∈St,dM M P t s st∈St:=by
  intro st cp;obtain⟨p1,ep,p2,en,rfl⟩:=jt cp;obtain⟨n,hn,δ,c2,rfl⟩:=jt ep
  obtain⟨f,hf,l,hZ,rfl⟩:=jt en;rcases jv hf with⟨d1,ch⟩;rcases jv hZ with⟨ea,ci⟩;have a1:=i.T I c2
  have ej:=aX dv hn;have L:=(gj aF a2 c2 ej).1;have ab:=i.T I L
  classical
  dsimp only[dM];simp only[bh,co];split_ifs with hg
  · set j:=bD (δ∪Y s n);set e':=Y t j;have bi:=av j
    rcases cu δ f l j e' a1 d1 ea ab bi with⟨_,ew,hHM⟩;set g:=Q3 hg.2;rcases Q2 hg.2 with⟨ev,b2⟩
    set C:=K (fun p=>p∉δ∧∃w∈K (fun w=>w∈l∨∃p∈δ,O p w∈f) Q,O p w∈e') j
    set H:=K (fun w=>w∉K (fun w=>w∈l∨∃p∈δ,O p w∈f) Q∧¬ ∃p∈j,O p w∈e') Q
    have aL:K (fun z=>∃p∈j,p∉δ∧p∉C∧∃w∈Q,z=O p w∧O p w∈e') (bf j Q)∈M:=
     i.e (i.d ab i.b) ![j,δ,C,Q,e'] (V5 ab a1 ew i.b bi) (bp i 1 (aT (bM (aZ 0 3))
      (aT (bM (aZ 0 4)) (bp i 5 (aT (bx i 2 1 0) (aY i 7 1 0))))))
      fun _ _=>Yu
    have V:j⊆P:=Xq.isTransitive aF j L;have cs:((f∪K (fun z=>∃p∈j,p∉δ∧p∉C∧
     ∃w∈Q,z=O p w∧O p w∈e') (bf j Q))∪g)∈P1:=by
     refine ju ⟨i.s (i.s d1 aL) ev,fun x hx=>?_⟩;rcases Xk hx with ei|eg
     · rcases Xk ei with eh|ee
       · exact ch eh
       · obtain⟨u,hu,v,hv,rfl⟩:=jt (Xh ee).1;exact js ⟨u,V hu,v,hv,rfl⟩
     · obtain⟨p,eb,w,hw,rfl⟩:=b2.1 x eg;exact js ⟨p,V (Xh eb).1,w,(Xh hw).1,rfl⟩
    set zv:=cW (fun w=>w∈H∧(¬ ∃p∈C,O p w∈g)∧∀u∈l,u∈w);have aj:zv∈Q:=by
     by_cases d2:∃w∈Q,w∈H∧(¬ ∃p∈C,O p w∈g)∧∀u∈l,u∈w
     · exact(dp d2).1
     · have h0:zv=∅:=W1 fun⟨k,hk⟩=>d2 ⟨k,hk.1,hk.2.1⟩;exact h0.symm▸(bc 0)
    have cv:YW zv l∈P2:=ju ⟨i.o (i.t _ i.b zv aj) ea,
     fun w hw=>(Y1 hw).elim (fun e=>e.symm▸aj) fun h1=>ci h1⟩
    have er:bD n∈Q:=by obtain⟨m,rfl⟩:=(bL _).mp hn;exact bc (m+1)
    exact js ⟨_,js ⟨_,er,_,L,rfl⟩,_,js ⟨_,cs,_,cv,rfl⟩,rfl⟩
  · exact ai
 obtain⟨Pnx,cm,cx⟩:=gV i;exact i.aM bj ai ![P,t,s,Q,bo] (V5 I cn df i.b (i.T bj ai))
  (dM M P t s) aJ cm
  fun st cp y hy=>cx P t s st y I aF bm a2 cn b1 df dv el cp hy
private lemma i3{M:Set Z.{u}}(hM:ZM M){α t s b1:Z.{u}} (ez:α∈M)(aF:α.IsOrdinal)(jU:(∅:Z.{u})∈α)
 (jQ:∀δ∈α,bD δ∈α)
 (hE:Qq s Q α)(hl:∀c∈α,∃r∈Q,O r c∈s)
 (jK:∀β∈α,Qq (Y t β) β Q∧dU (Y t β) β∧eN (Y t β) β)
 (fn:∀β∈α,∀γ∈α,β⊆γ→{c:Z.{u}|c∈β∧Y (Y t β) c≠Y (Y t γ) c}.Finite)
 (h5:b1∈M)
 (df:Qq b1 Q (bf (bf Q α) (bf (bZ M (bf α Q)) (bZ M Q))))
 (h0:Y b1 ∅=O (O.{u} ∅ ∅) (O.{u} ∅ ∅))
 (hS:∀m,Y b1 (aS (m+1))=dM M α t s (Y b1 (aS m))) :
 let a2:=(bt (fun m=>bg (cj (Y b1 m))) Q).sUnion
 a2∈M∧Qq a2 α Q∧dU a2 α∧eN a2 α∧∀β∈α,{c:Z.{u}|c∈β∧Y (Y t β) c≠Y a2 c}.Finite:=by
 let aL:ℕ→Z.{u}:=fun m=>Y b1 (aS m);let n:ℕ→Z.{u}:=fun m=>cj (bg (aL m))
 let ab:ℕ→Z.{u}:=fun m=>bg (cj (aL m));let P:ℕ→Z.{u}:=fun m=>cj (cj (aL m));have p:∀m:ℕ,
  aL m=(O (aS m) (n m)).pair (O (ab m) (P m))∧
  n m∈α∧ab m∈M∧P m∈M∧
  Qq (ab m) (n m) Q∧dU (ab m) (n m)∧
  {c:Z.{u}|c∈n m∧Y (ab m) c≠Y (Y t (n m)) c}.Finite∧
  P m⊆Q∧{w:Z.{u}|w∈P m}.Finite∧
  (∀c∈n m,∀w∈P m,O c w∉ab m)∧
  (∀m':ℕ,m=m'+1→n m'∈n m∧Y s (aS m')∈n m∧ab m'⊆ab m∧P m'⊆P m∧∃z∈P m,z∉P m'∧∀u∈P m',u∈z):=by
  intro m;induction m with
  | zero=>
   have hH:aL 0=O (O.{u} ∅ ∅) (O.{u} ∅ ∅):=h0;have hd:n 0=∅:=by dsimp only[n];rw[hH,bh,co]
   have hf:ab 0=∅:=by dsimp only[ab];rw[hH,co,bh]
   have hZ:P 0=∅:=by dsimp only[P];rw[hH,co,co]
   refine⟨by rw[hH,hd,hf,hZ];rfl,hd▸jU,hf▸hM.g,hZ▸hM.g,⟨fun _ h=>Q7 (Qe _ (hf▸h)),
    fun _ h=>Q7 (Qe _ (hd▸h))⟩,
    fun _ h=>Q7 (Qe _ (hd▸h)),
    WG.subset (fun _ h=>Qe _ (hd▸h.1)),
    fun _ h=>Q7 (Qe _ (hZ▸h)),
    WG.subset (fun _ h=>Qe _ (hZ▸h)),
    fun _ h=>Q7 (Qe _ (hd▸h)),
    fun _ h=>by omega⟩
  | succ m ih=>
   rcases ih with⟨c2,cy,j4,jy,ej,iv,hB,ep,bo,e3,_⟩;set δ:=n m;set f:=ab m;set bi:=P m
   have i0:=aX hE (bc m);rcases gj aF jQ cy i0 with⟨I,fb,h4⟩;set L:=bD (δ∪Y s (aS m))
   have aJ:δ⊆L:=Xq.isTransitive (bq aF I) δ fb;set e':=Y t L;rcases jK L I with⟨a0,cx,e1⟩
   let j8:=K (fun w=>w∈bi∨∃c∈δ,O c w∈f) Q;let C:=K (fun c=>c∉δ∧∃w∈j8,O c w∈e') L
   let H:=K (fun w=>w∉j8∧¬ ∃c∈L,O c w∈e') Q;have f2:{c:Z.{u}|c∈δ∧Y f c≠Y e' c}.Finite:=
    (hB.union (fn δ cy L I aJ)).subset fun c ⟨j,d2⟩=>by
     by_cases h1:Y f c=Y (Y t δ) c
     · exact Q9 ⟨j,h1▸d2⟩
     · exact Q8 ⟨j,h1⟩
   let E:Set Z.{u}:={w|w∈bi}∪(Y f '' {c|c∈δ∧Y f c≠Y e' c})
   have gs:E.Finite:=bo.union (f2.image (Y f));have fa:∀c∈C,Y e' c∈E:=by
    intro c j;rcases Xh j with⟨cu,hs,w,h3,hO⟩;rw[←jG a0 cu hO];rcases(Xh h3).2 with ev|⟨η,d1,jA⟩
    · exact Q8 ev
    · have eR:=jG ej d1 jA;refine Q9 ⟨η,⟨d1,fun b2=>?_⟩,eR.symm⟩
      have:Y e' η=Y e' c:=b2.symm.trans (eR.symm.trans (jG a0 cu hO))
      exact hs (cx η (aJ d1) c cu this▸d1)
   have dv:{c:Z.{u}|c∈C}.Finite:=by
    refine Ye.of_finite_image (f:=Y e') (gs.subset ?_)
     (fun x hx y hy b2=>cx x (Xh hx).1 y (Xh hy).1 b2)
    rintro _ ⟨c,j,rfl⟩;exact fa c j
   have er:{k:ℕ|aS k∈H}.Infinite:=by
    refine(e1.sdiff (gs.preimage dy.injOn)).mono fun k hk=>?_
    rcases hk with⟨j1,j2⟩;refine Xi ⟨bc k,fun jT=>?_,j1⟩;rcases(Xh jT).2 with kl|⟨η,d1,jB⟩
    · exact j2 (Q8 kl)
    · have hG:=jG ej d1 jB;exact j2 (Q9 ⟨η,⟨d1,fun b2=>j1 ⟨η,aJ d1,hG▸b2▸a6 a0 (aJ d1)⟩⟩,hG.symm⟩)
   have hU:=hM.T ez I;have ee:∀x∈C,x∈M:=fun x hx=>hM.T hU (Xh hx).1
   have f1:H⊆Q:=fun _ h=>(Xh h).1;obtain⟨hT,ht,ci,_,_⟩:=g3 hM ee dv f1 er
    (fun c j=>hl c (Xq.isTransitive aF L I (Xh j).1))
    (fun r hr av aj eh eg=>(hE.2 r hr).unique eh eg)
   have hq:L∈α∧∃g∈M,dT C H s g:=⟨I,hT,ht,ci⟩;have o:aL (m+1)=dM M α t s (aL m):=hS m
   classical
   rw[c2]at o;dsimp only[dM]at o;simp only[bh,co]at o;rw[W0 hq]at o;set g:=Q3 hq.2
   have kx:g=hT:=gm (fun c j=>hl c (Xq.isTransitive aF L I (Xh j).1)) (Q2 hq.2).2 ci
   rcases g3 hM ee dv f1 er (fun c j=>hl c (Xq.isTransitive aF L I (Xh j).1))
    (fun r hr av aj eh eg=>(hE.2 r hr).unique eh eg)with⟨g₁,_,hg₁Map,hg₁Inj,hg₁fin⟩
   have fv:g=g₁:=gm (fun c j=>hl c (Xq.isTransitive aF L I (Xh j).1)) (Q2 hq.2).2 hg₁Map
   have fE:dT C H s g:=(Q2 hq.2).2;have bj:Qq g C H:=⟨fE.1,fE.2.1⟩;have h6:dU g C:=fv▸hg₁Inj
   have j9:{z:Z.{u}|z∈g}.Finite:=fv▸hg₁fin;let hN:=K (fun z=>∃c∈L,c∉δ∧c∉C∧
    ∃w∈Q,z=O c w∧O c w∈e') (bf L Q)
   let f':=(f∪hN)∪g;let zv:=cW (fun w=>w∈H∧(¬ ∃c∈C,O c w∈g)∧∀u∈bi,u∈w)
   have hX:∃w∈Q,w∈H∧(¬ ∃c∈C,O c w∈g)∧∀u∈bi,u∈w:=by
    let jV:Set ℕ:=(fun c=>bK (Y g c)) '' {c|c∈C};let gu:ℕ:=(bo.toFinset.sup bK)+1
    have d2:({k:ℕ|aS k∈H} \(jV∪↑(WP gu))).Nonempty:=
     (er.sdiff ((dv.image _).union (WP gu).finite_toSet)).nonempty
    rcases d2 with⟨k,km,fs⟩;refine⟨aS k,bc k,km,fun⟨c,j,g0⟩=>fs (Q8 ?_),fun u hu=>?_⟩
    · refine⟨c,j,?_⟩
      have kn:=(jG bj j g0).symm;dsimp only;rw[kn,cI]
    · have kw:gu≤k:=by
       by_contra kk;exact fs (Q9 (WU.mpr (WR.mpr (by omega))))
      rw[←cR (ep hu),bH];have j3:bK u≤bo.toFinset.sup bK:=Yh (f:=bK) (bo.mem_toFinset.mpr hu);omega
   have bm:=dp hX;have bn:=aX df (bc (m+1));change aL (m+1)∈_ at bn
   have kq:n (m+1)=L:=by dsimp only[n];rw[o,bh,co]
   have ko:ab (m+1)=f':=by dsimp only[ab];rw[o,co,bh]
   have kv:P (m+1)=YW zv bi:=by dsimp only[P];rw[o,co,co]
   rw[o]at bn;obtain⟨_,_,q2,i1,kg⟩:=jt bn;have jM:=(Xj kg).2▸i1;obtain⟨_,hQ,_,hR,jN⟩:=jt jM
   rcases Xj jN with⟨rfl,rfl⟩;have e:∀c w:Z.{u},O c w∈f'↔(c∈δ∧O c w∈f)∨(c∈L∧c∉δ∧c∉C∧O c w∈e')∨
    (c∈C∧O c w∈g):=by
    intro c w;simp only[f',hN,Qu,Qs];constructor
    · rintro((h|⟨_,ky,ew,ho,hm,w',_,hp,hD⟩)|hF)
      · obtain⟨a,ha,_,_,hp⟩:=ej.1 _ h;exact Q8 ⟨(Xj hp).1▸ha,h⟩
      · rcases Xj hp with⟨rfl,rfl⟩;exact Q9 (Q8 ⟨ew,ho,hm,hD⟩)
      · obtain⟨a,ha,_,_,hp⟩:=bj.1 _ hF;exact Q9 (Q9 ⟨(Xj hp).1▸ha,hF⟩)
    · rintro(⟨_,h⟩|⟨ew,ho,hm,hD⟩|⟨_,hF⟩)
      · exact Q8 (Q8 h)
      · obtain⟨_,_,v,hv,hp⟩:=a0.1 _ hD;have j0:w∈Q:=(Xj hp).2▸hv
        exact Q8 (Q9 ⟨js ⟨c,ew,w,j0,rfl⟩,c,ew,ho,hm,w,j0,rfl,hD⟩)
      · exact Q9 hF
   have cp:Qq f' L Q:=by
    refine⟨fun z hz=>?_,fun c j=>?_⟩
    · rcases jt ((jv hQ).2 hz)with⟨a,_,b,hb,rfl⟩;rcases(e a b).mp hz with⟨ha,_⟩|⟨ha,_⟩|⟨ha,_⟩
      · exact⟨a,aJ ha,b,hb,rfl⟩
      · exact⟨a,ha,b,hb,rfl⟩
      · exact⟨a,(Xh ha).1,b,hb,rfl⟩
    · by_cases h1:c∈δ
      · exact⟨Y f c,(e _ _).mpr (Q8 ⟨h1,a6 ej h1⟩),fun w hw=>by
         rcases(e c w).mp hw with⟨_,h⟩|⟨_,hn,_⟩|⟨hc,_⟩
         · exact jG ej h1 h
         · exact YX h1 hn
         · exact YX h1 (Xh hc).2.1⟩
      · by_cases h2:c∈C
        · exact⟨Y g c,(e _ _).mpr (Q9 (Q9 ⟨h2,a6 bj h2⟩)),fun w hw=>by
           rcases(e c w).mp hw with⟨hd,_⟩|⟨_,_,hn,_⟩|⟨_,h⟩
           · exact YX hd h1
           · exact YX h2 hn
           · exact jG bj h2 h⟩
        · exact⟨Y e' c,(e _ _).mpr (Q9 (Q8 ⟨j,h1,h2,a6 a0 j⟩)),fun w hw=>by
           rcases(e c w).mp hw with⟨hd,_⟩|⟨_,_,_,h⟩|⟨hc,_⟩
           · exact YX hd h1
           · exact jG a0 j h
           · exact YX hc h2⟩
   have hC:dU f' L:=by
    intro av en aj c1 b2;set w:=Y f' aj;have h1:=(e av w).mp (b2▸a6 cp en)
    have h2:=(e aj w).mp (a6 cp c1);have cm:∀{a b},a∈δ→O a w∈f→b∈L→b∉δ→b∉C→O b w∈e'→False:=
     fun {a b} ha jx hb kr jS ks=>jS (Xi ⟨hb,kr,w,Xi ⟨aX cp c1,Q9 ⟨a,ha,jx⟩⟩,ks⟩)
    have cn:∀{a b},a∈δ→O a w∈f→b∈C→O b w∈g→False:=fun {a _} ha jx hb jw=>by
     have e2:w∈H:=jG bj hb jw▸aX bj hb;exact(Xh e2).2.1 (Xi ⟨(Xh e2).1,Q9 ⟨a,ha,jx⟩⟩)
    have ch:∀{a b},a∈L→O a w∈e'→b∈C→O b w∈g→False:=fun {a _} ha kt hb jw=>by
     have e2:w∈H:=jG bj hb jw▸aX bj hb;exact(Xh e2).2.2 ⟨a,ha,kt⟩
    rcases h1 with⟨eb,hh⟩|⟨eb,ho,jP,hj⟩|⟨hL,g2⟩ <;>
     rcases h2 with⟨ea,hg⟩|⟨ea,hm,jO,hi⟩|⟨hJ,g1⟩
    · exact iv av eb aj ea ((jG ej eb hh).symm.trans (jG ej ea hg))
    · exact Q7 (cm eb hh ea hm jO hi)
    · exact Q7 (cn eb hh hJ g1)
    · exact Q7 (cm ea hg eb ho jP hj)
    · exact cx av eb aj ea ((jG a0 eb hj).symm.trans (jG a0 ea hi))
    · exact Q7 (ch eb hj hJ g1)
    · exact Q7 (cn ea hg hL g2)
    · exact Q7 (ch ea hi hL g2)
    · exact h6 av hL aj hJ ((jG bj hL g2).symm.trans (jG bj hJ g1))
   have e4:{c:Z.{u}|c∈L∧Y f' c≠Y e' c}.Finite:=by
    refine(f2.union dv).subset fun c ⟨j,d2⟩=>?_
    by_cases hd:c∈δ
    · have eR:=jG cp j ((e _ _).mpr (Q8 ⟨hd,a6 ej hd⟩));exact Q8 ⟨hd,eR▸d2⟩
    · by_cases hc:c∈C
      · exact Q9 hc
      · exfalso;apply d2;exact(jG cp j ((e _ _).mpr (Q9 (Q8 ⟨j,hd,hc,a6 a0 j⟩)))).symm
   have jR:∀c∈L,∀w∈YW zv bi,O c w∉f':=by
    intro c _ w hw jZ;rcases Y1 hw with rfl|ev
    · rcases bm.2.1 with⟨jX,jF,_⟩;rcases(e c zv).mp jZ with⟨hd,h1⟩|⟨hd,_,_,h1⟩|⟨hc,h1⟩
      · exact(Xh jX).2.1 (Xi ⟨bm.1,Q9 ⟨c,hd,h1⟩⟩)
      · exact(Xh jX).2.2 ⟨c,hd,h1⟩
      · exact jF ⟨c,hc,h1⟩
    · rcases(e c w).mp jZ with⟨hd,h1⟩|⟨hd,kh,ki,h1⟩|⟨hc,h1⟩
      · exact e3 c hd w ev h1
      · exact ki (Xi ⟨hd,kh,w,Xi ⟨ep ev,Q8 ev⟩,h1⟩)
      · have e2:w∈H:=jG bj hc h1▸aX bj hc;exact(Xh e2).2.1 (Xi ⟨ep ev,Q8 ev⟩)
   rw[kq,ko,kv];refine⟨o,I,(jv hQ).1,(jv hR).1,cp,hC,e4,(jv hR).2,
    (bo.insert zv).subset (fun _ h=>Y1 h),jR,fun m' kj=>?_⟩
   cases Nat.succ.inj kj;exact⟨fb,h4,fun z hz=>Xl (Q8 (Xl (Q8 hz))),fun z hz=>Y0 (Q9 hz),
    zv,Y0 (Q8 rfl),
    fun jE=>Qr zv (bm.2.1.2.2 zv jE),bm.2.1.2.2⟩
 have ai:∀{a b:ℕ},a≤b→n a⊆n b∧ab a⊆ab b∧P a⊆P b:=by
  intro a b j3;induction j3 with
  | refl=>exact⟨fun _ h=>h,fun _ h=>h,fun _ h=>h⟩
  | @step k _ ih=>
   rcases(p (k+1)).2.2.2.2.2.2.2.2.2.2 k rfl with⟨kp,_,hG,ku,_⟩
   exact⟨fun x hx=>(bq aF (p (k+1)).2.1).isTransitive _ kp (ih.1 hx),
    fun x hx=>hG (ih.2.1 hx),fun x hx=>ku (ih.2.2 hx)⟩
 let a2:=(bt (fun mv=>bg (cj (Y b1 mv))) Q).sUnion;have V:∀z,z∈a2↔∃m:ℕ,z∈ab m:=fun z=>by
  simp only[a2,Qg,a8];exact⟨fun⟨_,⟨mv,ei,rfl⟩,hz⟩=>by
   obtain⟨m,rfl⟩:=(bL _).mp ei;exact⟨m,hz⟩,
   fun⟨m,hz⟩=>⟨ab m,⟨aS m,bc m,rfl⟩,hz⟩⟩
 have iz:a2∈M:=hM.h (hM.l hM.b ![b1] (V1 h5) (fun mv=>bg (cj (Y b1 mv))) (fun mv ei=>by
  obtain⟨m,rfl⟩:=(bL _).mp ei;exact(p m).2.2.1)
  (aU (aU (aU (aU (aT (aY hM 6 4 3) (aT (bx hM 3 2 1) (bx hM 1 5 0)))))))
  fun mv ei y _=>by
   obtain⟨m,rfl⟩:=(bL _).mp ei;rcases p m with⟨c2,cy,j4,jy,_⟩
   exact⟨fun⟨st,_,q1,_,q2,_,bi,_,hst,h1,h2⟩=>by
    have he:=(jG df ei (show O (aS m) st∈b1 from hst)).trans c2
    have i1:=(Xj (he.symm.trans (show st=O q1 q2 from h1))).2
    exact(Xj (i1.trans (show q2=O y bi from h2))).1.symm,
    fun hy=>⟨aL m,hM.t _ (hM.d (hM.d hM.b ez) (hM.d (hM.q (hM.d ez hM.b)) (hM.q hM.b)))
     _ (aX df ei),
     O (aS m) (n m),hM.f (hM.i m) (hM.T ez cy),
     O (ab m) (P m),hM.f j4 jy,P m,jy,
     a6 df ei,c2,hy▸rfl⟩⟩)
 have e0:∀c∈α,∃m:ℕ,c∈n m:=fun c j=>by
  obtain⟨rv,kf,jL⟩:=hl c j;obtain⟨m,rfl⟩:=(bL _).mp kf;have i0:=(a4 hE (bc m)).mp jL
  exact⟨m+1,i0▸((p (m+1)).2.2.2.2.2.2.2.2.2.2 m rfl).2.1⟩
 have fR:Qq a2 α Q:=by
  refine⟨fun z hz=>?_,fun c j=>?_⟩
  · obtain⟨m,ka⟩:=(V z).mp hz;obtain⟨x,hx,w,hw,rfl⟩:=(p m).2.2.2.2.1.1 z ka
    exact⟨x,Xq.isTransitive aF _ (p m).2.1 hx,w,hw,rfl⟩
  · obtain⟨m,gR⟩:=e0 c j;refine⟨Y (ab m) c,(V _).mpr ⟨m,a6 (p m).2.2.2.2.1 gR⟩,fun w hw=>?_⟩
    obtain⟨k,ke⟩:=(V _).mp hw;have h1:=(ai (Wq m k)).2.1 (a6 (p m).2.2.2.2.1 gR)
    have h2:=(ai (Wr m k)).2.1 ke
    exact((p (max m k)).2.2.2.2.1.2 c ((ai (Wq m k)).1 gR)).unique h2 h1
 have a1:∀m:ℕ,∀c∈n m,Y a2 c=Y (ab m) c:=fun m c j=>((a4 fR (Xq.isTransitive aF _ (p m).2.1 j)).mp
  ((V _).mpr ⟨m,a6 (p m).2.2.2.2.1 j⟩)).symm
 have e8:dU a2 α:=fun av en aj c1 b2=>by
  obtain⟨gF,eh⟩:=e0 av en;obtain⟨gv,eg⟩:=e0 aj c1;let cs:=max gF gv;have j7:=(ai (Wq gF gv)).1 eh
  have j6:=(ai (Wr gF gv)).1 eg;rw[a1 cs av j7,a1 cs aj j6]at b2
  exact(p cs).2.2.2.2.2.1 av j7 aj j6 b2
 have el:eN a2 α:=by
  have hA:∀m:ℕ,∃k,aS k∈P (m+1)∧aS k∉P m:=fun m=>by
   obtain⟨z,jY,kc,_⟩:=((p (m+1)).2.2.2.2.2.2.2.2.2.2 m rfl).2.2.2.2
   obtain⟨k,rfl⟩:=(bL _).mp ((p (m+1)).2.2.2.2.2.2.2.1 jY);exact⟨k,jY,kc⟩
  choose zk hzk using hA;have hW:Wc zk:=fun a b j5=>by
   rcases Wp a b with kk|h|hgt
   · exact Q7 ((hzk b).2 (j5▸(ai (show a+1≤b by omega)).2.2 (hzk a).1))
   · exact h
   · exact Q7 ((hzk a).2 (j5.symm▸(ai (show b+1≤a by omega)).2.2 (hzk b).1))
  refine(Set.infinite_range_of_injective hW).mono ?_
  rintro _ ⟨m,rfl⟩ ⟨c,_,g0⟩;obtain⟨r,kd⟩:=(V _).mp g0;let cs:=max (m+1) r
  have hP:=(ai (Wr (m+1) r)).2.1 kd;have kb:=(ai (Wq (m+1) r)).2.2 (hzk m).1
  obtain⟨a,ha,_,_,hp⟩:=(p cs).2.2.2.2.1.1 _ hP
  exact(p cs).2.2.2.2.2.2.2.2.2.1 c ((Xj hp).1▸ha) _ kb hP
 refine⟨iz,fR,e8,el,fun β jW=>?_⟩;obtain⟨m,jD⟩:=e0 β jW
 have cv:β⊆n m:=(bq aF (p m).2.1).isTransitive β jD
 refine((fn β jW (n m) (p m).2.1 cv).union (p m).2.2.2.2.2.2.1).subset ?_
 intro c ⟨j,d2⟩;rw[a1 m c (cv j)]at d2;by_cases h1:Y (Y t β) c=Y (Y t (n m)) c
 · exact Q9 ⟨cv j,fun h2=>d2 (h1.trans h2.symm)⟩
 · exact Q8 ⟨j,h1⟩
private lemma iV{M:Set Z.{u}}(hM:ZM M) :∃e:Z.{u},c6 M e:=by
 let bi:=a9 M;have eg:=hM.j;have bo:=hM.n;let cu:=bi\{∅};have f2:=hM.N eg (hM.x hM.g)
 let sp:=dq M Q bi;have jF:=hM.R hM.b eg;let ab:=fun I:Z.{u}=>
  K (fun s=>Qq s Q I∧∀ξ∈I,∃r∈Q,O r ξ∈s) sp
 have jK:∀I∈cu,ab I∈M:=fun I aF=>hM.e jF ![Q,I] (V2 hM.b (hM.T f2 aF)) (fh hM 0 1 2) fun _ _=>Yu
 have jR:∀I∈cu,ab I≠∅:=fun I aF=>by
  rcases Y3 aF with⟨aL,hne⟩;rcases(hM.c.mp aL).2.2 with h0|⟨s,ee,c1,eh⟩
  · exact YX h0 (Q1.not.mp hne)
  · have kX:Qq s Q bi:=⟨fun z hz=>by
     obtain⟨r,hr,ξ,er,rfl⟩:=c1.1 z hz;exact⟨r,hr,ξ,Xq.isTransitive bo I aL er,rfl⟩,c1.2⟩
    intro he;exact Qe s (he▸Xi ⟨cG.mpr ⟨ee,kX⟩,c1,eh⟩)
 let j1:=bt ab cu;have kb:j1∈M:=hM.l f2 ![sp,Q] (V2 jF hM.b) ab jK
  (bl (bQ (aZ 0 2) (aT (aZ 0 3) (fh hM 0 4 1))))
  fun I _ y jU=>⟨fun h=>Qx fun s=>⟨fun kP=>Xi ((h s (hM.T jU kP)).mp kP),
   fun hs=>(h s (cG.mp (Xh hs).1).1).mpr (Xh hs)⟩,
   fun hy s _=>by
    subst hy;exact⟨fun hs=>Xh (show s∈ab I from hs),fun⟨h1,h2⟩=>show s∈ab I from Xi ⟨h1,h2⟩⟩⟩
 obtain⟨ch,kL,jL,jZ⟩:=hM.S kb fun x hx=>by obtain⟨I,aF,rfl⟩:=jr hx;exact jR I aF
 let eb:=O (O.{u} ∅ ∅) (O.{u} ∅ ∅);have jS:eb∈M:=hM.f (hM.f hM.g hM.g) (hM.f hM.g hM.g)
 let a0:=fun I t s ai:Z.{u}=>Qq ai Q (bf (bf Q I) (bf (bZ M (bf I Q)) (bZ M Q)))∧Y ai ∅=eb∧
  ∀m,Y ai (aS (m+1))=dM M I t s (Y ai (aS m))
 have ei:∀I t s hQ hP,a0 I t s hQ→a0 I t s hP→hQ=hP:=by
  intro I t s hQ hP bn bm;have hT:∀m,Y hQ (aS m)=Y hP (aS m):=fun m=>by
   induction m with
   | zero=>exact bn.2.1.trans bm.2.1.symm
   | succ m ih=>exact(bn.2.2 m).trans (ih▸(bm.2.2 m).symm)
  refine Qx fun z=>⟨fun hz=>?_,fun hz=>?_⟩
  · obtain⟨a,ha,_,_,rfl⟩:=bn.1.1 z hz;have he:=jG bn.1 ha hz;obtain⟨m,rfl⟩:=(bL _).mp ha
    exact(he.trans (hT m)).symm▸a6 bm.1 ha
  · obtain⟨a,ha,_,_,rfl⟩:=bm.1.1 z hz;have he:=jG bm.1 ha hz;obtain⟨m,rfl⟩:=(bL _).mp ha
    exact(he.trans (hT m).symm).symm▸a6 bn.1 ha
 let aJ:=fun t:Z.{u}=>K (fun x=>∃y,O x y∈t) bi;let e1:=fun t:Z.{u}=>
  let I:=aJ t
  @dite _ (I∈bi∧I≠∅) (Q0 _) (fun aF=>@dite _ (U I∈I) (Q0 _) (fun _=>
   @dite _ (∀V L,O (U I) V∈t→O (U I) L∈t→V=L) (Q0 _) (fun _=>
    let γ:=U I;let hf:=Y t γ;let k:=cW (fun w=>¬ ∃ξ∈γ,O ξ w∈hf)
    YW (O γ k) hf)
    (fun _=>∅))
   (fun _=>
    let s:=Y ch (ab I)
    @dite _ ((∀β∈I,∀V L,O β V∈t→O β L∈t→V=L)∧∃ai∈M,a0 I t s ai) (Q0 _) (fun hq=>
     (bt (fun mv=>bg (cj (Y (Q3 hq.2) mv))) Q).sUnion)
     (fun _=>∅)))
   (fun _=>∅)
 have jy:∀t∈M,aJ t∈M:=fun t b1=>hM.e eg ![t] (V1 b1) (aU (aY hM 2 1 0)) fun _ _=>
  ⟨fun⟨y,hy⟩=>⟨y,(hM.a (hM.T b1 hy)).2,hy⟩,fun⟨y,_,hy⟩=>⟨y,hy⟩⟩
 have cy:∀f∈M,∀x:Z.{u},Y f x∈M:=fun f k2 x=>by
  classical
  by_cases hx:∃c,O x c∈f
  · have hc:O x (Y f x)∈f:=by
     change O x (dite _ _ _)∈f;rw[W0 hx];exact Q2 hx
    exact(hM.a (hM.T k2 hc)).2
  · have h0:Y f x=∅:=W1 hx;rw[h0];exact hM.g
 have hh:∀ai∈M,(∀mv∈Q,∃a b c d:Z.{u},Y ai mv=O (O a b) (O c d))→(∀mv∈Q,∃! v,O mv v∈ai)→
  (bt (fun mv=>bg (cj (Y ai mv))) Q).sUnion∈M:=by
  intro ai av hJ hD;refine hM.h (hM.l hM.b ![ai] (V1 av) (fun mv=>bg (cj (Y ai mv))) (fun mv a2=>by
    obtain⟨a,b,c,d,he⟩:=hJ mv a2;have ej:=cy ai av mv;rw[he,co,bh];exact(hM.a (hM.a (he▸ej)).2).1)
   (aU (aU (aU (aU (aT (aY hM 6 4 3) (aT (bx hM 3 2 1) (bx hM 1 5 0)))))))
   fun mv a2 y _=>by
    obtain⟨a,b,c,d,he⟩:=hJ mv a2;have ej:=cy ai av mv;rcases hM.a (he▸ej)with⟨kM,j3⟩
    rcases hM.a j3 with⟨_,h3⟩;obtain⟨jB,hC,ht⟩:=hD mv a2;have hl:O mv (Y ai mv)∈ai:=by
     classical
     have hx:∃v,O mv v∈ai:=⟨jB,hC⟩;change O mv (dite _ _ _)∈ai;rw[W0 hx];exact Q2 hx
    exact⟨fun⟨st,_,q1,_,q2,_,dv,_,g1,h1,h2⟩=>by
     have k4:=(ht st g1).trans ((ht _ hl).symm.trans he)
     have fv:=(Xj (k4.symm.trans (show st=O q1 q2 from h1))).2;rw[he,co,bh]
     exact(Xj (fv.trans (show q2=O y dv from h2))).1.symm,
     fun hy=>⟨Y ai mv,ej,O a b,kM,O c d,j3,d,h3,
      hl,he,by change O c d=O y d;rw[hy,he,co,bh]⟩⟩)
 have jQ:∀t∈M,e1 t∈M:=by
  intro t b1;classical dsimp only[e1]
  split_ifs with aF cp hA hq
  · have kr:=hM.h (jy t b1);have gR:=cy t b1 (aJ t).sUnion
    set k:=cW (fun w=>¬ ∃ξ∈(aJ t).sUnion,O ξ w∈Y t (aJ t).sUnion);have hX:k∈M:=by
     by_cases hx:∃w∈Q,¬ ∃ξ∈(aJ t).sUnion,O ξ w∈Y t (aJ t).sUnion
     · exact hM.t _ hM.b _ (dp hx).1
     · have h0:k=∅:=W1 fun⟨w,hw⟩=>hx ⟨w,hw.1,hw.2.1⟩;rw[h0];exact hM.g
    exact hM.o (hM.f kr hX) gR
  · exact hM.g
  · rcases Q2 hq.2 with⟨av,jx,_,_⟩;refine hh _ av (fun mv a2=>?_) jx.2
    obtain⟨q1,kh,q2,fv,he⟩:=jt (aX jx a2);obtain⟨a,_,b,_,rfl⟩:=jt kh;obtain⟨c,_,d,_,rfl⟩:=jt fv
    exact⟨a,b,c,d,he⟩
  · exact hM.g
  · exact hM.g
 obtain⟨kR,kc,kd⟩:=gV hM;have j4:∀I t s st y:Z.{u},I∈bi→I≠∅→I.sUnion∉I→
  t∈M→(∀β∈I,∀V L,O β V∈t→O β L∈t→V=L)→
  s∈M→Qq s Q I→(∀ξ∈I,∃r∈Q,O r ξ∈s)→
  st∈bf (bf Q I) (bf (bZ M (bf I Q)) (bZ M Q))→
  y∈M→(kR ![st,y,I,t,s,Q,eb]↔y=dM M I t s st):=
  fun I t s st y aL hne gF b1 cs ee c1 eh g1 hy=>by
   rcases hM.c.mp aL with⟨b2,ea,_⟩;rcases((gI ea hne).resolve_left fun h=>gF h.1).2 with⟨hU,hS⟩
   exact kd I t s st y b2 ea hU hS b1 cs ee c1 eh g1 hy
 let aj:@bs M 6 _:=aT (gQ hM 0 4) (aT (bT hM 4 (bl (bE (aY hM 2 1 0) (bp hM 6 (bp hM 4 (aU (aU
  (aT (da hM 0 10) (aT (bT hM 1 (bp hM 8 (bp hM 12 (bx hM 2 1 0))))
   (aU (aU (aT (bx hM 1 5 4) (aT (bx hM 0 3 2) (bx hM 6 1 0))))))))))))))
  (aT (aU (aT (c4 hM 0) (aY hM 1 0 6))) (bT hM 4 (aU (aT (eX hM 0 1) (aU (aU
   (aT (aY hM 4 3 1) (aT (aY hM 4 2 0) (b0 (![1,0,5,6,7,8,9]) kc))))))))))
 let fn:∀{P:(Fin 6→Z.{u})→Prop},bs M P→(Fin 6→Z.{u})→Prop:=fun {P} _=>P
 have en:∀I t s ai:Z.{u},I∈bi→I≠∅→I.sUnion∉I→t∈M→(∀β∈I,∀V L,O β V∈t→O β L∈t→V=L)→
  s∈M→Qq s Q I→(∀ξ∈I,∃r∈Q,O r ξ∈s)→
  ai∈M→
  (fn aj ![ai,I,t,s,Q,eb]↔a0 I t s ai):=by
  intro I t s ai aL hne gF b1 cs ee c1 eh av;let St:=bf (bf Q I) (bf (bZ M (bf I Q)) (bZ M Q))
  have hL:∀v∈M,v∈St↔∃a∈Q,∃b∈I,∃c∈M,∃d∈M,d⊆Q∧(∀z∈c,∃u∈I,∃w∈Q,z=O u w)∧
   ∃q1∈M,∃q2∈M,q1=O a b∧q2=O c d∧v=O q1 q2:=fun v _=>by
   constructor
   · intro hv;obtain⟨q1,kh,q2,fv,rfl⟩:=jt hv;obtain⟨a,ha,b,hb,rfl⟩:=jt kh
     obtain⟨c,hc,d,hd,rfl⟩:=jt fv;rcases jv hc with⟨j0,kl⟩;rcases jv hd with⟨h3,kj⟩
     exact⟨a,ha,b,hb,c,j0,d,h3,kj,fun z hz=>jt (kl hz),O a b,hM.f (hM.t _ hM.b a ha)
      (hM.t I (hM.c.mp aL).1 b hb),
      O c d,hM.f j0 h3,rfl,rfl,rfl⟩
   · rintro⟨a,ha,b,hb,c,j0,d,h3,kj,kl,_,_,_,_,rfl,rfl,rfl⟩;exact js ⟨_,js ⟨a,ha,b,hb,rfl⟩,
      _,js ⟨c,ju ⟨j0,fun z hz=>by
       obtain⟨u1,kW,w1,kV,hp⟩:=kl z hz;exact js ⟨u1,kW,w1,kV,hp⟩⟩,
       d,ju ⟨h3,kj⟩,rfl⟩,rfl⟩
  constructor
  · rintro⟨⟨kJ,hD⟩,kK,⟨z0,_,kT,kp⟩,fb⟩;have hF:Qq ai Q St:=⟨fun z hz=>by
     obtain⟨mv,a2,v,rfl⟩:=kJ z hz;have hW:=(hM.a (hM.T av hz)).2
     exact⟨mv,a2,v,(hL v hW).mpr (kK mv a2 v hW hz),rfl⟩,hD⟩
    refine⟨hF,((a4 hF (bc 0)).mp (by have k9:O z0 eb∈ai:=kp;rwa[show z0=∅ from kT]at k9)).symm,fun
     m=>?_⟩
    obtain⟨m',_,k0,v,_,v',hR,a2,ka,kC⟩:=fb _ (bc m);have jw:=(a4 hF (bc m)).mp a2
    have jP:=(a4 hF (bc (m+1))).mp (k0▸ka);have j8:kR ![v,v',I,t,s,Q,eb]:=by
     convert kC using 1;funext ⟨k,hk⟩;rcases k with
      _|_|_|_|_|_|_|k;rfl;rfl;rfl;rfl;rfl;rfl;rfl;exact Q7 (by omega)
    rw[←jw,←jP];exact(j4 I t s v v' aL hne gF b1 cs ee c1 eh
     (by have ev:Y ai (aS m)=v:=jw.symm;rw[←ev];exact aX hF (bc m)) hR).mp j8
  · rintro⟨hF,kp,fb⟩;refine⟨⟨fun z hz=>by
     obtain⟨mv,a2,v,_,rfl⟩:=hF.1 z hz;exact⟨mv,a2,v,rfl⟩,hF.2⟩,
     fun mv a2 v hW kG=>(hL v hW).mp
      (by have ev:v=Y ai mv:=jG hF a2 kG;rw[ev];exact aX hF a2),
     ⟨∅,hM.g,rfl,kp▸a6 hF (bc 0)⟩,
     fun mv a2=>?_⟩
    obtain⟨m,rfl⟩:=(bL _).mp a2;have hv:=aX hF a2;have jV:=aX hF (bc (m+1))
    have hW:=cy ai av (aS m);have hR:=cy ai av (aS (m+1))
    refine⟨aS (m+1),hM.i (m+1),rfl,_,hW,_,hR,a6 hF a2,a6 hF (bc (m+1)),?_⟩
    have h1:=(j4 I t s _ _ aL hne gF b1 cs ee c1 eh hv hR).mpr (fb m)
    convert h1 using 1;funext ⟨k,hk⟩;rcases k with
     _|_|_|_|_|_|_|k;rfl;rfl;rfl;rfl;rfl;rfl;rfl;exact Q7 (by omega)
 let hi:∀{m:ℕ}(kg tv:Fin m),bs M (fun e:Fin m→Z.{u}=>∀β∈e kg,∀V∈M,∀L∈M,O β V∈e tv→O β L∈e tv→V=L):=
  fun kg tv=>bT hM kg (bl (bl (bE (aY hM (Z7 (Z7 (Z7 tv))) 2 1)
   (bE (aY hM (Z7 (Z7 (Z7 tv))) 2 0) (cJ 1 0)))))
 let h4:@bs M 7 _:=aU (aT (bl (bQ (aZ 0 1) (aT (aZ 0 4) (aU (aY hM 3 1 0))))) (b7
  (aT (aT (aZ 0 3) (bM (c4 hM 0))) (aU (aT (bl (bQ (aZ 0 1) (bp hM 2 (aZ 1 0)))) (b7
   (aT (aZ 0 1) (b7 (aT (bl (bl (bE (aY hM 4 2 1) (bE (aY hM 4 2 0) (cJ 1 0))))) (aU (aT
    (b7 (aY hM 3 1 0) (aT (c4 hM 0) (bM (aU (aY hM 4 2 0)))))
    (aU (aT (b7 (fO hM 9 0 (bM (bp hM 3 (aY hM 3 0 1)))) (aT (c4 hM 0)
     (bM (bp hM 9 (bM (bp hM 3 (aY hM 3 0 1)))))))
     (aU (aT (bx hM 0 3 1) (bl (bQ (aZ 0 7) (b7 (cJ 0 1) (aZ 0 3)))))))))))
    (aT (bM (bl (bl (bE (aY hM 4 2 1) (bE (aY hM 4 2 0) (cJ 1 0)))))) (c4 hM 3))))
   (aT (bM (aZ 0 1)) (aU (aU (aT (bl (bQ (aZ 0 2) (aT (aZ 0 8) (fh hM 0 10 4))))
    (aT (aY hM 8 1 0) (b7 (aT (hi 3 4) (aU (aT (b0 (![0,4,5,1,10,11]) aj)
     (bl (bQ (aZ 0 7) (bp hM 11 (aU (aU (aU (aU (aU (aT (aY hM 7 5 4)
      (aT (bx hM 4 3 2) (aT (bx hM 2 1 0) (aZ 6 1)))))))))))))))
     (aT (bM (aT (hi 3 4) (aU (b0 (![0,4,5,1,10,11]) aj)))) (c4 hM 5))))))))))))
  (aT (bM (aT (aZ 0 3) (bM (c4 hM 0)))) (c4 hM 2))))
 obtain⟨F,km,kf,fa,ke⟩:=hM.aq eg bo ![bi,sp,ch,Q,eb] (V5 eg jF kL hM.b jS) e1 jQ h4 (by
  intro t b1 y jU;let I:=aJ t;have b2:=jy t b1;have f1:∀a∈M,(∀x∈M,x∈a↔x∈bi∧∃v∈M,O x v∈t)↔a=I:=
   fun a k7=>⟨fun h=>Qx fun x=>⟨fun hx=>by
    rcases(h x (hM.T k7 hx)).mp hx with⟨fs,v,_,g0⟩;exact Xi ⟨fs,v,g0⟩,
    fun hx=>by
     rcases Xh hx with⟨fs,v,g0⟩;exact(h x (hM.T eg fs)).mpr ⟨fs,v,(hM.a (hM.T b1 g0)).2,g0⟩⟩,
    fun ha x _=>by
     subst ha;exact⟨fun hx=>by
      rcases Xh hx with⟨fs,v,g0⟩;exact⟨fs,v,(hM.a (hM.T b1 g0)).2,g0⟩,
      fun⟨fs,v,_,g0⟩=>Xi ⟨fs,v,g0⟩⟩⟩
  have c2:∀g∈M,(∀x∈M,x∈g↔∃u∈I,x∈u)↔g=I.sUnion:=fun g k1=>⟨fun h=>Qx fun x=>
   ⟨fun hx=>Xn ((h x (hM.T k1 hx)).mp hx),fun hx=>(h x (hM.T (hM.h b2) hx)).mpr (Qg.mp hx)⟩,
   fun hg x _=>by subst hg;exact Qg⟩
  have cm:(∀β∈I,∀V∈M,∀L∈M,O β V∈t→O β L∈t→V=L)↔(∀β∈I,∀V L,O β V∈t→O β L∈t→V=L):=
   ⟨fun h β cn V L bn bm=>h β cn V (hM.a (hM.T b1 bn)).2 L (hM.a (hM.T b1 bm)).2 bn bm,
    fun h β cn V _ L _ bn bm=>h β cn V L bn bm⟩
  classical
  change _↔y=e1 t;dsimp only[e1];constructor
  · rintro⟨a1,kN,k5,k6⟩;have ha1:a1=I:=(f1 a1 kN).mp k5;subst ha1
    rcases k6 with⟨aF,kO,i0,ks,kx⟩|⟨kD,jN⟩
    · rw[W0 (show I∈bi∧I≠∅ from aF)];have hγeq:kO=I.sUnion:=(c2 kO i0).mp ks;subst hγeq
      rcases kx with⟨cp,kz⟩ | ⟨hn,so,hso1M,s,ee,hso,hchs,hlbr⟩
      · rw[W0 (show I.sUnion∈I from cp)];have e3:(∀V∈M,∀L∈M,O (U I) V∈t→O (U I) L∈t→V=L)↔
         (∀V L,O (U I) V∈t→O (U I) L∈t→V=L):=
         ⟨fun h V L bn bm=>h V (hM.a (hM.T b1 bn)).2 L (hM.a (hM.T b1 bm)).2 bn bm,
          fun h V _ L _ bn bm=>h V L bn bm⟩
        rcases kz with⟨hA,hf,gR,kI,k,hX,hk,pr,_,kQ,hy⟩|⟨kE,jN⟩
        · rw[W0 (e3.mp hA)];have h5:hf=Y t I.sUnion:=by
           rcases kI with h1|⟨h0,jO⟩
           · have hx:∃c,O (U I) c∈t:=⟨hf,h1⟩;have hc:O (U I) (Y t I.sUnion)∈t:=by
              change O (U I) (dite _ _ _)∈t;rw[W0 hx];exact Q2 hx
             exact e3.mp hA hf _ h1 hc
           · rw[show hf=∅ from h0];symm;unfold Y;exact W1 fun⟨c,hc⟩=>jO ⟨c,(hM.a (hM.T b1 hc)).2,hc⟩
          rw[←h5];have hH:k=cW (fun w=>¬ ∃ξ∈U I,O ξ w∈hf):=by
           rcases hk with hm|⟨h0,jO⟩
           · exact ft (P:=fun w=>¬ ∃ξ∈U I,O ξ w∈hf) hm (dp ⟨k,hm.1,hm.2.1⟩)
           · rw[show k=∅ from h0];symm;unfold cW;exact W1 fun⟨w,hw⟩=>jO ⟨w,hw.1,hw.2.1⟩
          exact Qx fun z=>⟨fun jM=>Y0 (((hy z (hM.T jU jM)).mp jM).imp_left
           fun h=>h.trans (kQ.trans (W4 (fun v=>O (U I) v) hH))),
           fun hz=>(Y1 hz).elim (fun h=>(hy z (h▸hM.f i0 (hH▸hX))).mpr
            (Q8 ((h.trans (W4 (fun v=>O (U I) v) hH.symm)).trans kQ.symm)))
            (fun h=>(hy z (hM.T gR h)).mpr (Q9 h))⟩
        · rw[W1 fun h=>kE (e3.mpr h)];exact jN
      · rw[W1 (show I.sUnion∉I from hn)];have hso_eq:so=ab I:=Qx fun x=>
         ⟨fun hx=>Xi ((hso x (hM.T hso1M hx)).mp hx),
          fun hx=>(hso x (cG.mp (Xh hx).1).1).mpr (Xh hx)⟩
        subst hso_eq;have cx:I∈cu:=Y2 ⟨aF.1,Q1.not.mpr aF.2⟩;have ci:ab I∈j1:=jq ⟨I,cx,rfl⟩
        have hs_eq:s=Y ch (ab I):=jG jL ci hchs;subst hs_eq;rcases(Xh (jZ _ ci)).2 with⟨c1,eh⟩
        have ep:∀q:Z.{u},fn aj (W9 q (W9 (Y ch (ab I)) (W9 (ab I) (W9 I.sUnion (W9 I (W9 t (W9 y
         ![bi,sp,ch,Q,eb])))))) ∘ ![0,4,5,1,10,11])↔
         fn aj ![q,I,t,Y ch (ab I),Q,eb]:=
         fun _=>YV (W4 (fn aj) (funext fun i=>by
          match i with
          | ⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl
          | ⟨3,_⟩=>rfl|⟨4,_⟩=>rfl|⟨5,_⟩=>rfl))
        rcases hlbr with⟨jW,ai,av,el,hy⟩|⟨jO,jN⟩
        · have cs:=cm.mp jW;have e8:a0 I t (Y ch (ab I)) ai:=
           (en I t _ ai aF.1 aF.2 hn b1 cs ee c1 eh av).mp ((ep ai).mp el)
          have hq:(∀β∈I,∀V L,O β V∈t→O β L∈t→V=L)∧∃q∈M,a0 I t (Y ch (ab I)) q:=⟨cs,ai,av,e8⟩
          rw[W0 hq];have kA:ai=Q3 hq.2:=ei I t _ ai _ e8 (Q2 hq.2).2;rw[←kA];ext z;rw[Qg]
          constructor
          · intro jM;obtain⟨mv,a2,st,_,q1,_,q2,_,cv,_,dv,_,g1,h1,h2,fE⟩:=(hy z (hM.T jU jM)).mp jM
            refine⟨cv,jq ⟨mv,a2,?_⟩,fE⟩;have he:st=Y ai mv:=jG e8.1 a2 g1
            have ko:st=O q1 q2:=h1;have kn:q2=O cv dv:=h2
            exact(W4 bg ((W4 cj (he.symm.trans ko)).trans ((co q1 q2).trans kn))).trans (bh cv dv)
          · rintro⟨_,kF,fE⟩;obtain⟨mv,a2,rfl⟩:=jr kF;have g1:=aX e8.1 a2
            obtain⟨q1,_,q2,fv,he⟩:=jt g1;obtain⟨cv,kk,dv,ki,rfl⟩:=jt fv
            have gs:=(jv kk).1;have ho:=(jv ki).1;have ej:=cy ai av mv;have kB:=(hM.a (he▸ej)).1
            rw[he,co,bh]at fE;exact(hy z (hM.T gs fE)).mpr ⟨mv,a2,_,ej,q1,kB,O cv dv,hM.f gs ho,
             cv,gs,dv,ho,a6 e8.1 a2,he,rfl,fE⟩
        · rw[W1 fun⟨cs,ai,av,el⟩=>jO ⟨cm.mpr cs,ai,av,
           (ep ai).mpr ((en I t _ ai aF.1 aF.2 hn b1 cs ee c1 eh av).mpr el)⟩]
          exact jN
    · rw[W1 (show ¬(I∈bi∧I≠∅)from kD)];exact jN
  · have ep:∀s q:Z.{u},fn aj (W9 q (W9 s (W9 (ab I) (W9 I.sUnion (W9 I (W9 t (W9 y
     ![bi,sp,ch,Q,eb])))))) ∘ ![0,4,5,1,10,11])↔
     fn aj ![q,I,t,s,Q,eb]:=
     fun _ _=>YV (W4 (fn aj) (funext fun i=>by
      match i with
      | ⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl
      | ⟨3,_⟩=>rfl|⟨4,_⟩=>rfl|⟨5,_⟩=>rfl))
    intro hy;refine⟨I,b2,(f1 I b2).mpr rfl,?_⟩;by_cases aF:I∈bi∧I≠∅
    · rw[W0 aF]at hy;by_cases cp:I.sUnion∈I
      · rw[W0 cp]at hy;by_cases hA:∀V L,O (U I) V∈t→O (U I) L∈t→V=L
        · rw[W0 hA]at hy;subst hy;refine Q8 ⟨aF,U I,hM.h b2,(c2 _ (hM.h b2)).mpr rfl,
           Q8 ⟨cp,Q8 ⟨fun V _ L _=>hA V L,Y t I.sUnion,cy t b1 I.sUnion,?_,?_⟩⟩⟩
          · by_cases hx:∃c,O (U I) c∈t
            · have hc:O (U I) (Y t I.sUnion)∈t:=by
               change O (U I) (dite _ _ _)∈t;rw[W0 hx];exact Q2 hx
              exact Q8 hc
            · exact Q9 ⟨W1 hx,fun⟨c,_,hc⟩=>hx ⟨c,hc⟩⟩
          · let k:=cW (fun w=>¬ ∃ξ∈U I,O ξ w∈Y t I.sUnion);have hX:k∈M:=by
             by_cases hx:∃w∈Q,¬ ∃ξ∈U I,O ξ w∈Y t I.sUnion
             · exact hM.t _ hM.b _ (dp hx).1
             · have h0:k=∅:=W1 fun⟨w,hw⟩=>hx ⟨w,hw.1,hw.2.1⟩;rw[h0];exact hM.g
            refine⟨k,hX,?_,O (U I) k,hM.f (hM.h b2) hX,rfl,
             fun z _=>⟨fun h=>Y1 h,fun h=>(Y0 h:z∈YW _ _)⟩⟩
            by_cases hx:∃w∈Q,¬ ∃ξ∈U I,O ξ w∈Y t I.sUnion
            · exact Q8 (dp hx)
            · exact Q9 ⟨W1 fun⟨w,hw⟩=>hx ⟨w,hw.1,hw.2.1⟩,hx⟩
        · rw[W1 hA]at hy;subst hy;exact Q8 ⟨aF,U I,hM.h b2,(c2 _ (hM.h b2)).mpr rfl,
           Q8 ⟨cp,Q9 ⟨fun h=>hA fun V L bn bm=>h V (hM.a (hM.T b1 bn)).2
            L (hM.a (hM.T b1 bm)).2 bn bm,rfl⟩⟩⟩
      · rw[W1 cp]at hy;by_cases hq:(∀β∈I,∀V L,O β V∈t→O β L∈t→V=L)∧∃ai∈M,a0 I t (Y ch (ab I)) ai
        · rw[W0 hq]at hy;subst hy;have cx:I∈cu:=Y2 ⟨aF.1,Q1.not.mpr aF.2⟩
          have ci:ab I∈j1:=jq ⟨I,cx,rfl⟩;have d1:=jZ _ ci;have ee:=(cG.mp (Xh d1).1).1
          rcases(Xh d1).2 with⟨c1,eh⟩;set ai:=Q3 hq.2;rcases Q2 hq.2 with⟨av,el⟩
          refine Q8 ⟨aF,U I,hM.h b2,(c2 _ (hM.h b2)).mpr rfl,Q9 ⟨cp,ab I,jK I cx,_,ee,
           fun z _=>⟨fun h:z∈ab I=>Xh h,fun h=>(Xi h:z∈ab I)⟩,
           a6 jL ci,Q8 ⟨cm.mpr hq.1,ai,av,?_,?_⟩⟩⟩
          · exact(ep _ ai).mpr ((en I t _ ai aF.1 aF.2 cp b1 hq.1 ee c1 eh av).mpr el)
          · intro z _;constructor
            · intro(hz:z∈(bt (fun mv=>bg (cj (Y ai mv))) Q).sUnion)
              obtain⟨_,kS,fE⟩:=Qg.mp hz;obtain⟨mv,a2,rfl⟩:=jr kS
              obtain⟨q1,_,q2,fv,he⟩:=jt (aX el.1 a2);obtain⟨cv,kk,dv,ki,rfl⟩:=jt fv
              have gs:=(jv kk).1;have ho:=(jv ki).1;have ej:=cy ai av mv;rw[he,co,bh]at fE
              exact⟨mv,a2,_,ej,q1,(hM.a (he▸ej)).1,O cv dv,hM.f gs ho,cv,gs,dv,ho,
               a6 el.1 a2,he,rfl,fE⟩
            · rintro⟨mv,a2,st,_,q1,_,q2,_,cv,_,dv,_,g1,h1,h2,fE⟩
              change z∈(bt (fun mv=>bg (cj (Y ai mv))) Q).sUnion;refine Xn ⟨cv,jq ⟨mv,a2,?_⟩,fE⟩
              have he:st=Y ai mv:=jG el.1 a2 g1;have ko:st=O q1 q2:=h1;have kn:q2=O cv dv:=h2
              exact(W4 bg ((W4 cj (he.symm.trans ko)).trans ((co q1 q2).trans kn))).trans (bh cv dv)
        · rw[W1 hq]at hy;subst hy;have cx:I∈cu:=Y2 ⟨aF.1,Q1.not.mpr aF.2⟩
          have ci:ab I∈j1:=jq ⟨I,cx,rfl⟩;have d1:=jZ _ ci;have ee:=(cG.mp (Xh d1).1).1
          rcases(Xh d1).2 with⟨c1,eh⟩;refine Q8 ⟨aF,U I,hM.h b2,(c2 _ (hM.h b2)).mpr rfl,
           Q9 ⟨cp,ab I,jK I cx,_,ee,fun z _=>⟨fun h:z∈ab I=>Xh h,fun h=>(Xi h:z∈ab I)⟩,a6 jL ci,
            Q9 ⟨fun⟨jW,ai,av,el⟩=>hq ⟨cm.mp jW,ai,av,
             (en I t _ ai aF.1 aF.2 cp b1 (cm.mp jW) ee c1 eh av).mp ((ep _ ai).mp el)⟩,rfl⟩⟩⟩
    · rw[W1 aF]at hy;subst hy;exact Q9 ⟨aF,rfl⟩)
 have iz:∀I∈bi,aJ (be F I)=I:=fun I aF=>by
  ext x;simp only[aJ,Qs,bJ];refine⟨fun⟨_,_,_,x',hx',_,hp⟩=>(Xj hp).1▸hx',fun hx=>?_⟩
  have fs:=Xq.isTransitive bo I aF hx;obtain⟨v,hv,_⟩:=fa x fs;exact⟨fs,v,hv,x,hx,v,rfl⟩
 have df:∀I∈bi,∀β∈I,Y (be F I) β=Y F β:=by
  intro I aF β cn;have kt:=Xq.isTransitive bo I aF cn;obtain⟨v,hv,ht⟩:=fa β kt
  have h1:O β (Y F β)∈F:=by
   classical have hx:∃c,O β c∈F:=⟨v,hv⟩
   unfold Y;rw[W0 hx];exact Q2 hx
  have h2:O β (Y (be F I) β)∈be F I:=by
   classical have hx:∃c,O β c∈be F I:=⟨v,bJ.mpr ⟨hv,β,cn,v,rfl⟩⟩
   unfold Y;rw[W0 hx];exact Q2 hx
  exact(ht _ (bJ.mp h2).1).trans (ht _ h1).symm
 have e4:∀I∈bi,∀β∈I,∀V L,O β V∈be F I→O β L∈be F I→V=L:=fun I aF β cn V L bn bm=>
  (fa β (Xq.isTransitive bo I aF cn)).unique (bJ.mp bn).1 (bJ.mp bm).1
 have hE:∀I,I∈bi→Y F I∈M∧Qq (Y F I) I Q∧dU (Y F I) I∧eN (Y F I) I∧(∀β∈I,(dL F β I).Finite):=by
  intro I;refine Qf.induction (C:=fun x=>x∈bi→Y F x∈M∧Qq (Y F x) x Q∧dU (Y F x) x∧
   eN (Y F x) x∧∀β∈x,(dL F β x).Finite) I fun I ih aL=>?_
  rcases hM.c.mp aL with⟨b2,ea,_⟩;have fb:=ke I aL;have b1:=hM.p km b2;have g2:=iz I aL
  classical
  by_cases hne:I=∅
  · subst hne;have k3:Y F ∅=∅:=by
     rw[fb];dsimp only[e1];rw[W1 fun h=>h.2 g2];
    rw[k3];refine⟨hM.g,⟨fun _ h=>(Qe _ h).elim,fun _ h=>(Qe _ h).elim⟩,fun _ h=>(Qe _ h).elim,
     Set.infinite_univ.mono fun m _ ⟨_,h,_⟩=>Qe _ h,
     fun _ h=>(Qe _ h).elim⟩
  · have jA:aJ (be F I)∈bi∧aJ (be F I)≠∅:=⟨g2.symm▸aL,g2.symm▸hne⟩
    rcases gI ea hne with⟨cp,gv⟩|⟨hn,hU,hS⟩
    ·
     set γ:=U I;have kq:=Xq.isTransitive bo I aL cp;rcases ih γ cp kq with⟨gR,d2,h6,e2,iv⟩
     have kv:Y (be F I) γ=Y F γ:=df I aL γ cp;have e0:Y F I=YW (O γ (cW
      (fun w=>¬ ∃ξ∈γ,O ξ w∈Y F γ))) (Y F γ):=by
      rw[fb];dsimp only[e1];have ky:(aJ (be F I)).sUnion∈aJ (be F I):=g2.symm▸cp
      have kH:∀V L,(aJ (be F I)).sUnion.pair V∈be F I→(aJ (be F I)).sUnion.pair L∈be F I→V=L:=by
       rw[g2];exact e4 I aL γ cp
      rw[W0 jA,W0 ky,W0 kH];change YW ((aJ (be F I)).sUnion.pair _) _=_;rw[g2,kv]
     obtain⟨j2,_,_,j9⟩:=iy e2 ∅ 0;have hG:=dp (P:=fun w=>¬ ∃ξ∈γ,O ξ w∈Y F γ) ⟨aS j2,bc j2,j9⟩
     set k:=cW (fun w=>¬ ∃ξ∈γ,O ξ w∈Y F γ);have jD:Qq (Y F I) I Q:=by
      rw[e0];refine⟨fun z hz=>?_,fun ξ er=>?_⟩
      · rcases Y1 hz with rfl|kU
        · exact⟨γ,cp,k,hG.1,rfl⟩
        · obtain⟨u,hu,v,hv,rfl⟩:=d2.1 z kU;exact⟨u,Xq.isTransitive ea γ cp hu,v,hv,rfl⟩
      · rcases Y1 (gv▸er)with rfl|hB
        · refine⟨k,Y0 (Q8 rfl),fun v hv=>?_⟩
          rcases Y1 hv with hp|jV
          · exact(Xj hp).2
          · obtain⟨u,hu,_,_,hp⟩:=d2.1 _ jV;exact YX ((Xj hp).1▸hu) (Qr γ)
        · refine⟨Y (Y F γ) ξ,Y0 (Q9 (a6 d2 hB)),fun v hv=>?_⟩
          rcases Y1 hv with hp|jV
          · exact YX ((Xj hp).1▸hB) (Qr γ)
          · exact jG d2 hB jV
     have bj:∀ξ∈γ,Y (Y F I) ξ=Y (Y F γ) ξ:=fun ξ er=>((a4 jD (Xq.isTransitive ea γ cp er)).mp
      (e0▸Y0 (Q9 (a6 d2 er)))).symm
     have hj:Y (Y F I) γ=k:=(jG jD cp (e0▸Y0 (Q8 rfl))).symm
     refine⟨cy F km I,jD,fun hO j6 hN j5 hZ=>?_,?_,fun β cn=>?_⟩
     · rcases Y1 (gv▸j6)with rfl|h1 <;>
        rcases Y1 (gv▸j5)with rfl|h2
       · rfl
       · rw[hj,bj hN h2]at hZ;exact Q7 (hG.2.1 ⟨hN,h2,hZ.symm▸a6 d2 h2⟩)
       · rw[bj hO h1,hj]at hZ;exact Q7 (hG.2.1 ⟨hO,h1,hZ▸a6 d2 h1⟩)
       · rw[bj hO h1,bj hN h2]at hZ;exact h6 hO h1 hN h2 hZ
     · refine(e2.sdiff (Set.finite_singleton (bK k))).mono fun m hmd ⟨ξ,er,hξm⟩=>?_
       rcases hmd with⟨kY,kZ⟩;rw[e0]at hξm;rcases Y1 hξm with hp|h'
       · exact kZ (by change m=bK k;rw[←(Xj hp).2,cI])
       · obtain⟨u,hu,_,_,hp⟩:=d2.1 _ h';exact kY ⟨u,hu,(Xj hp).1▸h'⟩
     · rcases Y1 (gv▸cn)with rfl|i1
       · exact WG.subset fun ξ ⟨er,hne'⟩=>hne' (bj ξ er).symm
       · refine(iv β i1).subset fun ξ ⟨er,hne'⟩=>⟨er,?_⟩
         rwa[←bj ξ (Xq.isTransitive (bq ea cp) β i1 er)]
    ·
     have cx:I∈cu:=Y2 ⟨aL,Q1.not.mpr hne⟩;have d1:Y ch (ab I)∈ab I:=jZ _ (jq ⟨I,cx,rfl⟩)
     set s:=Y ch (ab I);have ee:=(cG.mp (Xh d1).1).1;rcases(Xh d1).2 with⟨c1,eh⟩
     obtain⟨gu,fR,ez,eR,ew⟩:=i4 hM b2 ea hU hS b1 (e4 I aL) ee c1 eh
     have hq:(∀β∈aJ (be F I),∀V L,O β V∈be F I→O β L∈be F I→V=L)∧∃ai∈M,a0 (aJ (be F I)) (be F I)
      (Y ch (ab (aJ (be F I)))) ai:=by
      rw[g2];exact⟨e4 I aL,gu,fR,ez,eR,ew⟩
     have e0:Y F I =(bt (fun mv=>bg (cj (Y gu mv))) Q).sUnion:=by
      rw[fb];dsimp only[e1];rw[W0 jA,W1 (g2.symm▸hn),W0 hq];have fv:a0 I (be F I) s (Q3 hq.2):=
       by generalize Q3 hq.2=seq₁,(Q2 hq.2).2=h2;rwa[g2]at h2
      rw[ei I (be F I) s _ gu fv ⟨ez,eR,ew⟩]
     have kw:∀β∈I,Qq (Y (be F I) β) β Q∧dU (Y (be F I) β) β∧eN (Y (be F I) β) β:=fun β cn=>by
      rw[df I aL β cn];rcases ih β cn (Xq.isTransitive bo I aL cn)with⟨_,a,b,c,_⟩;exact⟨a,b,c⟩
     have j7:∀β∈I,∀γ∈I,β⊆γ→{ξ:Z.{u}|ξ∈β∧Y (Y (be F I) β) ξ≠
      Y (Y (be F I) γ) ξ}.Finite:=fun β cn γ jT jE=>by
      rw[df I aL β cn,df I aL γ jT];rcases(dd (bq ea cn) (bq ea jT)).mp jE with
       rfl|hlt
      · exact WG.subset fun _ h=>h.2 rfl
      · exact(ih γ jT (Xq.isTransitive bo I aL jT)).2.2.2.2 β hlt
     rcases i3 hM b2 ea hU hS c1 eh kw j7 fR ez eR ew with
      ⟨jX,jY,heInj,heCoinf,heCoh⟩
     rw[←e0]at jX jY heInj heCoinf heCoh;refine⟨jX,jY,heInj,heCoinf,fun β cn=>?_⟩
     have h1:=heCoh β cn;rwa[df I aL β cn]at h1
 have k8:Qq F bi (bZ M (bf bi Q)):=⟨fun z hz=>by
  obtain⟨I,aF,v,_,rfl⟩:=kf z hz;obtain⟨jB,hC,ht⟩:=fa I aF;have hT:O I (Y F I)∈F:=by
   classical have hx:∃c,O I c∈F:=⟨jB,hC⟩
   unfold Y;rw[W0 hx];exact Q2 hx
  have ku:v=Y F I:=(ht v hz).trans (ht _ hT).symm;rcases hE I aF with⟨jX,jY,_⟩
  exact⟨I,aF,v,ku.symm▸ju ⟨jX,fun w hw=>by
   obtain⟨ξ,er,k,hk,rfl⟩:=jY.1 w hw;exact js ⟨ξ,Xq.isTransitive bo I aF er,k,hk,rfl⟩⟩,rfl⟩,fa⟩
 refine⟨F,km,k8,fun I aF=>?_,fun I aF β cn jE=>?_⟩
 · rcases hE I aF with⟨_,a,b,c,_⟩;exact⟨a,b,c⟩
 · rcases(dd (bq bo aF) (bq bo cn)).mp jE with
    rfl|hlt
   · exact WG.subset fun _ h=>h.2 rfl
   · exact(hE β cn).2.2.2.2 I hlt
private lemma ZM.au{W:Set Z.{u}}(g:ZM W) {I:Z.{u}}(i:I∈W)(a:I⊆a9 W)(j:¬QC W I)
 (l:Z.{u})(f:l∈a9 W):∃k∈I,l∈k:=by
 by_contra h;have d:I⊆bD l:=fun k e=>by
  rcases cA (g.c.mp (a e)).2.1 (g.c.mp f).2.1 with
   hlt|rfl|hgt
  · exact Y0 (Q9 hlt)
  · exact(c3.mpr (Q8 rfl))
  · exact Q7 (h ⟨k,e,hgt⟩)
 have b:=g.B f;exact j (g.H i d (g.c.mp b).2.2)
private lemma ZM.aI{W:Set Z.{u}}(o:ZM W) {I ci:Z.{u}}(d2:I∈W)(bi:I⊆a9 W)(hn:¬QC W I)
 (a1:ci∈W)(aJ:Qq ci I (a9 W)) :
 ∃I'∈W,I'⊆I∧¬QC W I'∧∀γ∈I',∀δ∈I',γ∈δ→Y ci γ∈δ:=by
 let aj:=a9 W;have w:=o.j;have q:=o.n;let V:=fun β:Z.{u}=>K (fun x=>∃δ∈I,β∈δ∧(∀η∈δ,η∈I→β∉η)∧x∈δ) aj
 have ei:∀β∈aj,V β∈I∧β∈V β:=fun β hf=>by
  obtain⟨ha,cy,e0⟩:=o.au d2 bi hn β hf;obtain⟨δ,_,⟨a0,c2⟩,bm⟩:=fq (P:=fun d=>d∈I∧β∈d)
   (o.c.mp (bi cy)).2.1 ⟨cy,e0⟩
  have ez:V β=δ:=by
   ext x;simp only[V,Qs];refine⟨fun⟨_,δ',el,hβ',hmin',hx⟩=>?_,
    fun hx=>⟨Xq.isTransitive q δ (bi a0) hx,δ,a0,c2,fun η hb f1 fa=>bm η hb ⟨f1,fa⟩,hx⟩⟩
   have gu:δ'=δ:=by
    rcases cA (o.c.mp (bi el)).2.1 (o.c.mp (bi a0)).2.1 with h|h|h
    · exact Q7 (bm δ' h ⟨el,hβ'⟩)
    · exact h
    · exact Q7 (hmin' δ h a0 c2)
   exact gu▸hx
  rw[ez];exact⟨a0,c2⟩
 let f:=fun t:Z.{u}=>K (fun z=>∃i γ:Z.{u},O i γ∈t∧(z∈γ∨∃b,O γ b∈ci∧z∈b)) aj
 let eb:=fun t:Z.{u}=>V (f t);have er:∀t∈W,f t∈W:=fun t cu=>o.e w ![t,ci] (V2 cu a1)
  (aU (aU (aT (aY o 3 1 0) (b7 (aZ 2 0) (aU (aT (aY o 5 1 0) (aZ 3 0)))))))
  fun _ _=>⟨fun⟨i,γ,h1,h2⟩=>by
   rcases o.a (o.T cu h1)with⟨g,cm⟩;exact⟨i,g,γ,cm,h1,h2.imp_right fun⟨b,hb1,hb2⟩=>
    ⟨b,(o.a (o.T a1 hb1)).2,hb1,hb2⟩⟩,
   fun⟨i,_,γ,_,h1,h2⟩=>⟨i,γ,h1,h2.imp_right fun⟨b,_,hb1,hb2⟩=>⟨b,hb1,hb2⟩⟩⟩
 have e1:∀t∈W,eb t∈W:=fun t cu=>o.e w ![I,f t] (V2 d2 (er t cu)) (bp o 1 (aT (aZ 3 0)
  (aT (bT o 0 (bE (aZ 0 3) (bM (aZ 4 0)))) (aZ 1 0))))
  fun _ _=>Yu
 obtain⟨F,eR,_,ch,fs⟩:=o.aq w q ![aj,I,ci] (V3 w d2 a1) eb e1 (aU (aT (bl (bQ (aZ 0 1) (aT (aZ 0 4)
  (aU (aU (aT (aY o 4 1 0) (b7 (aZ 2 0) (aU (aT (aY o 9 1 0) (aZ 3 0))))))))))
  (bl (bQ (aZ 0 3) (aT (aZ 0 4) (bp o 5 (aT (aZ 2 0) (aT (bT o 0 (bE (aZ 0 7) (bM (aZ 3 0))))
   (aZ 1 0)))))))))
  fun t cu y ev=>by
   have _hbo_eq:∀bo∈W,(∀z∈W,z∈bo↔z∈aj∧∃i∈W,∃γ∈W,O i γ∈t∧(z∈γ∨∃b∈W,O γ b∈ci∧z∈b))↔bo=f t:=fun bo df=>
    ⟨fun h=>Qx fun z=>⟨fun hz=>by
     rcases(h z (o.T df hz)).mp hz with⟨bj,i,_,γ,_,h1,h2⟩;exact Xi ⟨bj,i,γ,h1,
      h2.imp_right fun⟨b,_,hb1,hb2⟩=>⟨b,hb1,hb2⟩⟩,
     fun hz=>by
      rcases Xh hz with⟨bj,i,γ,h1,h2⟩;rcases o.a (o.T cu h1)with⟨g,cm⟩
      exact(h z (o.T w bj)).mpr ⟨bj,i,g,γ,cm,h1,h2.imp_right fun⟨b,hb1,hb2⟩=>
       ⟨b,(o.a (o.T a1 hb1)).2,hb1,hb2⟩⟩⟩,
     fun hbo z _=>by
      subst hbo;exact⟨fun hz=>by
       rcases Xh hz with⟨bj,i,γ,h1,h2⟩;rcases o.a (o.T cu h1)with⟨g,cm⟩
       exact⟨bj,i,g,γ,cm,h1,h2.imp_right fun⟨b,hb1,hb2⟩=>⟨b,(o.a (o.T a1 hb1)).2,hb1,hb2⟩⟩,
       fun⟨bj,i,_,γ,_,h1,h2⟩=>Xi ⟨bj,i,γ,h1,h2.imp_right fun⟨b,_,hb1,hb2⟩=>⟨b,hb1,hb2⟩⟩⟩⟩
   exact⟨fun⟨bo,df,h1,h2⟩=>by
    have he:bo=f t:=Qx fun z=>⟨fun ej=>by
     rcases(h1 z (o.T df ej)).mp ej with⟨bj,i,_,γ,_,hp,ho⟩
     exact Xi ⟨bj,i,γ,hp,ho.imp_right fun⟨b,_,hb1,hb2⟩=>⟨b,hb1,hb2⟩⟩,
     fun ej=>by
      rcases Xh ej with⟨bj,i,γ,hp,ho⟩;rcases o.a (o.T cu hp)with⟨g,cm⟩
      exact(h1 z (o.T w bj)).mpr ⟨bj,i,g,γ,cm,hp,ho.imp_right fun⟨b,hb1,hb2⟩=>
       ⟨b,(o.a (o.T a1 hb1)).2,hb1,hb2⟩⟩⟩
    subst he;exact Qx fun z=>⟨fun c1=>by
     rcases(h2 z (o.T ev c1)).mp c1 with⟨hA,δ,a0,d1,bm,dv⟩;exact Xi ⟨hA,δ,a0,d1,bm,dv⟩,
     fun hz=>by rcases Xh hz with⟨hA,δ,a0,d1,bm,dv⟩;exact(h2 z (o.T w hA)).mpr ⟨hA,δ,a0,d1,bm,dv⟩⟩,
    fun hy=>by
     have g2:y=eb t:=hy;refine⟨f t,er t cu,fun z _=>⟨fun ej=>?_,fun⟨bj,i,_,γ,_,hp,ho⟩=>?_⟩,
      fun z _=>⟨fun hz=>?_,fun⟨hA,δ,a0,d1,bm,dv⟩=>?_⟩⟩
     · rcases Xh (show z∈f t from ej)with⟨bj,i,γ,hp,ho⟩;rcases o.a (o.T cu hp)with⟨g,cm⟩
       exact⟨bj,i,g,γ,cm,hp,ho.imp_right fun⟨b,hb1,hb2⟩=>⟨b,(o.a (o.T a1 hb1)).2,hb1,hb2⟩⟩
     · exact(show z∈f t from Xi ⟨bj,i,γ,hp,ho.imp_right fun⟨b,_,hb1,hb2⟩=>⟨b,hb1,hb2⟩⟩)
     · rcases Xh (g2▸(show z∈y from hz))with⟨hA,δ,a0,d1,bm,dv⟩;exact⟨hA,δ,a0,d1,bm,dv⟩
     · exact g2.symm▸(show z∈eb t from Xi ⟨hA,δ,a0,d1,bm,dv⟩)⟩
 have k:∀α∈aj,O α (Y F α)∈F:=fun α av=>by
  classical obtain⟨v,hv,_⟩:=ch α av;have hx:∃c,O α c∈F:=⟨v,hv⟩
  unfold Y;rw[W0 hx];exact Q2 hx
 have aL:∀α,α∈aj→Y F α∈I∧∀i∈α,Y F i∈Y F α∧Y ci (Y F i)∈Y F α:=fun e4=>Qf.induction
  (C:=fun α=>α∈aj→Y F α∈I∧∀i∈α,Y F i∈Y F α∧Y ci (Y F i)∈Y F α)
  e4 fun α ih av=>by
  have en:=(o.c.mp av).1;have hq:=(o.c.mp av).2.1;let aF:=fun i:Z.{u}=>Y F i∪Y ci (Y F i)
  have ai:∀i∈α,aF i∈aj:=fun i ab=>by
   have g:=Xq.isTransitive q α av ab;have ee:=bi (ih i ab g).1;have ep:=aX aJ (ih i ab g).1
   rcases cA (o.c.mp ee).2.1 (o.c.mp ep).2.1 with h|h|h
   · have he:aF i=Y ci (Y F i):=Qx fun z=>
      ⟨fun hz=>(Xk hz).elim (fun h1=>(o.c.mp ep).2.1.isTransitive _ h h1) id,fun hz=>Xl (Q9 hz)⟩
     exact he.symm▸ep
   · have he:aF i=Y F i:=Qx fun z=>by dsimp only[aF];rw[←h];simp
     exact he.symm▸ee
   · have he:aF i=Y F i:=Qx fun z=>
      ⟨fun hz=>(Xk hz).elim id (fun h1=>(o.c.mp ee).2.1.isTransitive _ h h1),fun hz=>Xl (Q8 hz)⟩
     exact he.symm▸ee
  have cx:f (be F α)=(bt aF α).sUnion:=by
   ext z;simp only[f,Qs,bJ,Qg,a8];constructor
   · rintro⟨_,i,γ,⟨e8,hr,fR,_,hp⟩,hz⟩;have a2:i∈α:=(Xj hp).1▸fR;have g:=Xq.isTransitive q α av a2
     have hγeq:γ=Y F i:=(ch i g).unique e8 (k i g);subst hγeq;refine⟨aF i,⟨i,a2,rfl⟩,Xl ?_⟩
     exact hz.imp_right fun⟨b,hb1,hb2⟩=>((a4 aJ (ih i a2 g).1).mp hb1)▸hb2
   · rintro⟨_,⟨i,a2,rfl⟩,hz⟩;have g:=Xq.isTransitive q α av a2;have cn:=(ih i a2 g).1
     refine⟨Xq.isTransitive q _ (ai i a2) hz,i,Y F i,⟨k i g,i,a2,_,rfl⟩,?_⟩
     exact(Xk hz).imp_right fun h=>⟨_,a6 aJ cn,h⟩
  have cv:f (be F α)∈aj:=by
   have gF:=er _ (o.p eR en);have e2:bt aF α∈W:=o.l en ![F,ci] (V2 eR a1)
    aF (fun i ab=>(o.c.mp (ai i ab)).1)
    (aU (aU (aT (aY o 4 2 1) (aT (aY o 5 1 0) (bl (bQ (aZ 0 4) (b7 (aZ 0 2) (aZ 0 1))))))))
    fun i ab y ev=>by
     have g:=Xq.isTransitive q α av ab;have cn:=(ih i ab g).1;exact⟨fun⟨g1,_,b1,_,h1,h2,hall⟩=>by
      have hg1:=(ch i g).unique h1 (k i g);subst hg1;have hb1:=jG aJ cn h2;subst hb1
      exact Qx fun z=>⟨fun c1=>Xl ((hall z (o.T ev c1)).mp c1),
       fun hz=>(hall z (o.t _ (o.c.mp (ai i ab)).1 z hz)).mpr (Xk hz)⟩,
      fun hy=>by
       subst hy;exact⟨Y F i,o.T d2 cn,Y ci (Y F i),o.T w (aX aJ cn),k i g,a6 aJ cn,
        fun _ _=>⟨fun h=>Xk h,fun h=>Xl h⟩⟩⟩
   have gs:QC W (bt aF α):=by
    rcases(o.c.mp av).2.2 with he|⟨s,hi,hk,hj⟩
    · exact Q8 (Qx fun z=>⟨fun hz=>by
       obtain⟨_,h,_⟩:=jr hz;exact Q7 (Qe _ (he▸h)),
       fun hz=>(Qe _ hz).elim⟩)
    · have f2:aV α aF∈W:=o.m en ![F,ci] (V2 eR a1) aF (fun i ab=>(o.c.mp (ai i ab)).1)
       (aU (aU (aT (aY o 4 2 1) (aT (aY o 5 1 0) (bl (bQ (aZ 0 4) (b7 (aZ 0 2) (aZ 0 1))))))))
       fun i ab y ev=>by
        have g:=Xq.isTransitive q α av ab;have cn:=(ih i ab g).1;exact⟨fun⟨g1,_,b1,_,h1,h2,hall⟩=>by
         have hg1:=(ch i g).unique h1 (k i g);subst hg1;have hb1:=jG aJ cn h2;subst hb1
         exact Qx fun z=>⟨fun c1=>Xl ((hall z (o.T ev c1)).mp c1),
          fun hz=>(hall z (o.t _ (o.c.mp (ai i ab)).1 z hz)).mpr (Xk hz)⟩,
         fun hy=>by
          subst hy;exact⟨_,o.T d2 cn,_,o.T w (aX aJ cn),k i g,a6 aJ cn,
           fun _ _=>⟨fun h=>Xk h,fun h=>Xl h⟩⟩⟩
      exact o.E (Q9 ⟨s,hi,hk,hj⟩) f2 (bA fun i ab=>jq ⟨i,ab,rfl⟩) fun y hy=>by
       obtain⟨i,ab,rfl⟩:=jr hy;exact⟨i,ab,jo ⟨i,ab,rfl⟩⟩
   let _:=gF;rw[cx];exact o.ae e2
    (fun y hy=>by obtain⟨i,ab,rfl⟩:=jr hy;exact ai i ab) gs
  have ew:=ei _ cv;have hl:Y F α=V (f (be F α)):=fs α av;rw[←hl]at ew;refine⟨ew.1,fun i ab=>?_⟩
  have g:=Xq.isTransitive q α av ab;have cn:=(ih i ab g).1;have hm:=(o.c.mp (bi ew.1)).2.1
  have gv:=(o.c.mp cv).2.1;have fn:Y F i⊆f (be F α):=fun z hz=>by
   rw[cx];exact Xn ⟨aF i,jq ⟨i,ab,rfl⟩,Xl (Q8 hz)⟩
  have fb:Y ci (Y F i)⊆f (be F α):=fun z hz=>by rw[cx];exact Xn ⟨aF i,jq ⟨i,ab,rfl⟩,Xl (Q9 hz)⟩
  have ea:∀{u:Z.{u}},u.IsOrdinal→u⊆f (be F α)→u∈Y F α:=fun hh hg=>by
   rcases(dd hh gv).mp hg with rfl|e3
   · exact ew.2
   · exact Xq.isTransitive hm _ ew.2 e3
  exact⟨ea (o.c.mp (bi cn)).2.1 fn,ea (o.c.mp (aX aJ cn)).2.1 fb⟩
 let I':=K (fun γ=>∃α∈aj,O α γ∈F) I;have gR:I'∈W:=o.e d2 ![aj,F] (V2 w eR)
  (bp o 1 (aY o 3 0 1)) fun _ _=>Yu
 have fE:Qq (aV aj (Y F)) aj I':=bA fun α av=>Xi ⟨(aL α av).1,α,av,k α av⟩
 have fv:aV aj (Y F)∈W:=o.m w ![F] (V1 eR) (Y F) (fun α av=>o.T d2 (aL α av).1) (aY o 2 0 1)
  fun α av y _=>⟨fun h=>(ch α av).unique h (k α av),fun hy=>hy.symm▸k α av⟩
 have g0:¬QC W I':=fun hC=>o.af (o.L w hC fv fE fun b2 cs bn cp ez=>by
  rw[bw cs,bw cp]at ez;rcases cA (bq q cs) (bq q cp)with h|h|h
  · exact YX (ez▸((aL bn cp).2 b2 h).1) (Qr _)
  · exact h
  · exact YX (ez.symm▸((aL b2 cs).2 bn h).1) (Qr _))
 refine⟨I',gR,fun _ h=>(Xh h).1,g0,fun γ hd δ hc e3=>?_⟩;obtain⟨b2,cs,eh⟩:=(Xh hd).2
 obtain⟨bn,cp,eg⟩:=(Xh hc).2;have hγeq:=(ch b2 cs).unique eh (k b2 cs);subst hγeq
 have hδeq:=(ch bn cp).unique eg (k bn cp);subst hδeq;rcases cA (bq q cs) (bq q cp)with h|rfl|h
 · exact((aL bn cp).2 b2 h).2
 · exact YX e3 (Qr _)
 · exact YX ((aL b2 cs).2 bn h).1 (Qh e3)
private noncomputable def cT(s:Z.{u}):ℕ:=@dite _ ({x:Z.{u}|x∈s}.Finite) (Q0 _)
 (fun h=>h.toFinset.card) (fun _=>0)
private lemma eE{s:Z.{u}}(h:{x:Z.{u}|x∈s}.Finite) :cT s=h.toFinset.card:=by
 classical change dite _ _ _=_;exact W0 h
private lemma gz{s:Z.{u}}(h:{x:Z.{u}|x∈s}.Finite) :cT s=0↔s=∅:=by
 rw[eE h,Finset.card_eq_zero,Finset.ext_iff]
 exact⟨fun c=>Qx fun x=>⟨fun a=>Q7 (Finset.notMem_empty x ((c x).mp (h.mem_toFinset.mpr a))),
  fun a=>(Qe x a).elim⟩,
  fun b x=>by simp[b]⟩
private lemma hY{s a:Z.{u}}(h:{x:Z.{u}|x∈s}.Finite) (e:a∈s):cT (s\{a})+1=cT s:=by
 have c:{x:Z.{u}|x∈s\{a}}.Finite:=h.subset fun _ d=>(Y3 d).1;rw[eE h,eE c]
 have b:c.toFinset=@Finset.erase _ (Q5 _) h.toFinset a:=by
  ext x;rw[c.mem_toFinset,@Finset.mem_erase _ (Q5 _),h.mem_toFinset];simp[and_comm]
 rw[b];exact @Finset.card_erase_add_one Z.{u} h.toFinset a (Q5 _) (h.mem_toFinset.mpr e)
private lemma ZM.aH{W:Set Z.{u}}(w:ZM W) :∀(k:ℕ){I F:Z.{u}},I∈W→I⊆a9 W→¬QC W I→
 F∈W→Qq F I (cP (a9 W))→
 (∀V∈I,cT (Y F V)=k)→
 ∃R∈cP (a9 W),∃I'∈W,I'⊆I∧¬QC W I'∧(∀V∈I',R⊆Y F V)∧(∀V∈I',∀L∈I',V≠L→Y F V∩Y F L=R):=by
 let el:=a9 W;have bn:=w.j;have eR:=w.n;have aj:=(w.F bn).1;intro k;induction k with
 | zero=>
  intro I F bj _ f1 _ p cp;have ez:∀V∈I,Y F V=∅:=fun V o=>(gz (jJ (aX p o)).2).mp (cp V o)
  refine⟨∅,bS.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h⟩,
   I,bj,fun _ h=>h,f1,fun _ _ _ h=>(Qe _ h).elim,
   fun V o _ _ _=>by ext x;simp[ez V o]⟩
 | succ k ih=>
  intro I F bj aF f1 cu p cp;by_cases hj:∃x∈el,¬QC W (K (fun V=>x∈Y F V) I)
  ·
   rcases hj with⟨x,cv,e0⟩;have hh:=w.T bn cv;let en:=K (fun V=>x∈Y F V) I
   have cx:en∈W:=w.e bj ![x,F] (V2 hh cu) (aU (aT (aY w 3 1 0) (aZ 2 0)))
    fun V o=>⟨fun h=>⟨Y F V,w.T aj (aX p o),a6 p o,h⟩,fun⟨s,_,h1,h2⟩=>(jG p o h1)▸h2⟩
   let g:=fun V:Z.{u}=>Y F V\{x};have e3:∀V∈en,g V∈cP el:=fun V o=>by
    rcases jJ (aX p (Xh o).1)with⟨hs,hf⟩;exact bS.mpr ⟨fun z hz=>hs (Y3 hz).1,
     hf.subset fun z hz=>(Y3 hz).1⟩
   have e1:aV en g∈W:=w.m cx ![x,F] (V2 hh cu) g (fun V o=>w.T aj (e3 V o)) (aU (aT (aY w 4 1 0)
    (bl (bQ (aZ 0 3) (aT (aZ 0 1) (bM (cJ 0 4)))))))
    fun V o y ep=>by
     have b2:=(Xh o).1;exact⟨fun⟨s,_,hs,hall⟩=>by
      have hse:=jG p b2 hs;subst hse;exact Qx fun z=>⟨fun hb=>by
       rcases(hall z (w.T ep hb)).mp hb with⟨h1,h2⟩;exact Y2 ⟨h1,Q1.not.mpr h2⟩,
       fun hz=>by
        rcases Y3 hz with⟨h1,h2⟩;exact(hall z (w.t _ (w.T aj (aX p b2)) z h1)).mpr
         ⟨h1,Q1.not.mp h2⟩⟩,
      fun hy=>by
       subst hy;exact⟨Y F V,w.T aj (aX p b2),a6 p b2,fun z _=>
        ⟨fun hz=>⟨(Y3 hz).1,Q1.not.mp (Y3 hz).2⟩,fun⟨h1,h2⟩=>Y2 ⟨h1,Q1.not.mpr h2⟩⟩⟩⟩
   obtain⟨ha,fE,I',ei,q,ej,df,cm⟩:=ih cx (fun V o=>aF (Xh o).1) e0 e1 (bA e3) (fun V o=>by
    rw[bw o];rcases Xh o with⟨b2,gs⟩;have h1:=hY (jJ (aX p b2)).2 gs
    rw[cp V b2]at h1;exact Nat.succ.inj h1)
   rcases jJ fE with⟨cn,dv⟩;refine⟨YW x ha,bS.mpr
    ⟨fun z hz=>(Y1 hz).elim (fun e=>e.symm▸cv) (fun h1=>cn h1),((dv.insert x).subset fun _ h=>Y1
     h)⟩,
    I',ei,fun V o=>(Xh (q o)).1,ej,
    fun V o z hz=>?_,fun V o L ab a0=>?_⟩
   · rcases Y1 hz with rfl|fR
     · exact(Xh (q o)).2
     · have h1:=df V o fR;rw[bw (q o)]at h1;exact(Y3 h1).1
   · have hd:=cm V o L ab a0;rw[bw (q o),bw (q ab)]at hd;ext z;rw[Qm,Qn];by_cases hzx:z=x
     · subst hzx;exact⟨fun _=>Q8 rfl,fun _=>⟨(Xh (q o)).2,(Xh (q ab)).2⟩⟩
     · refine⟨fun⟨h1,h2⟩=>Q9 (hd▸Qm.mpr ⟨Y2 ⟨h1,Q1.not.mpr hzx⟩,Y2 ⟨h2,Q1.not.mpr hzx⟩⟩),fun h=>?_⟩
       have fR:=h.resolve_left hzx;have hk:=Qm.mp (hd.symm▸fR);exact⟨(Y3 hk.1).1,(Y3 hk.2).1⟩
  ·
   let bm:=fun V:Z.{u}=>bD (K (fun L=>Y F V∩Y F L≠∅) I).sUnion;have bo:∀V∈I,bm V∈el:=fun V o=>by
    let S:=K (fun L=>Y F V∩Y F L≠∅) I;let a1:=Y F V;have av:=w.T aj (aX p o)
    rcases jJ (aX p o)with⟨c2,b1⟩;let a2:=fun x:Z.{u}=>K (fun L=>x∈Y F L) I
    have ea:∀x∈a1,a2 x∈W:=fun x hx=>w.e bj ![x,F] (V2 (w.T av hx) cu)
     (aU (aT (aY w 3 1 0) (aZ 2 0)))
     fun L ab=>⟨fun h=>⟨Y F L,w.T aj (aX p ab),a6 p ab,h⟩,fun⟨s,_,h1,h2⟩=>(jG p ab h1)▸h2⟩
    have fs:∀x∈a1,QC W (a2 x):=fun x hx=>Q4 fun hp=>hj ⟨x,c2 hx,hp⟩;have g2:S=(bt a2 a1).sUnion:=by
     ext L;change L∈K _ I↔L∈(bt a2 a1).sUnion;rw[Qs,Qg];constructor
     · rintro⟨a,a0⟩;obtain⟨x,hx⟩:=d0 a0;rcases Qm.mp hx with⟨aJ,ai⟩;exact⟨_,jq ⟨x,aJ,rfl⟩,Xi ⟨a,ai⟩⟩
     · rintro⟨_,hm,f2⟩;obtain⟨x,aJ,rfl⟩:=jr hm;rcases Xh f2 with⟨a,ai⟩
       exact⟨a,fun he=>Qe x (he▸Qm.mpr ⟨aJ,ai⟩)⟩
    have fb:QC W a1:=by
     have hc:=(w.F av).2;by_cases he:a1=∅
     · exact Q8 he
     · obtain⟨eb,d1⟩:=d0 he;let l:=b1.toFinset.toList;let fn:=fun nv:Z.{u}=>
        @dite _ (bK nv<l.length) (Q0 _) (fun h=>l.get ⟨bK nv,h⟩) (fun _=>eb)
       have d2:∀nv∈Q,fn nv∈a1:=fun nv _=>by
        classical dsimp only[fn];split_ifs with h
        · exact b1.mem_toFinset.mp (Wl.mp (X6 l ⟨bK nv,h⟩))
        · exact d1
       let cy:=aV (aS l.length) fn;have c1:{z:Z.{u}|z∈cy}.Finite:=
        (((WP l.length).finite_toSet.image (fun i=>O (aS i) (fn (aS i)))).subset fun z hz=>by
         obtain⟨nv,bi,rfl⟩:=jp hz;obtain⟨i,hi,rfl⟩:=jC bi;exact⟨i,WU.mpr (WR.mpr hi),rfl⟩)
       have ew:cy∈W:=w.I (fun z hz=>by
        obtain⟨nv,bi,rfl⟩:=jp hz;exact w.f (w.T (w.i l.length) bi)
         (w.T av (d2 nv (Xq.isTransitive dH _ (bc l.length) bi)))) c1
       let ee:=bf (Q\aS l.length) {eb};have ev:ee∈W:=w.d (w.N w.b (w.i l.length)) (w.x (w.T av d1))
       have g1:aV Q fn=cy∪ee:=by
        ext z;simp only[cy,ee,Qu,a3,a5,Qd,Q1];constructor
        · rintro⟨nv,bi,rfl⟩;obtain⟨i,rfl⟩:=(bL _).mp bi;by_cases hi:i<l.length
          · exact Q8 ⟨_,bH.mpr hi,rfl⟩
          · refine Q9 ⟨_,⟨bi,fun h=>hi (bH.mp h)⟩,eb,rfl,?_⟩
            classical dsimp only[fn];rw[W1 (by rwa[cI])]
        · rintro(⟨nv,bi,rfl⟩|⟨nv,⟨bi,ho⟩,_,rfl,rfl⟩)
          · exact⟨nv,Xq.isTransitive dH _ (bc l.length) bi,rfl⟩
          · refine⟨nv,bi,?_⟩
            obtain⟨i,rfl⟩:=(bL _).mp bi;have hge:¬i<l.length:=fun h=>ho (bH.mpr h)
            classical dsimp only[fn];rw[W1 (by rwa[cI])]
       let _:=hc;refine Q9 ⟨aV Q fn,g1.symm▸w.s ew ev,bA d2,fun y hy=>?_⟩
       have hl:y∈l:=Wl.mpr (b1.mem_toFinset.mpr hy);obtain⟨⟨i,hi⟩,rfl⟩:=X7.mp hl
       refine⟨aS i,bc i,jo ⟨_,bc i,?_⟩⟩
       classical dsimp only[fn]
       have hr:bK (aS i)<l.length:=by rwa[cI]
       rw[W0 hr];exact W4 (O _) (W4 l.get (Wx (cI i)).symm)
    have hv:S∈W:=w.e bj ![a1,F] (V2 av cu) (aU (aT (aY w 3 1 0) (bp w 2 (aZ 0 1))))
     fun L ab=>⟨fun a0=>by
      obtain⟨x,hx⟩:=d0 a0;rcases Qm.mp hx with⟨aJ,ai⟩;exact⟨Y F L,w.T aj (aX p ab),a6 p ab,x,aJ,ai⟩,
      fun⟨s,_,hs,x,aJ,ai⟩=>by
       have hse:s=Y F L:=jG p ab hs;rw[hse]at ai;exact fun he=>Qe x (he▸Qm.mpr ⟨aJ,ai⟩)⟩
    have hw:QC W S:=by
     have gR:bt a2 a1∈W:=w.l av ![I,F] (V2 bj cu) a2 ea (bl (bQ (aZ 0 2) (aT (aZ 0 3)
      (aU (aT (aY w 5 1 0) (aZ 2 0))))))
      fun x hx y ep=>⟨fun h=>Qx fun L=>⟨fun ci=>by
       rcases(h L (w.T ep ci)).mp ci with⟨a,s,_,hs,aL⟩
       exact Xi ⟨a,(by have hse:s=Y F L:=jG p a hs;rwa[←hse])⟩,
       fun ab=>by
        rcases Xh ab with⟨a,aL⟩;exact(h L (w.T bj a)).mpr ⟨a,Y F L,w.T aj (aX p a),a6 p a,aL⟩⟩,
       fun hy L _=>by
        have er:y=a2 x:=hy;refine⟨fun ab=>?_,fun⟨a,s,_,hs,aL⟩=>?_⟩
        · rcases Xh (er▸(show L∈y from ab))with⟨a,aL⟩;exact⟨a,_,w.T aj (aX p a),a6 p a,aL⟩
        · have hse:s=Y F L:=jG p a hs;exact er.symm▸(show L∈a2 x from Xi ⟨a,hse▸aL⟩)⟩
     have gF:aV a1 a2∈W:=w.m av ![I,F] (V2 bj cu) a2 ea (bl (bQ (aZ 0 2) (aT (aZ 0 3)
      (aU (aT (aY w 5 1 0) (aZ 2 0))))))
      fun x _ y ep=>⟨fun h=>Qx fun L=>⟨fun ci=>by
       rcases(h L (w.T ep ci)).mp ci with⟨a,s,_,hs,aL⟩
       exact Xi ⟨a,(by have hse:s=Y F L:=jG p a hs;rwa[←hse])⟩,
       fun ab=>by
        rcases Xh ab with⟨a,aL⟩;exact(h L (w.T bj a)).mpr ⟨a,Y F L,w.T aj (aX p a),a6 p a,aL⟩⟩,
       fun hy L _=>by
        have er:y=a2 x:=hy;refine⟨fun ab=>?_,fun⟨a,s,_,hs,aL⟩=>?_⟩
        · rcases Xh (er▸(show L∈y from ab))with⟨a,aL⟩;exact⟨a,_,w.T aj (aX p a),a6 p a,aL⟩
        · have hse:s=Y F L:=jG p a hs;exact er.symm▸(show L∈a2 x from Xi ⟨a,hse▸aL⟩)⟩
     have g0:QC W (bt a2 a1):=w.E fb gF (bA fun x hx=>jq ⟨x,hx,rfl⟩) fun y hy=>by
      obtain⟨x,hx,rfl⟩:=jr hy;exact⟨x,hx,jo ⟨x,hx,rfl⟩⟩
     rw[g2];exact w.P gR g0 fun y hy=>by obtain⟨x,hx,rfl⟩:=jr hy;exact fs x hx
    exact w.B (w.ae hv (fun L ab=>aF (Xh ab).1) hw)
   have fv:aV I bm∈W:=w.m bj ![I,F] (V2 bj cu) bm (fun V o=>w.T bn (bo V o))
    (aU (aU (aT (aY w 5 2 1) (aT (bl (bQ (aZ 0 1) (bp w 5 (aT (aZ 1 0)
     (aU (aT (aY w 8 1 0) (bp w 4 (aZ 0 1))))))))
     (eX w 3 0)))))
    fun V o y _=>by
     let S:=K (fun L=>Y F V∩Y F L≠∅) I;have e2:S.sUnion∈W:=
      w.T bn (Xq.isTransitive eR _ (bo V o) ((c3.mpr (Q8 rfl))))
     exact⟨fun⟨a1,_,u,huW,hfγ,hu,hy⟩=>by
      have hfe:a1=Y F V:=jG p o hfγ;subst hfe;have gu:u=S.sUnion:=Qx fun z=>⟨fun hg=>by
       obtain⟨L,a,cs,s,_,hs,x,aJ,ai⟩:=(hu z (w.T huW hg)).mp hg;have hse:s=Y F L:=jG p a hs
       have eh:x∈Y F L:=hse▸(show x∈s from ai);clear ai;have ai:=eh
       exact Xn ⟨L,Xi ⟨a,fun he=>Qe x (he▸Qm.mpr ⟨aJ,ai⟩)⟩,cs⟩,
       fun hz=>by
        obtain⟨L,eg,cs⟩:=Qg.mp hz;rcases Xh eg with⟨a,a0⟩;obtain⟨x,hx⟩:=d0 a0
        rcases Qm.mp hx with⟨aJ,ai⟩;exact(hu z (w.T e2 hz)).mpr ⟨L,a,cs,Y F L,w.T aj (aX p a),
         a6 p a,x,aJ,ai⟩⟩
      exact hy.trans (W4 bD gu),
      fun hy=>by
       subst hy;refine⟨Y F V,w.T aj (aX p o),U S,e2,a6 p o,fun z _=>⟨fun hz=>?_,fun h=>?_⟩,rfl⟩
       · obtain⟨L,eg,cs⟩:=Qg.mp hz;rcases Xh eg with⟨a,a0⟩;obtain⟨x,hx⟩:=d0 a0
         rcases Qm.mp hx with⟨aJ,ai⟩;exact⟨L,a,cs,Y F L,w.T aj (aX p a),a6 p a,x,aJ,ai⟩
       · obtain⟨L,a,cs,s,_,hs,x,aJ,ai⟩:=h;have hse:s=Y F L:=jG p a hs
         have eh:x∈Y F L:=hse▸(show x∈s from ai);clear ai;have ai:=eh
         exact Xn ⟨L,Xi ⟨a,fun he=>Qe x (he▸Qm.mpr ⟨aJ,ai⟩)⟩,cs⟩⟩
   obtain⟨I',ei,q,ej,fa⟩:=w.aI bj aF f1 fv (bA bo);have ch:∀V∈I',∀L∈I',V∈L→Y F V∩Y F L=∅:=by
    intro V o L ab hq;by_contra a0;have h1:=fa V o L ab hq;rw[bw (q o)]at h1
    have e8:L∈K (fun d=>Y F V∩Y F d≠∅) I:=Xi ⟨q ab,a0⟩
    have gv:L⊆(K (fun d=>Y F V∩Y F d≠∅) I).sUnion:=fun z hz=>Xn ⟨L,e8,hz⟩;have e4:L∈bm V:=by
     have ht:=(w.c.mp (aF (q ab))).2.1;have hn:=fx (S:=K (fun d=>Y F V∩Y F d≠∅) I) fun d hd=>
      (w.c.mp (aF (Xh hd).1)).2.1
     exact Y0 ((dd ht hn).mp gv)
    exact Qh h1 e4
   refine⟨∅,bS.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h⟩,
    I',ei,q,ej,fun _ _ _ h=>(Qe _ h).elim,
    fun V o L ab a0=>?_⟩
   rcases cA (w.c.mp (aF (q o))).2.1 (w.c.mp (aF (q ab))).2.1 with h|h|h
   · exact ch V o L ab h
   · exact YX h a0
   · have hd:=ch L ab V o h;ext z;rw[Qm,and_comm,←Qm,hd]
private lemma gZ{W:Set Z.{u}}(i:ZM W) {I:Z.{u}}(ai:I∈W)(k:I⊆a9 W)(aj:¬QC W I)
 (f:Finset Z.{u})(o:∀b∈f,b∈a9 W) :
 ∃δ∈I,∀b∈f,b∈δ:=by
 have L:{x:Z.{u}|x∈eA f}.Finite:=f.finite_toSet.subset fun _ h=>eH.mp h;have q:=i.j
 have ab:eA f∈W:=i.I (fun x hx=>i.T q (o x (eH.mp hx))) L
 have y:∀(gs:Finset Z.{u}),(∀b∈gs,b∈a9 W)→∃w∈a9 W,∀b∈gs,b∈w:=by
  classical
  intro gs;refine Finset.induction_on gs (fun _=>⟨∅,i.c.mpr ⟨i.g,ek 0,Q8 rfl⟩,
   fun _ h=>Q7 (Finset.notMem_empty _ h)⟩) fun a s _ ih P=>?_
  rcases ih (fun b h=>P b (We h))with⟨w,m,hs⟩;have V:=P a (Wf a s)
  rcases cA (i.c.mp V).2.1 (i.c.mp m).2.1 with h|rfl|h
  · exact⟨bD w,i.B m,fun b d=>Y0 (Q9 ((WT.mp d).elim (fun e=>e▸h) (hs b)))⟩
  · exact⟨bD a,i.B V,fun b d=>(WT.mp d).elim (fun e=>e▸(c3.mpr (Q8 rfl)))
     (fun h'=>Y0 (Q9 (hs b h')))⟩
  · exact⟨bD a,i.B V,fun b d=>(WT.mp d).elim (fun e=>e▸(c3.mpr (Q8 rfl))) (fun h'=>Y0 (Q9
     ((i.c.mp V).2.1.isTransitive w h (hs b h'))))⟩
 let _:=ab;rcases y f o with⟨w,m,l⟩;obtain⟨δ,n,p⟩:=i.au ai k aj w m
 exact⟨δ,n,fun b d=>(i.c.mp (k n)).2.1.isTransitive w p (l b d)⟩
private lemma ZM.aP{W:Set Z.{u}}(L:ZM W) {I:Z.{u}}(df:I∈W)(hJ:I⊆a9 W)(jW:¬QC W I) :
 ∃ab∈W,ab⊆bZ W I∧(∅:Z.{u})∉ab∧(∀γ∈a9 W,K (fun δ=>γ∈δ) I∈ab)∧(∀A∈ab,∀B∈ab,A∩B∈ab)∧
  (∀A∈bZ W I,A∈ab∨(I\A)∈ab):=by
 let e3:=a9 W;have ev:=L.j;let PI:=bZ W I;have e2:=L.q df;let V:=fun γ:Z.{u}=>K (fun δ=>γ∈δ) I
 have ep:∀γ∈e3,V γ∈PI:=fun γ cn=>ju ⟨L.e df ![γ] (V1 (L.T ev cn))
  (aZ 1 0) fun _ _=>Yu,fun _ h=>(Xh h).1⟩
 let aF:=bt V e3;have ew:aF∈W:=L.l ev ![I] (V1 df) V (fun γ cn=>(jv (ep γ cn)).1)
  (bl (bQ (aZ 0 2) (aT (aZ 0 3) (aZ 1 0))))
  fun γ _ y hN=>⟨fun h=>Qx fun δ=>⟨fun gu=>Xi ((h δ (L.T hN gu)).mp gu),
   fun gu=>(h δ (L.T df (Xh gu).1)).mpr (Xh gu)⟩,
   fun hy δ _=>by
    have i1:y=V γ:=hy;exact⟨fun h=>Xh (i1▸(show δ∈y from h)),
     fun⟨a,b⟩=>i1.symm▸(show δ∈V γ from Xi ⟨a,b⟩)⟩⟩
 let eb:=fun G A:Z.{u}=>∀S∈cP G,∃δ∈A,∀B∈S,δ∈B;obtain⟨Γ,d1,d2,w,er,aL,_,hj⟩:=L.al e2
 let o:=fun t:Z.{u}=>aF∪K (fun B=>∃p,O p B∈t) PI;let bm:=fun t:Z.{u}=>
  let p:=K (fun a=>∃b,O a b∈t) Γ;let A:=Y w p
  @dite _ (eb (o t) A) (Q0 _) (fun _=>A) (fun _=>I\A)
 have hg:∀t∈W,o t∈W:=fun t a0=>L.s ew (L.e e2 ![t] (V1 a0) (aU (aY L 2 0 1)) fun _ _=>
  ⟨fun⟨p,h⟩=>⟨p,(L.a (L.T a0 h)).1,h⟩,fun⟨p,_,h⟩=>⟨p,h⟩⟩)
 have hH:∀t∈W,K (fun a=>∃b,O a b∈t) Γ∈W:=fun t a0=>L.e d1 ![t] (V1 a0) (aU (aY L 2 1 0)) fun _ _=>
  ⟨fun⟨b,h⟩=>⟨b,(L.a (L.T a0 h)).2,h⟩,fun⟨b,_,h⟩=>⟨b,h⟩⟩
 have ei:∀t∈W,Y w (K (fun a=>∃b,O a b∈t) Γ)∈W:=fun t _=>by
  classical
  set p:=K (fun a=>∃b,O a b∈t) Γ;by_cases hx:∃c,O p c∈w
  · have hc:O p (Y w p)∈w:=by
     change O p (dite _ _ _)∈w;rw[W0 hx];exact Q2 hx
    exact(L.a (L.T er hc)).2
  · have h0:Y w p=∅:=W1 hx;rw[h0];exact L.g
 have hd:∀t∈W,bm t∈W:=fun t a0=>by
  classical dsimp only[bm];split_ifs
  · exact ei t a0
  · exact L.N df (ei t a0)
 have a2:∀G∈W,∀S,S∈cP G↔S∈W∧(S=∅∨∃nv∈Q,∃f∈W,Qq f nv G∧∀x∈W,x∈S↔∃k∈nv,O k x∈f):=fun G cm S=>by
  constructor
  · intro hS;rcases jJ hS with⟨gR,P⟩;have ea:=L.I (fun x hx=>L.T cm (gR hx)) P;refine⟨ea,?_⟩
    by_cases he:S=∅
    · exact Q8 he
    · refine Q9 ?_
      let l:=P.toFinset.toList;let fn:=fun kv:Z.{u}=>@dite _ (bK kv<l.length) (Q0 _)
       (fun h=>l.get ⟨bK kv,h⟩) (fun _=>∅)
      have fE:∀kv∈aS l.length,fn kv∈G:=fun kv bi=>by
       obtain⟨i,hi,rfl⟩:=jC bi
       classical dsimp only[fn]
       have en:bK (aS i)<l.length:=by rwa[cI]
       rw[W0 en];exact gR (P.mem_toFinset.mp (Wl.mp (X6 l ⟨_,en⟩)))
      have hG:{z:Z.{u}|z∈aV (aS l.length) fn}.Finite:=((WP l.length).finite_toSet.image
       (fun i=>O (aS i) (fn (aS i)))).subset fun z hz=>by
       obtain⟨kv,bi,rfl⟩:=jp hz;obtain⟨i,hi,rfl⟩:=jC bi;exact⟨i,WU.mpr (WR.mpr hi),rfl⟩
      have jS:aV (aS l.length) fn∈W:=L.I (fun z hz=>by
       obtain⟨kv,bi,rfl⟩:=jp hz;exact L.f (L.T (L.i l.length) bi) (L.T cm (fE kv bi))) hG
      refine⟨aS l.length,bc l.length,_,jS,bA fE,fun x _=>⟨fun hx=>?_,fun⟨kv,bi,gv⟩=>?_⟩⟩
      · obtain⟨⟨i,hi⟩,rfl⟩:=X7.mp (Wl.mpr (P.mem_toFinset.mpr hx))
        refine⟨aS i,bH.mpr hi,jo ⟨_,bH.mpr hi,?_⟩⟩
        classical dsimp only[fn]
        have en:bK (aS i)<l.length:=by rwa[cI]
        rw[W0 en];exact W4 (O _) (W4 l.get (Wx (cI i)).symm)
      · obtain⟨_,_,hp⟩:=jp gv;rcases Xj hp with⟨rfl,rfl⟩;obtain⟨i,hi,rfl⟩:=jC bi
        classical dsimp only[fn]
        have en:bK (aS i)<l.length:=by rwa[cI]
        rw[W0 en];exact P.mem_toFinset.mp (Wl.mp (X6 l ⟨_,en⟩))
  · rintro⟨ea,rfl|⟨nv,jP,f,_,hR,f1⟩⟩
    · exact bS.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h⟩
    · obtain⟨n,rfl⟩:=(bL _).mp jP;refine bS.mpr ⟨fun x hx=>?_,?_⟩
      · obtain⟨kv,bi,gv⟩:=(f1 x (L.T ea hx)).mp hx;exact jG hR bi gv▸aX hR bi
      · refine((WP n).finite_toSet.image (fun i=>Y f (aS i))).subset fun x hx=>?_
        obtain⟨kv,bi,gv⟩:=(f1 x (L.T ea hx)).mp hx;obtain⟨i,hi,rfl⟩:=jC bi
        exact⟨i,WU.mpr (WR.mpr hi),(jG hR bi gv).symm⟩
 let gs:(Fin 3→Z.{u})→Prop:=fun v=>∀S∈W,(S=∅∨∃m∈v 2,∃f∈W,Qq f m (v 0)∧∀x∈W,x∈S↔∃k∈m,O k x∈f)→
  ∃δ∈v 1,∀B∈S,δ∈B
 have eR:bs W gs:=bl (bE (b7 (c4 L 0) (bp L 3 (aU (aT (eI L 0 1 3)
  (bl (bQ (aZ 0 3) (bp L 2 (aY L 2 0 1))))))))
  (bp L 2 (bT L 1 (aZ 1 0))))
 have bj:∀G∈W,∀A∈W,gs ![G,A,Q]↔eb G A:=fun G cm _ _=>⟨fun h S hS=>by
  rcases(a2 G cm S).mp hS with⟨ea,gF⟩;exact h S ea gF,
  fun h S ea gF=>h S ((a2 G cm S).mpr ⟨ea,gF⟩)⟩
 obtain⟨D,jX,_,el,ej⟩:=L.aq d1 d2 ![Γ,w,aF,PI,I,Q] (V6 d1 er ew e2 df L.b) bm hd (aU (aU (aU (aT
  (bl (bQ (aZ 0 3) (aT (aZ 0 6) (aU (aY L 5 1 0)))))
  (aT (b7 (aY L 6 2 1) (aT (c4 L 1) (bM (aU (aY L 7 3 0))))) (aT (bl (bQ (aZ 0 1)
   (b7 (aZ 0 8) (aT (aZ 0 9) (aU (aY L 5 0 1))))))
   (b7 (aT (b0 (![0,1,10]) eR) (cJ 4 1)) (aT (bM (b0 (![0,1,10]) eR)) (bl (bQ (aZ 0 5)
    (aT (aZ 0 10) (bM (aZ 0 2)))))))))))))
  fun t a0 y hN=>by
   let p:=K (fun a=>∃b,O a b∈t) Γ;have hT:=hH t a0;let A:=Y w p;have fb:=ei t a0
   let G:=o t;have cm:=hg t a0;have ez:∀a∈W,(O p a∈w∨(a=∅∧¬ ∃c∈W,O p c∈w))↔a=A:=by
    intro a _;classical
    by_cases av:p∈Γ
    · exact⟨fun h=>h.elim (fun h1=>jG aL av h1) (fun h2=>Q7 (h2.2 ⟨A,fb,a6 aL av⟩)),
       fun ha=>Q8 (ha▸a6 aL av)⟩
    · have hO:¬ ∃c,O p c∈w:=fun⟨c,hc⟩=>by
       obtain⟨u,hu,_,_,hp⟩:=aL.1 _ hc;exact av ((Xj hp).1▸hu)
      have h0:A=∅:=W1 hO;exact⟨fun h=>h.elim (fun h1=>Q7 (hO ⟨a,h1⟩)) (fun h2=>h2.1.trans h0.symm),
       fun ha=>Q9 ⟨ha.trans h0,fun⟨c,_,hc⟩=>hO ⟨c,hc⟩⟩⟩
   classical change _↔y=bm t;dsimp only[bm]
   constructor
   · rintro⟨jM,hE,A1,i0,G1,iv,ho,jY,jE,gF⟩;have hξe:jM=p:=Qx fun x=>⟨fun hx=>by
      rcases(ho x (L.T hE hx)).mp hx with⟨h1,b,_,h2⟩;exact Xi ⟨h1,b,h2⟩,
      fun hx=>by
       rcases Xh hx with⟨h1,b,h2⟩;exact(ho x (L.T d1 h1)).mpr ⟨h1,b,(L.a (L.T a0 h2)).2,h2⟩⟩
     subst hξe;have hAe:A1=A:=(ez A1 i0).mp jY;subst hAe;have hGe:G1=G:=Qx fun x=>
      ⟨fun hx=>(Xl (((jE x (L.T iv hx)).mp hx).imp_right fun⟨h1,a,_,h2⟩=>Xi ⟨h1,a,h2⟩)),
       fun hx=>(jE x (L.T cm hx)).mpr ((Xk hx).imp_right
        fun h=>by rcases Xh h with⟨h1,a,h2⟩;exact⟨h1,a,(L.a (L.T a0 h2)).1,h2⟩)⟩
     subst hGe;have jA:gs ![G,A,Q]↔eb G A:=bj G cm A fb;rcases gF with⟨hf,hy⟩|⟨jQ,hy⟩
     · have jT:eb G A:=jA.mp (by convert hf using 1;funext ⟨k,hk⟩;rcases k with
                                  _|_|_|k;rfl;rfl;rfl;exact Q7 (by omega))
       rw[W0 jT];exact hy
     · have h4:¬eb G A:=fun hf=>
        jQ (by have h1:=jA.mpr hf;convert h1 using 1;funext ⟨k,hk⟩;rcases k with
                _|_|_|k;rfl;rfl;rfl;exact Q7 (by omega))
       rw[W1 h4];exact Qx fun x=>⟨fun jw=>Y2 ((hy x (L.T hN jw)).mp jw),
        fun hx=>(hy x (L.T df (Y3 hx).1)).mpr (Y3 hx)⟩
   · rintro rfl;refine⟨p,hT,A,fb,G,cm,
      fun x _=>⟨fun hx=>by rcases Xh (show x∈p from hx)with⟨h1,b,h2⟩;exact⟨h1,b,(L.a (L.T a0 h2)).2,
       h2⟩,
       fun⟨h1,b,_,h2⟩=>(show x∈p from Xi ⟨h1,b,h2⟩)⟩,
      (ez A fb).mpr rfl,
      fun x _=>⟨fun hx=>(Xk (show x∈G from hx)).imp_right fun h=>
       by rcases Xh h with⟨h1,a,h2⟩;exact⟨h1,a,(L.a (L.T a0 h2)).1,h2⟩,
       fun h=>(show x∈G from Xl (h.imp_right fun⟨h1,a,_,h2⟩=>Xi ⟨h1,a,h2⟩))⟩,?_⟩
     split_ifs with hf
     · refine Q8 ⟨?_,rfl⟩
       have h1:=(bj G cm A fb).mpr hf;convert h1 using 1;funext ⟨k,hk⟩;rcases k with
        _|_|_|k;rfl;rfl;rfl;exact Q7 (by omega)
     · refine Q9 ⟨fun h=>hf ((bj G cm A fb).mp
        (by convert h using 1;funext ⟨k,hk⟩;rcases k with _|_|_|k;rfl;rfl;rfl;exact Q7 (by omega))),
        fun _ _=>⟨fun h=>Y3 h,fun h=>Y2 h⟩⟩
 have ch:∀p∈Γ,O p (Y D p)∈D:=fun p ai=>by
  obtain⟨v,hv,_⟩:=el p ai;have hx:∃c,O p c∈D:=⟨v,hv⟩;dsimp only[Y];rw[W0 hx];exact Q2 hx
 have b1:∀p∈Γ,K (fun a=>∃b,O a b∈be D p) Γ=p:=fun p ai=>Qx fun a=>⟨fun ha=>by
  obtain⟨_,b,hb⟩:=Xh ha;obtain⟨_,a',jU,_,hp⟩:=bJ.mp hb;exact(Xj hp).1▸jU,
  fun ha=>Xi ⟨Xq.isTransitive d2 p ai ha,_,bJ.mpr ⟨ch a (Xq.isTransitive d2 p ai ha),a,ha,_,rfl⟩⟩⟩
 have jF:∀p∈Γ,Y D p∈PI:=fun p ai=>by
  have hr:=ej p ai;classical dsimp only[bm]at hr;rw[b1 p ai]at hr
  have jK:=aX aL ai;split_ifs at hr
  · exact hr.symm▸jK
  · rw[hr];exact ju ⟨L.N df (jv jK).1,fun _ h=>(Y3 h).1⟩
 have fa:∀p∈Γ,Y D p=Y w p∨Y D p=I\Y w p:=fun p ai=>by
  have hr:=ej p ai;classical dsimp only[bm]at hr;rw[b1 p ai]at hr
  split_ifs at hr with h
  · exact Q8 hr
  · exact Q9 hr
 have hprev_mem:∀{α B:Z.{u}},α⊆Γ→(B∈o (be D α)↔B∈aF∨∃ζ∈α,B=Y D ζ):=fun {α B} aj=>by
  simp only[o,Qu,Qs,bJ];refine YP ⟨fun⟨_,ζ,hζB,ζ',hζ',_,hp⟩=>?_,
   fun⟨ζ,c2,hB⟩=>⟨hB.symm▸jF ζ (aj c2),ζ,hB▸ch ζ (aj c2),ζ,c2,_,rfl⟩⟩
  have c2:ζ∈α:=(Xj hp).1▸hζ';exact⟨ζ,c2,(el ζ (aj c2)).unique hζB (ch ζ (aj c2))⟩
 have e8:∀α:Z.{u},α.IsOrdinal→α⊆Γ→eb (o (be D α)) I:=by
  intro α;refine Qf.induction (C:=fun x=>x.IsOrdinal→x⊆Γ→eb (o (be D x)) I) α
   fun α ih f2 aj S hS=>?_
  rcases jJ hS with⟨gR,P⟩;by_cases fR:∃ζ∈α,Y D ζ∈S∧Y D ζ∉aF
  ·
   have ht:∀B∈S,B∉aF→∃ζ∈α,B=Y D ζ:=fun B hB hn=>((@hprev_mem α B aj).mp (gR hB)).resolve_left hn
   let ci:=fun B:Z.{u}=>@dite _ (B∈S∧B∉aF) (Q0 _) (fun h=>Q3 (ht B h.1 h.2)) (fun _=>∅)
   have fs:∀B∈S,B∉aF→ci B∈α∧B=Y D (ci B):=fun B hB hn=>by
    have h:B∈S∧B∉aF:=⟨hB,hn⟩;dsimp only[ci];rw[W0 h];exact Q2 (ht B hB hn)
   classical
   let T:Finset Z.{u}:=(P.toFinset.filter (fun B=>B∉aF)).image ci;rcases fR with⟨hD,jL,hL,hF⟩
   have h6:T.Nonempty:=⟨ci (Y D hD),Wg.mpr ⟨_,Wi.mpr ⟨P.mem_toFinset.mpr hL,hF⟩,rfl⟩⟩
   have cp:∀z∈T,z∈α:=fun z hz=>by
    obtain⟨B,hB,rfl⟩:=Wg.mp hz;rcases Wi.mp hB with⟨hl,hn⟩;exact(fs B (P.mem_toFinset.mp hl) hn).1
   have h5:∃p∈T,∀z∈T,z=p∨z∈p:=by
    revert h6 cp;refine Finset.induction_on T (fun⟨x,hx⟩=>Q7 (Finset.notMem_empty x hx)) ?_
    intro a s _ jN _ cp;by_cases jx:s.Nonempty
    · obtain⟨m,hm,eh⟩:=jN jx fun z hz=>cp z (We hz);have jB:=bq f2 (cp a (Wf a s))
      have jR:=bq f2 (cp m (We hm));rcases cA jB jR with hQ|rfl|jy
      · exact⟨m,We hm,fun z hz=>(WT.mp hz).elim (fun e=>Q9 (e▸hQ)) (eh z)⟩
      · exact⟨a,Wf a s,fun z hz=>(WT.mp hz).elim Q8 (eh z)⟩
      · exact⟨a,Wf a s,fun z hz=>(WT.mp hz).elim Q8 fun hM=>Q9
         ((eh z hM).elim (fun e=>e▸jy) fun hz=>Xq.isTransitive jB m jy hz)⟩
    · exact⟨a,Wf a s,fun z hz=>Q8 ((WT.mp hz).resolve_right fun hM=>jx ⟨z,hM⟩)⟩
   obtain⟨p,hX,g2⟩:=h5;have eg:=cp p hX;have av:=aj eg;have hZ:=bq f2 eg
   have cu:p⊆Γ:=Xq.isTransitive d2 p av;let S':=S\{Y D p};have cy:S'∈cP (o (be D p)):=bS.mpr
    ⟨fun B hB=>by
     rcases Y3 hB with⟨hl,hP⟩;by_cases g1:B∈aF
     · exact(hprev_mem cu).mpr (Q8 g1)
     · rcases fs B hl g1 with⟨_,hw⟩;have jO:ci B∈T:=Wg.mpr ⟨B,Wi.mpr ⟨P.mem_toFinset.mpr hl,g1⟩,rfl⟩
       rcases g2 _ jO with he|hQ
       · exact Q7 (hP (Y6 (he▸hw)))
       · exact(hprev_mem cu).mpr (Q9 ⟨ci B,hQ,hw⟩),
     P.subset fun _ h=>(Y3 h).1⟩
   have hr:=ej p av;dsimp only[bm]at hr;rw[b1 p av]at hr;split_ifs at hr with hf
   · obtain⟨δ,hq,cv⟩:=hf S' cy;refine⟨δ,(jv (aX aL av)).2 hq,fun B hB=>?_⟩;by_cases g0:B=Y D p
     · exact g0▸hr.symm▸hq
     · exact cv B (Y2 ⟨hB,Q1.not.mpr g0⟩)
   · have ⟨cs,c1,hS₀empty⟩:∃cs∈cP (o (be D p)),¬ ∃d∈Y w p,∀B∈cs,d∈B:=by
      by_contra a1;exact hf fun cs c1=>Q4 fun hP=>a1 ⟨cs,c1,hP⟩
     have hU:S'∪cs∈cP (o (be D p)):=bS.mpr ⟨fun B hB=>(Xk hB).elim (fun h=>(jJ cy).1 h)
      (fun h=>(jJ c1).1 h),
      ((jJ cy).2.union (jJ c1).2).subset fun _ h=>Xk h⟩
     obtain⟨ee,dv,bn⟩:=ih p eg hZ cu (S'∪cs) hU;have e4:ee∉Y w p:=fun hA=>hS₀empty
      ⟨ee,hA,fun B hB=>bn B (Xl (Q9 hB))⟩
     refine⟨ee,dv,fun B hB=>?_⟩;by_cases g0:B=Y D p
     · rw[g0,hr];exact Y2 ⟨dv,e4⟩
     · exact bn B (Xl (Q8 (Y2 ⟨hB,Q1.not.mpr g0⟩)))
  ·
   have jD:∀B∈S,∃γ∈e3,B=V γ:=fun B hB=>by
    have g1:B∈aF:=Q4 fun hn=>by
     obtain⟨ζ,c2,rfl⟩:=((@hprev_mem α B aj).mp (gR hB)).resolve_left hn;exact fR ⟨ζ,c2,hB,hn⟩
    obtain⟨γ,cn,rfl⟩:=jr g1;exact⟨γ,cn,rfl⟩
   classical
   let e0:=fun B:Z.{u}=>if h:B∈S then Q3 (jD B h) else ∅
   have fv:∀B∈S,e0 B∈e3∧B=V (e0 B):=fun B hB=>by dsimp only[e0];rw[W0 hB];exact Q2 (jD B hB)
   obtain⟨δ,e1,cv⟩:=gZ L df hJ jW (P.toFinset.image e0) fun γ cn=>by
    obtain⟨B,hB,rfl⟩:=Wg.mp cn;exact(fv B (P.mem_toFinset.mp hB)).1
   refine⟨δ,e1,fun B hB=>?_⟩;rw[(fv B hB).2];exact Xi ⟨e1,cv _
    (Wg.mpr ⟨B,P.mem_toFinset.mpr hB,rfl⟩)⟩
 have hh:eb (o (be D Γ)) I:=e8 Γ d2 fun _ h=>h;let ab:=K (fun A=>∃p∈Γ,O p A∈D) PI
 have jV:ab∈W:=L.e e2 ![Γ,D] (V2 d1 jX) (bp L 1 (aY L 3 0 1)) fun _ _=>Yu
 have cx:∀A,A∈ab↔∃p∈Γ,A=Y D p:=fun A=>
  ⟨fun h=>by rcases Xh h with⟨_,p,ai,h3⟩;exact⟨p,ai,(el p ai).unique h3 (ch p ai)⟩,
   fun⟨p,ai,hA⟩=>Xi ⟨hA.symm▸jF p ai,p,ai,hA▸ch p ai⟩⟩
 have aJ:∀A∈ab,A∈o (be D Γ):=fun A hA=>(hprev_mem fun _ h=>h).mpr (Q9 ((cx A).mp hA))
 have b2:∀A∈PI,A∈ab∨(I\A)∈ab:=fun A hA=>by
  obtain⟨p,ai,rfl⟩:=hj A hA;exact(fa p ai).imp (fun h=>(cx _).mpr ⟨p,ai,h.symm⟩)
   (fun h=>(cx _).mpr ⟨p,ai,h.symm⟩)
 have bo:∀s:Finset Z.{u},(∀B∈s,B∈o (be D Γ))→∃δ∈I,∀B∈s,δ∈B:=fun s hs=>by
  obtain⟨δ,e1,a1⟩:=hh (eA s) (bS.mpr
   ⟨fun B hB=>hs B (eH.mp hB),s.finite_toSet.subset fun _ h=>eH.mp h⟩)
  exact⟨δ,e1,fun B hB=>a1 B (eH.mpr hB)⟩
 refine⟨ab,jV,fun _ h=>(Xh h).1,fun h0=>?_,fun γ cn=>?_,fun A hA B hB=>?_,b2⟩
 · obtain⟨δ,_,h⟩:=bo {∅} fun B hB=>(Yw.mp hB)▸aJ ∅ h0;exact Qe δ (h ∅ (Finset.mem_singleton_self _))
 · refine(b2 _ (ep γ cn)).resolve_right fun hc=>?_
   classical
   obtain⟨δ,_,a1⟩:=bo {V γ,I\V γ} fun B hB=>by
    rcases WT.mp hB with rfl|h1
    · exact(hprev_mem fun _ h=>h).mpr (Q8 (jq ⟨γ,cn,rfl⟩))
    · exact(Yw.mp h1)▸aJ _ hc
   exact(Y3 (a1 _ (We (Finset.mem_singleton_self _)))).2 (a1 _ (Wf _ _))
 · have iz:A∩B∈PI:=ju ⟨L.ak (jv (Xh hA).1).1 (jv (Xh hB).1).1,
    fun x hx=>(jv (Xh hA).1).2 (Qm.mp hx).1⟩
   refine(b2 _ iz).resolve_right fun hc=>?_
   classical
   obtain⟨δ,_,a1⟩:=bo {A,B,I\(A∩B)} fun C hC=>by
    rcases WT.mp hC with rfl|h1
    · exact aJ _ hA
    · rcases WT.mp h1 with rfl|h2
      · exact aJ _ hB
      · exact(Yw.mp h2)▸aJ _ hc
   exact(Y3 (a1 _ (We (We (Finset.mem_singleton_self _))))).2 (Qm.mpr ⟨a1 A (Wf _ _),
    a1 B (We (Wf _ _))⟩)
private lemma h7{W:Set Z.{u}}(hW:ZM W) {I b:Z.{u}}(P:I∈W)(h0:(∅:Z.{u})∉b)
 (c:I∈b)(l:∀A∈b,∀B∈b,A∩B∈b)
 (j:b⊆bZ W I){ι:Type}(s:Finset ι)(f:ι→Z.{u})
 (hf:∀i∈s,f i∈b):∃δ∈I,∀i∈s,δ∈f i:=by
 have k:∃A∈b,A⊆I∧∀i∈s,A⊆f i:=by
  classical
  revert hf;refine Finset.induction_on s (fun _=>
   ⟨I,c,fun _ h=>h,fun _ h=>Q7 (Finset.notMem_empty _ h)⟩) ?_
  intro a t _ q n;obtain⟨A,d,g,V⟩:=q fun i o=>n i (We o);have L:=n a (Wf a t)
  exact⟨A∩f a,l A d _ L,fun x p=>g (Qm.mp p).1,fun i o x p=>(WT.mp o).elim
   (fun e=>e▸(Qm.mp p).2) (fun y=>V i y (Qm.mp p).1)⟩
 let _:=hW;let _:=P;let _:=j;obtain⟨A,d,g,ab⟩:=k;have w:A≠∅:=fun he=>h0 (he▸d);obtain⟨δ,m⟩:=d0 w
 exact⟨δ,g m,fun i o=>ab i o m⟩
private lemma h8{M W:Set Z.{u}}(y:ZM W) (a1:∀{x},x∈M→x∈W)(l:a9 W=a9 M) {e:Z.{u}}(he:c6 M e)
 {I P k:Z.{u}}(cs:I∈W)(cu:P∈W)(i:Qq P I (a9 W))
 (eh:k∈W)(ch:∀{A},A∈k→A∈bZ W I)
 (dv:∅∉k)(ci:∀A∈k,∀B∈k,A∩B∈k) :
 (K (fun o=>∃v∈Q,K (fun δ=>o∈Y P δ∧Y (Y e (Y P δ)) o=v) I∈k) (a9 W)).sUnion∈a9 W:=by
 let cv:=a9 W;have w:=y.j;have ei:=y.n;have eg:e∈W:=a1 he.1;let g:=fun o v:Z.{u}=>
  K (fun δ=>o∈Y P δ∧Y (Y e (Y P δ)) o=v) I
 let Bj:=K (fun o=>∃v∈Q,g o v∈k) cv;change Bj.sUnion∈cv;have d1:Bj∈W:=y.e w ![Q,I,P,e,k]
  (V5 y.b cs cu eg eh)
  (bp y 1 (bp y 6 (bl (bQ (aZ 0 1) (aT (aZ 0 5) (aU (aT (aY y 7 1 0) (aT (aZ 4 0)
   (aU (aT (aY y 9 1 0) (aY y 0 5 4)))))))))))
  fun o aj=>⟨fun⟨v,hv,cp⟩=>⟨v,hv,g o v,cp,fun δ _=>⟨fun q=>by
   rcases Xh (show δ∈g _ _ from q)with⟨c,f,aF⟩;have p:=aX (i) c;have d:_∈a9 M:=l▸p
   exact⟨c,_,y.T w p,a6 (i) c,f,_,a1 (jv (aX he.2.1 d)).1,a6 he.2.1 d,aF▸a6 (he.2.2.1 _ d).1 f⟩,
   fun⟨c,av,_,bj,f,ev,_,bi,ab⟩=>by
    have hae:=(a4 (i) c).mp bj;subst hae;have d:_∈a9 M:=l▸aX (i) c
    have hee:=jG he.2.1 d bi;subst hee;exact(show δ∈g o v from Xi ⟨c,f,
     ((a4 (he.2.2.1 _ d).1 f).mp ab).symm⟩)⟩⟩,
   fun⟨v,hv,s,hsU,hall⟩=>by
    have c2:=(jv (ch hsU)).1;have cm:s=g o v:=Qx fun δ=>⟨fun q=>by
     rcases(hall δ (y.T c2 q)).mp q with⟨c,av,_,bj,f,ev,_,bi,ab⟩
     have hae:=(a4 (i) c).mp bj;subst hae;have d:_∈a9 M:=l▸aX (i) c
     have hee:=jG he.2.1 d bi;subst hee;exact Xi ⟨c,f,((a4 (he.2.2.1 _ d).1 f).mp ab).symm⟩,
     fun q=>by
      rcases Xh (show δ∈g _ _ from q)with⟨c,f,aF⟩;have p:=aX (i) c;have d:_∈a9 M:=l▸p
      exact(hall δ (y.T cs c)).mpr ⟨c,_,y.T w p,a6 (i) c,f,_,a1 (jv (aX he.2.1 d)).1,
       a6 he.2.1 d,aF▸a6 (he.2.2.1 _ d).1 f⟩⟩
    exact⟨v,hv,cm▸hsU⟩⟩
 have b2:∀o∈Bj,∀a0 aL,a0∈Q→aL∈Q→g o a0∈k→g o aL∈k→a0=aL:=fun o _ a0 aL _ _ bn bm=>by
  by_contra cn;have en:g o a0∩g o aL=∅:=Qx fun δ=>⟨fun h=>by
   rcases Qm.mp h with⟨a,b⟩;exact Q7 (cn ((Xh a).2.2.symm.trans (Xh b).2.2)),
   fun h=>(Qe δ h).elim⟩
  exact dv (en▸ci _ bn _ bm)
 let aJ:=fun o:Z.{u}=>cW (fun v=>g o v∈k);have ai:∀o∈Bj,aJ o∈Q∧g o (aJ o)∈k:=fun o aj=>by
  have h:=dp (Xh aj).2;exact⟨h.1,h.2.1⟩
 have el:aV (Bj) aJ∈W:=y.m d1 ![I,P,e,k] (V4 cs cu eg eh) aJ (fun o aj=>y.t _ y.b _ (ai o aj).1)
  (bp y 5 (bl (bQ (aZ 0 1) (aT (aZ 0 4) (aU (aT (aY y 6 1 0) (aT (aZ 3 0)
   (aU (aT (aY y 8 1 0) (aY y 0 4 5))))))))))
  fun o aj v ej=>⟨fun⟨s,hsU,hall⟩=>by
   have c2:=(jv (ch hsU)).1;have cm:s=g o v:=Qx fun δ=>⟨fun q=>by
    rcases(hall δ (y.T c2 q)).mp q with⟨c,av,_,bj,f,ev,_,bi,ab⟩
    have hae:=(a4 (i) c).mp bj;subst hae;have d:_∈a9 M:=l▸aX (i) c
    have hee:=jG he.2.1 d bi;subst hee;exact Xi ⟨c,f,((a4 (he.2.2.1 _ d).1 f).mp ab).symm⟩,
    fun q=>by
     rcases Xh (show δ∈g _ _ from q)with⟨c,f,aF⟩;have p:=aX (i) c;have d:_∈a9 M:=l▸p
     exact(hall δ (y.T cs c)).mpr ⟨c,_,y.T w p,a6 (i) c,f,_,a1 (jv (aX he.2.1 d)).1,
      a6 he.2.1 d,aF▸a6 (he.2.2.1 _ d).1 f⟩⟩
   have cp:g o v∈k:=cm▸hsU;have cn:g o v≠∅:=fun df=>dv (df▸cp);obtain⟨δ,q⟩:=d0 cn
   rcases Xh q with⟨c,f,ea⟩;have d2:v∈Q:=ea▸aX (he.2.2.1 _ (l▸aX (i) c)).1 f;let _:=ej
   exact b2 o aj v (aJ o) d2 (ai o aj).1 cp (ai o aj).2,
   fun hv=>by
    subst hv;refine⟨g o (aJ o),(ai o aj).2,fun δ _=>⟨fun q=>by
     rcases Xh (show δ∈g _ _ from q)with⟨c,f,aF⟩;have p:=aX (i) c;have d:_∈a9 M:=l▸p
     exact⟨c,_,y.T w p,a6 (i) c,f,_,a1 (jv (aX he.2.1 d)).1,a6 he.2.1 d,aF▸a6 (he.2.2.1 _ d).1 f⟩,
     fun⟨c,av,_,bj,f,ev,_,bi,ab⟩=>by
      have hae:=(a4 (i) c).mp bj;subst hae;have d:_∈a9 M:=l▸aX (i) c
      have hee:=jG he.2.1 d bi;subst hee;exact(show δ∈g o (aJ o)from Xi ⟨c,f,
       ((a4 (he.2.2.1 _ d).1 f).mp ab).symm⟩)⟩⟩⟩
 have ep:QC W (Bj):=y.L d1 y.D el (bA fun o aj=>(ai o aj).1) fun V bn a2 bm aF=>by
  rw[bw bn,bw bm]at aF;have cx:=ci _ (ai V bn).2 _ (aF▸(ai a2 bm).2)
  have cn:g V (aJ V)∩g a2 (aJ V)≠∅:=fun df=>dv (df▸cx);obtain⟨δ,q⟩:=d0 cn
  rcases Qm.mp q with⟨ee,eb⟩;rcases Xh ee with⟨c,b1,c1⟩;rcases Xh eb with⟨_,bo,cy⟩
  exact(he.2.2.1 _ (l▸aX (i) c)).2.1 V b1 a2 bo (c1.trans cy.symm)
 exact y.ae d1 (fun _ h=>(Xh h).1) ep
private lemma h9{M W:Set Z.{u}}(g:ZM W) (i:∀{x},x∈M→x∈W)(m:a9 W=a9 M) {e I c q v:Z.{u}}(s:c6 M e)
 (y:I∈W)(o:c∈W)(f:Qq c I (a9 W))
 (w:q∈a9 W)(L:v∈Q) :
 K (fun l=>q∈Y c l∧Y (Y e (Y c l)) q=v) I∈bZ W I:=
 ju ⟨g.e y ![q,v,c,e] (V4 (g.t _ g.j q w) (g.t _ g.b v L) o (i s.1))
  (aU (aT (aY g 4 1 0) (aT (aZ 2 0) (aU (aT (aY g 6 1 0) (aY g 0 3 4))))))
  fun l n=>by
   have k:=aX f n;have d:Y c l∈a9 M:=m▸k;have p:=(s.2.2.1 _ d).1
   exact⟨fun⟨h1,h2⟩=>⟨Y c l,g.t _ g.j _ k,a6 f n,h1,Y e (Y c l),i (jv (aX s.2.1 d)).1,
    a6 s.2.1 d,h2▸a6 p h1⟩,
    fun⟨a,_,ha1,h1,ea,_,hea1,h2⟩=>by
     have ea1:a=Y c l:=jG f n ha1;subst ea1;have ea2:ea=Y e (Y c l):=jG s.2.1 d hea1
     subst ea2;exact⟨h1,(jG p h1 h2).symm⟩⟩,
  fun _ h=>(Xh h).1⟩
private lemma iS{M W:Set Z.{u}}(_hM:ZM M)(hW:ZM W) (hsub:M⊆W){e:Z.{u}}(he:c6 M e) (ai:a9 W=a9 M)
 {d:ℕ}(hd:0<d){I:Z.{u}}(aL:I∈W)(w:I⊆a9 W)
 (ei:¬QC W I)
 (p:Fin d→Z.{u})(eh:∀i,p i∈W)
 (cn:∀i,Qq (p i) I (a9 W))
 (d2:∀y∈I,∀i:Fin d,Y (p ⟨0,hd⟩) y⊆Y (p i) y)
 (ea:∀β∈a9 W,∃y∈I,β∈Y (p ⟨0,hd⟩) y)
 (ch:∀y∈I,∀δ∈I,y∈δ→∀i j:Fin d,Y (p i) y⊆Y (p j) δ)
 (L:ℕ) :
 ∃y∈I,∃δ∈I,y∈δ∧∀i j:Fin d,∃S:Finset Z.{u},S.card=L∧∀ξ∈S,ξ∈dL e (Y (p i) y) (Y (p j) δ):=by
 let V:=a9 W;have ej:=hW.j;have el:=hW.n;have heW:e∈W:=hsub he.1;obtain⟨bm,ep,hUsub,df,ci,bj,aF⟩:=
  hW.aP aL w ei
 have a2:I∈bm:=(aF I (ju ⟨aL,fun _ h=>h⟩)).resolve_right
  fun hc=>df (by convert hc using 1;ext x;simp)
 let cp:Fin d→Z.{u}→Z.{u}→Z.{u}:=fun j ξ v=>K (fun δ=>ξ∈Y (p j) δ∧Y (Y e (Y (p j) δ)) ξ=v) I
 have cx:∀j ξ v,ξ∈V→v∈Q→cp j ξ v∈bZ W I:=fun j _ _ cy hv=>h9 hW (@hsub) ai he aL (eh j) (cn j) cy hv
 let B:Fin d→Z.{u}:=fun j=>K (fun ξ=>∃v∈Q,cp j ξ v∈bm) V;have aJ:∀j:Fin d,(B j).sUnion∈V:=fun j=>
  h8 hW (@hsub) ai he aL (eh j) (cn j) ep (@hUsub) df bj
 have ab:∃l∈V,∀j:Fin d,(B j).sUnion∈l:=by
  classical
  obtain⟨δ,P,eb⟩:=gZ hW aL w ei (WQ.image fun j:Fin d=>(B j).sUnion) fun x hx=>by
   obtain⟨j,_,rfl⟩:=Wg.mp hx;exact aJ j
  exact⟨δ,w P,fun j=>eb _ (Wg.mpr ⟨j,WS j,rfl⟩)⟩
 obtain⟨l,av,m⟩:=ab;let g:ℕ→Z.{u}:=fun t=>X5 l (fun _ dv=>bD dv) t
 have f:∀t:ℕ,g t∈V∧(∀s<t,g s∈g t)∧(∀j,g t∉B j):=by
  intro t;induction t with
  | zero=>
   refine⟨av,fun _ h=>by omega,fun j hB=>?_⟩
   have cv:l⊆(B j).sUnion:=fun z hz=>Xn ⟨l,hB,hz⟩;rcases(dd (hW.c.mp av).2.1
    (hW.c.mp (aJ j)).2.1).mp cv with c2|bo
   · exact Qr _ (c2▸m j)
   · exact Qh bo (m j)
  | succ t ih=>
   have hw:=hW.B ih.1;refine⟨hw,fun s hs=>?_,fun j hB=>?_⟩
   · rcases X0.mp hs with bo|rfl
     · exact Y0 (Q9 (ih.2.1 s bo))
     · exact(c3.mpr (Q8 rfl))
   · have ee:l∈g (t+1):=by
      rcases Yl t with rfl|hp
      · exact Y0 (Q8 rfl)
      · exact Y0 (Q9 (ih.2.1 0 hp))
     have bo:(B j).sUnion∈(B j).sUnion:=Xn ⟨g (t+1),hB,(hW.c.mp hw).2.1.isTransitive l ee (m j)⟩
     exact Qr _ bo
 obtain⟨y,q,b2⟩:=ea (g L) (f L).1;have k:∀i:Fin d,∀t<L,g t∈Y (p i) y:=fun i t ht=>
  d2 y q i ((hW.c.mp (aX (cn ⟨0,hd⟩) q)).2.1.isTransitive _ b2 ((f L).2.1 t ht))
 let bn:Fin d→ℕ→Z.{u}:=fun i t=>Y (Y e (Y (p i) y)) (g t)
 have a1:∀i j:Fin d,∀t<L,I\cp j (g t) (bn i t)∈bm:=fun i j t ht=>by
  have cs:bn i t∈Q:=aX (he.2.2.1 _ (ai▸aX (cn i) q)).1 (k i t ht)
  exact(aF _ (cx j (g t) (bn i t) (f t).1 cs)).resolve_left
   fun en=>(f t).2.2 j (Xi ⟨(f t).1,bn i t,cs,en⟩)
 classical
 let b1:Finset (Option (Fin d × Fin d × Fin L)):=YW none (WQ.image some)
 let cu:Option (Fin d × Fin d × Fin L)→Z.{u}
  | none=>K (fun δ=>y∈δ) I
  | some (i,j,t)=>I\cp j (g t.1) (bn i t.1)
 obtain⟨δ,P,aj⟩:=h7 hW aL df a2 bj hUsub b1 cu fun o _=>by
  cases o with
  | none=>exact ci y (w q)
  | some tr=>exact a1 tr.1 tr.2.1 tr.2.2.1 tr.2.2.2
 have bi:y∈δ:=(Xh (aj none (Wf _ _))).2;let S:Finset Z.{u}:=(WP L).image g
 have a0:∀a b:ℕ,g a=g b→a=b:=fun a b eg=>by
  rcases Wp a b with h|h|h
  · exact Q7 (Qr _ (eg▸(f b).2.1 a h))
  · exact h
  · exact Q7 (Qr _ (eg.symm▸(f a).2.1 b h))
 have cm:S.card=L:=by rw[Finset.card_image_of_injective _ a0,Yj]
 refine⟨y,q,δ,P,bi,fun i j=>⟨S,cm,fun ξ cy=>?_⟩⟩;obtain⟨t,ht,rfl⟩:=Wg.mp cy;have c1:=WR.mp ht
 have d1:=(Y3 (aj (some (i,j,⟨t,c1⟩)) (We (Wg.mpr ⟨_,WS _,rfl⟩)))).2;exact⟨k i t c1,fun c2=>
  d1 (Xi ⟨P,ch y q δ P bi i j (k i t c1),c2.symm⟩)⟩
private def ba:Z.{u}:=aS 2
private lemma fe{b:Z.{u}}:b∈ba↔b=∅∨b=aS 1:=by
 rw[ba,cd];exact⟨fun⟨k,hk,hb⟩=>by
  rcases(show k=0∨k=1 by omega)with rfl|rfl
  · exact Q8 hb
  · exact Q9 hb,
  fun h=>h.elim (fun e=>⟨0,by omega,e⟩) (fun e=>⟨1,by omega,e⟩)⟩
private lemma eQ:(∅:Z.{u})≠aS 1:=
 fun h=>by have:=@dy.{u} 0 1 h;omega
private lemma dV:(∅:Z.{u})∈ba:=fe.mpr (Q8 rfl)
private lemma gJ:aS 1∈ba:=fe.mpr (Q9 rfl)
private noncomputable def bP(s:Z.{u}):ℕ:=@dite _ (∃n,Qq s (aS n) ba) (Q0 _) (fun h=>Q3 h) (fun _=>0)
private lemma cC{s:Z.{u}}(b:s∈bk ba) :Qq s (aS (bP s)) ba:=by
 classical
 have a:=ck.mp b;change Qq s (aS (dite _ _ _)) ba;rw[W0 a];exact Q2 a
private lemma hI{s:Z.{u}}{n:ℕ}(h:Qq s (aS n) ba) :bP s=n:=by
 have i:=cC (ck.mpr ⟨n,h⟩);rcases Wp (bP s) n with c|e|d
 · obtain⟨b,g,_⟩:=h.2 _ (bH.mpr c);obtain⟨k,a,_,_,f⟩:=i.1 _ g;rw[←(Xj f).1]at a;exact YX a (Qr _)
 · exact e
 · obtain⟨b,g,_⟩:=i.2 _ (bH.mpr d);obtain⟨k,a,_,_,f⟩:=h.1 _ g;rw[←(Xj f).1]at a;exact YX a (Qr _)
private lemma eD{s f:Z.{u}}(n:s∈bk ba) (j:f∈bk ba) :s⊆f↔bP s≤bP f∧
 ∀k<bP s,Y f (aS k)=Y s (aS k):=by
 have i:=cC n;have e:=cC j;constructor
 · intro c;have a:bP s≤bP f:=by
    by_contra m;have p:aS (bP f)∈aS (bP s):=bH.mpr (by omega)
    obtain⟨k,d,_,_,o⟩:=e.1 _ (c (a6 i p));rw[←(Xj o).1]at d;exact Qr _ d
   refine⟨a,fun k d=>((a4 e (bH.mpr (Wn d a))).mp (c (a6 i (bH.mpr d)))).symm⟩
 · rintro⟨a,g⟩ z l;obtain⟨kv,h,b,_,rfl⟩:=i.1 z l;obtain⟨k,d,rfl⟩:=jC h;rw[jG i h l,←g k d]
   exact a6 e (bH.mpr (Wn d a))
private noncomputable def dR(N:ℕ)(f:ℕ→Z.{u}):Z.{u}:=
 aV (aS N) (fun a=>@ite _ (f (bK a)=aS 1) (Q0 _) (aS 1) ∅)
private lemma fd(N:ℕ)(f:ℕ→Z.{u})(e:∀k<N,f k∈ba) :dR N f∈bk ba∧bP (dR N f)=N∧
 ∀k<N,Y (dR N f) (aS k)=f k:=by
 have a:∀b∈aS N,(@ite _ (f (bK b)=aS 1) (Q0 _) (aS 1) ∅)∈ba:=by
  intro b _;split_ifs
  · exact gJ
  · exact dV
 have d:Qq (dR N f) (aS N) ba:=bA a;refine⟨ck.mpr ⟨N,d⟩,hI d,fun k c=>?_⟩
 dsimp only[dR];rw[bw (bH.mpr c),cI];rcases fe.mp (e k c)with h|g
 · rw[h,W3 eQ]
 · rw[g,W2 rfl]
private lemma f7{W:Set Z.{u}}(a:ZM W){s:Z.{u}} (b:s∈bk ba):s∈W:=a.t _ (a.G (a.i 2)) s b
private lemma iw{s:Z.{u}}(hs:s∈bk ba) (p c:Finset ℕ)(val:ℕ→Z.{u})(d:ℕ→ℕ)
 (P:∀k∈p,bP s≤k)(L:∀k∈c,bP s≤k)
 (aL:∀k,k∈p→k∉c)(a1:∀k∈p,val k∈ba)
 (N:ℕ)(bm:bP s≤N)(aj:∀k∈p,k<N)
 (y:∀k∈c,k<N∧d k<N) :
 ∃s'∈bk ba,s⊆s'∧bP s'=N∧(∀k∈p,Y s' (aS k)=val k)∧(∀k∈c,Y s' (aS k)=Y s' (aS (d k))):=by
 let n:=bP s;have bo:=cC hs;let g:ℕ→Z.{u}:=fun k=>
  if k<n then Y s (aS k) else if k∈p then val k else ∅
 have a0:∀k,g k∈ba:=fun k=>by
  dsimp only[g];split_ifs with h1 h2
  · exact aX bo (bH.mpr h1)
  · exact a1 k h2
  · exact dV
 let e:ℕ→ℕ→Z.{u}:=fun t=>X5 (fun _=>∅) (fun _ ih k=>if k∈c then ih (d k) else g k) t
 have aF:∀k∈c,e (c.card+1) k=e (c.card+1) (d k):=by
  intro k q;by_cases I:∀m≤c.card,(d^[m]) k∈c
  ·
   have ab:∀r≤c.card+1,(d^[r]) k∈c:=fun r hr=>by
    by_cases ch:r≤c.card
    · exact I r ch
    · have hr':r=c.card+1:=by omega
      subst hr';have a2:(WP (c.card+1)).image (fun m=>(d^[m]) k)⊆c:=fun x hx=>by
       obtain⟨m,hm,rfl⟩:=Wg.mp hx;exact I m (by have:=WR.mp hm;omega)
      have b2:((WP (c.card+1)).image (fun m=>(d^[m]) k)).card < (WP (c.card+1)).card:=by
       have:=Finset.card_le_card a2;rw[Yj];omega
      obtain⟨a,ha,b,hb,b1,bn⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to b2
       (fun m hm=>Finset.mem_image_of_mem _ hm)
      have ha':=WR.mp ha;have hb':=WR.mp hb;have w:∀{i j:ℕ},i<j→j≤c.card→(d^[i]) k=(d^[j]) k→
       (d^[c.card+1]) k∈c:=fun {i j} hij hj cn=>by
       have bi:(d^[c.card+1]) k=(d^[i+(c.card+1 - j)]) k:=by
        have h1:c.card+1=(c.card+1 - j)+j:=by omega
        have h2:i+(c.card+1 - j)=(c.card+1 - j)+i:=by omega
        have e1:(d^[c.card+1]) k=(d^[c.card+1 - j]) ((d^[j]) k):=by
         conv_lhs=>rw[h1]
         exact Wa d (c.card+1 - j) j k
        have e2:(d^[i+(c.card+1 - j)]) k=(d^[c.card+1 - j]) ((d^[i]) k):=by
         rw[h2];exact Wa d (c.card+1 - j) i k
        rw[e1,←cn,e2]
       rw[bi];exact I _ (by omega)
      rcases Wp a b with h|h|h
      · exact w h (by omega) bn
      · exact YX h b1
      · exact w h (by omega) bn.symm
   have V:∀t x,(∀m<t,(d^[m]) x∈c)→e t x=∅:=by
    intro t;induction t with
    | zero=>exact fun _ _=>rfl
    | succ t ih=>
     intro x hx;dsimp only[e];have h0:x∈c:=hx 0 (Nat.zero_lt_succ t);rw[W2 h0]
     exact ih (d x) fun m hm=>by have:=hx (m+1) (Nat.succ_lt_succ hm);rwa[Wd]at this
   have h1:=V (c.card+1) k fun m hm=>ab m (by omega)
   have h2:=V (c.card+1) (d k) fun m hm=>by
    have:=ab (m+1) (by omega);rwa[Wd]at this
   exact h1.trans h2.symm
  · have cm:∃m≤c.card,(d^[m]) k∉c:=Q4 fun h=>I fun m hm=>Q4 fun hn=>h ⟨m,hm,hn⟩
    have aJ:∀o l x,∀m,m<o→m<l→(d^[m]) x∉c→e o x=e l x:=by
     intro o l x m;revert o l x;induction m with
     | zero=>
      intro o l x h1 h2 hn;rcases Xs (by omega:o≠0)with⟨a,rfl⟩
      rcases Xs (by omega:l≠0)with⟨b,rfl⟩
      dsimp only[e];split_ifs with h1 <;> first|rfl|exact YX h1 hn
     | succ m ih=>
      intro o l x h1 h2 hn;rcases Xs (by omega:o≠0)with⟨a,rfl⟩
      rcases Xs (by omega:l≠0)with⟨b,rfl⟩
      change (if x∈c then e a (d x) else g x) =(if x∈c then e b (d x) else g x);by_cases av:x∈c
      · rw[W2 av,W2 av]
        exact ih a b (d x) (by omega) (by omega)
         (by rwa[Wd]at hn)
      · rw[W3 av,W3 av]
    rcases cm with⟨m,hm,bj⟩;have cp:0<m:=by
     rcases Yl m with rfl|hp
     · exact YX q bj
     · exact hp
    change (if k∈c then e c.card (d k) else g k)=e (c.card+1) (d k);rw[W2 q]
    exact aJ c.card (c.card+1) (d k) (m - 1) (by omega) (by omega)
     (by have he:m - 1+1=m:=by omega
         have ci:d^[m - 1] (d k)=d^[m] k:=by conv_rhs=>rw[←he,Wd]
         rw[ci];exact bj)
 have ai:∀t k,e t k∈ba:=by
  intro t;induction t with
  | zero=>exact fun _=>dV
  | succ t ih=>
   intro k;change (if k∈c then e t (d k) else g k)∈ba;split_ifs
   · exact ih (d k)
   · exact a0 k
 let f:=e (c.card+1);rcases fd N f (fun k _=>ai (c.card+1) k)with⟨hs',hlen,happ⟩
 refine⟨dR N f,hs',(eD hs hs').mpr ⟨hlen.symm▸bm,fun k q=>?_⟩,hlen,fun k q=>?_,fun k q=>?_⟩
 · rw[happ k (Wn q bm)];change (if k∈c then _ else g k)=_
   rw[W3 fun h=>Nat.not_lt.mpr (L k h) q];dsimp only[g];rw[W2 q]
 · rw[happ k (aj k q)];change (if k∈c then _ else g k)=_;rw[W3 (aL k q)];dsimp only[g]
   rw[W3 (Nat.not_lt.mpr (P k q)),W2 q]
 · rw[happ k (y k q).1,happ (d k) (y k q).2];exact aF k q
private lemma iK{s:Z.{u}}(hs:s∈bk ba) (m:ℕ)(b:Fin m→Finset (ℕ × ℕ))
 (y:∀r:Fin m,bP s+2*m<(b r).card)
 (ai:∀r p,p∈b r→p.1≠p.2)
 (x:∀r p q,p∈b r→q∈b r→p.1=q.1→p=q) :
 ∃s'∈bk ba,s⊆s'∧∀r:Fin m,∃p∈b r,p.1<bP s'∧p.2<bP s'∧Y s' (aS p.1)≠Y s' (aS p.2):=by
 let n:=bP s;have bj:=cC hs;have av:∀k≤m,∃(F:Finset ℕ)(g:ℕ→Z.{u}),(∀i<n,i∈F∧g i=Y s (aS i))∧
  (∀i∈F,g i∈ba)∧F.card≤n+2*k∧
  ∀(r:Fin m),r.1<k→∃p∈b r,p.1∈F∧p.2∈F∧g p.1≠g p.2:=by
  intro k;induction k with
  | zero=>
   refine fun _=>⟨WP n,fun i=>if i<n then Y s (aS i) else ∅,fun i d=>⟨WR.mpr d,W2 d⟩,fun i d=>by
    have a2:=WR.mp d;dsimp only;rw[W2 a2];exact aX bj (bH.mpr a2),
    by rw[Yj];omega,fun _ h=>by omega⟩
  | succ k ih=>
   intro bo;obtain⟨F,g,c,l,hFc,e⟩:=ih (by omega)
   let r:Fin m:=⟨k,bo⟩
   classical
   have bn:F.card<((b r).image Prod.fst).card:=by
    rw[Finset.card_image_of_injOn fun p V q hq he=>x r p q V hq he];have:=y r;omega
   obtain⟨a,cn,cm⟩:=Finset.exists_mem_notMem_of_card_lt_card bn;obtain⟨p,V,rfl⟩:=Wg.mp cn
   have ab:p.1≠p.2:=ai r p V;let L:=if p.2∈F then g p.2 else ∅;let P:=if L=∅ then aS 1 else ∅
   have bi:L∈ba:=by
    dsimp only[L];split_ifs with h
    · exact l p.2 h
    · exact dV
   have ci:P∈ba:=by
    dsimp only[P];split_ifs
    · exact gJ
    · exact dV
   have cs:P≠L:=by
    rcases fe.mp bi with h0|w
    · dsimp only[P];rw[h0,W2 rfl];exact eQ.symm
    · dsimp only[P];rw[w,W3 eQ.symm];exact eQ
   let F':=YW p.1 (YW p.2 F);let I:ℕ→Z.{u}:=fun i=>if i∈F then g i else if i=p.1 then P else L
   have j:∀i∈F,I i=g i:=fun i d=>W2 d;have aJ:I p.1=P:=by dsimp only[I];rw[W3 cm,W2 rfl]
   have aF:I p.2=L:=by
    dsimp only[I,L];split_ifs with w h2
    · rfl
    · exact YX h2.symm ab
    · rfl
   have aL:F'.card≤n+2*(k+1):=by
    have c1:=Finset.card_insert_le p.1 (YW p.2 F)
    have c2:=Finset.card_insert_le p.2 F;dsimp only[F'];omega
   refine⟨F',I,fun i d=>⟨We (We (c i d).1),(j i (c i d).1).trans (c i d).2⟩,fun i d=>by
    dsimp only[I];split_ifs with w h2
    · exact l i w
    · exact ci
    · exact bi,
    aL,fun r' bm=>?_⟩
   rcases X0.mp bm with aj|ch
   · obtain⟨q,hq,a1,a0,cp⟩:=e r' aj;exact⟨q,hq,We (We a1),We (We a0),by
      rwa[j q.1 a1,j q.2 a0]⟩
   · have hrr:r'=r:=Wx ch;subst hrr;exact⟨p,V,Wf _ _,
      We (Wf _ _),by rwa[aJ,aF]⟩
 obtain⟨F,g,c,l,_,e⟩:=av m (Yq m)
 classical
 let N:=max n (F.sup id+1);let f:ℕ→Z.{u}:=fun i=>if i∈F then g i else ∅
 have o:∀i∈F,i<N:=fun i d=>by have:=Yh (f:=id) d;dsimp only[id]at this;omega
 rcases fd N f (fun i _=>by
  dsimp only[f];split_ifs with h
  · exact l i h
  · exact dV)with⟨hs',hlen,happ⟩
 refine⟨dR N f,hs',(eD hs hs').mpr ⟨by omega,fun i d=>?_⟩,fun r=>?_⟩
 · rw[happ i (by omega)];dsimp only[f];rw[W2 (c i d).1,(c i d).2]
 · obtain⟨p,V,w,h2,hne⟩:=e r r.2;refine⟨p,V,hlen.symm▸o p.1 w,hlen.symm▸o p.2 h2,?_⟩
   rw[happ p.1 (o p.1 w),happ p.2 (o p.2 h2)];dsimp only[f];rwa[W2 w,W2 h2]
private lemma ZM.w{M:Set Z.{u}}(e:ZM M){k:ℕ} {A B:Z.{u}}(o:A∈M)(n:B∈M){g:Z.{u}→Z.{u}}
 (j:∀x∈A,g x∈B)(a:Fin k→Z.{u})(f:∀i,a i∈M)
 {P:(Fin (k+2)→Z.{u})→Prop}(l:bs M P)
 (b:∀x∈A,∀y∈M,g x=y↔P (W9 y (W9 x a))) :
 aV A g∈M:=
 e.m o a f g (fun x c=>e.T n (j x c)) (b0 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 i))))) l)
  fun x c y d=>⟨fun h=>((b x c y d).mpr (by
   convert h using 1;funext i;refine Wk rfl (Wk rfl (fun _=>rfl)) i)).symm,
   fun h=>by
    have p:=(b x c y d).mp h.symm;convert p using 1;funext i;refine Wk rfl (Wk rfl (fun _=>rfl)) i⟩
private lemma ZM.aK{M:Set Z.{u}}(m:ZM M){k:ℕ} {A:Z.{u}}(n:A∈M){g:Z.{u}→Z.{u}}(c:∀x∈A,g x∈M)
 (a:Fin k→Z.{u})(f:∀i,a i∈M)
 {P:(Fin (k+2)→Z.{u})→Prop}(j:bs M P)
 (b:∀x∈A,∀y∈M,g x=y↔P (W9 y (W9 x a))) :
 bt g A∈M:=
 m.l n a f g c (b0 (Wk 1 (Wk 0 (fun i=>(Z7 (Z7 i))))) j) fun x e y d=>⟨fun h=>((b x e y d).mpr (by
  convert h using 1;funext i;refine Wk rfl (Wk rfl (fun _=>rfl)) i)).symm,
  fun h=>by
   have o:=(b x e y d).mp h.symm;convert o using 1;funext i;refine Wk rfl (Wk rfl (fun _=>rfl)) i⟩
private lemma ZM.M{M:Set Z.{u}}(c:ZM M) {x:Z.{u}}(b:{z:Z.{u}|z∈x}.Finite)(a:∀z∈x,z∈M) :
 x∈M:=c.I a b
private lemma cS{A x y:Z.{u}}{g:Z.{u}→Z.{u}} (h:O x y∈aV A g):y=g x:=by
 obtain⟨_,_,a⟩:=jp h;rcases Xj a with⟨rfl,rfl⟩;rfl
private lemma bV{f A B a b:Z.{u}}(c:Qq f A B)(d:a∈A) :O a b∈f↔Y f a=b:=(a4 c d).trans eq_comm
private lemma dC{f A B x y:Z.{u}}(d:Qq f A B) (h:O x y∈f):x∈A∧y∈B:=by
 obtain⟨a,g,b,e,c⟩:=d.1 _ h;rcases Xj c with⟨rfl,rfl⟩;exact⟨g,e⟩
private lemma fB{f A B d:Z.{u}}(e:Qq f A B)(a:d⊆A) :Qq (be f d) d B:=⟨fun _ g=>by
 rcases bJ.mp g with⟨c,x,b,y,rfl⟩;exact⟨x,b,y,(dC e c).2,rfl⟩,
 fun x b=>⟨Y f x,bJ.mpr ⟨a6 e (a b),x,b,_,rfl⟩,fun _ h=>(a4 e (a b)).mp (bJ.mp h).1⟩⟩
private lemma e5{f A B d x:Z.{u}}(c:Qq f A B)(a:d⊆A) (b:x∈d):Y (be f d) x=Y f x:=
 (bV (fB c a) b).mp (bJ.mpr ⟨a6 c (a b),x,b,_,rfl⟩)
private lemma fc(n:ℕ):{x:Z.{u}|x∈aS n}.Finite:=((WP n).finite_toSet.image aS).subset fun _ a=>by
 obtain⟨k,b,rfl⟩:=jC a;exact⟨k,WU.mpr (WR.mpr b),rfl⟩
private lemma dB{n:ℕ}{x:Z.{u}}(h:x∈aS n) :∃k,x=aS k∧k<n:=by obtain⟨k,a,rfl⟩:=jC h;exact⟨k,rfl,a⟩
private lemma cg(j k:ℕ):j<k↔aS j∈aS k:=bH.symm
private lemma gn{M:Set Z.{u}}{n:ℕ}(a:Fin n) :bs M (fun v=>∀x∈M,x∉v a):=bl (bM (aZ 0 a.succ))
private def jn(x:Z.{u}):Prop:=x.IsOrdinal∧(x=∅∨∃y∈x,x=bD y)∧∀z∈x,z=∅∨∃y∈z,z=bD y
private lemma iG{x:Z.{u}}:jn x↔x∈Q:=by
 constructor
 · rintro⟨h,b,d⟩;by_contra i;rcases cA h dH with j|rfl|l
   · exact i j
   · rcases b with c|⟨y,n,c⟩
     · have f:=bc.{u} 0;rw[c]at f;exact Qe _ f
     · obtain⟨k,rfl⟩:=(bL _).mp n;have e:=bc.{u} (k+1);rw[c]at e;exact Ym (k+1) (bH.mp e)
   · rcases d Q l with c|⟨y,n,c⟩
     · have f:=bc.{u} 0;rw[c]at f;exact Qe _ f
     · obtain⟨k,rfl⟩:=(bL _).mp n;have e:=bc.{u} (k+1);rw[c]at e;exact Ym (k+1) (bH.mp e)
 · intro g;obtain⟨k,rfl⟩:=(bL _).mp g;have a:∀m,aS m=∅∨∃y∈aS m,aS m=bD y:=
    fun m=>match m with
     | 0=>Q8 rfl
     | m+1=>Q9 ⟨aS m,c3.mpr (Q8 rfl),rfl⟩
   exact⟨ek k,a k,fun z o=>by obtain⟨m,_,rfl⟩:=jC o;exact a m⟩
private lemma gS{M:Set Z.{u}}(d:ZM M){n:ℕ}(a:Fin n) :bs M (fun v=>v a∈Q):=by
 have g:∀{m:ℕ}(z:Fin m),bs M (fun v=>v z=∅∨∃y∈v z,v z=bD y):=
  fun z=>b7 (c4 d z) (bp d z (eX d z.succ 0))
 have f:bs M (fun v:Fin n→Z.{u}=>(v a).IsOrdinal):=cN (aT (bT d a (da d 0 a.succ))
  (bT d a (bT d a.succ (bT d (Z7 (Z7 a)) (bE (aZ 2 1) (bE (aZ 1 0) (aZ 2 0)))))))
  fun _ _=>⟨fun⟨htr,h3⟩=>⟨fun y i z h=>htr y i h,
   fun {x y z} c b e=>h3 x (htr y (htr z e b) c) y (htr z e b) z e c b⟩,
   fun j=>⟨fun y i=>Xq.isTransitive j y i,fun _ _ _ _ _ h c b=>j.mem_trans' c b h⟩⟩
 exact cN (aT f (aT (g a) (bT d a (g 0)))) fun _ _=>iG
private def bz(a c:Z.{u}):Prop:=∃b,O c b∈a
private lemma d4{M:Set Z.{u}}(d:ZM M){n:ℕ}(c f:Fin n) :bs M (fun e=>bz (e c) (e f)):=
 cN (aU (aY d c.succ f.succ 0)) fun _ g=>⟨fun⟨b,_,h⟩=>⟨b,h⟩,fun⟨b,h⟩=>⟨b,(d.a (d.T (g c) h)).2,h⟩⟩
private lemma c5{A B g f b:Z.{u}}(i:g∈bX A B) (h:O f b∈g):f∈A∧b∈B∧Y g f=b:=by
 rcases ca.mp i with⟨e,_,c⟩;obtain⟨a,n,b1,l,m⟩:=jt (e h);rcases Xj m with⟨k,j⟩
 have d:∃y,O f y∈g:=⟨b,h⟩;refine⟨k.symm▸n,j.symm▸l,?_⟩;unfold Y;rw[W0 d];exact c f (Q3 d) b (Q2 d) h
private lemma eB{A B c d:Z.{u}}(e:c∈bX A B) (h:bz c d):d∈A∧Y c d∈B∧O d (Y c d)∈c:=by
 rcases h with⟨b,g⟩;rcases c5 e g with⟨i,f,a⟩;exact⟨i,a▸f,a▸g⟩
private lemma cX{s k:Z.{u}}(c:s∈bk ba) :bz s k↔k∈aS (bP s):=by
 have a:=cC c;exact⟨fun⟨b,hb⟩=>(dC a hb).1,fun d=>⟨Y s k,a6 a d⟩⟩
private noncomputable def eC(A a:Z.{u}):Z.{u}:=K (bz a) A
private lemma eK{A B e:Z.{u}}(c:e∈bX A B) :eC A e∈cP A:=by
 rcases ca.mp c with⟨_,a,_⟩;refine bS.mpr ⟨fun _ h=>(Xh h).1,?_⟩
 exact(a.image bg).subset fun f d=>by obtain⟨_,b,g⟩:=Xh d;exact⟨O f b,g,bh f b⟩
private def cV(e s c b a:Z.{u}):Prop:=bz b a∨bz s (Y (Y e c) a)
private noncomputable def ce(e s c b a:Z.{u}):Z.{u}:=@ite _ (bz b a) (Q0 _)
 (Y b a) (Y s (Y (Y e c) a))
private lemma gw{A e s g d c b:Z.{u}} (m:s∈bk ba)(f:d∈bX A ba) (q:cV e s g d c) :ce e s g d c=b↔
 O c b∈d∨(¬bz d c∧(Y (Y e g) c).pair b∈s):=by
 unfold ce;by_cases h:bz d c
 · rw[W2 h];rcases eB f h with⟨_,_,p⟩;exact⟨fun j=>Q8 (j▸p),
    fun a=>a.elim (fun k=>(c5 f k).2.2) (fun l=>YX h l.1)⟩
 · rw[W3 h];have i:bz s (Y (Y e g) c):=q.resolve_left h;have n:=(cX m).mp i;have o:=cC m
   exact⟨fun j=>Q9 ⟨h,j▸a6 o n⟩,fun a=>a.elim (fun k=>YX ⟨b,k⟩ h) (fun l=>(bV o n).mp l.2)⟩
private lemma fG{e s j i d f:Z.{u}} (l:s∈bk ba)(c:j∈bk ba)(a:s⊆j) (n:cV e s i d f) :
 cV e j i d f∧ce e j i d f=ce e s i d f:=by
 unfold ce;by_cases h:bz d f
 · exact⟨Q8 h,by rw[W2 h,W2 h]⟩
 · rcases n.resolve_left h with⟨b,g⟩;have m:=(dC (cC l) g).1;have k:=(dC (cC c) (a g)).1
   refine⟨Q9 ⟨b,a g⟩,?_⟩;rw[W3 h,W3 h];exact((bV (cC c) k).mp (a g)).trans ((bV (cC l) m).mp g).symm
private noncomputable def dI(e s d c:Z.{u}):Z.{u}:=K (fun z=>¬ ∃a b:Z.{u},z=O a b∧
 (Y (Y e d) a).pair b∈s) c
private lemma gk{e s c f:Z.{u}} (V:s∈bk ba)(j:f∈bX c ba) :dI e s c f∈bX c ba∧
 (∀a b:Z.{u},O a b∈dI e s c f→(Y (Y e c) a).pair b∉s)∧
 (∀a:Z.{u},cV e s c (dI e s c f) a↔cV e s c f a)∧
 (∀a:Z.{u},cV e s c f a→ce e s c (dI e s c f) a=ce e s c f a):=by
 rcases ca.mp j with⟨n,o,i⟩;have p:dI e s c f∈bX c ba:=ca.mpr ⟨fun z q=>n (Xh q).1,
  o.subset fun z q=>(Xh q).1,
  fun x m l w k=>i x m l (Xh w).1 (Xh k).1⟩
 refine⟨p,fun a b q d=>(Xh q).2 ⟨a,b,rfl,d⟩,fun a=>⟨fun y=>y.elim (fun⟨b,h⟩=>Q8 ⟨b,(Xh h).1⟩) Q9,
  fun y=>y.elim (fun⟨b,h⟩=>?_) Q9⟩,
  fun a y=>?_⟩
 · by_cases d:(Y (Y e c) a).pair b∈s
   · exact Q9 ⟨b,d⟩
   · refine Q8 ⟨b,Xi ⟨h,?_⟩⟩
     rintro⟨I,b',P,g⟩;rcases Xj P with⟨rfl,rfl⟩;exact d g
 · unfold ce;by_cases w:bz (dI e s c f) a
   · rcases w with⟨b,h⟩;have k:bz f a:=⟨b,(Xh h).1⟩;rw[W2 ⟨b,h⟩,W2 k];exact(c5 p h).2.2.trans
      (c5 j (Xh h).1).2.2.symm
   · rw[W3 w];by_cases k:bz f a
     · rw[W2 k];rcases eB j k with⟨_,_,L⟩;have d:(Y (Y e c) a).pair (Y f a)∈s:=by
        by_contra hn;refine w ⟨Y f a,Xi ⟨L,?_⟩⟩;rintro⟨I,b',P,g⟩;rcases Xj P with⟨rfl,rfl⟩
        exact hn g
       have hk:=(dC (cC V) d).1;exact(bV (cC V) hk).mp d
     · rw[W3 k]
private lemma gP{M:Set Z.{u}}(c:ZM M){n:ℕ}(p A B:Fin n) :bs M (fun e=>e p∈bX (e A) (e B)):=cN (aT
 (bT c p (bp c A.succ (bp c (Z7 (Z7 B)) (bx c 2 1 0))))
 (aT (bl (bE (aZ 0 p.succ) (bl (bE (aZ 0 (Z7 (Z7 p))) (bl (bl (bl (bE (bx c 4 2 1)
  (bE (bx c 3 2 0) (cJ 1 0))))))))))
  (aU (aT (gS c 0) (aU (aT (eI c 0 1 (Z7 (Z7 p))) (bT c (Z7 (Z7 p)) (bp c 2 (aY c 2 0 1)))))))))
 fun e he=>by
  rw[ca];refine⟨fun⟨hsub,huniq,m,_,hmom,f,_,s,hsurj⟩=>?_,fun⟨hsub,hfin,huniq⟩=>?_⟩
  · obtain⟨k,rfl⟩:=(bL _).mp hmom;refine⟨fun z o=>by
     obtain⟨a,ha,b,hb,w⟩:=hsub z o;exact js ⟨a,ha,b,hb,w⟩,
     ((fc k).image (Y f)).subset fun z o=>by obtain⟨i,ab,aL⟩:=hsurj z o;exact⟨i,ab,(bV s ab).mp aL⟩,
     fun x g d h1 h2=>by
      have P:=c.T (he p) h1;have L:=c.T (he p) h2;rcases c.a P with⟨aj,I⟩
      exact huniq _ P h1 _ L h2 x aj g I d (c.a L).2 rfl rfl⟩
  · let l:=hfin.toFinset.toList
    let f:=aV (aS l.length) (fun i=>@dite _ (bK i<l.length) (Q0 _)
     (fun h=>l.get ⟨bK i,h⟩) (fun _=>∅))
    have s:Qq f (aS l.length) (e p):=bA fun i y=>by
     obtain⟨j,rfl,hj⟩:=dB y;have q:bK (aS j)<l.length:=by rwa[cI]
     rw[W0 q];exact hfin.mem_toFinset.mp (Wl.mp (X6 l ⟨_,q⟩))
    have a1:f∈M:=c.M (((fc l.length).image _).subset fun z o=>by
     obtain⟨i,y,rfl⟩:=jp o;exact⟨i,y,rfl⟩)
     fun z o=>by
      obtain⟨i,y,rfl⟩:=jp o;exact c.f (c.t _ c.b i (Xq.isTransitive dH _ (bc _) y))
       (c.T (he p) ((dC s (jo ⟨i,y,rfl⟩)).2))
    refine⟨fun z o=>by
     obtain⟨a,ha,b,hb,w⟩:=jt (hsub o);exact⟨a,ha,b,hb,w⟩,
     fun z1 _ h1 z2 _ h2 x _ g _ d _ aF av=>huniq x g d ((show z1=O x g from aF)▸h1) ((show z2=O x
      d from av)▸h2),
     aS l.length,c.i _,bc _,
     f,a1,s,fun z o=>?_⟩
    have ai:z∈l:=Wl.mpr (hfin.mem_toFinset.mpr o);obtain⟨⟨j,hj⟩,a0⟩:=X7.mp ai
    have q:bK (aS j)<l.length:=by rwa[cI]
    have V:aS j∈aS l.length:=(cg j l.length).mp hj;have aJ:O (aS j) z∈f:=jo ⟨aS j,V,
     W4 (O (aS j)) (by
      rw[←a0,W0 q];exact W4 l.get (Wx (cI j).symm))⟩
    exact⟨aS j,V,aJ⟩
private lemma dK{M:Set Z.{u}}(_hM:ZM M){e d i k:Z.{u}} (l:c6 M e)(a:d∈a9 M)(g:i∈d) :
 (∃j∈M,O d j∈e∧O i k∈j)↔Y (Y e d) i=k:=by
 have c:=l.2.1;have b:=(l.2.2.1 d a).1;have f:Y e d∈M:=(jv (aX c a)).1;exact⟨fun⟨j,_,h1,h2⟩=>by
  have h:=(bV c a).mp h1;exact(bV b g).mp (h▸h2),
  fun m=>⟨Y e d,f,a6 c a,m▸a6 b g⟩⟩
private lemma iJ{W:Set Z.{u}}(a:ZM W){n:ℕ}(s m:Fin n) :bs W (fun v=>∃f∈W,Qq f (v m) (v s)∧
 (∀i∈v m,∀j∈v m,∀y∈W,O i y∈f→O j y∈f→i=j)∧
 (∀y∈v s,∃i∈v m,O i y∈f)):=
 aU (aT (eI a 0 m.succ s.succ) (aT (bT a m.succ (bT a (Z7 (Z7 m)) (bl
  (bE (aY a 3 2 0) (bE (aY a 3 1 0) (cJ 2 1))))))
  (bT a s.succ (bp a (Z7 (Z7 m)) (aY a 2 0 1)))))
private lemma f6{W:Set Z.{u}}(P:ZM W){s:Z.{u}} (aj:s∈W)(a:{x:Z.{u}|x∈s}.Finite)(k:ℕ) :
 (∃f∈W,Qq f (aS k) s∧(∀i∈aS k,∀j∈aS k,∀y∈W,O i y∈f→O j y∈f→i=j)∧(∀y∈s,∃i∈aS k,O i y∈f))↔cT s=k:=by
 rw[eE a];constructor
 · rintro⟨f,_,c,ab,o⟩;let g:Fin k→Z.{u}:=fun i=>Y f (aS i.1)
   have l:∀i:Fin k,g i∈a.toFinset:=fun i=>a.mem_toFinset.mpr (aX c ((cg i.1 k).mp i.2))
   have I:Wc g:=fun i j a2=>by
    have d:=(cg i.1 k).mp i.2;have w:=(cg j.1 k).mp j.2;have a0:O (aS j.1) (g i)∈f:=a2▸a6 c w
    have bm:=ab _ d _ w (g i) (P.T aj (aX c d)) (a6 c d) a0
    exact Wx (by simpa only[cI] using W4 bK bm)
   have bo:a.toFinset=@Finset.image _ _ (Q5 _) g WQ:=by
    ext y;rw[a.mem_toFinset,@Wg _ _ (Q5 _)];exact⟨fun hy=>by
     obtain⟨i,d,q⟩:=o y hy;obtain⟨j,rfl,p⟩:=dB d;exact⟨⟨j,p⟩,WS _,(bV c d).mp q⟩,
     fun⟨i,_,d⟩=>d▸a.mem_toFinset.mp (l i)⟩
   have bn:a.toFinset.card=(WQ:Finset (Fin k)).card:=
    (Finset.card_bij (fun(i:Fin k) _=>g i) (fun i _=>l i) (fun _ _ _ _ h=>I h) (fun y hy=>by
     obtain⟨i,d,q⟩:=o y (a.mem_toFinset.mp hy);obtain⟨j,rfl,p⟩:=dB d
     exact⟨⟨j,p⟩,WS _,(bV c d).mp q⟩)).symm
   rw[bn,Finset.card_fin]
 · intro L;let n:=a.toFinset.toList;have m:n.length=k:=by rw[Finset.length_toList,L]
   have aJ:n.Nodup:=Finset.nodup_toList _;let f:=aV (aS k) (fun i=>@dite _ (bK i<n.length) (Q0 _)
    (fun h=>n.get ⟨bK i,h⟩) (fun _=>∅))
   have c:Qq f (aS k) s:=bA fun i d=>by
    obtain⟨j,rfl,w⟩:=dB d;have e:bK (aS j)<n.length:=by rw[cI,m];exact w
    rw[W0 e];exact a.mem_toFinset.mp (Wl.mp (X6 n ⟨_,e⟩))
   have bj:f∈W:=P.M (((fc k).image _).subset fun z hz=>by
    obtain⟨i,d,rfl⟩:=jp hz;exact⟨i,d,rfl⟩)
    fun z hz=>by
     obtain⟨i,d,rfl⟩:=jp hz;exact P.f (P.t _ P.b i (Xq.isTransitive dH _ (bc k) d))
      (P.T aj (dC c (jo ⟨i,d,rfl⟩)).2)
   refine⟨f,bj,c,fun i d j w y _ q aL=>?_,fun y hy=>?_⟩
   · obtain⟨i1,rfl,bi⟩:=dB d;obtain⟨j1,rfl,a1⟩:=dB w
     have aF:bK (aS i1)<n.length:=by rw[cI,m];exact bi
     have e:bK (aS j1)<n.length:=by rw[cI,m];exact a1
     have h1:n.get ⟨_,aF⟩=y:=by have:=(bV c d).mp q;rw[bw d,W0 aF]at this;exact this
     have h2:n.get ⟨_,e⟩=y:=by have:=(bV c w).mp aL;rw[bw w,W0 e]at this;exact this
     have ai:=(YN.get_inj_iff aJ).mp (h1.trans h2.symm);have V:i1=j1:=by
      have:=W4 Fin.val ai;simpa only[cI] using this
     exact W4 aS V
   · obtain⟨⟨j,w⟩,rfl⟩:=X7.mp (Wl.mpr (a.mem_toFinset.mpr hy));have p:j<k:=m▸w
     have av:=(cg j k).mp p;have e:bK (aS j)<n.length:=by rw[cI];exact w
     refine⟨aS j,av,jo ⟨aS j,av,W4 (O _) ?_⟩⟩;rw[W0 e];exact W4 n.get (Wx (cI j).symm)
private lemma ZM.am{W:Set Z.{u}}(d:ZM W) {I X F:Z.{u}}(p:I∈W)(P:¬QC W I)(L:X∈W)
 (V:F∈W)(f:Qq F I (cP X)) :
 ∃(k:ℕ)(q:Z.{u}),q∈W∧q⊆I∧¬QC W q∧∀g∈q,cT (Y F g)=k:=by
 have y:aV I (fun g=>aS (cT (Y F g)))∈W:=by
  refine d.w p d.b (fun g a=>bc _) ![F] (Ya (V)) (aT (gS d 0) (aU (aT (aY d 3 2 0) (iJ d 0 1))))
   fun g a m _=>?_
  have e:=(jJ (aX f a)).2;have i:Y F g∈W:=d.M e fun x hx=>d.T L ((jJ (aX f a)).1 hx)
  refine⟨fun h=>⟨h▸bc _,Y F g,i,a6 f a,h▸(f6 d i e _).mpr rfl⟩,fun⟨hmw,s,_,hγs,hbij⟩=>?_⟩
  obtain⟨k,rfl⟩:=(bL _).mp hmw;have hseq:=(bV f a).mp hγs;subst hseq
  exact W4 aS ((f6 d i e k).mp hbij)
 obtain⟨c,hc,l,n⟩:=d.ao p P d.b d.D y (bA fun _ _=>bc _);obtain⟨k,rfl⟩:=(bL _).mp hc
 refine⟨k,_,l,fun _ h=>(Xh h).1,n,fun g a=>?_⟩;rcases Xh a with⟨j,o⟩;rw[bw j]at o
 simpa only[cI] using W4 bK o
private lemma ZM.ap{W:Set Z.{u}}(p:ZM W) {I C:Z.{u}}(j:I∈W)(k:¬QC W I)
 (l:C∈W)(m:QC W C)(f:Z.{u}→Z.{u})
 (i:∀d∈I,f d∈C)(g:aV I f∈W) :
 ∃c∈C,∃n∈W,n⊆I∧¬QC W n∧∀d∈n,f d=c:=by
 obtain⟨c,o,a,b⟩:=p.ao j k l m g (bA i);exact⟨c,o,_,a,fun _ h=>(Xh h).1,b,fun d e=>by
  rcases Xh e with⟨hγI,heq⟩;rwa[bw hγI]at heq⟩
private lemma dO{W:Set Z.{u}}(a:ZM W):ba∈W:=a.t _ a.b _ (bc 2)
private lemma fS{W:Set Z.{u}}(a:ZM W) :QC W ba:=a.H (dO a)
 (fun _ h=>Xq.isTransitive dH _ (bc 2) h) a.D
private lemma dN{W:Set Z.{u}}(a:ZM W) :bk ba∈W∧QC W (bk ba):=⟨a.G (dO a),a.ax (dO a) (fS a)⟩
private lemma ZM.az{W:Set Z.{u}}(i:ZM W) {A:Z.{u}}(P:A∈W)(V:¬QC W A) :∃f∈W,Qq f (a9 W) A∧
 ∀y∈a9 W,∀w∈a9 W,Y f y=Y f w→y=w:=by
 obtain⟨Γ,ab,e,f,q,b,g,d⟩:=i.al P;have a:a9 W⊆Γ:=by
  rcases cA e i.n with I|rfl|L
  · exfalso;refine V ?_
    have k:=(i.c.mp I).2.2;exact i.E k q b fun x hx=>by obtain⟨ξ,l,he⟩:=d x hx;exact⟨ξ,l,he▸a6 b l⟩
  · exact fun _ h=>h
  · exact fun x hx=>Xq.isTransitive e _ L hx
 refine⟨be f (a9 W),i.p q i.j,fB b a,fun y o w m s=>?_⟩;rw[e5 b a o,e5 b a m]at s
 exact g y (a o) w (a m) s
private lemma ZM.ad{W:Set Z.{u}}(_hW:ZM W) {I:Z.{u}}(c:¬QC W I):∃x,x∈I:=by
 by_contra a;have b:I=∅:=Qx fun x=>⟨fun d=>Q7 (a ⟨x,d⟩),fun d=>(Qe x d).elim⟩;exact c (b▸Q8 rfl)
private lemma ZM.aA{W:Set Z.{u}}(g:ZM W) {I B:Z.{u}}(c:I∈W)(d:¬QC W I)
 (_hBW:B∈W)(e:QC W B):∃x∈I,x∉B:=by
 exact Q4 fun b=>d (g.H c (fun x f=>Q4 fun a=>b ⟨x,f,a⟩) e)
private lemma ZM.aN{W:Set Z.{u}}(m:ZM W) {s:Z.{u}}(l:s∈W)(c:{z:Z.{u}|z∈s}.Finite) :QC W s:=by
 by_cases h0:s=∅
 · exact Q8 h0
 · obtain⟨e,a⟩:=d0 h0;obtain⟨f,I,d,_,j⟩:=(f6 m l c c.toFinset.card).mpr (eE c)
   let k:=c.toFinset.card;let g:=aV Q (fun n=>@ite _ (n∈aS k) (Q0 _) (Y f n) e)
   have x:g∈W:=m.w m.b l
    (fun n _=>by split_ifs with h;exact aX d h;exact a)
    ![aS k,f,e]
    (V3 (m.t _ m.b _ (bc k)) I (m.T l a))
    (b7 (aT (aZ 1 2) (aY m 3 1 0)) (aT (bM (aZ 1 2)) (cJ 0 4)))
    fun n _ y _=>by
     split_ifs with h
     · exact⟨fun o=>Q8 ⟨h,(bV d h).mpr o⟩,
        fun L=>L.elim (fun V=>(bV d h).mp V.2) (fun P=>Q7 (P.1 h))⟩
     · exact⟨fun o=>Q9 ⟨h,o.symm⟩,fun L=>L.elim (fun V=>Q7 (h V.1)) (fun P=>P.2.symm)⟩
   refine Q9 ⟨g,x,bA fun n _=>by
    split_ifs with h;exact aX d h;exact a,
    fun y o=>?_⟩
   obtain⟨i,p,q⟩:=j y o;exact⟨i,Xq.isTransitive dH _ (bc k) p,jo ⟨i,Xq.isTransitive dH _ (bc k) p,
    W4 (O i) ((W2 p).trans ((bV d p).mp q)).symm⟩⟩
private lemma ZM.aC{W:Set Z.{u}}(f:ZM W) {A B:Z.{u}}(m:A∈W)(l:B∈W)
 (q:QC W A)(p:QC W B):QC W (A∪B):=by
 have a:({A,B}:Z.{u})∈W:=f.y m l;have i:QC W ({A,B}:Z.{u}):=by
  let g:=aV Q (fun n=>@ite _ (n=∅) (Q0 _) A B);have o:g∈W:=f.w f.b a
   (fun _ _=>by split_ifs <;> simp)
   ![A,B] (V2 m l)
   (b7 (aT (gn 1) (cJ 0 2)) (aT (bM (gn 1)) (cJ 0 3)))
   fun n V y _=>by
    split_ifs with h
    · exact⟨fun e=>Q8 ⟨fun x _ c=>Qe x (h▸c),e.symm⟩,fun s=>s.elim (fun L=>L.2.symm)
       (fun I=>Q7 (I.1 fun x _ c=>Qe x (h▸c)))⟩
    · have k:¬ ∀x∈W,x∉n:=fun j=>h (Qx fun x=>⟨fun c=>Q7 (j x (f.t _ f.b x
       (Xq.isTransitive dH _ V c)) c),
       fun c=>(Qe x c).elim⟩)
      exact⟨fun e=>Q9 ⟨k,e.symm⟩,fun s=>s.elim (fun L=>Q7 (k L.1)) (fun I=>I.2.symm)⟩
  refine Q9 ⟨g,o,bA fun _ _=>by split_ifs <;> simp,fun y e=>?_⟩
  rcases Y1 e with rfl|d
  · exact⟨∅,bc 0,jo ⟨∅,bc 0,W4 (O ∅) (W2 rfl).symm⟩⟩
  · rw[Q1.mp d];exact⟨aS 1,bc 1,jo ⟨aS 1,bc 1,W4 (O (aS 1)) (W3 eQ.symm).symm⟩⟩
 have hU:({A,B}:Z.{u}).sUnion=A∪B:=by ext x;simp
 rw[←hU];exact f.P a i fun y e=>by
  rcases Y1 e with rfl|d
  · exact q
  · exact(Q1.mp d)▸p
private lemma dl{W:Set Z.{u}}(c:ZM W){n:ℕ}(p a:Fin n) :bs W (fun e=>∃b∈W,e p=O (e a) b):=
 aU (bx c p.succ a.succ 0)
private lemma fN{W:Set Z.{u}}(c:ZM W){n:ℕ}(p b:Fin n) :bs W (fun e=>∃a∈W,e p=O a (e b)):=
 aU (bx c p.succ 0 b.succ)
private def hV(M:Set Z.{u})(e p:Z.{u}):Prop:=∃s∈bk ba,∃a∈a9 M,∃c∈bX a ba,p=O (O s a) c∧
 ∀d b:Z.{u},O d b∈c→(Y (Y e a) d).pair b∉s
private noncomputable def ct(M:Set Z.{u})(e:Z.{u}):Z.{u}:=K (hV M e)
 (bf (bf (bk ba) (a9 M)) (bX (a9 M) ba))
private lemma cw{M:Set Z.{u}}(w:ZM M){e p:Z.{u}} :p∈ct M e↔hV M e p:=
 Qs.trans ⟨fun h=>h.2,fun h=>by
  rcases h with⟨s,k,g,c,j,f,rfl,o⟩;have a:g⊆a9 M:=Xq.isTransitive w.n g c;have d:j∈bX (a9 M) ba:=by
   rcases ca.mp f with⟨I,y,x⟩;refine ca.mpr ⟨fun z m=>?_,y,x⟩;obtain⟨l,i,b,q,rfl⟩:=jt (I m)
   exact js ⟨l,a i,b,q,rfl⟩
  exact⟨js ⟨_,js ⟨s,k,g,c,rfl⟩,j,d,rfl⟩,s,k,g,c,j,f,rfl,o⟩⟩
private lemma ef{M:Set Z.{u}}(c:ZM M){e:Z.{u}} (V:c6 M e):ct M e∈M:=by
 have o:=(dN c).1;have y:=dO c;have g:=c.j;have x:=(c.A g y).1;have i:=c.d (c.d o g) x
 refine c.e i ![bk ba,a9 M,ba,e] (V4 o g y V.1) (bp c 1 (bp c 3 (aU (aT (gP c 0 1 6)
  (aT (aU (aT (bx c 0 3 2) (bx c 4 0 1))) (bT c 1 (bT c 7 (bE (aY c 2 1 0) (bM (aU (aT
   (aU (aT (aY c 11 5 0) (aY c 0 3 1)))
   (aY c 5 0 1))))))))))))
  fun p hp=>?_
 refine W6 fun s=>W5 fun hs=>W6 fun L=>W5 fun n=>Yt ⟨?_,?_⟩
 · rintro⟨I,_,m,⟨sa,_,h1,h2⟩,hn⟩
   have ab:p=O (O s L) I:=(show sa=O s L from h1)▸(show p=O sa I from h2)
   refine⟨I,m,ab,fun P b h q=>?_⟩;rcases c5 m h with⟨l,hb,_⟩;exact hn P l b hb h ⟨Y (Y e L) P,
    c.t _ c.b _ (aX (V.2.2.1 L n).1 l),
    (dK c V n l).mpr rfl,q⟩
 · rintro⟨I,m,rfl,hn⟩;have w:=(c.a (c.T i hp)).2;refine⟨I,w,m,⟨O s L,c.f (f7 c hs)
    (c.T g n),rfl,rfl⟩,fun P l b _ h ⟨k,_,hke,q⟩=>?_⟩
   exact hn P b h (((dK c V n l).mp hke)▸q)
private def f8(e f a c s d g:Z.{u}):Prop:=s⊆f∧d⊆a∧∀b∈d,(¬bz g b∧¬bz c b∧Y (Y e d) b=Y (Y e a) b)∨
 (cV e f d g b∧cV e f a c b∧ce e f d g b=ce e f a c b)
private noncomputable def gH(M:Set Z.{u})(e:Z.{u}):Z.{u}:=K (fun z=>∃f b a s d c:Z.{u},
 O (O f b) a∈ct M e∧O (O s d) c∈ct M e∧
 z=(O (O f b) a).pair (O (O s d) c)∧
 f8 e f b a s d c)
 (bf (ct M e) (ct M e))
private noncomputable def cU(M:Set Z.{u})(e:Z.{u}):Z.{u}:=O (ct M e) (gH M e)
private lemma cr{M:Set Z.{u}}{e p:Z.{u}} :QM (cU M e) p↔p∈ct M e:=
 ⟨fun⟨_,_,h,a⟩=>(Xj h).1▸a,fun a=>⟨_,_,rfl,a⟩⟩
private lemma db{M:Set Z.{u}}{e l p:Z.{u}} :QK (cU M e) l p↔∃g b a s f d:Z.{u},
 l=O (O g b) a∧p=O (O s f) d∧
 l∈ct M e∧p∈ct M e∧f8 e g b a s f d:=by
 constructor
 · rintro⟨_,_,k,_,_,h⟩;rcases Xj k with⟨rfl,rfl⟩;obtain⟨_,g,b,a,s,f,d,j,i,m,c⟩:=Xh h
   rcases Xj m with⟨rfl,rfl⟩;exact⟨g,b,a,s,f,d,rfl,rfl,j,i,c⟩
 · rintro⟨g,b,a,s,f,d,rfl,rfl,j,i,c⟩;exact⟨_,_,rfl,j,i,Xi ⟨js ⟨_,j,_,i,rfl⟩,g,b,a,s,f,d,j,i,rfl,c⟩⟩
private lemma fy{M:Set Z.{u}}(c:ZM M){n:ℕ} (e s f d a b:Fin n) :bs M (fun v=>O (v a) (v b)∈v d∨
 (¬bz (v d) (v a)∧∃k∈M,(∃g∈M,O (v f) g∈v e∧O (v a) k∈g)∧O k (v b)∈v s)):=
 b7 (aY c d a b) (aT (bM (d4 c d a)) (aU (aT (aU (aT (aY c (Z7 (Z7 e)) f.succ.succ 0)
  (aY c 0 a.succ.succ 1)))
  (aY c s.succ 0 b.succ))))
private lemma d6{M:Set Z.{u}}(l:ZM M){e s d g f b:Z.{u}} (m:c6 M e)(p:s∈bk ba)(c:d∈a9 M)
 (i:g∈bX d ba)(a:f∈d) :
 ((O f b∈g∨(¬bz g f∧∃k∈M,(∃q∈M,O d q∈e∧O f k∈q)∧O k b∈s))↔(cV e s d g f∧ce e s d g f=b)):=by
 constructor
 · intro j;have n:cV e s d g f:=j.elim (fun h=>Q8 ⟨b,h⟩)
    (fun⟨_,k,_,hke,hks⟩=>Q9 (((dK l m c a).mp hke)▸⟨b,hks⟩))
   refine⟨n,(gw p i n).mpr ?_⟩;exact j.imp id fun⟨hn,k,_,hke,hks⟩=>⟨hn,((dK l m c a).mp hke)▸hks⟩
 · rintro⟨n,o⟩;exact((gw p i n).mp o).imp id fun⟨hn,hks⟩=>⟨hn,Y (Y e d) f,
    l.t _ l.b _ (aX (m.2.2.1 d c).1 a),
    (dK l m c a).mpr rfl,hks⟩
private lemma gh{M:Set Z.{u}}(c:ZM M){e:Z.{u}} (he:c6 M e):cU M e∈M:=by
 have aF:=ef c he;refine c.f aF ?_
 have cx:=dO c;have ab:bs M (fun v:Fin 8→Z.{u}=>v 4⊆v 1∧v 5⊆v 2∧∀m∈v 5,(¬bz (v 6) m∧¬bz (v 3) m∧
  ∃k∈M,(∃ea∈M,O (v 5) ea∈v 0∧O m k∈ea)∧(∃aJ∈M,O (v 2) aJ∈v 0∧O m k∈aJ))∨
  (∃b∈v 7,(O m b∈v 6∨(¬bz (v 6) m∧∃k∈M,(∃eb∈M,O (v 5) eb∈v 0∧O m k∈eb)∧O k b∈v 1))∧
   (O m b∈v 3∨(¬bz (v 3) m∧∃k∈M,(∃eb∈M,O (v 2) eb∈v 0∧O m k∈eb)∧O k b∈v 1)))):=
  aT (da c 4 1) (aT (da c 5 2) (bT c 5 (b7 (aT (bM (d4 c 7 0)) (aT (bM (d4 c 4 0)) (aU (aT
   (aU (aT (aY c 3 8 0) (aY c 0 2 1)))
   (aU (aT (aY c 3 5 0) (aY c 0 2 1)))))))
   (bp c 8 (aT (fy c 2 3 7 8 1 0) (fy c 2 3 4 5 1 0))))))
 have a1:∀p s a g:Fin 12,bs M (fun v:Fin 12→Z.{u}=>v p=(O (v s) (v a)).pair (v g)):=fun p s a g=>
  cN (aU (aT (bx c 0 s.succ a.succ) (bx c p.succ 0 g.succ))) fun v hv=>⟨fun⟨_,_,h1,h2⟩=>h1▸h2,
   fun h=>⟨O (v s) (v a),c.f (hv s) (hv a),rfl,h⟩⟩
 refine c.e (c.d aF aF) ![ct M e,e,ba] (V3 aF he.1 cx) (bp c 1 (bp c 2 (aT (bx c 2 1 0)
  (aU (aU (aU (aU (aU (aU (aT (a1 7 5 4 3) (aT (a1 6 2 1 0)
   (b0 (![10,5,4,3,2,1,0,11]) ab))))))))))))
  fun z _=>?_
 have o:∀s l q,O (O s l) q∈ct M e→s∈M∧l∈M∧q∈M∧s∈bk ba∧l∈a9 M∧q∈bX l ba:=fun s l q hm=>by
  have ch:=c.T aF hm;rcases c.a ch with⟨b2,ai⟩;rcases c.a b2 with⟨bj,aj⟩
  obtain⟨s1,hs,c1,I,cy,av,hp,_⟩:=(cw c).mp hm;rcases Xj hp with⟨h1,rfl⟩;rcases Xj h1 with⟨rfl,rfl⟩
  exact⟨bj,aj,ai,hs,I,av⟩
 have w:∀y j i s l q,O (O y j) i∈ct M e→O (O s l) q∈ct M e→((s⊆y∧l⊆j∧∀m∈l,(¬bz q m∧¬bz i m∧
  ∃k∈M,(∃ea∈M,O l ea∈e∧O m k∈ea)∧(∃aJ∈M,O j aJ∈e∧O m k∈aJ))∨
  (∃b∈ba,(O m b∈q∨(¬bz q m∧∃k∈M,(∃eb∈M,O l eb∈e∧O m k∈eb)∧O k b∈y))∧(O m b∈i∨(¬bz i m∧∃k∈M,
   (∃eb∈M,O j eb∈e∧O m k∈eb)∧O k b∈y))))↔
  f8 e y j i s l q):=fun y j i s l q ci hm=>by
  rcases o y j i ci with⟨_,_,_,V,P,a0⟩;rcases o s l q hm with⟨_,_,_,hs,I,av⟩
  refine W5 fun _=>W5 fun n=>W8 fun m x=>or_congr (W5 fun _=>W5 fun _=>?_) ?_
  · exact⟨fun⟨k,_,h1,h2⟩=>((dK c he I x).mp h1).trans ((dK c he P (n x)).mp h2).symm,
     fun cp=>⟨Y (Y e l) m,c.t _ c.b _ (aX (he.2.2.1 l I).1 x),
      (dK c he I x).mpr rfl,(dK c he P (n x)).mpr cp.symm⟩⟩
  · constructor
    · rintro⟨b,_,h1,h2⟩;rcases(d6 c he V I av x).mp h1 with⟨aL,b1⟩
      rcases(d6 c he V P a0 (n x)).mp h2 with⟨bm,bo⟩;exact⟨aL,bm,b1.trans bo.symm⟩
    · rintro⟨aL,bm,cn⟩;have cv:ce e y l q m∈ba:=by
       unfold ce;split_ifs with hp
       · exact(eB av hp).2.1
       · exact aX (cC V) ((cX V).mp (aL.resolve_left hp))
      exact⟨ce e y l q m,cv,(d6 c he V I av x).mpr ⟨aL,rfl⟩,(d6 c he V P a0 (n x)).mpr ⟨bm,cn.symm⟩⟩
 apply Yt;constructor
 · rintro⟨p',L,p,hp,cm,y,_,j,_,i,_,s,_,l,_,q,_,cu,cs,hr⟩;have e0:z=O p' p:=cm
   have e1:p'=O (O y j) i:=cu;have e2:p=O (O s l) q:=cs;rw[e1]at L;rw[e2]at hp
   exact⟨y,j,i,s,l,q,L,hp,by rw[e0,e1,e2],(w y j i s l q L hp).mp hr⟩
 · rintro⟨y,j,i,s,l,q,L,hp,rfl,hr⟩;rcases o y j i L with⟨bn,bi,a2,_⟩
   rcases o s l q hp with⟨bj,aj,ai,_⟩;exact⟨_,L,_,hp,rfl,y,bn,j,bi,i,a2,s,bj,l,aj,q,ai,
    rfl,rfl,(w y j i s l q L hp).mpr hr⟩
private lemma dc{M:Set Z.{u}}(n:ZM M){e s a f:Z.{u}} (h:O (O s a) f∈ct M e) :
 s∈bk ba∧a∈a9 M∧f∈bX a ba∧
 ∀g b:Z.{u},O g b∈f→(Y (Y e a) g).pair b∉s:=by
 obtain⟨s1,k,j,d,i,c,l,m⟩:=(cw n).mp h;rcases Xj l with⟨o,rfl⟩;rcases Xj o with⟨rfl,rfl⟩
 exact⟨k,d,c,m⟩
private lemma gi{M:Set Z.{u}}(a:ZM M){e:Z.{u}} :(O (O.{u} ∅ ∅) ∅)∈ct M e:=
 (cw a).mpr ⟨∅,ck.mpr ⟨0,⟨fun _ h=>(Qe _ h).elim,fun _ h=>(Qe _ h).elim⟩⟩,
  ∅,a.c.mpr ⟨a.g,ek 0,Q8 rfl⟩,
  ∅,ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,
  rfl,fun _ _ h=>(Qe _ h).elim⟩
private lemma fK{M:Set Z.{u}}(I:ZM M){e:Z.{u}} :QP (cU M e):=by
 refine⟨ct M e,gH M e,rfl,fun z hz=>by
  obtain⟨a,ha,b,hb,rfl⟩:=jt (Xh hz).1;exact⟨a,ha,b,hb,rfl⟩,
  fun p y=>?_,fun _ _ _ _ _ _ bj ep=>?_,fun _ _ _ _ bj er=>?_,
  ⟨O (O.{u} ∅ ∅) ∅,gi I,fun p y=>by
   obtain⟨s,_,m,_,σ,_,rfl,_⟩:=(cw I).mp y;exact Xi ⟨js ⟨_,y,_,gi I,rfl⟩,s,m,σ,∅,∅,∅,y,gi I,rfl,
    fun _ h=>(Qe _ h).elim,
    fun _ h=>(Qe _ h).elim,
    fun _ h=>(Qe _ h).elim⟩⟩⟩
 · obtain⟨s,_,m,_,σ,_,rfl,_⟩:=(cw I).mp y;refine Xi ⟨js ⟨_,y,_,y,rfl⟩,
    s,m,σ,s,m,σ,y,y,rfl,fun _ h=>h,fun _ h=>h,fun k _=>?_⟩
   by_cases h:bz σ k
   · exact Q9 ⟨Q8 h,Q8 h,rfl⟩
   · exact Q8 ⟨h,h,rfl⟩
 · obtain⟨_,s2,aF,ci,s1',ew,ev,aL,ea,bi,g⟩:=Xh bj;obtain⟨_,s1,c2,cy,s0,cn,c1,_,cv,a2,i⟩:=Xh ep
   rcases Xj bi with⟨rfl,rfl⟩;rcases Xj a2 with⟨bo,rfl⟩;rcases Xj bo with⟨d2,rfl⟩
   rcases Xj d2 with⟨rfl,rfl⟩;have cs:=(dc I aL).1;have cu:=(dc I ea).1
   refine Xi ⟨js ⟨_,aL,_,cv,rfl⟩,s2,aF,ci,s0,cn,c1,aL,cv,rfl,
    fun _ h=>g.1 (i.1 h),fun _ h=>g.2.1 (i.2.1 h),fun k q=>?_⟩
   rcases i.2.2 k q with⟨cx,j,n⟩|⟨el,ej,V⟩
   · rcases g.2.2 k (i.2.1 q)with⟨_,a1,l⟩|⟨ch,o,f⟩
     · exact Q8 ⟨cx,a1,n.trans l⟩
     · have aJ:bz s2 (Y (Y e cn) k):=n▸ch.resolve_left j;refine Q9 ⟨Q9 aJ,o,?_⟩;unfold ce at f ⊢
       rw[W3 cx,n];rw[W3 j]at f;exact f
   · rcases fG cu cs g.1 el with⟨ai,P⟩;rcases fG cu cs g.1 ej with⟨b2,f⟩
     rcases g.2.2 k (i.2.1 q)with⟨j,a1,l⟩|⟨_,o,av⟩
     · have aJ:bz s2 (Y (Y e aF) k):=l▸b2.resolve_left j
       refine Q9 ⟨ai,Q9 aJ,P.trans (V.trans (f.symm.trans ?_))⟩;unfold ce;rw[W3 j,W3 a1,l]
     · exact Q9 ⟨ai,o,P.trans (V.trans (f.symm.trans av))⟩
 · obtain⟨_,s',df,cm,s,m,σ,a0,y,bi,x⟩:=Xh bj;obtain⟨_,s1,c2,cy,s2,aF,ci,_,_,a2,w⟩:=Xh er
   rcases Xj bi with⟨rfl,rfl⟩;rcases Xj a2 with⟨eg,ee⟩
   rcases Xj eg with⟨h1,rfl⟩;rcases Xj h1 with⟨rfl,rfl⟩
   rcases Xj ee with⟨h2,rfl⟩;rcases Xj h2 with⟨rfl,rfl⟩
   have bm:s'=s:=Qx fun z=>⟨fun h=>w.1 h,fun h=>x.1 h⟩
   have aj:df=m:=Qx fun z=>⟨fun h=>w.2.1 h,fun h=>x.2.1 h⟩;rw[bm]at a0 x w ⊢;rw[aj]at a0 x w ⊢
   rcases dc I a0 with⟨hs,_,L,eb⟩;rcases dc I y with⟨_,_,cp,hn⟩
   have ab:∀c d:Z.{u},c∈bX m ba→d∈bX m ba→(∀k b,O k b∈c→(Y (Y e m) k).pair b∉s)→
    f8 e s m c s m d→c⊆d:=fun c d h1 h2 j hr z hz=>by
    obtain⟨k,q,b,_,rfl⟩:=jt ((ca.mp h1).1 hz);have en:=(c5 h1 hz).2.2
    rcases hr.2.2 k q with⟨_,bn,_⟩|⟨ei,_,hv⟩
    · exact Q7 (bn ⟨b,hz⟩)
    · have d1:ce e s m c k=b:=by unfold ce;rw[W2 ⟨b,hz⟩,en]
      have dv:ce e s m d k=b:=hv.trans d1;rcases(gw hs h2 ei).mp dv with b1|⟨_,eh⟩
      · exact b1
      · exact Q7 (j k b hz eh)
   exact W4 (O _) (Qx fun z=>⟨fun h=>ab cm σ L cp eb x h,fun h=>ab σ cm cp L hn w h⟩)
private lemma fL{M:Set Z.{u}}(w:ZM M){e s c a d:Z.{u}} (q:O (O s a) d∈ct M e)(j:c∈bk ba)(g:s⊆c) :
 QK (cU M e) (O (O c a) (dI e c a d)) (O (O s a) d):=by
 rcases dc w q with⟨_,l,k,_⟩;rcases gk j k with⟨n,o,i,f⟩;have m:O (O c a) (dI e c a d)∈ct M e:=
  (cw w).mpr ⟨c,j,a,l,dI e c a d,n,rfl,o⟩
 refine db.mpr ⟨c,a,_,s,a,d,rfl,rfl,m,q,g,fun _ h=>h,fun p _=>?_⟩;by_cases h:bz d p
 · exact Q9 ⟨Q8 h,(i p).mpr (Q8 h),(f p (Q8 h)).symm⟩
 · exact Q8 ⟨h,fun⟨b,hb⟩=>h ⟨b,(Xh hb).1⟩,rfl⟩
private lemma iq{M:Set Z.{u}}(hM:ZM M){e s j σ m:Z.{u}} (he:c6 M e)(hp:O (O s j) σ∈ct M e)
 (bm:m∈a9 M)(i:j⊆m) :
 ∃l σ':Z.{u},QK (cU M e) (O (O l m) σ') (O (O s j) σ):=by
 rcases dc hM hp with⟨hs,bn,bj,_⟩;have n:=he.2.2.2 j bn m bm i;let N:ℕ:=max (bP s)
  (n.toFinset.sup (fun a=>bK (Y (Y e j) a)+1))
 let l:=dR N (fun k=>@ite _ (k<bP s) (Q0 _) (Y s (aS k)) ∅);have d:l∈bk ba∧bP l=N∧∀k<N,Y l (aS k) =
  @ite _ (k<bP s) (Q0 _) (Y s (aS k)) ∅:=
  fd N _ fun k _=>by
   split_ifs with hk
   · exact aX (cC hs) ((cg k _).mp hk)
   · exact dV
 have bi:s⊆l:=(eD hs d.1).mpr ⟨d.2.1.symm▸Wq _ _,fun k hk=>by rw[d.2.2 k (Wo hk (Wq _ _)),W2 hk]⟩
 let p:=K (fun a=>a∈dL e j m∧¬bz σ a) j;let c:=σ∪aV p (fun a=>Y l (Y (Y e j) a))
 have aL:∀a∈dL e j m,bK (Y (Y e j) a)<N:=fun a g=>Wo (Ws _) (le_trans
  (Yh (f:=fun a=>bK (Y (Y e j) a)+1) (n.mem_toFinset.mpr g)) (Wr _ _))
 have y:∀a∈dL e j m,Y (Y e j) a∈aS (bP l):=fun a g=>by
  have cv:=aX (he.2.2.1 j bn).1 g.1;rw[d.2.1,←cR cv];exact(cg _ N).mp (aL a g)
 have h:c∈bX m ba:=by
  rcases ca.mp bj with⟨P,V,a2⟩;refine ca.mpr ⟨fun z hz=>?_,?_,fun x ai ab w h2=>?_⟩
  · rcases Xk hz with w|h2
    · obtain⟨a,g,b,hb,rfl⟩:=jt (P w);exact js ⟨a,i g,b,hb,rfl⟩
    · obtain⟨a,g,rfl⟩:=jp h2;rcases Xh g with⟨aF,q,_⟩;exact js ⟨a,i aF,_,aX (cC d.1) (y a q),rfl⟩
  · refine(V.union (n.image (fun a=>O a (Y l (Y (Y e j) a))))).subset fun z hz=>?_
    rcases Xk hz with w|h2
    · exact Q8 w
    · obtain⟨a,g,rfl⟩:=jp h2;exact Q9 ⟨a,(Xh g).2.1,rfl⟩
  · rcases Xk w with ch|b2 <;> rcases Xk h2 with b1|bo
    · exact a2 x ai ab ch b1
    · obtain⟨_,cy,a0⟩:=jp bo;rcases Xj a0 with⟨rfl,rfl⟩;exact Q7 ((Xh cy).2.2 ⟨ai,ch⟩)
    · obtain⟨_,c1,a1⟩:=jp b2;rcases Xj a1 with⟨rfl,rfl⟩;exact Q7 ((Xh c1).2.2 ⟨ab,b1⟩)
    · obtain⟨_,_,a1⟩:=jp b2;obtain⟨_,_,a0⟩:=jp bo;rcases Xj a1 with⟨rfl,rfl⟩
      rcases Xj a0 with⟨rfl,rfl⟩;rfl
 rcases gk d.1 h with⟨cn,cp,av,aj⟩;have cm:O (O l m) (dI e l m c)∈ct M e:=
  (cw hM).mpr ⟨l,d.1,m,bm,_,cn,rfl,cp⟩
 refine⟨l,dI e l m c,db.mpr ⟨l,m,_,s,j,σ,rfl,rfl,cm,hp,bi,i,fun a g=>?_⟩⟩;by_cases w:bz σ a
 · rcases eB bj w with⟨_,_,cx⟩;have o:O a (Y σ a)∈c:=Xl (Q8 cx);have L:cV e l m c a:=Q8 ⟨_,o⟩
   refine Q9 ⟨Q8 w,(av a).mpr L,?_⟩;rw[aj a L];unfold ce;rw[W2 w,W2 ⟨_,o⟩,(c5 h o).2.2]
 · by_cases I:Y (Y e j) a=Y (Y e m) a
   · have cs:¬bz c a:=by
      rintro⟨b,hb⟩;rcases Xk hb with ha|hm
      · exact w ⟨b,ha⟩
      · obtain⟨_,cu,ci⟩:=jp hm;rcases Xj ci with⟨rfl,rfl⟩;exact(Xh cu).2.1.2 I
     exact Q8 ⟨w,fun⟨b,hb⟩=>cs ⟨b,(Xh hb).1⟩,I⟩
   · have q:a∈dL e j m:=⟨g,I⟩;have aJ:a∈p:=Xi ⟨g,q,w⟩;have o:O a (Y l (Y (Y e j) a))∈c:=
      Xl (Q9 (jo ⟨a,aJ,rfl⟩))
     have L:cV e l m c a:=Q8 ⟨_,o⟩;refine Q9 ⟨Q9 ((cX d.1).mpr (y a q)),(av a).mpr L,?_⟩
     rw[aj a L];unfold ce;rw[W3 w,W2 ⟨_,o⟩,(c5 h o).2.2]
private lemma it{M:Set Z.{u}}(hM:ZM M) {e s R g j c l:Z.{u}}(he:c6 M e) (hs:s∈bk ba)
 (bm:g∈a9 M)(av:c∈a9 M)
 (aj:j∈bX g ba)(bj:l∈bX c ba)
 (ea:O (O s g) j∈ct M e)
 (d2:O (O s c) l∈ct M e)
 (a:g⊆c)
 (eb:K (fun z=>∃d∈R,∃b,z=O d b) j=K (fun z=>∃d∈R,∃b,z=O d b) l)
 (eg:K (fun z=>∃d∈R,∃k,z=O d k) (Y e g)=K (fun z=>∃d∈R,∃k,z=O d k) (Y e c))
 (ab:∀d∈g,d∉R→d∉K (fun d=>bz l d∨bz s (Y (Y e c) d)) c) :
 ∃r,QK (cU M e) r (O (O s g) j)∧QK (cU M e) r (O (O s c) l):=by
 rcases he.2.2.1 (c) av with⟨bo,bi,_⟩;rcases he.2.2.1 (g) bm with⟨b1,_,_⟩
 let p:Z.{u}→ℕ:=fun d=>bK (Y (Y e (c)) d);let cy:Z.{u}→ℕ:=fun d=>bK (Y (Y e (g)) d)
 have n:∀d∈c,aS (p d)=Y (Y e (c)) d:=fun d i=>cR (aX bo i);have ai:∀d∈g,aS (cy d)=Y (Y e (g)) d:=
  fun d i=>cR (aX b1 i)
 have x:∀q∈c,∀o∈c,p q=p o→q=o:=fun q h1 o h2 a2=>bi q h1 o h2
  ((n q h1).symm.trans ((W4 aS a2).trans (n o h2)))
 have a0:{d:Z.{u}|d∈g∧d∉R∧bz j d}.Finite:=(jJ (eK aj)).2.subset fun _ ⟨h1,_,h3⟩=>Xi ⟨h1,h3⟩
 have aL:{d:Z.{u}|d∈dL e g c∧d∉R∧¬bz j d}.Finite:=(he.2.2.2 _ bm _ av a).subset fun _ h=>h.1
 let ei:=a0.toFinset;let eh:=aL.toFinset;let cn:Finset ℕ:=ei.image p;let cm:Finset ℕ:=eh.image p
 let L:ℕ→Z.{u}:=fun m=>@dite _ (∃d∈c,p d=m) (Q0 _) (fun h=>Q3 h) (fun _=>∅)
 have I:∀d∈c,L (p d)=d:=fun d i=>by
  have eR:∃η∈c,p η=p d:=⟨d,i,rfl⟩;dsimp only[L];rw[W0 eR];have e0:=Q2 eR;exact x _ e0.1 d i e0.2
 let val:ℕ→Z.{u}:=fun m=>Y (j) (L m);let P:ℕ→ℕ:=fun m=>cy (L m)
 have ez:∀d∈g,d∉R→bP s≤p d:=fun d i e8=>by
  by_contra fa;have ep:=YF fa;have fb:Y (Y e (c)) d∈aS (bP s):=by rw[←n d (a i)];exact(cg _ _).mp ep
  exact ab d i e8 (Xi ⟨a i,Q9 ((cX hs).mpr fb)⟩)
 let N:ℕ:=max (bP s) (max (cn.sup (fun m=>m+1)) (cm.sup (fun m=>max (m+1) (P m+1))))
 obtain⟨s',a1,c2,aF,cx,cv⟩:=iw hs cn cm val P (fun m hm=>by
  obtain⟨d,i,rfl⟩:=Wg.mp hm;rcases(Ye.mem_toFinset _).mp i with⟨h1,h2,_⟩;exact ez d h1 h2)
  (fun m hm=>by
   obtain⟨d,i,rfl⟩:=Wg.mp hm;rcases(Ye.mem_toFinset _).mp i with⟨h1,h2,_⟩;exact ez d h1.1 h2)
  (fun m c1 cp=>by
   obtain⟨o,h2,rfl⟩:=Wg.mp c1;obtain⟨dv,h3,a2⟩:=Wg.mp cp
   rcases(Ye.mem_toFinset _).mp h2 with⟨fv,_,e2⟩;rcases(Ye.mem_toFinset _).mp h3 with⟨fs,_,en⟩
   exact en (x dv (a fs.1) o (a fv) a2▸e2))
  (fun m hm=>by
   obtain⟨d,i,rfl⟩:=Wg.mp hm;rcases(Ye.mem_toFinset _).mp i with⟨ha,_,hp⟩
   dsimp only[val];rw[I d (a ha)];exact(eB aj hp).2.1)
  N (Wq _ _)
  (fun m hm=>Wo (Ws m) (le_trans (Yh (f:=fun m=>m+1) hm) (le_trans (Wq _ _) (Wr _ _))))
  (fun m hm=>⟨Wo (Ws m) (le_trans (Wq _ _) (le_trans (Yh (f:=fun m=>max (m+1) (P m+1)) hm)
   (le_trans (Wr _ _) (Wr _ _)))),
   Wo (Ws (P m)) (le_trans (Wr _ _) (le_trans (Yh (f:=fun m=>max (m+1) (P m+1)) hm)
    (le_trans (Wr _ _) (Wr _ _))))⟩)
 let r:=(O s' (c)).pair (dI e s' (c) (l));have ej:QK (cU M e) r (O (O s c) l):=by
  exact fL hM d2 a1 c2
 rcases gk a1 bj with⟨e3,e4,ch,b2⟩;have e1:r∈ct M e:=(cw hM).mpr ⟨s',a1,c,av,_,e3,rfl,e4⟩
 have el:QK (cU M e) r (O (O s g) j):=by
  refine db.mpr ⟨s',c,_,s,g,j,rfl,rfl,e1,ea,c2,a,fun d i=>?_⟩;by_cases y:d∈R
  · have aJ:∀b,O d b∈j↔O d b∈l:=fun b=>by
     have h1:O d b∈j↔O d b∈K (fun z=>∃d∈R,∃b,z=O d b) j:=⟨fun h=>Xi ⟨h,d,y,b,rfl⟩,fun h=>(Xh h).1⟩
     have h2:O d b∈l↔O d b∈K (fun z=>∃d∈R,∃b,z=O d b) l:=⟨fun h=>Xi ⟨h,d,y,b,rfl⟩,fun h=>(Xh h).1⟩
     rw[h1,h2,eb]
    have ee:Y (Y e (g)) d=Y (Y e (c)) d:=by
     have ew:O d (Y (Y e g) d)∈K (fun z=>∃d∈R,∃k,z=O d k) (Y e g):=Xi ⟨a6 b1 i,d,y,_,rfl⟩
     rw[eg]at ew;exact((bV bo (a i)).mp (Xh ew).1).symm
    by_cases hp:bz (j) d
    · rcases eB aj hp with⟨_,_,fn⟩;have ci:=(aJ _).mp fn;have df:cV e s' (c) (l) d:=Q8 ⟨_,ci⟩
      refine Q9 ⟨Q8 hp,(ch d).mpr df,?_⟩;rw[b2 d df];unfold ce;rw[W2 hp,W2 ⟨_,ci⟩,(c5 bj ci).2.2]
    · have w:¬bz (l) d:=fun⟨b,hb⟩=>hp ⟨b,(aJ b).mpr hb⟩;exact Q8 ⟨hp,fun⟨b,hb⟩=>w ⟨b,(Xh hb).1⟩,ee⟩
  · have w:¬bz (l) d:=fun hp=>ab d i y (Xi ⟨a i,Q8 hp⟩);by_cases hp:bz (j) d
    · have c1:p d∈cn:=Wg.mpr ⟨d,(Ye.mem_toFinset _).mpr ⟨i,y,hp⟩,rfl⟩
      have er:p d<bP s':=aF▸Wo (Ws _) (le_trans (Yh (f:=fun m=>m+1) c1)
       (le_trans (Wq _ _) (Wr _ _)))
      have ev:bz s' (Y (Y e (c)) d):=
       (cX a1).mpr (by rw[←n d (a i)];exact(cg _ _).mp er)
      refine Q9 ⟨Q8 hp,(ch d).mpr (Q9 ev),?_⟩;rw[b2 d (Q9 ev)];unfold ce
      rw[W2 hp,W3 w,←n d (a i),cx _ c1];dsimp only[val];rw[I d (a i)]
    · by_cases a2:Y (Y e (g)) d=Y (Y e (c)) d
      · exact Q8 ⟨hp,fun⟨b,hb⟩=>w ⟨b,(Xh hb).1⟩,a2⟩
      · have cp:p d∈cm:=Wg.mpr ⟨d,(Ye.mem_toFinset _).mpr ⟨⟨i,a2⟩,y,hp⟩,rfl⟩
        have V:P (p d)=cy d:=by dsimp only[P];rw[I d (a i)]
        have cs:p d<bP s':=aF▸Wo (Ws _) (le_trans (Wq _ _) (le_trans
         (Yh (f:=fun m=>max (m+1) (P m+1)) cp)
         (le_trans (Wr _ _) (Wr _ _))))
        have cu:cy d<bP s':=aF▸V▸Wo (Ws _) (le_trans (Wr _ _) (le_trans
         (Yh (f:=fun m=>max (m+1) (P m+1)) cp)
         (le_trans (Wr _ _) (Wr _ _))))
        have bn:bz s' (Y (Y e (c)) d):=(cX a1).mpr
         (by rw[←n d (a i)];exact(cg _ _).mp cs)
        have d1:bz s' (Y (Y e (g)) d):=(cX a1).mpr
         (by rw[←ai d i];exact(cg _ _).mp cu)
        refine Q9 ⟨Q9 d1,(ch d).mpr (Q9 bn),?_⟩;rw[b2 d (Q9 bn)];unfold ce
        rw[W3 hp,W3 w,←n d (a i),←ai d i,cv _ cp,V]
 exact⟨r,el,ej⟩
private lemma ir{M:Set Z.{u}}(I:ZM M) {m R aF gF HF:Z.{u}}{k bn aJ:Z.{u}→Z.{u}}
 (a2:m∈M)(ci:¬QC M m)
 (P:∀g∈m,g∈a9 M)(fn:R∈M)
 (cu:aF∈M)(haF_eq:aF=aV (a9 M) k)
 (en:gF∈M)(hgF_eq:gF=aV (a9 M) bn)
 (cx:HF∈M)(hHF_eq:HF=aV m aJ)
 (aL:∀g∈a9 M,k g∈a9 M)
 (cs:∀g∈a9 M,bn g∈bX (k g) ba)
 (cv:∀g∈m,aJ g∈cP (a9 M))
 (cn:∀l∈m,∀o∈m,k l=k o→bn l=bn o→l=o)
 (ee:∀l∈m,∀o∈m,l≠o→aJ l∩aJ o=R) :
 ∃γ∈m,∃g∈m,γ≠g∧k γ⊆k g∧∀ξ∈k γ,ξ∉R→ξ∉aJ g:=by
 let g0:=a9 M;subst haF_eq;subst hgF_eq;subst hHF_eq;have ch:=I.j;have p:=I.n
 have fs:=dO I;have gR:=fS I;obtain⟨γ,b1⟩:=I.ad ci;have e0:=P γ b1;have V:=aL γ e0
 have ai:=(I.c.mp V).1;have b2:=(I.c.mp V).2.2;let bj:=K (fun g=>k g⊆k γ) m
 have av:bj∈M:=I.e a2 ![aV (a9 M) k,k γ] (V2 cu ai) (aU (aT (aY I 2 1 0) (da I 0 3)))
  fun g q=>⟨fun h=>⟨k g,(I.c.mp (aL g (P g q))).1,jo ⟨g,P g q,rfl⟩,h⟩,fun⟨_,_,ha1,h⟩=>(cS ha1)▸h⟩
 have ei:QC M bj:=by
  have cy:=I.c.mp (I.B V);have ew:=I.A ai fs;let T:=bf (bD (k γ)) (bX (k γ) ba)
  have cp:∀g∈bj,O (k g) (bn g)∈T:=fun g q=>by
   rcases Xh q with⟨i,e8⟩;have bi:=P g i;have hm:k g∈bD (k γ):=c3.mpr (((dd (bq p (aL g bi))
    (bq p V)).mp e8).imp id id)
   rcases ca.mp (cs g bi)with⟨h1,h2,h3⟩;refine js ⟨_,hm,_,ca.mpr ⟨fun z hz=>?_,h2,h3⟩,rfl⟩
   obtain⟨ξ,ep,b,hb,rfl⟩:=jt (h1 hz);exact js ⟨ξ,e8 ep,b,hb,rfl⟩
  have f1:aV bj (fun g=>O (k g) (bn g))∈M:=I.w av (I.d cy.1 ew.1) cp ![aV (a9 M) k,aV (a9 M) bn]
   (V2 cu en)
   (aU (aU (aT (aY I 4 3 1) (aT (aY I 5 3 0) (bx I 2 1 0)))))
   fun g q y _=>by
    have bi:=P g (Xh q).1;have fb:=(I.c.mp (aL g bi)).1
    have fR:=I.t _ (I.A fb fs).1 _ (cs g bi);exact⟨fun hy=>⟨k g,fb,bn g,fR,jo ⟨g,bi,rfl⟩,
     jo ⟨g,bi,rfl⟩,hy.symm⟩,
     fun⟨a1,_,g1,_,ha1,hg1,hy⟩=>by
      have ea:a1=k g:=cS (show O g a1∈_ from ha1);have eg:g1=bn g:=cS (show O g g1∈_ from hg1)
      exact((show y=O a1 g1 from hy).trans (Yr O ea eg)).symm⟩
  exact I.L av (I.ah cy.1 ew.1 cy.2.2 (ew.2 b2 gR)) f1 (bA cp) fun l h1 o h2 d1=>by
   rw[bw h1,bw h2]at d1;rcases Xj d1 with⟨e1,e2⟩;exact cn l (Xh h1).1 o (Xh h2).1 e1 e2
 let a0:=K (fun g=>∃ξ∈k γ,ξ∉R∧ξ∈aJ g) m;have aj:a0∈M:=I.e a2 ![aV m aJ,k γ,R] (V3 cx ai fn)
  (aU (aT (aY I 2 1 0) (bp I 3 (aT (bM (aZ 0 5)) (aZ 0 1)))))
  fun g q=>⟨fun hx=>⟨aJ g,I.t _ (I.F ch).1 _ (cv g q),jo ⟨g,q,rfl⟩,hx⟩,fun⟨_,_,hh,hx⟩=>(cS hh)▸hx⟩
 have eh:QC M a0:=by
  let cm:=fun g:Z.{u}=>K (fun ξ=>ξ∉R∧ξ∈aJ g) (k γ);have ej:∀g∈a0,∃ξ∈cm g,∀η∈cm g,η∉ξ:=fun g q=>by
   obtain⟨_,el,d2,dv,hH⟩:=Xh q;obtain⟨μ,fv,c1⟩:=Qf.has_min {ξ|ξ∈cm g} ⟨el,Xi ⟨d2,dv,hH⟩⟩
   exact⟨μ,fv,fun η er hm=>c1 η er hm⟩
  let c2:=fun g:Z.{u}=>@dite _ (g∈a0) (Q0 _) (fun h=>Q3 (ej g h)) (fun _=>∅)
  have df:∀g∈a0,c2 g∈cm g∧∀η∈cm g,η∉c2 g:=fun g q=>by dsimp only[c2];rw[W0 q];exact Q2 (ej g q)
  have fE:aV a0 c2∈M:=I.w aj ai (fun g q=>(Xh (df g q).1).1) ![aV m aJ,k γ,R] (V3 cx ai fn)
   (aU (aT (aY I 3 2 0) (aT (aZ 1 4) (aT (bM (aZ 1 5)) (aT (aZ 1 0) (bT I 4 (bE
    (aT (bM (aZ 0 6)) (aZ 0 1))
    (bM (aZ 0 2)))))))))
   fun g q μ _=>by
    have i:=(Xh q).1;rcases df g q with⟨ab,bo⟩;refine⟨fun h=>?_,fun⟨_,_,hh,hm1,hm2,hm3,c1⟩=>?_⟩
    · subst h;rcases Xh ab with⟨a,b,c⟩;exact⟨aJ g,I.t _ (I.F ch).1 _ (cv g i),jo ⟨g,i,rfl⟩,a,b,c,
       fun η er ⟨d,f⟩=>bo η (Xi ⟨er,d,f⟩)⟩
    · have e4:μ∈aJ g:=(cS hh)▸(show μ∈_ from hm3);have ez:μ∈cm g:=Xi ⟨hm1,hm2,e4⟩
      have gs:=bq (bq p V) (Xh ab).1;have f2:=bq (bq p V) hm1;rcases cA gs f2 with h|h|h
      · exact Q7 (c1 _ (Xh ab).1 ⟨(Xh ab).2.1,(cS hh).symm▸(Xh ab).2.2⟩ h)
      · exact h
      · exact Q7 (bo μ ez h)
  exact I.L aj b2 fE (bA fun g q=>(Xh (df g q).1).1) fun l h1 o h2 d1=>Q4 fun ev=>by
   rw[bw h1,bw h2]at d1;rcases Xh (df l h1).1 with⟨_,dv,gv⟩;rcases Xh (df o h2).1 with⟨_,_,gu⟩
   have fa:c2 l∈aJ l∩aJ o:=Qm.mpr ⟨gv,d1▸gu⟩;rw[ee _ (Xh h1).1 _ (Xh h2).1 ev]at fa;exact dv fa
 have eb:¬QC M (m\(bj∪a0)):=fun hC=>ci (I.H a2 (fun x hx=>by
  by_cases hb:x∈bj∪a0
  · exact Xl (Q9 hb)
  · exact Xl (Q8 (Y2 ⟨hx,hb⟩)))
  (I.aC (I.N a2 (I.s av aj)) (I.s av aj) hC (I.aC av aj ei eh)))
 obtain⟨g,eR⟩:=I.ad eb;rcases Y3 eR with⟨i,bm⟩;have ev:γ≠g:=fun he=>bm (Xl
  (Q8 (Xi ⟨i,he▸fun _ h=>h⟩)))
 have e3:k γ⊆k g:=by
  rcases cA (bq p V) (bq p (aL g (P g i)))with h|h|h
  · exact(bq p (aL g (P g i))).isTransitive _ h
  · exact Q7 (bm (Xl (Q8 (Xi ⟨i,h▸fun _ x=>x⟩))))
  · exact Q7 (bm (Xl (Q8 (Xi ⟨i,Xq.isTransitive (bq p V) _ h⟩))))
 exact⟨γ,b1,g,i,ev,e3,fun ξ ep dv hH=>bm (Xl (Q9 (Xi ⟨i,ξ,ep,dv,hH⟩)))⟩
private lemma ZM.aB{W:Set Z.{u}}(n:ZM W) {I D R B F:Z.{u}}{g:Z.{u}→Z.{u}}
 (aL:I∈W)(a2:¬QC W I)(bi:I⊆D)
 (aJ:R∈W)(a1:QC W R)(bm:B∈W)(bn:QC W B)
 (bj:F∈W)(hF_eq:F=aV D g)
 (L:∀c∈I,∀z∈g c,∀j b,z=O j b→j∈R→b∈B)
 (o:∀c∈I,{z:Z.{u}|z∈K (fun z=>∃j∈R,∃b,z=O j b) (g c)}.Finite)
 (ai:∀c∈I,∀x l k:Z.{u},O x l∈g c→O x k∈g c→l=k)
 (i:∀c∈I,g c∈W) :
 ∃(fR I':Z.{u}),I'∈W∧I'⊆I∧¬QC W I'∧∀c∈I',K (fun z=>∃j∈R,∃b,z=O j b) (g c)=fR:=by
 subst hF_eq;let P:=fun c:Z.{u}=>K (fun z=>∃j∈R,∃b,z=O j b) (g c)
 have m:∀c∈I,P c∈bX R B:=fun c f=>ca.mpr ⟨fun z s=>by
  rcases Xh s with⟨d,j,e,b,rfl⟩;exact js ⟨j,e,b,L c f _ d j b rfl e,rfl⟩,
  o c f,
  fun x l k h1 h2=>ai c f x l k (Xh h1).1 (Xh h2).1⟩
 rcases n.A aJ bm with⟨q,ab⟩;have V:aV I P∈W:=n.w aL q m ![aV D g,R] (V2 bj aJ)
  (aU (aT (aY n 3 2 0) (bl (bQ (aZ 0 2) (aT (aZ 0 1) (bp n 5 (aU (bx n 2 1 0))))))))
  fun c f y a0=>⟨fun h=>by
   refine⟨g c,i c f,jo ⟨c,bi f,rfl⟩,fun z _=>⟨fun s=>by
    rcases Xh (h.symm▸(show z∈y from s))with⟨d,j,e,b,p⟩;exact⟨d,j,e,b,(n.a (p▸n.T (i c f) d)).2,p⟩,
    fun⟨d,j,e,b,_,p⟩=>h▸(Xi ⟨d,j,e,b,p⟩:z∈P c)⟩⟩,
   fun⟨_,_,h1,hall⟩=>by
    have eh:=cS h1;exact Qx fun z=>⟨fun s=>by
     rcases Xh s with⟨d,j,e,b,p⟩;have aF:=n.T (i c f) d
     exact(hall z aF).mpr ⟨eh.symm▸d,j,e,b,(n.a (p▸aF)).2,p⟩,
     fun s=>by
      rcases(hall z (n.T a0 s)).mp s with⟨d,j,e,b,_,p⟩;exact Xi ⟨eh▸(show z∈_ from d),j,e,b,p⟩⟩⟩
 obtain⟨fR,_,aj,av⟩:=n.ao aL a2 q (ab a1 bn) V (bA m)
 exact⟨fR,_,aj,fun _ h=>(Xh h).1,av,fun c f=>by rcases Xh f with⟨hγI,heq⟩;rwa[bw hγI]at heq⟩
private lemma ZM.ag{W:Set Z.{u}}(g:ZM W) {D B F:Z.{u}}{f:Z.{u}→Z.{u}}
 (l:D∈W)(i:B∈W)(k:F∈W)(c:Qq F D B)
 (h:∀x∈D,∃b,Y F x=O (f x) b) :
 aV D f∈W:=
 g.m l ![F] (Ya k) f (fun x e=>by
  obtain⟨b,j⟩:=h x e;exact(g.a (j▸g.T i (aX c e))).1)
  (aU (aT (aY g 3 1 0) (dl g 0 2)))
  fun x e y _=>by
   obtain⟨b,j⟩:=h x e;have d:=g.T i (aX c e);exact⟨fun⟨z1,_,h1,b1,_,h2⟩=>by
    have o:Y F x=z1:=(bV c e).mp h1
    exact(Xj (j.symm.trans (o.trans (show z1=O y b1 from h2)))).1.symm,
    fun n=>⟨Y F x,d,a6 c e,b,(g.a (j▸d)).2,n.symm▸j⟩⟩
private lemma ZM.aw{W:Set Z.{u}}(e:ZM W) {D B F:Z.{u}}{f:Z.{u}→Z.{u}}
 (k:D∈W)(h:B∈W)(j:F∈W)(b:Qq F D B)
 (g:∀x∈D,∃a,Y F x=O a (f x)) :
 aV D f∈W:=
 e.m k ![F] (Ya j) f (fun x d=>by
  obtain⟨a,i⟩:=g x d;exact(e.a (i▸e.T h (aX b d))).2)
  (aU (aT (aY e 3 1 0) (fN e 0 2)))
  fun x d y _=>by
   obtain⟨a,i⟩:=g x d;have c:=e.T h (aX b d);exact⟨fun⟨z1,_,h1,a1,_,h2⟩=>by
    have n:Y F x=z1:=(bV b d).mp h1
    exact(Xj (i.symm.trans (n.trans (show z1=O a1 y from h2)))).2.symm,
    fun l=>⟨Y F x,c,a6 b d,a,(e.a (i▸c)).1,l.symm▸i⟩⟩
private lemma iu{M:Set Z.{u}}(V:ZM M){e:Z.{u}} (he:c6 M e):f9 M (cU M e):=by
 intro A g0 c2 hl;by_contra hH;let P:=a9 M;have L:=V.j;have fb:=V.n;have hJ:=dO V;have hL:=fS V
 obtain⟨gs,hu,cs,ep⟩:=V.az g0 hH;let bj:=fun f=>bg (bg (Y gs f));let I:=fun f=>cj (bg (Y gs f))
 let av:=fun f=>cj (Y gs f);have l:∀f∈P,Y gs f=(O (bj f) (I f)).pair (av f)∧
  (bj f∈bk ba∧I f∈P∧av f∈bX (I f) ba):=by
  intro f m;have hp:=cr.mp (c2 _ (aX cs m));obtain⟨s,hs,α,cp,σ,hn,cu,_⟩:=(cw V).mp hp
  have ht:bj f=s:=by dsimp only[bj];rw[cu,bh,bh]
  have e4:I f=α:=by dsimp only[I];rw[cu,bh,co]
  have gu:av f=σ:=by dsimp only[av];rw[cu,co]
  exact⟨by rw[ht,e4,gu,cu],ht▸hs,e4▸cp,e4.symm▸gu▸hn⟩
 have a2:∀f∈P,bj f∈M∧I f∈M∧av f∈M:=fun f m=>by
  have hm:=V.T g0 (aX cs m);rw[(l f m).1]at hm;rcases V.a hm with⟨h1,h2⟩
  exact⟨(V.a h1).1,(V.a h1).2,h2⟩
 have df:aV P (fun f=>O (bj f) (I f))∈M:=V.ag L g0 hu cs fun f m=>⟨av f,(l f m).1⟩
 have dv:Qq (aV P (fun f=>O (bj f) (I f))) P (bf (bk ba) P):=
  bA fun f m=>js ⟨_,(l f m).2.1,_,(l f m).2.2.1,rfl⟩
 have hd:aV P bj∈M:=V.ag L (V.d (dN V).1 L) df dv fun f m=>⟨I f,bw m⟩
 obtain⟨s,hs,cn,eh,c,f2,bo⟩:=V.ap L V.af (dN V).1 (dN V).2 bj (fun f m=>(l f m).2.1) hd
 let ei:=fun f:Z.{u}=>K (fun ξ=>bz (av f) ξ∨bz s (Y (Y e (I f)) ξ)) (I f)
 have aj:∀f∈cn,ei f∈cP P:=fun f m=>by
  rcases(l f (c m)).2 with⟨_,cp,hn⟩;have e8:I f⊆P:=Xq.isTransitive fb _ cp
  rcases he.2.2.1 (I f) cp with⟨heF,hi,_⟩;have en:=(jJ (eK hn)).2
  have ho:{ξ:Z.{u}|ξ∈I f∧bz s (Y (Y e (I f)) ξ)}.Finite:=by
   let inv:=fun k:Z.{u}=>@dite _ (∃ξ∈I f,Y (Y e (I f)) ξ=k) (Q0 _) (fun h=>Q3 h) (fun _=>∅)
   refine((fc (bP s)).image inv).subset fun ξ ⟨bm,e3⟩=>?_
   refine⟨Y (Y e (I f)) ξ,(cX hs).mp e3,?_⟩;have hv:∃η∈I f,Y (Y e (I f)) η=Y (Y e (I f)) ξ:=
    ⟨ξ,bm,rfl⟩
   dsimp only[inv];rw[W0 hv];rcases Q2 hv with⟨aJ,cu⟩;exact hi _ aJ ξ bm cu
  refine bS.mpr ⟨fun ξ h=>e8 (Xh h).1,(en.union ho).subset fun ξ h=>?_⟩;rcases Xh h with⟨bm,h1|h2⟩
  · exact Q8 (Xi ⟨bm,h1⟩)
  · exact Q9 ⟨bm,h2⟩
 have cy:aV P I∈M:=V.aw L (V.d (dN V).1 L) df dv fun f m=>⟨bj f,bw m⟩
 have cx:aV P av∈M:=V.aw L g0 hu cs fun f m=>⟨O (bj f) (I f),(l f m).1⟩
 have hC:∀f∈P,Y (aV P I) f=I f:=fun _ h=>bw h;have hB:∀f∈P,Y (aV P av) f=av f:=fun _ h=>bw h
 let aF:=aV P I;let gF:=aV P av;have c1:aV cn ei∈M:=V.w eh ((V.F L).1) aj ![aF,gF,s,e]
  (V4 cy cx (f7 V hs) he.1)
  (aU (aT (aY V 3 2 0) (aU (aT (aY V 5 3 0) (bl (bQ (aZ 0 3) (aT (aZ 0 2) (b7 (d4 V 1 0)
   (aU (aT (aU (aT (aY V 10 4 0) (aY V 0 2 1))) (d4 V 8 0)))))))))))
  fun f m y hE=>by
   have ab:=c m;rcases a2 f ab with⟨_,hw,hG⟩;have cp:=(l f ab).2.2.1
   have ez:∀ξ,ξ∈ei f↔ξ∈I f∧(bz (av f) ξ∨∃k∈M,(∃ea∈M,O (I f) ea∈e∧O ξ k∈ea)∧bz s k):=
    fun ξ=>Qs.trans (W5 fun bm=>YP ⟨fun e3=>⟨_,V.t _ V.b _ (aX (he.2.2.1 _ cp).1 bm),
     (dK V he cp bm).mpr rfl,e3⟩,
     fun⟨k,_,hke,e3⟩=>((dK V he cp bm).mp hke)▸e3⟩)
   exact⟨fun hy=>⟨I f,hw,jo ⟨f,ab,rfl⟩,av f,hG,jo ⟨f,ab,rfl⟩,
    fun ξ _=>by rw[←hy];exact ez ξ⟩,
    fun⟨a1,_,e4,g1,_,gu,hall⟩=>by
     have hae:=cS (show O f a1∈aF from e4);subst hae
     have hge:=cS (show O f g1∈gF from gu);subst hge;exact(Qx fun ξ=>
      ⟨fun h=>(ez ξ).mpr ((hall ξ (V.T hE h)).mp h),
       fun h=>(hall ξ (V.T hw (Xh h).1)).mpr ((ez ξ).mp h)⟩).symm⟩
 obtain⟨k,e0,eg,ai,f1,hk⟩:=V.am eh f2 L c1 (bA aj);have fa:∀f∈e0,cT (Y (be (aV cn ei) e0) f)=k:=
  fun f m=>by rw[e5 (bA aj) ai m];exact hk f m
 obtain⟨R,hR,hb,fR,bn,fE,hD,fn⟩:=V.aH k eg (fun _ h=>c (ai h)) f1 (V.p c1 eg) (fB (bA aj) ai) fa
 have g:∀{f},f∈hb→f∈cn:=fun h=>ai (bn h);have ew:∀f∈hb,Y (be (aV cn ei) e0) f=ei f:=fun f m=>by
  rw[e5 (bA aj) ai (bn m),bw (g m)]
 have gv:R∈M:=V.M (jJ hR).2 fun x hx=>V.T L ((jJ hR).1 hx);have hA:QC M R:=V.aN gv (jJ hR).2
 obtain⟨gR,hq,ee,i,fv,er⟩:=V.aB fR fE (fun f m=>c (g m)) gv hA hJ hL cx rfl
  (fun f m _ hz _ _ hp _=>(c5 (l f (c (g m))).2.2.2 (hp▸hz)).2.1)
  (fun f m=>(ca.mp (l f (c (g m))).2.2.2).2.1.subset fun _ h=>(Xh h).1)
  (fun f m=>(ca.mp (l f (c (g m))).2.2.2).2.2)
  (fun f m=>(a2 f (c (g m))).2.2)
 have hj:aV hq (fun f=>Y e (I f))∈M:=V.w ee (V.q (V.d L V.b))
  (fun f m=>aX he.2.1 (l f (c (g (i m)))).2.2.1)
  ![aF,e] (V2 cy he.1)
  (aU (aT (aY V 3 2 0) (aY V 4 0 1)))
  fun f m y _=>by
   have ab:=c (g (i m));have cm:=(l f ab).2.2.1;exact⟨fun hy=>⟨I f,(a2 f ab).2.1,jo ⟨f,ab,rfl⟩,
    (bV he.2.1 cm).mpr hy⟩,
    fun⟨_,_,h1,h2⟩=>(bV he.2.1 cm).mp ((cS h1)▸(show _∈e from h2))⟩
 obtain⟨eR,hP,eb,o,fs,ev⟩:=V.aB ee fv (fun _ h=>h) gv hA V.b V.D hj rfl (fun f m _ hz _ _ hp _=>
  (dC (he.2.2.1 _ (l f (c (g (i m)))).2.2.1).1 (hp▸hz)).2)
  (fun f m=>((jJ hR).2.image (fun ξ=>O ξ (Y (Y e (I f)) ξ))).subset fun z hz=>by
   rcases Xh hz with⟨hr,ξ,bm,k,rfl⟩;have hf:=(he.2.2.1 _ (l f (c (g (i m)))).2.2.1).1
   exact⟨ξ,bm,W4 (O ξ) ((bV hf (dC hf hr).1).mp hr)⟩)
  (fun f m x hO hN h1 h2=>by
   have hf:=(he.2.2.1 _ (l f (c (g (i m)))).2.2.1).1;exact((bV hf (dC hf h1).1).mp h1).symm.trans
    ((bV hf (dC hf h1).1).mp h2))
  (fun f m=>(jv (aX he.2.1 (l f (c (g (i m)))).2.2.1)).1)
 obtain⟨f,ch,δ,b1,el,cv,ej⟩:=ir V eb fs (fun η aJ=>c (g (i (o aJ)))) gv cy rfl cx rfl (V.p c1 eb)
  (Qx fun z=>⟨fun hz=>by
   rcases bJ.mp hz with⟨h1,η,aJ,_,hp⟩;cases(cS (hp▸h1)).symm;exact hp▸jo ⟨η,aJ,rfl⟩,
   fun hz=>by obtain⟨η,aJ,rfl⟩:=jp hz;exact bJ.mpr ⟨jo ⟨η,g (i (o aJ)),rfl⟩,η,aJ,_,rfl⟩⟩)
  (fun η aJ=>(l η aJ).2.2.1) (fun η aJ=>(l η aJ).2.2.2)
  (fun η aJ=>aj η (g (i (o aJ))))
  (fun a0 h1 aL h2 e1 e2=>by
   have s1:=c (g (i (o h1)));have s2:=c (g (i (o h2)))
   exact ep a0 s1 aL s2 (by
    rw[(l a0 s1).1,(l aL s2).1,bo a0 (g (i (o h1))),bo aL (g (i (o h2))),e1,e2]))
  (fun a0 h1 aL h2 hF=>by
   have d1:=i (o h1);have d2:=i (o h2);rw[←ew a0 d1,←ew aL d2];exact fn a0 d1 aL d2 hF)
 have ci:=g (i (o ch));have ab:=c ci;have cm:=(l f ab).2.2.1
 have b2:=g (i (o b1));have bi:=c b2;have hc:=(l δ bi).2.2.1
 have hh:(O s (I f)).pair (av f)∈ct M e:=by
  have:=cr.mp (c2 _ (aX cs ab));rwa[(l f ab).1,bo f ci]at this
 have hg:(O s (I δ)).pair (av δ)∈ct M e:=by
  have:=cr.mp (c2 _ (aX cs bi));rwa[(l δ bi).1,bo δ b2]at this
 obtain⟨r,ha,g2⟩:=it V he hs cm hc (l f ab).2.2.2 (l δ bi).2.2.2 hh hg cv
  ((er f (o ch)).trans (er δ (o b1)).symm)
  ((ev f ch).trans (ev δ b1).symm) ej
 rw[←bo f ci,←(l f ab).1]at ha;rw[←bo δ b2,←(l δ bi).1]at g2;exact hl _ (aX cs ab) _ (aX cs bi)
  (fun cu=>el (ep f ab δ bi cu)) ⟨r,ha,g2⟩
private noncomputable def cY(M:Set Z.{u}):Z.{u}:=K (fun z=>∃a∈a9 M,∃b∈bX a ba,z=O a b)
 (bf (a9 M) (bX (a9 M) ba))
private lemma ds{M:Set Z.{u}}(i:ZM M){z:Z.{u}} :z∈cY M↔∃a∈a9 M,∃c∈bX a ba,z=O a c:=
 Qs.trans ⟨fun h=>h.2,fun⟨a,hα,c,hσ,hz⟩=>by
  subst hz;rcases ca.mp hσ with⟨l,k,j⟩;exact⟨js ⟨a,hα,c,ca.mpr ⟨fun w f=>by
   obtain⟨e,d,b,g,rfl⟩:=jt (l f);exact js ⟨e,Xq.isTransitive i.n a hα d,b,g,rfl⟩,
   k,j⟩,rfl⟩,a,hα,c,hσ,rfl⟩⟩
private lemma eU{M:Set Z.{u}}(c:ZM M):cY M∈M:=by
 have b:=c.j;have g:=dO c;have f:=c.d b (c.A b g).1;refine c.e f ![a9 M,ba] (V2 b g)
  (bp c 1 (aU (aT (gP c 0 1 4) (bx c 2 1 0))))
  fun z h=>W6 fun α=>W5 fun _=>⟨fun⟨σ,hσ,heq⟩=>⟨σ,(c.a (heq▸c.T f h)).2,hσ,heq⟩,
   fun⟨σ,_,hσ,heq⟩=>⟨σ,hσ,heq⟩⟩
private def d9(e s a b:Z.{u}):Prop:=∃c∈bg a,cV e s (bg a) (cj a) c∧cV e s (bg b) (cj b) c∧
 ce e s (bg a) (cj a) c≠ce e s (bg b) (cj b) c
private def hK(M:Set Z.{u})(e q:Z.{u}):Prop:=∃s∈bk ba,∃p∈bX (cY M) Q,q=O s p∧
 ∀a z₂ k:Z.{u},O a k∈p→O z₂ k∈p→bg a∈bg z₂→d9 e s a z₂
private noncomputable def cD(M:Set Z.{u})(e:Z.{u}):Z.{u}:=K (hK M e) (bf (bk ba) (bX (cY M) Q))
private lemma c8{M:Set Z.{u}}{e q:Z.{u}} :q∈cD M e↔hK M e q:=
 Qs.trans ⟨fun h=>h.2,fun⟨s,hs,p,hp,heq,hd⟩=>⟨heq▸js ⟨s,hs,p,hp,rfl⟩,s,hs,p,hp,heq,hd⟩⟩
private lemma cZ{M:Set Z.{u}}{e s p:Z.{u}} (h:O s p∈cD M e) :s∈bk ba∧p∈bX (cY M) Q∧
 ∀a z₂ k:Z.{u},O a k∈p→O z₂ k∈p→bg a∈bg z₂→d9 e s a z₂:=by
 obtain⟨s1,c,p1,d,b,f⟩:=c8.mp h;rcases Xj b with⟨rfl,rfl⟩;exact⟨c,d,f⟩
private lemma fp{M:Set Z.{u}}(o:ZM M){e:Z.{u}} (he:c6 M e):cD M e∈M:=by
 have ch:=(dN o).1;have bm:=eU o;have b2:=(o.A bm o.b).1;have c2:=dO o
 have a1:bs M (fun v:Fin 7→Z.{u}=>∃L∈v 2,∃y∈v 6,∃x∈v 6,¬y=x∧(O L y∈v 3∨(¬bz (v 3) L∧∃k∈M,
  (∃eb∈M,O (v 2) eb∈v 0∧O L k∈eb)∧O k y∈v 1))∧
  (O L x∈v 5∨(¬bz (v 5) L∧∃k∈M,(∃eb∈M,O (v 4) eb∈v 0∧O L k∈eb)∧O k x∈v 1))):=
  bp o 2 (bp o 7 (bp o 8 (aT (bM (cJ 1 0)) (aT (fy o 3 4 5 6 2 1) (fy o 3 4 7 8 2 0)))))
 refine o.e (o.d ch b2) ![bk ba,bX (cY M) Q,cY M,Q,e,ba] (V6 ch b2 bm o.b he.1 c2)
  (bp o 1 (bp o 3 (aT (bx o 2 1 0) (bT o 5 (bT o 6 (bT o 8 (bE (aY o 3 2 0) (bE (aY o 3 1 0)
   (bl (bl (bl (bl (bE (bx o 6 3 2) (bE (bx o 5 1 0) (bE (aZ 3 1)
    (b0 (![14,8,3,2,1,0,15]) a1))))))))))))))))
  fun q _=>W6 fun s=>W5 fun hs=>W6 fun p=>W5 fun hp=>W5 fun _=>by
   have I:∀c i f g,c∈a9 M→i∈bX c ba→f∈a9 M→g∈bX f ba→c∈f→((∃L∈c,∃y∈ba,∃x∈ba,y≠x∧
    (O L y∈i∨(¬bz i L∧∃k∈M,(∃eb∈M,O c eb∈e∧O L k∈eb)∧O k y∈s))∧
    (O L x∈g∨(¬bz g L∧∃k∈M,(∃eb∈M,O f eb∈e∧O L k∈eb)∧O k x∈s)))↔
    d9 e s (O c i) (O f g)):=
    fun c i f g w l m j df=>by
     have b1:c⊆f:=Xq.isTransitive (bq o.n m) c df;unfold d9;simp only[bh,co]
     refine W6 fun L=>W5 fun a2=>⟨?_,?_⟩
     · rintro⟨y,_,x,_,ci,h1,h2⟩;rcases(d6 o he hs w l a2).mp h1 with⟨bj,cs⟩
       rcases(d6 o he hs m j (b1 a2)).mp h2 with⟨bi,cp⟩
       exact⟨bj,bi,fun cx=>ci (cs.symm.trans (cx.trans cp))⟩
     · rintro⟨bj,bi,ci⟩;have hb:∀β τ,τ∈bX β ba→cV e s β τ L→ce e s β τ L∈ba:=fun β τ cn hd=>by
        unfold ce;split_ifs with h
        · exact(eB cn h).2.1
        · exact aX (cC hs) ((cX hs).mp (hd.resolve_left h))
       exact⟨_,hb c i l bj,_,hb f g j bi,ci,(d6 o he hs w l a2).mpr ⟨bj,rfl⟩,
        (d6 o he hs m j (b1 a2)).mpr ⟨bi,rfl⟩⟩
   apply Yt;constructor
   · intro aJ bo bn k a0 aL P;rcases c5 hp a0 with⟨ab,hk,_⟩;have V:=(c5 hp aL).1
     obtain⟨c,w,i,l,rfl⟩:=(ds o).mp ab;obtain⟨f,m,g,j,rfl⟩:=(ds o).mp V
     rcases o.a (o.T bm ab)with⟨aF,aj⟩;rcases o.a (o.T bm V)with⟨av,ai⟩;simp only[bh]at P
     exact(I c i f g w l m j P).mp (aJ _ ab _ V k hk a0 aL c aF i aj f av g ai rfl rfl P)
   · intro aJ bo ab bn V k _ a0 aL c _ i _ f _ g _ c1 cy P
     have d1:bo=O c i:=c1;have dv:bn=O f g:=cy;rw[d1]at ab a0;rw[dv]at V aL
     obtain⟨_,w,_,l,cv⟩:=(ds o).mp ab;obtain⟨_,m,_,j,cu⟩:=(ds o).mp V
     rcases Xj cv with⟨rfl,rfl⟩;rcases Xj cu with⟨rfl,rfl⟩;exact(I c i f g w l m j P).mpr
      (aJ _ _ k a0 aL (by have cm:c∈f:=P;simpa only[bh] using cm))
private noncomputable def gD(M:Set Z.{u})(e:Z.{u}):Z.{u}:=K (fun w=>∃a b s p:Z.{u},
 O a b∈cD M e∧O s p∈cD M e∧
 w=O (O a b) (O s p)∧s⊆a∧p⊆b)
 (bf (cD M e) (cD M e))
private noncomputable def dj(M:Set Z.{u})(e:Z.{u}):Z.{u}:=O (cD M e) (gD M e)
private lemma cE{M:Set Z.{u}}{e q:Z.{u}} :QM (dj M e) q↔q∈cD M e:=
 ⟨fun⟨_,_,h,a⟩=>(Xj h).1▸a,fun a=>⟨_,_,rfl,a⟩⟩
private lemma di{M:Set Z.{u}}{e h q:Z.{u}} :QK (dj M e) h q↔∃b c s p:Z.{u},h=O b c∧q=O s p∧
 h∈cD M e∧q∈cD M e∧s⊆b∧p⊆c:=by
 constructor
 · rintro⟨_,_,g,_,_,k⟩;rcases Xj g with⟨rfl,rfl⟩;obtain⟨_,b,c,s,p,f,d,j,i,a⟩:=Xh k
   rcases Xj j with⟨rfl,rfl⟩;exact⟨b,c,s,p,rfl,rfl,f,d,i,a⟩
 · rintro⟨b,c,s,p,rfl,rfl,f,d,i,a⟩;exact⟨_,_,rfl,f,d,Xi ⟨js ⟨_,f,_,d,rfl⟩,b,c,s,p,f,d,rfl,i,a⟩⟩
private lemma gE{M:Set Z.{u}}(b:ZM M){e:Z.{u}} (n:c6 M e):dj M e∈M:=by
 have c:=fp b n;refine b.f c (b.e (b.d c c) ![cD M e] (Ya (c)) (bp b 1 (bp b 2 (aT (bx b 2 1 0)
  (aU (aU (aU (aU (aT (bx b 5 3 2) (aT (bx b 4 1 0) (aT (da b 1 3) (da b 0 2)))))))))))
  fun w _=>Yt ⟨fun⟨q1,h1,q2,h2,ew,s',_,p',_,s,_,p,_,e1,e2,hs,hp⟩=>by
   have m:w=O q1 q2:=ew;have j:q1=O s' p':=e1;have i:q2=O s p:=e2
   exact⟨s',p',s,p,j▸h1,i▸h2,by rw[m,j,i],hs,hp⟩,
   fun⟨s',p',s,p,h1,h2,hw,hs,hp⟩=>by
    rcases b.a (b.T c h1)with⟨g,h⟩;rcases b.a (b.T c h2)with⟨k,l⟩
    exact⟨_,h1,_,h2,hw,s',g,p',h,s,k,p,l,rfl,rfl,hs,hp⟩⟩)
private lemma fI{M:Set Z.{u}}{e:Z.{u}} :O.{u} ∅ ∅∈cD M e:=
 c8.mpr ⟨∅,ck.mpr ⟨0,⟨fun _ h=>(Qe _ h).elim,fun _ h=>(Qe _ h).elim⟩⟩,
  ∅,ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,
  rfl,fun _ _ _ h=>(Qe _ h).elim⟩
private lemma gg{M:Set Z.{u}}{e:Z.{u}} :QP (dj M e):=by
 refine⟨cD M e,gD M e,rfl,fun z hz=>by
  obtain⟨a,ha,b,hb,rfl⟩:=jt (Xh hz).1;exact⟨a,ha,b,hb,rfl⟩,
  fun q c=>by
   obtain⟨s,_,p,_,rfl,_⟩:=c8.mp c;exact Xi ⟨js ⟨_,c,_,c,rfl⟩,s,p,s,p,c,c,rfl,fun _ h=>h,fun _ h=>h⟩,
  fun _ _ _ _ _ _ g P=>by
   obtain⟨_,s2,p2,s1',p1',m,_,f,j,l⟩:=Xh g;obtain⟨_,s1,p1,s0,p0,_,n,d,i,k⟩:=Xh P
   rcases Xj f with⟨rfl,rfl⟩;rcases Xj d with⟨hm,rfl⟩;rcases Xj hm with⟨rfl,rfl⟩
   exact Xi ⟨js ⟨_,m,_,n,rfl⟩,s2,p2,s0,p0,m,n,rfl,fun _ h=>j (i h),fun _ h=>l (k h)⟩,
  fun _ _ _ _ g V=>by
   obtain⟨_,s',p',s,p,_,_,f,w,y⟩:=Xh g;obtain⟨_,s1,p1,s2,p2,_,_,d,o,x⟩:=Xh V
   rcases Xj f with⟨rfl,rfl⟩;rcases Xj d with⟨L,I⟩;rcases Xj L with⟨rfl,rfl⟩
   rcases Xj I with⟨rfl,rfl⟩;exact Yr O (Qx fun z=>⟨fun h=>o h,fun h=>w h⟩)
    (Qx fun z=>⟨fun h=>x h,fun h=>y h⟩),
  ⟨O.{u} ∅ ∅,fI,fun q c=>by
   obtain⟨s,_,p,_,rfl,_⟩:=c8.mp c;exact Xi ⟨js ⟨_,c,_,fI,rfl⟩,s,p,∅,∅,c,fI,rfl,
    fun _ h=>(Qe _ h).elim,
    fun _ h=>(Qe _ h).elim⟩⟩⟩
private lemma e6{e s o b a:Z.{u}} (p:s∈bk ba)(g:o∈bk ba)(c:s⊆o) (w:d9 e s b a):d9 e o b a:=by
 rcases w with⟨q,h,n,m,k⟩;rcases fG p g c n with⟨f,j⟩;rcases fG p g c m with⟨d,i⟩
 exact⟨q,h,f,d,fun l=>k (j.symm.trans (l.trans i))⟩
private lemma gG{M:Set Z.{u}}{e s b p:Z.{u}} (j:O s p∈cD M e)(f:b∈bk ba)(a:s⊆b) :
 QK (dj M e) (O b p) (O s p):=by
 rcases cZ j with⟨l,m,n⟩;have g:O b p∈cD M e:=c8.mpr ⟨b,f,p,m,rfl,
  fun d c k q o i=>e6 l f a (n d c k q o i)⟩
 exact di.mpr ⟨b,p,s,p,rfl,rfl,g,j,a,fun _ h=>h⟩
private lemma ii{M:Set Z.{u}}{e s p z:Z.{u}} (V:O s p∈cD M e)(hz:z∈cY M) :
 ∃L:Z.{u},QK (dj M e) (O s L) (O s p)∧∃k∈Q,O z k∈L:=by
 by_cases g:bz p z
 · rcases g with⟨k,hk⟩;exact⟨p,di.mpr ⟨s,p,s,p,rfl,rfl,V,V,fun _ h=>h,fun _ h=>h⟩,
    k,(c5 (cZ V).2.1 hk).2.1,hk⟩
 · rcases cZ V with⟨hs,hp,hd⟩;rcases ca.mp hp with⟨P,c,ai⟩
   let b:ℕ:=c.toFinset.sup (fun w=>bK (cj w)+1);let k:=aS b;have d:∀a,O a k∉p:=fun a hm=>by
    have l:bK (cj (O a k))<b:=Wo (Ws _) (Yh (f:=fun w=>bK (cj w)+1) (c.mem_toFinset.mpr hm))
    rw[co,cI]at l;exact Ym b l
   let L:=YW (O z k) p;have aj:L∈bX (cY M) Q:=ca.mpr ⟨fun w hw=>(Y1 hw).elim
    (fun he=>he▸js ⟨z,hz,k,bc b,rfl⟩)
    fun hm=>P hm,
    (c.insert (O z k)).subset fun _ h=>Y1 h,
    fun x I y h1 h2=>by
     rcases Y1 h1 with o|j <;>
      rcases Y1 h2 with n|i
     · exact(Xj o).2.trans (Xj n).2.symm
     · rcases Xj o with⟨rfl,rfl⟩;exact Q7 (g ⟨y,i⟩)
     · rcases Xj n with⟨rfl,rfl⟩;exact Q7 (g ⟨I,j⟩)
     · exact ai x I y j i⟩
   have ab:O s L∈cD M e:=c8.mpr ⟨s,hs,L,aj,rfl,fun a q m h1 h2 l=>by
    rcases Y1 h1 with o|j <;>
     rcases Y1 h2 with n|i
    · rcases Xj o with⟨rfl,_⟩;rcases Xj n with⟨rfl,_⟩;exact(Qr _ l).elim
    · rcases Xj o with⟨_,rfl⟩;exact Q7 (d q i)
    · rcases Xj n with⟨_,rfl⟩;exact Q7 (d a j)
    · exact hd a q m j i l⟩
   exact⟨L,di.mpr ⟨s,L,s,p,rfl,rfl,ab,V,fun _ h=>h,fun _ h=>Y0 (Q9 h)⟩,k,bc b,Y0 (Q8 rfl)⟩
private noncomputable def fi(x:Z.{u}):List Z.{u}→List Z.{u}
 | []=>[x]
 | y::ys=>@ite _ (bg (bg x)⊆bg (bg y)) (Q0 _)
  (x::y::ys) (y::fi x ys)
private noncomputable def eT:List Z.{u}→List Z.{u}
 | []=>[]
 | x::xs=>fi x (eT xs)
private lemma gq(x:Z.{u}):∀l:List Z.{u},(fi x l).Perm (x::l)
 | []=>Xb.refl _
 | y::ys=>by
  unfold fi;split_ifs
  · exact Xb.refl _
  · exact((gq x ys).cons y).trans (Xb.swap x y ys)
private lemma gc:∀l:List Z.{u},(eT l).Perm l
 | []=>Xb.refl _
 | x::xs=>(gq x (eT xs)).trans ((gc xs).cons x)
private lemma gA:∀(l:List Z.{u}),(∀w∈l,(bg (bg w)).IsOrdinal)→
 (eT l).Pairwise (fun a b=>bg (bg a)⊆bg (bg b))
 | [],_=>List.Pairwise.nil
 | x::xs,ho=>by
  have p:=gA xs fun w j=>ho w (X9 x j);have g:=ho x (X8 ..)
  have q:∀w∈eT xs,(bg (bg w)).IsOrdinal:=fun w j=>ho w (X9 x ((gc xs).mem_iff.mp j))
  have f:∀(m:List Z.{u}),(∀w∈m,(bg (bg w)).IsOrdinal)→m.Pairwise (fun a b=>bg (bg a)⊆bg (bg b))→
   (fi x m).Pairwise (fun a b=>bg (bg a)⊆bg (bg b)):=by
   intro m;induction m with
   | nil=>exact fun _ _=>List.pairwise_singleton _ _
   | cons y P ih=>
    intro d i;unfold fi;rcases XQ.mp i with⟨L,o⟩;split_ifs with c
    · exact XQ.mpr ⟨fun z s=>(List.mem_cons.mp s).elim (fun e=>e▸c) (fun h u I=>L z h (c I)),i⟩
    · have n:bg (bg y)⊆bg (bg x):=by
       rcases cA g (d y (X8 ..))with h|h|h
       · exact Q7 (c ((d y (X8 ..)).isTransitive _ h))
       · exact Q7 (c (h▸fun _ I=>I))
       · exact Xq.isTransitive g _ h
      refine XQ.mpr ⟨fun z s=>?_,ih (fun w j=>d w (X9 y j)) o⟩
      rcases List.mem_cons.mp ((gq x P).mem_iff.mp s)with rfl|k
      · exact n
      · exact L z k
  exact f (eT xs) q p
private lemma iO{d:ℕ}{q:Z.{u}} (c:{w:Z.{u}|w∈q}.Finite)(s:cT q=d) (x:∀w∈q,(bg (bg w)).IsOrdinal) :
 ∃u:Z.{u},Qq u (aS d) q∧(∀i∈aS d,∀j∈aS d,Y u i=Y u j→i=j)∧(∀w∈q,∃i∈aS d,Y u i=w)∧
  (∀i∈aS d,∀j∈aS d,i∈j→bg (bg (Y u i))⊆bg (bg (Y u j))):=by
 let n:=eT c.toFinset.toList;have f:n.Perm c.toFinset.toList:=gc _;have b:n.length=d:=by
  rw[f.length_eq,Finset.length_toList,←eE c,s]
 have y:n.Nodup:=f.nodup_iff.mpr (Finset.nodup_toList _);have p:=gA c.toFinset.toList
  fun w hw=>x w (c.mem_toFinset.mp (Wl.mp hw))
 let e:ℕ→Z.{u}:=fun k=>@dite _ (k<n.length) (Q0 _) (fun h=>n.get ⟨k,h⟩) (fun _=>∅)
 let u:=aV (aS d) (fun i=>e (bK i));have a:∀k (o:k<d),Y u (aS k)=n.get ⟨k,b▸o⟩:=fun k o=>by
  rw[bw ((cg k d).mp o)];dsimp only[e];have m:bK (aS k)<n.length:=by rw[cI,b];exact o
  rw[W0 m];congr 1;exact Wx (cI k)
 refine⟨u,bA fun i hi=>by
  obtain⟨k,rfl,o⟩:=dB hi;have m:bK (aS k)<n.length:=by rw[cI,b];exact o
  dsimp only[e];rw[W0 m];exact c.mem_toFinset.mp (Wl.mp (f.mem_iff.mp (X6 n ⟨_,m⟩))),
  fun i hi j hj L=>by
   obtain⟨V,rfl,l⟩:=dB hi;obtain⟨P,rfl,g⟩:=dB hj;rw[a V l,a P g]at L
   exact W4 aS (W4 Fin.val ((YN.get_inj_iff y).mp L)),
  fun w hw=>by
   obtain⟨⟨k,o⟩,ai⟩:=X7.mp (f.mem_iff.mpr (Wl.mpr (c.mem_toFinset.mpr hw)));have I:k<d:=b▸o
   exact⟨aS k,(cg k d).mp I,(a k I).trans ai⟩,
  fun i hi j hj ab=>by
   obtain⟨V,rfl,l⟩:=dB hi;obtain⟨P,rfl,g⟩:=dB hj;rw[a V l,a P g]
   exact List.pairwise_iff_get.mp p ⟨V,b▸l⟩ ⟨P,b▸g⟩ ((cg V P).mpr ab)⟩
private lemma il{M:Set Z.{u}}(hM:ZM M) {e s:Z.{u}}(he:c6 M e)(hs:s∈bk ba)
 {d:ℕ}(hd:0<d)(a1 a2 g1 g2:Fin d→Z.{u})(V:Fin d→ℕ)
 (y:∀i,a1 i∈a9 M)(ai:∀j,a2 j∈a9 M)
 (bn:∀i,g1 i∈bX (a1 i) ba)
 (bm:∀j,g2 j∈bX (a2 j) ba)
 (ep:∀i,cT (eC (a1 i) (g1 i))=V i)
 (en:∀j,cT (eC (a2 j) (g2 j))=V j)
 (w:∀i j,a1 i∈a2 j)
 (ei:∀i j,∃S:Finset Z.{u},bP s+2*(d*d)+2*WQ.sup V+1≤S.card∧∀I∈S,I∈dL e (a1 i) (a2 j)) :
 ∃s'∈bk ba,s⊆s'∧∀i j:Fin d,d9 e s' (O (a1 i) (g1 i)) (O (a2 j) (g2 j)):=by
 classical
 let g:Fin d→Fin d→Z.{u}→ℕ × ℕ:=fun i j I=>(bK (Y (Y e (a1 i)) I),bK (Y (Y e (a2 j)) I))
 let b:Fin d→Finset Z.{u}:=fun i=>(jJ (eK (bn i))).2.toFinset;let l:Fin d→Finset Z.{u}:=fun j=>
  (jJ (eK (bm j))).2.toFinset
 let C:ℕ:=WQ.sup V;let L:ℕ:=2*d*d+2*(bP s+C)+1;let c:Fin d→Fin d→Finset Z.{u}:=fun i j=>Q3 (ei i j)
 have k:∀i j:Fin d,bP s+2*(d*d)+2*WQ.sup V+1≤(c i j).card∧
  ∀I∈c i j,I∈dL e (a1 i) (a2 j):=fun i j=>Q2 (ei i j)
 let aL:Fin d→Fin d→Finset Z.{u}:=fun i j=>(c i j\b i)\l j;let a:Fin (d*d)→Fin d × Fin d:=fun r=>
  (⟨r.1 / d,Nat.div_lt_of_lt_mul r.2⟩,⟨r.1 % d,Nat.mod_lt r.1 hd⟩)
 let bo:Fin (d*d)→Finset (ℕ × ℕ):=fun r=>(aL (a r).1 (a r).2).image (g (a r).1 (a r).2)
 have b1:∀(i j:Fin d),Set.InjOn (g i j) {I|I∈aL i j}:=fun i j o h1 m h2 bi=>by
  have ev:o∈c i j:=(Wh.mp (Wh.mp h1).1).1;have er:m∈c i j:=(Wh.mp (Wh.mp h2).1).1
  have eh:=((k i j).2 o ev).1;have eg:=((k i j).2 m er).1;have cu:a1 i∈a9 M:=(y i)
  rcases he.2.2.1 _ cu with⟨ea,ci,_⟩;have hk:=W4 (aS ∘ Prod.fst) bi
  dsimp only[Function.comp,g]at hk;rw[cR (aX ea eh),cR (aX ea eg)]at hk;exact ci o eh m eg hk
 obtain⟨s',cn,cy,cm⟩:=iK hs (d*d) bo (fun r=>by
  let i:=(a r).1;let j:=(a r).2;change bP s+2*(d*d)<((aL i j).image (g i j)).card
  rw[Finset.card_image_of_injOn (b1 i j)];have ez:(b i).card≤C:=by
   have:=ep i;rw[eE (jJ (eK (bn i))).2]at this;exact this▸Yh (f:=V) (WS i)
  have ew:(l j).card≤C:=by have:=en j;rw[eE (jJ (eK (bm j))).2]at this;exact this▸Yh (f:=V) (WS j)
  have hs1:(c i j).card - (b i).card≤(c i j\b i).card:=Yg (b i) (c i j)
  have hs2:(c i j\b i).card - (l j).card≤((c i j\b i)\l j).card:=Yg (l j) (c i j\b i)
  have hsr:bP s+2*(d*d)+2*C+1≤(c i j).card:=(k i j).1;change bP s+2*(d*d) < ((c i j\b i)\l j).card
  omega)
  (fun r p hp=>by
   let i:=(a r).1;let j:=(a r).2;obtain⟨I,bj,rfl⟩:=Wg.mp hp;have av:=(Wh.mp (Wh.mp bj).1).1
   rcases(k i j).2 I av with⟨x,a0⟩;have ab:=(bq hM.n (ai j)).isTransitive _ (w i j) x
   have aj:=(he.2.2.1 _ ((y i))).1;have cp:=(he.2.2.1 _ ((ai j))).1;intro bi;apply a0
   have hk:=W4 aS bi;dsimp only[g]at hk;rwa[cR (aX aj x),cR (aX cp ab)]at hk)
  (fun r p q hp hq bi=>by
   let i:=(a r).1;let j:=(a r).2;obtain⟨o,h1,rfl⟩:=Wg.mp hp;obtain⟨m,h2,rfl⟩:=Wg.mp hq
   have el:=(Wh.mp (Wh.mp h1).1).1;have ej:=(Wh.mp (Wh.mp h2).1).1
   have aj:=(he.2.2.1 _ ((y i))).1;have d2:=(he.2.2.1 _ ((y i))).2.1
   have hk:=W4 aS bi;dsimp only[g]at hk;rw[cR (aX aj ((k i j).2 o el).1),
    cR (aX aj ((k i j).2 m ej).1)]at hk
   rw[d2 o ((k i j).2 o el).1 m ((k i j).2 m ej).1 hk])
 have P:∀i j:Fin d,d9 e s' (O (a1 i) (g1 i)) (O (a2 j) (g2 j)):=fun i j=>by
  have df:i.1*d+j.1<d*d:=by
   have h1:(i.1+1)*d≤d*d:=Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.2)
   have hj:=j.2;rw[Nat.add_mul,Nat.one_mul]at h1;omega
  let r:Fin (d*d):=⟨i.1*d+j.1,df⟩
  have cx:(a r).1=i:=Wx (by
   dsimp only[a,r];rw[Nat.mul_comm i.1 d,Nat.mul_add_div hd,Nat.div_eq_of_lt j.2,Nat.add_zero])
  have cv:(a r).2=j:=Wx (by
   dsimp only[a,r];rw[Nat.mul_comm i.1 d,Nat.mul_add_mod,Nat.mod_eq_of_lt j.2])
  obtain⟨p,hp,aJ,aF,a0⟩:=cm r;obtain⟨I,bj,rfl⟩:=Wg.mp hp;rw[cx,cv]at bj aJ aF a0
  rcases Wh.mp bj with⟨cs,dv⟩;rcases Wh.mp cs with⟨av,d1⟩;have x:=((k i j).2 I av).1
  have ab:=(bq hM.n (ai j)).isTransitive _ (w i j) x;have ch:¬bz (g1 i) I:=fun h=>
   d1 ((Ye.mem_toFinset _).mpr (Xi ⟨x,h⟩))
  have b2:¬bz (g2 j) I:=fun h=>dv ((Ye.mem_toFinset _).mpr (Xi ⟨ab,h⟩))
  have aj:=(he.2.2.1 _ ((y i))).1;have cp:=(he.2.2.1 _ ((ai j))).1;have ee:=cR (aX aj x)
  have eb:=cR (aX cp ab);dsimp only[g]at aJ aF a0;rw[ee,eb]at a0
  have c2:bz s' (Y (Y e (a1 i)) I):=(cX cn).mpr (ee▸(cg _ _).mp aJ)
  have c1:bz s' (Y (Y e (a2 j)) I):=(cX cn).mpr (eb▸(cg _ _).mp aF);unfold d9;simp only[bh,co]
  refine⟨I,x,Q9 c2,Q9 c1,?_⟩;unfold ce;rwa[W3 ch,W3 b2]
 exact⟨s',cn,cy,P⟩
private lemma ik{M W:Set Z.{u}}(hM:ZM M)(hW:ZM W) (bn:M⊆W){g R:Z.{u}}{d:ℕ}(aF:g∈W)(aJ:¬QC W g)
 (ab o x:Fin d→Z.{u}→Z.{u})(d1:Z.{u}→Z.{u})
 (e:∀i:Fin d,∀b∈g,ab i b∈cY M∧o i b∈a9 W∧o i b∈d1 b∧o i b∉R∧x i b∈bX (o i b) ba∧
  ab i b=O (o i b) (x i b))
 (a2:∀i:Fin d,aV g (ab i)∈W) :
 ∃(l:Z.{u})(aL:Fin d→ℕ),l∈W∧l⊆g∧¬QC W l∧∀(i:Fin d),∀b∈l,cT (eC (o i b) (x i b))=aL i:=by
 let cn:=a9 W;have P:=hW.j;have ai:=hW.n;have dv:cY M∈W:=bn (eU hM)
 have bj:∀m (hm:m≤d),∃I'∈W,I'⊆g∧¬QC W I'∧∀(i:Fin d),i.1<m→∃c:ℕ,∀b∈I',cT (eC (o i b) (x i b))=c:=by
  intro m;induction m with
  | zero=>exact fun _=>⟨g,aF,fun _ h=>h,aJ,fun _ h=>Q7 (Yn _ h)⟩
  | succ m ih=>
   intro hm;obtain⟨Im,a0,k,b1,bi⟩:=ih (X1 hm);let f:Fin d:=⟨m,hm⟩
   let cu:=fun b:Z.{u}=>eC (o f b) (x f b);have I:∀b∈Im,cu b∈cP cn:=fun b q=>by
    rcases jJ (eK (e f b (k q)).2.2.2.2.1)with⟨h1,h2⟩;exact bS.mpr ⟨fun _ h=>
     Xq.isTransitive ai _ (e f b (k q)).2.1 (h1 h),h2⟩
   have bm:aV Im cu∈W:=hW.w a0 ((hW.F P).1) I ![aV g (ab f)] (Ya (a2 f))
    (aU (aT (aY hW 3 2 0) (aU (aU (aT (bx hW 2 1 0) (bl (bQ (aZ 0 4)
     (aT (aZ 0 2) (d4 hW 1 0)))))))))
    fun b q y cv=>by
     have s:=k q;have cp:=hW.T dv (e f b s).1;rcases hW.a ((e f b s).2.2.2.2.2▸cp)with⟨cs,cy⟩
     exact⟨fun hy=>⟨ab f b,cp,jo ⟨b,s,rfl⟩,o f b,cs,x f b,cy,(e f b s).2.2.2.2.2,
      fun ξ _=>by rw[←hy];exact Qs⟩,
      fun⟨z1,_,hz1,a1,_,g1,_,hp1,hall⟩=>by
       have ez:=cS (show O b z1∈_ from hz1);subst ez
       rcases Xj ((e f b s).2.2.2.2.2.symm.trans (show ab f b=O a1 g1 from hp1)) with⟨rfl,rfl⟩
       exact(Qx fun ξ=>⟨fun h=>Xi ((hall ξ (hW.T cv h)).mp h),
        fun h=>(hall ξ (hW.T cs (Xh h).1)).mpr (Xh h)⟩).symm⟩
   obtain⟨cm,I',b2,p,ch,c2⟩:=hW.am a0 b1 P bm (bA I)
   refine⟨I',b2,fun _ h=>k (p h),ch,fun i hi=>?_⟩;rcases Yk (Nat.lt_succ_iff.mp hi)with c1|cx
   · have hie:i=f:=Wx c1;subst hie;exact⟨cm,fun b q=>by have:=c2 b q;rwa[bw (p q)]at this⟩
   · obtain⟨ci,df⟩:=bi i cx;exact⟨ci,fun b q=>df b (p q)⟩
 obtain⟨l,aj,V,av,L⟩:=bj d (le_refl d);let aL:Fin d→ℕ:=fun i=>Q3 (L i i.2)
 have bo:∀(i:Fin d),∀b∈l,cT (eC (o i b) (x i b))=aL i:=fun i=>Q2 (L i i.2);exact⟨l,aL,aj,V,av,bo⟩
private lemma im{W:Set Z.{u}}(l:ZM W) {k b e P:Z.{u}}{a a0 V:Z.{u}→Z.{u}} (L:k∈W)(i:b∈W)(c:b⊆e)
 (av:P∈W)(w:Qq P b (a9 W))
 (g:∀γ∈b,Y P γ=a0 γ)
 (n:∀p∈b,∀o∈b,a0 p=a0 o→p=o)
 (aj:aV e V∈W)
 (I:∀γ∈e,V γ∈a9 W)
 (a2:∀d∈k,a d∈b∧a0 (a d)=d)
 (ai:∀d∈k,a d∪V (a d)∈a9 W) :
 aV k (fun d=>a d∪V (a d))∈W:=by
 refine l.m L ![b,P,aV e V] (V3 i av aj) (fun d=>a d∪V (a d)) (fun d aF=>l.t _ l.j _ (ai d aF))
  (bp l 2 (aT (aY l 4 0 1) (aU (aT (aY l 6 1 0) (bl (bQ (aZ 0 4) (b7 (aZ 0 2) (aZ 0 1))))))))
  fun d aF y bj=>by
   rcases a2 d aF with⟨f,q⟩;have a1:=l.T i f;have bi:=l.t _ l.j _ (I _ (c f))
   refine Yt ⟨fun hy=>⟨a d,f,(bV w f).mpr ((g _ f).trans q),V (a d),bi,jo ⟨_,c f,rfl⟩,
    fun x _=>by rw[hy];exact Qu⟩,
    fun⟨γ1,hγ1,ha1,l1,_,hl1,hall⟩=>?_⟩
   have aJ:=n γ1 hγ1 (a d) f (((g γ1 hγ1).symm.trans ((bV w hγ1).mp ha1)).trans q.symm)
   have ab:O γ1 l1∈aV e V:=hl1;rw[aJ]at ab;have el:l1=V (a d):=cS ab;exact Qx fun x=>⟨fun h=>by
    rcases(hall x (l.T bj h)).mp h with h1|h2
    · exact Xl (Q8 (aJ▸h1))
    · exact Xl (Q9 (el▸h2)),
    fun h=>(hall x (l.T (l.s a1 bi) h)).mpr ((Xk h).imp (fun h1=>aJ.symm▸h1) (fun h2=>el.symm▸h2))⟩
private lemma io{W:Set Z.{u}}(hW:ZM W) {o P b e x:Z.{u}}{a a0 ai:Z.{u}→Z.{u}}
 (s:o∈W)(c:o⊆P)(w:b∈W)(d:b⊆e)
 (ab:x∈W)(n:Qq x b (a9 W))
 (f:∀γ∈b,Y x γ=a0 γ)
 (h:∀k∈b,∀i∈b,a0 k=a0 i→k=i)
 (V:aV e ai∈W)
 (q:∀γ∈e,ai γ∈a9 W)
 (I:∀g∈P,a g∈b∧a0 (a g)=g) :
 aV o (fun g=>ai (a g))∈W:=by
 exact hW.m s ![b,x,aV e ai] (V3 w ab V) (fun g=>ai (a g))
  (fun g aj=>hW.t _ hW.j _ (q _ (d (I g (c aj)).1)))
  (bp hW 2 (aT (aY hW 4 0 1) (aY hW 5 0 2)))
  fun g aj y _=>by
   rcases I g (c aj)with⟨p,l⟩;exact⟨fun⟨γ1,hγ1,ha1,hi1⟩=>by
    have av:=h γ1 hγ1 (a g) p (((f γ1 hγ1).symm.trans ((bV n hγ1).mp ha1)).trans l.symm)
    have L:O γ1 y∈aV e ai:=hi1;rw[av]at L;exact cS L,
    fun hy=>⟨a g,p,(bV n p).mpr ((f _ p).trans l),
     by rw[hy];exact jo ⟨_,d p,rfl⟩⟩⟩
private lemma ij{M W:Set Z.{u}}(hM:ZM M)(hW:ZM W) (en:M⊆W){e ab R:Z.{u}}(he:c6 M e){d:ℕ}(hd:0<d)
 (ei:a9 W=a9 M)(e1:ab∈W)(e2:¬QC W ab)
 (cx:∀{o},o∈ab→ o∈a9 W)
 (e3 f ev:Fin d→Z.{u}→Z.{u})
 (gR:Z.{u}→Z.{u})
 (k:∀i:Fin d,∀o∈ab,e3 i o∈cY M∧f i o∈a9 W∧f i o∈gR o∧f i o∉R∧ev i o∈bX (f i o) ba∧
  e3 i o=O (f i o) (ev i o))
 (ee:∀w∈ab,∀s∈ab,f ⟨0,hd⟩ w=f ⟨0,hd⟩ s→w=s)
 (fv:∀i:Fin d,aV ab (e3 i)∈W)
 (ci:∀i:Fin d,aV ab (f i)∈W)
 (ai:∀o∈ab,∀i j:Fin d,i.1≤j.1→f i o⊆f j o)
 (e8:ℕ) :
 ∃(eg:Fin d→ℕ)(o δ:Z.{u}),o∈ab∧δ∈ab∧o≠δ∧(∀i:Fin d,cT (eC (f i o) (ev i o))=eg i)∧
  (∀j:Fin d,cT (eC (f j δ) (ev j δ))=eg j)∧
  (∀i j:Fin d,f i o∈f j δ)∧
  (∀i j:Fin d,∃S:Finset Z.{u},e8+2*(d*d)+2*WQ.sup eg+1≤S.card∧∀ξ∈S,ξ∈dL e (f i o) (f j δ)):=by
 let cp:=a9 W;have ez:=hW.j;have m:=hW.n;have hNW:cY M∈W:=en (eU hM)
 obtain⟨aF,eg,bo,a,e0,fb⟩:=ik hM hW en e1 e2 e3 f ev gR k fv;let i0:Fin d:=⟨0,hd⟩
 let q:Fin d:=⟨d - 1,Nat.sub_lt hd Nat.one_pos⟩;have bn:∀w∈aF,∀s∈aF,f i0 w=f i0 s→w=s:=
  fun w h1 s h2 df=>ee w (a h1) s (a h2) df
 have f2:∀(J:Z.{u}),J∈W→J⊆aF→¬QC W J→∀β∈cp,∃o∈J,β∈f i0 o:=fun J gF a0 hn β cm=>by
  have fa:=hW.c.mp (hW.B cm);let B:=K (fun o=>f i0 o∈bD β) J
  have f1:B∈W:=hW.e gF ![aV ab (f i0),bD β] (V2 (ci i0) fa.1) (aU (aT (aY hW 2 1 0) (aZ 0 3)))
   fun o I=>⟨fun h2=>⟨f i0 o,(hW.c.mp (k i0 o (a (a0 I))).2.1).1,jo ⟨o,a (a0 I),rfl⟩,h2⟩,
    fun⟨_,_,h1,h2⟩=>(cS h1)▸h2⟩
  have hr:QC W B:=by
   have hf:Qq (be (aV ab (f i0)) B) B (bD β):=⟨fun z hz=>by
    rcases bJ.mp hz with⟨g2,o,I,_,hp⟩;obtain⟨_,_,ha⟩:=jp g2
    rcases Xj (hp.symm.trans ha)with⟨rfl,rfl⟩;exact⟨o,I,_,(Xh I).2,hp⟩,
    fun o I=>⟨f i0 o,bJ.mpr ⟨jo ⟨o,a (a0 (Xh I).1),rfl⟩,o,I,_,rfl⟩,fun y hy=>(cS (bJ.mp hy).1)⟩⟩
   exact hW.L f1 fa.2.2 (hW.p (ci i0) f1) hf fun w h1 s h2 df=>by
    have hj:=a (a0 (Xh h1).1);have hi:=a (a0 (Xh h2).1)
    have hh:Y (be (aV ab (f i0)) B) w=f i0 w:=(bV hf h1).mp (bJ.mpr ⟨jo ⟨w,hj,rfl⟩,w,h1,_,rfl⟩)
    have hg:Y (be (aV ab (f i0)) B) s=f i0 s:=(bV hf h2).mp (bJ.mpr ⟨jo ⟨s,hi,rfl⟩,s,h2,_,rfl⟩)
    exact bn w (a0 (Xh h1).1) s (a0 (Xh h2).1) (hh.symm.trans (df.trans hg))
  obtain⟨o,eb,ej⟩:=hW.aA gF hn f1 hr;refine⟨o,eb,?_⟩;rcases cA (bq m (k i0 o (a (a0 eb))).2.1)
   (bq m cm)with h|h|h
  · exact Q7 (ej (Xi ⟨eb,c3.mpr (Q9 h)⟩))
  · exact Q7 (ej (Xi ⟨eb,c3.mpr (Q8 h)⟩))
  · exact h
 let cy:=K (fun P=>∃o∈aF,f i0 o=P) cp;let e4:=be (aV ab (f i0)) aF;have cv:e4∈W:=hW.p (ci i0) bo
 have bm:Qq e4 aF cp:=fB (bA fun o I=>(k i0 o I).2.1) a;have av:∀o∈aF,Y e4 o=f i0 o:=fun o I=>by
  rw[e5 (bA fun η g1=>(k i0 η g1).2.1) a I,bw (a I)]
 have ea:cy∈W:=hW.e ez ![aF,e4] (V2 bo cv) (bp hW 1 (aY hW 3 0 1)) fun P _=>W6 fun o=>W5 fun I=>
  ⟨fun h=>(bV bm I).mpr ((av o I).trans h),fun h=>(av o I).symm.trans ((bV bm I).mp h)⟩
 have eR:¬QC W cy:=fun hq=>e0 (hW.L bo hq cv ⟨fun z hz=>by
  obtain⟨o,I,P,V,rfl⟩:=(bm.1 _ hz);have he:=(bV bm I).mp hz
  exact⟨o,I,P,Xi ⟨V,o,I,(av o I).symm.trans he⟩,rfl⟩,bm.2⟩
  fun w h1 s h2 df=>bn w h1 s h2 ((av w h1).symm.trans (df.trans (av s h2))))
 let g:=fun P:Z.{u}=>@dite _ (∃o∈aF,f i0 o=P) (Q0 _) (fun h=>Q3 h) (fun _=>∅)
 have l:∀P∈cy,g P∈aF∧f i0 (g P)=P:=fun P V=>by dsimp only[g];rw[W0 (Xh V).2];exact Q2 (Xh V).2
 let ep:=fun P:Z.{u}=>g P∪f q (g P);have a1:∀P∈cy,ep P∈cp:=fun P V=>by
  have I:=(l P V).1;have h1:=cx (a I);have h2:=(k q _ (a I)).2.1;change g P∪f q (g P)∈cp
  rcases cA (bq m h1) (bq m h2)with h|h|h
  · have hu:g P∪f q (g P)=f q (g P):=Qx fun x=>Qu.trans ⟨fun ho=>ho.elim
     (fun hx=>Xq.isTransitive (bq m h2) _ h hx) id,Q9⟩
    exact hu.symm▸h2
  · have hu:g P∪f q (g P)=g P:=Qx fun x=>Qu.trans ⟨fun ho=>ho.elim id (fun hx=>h▸hx),Q8⟩
    exact hu.symm▸h1
  · have hu:g P∪f q (g P)=g P:=Qx fun x=>Qu.trans ⟨fun ho=>ho.elim id
     (fun hx=>Xq.isTransitive (bq m h1) _ h hx),Q8⟩
    exact hu.symm▸h1
 have ew:aV cy ep∈W:=im hW ea bo a cv bm av bn (ci q) (fun o I=>(k q o I).2.1) l a1
 obtain⟨er,cu,b,d2,ch⟩:=hW.aI ea (fun _ h=>(Xh h).1) eR ew (bA a1)
 let aJ:Fin d→Z.{u}:=fun i=>aV er (fun P=>f i (g P))
 have gs:∀i:Fin d,aJ i∈W:=fun i=>io hW cu b bo a cv bm av bn (ci i) (fun o I=>(k i o I).2.1) l
 have gu:∀i:Fin d,Qq (aJ i) er cp:=fun i=>bA fun P V=>(k i _ (a (l P (b V)).1)).2.1
 have aj:∀(i:Fin d),∀P∈er,Y (aJ i) P=f i (g P):=fun _ _ V=>bw V;let C:ℕ:=WQ.sup eg
 let L:ℕ:=e8+2*(d*d)+2*C+1;obtain⟨aL,bi,bj,a2,b2,hS⟩:=iS hM hW en he ei hd
  cu (fun _ h=>(Xh (b h)).1) d2 aJ gs gu
  (fun P V i=>by rw[aj i0 P V,aj i P V];exact ai _ (a (l P (b V)).1) i0 i (Yo _))
  (fun β cm=>by
   obtain⟨P,V,fn⟩:=hW.au cu (fun _ h=>(Xh (b h)).1) d2 β cm;refine⟨P,V,?_⟩
   rw[aj i0 P V,(l P (b V)).2];exact fn)
  (fun P V β cm hb i j=>by
   rw[aj i P V,aj j β cm];have c2:=ch P V β cm hb;rw[bw (b V)]at c2;have cn:f q (g P)∈β:=by
    have h1:=cx (a (l P (b V)).1);have h2:=(k q _ (a (l P (b V)).1)).2.1
    have el:=bq m ((Xh (b cm)).1);have fR:=bq m (a1 P (b V))
    have fE:f q (g P)⊆ep P:=fun _ h=>Xl (Q9 h);rcases(dd (bq m h2) fR).mp fE with he|hm
    · exact he.symm▸c2
    · exact Xq.isTransitive el _ c2 hm
   have fs:β=f i0 (g β):=(l β (b cm)).2.symm;rw[fs]at cn;have h1:=ai _ (a (l P (b V)).1) i q
    (YE i.2)
   have h2:=(bq m (k i0 _ (a (l β (b cm)).1)).2.1).isTransitive _ cn
   have h3:=ai _ (a (l β (b cm)).1) i0 j (Yo _);exact fun x hx=>h3 (h2 (h1 hx)))
  L
 let o:=g aL;let δ:=g bj;have d1:o∈aF:=(l aL (b bi)).1;have dv:δ∈aF:=(l bj (b a2)).1
 have b1:=a d1;have cs:=a dv;have eh:o≠δ:=fun df=>Qr aL
  (by have:aL=bj:=(l aL (b bi)).2.symm.trans ((W4 (f i0) df).trans (l bj (b a2)).2)
      exact this▸b2)
 have c1:∀i j:Fin d,f i o∈f j δ:=fun i j=>by
  have c2:=ch aL bi bj a2 b2;rw[bw (b bi)]at c2;have h2:=(k q o b1).2.1
  have el:=bq m (Xh (b a2)).1;have fR:=bq m (a1 aL (b bi));have hL:f q o∈f i0 δ:=by
   rw[(l bj (b a2)).2];rcases(dd (bq m h2) fR).mp (fun _ h=>Xl (Q9 h))with he|hm
   · exact he.symm▸c2
   · exact Xq.isTransitive el _ c2 hm
  have hc:=bq m (k j δ cs).2.1;have hs:=ai δ cs i0 j (Yo _);have gv:f q o∈f j δ:=hs hL
  rcases(dd (bq m (k i o b1).2.1) (bq m h2)).mp (ai o b1 i q (YE i.2)) with he|hm
  · exact he.symm▸gv
  · exact Xq.isTransitive hc _ gv hm
 exact⟨eg,o,δ,b1,cs,eh,fun i=>fb i o d1,fun j=>fb j δ dv,c1,fun i j=>by
  obtain⟨S,hl,hk⟩:=hS i j;refine⟨S,Nat.le_of_eq hl.symm,fun ξ g0=>?_⟩
  have h:=hk ξ g0;rwa[aj i aL bi,aj j bj a2]at h⟩
private lemma ip{M W:Set Z.{u}}(hM:ZM M)(I:ZM W) (j3:M⊆W){e:Z.{u}}(he:c6 M e)
 (kX:¬QC W (a9 M)):f9 W (dj M e):=by
 intro A kw hU kK;by_contra lM;have eR:a9 W=a9 M:=iA hM I j3 kX
 let c1:=a9 W;have cu:=I.j;have e8:=I.n;have ke:cY M∈W:=j3 (eU hM);have kP:=dO I;have lN:=fS I
 obtain⟨hX,jQ,hN,jV⟩:=I.az kw lM;let hJ:=fun m=>bg (Y hX m);let bn:=fun m=>cj (Y hX m)
 have bo:∀m∈c1,Y hX m=O (hJ m) (bn m)∧hJ m∈bk ba∧bn m∈bX (cY M) Q:=fun m o=>by
  obtain⟨s,hs,p,hp,cx,_⟩:=c8.mp (cE.mp (hU _ (aX hN o)));have g0:hJ m=s:=by dsimp only[hJ];rw[cx,bh]
  have g2:bn m=p:=by dsimp only[bn];rw[cx,co]
  exact⟨by rw[g0,g2,cx],g0▸hs,g2▸hp⟩
 have j4:∀m∈c1,hJ m∈W∧bn m∈W:=fun m o=>I.a ((bo m o).1▸I.T kw (aX hN o))
 have kI:aV c1 hJ∈W:=I.ag cu kw jQ hN fun m o=>⟨bn m,(bo m o).1⟩
 obtain⟨s,hs,jM,jB,bm,kr,hg⟩:=I.ap cu I.af (dN I).1 (dN I).2 hJ (fun m o=>(bo m o).2.1) kI
 have hT:aV c1 bn∈W:=I.aw cu kw jQ hN fun m o=>⟨hJ m,(bo m o).1⟩;let pF:=aV c1 bn
 let g1:=fun m:Z.{u}=>K (fun α=>∃σ k,O (O α σ) k∈bn m) c1;have fa:∀m∈jM,g1 m∈cP c1:=fun m o=>
  bS.mpr ⟨fun _ h=>(Xh h).1,(((ca.mp (bo m (bm o)).2.2).2.1).image
   (fun w=>bg (bg w))).subset fun α hL=>by
   obtain⟨_,σ,k,hm⟩:=Xh hL;exact⟨O (O α σ) k,hm,by dsimp only;rw[bh,bh]⟩⟩
 have jZ:aV jM g1∈W:=I.w jB ((I.F cu).1) fa ![pF,c1] (V2 hT cu)
  (aU (aT (aY I 3 2 0) (bl (bQ (aZ 0 2) (aT (aZ 0 5) (aU (aU (aU
   (aT (bx I 0 3 2) (aY I 4 0 1))))))))))
  fun m o y hZ=>by
   have cv:=bm o;have dv:=(j4 m cv).2;have gR:∀α,α∈g1 m↔α∈c1∧
    ∃σ∈W,∃k∈W,∃z∈W,z=O α σ∧O z k∈bn m:=fun α=>
    Qs.trans (W5 fun _=>⟨fun⟨σ,k,hm⟩=>by
     rcases I.a (I.T dv hm)with⟨hz,hk⟩;exact⟨σ,(I.a hz).2,k,hk,O α σ,hz,rfl,hm⟩,
     fun⟨σ,_,k,_,_,_,cx,hm⟩=>⟨σ,k,cx▸hm⟩⟩)
   exact⟨fun hy=>⟨bn m,dv,jo ⟨m,cv,rfl⟩,
    fun α _=>by rw[←hy];exact gR α⟩,
    fun⟨p1,_,g2,hall⟩=>by
     have ep:=cS (show O m p1∈pF from g2);subst ep;exact(Qx fun α=>
      ⟨fun h=>(gR α).mpr ((hall α (I.T hZ h)).mp h),
       fun h=>(hall α (I.T cu (Xh h).1)).mpr ((gR α).mp h)⟩).symm⟩
 obtain⟨kA,lj,jA,cy,kq,ko⟩:=I.am jB kr cu jZ (bA fa);obtain⟨R,hR,jL,jy,hf,kp,ls,i1⟩:=I.aH kA
  jA (fun _ h=>bm (cy h)) kq (I.p jZ jA)
  (fB (bA fa) cy)
  (fun m o=>by rw[e5 (bA fa) cy o];exact ko m o)
 have av:∀{m},m∈jL→m∈jM:=fun h=>cy (hf h);have hr:∀m∈jL,Y (be (aV jM g1) lj) m=g1 m:=fun m o=>by
  rw[e5 (bA fa) cy (hf o),bw (av o)]
 have kd:R∈W:=I.M (jJ hR).2 fun x hx=>I.T cu ((jJ hR).1 hx);let e0:=bD R.sUnion;have eg:e0∈c1:=by
  refine I.B (I.ae kd (jJ hR).1 ?_);by_cases kv:∃x,x∈R
  · obtain⟨x0,kO⟩:=kv;obtain⟨f,lG,j9,_,kH⟩:=(f6 I kd (jJ hR).2 (cT R)).mpr rfl
    let g:=aV Q (fun n=>@ite _ (n∈aS (cT R)) (Q0 _) (Y f n) x0);have lF:g∈W:=I.w I.b kd
     (fun _ _=>by split_ifs with h;exact aX j9 h;exact kO)
     ![aS (cT R),f,x0]
     (V3 (I.t _ I.b _ (bc _)) lG (I.T kd kO))
     (b7 (aT (aZ 1 2) (aY I 3 1 0)) (aT (bM (aZ 1 2)) (cJ 0 4)))
     fun n _ y _=>by
      split_ifs with h
      · exact⟨fun hy=>Q8 ⟨h,hy▸a6 j9 h⟩,fun ho=>ho.elim (fun h1=>(bV j9 h).mp h1.2)
         (fun h2=>YX h h2.1)⟩
      · exact⟨fun hy=>Q9 ⟨h,hy.symm⟩,fun ho=>ho.elim (fun h1=>YX h1.1 h) (fun h2=>h2.2.symm)⟩
    exact Q9 ⟨g,lF,bA fun _ _=>by
     split_ifs with h;exact aX j9 h;exact kO,
     fun y hy=>by
      obtain⟨i,hi,lC⟩:=kH y hy;have lq:=Xq.isTransitive dH _ (bc _) hi
      exact⟨i,lq,jo ⟨i,lq,by
       rw[W2 hi,(bV j9 hi).mp lC]⟩⟩⟩
  · exact(show R=∅ from Qx fun x=>⟨fun h=>Q7 (kv ⟨x,h⟩),fun h=>(Qe x h).elim⟩)▸Q8 rfl
 have jY:∀α∈R,α∈e0:=fun α hL=>by
  have kU:=bq e8 ((jJ hR).1 hL);have lK:R.sUnion.IsOrdinal:=bq e8 (by
   have hAO:=bq e8 eg;exact Xq.isTransitive e8 _ eg (c3.mpr (Q8 rfl)))
  rcases(dd kU lK).mp (fun z hz=>Xn ⟨α,hL,hz⟩)with rfl|h
  · exact c3.mpr (Q8 rfl)
  · exact c3.mpr (Q9 h)
 have gv:=(I.c.mp eg).1;have jR:=(I.c.mp eg).2.2;let NR:=bf e0 (bX e0 ba)
 have jF:NR∈W:=I.d gv ((I.A gv kP).1);have li:QC W NR:=I.ah gv ((I.A gv kP).1)
  jR (((I.A gv kP).2 jR lN))
 let jD:=fun m:Z.{u}=>K (fun w=>∃α∈R,∃σ k,w=O (O α σ) k) (bn m)
 have gu:∀m∈jL,jD m∈bX NR Q:=fun m o=>by
  have hp:=(bo m (bm (av o))).2.2;rcases ca.mp hp with⟨_,k8,hu⟩
  refine ca.mpr ⟨fun w hw=>?_,k8.subset fun _ h=>(Xh h).1,
   fun x ea d2 h1 h2=>hu x ea d2 (Xh h1).1 (Xh h2).1⟩
  rcases Xh hw with⟨j6,α,hG,σ,k,rfl⟩;rcases c5 hp j6 with⟨jO,hk,_⟩
  obtain⟨_,_,_,kN,g2⟩:=(ds hM).mp jO;rcases Xj g2 with⟨rfl,rfl⟩
  have kh:α⊆e0:=Xq.isTransitive (bq e8 eg) α (jY α hG);rcases ca.mp kN with⟨h1,h2,h3⟩
  exact js ⟨_,js ⟨α,jY α hG,σ,ca.mpr ⟨fun u ly=>by
   obtain⟨ξ,lu,b,hb,rfl⟩:=jt (h1 ly);exact js ⟨ξ,kh lu,b,hb,rfl⟩,h2,h3⟩,rfl⟩,k,hk,rfl⟩
 have km:aV jL jD∈W:=I.w jy ((I.A jF I.b).1) gu ![pF,R] (V2 hT kd)
  (aU (aT (aY I 3 2 0) (bl (bQ (aZ 0 2) (aT (aZ 0 1) (bp I 5 (aU (aT (dl I 2 0) (dl I 0 1)))))))))
  fun m o y hZ=>by
   have cv:=bm (av o);have dv:=(j4 m cv).2;have gR:∀w,w∈jD m↔w∈bn m∧∃α∈R,∃z∈W,
    (∃k∈W,w=O z k)∧(∃σ∈W,z=O α σ):=fun w=>
    Qs.trans (W5 fun j6=>W6 fun α=>W5 fun _=>⟨fun⟨σ,k,hw⟩=>by
     rcases I.a (hw▸I.T dv j6)with⟨hz,hk⟩;exact⟨O α σ,hz,⟨k,hk,hw⟩,⟨σ,(I.a hz).2,rfl⟩⟩,
     fun⟨_,_,⟨k,_,hw⟩,⟨σ,_,hz⟩⟩=>⟨σ,k,hz▸hw⟩⟩)
   exact⟨fun hy=>⟨bn m,dv,jo ⟨m,cv,rfl⟩,
    fun w _=>by rw[←hy];exact gR w⟩,
    fun⟨p1,_,g2,hall⟩=>by
     have ep:=cS (show O m p1∈pF from g2);subst ep;exact(Qx fun w=>
      ⟨fun h=>(gR w).mpr ((hall w (I.T hZ h)).mp h),
       fun h=>(hall w (I.T dv (Xh h).1)).mpr ((gR w).mp h)⟩).symm⟩
 obtain⟨pR,_,jK,jw,P,jx,d1⟩:=I.ap jy kp ((I.A jF I.b).1) (((I.A jF I.b).2 li I.D)) jD gu km
 let aF:=fun m:Z.{u}=>bn m\pR;have aL:∀m∈jK,aF m∈cP (bf (cY M) Q):=fun m o=>by
  rcases ca.mp (bo m (bm (av (P o)))).2.2 with⟨h1,h2,_⟩;exact bS.mpr ⟨fun _ h=>h1 (Y3 h).1,
   h2.subset fun _ h=>(Y3 h).1⟩
 have a0:∀m∈jK,∀z k,O z k∈aF m↔O z k∈bn m∧bg z∉R:=fun m o z k=>by
  rw[Qd,←d1 m o,Qs];refine W5 fun hm=>YS ⟨fun⟨_,⟨α,hL,σ,_,hp⟩⟩=>by
   rcases Xj hp with⟨rfl,_⟩;rwa[bh],
   fun hG=>⟨hm,?_⟩⟩
  have jO:=(c5 (bo m (bm (av (P o)))).2.2 hm).1;obtain⟨α,_,σ,_,rfl⟩:=(ds hM).mp jO
  rw[bh]at hG;exact⟨α,hG,σ,k,rfl⟩
 have k4:pR∈W:=by obtain⟨lk,kx⟩:=I.ad jx;rw[←d1 lk kx];exact I.t _ ((I.A jF I.b).1) _ (gu lk (P kx))
 have hC:aV jK aF∈W:=I.w jw ((I.F (I.d ke I.b)).1) aL ![pF,pR] (V2 hT k4)
  (aU (aT (aY I 3 2 0) (bl (bQ (aZ 0 2) (aT (aZ 0 1) (bM (aZ 0 5)))))))
  fun m o y hZ=>by
   have cv:=bm (av (P o));have dv:=(j4 m cv).2;exact⟨fun hy=>⟨bn m,dv,jo ⟨m,cv,rfl⟩,
    fun w _=>by rw[←hy];exact Qd⟩,
    fun⟨p1,_,g2,hall⟩=>by
     have ep:=cS (show O m p1∈pF from g2);subst ep;exact(Qx fun w=>
      ⟨fun h=>Y2 ((hall w (I.T hZ h)).mp h),fun h=>(hall w (I.T dv (Y3 h).1)).mpr (Y3 h)⟩).symm⟩
 obtain⟨d,cn,en,l,hh,i0⟩:=I.am jw jx (I.d ke I.b) hC (bA aL)
 have ch:∀{m},m∈cn→m∈c1:=fun h=>bm (av (P (l h)));rcases Yl d with rfl|hd
 · obtain⟨m,o⟩:=I.ad hh;have kD:=I.c.mp (I.B (ch o));obtain⟨δ,ks,kT⟩:=I.aA en hh kD.1 kD.2.2
   have kF:∀η∈cn,bn η=pR:=fun η fs=>by
    have k9:=(gz (jJ (aL η (l fs))).2).mp
     (by have hc:=i0 η fs;rwa[bw (l fs)]at hc)
    ext w;constructor
    · intro hw;exact Q4 fun hn=>Qe w (k9▸Y2 ⟨hw,hn⟩)
    · intro hw;rw[←d1 η (l fs)]at hw;exact(Xh hw).1
   have cx:Y hX m=Y hX δ:=by
    rw[(bo m (ch o)).1,(bo δ (ch ks)).1,hg m (av (P (l o))),hg δ (av (P (l ks))),kF m o,kF δ ks]
   exact kT (c3.mpr (Q8 (jV δ (ch ks) m (ch o) cx.symm)))
 let PW:=bf (cY M) Q;have hH:PW∈W:=I.d ke I.b;let eb:=fun q u:Z.{u}=>Qq u (aS d) q∧
  (∀i∈aS d,∀j∈aS d,Y u i=Y u j→i=j)∧
  (∀w∈q,∃i∈aS d,Y u i=w)∧
  (∀i∈aS d,∀j∈aS d,i∈j→bg (bg (Y u i))⊆bg (bg (Y u j)))
 let aJ:=fun m:Z.{u}=>K (eb (aF m)) (dq W (aS d) PW);have hq:dq W (aS d) PW∈W:=
  I.R (I.t _ I.b _ (bc d)) hH
 let h6:@bs W 3 (fun v:Fin 3→Z.{u}=>Qq (v 0) (v 2) (v 1)∧
  (∀i∈v 2,∀j∈v 2,∀w∈W,O i w∈v 0→O j w∈v 0→i=j)∧
  (∀w∈v 1,∃i∈v 2,O i w∈v 0)∧
  (∀i∈v 2,∀j∈v 2,i∈j→∀w1∈W,∀w2∈W,O i w1∈v 0→O j w2∈v 0→∀z1∈W,∀a1∈W,∀z2∈W,∀a2∈W,
   (∃b∈W,w1=O z1 b)→(∃b∈W,z1=O a1 b)→
   (∃b∈W,w2=O z2 b)→(∃b∈W,z2=O a2 b)→a1⊆a2)):=
  aT (eI I 0 2 1) (aT (bT I 2 (bT I 3 (bl (bE (aY I 3 2 0) (bE (aY I 3 1 0) (cJ 2 1)))))) (aT
   (bT I 1 (bp I 3 (aY I 2 0 1)))
   (bT I 2 (bT I 3 (bE (aZ 1 0) (bl (bl (bE (aY I 4 3 1) (bE (aY I 4 2 0) (bl (bl (bl (bl
    (bE (dl I 5 3) (bE (dl I 3 2) (bE (dl I 4 1) (bE (dl I 1 0) (da I 2 0))))))))))))))))))
 have c2:∀q∈W,q⊆PW→∀u,(Qq u (aS d) q∧(∀i∈aS d,∀j∈aS d,∀w∈W,O i w∈u→O j w∈u→i=j)∧
  (∀w∈q,∃i∈aS d,O i w∈u)∧
  (∀i∈aS d,∀j∈aS d,i∈j→∀w1∈W,∀w2∈W,O i w1∈u→O j w2∈u→∀z1∈W,∀a1∈W,∀z2∈W,∀a2∈W,
   (∃b∈W,w1=O z1 b)→(∃b∈W,z1=O a1 b)→
   (∃b∈W,w2=O z2 b)→(∃b∈W,z2=O a2 b)→a1⊆a2))↔
  eb q u:=fun q jQ jU u=>
  W5 fun hF=>YO ⟨fun h i hi j hj cx=>h i hi j hj _ (I.T jQ (aX hF hi)) (a6 hF hi) (cx▸a6 hF hj),
   fun h i hi j hj _ _ h1 h2=>h i hi j hj (((bV hF hi).mp h1).trans ((bV hF hj).mp h2).symm)⟩
   (YO (W8 fun _ _=>W6 fun i=>W5 fun hi=>bV hF hi) (W8 fun i hi=>W8 fun j hj=>W7 fun _=>⟨fun h=>by
     have lm:=aX hF hi;have ll:=aX hF hj;obtain⟨zi,kW,ki,_,ei⟩:=jt (jU lm)
     obtain⟨ai,_,bi,_,kR⟩:=(ds hM).mp kW;obtain⟨zj,kV,kj,_,ej⟩:=jt (jU ll)
     obtain⟨aj,_,bj,_,kQ⟩:=(ds hM).mp kV;have kC:=I.T jQ lm;have kB:=I.T jQ ll
     rcases I.a (ei▸kC)with⟨kz,k7⟩;rcases I.a (ej▸kB)with⟨ky,k6⟩
     rcases I.a (kR▸kz)with⟨lh,lf⟩;rcases I.a (kQ▸ky)with⟨lg,ld⟩;rw[ei,kR,bh,bh,ej,kQ,bh,bh]
     exact h _ kC _ kB (a6 hF hi) (a6 hF hj) _ kz _ lh _ ky _ lg ⟨ki,k7,ei⟩ ⟨bi,lf,kR⟩
      ⟨kj,k6,ej⟩ ⟨bj,ld,kQ⟩,
     fun h w1 _ w2 _ h1 h2 z1 _ a1 _ z2 _ a2 _ ⟨k1,_,e1⟩ ⟨b1,_,e2⟩ ⟨k2,_,e3⟩ ⟨b2,_,e4⟩=>by
      have f1:bg (bg (Y u i))=a1:=by
       have ew:Y u i=w1:=(bV hF hi).mp h1
       rw[ew,(show w1=O z1 k1 from e1),bh,(show z1=O a1 b1 from e2),bh]
      have f2:bg (bg (Y u j))=a2:=by
       have ew:Y u j=w2:=(bV hF hj).mp h2
       rw[ew,(show w2=O z2 k2 from e3),bh,(show z2=O a2 b2 from e4),bh]
      rwa[f1,f2]at h⟩))
 have eh:∀m∈cn,aJ m∈W∧∃u,u∈aJ m:=fun m o=>by
  have k3:=aL m (l o);rcases jJ k3 with⟨df,jT⟩;have h5:aF m∈W:=I.M jT fun w hw=>I.T hH (df hw)
  have lL:aJ m∈W:=I.e hq ![aF m,aS d] (V2 h5 (I.t _ I.b _ (bc d)))
   h6 fun u _=>(c2 (aF m) h5 df u).symm
  have k5:∀w∈aF m,(bg (bg w)).IsOrdinal:=fun w hw=>by
   obtain⟨z,hz,_,_,rfl⟩:=jt (df hw);obtain⟨α,hL,_,_,rfl⟩:=(ds hM).mp hz;rw[bh,bh];exact bq hM.n hL
  have lJ:cT (aF m)=d:=by have hc:=i0 m o;rw[bw (l o)]at hc;exact hc
  obtain⟨u,jP,kG,kk,kl⟩:=iO jT lJ k5;have lw:u∈W:=I.M
   (((fc d).image (fun i=>O i (Y u i))).subset fun z hz=>by
    obtain⟨iv,hi,_,_,rfl⟩:=jP.1 z hz;exact⟨iv,hi,W4 (O iv) ((bV jP hi).mp hz)⟩)
   fun z hz=>by obtain⟨iv,hi,w,hw,rfl⟩:=jP.1 z hz;exact I.f (I.T (I.i d) hi) (I.T hH (df hw))
  have kY:Qq u (aS d) PW:=⟨fun z hz=>by
   obtain⟨i,hi,w,hw,rfl⟩:=(jP.1 _ hz);exact⟨i,hi,w,df hw,rfl⟩,jP.2⟩
  exact⟨lL,u,Xi ⟨cG.mpr ⟨lw,kY⟩,jP,kG,kk,kl⟩⟩
 let rF:=aV jK aF;have jW:aV cn aJ∈W:=I.w en (I.q hq) (fun m o=>ju ⟨(eh m o).1,fun _ h=>(Xh h).1⟩)
  ![rF,dq W (aS d) PW,aS d]
  (V3 hC hq (I.t _ I.b _ (bc d)))
  (aU (aT (aY I 3 2 0) (bl (bQ (aZ 0 2) (aT (aZ 0 5) (b0 (![0,1,6]) h6))))))
  fun m o y hZ=>by
   have j2:=l o;have h5:=I.t _ ((I.F hH).1) _ (aL m j2);have df:=(jJ (aL m j2)).1
   have ha:∀u v0,(W9 u (W9 (aF m) (W9 v0 (W9 m ![rF,dq W (aS d) PW,aS d]))) ∘ ![0,1,6]) =
    ![u,aF m,aS d]:=fun _ _=>by
    funext j;match j with |⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl
   exact⟨fun hy=>⟨aF m,h5,jo ⟨m,j2,rfl⟩,fun u _=>by
    have h1:=c2 (aF m) h5 df u;refine⟨fun hu=>?_,fun⟨g0,h0⟩=>?_⟩
    · rcases Xh (hy.symm▸(show u∈y from hu))with⟨a,b⟩;exact⟨a,h1.mpr b⟩
    · exact hy▸Xi ⟨g0,h1.mp (by have hb:=h0;rwa[ha u y]at hb)⟩⟩,
    fun⟨r1,_,hr1,hall⟩=>by
     have er:=cS (show O m r1∈rF from hr1);subst er;exact(Qx fun u=>⟨fun h=>by
      rcases(hall u (I.T hZ h)).mp h with⟨g0,h0⟩
      exact Xi ⟨g0,(c2 (aF m) h5 df u).mp (by rwa[ha u y]at h0)⟩,
      fun h=>by
       rcases Xh h with⟨g0,h0⟩;exact(hall u (I.T hq g0)).mpr ⟨g0,(c2 (aF m) h5 df u).mpr h0⟩⟩).symm⟩
 have kn:bt aJ cn∈W:=by
  have cx:bt aJ cn=bt (Y (aV cn aJ)) cn:=by
   ext y;simp only[a8];exact W6 fun m=>W5 fun o=>by rw[bw o]
  rw[cx]
  exact I.aK en (fun m o=>by rw[bw o];exact(eh m o).1) ![aV cn aJ] (Ya (jW)) (aY I 2 1 0)
   fun m o y _=>(bV (bA fun η fs=>ju ⟨(eh η fs).1,fun _ hx=>(Xh hx).1⟩) o).symm
 obtain⟨kS,kJ,jX,lc⟩:=I.S kn fun y hy=>by
  obtain⟨m,o,rfl⟩:=jr hy;intro he;obtain⟨u,hu⟩:=(eh m o).2;exact Qe u (he▸hu)
 let jN:=fun m:Z.{u}=>Y kS (aJ m);have cs:∀m∈cn,eb (aF m) (jN m)∧jN m∈W:=fun m o=>by
  have hm:=lc _ (jq ⟨m,o,rfl⟩);exact⟨(Xh hm).2,(cG.mp (Xh hm).1).1⟩
 let fb:Fin d→Z.{u}→Z.{u}:=fun i m=>bg (Y (jN m) (aS i.1))
 let el:Fin d→Z.{u}→Z.{u}:=fun i m=>bg (fb i m);let hQ:Fin d→Z.{u}→Z.{u}:=fun i m=>cj (fb i m)
 have ab:∀(i:Fin d),∀m∈cn,fb i m∈cY M∧el i m∈c1∧el i m∈g1 m∧el i m∉R∧hQ i m∈bX (el i m) ba∧
  fb i m=O (el i m) (hQ i m):=fun i m o=>by
  have hi:=(cg i.1 d).mp i.2;have hw:=aX (cs m o).1.1 hi;obtain⟨z,jO,k,_,ku⟩:=jt
   ((jJ (aL m (l o))).1 hw)
  have kt:fb i m=z:=by dsimp only[fb];rw[ku,bh]
  rcases(a0 m (l o) z k).mp (ku▸hw)with⟨j6,lA⟩;obtain⟨α,hL,σ,kN,j5⟩:=(ds hM).mp jO
  have kc:el i m=α:=by dsimp only[el];rw[kt,j5,bh]
  have lr:hQ i m=σ:=by dsimp only[hQ];rw[kt,j5,co]
  have hB:α∈c1:=by change α∈a9 W;rwa[eR]
  exact⟨kt▸jO,kc▸hB,kc▸Xi ⟨hB,σ,k,j5▸j6⟩,
   (by rwa[j5,bh,←kc]at lA),kc.symm▸lr▸kN,by rw[kt,j5,kc,lr]⟩
 have jS:∀i:Fin d,aV cn (fb i)∈W:=fun i=>I.w en ke (fun m o=>(ab i m o).1) ![aV cn aJ,kS,aS i.1]
  (V3 jW kJ (I.t _ I.b _ (bc i.1)))
  (aU (aT (aY I 3 2 0) (aU (aT (aY I 5 1 0) (aU (aT (aY I 1 7 0) (dl I 0 3)))))))
  fun m o y _=>by
   have hi:=(cg i.1 d).mp i.2;have hw:=aX (cs m o).1.1 hi
   have ln:=I.T hH ((jJ (aL m (l o))).1 hw);exact⟨fun hy=>⟨aJ m,(eh m o).1,jo ⟨m,o,rfl⟩,
    jN m,(cs m o).2,a6 jX (jq ⟨m,o,rfl⟩),
    Y (jN m) (aS i.1),ln,a6 (cs m o).1.1 hi,by
     obtain⟨z,_,k,_,hp⟩:=jt ((jJ (aL m (l o))).1 hw);refine⟨k,(I.a (hp▸ln)).2,?_⟩
     have lv:z=y:=by dsimp only[fb]at hy;rwa[hp,bh]at hy
     exact lv▸hp⟩,
    fun⟨e1,_,he1,u1,_,j7,w1,_,hw1,k1,_,hp⟩=>by
     have ee:=cS (show O m e1∈_ from he1);subst ee
     have hue:Y kS (aJ m)=u1:=(bV jX (jq ⟨m,o,rfl⟩)).mp j7;subst hue
     have ku:Y (jN m) (aS i.1)=w1:=(bV (cs m o).1.1 hi).mp hw1
     dsimp only[fb];rw[ku,(show w1=O y k1 from hp),bh]⟩
 have kL:∀i:Fin d,aV cn (el i)∈W:=fun i=>I.ag en ke (jS i) (bA fun m o=>(ab i m o).1)
  fun m o=>⟨hQ i m,(bw o).trans (ab i m o).2.2.2.2.2⟩
 have hS:∀m∈cn,∀i j:Fin d,i.1≤j.1→el i m⊆el j m:=fun m o i j lE=>by
  rcases Yk lE with cx|ht
  · exact Wx cx▸fun _ h=>h
  · exact(cs m o).1.2.2.2 _ ((cg i.1 d).mp i.2) _ ((cg j.1 d).mp j.2) ((cg i.1 j.1).mp ht)
 obtain⟨lO,m,δ,L,V,hD,lb,la,gs,kM⟩:=ij hM I j3 he hd eR en hh ch fb el hQ g1 ab
  (fun fn h1 hl h2 cx=>Q4 fun kv=>by
   have kb:=P (l h1);have ka:=P (l h2);have j8:el ⟨0,hd⟩ fn∈g1 fn∩g1 hl:=Qm.mpr
    ⟨(ab ⟨0,hd⟩ fn h1).2.2.1,cx.symm▸(ab ⟨0,hd⟩ hl h2).2.2.1⟩
   rw[←hr fn kb,←hr hl ka,i1 fn kb hl ka kv]at j8;exact(ab ⟨0,hd⟩ fn h1).2.2.2.1 j8)
  jS kL hS (bP s)
 have cv:=ch L;have hE:=ch V;obtain⟨s',h4,fv,ev⟩:=il hM he hs hd
  (fun i=>el i m) (fun j=>el j δ) (fun i=>hQ i m) (fun j=>hQ j δ) lO
  (fun i=>eR▸(ab i m L).2.1) (fun j=>eR▸(ab j δ V).2.1)
  (fun i=>(ab i m L).2.2.2.2.1) (fun j=>(ab j δ V).2.2.2.2.1)
  lb la gs kM
 have ev:∀i j:Fin d,d9 e s' (fb i m) (fb j δ):=fun i j=>by
  rw[(ab i m L).2.2.2.2.2,(ab j δ V).2.2.2.2.2];exact ev i j
 have gF:O s (bn m)∈cD M e:=by
  have:=cE.mp (hU _ (aX hN cv));rwa[(bo m cv).1,hg m (av (P (l L)))]at this
 have ez:O s (bn δ)∈cD M e:=by
  have:=cE.mp (hU _ (aX hN hE));rwa[(bo δ hE).1,hg δ (av (P (l V)))]at this
 have cp:∀η∈cn,∀z k,O z k∈aF η→∃i:Fin d,z=fb i η:=fun η fs z k hm=>by
  obtain⟨iz,lB,cx⟩:=(cs η fs).1.2.2.1 _ hm;obtain⟨iv,rfl,lD⟩:=dB lB
  exact⟨⟨iv,lD⟩,by dsimp only[fb];rw[cx,bh]⟩
 have ih:∀cm j1 ci j0,O cm j1∈aF m→O ci j0∈aF δ→bg cm≠bg ci:=fun cm j1 ci j0 h1 h2 cx=>by
  obtain⟨i,rfl⟩:=cp m L cm j1 h1;obtain⟨j,rfl⟩:=cp δ V ci j0 h2
  have kb:=P (l L);have ka:=P (l V);have j8:el i m∈g1 m∩g1 δ:=Qm.mpr
   ⟨(ab i m L).2.2.1,(show el i m=el j δ from cx).symm▸(ab j δ V).2.2.1⟩
  rw[←hr m kb,←hr δ ka,i1 m kb δ ka hD]at j8;exact(ab i m L).2.2.2.1 j8
 rcases ca.mp (cZ gF).2.1 with⟨g0,lI,j7⟩;rcases ca.mp (cZ ez).2.1 with⟨h0,lH,lx⟩
 have lz:bn m∪bn δ∈bX (cY M) Q:=ca.mpr ⟨fun w hw=>(Xk hw).elim (fun h=>g0 h) (fun h=>h0 h),
  (lI.union lH).subset fun _ h=>Xk h,
  fun z ea d2 h1 h2=>by
   rcases Xk h1 with hP|hA <;> rcases Xk h2 with hO|hv
   · exact j7 z ea d2 hP hO
   · by_cases fE:bg z∈R
     · have lo:O z d2∈pR:=by
        rw[←d1 δ (l V)];obtain⟨α,_,σ,_,rfl⟩:=(ds hM).mp (c5 (cZ ez).2.1 hv).1
        rw[bh]at fE;exact Xi ⟨hv,α,fE,σ,d2,rfl⟩
       rw[←d1 m (l L)]at lo;exact j7 z ea d2 hP (Xh lo).1
     · exact Q7 (ih z ea z d2 ((a0 m (l L) z ea).mpr ⟨hP,fE⟩) ((a0 δ (l V) z d2).mpr ⟨hv,fE⟩) rfl)
   · by_cases fE:bg z∈R
     · have lp:O z ea∈pR:=by
        rw[←d1 δ (l V)];obtain⟨α,_,σ,_,rfl⟩:=(ds hM).mp (c5 (cZ ez).2.1 hA).1
        rw[bh]at fE;exact Xi ⟨hA,α,fE,σ,ea,rfl⟩
       rw[←d1 m (l L)]at lp;exact j7 z ea d2 (Xh lp).1 hO
     · exact Q7 (ih z d2 z ea ((a0 m (l L) z d2).mpr ⟨hO,fE⟩) ((a0 δ (l V) z ea).mpr ⟨hA,fE⟩) rfl)
   · exact lx z ea d2 hA hv⟩
 have kE:O s' (bn m∪bn δ)∈cD M e:=c8.mpr ⟨s',h4,_,lz,rfl,fun cm ci k h1 h2 ht=>by
  have jE:∀η∈cn,∀z,O z k∈bn η→bg z∈R→O z k∈pR:=fun η fs z hm fE=>by
   rw[←d1 η (l fs)];obtain⟨α,_,σ,_,rfl⟩:=(ds hM).mp (c5 (bo η (ch fs)).2.2 hm).1
   rw[bh]at fE;exact Xi ⟨hm,α,fE,σ,k,rfl⟩
  have fR:∀η∈cn,∀w∈pR,w∈bn η:=fun η fs w hw=>by rw[←d1 η (l fs)]at hw;exact(Xh hw).1
  rcases Xk h1 with hP|hA <;> rcases Xk h2 with hO|hv
  · exact e6 hs h4 fv ((cZ gF).2.2 cm ci k hP hO ht)
  · by_cases kg:bg cm∈R
    · exact e6 hs h4 fv ((cZ ez).2.2 cm ci k (fR δ V _ (jE m L cm hP kg)) hv ht)
    · by_cases kf:bg ci∈R
      · exact e6 hs h4 fv ((cZ gF).2.2 cm ci k hP (fR m L _ (jE δ V ci hv kf)) ht)
      · obtain⟨i,rfl⟩:=cp m L cm k ((a0 m (l L) cm k).mpr ⟨hP,kg⟩)
        obtain⟨j,rfl⟩:=cp δ V ci k ((a0 δ (l V) ci k).mpr ⟨hv,kf⟩);exact ev i j
  · by_cases kg:bg cm∈R
    · exact e6 hs h4 fv ((cZ gF).2.2 cm ci k (fR m L _ (jE δ V cm hA kg)) hO ht)
    · by_cases kf:bg ci∈R
      · exact e6 hs h4 fv ((cZ ez).2.2 cm ci k hA (fR δ V _ (jE m L ci hO kf)) ht)
      · obtain⟨j,rfl⟩:=cp δ V cm k ((a0 δ (l V) cm k).mpr ⟨hA,kg⟩)
        obtain⟨i,rfl⟩:=cp m L ci k ((a0 m (l L) ci k).mpr ⟨hO,kf⟩);exact Q7 (Qh (gs i j) ht)
  · exact e6 hs h4 fv ((cZ ez).2.2 cm ci k hA hv ht)⟩
 have k0:QK (dj M e) (O s' (bn m∪bn δ)) (Y hX m):=by
  rw[(bo m cv).1,hg m (av (P (l L)))];exact di.mpr ⟨s',_,s,bn m,rfl,rfl,kE,gF,fv,fun _ h=>Xl (Q8 h)⟩
 have kZ:QK (dj M e) (O s' (bn m∪bn δ)) (Y hX δ):=by
  rw[(bo δ hE).1,hg δ (av (P (l V)))];exact di.mpr ⟨s',_,s,bn δ,rfl,rfl,kE,ez,fv,fun _ h=>Xl (Q9 h)⟩
 exact kK _ (aX hN cv) _ (aX hN hE) (fun cx=>hD (jV m cv δ hE cx)) ⟨_,k0,kZ⟩
private noncomputable def dw(P:Z.{u})(a:Z.{u}→Z.{u}):Z.{u}:=K (fun w=>∃s∈bk ba,∃k∈Q,
 O k (aS 1)∈s∧w=O (aW P k) (a s))
 (bf (bt (aW P) Q) (bt a (bk ba)))
private lemma fw{P:Z.{u}}{a:Z.{u}→Z.{u}}{w:Z.{u}} :w∈dw P a↔∃s∈bk ba,∃k∈Q,
 O k (aS 1)∈s∧w=O (aW P k) (a s):=
 Qs.trans ⟨fun h=>h.2,fun⟨s,hs,k,hk,h1,hw⟩=>⟨hw▸js ⟨_,jq ⟨k,hk,rfl⟩,
  _,jq ⟨s,hs,rfl⟩,rfl⟩,s,hs,k,hk,h1,hw⟩⟩
private lemma gy{M:Set Z.{u}}(d:ZM M) {A:Z.{u}}{g:Z.{u}→Z.{u}}(c:A∈M)
 (a:∀x∈A,g x∈M)(b:aV A g∈M):bt g A∈M:=
 d.l c ![aV A g] (Ya b) g a (aY d 2 0 1) fun x e y _=>⟨fun h=>cS (show O x y∈aV A g from h),
  fun h=>h▸jo ⟨x,e,rfl⟩⟩
private lemma i2{M:Set Z.{u}}(f:ZM M) {S one:Z.{u}}{c a:Z.{u}→Z.{u}}
 (l:S∈M)(m:one∈M)(i:∀k∈Q,c k∈M)
 (g:∀s∈S,a s∈M)
 (j:aV Q c∈M)(h:aV S a∈M) :
 K (fun w=>∃s∈S,∃k∈Q,O k one∈s∧w=O (c k) (a s)) (bf (bt c Q) (bt a S))∈M:=
 f.e (f.d (gy f f.b i j) (gy f l g h)) ![S,Q,aV Q c,aV S a,one] (V5 l f.b j h m)
  (bp f 1 (bp f 3 (aT (aY f 1 0 7) (aU (aU (aT (aY f 7 2 1) (aT (aY f 8 3 0) (bx f 4 1 0))))))))
  fun w _=>W6 fun s=>W5 fun o=>W6 fun k=>W5 fun p=>W5 fun _=>Yt ⟨fun⟨y1,_,y2,_,h1,h2,n⟩=>by
   obtain⟨_,_,x⟩:=jp (show O k y1∈aV Q c from h1)
   obtain⟨_,_,q⟩:=jp (show O s y2∈aV S a from h2);rcases Xj x with⟨rfl,rfl⟩
   rcases Xj q with⟨rfl,rfl⟩;exact n,
   fun n=>⟨c k,i k p,a s,g s o,jo ⟨k,p,rfl⟩,jo ⟨s,o,rfl⟩,n⟩⟩
private lemma g7{M:Set Z.{u}}(e:ZM M){P:Z.{u}} (o:P∈M)(q:QP P)(c:Z.{u}→Z.{u})
 (d:∀s∈bk ba,QM P (c s))
 (f:aV (bk ba) c∈M) :
 dw P c∈M∧IsRealName M P (dw P c):=by
 have j:=f5 e o q e.b;have n:=(dN e).1;obtain⟨X,_,g,_⟩:=(dZ q).1;have V:X∈M:=(e.a (by rwa[←g])).1
 have h:∀s∈bk ba,c s∈M:=fun s hs=>by
  obtain⟨X',_,he,hm⟩:=d s hs;have hX:X'=X:=(Xj (he.symm.trans g)).1;exact e.T V (by rwa[←hX])
 have m:dw P c∈M:=i2 e n (e.i 1) (fun k hk=>cf e o q (e.t _ e.b k hk)) h j f
 have L:QI P (dw P c):=et.mpr ⟨fun w hw=>by
  obtain⟨s,hs,k,_,_,rfl⟩:=fw.mp hw;exact⟨aW P k,c s,d s hs,rfl⟩,
  fun σ p hw=>by obtain⟨_,_,k,_,_,l⟩:=fw.mp hw;rw[(Xj l).1];exact dE q k⟩
 refine⟨m,L,fun G hG x hx=>?_⟩;rw[fl.mp hx];intro y hy;obtain⟨σ,p,hpG,I,rfl⟩:=cc.mp hy
 obtain⟨s,_,k,hk,_,l⟩:=fw.mp I;rcases Xj l with⟨rfl,rfl⟩;rwa[du q hG.1 k]
private noncomputable def dY(r:Z.{u})(k:ℕ):Z.{u}:=@ite _ (aS k∈r) (Q0 _) (aS 1) ∅
private def ec(r s:Z.{u}):Prop:=∀k<bP s,Y s (aS k)=dY r k
private lemma fu{P G:Z.{u}}(g:QP P) (h:QG P G){a:Z.{u}→Z.{u}}{k:Z.{u}} :k∈bb G (dw P a)↔
 k∈Q∧∃s∈bk ba,O k (aS 1)∈s∧a s∈G:=by
 rw[cc];constructor
 · rintro⟨σ,p,c,l,rfl⟩;obtain⟨s,e,i,d,f,j⟩:=fw.mp l;rcases Xj j with⟨rfl,rfl⟩
   rw[du g h i];exact⟨d,s,e,f,c⟩
 · rintro⟨m,s,e,f,b⟩;exact⟨aW P k,a s,b,fw.mpr ⟨s,e,k,m,f,rfl⟩,(du g h k).symm⟩
private lemma fX{P G:Z.{u}}(hP:QP P) (hF:QG P G)(d:Z.{u}→Z.{u})(a:Z.{u}→Z.{u}) (c:∀p∈G,a p∈bk ba)
 (g:∀p∈G,QK P p (d (a p)))
 (b:∀p q,QK P q p→a p⊆a q)
 (e:∀s∈bk ba,a (d s)=s)
 {p:Z.{u}}(j:p∈G) :
 ec (bb G (dw P d)) (a p):=by
 intro k hk;have V:=c p j;have f:=(cg k _).mp hk;have hb:=aX (cC V) f
 have h:d (a p)∈G:=hF.2.2.1 _ j _ (dG (g p j)) (g p j);unfold dY;rcases fe.mp hb with h0|h1
 · rw[h0,W3];intro w;obtain⟨_,o,l,aj,i⟩:=(fu hP hF).mp w;obtain⟨q,x,ai,ab⟩:=hF.2.2.2 _ h _ i
   have n:a p⊆a q:=e _ V▸b _ _ ai;have m:o⊆a q:=e _ l▸b _ _ ab;have L:=n (h0▸a6 (cC V) f)
   have av:=m aj;have y:=(dC (cC (c q x)) L).1;have I:=cC (c q x)
   exact eQ (((bV I y).mp L).symm.trans ((bV I y).mp av))
 · rw[h1,W2];exact(fu hP hF).mpr ⟨bc k,a p,V,h1▸a6 (cC V) f,h⟩
private lemma ix{M:Set Z.{u}}(d:ZM M){e G r s:Z.{u}} (he:c6 M e)(hG:QJ M (cU M e) G)
 (hr:r=bb G (dw (cU M e) (fun t=>O (O t ∅) ∅)))
 (hs:s∈bk ba)(aL:ec r s) :
 (O (O s ∅) ∅)∈G:=by
 let P:=cU M e;have hP:=fK (e:=e) d;have hPM:=gh d he;let n:=bP s
 let D:=K (fun p=>∀k∈aS n,bz (bg (bg p)) k) (ct M e);have a1:D∈M:=d.e (ef d he) ![aS n]
  (Ya (d.t _ d.b _ (bc n)))
  (bT d 1 (bl (bl (bE (dl d 3 1) (bE (dl d 1 0) (d4 d 0 2))))))
  fun p hp=>W8 fun k _=>by
   obtain⟨t,_,α,_,σ,_,rfl,_⟩:=(cw d).mp hp;rcases d.a (d.t _ (ef d he) _ hp)with⟨w,x⟩;rw[bh,bh]
   exact⟨fun h _ _ _ _ ⟨_,_,e1⟩ ⟨_,_,e2⟩=>by
    rcases Xj e1 with⟨he1,_⟩;subst he1;rcases Xj e2 with⟨he2,_⟩;subst he2;exact h,
    fun h=>h (O t α) w t (d.a w).1 ⟨σ,x,rfl⟩ ⟨α,(d.a w).2,rfl⟩⟩
 have a0:QD P D:=⟨fun _ h=>cr.mpr (Xh h).1,fun p hp=>by
  obtain⟨t,ht,α,_,σ,_,rfl,_⟩:=(cw d).mp (cr.mp hp);let N:=max (bP t) n;let fn:ℕ→Z.{u}:=fun k=>
   @ite _ (k<bP t) (Q0 _) (Y t (aS k)) ∅
  let t':=dR N fn;have f:=fd N fn fun k _=>by
   dsimp only[fn];split_ifs with i
   · exact aX (cC ht) ((cg k _).mp i)
   · exact dV
  have y:t⊆t':=(eD ht f.1).mpr ⟨f.2.1.symm▸Wq _ _,fun k i=>by
   rw[f.2.2 k (Wo i (Wq _ _))];dsimp only[fn];rw[W2 i]⟩
  have l:=fL d (cr.mp hp) f.1 y;refine⟨_,Xi ⟨cr.mp (bY l),fun k i=>?_⟩,l⟩;rw[bh,bh]
  obtain⟨j,rfl,hj⟩:=dB i
  exact(cX f.1).mpr (by
   rw[f.2.1];exact(cg j N).mp (Wo hj (Wr _ _)))⟩
 obtain⟨p,V,av⟩:=hG.2 D a1 a0;rcases Xh av with⟨ab,m⟩;obtain⟨t,ht,α,bo,σ,bn,rfl,_⟩:=(cw d).mp ab
 rw[bh,bh]at m;have ai:n≤bP t:=by
  by_contra aF;have h:=YF aF;have i:=(cX ht).mp (m _ ((cg _ n).mp h));exact Ym _ ((cg _ _).mpr i)
 have o:ec r t:=by
  rw[hr];have aJ:=fX hP hG.1 (fun u=>O (O u ∅) ∅) (fun q=>bg (bg q)) (fun q hq=>by
   obtain⟨u,hu,_,_,_,_,rfl,_⟩:=(cw d).mp (cr.mp (hG.1.1 q hq));rwa[bh,bh])
   (fun q hq=>by
    have L:=cr.mp (hG.1.1 q hq);obtain⟨u,hu,β,_,τ,_,rfl,_⟩:=(cw d).mp L;rw[bh,bh]
    exact db.mpr ⟨u,β,τ,u,∅,∅,rfl,rfl,L,(cw d).mpr ⟨u,hu,∅,d.c.mpr ⟨d.g,(ek 0),Q8 rfl⟩,∅,
     ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
     fun _ _ h=>(Qe _ h).elim⟩,
     fun _ h=>h,fun _ h=>(Qe _ h).elim,
     fun _ h=>(Qe _ h).elim⟩)
   (fun q1 q2 l=>by obtain⟨u2,bj,a2,u1,bm,bi,rfl,rfl,_,_,h1,_⟩:=db.mp l;simpa only[bh] using h1)
   (fun u _=>by rw[bh,bh]) V
  simpa only[bh] using aJ
 have aj:s⊆t:=(eD hs ht).mpr ⟨ai,fun k i=>(o k (Wo i ai)).trans (aL k i).symm⟩
 have I:O (O s ∅) ∅∈ct M e:=(cw d).mpr ⟨s,hs,∅,d.c.mpr ⟨d.g,(ek 0),Q8 rfl⟩,∅,
  ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,
  rfl,fun _ _ h=>(Qe _ h).elim⟩
 exact hG.1.2.2.1 _ V _ (cr.mpr I) (db.mpr ⟨t,α,σ,s,∅,∅,rfl,rfl,ab,I,aj,fun _ h=>(Qe _ h).elim,
  fun _ h=>(Qe _ h).elim⟩)
private lemma iW{M:Set Z.{u}}(cs:QT M) {e G r:Z.{u}}(he:c6 M e)(hG:QJ M (cU M e) G)
 (hr:r=bb G (dw (cU M e) (fun t=>O (O t ∅) ∅))) :
 ∃H:Z.{u},QJ M (dj M e) H∧Wt H (dw (dj M e) (fun t=>O t ∅)) r:=by
 have i:ZM M:=⟨cs.2.1,cs.2.2⟩;let P:=cU M e;let V:=dj M e;have hP:QP P:=fK i;have hz:=gh i he
 have hQ:QP V:=gg;have hQM:=gE i he;have eh:=ef i he;have cp:=fp i he
 have ci:∀ab aj D:Z.{u},O ab aj∈cD M e→ec r ab→D∈M→QD V D→
  ∃o I:Z.{u},O o I∈D∧QK V (O o I) (O ab aj)∧ec r o:=by
  intro ab aj D a0 c2 d1 dv;rcases cZ a0 with⟨ch,cm,_⟩;have cx:aj∈M:=i.M (ca.mp cm).2.1 fun w hw=>
   i.t _ (i.d (eU i) i.b) w ((ca.mp cm).1 hw)
  let E:=K (fun s=>ab⊆s∧∃p,O s p∈D∧aj⊆p) (bk ba);have hA:E∈M:=i.e (dN i).1 ![ab,aj,D]
   (V3 (f7 i ch) cx d1)
   (aT (da i 1 0) (aU (aU (aT (bx i 0 2 1) (aT (aZ 0 5) (da i 4 1))))))
   fun s _=>W5 fun _=>Yt ⟨fun⟨p,_,sp,_,hp,hD,L⟩=>⟨p,(show sp=O s p from hp)▸hD,L⟩,fun⟨p,hD,L⟩=>by
    have fs:=i.T d1 hD;exact⟨p,(i.a fs).2,O s p,fs,rfl,hD,L⟩⟩
  let DP:=K (fun q=>bg (bg q)∈E) (ct M e);have e8:DP∈M:=i.e eh ![E] (Ya (hA))
   (aU (aU (aT (dl i 2 1) (aT (dl i 1 0) (aZ 0 3)))))
   fun q hq=>by
    obtain⟨s,_,α,_,σ,_,rfl,_⟩:=(cw i).mp hq;rw[bh,bh];rcases i.a (i.T eh hq)with⟨ep,er⟩
    exact Yt ⟨fun⟨x1,_,x2,_,⟨t1,_,e1⟩,⟨t2,_,e2⟩,hm⟩=>by
     have h1:=(Xj (show O (O s α) σ=O x1 t1 from e1)).1
     exact(Xj (h1.trans (show x1=O x2 t2 from e2))).1.symm▸hm,
     fun hm=>⟨O s α,ep,s,(i.a ep).1,⟨σ,er,rfl⟩,⟨α,(i.a ep).2,rfl⟩,hm⟩⟩
  have bj:(O (O ab ∅) ∅)∈G:=ix i he hG hr ch c2;obtain⟨q,ha,ew⟩:=fm i hz hP (hG.1.1 _ bj) e8
   (fun _ h=>cr.mpr (Xh h).1)
   (fun q ai=>by
    obtain⟨t,α,σ,s0',_,_,rfl,hv,df,_,ea,_⟩:=db.mp ai;rcases Xj (Xj hv).1 with⟨rfl,_⟩
    have ht:=(dc i df).1;have g1:=gG a0 ht ea;obtain⟨q',ez,ei⟩:=dv.2 _ (bY g1)
    obtain⟨o,I,t1,p01,rfl,aF,eR,_,a2,aJ⟩:=di.mp ei;rcases Xj aF with⟨rfl,rfl⟩;have aL:=(cZ eR).1
    have eb:=fL i df aL a2;refine⟨_,Xi ⟨cr.mp (bY eb),?_⟩,eb⟩;rw[bh,bh]
    exact Xi ⟨aL,fun _ h=>a2 (ea h),I,ez,aJ⟩)
   hG bj
  rcases Xh ew with⟨df,hE⟩;obtain⟨o,aL,α,_,σ,_,rfl,_⟩:=(cw i).mp df;rw[bh,bh]at hE
  obtain⟨_,bo,I,bi,b1⟩:=Xh hE;have c1:ec r o:=by
   rw[hr];have h:=fX hP hG.1 (fun u=>O (O u ∅) ∅) (fun w=>bg (bg w)) (fun w hw=>by
    obtain⟨u,hu,_,_,_,_,rfl,_⟩:=(cw i).mp (cr.mp (hG.1.1 w hw));rwa[bh,bh])
    (fun w hw=>by
     have fa:=cr.mp (hG.1.1 w hw);obtain⟨u,hu,β,_,τ,_,rfl,_⟩:=(cw i).mp fa;rw[bh,bh]
     exact db.mpr ⟨u,β,τ,u,∅,∅,rfl,rfl,fa,(cw i).mpr ⟨u,hu,∅,i.c.mpr ⟨i.g,(ek 0),Q8 rfl⟩,∅,
      ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
      fun _ _ h=>(Qe _ h).elim⟩,
      fun _ h=>h,fun _ h=>(Qe _ h).elim,
      fun _ h=>(Qe _ h).elim⟩)
    (fun w1 w2 ai=>by obtain⟨u2,_,_,u1,_,_,rfl,rfl,_,_,h1,_⟩:=db.mp ai;simpa only[bh] using h1)
    (fun u _=>by rw[bh,bh]) ha
   rwa[bh,bh]at h
  exact⟨o,I,bi,di.mpr ⟨o,I,ab,aj,rfl,rfl,cE.mp (dv.1 _ bi),a0,bo,b1⟩,c1⟩
 let cu:Set Z.{u}:={D|D∈M∧QD V D};have e0:cu.Nonempty:=⟨cD M e,cp,fun _ h=>cE.mpr h,
  fun q hq=>⟨q,cE.mp hq,c0 hQ hq⟩⟩
 have ej:cu.Countable:=cs.1.mono fun _ h=>h.1;obtain⟨fE,fR⟩:=ej.exists_eq_range e0
 let l:ℕ→cu:=fun n=>⟨fE n,by rw[fR];exact Set.mem_range_self n⟩
 have cy:Wb l:=fun x=>by
  have hx:x.1∈WI fE:=by rw[←fR];exact x.2
  obtain⟨n,hn⟩:=hx;exact⟨n,Ys hn⟩
 let f:ℕ→{sp:Z.{u} × Z.{u} // sp.1.pair sp.2∈cD M e∧ec r sp.1}:=X5 ⟨(∅,∅),fI,fun k hk=>by
  have h0:bP (∅:Z.{u})=0:=hI ⟨fun _ h=>(Qe _ h).elim,fun _ h=>(Qe _ h).elim⟩
  rw[h0]at hk;exact Q7 (Yn k hk)⟩
  fun n bm=>
   let f1:=ci bm.1.1 bm.1.2 (l n).1 bm.2.1 bm.2.2 (l n).2.1 (l n).2.2;let o:=Q3 f1
   let eg:=Q2 f1;let I:=Q3 eg;let fb:=Q2 eg
   ⟨(o,I),cE.mp (bY fb.2.1),fb.2.2⟩
 have y:∀n,(f (n+1)).1.1.pair (f (n+1)).1.2∈(l n).1∧QK V ((f (n+1)).1.1.pair (f (n+1)).1.2)
  ((f n).1.1.pair (f n).1.2):=fun n=>by
  have h:=Q2 (Q2 (ci (f n).1.1 (f n).1.2 (l n).1 (f n).2.1 (f n).2.2 (l n).2.1 (l n).2.2))
  exact⟨h.1,h.2.1⟩
 let qn:ℕ→Z.{u}:=fun n=>(f n).1.1.pair (f n).1.2;have av:∀{a b},a≤b→QK V (qn b) (qn a):=by
  intro a b h;induction h with
  | refl=>exact c0 hQ (cE.mpr (f a).2.1)
  | @step m _ ih=>exact cF hQ (y m).2 ih
 let H:=K (fun q=>∃n:ℕ,QK V (qn n) q) (cD M e);have cv:QJ M V H:=⟨⟨fun _ h=>cE.mpr (Xh h).1,
  ⟨qn 0,Xi ⟨(f 0).2.1,0,c0 hQ (cE.mpr (f 0).2.1)⟩⟩,
  fun q1 h1 q2 hd ai=>by obtain⟨_,n,hn⟩:=Xh h1;exact Xi ⟨cE.mp hd,n,cF hQ hn ai⟩,
  fun q1 h1 q2 h2=>by
   obtain⟨_,n1,hl⟩:=Xh h1;obtain⟨_,n2,hi⟩:=Xh h2;let m:=max n1 n2;exact⟨qn m,Xi ⟨(f m).2.1,m,
    c0 hQ (cE.mpr (f m).2.1)⟩,
    cF hQ (av (Wq _ _)) hl,
    cF hQ (av (Wr _ _)) hi⟩⟩,
  fun D d1 dv=>by
   obtain⟨n,hn⟩:=cy ⟨D,d1,dv⟩;have gs:=(y n).1;rw[hn]at gs;exact⟨qn (n+1),Xi ⟨(f (n+1)).2.1,n+1,
    c0 hQ (cE.mpr (f (n+1)).2.1)⟩,gs⟩⟩
 refine⟨H,cv,fl.mpr (Qx fun x=>?_)⟩;constructor
 · intro en;have el:x∈Q:=by
    rw[hr]at en;exact((fu hP hG.1).mp en).1
   obtain⟨k,rfl⟩:=(bL _).mp el;let Dk:=K (fun q=>bz (bg q) (aS k)) (cD M e)
   have e4:Dk∈M:=i.e cp ![aS k] (Ya (i.t _ i.b _ (bc k))) (aU (aT (dl i 1 0) (d4 i 0 2)))
    fun q hq=>by
     obtain⟨s,_,p,_,rfl,_⟩:=c8.mp hq;rw[bh];rcases i.a (i.T cp hq)with⟨gR,hf⟩
     exact⟨fun hh=>⟨s,gR,⟨p,hf,rfl⟩,hh⟩,fun⟨_,_,⟨_,_,e1⟩,hh⟩=>(Xj e1).1.symm▸hh⟩
   have e3:QD V Dk:=⟨fun _ h=>cE.mpr (Xh h).1,fun q hq=>by
    obtain⟨s,hs,p,_,rfl,_⟩:=c8.mp (cE.mp hq);let N:=max (bP s) (k+1);let fn:ℕ→Z.{u}:=fun j=>
     @ite _ (j<bP s) (Q0 _) (Y s (aS j)) ∅
    let s':=dR N fn;have b2:=fd N fn fun j _=>by
     dsimp only[fn];split_ifs with hj
     · exact aX (cC hs) ((cg j _).mp hj)
     · exact dV
    have L:s⊆s':=(eD hs b2.1).mpr ⟨b2.2.1.symm▸Wq _ _,fun j hj=>by
     rw[b2.2.2 j (Wo hj (Wq _ _))];dsimp only[fn];rw[W2 hj]⟩
    have ai:=gG (cE.mp hq) b2.1 L;refine⟨_,Xi ⟨cE.mp (bY ai),?_⟩,ai⟩;rw[bh]
    exact(cX b2.1).mpr (b2.2.1.symm▸(cg k N).mp (Wo (Ws k) (Wr _ _)))⟩
   obtain⟨q,g2,hc⟩:=cv.2 Dk e4 e3;obtain⟨_,n,ai⟩:=Xh g2
   obtain⟨sn,pn,s1,_,aF,rfl,bn,_,L,_⟩:=di.mp ai;have a1:sn∈bk ba:=(cZ (aF▸bn)).1
   have gF:bz sn (aS k):=by have hh:=(Xh hc).2;rw[bh]at hh;rcases hh with⟨b,hb⟩;exact⟨b,L hb⟩
   have ee:k<bP sn:=(cg k _).mpr ((cX a1).mp gF);have hy:Y sn (aS k)=aS 1:=by
    have f2:sn=(f n).1.1:=(Xj aF.symm).1;have h1:=(f n).2.2 k (f2▸ee);rw[f2,h1];unfold dY;rw[W2 en]
   have d2:O sn ∅∈cD M e:=c8.mpr ⟨sn,a1,∅,ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,
    fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
    fun _ _ _ h=>(Qe _ h).elim⟩
   have ev:O sn ∅∈H:=cv.1.2.2.1 (qn n) (Xi ⟨(f n).2.1,n,c0 hQ (cE.mpr (f n).2.1)⟩) _ (cE.mpr d2)
    (aF.symm▸di.mpr ⟨sn,pn,sn,∅,rfl,rfl,aF▸bn,d2,fun _ h=>h,fun _ h=>(Qe _ h).elim⟩)
   exact(fu hQ cv.1).mpr ⟨bc k,sn,a1,hy▸a6 (cC a1) ((cg k _).mp ee),ev⟩
 · intro gv;obtain⟨el,s,hs,hB,g0⟩:=(fu hQ cv.1).mp gv;obtain⟨k,rfl⟩:=(bL _).mp el
   obtain⟨_,n,ai⟩:=Xh g0;obtain⟨sn,pn,s1,_,aF,ho,bn,_,L,_⟩:=di.mp ai;rcases Xj ho with⟨rfl,_⟩
   have a1:sn∈bk ba:=(cZ (aF▸bn)).1;have hsn_eq:sn=(f n).1.1:=(Xj aF.symm).1;subst hsn_eq
   have gu:=L hB;have fv:=(dC (cC a1) gu).1;have cn:dY r k=aS 1:=
    ((f n).2.2 k ((cg k _).mpr fv)).symm.trans ((bV (cC a1) fv).mp gu)
   unfold dY at cn;by_contra hg;rw[W3 hg]at cn;exact eQ cn
private lemma jl{M N:Set Z.{u}}(y:ZM M)(hN:ZM N) (cv:M⊆N){e G r J':Z.{u}}(he:c6 M e)
 (hG:QJ M (cU M e) G)(jW:G∈N)(j5:r∈N)
 (hr:r=bb G (dw (cU M e) (fun t=>O (O t ∅) ∅)))
 (e0:QJ M (dj M e) J')(hW:J'∈N)
 (jR:Wt J' (dw (dj M e) (fun t=>O t ∅)) r) :
 QC N (a9 M):=by
 let ai:=a9 M;have fa:=y.j;have ab:=y.n;let P:=cU M e;let hX:=dj M e;have hP:QP P:=fK y
 have hQ:QP hX:=gg;let cx:=fun i b:Z.{u}=>∃s I τ:Z.{u},O (O s I) τ∈G∧i∈I∧cV e s I τ i∧ce e s I τ i=b
 have aL:∀i fv fs,cx i fv→cx i fs→fv=fs:=by
  rintro i fv fs ⟨gv,V,ew,hy,ee,hL,h6⟩ ⟨d2,aF,ev,ep,gR,hJ,h5⟩
  obtain⟨q,eR,bi,b1⟩:=hG.1.2.2.2 _ hy _ ep;have heq:∀s I τ b,O (O s I) τ∈G→i∈I→cV e s I τ i→
   ce e s I τ i=b→QK P q (O (O s I) τ)→
   ce e (bg (bg q)) (cj (bg q)) (cj q) i=b:=by
   intro s I τ b _ l hd hv ch;obtain⟨s',kw,jZ,s0,kv,ku,rfl,kk,c2,hi,jE,_,cm⟩:=db.mp ch
   rcases Xj kk with⟨hg,rfl⟩;rcases Xj hg with⟨rfl,rfl⟩;rw[bh,bh,co,co]
   rcases fG (dc y hi).1 (dc y c2).1 jE hd with⟨hd',hv'⟩;rcases cm i l with⟨i0,ke,fR⟩|⟨_,_,h4⟩
   · rw[←hv,←hv'];unfold ce;rw[W3 i0,W3 ke,fR]
   · exact h4.symm.trans (hv'.trans hv)
  exact(heq gv V ew fv hy ee hL h6 bi).symm.trans (heq d2 aF ev fs ep gR hJ h5 b1)
 have cp:∀f∈ai,∃s I τ:Z.{u},O (O s I) τ∈G∧f⊆I:=fun f o=>by
  let D:=K (fun p=>f⊆cj (bg p)) (ct M e);have ht:D∈M:=y.e (ef y he) ![f] (Ya ((y.c.mp o)).1)
   (aU (aU (aT (dl y 2 1) (aT (fN y 1 0) (da y 3 0)))))
   fun p hp=>by
    obtain⟨s,_,I,_,τ,_,rfl,_⟩:=(cw y).mp hp;rw[bh,co];rcases y.a (y.t _ (ef y he) _ hp)with⟨cy,gF⟩
    exact Yt ⟨fun⟨x1,_,x2,_,⟨t1,_,e1⟩,⟨t2,_,e2⟩,hs⟩=>by
     have h1:=(Xj (show O (O s I) τ=O x1 t1 from e1)).1
     exact(Xj (h1.trans (show x1=O t2 x2 from e2))).2.symm▸hs,
     fun hs=>⟨O s I,cy,I,(y.a cy).2,⟨τ,gF,rfl⟩,⟨s,(y.a cy).1,rfl⟩,hs⟩⟩
  have hl:QD P D:=⟨fun _ h=>cr.mpr (Xh h).1,fun p hp=>by
   obtain⟨s,_,I,b2,τ,_,rfl,_⟩:=(cw y).mp (cr.mp hp);have j1:f∪I∈ai:=by
    rcases cA (bq ab o) (bq ab b2)with h|h|h
    · have heq:f∪I=I:=Qx fun x=>Qu.trans
       ⟨fun ho=>ho.elim (fun hx=>Xq.isTransitive (bq ab b2) f h hx) id,Q9⟩
      exact heq.symm▸b2
    · subst h;have heq:f∪f=f:=by ext x;simp
      exact heq.symm▸o
    · have heq:f∪I=f:=Qx fun x=>Qu.trans
       ⟨fun ho=>ho.elim id (fun hx=>Xq.isTransitive (bq ab o) I h hx),Q8⟩
      exact heq.symm▸o
   obtain⟨s',jZ,ch⟩:=iq y he (cr.mp hp) j1 (fun _ h=>Xl (Q9 h))
   refine⟨_,Xi ⟨cr.mp (bY ch),?_⟩,ch⟩;rw[bh,co];exact fun _ h=>Xl (Q8 h)⟩
  obtain⟨p,bo,iz⟩:=hG.2 D ht hl;rcases Xh iz with⟨hi,gs⟩;obtain⟨s,_,I,_,τ,_,rfl,_⟩:=(cw y).mp hi
  rw[bh,co]at gs;exact⟨s,I,τ,bo,gs⟩
 have e4:∀k:ℕ,∃s I τ:Z.{u},O (O s I) τ∈G∧k<bP s:=fun k=>by
  let D:=K (fun p=>bz (bg (bg p)) (aS k)) (ct M e);have ht:D∈M:=y.e (ef y he) ![aS k]
   (Ya (y.t _ y.b _ (bc k)))
   (aU (aU (aT (dl y 2 1) (aT (dl y 1 0) (d4 y 0 3)))))
   fun p hp=>by
    obtain⟨s,_,I,_,τ,_,rfl,_⟩:=(cw y).mp hp;rw[bh,bh];rcases y.a (y.t _ (ef y he) _ hp)with⟨cy,gF⟩
    exact Yt ⟨fun⟨x1,_,x2,_,⟨t1,_,e1⟩,⟨t2,_,e2⟩,hs⟩=>by
     have h1:=(Xj (show O (O s I) τ=O x1 t1 from e1)).1
     exact(Xj (h1.trans (show x1=O x2 t2 from e2))).1.symm▸hs,
     fun hs=>⟨O s I,cy,s,(y.a cy).1,⟨τ,gF,rfl⟩,⟨I,(y.a cy).2,rfl⟩,hs⟩⟩
  have hl:QD P D:=⟨fun _ h=>cr.mpr (Xh h).1,fun p hp=>by
   obtain⟨s,hs,I,_,τ,_,rfl,_⟩:=(cw y).mp (cr.mp hp);let N:=max (bP s) (k+1)
   let fn:ℕ→Z.{u}:=fun j=>@ite _ (j<bP s) (Q0 _) (Y s (aS j)) ∅;let s':=dR N fn
   have eh:=fd N fn fun j _=>by
    dsimp only[fn];split_ifs with hj
    · exact aX (cC hs) ((cg j _).mp hj)
    · exact dV
   have ch:=fL y (cr.mp hp) eh.1 ((eD hs eh.1).mpr ⟨eh.2.1.symm▸Wq _ _,fun j hj=>by
    rw[eh.2.2 j (Wo hj (Wq _ _))];dsimp only[fn];rw[W2 hj]⟩)
   refine⟨_,Xi ⟨cr.mp (bY ch),?_⟩,ch⟩;rw[bh,bh]
   exact(cX eh.1).mpr (eh.2.1.symm▸(cg k N).mp (Wo (Ws k) (Wr _ _)))⟩
  obtain⟨p,bo,iz⟩:=hG.2 D ht hl;rcases Xh iz with⟨hi,hE⟩
  obtain⟨s,hs,I,_,τ,_,rfl,_⟩:=(cw y).mp hi;rw[bh,bh]at hE
  exact⟨s,I,τ,bo,(cg k _).mpr ((cX hs).mp hE)⟩
 have gu:∀s I τ,O (O s I) τ∈G→ec r s:=fun s I τ bo=>by
  rw[hr];have h:=fX hP hG.1 (fun u=>O (O u ∅) ∅) (fun w=>bg (bg w)) (fun w hw=>by
   obtain⟨u,hu,_,_,_,_,rfl,_⟩:=(cw y).mp (cr.mp (hG.1.1 w hw));rwa[bh,bh])
   (fun w hw=>by
    have hf:=cr.mp (hG.1.1 w hw);obtain⟨u,hu,j0,_,jY,_,rfl,_⟩:=(cw y).mp hf;rw[bh,bh]
    exact db.mpr ⟨u,j0,jY,u,∅,∅,rfl,rfl,hf,(cw y).mpr ⟨u,hu,∅,y.c.mpr ⟨y.g,(ek 0),Q8 rfl⟩,∅,
     ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
     fun _ _ h=>(Qe _ h).elim⟩,
     fun _ h=>h,fun _ h=>(Qe _ h).elim,
     fun _ h=>(Qe _ h).elim⟩)
   (fun w1 w2 ch=>by obtain⟨u2,_,_,u1,_,_,rfl,rfl,_,_,h1,_⟩:=db.mp ch;simpa only[bh] using h1)
   (fun u _=>by rw[bh,bh]) bo
  rwa[bh,bh]at h
 have er:∀i∈ai,∃b∈ba,cx i b:=fun i l=>by
  obtain⟨gv,V,ew,hy,f1⟩:=cp (bD i) (y.B l);have ee:i∈V:=f1 (c3.mpr (Q8 rfl))
  have hB:=(dc y (cr.mp (hG.1.1 _ hy))).2.1;obtain⟨d2,aF,ev,ep,eg⟩:=e4 (bK (Y (Y e V) i))
  obtain⟨q,eR,bi,b1⟩:=hG.1.2.2.2 _ hy _ ep;obtain⟨aJ,a1,a0,_,_,_,rfl,jx,c2,kt,ks,_,cm⟩:=db.mp bi
  rcases Xj jx with⟨hg,rfl⟩;rcases Xj hg with⟨rfl,rfl⟩
  obtain⟨_,_,_,_,_,_,g1,jw,_,_,g0,_⟩:=db.mp b1;rcases Xj (Xj g1).1 with⟨rfl,_⟩
  rcases Xj (Xj jw).1 with⟨rfl,_⟩;rcases dc y c2 with⟨bn,_,hA,_⟩
  have ez:=(dc y (cr.mp (hG.1.1 _ ep))).1;have h0:bK (Y (Y e V) i)<bP aJ:=Wo eg ((eD ez bn).mp g0).1
  have ej:=aX (he.2.2.1 V hB).1 ee;have jP:cV e aJ V ew i:=Q9 ((cX bn).mpr
   (by rw[←cR ej];exact(cg _ _).mp h0))
  have hH:cV e aJ a1 a0 i:=by
   rcases cm i ee with⟨i0,_,fR⟩|⟨_,jO,_⟩
   · exact Q9 (fR▸jP.resolve_left i0)
   · exact jO
  have en:ce e aJ a1 a0 i∈ba:=by
   unfold ce;split_ifs with hp
   · exact(eB hA hp).2.1
   · exact aX (cC bn) ((cX bn).mp (hH.resolve_left hp))
  exact⟨_,en,aJ,a1,a0,eR,(by
   obtain⟨_,_,_,_,_,_,kl,jN,_,_,_,fb,_⟩:=db.mp bi;rcases Xj (Xj kl).1 with⟨_,rfl⟩
   rcases Xj (Xj jN).1 with⟨_,rfl⟩;exact fb ee),hH,rfl⟩
 let d:=fun f:Z.{u}=>K (fun z=>∃i∈f,∃b∈ba,z=O i b∧cx i b∧b≠dY r (bK (Y (Y e f) i))) (bf f ba)
 have aj:∀f∈ai,d f∈bX f ba:=fun f o=>by
  obtain⟨s,I,τ,bo,ci⟩:=cp f o;rcases dc y (cr.mp (hG.1.1 _ bo))with⟨_,b2,g2,_⟩
  have ki:=he.2.2.2 f o I b2 ci;have kh:=(jJ (eK g2)).2
  refine ca.mpr ⟨fun _ h=>(Xh h).1,?_,fun x jA jy h1 h2=>?_⟩
  · refine(((ki.union kh).prod (fc 2)).image (fun p=>p.1.pair p.2)).subset fun z hz=>?_
    obtain⟨_,i,l,b,hb,rfl,df,ei⟩:=Xh hz;refine⟨(i,b),⟨?_,hb⟩,rfl⟩;by_contra hU
    have heq:Y (Y e f) i=Y (Y e I) i:=Q4 fun h=>hU (Q8 ⟨l,h⟩)
    have ka:¬bz τ i:=fun h=>hU (Q9 (Xi ⟨ci l,h⟩));let k:=bK (Y (Y e I) i)
    obtain⟨d2,aF,ev,ep,eg⟩:=e4 k;obtain⟨q,eR,bi,b1⟩:=hG.1.2.2.2 _ bo _ ep
    obtain⟨aJ,a1,a0,_,_,_,rfl,jx,c2,_,_,fb,cm⟩:=db.mp bi
    rcases Xj jx with⟨hg,rfl⟩;rcases Xj hg with⟨rfl,rfl⟩
    obtain⟨_,_,_,_,_,_,g1,jw,_,_,g0,_⟩:=db.mp b1;rcases Xj (Xj g1).1 with⟨rfl,_⟩
    rcases Xj (Xj jw).1 with⟨rfl,_⟩;have bn:=(dc y c2).1;have ez:=(dc y (cr.mp (hG.1.1 _ ep))).1
    have i1:k<bP aJ:=Wo eg ((eD ez bn).mp g0).1;have ej:=aX (he.2.2.1 I b2).1 (ci l)
    have hE:bz aJ (Y (Y e I) i):=(cX bn).mpr
     (by rw[←cR ej];exact(cg k _).mp i1)
    have jQ:cx i (dY r k):=by
     rcases cm i (ci l)with⟨_,kd,fR⟩|⟨_,hH,h4⟩
     · refine⟨aJ,a1,a0,eR,fb (ci l),Q9 (fR▸hE),?_⟩
       unfold ce;rw[W3 kd,←fR,←cR ej,gu aJ a1 a0 eR k i1]
     · refine⟨aJ,a1,a0,eR,fb (ci l),hH,h4.symm.trans ?_⟩
       unfold ce;rw[W3 ka,←cR ej,gu aJ a1 a0 eR k i1]
    exact ei (heq▸aL i b _ df jQ)
  · obtain⟨_,_,_,_,_,e1,h6,_⟩:=Xh h1;obtain⟨_,_,_,_,_,e2,h5,_⟩:=Xh h2;rcases Xj e1 with⟨rfl,rfl⟩
    rcases Xj e2 with⟨rfl,rfl⟩;exact aL x jA jy h6 h5
 have a2:∀s∈bk ba,ec r s→∀f∈ai,∀i∈f,cV e s f (d f) i→
  cx i (ce e s f (d f) i):=fun s hs hR f o i l hd=>by
  unfold ce;by_cases hp:bz (d f) i
  · rw[W2 hp];rcases eB (aj f o) hp with⟨_,_,hm⟩;obtain⟨_,_,_,_,_,heq,df,_⟩:=Xh hm
    rcases Xj heq with⟨rfl,rfl⟩;exact df
  · rw[W3 hp];obtain⟨b,en,df⟩:=er i (Xq.isTransitive ab f o l);have ej:=aX (he.2.2.1 f o).1 l
    have el:b=dY r (bK (Y (Y e f) i)):=by
     exact Q4 fun ei=>hp ⟨b,Xi ⟨js ⟨i,l,b,en,rfl⟩,i,l,b,en,rfl,df,ei⟩⟩
    have eg:bK (Y (Y e f) i)<bP s:=(cg _ _).mpr
     (by rw[cR ej];exact(cX hs).mp (hd.resolve_left hp))
    have jT:=hR (bK (Y (Y e f) i)) eg;rw[cR ej]at jT;rwa[jT,←el]
 have cu:∀f∈ai,∃! k:Z.{u},∃s p:Z.{u},O s p∈J'∧((O f (d f)).pair k)∈p:=fun f o=>by
  have ha:O f (d f)∈cY M:=(ds y).mpr ⟨f,o,_,aj f o,rfl⟩
  let D:=K (fun q=>bz (cj q) (O f (d f))) (cD M e);have j2:O f (d f)∈M:=y.t _ (eU y) _ ha
  have ht:D∈M:=y.e (fp y he) ![O f (d f)] (Ya (j2)) (aU (aT (fN y 1 0) (d4 y 0 2))) fun q hq=>by
   obtain⟨s,_,p,_,rfl,_⟩:=c8.mp hq;rw[co];rcases y.a (y.t _ (fp y he) _ hq)with⟨j4,j8⟩
   exact⟨fun hh=>⟨p,j8,⟨s,j4,rfl⟩,hh⟩,fun⟨_,_,⟨_,_,e1⟩,hh⟩=>(Xj e1).2.symm▸hh⟩
  have hl:QD hX D:=⟨fun _ h=>cE.mpr (Xh h).1,fun q hq=>by
   obtain⟨s,_,p,_,rfl,_⟩:=c8.mp (cE.mp hq);obtain⟨p',ch,k,_,hk⟩:=ii (cE.mp hq) ha
   exact⟨O s p',Xi ⟨cE.mp (bY ch),
    by rw[co];exact⟨k,hk⟩⟩,ch⟩⟩
  obtain⟨q,cn,j7⟩:=e0.2 D ht hl;rcases Xh j7 with⟨c2,hh⟩;obtain⟨s,_,p,_,rfl,_⟩:=c8.mp c2
  rw[co]at hh;rcases hh with⟨k,hk⟩;refine⟨k,⟨s,p,cn,hk⟩,fun k' ⟨s',p',hq'J,hk'⟩=>?_⟩
  obtain⟨kq,jX,bi,b1⟩:=e0.1.2.2.2 _ cn _ hq'J;obtain⟨d2,hS,_,_,rfl,e1,hC,_,_,jL⟩:=di.mp bi
  obtain⟨_,_,_,_,e2,e3,_,_,_,jF⟩:=di.mp b1;rcases Xj e1 with⟨_,rfl⟩;rcases Xj e2 with⟨_,rfl⟩
  rcases Xj e3 with⟨_,rfl⟩;exact(ca.mp (cZ hC).2.1).2.2 _ k' k (jF hk') (jL hk)
 let c1:=fun f:Z.{u}=>@dite _ (f∈ai) (Q0 _) (fun h=>Q3 (cu f h)) (fun _=>∅)
 have av:∀f∈ai,∃s p:Z.{u},O s p∈J'∧(O f (d f)).pair (c1 f)∈p:=
  fun f o=>by dsimp only[c1];rw[W0 o];exact(Q2 (cu f o)).1
 have e8:∀f∈ai,c1 f∈Q:=fun f o=>by
  obtain⟨s,p,cn,hk⟩:=av f o;exact(c5 (cZ (cE.mp (e0.1.1 _ cn))).2.1 hk).2.1
 have fE:∀bm∈ai,∀bj∈ai,c1 bm=c1 bj→bm=bj:=fun bm h1 bj h2 heq=>by
  have dv:∀V∈ai,∀aF∈ai,V∈aF→c1 V≠c1 aF:=fun V hO aF en jV hc=>by
   obtain⟨gv,kr,kp,kg⟩:=av V hO;obtain⟨d2,hS,ko,kf⟩:=av aF en
   obtain⟨q,cn,bi,b1⟩:=e0.1.2.2.2 _ kp _ ko;obtain⟨s,p,_,_,rfl,e1,c2,_,_,jU⟩:=di.mp bi
   obtain⟨_,p',_,p2',e2,e3,_,_,_,j9⟩:=di.mp b1;rw[←(Xj e1).2]at jU
   have jK:hS⊆p:=(Xj e2.symm).2▸(Xj e3).2▸j9;rcases cZ c2 with⟨hs,_,km⟩
   obtain⟨i,l,hL,hJ,ei⟩:=km _ _ (c1 V) (jU kg) (hc▸jK kf)
    (by simpa only[bh] using jV)
   simp only[bh,co]at l hL hJ ei;have hR:ec r s:=by
    rw[fl.mp jR];have h:=fX hQ e0.1 (fun u=>O u ∅) bg (fun w hw=>by
     obtain⟨u,hu,_,_,rfl,_⟩:=c8.mp (cE.mp (e0.1.1 w hw));rwa[bh])
     (fun w hw=>by
      have hf:=cE.mp (e0.1.1 w hw);obtain⟨u,hu,p0,_,rfl,_⟩:=c8.mp hf;rw[bh]
      exact di.mpr ⟨u,p0,u,∅,rfl,rfl,hf,c8.mpr ⟨u,hu,∅,ca.mpr ⟨fun _ h=>(Qe _ h).elim,
       WG.subset fun _ h=>Qe _ h,
       fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
       fun _ _ _ h=>(Qe _ h).elim⟩,
       fun _ h=>h,fun _ h=>(Qe _ h).elim⟩)
     (fun _ _ ch=>by obtain⟨u2,_,u1,_,rfl,rfl,_,_,eh,_⟩:=di.mp ch;simpa only[bh] using eh)
     (fun u _=>bh u ∅) cn
    rwa[bh]at h
   have gR:=Xq.isTransitive (bq ab en) V jV l;exact ei (aL i _ _ (a2 s hs hR V hO i l hL)
    (a2 s hs hR aF en i gR hJ))
  rcases cA (bq ab h1) (bq ab h2)with h|h|h
  · exact Q7 (dv bm h1 bj h2 h heq)
  · exact h
  · exact Q7 (dv bj h2 bm h1 h heq.symm)
 have hD:bs N (fun v:Fin 4→Z.{u}=>∃p∈v 1,∃s∈N,∃I∈N,∃τ∈N,(∃sb∈N,sb=O s I∧p=O sb τ)∧
  v 2∈I∧(O (v 2) (v 3)∈τ∨(¬bz τ (v 2)∧∃k∈N,(∃eb∈N,O I eb∈v 0∧O (v 2) k∈eb)∧O k (v 3)∈s))):=
  bp hN 1 (aU (aU (aU (aT (aU (aT (bx hN 0 3 2) (bx hN 4 0 1)))
   (aT (aZ 6 1) (fy hN 4 2 1 0 6 7))))))
 have d1:∀i b,(∃p∈G,∃s∈N,∃I∈N,∃τ∈N,(∃sb∈N,sb=O s I∧p=O sb τ)∧i∈I∧(O i b∈τ∨(¬bz τ i∧∃k∈N,
  (∃eb∈N,O I eb∈e∧O i k∈eb)∧O k b∈s)))↔cx i b:=fun i b=>by
  constructor
  · rintro⟨_,bo,s,_,I,_,τ,_,⟨_,_,rfl,rfl⟩,l,kj⟩;rcases dc y (cr.mp (hG.1.1 _ bo))with⟨hs,b2,g2,_⟩
    have jM:O i b∈τ∨(¬bz τ i∧∃k∈M,(∃eb∈M,O I eb∈e∧O i k∈eb)∧O k b∈s):=
     kj.imp id fun⟨hn,k,_,⟨eb,_,h1,h2⟩,h3⟩=>by
      have heq:=(bV he.2.1 b2).mp h1;subst heq;have hke:=(bV (he.2.2.1 I b2).1 l).mp h2;subst hke
      exact⟨hn,_,y.t _ y.b _ (aX (he.2.2.1 I b2).1 l),(dK y he b2 l).mpr rfl,h3⟩
    rcases(d6 y he hs b2 g2 l).mp jM with⟨hd,hv⟩;exact⟨s,I,τ,bo,l,hd,hv⟩
  · rintro⟨s,I,τ,bo,l,hd,hv⟩;have iv:=hN.T jW bo;rcases hN.a iv with⟨cy,jB⟩
    rcases hN.a cy with⟨ih,jD⟩;rcases dc y (cr.mp (hG.1.1 _ bo))with⟨hs,b2,g2,_⟩
    refine⟨_,bo,s,ih,I,jD,τ,jB,⟨O s I,cy,rfl,rfl⟩,l,?_⟩
    exact((d6 y he hs b2 g2 l).mpr ⟨hd,hv⟩).imp id
     fun⟨hn,k,hkM,⟨eb,hebM,h1,h2⟩,h3⟩=>⟨hn,k,cv hkM,⟨eb,cv hebM,h1,h2⟩,h3⟩
 have f2:aV ai c1∈N:=hN.w (cv fa) hN.b e8 ![e,G,r,J',ba,aS 1]
  (V6 (cv he.1) jW j5 hW (dO hN) (hN.t _ hN.b _ (bc 1)))
  (aU (aT (bl (bQ (aZ 0 1) (bp hN 3 (bp hN 9 (aT (bx hN 2 1 0) (aT (b0 (![6,7,1,0]) hD)
   (aU (aT (aU (aT (aY hN 8 7 0) (aY hN 0 3 1))) (bM (b7 (aT (aZ 0 9) (cJ 1 12))
    (aT (bM (aZ 0 9)) (gn 1))))))))))))
   (bp hN 6 (aU (aT (fN hN 1 0) (aU (aT (bx hN 0 5 3) (aY hN 1 0 4))))))))
  fun f o k _=>by
   have ha:O f (d f)∈N:=hN.t _ (cv (eU y)) _ ((ds y).mpr ⟨f,o,_,aj f o,rfl⟩);have hT:=(hN.a ha).2
   have cs:∀z,z∈d f↔∃i∈f,∃b∈ba,z=O i b∧(∃p∈G,∃s∈N,∃I∈N,∃τ∈N,(∃sb∈N,sb=O s I∧p=O sb τ)∧
    i∈I∧(O i b∈τ∨(¬bz τ i∧∃m∈N,(∃eb∈N,O I eb∈e∧O i m∈eb)∧O m b∈s)))∧
    ∃m∈N,(∃ea∈N,O f ea∈e∧O i m∈ea)∧¬((m∈r∧b=aS 1)∨(m∉r∧∀x∈N,x∉b)):=fun z=>by
    constructor
    · intro hz;obtain⟨_,i,l,b,hb,rfl,df,ei⟩:=Xh hz;have hF:=aX (he.2.2.1 f o).1 l
      refine⟨i,l,b,hb,rfl,(d1 i b).mpr df,_,hN.t _ hN.b _ hF,⟨Y e f,cv (jv (aX he.2.1 o)).1,
       a6 he.2.1 o,a6 (he.2.2.1 f o).1 l⟩,
       fun ho=>ei ?_⟩
      unfold dY;rw[cR hF];rcases ho with⟨hm,hO⟩|⟨kc,kn⟩
      · rw[W2 hm];exact hO
      · rw[W3 kc];rcases fe.mp hb with rfl|rfl
        · rfl
        · exact Q7 (kn ∅ hN.g (c3.mpr (Q8 rfl)))
    · rintro⟨i,l,b,hb,rfl,df,m,_,⟨ea,_,h1,h2⟩,kb⟩;have heae:=(bV he.2.1 o).mp h1;subst heae
      have hme:=(bV (he.2.2.1 f o).1 l).mp h2;subst hme;have hF:=aX (he.2.2.1 f o).1 l
      refine Xi ⟨js ⟨i,l,b,hb,rfl⟩,i,l,b,hb,rfl,(d1 i b).mp df,fun el=>kb ?_⟩
      unfold dY at el;rw[cR hF]at el;by_cases hm:Y (Y e f) i∈r
      · rw[W2 hm]at el;exact Q8 ⟨hm,el⟩
      · rw[W3 hm]at el;exact Q9 ⟨hm,fun x _ hx=>Qe x (el▸hx)⟩
   constructor
   · intro hke;subst hke;obtain⟨s,p,cn,hk⟩:=av f o;rcases hN.a (hN.T hW cn)with⟨ih,iv⟩
     exact⟨d f,hT,fun z _=>cs z,O s p,cn,p,iv,⟨s,ih,rfl⟩,O f (d f),ha,rfl,hk⟩
   · rintro⟨jS,hZ,cm,q,cn,p,_,⟨s,_,j6⟩,z1,_,j3,hk⟩;rw[show q=O s p from j6]at cn
     rw[show z1=O f jS from j3]at hk;have hσeq:jS=d f:=Qx fun z=>
      ⟨fun h=>(cs z).mpr ((cm z (hN.T hZ h)).mp h),fun h=>(cm z (hN.T hT h)).mpr ((cs z).mp h)⟩
     subst hσeq;have hex:=((Q2 (cu f o)).2 k ⟨s,p,cn,hk⟩).symm;dsimp only[c1];rwa[W0 o]
 exact hN.L (cv fa) hN.D f2 (bA e8) fun bm h1 bj h2 heq=>by
  rw[bw h1,bw h2]at heq;exact fE bm h1 bj h2 heq
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271397.main) := by
 intro bi;obtain⟨M,i⟩:=iU;have d:ZM M:=⟨i.2.1,i.2.2⟩;obtain⟨e,he⟩:=iV d;let P:=cU M e;let n:=dj M e
 have I:P∈M:=gh d he;have hP:QP P:=fK d;have L:QR M P:=gW i I hP (iu d he);have bj:n∈M:=gE d he
 have hQ:QP n:=gg;let q:=fun s=>O (O s ∅) ∅;let ab:=fun s=>O s ∅
 have m:∀s∈bk ba,QM P (q s):=fun s hs=>cr.mpr ((cw d).mpr ⟨s,hs,∅,d.c.mpr ⟨d.g,(ek 0),Q8 rfl⟩,∅,
  ca.mpr ⟨fun _ h=>(Qe _ h).elim,WG.subset fun _ h=>Qe _ h,fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
  fun _ _ h=>(Qe _ h).elim⟩)
 have l:∀s∈bk ba,QM n (ab s):=fun s hs=>cE.mpr (c8.mpr ⟨s,hs,∅,ca.mpr ⟨fun _ h=>(Qe _ h).elim,
  WG.subset fun _ h=>Qe _ h,
  fun _ _ _ h=>(Qe _ h).elim⟩,rfl,
  fun _ _ _ h=>(Qe _ h).elim⟩)
 have aj:aV (bk ba) q∈M:=d.w (dN d).1 (ef d he) (fun s hs=>cr.mp (m s hs)) ![∅] (Ya (d.g))
  (aU (aT (bx d 0 2 3) (bx d 1 0 3)))
  fun s hs y _=>⟨fun hy=>⟨O s ∅,d.f (f7 d hs) d.g,rfl,hy.symm⟩,fun⟨_,_,h1,h2⟩=>(h1▸h2).symm⟩
 have ai:aV (bk ba) ab∈M:=d.w (dN d).1 (fp d he) (fun s hs=>cE.mp (l s hs)) ![∅] (Ya (d.g))
  (bx d 0 1 2) fun _ _ _ _=>⟨fun h=>h.symm,fun h=>h.symm⟩
 rcases g7 d I hP q m aj with⟨bn,av⟩;rcases g7 d bj hQ ab l ai with⟨bm,a2⟩
 obtain⟨G,hG,_⟩:=g4 i.1 hP (dZ hP).1;have a:QT (QO M P G):=eZ i I hP hG
 have a0:ZM (QO M P G):=⟨a.2.1,a.2.2⟩;have k:M⊆QO M P G:=fun _ hx=>de d I hP hG.1 hx
 have b:¬QC (QO M P G) (a9 M):=gN i I hP L d.j d.af hG;have x:QR (QO M P G) n:=
  gW a (k bj) hQ (ip d a0 k he b)
 let r:=bb G (dw P q);have a1:r∈QO M P G:=⟨dw P q,bn,av.1,fl.mpr rfl⟩;have aJ:IsReal r:=
  av.2 G hG r (fl.mpr rfl)
 have bo:=iW i he hG rfl;obtain⟨R,p,hR,aL,J,hJ,J',b2,ch,b1⟩:=
  bi M i P I hP L n bj hQ (dw n ab) bm a2 G hG x r a1 aJ bo
 have V:=eZ a p hR hJ;have hN:ZM (QO (QO M P G) R J):=⟨V.2.1,V.2.2⟩;have aF:M⊆QO (QO M P G) R J:=
  fun _ hx=>de a0 p hR hJ.1 (k hx)
 have cm:G∈QO (QO M P G) R J:=de a0 p hR hJ.1 (iL d I hP hG.1);have ci:r∈QO (QO M P G) R J:=
  de a0 p hR hJ.1 a1
 have o:=gN a p hR aL (k d.j) b hJ;exact o (jl d hN aF he hG cm ci rfl ch b2 b1)
