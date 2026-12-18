import OMAReductions.R_arxiv_2112_01385_R1
-- Credit: @dynamicwebpaige
open OMA.S_arxiv_2112_01385
namespace TightCycleUpperBound
open Finset
abbrev O:=ℝ
abbrev qa (s : ℕ):=Finset (Fin s × Fin s × Fin s)
def qb {s : ℕ} (P:qa s) (ell : ℕ):Prop:=∃ (rank:Fin ell->ℤ) (c:Fin ell->Fin ell->Fin s),Function.Injective rank/\∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->rank a< rank b->rank b< rank d->(c a b,c b d,c a d)∈P
def qc {s : ℕ} (P:qa s):qa s:=P.image (fun t=>(t.2.1,t.1,t.2.2))
lemma qd {s : ℕ} {P:qa s} {a b c:Fin s} : (a,b,c)∈qc P<->(b,a,c)∈P:=by
 simp only [qc,mem_image,Prod.mk.injEq]
 constructor
 .
  rintro ⟨⟨x,y,z⟩,hmem,rfl,rfl,rfl⟩
  exact hmem
 .
  intro hmem
  exact ⟨(b,a,c),hmem,rfl,rfl,rfl⟩
lemma qe {s ell : ℕ} {P:qa s} (h:qb (qc P) ell):qb P ell:=by
 rcases h with ⟨rank,c,hinj,hcol⟩
 refine ⟨fun x=>-rank x,fun x y=>c y x,?_,?_⟩
 .
  intro x y hxy
  exact hinj (neg_inj.mp hxy)
 .
  intro i a b d hset hab hbd
  have hset':({d,b,a} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}:=by
   rw [<- hset]
   ext x
   simp [or_comm,or_left_comm]
  have hdb:rank d< rank b:=neg_lt_neg_iff.mp hbd
  have hba:rank b< rank a:=neg_lt_neg_iff.mp hab
  exact qd.mp (hcol i d b a hset' hdb hba)
lemma qf {α : Type*} [DecidableEq α] {r : α->ℤ}
  {a b d x y z : α}
  (hset:({a,b,d} : Finset α)={x,y,z})
  (hab:r a< r b) (hbd:r b< r d)
  (hxy:r x< r y) (hyz:r y< r z) :
  a=x/\b=y/\d=z:=by
 have ha:a∈({x,y,z} : Finset α):=hset ▸ by simp
 have hb:b∈({x,y,z} : Finset α):=hset ▸ by simp
 have hd:d∈({x,y,z} : Finset α):=hset ▸ by simp
 have hx:x∈({a,b,d} : Finset α):=hset.symm ▸ by simp
 have hz:z∈({a,b,d} : Finset α):=hset.symm ▸ by simp
 simp only [mem_insert,mem_singleton] at ha hb hd hx hz
 have hax:a=x:=by
  rcases hx with rfl | rfl | rfl
  . rfl
  . rcases ha with rfl | rfl | rfl <;> omega
  . rcases ha with rfl | rfl | rfl <;> omega
 subst hax
 have hdz:d=z:=by
  rcases hz with rfl | rfl | rfl
  . omega
  . rcases hd with rfl | rfl | rfl <;> omega
  . rfl
 subst hdz
 have hby:b=y:=by
  rcases hb with rfl | rfl | rfl
  . omega
  . rfl
  . omega
 exact ⟨rfl,hby,rfl⟩
def qg (n : ℕ) : ℕ:=if n=0 then 0 else if n=1 then 1 else if n=4 then 1 else if 5<= n then n-3 else 2
lemma qh {ell n : ℕ} (hell:5<= ell) (hn:n< ell+3):qg n< ell:=by
 unfold qg;split_ifs <;> omega
def qi {ell : ℕ} (hell:5<= ell) (rank:Fin ell->ℤ) (rA rB rC : ℤ) (u:Fin (ell+3)) : ℤ:=if u.val=2 then rA else if u.val=3 then rB else if u.val=4 then rC else 10*rank ⟨qg u.val,qh hell u.isLt⟩
lemma qj {s ell : ℕ} (hell:5<= ell)
  {P:qa s} (rank:Fin ell->ℤ) (c:Fin ell->Fin ell->Fin s)
  (hinj:Function.Injective rank)
  (hcol:∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->rank a< rank b->rank b< rank d->(c a b,c b d,c a d)∈P)
  (rA rB rC : ℤ) (c':Fin (ell+3)->Fin (ell+3)->Fin s)
  (hrC:rC=10*rank ⟨1,by omega⟩ - 1)
  (hmA:rA % 10≠0) (hmB:rB % 10≠0) (hmC:rC % 10≠0)
  (hAB:rA≠rB) (hAC:rA≠rC) (hBC:rB≠rC)
  (hc'_old:∀ u v:Fin (ell+3),u.val≠2->u.val≠3->v.val≠2->v.val≠3->c' u v=c ⟨qg u.val,qh hell u.isLt⟩ ⟨qg v.val,qh hell v.isLt⟩)
  (hsmall:∀ i:Fin (ell+3),i.val< 4->∀ a b d:Fin (ell+3),({a,b,d} : Finset (Fin (ell+3)))={i,cyclicShift i 1,cyclicShift i 2}->qi hell rank rA rB rC a< qi hell rank rA rB rC b->qi hell rank rA rB rC b< qi hell rank rA rB rC d->(c' a b,c' b d,c' a d)∈P) :
  qb P (ell+3):=by
 let v1:Fin ell:=⟨1,by omega⟩
 let proj:Fin (ell+3)->Fin ell:=fun u=>⟨qg u.val,qh hell u.isLt⟩
 let rank':Fin (ell+3)->ℤ:=qi hell rank rA rB rC
 have h0:Function.Injective rank':=by
  intro u v huv
  dsimp only [rank',qi] at huv
  split_ifs at huv with hu2 hv2 hv3 hv4 hv2' hv3' hv4' hu3 hv2'' hv3'' hv4'' hu4 hv2''' hv3''' hv4'''
  all_goals first
   | exact Fin.ext (by omega)
   | exact absurd huv hAB
   | exact absurd huv.symm hAB
   | exact absurd huv hAC
   | exact absurd huv.symm hAC
   | exact absurd huv hBC
   | exact absurd huv.symm hBC
   | exact absurd (show rA % 10=0 by omega) hmA
   | exact absurd (show rB % 10=0 by omega) hmB
   | exact absurd (show rC % 10=0 by omega) hmC
   | (have hp:(⟨qg u.val,qh hell u.isLt⟩ : Fin ell)=⟨qg v.val,qh hell v.isLt⟩:=hinj (by omega);have hpu:qg u.val=qg v.val:=congrArg Fin.val hp;unfold qg at hpu;split_ifs at hpu <;> exact Fin.ext (by omega))
 refine ⟨rank',c',h0,?_⟩
 intro i a b d hset hab hbd
 by_cases hi:i.val< 4
 . exact hsmall i hi a b d hset hab hbd
 .
  push Not at hi
  have h3:∀ x:Fin (ell+3),x∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3)))->x.val≠2/\x.val≠3:=by
   intro x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl | rfl
   . omega
   .
    simp only [cyclicShift]
    by_cases h1:i.val+1< ell+3
    . rw [Nat.mod_eq_of_lt h1];omega
    .
     have h2:i.val+1=ell+3:=by omega
     rw [h2,Nat.mod_self];omega
   .
    simp only [cyclicShift]
    by_cases h1:i.val+2< ell+3
    . rw [Nat.mod_eq_of_lt h1];omega
    .
     have h2:(i.val+2) % (ell+3)=i.val+2-(ell+3):=by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
     rw [h2];omega
  have h4:a∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3))):=hset ▸ by simp
  have h5:b∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3))):=hset ▸ by simp
  have h6:d∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3))):=hset ▸ by simp
  have h7:=h3 a h4
  have h8:=h3 b h5
  have h9:=h3 d h6
  rw [hc'_old a b h7.1 h7.2 h8.1 h8.2,hc'_old b d h8.1 h8.2 h9.1 h9.2,hc'_old a d h7.1 h7.2 h9.1 h9.2]
  have ha:proj (cyclicShift i 1)=cyclicShift (proj i) 1:=by
   apply Fin.ext
   change qg ((i.val+1) % (ell+3))=(qg i.val+1) % ell
   by_cases hi4:i.val=4
   .
    rw [hi4,Nat.mod_eq_of_lt (by omega:4+1< ell+3)]
    have h1:qg 5=2:=by unfold qg;simp
    have h2:qg 4=1:=by unfold qg;simp
    rw [h1,h2,Nat.mod_eq_of_lt (by omega:1+1< ell)]
   .
    have hi5:5<= i.val:=by omega
    have hb:qg i.val=i.val-3:=by unfold qg;split_ifs <;> omega
    rw [hb]
    by_cases hlt:i.val+1< ell+3
    .
     rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (by omega:i.val-3+1< ell)]
     unfold qg;split_ifs <;> omega
    .
     have heq:i.val+1=ell+3:=by omega
     have heq':i.val-3+1=ell:=by omega
     rw [heq,Nat.mod_self,heq',Nat.mod_self]
     unfold qg;simp
  have hd:proj (cyclicShift i 2)=cyclicShift (proj i) 2:=by
   apply Fin.ext
   change qg ((i.val+2) % (ell+3))=(qg i.val+2) % ell
   by_cases hi4:i.val=4
   .
    rw [hi4,Nat.mod_eq_of_lt (by omega:4+2< ell+3)]
    have h1:qg 6=3:=by unfold qg;simp
    have h2:qg 4=1:=by unfold qg;simp
    rw [h1,h2,Nat.mod_eq_of_lt (by omega:1+2< ell)]
   .
    have hi5:5<= i.val:=by omega
    have hb:qg i.val=i.val-3:=by unfold qg;split_ifs <;> omega
    rw [hb]
    by_cases hlt:i.val+2< ell+3
    .
     rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (by omega:i.val-3+2< ell)]
     unfold qg;split_ifs <;> omega
    .
     by_cases heq:i.val+2=ell+3
     .
      have heq':i.val-3+2=ell:=by omega
      rw [heq,Nat.mod_self,heq',Nat.mod_self]
      unfold qg;simp
     .
      have heq':i.val+2=ell+4:=by omega
      have h1:(i.val+2) % (ell+3)=1:=by
       rw [heq',Nat.mod_eq_sub_mod (by omega),show ell+4-(ell+3)=1 by omega,Nat.mod_eq_of_lt (by omega)]
      have h2:(i.val-3+2) % ell=1:=by
       have:i.val-3+2=ell+1:=by omega
       rw [this,Nat.mod_eq_sub_mod (by omega),show ell+1-ell=1 by omega,Nat.mod_eq_of_lt (by omega)]
      rw [h1,h2]
      unfold qg;simp
  have he:({proj a,proj b,proj d} : Finset (Fin ell)) =
    {proj i,cyclicShift (proj i) 1,cyclicShift (proj i) 2}:=by
   have hf:=congrArg (Finset.image proj) hset
   simp only [Finset.image_insert,Finset.image_singleton] at hf
   rw [hf,ha,hd]
  have hg:∀ x y:Fin (ell+3),x∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3)))->y∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3)))->rank' x< rank' y->rank (proj x)< rank (proj y):=by
   intro x y hx hy hlt
   have hh:=h3 x hx
   have hj:=h3 y hy
   have hk:x≠y:=by intro h;subst h;omega
   have hl:proj x≠proj y:=by
    intro hpeq
    have h14:(x.val=1/\y.val=4)\/(x.val=4/\y.val=1):=by
     have hv:qg x.val=qg y.val:=congrArg Fin.val hpeq
     unfold qg at hv
     split_ifs at hv <;> first | exact absurd (Fin.ext (by omega)) hk | omega
    have hm:(⟨1,by omega⟩ : Fin (ell+3))∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3))):=by
     rcases h14 with ⟨hx1,_⟩ | ⟨_,hy1⟩
     . exact (show ⟨1,by omega⟩=x from Fin.ext hx1.symm) ▸ hx
     . exact (show ⟨1,by omega⟩=y from Fin.ext hy1.symm) ▸ hy
    have hn:(⟨4,by omega⟩ : Fin (ell+3))∈({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3))):=by
     rcases h14 with ⟨_,hy4⟩ | ⟨hx4,_⟩
     . exact (show ⟨4,by omega⟩=y from Fin.ext hy4.symm) ▸ hy
     . exact (show ⟨4,by omega⟩=x from Fin.ext hx4.symm) ▸ hx
    simp only [mem_insert,mem_singleton,Fin.ext_iff,cyclicShift] at hm hn
    have hi4:i.val=4:=by
     rcases hn with h | h | h
     . omega
     .
      by_cases hlt1:i.val+1< ell+3
      . rw [Nat.mod_eq_of_lt hlt1] at h;omega
      .
       have:i.val+1=ell+3:=by omega
       rw [this,Nat.mod_self] at h;omega
     .
      by_cases hlt2:i.val+2< ell+3
      . rw [Nat.mod_eq_of_lt hlt2] at h;omega
      .
       have:(i.val+2) % (ell+3)=i.val+2-(ell+3):=by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
       rw [this] at h;omega
    rcases hm with h | h | h
    . omega
    . rw [hi4,Nat.mod_eq_of_lt (by omega)] at h;omega
    . rw [hi4,Nat.mod_eq_of_lt (by omega)] at h;omega
   have ho:rank (proj x)≠rank (proj y):=fun h=>hl (hinj h)
   have hrx:rank' x=10*rank (proj x)\/rank' x=10*rank (proj x)-1:=by
    simp only [rank',qi,hh.1,hh.2,↓reduceIte]
    by_cases hx4:x.val=4
    .
     right
     have hpx:proj x=v1:=Fin.ext (by change qg x.val=1;rw [hx4];unfold qg;simp)
     rw [if_pos hx4,hrC];exact congrArg (fun t=>10*rank t-1) hpx.symm
    . left;rw [if_neg hx4]
   have hry:rank' y=10*rank (proj y)\/rank' y=10*rank (proj y)-1:=by
    simp only [rank',qi,hj.1,hj.2,↓reduceIte]
    by_cases hy4:y.val=4
    .
     right
     have hpy:proj y=v1:=Fin.ext (by change qg y.val=1;rw [hy4];unfold qg;simp)
     rw [if_pos hy4,hrC];exact congrArg (fun t=>10*rank t-1) hpy.symm
    . left;rw [if_neg hy4]
   omega
  exact hcol (proj i) (proj a) (proj b) (proj d) he
   (hg a b h4 h5 hab) (hg b d h5 h6 hbd)
lemma qk {s ell : ℕ} (hell:5<= ell)
  {P:qa s} (rank:Fin ell->ℤ) (c:Fin ell->Fin ell->Fin s)
  (hinj:Function.Injective rank)
  (hcol:∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->rank a< rank b->rank b< rank d->(c a b,c b d,c a d)∈P)
  (h01:rank ⟨0,by omega⟩< rank ⟨1,by omega⟩)
  (h12:rank ⟨1,by omega⟩< rank ⟨2,by omega⟩) :
  qb P (ell+3):=by
 let v0:Fin ell:=⟨0,by omega⟩
 let v1:Fin ell:=⟨1,by omega⟩
 let v2:Fin ell:=⟨2,by omega⟩
 let proj:Fin (ell+3)->Fin ell:=fun u=>⟨qg u.val,qh hell u.isLt⟩
 have h0:({v0,v1,v2} : Finset (Fin ell))={v0,cyclicShift v0 1,cyclicShift v0 2}:=by
  have hs1:cyclicShift v0 1=v1:=Fin.ext (by simp [cyclicShift,v0,v1,Nat.mod_eq_of_lt (by omega:1< ell)])
  have hs2:cyclicShift v0 2=v2:=Fin.ext (by simp [cyclicShift,v0,v2,Nat.mod_eq_of_lt (by omega:2< ell)])
  rw [hs1,hs2]
 have h1:∀ (i:Fin (ell+3)),i.val< 4->(cyclicShift i 1).val=i.val+1/\(cyclicShift i 2).val=i.val+2:=fun i hi=>⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
 let u0:Fin (ell+3):=⟨0,by omega⟩;let u1:Fin (ell+3):=⟨1,by omega⟩
 let u2:Fin (ell+3):=⟨2,by omega⟩;let u3:Fin (ell+3):=⟨3,by omega⟩
 let u4:Fin (ell+3):=⟨4,by omega⟩;let u5:Fin (ell+3):=⟨5,by omega⟩
 have h2:proj u0=v0:=Fin.ext (by change qg 0=0;unfold qg;simp)
 have h3:proj u1=v1:=Fin.ext (by change qg 1=1;unfold qg;simp)
 have h4:proj u4=v1:=Fin.ext (by change qg 4=1;unfold qg;simp)
 have h5:proj u5=v2:=Fin.ext (by change qg 5=2;unfold qg;simp)
 have h6:∀ (i x y z:Fin (ell+3)),i=x->cyclicShift i 1=y->cyclicShift i 2=z->({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3)))={x,y,z}:=by
  rintro i x y z rfl rfl rfl;rfl
 let x:=c v0 v1;let y:=c v1 v2;let z:=c v0 v2
 have h01':rank v0< rank v1:=h01
 have h12':rank v1< rank v2:=h12
 have h9:(x,y,z)∈P:=hcol v0 v0 v1 v2 h0 h01' h12'
 let c':Fin (ell+3)->Fin (ell+3)->Fin s:=fun u v=>if u.val=1/\v.val=2 then y
  else if u.val=0/\v.val=2 then z
  else if u.val=3/\v.val=1 then x
  else if u.val=3/\v.val=2 then z
  else if u.val=3/\v.val=4 then x
  else if u.val=4/\v.val=2 then y
  else if u.val=3/\v.val=5 then z
  else c (proj u) (proj v)
 let rA1:=10*rank v2-1;let rB1:=10*rank v1-2;let rC1:=10*rank v1-1
 have ha:qi hell rank rA1 rB1 rC1 u0=10*rank v0:=by
  dsimp only [qi];rw [if_neg (by simp [u0]),if_neg (by simp [u0]),if_neg (by simp [u0])];exact congrArg (10*rank ·) h2
 have hb:qi hell rank rA1 rB1 rC1 u1=10*rank v1:=by
  dsimp only [qi];rw [if_neg (by simp [u1]),if_neg (by simp [u1]),if_neg (by simp [u1])];exact congrArg (10*rank ·) h3
 have hc:qi hell rank rA1 rB1 rC1 u2=rA1:=by simp [qi,u2]
 have hd:qi hell rank rA1 rB1 rC1 u3=rB1:=by simp [qi,u3]
 have he:qi hell rank rA1 rB1 rC1 u4=rC1:=by simp [qi,u4]
 have hf:qi hell rank rA1 rB1 rC1 u5=10*rank v2:=by
  dsimp only [qi];rw [if_neg (by simp [u5]),if_neg (by simp [u5]),if_neg (by simp [u5])];exact congrArg (10*rank ·) h5
 refine qj hell rank c hinj hcol rA1 rB1 rC1 c' rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (fun u v _ hu3 hv2 _=>by simp [c',proj,hu3,hv2]) ?_
 intro i hi a b d hset hab hbd
 have hss:=h1 i hi
 have hg:i.val=0\/i.val=1\/i.val=2\/i.val=3:=by omega
 rcases hg with hi0 | hi1 | hi2 | hi3
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u0,u1,u2}:=hset.trans (h6 i u0 u1 u2 (Fin.ext (by simp [u0,hi0])) (Fin.ext (by simp [u1,hss.1,hi0])) (Fin.ext (by simp [u2,hss.2,hi0])))
  rcases qf hset' hab hbd (by rw [ha,hb];omega) (by rw [hb,hc];omega) with ⟨rfl,rfl,rfl⟩
  have hj:c' u0 u1=x:=by
   dsimp only [c'];rw [if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),h2,h3]
  have hk:c' u1 u2=y:=by simp [c',u1,u2]
  have hl:c' u0 u2=z:=by simp [c',u0,u2]
  rw [hj,hk,hl];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u3,u1,u2}:=by
   rw [hset,h6 i u1 u2 u3 (Fin.ext (by simp [u1,hi1])) (Fin.ext (by simp [u2,hss.1,hi1])) (Fin.ext (by simp [u3,hss.2,hi1]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hd,hb];omega) (by rw [hb,hc];omega) with ⟨rfl,rfl,rfl⟩
  have hm:c' u3 u1=x:=by simp [c',u3,u1]
  have hk:c' u1 u2=y:=by simp [c',u1,u2]
  have hn:c' u3 u2=z:=by simp [c',u3,u2]
  rw [hm,hk,hn];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u3,u4,u2}:=by
   rw [hset,h6 i u2 u3 u4 (Fin.ext (by simp [u2,hi2])) (Fin.ext (by simp [u3,hss.1,hi2])) (Fin.ext (by simp [u4,hss.2,hi2]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hd,he];omega) (by rw [he,hc];omega) with ⟨rfl,rfl,rfl⟩
  have ho:c' u3 u4=x:=by simp [c',u3,u4]
  have hp:c' u4 u2=y:=by simp [c',u4,u2]
  have hn:c' u3 u2=z:=by simp [c',u3,u2]
  rw [ho,hp,hn];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u3,u4,u5}:=hset.trans (h6 i u3 u4 u5 (Fin.ext (by simp [u3,hi3])) (Fin.ext (by simp [u4,hss.1,hi3])) (Fin.ext (by simp [u5,hss.2,hi3])))
  rcases qf hset' hab hbd (by rw [hd,he];omega) (by rw [he,hf];omega) with ⟨rfl,rfl,rfl⟩
  have ho:c' u3 u4=x:=by simp [c',u3,u4]
  have hq:c' u4 u5=y:=by
   dsimp only [c'];rw [if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),h4,h5]
  have hr:c' u3 u5=z:=by simp [c',u3,u5]
  rw [ho,hq,hr];exact h9
lemma ql {s ell : ℕ} (hell:5<= ell)
  {P:qa s} (rank:Fin ell->ℤ) (c:Fin ell->Fin ell->Fin s)
  (hinj:Function.Injective rank)
  (hcol:∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->rank a< rank b->rank b< rank d->(c a b,c b d,c a d)∈P)
  (h02:rank ⟨0,by omega⟩< rank ⟨2,by omega⟩)
  (h21:rank ⟨2,by omega⟩< rank ⟨1,by omega⟩) :
  qb P (ell+3):=by
 let v0:Fin ell:=⟨0,by omega⟩
 let v1:Fin ell:=⟨1,by omega⟩
 let v2:Fin ell:=⟨2,by omega⟩
 let proj:Fin (ell+3)->Fin ell:=fun u=>⟨qg u.val,qh hell u.isLt⟩
 have h0:({v0,v1,v2} : Finset (Fin ell))={v0,cyclicShift v0 1,cyclicShift v0 2}:=by
  have hs1:cyclicShift v0 1=v1:=Fin.ext (by simp [cyclicShift,v0,v1,Nat.mod_eq_of_lt (by omega:1< ell)])
  have hs2:cyclicShift v0 2=v2:=Fin.ext (by simp [cyclicShift,v0,v2,Nat.mod_eq_of_lt (by omega:2< ell)])
  rw [hs1,hs2]
 have h1:∀ (i:Fin (ell+3)),i.val< 4->(cyclicShift i 1).val=i.val+1/\(cyclicShift i 2).val=i.val+2:=fun i hi=>⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
 let u0:Fin (ell+3):=⟨0,by omega⟩;let u1:Fin (ell+3):=⟨1,by omega⟩
 let u2:Fin (ell+3):=⟨2,by omega⟩;let u3:Fin (ell+3):=⟨3,by omega⟩
 let u4:Fin (ell+3):=⟨4,by omega⟩;let u5:Fin (ell+3):=⟨5,by omega⟩
 have h2:proj u0=v0:=Fin.ext (by change qg 0=0;unfold qg;simp)
 have h3:proj u1=v1:=Fin.ext (by change qg 1=1;unfold qg;simp)
 have h4:proj u4=v1:=Fin.ext (by change qg 4=1;unfold qg;simp)
 have h5:proj u5=v2:=Fin.ext (by change qg 5=2;unfold qg;simp)
 have h6:∀ (i x y z:Fin (ell+3)),i=x->cyclicShift i 1=y->cyclicShift i 2=z->({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3)))={x,y,z}:=by
  rintro i x y z rfl rfl rfl;rfl
 let x:=c v0 v2;let y:=c v2 v1;let z:=c v0 v1
 have h02':rank v0< rank v2:=h02
 have h21':rank v2< rank v1:=h21
 have h9:(x,y,z)∈P:=by
  have hset':({v0,v2,v1} : Finset (Fin ell))={v0,cyclicShift v0 1,cyclicShift v0 2}:=by
   rw [<- h0];ext t;simp only [mem_insert,mem_singleton];tauto
  exact hcol v0 v0 v2 v1 hset' h02' h21'
 let c':Fin (ell+3)->Fin (ell+3)->Fin s:=fun u v=>if u.val=0/\v.val=2 then x
  else if u.val=2/\v.val=1 then y
  else if u.val=3/\v.val=2 then x
  else if u.val=3/\v.val=1 then z
  else if u.val=2/\v.val=4 then y
  else if u.val=3/\v.val=4 then z
  else if u.val=3/\v.val=5 then x
  else c (proj u) (proj v)
 let rA2:=10*rank v1-2;let rB2:=10*rank v2-1;let rC2:=10*rank v1-1
 have hb:qi hell rank rA2 rB2 rC2 u0=10*rank v0:=by
  dsimp only [qi];rw [if_neg (by simp [u0]),if_neg (by simp [u0]),if_neg (by simp [u0])];exact congrArg (10*rank ·) h2
 have hc:qi hell rank rA2 rB2 rC2 u1=10*rank v1:=by
  dsimp only [qi];rw [if_neg (by simp [u1]),if_neg (by simp [u1]),if_neg (by simp [u1])];exact congrArg (10*rank ·) h3
 have hd:qi hell rank rA2 rB2 rC2 u2=rA2:=by simp [qi,u2]
 have he:qi hell rank rA2 rB2 rC2 u3=rB2:=by simp [qi,u3]
 have hf:qi hell rank rA2 rB2 rC2 u4=rC2:=by simp [qi,u4]
 have hg:qi hell rank rA2 rB2 rC2 u5=10*rank v2:=by
  dsimp only [qi];rw [if_neg (by simp [u5]),if_neg (by simp [u5]),if_neg (by simp [u5])];exact congrArg (10*rank ·) h5
 refine qj hell rank c hinj hcol rA2 rB2 rC2 c' rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (fun u v hu2 hu3 hv2 _=>by simp [c',proj,hu2,hu3,hv2]) ?_
 intro i hi a b d hset hab hbd
 have hss:=h1 i hi
 have hh:i.val=0\/i.val=1\/i.val=2\/i.val=3:=by omega
 rcases hh with hi0 | hi1 | hi2 | hi3
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u0,u2,u1}:=by
   rw [hset,h6 i u0 u1 u2 (Fin.ext (by simp [u0,hi0])) (Fin.ext (by simp [u1,hss.1,hi0])) (Fin.ext (by simp [u2,hss.2,hi0]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hb,hd];omega) (by rw [hd,hc];omega) with ⟨rfl,rfl,rfl⟩
  have hj:c' u0 u2=x:=by simp [c',u0,u2]
  have hk:c' u2 u1=y:=by simp [c',u2,u1]
  have hl:c' u0 u1=z:=by
   dsimp only [c'];rw [if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),h2,h3]
  rw [hj,hk,hl];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u3,u2,u1}:=by
   rw [hset,h6 i u1 u2 u3 (Fin.ext (by simp [u1,hi1])) (Fin.ext (by simp [u2,hss.1,hi1])) (Fin.ext (by simp [u3,hss.2,hi1]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [he,hd];omega) (by rw [hd,hc];omega) with ⟨rfl,rfl,rfl⟩
  have hm:c' u3 u2=x:=by simp [c',u3,u2]
  have hk:c' u2 u1=y:=by simp [c',u2,u1]
  have hn:c' u3 u1=z:=by simp [c',u3,u1]
  rw [hm,hk,hn];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u3,u2,u4}:=by
   rw [hset,h6 i u2 u3 u4 (Fin.ext (by simp [u2,hi2])) (Fin.ext (by simp [u3,hss.1,hi2])) (Fin.ext (by simp [u4,hss.2,hi2]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [he,hd];omega) (by rw [hd,hf];omega) with ⟨rfl,rfl,rfl⟩
  have hm:c' u3 u2=x:=by simp [c',u3,u2]
  have ho:c' u2 u4=y:=by simp [c',u2,u4]
  have hp:c' u3 u4=z:=by simp [c',u3,u4]
  rw [hm,ho,hp];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u3,u5,u4}:=by
   rw [hset,h6 i u3 u4 u5 (Fin.ext (by simp [u3,hi3])) (Fin.ext (by simp [u4,hss.1,hi3])) (Fin.ext (by simp [u5,hss.2,hi3]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [he,hg];omega) (by rw [hg,hf];omega) with ⟨rfl,rfl,rfl⟩
  have hq:c' u3 u5=x:=by simp [c',u3,u5]
  have hr:c' u5 u4=y:=by
   dsimp only [c'];rw [if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),h4,h5]
  have hp:c' u3 u4=z:=by simp [c',u3,u4]
  rw [hq,hr,hp];exact h9
lemma qm {s ell : ℕ} (hell:5<= ell)
  {P:qa s} (rank:Fin ell->ℤ) (c:Fin ell->Fin ell->Fin s)
  (hinj:Function.Injective rank)
  (hcol:∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->rank a< rank b->rank b< rank d->(c a b,c b d,c a d)∈P)
  (h10:rank ⟨1,by omega⟩< rank ⟨0,by omega⟩)
  (h02:rank ⟨0,by omega⟩< rank ⟨2,by omega⟩) :
  qb P (ell+3):=by
 let v0:Fin ell:=⟨0,by omega⟩
 let v1:Fin ell:=⟨1,by omega⟩
 let v2:Fin ell:=⟨2,by omega⟩
 let proj:Fin (ell+3)->Fin ell:=fun u=>⟨qg u.val,qh hell u.isLt⟩
 have h0:({v0,v1,v2} : Finset (Fin ell))={v0,cyclicShift v0 1,cyclicShift v0 2}:=by
  have hs1:cyclicShift v0 1=v1:=Fin.ext (by simp [cyclicShift,v0,v1,Nat.mod_eq_of_lt (by omega:1< ell)])
  have hs2:cyclicShift v0 2=v2:=Fin.ext (by simp [cyclicShift,v0,v2,Nat.mod_eq_of_lt (by omega:2< ell)])
  rw [hs1,hs2]
 have h1:∀ (i:Fin (ell+3)),i.val< 4->(cyclicShift i 1).val=i.val+1/\(cyclicShift i 2).val=i.val+2:=fun i hi=>⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
 let u0:Fin (ell+3):=⟨0,by omega⟩;let u1:Fin (ell+3):=⟨1,by omega⟩
 let u2:Fin (ell+3):=⟨2,by omega⟩;let u3:Fin (ell+3):=⟨3,by omega⟩
 let u4:Fin (ell+3):=⟨4,by omega⟩;let u5:Fin (ell+3):=⟨5,by omega⟩
 have h2:proj u0=v0:=Fin.ext (by change qg 0=0;unfold qg;simp)
 have h3:proj u1=v1:=Fin.ext (by change qg 1=1;unfold qg;simp)
 have h4:proj u4=v1:=Fin.ext (by change qg 4=1;unfold qg;simp)
 have h5:proj u5=v2:=Fin.ext (by change qg 5=2;unfold qg;simp)
 have h6:∀ (i x y z:Fin (ell+3)),i=x->cyclicShift i 1=y->cyclicShift i 2=z->({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin (ell+3)))={x,y,z}:=by
  rintro i x y z rfl rfl rfl;rfl
 let x:=c v1 v0;let y:=c v0 v2;let z:=c v1 v2
 have h10':rank v1< rank v0:=h10
 have h02':rank v0< rank v2:=h02
 have h9:(x,y,z)∈P:=by
  have hset':({v1,v0,v2} : Finset (Fin ell))={v0,cyclicShift v0 1,cyclicShift v0 2}:=by
   rw [<- h0];ext t;simp only [mem_insert,mem_singleton];tauto
  exact hcol v0 v1 v0 v2 hset' h10' h02'
 let c':Fin (ell+3)->Fin (ell+3)->Fin s:=fun u v=>if u.val=0/\v.val=2 then y
  else if u.val=1/\v.val=2 then z
  else if u.val=1/\v.val=3 then x
  else if u.val=3/\v.val=2 then y
  else if u.val=4/\v.val=3 then x
  else if u.val=4/\v.val=2 then z
  else if u.val=3/\v.val=5 then y
  else c (proj u) (proj v)
 let rA3:=10*rank v2-1;let rB3:=10*rank v1+1;let rC3:=10*rank v1-1
 have hb:qi hell rank rA3 rB3 rC3 u0=10*rank v0:=by
  dsimp only [qi];rw [if_neg (by simp [u0]),if_neg (by simp [u0]),if_neg (by simp [u0])];exact congrArg (10*rank ·) h2
 have hc:qi hell rank rA3 rB3 rC3 u1=10*rank v1:=by
  dsimp only [qi];rw [if_neg (by simp [u1]),if_neg (by simp [u1]),if_neg (by simp [u1])];exact congrArg (10*rank ·) h3
 have hd:qi hell rank rA3 rB3 rC3 u2=rA3:=by simp [qi,u2]
 have he:qi hell rank rA3 rB3 rC3 u3=rB3:=by simp [qi,u3]
 have hf:qi hell rank rA3 rB3 rC3 u4=rC3:=by simp [qi,u4]
 have hg:qi hell rank rA3 rB3 rC3 u5=10*rank v2:=by
  dsimp only [qi];rw [if_neg (by simp [u5]),if_neg (by simp [u5]),if_neg (by simp [u5])];exact congrArg (10*rank ·) h5
 refine qj hell rank c hinj hcol rA3 rB3 rC3 c' rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (fun u v _ hu3 hv2 hv3=>by simp [c',proj,hu3,hv2,hv3]) ?_
 intro i hi a b d hset hab hbd
 have hss:=h1 i hi
 have hh:i.val=0\/i.val=1\/i.val=2\/i.val=3:=by omega
 rcases hh with hi0 | hi1 | hi2 | hi3
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u1,u0,u2}:=by
   rw [hset,h6 i u0 u1 u2 (Fin.ext (by simp [u0,hi0])) (Fin.ext (by simp [u1,hss.1,hi0])) (Fin.ext (by simp [u2,hss.2,hi0]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hc,hb];omega) (by rw [hb,hd];omega) with ⟨rfl,rfl,rfl⟩
  have hj:c' u1 u0=x:=by
   dsimp only [c'];rw [if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),if_neg (by simp [u0,u1]),h2,h3]
  have hk:c' u0 u2=y:=by simp [c',u0,u2]
  have hl:c' u1 u2=z:=by simp [c',u1,u2]
  rw [hj,hk,hl];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u1,u3,u2}:=by
   rw [hset,h6 i u1 u2 u3 (Fin.ext (by simp [u1,hi1])) (Fin.ext (by simp [u2,hss.1,hi1])) (Fin.ext (by simp [u3,hss.2,hi1]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hc,he];omega) (by rw [he,hd];omega) with ⟨rfl,rfl,rfl⟩
  have hm:c' u1 u3=x:=by simp [c',u1,u3]
  have hn:c' u3 u2=y:=by simp [c',u3,u2]
  have hl:c' u1 u2=z:=by simp [c',u1,u2]
  rw [hm,hn,hl];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u4,u3,u2}:=by
   rw [hset,h6 i u2 u3 u4 (Fin.ext (by simp [u2,hi2])) (Fin.ext (by simp [u3,hss.1,hi2])) (Fin.ext (by simp [u4,hss.2,hi2]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hf,he];omega) (by rw [he,hd];omega) with ⟨rfl,rfl,rfl⟩
  have ho:c' u4 u3=x:=by simp [c',u4,u3]
  have hn:c' u3 u2=y:=by simp [c',u3,u2]
  have hp:c' u4 u2=z:=by simp [c',u4,u2]
  rw [ho,hn,hp];exact h9
 .
  have hset':({a,b,d} : Finset (Fin (ell+3)))={u4,u3,u5}:=by
   rw [hset,h6 i u3 u4 u5 (Fin.ext (by simp [u3,hi3])) (Fin.ext (by simp [u4,hss.1,hi3])) (Fin.ext (by simp [u5,hss.2,hi3]))]
   ext t;simp only [mem_insert,mem_singleton];tauto
  rcases qf hset' hab hbd (by rw [hf,he];omega) (by rw [he,hg];omega) with ⟨rfl,rfl,rfl⟩
  have ho:c' u4 u3=x:=by simp [c',u4,u3]
  have hq:c' u3 u5=y:=by simp [c',u3,u5]
  have hr:c' u4 u5=z:=by
   dsimp only [c'];rw [if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),if_neg (by simp [u4,u5]),h4,h5]
  rw [ho,hq,hr];exact h9
lemma qn {s ell : ℕ} (hell:5<= ell)
  {P:qa s} (rank:Fin ell->ℤ) (c:Fin ell->Fin ell->Fin s)
  (hinj:Function.Injective rank)
  (hcol:∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->rank a< rank b->rank b< rank d->(c a b,c b d,c a d)∈P)
  (hdir:(rank ⟨0,by omega⟩< rank ⟨1,by omega⟩/\rank ⟨1,by omega⟩< rank ⟨2,by omega⟩)\/(rank ⟨0,by omega⟩< rank ⟨2,by omega⟩/\rank ⟨2,by omega⟩< rank ⟨1,by omega⟩)\/(rank ⟨1,by omega⟩< rank ⟨0,by omega⟩/\rank ⟨0,by omega⟩< rank ⟨2,by omega⟩)) :
  qb P (ell+3):=by
 rcases hdir with ⟨h01,h12⟩ | ⟨h02,h21⟩ | ⟨h10,h02⟩
 . exact qk hell rank c hinj hcol h01 h12
 . exact ql hell rank c hinj hcol h02 h21
 . exact qm hell rank c hinj hcol h10 h02
lemma qo {s ell : ℕ} (hell:5<= ell) {P:qa s} (h:qb P ell):qb P (ell+3):=by
 rcases h with ⟨rank,c,hinj,hcol⟩
 have h0:rank ⟨0,by omega⟩≠rank ⟨1,by omega⟩:=fun heq=>by
  have:=hinj heq;simp at this
 have h1:rank ⟨1,by omega⟩≠rank ⟨2,by omega⟩:=fun heq=>by
  have:=hinj heq;simp at this
 have h2:rank ⟨0,by omega⟩≠rank ⟨2,by omega⟩:=fun heq=>by
  have:=hinj heq;simp at this
 by_cases hdir :
   (rank ⟨0,by omega⟩< rank ⟨1,by omega⟩/\rank ⟨1,by omega⟩< rank ⟨2,by omega⟩) ∨
   (rank ⟨0,by omega⟩< rank ⟨2,by omega⟩/\rank ⟨2,by omega⟩< rank ⟨1,by omega⟩) ∨
   (rank ⟨1,by omega⟩< rank ⟨0,by omega⟩/\rank ⟨0,by omega⟩< rank ⟨2,by omega⟩)
 . exact qn hell rank c hinj hcol hdir
 .
  apply qe
  have h3:∀ i:Fin ell,∀ a b d:Fin ell,({a,b,d} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}->-rank a< -rank b->-rank b< -rank d->(c b a,c d b,c d a)∈qc P:=by
   intro i a b d hset hab hbd
   rw [qd]
   have hset':({d,b,a} : Finset (Fin ell))={i,cyclicShift i 1,cyclicShift i 2}:=by
    rw [<- hset];ext t;simp [or_comm,or_left_comm]
   exact hcol i d b a hset' (by omega) (by omega)
  have h5:Function.Injective (fun x=>-rank x):=fun x y hxy=>hinj (neg_inj.mp hxy)
  have h6 :
    (-rank ⟨0,by omega⟩< -rank ⟨1,by omega⟩/\-rank ⟨1,by omega⟩< -rank ⟨2,by omega⟩) ∨
    (-rank ⟨0,by omega⟩< -rank ⟨2,by omega⟩/\-rank ⟨2,by omega⟩< -rank ⟨1,by omega⟩) ∨
    (-rank ⟨1,by omega⟩< -rank ⟨0,by omega⟩/\-rank ⟨0,by omega⟩< -rank ⟨2,by omega⟩):=by
   omega
  exact qn hell (fun x=>-rank x) (fun x y=>c y x)
   h5 h3 h6
lemma qp {s ell : ℕ} {P:qa s} (hell:5<= ell) (hndiv : ¬ 3 ∣ ell) (h5:qb P 5) (h7:qb P 7):qb P ell:=by
 induction ell using Nat.strong_induction_on with
 | h n ih =>
  by_cases hle:n<= 7
  .
   have hn:n=5\/n=7:=by omega
   rcases hn with rfl | rfl
   . exact h5
   . exact h7
  .
   have h0:n-3+3=n:=by omega
   rw [<- h0]
   apply qo (by omega)
   apply ih (n-3) (by omega) (by omega)
   intro hd
   apply hndiv
   rcases hd with ⟨k,hk⟩
   exact ⟨k+1,by omega⟩
def qq (r : ℕ->ℕ) (u v w : ℕ) : ℕ × ℕ × ℕ :=
 let (a,b):=if r u<= r v then (u,v) else (v,u)
 if r w<= r a then (w,a,b)
 else if r w<= r b then (a,w,b)
 else (a,b,w)
lemma qr {ell : ℕ} {r : ℕ->ℕ} {u v w a b d:Fin ell} (hset:({a,b,d} : Finset (Fin ell))={u,v,w}) (hab:r a.val< r b.val) (hbd:r b.val< r d.val):(a.val,b.val,d.val)=qq r u.val v.val w.val:=by
 have h1:∀ x y z:Fin ell,({a,b,d} : Finset (Fin ell))={x,y,z}->r x.val< r y.val->r y.val< r z.val->(a.val,b.val,d.val)=(x.val,y.val,z.val):=by
  intro x y z hs hxy hyz
  have ht:=qf (r:=fun t:Fin ell=>(r t.val : ℤ)) hs
   (by exact_mod_cast hab) (by exact_mod_cast hbd)
   (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  rcases ht with ⟨rfl,rfl,rfl⟩;rfl
 have h0:({a,b,d} : Finset (Fin ell)).card=3:=by
  rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  . simp;intro h;subst h;omega
  . simp;constructor <;> (intro h;subst h;omega)
 have h2:∀ x y:Fin ell,x∈({u,v,w} : Finset (Fin ell))->y∈({u,v,w} : Finset (Fin ell))->r x.val=r y.val->x=y:=by
  intro x y hx hy hr
  have hx':x∈({a,b,d} : Finset (Fin ell)):=hset.symm ▸ hx
  have hy':y∈({a,b,d} : Finset (Fin ell)):=hset.symm ▸ hy
  simp only [mem_insert,mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> first | rfl | omega
 have h3:r u.val≠r v.val:=by
  intro hr
  have huv:u=v:=h2 u v (by simp) (by simp) hr
  subst huv
  have h4:({u,u,w} : Finset (Fin ell)).card=3:=hset ▸ h0
  have:({u,u,w} : Finset (Fin ell)).card<= 2:=by
   have:({u,u,w} : Finset (Fin ell))={u,w}:=by ext x;simp
   rw [this];exact Finset.card_le_two
  omega
 have h5:r u.val≠r w.val:=by
  intro hr
  have huw:u=w:=h2 u w (by simp) (by simp) hr
  subst huw
  have h4:({u,v,u} : Finset (Fin ell)).card=3:=hset ▸ h0
  have:({u,v,u} : Finset (Fin ell)).card<= 2:=by
   have:({u,v,u} : Finset (Fin ell))={u,v}:=by ext x;simp [or_comm]
   rw [this];exact Finset.card_le_two
  omega
 have h6:r v.val≠r w.val:=by
  intro hr
  have hvw:v=w:=h2 v w (by simp) (by simp) hr
  subst hvw
  have h4:({u,v,v} : Finset (Fin ell)).card=3:=hset ▸ h0
  have:({u,v,v} : Finset (Fin ell)).card<= 2:=by
   have:({u,v,v} : Finset (Fin ell))={u,v}:=by ext x;simp
   rw [this];exact Finset.card_le_two
  omega
 unfold qq
 by_cases huv:r u.val<= r v.val
 .
  simp only [huv,↓reduceIte]
  split_ifs
  . exact h1 w u v (by rw [hset];ext x;simp [or_comm,or_left_comm]) (by omega) (by omega)
  . exact h1 u w v (by rw [hset];ext x;simp [or_comm]) (by omega) (by omega)
  . exact h1 u v w hset (by omega) (by omega)
 .
  simp only [huv,↓reduceIte]
  split_ifs
  . exact h1 w v u (by rw [hset];ext x;simp [or_comm,or_left_comm]) (by omega) (by omega)
  . exact h1 v w u (by rw [hset];ext x;simp [or_comm,or_left_comm]) (by omega) (by omega)
  . exact h1 v u w (by rw [hset];ext x;simp [or_left_comm]) (by omega) (by omega)
def qs (ell : ℕ) (pats:List (ℕ × ℕ × ℕ)) (r:List ℕ) (mat:List (List ℕ)):Bool :=
 let rf : ℕ->ℕ:=fun i=>r.getD i 0
 let cf : ℕ->ℕ->ℕ:=fun u v=>(mat.getD u []).getD v 0
 ((List.range ell).all fun u=>(List.range ell).all fun v=>(rf u != rf v) || (u == v)) &&
 ((List.range ell).all fun i =>
  let t:=qq rf i ((i+1) % ell) ((i+2) % ell)
  pats.contains (cf t.1 t.2.1,cf t.2.1 t.2.2,cf t.1 t.2.2))
lemma qt {s ell : ℕ} {P:qa s}
  {pats:List (ℕ × ℕ × ℕ)} {r:List ℕ} {mat:List (List ℕ)}
  (hv:qs ell pats r mat=true)
  (f : ℕ->Fin s) (hf:∀ t∈pats,(f t.1,f t.2.1,f t.2.2)∈P) :
  qb P ell:=by
 simp only [qs,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at hv
 rcases hv with ⟨hinj_b,hedg_b⟩
 let rf : ℕ->ℕ:=fun i=>r.getD i 0
 let cf : ℕ->ℕ->ℕ:=fun u v=>(mat.getD u []).getD v 0
 refine ⟨fun u=>(rf u.val : ℤ),fun u v=>f (cf u.val v.val),?_,?_⟩
 .
  intro u v huv
  have hru:rf u.val=rf v.val:=Int.ofNat.inj huv
  rcases hinj_b u.val u.isLt v.val v.isLt with hne | heq
  . exact absurd hru hne
  . exact Fin.ext heq
 .
  intro i a b d hset hab hbd
  have hs:=qr (r:=rf) hset (Int.ofNat_lt.mp hab) (Int.ofNat_lt.mp hbd)
  have hm:=hedg_b i.val i.isLt
  change (cf (qq rf i.val (cyclicShift i 1).val (cyclicShift i 2).val).1
    (qq rf i.val (cyclicShift i 1).val (cyclicShift i 2).val).2.1,
   cf (qq rf i.val (cyclicShift i 1).val (cyclicShift i 2).val).2.1
    (qq rf i.val (cyclicShift i 1).val (cyclicShift i 2).val).2.2,
   cf (qq rf i.val (cyclicShift i 1).val (cyclicShift i 2).val).1
    (qq rf i.val (cyclicShift i 1).val (cyclicShift i 2).val).2.2)∈pats at hm
  rw [<- hs] at hm
  exact hf _ hm
def qu:List (ℕ × ℕ × ℕ):=[(0,0,1)]
lemma qv:qs 5 qu [0,1,2,3,4] [[0,0,1,0,1],[0,0,0,1,0],[0,0,0,0,1],[0,0,0,0,0],[0,0,0,0,0]]=true:=by decide
lemma qw:qs 7 qu [0,1,2,3,4,5,6] [[0,0,1,0,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]=true:=by decide
def qx:List (ℕ × ℕ × ℕ):=[(0,1,2),(1,0,3)]
lemma qy:qs 5 qx [0,1,2,3,4] [[0,0,2,0,2],[0,0,1,3,1],[0,0,0,0,2],[0,0,0,0,1],[0,0,0,0,0]]=true:=by decide
lemma qz:qs 7 qx [0,1,2,3,4,5,6] [[0,0,2,0,0,0,2],[0,0,1,3,0,0,1],[0,0,0,0,2,0,0],[0,0,0,0,1,3,0],[0,0,0,0,0,0,2],[0,0,0,0,0,0,1],[0,0,0,0,0,0,0]]=true:=by decide
def qA:List (ℕ × ℕ × ℕ):=[(0,1,2),(1,3,2)]
lemma qB:qs 5 qA [0,2,4,1,3] [[0,0,2,0,2],[0,0,1,0,1],[0,0,0,0,0],[0,0,2,0,1],[0,0,3,0,0]]=true:=by decide
lemma qC:qs 7 qA [0,1,3,5,2,4,6] [[0,0,2,0,0,0,2],[0,0,1,2,0,0,1],[0,0,0,3,0,0,0],[0,0,0,0,0,0,0],[0,0,1,2,0,0,2],[0,0,0,1,0,0,1],[0,0,0,0,0,0,0]]=true:=by decide
def qD:List (ℕ × ℕ × ℕ):=[(0,1,2),(2,3,1)]
lemma qE:qs 5 qD [0,2,3,1,4] [[0,0,2,0,2],[0,0,1,0,1],[0,0,0,0,3],[0,0,2,0,1],[0,0,0,0,0]]=true:=by decide
lemma qF:qs 7 qD [0,1,4,3,2,6,5] [[0,0,2,0,0,1,2],[0,0,1,2,0,0,1],[0,0,0,0,0,0,0],[0,0,3,0,0,3,0],[0,0,1,2,0,1,2],[0,0,0,0,0,0,0],[0,0,0,0,0,3,0]]=true:=by decide
def qG:List (ℕ × ℕ × ℕ):=[(0,1,3),(1,2,4),(0,2,5)]
lemma qH:qs 5 qG [0,2,4,1,3] [[0,0,5,0,3],[0,0,2,0,1],[0,0,0,0,0],[0,1,4,0,1],[0,0,2,0,0]]=true:=by decide
lemma qI:qs 7 qG [0,1,3,5,2,4,6] [[0,0,3,0,0,0,5],[0,0,1,4,0,0,2],[0,0,0,2,0,0,0],[0,0,0,0,0,0,0],[0,0,1,4,0,1,4],[0,0,0,2,0,0,2],[0,0,0,0,0,0,0]]=true:=by decide
def qJ:List (ℕ × ℕ × ℕ):=[(0,1,2),(1,2,3),(0,4,1)]
lemma qK:qs 5 qJ [0,3,2,1,4] [[0,1,0,1,3],[0,0,0,0,2],[0,4,0,0,1],[0,1,0,0,2],[0,0,0,0,0]]=true:=by decide
lemma qL:qs 7 qJ [0,1,2,4,3,6,5] [[0,0,2,0,0,3,1],[0,0,1,3,0,0,4],[0,0,0,2,0,0,0],[0,0,0,0,0,2,0],[0,0,0,1,0,3,1],[0,0,0,0,0,0,0],[0,0,0,0,0,2,0]]=true:=by decide
def qM:List (ℕ × ℕ × ℕ):=[(0,1,2),(1,2,3),(1,4,0)]
lemma qN:qs 5 qM [0,2,3,1,4] [[0,1,0,1,3],[0,0,4,0,2],[0,0,0,0,1],[0,1,0,0,2],[0,0,0,0,0]]=true:=by decide
lemma qO:qs 7 qM [0,1,2,4,3,5,6] [[0,0,2,0,0,0,2],[0,0,1,3,0,0,1],[0,0,0,2,0,0,0],[0,0,0,0,0,4,0],[0,0,0,1,0,0,2],[0,0,0,0,0,0,1],[0,0,0,0,0,0,0]]=true:=by decide
def qP:List (ℕ × ℕ × ℕ):=[(0,1,3),(4,0,1),(0,2,5),(6,0,2),(1,7,2)]
lemma qQ:qs 5 qP [0,1,2,3,4] [[0,6,2,1,2],[0,0,0,3,0],[0,0,0,1,2],[0,0,0,0,7],[0,0,0,0,0]]=true:=by decide
lemma qR:qs 7 qP [0,1,3,2,5,4,6] [[0,0,3,0,0,0,5],[0,0,1,4,0,0,2],[0,0,0,0,1,0,0],[0,0,0,0,3,0,0],[0,0,0,0,0,0,7],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]]=true:=by decide
def qS:List (ℕ × ℕ × ℕ):=[(0,1,3),(4,0,1),(0,2,5),(6,2,0),(1,7,2)]
lemma qT:qs 5 qS [0,1,2,4,3] [[0,4,1,2,1],[0,0,0,5,0],[0,0,0,2,1],[0,0,0,0,0],[0,0,0,7,0]]=true:=by decide
lemma qU:qs 7 qS [0,1,3,2,5,4,6] [[0,0,3,0,0,0,5],[0,0,1,4,0,0,2],[0,0,0,0,1,0,0],[0,0,0,0,3,0,0],[0,0,0,0,0,0,7],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]]=true:=by decide
def qV:List (ℕ × ℕ × ℕ):=[(0,1,3),(4,1,0),(0,2,5),(6,0,2),(1,7,2)]
lemma qW:qs 5 qV [0,1,2,3,4] [[0,6,2,1,2],[0,0,0,3,0],[0,0,0,1,2],[0,0,0,0,7],[0,0,0,0,0]]=true:=by decide
lemma qX:qs 7 qV [0,1,3,2,5,4,6] [[0,0,5,0,0,0,5],[0,0,2,6,0,0,2],[0,0,0,0,1,0,0],[0,0,0,0,3,0,0],[0,0,0,0,0,0,7],[0,0,0,0,1,0,2],[0,0,0,0,0,0,0]]=true:=by decide
def qY:List (ℕ × ℕ × ℕ):=[(0,1,3),(4,1,0),(0,2,5),(6,2,0),(1,7,2)]
lemma qZ:qs 5 qY [0,1,3,4,2] [[0,4,0,5,0],[0,0,1,2,1],[0,0,0,7,0],[0,0,0,0,0],[0,0,1,2,0]]=true:=by decide
lemma q2:qs 7 qY [0,2,1,5,4,3,6] [[0,0,4,0,0,0,5],[0,0,0,7,0,0,2],[0,1,0,2,1,0,0],[0,0,0,0,0,0,0],[0,0,0,7,0,0,7],[0,0,0,2,1,0,2],[0,0,0,0,0,0,0]]=true:=by decide
def q3 {s : ℕ} (P:qa s) (pats:List (ℕ × ℕ × ℕ)):Prop:=∃ f : ℕ->Fin s,∀ t∈pats,(f t.1,f t.2.1,f t.2.2)∈P
lemma q4 {s : ℕ} {P:qa s}
  {pats:List (ℕ × ℕ × ℕ)}
  (h5:∀ f : ℕ->Fin s,(∀ t∈pats,(f t.1,f t.2.1,f t.2.2)∈P)->qb P 5)
  (h7:∀ f : ℕ->Fin s,(∀ t∈pats,(f t.1,f t.2.1,f t.2.2)∈P)->qb P 7)
  (hno : ¬ (qb P 5/\qb P 7)) :
  ¬ q3 P pats:=by
 rintro ⟨f,hf⟩
 exact hno ⟨h5 f hf,h7 f hf⟩
lemma q5 {s : ℕ} {P:qa s} (hno : ¬ (qb P 5/\qb P 7)):(∀ a c:Fin s,(a,a,c) ∉ P)/\(∀ a b c d:Fin s,(a,b,c)∈P->(b,a,d) ∉ P)/\(∀ a b c d:Fin s,(a,b,c)∈P->(b,d,c) ∉ P)/\(∀ a b c d:Fin s,(a,b,c)∈P->(c,d,b) ∉ P)/\(∀ a b c d e f:Fin s,(a,b,d)∈P->(b,c,e)∈P->(a,c,f) ∉ P)/\(∀ a b c d e:Fin s,(a,b,c)∈P->(b,c,d)∈P->(a,e,b) ∉ P/\(b,e,a) ∉ P)/\(∀ a b c d e f g h:Fin s,(a,b,d)∈P->((e,a,b)∈P\/(e,b,a)∈P)->(a,c,f)∈P->((g,a,c)∈P\/(g,c,a)∈P)->(b,h,c) ∉ P):=by
 have hR0 : ¬ q3 P qu:=q4 (fun f hf=>qt qv f hf)
   (fun f hf=>qt qw f hf) hno
 have hR1 : ¬ q3 P qx:=q4 (fun f hf=>qt qy f hf)
   (fun f hf=>qt qz f hf) hno
 have hR2 : ¬ q3 P qA:=q4 (fun f hf=>qt qB f hf)
   (fun f hf=>qt qC f hf) hno
 have hR3 : ¬ q3 P qD:=q4 (fun f hf=>qt qE f hf)
   (fun f hf=>qt qF f hf) hno
 have hR4 : ¬ q3 P qG:=q4 (fun f hf=>qt qH f hf)
   (fun f hf=>qt qI f hf) hno
 have h0 : ¬ q3 P qJ:=q4 (fun f hf=>qt qK f hf)
   (fun f hf=>qt qL f hf) hno
 have h6 : ¬ q3 P qM:=q4 (fun f hf=>qt qN f hf)
   (fun f hf=>qt qO f hf) hno
 have h7 : ¬ q3 P qP:=q4 (fun f hf=>qt qQ f hf)
   (fun f hf=>qt qR f hf) hno
 have h8 : ¬ q3 P qS:=q4 (fun f hf=>qt qT f hf)
   (fun f hf=>qt qU f hf) hno
 have h9 : ¬ q3 P qV:=q4 (fun f hf=>qt qW f hf)
   (fun f hf=>qt qX f hf) hno
 have ha : ¬ q3 P qY:=q4 (fun f hf=>qt qZ f hf)
   (fun f hf=>qt q2 f hf) hno
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 .
  intro a c h1
  apply hR0
  refine ⟨fun i=>[a,c].getD i a,?_⟩
  intro t ht;simp only [qu,List.mem_singleton] at ht;subst ht;exact h1
 .
  intro a b c d h1 h2
  apply hR1
  refine ⟨fun i=>[a,b,c,d].getD i a,?_⟩
  intro t ht;simp only [qx,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> assumption
 .
  intro a b c d h1 h2
  apply hR2
  refine ⟨fun i=>[a,b,c,d].getD i a,?_⟩
  intro t ht;simp only [qA,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> assumption
 .
  intro a b c d h1 h2
  apply hR3
  refine ⟨fun i=>[a,b,c,d].getD i a,?_⟩
  intro t ht;simp only [qD,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> assumption
 .
  intro a b c d e f h1 h2 h3
  apply hR4
  refine ⟨fun i=>[a,b,c,d,e,f].getD i a,?_⟩
  intro t ht;simp only [qG,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption
 .
  intro a b c d e h1 h2
  constructor
  .
   intro h3
   apply h0
   refine ⟨fun i=>[a,b,c,d,e].getD i a,?_⟩
   intro t ht;simp only [qJ,List.mem_cons,List.not_mem_nil,or_false] at ht
   rcases ht with rfl | rfl | rfl <;> assumption
  .
   intro h3
   apply h6
   refine ⟨fun i=>[a,b,c,d,e].getD i a,?_⟩
   intro t ht;simp only [qM,List.mem_cons,List.not_mem_nil,or_false] at ht
   rcases ht with rfl | rfl | rfl <;> assumption
 .
  intro a b c d e f g h h1 h2 h3 h4 h5
  rcases h2 with h2a | h2b <;> rcases h4 with h4a | h4b
  .
   apply h7
   refine ⟨fun i=>[a,b,c,d,e,f,g,h].getD i a,?_⟩
   intro t ht;simp only [qP,List.mem_cons,List.not_mem_nil,or_false] at ht
   rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  .
   apply h8
   refine ⟨fun i=>[a,b,c,d,e,f,g,h].getD i a,?_⟩
   intro t ht;simp only [qS,List.mem_cons,List.not_mem_nil,or_false] at ht
   rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  .
   apply h9
   refine ⟨fun i=>[a,b,c,d,e,f,g,h].getD i a,?_⟩
   intro t ht;simp only [qV,List.mem_cons,List.not_mem_nil,or_false] at ht
   rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  .
   apply ha
   refine ⟨fun i=>[a,b,c,d,e,f,g,h].getD i a,?_⟩
   intro t ht;simp only [qY,List.mem_cons,List.not_mem_nil,or_false] at ht
   rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
def q6 {s : ℕ} (P:qa s) (w:Fin s->O):O:=∑ t∈P,w t.1*w t.2.1*w t.2.2
def q7 (s : ℕ):Set (Fin s->O) :=
 {w | (∀ x,0<= w x)/\∑ x,w x=1}
lemma q8 (s : ℕ):IsCompact (q7 s):=by
 have h0:IsCompact (Set.univ.pi (fun _:Fin s=>Set.Icc (0:O) 1)):=isCompact_univ_pi (fun _=>isCompact_Icc)
 refine h0.of_isClosed_subset ?_ ?_
 .
  have h1:IsClosed {w:Fin s->O | ∀ x,0<= w x}:=by
   have:{w:Fin s->O | ∀ x,0<= w x}=⋂ x:Fin s,{w | 0<= w x}:=by
    ext w;simp
   rw [this]
   exact isClosed_iInter fun x=>isClosed_le continuous_const (continuous_apply x)
  have h2:IsClosed {w:Fin s->O | ∑ x,w x=1}:=isClosed_eq (continuous_finsetSum _ fun x _=>continuous_apply x) continuous_const
  exact h1.inter h2
 .
  intro w hw x _
  refine ⟨hw.1 x,?_⟩
  have hle:w x<= ∑ y:Fin s,w y:=single_le_sum (fun y _=>hw.1 y) (mem_univ x)
  linarith [hw.2]
lemma q9 {s : ℕ} (hs:0< s) (P:qa s):∃ w∈q7 s,(∀ v∈q7 s,q6 P v<= q6 P w)/\∀ v∈q7 s,(∀ u∈q7 s,q6 P u<= q6 P v)->(univ.filter fun x=>0< w x).card<= (univ.filter fun x=>0< v x).card:=by
 classical
 have hne:(q7 s).Nonempty:=by
  refine ⟨fun _=>(1:O)/(s:O),fun _=>by positivity,?_⟩
  simp [sum_const,card_univ]
  have hs0:(s:O)≠0:=Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hs)
  field_simp
 have h0:Continuous (q6 P):=continuous_finsetSum _ fun t _=>((continuous_apply t.1).mul (continuous_apply t.2.1)).mul (continuous_apply t.2.2)
 rcases (q8 s).exists_isMaxOn hne h0.continuousOn with ⟨w0,hw0,hmax0⟩
 have hex:∃ k : ℕ,∃ w∈q7 s,(∀ v∈q7 s,q6 P v<= q6 P w)/\(univ.filter fun x=>0< w x).card=k:=⟨_,w0,hw0,fun v hv=>hmax0 hv,rfl⟩
 let kmin:=Nat.find hex
 rcases Nat.find_spec hex with ⟨w,hw,hmax,hcard⟩
 refine ⟨w,hw,hmax,fun v hv hvmax=>?_⟩
 rw [hcard]
 exact Nat.find_min' hex ⟨v,hv,hvmax,rfl⟩
lemma xa {s : ℕ} {P:qa s} (hno0:∀ a c:Fin s,(a,a,c) ∉ P)
  {w:Fin s->O} (hw:w∈q7 s)
  (hmax:∀ v∈q7 s,q6 P v<= q6 P w)
  (hmin:∀ v∈q7 s,(∀ u∈q7 s,q6 P u<= q6 P v)->(univ.filter fun x=>0< w x).card<= (univ.filter fun x=>0< v x).card) :
  ∀ x y:Fin s,0< w x->0< w y->x≠y->∃ t∈P,0< w t.1/\0< w t.2.1/\0< w t.2.2/\(t.1=x\/t.2.1=x\/t.2.2=x)/\(t.1=y\/t.2.1=y\/t.2.2=y):=by
 classical
 intro x y hwx hwy hxy
 by_contra hnone
 push Not at hnone
 let p:=w x
 let q:=w y
 let wL:Fin s->O:=fun z=>if z=x then 0 else if z=y then p+q else w z
 let wR:Fin s->O:=fun z=>if z=x then p+q else if z=y then 0 else w z
 have h0:wL∈q7 s:=by
  refine ⟨fun z=>?_,?_⟩
  . simp only [wL];split_ifs <;> linarith [hw.1 z]
  .
   have h2:∑ z:Fin s,wL z=∑ z:Fin s,w z:=by
    have h1:∀ z:Fin s,wL z=w z+(if z=x then -p else 0)+(if z=y then p else 0):=by
     intro z
     by_cases hzx:z=x
     . subst hzx;simp [wL,p,hxy]
     .
      by_cases hzy:z=y
      . subst hzy;simp [wL,p,q,hzx];ring
      . simp [wL,hzx,hzy]
    simp only [h1,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    ring
   rw [h2,hw.2]
 have h3:wR∈q7 s:=by
  refine ⟨fun z=>?_,?_⟩
  . simp only [wR];split_ifs <;> linarith [hw.1 z]
  .
   have h2:∑ z:Fin s,wR z=∑ z:Fin s,w z:=by
    have h1:∀ z:Fin s,wR z=w z+(if z=x then q else 0)+(if z=y then -q else 0):=by
     intro z
     by_cases hzx:z=x
     . subst hzx;simp [wR,p,q,hxy]
     .
      by_cases hzy:z=y
      . subst hzy;simp [wR,q,hzx]
      . simp [wR,hzx,hzy]
    simp only [h1,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    ring
   rw [h2,hw.2]
 have h4:(univ.filter fun z=>0< wL z).card <
   (univ.filter fun z=>0< w z).card:=by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz=>?_,fun heq=>?_⟩
  .
   simp only [mem_filter,mem_univ,true_and,wL] at hz ⊢
   by_cases hzx:z=x
   . rw [if_pos hzx] at hz;linarith
   .
    by_cases hzy:z=y
    . subst hzy;exact hwy
    . rw [if_neg hzx,if_neg hzy] at hz;exact hz
  .
   have h5:x∈univ.filter (fun z=>0< wL z):=by
    rw [heq];simp [hwx]
   simp [wL] at h5
 have h6:(univ.filter fun z=>0< wR z).card <
   (univ.filter fun z=>0< w z).card:=by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz=>?_,fun heq=>?_⟩
  .
   simp only [mem_filter,mem_univ,true_and,wR] at hz ⊢
   by_cases hzx:z=x
   . subst hzx;exact hwx
   .
    by_cases hzy:z=y
    . rw [if_neg hzx,if_pos hzy] at hz;linarith
    . rw [if_neg hzx,if_neg hzy] at hz;exact hz
  .
   have h7:y∈univ.filter (fun z=>0< wR z):=by
    rw [heq];simp [hwy]
   simp [wR,hxy.symm] at h7
 have h8:q6 P wL< q6 P w:=by
  by_contra hge;push Not at hge
  have h9:∀ u∈q7 s,q6 P u<= q6 P wL:=fun u hu=>(hmax u hu).trans hge
  exact absurd (hmin wL h0 h9) (not_le.mpr h4)
 have ha:q6 P wR< q6 P w:=by
  by_contra hge;push Not at hge
  have hb:∀ u∈q7 s,q6 P u<= q6 P wR:=fun u hu=>(hmax u hu).trans hge
  exact absurd (hmin wR h3 hb) (not_le.mpr h6)
 have hc:∀ t∈P,(p+q)*(w t.1*w t.2.1*w t.2.2)<= q*(wL t.1*wL t.2.1*wL t.2.2)+p*(wR t.1*wR t.2.1*wR t.2.2):=by
  intro ⟨a,b,c⟩ ht
  have hab:a≠b:=fun h=>hno0 a c (h ▸ ht)
  by_cases hpos:0< w a/\0< w b/\0< w c
  .
   have hd:=hnone (a,b,c) ht hpos.1 hpos.2.1 hpos.2.2
   by_cases hax:a=x
   .
    subst a
    have hbx:b≠x:=hab.symm
    have hby:b≠y:=(hd (Or.inl rfl)).2.1
    have hcy:c≠y:=(hd (Or.inl rfl)).2.2
    by_cases hcx:c=x
    .
     subst c
     simp only [wL,wR,↓reduceIte,hbx,hby]
     have:0<= p*q*(p+q)*w b:=mul_nonneg (mul_nonneg (mul_nonneg hwx.le hwy.le) (add_nonneg hwx.le hwy.le)) (hw.1 b)
     nlinarith [show w x=p from rfl]
    .
     simp only [wL,wR,↓reduceIte,hbx,hby,hcx,hcy]
     have:w x=p:=rfl
     linarith [show (p+q)*(p*w b*w c)=q*(0*w b*w c)+p*((p+q)*w b*w c) by ring]
   .
    by_cases hay:a=y
    .
     subst a
     have hby:b≠y:=hab.symm
     have hbx:b≠x:=fun h=>(hd (Or.inr (Or.inl h))).1 rfl
     have hcx:c≠x:=fun h=>(hd (Or.inr (Or.inr h))).1 rfl
     by_cases hcy:c=y
     .
      subst c
      simp only [wL,wR,↓reduceIte,hxy.symm,hbx,hby]
      have:0<= p*q*(p+q)*w b:=mul_nonneg (mul_nonneg (mul_nonneg hwx.le hwy.le) (add_nonneg hwx.le hwy.le)) (hw.1 b)
      nlinarith [show w y=q from rfl]
     .
      simp only [wL,wR,↓reduceIte,hxy.symm,hbx,hby,hcx,hcy]
      have:w y=q:=rfl
      linarith [show (p+q)*(q*w b*w c)=q*((p+q)*w b*w c)+p*(0*w b*w c) by ring]
    .
     by_cases hbx:b=x
     .
      subst b
      have hcy:c≠y:=(hd (Or.inr (Or.inl rfl))).2.2
      by_cases hcx:c=x
      .
       subst c
       simp only [wL,wR,↓reduceIte,hax,hay]
       have:0<= p*q*(p+q)*w a:=mul_nonneg (mul_nonneg (mul_nonneg hwx.le hwy.le) (add_nonneg hwx.le hwy.le)) (hw.1 a)
       nlinarith [show w x=p from rfl]
      .
       simp only [wL,wR,↓reduceIte,hax,hay,hcx,hcy]
       have:w x=p:=rfl
       linarith [show (p+q)*(w a*p*w c)=q*(w a*0*w c)+p*(w a*(p+q)*w c) by ring]
     .
      by_cases hby:b=y
      .
       subst b
       have hcx:c≠x:=fun h=>(hd (Or.inr (Or.inr h))).2.1 rfl
       by_cases hcy:c=y
       .
        subst c
        simp only [wL,wR,↓reduceIte,hax,hay,hxy.symm]
        have:0<= p*q*(p+q)*w a:=mul_nonneg (mul_nonneg (mul_nonneg hwx.le hwy.le) (add_nonneg hwx.le hwy.le)) (hw.1 a)
        nlinarith [show w y=q from rfl]
       .
        simp only [wL,wR,↓reduceIte,hax,hay,hxy.symm,hcx,hcy]
        have:w y=q:=rfl
        linarith [show (p+q)*(w a*q*w c)=q*(w a*(p+q)*w c)+p*(w a*0*w c) by ring]
      .
       by_cases hcx:c=x
       .
        subst c
        simp only [wL,wR,↓reduceIte,hax,hay,hbx,hby]
        have:w x=p:=rfl
        linarith [show (p+q)*(w a*w b*p)=q*(w a*w b*0)+p*(w a*w b*(p+q)) by ring]
       .
        by_cases hcy:c=y
        .
         subst c
         simp only [wL,wR,↓reduceIte,hax,hay,hbx,hby,hxy.symm]
         have:w y=q:=rfl
         linarith [show (p+q)*(w a*w b*q)=q*(w a*w b*(p+q))+p*(w a*w b*0) by ring]
        .
         simp only [wL,wR,hax,hay,hbx,hby,hcx,hcy,↓reduceIte]
         linarith [show (p+q)*(w a*w b*w c)=q*(w a*w b*w c)+p*(w a*w b*w c) by ring]
  ·
   have he:w a=0\/w b=0\/w c=0:=by
    rcases eq_or_lt_of_le (hw.1 a) with h | h
    . exact Or.inl h.symm
    .
     rcases eq_or_lt_of_le (hw.1 b) with h' | h'
     . exact Or.inr (Or.inl h'.symm)
     .
      rcases eq_or_lt_of_le (hw.1 c) with h'' | h''
      . exact Or.inr (Or.inr h''.symm)
      . exact absurd ⟨h,h',h''⟩ hpos
   rcases he with hz | hz | hz
   .
    have hax:a≠x:=fun h=>by subst h;linarith
    have hay:a≠y:=fun h=>by subst h;linarith
    simp [wL,wR,hax,hay,hz]
   .
    have hbx:b≠x:=fun h=>by subst h;linarith
    have hby:b≠y:=fun h=>by subst h;linarith
    simp [wL,wR,hbx,hby,hz]
   .
    have hcx:c≠x:=fun h=>by subst h;linarith
    have hcy:c≠y:=fun h=>by subst h;linarith
    simp [wL,wR,hcx,hcy,hz]
 have h2:(p+q)*q6 P w<= q*q6 P wL+p*q6 P wR:=by
  simp only [q6,mul_sum,<- sum_add_distrib]
  exact sum_le_sum hc
 nlinarith
def xb (t : ℕ) : ℕ :=
 match t with
 | 0=>3 | 1=>4 | 2=>5 | 3=>0 | 4=>1 | 5=>2 | 6=>6 | 7=>7 | _=>8
def xc (t : ℕ) : ℤ :=
 match t with
 | 0=>1 | 1=>1 | 2=>4 | 3=>-1 | 7=>-2 | _=>0
def xd (t : ℕ) : ℤ :=
 match t with
 | 0=>-1 | 3=>1 | 4=>4 | 5=>1 | 8=>-2 | _=>0
def xe (t : ℕ):Bool:=t == 0 || t == 1 || t == 2
def xf (t : ℕ):Bool:=t == 1 || t == 4 || t == 7
def xg (t : ℕ):Bool:=t == 2 || t == 5 || t == 8
def xh (tab tbc tac : ℕ):Bool:=xe tab && xf tac && xg tbc && !(xe tbc && xf tab) && !(xe (xb tac) && xg tab)
def xi (txy tyz txz : ℕ):Bool:=!(xe txy && xe tyz && xe txz) && !(txy == 2 && txz == 2 && xf tyz) && !(txy == 4 && txz == 4 && xg tyz)
def xj (tab tbc tac : ℕ):Bool :=
 let tba:=xb tab
 let tcb:=xb tbc
 let tca:=xb tac
 xi tab tbc tac &&
 xi tac tcb tab &&
 xi tba tac tbc &&
 xi tbc tca tba &&
 xi tca tab tcb &&
 xi tcb tba tca
def xk (tab tbc tac : ℕ) : ℤ :=
 let tba:=xb tab
 let tcb:=xb tbc
 let tca:=xb tac
 let pcnt : ℤ:=(if xh tab tbc tac then 1 else 0)+(if xh tac tcb tab then 1 else 0)+(if xh tba tac tbc then 1 else 0)+(if xh tbc tca tba then 1 else 0)+(if xh tca tab tcb then 1 else 0)+(if xh tcb tba tca then 1 else 0)
 let sos : ℤ:=2*(xc tab*xc tac+xd tab*xd tac)+2*(xc tba*xc tbc+xd tba*xd tbc)+2*(xc tca*xc tcb+xd tca*xd tcb)
 27*pcnt-24+sos
def xl (t1 t2 : ℕ) : ℤ:=if (t1 == 5 && t2 == 1) || (t1 == 1 && t2 == 5) then 1 else 0
def xm (tab tbc tac : ℕ) : ℤ:=xl tab tac+xl (xb tab) tbc+xl (xb tac) (xb tbc)
def xn:List ℕ:=[0,1,2,3,4,5,7,8]
def xo (tab : ℕ):Bool:=xn.all fun tbc=>xn.all fun tac=>!(xj tab tbc tac) ||
   decide (xk tab tbc tac+13*xm tab tbc tac<= 0)
lemma xp:xo 0=true:=by decide
lemma xq:xo 1=true:=by decide
lemma xr:xo 2=true:=by decide
lemma xs:xo 3=true:=by decide
lemma xt:xo 4=true:=by decide
lemma xu:xo 5=true:=by decide
lemma xw:xo 7=true:=by decide
lemma xx:xo 8=true:=by decide
lemma xy {t : ℕ} (ht:t< 9) (h6:t≠6):t∈xn:=by
 simp only [xn,List.mem_cons,List.not_mem_nil,or_false];omega
lemma xz:∀ tab tbc tac : ℕ,tab< 9->tbc< 9->tac< 9->tab≠6->tbc≠6->tac≠6->xj tab tbc tac=true->xk tab tbc tac+13*xm tab tbc tac<= 0:=by
 intro tab tbc tac h1 h2 h3 h1n h2n h3n hall
 have h0:xo tab=true:=by
  have:tab=0\/tab=1\/tab=2\/tab=3\/tab=4\/tab=5\/tab=7\/tab=8:=by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  . exact xp
  . exact xq
  . exact xr
  . exact xs
  . exact xt
  . exact xu
  . exact xw
  . exact xx
 simp only [xo,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
  decide_eq_true_eq] at h0
 rcases h0 tbc (xy h2 h2n) tac (xy h3 h3n) with hbad | hle
 . rw [hall] at hbad;exact absurd hbad (by decide)
 . exact hle
def xA (da tab : ℕ) : ℤ :=
 let tba:=xb tab
 let pcnt : ℤ:=(if xe tab && da == 7 && xg tba then 1 else 0)+(if xe tba && xf tba && da == 8 then 1 else 0)
 27*pcnt-12+2*(xc da*xc tab+xd da*xd tab)+(xc tba*xc tba+xd tba*xd tba)
lemma xB:∀ da tab : ℕ,(da=7\/da=8)->tab< 9->tab≠6->¬ (xb tab=2/\da=7)->¬ (xb tab=4/\da=8)->xA da tab<= 0:=by
 have h0:([7,8].all fun da=>xn.all fun tab=>(xb tab == 2 && da == 7) ||
    (xb tab == 4 && da == 8) ||
    decide (xA da tab<= 0))=true:=by decide
 simp only [List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
  decide_eq_true_eq] at h0
 intro da tab hda ht ht6 hno1 hno2
 have hda':da∈[7,8]:=by simp [hda]
 rcases h0 da hda' tab (xy ht ht6) with (h1 | h2) | hle
 . exact absurd h1 hno1
 . exact absurd h2 hno2
 . exact hle
lemma xC:∀ (t2 tyv : ℕ),t2< 3->tyv< 9->tyv≠6->-12+2*(-(t2 : ℤ)*xc tyv+-(2-(t2 : ℤ))*xd tyv)+(xc (xb tyv)*xc (xb tyv)+xd (xb tyv)*xd (xb tyv))<= if tyv == 5 then 2*(t2 : ℤ) else if tyv == 1 then 2*(2-(t2 : ℤ)) else 0:=by
 have h0:([(0 : ℕ),1,2].all fun t2=>xn.all fun tyv =>
    decide (-12+2*(-(t2 : ℤ)*xc tyv+-(2-(t2 : ℤ))*xd tyv)+(xc (xb tyv)*xc (xb tyv)+xd (xb tyv)*xd (xb tyv))<= if tyv == 5 then 2*(t2 : ℤ)
     else if tyv == 1 then 2*(2-(t2 : ℤ))
     else 0))=true:=by decide
 simp only [List.all_eq_true,decide_eq_true_eq] at h0
 intro t2 tyv ht2 htyv htyv6
 have ht2':t2∈[(0 : ℕ),1,2]:=by simp;omega
 exact h0 t2 ht2' tyv (xy htyv htyv6)
noncomputable def xD (w p q:O):O:=if q<= p then (if 4*w<= 13*p then 0 else (1/2:O)) else (if 4*w<= 13*q then 1 else (1/2:O))
lemma xE {w p q:O} (hw:0<= w) (hp:0<= p) (hq:0<= q) : -8*xD w p q*(1-xD w p q)*w ^ 2+4*xD w p q*w*p+4*(1-xD w p q)*w*q-13*p*q<= 0:=by
 unfold xD
 split_ifs with h1 h2 h3
 . nlinarith
 . push Not at h2;nlinarith
 . nlinarith
 . push Not at h1 h3;nlinarith
lemma xF {α : Type*} [DecidableEq α] (S:Finset α) (w : α->O) (termG : α->α->α->O):∑ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*termG a b c=(∑ a∈S,w a ^ 3*termG a a a)+(∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*(termG a a b+termG a b a+termG b a a))+(∑ a∈S,∑ b∈S.erase a,∑ c∈(S.erase a).erase b,w a*w b*w c*termG a b c):=by
 have h0:∀ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*termG a b c=w a ^ 3*termG a a a+(∑ c∈S.erase a,w a ^ 2*w c*termG a a c)+(∑ b∈S.erase a,w a ^ 2*w b*termG a b a)+(∑ b∈S.erase a,w a*w b ^ 2*termG a b b)+(∑ b∈S.erase a,∑ c∈(S.erase a).erase b,w a*w b*w c*termG a b c):=by
  intro a ha
  rw [<- Finset.add_sum_erase _ _ ha]
  rw [<- Finset.add_sum_erase _ _ ha]
  have h1:∀ b∈S.erase a,∑ c∈S,w a*w b*w c*termG a b c=w a ^ 2*w b*termG a b a+w a*w b ^ 2*termG a b b+∑ c∈(S.erase a).erase b,w a*w b*w c*termG a b c:=by
   intro b hb
   rw [<- Finset.add_sum_erase _ _ ha]
   rw [<- Finset.add_sum_erase _ _ hb]
   ring
  rw [sum_congr rfl h1,sum_add_distrib,sum_add_distrib]
  have h2:w a*w a*w a*termG a a a=w a ^ 3*termG a a a:=by ring
  have h3:∑ c∈S.erase a,w a*w a*w c*termG a a c=∑ c∈S.erase a,w a ^ 2*w c*termG a a c:=sum_congr rfl fun c _=>by ring
  rw [h2,h3];ring
 rw [sum_congr rfl h0]
 simp_rw [sum_add_distrib]
 have h4:(∑ a∈S,∑ b∈S.erase a,w a*w b ^ 2*termG a b b)=∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*termG b a a:=by
  have h5:(∑ a∈S,∑ b∈S.erase a,w a*w b ^ 2*termG a b b)=∑ a∈S,∑ b∈S,if b≠a then w a*w b ^ 2*termG a b b else 0:=by
   refine sum_congr rfl fun a _=>?_
   rw [<- sum_filter,Finset.filter_ne']
  have h6:(∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*termG b a a)=∑ a∈S,∑ b∈S,if b≠a then w a ^ 2*w b*termG b a a else 0:=by
   refine sum_congr rfl fun a _=>?_
   rw [<- sum_filter,Finset.filter_ne']
  rw [h5,h6,sum_comm]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  by_cases hab:a=b
  . subst hab;simp
  . rw [if_pos (Ne.symm hab),if_pos hab];ring
 rw [h4]
 have h7:(∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*termG a a b)+(∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*termG a b a)+(∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*termG b a a)=∑ a∈S,∑ b∈S.erase a,w a ^ 2*w b*(termG a a b+termG a b a+termG b a a):=by
  simp_rw [<- sum_add_distrib]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
 linarith
lemma xG {s : ℕ} (S:Finset (Fin s)) (P:qa s) (w:Fin s->O) (hw0:∀ x,0<= w x) (ptype:Fin s->Fin s->ℕ) (hptype_lt:∀ u v,ptype u v< 9) (hptype_flip:∀ u v,ptype v u=xb (ptype u v)) (hptype_diag:∀ u,ptype u u=6\/ptype u u=7\/ptype u u=8) (hptype_ne6:∀ u∈S,∀ v∈S,u≠v->ptype u v≠6) (hmem_imp_allowed:∀ a∈S,∀ b∈S,∀ c∈S,(a,b,c)∈P->xh (ptype a b) (ptype b c) (ptype a c)=true) (hallow_triple:∀ a b c:Fin s,xj (ptype a b) (ptype b c) (ptype a c)=true) (u1Val u2Val:Fin s->Fin s->O) (hu1_ne6:∀ x y:Fin s,ptype x y≠6->u1Val x y=(xc (ptype x y):O)) (hu2_ne6:∀ x y:Fin s,ptype x y≠6->u2Val x y=(xd (ptype x y):O)) :
  let termG:Fin s->Fin s->Fin s->O:=fun a b c=>(if (a,b,c)∈P then (27:O) else 0)-4+u1Val a b*u1Val a c+u2Val a b*u2Val a c
  let pVal:Fin s->O:=fun y=>∑ x∈S,if ptype y x=5 then w x else 0
  let qVal:Fin s->O:=fun y=>∑ z∈S,if ptype y z=1 then w z else 0
  ∑ a∈S,∑ b∈S.erase a,∑ c∈(S.erase a).erase b,w a*w b*w c*termG a b c<= -13*∑ y∈S,w y*pVal y*qVal y:=by
 intro termG pVal qVal
 let D3:Finset (Fin s × Fin s × Fin s):=(S ×ˢ (S ×ˢ S)).filter (fun t=>t.1≠t.2.1/\t.2.1≠t.2.2/\t.1≠t.2.2)
 have h0:∀ f:Fin s->Fin s->Fin s->O,∑ a∈S,∑ b∈S.erase a,∑ c∈(S.erase a).erase b,f a b c=∑ t∈D3,f t.1 t.2.1 t.2.2:=by
  intro f
  have h1:∑ t∈D3,f t.1 t.2.1 t.2.2=∑ a∈S,∑ b∈S,∑ c∈S,if a≠b/\b≠c/\a≠c then f a b c else 0:=by
   rw [sum_filter,sum_product]
   refine sum_congr rfl fun a _=>?_
   rw [sum_product]
  rw [h1]
  refine sum_congr rfl fun a _=>?_
  rw [<- Finset.filter_ne' S a,sum_filter]
  refine sum_congr rfl fun b _=>?_
  by_cases hba:b≠a
  .
   rw [if_pos hba,<- Finset.filter_ne' _ b,Finset.filter_filter,sum_filter]
   refine sum_congr rfl fun c _=>?_
   by_cases hca:c=a
   . subst c;simp
   .
    by_cases hcb:c=b
    . subst c;simp
    . simp [hba.symm,hca,Ne.symm hca,hcb,Ne.symm hcb]
  .
   push Not at hba;subst hba
   rw [if_neg (by simp)]
   symm;exact sum_eq_zero fun c _=>by simp
 have h7:∀ (σ σinv:Fin s × Fin s × Fin s->Fin s × Fin s × Fin s),(∀ t∈D3,σ t∈D3)->(∀ t∈D3,σinv t∈D3)->(∀ t∈D3,σinv (σ t)=t)->(∀ t∈D3,σ (σinv t)=t)->∀ g:Fin s × Fin s × Fin s->O,∑ t∈D3,g (σ t)=∑ t∈D3,g t:=by
  intro σ σinv h1 h2 h3 h4 g
  exact sum_bij (fun t _=>σ t) h1 (fun a ha b hb hab=>by
   have:=congrArg σinv hab;rw [h3 a ha,h3 b hb] at this;exact this)
   (fun b hb=>⟨σinv b,h2 b hb,h4 b hb⟩) (fun _ _=>rfl)
 let Gwt:Fin s × Fin s × Fin s->O:=fun t=>w t.1*w t.2.1*w t.2.2*termG t.1 t.2.1 t.2.2
 have hp1:∑ t∈D3,Gwt (t.1,t.2.2,t.2.1)=∑ t∈D3,Gwt t:=h7 (fun t=>(t.1,t.2.2,t.2.1)) (fun t=>(t.1,t.2.2,t.2.1))
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.1,ht.1.2.2,ht.1.2.1⟩,ht.2.2.2,ht.2.2.1.symm,ht.2.1⟩)
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.1,ht.1.2.2,ht.1.2.1⟩,ht.2.2.2,ht.2.2.1.symm,ht.2.1⟩)
   (fun _ _=>rfl) (fun _ _=>rfl) Gwt
 have hp2:∑ t∈D3,Gwt (t.2.1,t.1,t.2.2)=∑ t∈D3,Gwt t:=h7 (fun t=>(t.2.1,t.1,t.2.2)) (fun t=>(t.2.1,t.1,t.2.2))
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.1,ht.1.2.2⟩,ht.2.1.symm,ht.2.2.2,ht.2.2.1⟩)
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.1,ht.1.2.2⟩,ht.2.1.symm,ht.2.2.2,ht.2.2.1⟩)
   (fun _ _=>rfl) (fun _ _=>rfl) Gwt
 have hp3:∑ t∈D3,Gwt (t.2.1,t.2.2,t.1)=∑ t∈D3,Gwt t:=h7 (fun t=>(t.2.1,t.2.2,t.1)) (fun t=>(t.2.2,t.1,t.2.1))
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.2.2,ht.1.1⟩,ht.2.2.1,ht.2.2.2.symm,ht.2.1.symm⟩)
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.2,ht.1.1,ht.1.2.1⟩,ht.2.2.2.symm,ht.2.1,ht.2.2.1.symm⟩)
   (fun _ _=>rfl) (fun _ _=>rfl) Gwt
 have hp4:∑ t∈D3,Gwt (t.2.2,t.1,t.2.1)=∑ t∈D3,Gwt t:=h7 (fun t=>(t.2.2,t.1,t.2.1)) (fun t=>(t.2.1,t.2.2,t.1))
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.2,ht.1.1,ht.1.2.1⟩,ht.2.2.2.symm,ht.2.1,ht.2.2.1.symm⟩)
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.2.2,ht.1.1⟩,ht.2.2.1,ht.2.2.2.symm,ht.2.1.symm⟩)
   (fun _ _=>rfl) (fun _ _=>rfl) Gwt
 have hp5:∑ t∈D3,Gwt (t.2.2,t.2.1,t.1)=∑ t∈D3,Gwt t:=h7 (fun t=>(t.2.2,t.2.1,t.1)) (fun t=>(t.2.2,t.2.1,t.1))
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.2,ht.1.2.1,ht.1.1⟩,ht.2.2.1.symm,ht.2.1.symm,ht.2.2.2.symm⟩)
   (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.2,ht.1.2.1,ht.1.1⟩,ht.2.2.1.symm,ht.2.1.symm,ht.2.2.2.symm⟩)
   (fun _ _=>rfl) (fun _ _=>rfl) Gwt
 have h8:6*∑ t∈D3,Gwt t=∑ t∈D3,w t.1*w t.2.1*w t.2.2*(termG t.1 t.2.1 t.2.2+termG t.1 t.2.2 t.2.1+termG t.2.1 t.1 t.2.2+termG t.2.1 t.2.2 t.1+termG t.2.2 t.1 t.2.1+termG t.2.2 t.2.1 t.1):=by
  have h9:6*∑ t∈D3,Gwt t=(∑ t∈D3,Gwt t)+(∑ t∈D3,Gwt (t.1,t.2.2,t.2.1))+(∑ t∈D3,Gwt (t.2.1,t.1,t.2.2))+(∑ t∈D3,Gwt (t.2.1,t.2.2,t.1))+(∑ t∈D3,Gwt (t.2.2,t.1,t.2.1))+(∑ t∈D3,Gwt (t.2.2,t.2.1,t.1)):=by
   rw [hp1,hp2,hp3,hp4,hp5];ring
  rw [h9]
  simp_rw [<- sum_add_distrib]
  refine sum_congr rfl fun ⟨a,b,c⟩ _=>by simp only [Gwt];ring
 have hd:∀ t∈D3,termG t.1 t.2.1 t.2.2+termG t.1 t.2.2 t.2.1+termG t.2.1 t.1 t.2.2+termG t.2.1 t.2.2 t.1+termG t.2.2 t.1 t.2.1+termG t.2.2 t.2.1 t.1<= -13*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O):=by
  intro ⟨a,b,c⟩ ht
  simp only [D3,mem_filter,mem_product] at ht
  rcases ht with ⟨⟨ha,hb,hc⟩,hab,hbc,hac⟩
  have he:=hptype_ne6 a ha b hb hab
  have hf:=hptype_ne6 b hb c hc hbc
  have hg:=hptype_ne6 a ha c hc hac
  have hh:=hptype_ne6 b hb a ha hab.symm
  have hi:=hptype_ne6 c hc b hb hbc.symm
  have hj:=hptype_ne6 c hc a ha hac.symm
  have hbd:=xz (ptype a b) (ptype b c) (ptype a c)
   (hptype_lt a b) (hptype_lt b c) (hptype_lt a c)
   he hf hg (hallow_triple a b c)
  have hk:(xk (ptype a b) (ptype b c) (ptype a c):O)+13*(xm (ptype a b) (ptype b c) (ptype a c):O)<= 0:=by exact_mod_cast hbd
  have hl:∀ x∈S,∀ y∈S,∀ z∈S,(if (x,y,z)∈P then (27:O) else 0)<= (if xh (ptype x y) (ptype y z) (ptype x z) then (27:O) else 0):=by
   intro x hx y hy z hz
   by_cases hmem:(x,y,z)∈P
   . rw [if_pos hmem,if_pos (hmem_imp_allowed x hx y hy z hz hmem)]
   . rw [if_neg hmem];split_ifs <;> linarith
  have hm:termG a b c+termG a c b+termG b a c+termG b c a+termG c a b+termG c b a<= (xk (ptype a b) (ptype b c) (ptype a c):O):=by
   simp only [termG,xk,<- hptype_flip]
   rw [hu1_ne6 a b he,hu2_ne6 a b he,hu1_ne6 a c hg,hu2_ne6 a c hg,hu1_ne6 b a hh,hu2_ne6 b a hh,hu1_ne6 b c hf,hu2_ne6 b c hf,hu1_ne6 c a hj,hu2_ne6 c a hj,hu1_ne6 c b hi,hu2_ne6 c b hi]
   have h1:=hl a ha b hb c hc
   have h2:=hl a ha c hc b hb
   have h3:=hl b hb a ha c hc
   have h4:=hl b hb c hc a ha
   have h5:=hl c hc a ha b hb
   have h6:=hl c hc b hb a ha
   push_cast
   have hif:∀ b:Bool,(if b=true then (1:O) else 0)*27=if b=true then 27 else 0:=by
    intro b;cases b <;> simp
   linarith [hif (xh (ptype a b) (ptype b c) (ptype a c)),hif (xh (ptype a c) (ptype c b) (ptype a b)),hif (xh (ptype b a) (ptype a c) (ptype b c)),hif (xh (ptype b c) (ptype c a) (ptype b a)),hif (xh (ptype c a) (ptype a b) (ptype c b)),hif (xh (ptype c b) (ptype b a) (ptype c a))]
  linarith
 let SFlagR:Fin s × Fin s × Fin s->O:=fun t=>w t.1*w t.2.1*w t.2.2*(xl (ptype t.1 t.2.1) (ptype t.1 t.2.2):O)
 have hn:∑ t∈D3,w t.1*w t.2.1*w t.2.2*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O)=3*∑ t∈D3,SFlagR t:=by
  have hst:∀ t∈D3,w t.1*w t.2.1*w t.2.2*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O)=SFlagR t+SFlagR (t.2.1,t.1,t.2.2)+SFlagR (t.2.2,t.1,t.2.1):=by
   intro ⟨a,b,c⟩ _
   simp only [xm,SFlagR,<- hptype_flip]
   push_cast;ring
  rw [sum_congr rfl hst,sum_add_distrib,sum_add_distrib]
  have ho:∑ t∈D3,SFlagR (t.2.1,t.1,t.2.2)=∑ t∈D3,SFlagR t:=h7 (fun t=>(t.2.1,t.1,t.2.2)) (fun t=>(t.2.1,t.1,t.2.2))
    (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.1,ht.1.2.2⟩,ht.2.1.symm,ht.2.2.2,ht.2.2.1⟩)
    (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.1,ht.1.2.2⟩,ht.2.1.symm,ht.2.2.2,ht.2.2.1⟩)
    (fun _ _=>rfl) (fun _ _=>rfl) SFlagR
  have hp:∑ t∈D3,SFlagR (t.2.2,t.1,t.2.1)=∑ t∈D3,SFlagR t:=h7 (fun t=>(t.2.2,t.1,t.2.1)) (fun t=>(t.2.1,t.2.2,t.1))
    (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.2,ht.1.1,ht.1.2.1⟩,ht.2.2.2.symm,ht.2.1,ht.2.2.1.symm⟩)
    (by intro ⟨a,b,c⟩ ht;simp only [D3,mem_filter,mem_product] at ht ⊢;exact ⟨⟨ht.1.2.1,ht.1.2.2,ht.1.1⟩,ht.2.2.1,ht.2.2.2.symm,ht.2.1.symm⟩)
    (fun _ _=>rfl) (fun _ _=>rfl) SFlagR
  rw [ho,hp];ring
 have hq:∑ t∈D3,SFlagR t=2*∑ y∈S,w y*pVal y*qVal y:=by
  rw [<- h0 (fun a b c=>w a*w b*w c*(xl (ptype a b) (ptype a c):O))]
  rw [mul_sum]
  refine sum_congr rfl fun y hy=>?_
  have hr:∑ b∈S.erase y,∑ c∈(S.erase y).erase b,w y*w b*w c*(xl (ptype y b) (ptype y c):O)=∑ b∈S,∑ c∈S,w y*w b*w c*(xl (ptype y b) (ptype y c):O):=by
   have hs:∀ b c:Fin s,(b=y\/c=y\/b=c)->xl (ptype y b) (ptype y c)=0:=by
    intro b c hbc
    simp only [xl]
    rcases hbc with hby | hcy | hbc
    . subst b;rcases hptype_diag y with h | h | h <;> simp [h]
    . subst c;rcases hptype_diag y with h | h | h <;> simp [h]
    . subst c;by_cases h5:ptype y b=5 <;> simp [h5]
   have h1:∀ b∈S.erase y,∑ c∈(S.erase y).erase b,w y*w b*w c*(xl (ptype y b) (ptype y c):O)=∑ c∈S,w y*w b*w c*(xl (ptype y b) (ptype y c):O):=by
    intro b hb
    apply sum_subset (erase_subset _ _ |>.trans (erase_subset _ _))
    intro c hc hnot
    have hbc:b=y\/c=y\/b=c:=by
     simp only [mem_erase,not_and] at hnot
     by_cases hcb:c=b
     . exact Or.inr (Or.inr hcb.symm)
     .
      by_cases hcy:c=y
      . exact Or.inr (Or.inl hcy)
      . exact absurd hc (hnot hcb hcy)
    simp [hs b c hbc]
   rw [sum_congr rfl h1]
   apply sum_subset (erase_subset _ _)
   intro b hb hnot
   have hby:b=y:=by by_contra hne;exact hnot (mem_erase.mpr ⟨hne,hb⟩)
   exact sum_eq_zero fun c _=>by simp [hs b c (Or.inl hby)]
  rw [hr]
  have hu:∑ b∈S,∑ c∈S,w y*w b*w c*(xl (ptype y b) (ptype y c):O)=w y*(pVal y*qVal y+qVal y*pVal y):=by
   have hsf:∀ b c:Fin s,(xl (ptype y b) (ptype y c):O)=(if ptype y b=5 then 1 else 0)*(if ptype y c=1 then 1 else 0)+(if ptype y b=1 then 1 else 0)*(if ptype y c=5 then 1 else 0):=by
    intro b c
    simp only [xl]
    by_cases h1:ptype y b=5
    . by_cases h2:ptype y c=1 <;> simp [h1,h2]
    .
     by_cases h3:ptype y b=1
     . by_cases h4:ptype y c=5 <;> simp [h3,h4]
     . simp [h1,h3]
   simp_rw [hsf]
   have hqp:pVal y*qVal y=∑ b∈S,∑ c∈S,(if ptype y b=5 then w b else 0)*(if ptype y c=1 then w c else 0):=by
    simp only [pVal,qVal,Finset.sum_mul_sum]
   have hqp':qVal y*pVal y=∑ b∈S,∑ c∈S,(if ptype y b=1 then w b else 0)*(if ptype y c=5 then w c else 0):=by
    simp only [pVal,qVal,Finset.sum_mul_sum]
   rw [hqp,hqp',<- sum_add_distrib,mul_sum]
   refine sum_congr rfl fun b _=>?_
   rw [<- sum_add_distrib,mul_sum]
   refine sum_congr rfl fun c _=>?_
   split_ifs <;> ring
  rw [hu];ring
 rw [h0 (fun a b c=>w a*w b*w c*termG a b c)]
 have hw:6*∑ t∈D3,Gwt t<= ∑ t∈D3,w t.1*w t.2.1*w t.2.2*(-13*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O)):=by
  rw [h8]
  refine sum_le_sum fun t ht=>?_
  have hA:0<= w t.1*w t.2.1*w t.2.2:=mul_nonneg (mul_nonneg (hw0 _) (hw0 _)) (hw0 _)
  exact mul_le_mul_of_nonneg_left (hd t ht) hA
 have hB:∑ t∈D3,w t.1*w t.2.1*w t.2.2*(-13*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O))=6*(-13*∑ y∈S,w y*pVal y*qVal y):=by
  have hC:∀ t:Fin s × Fin s × Fin s,w t.1*w t.2.1*w t.2.2*(-13*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O))=(-13)*(w t.1*w t.2.1*w t.2.2*(xm (ptype t.1 t.2.1) (ptype t.2.1 t.2.2) (ptype t.1 t.2.2):O)):=fun _=>by ring
  simp_rw [hC,<- mul_sum,hn,hq]
  ring
 linarith
lemma xH {s : ℕ} (S:Finset (Fin s)) (P:qa s) (w:Fin s->O) (hw0:∀ x,0<= w x) (hR0:∀ a c:Fin s,(a,a,c) ∉ P) (ptype:Fin s->Fin s->ℕ) (hptype_lt:∀ u v,ptype u v< 9) (hptype_flip:∀ u v,ptype v u=xb (ptype u v)) (hptype_G:∀ u v,xe (ptype u v)=true<->∃ c∈S,(u,v,c)∈P) (hptype_R:∀ u v,xf (ptype u v)=true<->∃ b∈S,(u,b,v)∈P\/(v,b,u)∈P) (hptype_B:∀ u v,xg (ptype u v)=true<->∃ a∈S,(a,u,v)∈P\/(a,v,u)∈P) (hptype_diag:∀ u,ptype u u=6\/ptype u u=7\/ptype u u=8) (hptype_ne6:∀ u∈S,∀ v∈S,u≠v->ptype u v≠6) (hnoBad:∀ x y z:Fin s,xi (ptype x y) (ptype y z) (ptype x z)=true) (y:Fin s) (hy:y∈S) :
  let pVal:Fin s->O:=fun z=>∑ x∈S,if ptype z x=5 then w x else 0
  let qVal:Fin s->O:=fun z=>∑ x∈S,if ptype z x=1 then w x else 0
  let tReal:Fin s->O:=fun z=>xD (w z) (pVal z) (qVal z)
  let u1Val:Fin s->Fin s->O:=fun v u=>if ptype v u=6 then -2*tReal v else (xc (ptype v u):O)
  let u2Val:Fin s->Fin s->O:=fun v u=>if ptype v u=6 then -2*(1-tReal v) else (xd (ptype v u):O)
  let termG:Fin s->Fin s->Fin s->O:=fun a b c=>(if (a,b,c)∈P then (27:O) else 0)-4+u1Val a b*u1Val a c+u2Val a b*u2Val a c
  w y ^ 3*termG y y y +
  (∑ v∈S.erase y,w y ^ 2*w v*(termG y y v+termG y v y+termG v y y)) -
  13*(w y*pVal y*qVal y)<= 0:=by
 intro pVal qVal tReal u1Val u2Val termG
 let t2Code : ℕ:=if qVal y<= pVal y then (if 4*w y<= 13*pVal y then 0 else 1)
  else (if 4*w y<= 13*qVal y then 2 else 1)
 have h0:t2Code< 3:=by simp only [t2Code];split_ifs <;> omega
 have h3:tReal y=(t2Code:O)/2:=by
  simp only [tReal,xD,t2Code];split_ifs <;> norm_num
 have h6:0<= w y:=hw0 y
 have h7:0<= pVal y:=sum_nonneg fun x _=>by split_ifs <;> linarith [hw0 x]
 have h8:0<= qVal y:=sum_nonneg fun x _=>by split_ifs <;> linarith [hw0 x]
 rcases hptype_diag y with hd6 | hd7 | hd8
 ·
  have h9:termG y y y=-8*tReal y*(1-tReal y):=by
   simp only [termG,u1Val,u2Val,hd6,↓reduceIte,hR0 y y]
   ring
  have h2d:∀ v∈S.erase y,termG y y v+termG y v y+termG v y y<= if ptype y v=5 then 4*tReal y
    else if ptype y v=1 then 4*(1-tReal y)
    else 0:=by
   intro v hv
   have hvS:v∈S:=Finset.mem_of_mem_erase hv
   have hvy:v≠y:=Finset.ne_of_mem_erase hv
   have ha:=hptype_ne6 y hy v hvS hvy.symm
   have hb:=hptype_ne6 v hvS y hy hvy
   have hc:(y,y,v) ∉ P:=hR0 y v
   have hd:(y,v,y) ∉ P:=by
    intro hmem
    have:=(hptype_R y y).mpr ⟨v,hvS,Or.inl hmem⟩
    simp [xf,hd6] at this
   have he:(v,y,y) ∉ P:=by
    intro hmem
    have:=(hptype_B y y).mpr ⟨v,hvS,Or.inl hmem⟩
    simp [xg,hd6] at this
   have hbd:=xC t2Code (ptype y v) h0 (hptype_lt y v) ha
   have hf:(-12:O)+2*(-(t2Code:O)*(xc (ptype y v):O)+-(2-(t2Code:O))*(xd (ptype y v):O))+((xc (xb (ptype y v)):O)*(xc (xb (ptype y v)):O)+(xd (xb (ptype y v)):O)*(xd (xb (ptype y v)):O))<= if ptype y v=5 then 2*(t2Code:O)
     else if ptype y v=1 then 2*(2-(t2Code:O))
     else 0:=by
    have hg:((-12+2*(-(t2Code : ℤ)*xc (ptype y v)+-(2-(t2Code : ℤ))*xd (ptype y v))+(xc (xb (ptype y v))*xc (xb (ptype y v))+xd (xb (ptype y v))*xd (xb (ptype y v))) : ℤ):O)<= ((if ptype y v == 5 then 2*(t2Code : ℤ)
       else if ptype y v == 1 then 2*(2-(t2Code : ℤ))
       else 0 : ℤ):O):=by exact_mod_cast hbd
    have hh:((if ptype y v == 5 then 2*(t2Code : ℤ)
      else if ptype y v == 1 then 2*(2-(t2Code : ℤ))
      else 0 : ℤ):O) =
      if ptype y v=5 then 2*(t2Code:O)
      else if ptype y v=1 then 2*(2-(t2Code:O))
      else 0:=by
     by_cases h5:ptype y v=5
     . simp [h5]
     . by_cases h1:ptype y v=1 <;> simp [h5,h1]
    rw [hh] at hg
    push_cast at hg
    exact hg
   simp only [termG,hc,hd,he,↓reduceIte,u1Val,u2Val,hd6,ha,hb,h3]
   rw [hptype_flip y v]
   by_cases h5:ptype y v=5
   . simp only [h5,↓reduceIte] at hf ⊢;linarith
   .
    by_cases h1:ptype y v=1
    .
     simp only [h1,↓reduceIte] at hf ⊢
     have h15 : ¬ ((1 : ℕ)=5):=by decide
     simp only [h15,↓reduceIte] at hf ⊢;linarith
    . simp only [h5,h1,↓reduceIte] at hf ⊢;linarith
  have hi:∑ v∈S.erase y,w y ^ 2*w v*(termG y y v+termG y v y+termG v y y)<= 4*tReal y*w y ^ 2*pVal y+4*(1-tReal y)*w y ^ 2*qVal y:=by
   calc
    ∑ v∈S.erase y,w y ^ 2*w v*(termG y y v+termG y v y+termG v y y)
     <= ∑ v∈S.erase y,w y ^ 2*w v*(if ptype y v=5 then 4*tReal y
        else if ptype y v=1 then 4*(1-tReal y) else 0) :=
      sum_le_sum fun v hv=>mul_le_mul_of_nonneg_left (h2d v hv) (mul_nonneg (sq_nonneg _) (hw0 v))
    _ = ∑ v∈S,w y ^ 2*w v*(if ptype y v=5 then 4*tReal y
        else if ptype y v=1 then 4*(1-tReal y) else 0):=by
      apply sum_subset (erase_subset _ _)
      intro v hv hnot
      have hvy:v=y:=by by_contra hne;exact hnot (mem_erase.mpr ⟨hne,hv⟩)
      subst hvy;simp [hd6]
    _ = 4*tReal y*w y ^ 2*pVal y+4*(1-tReal y)*w y ^ 2*qVal y:=by
      simp only [pVal,qVal,mul_sum,<- sum_add_distrib]
      refine sum_congr rfl fun v _=>?_
      by_cases h5:ptype y v=5
      . simp [h5];ring
      .
       by_cases h1:ptype y v=1
       . simp [h1];ring
       . simp [h5,h1]
  have hj:=xE h6 h7 h8
  have hk:w y*(-8*tReal y*(1-tReal y)*w y ^ 2+4*tReal y*w y*pVal y+4*(1-tReal y)*w y*qVal y -
    13*pVal y*qVal y)<= 0 :=
   mul_nonpos_of_nonneg_of_nonpos h6 hj
  rw [h9]
  linarith
 ·
  have h9:termG y y y=0:=by
   simp only [termG,hR0 y y,↓reduceIte,u1Val,u2Val,hd7,xc,xd]
   norm_num
  have h2d:∀ v∈S.erase y,termG y y v+termG y v y+termG v y y<= 0:=by
   intro v hv
   have hvS:v∈S:=Finset.mem_of_mem_erase hv
   have hvy:v≠y:=Finset.ne_of_mem_erase hv
   have ha:=hptype_ne6 y hy v hvS hvy.symm
   have hb:=hptype_ne6 v hvS y hy hvy
   have hl : ¬ (xb (ptype y v)=2/\ptype y y=7):=by
    rintro ⟨h2,_⟩
    have hnb:=hnoBad v y y
    rw [<- hptype_flip y v] at h2
    simp only [xi,h2,hd7,xf,Bool.and_eq_true,Bool.not_eq_true'] at hnb
    norm_num at hnb
   have hm : ¬ (xb (ptype y v)=4/\ptype y y=8):=by omega
   have hbd:=xB (ptype y y) (ptype y v)
    (Or.inl hd7) (hptype_lt y v) ha hl hm
   have hf:(xA (ptype y y) (ptype y v):O)<= 0:=by exact_mod_cast hbd
   have he:(v,y,y) ∉ P:=by
    intro hmem
    have:=(hptype_B y y).mpr ⟨v,hvS,Or.inl hmem⟩
    simp [xg,hd7] at this
   have hn:(if (y,v,y)∈P then (27:O) else 0)<= (if xe (ptype y v) && ptype y y == 7 && xg (xb (ptype y v))
      then (27:O) else 0):=by
    by_cases hmem:(y,v,y)∈P
    .
     rw [if_pos hmem,if_pos]
     simp only [Bool.and_eq_true,beq_iff_eq,hd7,<- hptype_flip y v]
     exact ⟨⟨(hptype_G y v).mpr ⟨y,hy,hmem⟩,trivial⟩,(hptype_B v y).mpr ⟨y,hy,Or.inl hmem⟩⟩
    . rw [if_neg hmem];split_ifs <;> linarith
   have h76 : ¬ ((7 : ℕ)=6):=by decide
   simp only [termG,hR0 y v,he,↓reduceIte,u1Val,u2Val,hd7,h76,ha,hb]
   simp only [xA,hd7,<- hptype_flip y v] at hf
   push_cast at hf
   have ho:(if (xe (ptype y v) && true && xg (ptype v y))=true then (1:O) else 0)*27=if xe (ptype y v) && ptype y y == 7 && xg (xb (ptype y v)) then 27 else 0:=by
    rw [<- hptype_flip y v,hd7];cases xe (ptype y v) <;> cases xg (ptype v y) <;> simp
   simp only [Bool.and_false,Bool.false_eq_true,↓reduceIte,add_zero] at hf
   linarith
  have hi:∑ v∈S.erase y,w y ^ 2*w v*(termG y y v+termG y v y+termG v y y)<= 0:=Finset.sum_nonpos fun v hv=>mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (hw0 v)) (h2d v hv)
  rw [h9]
  have hpq:0<= w y*pVal y*qVal y:=mul_nonneg (mul_nonneg h6 h7) h8
  linarith
 ·
  have h9:termG y y y=0:=by
   simp only [termG,hR0 y y,↓reduceIte,u1Val,u2Val,hd8,xc,xd]
   norm_num
  have h2d:∀ v∈S.erase y,termG y y v+termG y v y+termG v y y<= 0:=by
   intro v hv
   have hvS:v∈S:=Finset.mem_of_mem_erase hv
   have hvy:v≠y:=Finset.ne_of_mem_erase hv
   have ha:=hptype_ne6 y hy v hvS hvy.symm
   have hb:=hptype_ne6 v hvS y hy hvy
   have hl : ¬ (xb (ptype y v)=2/\ptype y y=7):=by omega
   have hm : ¬ (xb (ptype y v)=4/\ptype y y=8):=by
    rintro ⟨h4,_⟩
    have hnb:=hnoBad v y y
    rw [<- hptype_flip y v] at h4
    simp only [xi,h4,hd8,xg,Bool.and_eq_true,Bool.not_eq_true'] at hnb
    norm_num at hnb
   have hbd:=xB (ptype y y) (ptype y v)
    (Or.inr hd8) (hptype_lt y v) ha hl hm
   have hf:(xA (ptype y y) (ptype y v):O)<= 0:=by exact_mod_cast hbd
   have hd:(y,v,y) ∉ P:=by
    intro hmem
    have:=(hptype_R y y).mpr ⟨v,hvS,Or.inl hmem⟩
    simp [xf,hd8] at this
   have hp:(if (v,y,y)∈P then (27:O) else 0)<= (if xe (xb (ptype y v)) && xf (xb (ptype y v)) && ptype y y == 8
      then (27:O) else 0):=by
    by_cases hmem:(v,y,y)∈P
    .
     rw [if_pos hmem,if_pos]
     simp only [Bool.and_eq_true,beq_iff_eq,hd8,<- hptype_flip y v]
     exact ⟨⟨(hptype_G v y).mpr ⟨y,hy,hmem⟩,(hptype_R v y).mpr ⟨y,hy,Or.inl hmem⟩⟩,trivial⟩
    . rw [if_neg hmem];split_ifs <;> linarith
   have h86 : ¬ ((8 : ℕ)=6):=by decide
   simp only [termG,hR0 y v,hd,↓reduceIte,u1Val,u2Val,hd8,h86,ha,hb]
   simp only [xA,hd8,<- hptype_flip y v] at hf
   push_cast at hf
   have hq:(if (xe (ptype v y) && xf (ptype v y) && true)=true then (1:O) else 0)*27=if xe (xb (ptype y v)) && xf (xb (ptype y v)) && ptype y y == 8 then 27 else 0:=by
    rw [<- hptype_flip y v,hd8];cases xe (ptype v y) <;> cases xf (ptype v y) <;> simp
   simp only [Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,zero_add] at hf
   linarith
  have hi:∑ v∈S.erase y,w y ^ 2*w v*(termG y y v+termG y v y+termG v y y)<= 0:=Finset.sum_nonpos fun v hv=>mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (hw0 v)) (h2d v hv)
  rw [h9]
  have hpq:0<= w y*pVal y*qVal y:=mul_nonneg (mul_nonneg h6 h7) h8
  linarith
theorem xI {s ell : ℕ} (hs:0< s) (hell:5<= ell) (hndiv : ¬ 3 ∣ ell) (P:qa s) (hcard:(4/27:O)*(s:O) ^ 3< (P.card:O)):qb P ell:=by
 classical
 by_contra hnotcol
 have h0 : ¬ (qb P 5/\qb P 7):=fun ⟨h5,h7⟩=>hnotcol (qp hell hndiv h5 h7)
 have h6 : ¬ (qb (qc P) 5/\qb (qc P) 7):=fun ⟨h5,h7⟩=>h0 ⟨qe h5,qe h7⟩
 obtain ⟨hR0,hR1,hR2,hR3,hR4,hR5,hR6⟩:=q5 h0
 obtain ⟨_,_,_,_,_,hR5m,hR6m⟩:=q5 h6
 obtain ⟨w,hw_mem,hw_max,hw_min⟩:=q9 hs P
 have h8:(4/27:O)< q6 P w:=by
  let wU:Fin s->O:=fun _=>(1:O)/(s:O)
  have h9:(0:O)< (s:O):=Nat.cast_pos.mpr hs
  have hi:(s:O)≠0:=h9.ne'
  have hj:wU∈q7 s:=by
   refine ⟨fun _=>by positivity,?_⟩
   change ∑ _:Fin s,(1:O)/(s:O)=1
   rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel hi]
  have hk:q6 P wU=(P.card:O)/(s:O) ^ 3:=by
   change ∑ _t∈P,((1:O)/(s:O))*((1:O)/(s:O))*((1:O)/(s:O))=(P.card:O)/(s:O) ^ 3
   rw [sum_const,nsmul_eq_mul]
   ring
  have hle:=hw_max wU hj
  have hlt:(4/27:O)< (P.card:O)/(s:O) ^ 3:=by
   rw [lt_div_iff₀ (by positivity:(0:O)< (s:O) ^ 3)]
   exact hcard
  linarith
 let S:Finset (Fin s):=univ.filter (fun x=>0< w x)
 have hl:∀ x∈S,0< w x:=fun x hx=>(mem_filter.mp hx).2
 have hm:∀ x,x ∉ S->w x=0:=by
  intro x hx
  simp only [S,mem_filter,mem_univ,true_and,not_lt] at hx
  exact le_antisymm hx (hw_mem.1 x)
 have hn:∑ x∈S,w x=1:=by
  rw [<- hw_mem.2]
  apply sum_subset (subset_univ S)
  intro x _ hx;exact hm x hx
 have ho:q6 P w=∑ a∈S,∑ b∈S,∑ c∈S,if (a,b,c)∈P then w a*w b*w c else 0:=by
  have h1:∀ a∈S,∀ b∈S,(∑ c∈S,if (a,b,c)∈P then w a*w b*w c else 0)=∑ c:Fin s,if (a,b,c)∈P then w a*w b*w c else 0:=by
   intro a _ b _;apply sum_subset (subset_univ S)
   intro c _ hc;simp [hm c hc]
  have h2:∀ a∈S,(∑ b∈S,∑ c:Fin s,if (a,b,c)∈P then w a*w b*w c else 0)=∑ b:Fin s,∑ c:Fin s,if (a,b,c)∈P then w a*w b*w c else 0:=by
   intro a _;apply sum_subset (subset_univ S)
   intro b _ hb;simp [hm b hb]
  have h3 :
    (∑ a∈S,∑ b:Fin s,∑ c:Fin s,if (a,b,c)∈P then w a*w b*w c else 0) =
    ∑ a:Fin s,∑ b:Fin s,∑ c:Fin s,if (a,b,c)∈P then w a*w b*w c else 0:=by
   apply sum_subset (subset_univ S)
   intro a _ ha;simp [hm a ha]
  calc
   q6 P w
    = ∑ t:Fin s × Fin s × Fin s,if t∈P then w t.1*w t.2.1*w t.2.2 else 0:=by
      rw [q6,<- sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
   _ = ∑ a:Fin s,∑ b:Fin s,∑ c:Fin s,if (a,b,c)∈P then w a*w b*w c else 0:=by
      rw [Fintype.sum_prod_type,sum_congr rfl fun a _=>Fintype.sum_prod_type _]
   _ = ∑ a∈S,∑ b∈S,∑ c∈S,if (a,b,c)∈P then w a*w b*w c else 0:=by
      rw [<- h3]
      refine sum_congr rfl fun a ha=>?_
      rw [<- h2 a ha]
      exact sum_congr rfl fun b hb=>(h1 a ha b hb).symm
 let Grel:Fin s->Fin s->Prop:=fun u v=>∃ c∈S,(u,v,c)∈P
 let Rrel:Fin s->Fin s->Prop:=fun u v=>∃ b∈S,(u,b,v)∈P\/(v,b,u)∈P
 let Brel:Fin s->Fin s->Prop:=fun u v=>∃ a∈S,(a,u,v)∈P\/(a,v,u)∈P
 have hp:∀ u,¬ Grel u u:=fun u ⟨c,_,hc⟩=>hR0 u c hc
 have hq:∀ u v,Grel u v->¬ Grel v u:=fun u v ⟨c,_,hc⟩ ⟨d,_,hd⟩=>hR1 u v c d hc hd
 have hr:∀ u v,Rrel u v->¬ Brel u v:=by
  intro u v ⟨b,_,hrb⟩ ⟨a,_,hab⟩
  rcases hrb with h1 | h1 <;> rcases hab with h2 | h2
  . exact hR2 a u v b h2 h1
  . exact hR3 a v u b h2 h1
  . exact hR3 a u v b h2 h1
  . exact hR2 a v u b h2 h1
 have ht:∀ u v,Rrel u v<->Rrel v u:=fun u v=>by simp only [Rrel,or_comm]
 have hw:∀ u v,Brel u v<->Brel v u:=fun u v=>by simp only [Brel,or_comm]
 let ptype:Fin s->Fin s->ℕ:=fun u v=>if Grel u v then (if Rrel u v then 1 else if Brel u v then 2 else 0)
  else if Grel v u then (if Rrel u v then 4 else if Brel u v then 5 else 3)
  else (if Rrel u v then 7 else if Brel u v then 8 else 6)
 have hz:∀ u v,ptype u v< 9:=by intro u v;simp only [ptype];split_ifs <;> omega
 have hA:∀ u v,ptype v u=xb (ptype u v):=by
  intro u v;simp only [ptype]
  by_cases h1:Grel u v
  .
   have h2 : ¬ Grel v u:=hq u v h1
   rw [if_pos h1,if_neg h2,if_pos h1]
   simp only [ht v u,hw v u];split_ifs <;> rfl
  .
   by_cases h2:Grel v u
   .
    rw [if_neg h1,if_pos h2,if_pos h2]
    simp only [ht v u,hw v u];split_ifs <;> rfl
   .
    rw [if_neg h1,if_neg h2,if_neg h2,if_neg h1]
    simp only [ht v u,hw v u];split_ifs <;> rfl
 have hC:∀ u v,xe (ptype u v)=true<->Grel u v:=by
  intro u v;simp only [ptype];by_cases h1:Grel u v
  . rw [if_pos h1];split_ifs <;> simp [xe,h1]
  .
   by_cases h2:Grel v u
   . rw [if_neg h1,if_pos h2];split_ifs <;> simp [xe,h1]
   . rw [if_neg h1,if_neg h2];split_ifs <;> simp [xe,h1]
 have hD:∀ u v,xf (ptype u v)=true<->Rrel u v:=by
  intro u v;simp only [ptype];by_cases h1:Grel u v
  .
   rw [if_pos h1];by_cases hR:Rrel u v
   . rw [if_pos hR];simp [xf,hR]
   . rw [if_neg hR];split_ifs <;> simp [xf,hR]
  .
   by_cases h2:Grel v u
   .
    rw [if_neg h1,if_pos h2];by_cases hR:Rrel u v
    . rw [if_pos hR];simp [xf,hR]
    . rw [if_neg hR];split_ifs <;> simp [xf,hR]
   .
    rw [if_neg h1,if_neg h2];by_cases hR:Rrel u v
    . rw [if_pos hR];simp [xf,hR]
    . rw [if_neg hR];split_ifs <;> simp [xf,hR]
 have hE:∀ u v,xg (ptype u v)=true<->Brel u v:=by
  intro u v;simp only [ptype];by_cases h1:Grel u v
  .
   rw [if_pos h1];by_cases hR:Rrel u v
   . rw [if_pos hR];simp [xg,hr u v hR]
   .
    rw [if_neg hR];by_cases hB:Brel u v
    . rw [if_pos hB];simp [xg,hB]
    . rw [if_neg hB];simp [xg,hB]
  .
   by_cases h2:Grel v u
   .
    rw [if_neg h1,if_pos h2];by_cases hR:Rrel u v
    . rw [if_pos hR];simp [xg,hr u v hR]
    .
     rw [if_neg hR];by_cases hB:Brel u v
     . rw [if_pos hB];simp [xg,hB]
     . rw [if_neg hB];simp [xg,hB]
   .
    rw [if_neg h1,if_neg h2];by_cases hR:Rrel u v
    . rw [if_pos hR];simp [xg,hr u v hR]
    .
     rw [if_neg hR];by_cases hB:Brel u v
     . rw [if_pos hB];simp [xg,hB]
     . rw [if_neg hB];simp [xg,hB]
 have hF:∀ u,ptype u u=6\/ptype u u=7\/ptype u u=8:=by
  intro u;simp only [ptype,hp u,↓reduceIte];split_ifs <;> simp
 have hG:∀ u∈S,∀ v∈S,u≠v->ptype u v≠6:=by
  intro u hu v hv huv
  obtain ⟨⟨a,b,c⟩,htP,ha,hb,hc,hxu,hyv⟩:=xa hR0 hw_mem hw_max hw_min u v (hl u hu) (hl v hv) huv
  have haS:a∈S:=mem_filter.mpr ⟨mem_univ _,ha⟩
  have hbS:b∈S:=mem_filter.mpr ⟨mem_univ _,hb⟩
  have hcS:c∈S:=mem_filter.mpr ⟨mem_univ _,hc⟩
  have hH:Grel u v\/Grel v u\/Rrel u v\/Brel u v:=by
   rcases hxu with rfl | rfl | rfl <;> rcases hyv with rfl | rfl | rfl
   . exact absurd rfl huv
   . exact Or.inl ⟨c,hcS,htP⟩
   . exact Or.inr (Or.inr (Or.inl ⟨b,hbS,Or.inl htP⟩))
   . exact Or.inr (Or.inl ⟨c,hcS,htP⟩)
   . exact absurd rfl huv
   . exact Or.inr (Or.inr (Or.inr ⟨a,haS,Or.inl htP⟩))
   . exact Or.inr (Or.inr (Or.inl ⟨b,hbS,Or.inr htP⟩))
   . exact Or.inr (Or.inr (Or.inr ⟨a,haS,Or.inr htP⟩))
   . exact absurd rfl huv
  simp only [ptype]
  rcases hH with h1 | h2 | h3 | h4
  . rw [if_pos h1];split_ifs <;> simp
  .
   by_cases h1:Grel u v
   . rw [if_pos h1];split_ifs <;> simp
   . rw [if_neg h1,if_pos h2];split_ifs <;> simp
  . split_ifs <;> simp
  . split_ifs <;> simp
 have hI:∀ a∈S,∀ b∈S,∀ c∈S,(a,b,c)∈P->xh (ptype a b) (ptype b c) (ptype a c)=true:=by
  intro a ha b hb c hc hP
  have hJ : ¬ (Grel b c/\Rrel a b):=by
   rintro ⟨⟨d,_,hd⟩,⟨e,_,he | he⟩⟩
   . exact (hR5 a b c d e hP hd).1 he
   . exact (hR5 a b c d e hP hd).2 he
  have hK : ¬ (Grel c a/\Brel a b):=by
   rintro ⟨⟨d,_,hd⟩,⟨e,_,he | he⟩⟩
   . exact (hR5m b a c d e (qd.mpr hP) (qd.mpr hd)).2 (qd.mpr he)
   . exact (hR5m b a c d e (qd.mpr hP) (qd.mpr hd)).1 (qd.mpr he)
  simp only [xh,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,<- hA a c]
  refine ⟨⟨⟨⟨(hC a b).mpr ⟨c,hc,hP⟩,(hD a c).mpr ⟨b,hb,Or.inl hP⟩⟩,(hE b c).mpr ⟨a,ha,Or.inl hP⟩⟩,?_⟩,?_⟩
  .
   by_contra h;push Not at h
   exact hJ ⟨(hC b c).mp (Bool.eq_true_of_not_eq_false h.1),(hD a b).mp (Bool.eq_true_of_not_eq_false h.2)⟩
  .
   by_contra h;push Not at h
   exact hK ⟨(hC c a).mp (Bool.eq_true_of_not_eq_false h.1),(hE a b).mp (Bool.eq_true_of_not_eq_false h.2)⟩
 have hL:∀ x y z:Fin s,xi (ptype x y) (ptype y z) (ptype x z)=true:=by
  intro x y z
  simp only [xi,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  .
   by_contra h;push Not at h
   rcases h with ⟨⟨h1,h2⟩,h3⟩
   obtain ⟨d,_,hd⟩:=(hC x y).mp (Bool.eq_true_of_not_eq_false h1)
   obtain ⟨e,_,he⟩:=(hC y z).mp (Bool.eq_true_of_not_eq_false h2)
   obtain ⟨f,_,hf⟩:=(hC x z).mp (Bool.eq_true_of_not_eq_false h3)
   exact hR4 x y z d e f hd he hf
  .
   by_contra h;push Not at h
   rcases h with ⟨⟨h1,h2⟩,h3⟩
   have h1':ptype x y=2:=by simpa [beq_iff_eq] using Bool.eq_true_of_not_eq_false h1
   have h2':ptype x z=2:=by simpa [beq_iff_eq] using Bool.eq_true_of_not_eq_false h2
   obtain ⟨d,_,hd⟩:=(hC x y).mp (by simp [xe,h1'])
   obtain ⟨e,_,he⟩:=(hE x y).mp (by simp [xg,h1'])
   obtain ⟨f,_,hf⟩:=(hC x z).mp (by simp [xe,h2'])
   obtain ⟨g,_,hg⟩:=(hE x z).mp (by simp [xg,h2'])
   obtain ⟨h,_,hh | hh⟩:=(hD y z).mp (Bool.eq_true_of_not_eq_false h3)
   . exact hR6 x y z d e f g h hd he hf hg hh
   . exact hR6 x z y f g d e h hf hg hd he hh
  .
   by_contra h;push Not at h
   rcases h with ⟨⟨h1,h2⟩,h3⟩
   have h1':ptype x y=4:=by simpa [beq_iff_eq] using Bool.eq_true_of_not_eq_false h1
   have h2':ptype x z=4:=by simpa [beq_iff_eq] using Bool.eq_true_of_not_eq_false h2
   obtain ⟨d,_,hd⟩:=(hC y x).mp (by rw [hA x y];simp [xe,xb,h1'])
   obtain ⟨e,_,he⟩:=(hD x y).mp (by simp [xf,h1'])
   obtain ⟨f,_,hf⟩:=(hC z x).mp (by rw [hA x z];simp [xe,xb,h2'])
   obtain ⟨g,_,hg⟩:=(hD x z).mp (by simp [xf,h2'])
   obtain ⟨h,_,hh⟩:=(hE y z).mp (Bool.eq_true_of_not_eq_false h3)
   have he':(e,x,y)∈qc P\/(e,y,x)∈qc P:=by
    rcases he with he | he
    . exact Or.inl (qd.mpr he)
    . exact Or.inr (qd.mpr he)
   have hg':(g,x,z)∈qc P\/(g,z,x)∈qc P:=by
    rcases hg with hg | hg
    . exact Or.inl (qd.mpr hg)
    . exact Or.inr (qd.mpr hg)
   rcases hh with hh | hh
   . exact hR6m x y z d e f g h (qd.mpr hd) he' (qd.mpr hf) hg' (qd.mpr hh)
   . exact hR6m x z y f g d e h (qd.mpr hf) hg' (qd.mpr hd) he' (qd.mpr hh)
 have hM:∀ a b c:Fin s,xj (ptype a b) (ptype b c) (ptype a c)=true:=by
  intro a b c
  simp only [xj,<- hA,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hL a b c,hL a c b⟩,hL b a c⟩,hL b c a⟩,hL c a b⟩,hL c b a⟩
 let pVal:Fin s->O:=fun z=>∑ x∈S,if ptype z x=5 then w x else 0
 let qVal:Fin s->O:=fun z=>∑ x∈S,if ptype z x=1 then w x else 0
 let tReal:Fin s->O:=fun z=>xD (w z) (pVal z) (qVal z)
 let u1Val:Fin s->Fin s->O:=fun v u=>if ptype v u=6 then -2*tReal v else (xc (ptype v u):O)
 let u2Val:Fin s->Fin s->O:=fun v u=>if ptype v u=6 then -2*(1-tReal v) else (xd (ptype v u):O)
 let termG:Fin s->Fin s->Fin s->O:=fun a b c=>(if (a,b,c)∈P then (27:O) else 0)-4+u1Val a b*u1Val a c+u2Val a b*u2Val a c
 have hN:0<= ∑ v∈S,w v*((∑ u∈S,w u*u1Val v u) ^ 2+(∑ u∈S,w u*u2Val v u) ^ 2):=sum_nonneg fun v _=>mul_nonneg (hw_mem.1 v) (add_nonneg (sq_nonneg _) (sq_nonneg _))
 have hO:27*q6 P w-4+∑ v∈S,w v*((∑ u∈S,w u*u1Val v u) ^ 2+(∑ u∈S,w u*u2Val v u) ^ 2)=∑ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*termG a b c:=by
  have h4:(4:O)=∑ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*4:=by
   have h1:(∑ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*4)=4*(∑ a∈S,w a)*(∑ b∈S,w b)*(∑ c∈S,w c):=by
    simp_rw [mul_sum,sum_mul]
    refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>by ring
   rw [h1,hn];ring
  have h27:27*q6 P w=∑ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*(if (a,b,c)∈P then (27:O) else 0):=by
   rw [ho,mul_sum]
   refine sum_congr rfl fun a _=>?_
   rw [mul_sum]
   refine sum_congr rfl fun b _=>?_
   rw [mul_sum]
   refine sum_congr rfl fun c _=>by split_ifs <;> ring
  have hQ:∑ v∈S,w v*((∑ u∈S,w u*u1Val v u) ^ 2+(∑ u∈S,w u*u2Val v u) ^ 2)=∑ a∈S,∑ b∈S,∑ c∈S,w a*w b*w c*(u1Val a b*u1Val a c+u2Val a b*u2Val a c):=by
   refine sum_congr rfl fun a _=>?_
   rw [sq,sq,Finset.sum_mul_sum,Finset.sum_mul_sum,<- sum_add_distrib,mul_sum]
   refine sum_congr rfl fun b _=>?_
   rw [<- sum_add_distrib,mul_sum]
   refine sum_congr rfl fun c _=>by ring
  rw [h27,hQ]
  conv_lhs=>rw [h4]
  simp_rw [<- sum_sub_distrib,<- sum_add_distrib]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>by simp only [termG];ring
 have hS:=xG S P w hw_mem.1 ptype hz hA hF
  hG hI hM u1Val u2Val
  (fun x y hne=>by simp [u1Val,hne]) (fun x y hne=>by simp [u2Val,hne])
 have hT:(∑ y∈S,w y ^ 3*termG y y y)+(∑ y∈S,∑ v∈S.erase y,w y ^ 2*w v*(termG y y v+termG y v y+termG v y y)) -
   13*∑ y∈S,w y*pVal y*qVal y<= 0:=by
  rw [mul_sum,<- sum_add_distrib,<- sum_sub_distrib]
  exact Finset.sum_nonpos fun y hy=>xH S P w hw_mem.1 hR0 ptype hz
   hA hC hD hE hF hG hL y hy
 have hU:=xF S w termG
 linarith
lemma xJ:∀ (k c : ℕ),0< c->∀ ms:Fin c->ℕ,∃ N : ℕ,∀ χ : Finset (Fin N)->Fin c,∃ (col:Fin c) (U:Finset (Fin N)),U.card=ms col/\∀ e⊆U,e.card=k->χ e=col:=by
 intro k
 induction k with
 | zero =>
  intro c hc ms
  let N : ℕ:=∑ i:Fin c,ms i
  refine ⟨N,fun χ=>?_⟩
  let col:=χ ∅
  have hle:ms col<= (univ:Finset (Fin N)).card:=by
   rw [card_univ,Fintype.card_fin]
   exact single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ col)
  obtain ⟨U,_,hUcard⟩:=Finset.exists_subset_card_eq hle
  refine ⟨col,U,hUcard,fun e _ he0=>?_⟩
  rw [card_eq_zero.mp he0]
 | succ k ihk =>
  intro c hc ms
  suffices ∀ S : ℕ,∀ ms:Fin c->ℕ,(∑ i:Fin c,ms i)=S->∃ N : ℕ,∀ χ : Finset (Fin N)->Fin c,∃ (col:Fin c) (U:Finset (Fin N)),U.card=ms col/\∀ e⊆U,e.card=k+1->χ e=col from
   this (∑ i,ms i) ms rfl
  intro S
  induction S using Nat.strong_induction_on with
  | h S ihS =>
   intro ms hsum
   by_cases hsmall:∃ col:Fin c,ms col<= k
   .
    rcases hsmall with ⟨col,hcol⟩
    refine ⟨ms col,fun _=>⟨col,univ,by simp,fun e _ he=>?_⟩⟩
    have hle:e.card<= ms col:=by
     calc e.card<= (univ:Finset (Fin (ms col))).card:=card_le_card (subset_univ e)
      _ = ms col:=by simp
    omega
   .
    push Not at hsmall
    have h0:∀ col:Fin c,∃ Ncol : ℕ,∀ χ : Finset (Fin Ncol)->Fin c,∃ (col':Fin c) (U:Finset (Fin Ncol)),U.card=Function.update ms col (ms col-1) col'/\∀ e⊆U,e.card=k+1->χ e=col':=by
     intro col
     have hlt:∑ i:Fin c,Function.update ms col (ms col-1) i< S:=by
      rw [<- hsum]
      have h1:=Finset.add_sum_erase univ ms (mem_univ col)
      have h2:=Finset.add_sum_erase univ (Function.update ms col (ms col-1)) (mem_univ col)
      have heq:∑ i∈univ.erase col,Function.update ms col (ms col-1) i=∑ i∈univ.erase col,ms i:=by
       refine sum_congr rfl fun i hi=>?_
       exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ ms
      have h3:0< ms col:=by have:=hsmall col;omega
      simp only [Function.update_self] at h2
      omega
     exact ihS _ hlt _ rfl
    choose Ncol hNcol using h0
    let M : ℕ:=univ.sup Ncol
    obtain ⟨R,hR⟩:=ihk c hc (fun _=>M)
    refine ⟨R+1,fun χ=>?_⟩
    let v0:Fin (R+1):=⟨R,Nat.lt_succ_self R⟩
    let emb:Fin R ↪ Fin (R+1):=Fin.castSuccEmb
    have h4:∀ f:Finset (Fin R),v0 ∉ f.map emb:=by
     intro f hf
     simp only [Finset.mem_map,emb,Fin.castSuccEmb_apply] at hf
     rcases hf with ⟨x,_,hx⟩
     have:=congrArg Fin.val hx
     simp [v0] at this
     omega
    let χ':Finset (Fin R)->Fin c:=fun f=>χ (insert v0 (f.map emb))
    obtain ⟨col,W,hWcard,hWmono⟩:=hR χ'
    have h5:Ncol col<= W.card:=by
     rw [hWcard]
     exact Finset.le_sup (f:=Ncol) (mem_univ col)
    obtain ⟨W',hW'sub,hW'card⟩:=Finset.exists_subset_card_eq h5
    let iso:Fin (Ncol col) ≃o W':=W'.orderIsoOfFin hW'card
    let g:Fin (Ncol col) ↪ Fin R:=⟨fun i=>(iso i).1,fun a b hab=>iso.injective (Subtype.ext hab)⟩
    let g':Fin (Ncol col) ↪ Fin (R+1):=g.trans emb
    let χW:Finset (Fin (Ncol col))->Fin c:=fun e=>χ (e.map g')
    obtain ⟨col',U',hU'card,hU'mono⟩:=hNcol col χW
    by_cases hcc:col'=col
    .
     subst hcc
     simp only [Function.update_self] at hU'card
     refine ⟨col',insert v0 (U'.map g'),?_,?_⟩
     .
      have h6:v0 ∉ U'.map g':=by
       have h7:U'.map g'=(U'.map g).map emb:=by
        ext x;simp [g',Finset.mem_map]
       rw [h7];exact h4 _
      rw [card_insert_of_notMem h6,card_map,hU'card]
      have:=hsmall col';omega
     .
      intro e hesub hecard
      by_cases hv0:v0∈e
      .
       have h8:e.erase v0⊆U'.map g':=by
        intro x hx
        have hx1:=mem_erase.mp hx
        have hx2:=hesub hx1.2
        simp only [mem_insert] at hx2
        rcases hx2 with rfl | hmem
        . exact absurd rfl hx1.1
        . exact hmem
       have h9:U'.map g'=(U'.map g).map emb:=by
        ext x;simp [g',Finset.mem_map]
       let f:Finset (Fin R):=(U'.map g).filter (fun y=>emb y∈e.erase v0)
       have ha:f.map emb=e.erase v0:=by
        ext x
        simp only [Finset.mem_map,f,mem_filter]
        constructor
        . rintro ⟨y,⟨_,hy⟩,rfl⟩;exact hy
        .
         intro hx
         have hx':=h9 ▸ h8 hx
         simp only [Finset.mem_map] at hx'
         rcases hx' with ⟨y,hyU,rfl⟩
         exact ⟨y,⟨hyU,hx⟩,rfl⟩
       have hb:f⊆W:=by
        intro y hy
        have hyU:y∈U'.map g:=(mem_filter.mp hy).1
        simp only [Finset.mem_map] at hyU
        rcases hyU with ⟨z,_,rfl⟩
        exact hW'sub (iso z).2
       have hd:f.card=k:=by
        have h1:(f.map emb).card=k:=by
         rw [ha,card_erase_of_mem hv0,hecard];omega
        rwa [card_map] at h1
       have hg:e=insert v0 (f.map emb):=by
        rw [ha,Finset.insert_erase hv0]
       rw [hg]
       exact hWmono f hb hd
      .
       have hesub':e⊆U'.map g':=by
        intro x hx
        have hx2:=hesub hx
        simp only [mem_insert] at hx2
        rcases hx2 with rfl | hmem
        . exact absurd hx hv0
        . exact hmem
       let f':Finset (Fin (Ncol col')):=U'.filter (fun z=>g' z∈e)
       have hj:f'.map g'=e:=by
        ext x
        simp only [Finset.mem_map,f',mem_filter]
        constructor
        . rintro ⟨z,⟨_,hz⟩,rfl⟩;exact hz
        .
         intro hx
         have hx':=hesub' hx
         simp only [Finset.mem_map] at hx'
         rcases hx' with ⟨z,hz,rfl⟩
         exact ⟨z,⟨hz,hx⟩,rfl⟩
       have hk:f'.card=k+1:=by
        rw [<- card_map g',hj,hecard]
       rw [<- hj]
       exact hU'mono f' (filter_subset _ _) hk
    .
     rw [Function.update_of_ne hcc] at hU'card
     refine ⟨col',U'.map g',by rw [card_map,hU'card],?_⟩
     intro e hesub hecard
     let f':Finset (Fin (Ncol col)):=U'.filter (fun z=>g' z∈e)
     have hj:f'.map g'=e:=by
      ext x
      simp only [Finset.mem_map,f',mem_filter]
      constructor
      . rintro ⟨z,⟨_,hz⟩,rfl⟩;exact hz
      .
       intro hx
       have hx':=hesub hx
       simp only [Finset.mem_map] at hx'
       rcases hx' with ⟨z,hz,rfl⟩
       exact ⟨z,⟨hz,hx⟩,rfl⟩
     have hk:f'.card=k+1:=by
      rw [<- card_map g',hj,hecard]
     rw [<- hj]
     exact hU'mono f' (filter_subset _ _) hk
lemma xK (k m : ℕ) (α : Type*) [Fintype α] [Nonempty α]:∃ N : ℕ,∀ χ : Finset (Fin N)->α,∃ (col : α) (U:Finset (Fin N)),U.card=m/\∀ e⊆U,e.card=k->χ e=col:=by
 have hc:0< Fintype.card α:=Fintype.card_pos
 obtain ⟨N,hN⟩:=xJ k (Fintype.card α) hc (fun _=>m)
 let eqv:=Fintype.equivFin α
 refine ⟨N,fun χ=>?_⟩
 obtain ⟨col,U,hUcard,hUmono⟩:=hN (fun e=>eqv (χ e))
 refine ⟨eqv.symm col,U,hUcard,fun e hesub hecard=>?_⟩
 have h:=hUmono e hesub hecard
 exact eqv.injective (by simpa using h)
lemma xL {N m : ℕ} {U:Finset (Fin N)} (hU:U.card=m) {a:Fin N} (ha:a∈U) {i:Fin m} (hcnt:(U.filter (fun x=>x< a)).card=i.val):(U.orderIsoOfFin hU i:Fin N)=a:=by
 let iso:=U.orderIsoOfFin hU
 let j:Fin m:=iso.symm ⟨a,ha⟩
 have h0:(iso j:Fin N)=a:=by simp [j]
 have h1:U.filter (fun x=>x< a)=(Iio j).image (fun t=>(iso t:Fin N)):=by
  ext x
  simp only [mem_filter,mem_image,Finset.mem_Iio]
  constructor
  .
   rintro ⟨hxU,hxa⟩
   refine ⟨iso.symm ⟨x,hxU⟩,?_,by simp⟩
   have:(iso (iso.symm ⟨x,hxU⟩):Fin N)< (iso j:Fin N):=by
    simp [h0,hxa]
   exact iso.lt_iff_lt.mp this
  .
   rintro ⟨t,htj,rfl⟩
   refine ⟨(iso t).2,?_⟩
   rw [<- h0]
   exact iso.lt_iff_lt.mpr htj
 have h2:(U.filter (fun x=>x< a)).card=j.val:=by
  rw [h1,card_image_of_injective _ (fun t1 t2 h=>iso.injective (Subtype.ext h)),Fin.card_Iio]
 have hij:i=j:=Fin.ext (by omega)
 rw [hij,h0]
lemma xM (m : ℕ) (hm:3<= m):∃ N : ℕ,∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (B:Fin N->Fin N->Fin N->Finset Ω),(∀ α β γ : Fin N,α< β->γ≠α->γ≠β->((B α β γ).card:O)<= (1/10:O)*(Fintype.card Ω : O))->∃ (U:Finset (Fin N)) (x:Fin N->Fin N->Ω),U.card=m/\∀ α∈U,∀ β∈U,α< β->∀ γ∈U,γ≠α->γ≠β->x α β ∉ B α β γ:=by
 classical
 let K : ℕ:=2*m
 let Nw : ℕ:=3*K+2
 have:Nonempty (Fin m × Fin m):=⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
 obtain ⟨N,hRamsey⟩:=xK m Nw (Fin m × Fin m)
 refine ⟨N,fun {Ω} _ _ _ B hB=>?_⟩
 by_contra hnone
 push Not at hnone
 have h0:∀ (U:Finset (Fin N)) (hU:U.card=m),∃ p:Fin m × Fin m,p.1< p.2/\∀ v : Ω,∃ γ∈U,γ≠(U.orderIsoOfFin hU p.1:Fin N)/\γ≠(U.orderIsoOfFin hU p.2:Fin N)/\v∈B (U.orderIsoOfFin hU p.1:Fin N)
        (U.orderIsoOfFin hU p.2:Fin N) γ:=by
  intro U hU
  by_contra hok
  push Not at hok
  let iso:=U.orderIsoOfFin hU
  have h3:∀ α β : Fin N,∃ v : Ω,(α∈U->β∈U->α< β->∀ γ∈U,γ≠α->γ≠β->v ∉ B α β γ):=by
   intro α β
   by_cases hcond : α∈U/\β∈U/\α< β
   .
    rcases hcond with ⟨hα,hβ,hlt⟩
    let i:=iso.symm ⟨α,hα⟩
    let j:=iso.symm ⟨β,hβ⟩
    have hij:i< j:=iso.symm.lt_iff_lt.mpr hlt
    obtain ⟨v,hv⟩:=hok (i,j) hij
    refine ⟨v,fun _ _ _ γ hγ hγα hγβ=>?_⟩
    have hαeq:(iso i:Fin N)=α:=by simp [i]
    have hβeq:(iso j:Fin N)=β:=by simp [j]
    have h4:=hv γ hγ (hαeq.symm ▸ hγα) (hβeq.symm ▸ hγβ)
    dsimp only at h4
    rw [show (U.orderIsoOfFin hU i:Fin N)=α from hαeq,show (U.orderIsoOfFin hU j:Fin N)=β from hβeq] at h4
    exact h4
   . exact ⟨Classical.arbitrary Ω,fun hα hβ hlt=>absurd ⟨hα,hβ,hlt⟩ hcond⟩
  choose x hx using h3
  obtain ⟨α,hα,β,hβ,hlt,γ,hγ,hγα,hγβ,hmem⟩:=hnone U x hU
  exact hx α β hα hβ hlt γ hγ hγα hγβ hmem
 let χ : Finset (Fin N)->Fin m × Fin m:=fun U=>if hU:U.card=m then Classical.choose (h0 U hU) else (⟨0,by omega⟩,⟨0,by omega⟩)
 obtain ⟨⟨i0,j0⟩,W,hWcard,hWmono⟩:=hRamsey χ
 have h5:m<= W.card:=by rw [hWcard];omega
 obtain ⟨U0,hU0sub,hU0card⟩:=Finset.exists_subset_card_eq h5
 have h6:i0< j0:=by
  have h1:=hWmono U0 hU0sub hU0card
  simp only [χ,hU0card,↓reduceDIte] at h1
  have h7:=(Classical.choose_spec (h0 U0 hU0card)).1
  rw [h1] at h7
  exact h7
 let isoW:=W.orderIsoOfFin hWcard
 let idxα : Fin Nw:=⟨K,by omega⟩
 let idxβ : Fin Nw:=⟨2*K+1,by omega⟩
 let α : Fin N:=(isoW idxα : Fin N)
 let β : Fin N:=(isoW idxβ : Fin N)
 have hαβ : α< β:=isoW.lt_iff_lt.mpr (by change K< 2*K+1;omega)
 let L:Finset (Fin N):=(Iio idxα).image (fun t=>(isoW t:Fin N))
 let M:Finset (Fin N):=(Finset.Ioo idxα idxβ).image (fun t=>(isoW t:Fin N))
 let R:Finset (Fin N):=(Finset.Ioi idxβ).image (fun t=>(isoW t:Fin N))
 have h8:Function.Injective (fun t:Fin Nw=>(isoW t:Fin N)):=fun a b h=>isoW.injective (Subtype.ext h)
 have h9:L.card=K:=by
  rw [card_image_of_injective _ h8,Fin.card_Iio]
 have ha:M.card=K:=by
  rw [card_image_of_injective _ h8,Fin.card_Ioo]
  simp only [idxα,idxβ];omega
 have hb:R.card=K:=by
  rw [card_image_of_injective _ h8,Fin.card_Ioi]
  simp only [idxβ,Nw];omega
 have hc:∀ γ∈L,γ< α:=by
  intro γ hγ;simp only [L,mem_image,Finset.mem_Iio] at hγ
  rcases hγ with ⟨t,ht,rfl⟩;exact isoW.lt_iff_lt.mpr ht
 have hd:∀ γ∈M,α< γ/\γ< β:=by
  intro γ hγ;simp only [M,mem_image,Finset.mem_Ioo] at hγ
  rcases hγ with ⟨t,⟨h1,h2⟩,rfl⟩;exact ⟨isoW.lt_iff_lt.mpr h1,isoW.lt_iff_lt.mpr h2⟩
 have he:∀ γ∈R,β< γ:=by
  intro γ hγ;simp only [R,mem_image,Finset.mem_Ioi] at hγ
  rcases hγ with ⟨t,ht,rfl⟩;exact isoW.lt_iff_lt.mpr ht
 let badCnt : Ω->ℕ:=fun v=>(L.filter fun γ=>v∈B α β γ).card+(M.filter fun γ=>v∈B α β γ).card+(R.filter fun γ=>v∈B α β γ).card
 have hf:(∑ v : Ω,(badCnt v:O))<= (3/10:O)*(K:O)*(Fintype.card Ω : O):=by
  have hg:∀ Pset:Finset (Fin N),(∑ v : Ω,((Pset.filter fun γ=>v∈B α β γ).card:O))=∑ γ∈Pset,((B α β γ).card:O):=by
   intro Pset
   have h1:∀ v : Ω,((Pset.filter fun γ=>v∈B α β γ).card:O)=∑ γ∈Pset,if v∈B α β γ then (1:O) else 0:=by
    intro v;simp [sum_boole]
   simp_rw [h1]
   rw [sum_comm]
   refine sum_congr rfl fun γ _=>?_
   simp
  have hh:∑ v : Ω,(badCnt v:O)=(∑ γ∈L,((B α β γ).card:O))+(∑ γ∈M,((B α β γ).card:O))+(∑ γ∈R,((B α β γ).card:O)):=by
   simp only [badCnt,Nat.cast_add,sum_add_distrib,hg]
  rw [hh]
  have hi:∑ γ∈L,((B α β γ).card:O)<= (K:O)*((1/10:O)*(Fintype.card Ω : O)):=by
   calc
    ∑ γ∈L,((B α β γ).card:O)
     <= ∑ _γ∈L,((1/10:O)*(Fintype.card Ω : O)):=sum_le_sum fun γ hγ=>hB α β γ hαβ (ne_of_lt (hc γ hγ)) (ne_of_lt ((hc γ hγ).trans hαβ))
    _ = (K:O)*((1/10:O)*(Fintype.card Ω : O)):=by simp [h9]
  have hj:∑ γ∈M,((B α β γ).card:O)<= (K:O)*((1/10:O)*(Fintype.card Ω : O)):=by
   calc
    ∑ γ∈M,((B α β γ).card:O)
     <= ∑ _γ∈M,((1/10:O)*(Fintype.card Ω : O)):=sum_le_sum fun γ hγ=>hB α β γ hαβ (ne_of_gt (hd γ hγ).1) (ne_of_lt (hd γ hγ).2)
    _ = (K:O)*((1/10:O)*(Fintype.card Ω : O)):=by simp [ha]
  have hk:∑ γ∈R,((B α β γ).card:O)<= (K:O)*((1/10:O)*(Fintype.card Ω : O)):=by
   calc
    ∑ γ∈R,((B α β γ).card:O)
     <= ∑ _γ∈R,((1/10:O)*(Fintype.card Ω : O)):=sum_le_sum fun γ hγ=>hB α β γ hαβ (ne_of_gt (hαβ.trans (he γ hγ))) (ne_of_gt (he γ hγ))
    _ = (K:O)*((1/10:O)*(Fintype.card Ω : O)):=by simp [hb]
  linarith
 have hl:∃ v : Ω,(badCnt v:O)<= (3/10:O)*(K:O):=by
  by_contra hall
  push Not at hall
  have hgt:(3/10:O)*(K:O)*(Fintype.card Ω : O)< ∑ v : Ω,(badCnt v:O):=by
   have hn:(univ:Finset Ω).Nonempty:=Finset.univ_nonempty
   calc
    (3/10:O)*(K:O)*(Fintype.card Ω : O)
     = ∑ _v : Ω,(3/10:O)*(K:O):=by simp [mul_comm]
    _ < ∑ v : Ω,(badCnt v:O):=sum_lt_sum_of_nonempty hn (fun v _=>hall v)
  linarith
 obtain ⟨vstar,hvstar⟩:=hl
 let goodL:Finset (Fin N):=L.filter (fun γ=>vstar ∉ B α β γ)
 let goodM:Finset (Fin N):=M.filter (fun γ=>vstar ∉ B α β γ)
 let goodR:Finset (Fin N):=R.filter (fun γ=>vstar ∉ B α β γ)
 have ho:∀ S:Finset (Fin N),(S.filter (fun γ=>vstar ∉ B α β γ)).card+(S.filter (fun γ=>vstar∈B α β γ)).card=S.card:=by
  intro S
  rw [<- card_union_of_disjoint]
  . congr 1;ext γ;simp only [mem_union,mem_filter];tauto
  . rw [disjoint_left];intro γ h1 h2;simp only [mem_filter] at h1 h2;exact h1.2 h2.2
 have hp:m<= goodL.card:=by
  have h1:goodL.card+(L.filter (fun γ=>vstar∈B α β γ)).card=K:=by
   rw [<- h9];exact ho L
  have hq:((L.filter (fun γ=>vstar∈B α β γ)).card:O)<= (3/10:O)*(K:O):=by
   have:(L.filter (fun γ=>vstar∈B α β γ)).card<= badCnt vstar:=by simp [badCnt];omega
   exact (Nat.cast_le.mpr this).trans hvstar
  have hmR:(m:O)<= (goodL.card:O):=by
   have h1R:(goodL.card:O)+((L.filter (fun γ=>vstar∈B α β γ)).card:O)=(K:O):=by
    exact_mod_cast h1
   have hKR:(K:O)=2*(m:O):=by simp [K]
   linarith
  exact Nat.cast_le.mp hmR
 have hr:m<= goodM.card:=by
  have h1:goodM.card+(M.filter (fun γ=>vstar∈B α β γ)).card=K:=by
   rw [<- ha];exact ho M
  have hs:((M.filter (fun γ=>vstar∈B α β γ)).card:O)<= (3/10:O)*(K:O):=by
   have:(M.filter (fun γ=>vstar∈B α β γ)).card<= badCnt vstar:=by simp [badCnt];omega
   exact (Nat.cast_le.mpr this).trans hvstar
  have hmR:(m:O)<= (goodM.card:O):=by
   have h1R:(goodM.card:O)+((M.filter (fun γ=>vstar∈B α β γ)).card:O)=(K:O):=by
    exact_mod_cast h1
   have hKR:(K:O)=2*(m:O):=by simp [K]
   linarith
  exact Nat.cast_le.mp hmR
 have hu:m<= goodR.card:=by
  have h1:goodR.card+(R.filter (fun γ=>vstar∈B α β γ)).card=K:=by
   rw [<- hb];exact ho R
  have hw:((R.filter (fun γ=>vstar∈B α β γ)).card:O)<= (3/10:O)*(K:O):=by
   have:(R.filter (fun γ=>vstar∈B α β γ)).card<= badCnt vstar:=by simp [badCnt]
   exact (Nat.cast_le.mpr this).trans hvstar
  have hmR:(m:O)<= (goodR.card:O):=by
   have h1R:(goodR.card:O)+((R.filter (fun γ=>vstar∈B α β γ)).card:O)=(K:O):=by
    exact_mod_cast h1
   have hKR:(K:O)=2*(m:O):=by simp [K]
   linarith
  exact Nat.cast_le.mp hmR
 obtain ⟨L',hL'sub,hL'card⟩:=Finset.exists_subset_card_eq (show i0.val<= goodL.card by omega)
 obtain ⟨M',hM'sub,hM'card⟩:=Finset.exists_subset_card_eq (show j0.val-i0.val-1<= goodM.card by omega)
 obtain ⟨R',hR'sub,hR'card⟩:=Finset.exists_subset_card_eq (show m-1-j0.val<= goodR.card by omega)
 have hy:∀ x∈L',x< α:=fun x hx=>hc x (filter_subset _ _ (hL'sub hx))
 have hz:∀ x∈M',α< x/\x< β:=fun x hx=>hd x (filter_subset _ _ (hM'sub hx))
 have hA:∀ x∈R',β< x:=fun x hx=>he x (filter_subset _ _ (hR'sub hx))
 let U:Finset (Fin N):=L' ∪ ({α} ∪ (M' ∪ ({β} ∪ R')))
 have hC:U⊆W:=by
  intro x hx
  simp only [U,mem_union,mem_singleton] at hx
  rcases hx with h | rfl | h | rfl | h
  .
   have:=filter_subset _ _ (hL'sub h)
   simp only [L,mem_image] at this;rcases this with ⟨t,_,rfl⟩;exact (isoW t).2
  . exact (isoW idxα).2
  .
   have:=filter_subset _ _ (hM'sub h)
   simp only [M,mem_image] at this;rcases this with ⟨t,_,rfl⟩;exact (isoW t).2
  . exact (isoW idxβ).2
  .
   have:=filter_subset _ _ (hR'sub h)
   simp only [R,mem_image] at this;rcases this with ⟨t,_,rfl⟩;exact (isoW t).2
 have hD:Disjoint ({β} : Finset (Fin N)) R':=by
  rw [Finset.disjoint_singleton_left];intro h;exact absurd (hA β h) (lt_irrefl _)
 have hE:Disjoint M' ({β} ∪ R'):=by
  rw [disjoint_left];intro x hx h2
  simp only [mem_union,mem_singleton] at h2
  rcases h2 with hxb | hR
  . rw [hxb] at hx;exact absurd (hz β hx).2 (lt_irrefl _)
  . exact absurd ((hz x hx).2.trans (hA x hR)) (lt_irrefl _)
 have hF:Disjoint ({α} : Finset (Fin N)) (M' ∪ ({β} ∪ R')):=by
  rw [Finset.disjoint_singleton_left];intro h2
  simp only [mem_union,mem_singleton] at h2
  rcases h2 with hM | hab | hR
  . exact absurd (hz α hM).1 (lt_irrefl _)
  . exact absurd (hab ▸ hαβ) (lt_irrefl _)
  . exact absurd (hαβ.trans (hA α hR)) (lt_irrefl _)
 have hG:Disjoint L' ({α} ∪ (M' ∪ ({β} ∪ R'))):=by
  rw [disjoint_left];intro x hx h2
  simp only [mem_union,mem_singleton] at h2
  rcases h2 with hxa | hM | hxb | hR
  . rw [hxa] at hx;exact absurd (hy α hx) (lt_irrefl _)
  . exact absurd ((hy x hx).trans (hz x hM).1) (lt_irrefl _)
  . rw [hxb] at hx;exact absurd ((hy β hx).trans hαβ) (lt_irrefl _)
  . exact absurd (((hy x hx).trans hαβ).trans (hA x hR)) (lt_irrefl _)
 have hH:U.card=m:=by
  simp only [U]
  rw [card_union_of_disjoint hG,card_union_of_disjoint hF,card_union_of_disjoint hE,card_union_of_disjoint hD,card_singleton,card_singleton,hL'card,hM'card,hR'card]
  have hI:i0.val< j0.val:=h6
  omega
 have hα_pos:(U.orderIsoOfFin hH i0:Fin N)=α:=by
  apply xL hH (by simp [U])
  have hJ:U.filter (fun x=>x< α)=L':=by
   ext x
   simp only [U,mem_filter,mem_union,mem_singleton]
   constructor
   .
    rintro ⟨hL | rfl | hM | rfl | hR,hlt⟩
    . exact hL
    . exact absurd hlt (lt_irrefl _)
    . exact absurd (hlt.trans (hz x hM).1) (lt_irrefl _)
    . exact absurd (hlt.trans hαβ) (lt_irrefl _)
    . exact absurd ((hlt.trans hαβ).trans (hA x hR)) (lt_irrefl _)
   . intro hL;exact ⟨Or.inl hL,hy x hL⟩
  rw [hJ,hL'card]
 have hβ_pos:(U.orderIsoOfFin hH j0:Fin N)=β:=by
  apply xL hH (by simp [U])
  have hJ:U.filter (fun x=>x< β)=L' ∪ ({α} ∪ M'):=by
   ext x
   simp only [U,mem_filter,mem_union,mem_singleton]
   constructor
   .
    rintro ⟨hL | rfl | hM | rfl | hR,hlt⟩
    . exact Or.inl hL
    . exact Or.inr (Or.inl rfl)
    . exact Or.inr (Or.inr hM)
    . exact absurd hlt (lt_irrefl _)
    . exact absurd (hlt.trans (hA x hR)) (lt_irrefl _)
   .
    rintro (hL | rfl | hM)
    . exact ⟨Or.inl hL,(hy x hL).trans hαβ⟩
    . exact ⟨Or.inr (Or.inl rfl),hαβ⟩
    . exact ⟨Or.inr (Or.inr (Or.inl hM)),(hz x hM).2⟩
  have hK:Disjoint ({α} : Finset (Fin N)) M':=Disjoint.mono_right (Finset.subset_union_left) hF
  have hN:Disjoint L' ({α} ∪ M'):=Disjoint.mono_right (Finset.union_subset_union_right Finset.subset_union_left) hG
  rw [hJ,card_union_of_disjoint hN,card_union_of_disjoint hK,card_singleton,hL'card,hM'card]
  have hI:i0.val< j0.val:=h6
  omega
 have hO:=hWmono U hC hH
 simp only [χ,hH,↓reduceDIte] at hO
 have h7:=(Classical.choose_spec (h0 U hH)).2
 rw [hO] at h7
 obtain ⟨γ,hγU,hγα,hγβ,hv_bad⟩:=h7 vstar
 dsimp only at hγα hγβ hv_bad
 rw [hα_pos] at hγα hv_bad
 rw [hβ_pos] at hγβ hv_bad
 simp only [U,mem_union,mem_singleton] at hγU
 rcases hγU with hL | rfl | hM | rfl | hR
 . exact (mem_filter.mp (hL'sub hL)).2 hv_bad
 . exact hγα rfl
 . exact (mem_filter.mp (hM'sub hM)).2 hv_bad
 . exact hγβ rfl
 . exact (mem_filter.mp (hR'sub hR)).2 hv_bad
lemma xN {t q : ℕ} (g:Fin t->O) (i:Fin q):∑ u:Fin q->Fin t,g (u i)=((t:O) ^ (q-1))*∑ x:Fin t,g x:=by
 let equiv:(Fin q->Fin t) ≃ Fin t × ({j:Fin q // j≠i}->Fin t) :=
  {
   toFun:=fun u=>(u i,fun j=>u j.1)
   invFun:=fun p j=>if h:j=i then p.1 else p.2 ⟨j,h⟩
   left_inv:=fun u=>by ext j;by_cases h:j=i <;> simp [h]
   right_inv:=fun ⟨x,r⟩=>Prod.ext (by simp) (funext fun ⟨j,hj⟩=>by simp [hj]) }
 rw [<- Equiv.sum_comp equiv.symm]
 simp only [equiv,Equiv.coe_fn_symm_mk,↓reduceDIte]
 rw [Fintype.sum_prod_type]
 simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun]
 have h0:Fintype.card {j:Fin q // j≠i}=q-1:=by
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  have h1:Fintype.card {j:Fin q // j=i}=1:=Fintype.card_unique
  omega
 rw [h0,Fintype.card_fin,Nat.cast_pow,mul_sum]
lemma xO {t q : ℕ} (g:Fin t->O) {i j:Fin q} (hij:i≠j) (hzero:∑ x:Fin t,g x=0):∑ u:Fin q->Fin t,g (u i)*g (u j)=0:=by
 let equiv:(Fin q->Fin t) ≃ Fin t × ({k:Fin q // k≠i}->Fin t) :=
  {
   toFun:=fun u=>(u i,fun k=>u k.1)
   invFun:=fun p k=>if h:k=i then p.1 else p.2 ⟨k,h⟩
   left_inv:=fun u=>by ext k;by_cases h:k=i <;> simp [h]
   right_inv:=fun ⟨x,r⟩=>Prod.ext (by simp) (funext fun ⟨k,hk⟩=>by simp [hk]) }
 rw [<- Equiv.sum_comp equiv.symm]
 simp only [equiv,Equiv.coe_fn_symm_mk,↓reduceDIte,hij.symm]
 rw [Fintype.sum_prod_type_right]
 refine sum_eq_zero fun r _=>?_
 dsimp only
 rw [<- sum_mul,hzero,zero_mul]
lemma xP {t q : ℕ} (ht:0< t) (hq:0< q) (μ : Fin t->O) (h0:∀ x,0<= μ x) (h1:∀ x,μ x<= 1) (η : O) (hη : 0< η) :
  let avg:O:=(∑ x:Fin t,μ x)/(t:O)
  ((univ.filter fun u:Fin q->Fin t=>(∑ i:Fin q,μ (u i))/(q:O)< avg - η).card:O)<= (1/(4*(q:O)*η ^ 2))*(Fintype.card (Fin q->Fin t):O):=by
 intro avg
 have h2:(0:O)< (t:O):=Nat.cast_pos.mpr ht
 have h3:(0:O)< (q:O):=Nat.cast_pos.mpr hq
 let f:Fin t->O:=fun x=>μ x-avg
 have h4:∑ x:Fin t,f x=0:=by
  simp only [f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,avg]
  field_simp
  ring
 have h5:∑ x:Fin t,(f x) ^ 2<= (t:O)/4:=by
  have h6:∑ x:Fin t,(μ x) ^ 2<= ∑ x:Fin t,μ x:=sum_le_sum fun x _=>by nlinarith [h0 x,h1 x]
  have h7:∑ x:Fin t,(f x) ^ 2=(∑ x:Fin t,(μ x) ^ 2)-(t:O)*avg ^ 2:=by
   have h1':∀ x:Fin t,(f x) ^ 2=(μ x) ^ 2-2*avg*μ x+avg ^ 2:=fun x=>by
    simp only [f];ring
   simp_rw [h1',sum_add_distrib,sum_sub_distrib,<- mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have h8:∑ x:Fin t,μ x=(t:O)*avg:=by
    simp only [avg];field_simp
   rw [h8];ring
  have h8:∑ x:Fin t,μ x=(t:O)*avg:=by
   simp only [avg];field_simp
  have h9:avg-avg ^ 2<= 1/4:=by nlinarith [sq_nonneg (avg-1/2)]
  nlinarith
 have ha:∑ u:Fin q->Fin t,(∑ i:Fin q,f (u i)) ^ 2<= ((q:O)/4)*((t:O) ^ q):=by
  have h7:∑ u:Fin q->Fin t,(∑ i:Fin q,f (u i)) ^ 2=∑ i:Fin q,∑ j:Fin q,∑ u:Fin q->Fin t,f (u i)*f (u j):=by
   have hsq:∀ u:Fin q->Fin t,(∑ i:Fin q,f (u i)) ^ 2=∑ i:Fin q,∑ j:Fin q,f (u i)*f (u j):=fun u=>by
    rw [sq,Finset.sum_mul_sum]
   simp_rw [hsq]
   rw [sum_comm]
   refine sum_congr rfl fun i _=>sum_comm
  rw [h7]
  have hb:∀ i:Fin q,(∑ j:Fin q,∑ u:Fin q->Fin t,f (u i)*f (u j))=∑ u:Fin q->Fin t,(f (u i)) ^ 2:=by
   intro i
   rw [sum_eq_single i]
   . refine sum_congr rfl fun u _=>by ring
   . intro j _ hji;exact xO f (Ne.symm hji) h4
   . intro hi;exact absurd (mem_univ i) hi
  simp_rw [hb,xN (fun x=>(f x) ^ 2)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc:(t:O) ^ (q-1)*(t:O)=(t:O) ^ q:=by
   cases q with
   | zero=>omega
   | succ q'=>simp [pow_succ]
  calc
   (q:O)*((t:O) ^ (q-1)*∑ x:Fin t,(f x) ^ 2)
    <= (q:O)*((t:O) ^ (q-1)*((t:O)/4)):=by
     exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h5 (pow_nonneg h2.le _)) h3.le
   _ = ((q:O)/4)*((t:O) ^ (q-1)*(t:O)):=by ring
   _ = ((q:O)/4)*(t:O) ^ q:=by rw [hc]
 let Bad:=univ.filter fun u:Fin q->Fin t=>(∑ i:Fin q,μ (u i))/(q:O)< avg - η
 have hd:(Bad.card:O)*((q:O)*η) ^ 2<= ∑ u:Fin q->Fin t,(∑ i:Fin q,f (u i)) ^ 2:=by
  calc
   (Bad.card:O)*((q:O)*η) ^ 2
    = ∑ _u∈Bad,((q:O)*η) ^ 2:=by simp
   _ <= ∑ u∈Bad,(∑ i:Fin q,f (u i)) ^ 2:=by
     refine sum_le_sum fun u hu=>?_
     have hlt:(∑ i:Fin q,μ (u i))/(q:O)< avg - η:=(mem_filter.mp hu).2
     have he:∑ i:Fin q,μ (u i)< (q:O)*(avg - η):=by
      have:=(div_lt_iff₀ h3).mp hlt;linarith
     have hf:∑ i:Fin q,f (u i)=(∑ i:Fin q,μ (u i))-(q:O)*avg:=by
      simp [f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
     have hg:∑ i:Fin q,f (u i)< -((q:O)*η):=by linarith
     nlinarith [mul_pos h3 hη]
   _ <= ∑ u:Fin q->Fin t,(∑ i:Fin q,f (u i)) ^ 2:=sum_le_univ_sum_of_nonneg fun u=>sq_nonneg _
 have hh:(Fintype.card (Fin q->Fin t):O)=(t:O) ^ q:=by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
 rw [hh]
 have hj:0< 4*(q:O)*η ^ 2:=by positivity
 rw [one_div,inv_mul_eq_div,le_div_iff₀ hj]
 have hk:(Bad.card:O)*((q:O)*η) ^ 2<= ((q:O)/4)*(t:O) ^ q:=hd.trans ha
 have hq2:(q:O)*((Bad.card:O)*(4*(q:O)*η ^ 2))<= (q:O)*(t:O) ^ q:=by
  linarith
 exact le_of_mul_le_mul_left hq2 h3
lemma xQ {t q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (ht:0< t) (hq:0< q) (η : O) (hη : 0< η) (F : ι->Fin t->O) (h0:∀ idx x,0<= F idx x) (h1:∀ idx x,F idx x<= 1) (hcard_le:(Fintype.card ι : O)<= (4/10:O)*(q:O)*η ^ 2) :
  let B:Finset (Fin q->Fin t):=univ.filter fun u=>∃ idx : ι,(∑ i:Fin q,F idx (u i))/(q:O)< (∑ x:Fin t,F idx x)/(t:O) - η
  (B.card:O)<= (1/10:O)*(Fintype.card (Fin q->Fin t):O):=by
 classical
 intro B
 let B_idx : ι->Finset (Fin q->Fin t):=fun idx=>univ.filter fun u=>(∑ i:Fin q,F idx (u i))/(q:O)< (∑ x:Fin t,F idx x)/(t:O) - η
 have h2:B⊆univ.biUnion B_idx:=by
  intro u hu
  simp only [B,mem_filter,mem_univ,true_and] at hu
  rcases hu with ⟨idx,hidx⟩
  exact mem_biUnion.mpr ⟨idx,mem_univ _,mem_filter.mpr ⟨mem_univ _,hidx⟩⟩
 have h3:(B.card:O)<= ∑ idx : ι,((B_idx idx).card:O):=by
  have h4:B.card<= ∑ idx : ι,(B_idx idx).card:=(card_le_card h2).trans card_biUnion_le
  exact_mod_cast h4
 have h5:∀ idx : ι,((B_idx idx).card:O)<= (1/(4*(q:O)*η ^ 2))*(Fintype.card (Fin q->Fin t):O):=fun idx=>xP ht hq (F idx) (h0 idx) (h1 idx) η hη
 have h6:0< 4*(q:O)*η ^ 2:=by positivity
 calc
  (B.card:O)
   <= ∑ idx : ι,((B_idx idx).card:O):=h3
  _ <= ∑ _idx : ι,(1/(4*(q:O)*η ^ 2))*(Fintype.card (Fin q->Fin t):O):=sum_le_sum fun idx _=>h5 idx
  _ = ((Fintype.card ι : O)/(4*(q:O)*η ^ 2))*(Fintype.card (Fin q->Fin t):O):=by
    simp [sum_const,card_univ];ring
  _ <= (1/10:O)*(Fintype.card (Fin q->Fin t):O):=by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [div_le_iff₀ h6]
    linarith
noncomputable def xR {N t : ℕ} (A:Fin N->Fin N->Fin N->qa t) (α β γ : Fin N):O:=((A α β γ).card:O)/(t:O) ^ 3
noncomputable def xS {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p : ℕ):O:=by
 classical
 exact (∑ i:Fin q,((univ.filter fun bc:Fin t × Fin t=>(X p α β i,bc.1,bc.2)∈A α β γ).card:O) /
   (t:O) ^ 2)/(q:O)
noncomputable def xT {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p : ℕ):O:=by
 classical
 exact (∑ j:Fin q,((univ.filter fun ac:Fin t × Fin t=>(ac.1,X p β γ j,ac.2)∈A α β γ).card:O) /
   (t:O) ^ 2)/(q:O)
noncomputable def xU {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p : ℕ):O:=by
 classical
 exact (∑ k:Fin q,((univ.filter fun ab:Fin t × Fin t=>(ab.1,ab.2,X p α γ k)∈A α β γ).card:O) /
   (t:O) ^ 2)/(q:O)
noncomputable def xV {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p1 p2 : ℕ):O:=by
 classical
 exact (∑ i:Fin q,∑ j:Fin q,((univ.filter fun c:Fin t=>(X p1 α β i,X p2 β γ j,c)∈A α β γ).card:O) /
   (t:O))/(q:O) ^ 2
noncomputable def xX {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p1 p3 : ℕ):O:=by
 classical
 exact (∑ i:Fin q,∑ k:Fin q,((univ.filter fun b:Fin t=>(X p1 α β i,b,X p3 α γ k)∈A α β γ).card:O) /
   (t:O))/(q:O) ^ 2
noncomputable def xY {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p2 p3 : ℕ):O:=by
 classical
 exact (∑ j:Fin q,∑ k:Fin q,((univ.filter fun a:Fin t=>(a,X p2 β γ j,X p3 α γ k)∈A α β γ).card:O) /
   (t:O))/(q:O) ^ 2
noncomputable def xZ {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (α β γ : Fin N) (p1 p2 p3 : ℕ):O:=by
 classical
 exact (∑ i:Fin q,∑ j:Fin q,∑ k:Fin q,if (X p1 α β i,X p2 β γ j,X p3 α γ k)∈A α β γ then (1:O) else 0)/(q:O) ^ 3
def x4 {N t q : ℕ} (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t) (U:Finset (Fin N)) (d0 η : O) (l : ℕ):Prop:=∀ α∈U,∀ β∈U,∀ γ∈U,α< β->β< γ->(∀ p < l,d0 - η<= xS A X α β γ p/\d0 - η<= xT A X α β γ p/\d0 - η<= xU A X α β γ p)/\(∀ p1 < l,∀ p2 < l,p1≠p2->d0-2*η<= xV A X α β γ p1 p2/\d0-2*η<= xX A X α β γ p1 p2/\d0-2*η<= xY A X α β γ p1 p2)/\(∀ p1 < l,∀ p2 < l,∀ p3 < l,p1≠p2->p2≠p3->p1≠p3->d0-3*η<= xZ A X α β γ p1 p2 p3)
lemma x5 {α : Type*} [Fintype α] (p : α->Prop) [DecidablePred p]:((univ.filter p).card:O)<= (Fintype.card α : O):=by
 exact_mod_cast (card_le_univ (univ.filter p))
lemma x6 (R M_out : ℕ) (hM:3<= M_out):∃ N_in : ℕ,3<= N_in/\∀ {N t q : ℕ},0< t->0< q->∀ (d0 η : O),0< η->(R:O) ^ 2<= (4/10:O)*(q:O)*η ^ 2->∀ (l : ℕ),l< R->∀ (A:Fin N->Fin N->Fin N->qa t),(∀ α β γ : Fin N,α< β->β< γ->d0<= xR A α β γ)->∀ (U:Finset (Fin N)),U.card=N_in->∀ (X : ℕ->Fin N->Fin N->Fin q->Fin t),x4 A X U d0 η l->∃ (U':Finset (Fin N)) (xnew:Fin N->Fin N->Fin q->Fin t),U'⊆U/\U'.card=M_out/\x4 A (fun p=>if p=l then xnew else X p) U' d0 η (l+1):=by
 classical
 obtain ⟨N0,hL32⟩:=xM M_out hM
 refine ⟨max N0 3,le_max_right _ _,?_⟩
 intro N t q ht hq d0 η hη hq_cond l hl A hA U hUcard X hInv
 have:Nonempty (Fin t):=⟨⟨0,ht⟩⟩
 have:Nonempty (Fin q->Fin t):=⟨fun _=>⟨0,ht⟩⟩
 have h0:N0<= U.card:=by rw [hUcard];exact le_max_left _ _
 obtain ⟨U0,hU0sub,hU0card⟩:=Finset.exists_subset_card_eq h0
 let iso:Fin N0 ≃o U0:=U0.orderIsoOfFin hU0card
 let emb:Fin N0->Fin N:=fun i=>(iso i).1
 have h4:StrictMono emb:=fun a b hab=>iso.lt_iff_lt.mpr hab
 have h5:∀ i:Fin N0,emb i∈U:=fun i=>hU0sub (iso i).2
 have h6:(0:O)< (t:O):=Nat.cast_pos.mpr ht
 have h7:(0:O)< (q:O):=Nat.cast_pos.mpr hq
 let ι:=Unit ⊕ Fin l ⊕ Fin l ⊕ (Fin l × Fin l)
 have hcard_ι : (Fintype.card ι : O)<= (4/10:O)*(q:O)*η ^ 2:=by
  have h1:Fintype.card ι=(l+1) ^ 2:=by
   simp only [ι,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_prod]
   ring
  have h2:l+1<= R:=hl
  have h3:((l+1 : ℕ):O) ^ 2<= (R:O) ^ 2:=pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h2) 2
  rw [h1,Nat.cast_pow]
  exact h3.trans hq_cond
 let μ1_ab:Fin N->Fin N->Fin N->Fin t->O:=fun a b c x=>((univ.filter fun bc:Fin t × Fin t=>(x,bc.1,bc.2)∈A a b c).card:O)/(t:O) ^ 2
 let μ1_bc:Fin N->Fin N->Fin N->Fin t->O:=fun a b c y=>((univ.filter fun ac:Fin t × Fin t=>(ac.1,y,ac.2)∈A a b c).card:O)/(t:O) ^ 2
 let μ1_ac:Fin N->Fin N->Fin N->Fin t->O:=fun a b c z=>((univ.filter fun ab:Fin t × Fin t=>(ab.1,ab.2,z)∈A a b c).card:O)/(t:O) ^ 2
 let μ2_ab_from_bc:Fin N->Fin N->Fin N->ℕ->Fin t->O:=fun a b c p x=>(∑ j:Fin q,((univ.filter fun z:Fin t=>(x,X p b c j,z)∈A a b c).card:O)/(t:O))/(q:O)
 let μ2_ab_from_ac:Fin N->Fin N->Fin N->ℕ->Fin t->O:=fun a b c p x=>(∑ k:Fin q,((univ.filter fun y:Fin t=>(x,y,X p a c k)∈A a b c).card:O)/(t:O))/(q:O)
 let μ2_bc_from_ab:Fin N->Fin N->Fin N->ℕ->Fin t->O:=fun a b c p y=>(∑ i:Fin q,((univ.filter fun z:Fin t=>(X p a b i,y,z)∈A a b c).card:O)/(t:O))/(q:O)
 let μ2_bc_from_ac:Fin N->Fin N->Fin N->ℕ->Fin t->O:=fun a b c p y=>(∑ k:Fin q,((univ.filter fun x:Fin t=>(x,y,X p a c k)∈A a b c).card:O)/(t:O))/(q:O)
 let μ2_ac_from_ab:Fin N->Fin N->Fin N->ℕ->Fin t->O:=fun a b c p z=>(∑ i:Fin q,((univ.filter fun y:Fin t=>(X p a b i,y,z)∈A a b c).card:O)/(t:O))/(q:O)
 let μ2_ac_from_bc:Fin N->Fin N->Fin N->ℕ->Fin t->O:=fun a b c p z=>(∑ j:Fin q,((univ.filter fun x:Fin t=>(x,X p b c j,z)∈A a b c).card:O)/(t:O))/(q:O)
 let μ3_ab:Fin N->Fin N->Fin N->ℕ->ℕ->Fin t->O:=fun a b c p2 p3 x=>(∑ j:Fin q,∑ k:Fin q,if (x,X p2 b c j,X p3 a c k)∈A a b c then (1:O) else 0)/(q:O) ^ 2
 let μ3_bc:Fin N->Fin N->Fin N->ℕ->ℕ->Fin t->O:=fun a b c p1 p3 y=>(∑ i:Fin q,∑ k:Fin q,if (X p1 a b i,y,X p3 a c k)∈A a b c then (1:O) else 0)/(q:O) ^ 2
 let μ3_ac:Fin N->Fin N->Fin N->ℕ->ℕ->Fin t->O:=fun a b c p1 p2 z=>(∑ i:Fin q,∑ j:Fin q,if (X p1 a b i,X p2 b c j,z)∈A a b c then (1:O) else 0)/(q:O) ^ 2
 let Ffam:Fin N0->Fin N0->Fin N0->ι->Fin t->O:=fun i j k idx =>
  let a:=emb i;let b:=emb j;let c:=emb k
  if j< k then
   match idx with
   | Sum.inl ()=>μ1_ab a b c
   | Sum.inr (Sum.inl p)=>μ2_ab_from_bc a b c p.val
   | Sum.inr (Sum.inr (Sum.inl p))=>μ2_ab_from_ac a b c p.val
   | Sum.inr (Sum.inr (Sum.inr (p2,p3)))=>μ3_ab a b c p2.val p3.val
  else if i< k then
   match idx with
   | Sum.inl ()=>μ1_ac a c b
   | Sum.inr (Sum.inl p)=>μ2_ac_from_ab a c b p.val
   | Sum.inr (Sum.inr (Sum.inl p))=>μ2_ac_from_bc a c b p.val
   | Sum.inr (Sum.inr (Sum.inr (p1,p2)))=>μ3_ac a c b p1.val p2.val
  else
   match idx with
   | Sum.inl ()=>μ1_bc c a b
   | Sum.inr (Sum.inl p)=>μ2_bc_from_ab c a b p.val
   | Sum.inr (Sum.inr (Sum.inl p))=>μ2_bc_from_ac c a b p.val
   | Sum.inr (Sum.inr (Sum.inr (p1,p3)))=>μ3_bc c a b p1.val p3.val
 have h8:∀ i j k idx x,0<= Ffam i j k idx x/\Ffam i j k idx x<= 1:=by
  have h9:∀ (P:Fin t × Fin t->Prop) [DecidablePred P],0<= ((univ.filter P).card:O)/(t:O) ^ 2/\((univ.filter P).card:O)/(t:O) ^ 2<= 1:=by
   intro P _;refine ⟨by positivity,?_⟩
   rw [div_le_one (by positivity)]
   have:=x5 P
   simpa [Fintype.card_prod,Fintype.card_fin,sq] using this
  have hc:∀ (P:Fin q->Fin t->Prop) [∀ u,DecidablePred (P u)],0<= (∑ u:Fin q,((univ.filter (P u)).card:O)/(t:O))/(q:O)/\(∑ u:Fin q,((univ.filter (P u)).card:O)/(t:O))/(q:O)<= 1:=by
   intro P _
   refine ⟨div_nonneg (sum_nonneg fun _ _=>by positivity) h7.le,?_⟩
   rw [div_le_one h7]
   calc
    ∑ u:Fin q,((univ.filter (P u)).card:O)/(t:O)
     <= ∑ _u:Fin q,(1:O):=sum_le_sum fun u _=>by
      rw [div_le_one h6]
      simpa [Fintype.card_fin] using x5 (P u)
    _ = (q:O):=by simp
  have hd:∀ (P:Fin q->Fin q->Prop) [∀ u v,Decidable (P u v)],0<= (∑ u:Fin q,∑ v:Fin q,if P u v then (1:O) else 0)/(q:O) ^ 2/\(∑ u:Fin q,∑ v:Fin q,if P u v then (1:O) else 0)/(q:O) ^ 2<= 1:=by
   intro P _
   refine ⟨div_nonneg (sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num) (by positivity),?_⟩
   rw [div_le_one (by positivity)]
   calc
    ∑ u:Fin q,∑ v:Fin q,(if P u v then (1:O) else 0)
     <= ∑ _u:Fin q,∑ _v:Fin q,(1:O):=sum_le_sum fun _ _=>sum_le_sum fun _ _=>by split_ifs <;> norm_num
    _ = (q:O) ^ 2:=by simp [sq]
  intro i j k idx x
  simp only [Ffam]
  split_ifs <;> rcases idx with ⟨⟩ | p | p | ⟨p1,p2⟩
  . exact h9 _
  . exact hc _
  . exact hc _
  . exact hd _
  . exact h9 _
  . exact hc _
  . exact hc _
  . exact hd _
  . exact h9 _
  . exact hc _
  . exact hc _
  . exact hd _
 let B:Fin N0->Fin N0->Fin N0->Finset (Fin q->Fin t):=fun i j k=>univ.filter fun u=>∃ idx : ι,(∑ r:Fin q,Ffam i j k idx (u r))/(q:O) <
    (∑ x:Fin t,Ffam i j k idx x)/(t:O) - η
 have hB:∀ i j k:Fin N0,i< j->k≠i->k≠j->((B i j k).card:O)<= (1/10:O)*(Fintype.card (Fin q->Fin t):O):=fun i j k _ _ _=>xQ ht hq η hη (Ffam i j k)
   (fun idx x=>(h8 i j k idx x).1) (fun idx x=>(h8 i j k idx x).2) hcard_ι
 obtain ⟨W,xW,hWcard,hWgood⟩:=hL32 B hB
 let U':Finset (Fin N):=W.image emb
 have he:U'⊆U:=by
  intro v hv;simp only [U',mem_image] at hv;rcases hv with ⟨i,_,rfl⟩;exact h5 i
 have hf:U'.card=M_out:=by
  rw [card_image_of_injective _ h4.injective,hWcard]
 let xnew:Fin N->Fin N->Fin q->Fin t:=fun a b=>if ha:a∈U0 then if hb:b∈U0 then xW (iso.symm ⟨a,ha⟩) (iso.symm ⟨b,hb⟩)
  else fun _=>⟨0,ht⟩ else fun _=>⟨0,ht⟩
 have hh:∀ i j:Fin N0,xnew (emb i) (emb j)=xW i j:=by
  intro i j
  have hi:emb i∈U0:=(iso i).2
  have hj:emb j∈U0:=(iso j).2
  have h1:iso.symm ⟨emb i,hi⟩=i:=by simp [emb]
  have h2:iso.symm ⟨emb j,hj⟩=j:=by simp [emb]
  simp only [xnew,hi,hj,↓reduceDIte,h1,h2]
 let X' : ℕ->Fin N->Fin N->Fin q->Fin t:=fun p=>if p=l then xnew else X p
 have hk:∀ a b c:Fin N,(∑ x:Fin t,μ1_ab a b c x)/(t:O)=xR A a b c:=by
  intro a b c
  simp only [μ1_ab,xR,<- sum_div,div_div,show (t:O) ^ 2*(t:O)=(t:O) ^ 3 by ring]
  congr 1
  have hm:(∑ x:Fin t,((univ.filter fun bc:Fin t × Fin t=>(x,bc.1,bc.2)∈A a b c).card:O))=∑ x:Fin t,∑ y:Fin t,∑ z:Fin t,if (x,y,z)∈A a b c then (1:O) else 0:=by
   refine sum_congr rfl fun x _=>?_
   rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
   refine sum_congr rfl fun y _=>sum_congr rfl fun z _=>by split_ifs <;> simp
  rw [hm]
  have hn:((A a b c).card:O)=∑ p:Fin t × Fin t × Fin t,if p∈A a b c then (1:O) else 0:=by
   rw [<- sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter];simp
  rw [hn,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=>by rw [Fintype.sum_prod_type]
 have ho:∀ a b c:Fin N,(∑ y:Fin t,μ1_bc a b c y)/(t:O)=xR A a b c:=by
  intro a b c
  simp only [μ1_bc,xR,<- sum_div,div_div,show (t:O) ^ 2*(t:O)=(t:O) ^ 3 by ring]
  congr 1
  have hm:(∑ y:Fin t,((univ.filter fun ac:Fin t × Fin t=>(ac.1,y,ac.2)∈A a b c).card:O))=∑ y:Fin t,∑ x:Fin t,∑ z:Fin t,if (x,y,z)∈A a b c then (1:O) else 0:=by
   refine sum_congr rfl fun y _=>?_
   rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
   refine sum_congr rfl fun x _=>sum_congr rfl fun z _=>by split_ifs <;> simp
  rw [hm,sum_comm]
  have hn:((A a b c).card:O)=∑ p:Fin t × Fin t × Fin t,if p∈A a b c then (1:O) else 0:=by
   rw [<- sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter];simp
  rw [hn,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=>by rw [Fintype.sum_prod_type]
 have hr:∀ a b c:Fin N,(∑ z:Fin t,μ1_ac a b c z)/(t:O)=xR A a b c:=by
  intro a b c
  simp only [μ1_ac,xR,<- sum_div,div_div,show (t:O) ^ 2*(t:O)=(t:O) ^ 3 by ring]
  congr 1
  have hm:(∑ z:Fin t,((univ.filter fun ab:Fin t × Fin t=>(ab.1,ab.2,z)∈A a b c).card:O))=∑ z:Fin t,∑ x:Fin t,∑ y:Fin t,if (x,y,z)∈A a b c then (1:O) else 0:=by
   refine sum_congr rfl fun z _=>?_
   rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
   refine sum_congr rfl fun x _=>sum_congr rfl fun y _=>by split_ifs <;> simp
  rw [hm,sum_comm]
  have hn:((A a b c).card:O)=∑ p:Fin t × Fin t × Fin t,if p∈A a b c then (1:O) else 0:=by
   rw [<- sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter];simp
  rw [hn,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=>?_
  rw [Fintype.sum_prod_type,sum_comm]
 have hs:∀ a b c p,(∑ x:Fin t,μ2_ab_from_bc a b c p x)/(t:O)=xT A X a b c p:=by
  intro a b c p
  simp only [μ2_ab_from_bc,xT]
  rw [<- sum_div,div_right_comm]
  congr 1
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _=>?_
  rw [<- sum_div,div_div,<- sq]
  congr 1
  rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=>?_
  rw [card_filter,Nat.cast_sum]
 have hu:∀ a b c p,(∑ x:Fin t,μ2_ab_from_ac a b c p x)/(t:O)=xU A X a b c p:=by
  intro a b c p
  simp only [μ2_ab_from_ac,xU]
  rw [<- sum_div,div_right_comm]
  congr 1
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun k _=>?_
  rw [<- sum_div,div_div,<- sq]
  congr 1
  rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=>?_
  rw [card_filter,Nat.cast_sum]
 have hw:∀ a b c p,(∑ y:Fin t,μ2_bc_from_ab a b c p y)/(t:O)=xS A X a b c p:=by
  intro a b c p
  simp only [μ2_bc_from_ab,xS]
  rw [<- sum_div,div_right_comm]
  congr 1
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _=>?_
  rw [<- sum_div,div_div,<- sq]
  congr 1
  rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _=>?_
  rw [card_filter,Nat.cast_sum]
 have hx:∀ a b c p,(∑ y:Fin t,μ2_bc_from_ac a b c p y)/(t:O)=xU A X a b c p:=by
  intro a b c p
  simp only [μ2_bc_from_ac,xU]
  rw [<- sum_div,div_right_comm]
  congr 1
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun k _=>?_
  rw [<- sum_div,div_div,<- sq]
  congr 1
  rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _=>?_
  rw [card_filter,Nat.cast_sum]
 have hy:∀ a b c p,(∑ z:Fin t,μ2_ac_from_ab a b c p z)/(t:O)=xS A X a b c p:=by
  intro a b c p
  simp only [μ2_ac_from_ab,xS]
  rw [<- sum_div,div_right_comm]
  congr 1
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _=>?_
  rw [<- sum_div,div_div,<- sq]
  congr 1
  rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun z _=>?_
  rw [card_filter,Nat.cast_sum]
 have hz:∀ a b c p,(∑ z:Fin t,μ2_ac_from_bc a b c p z)/(t:O)=xT A X a b c p:=by
  intro a b c p
  simp only [μ2_ac_from_bc,xT]
  rw [<- sum_div,div_right_comm]
  congr 1
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _=>?_
  rw [<- sum_div,div_div,<- sq]
  congr 1
  rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun z _=>?_
  rw [card_filter,Nat.cast_sum]
 have hC:∀ a b c p2 p3,(∑ x:Fin t,μ3_ab a b c p2 p3 x)/(t:O)=xY A X a b c p2 p3:=by
  intro a b c p2 p3
  simp only [μ3_ab,xY,<- sum_div,div_div,mul_comm ((q:O) ^ 2) (t:O)]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _=>?_
  rw [sum_comm]
  refine sum_congr rfl fun k _=>?_
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _=>by split_ifs <;> simp
 have hD:∀ a b c p1 p3,(∑ y:Fin t,μ3_bc a b c p1 p3 y)/(t:O)=xX A X a b c p1 p3:=by
  intro a b c p1 p3
  simp only [μ3_bc,xX,<- sum_div,div_div,mul_comm ((q:O) ^ 2) (t:O)]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _=>?_
  rw [sum_comm]
  refine sum_congr rfl fun k _=>?_
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun y _=>by split_ifs <;> simp
 have hE:∀ a b c p1 p2,(∑ z:Fin t,μ3_ac a b c p1 p2 z)/(t:O)=xV A X a b c p1 p2:=by
  intro a b c p1 p2
  simp only [μ3_ac,xV,<- sum_div,div_div,mul_comm ((q:O) ^ 2) (t:O)]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _=>?_
  rw [sum_comm]
  refine sum_congr rfl fun j _=>?_
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun z _=>by split_ifs <;> simp
 refine ⟨U',xnew,he,hf,?_⟩
 intro α hα β hβ γ hγ hαβ hβγ
 simp only [U',mem_image] at hα hβ hγ
 rcases hα with ⟨i,hiW,rfl⟩
 rcases hβ with ⟨j,hjW,rfl⟩
 rcases hγ with ⟨k,hkW,rfl⟩
 have hij:i< j:=h4.lt_iff_lt.mp hαβ
 have hjk:j< k:=h4.lt_iff_lt.mp hβγ
 have hik:i< k:=hij.trans hjk
 have hF:∀ idx : ι,(∑ x:Fin t,Ffam i j k idx x)/(t:O) - η<= (∑ r:Fin q,Ffam i j k idx (xW i j r))/(q:O):=by
  intro idx
  have hG:=hWgood i hiW j hjW hij k hkW (ne_of_gt hik) (ne_of_gt hjk)
  simp only [B,mem_filter,mem_univ,true_and,not_exists,not_lt] at hG
  exact hG idx
 have hH:∀ idx : ι,(∑ x:Fin t,Ffam i k j idx x)/(t:O) - η<= (∑ r:Fin q,Ffam i k j idx (xW i k r))/(q:O):=by
  intro idx
  have hG:=hWgood i hiW k hkW hik j hjW (ne_of_gt hij) (ne_of_lt hjk)
  simp only [B,mem_filter,mem_univ,true_and,not_exists,not_lt] at hG
  exact hG idx
 have hI:∀ idx : ι,(∑ x:Fin t,Ffam j k i idx x)/(t:O) - η<= (∑ r:Fin q,Ffam j k i idx (xW j k r))/(q:O):=by
  intro idx
  have hG:=hWgood j hjW k hkW hjk i hiW (ne_of_lt hij) (ne_of_lt hik)
  simp only [B,mem_filter,mem_univ,true_and,not_exists,not_lt] at hG
  exact hG idx
 have hJ:=hInv (emb i) (h5 i) (emb j) (h5 j) (emb k) (h5 k) hαβ hβγ
 have hK:d0<= xR A (emb i) (emb j) (emb k):=hA _ _ _ hαβ hβγ
 refine ⟨?_,?_,?_⟩
 ·
  intro p hp
  by_cases hpl:p=l
  .
   subst hpl
   refine ⟨?_,?_,?_⟩
   .
    have h1:=hF (Sum.inl ())
    simp only [Ffam,hjk,↓reduceIte] at h1
    rw [hk] at h1
    have heq:xS A X' (emb i) (emb j) (emb k) p=(∑ r:Fin q,μ1_ab (emb i) (emb j) (emb k) (xW i j r))/(q:O):=by
     simp [xS,μ1_ab,X',hh]
    linarith
   .
    have h1:=hI (Sum.inl ())
    have h1' : ¬ k< i:=not_lt.mpr hik.le
    have h2' : ¬ j< i:=not_lt.mpr hij.le
    simp only [Ffam,h1',h2',↓reduceIte] at h1
    rw [ho] at h1
    have heq:xT A X' (emb i) (emb j) (emb k) p=(∑ r:Fin q,μ1_bc (emb i) (emb j) (emb k) (xW j k r))/(q:O):=by
     simp [xT,μ1_bc,X',hh]
    linarith
   .
    have h1:=hH (Sum.inl ())
    have h1' : ¬ k< j:=not_lt.mpr hjk.le
    simp only [Ffam,h1',hij,↓reduceIte] at h1
    rw [hr] at h1
    have heq:xU A X' (emb i) (emb j) (emb k) p=(∑ r:Fin q,μ1_ac (emb i) (emb j) (emb k) (xW i k r))/(q:O):=by
     simp [xU,μ1_ac,X',hh]
    linarith
  .
   have hL:p< l:=by omega
   have h1:=hJ.1 p hL
   simp only [xS,xT,xU,hpl,↓reduceIte] at h1 ⊢
   exact h1
 ·
  intro p1 hp1 p2 hp2 hne
  by_cases h1l:p1=l
  .
   subst p1
   have hN:p2< l:=by omega
   have hO:p2≠l:=Ne.symm hne
   refine ⟨?_,?_,?_⟩
   .
    have hg:=hF (Sum.inr (Sum.inl ⟨p2,hN⟩))
    simp only [Ffam,hjk,↓reduceIte] at hg
    rw [hs] at hg
    have heq:xV A X' (emb i) (emb j) (emb k) l p2=(∑ r:Fin q,μ2_ab_from_bc (emb i) (emb j) (emb k) p2 (xW i j r))/(q:O):=by
     simp only [xV,μ2_ab_from_bc,X',↓reduceIte,hO,hh,<- sum_div,div_div]
     congr 1;ring
    linarith [(hJ.1 p2 hN).2.1]
   .
    have hg:=hF (Sum.inr (Sum.inr (Sum.inl ⟨p2,hN⟩)))
    simp only [Ffam,hjk,↓reduceIte] at hg
    rw [hu] at hg
    have heq:xX A X' (emb i) (emb j) (emb k) l p2=(∑ r:Fin q,μ2_ab_from_ac (emb i) (emb j) (emb k) p2 (xW i j r))/(q:O):=by
     simp only [xX,μ2_ab_from_ac,X',↓reduceIte,hO,hh,<- sum_div,div_div]
     congr 1;ring
    linarith [(hJ.1 p2 hN).2.2]
   .
    have hg:=hI (Sum.inr (Sum.inr (Sum.inl ⟨p2,hN⟩)))
    have h1' : ¬ k< i:=not_lt.mpr hik.le
    have h2' : ¬ j< i:=not_lt.mpr hij.le
    simp only [Ffam,h1',h2',↓reduceIte] at hg
    rw [hx] at hg
    have heq:xY A X' (emb i) (emb j) (emb k) l p2=(∑ r:Fin q,μ2_bc_from_ac (emb i) (emb j) (emb k) p2 (xW j k r))/(q:O):=by
     simp only [xY,μ2_bc_from_ac,X',↓reduceIte,hO,hh,<- sum_div,div_div]
     congr 1;ring
    linarith [(hJ.1 p2 hN).2.2]
  .
   by_cases h2l:p2=l
   .
    subst p2
    have hP:p1< l:=by omega
    refine ⟨?_,?_,?_⟩
    .
     have hg:=hI (Sum.inr (Sum.inl ⟨p1,hP⟩))
     have h1' : ¬ k< i:=not_lt.mpr hik.le
     have h2' : ¬ j< i:=not_lt.mpr hij.le
     simp only [Ffam,h1',h2',↓reduceIte] at hg
     rw [hw] at hg
     have heq:xV A X' (emb i) (emb j) (emb k) p1 l=(∑ r:Fin q,μ2_bc_from_ab (emb i) (emb j) (emb k) p1 (xW j k r))/(q:O):=by
      simp only [xV,μ2_bc_from_ab,X',↓reduceIte,h1l,hh,<- sum_div,div_div]
      rw [sum_comm];congr 1;ring
     linarith [(hJ.1 p1 hP).1]
    .
     have hg:=hH (Sum.inr (Sum.inl ⟨p1,hP⟩))
     have h1' : ¬ k< j:=not_lt.mpr hjk.le
     simp only [Ffam,h1',hij,↓reduceIte] at hg
     rw [hy] at hg
     have heq:xX A X' (emb i) (emb j) (emb k) p1 l=(∑ r:Fin q,μ2_ac_from_ab (emb i) (emb j) (emb k) p1 (xW i k r))/(q:O):=by
      simp only [xX,μ2_ac_from_ab,X',↓reduceIte,h1l,hh,<- sum_div,div_div]
      rw [sum_comm];congr 1;ring
     linarith [(hJ.1 p1 hP).1]
    .
     have hg:=hH (Sum.inr (Sum.inr (Sum.inl ⟨p1,hP⟩)))
     have h1' : ¬ k< j:=not_lt.mpr hjk.le
     simp only [Ffam,h1',hij,↓reduceIte] at hg
     rw [hz] at hg
     have heq:xY A X' (emb i) (emb j) (emb k) p1 l=(∑ r:Fin q,μ2_ac_from_bc (emb i) (emb j) (emb k) p1 (xW i k r))/(q:O):=by
      simp only [xY,μ2_ac_from_bc,X',↓reduceIte,h1l,hh,<- sum_div,div_div]
      rw [sum_comm];congr 1;ring
     linarith [(hJ.1 p1 hP).2.1]
   .
    have hP:p1< l:=by omega
    have hN:p2< l:=by omega
    have h2:=hJ.2.1 p1 hP p2 hN hne
    simp only [xV,xX,xY,h1l,h2l,↓reduceIte] at h2 ⊢
    exact h2
 ·
  intro p1 hp1 p2 hp2 p3 hp3 h12 h23 h13
  by_cases h1l:p1=l
  .
   subst p1
   have hN:p2< l:=by omega
   have hQ:p3< l:=by omega
   have hg:=hF (Sum.inr (Sum.inr (Sum.inr (⟨p2,hN⟩,⟨p3,hQ⟩))))
   simp only [Ffam,hjk,↓reduceIte] at hg
   rw [hC] at hg
   have heq:xZ A X' (emb i) (emb j) (emb k) l p2 p3=(∑ r:Fin q,μ3_ab (emb i) (emb j) (emb k) p2 p3 (xW i j r))/(q:O):=by
    simp only [xZ,μ3_ab,X',↓reduceIte,Ne.symm h12,Ne.symm h13,hh,<- sum_div,div_div,show (q:O) ^ 2*(q:O)=(q:O) ^ 3 by ring]
   linarith [(hJ.2.1 p2 hN p3 hQ h23).2.2]
  .
   by_cases h2l:p2=l
   .
    subst p2
    have hP:p1< l:=by omega
    have hQ:p3< l:=by omega
    have hg:=hI (Sum.inr (Sum.inr (Sum.inr (⟨p1,hP⟩,⟨p3,hQ⟩))))
    have h1' : ¬ k< i:=not_lt.mpr hik.le
    have h2' : ¬ j< i:=not_lt.mpr hij.le
    simp only [Ffam,h1',h2',↓reduceIte] at hg
    rw [hD] at hg
    have heq:xZ A X' (emb i) (emb j) (emb k) p1 l p3=(∑ r:Fin q,μ3_bc (emb i) (emb j) (emb k) p1 p3 (xW j k r))/(q:O):=by
     simp only [xZ,μ3_bc,X',↓reduceIte,h1l,Ne.symm h23,hh,<- sum_div,div_div,show (q:O) ^ 2*(q:O)=(q:O) ^ 3 by ring]
     rw [sum_comm]
    linarith [(hJ.2.1 p1 hP p3 hQ h13).2.1]
   .
    by_cases h3l:p3=l
    .
     subst p3
     have hP:p1< l:=by omega
     have hN:p2< l:=by omega
     have hg:=hH (Sum.inr (Sum.inr (Sum.inr (⟨p1,hP⟩,⟨p2,hN⟩))))
     have h1' : ¬ k< j:=not_lt.mpr hjk.le
     simp only [Ffam,h1',hij,↓reduceIte] at hg
     rw [hE] at hg
     have heq:xZ A X' (emb i) (emb j) (emb k) p1 p2 l=(∑ r:Fin q,μ3_ac (emb i) (emb j) (emb k) p1 p2 (xW i k r))/(q:O):=by
      simp only [xZ,μ3_ac,X',↓reduceIte,h1l,h2l,hh,<- sum_div,div_div,show (q:O) ^ 2*(q:O)=(q:O) ^ 3 by ring]
      congr 1
      symm
      rw [sum_comm]
      exact sum_congr rfl fun a _=>sum_comm
     linarith [(hJ.2.1 p1 hP p2 hN h12).1]
    .
     have hP:p1< l:=by omega
     have hN:p2< l:=by omega
     have hQ:p3< l:=by omega
     have h3:=hJ.2.2 p1 hP p2 hN p3 hQ h12 h23 h13
     simp only [xZ,h1l,h2l,h3l,↓reduceIte] at h3 ⊢
     exact h3
lemma x7 (R : ℕ):∀ l : ℕ,l<= R->∀ M_out : ℕ,3<= M_out->∃ N : ℕ,3<= N/\∀ {t q : ℕ},0< t->0< q->∀ (d0 η : O),0< η->(R:O) ^ 2<= (4/10:O)*(q:O)*η ^ 2->∀ (A:Fin N->Fin N->Fin N->qa t),(∀ α β γ : Fin N,α< β->β< γ->d0<= xR A α β γ)->∃ (U:Finset (Fin N)) (X : ℕ->Fin N->Fin N->Fin q->Fin t),U.card=M_out/\x4 A X U d0 η l:=by
 intro l
 induction l with
 | zero =>
  intro _ M_out hM
  refine ⟨M_out,hM,fun {t q} ht _ d0 η _ _ A _=>?_⟩
  refine ⟨univ,fun _ _ _ _=>⟨0,ht⟩,by simp,?_⟩
  intro α _ β _ γ _ _ _
  exact ⟨fun p hp=>by omega,fun p1 hp1=>by omega,fun p1 hp1=>by omega⟩
 | succ l ihl =>
  intro hlR M_out hM
  obtain ⟨N_in,hNin3,hstep⟩:=x6 R M_out hM
  obtain ⟨N,hN3,hpre⟩:=ihl (by omega) N_in hNin3
  refine ⟨N,hN3,fun {t q} ht hq d0 η hη hq_cond A hA=>?_⟩
  obtain ⟨U,X,hUcard,hInv⟩:=hpre ht hq d0 η hη hq_cond A hA
  obtain ⟨U',xnew,_,hU'card,hInv'⟩:=hstep ht hq d0 η hη hq_cond l (by omega) A hA U hUcard X hInv
  exact ⟨U',fun p=>if p=l then xnew else X p,hU'card,hInv'⟩
def tightCycleEdges (ell : ℕ):Edges ell:=univ.image (fun i:Fin ell=>({i,cyclicShift i 1,cyclicShift i 2} : Finset (Fin ell)))
lemma x8 {N t R q : ℕ} (hR4:4<= R) (hq:0< q)
  {d0 δ ε η : O} (hδ : 0< δ) (hd0:d0=(4:O)/27+δ) (hd0_le1:d0<= 1)
  (hε : ε=δ / 2) (hη : η=ε / 6) (hR_ge:6 / ε<= (R:O))
  (A:Fin N->Fin N->Fin N->qa t) (X : ℕ->Fin N->Fin N->Fin q->Fin t)
  (α β γ : Fin N)
  (hD3:∀ p1 < R,∀ p2 < R,∀ p3 < R,p1≠p2->p2≠p3->p1≠p3->d0-3*η<= xZ A X α β γ p1 p2 p3) :
  let s:=R*q
  let ψ : Fin N->Fin N->Fin s->Fin t:=fun a b idx=>X (idx.val/q) a b ⟨idx.val % q,Nat.mod_lt _ hq⟩
  let Pind:qa s:=univ.filter fun u:Fin s × Fin s × Fin s=>(ψ α β u.1,ψ β γ u.2.1,ψ α γ u.2.2)∈A α β γ
  (4/27:O)*(s:O) ^ 3< (Pind.card:O):=by
 intro s ψ Pind
 have h0:(0:O)< (R:O):=by exact_mod_cast (show 0< R by omega)
 have h5:(0:O)< (q:O):=Nat.cast_pos.mpr hq
 have hε_pos:0< ε:=by rw [hε];positivity
 let eqv:Fin s ≃ Fin R × Fin q :=
  {
   toFun:=fun idx=>(⟨idx.val/q,Nat.div_lt_of_lt_mul (by rw [mul_comm];exact idx.isLt)⟩,⟨idx.val % q,Nat.mod_lt _ hq⟩)
   invFun:=fun p=>⟨p.1.val*q+p.2.val,by
    have h1:p.1.val+1<= R:=p.1.isLt
    have h2:(p.1.val+1)*q<= R*q:=Nat.mul_le_mul_right q h1
    have h3:p.1.val*q+p.2.val< (p.1.val+1)*q:=by
     rw [add_mul,one_mul];exact Nat.add_lt_add_left p.2.isLt _
    exact lt_of_lt_of_le h3 h2⟩
   left_inv:=fun idx=>Fin.ext (by
    change (idx.val/q)*q+idx.val % q=idx.val
    rw [mul_comm];exact Nat.div_add_mod idx.val q)
   right_inv:=fun ⟨p,i⟩=>by
    ext
    .
     change (p.val*q+i.val)/q=p.val
     rw [mul_comm p.val q,Nat.mul_add_div hq,Nat.div_eq_of_lt i.isLt,add_zero]
    .
     change (p.val*q+i.val) % q=i.val
     rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt] }
 have hψ_symm:∀ (a b:Fin N) (p:Fin R) (i:Fin q),ψ a b (eqv.symm (p,i))=X p.val a b i:=by
  intro a b p i
  have h6:(eqv.symm (p,i)).val/q=p.val:=by
   change (p.val*q+i.val)/q=p.val
   rw [mul_comm p.val q,Nat.mul_add_div hq,Nat.div_eq_of_lt i.isLt,add_zero]
  have h7:(eqv.symm (p,i)).val % q=i.val:=by
   change (p.val*q+i.val) % q=i.val
   rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  simp only [ψ,h6]
  congr 1;exact Fin.ext h7
 have h8:(Pind.card:O)=∑ p1:Fin R,∑ p2:Fin R,∑ p3:Fin R,(q:O) ^ 3*xZ A X α β γ p1.val p2.val p3.val:=by
  have h9:(Pind.card:O)=∑ u:Fin s × Fin s × Fin s,if (ψ α β u.1,ψ β γ u.2.1,ψ α γ u.2.2)∈A α β γ then (1:O) else 0:=by
   rw [show Pind.card=∑ u:Fin s × Fin s × Fin s,if (ψ α β u.1,ψ β γ u.2.1,ψ α γ u.2.2)∈A α β γ then 1 else 0 from card_filter _ _]
   rw [Nat.cast_sum]
   exact sum_congr rfl fun u _=>by split_ifs <;> simp
  rw [h9]
  let eqv3:(Fin s × Fin s × Fin s) ≃ (Fin R × Fin q) × (Fin R × Fin q) × (Fin R × Fin q):=Equiv.prodCongr eqv (Equiv.prodCongr eqv eqv)
  rw [<- Equiv.sum_comp eqv3.symm]
  have ha:∀ w:(Fin R × Fin q) × (Fin R × Fin q) × (Fin R × Fin q),(if (ψ α β (eqv3.symm w).1,ψ β γ (eqv3.symm w).2.1,ψ α γ (eqv3.symm w).2.2)∈A α β γ then (1:O) else 0)=if (X w.1.1.val α β w.1.2,X w.2.1.1.val β γ w.2.1.2,X w.2.2.1.val α γ w.2.2.2)∈A α β γ then (1:O) else 0:=by
   intro ⟨⟨p1,i1⟩,⟨p2,i2⟩,⟨p3,i3⟩⟩
   simp only [eqv3,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map_apply,hψ_symm]
  simp_rw [ha]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p1 _=>?_
  rw [sum_comm]
  refine sum_congr rfl fun p2 _=>?_
  have hb:∀ i:Fin q,(∑ j:Fin q,∑ p3:Fin R,∑ k:Fin q,if (X p1.val α β i,X p2.val β γ j,X p3.val α γ k)∈A α β γ then (1:O) else 0)=∑ p3:Fin R,∑ j:Fin q,∑ k:Fin q,if (X p1.val α β i,X p2.val β γ j,X p3.val α γ k)∈A α β γ then (1:O) else 0:=fun _=>sum_comm
  simp_rw [hb]
  rw [sum_comm]
  refine sum_congr rfl fun p3 _=>?_
  simp only [xZ]
  have hq3:(q:O) ^ 3≠0:=by positivity
  rw [mul_div_cancel₀ _ hq3]
 rw [h8]
 have hc:∀ p1 p2 p3:Fin R,0<= (q:O) ^ 3*xZ A X α β γ p1.val p2.val p3.val:=by
  intro p1 p2 p3
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num
 let D_R:Finset (Fin R × Fin R × Fin R):=univ.filter (fun p=>p.1≠p.2.1/\p.2.1≠p.2.2/\p.1≠p.2.2)
 have hd:D_R.card=R*(R-1)*(R-2):=by
  have h1:D_R.card=∑ p1:Fin R,∑ p2∈univ.erase p1,((univ.erase p1).erase p2).card:=by
   have he:D_R.card=∑ p1:Fin R,∑ p2:Fin R,∑ p3:Fin R,if p1≠p2/\p2≠p3/\p1≠p3 then 1 else 0:=by
    rw [card_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun p1 _=>Fintype.sum_prod_type _
   rw [he]
   refine sum_congr rfl fun p1 _=>?_
   rw [<- Finset.filter_ne' univ p1,sum_filter]
   refine sum_congr rfl fun p2 _=>?_
   by_cases h21:p2≠p1
   .
    rw [if_pos h21,<- Finset.filter_ne' _ p2,Finset.filter_filter,card_filter]
    refine sum_congr rfl fun p3 _=>?_
    by_cases h31:p3=p1
    . subst h31;simp
    .
     by_cases h32:p3=p2
     . subst h32;simp
     . simp [h21.symm,h31,Ne.symm h31,h32,Ne.symm h32]
   .
    push Not at h21;subst h21;rw [if_neg (by simp)]
    exact sum_eq_zero fun p3 _=>if_neg (by simp)
  rw [h1]
  have hf:∀ p1:Fin R,∑ p2∈univ.erase p1,((univ.erase p1).erase p2).card=(R-1)*(R-2):=by
   intro p1
   have hg:∀ p2∈univ.erase p1,((univ.erase p1).erase p2).card=R-2:=by
    intro p2 hp2
    rw [card_erase_of_mem hp2,card_erase_of_mem (mem_univ p1),card_univ,Fintype.card_fin]
    omega
   rw [sum_congr rfl hg,sum_const,card_erase_of_mem (mem_univ p1),card_univ,Fintype.card_fin,smul_eq_mul]
  simp_rw [hf,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring
 have hh:(D_R.card:O)*((q:O) ^ 3*(d0-3*η))<= ∑ p1:Fin R,∑ p2:Fin R,∑ p3:Fin R,(q:O) ^ 3*xZ A X α β γ p1.val p2.val p3.val:=by
  have hi:(∑ p1:Fin R,∑ p2:Fin R,∑ p3:Fin R,(q:O) ^ 3*xZ A X α β γ p1.val p2.val p3.val)=∑ p:Fin R × Fin R × Fin R,(q:O) ^ 3*xZ A X α β γ p.1.val p.2.1.val p.2.2.val:=by
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun p1 _=>by rw [Fintype.sum_prod_type]
  rw [hi]
  calc
   (D_R.card:O)*((q:O) ^ 3*(d0-3*η))
    = ∑ _p∈D_R,(q:O) ^ 3*(d0-3*η):=by simp
   _ <= ∑ p∈D_R,(q:O) ^ 3*xZ A X α β γ p.1.val p.2.1.val p.2.2.val:=by
     refine sum_le_sum fun p hp=>?_
     simp only [D_R,mem_filter,mem_univ,true_and] at hp
     refine mul_le_mul_of_nonneg_left ?_ (by positivity)
     exact hD3 p.1.val p.1.isLt p.2.1.val p.2.1.isLt p.2.2.val p.2.2.isLt
      (Fin.val_ne_of_ne hp.1) (Fin.val_ne_of_ne hp.2.1) (Fin.val_ne_of_ne hp.2.2)
   _ <= ∑ p:Fin R × Fin R × Fin R,(q:O) ^ 3*xZ A X α β γ p.1.val p.2.1.val p.2.2.val:=sum_le_univ_sum_of_nonneg fun p=>hc p.1 p.2.1 p.2.2
 have h3R:3/(R:O)<= ε / 2:=by
  rw [div_le_iff₀ h0]
  have hj:=(div_le_iff₀ hε_pos).mp hR_ge
  linarith
 have hk:(1-3/(R:O))*(R:O) ^ 3<= ((R*(R-1)*(R-2) : ℕ):O):=by
  have hR2:2<= R:=by omega
  have hR1:1<= R:=by omega
  have hl:((R*(R-1)*(R-2) : ℕ):O)=(R:O)*((R:O)-1)*((R:O)-2):=by
   rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hR1,Nat.cast_sub hR2];norm_num
  rw [hl]
  have h6:(1-3/(R:O))*(R:O) ^ 3=(R:O) ^ 3-3*(R:O) ^ 2:=by
   have hne:(R:O)≠0:=h0.ne'
   rw [sub_mul,one_mul,div_mul_eq_mul_div,show (R:O) ^ 3=(R:O)*(R:O) ^ 2 by ring,mul_left_comm,mul_div_cancel_left₀ _ hne]
  rw [h6]
  nlinarith
 have h3η : 3*η=ε / 2:=by rw [hη];ring
 have hm:d0 - ε<= (1-3/(R:O))*(d0-3*η):=by
  have hn:0<= d0-3*η:=by linarith
  nlinarith
 have ho:(4/27:O)< d0 - ε:=by linarith
 have hr:(s:O) ^ 3=(R:O) ^ 3*(q:O) ^ 3:=by
  simp only [s,Nat.cast_mul];ring
 have hs:(4/27:O)*(s:O) ^ 3< (D_R.card:O)*((q:O) ^ 3*(d0-3*η)):=by
  rw [hd,hr]
  have h1:(4/27:O)*((R:O) ^ 3*(q:O) ^ 3)< (d0 - ε)*((R:O) ^ 3*(q:O) ^ 3):=mul_lt_mul_of_pos_right ho (by positivity)
  have h2:(d0 - ε)*((R:O) ^ 3*(q:O) ^ 3)<= (1-3/(R:O))*(d0-3*η)*((R:O) ^ 3*(q:O) ^ 3):=mul_le_mul_of_nonneg_right hm (by positivity)
  have h3:(1-3/(R:O))*(d0-3*η)*((R:O) ^ 3*(q:O) ^ 3)=((1-3/(R:O))*(R:O) ^ 3)*((q:O) ^ 3*(d0-3*η)):=by ring
  have ht:0<= (q:O) ^ 3*(d0-3*η):=mul_nonneg (by positivity) (by linarith)
  have h4:((1-3/(R:O))*(R:O) ^ 3)*((q:O) ^ 3*(d0-3*η))<= ((R*(R-1)*(R-2) : ℕ):O)*((q:O) ^ 3*(d0-3*η)):=mul_le_mul_of_nonneg_right hk ht
  linarith
 linarith
theorem reduced_four_twenty_sevenths {ell : ℕ} (hell:5<= ell) (hndiv : ¬ 3 ∣ ell) (δ : O) (hδ : 0< δ):∃ N : ℕ,∀ (t : ℕ),0< t->∀ A:Fin N->Fin N->Fin N->qa t,(∀ i j k:Fin N,i< j->j< k->((4:O)/27+δ)*(t:O) ^ 3<= ((A i j k).card:O))->∃ (e:Fin ell ≃ Fin ell) (φ : Fin ell->Fin N) (c:Fin ell->Fin ell->Fin t),StrictMono φ/\∀ i j k:Fin ell,i< j->j< k->({e i,e j,e k} : Finset (Fin ell))∈tightCycleEdges ell->(c i j,c j k,c i k)∈A (φ i) (φ j) (φ k):=by
 classical
 let ε : O:=δ / 2
 have hε : 0< ε:=by positivity
 let R : ℕ:=max 4 (Nat.ceil (6 / ε)+1)
 have hR4:4<= R:=le_max_left _ _
 let η : O:=ε / 6
 have hη : 0< η:=by positivity
 let q : ℕ:=Nat.ceil (10*(R:O) ^ 2/(4*η ^ 2))+1
 have hq:0< q:=Nat.succ_pos _
 have h3:(R:O) ^ 2<= (4/10:O)*(q:O)*η ^ 2:=by
  have h1:10*(R:O) ^ 2/(4*η ^ 2)<= (q:O):=by
   have h4:10*(R:O) ^ 2/(4*η ^ 2)<= (Nat.ceil (10*(R:O) ^ 2/(4*η ^ 2)):O):=Nat.le_ceil _
   have h5:(Nat.ceil (10*(R:O) ^ 2/(4*η ^ 2)):O)<= (q:O):=Nat.cast_le.mpr (Nat.le_succ _)
   linarith
  have h6:0< 4*η ^ 2:=by positivity
  have h7:=(div_le_iff₀ h6).mp h1
  linarith
 let s : ℕ:=R*q
 have hs:0< s:=Nat.mul_pos (by omega) hq
 obtain ⟨M0,hRam3⟩:=xK 3 ell (qa s)
 let M_out : ℕ:=max M0 3
 obtain ⟨N,hN3,hMulti⟩:=x7 R R le_rfl M_out (le_max_right _ _)
 refine ⟨N,fun t ht A hA=>?_⟩
 have h8:(0:O)< (t:O):=Nat.cast_pos.mpr ht
 let d0:O:=(4:O)/27+δ
 have h9:d0<= 1:=by
  have ha:=hA ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  have hle:((A ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).card:O)<= (t:O) ^ 3:=by
   have hb:(A ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).card<= Fintype.card (Fin t × Fin t × Fin t):=card_le_univ _
   have hc:(Fintype.card (Fin t × Fin t × Fin t):O)=(t:O) ^ 3:=by
    simp [Fintype.card_prod,Fintype.card_fin];ring
   exact (Nat.cast_le.mpr hb).trans (le_of_eq hc)
  have h7:d0*(t:O) ^ 3<= 1*(t:O) ^ 3:=by dsimp only [d0];linarith
  exact le_of_mul_le_mul_right h7 (by positivity)
 have hd:∀ α β γ : Fin N,α< β->β< γ->d0<= xR A α β γ:=by
  intro α β γ hαβ hβγ
  rw [xR,le_div_iff₀ (by positivity)]
  exact hA α β γ hαβ hβγ
 obtain ⟨U,X,hUcard,hInv⟩:=hMulti ht hq d0 η hη h3 A hd
 have hf:M0<= U.card:=by rw [hUcard];exact le_max_left _ _
 obtain ⟨U0,hU0sub,hU0card⟩:=Finset.exists_subset_card_eq hf
 let iso0:Fin M0 ≃o U0:=U0.orderIsoOfFin hU0card
 let emb0:Fin M0->Fin N:=fun i=>(iso0 i).1
 have hg:StrictMono emb0:=fun a b hab=>iso0.lt_iff_lt.mpr hab
 let ψ : Fin N->Fin N->Fin s->Fin t:=fun α β idx=>X (idx.val/q) α β ⟨idx.val % q,Nat.mod_lt _ hq⟩
 let Pind:Fin N->Fin N->Fin N->qa s:=fun α β γ=>univ.filter fun u:Fin s × Fin s × Fin s=>(ψ α β u.1,ψ β γ u.2.1,ψ α γ u.2.2)∈A α β γ
 have hh:6 / ε<= (R:O):=by
  have h1:6 / ε<= (Nat.ceil (6 / ε):O):=Nat.le_ceil _
  have h2:Nat.ceil (6 / ε)<= R:=le_trans (Nat.le_succ _) (le_max_right _ _)
  exact h1.trans (Nat.cast_le.mpr h2)
 have hi:∀ α∈U,∀ β∈U,∀ γ∈U,α< β->β< γ->(4/27:O)*(s:O) ^ 3< ((Pind α β γ).card:O):=by
  intro α hα β hβ γ hγ hαβ hβγ
  exact x8 hR4 hq hδ rfl h9 rfl rfl hh A X α β γ
   (hInv α hα β hβ γ hγ hαβ hβγ).2.2
 let χ3:Finset (Fin M0)->qa s:=fun e=>if he:e.card=3 then
   let eo:=e.orderIsoOfFin he
   Pind (emb0 (eo ⟨0,by decide⟩).1) (emb0 (eo ⟨1,by decide⟩).1) (emb0 (eo ⟨2,by decide⟩).1)
  else ∅
 obtain ⟨Pconst,Wfin,hWfin_card,hWfin_mono⟩:=hRam3 χ3
 let isoF:Fin ell ≃o Wfin:=Wfin.orderIsoOfFin hWfin_card
 let φ : Fin ell->Fin N:=fun i=>emb0 (isoF i).1
 have hφ_strict:StrictMono φ:=fun a b hab=>hg (isoF.lt_iff_lt.mpr hab)
 have hφ_Pind:∀ i j k:Fin ell,i< j->j< k->Pind (φ i) (φ j) (φ k)=Pconst:=by
  intro i j k hij hjk
  let a:=(isoF i).1
  let b:=(isoF j).1
  let c:=(isoF k).1
  have hab:a< b:=isoF.lt_iff_lt.mpr hij
  have hbc:b< c:=isoF.lt_iff_lt.mpr hjk
  let e3:Finset (Fin M0):={a,b,c}
  have hj:e3⊆Wfin:=by
   intro x hx;simp only [e3,mem_insert,mem_singleton] at hx
   rcases hx with rfl | rfl | rfl
   . exact (isoF i).2
   . exact (isoF j).2
   . exact (isoF k).2
  have hk:e3.card=3:=by
   rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   . simp [ne_of_lt hbc]
   . simp [ne_of_lt hab,ne_of_lt (hab.trans hbc)]
  have hl:=hWfin_mono e3 hj hk
  simp only [χ3,hk,↓reduceDIte] at hl
  have h0:(e3.orderIsoOfFin hk ⟨0,by decide⟩ : Fin M0)=a:=by
   apply xL hk (by simp [e3])
   have:e3.filter (fun x=>x< a)=∅:=by
    ext x;simp only [e3,mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
    rintro (rfl | rfl | rfl)
    . exact lt_irrefl _
    . exact not_lt.mpr hab.le
    . exact not_lt.mpr (hab.trans hbc).le
   rw [this];rfl
  have h1:(e3.orderIsoOfFin hk ⟨1,by decide⟩ : Fin M0)=b:=by
   apply xL hk (by simp [e3])
   have:e3.filter (fun x=>x< b)={a}:=by
    ext x;simp only [e3,mem_filter,mem_insert,mem_singleton]
    constructor
    .
     rintro ⟨rfl | rfl | rfl,hlt⟩
     . rfl
     . exact absurd hlt (lt_irrefl _)
     . exact absurd (hbc.trans hlt) (lt_irrefl _)
    . rintro rfl;exact ⟨Or.inl rfl,hab⟩
   rw [this];rfl
  have h2:(e3.orderIsoOfFin hk ⟨2,by decide⟩ : Fin M0)=c:=by
   apply xL hk (by simp [e3])
   have:e3.filter (fun x=>x< c)={a,b}:=by
    ext x;simp only [e3,mem_filter,mem_insert,mem_singleton]
    constructor
    .
     rintro ⟨rfl | rfl | rfl,hlt⟩
     . exact Or.inl rfl
     . exact Or.inr rfl
     . exact absurd hlt (lt_irrefl _)
    .
     rintro (rfl | rfl)
     . exact ⟨Or.inl rfl,hab.trans hbc⟩
     . exact ⟨Or.inr (Or.inl rfl),hbc⟩
   rw [this,card_pair (ne_of_lt hab)]
  rw [h0,h1,h2] at hl
  exact hl
 have hn:(4/27:O)*(s:O) ^ 3< (Pconst.card:O):=by
  have ha:=hφ_Pind ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
   (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  rw [<- ha]
  exact hi _ (hU0sub (iso0 _).2) _ (hU0sub (iso0 _).2) _ (hU0sub (iso0 _).2)
   (hφ_strict (Fin.mk_lt_mk.mpr (by omega))) (hφ_strict (Fin.mk_lt_mk.mpr (by omega)))
 obtain ⟨rank,col,hrank_inj,hcol⟩:=xI hs hell hndiv Pconst hn
 let imgR:Finset ℤ:=univ.image rank
 have ho:imgR.card=ell:=by
  rw [card_image_of_injective _ hrank_inj,card_univ,Fintype.card_fin]
 let ordR:Fin ell ≃o imgR:=imgR.orderIsoOfFin ho
 have hp:∀ i:Fin ell,∃ v:Fin ell,rank v=(ordR i).1:=by
  intro i
  have hm:=(ordR i).2
  simp only [imgR,mem_image,mem_univ,true_and] at hm
  exact hm
 choose eFun heFun using hp
 have hr:Function.Injective eFun:=by
  intro i j hij
  have h1:(ordR i).1=(ordR j).1:=by rw [<- heFun i,<- heFun j,hij]
  exact ordR.injective (Subtype.ext h1)
 let e:Fin ell ≃ Fin ell:=Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp hr)
 have hu:∀ i j:Fin ell,i< j->rank (e i)< rank (e j):=by
  intro i j hij
  change rank (eFun i)< rank (eFun j)
  rw [heFun i,heFun j]
  exact ordR.lt_iff_lt.mpr hij
 refine ⟨e,φ,fun i j=>ψ (φ i) (φ j) (col (e i) (e j)),hφ_strict,?_⟩
 intro i j k hij hjk hedge
 simp only [tightCycleEdges,mem_image,mem_univ,true_and] at hedge
 rcases hedge with ⟨t,ht⟩
 have hv:(col (e i) (e j),col (e j) (e k),col (e i) (e k))∈Pconst:=hcol t (e i) (e j) (e k) ht.symm (hu i j hij) (hu j k hjk)
 rw [<- hφ_Pind i j k hij hjk] at hv
 exact (mem_filter.mp hv).2
def x9 {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (x y:Fin n):O:=if χ x y=a then 1 else 0
noncomputable def za {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (X Y:Finset (Fin n)):O:=(∑ x∈X,∑ y∈Y,x9 χ a x y)/((X.card:O)*(Y.card:O))
def zb {α β : Type*} (X:Finset α) (Y:Finset β) (h : α->β->O):O:=∑ x1∈X,∑ x2∈X,∑ y1∈Y,∑ y2∈Y,h x1 y1*h x1 y2*h x2 y1*h x2 y2
def zc {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (X Y:Finset (Fin n)) (η : O):Prop:=zb X Y (fun x y=>x9 χ a x y-za χ a X Y)<= η ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2
noncomputable def zd {n : ℕ} (H:Edges n) (x y z:Fin n):O :=
 by classical exact if ({x,y,z} : Finset (Fin n))∈H then 1 else 0
def ze {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (x y z:Fin n):O:=x9 χ a x y*x9 χ b y z*x9 χ c x z
def zf {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):O:=∑ x∈X,∑ y∈Y,∑ z∈Z,ze χ a b c x y z
noncomputable def zg {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):O:=∑ x∈X,∑ y∈Y,∑ z∈Z,zd H x y z*ze χ a b c x y z
noncomputable def zh {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):O:=zg H χ a b c X Y Z/zf χ a b c X Y Z
def zi {α β γ : Type*} (X:Finset α) (Y:Finset β) (Z:Finset γ) (f : α->β->γ->O):O:=∑ x0∈X,∑ x1∈X,∑ y0∈Y,∑ y1∈Y,∑ z0∈Z,∑ z1∈Z,f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1
def zj {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (δ : O):Prop :=
 let α:=zh H χ a b c X Y Z
 let D:=za χ a X Y*za χ b Y Z*za χ c X Z
 zi X Y Z (fun x y z=>(zd H x y z - α)*ze χ a b c x y z)<= δ ^ 8*D ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2*(Z.card:O) ^ 2
noncomputable def zk {n M t : ℕ} (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t):O:=(∑ i:Fin M,∑ j:Fin M,if i≠j then ∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0)/(M:O) ^ 2
noncomputable def zl {n M t : ℕ} (H:Edges n) (V:Fin M->Finset (Fin n)) (q : ℕ) (χ : Fin n->Fin n->Fin t):O:=(∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2 else 0)/((M:O)*(q:O)) ^ 3
noncomputable def zm {n M t : ℕ} (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (η : O) : ℕ:=by
  classical
  exact ((univ:Finset (Fin M × Fin M)).filter fun p=>p.1≠p.2/\∃ a:Fin t,¬ zc χ a (V p.1) (V p.2) η).card
lemma zn {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (x y:Fin n):0<= x9 χ a x y:=by unfold x9;split_ifs <;> norm_num
lemma zo {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (x y:Fin n):x9 χ a x y<= 1:=by unfold x9;split_ifs <;> norm_num
lemma zp {n t : ℕ} (χ : Fin n->Fin n->Fin t) (x y:Fin n):∑ a:Fin t,x9 χ a x y=1:=by
 simp [x9]
lemma zq {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (X Y:Finset (Fin n)):0<= za χ a X Y:=by
 apply div_nonneg _ (by positivity)
 exact sum_nonneg fun x _=>sum_nonneg fun y _=>zn χ a x y
lemma zr {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (X Y:Finset (Fin n)):za χ a X Y<= 1:=by
 unfold za
 by_cases h0:(X.card:O)*(Y.card:O)=0
 . rw [h0,div_zero];norm_num
 .
  have h1:0< (X.card:O)*(Y.card:O):=lt_of_le_of_ne (by positivity) (Ne.symm h0)
  rw [div_le_one h1]
  calc
   ∑ x∈X,∑ y∈Y,x9 χ a x y
    <= ∑ _x∈X,∑ _y∈Y,(1:O):=sum_le_sum fun x _=>sum_le_sum fun y _=>zo χ a x y
   _ = (X.card:O)*(Y.card:O):=by simp
lemma zs {n t : ℕ} (χ : Fin n->Fin n->Fin t)
  {X Y:Finset (Fin n)} (hX:X.Nonempty) (hY:Y.Nonempty) :
  ∑ a:Fin t,za χ a X Y=1:=by
 unfold za
 rw [<- sum_div]
 have h0:(X.card:O)*(Y.card:O)≠0:=by
  have h1:(0:O)< X.card:=Nat.cast_pos.mpr hX.card_pos
  have h2:(0:O)< Y.card:=Nat.cast_pos.mpr hY.card_pos
  positivity
 rw [div_eq_one_iff_eq h0]
 calc
  ∑ a:Fin t,∑ x∈X,∑ y∈Y,x9 χ a x y
   = ∑ x∈X,∑ a:Fin t,∑ y∈Y,x9 χ a x y:=sum_comm
  _ = ∑ x∈X,∑ y∈Y,∑ a:Fin t,x9 χ a x y:=sum_congr rfl fun x _=>sum_comm
  _ = ∑ _x∈X,∑ _y∈Y,(1:O):=sum_congr rfl fun x _=>sum_congr rfl fun y _=>zp χ x y
  _ = (X.card:O)*(Y.card:O):=by simp
lemma zt {n M t : ℕ} (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t):0<= zk V χ:=by
 apply div_nonneg _ (by positivity)
 refine sum_nonneg fun i _=>sum_nonneg fun j _=>?_
 split_ifs
 . exact sum_nonneg fun a _=>sq_nonneg _
 . exact le_rfl
lemma zu {n M t : ℕ} (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t):zk V χ<= 1:=by
 unfold zk
 by_cases hM:M=0
 . subst hM;simp
 .
  have h3:(0:O)< (M:O) ^ 2:=by
   have:(0:O)< M:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
   positivity
  rw [div_le_one h3]
  have h4:∀ i j:Fin M,(if i≠j then ∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0)<= 1:=by
   intro i j
   split_ifs
   .
    by_cases hne:(V i).Nonempty/\(V j).Nonempty
    .
     calc
      ∑ a:Fin t,(za χ a (V i) (V j)) ^ 2
       <= ∑ a:Fin t,za χ a (V i) (V j):=sum_le_sum fun a _=>by
         nlinarith [zq χ a (V i) (V j),zr χ a (V i) (V j)]
      _ = 1:=zs χ hne.1 hne.2
    .
     have h0:∀ a:Fin t,za χ a (V i) (V j)=0:=by
      intro a;unfold za
      rcases not_and_or.mp hne with h1 | h2
      . simp [Finset.not_nonempty_iff_eq_empty.mp h1]
      . simp [Finset.not_nonempty_iff_eq_empty.mp h2]
     simp [h0]
   . norm_num
  calc
   ∑ i:Fin M,∑ j:Fin M,(if i≠j then ∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0)
    <= ∑ _i:Fin M,∑ _j:Fin M,(1:O):=sum_le_sum fun i _=>sum_le_sum fun j _=>h4 i j
   _ = (M:O) ^ 2:=by simp [sq]
lemma zv {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (x y z:Fin n):0<= ze χ a b c x y z:=mul_nonneg (mul_nonneg (zn χ a x y) (zn χ b y z)) (zn χ c x z)
lemma zw {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (x y z:Fin n):ze χ a b c x y z<= 1:=by
 have h1:=zn χ a x y;have h2:=zo χ a x y
 have h3:=zn χ b y z;have h4:=zo χ b y z
 have h5:=zn χ c x z;have h6:=zo χ c x z
 have h12:x9 χ a x y*x9 χ b y z<= 1:=by nlinarith
 have h12':0<= x9 χ a x y*x9 χ b y z:=mul_nonneg h1 h3
 unfold ze;nlinarith
lemma zx {n : ℕ} (H:Edges n) (x y z:Fin n):0<= zd H x y z:=by
 classical unfold zd;split_ifs <;> norm_num
lemma zy {n : ℕ} (H:Edges n) (x y z:Fin n):zd H x y z<= 1:=by
 classical unfold zd;split_ifs <;> norm_num
lemma zz {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):0<= zf χ a b c X Y Z:=sum_nonneg fun x _=>sum_nonneg fun y _=>sum_nonneg fun z _=>zv χ a b c x y z
lemma zA {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):0<= zg H χ a b c X Y Z:=sum_nonneg fun x _=>sum_nonneg fun y _=>sum_nonneg fun z _=>mul_nonneg (zx H x y z) (zv χ a b c x y z)
lemma zB {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):zg H χ a b c X Y Z<= zf χ a b c X Y Z:=sum_le_sum fun x _=>sum_le_sum fun y _=>sum_le_sum fun z _=>by
  nlinarith [zy H x y z,zv χ a b c x y z]
lemma zC {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):0<= zh H χ a b c X Y Z:=div_nonneg (zA H χ a b c X Y Z) (zz χ a b c X Y Z)
lemma zD {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):zh H χ a b c X Y Z<= 1:=by
 unfold zh
 by_cases h0:zf χ a b c X Y Z=0
 . rw [h0,div_zero];norm_num
 .
  have h1:0< zf χ a b c X Y Z:=lt_of_le_of_ne (zz χ a b c X Y Z) (Ne.symm h0)
  rw [div_le_one h1]
  exact zB H χ a b c X Y Z
lemma zE {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)):zf χ a b c X Y Z*(zh H χ a b c X Y Z) ^ 2=(zg H χ a b c X Y Z) ^ 2/zf χ a b c X Y Z:=by
 unfold zh
 by_cases h0:zf χ a b c X Y Z=0
 . simp [h0]
 . rw [div_pow,sq (zf χ a b c X Y Z),mul_div_assoc',mul_div_mul_left _ _ h0]
lemma zF {n t : ℕ} (χ : Fin n->Fin n->Fin t) (X Y Z:Finset (Fin n)):∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c X Y Z=(X.card:O)*(Y.card:O)*(Z.card:O):=by
 unfold zf ze
 have hpt:∀ x y z:Fin n,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,x9 χ a x y*x9 χ b y z*x9 χ c x z=1:=by
  intro x y z
  have h1:∀ a b:Fin t,(∑ c:Fin t,x9 χ a x y*x9 χ b y z*x9 χ c x z)=x9 χ a x y*x9 χ b y z:=fun a b=>by
   rw [<- mul_sum,zp,mul_one]
  simp_rw [h1]
  have h2:∀ a:Fin t,(∑ b:Fin t,x9 χ a x y*x9 χ b y z)=x9 χ a x y:=fun a=>by rw [<- mul_sum,zp,mul_one]
  simp_rw [h2]
  exact zp χ x y
 let F:(Fin t × Fin t × Fin t)->(Fin n × Fin n × Fin n)->O:=fun p u=>x9 χ p.1 u.1 u.2.1*x9 χ p.2.1 u.2.1 u.2.2*x9 χ p.2.2 u.1 u.2.2
 have hL:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z*x9 χ c x z)=∑ p:Fin t × Fin t × Fin t,∑ u∈X ×ˢ (Y ×ˢ Z),F p u:=by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _=>?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
  rw [sum_product]
  refine sum_congr rfl fun x _=>by rw [sum_product]
 have hR:(∑ u∈X ×ˢ (Y ×ˢ Z),∑ p:Fin t × Fin t × Fin t,F p u)=(X.card:O)*(Y.card:O)*(Z.card:O):=by
  have h1:∀ u:Fin n × Fin n × Fin n,(∑ p:Fin t × Fin t × Fin t,F p u)=1:=by
   intro ⟨x,y,z⟩
   rw [Fintype.sum_prod_type]
   simp_rw [Fintype.sum_prod_type]
   exact hpt x y z
  simp_rw [h1]
  simp [mul_assoc]
 rw [hL,sum_comm,hR]
lemma zG {n M t : ℕ} (H:Edges n) (V:Fin M->Finset (Fin n)) (q : ℕ) (χ : Fin n->Fin n->Fin t):0<= zl H V q χ:=by
 apply div_nonneg _ (by positivity)
 refine sum_nonneg fun i _=>sum_nonneg fun j _=>sum_nonneg fun k _=>?_
 split_ifs
 . exact sum_nonneg fun a _=>sum_nonneg fun b _=>sum_nonneg fun c _=>mul_nonneg (zz χ a b c (V i) (V j) (V k)) (sq_nonneg _)
 . exact le_rfl
lemma zH {n M t q : ℕ} (H:Edges n) (V:Fin M->Finset (Fin n)) (hcard:∀ i,(V i).card=q) (χ : Fin n->Fin n->Fin t):zl H V q χ<= 1:=by
 unfold zl
 by_cases h0:((M:O)*(q:O)) ^ 3=0
 . rw [h0,div_zero];norm_num
 .
  have h1:0< ((M:O)*(q:O)) ^ 3:=lt_of_le_of_ne (by positivity) (Ne.symm h0)
  rw [div_le_one h1]
  have h2:∀ i j k:Fin M,(if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
    else 0)<= (q:O) ^ 3:=by
   intro i j k
   split_ifs
   .
    calc
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
      <= ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k):=sum_le_sum fun a _=>sum_le_sum fun b _=>sum_le_sum fun c _=>by
        have htc:=zz χ a b c (V i) (V j) (V k)
        have hd0:=zC H χ a b c (V i) (V j) (V k)
        have hd1:=zD H χ a b c (V i) (V j) (V k)
        have hsq:(zh H χ a b c (V i) (V j) (V k)) ^ 2<= 1:=by nlinarith
        exact mul_le_of_le_one_right htc hsq
     _ = ((V i).card:O)*((V j).card:O)*((V k).card:O):=zF χ (V i) (V j) (V k)
     _ = (q:O) ^ 3:=by simp [hcard];ring
   . positivity
  calc
   ∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,(if i≠j/\j≠k/\i≠k then
      ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
     else 0)
    <= ∑ _i:Fin M,∑ _j:Fin M,∑ _k:Fin M,(q:O) ^ 3:=sum_le_sum fun i _=>sum_le_sum fun j _=>sum_le_sum fun k _=>h2 i j k
   _ = ((M:O)*(q:O)) ^ 3:=by simp;ring
lemma zI {ι : Type*} (s:Finset ι) (e m : ι->O) (hm:∀ i∈s,0<= m i) (he:∀ i∈s,m i=0->e i=0):(∑ i∈s,e i) ^ 2/(∑ i∈s,m i)<= ∑ i∈s,(e i) ^ 2/m i:=by
 have h1:0<= ∑ i∈s,m i:=sum_nonneg hm
 by_cases h0:∑ i∈s,m i=0
 .
  rw [h0,div_zero]
  exact sum_nonneg fun i hi=>div_nonneg (sq_nonneg _) (hm i hi)
 .
  have h2:0< ∑ i∈s,m i:=lt_of_le_of_ne h1 (Ne.symm h0)
  rw [div_le_iff₀ h2,mul_comm]
  have h3:∀ i∈s,e i=Real.sqrt (m i)*(e i/Real.sqrt (m i)):=by
   intro i hi
   by_cases hmi:m i=0
   . simp [hmi,he i hi hmi]
   .
    have hsq:Real.sqrt (m i)≠0:=ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hm i hi) (Ne.symm hmi)))
    exact (mul_div_cancel₀ _ hsq).symm
  have hcs:=sum_mul_sq_le_sq_mul_sq s (fun i=>Real.sqrt (m i))
   (fun i=>e i/Real.sqrt (m i))
  rw [sum_congr rfl h3]
  refine hcs.trans (le_of_eq ?_)
  congr 1
  . exact sum_congr rfl fun i hi=>Real.sq_sqrt (hm i hi)
  .
   refine sum_congr rfl fun i hi=>?_
   rw [div_pow,Real.sq_sqrt (hm i hi)]
lemma zJ {e e' m m':O} (he':0<= e') (hee':e'<= e) (hem:e<= m) (he'm':e'<= m') (hm':0<= m') (hmm':m'<= m):e ^ 2/m-2*(e-e')<= e' ^ 2/m':=by
 by_cases hm0:m=0
 .
  have he0:e=0:=by linarith
  have h0:e'=0:=by linarith
  have h2:m'=0:=by linarith
  simp [hm0,he0,h0,h2]
 .
  have h3:0< m:=lt_of_le_of_ne (by linarith) (Ne.symm hm0)
  by_cases h2:m'=0
  .
   have h0:e'=0:=by linarith
   rw [h2,h0,div_zero,sub_zero]
   have h1:e ^ 2/m<= e:=by rw [div_le_iff₀ h3];nlinarith
   linarith
  .
   have h4:0< m':=lt_of_le_of_ne hm' (Ne.symm h2)
   have h5:e' ^ 2/m<= e' ^ 2/m':=by
    rw [div_le_div_iff₀ h3 h4]
    exact mul_le_mul_of_nonneg_left hmm' (sq_nonneg e')
   have h6:(e ^ 2-e' ^ 2)/m<= 2*(e-e'):=by
    rw [div_le_iff₀ h3]
    have h7:e ^ 2-e' ^ 2=(e+e')*(e-e'):=by ring
    rw [h7]
    have h8:e+e'<= 2*m:=by linarith
    nlinarith [mul_le_mul_of_nonneg_right h8 (show 0<= e-e' by linarith)]
   have h9:e ^ 2/m-e' ^ 2/m=(e ^ 2-e' ^ 2)/m:=(sub_div _ _ _).symm
   linarith
lemma zK {α : Type*} [DecidableEq α] (q : ℕ):∀ (m : ℕ) (S:Finset α),m*q<= S.card->∃ C:Fin m->Finset α,(∀ i,C i⊆S)/\(∀ i,(C i).card=q)/\(∀ i j,i≠j->Disjoint (C i) (C j)):=by
 intro m
 induction m with
 | zero =>
  intro S _
  exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
 | succ m ih =>
  intro S hS
  have h0:q<= S.card:=by
   have:1*q<= (m+1)*q:=Nat.mul_le_mul_right q (Nat.succ_pos m)
   omega
  obtain ⟨A,hAsub,hAcard⟩:=Finset.exists_subset_card_eq h0
  have h1:m*q<= (S \ A).card:=by
   rw [card_sdiff_of_subset hAsub,hAcard]
   have:(m+1)*q=m*q+q:=by ring
   omega
  obtain ⟨C,hCsub,hCcard,hCdisj⟩:=ih (S \ A) h1
  refine ⟨Fin.cons A C,?_,?_,?_⟩
  .
   intro i
   refine Fin.cases hAsub (fun j=>(hCsub j).trans sdiff_subset) i
  .
   intro i
   refine Fin.cases hAcard hCcard i
  .
   intro i j
   refine Fin.cases ?_ (fun i'=>?_) i
   .
    refine Fin.cases (fun h=>absurd rfl h) (fun j' _=>?_) j
    exact Disjoint.mono_right (hCsub j') disjoint_sdiff_self_right
   .
    refine Fin.cases (fun _=>?_) (fun j' h=>?_) j
    . exact Disjoint.mono_left (hCsub i') disjoint_sdiff_self_left
    . exact hCdisj i' j' (fun heq=>h (congrArg Fin.succ heq))
lemma zL {α β : Type*} (X:Finset α) (Y:Finset β) (h : α->β->O) (A : α->O) (B : β->O) (η : O) (hη : 0<= η) (hA:∀ a∈X,|A a|<= 1) (hB:∀ b∈Y,|B b|<= 1) (hc4:zb X Y h<= η ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2) : |∑ a∈X,∑ b∈Y,h a b*A a*B b|<= η*(X.card:O)*(Y.card:O):=by
 let S:O:=∑ a∈X,∑ b∈Y,h a b*A a*B b
 have h0:S=∑ a∈X,A a*(∑ b∈Y,h a b*B b):=by
  simp only [S,mul_sum]
  exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
 have hA2:∑ a∈X,(A a) ^ 2<= (X.card:O):=by
  calc
   ∑ a∈X,(A a) ^ 2
    <= ∑ _a∈X,(1:O):=sum_le_sum fun a ha=>by
     have:=sq_le_sq.mpr (show |A a|<= |(1:O)| by simpa using hA a ha)
     linarith
   _ = (X.card:O):=by simp
 have h3:S ^ 2<= (X.card:O)*∑ b1∈Y,∑ b2∈Y,(B b1*B b2)*(∑ a∈X,h a b1*h a b2):=by
  have h4:=sum_mul_sq_le_sq_mul_sq X A (fun a=>∑ b∈Y,h a b*B b)
  have h5:0<= ∑ a∈X,(∑ b∈Y,h a b*B b) ^ 2:=sum_nonneg fun _ _=>sq_nonneg _
  have h6:∑ a∈X,(∑ b∈Y,h a b*B b) ^ 2=∑ b1∈Y,∑ b2∈Y,(B b1*B b2)*(∑ a∈X,h a b1*h a b2):=by
   calc
    ∑ a∈X,(∑ b∈Y,h a b*B b) ^ 2
     = ∑ a∈X,∑ b1∈Y,∑ b2∈Y,(h a b1*B b1)*(h a b2*B b2):=sum_congr rfl fun a _=>by rw [sq,Finset.sum_mul_sum]
    _ = ∑ b1∈Y,∑ a∈X,∑ b2∈Y,(h a b1*B b1)*(h a b2*B b2):=sum_comm
    _ = ∑ b1∈Y,∑ b2∈Y,∑ a∈X,(h a b1*B b1)*(h a b2*B b2):=sum_congr rfl fun b1 _=>sum_comm
    _ = ∑ b1∈Y,∑ b2∈Y,(B b1*B b2)*(∑ a∈X,h a b1*h a b2):=sum_congr rfl fun b1 _=>sum_congr rfl fun b2 _=>by
       rw [mul_sum]
       exact sum_congr rfl fun a _=>by ring
  rw [h0,<- h6]
  exact h4.trans (mul_le_mul_of_nonneg_right hA2 h5)
 have hB2:∑ p∈Y ×ˢ Y,(B p.1*B p.2) ^ 2<= (Y.card:O) ^ 2:=by
  calc
   ∑ p∈Y ×ˢ Y,(B p.1*B p.2) ^ 2
    <= ∑ _p∈Y ×ˢ Y,(1:O):=sum_le_sum fun p hp=>by
     rcases mem_product.mp hp with ⟨hp1,hp2⟩
     have h1:=hB p.1 hp1;have h2:=hB p.2 hp2
     have h12 : |B p.1*B p.2|<= 1:=by
      rw [abs_mul];exact mul_le_one₀ h1 (abs_nonneg _) h2
     have:=sq_le_sq.mpr (show |B p.1*B p.2|<= |(1:O)| by simpa using h12)
     linarith
   _ = (Y.card:O) ^ 2:=by simp [sq]
 have h7:(∑ b1∈Y,∑ b2∈Y,(B b1*B b2)*(∑ a∈X,h a b1*h a b2)) ^ 2<= (Y.card:O) ^ 2*zb X Y h:=by
  rw [<- sum_product']
  have h8:=sum_mul_sq_le_sq_mul_sq (Y ×ˢ Y)
   (fun p=>B p.1*B p.2) (fun p=>∑ a∈X,h a p.1*h a p.2)
  have h5:0<= ∑ p∈Y ×ˢ Y,(∑ a∈X,h a p.1*h a p.2) ^ 2:=sum_nonneg fun _ _=>sq_nonneg _
  have h9:∑ p∈Y ×ˢ Y,(∑ a∈X,h a p.1*h a p.2) ^ 2=zb X Y h:=by
   rw [sum_product]
   unfold zb
   calc
    ∑ y1∈Y,∑ y2∈Y,(∑ x∈X,h x y1*h x y2) ^ 2
     = ∑ y1∈Y,∑ y2∈Y,∑ x1∈X,∑ x2∈X,(h x1 y1*h x1 y2)*(h x2 y1*h x2 y2):=sum_congr rfl fun y1 _=>sum_congr rfl fun y2 _=>by
       rw [sq,Finset.sum_mul_sum]
    _ = ∑ y1∈Y,∑ x1∈X,∑ y2∈Y,∑ x2∈X,h x1 y1*h x1 y2*h x2 y1*h x2 y2:=sum_congr rfl fun y1 _=>by
       rw [sum_comm]
       exact sum_congr rfl fun x1 _=>sum_congr rfl fun y2 _=>sum_congr rfl fun x2 _=>by ring
    _ = ∑ x1∈X,∑ y1∈Y,∑ x2∈X,∑ y2∈Y,h x1 y1*h x1 y2*h x2 y1*h x2 y2:=by
      rw [sum_comm]
      exact sum_congr rfl fun x1 _=>sum_congr rfl fun y1 _=>sum_comm
    _ = ∑ x1∈X,∑ x2∈X,∑ y1∈Y,∑ y2∈Y,h x1 y1*h x1 y2*h x2 y1*h x2 y2:=sum_congr rfl fun x1 _=>sum_comm
  rw [<- h9]
  exact h8.trans (mul_le_mul_of_nonneg_right hB2 h5)
 have hS4 : |S| ^ 4<= (η*(X.card:O)*(Y.card:O)) ^ 4:=by
  have h1:(S ^ 2) ^ 2<= ((X.card:O)*∑ b1∈Y,∑ b2∈Y,(B b1*B b2)*(∑ a∈X,h a b1*h a b2)) ^ 2:=pow_le_pow_left₀ (sq_nonneg S) h3 2
  have h2 : |S| ^ 4=(S ^ 2) ^ 2:=by rw [show (4 : ℕ)=2*2 by rfl,pow_mul,sq_abs]
  rw [h2]
  calc
   (S ^ 2) ^ 2
    <= (X.card:O) ^ 2*(∑ b1∈Y,∑ b2∈Y,(B b1*B b2)*(∑ a∈X,h a b1*h a b2)) ^ 2:=by
     rw [<- mul_pow];exact h1
   _ <= (X.card:O) ^ 2*((Y.card:O) ^ 2*zb X Y h):=mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
   _ <= (X.card:O) ^ 2*((Y.card:O) ^ 2*(η ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc4 (sq_nonneg _)) (sq_nonneg _)
   _ = (η*(X.card:O)*(Y.card:O)) ^ 4:=by ring
 exact le_of_pow_le_pow_left₀ (by decide:4≠0) (by positivity) hS4
lemma zM {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (X : ι->Finset α) {u v : ι} (huv:u≠v) (F:(ι->α)->O):∑ x∈Fintype.piFinset X,F x=∑ r∈Fintype.piFinset (fun w:{w : ι // w≠u/\w≠v}=>X w.1),∑ a∈X u,∑ b∈X v,F (fun w=>if h1:w=u then a else if h2:w=v then b else r ⟨w,h1,h2⟩):=by
 let S:=Fintype.piFinset (fun w:{w : ι // w≠u/\w≠v}=>X w.1)
 have h0:(∑ r∈S,∑ a∈X u,∑ b∈X v,F (fun w=>if h1:w=u then a else if h2:w=v then b else r ⟨w,h1,h2⟩))=∑ p∈S ×ˢ (X u ×ˢ X v),F (fun w=>if h1:w=u then p.2.1 else if h2:w=v then p.2.2 else p.1 ⟨w,h1,h2⟩):=by
  rw [sum_product]
  refine sum_congr rfl fun r _=>by rw [sum_product]
 rw [h0]
 symm
 refine sum_bij
  (fun p _ w=>if h1:w=u then p.2.1 else if h2:w=v then p.2.2 else p.1 ⟨w,h1,h2⟩)
  ?_ ?_ ?_ ?_
 .
  intro p hp
  simp only [S,mem_product,Fintype.mem_piFinset] at hp ⊢
  intro w
  by_cases h1:w=u
  . subst h1;simp [hp.2.1]
  .
   by_cases h2:w=v
   . subst h2;simp [h1,hp.2.2]
   . simp [h1,h2,hp.1 ⟨w,h1,h2⟩]
 .
  intro p1 _ p2 _ heq
  have hu:=congrFun heq u
  have hv:=congrFun heq v
  simp only [↓reduceDIte,huv.symm] at hu hv
  refine Prod.ext (funext fun ⟨w,hw1,hw2⟩=>?_) (Prod.ext hu hv)
  have hw:=congrFun heq w
  simp only [hw1,hw2,↓reduceDIte] at hw
  exact hw
 .
  intro x hx
  simp only [Fintype.mem_piFinset] at hx
  refine ⟨(fun w=>x w.1,x u,x v),?_,?_⟩
  .
   simp only [S,mem_product,Fintype.mem_piFinset]
   exact ⟨fun w=>hx w.1,hx u,hx v⟩
  .
   funext w
   by_cases h1:w=u
   . subst h1;simp
   .
    by_cases h2:w=v
    . subst h2;simp [h1]
    . simp [h1,h2]
 . intro _ _;rfl
lemma zN {β : Type*} (L:List β) (f : β->O) (hf:∀ x∈L,|f x|<= 1) : |(L.map f).prod|<= 1:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  simp only [List.map_cons,List.prod_cons,abs_mul]
  have h1 : |f a|<= 1:=hf a (by simp)
  have h2 : |(t.map f).prod|<= 1:=ih fun x hx=>hf x (by simp [hx])
  exact mul_le_one₀ h1 (abs_nonneg _) h2
lemma zO {β : Type*} (L:List β) (p : β->Bool) (f : β->O):(L.map f).prod=((L.filter p).map f).prod*((L.filter (fun x=>!p x)).map f).prod:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  cases hpa:p a <;> simp [hpa,ih] <;> ring
lemma zP {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (X : ι->Finset α) {u v : ι} (huv:u≠v) (h : α->α->O) (η : O) (hη : 0<= η) (hc4:zb (X u) (X v) h<= η ^ 4*((X u).card:O) ^ 2*((X v).card:O) ^ 2) (E:List (ι × ι)) (hdisj:∀ e∈E,¬ (e.1=u/\e.2=v)/\¬ (e.1=v/\e.2=u)) (f : ι × ι->α->α->O) (hf:∀ e∈E,∀ x∈X e.1,∀ y∈X e.2,|f e x y|<= 1) : |∑ x∈Fintype.piFinset X,h (x u) (x v)*(E.map fun e=>f e (x e.1) (x e.2)).prod|<= η*∏ i : ι,((X i).card:O):=by
 let S:=Fintype.piFinset (fun w:{w : ι // w≠u/\w≠v}=>X w.1)
 let mkX:({w : ι // w≠u/\w≠v}->α)->α->α->(ι->α):=fun r a b w=>if h1:w=u then a else if h2:w=v then b else r ⟨w,h1,h2⟩
 let EA:=E.filter (fun e=>decide (e.1≠v/\e.2≠v))
 let EB:=E.filter (fun e=>!decide (e.1≠v/\e.2≠v))
 have h0:∀ r a b,mkX r a b u=a:=fun _ _ _=>by simp [mkX]
 have h3:∀ r a b,mkX r a b v=b:=fun _ _ _=>by simp [mkX,huv.symm]
 have h4:∀ r a b1 b2 w,w≠v->mkX r a b1 w=mkX r a b2 w:=by
  intro r a b1 b2 w hw;simp only [mkX];split_ifs <;> rfl
 have h5:∀ r a1 a2 b w,w≠u->mkX r a1 b w=mkX r a2 b w:=by
  intro r a1 a2 b w hw;simp only [mkX,hw,↓reduceDIte]
 have h6:(S.card:O)*((X u).card:O)*((X v).card:O)=∏ i : ι,((X i).card:O):=by
  have h1:=zM X huv (fun _=>(1:O))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h1
  rw [Fintype.card_piFinset,Nat.cast_prod] at h1
  linarith
 rw [zM X huv]
 calc
  |∑ r∈S,∑ a∈X u,∑ b∈X v,h (mkX r a b u) (mkX r a b v)*(E.map fun e=>f e (mkX r a b e.1) (mkX r a b e.2)).prod|
   <= ∑ r∈S,|∑ a∈X u,∑ b∈X v,h (mkX r a b u) (mkX r a b v)*(E.map fun e=>f e (mkX r a b e.1) (mkX r a b e.2)).prod|:=abs_sum_le_sum_abs _ _
  _ <= ∑ _r∈S,(η*((X u).card:O)*((X v).card:O)):=by
    refine sum_le_sum fun r hr=>?_
    simp only [S,Fintype.mem_piFinset] at hr
    by_cases hXu:(X u).Nonempty
    .
     by_cases hXv:(X v).Nonempty
     .
      obtain ⟨a0,ha0⟩:=hXu
      obtain ⟨b0,hb0⟩:=hXv
      let A : α->O:=fun a=>(EA.map fun e=>f e (mkX r a b0 e.1) (mkX r a b0 e.2)).prod
      let B : α->O:=fun b=>(EB.map fun e=>f e (mkX r a0 b e.1) (mkX r a0 b e.2)).prod
      have h7:∀ a∈X u,∀ b∈X v,∀ w : ι,mkX r a b w∈X w:=by
       intro a ha b hb w
       by_cases h1:w=u
       . subst h1;simpa [mkX] using ha
       .
        by_cases h2:w=v
        . subst h2;simpa [mkX,h1] using hb
        . simpa [mkX,h1,h2] using hr ⟨w,h1,h2⟩
      have h8:∑ a∈X u,∑ b∈X v,h (mkX r a b u) (mkX r a b v)*(E.map fun e=>f e (mkX r a b e.1) (mkX r a b e.2)).prod=∑ a∈X u,∑ b∈X v,h a b*A a*B b:=by
       refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
       rw [h0,h3,zO E (fun e=>decide (e.1≠v/\e.2≠v))]
       have h9:(EA.map fun e=>f e (mkX r a b e.1) (mkX r a b e.2))=(EA.map fun e=>f e (mkX r a b0 e.1) (mkX r a b0 e.2)):=by
        refine List.map_congr_left fun e he=>?_
        have hc:e.1≠v/\e.2≠v:=by simpa [EA] using (List.mem_filter.mp he).2
        rw [h4 r a b b0 e.1 hc.1,h4 r a b b0 e.2 hc.2]
       have hg:(EB.map fun e=>f e (mkX r a b e.1) (mkX r a b e.2))=(EB.map fun e=>f e (mkX r a0 b e.1) (mkX r a0 b e.2)):=by
        refine List.map_congr_left fun e he=>?_
        have hh:e∈E:=(List.mem_filter.mp he).1
        have hev:e.1=v\/e.2=v:=by
         have:=(List.mem_filter.mp he).2
         simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_and_or,not_not] at this
         exact this
        have hi:e.1≠u/\e.2≠u:=by
         have hd:=hdisj e hh
         rcases hev with h1 | h2
         . exact ⟨h1 ▸ huv.symm,fun h2=>hd.2 ⟨h1,h2⟩⟩
         . exact ⟨fun h1=>hd.1 ⟨h1,h2⟩,h2 ▸ huv.symm⟩
        rw [h5 r a a0 b e.1 hi.1,h5 r a a0 b e.2 hi.2]
       rw [h9,hg,mul_assoc]
      rw [h8]
      refine zL (X u) (X v) h A B η hη ?_ ?_ hc4
      .
       intro a ha
       refine zN EA _ fun e he=>?_
       exact hf e (List.mem_filter.mp he).1 _ (h7 a ha b0 hb0 e.1) _ (h7 a ha b0 hb0 e.2)
      .
       intro b hb
       refine zN EB _ fun e he=>?_
       exact hf e (List.mem_filter.mp he).1 _ (h7 a0 ha0 b hb e.1) _ (h7 a0 ha0 b hb e.2)
     .
      have hj:X v=∅:=Finset.not_nonempty_iff_eq_empty.mp hXv
      simp [hj]
    .
     have hk:X u=∅:=Finset.not_nonempty_iff_eq_empty.mp hXu
     simp [hk]
  _ = η*∏ i : ι,((X i).card:O):=by
    rw [sum_const,nsmul_eq_mul,<- h6];ring
lemma zQ {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (X : ι->Finset α) (E:List (ι × ι)) (hSimple:∀ e∈E,e.1≠e.2) (hNodup:E.Pairwise (fun e1 e2=>¬ (e1.1=e2.1/\e1.2=e2.2)/\¬ (e1.1=e2.2/\e1.2=e2.1))) (g : ι × ι->α->α->O) (p : ι × ι->O) (η : O) (hη : 0<= η) (hg:∀ e∈E,∀ x∈X e.1,∀ y∈X e.2,|g e x y|<= 1) (hp:∀ e∈E,|p e|<= 1) (hc4:∀ e∈E,zb (X e.1) (X e.2) (fun x y=>g e x y-p e)<= η ^ 4*((X e.1).card:O) ^ 2*((X e.2).card:O) ^ 2) : |∑ x∈Fintype.piFinset X,(E.map fun e=>g e (x e.1) (x e.2)).prod-(E.map p).prod*∏ i : ι,((X i).card:O)|<= (E.length:O)*η*∏ i : ι,((X i).card:O):=by
 induction E with
 | nil =>
  simp [Fintype.card_piFinset]
 | cons e E' ih =>
  have h0:e.1≠e.2:=hSimple e (by simp)
  have h3:∀ e'∈E',e'.1≠e'.2:=fun e' he'=>hSimple e' (by simp [he'])
  have h4:=List.pairwise_cons.mp hNodup
  have h5:∀ e'∈E',¬ (e'.1=e.1/\e'.2=e.2)/\¬ (e'.1=e.2/\e'.2=e.1):=by
   intro e' he'
   have h:=h4.1 e' he'
   exact ⟨fun ⟨h1,h2⟩=>h.1 ⟨h1.symm,h2.symm⟩,fun ⟨h1,h2⟩=>h.2 ⟨h2.symm,h1.symm⟩⟩
  have hih:=ih h3 h4.2
   (fun e' he'=>hg e' (by simp [he']))
   (fun e' he'=>hp e' (by simp [he']))
   (fun e' he'=>hc4 e' (by simp [he']))
  have h6:=zP X h0 (fun x y=>g e x y-p e) η hη
   (hc4 e (by simp)) E' h5 g (fun e' he'=>hg e' (by simp [he']))
  have h7:(∑ x∈Fintype.piFinset X,((e :: E').map fun e'=>g e' (x e'.1) (x e'.2)).prod) -
    ((e :: E').map p).prod*∏ i : ι,((X i).card:O) =
    (∑ x∈Fintype.piFinset X,(g e (x e.1) (x e.2)-p e)*(E'.map fun e'=>g e' (x e'.1) (x e'.2)).prod) +
    p e*((∑ x∈Fintype.piFinset X,(E'.map fun e'=>g e' (x e'.1) (x e'.2)).prod) -
     (E'.map p).prod*∏ i : ι,((X i).card:O)):=by
   simp only [List.map_cons,List.prod_cons,sub_mul,sum_sub_distrib,<- mul_sum]
   ring
  rw [h7]
  have h8:=abs_add_le
   (∑ x∈Fintype.piFinset X,(g e (x e.1) (x e.2)-p e)*(E'.map fun e'=>g e' (x e'.1) (x e'.2)).prod)
   (p e*((∑ x∈Fintype.piFinset X,(E'.map fun e'=>g e' (x e'.1) (x e'.2)).prod) -
    (E'.map p).prod*∏ i : ι,((X i).card:O)))
  have hpe : |p e|<= 1:=hp e (by simp)
  have h2 : |p e*((∑ x∈Fintype.piFinset X,(E'.map fun e'=>g e' (x e'.1) (x e'.2)).prod) -
    (E'.map p).prod*∏ i : ι,((X i).card:O))| ≤
    (E'.length:O)*η*∏ i : ι,((X i).card:O):=by
   rw [abs_mul]
   calc
    |p e| * |_ - _|
     <= 1*((E'.length:O)*η*∏ i : ι,((X i).card:O)):=mul_le_mul hpe hih (abs_nonneg _) (by norm_num)
    _ = (E'.length:O)*η*∏ i : ι,((X i).card:O):=one_mul _
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
  linarith
lemma zR {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (η : O) (hη : 0<= η) (h12:zc χ a X Y η) (h23:zc χ b Y Z η) (h13:zc χ c X Z η) : |zf χ a b c X Y Z-za χ a X Y*za χ b Y Z*za χ c X Z*((X.card:O)*(Y.card:O)*(Z.card:O))|<= 3*η*((X.card:O)*(Y.card:O)*(Z.card:O)):=by
 let dom:Fin 3->Finset (Fin n):=![X,Y,Z]
 let E:List (Fin 3 × Fin 3):=[(0,1),(1,2),(0,2)]
 let g:Fin 3 × Fin 3->Fin n->Fin n->O:=fun e x y=>if e=(0,1) then x9 χ a x y else if e=(1,2) then x9 χ b x y else x9 χ c x y
 let p:Fin 3 × Fin 3->O:=fun e=>if e=(0,1) then za χ a X Y else if e=(1,2) then za χ b Y Z else za χ c X Z
 have h0:=zQ dom E (by decide) (by decide) g p η hη
  (fun e he x _ y _=>by
   simp only [g];split_ifs <;>
    . rw [abs_of_nonneg (zn _ _ _ _)];exact zo _ _ _ _)
  (fun e he=>by
   simp only [p];split_ifs <;>
    . rw [abs_of_nonneg (zq _ _ _ _)];exact zr _ _ _ _)
  (fun e he=>by
   simp only [E,List.mem_cons,List.not_mem_nil,or_false] at he
   rcases he with rfl | rfl | rfl
   . simpa [zc,dom,g,p] using h12
   . simpa [zc,dom,g,p] using h23
   . simpa [zc,dom,g,p] using h13)
 have h1:(∏ i:Fin 3,((dom i).card:O))=(X.card:O)*(Y.card:O)*(Z.card:O):=by
  simp [Fin.prod_univ_three,dom,mul_assoc]
 have h2:∑ x∈Fintype.piFinset dom,(E.map fun e=>g e (x e.1) (x e.2)).prod=zf χ a b c X Y Z:=by
  unfold zf ze
  have h3:∑ x∈Fintype.piFinset dom,(E.map fun e=>g e (x e.1) (x e.2)).prod=∑ q∈X ×ˢ (Y ×ˢ Z),x9 χ a q.1 q.2.1*x9 χ b q.2.1 q.2.2*x9 χ c q.1 q.2.2:=by
   refine sum_bij (fun x _=>(x 0,x 1,x 2)) ?_ ?_ ?_ ?_
   .
    intro x hx;simp only [Fintype.mem_piFinset,dom] at hx
    exact mem_product.mpr ⟨hx 0,mem_product.mpr ⟨hx 1,hx 2⟩⟩
   .
    intro x1 _ x2 _ heq;funext i;fin_cases i
    . exact congrArg Prod.fst heq
    . exact congrArg (fun p=>p.2.1) heq
    . exact congrArg (fun p=>p.2.2) heq
   .
    intro ⟨x,y,z⟩ hxyz
    simp only [mem_product] at hxyz
    refine ⟨![x,y,z],?_,rfl⟩
    simp only [Fintype.mem_piFinset];intro i;fin_cases i <;> simp [dom,hxyz]
   . intro x _;simp [E,g,mul_assoc]
  rw [h3,sum_product]
  refine sum_congr rfl fun x _=>sum_product _ _ _
 have h4:(E.map p).prod=za χ a X Y*za χ b Y Z*za χ c X Z:=by
  simp [E,p,mul_assoc]
 rw [h2,h4,h1] at h0
 simpa [E] using h0
def zS {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (s u:Fin n × Fin n × Fin n):O:=x9 χ a s.1 s.2.1*x9 χ a s.1 u.2.1*x9 χ a u.1 s.2.1*x9 χ a u.1 u.2.1*x9 χ b s.2.1 s.2.2*x9 χ b s.2.1 u.2.2*x9 χ b u.2.1 s.2.2*x9 χ b u.2.1 u.2.2*x9 χ c s.1 s.2.2*x9 χ c s.1 u.2.2*x9 χ c u.1 s.2.2*x9 χ c u.1 u.2.2
lemma zT {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (η : O) (hη : 0<= η) (h12:zc χ a X Y η) (h23:zc χ b Y Z η) (h13:zc χ c X Z η) :
  let D:=za χ a X Y*za χ b Y Z*za χ c X Z
  ∑ s∈X ×ˢ (Y ×ˢ Z),∑ u∈X ×ˢ (Y ×ˢ Z),zS χ a b c s u<= (D ^ 4+12*η)*((X.card:O) ^ 2*(Y.card:O) ^ 2*(Z.card:O) ^ 2):=by
 intro D
 let dom:Fin 6->Finset (Fin n):=![X,X,Y,Y,Z,Z]
 let E:List (Fin 6 × Fin 6):=[(0,2),(0,3),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(0,4),(0,5),(1,4),(1,5)]
 let g:Fin 6 × Fin 6->Fin n->Fin n->O:=fun e x y=>if e.2.val< 4 then x9 χ a x y else if e.1.val >= 2 then x9 χ b x y else x9 χ c x y
 let p:Fin 6 × Fin 6->O:=fun e=>if e.2.val< 4 then za χ a X Y else if e.1.val >= 2 then za χ b Y Z else za χ c X Z
 have h0:=zQ dom E (by decide) (by decide) g p η hη
  (fun e _ x _ y _=>by
   simp only [g];split_ifs <;>
    . rw [abs_of_nonneg (zn _ _ _ _)];exact zo _ _ _ _)
  (fun e _=>by
   simp only [p];split_ifs <;>
    . rw [abs_of_nonneg (zq _ _ _ _)];exact zr _ _ _ _)
  (fun e he=>by
   simp only [E,List.mem_cons,List.not_mem_nil,or_false] at he
   rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first
    | simpa [zc,dom,g,p] using h12
    | simpa [zc,dom,g,p] using h23
    | simpa [zc,dom,g,p] using h13)
 have h3:(∏ i:Fin 6,((dom i).card:O))=(X.card:O) ^ 2*(Y.card:O) ^ 2*(Z.card:O) ^ 2:=by
  simp [Fin.prod_univ_six,dom];ring
 have h4:(E.map p).prod=D ^ 4:=by
  simp only [E,p,D,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.isValue];norm_num;ring
 have h5:∑ x∈Fintype.piFinset dom,(E.map fun e=>g e (x e.1) (x e.2)).prod=∑ s∈X ×ˢ (Y ×ˢ Z),∑ u∈X ×ˢ (Y ×ˢ Z),zS χ a b c s u:=by
  rw [<- sum_product']
  refine sum_bij (fun x _=>((x 0,x 2,x 4),(x 1,x 3,x 5))) ?_ ?_ ?_ ?_
  .
   intro x hx;simp only [Fintype.mem_piFinset,dom] at hx
   exact mem_product.mpr ⟨mem_product.mpr ⟨hx 0,mem_product.mpr ⟨hx 2,hx 4⟩⟩,mem_product.mpr ⟨hx 1,mem_product.mpr ⟨hx 3,hx 5⟩⟩⟩
  .
   intro x1 _ x2 _ heq
   have h1:=congrArg Prod.fst heq;have h2:=congrArg Prod.snd heq
   funext i;fin_cases i
   . exact congrArg Prod.fst h1
   . exact congrArg Prod.fst h2
   . exact congrArg (fun q=>q.2.1) h1
   . exact congrArg (fun q=>q.2.1) h2
   . exact congrArg (fun q=>q.2.2) h1
   . exact congrArg (fun q=>q.2.2) h2
  .
   intro ⟨⟨x0,y0,z0⟩,⟨x1,y1,z1⟩⟩ hmem
   simp only [mem_product] at hmem
   refine ⟨![x0,x1,y0,y1,z0,z1],?_,rfl⟩
   simp only [Fintype.mem_piFinset];intro i;fin_cases i <;> simp [dom,hmem]
  .
   intro x _
   simp only [E,g,zS,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
   norm_num;ring
 rw [h5,h4,h3] at h0
 have h6:(E.length:O)=12:=by norm_num [E]
 rw [h6] at h0
 linarith [(abs_le.mp h0).2]
lemma zU {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (η : O) (hη : 0<= η) (h12:zc χ a X Y η) (h23:zc χ b Y Z η) (h13:zc χ c X Z η) :
  let D:=za χ a X Y*za χ b Y Z*za χ c X Z
  ∑ s∈X ×ˢ (Y ×ˢ Z),∑ s'∈X ×ˢ (Y ×ˢ Z),∑ u∈X ×ˢ (Y ×ˢ Z),zS χ a b c s u*zS χ a b c s' u<= (D ^ 7+21*η)*((X.card:O) ^ 3*(Y.card:O) ^ 3*(Z.card:O) ^ 3):=by
 intro D
 let dom:Fin 9->Finset (Fin n):=![X,X,X,Y,Y,Y,Z,Z,Z]
 let E:List (Fin 9 × Fin 9):=[(0,3),(0,5),(2,3),(2,5),(1,4),(1,5),(2,4),(3,6),(3,8),(5,6),(5,8),(4,7),(4,8),(5,7),(0,6),(0,8),(2,6),(2,8),(1,7),(1,8),(2,7)]
 let g:Fin 9 × Fin 9->Fin n->Fin n->O:=fun e x y=>if e.2.val< 6 then x9 χ a x y else if e.1.val >= 3 then x9 χ b x y else x9 χ c x y
 let p:Fin 9 × Fin 9->O:=fun e=>if e.2.val< 6 then za χ a X Y else if e.1.val >= 3 then za χ b Y Z else za χ c X Z
 have h0:=zQ dom E (by decide) (by decide) g p η hη
  (fun e _ x _ y _=>by
   simp only [g];split_ifs <;>
    . rw [abs_of_nonneg (zn _ _ _ _)];exact zo _ _ _ _)
  (fun e _=>by
   simp only [p];split_ifs <;>
    . rw [abs_of_nonneg (zq _ _ _ _)];exact zr _ _ _ _)
  (fun e he=>by
   simp only [E,List.mem_cons,List.not_mem_nil,or_false] at he
   rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first
    | simpa [zc,dom,g,p] using h12
    | simpa [zc,dom,g,p] using h23
    | simpa [zc,dom,g,p] using h13)
 have h4:(∏ i:Fin 9,((dom i).card:O))=(X.card:O) ^ 3*(Y.card:O) ^ 3*(Z.card:O) ^ 3:=by
  simp [Fin.prod_univ_succ,dom];ring
 have h5:(E.map p).prod=D ^ 7:=by
  simp only [E,p,D,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  norm_num;ring
 have hsq:∀ (c0:Fin t) (x y:Fin n),x9 χ c0 x y*x9 χ c0 x y=x9 χ c0 x y:=by
  intro c0 x y;unfold x9;split_ifs <;> norm_num
 have h6:∑ x∈Fintype.piFinset dom,(E.map fun e=>g e (x e.1) (x e.2)).prod=∑ s∈X ×ˢ (Y ×ˢ Z),∑ s'∈X ×ˢ (Y ×ˢ Z),∑ u∈X ×ˢ (Y ×ˢ Z),zS χ a b c s u*zS χ a b c s' u:=by
  let T:=X ×ˢ (Y ×ˢ Z)
  have h7:(∑ s∈T,∑ s'∈T,∑ u∈T,zS χ a b c s u*zS χ a b c s' u)=∑ q∈T ×ˢ (T ×ˢ T),zS χ a b c q.1 q.2.2*zS χ a b c q.2.1 q.2.2:=by
   symm
   rw [sum_product]
   refine sum_congr rfl fun s _=>sum_product _ _ _
  change _ = ∑ s∈T,∑ s'∈T,∑ u∈T,zS χ a b c s u*zS χ a b c s' u
  rw [h7]
  refine sum_bij (fun x _=>((x 0,x 3,x 6),((x 1,x 4,x 7),(x 2,x 5,x 8)))) ?_ ?_ ?_ ?_
  .
   intro x hx;simp only [Fintype.mem_piFinset,dom] at hx
   exact mem_product.mpr ⟨mem_product.mpr ⟨hx 0,mem_product.mpr ⟨hx 3,hx 6⟩⟩,mem_product.mpr ⟨mem_product.mpr ⟨hx 1,mem_product.mpr ⟨hx 4,hx 7⟩⟩,mem_product.mpr ⟨hx 2,mem_product.mpr ⟨hx 5,hx 8⟩⟩⟩⟩
  .
   intro x1 _ x2 _ heq
   have h1:=congrArg Prod.fst heq
   have h2:=congrArg (fun q=>q.2.1) heq
   have h3:=congrArg (fun q=>q.2.2) heq
   funext i;fin_cases i
   . exact congrArg Prod.fst h1
   . exact congrArg Prod.fst h2
   . exact congrArg Prod.fst h3
   . exact congrArg (fun q=>q.2.1) h1
   . exact congrArg (fun q=>q.2.1) h2
   . exact congrArg (fun q=>q.2.1) h3
   . exact congrArg (fun q=>q.2.2) h1
   . exact congrArg (fun q=>q.2.2) h2
   . exact congrArg (fun q=>q.2.2) h3
  .
   intro ⟨⟨x0,y0,z0⟩,⟨⟨x0',y0',z0'⟩,⟨x1,y1,z1⟩⟩⟩ hmem
   simp only [T,mem_product] at hmem
   refine ⟨![x0,x0',x1,y0,y0',y1,z0,z0',z1],?_,rfl⟩
   simp only [Fintype.mem_piFinset];intro i;fin_cases i <;> simp [dom,hmem]
  .
   intro x _
   have h8:∀ (i j:Fin 9),g (i,j) (x i) (x j)=if j.val< 6 then x9 χ a (x i) (x j)
      else if i.val >= 3 then x9 χ b (x i) (x j)
      else x9 χ c (x i) (x j):=fun _ _=>rfl
   simp only [E,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,h8]
   simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Fin.isValue,show (3:Fin 9).val=3 from rfl,show (4:Fin 9).val=4 from rfl,show (5:Fin 9).val=5 from rfl,show (6:Fin 9).val=6 from rfl,show (7:Fin 9).val=7 from rfl,show (8:Fin 9).val=8 from rfl]
   norm_num
   unfold zS
   have h25:=hsq a (x 2) (x 5)
   have h58:=hsq b (x 5) (x 8)
   have h28:=hsq c (x 2) (x 8)
   calc _ = (x9 χ a (x 0) (x 3)*x9 χ a (x 0) (x 5)*x9 χ a (x 2) (x 3)*x9 χ a (x 1) (x 4)*x9 χ a (x 1) (x 5)*x9 χ a (x 2) (x 4)*x9 χ b (x 3) (x 6)*x9 χ b (x 3) (x 8)*x9 χ b (x 5) (x 6)*x9 χ b (x 4) (x 7)*x9 χ b (x 4) (x 8)*x9 χ b (x 5) (x 7)*x9 χ c (x 0) (x 6)*x9 χ c (x 0) (x 8)*x9 χ c (x 2) (x 6)*x9 χ c (x 1) (x 7)*x9 χ c (x 1) (x 8)*x9 χ c (x 2) (x 7))*(x9 χ a (x 2) (x 5)*x9 χ b (x 5) (x 8)*x9 χ c (x 2) (x 8)):=by ring
    _ = (x9 χ a (x 0) (x 3)*x9 χ a (x 0) (x 5)*x9 χ a (x 2) (x 3)*x9 χ a (x 1) (x 4)*x9 χ a (x 1) (x 5)*x9 χ a (x 2) (x 4)*x9 χ b (x 3) (x 6)*x9 χ b (x 3) (x 8)*x9 χ b (x 5) (x 6)*x9 χ b (x 4) (x 7)*x9 χ b (x 4) (x 8)*x9 χ b (x 5) (x 7)*x9 χ c (x 0) (x 6)*x9 χ c (x 0) (x 8)*x9 χ c (x 2) (x 6)*x9 χ c (x 1) (x 7)*x9 χ c (x 1) (x 8)*x9 χ c (x 2) (x 7))*((x9 χ a (x 2) (x 5)*x9 χ a (x 2) (x 5))*(x9 χ b (x 5) (x 8)*x9 χ b (x 5) (x 8))*(x9 χ c (x 2) (x 8)*x9 χ c (x 2) (x 8))):=by rw [h25,h58,h28]
    _ = _:=by ring
 rw [h6,h5,h4] at h0
 have h9:(E.length:O)=21:=by norm_num [E]
 rw [h9] at h0
 linarith [(abs_le.mp h0).2]
lemma zV {n t : ℕ} (χ : Fin n->Fin n->Fin t) (a:Fin t) (X Y:Finset (Fin n)) (η : O) (hη : 0< η) (hX:X.Nonempty) (hY:Y.Nonempty) (hirreg : ¬ zc χ a X Y η):∃ x1∈X,∃ y1∈Y,
   let Xpart:Bool->Finset (Fin n):=fun b=>X.filter (fun x=>decide (χ x y1=a)=b)
   let Ypart:Bool->Finset (Fin n):=fun b=>Y.filter (fun y=>decide (χ x1 y=a)=b)
   ((X.card:O)*(Y.card:O))*((za χ a X Y) ^ 2+η ^ 8)<= ∑ r:Bool,∑ s:Bool,((Xpart r).card:O)*((Ypart s).card:O)*(za χ a (Xpart r) (Ypart s)) ^ 2:=by
 let d:O:=za χ a X Y
 let f:Fin n->Fin n->O:=fun x y=>x9 χ a x y-d
 have h5:∀ x y,|f x y|<= 1:=by
  intro x y
  have h1:=zn χ a x y;have h2:=zo χ a x y
  have h3:=zq χ a X Y;have h4:=zr χ a X Y
  rw [abs_le];constructor <;> linarith
 have hgt : η ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2< zb X Y f:=lt_of_not_ge hirreg
 have h6:zb X Y f=∑ x1∈X,∑ y1∈Y,f x1 y1*(∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)):=by
  unfold zb
  calc
   ∑ x1∈X,∑ x2∈X,∑ y1∈Y,∑ y2∈Y,f x1 y1*f x1 y2*f x2 y1*f x2 y2
    = ∑ x1∈X,∑ y1∈Y,∑ x2∈X,∑ y2∈Y,f x1 y1*(f x2 y2*(f x2 y1*f x1 y2)):=sum_congr rfl fun x1 _=>by
      rw [sum_comm]
      exact sum_congr rfl fun y1 _=>sum_congr rfl fun x2 _=>sum_congr rfl fun y2 _=>by ring
   _ = ∑ x1∈X,∑ y1∈Y,f x1 y1*(∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)):=sum_congr rfl fun x1 _=>sum_congr rfl fun y1 _=>by
      rw [mul_sum];exact sum_congr rfl fun x2 _=>(mul_sum _ _ _).symm
 have hex:∃ x1∈X,∃ y1∈Y,η ^ 4*(X.card:O)*(Y.card:O)<= |∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)|:=by
  by_contra hall
  push Not at hall
  have hle:zb X Y f<= ∑ x1∈X,∑ y1∈Y,|∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)|:=by
   rw [h6]
   refine sum_le_sum fun x1 _=>sum_le_sum fun y1 _=>?_
   have h1:f x1 y1*(∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2))<= |f x1 y1*(∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2))|:=le_abs_self _
   rw [abs_mul] at h1
   calc _ <= |f x1 y1| * |∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)|:=h1
    _ <= 1*|∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)|:=mul_le_mul_of_nonneg_right (h5 x1 y1) (abs_nonneg _)
    _ = _:=one_mul _
  have hlt:∑ x1∈X,∑ y1∈Y,|∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)| <
    η ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2:=by
   calc
    ∑ x1∈X,∑ y1∈Y,|∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)|
     < ∑ _x1∈X,∑ _y1∈Y,(η ^ 4*(X.card:O)*(Y.card:O)):=sum_lt_sum_of_nonempty hX fun x1 hx1=>sum_lt_sum_of_nonempty hY fun y1 hy1=>hall x1 hx1 y1 hy1
    _ = η ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2:=by simp;ring
  linarith
 obtain ⟨x1,hx1,y1,hy1,hcorr⟩:=hex
 refine ⟨x1,hx1,y1,hy1,?_⟩
 intro Xpart Ypart
 let cX:Bool->O:=fun r=>(if r then 1 else 0)-d
 let cY:Bool->O:=fun s=>(if s then 1 else 0)-d
 have h7:∀ r s:Bool,|cX r*cY s|<= 1:=by
  intro r s
  have hd0:=zq χ a X Y;have hd1:=zr χ a X Y
  have h1 : |cX r|<= 1:=by cases r <;> (simp only [cX,↓reduceIte,Bool.false_eq_true];rw [abs_le];constructor <;> linarith)
  have h2 : |cY s|<= 1:=by cases s <;> (simp only [cY,↓reduceIte,Bool.false_eq_true];rw [abs_le];constructor <;> linarith)
  rw [abs_mul];exact mul_le_one₀ h1 (abs_nonneg _) h2
 have h8:∀ g:Fin n->O,∑ x∈X,g x=∑ r:Bool,∑ x∈Xpart r,g x:=by
  intro g
  have h9:X=Xpart true ∪ Xpart false:=by
   ext x;simp only [Xpart,mem_union,mem_filter];cases decide (χ x y1=a) <;> simp
  have ha:Disjoint (Xpart true) (Xpart false):=by
   rw [disjoint_left];intro x h1 h2;simp only [Xpart,mem_filter] at h1 h2;rw [h1.2] at h2;cases h2.2
  rw [Fintype.sum_bool,<- sum_union ha,<- h9]
 have hb:∀ g:Fin n->O,∑ y∈Y,g y=∑ s:Bool,∑ y∈Ypart s,g y:=by
  intro g
  have h9:Y=Ypart true ∪ Ypart false:=by
   ext y;simp only [Ypart,mem_union,mem_filter];cases decide (χ x1 y=a) <;> simp
  have ha:Disjoint (Ypart true) (Ypart false):=by
   rw [disjoint_left];intro y h1 h2;simp only [Ypart,mem_filter] at h1 h2;rw [h1.2] at h2;cases h2.2
  rw [Fintype.sum_bool,<- sum_union ha,<- h9]
 have hc:∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)=∑ p:Bool × Bool,(((Xpart p.1).card:O)*((Ypart p.2).card:O))*(cX p.1*cY p.2)*(za χ a (Xpart p.1) (Ypart p.2)-d):=by
  rw [h8,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _=>?_
  have h1:∑ x2∈Xpart r,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)=∑ s:Bool,∑ x2∈Xpart r,∑ y2∈Ypart s,f x2 y2*(f x2 y1*f x1 y2):=by
   rw [sum_congr rfl fun x2 _=>hb (fun y2=>f x2 y2*(f x2 y1*f x1 y2)),sum_comm]
  rw [h1]
  refine sum_congr rfl fun s _=>?_
  have hd:∑ x2∈Xpart r,∑ y2∈Ypart s,f x2 y2*(f x2 y1*f x1 y2)=(cX r*cY s)*∑ x2∈Xpart r,∑ y2∈Ypart s,f x2 y2:=by
   rw [mul_sum]
   refine sum_congr rfl fun x2 hx2=>?_
   rw [mul_sum]
   refine sum_congr rfl fun y2 hy2=>?_
   have hx2':decide (χ x2 y1=a)=r:=(mem_filter.mp hx2).2
   have hy2':decide (χ x1 y2=a)=s:=(mem_filter.mp hy2).2
   have hfx:f x2 y1=cX r:=by
    simp only [f,x9,cX,<- hx2'];by_cases h : χ x2 y1=a <;> simp [h]
   have hfy:f x1 y2=cY s:=by
    simp only [f,x9,cY,<- hy2'];by_cases h : χ x1 y2=a <;> simp [h]
   rw [hfx,hfy];ring
  rw [hd]
  have hg:∑ x2∈Xpart r,∑ y2∈Ypart s,f x2 y2=((Xpart r).card:O)*((Ypart s).card:O)*(za χ a (Xpart r) (Ypart s)-d):=by
   simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul]
   by_cases h0:((Xpart r).card:O)*((Ypart s).card:O)=0
   .
    rcases mul_eq_zero.mp h0 with h1 | h2
    .
     have hX0:Xpart r=∅:=card_eq_zero.mp (Nat.cast_eq_zero.mp h1)
     simp [hX0]
    .
     have hY0:Ypart s=∅:=card_eq_zero.mp (Nat.cast_eq_zero.mp h2)
     simp [hY0]
   .
    unfold za
    rw [mul_sub,mul_div_cancel₀ _ h0];ring
  rw [hg];ring
 let w:Bool × Bool->O:=fun p=>((Xpart p.1).card:O)*((Ypart p.2).card:O)
 have hh:∀ p,0<= w p:=fun _=>by positivity
 have hi:∑ p:Bool × Bool,w p=(X.card:O)*(Y.card:O):=by
  rw [Fintype.sum_prod_type]
  have hXc:∑ r:Bool,((Xpart r).card:O)=(X.card:O):=by
   have h:=h8 (fun _=>(1:O))
   simp only [sum_const,nsmul_eq_mul,mul_one] at h;exact h.symm
  have hYc:∑ s:Bool,((Ypart s).card:O)=(Y.card:O):=by
   have h:=hb (fun _=>(1:O))
   simp only [sum_const,nsmul_eq_mul,mul_one] at h;exact h.symm
  calc
   ∑ r:Bool,∑ s:Bool,((Xpart r).card:O)*((Ypart s).card:O)
    = (∑ r:Bool,((Xpart r).card:O))*(∑ s:Bool,((Ypart s).card:O)):=(Finset.sum_mul_sum _ _ _ _).symm
   _ = (X.card:O)*(Y.card:O):=by rw [hXc,hYc]
 have hcs:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Bool × Bool))
  (fun p=>Real.sqrt (w p)*(cX p.1*cY p.2))
  (fun p=>Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d))
 have hj:(∑ p:Bool × Bool,(Real.sqrt (w p)*(cX p.1*cY p.2))*(Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d)))=∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2):=by
  rw [hc]
  refine sum_congr rfl fun p _=>?_
  have hsq:=Real.mul_self_sqrt (hh p)
  calc
   (Real.sqrt (w p)*(cX p.1*cY p.2))*(Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d))
    = (Real.sqrt (w p)*Real.sqrt (w p))*(cX p.1*cY p.2)*(za χ a (Xpart p.1) (Ypart p.2)-d):=by ring
   _ = w p*(cX p.1*cY p.2)*(za χ a (Xpart p.1) (Ypart p.2)-d):=by rw [hsq]
 have hk:∑ p:Bool × Bool,(Real.sqrt (w p)*(cX p.1*cY p.2)) ^ 2<= (X.card:O)*(Y.card:O):=by
  rw [<- hi]
  refine sum_le_sum fun p _=>?_
  rw [mul_pow,Real.sq_sqrt (hh p)]
  have hl:(cX p.1*cY p.2) ^ 2<= 1:=by
   have:=sq_le_sq.mpr (show |cX p.1*cY p.2|<= |(1:O)| by simpa using h7 p.1 p.2)
   linarith
  nlinarith [hh p]
 have hm:∑ p:Bool × Bool,(Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d)) ^ 2=(∑ r:Bool,∑ s:Bool,w (r,s)*(za χ a (Xpart r) (Ypart s)) ^ 2) -
    (X.card:O)*(Y.card:O)*d ^ 2:=by
  have hn:∑ p:Bool × Bool,w p*za χ a (Xpart p.1) (Ypart p.2)=(X.card:O)*(Y.card:O)*d:=by
   have ho:∀ p:Bool × Bool,w p*za χ a (Xpart p.1) (Ypart p.2)=∑ x∈Xpart p.1,∑ y∈Ypart p.2,x9 χ a x y:=by
    intro p
    by_cases h0:w p=0
    .
     rcases mul_eq_zero.mp h0 with h1 | h2
     .
      have hX0:Xpart p.1=∅:=card_eq_zero.mp (Nat.cast_eq_zero.mp h1)
      simp [w,hX0]
     .
      have hY0:Ypart p.2=∅:=card_eq_zero.mp (Nat.cast_eq_zero.mp h2)
      simp [w,hY0]
    . exact mul_div_cancel₀ _ h0
   simp_rw [ho]
   rw [Fintype.sum_prod_type]
   have hp:∑ r:Bool,∑ s:Bool,∑ x∈Xpart r,∑ y∈Ypart s,x9 χ a x y=∑ x∈X,∑ y∈Y,x9 χ a x y:=by
    rw [h8]
    refine sum_congr rfl fun r _=>?_
    rw [sum_comm]
    exact sum_congr rfl fun x _=>(hb _).symm
   rw [hp]
   have hq:(X.card:O)*(Y.card:O)≠0:=by
    have h1:(0:O)< X.card:=Nat.cast_pos.mpr hX.card_pos
    have h2:(0:O)< Y.card:=Nat.cast_pos.mpr hY.card_pos
    positivity
   exact (mul_div_cancel₀ _ hq).symm
  have hr:∑ p:Bool × Bool,(Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d)) ^ 2=(∑ p:Bool × Bool,w p*(za χ a (Xpart p.1) (Ypart p.2)) ^ 2) -
    2*d*(∑ p:Bool × Bool,w p*za χ a (Xpart p.1) (Ypart p.2)) +
    d ^ 2*(∑ p:Bool × Bool,w p):=by
   have hs:∀ p:Bool × Bool,(Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d)) ^ 2=w p*(za χ a (Xpart p.1) (Ypart p.2)) ^ 2 -
     2*d*(w p*za χ a (Xpart p.1) (Ypart p.2)) +
     d ^ 2*w p:=by
    intro p;rw [mul_pow,Real.sq_sqrt (hh p)];ring
   simp_rw [hs,sum_add_distrib,sum_sub_distrib,<- mul_sum]
  rw [hr,hn,hi,Fintype.sum_prod_type]
  ring
 have ht:0< (X.card:O)*(Y.card:O):=by
  have h1:(0:O)< X.card:=Nat.cast_pos.mpr hX.card_pos
  have h2:(0:O)< Y.card:=Nat.cast_pos.mpr hY.card_pos
  positivity
 have hu:(η ^ 4*(X.card:O)*(Y.card:O)) ^ 2<= (∑ x2∈X,∑ y2∈Y,f x2 y2*(f x2 y1*f x1 y2)) ^ 2:=by
  have h1:=pow_le_pow_left₀ (by positivity) hcorr 2
  simpa [sq_abs] using h1
 have hv:0<= ∑ p:Bool × Bool,(Real.sqrt (w p)*(za χ a (Xpart p.1) (Ypart p.2)-d)) ^ 2:=sum_nonneg fun _ _=>sq_nonneg _
 rw [hj] at hcs
 have hw:(η ^ 4*(X.card:O)*(Y.card:O)) ^ 2<= ((X.card:O)*(Y.card:O))*((∑ r:Bool,∑ s:Bool,w (r,s)*(za χ a (Xpart r) (Ypart s)) ^ 2) -
     (X.card:O)*(Y.card:O)*d ^ 2):=by
  rw [<- hm]
  exact hu.trans (hcs.trans (mul_le_mul_of_nonneg_right hk hv))
 have hx:((X.card:O)*(Y.card:O))*(η ^ 8)<= ((X.card:O)*(Y.card:O))*((∑ r:Bool,∑ s:Bool,w (r,s)*(za χ a (Xpart r) (Ypart s)) ^ 2) /
     ((X.card:O)*(Y.card:O))-d ^ 2):=by
  have h1:((X.card:O)*(Y.card:O))*((X.card:O)*(Y.card:O)*η ^ 8)<= ((X.card:O)*(Y.card:O))*((∑ r:Bool,∑ s:Bool,w (r,s)*(za χ a (Xpart r) (Ypart s)) ^ 2) -
      (X.card:O)*(Y.card:O)*d ^ 2):=by
   have:(η ^ 4*(X.card:O)*(Y.card:O)) ^ 2=((X.card:O)*(Y.card:O))*((X.card:O)*(Y.card:O)*η ^ 8):=by ring
   linarith
  have h2:=le_of_mul_le_mul_left h1 ht
  rw [mul_sub,mul_div_cancel₀ _ ht.ne']
  linarith
 have h3:=le_of_mul_le_mul_left hx ht
 have h4:=mul_le_mul_of_nonneg_left h3 ht.le
 rw [mul_sub,mul_div_cancel₀ _ ht.ne'] at h4
 have:((X.card:O)*(Y.card:O))*(d ^ 2+η ^ 8)<= ∑ r:Bool,∑ s:Bool,w (r,s)*(za χ a (Xpart r) (Ypart s)) ^ 2:=by linarith
 exact this
lemma zW {n B q K : ℕ} (hB:0< B) (hK:4<= K) (hq:B*K ^ 2<= q) (S:Finset (Fin n)) (hScard:S.card=q) (atom:Fin B->Finset (Fin n)) (hatom_disj:∀ r1 r2:Fin B,r1≠r2->Disjoint (atom r1) (atom r2)) (hatom_union:univ.biUnion atom=S) :
  let Q:=B*(K-1)
  let q':=q/(B*K)
  0< Q/\0< q'/\Q*q'<= q/\(K-2)*q<= K*(Q*q') ∧
  ∃ (C:Fin Q->Finset (Fin n)) (owner:Fin Q->Fin B),(∀ u,C u⊆atom (owner u))/\(∀ u,(C u).card=q')/\(∀ u v,u≠v->Disjoint (C u) (C v)):=by
 intro Q q'
 have h0:0< B*K:=Nat.mul_pos hB (by omega)
 have h5:0< Q:=Nat.mul_pos hB (by omega)
 have h6:0< q':=by
  apply Nat.div_pos _ h0
  have h1:B*K*1<= B*K*K:=Nat.mul_le_mul_left (B*K) (by omega)
  have h2:B*K*K=B*K ^ 2:=by ring
  omega
 have h7:B*K*q'<= q:=Nat.mul_div_le q (B*K)
 have h8:Q*q'<= q:=by
  have h1:Q<= B*K:=Nat.mul_le_mul_left B (by omega)
  exact (Nat.mul_le_mul_right q' h1).trans h7
 have h9:(K-2)*q<= K*(Q*q'):=by
  have ha:q=B*K*q'+q % (B*K):=(Nat.div_add_mod q (B*K)).symm
  have hb:q % (B*K)< B*K:=Nat.mod_lt q h0
  have hc:q<= B*K*q'+B*K:=by omega
  have h1:(K-1)*q<= (K-1)*(B*K*q')+(K-1)*(B*K):=by
   have:=Nat.mul_le_mul_left (K-1) hc
   rwa [Nat.mul_add] at this
  have h2:(K-1)*(B*K*q')=K*(Q*q'):=by
   dsimp only [Q];ring
  have h3:(K-1)*(B*K)<= q:=by
   have:(K-1)*(B*K)<= K*(B*K):=Nat.mul_le_mul_right (B*K) (by omega)
   have:K*(B*K)=B*K ^ 2:=by ring
   omega
  have h4:(K-2)*q+q=(K-1)*q:=by
   have:K-2+1=K-1:=by omega
   calc (K-2)*q+q=(K-2+1)*q:=by ring
    _ = (K-1)*q:=by rw [this]
  omega
 have hd:∀ r:Fin B,∃ C:Fin ((atom r).card/q')->Finset (Fin n),(∀ j,C j⊆atom r)/\(∀ j,(C j).card=q')/\(∀ j1 j2,j1≠j2->Disjoint (C j1) (C j2)):=fun r=>zK q' ((atom r).card/q') (atom r) (Nat.div_mul_le_self _ _)
 choose Cr hCr_sub hCr_card hCr_disj using hd
 let L:List (Fin B × Finset (Fin n)):=(List.finRange B).flatMap fun r=>(List.finRange ((atom r).card/q')).map fun j=>(r,Cr r j)
 have he:L.length=∑ r:Fin B,((atom r).card/q'):=by
  simp only [L,List.length_flatMap,List.length_map,List.length_finRange]
  rw [<- Fin.sum_univ_def]
 have hf:Q<= L.length:=by
  rw [he]
  have hg:∑ r:Fin B,(atom r).card=q:=by
   rw [<- card_biUnion (fun r1 _ r2 _ h=>hatom_disj r1 r2 h),hatom_union,hScard]
  have hh:∑ r:Fin B,(atom r).card< (∑ r:Fin B,((atom r).card/q')+B)*q':=by
   have hpt:∀ r:Fin B,(atom r).card+1<= ((atom r).card/q'+1)*q':=by
    intro r
    have h1:(atom r).card=q'*((atom r).card/q')+(atom r).card % q':=(Nat.div_add_mod _ _).symm
    have h2:(atom r).card % q'< q':=Nat.mod_lt _ h6
    have h3:((atom r).card/q'+1)*q'=q'*((atom r).card/q')+q':=by ring
    omega
   have hi:=sum_le_sum (s:=(univ:Finset (Fin B))) fun r _=>hpt r
   simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,<- sum_mul] at hi
   have h1:(∑ r:Fin B,(atom r).card/q'+B)*q'=(∑ r:Fin B,(atom r).card/q'+B)*q':=rfl
   omega
  rw [hg] at hh
  have hj:B*K*q'< (∑ r:Fin B,((atom r).card/q')+B)*q':=lt_of_le_of_lt h7 hh
  have hlt:B*K< ∑ r:Fin B,((atom r).card/q')+B:=Nat.lt_of_mul_lt_mul_right hj
  have hk:Q+B=B*K:=by
   dsimp only [Q]
   have:K-1+1=K:=by omega
   calc B*(K-1)+B=B*(K-1+1):=by ring
    _ = B*K:=by rw [this]
  omega
 have hl:L.Pairwise (fun p1 p2=>Disjoint p1.2 p2.2):=by
  rw [List.pairwise_flatMap]
  constructor
  .
   intro r _
   rw [List.pairwise_map]
   have hm:(List.finRange ((atom r).card/q')).Nodup:=List.nodup_finRange _
   exact hm.imp fun {j1 j2} hne=>hCr_disj r j1 j2 hne
  .
   have hn:(List.finRange B).Nodup:=List.nodup_finRange B
   refine hn.imp fun {r1 r2} hne p1 hp1 p2 hp2=>?_
   simp only [List.mem_map,List.mem_finRange,true_and] at hp1 hp2
   rcases hp1 with ⟨j1,rfl⟩
   rcases hp2 with ⟨j2,rfl⟩
   exact Disjoint.mono (hCr_sub r1 j1) (hCr_sub r2 j2) (hatom_disj r1 r2 hne)
 have ho:∀ p∈L,p.2⊆atom p.1/\p.2.card=q':=by
  intro p hp
  simp only [L,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hp
  rcases hp with ⟨r,j,rfl⟩
  exact ⟨hCr_sub r j,hCr_card r j⟩
 refine ⟨h5,h6,h8,h9,fun u=>(L.get ⟨u.val,lt_of_lt_of_le u.isLt hf⟩).2,fun u=>(L.get ⟨u.val,lt_of_lt_of_le u.isLt hf⟩).1,fun u=>(ho _ (List.get_mem _ _)).1,fun u=>(ho _ (List.get_mem _ _)).2,?_⟩
 intro u v huv
 have hpw:=List.pairwise_iff_get.mp hl
 rcases lt_or_gt_of_ne huv with hlt | hgt
 . exact hpw ⟨u.val,lt_of_lt_of_le u.isLt hf⟩ ⟨v.val,lt_of_lt_of_le v.isLt hf⟩ hlt
 . exact (hpw ⟨v.val,lt_of_lt_of_le v.isLt hf⟩ ⟨u.val,lt_of_lt_of_le u.isLt hf⟩ hgt).symm
lemma zX {n t : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] (χ : Fin n->Fin n->Fin t) (a:Fin t) (I:Finset ι₁) (J:Finset ι₂) (P : ι₁->Finset (Fin n)) (Q : ι₂->Finset (Fin n)) (hP:∀ u1∈I,∀ u2∈I,u1≠u2->Disjoint (P u1) (P u2)) (hQ:∀ v1∈J,∀ v2∈J,v1≠v2->Disjoint (Q v1) (Q v2)):((I.biUnion P).card:O)*((J.biUnion Q).card:O)*(za χ a (I.biUnion P) (J.biUnion Q)) ^ 2<= ∑ u∈I,∑ v∈J,((P u).card:O)*((Q v).card:O)*(za χ a (P u) (Q v)) ^ 2:=by
 have h3:∀ (X Y:Finset (Fin n)),(X.card:O)*(Y.card:O)*(za χ a X Y) ^ 2=(∑ x∈X,∑ y∈Y,x9 χ a x y) ^ 2/((X.card:O)*(Y.card:O)):=by
  intro X Y;unfold za
  by_cases h0:(X.card:O)*(Y.card:O)=0
  . simp [h0]
  . rw [div_pow,sq ((X.card:O)*(Y.card:O)),mul_div_assoc',mul_div_mul_left _ _ h0]
 rw [h3]
 have h4:∑ x∈I.biUnion P,∑ y∈J.biUnion Q,x9 χ a x y=∑ p∈I ×ˢ J,∑ x∈P p.1,∑ y∈Q p.2,x9 χ a x y:=by
  rw [sum_product,sum_biUnion hP]
  refine sum_congr rfl fun u _=>?_
  have h1:∀ x∈P u,∑ y∈J.biUnion Q,x9 χ a x y=∑ v∈J,∑ y∈Q v,x9 χ a x y:=fun x _=>sum_biUnion hQ
  rw [sum_congr rfl h1,sum_comm]
 have h5:((I.biUnion P).card:O)*((J.biUnion Q).card:O)=∑ p∈I ×ˢ J,((P p.1).card:O)*((Q p.2).card:O):=by
  rw [sum_product,card_biUnion hP,card_biUnion hQ,Nat.cast_sum,Nat.cast_sum,Finset.sum_mul_sum]
 rw [h4,h5]
 have h6:=zI (I ×ˢ J)
  (fun p=>∑ x∈P p.1,∑ y∈Q p.2,x9 χ a x y)
  (fun p=>((P p.1).card:O)*((Q p.2).card:O))
  (fun _ _=>by positivity)
  (fun p _ hm0=>by
   rcases mul_eq_zero.mp hm0 with h1 | h2
   . have h0:P p.1=∅:=card_eq_zero.mp (Nat.cast_eq_zero.mp h1);simp [h0]
   . have h0:Q p.2=∅:=card_eq_zero.mp (Nat.cast_eq_zero.mp h2);simp [h0])
 refine h6.trans (le_of_eq ?_)
 rw [sum_product]
 exact sum_congr rfl fun u _=>sum_congr rfl fun v _=>(h3 (P u) (Q v)).symm
lemma zY {n t B Q q q' K : ℕ} (χ : Fin n->Fin n->Fin t) (Vi Vj:Finset (Fin n)) (hVi:Vi.card=q) (hVj:Vj.card=q) (atomi atomj:Fin B->Finset (Fin n)) (hi_disj:∀ r1 r2,r1≠r2->Disjoint (atomi r1) (atomi r2)) (hi_un:univ.biUnion atomi=Vi) (hj_disj:∀ s1 s2,s1≠s2->Disjoint (atomj s1) (atomj s2)) (hj_un:univ.biUnion atomj=Vj) (Ci Cj:Fin Q->Finset (Fin n)) (owneri ownerj:Fin Q->Fin B) (hCi_sub:∀ u,Ci u⊆atomi (owneri u)) (hCi_card:∀ u,(Ci u).card=q') (hCi_disj:∀ u1 u2,u1≠u2->Disjoint (Ci u1) (Ci u2)) (hCj_sub:∀ v,Cj v⊆atomj (ownerj v)) (hCj_card:∀ v,(Cj v).card=q') (hCj_disj:∀ v1 v2,v1≠v2->Disjoint (Cj v1) (Cj v2)) (hK:4<= K) (hQq'_le:Q*q'<= q) (hKbound:(K-2)*q<= K*(Q*q')):(∑ r:Fin B,∑ s:Fin B,((atomi r).card:O)*((atomj s).card:O)*∑ a:Fin t,(za χ a (atomi r) (atomj s)) ^ 2)-(8/(K:O))*(q:O) ^ 2<= ∑ u:Fin Q,∑ v:Fin Q,((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2:=by
 let atomi':Fin B->Finset (Fin n):=fun r=>(univ.filter fun u:Fin Q=>owneri u=r).biUnion Ci
 let atomj':Fin B->Finset (Fin n):=fun s=>(univ.filter fun v:Fin Q=>ownerj v=s).biUnion Cj
 have h7:∀ r,atomi' r⊆atomi r:=by
  intro r x hx;simp only [atomi',mem_biUnion,mem_filter,mem_univ,true_and] at hx
  rcases hx with ⟨u,rfl,hxu⟩;exact hCi_sub u hxu
 have h8:∀ s,atomj' s⊆atomj s:=by
  intro s y hy;simp only [atomj',mem_biUnion,mem_filter,mem_univ,true_and] at hy
  rcases hy with ⟨v,rfl,hyv⟩;exact hCj_sub v hyv
 have h9:∀ (a:Fin t) (X Y:Finset (Fin n)),(X.card:O)*(Y.card:O)*(za χ a X Y) ^ 2=(∑ x∈X,∑ y∈Y,x9 χ a x y) ^ 2/((X.card:O)*(Y.card:O)):=by
  intro a X Y;unfold za
  by_cases h0:(X.card:O)*(Y.card:O)=0
  . simp [h0]
  . rw [div_pow,sq ((X.card:O)*(Y.card:O)),mul_div_assoc',mul_div_mul_left _ _ h0]
 have ha:∀ (a:Fin t) (r s:Fin B),(∑ x∈atomi' r,∑ y∈atomj' s,x9 χ a x y) ^ 2/(((atomi' r).card:O)*((atomj' s).card:O))<= ∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*(za χ a (Ci u) (Cj v)) ^ 2:=by
  intro a r s
  rw [<- h9 a (atomi' r) (atomj' s)]
  exact zX χ a _ _ Ci Cj (fun u1 _ u2 _ h=>hCi_disj u1 u2 h)
   (fun v1 _ v2 _ h=>hCj_disj v1 v2 h)
 have hb:∀ (r s:Fin B),((atomi r).card:O)*((atomj s).card:O)*(∑ a:Fin t,(za χ a (atomi r) (atomj s)) ^ 2) -
    2*(((atomi r).card:O)*((atomj s).card:O)-((atomi' r).card:O)*((atomj' s).card:O)) ≤
   ∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2:=by
  intro r s
  have hpt:∀ a:Fin t,((atomi r).card:O)*((atomj s).card:O)*(za χ a (atomi r) (atomj s)) ^ 2 -
     2*((∑ x∈atomi r,∑ y∈atomj s,x9 χ a x y) -
        (∑ x∈atomi' r,∑ y∈atomj' s,x9 χ a x y)) ≤
    ∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*(za χ a (Ci u) (Cj v)) ^ 2:=by
   intro a
   rw [h9]
   have he':0<= ∑ x∈atomi' r,∑ y∈atomj' s,x9 χ a x y:=sum_nonneg fun x _=>sum_nonneg fun y _=>zn χ a x y
   have hee':(∑ x∈atomi' r,∑ y∈atomj' s,x9 χ a x y)<= ∑ x∈atomi r,∑ y∈atomj s,x9 χ a x y:=by
    refine (sum_le_sum_of_subset_of_nonneg (h7 r) fun _ _ _=>sum_nonneg fun _ _=>zn χ a _ _).trans ?_
    exact sum_le_sum fun x _=>sum_le_sum_of_subset_of_nonneg (h8 s)
     fun _ _ _=>zn χ a _ _
   have hem:(∑ x∈atomi r,∑ y∈atomj s,x9 χ a x y)<= ((atomi r).card:O)*((atomj s).card:O):=by
    calc _ <= ∑ _x∈atomi r,∑ _y∈atomj s,(1:O):=sum_le_sum fun x _=>sum_le_sum fun y _=>zo χ a x y
     _ = _:=by simp
   have he'm':(∑ x∈atomi' r,∑ y∈atomj' s,x9 χ a x y)<= ((atomi' r).card:O)*((atomj' s).card:O):=by
    calc _ <= ∑ _x∈atomi' r,∑ _y∈atomj' s,(1:O):=sum_le_sum fun x _=>sum_le_sum fun y _=>zo χ a x y
     _ = _:=by simp
   have hmm':((atomi' r).card:O)*((atomj' s).card:O)<= ((atomi r).card:O)*((atomj s).card:O):=mul_le_mul (Nat.cast_le.mpr (card_le_card (h7 r)))
     (Nat.cast_le.mpr (card_le_card (h8 s))) (by positivity) (by positivity)
   exact (zJ he' hee' hem he'm' (by positivity) hmm').trans (ha a r s)
  have hg:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>hpt a
  have hh:∀ (X Y:Finset (Fin n)),∑ a:Fin t,∑ x∈X,∑ y∈Y,x9 χ a x y=(X.card:O)*(Y.card:O):=by
   intro X Y
   rw [sum_comm]
   have h1:∑ x∈X,∑ a:Fin t,∑ y∈Y,x9 χ a x y=∑ x∈X,∑ y∈Y,∑ a:Fin t,x9 χ a x y:=sum_congr rfl fun x _=>sum_comm
   rw [h1]
   simp [zp]
  simp only [sum_sub_distrib,<- mul_sum,hh] at hg
  have hi:(∑ a:Fin t,∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*(za χ a (Ci u) (Cj v)) ^ 2)=∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2:=by
   rw [sum_comm]
   refine sum_congr rfl fun u _=>?_
   rw [sum_comm]
   refine sum_congr rfl fun v _=>(mul_sum _ _ _).symm
  rw [hi] at hg
  exact hg
 have hj:=sum_le_sum (s:=(univ:Finset (Fin B))) fun r _=>sum_le_sum (s:=(univ:Finset (Fin B))) fun s _=>hb r s
 have hk:(∑ r:Fin B,∑ s:Fin B,∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2)=∑ u:Fin Q,∑ v:Fin Q,((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2:=by
  have h1:∀ r:Fin B,(∑ s:Fin B,∑ u∈univ.filter (fun u=>owneri u=r),∑ v∈univ.filter (fun v=>ownerj v=s),((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2)=∑ u∈univ.filter (fun u=>owneri u=r),∑ v:Fin Q,((Ci u).card:O)*((Cj v).card:O)*∑ a:Fin t,(za χ a (Ci u) (Cj v)) ^ 2:=by
   intro r
   rw [sum_comm]
   refine sum_congr rfl fun u _=>?_
   exact Finset.sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
 have hl:∑ r:Fin B,((atomi r).card:O)=(q:O):=by
  have h1:∑ r:Fin B,(atomi r).card=q:=by
   rw [<- card_biUnion (fun r1 _ r2 _ h=>hi_disj r1 r2 h),hi_un,hVi]
  exact_mod_cast h1
 have hm:∑ s:Fin B,((atomj s).card:O)=(q:O):=by
  have h1:∑ s:Fin B,(atomj s).card=q:=by
   rw [<- card_biUnion (fun s1 _ s2 _ h=>hj_disj s1 s2 h),hj_un,hVj]
  exact_mod_cast h1
 have hl':∑ r:Fin B,((atomi' r).card:O)=(Q:O)*(q':O):=by
  have h1:∑ r:Fin B,(atomi' r).card=∑ u:Fin Q,(Ci u).card:=by
   have ho:∀ r:Fin B,(atomi' r).card=∑ u∈univ.filter (fun u=>owneri u=r),(Ci u).card:=fun r=>card_biUnion (fun u1 _ u2 _ h=>hCi_disj u1 u2 h)
   simp_rw [ho]
   exact Finset.sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
  have h2:∑ u:Fin Q,(Ci u).card=Q*q':=by
   simp [hCi_card]
  rw [h2] at h1
  exact_mod_cast h1
 have hm':∑ s:Fin B,((atomj' s).card:O)=(Q:O)*(q':O):=by
  have h1:∑ s:Fin B,(atomj' s).card=∑ v:Fin Q,(Cj v).card:=by
   have ho:∀ s:Fin B,(atomj' s).card=∑ v∈univ.filter (fun v=>ownerj v=s),(Cj v).card:=fun s=>card_biUnion (fun v1 _ v2 _ h=>hCj_disj v1 v2 h)
   simp_rw [ho]
   exact Finset.sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
  have h2:∑ v:Fin Q,(Cj v).card=Q*q':=by
   simp [hCj_card]
  rw [h2] at h1
  exact_mod_cast h1
 have hq:∑ r:Fin B,∑ s:Fin B,(((atomi r).card:O)*((atomj s).card:O)-((atomi' r).card:O)*((atomj' s).card:O))=(q:O) ^ 2-((Q:O)*(q':O)) ^ 2:=by
  simp only [sum_sub_distrib,<- Finset.sum_mul_sum,hl,hm,hl',hm',sq]
 have hr:(0:O)< (K:O):=by exact_mod_cast (show 0< K by omega)
 have hs:(q:O) ^ 2-((Q:O)*(q':O)) ^ 2<= (4/(K:O))*(q:O) ^ 2:=by
  have h1:((K:O)-2)*(q:O)<= (K:O)*((Q:O)*(q':O)):=by
   have ht:(((K-2)*q : ℕ):O)<= ((K*(Q*q') : ℕ):O):=Nat.cast_le.mpr hKbound
   rw [Nat.cast_mul,Nat.cast_sub (by omega:2<= K),Nat.cast_mul,Nat.cast_mul] at ht
   norm_num at ht;exact ht
  have h2:(Q:O)*(q':O)<= (q:O):=by exact_mod_cast hQq'_le
  have h3:(q:O)-(Q:O)*(q':O)<= (2/(K:O))*(q:O):=by
   rw [div_mul_eq_mul_div,le_div_iff₀ hr];linarith
  have h4:(q:O)+(Q:O)*(q':O)<= 2*(q:O):=by linarith
  have h5:0<= (q:O)-(Q:O)*(q':O):=by linarith
  have h6:0<= (q:O)+(Q:O)*(q':O):=by positivity
  calc
   (q:O) ^ 2-((Q:O)*(q':O)) ^ 2
    = ((q:O)-(Q:O)*(q':O))*((q:O)+(Q:O)*(q':O)):=by ring
   _ <= ((2/(K:O))*(q:O))*(2*(q:O)):=mul_le_mul h3 h4 h6 (by positivity)
   _ = (4/(K:O))*(q:O) ^ 2:=by ring
 simp only [sum_sub_distrib] at hj
 simp_rw [<- mul_sum] at hj
 rw [hk,hq] at hj
 have h84:2*((4/(K:O))*(q:O) ^ 2)=(8/(K:O))*(q:O) ^ 2:=by ring
 linarith
lemma zZ {n t Q q q' K : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (Vi Vj Vk:Finset (Fin n)) (hVi:Vi.card=q) (hVj:Vj.card=q) (hVk:Vk.card=q) (Ci Cj Ck:Fin Q->Finset (Fin n)) (hCi_sub:∀ u,Ci u⊆Vi) (hCi_card:∀ u,(Ci u).card=q') (hCi_disj:∀ u1 u2,u1≠u2->Disjoint (Ci u1) (Ci u2)) (hCj_sub:∀ v,Cj v⊆Vj) (hCj_card:∀ v,(Cj v).card=q') (hCj_disj:∀ v1 v2,v1≠v2->Disjoint (Cj v1) (Cj v2)) (hCk_sub:∀ w,Ck w⊆Vk) (hCk_card:∀ w,(Ck w).card=q') (hCk_disj:∀ w1 w2,w1≠w2->Disjoint (Ck w1) (Ck w2)) (hK:4<= K) (hQq'_le:Q*q'<= q) (hKbound:(K-2)*q<= K*(Q*q')):(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c Vi Vj Vk*(zh H χ a b c Vi Vj Vk) ^ 2)-(12/(K:O))*(q:O) ^ 3<= ∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (Ci u) (Cj v) (Ck w)*(zh H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2:=by
 let Vi':Finset (Fin n):=univ.biUnion Ci
 let Vj':Finset (Fin n):=univ.biUnion Cj
 let Vk':Finset (Fin n):=univ.biUnion Ck
 have h6:Vi'⊆Vi:=Finset.biUnion_subset.mpr fun u _=>hCi_sub u
 have h7:Vj'⊆Vj:=Finset.biUnion_subset.mpr fun v _=>hCj_sub v
 have h8:Vk'⊆Vk:=Finset.biUnion_subset.mpr fun w _=>hCk_sub w
 have h9:Vi'.card=Q*q':=by
  rw [card_biUnion (fun u1 _ u2 _ h=>hCi_disj u1 u2 h)];simp [hCi_card]
 have ha:Vj'.card=Q*q':=by
  rw [card_biUnion (fun v1 _ v2 _ h=>hCj_disj v1 v2 h)];simp [hCj_card]
 have hb:Vk'.card=Q*q':=by
  rw [card_biUnion (fun w1 _ w2 _ h=>hCk_disj w1 w2 h)];simp [hCk_card]
 have hc:∀ f:Fin n->Fin n->Fin n->O,∑ x∈Vi',∑ y∈Vj',∑ z∈Vk',f x y z=∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ x∈Ci u,∑ y∈Cj v,∑ z∈Ck w,f x y z:=by
  intro f
  rw [sum_biUnion (fun u1 _ u2 _ h=>hCi_disj u1 u2 h)]
  refine sum_congr rfl fun u _=>?_
  have h1:∀ x∈Ci u,∑ y∈Vj',∑ z∈Vk',f x y z=∑ v:Fin Q,∑ w:Fin Q,∑ y∈Cj v,∑ z∈Ck w,f x y z:=by
   intro x _
   rw [sum_biUnion (fun v1 _ v2 _ h=>hCj_disj v1 v2 h)]
   refine sum_congr rfl fun v _=>?_
   have h1:∀ y∈Cj v,∑ z∈Vk',f x y z=∑ w:Fin Q,∑ z∈Ck w,f x y z:=fun y _=>sum_biUnion (fun w1 _ w2 _ h=>hCk_disj w1 w2 h)
   rw [sum_congr rfl h1,sum_comm]
  rw [sum_congr rfl h1,sum_comm]
  refine sum_congr rfl fun v _=>sum_comm
 have hpt:∀ a b c:Fin t,zf χ a b c Vi Vj Vk*(zh H χ a b c Vi Vj Vk) ^ 2 -
    2*(zf χ a b c Vi Vj Vk-zf χ a b c Vi' Vj' Vk') ≤
   ∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,zf χ a b c (Ci u) (Cj v) (Ck w)*(zh H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2:=by
  intro a b c
  rw [zE]
  have hd:(zg H χ a b c Vi Vj Vk) ^ 2/zf χ a b c Vi Vj Vk -
    2*(zf χ a b c Vi Vj Vk-zf χ a b c Vi' Vj' Vk') ≤
    (zg H χ a b c Vi' Vj' Vk') ^ 2/zf χ a b c Vi' Vj' Vk':=by
   have he:zg H χ a b c Vi Vj Vk-zg H χ a b c Vi' Vj' Vk'<= zf χ a b c Vi Vj Vk-zf χ a b c Vi' Vj' Vk':=by
    have hf:∀ (X Y Z:Finset (Fin n)),zf χ a b c X Y Z-zg H χ a b c X Y Z=∑ x∈X,∑ y∈Y,∑ z∈Z,(1-zd H x y z)*ze χ a b c x y z:=by
     intro X Y Z;unfold zf zg
     simp only [<- sum_sub_distrib];refine sum_congr rfl fun x _=>sum_congr rfl fun y _=>sum_congr rfl fun z _=>by ring
    have hg:∀ x y z,0<= (1-zd H x y z)*ze χ a b c x y z:=fun x y z=>mul_nonneg (by linarith [zy H x y z]) (zv χ a b c x y z)
    have hh:∑ x∈Vi',∑ y∈Vj',∑ z∈Vk',(1-zd H x y z)*ze χ a b c x y z<= ∑ x∈Vi,∑ y∈Vj,∑ z∈Vk,(1-zd H x y z)*ze χ a b c x y z:=by
     refine (sum_le_sum_of_subset_of_nonneg h6 fun _ _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>hg _ _ _).trans ?_
     refine sum_le_sum fun x _=>(sum_le_sum_of_subset_of_nonneg h7 fun _ _ _=>sum_nonneg fun _ _=>hg _ _ _).trans ?_
     exact sum_le_sum fun y _=>sum_le_sum_of_subset_of_nonneg h8 fun _ _ _=>hg _ _ _
    rw [<- hf,<- hf] at hh;linarith
   have hee':zg H χ a b c Vi' Vj' Vk'<= zg H χ a b c Vi Vj Vk:=by
    unfold zg
    have hn:∀ x y z,0<= zd H x y z*ze χ a b c x y z:=fun x y z=>mul_nonneg (zx H x y z) (zv χ a b c x y z)
    refine (sum_le_sum_of_subset_of_nonneg h6 fun _ _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>hn _ _ _).trans ?_
    refine sum_le_sum fun x _=>(sum_le_sum_of_subset_of_nonneg h7 fun _ _ _=>sum_nonneg fun _ _=>hn _ _ _).trans ?_
    exact sum_le_sum fun y _=>sum_le_sum_of_subset_of_nonneg h8 fun _ _ _=>hn _ _ _
   have hmm':zf χ a b c Vi' Vj' Vk'<= zf χ a b c Vi Vj Vk:=by
    unfold zf
    refine (sum_le_sum_of_subset_of_nonneg h6 fun _ _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>zv χ a b c _ _ _).trans ?_
    refine sum_le_sum fun x _=>(sum_le_sum_of_subset_of_nonneg h7 fun _ _ _=>sum_nonneg fun _ _=>zv χ a b c _ _ _).trans ?_
    exact sum_le_sum fun y _=>sum_le_sum_of_subset_of_nonneg h8 fun _ _ _=>zv χ a b c _ _ _
   have hsq:=zJ (zA H χ a b c Vi' Vj' Vk') hee'
    (zB H χ a b c Vi Vj Vk) (zB H χ a b c Vi' Vj' Vk')
    (zz χ a b c Vi' Vj' Vk') hmm'
   linarith
  have hk:(zg H χ a b c Vi' Vj' Vk') ^ 2/zf χ a b c Vi' Vj' Vk'<= ∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,zf χ a b c (Ci u) (Cj v) (Ck w)*(zh H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2:=by
   have hl:zg H χ a b c Vi' Vj' Vk'=∑ p:Fin Q × Fin Q × Fin Q,zg H χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2):=by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact hc (fun x y z=>zd H x y z*ze χ a b c x y z)
   have hm:zf χ a b c Vi' Vj' Vk'=∑ p:Fin Q × Fin Q × Fin Q,zf χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2):=by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact hc (fun x y z=>ze χ a b c x y z)
   rw [hl,hm]
   have ho:=zI (univ:Finset (Fin Q × Fin Q × Fin Q))
    (fun p=>zg H χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2))
    (fun p=>zf χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2))
    (fun p _=>zz χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2))
    (fun p _ h0=>le_antisymm (h0 ▸ zB H χ a b c _ _ _)
     (zA H χ a b c _ _ _))
   refine ho.trans (le_of_eq ?_)
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun u _=>?_
   rw [Fintype.sum_prod_type]
   exact sum_congr rfl fun v _=>sum_congr rfl fun w _=>(zE H χ a b c (Ci u) (Cj v) (Ck w)).symm
  exact hd.trans hk
 have hp:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hpt a b c
 simp only [sum_sub_distrib,<- mul_sum,zF,hVi,hVj,hVk,h9,ha,hb] at hp
 have hq:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,zf χ a b c (Ci u) (Cj v) (Ck w)*(zh H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2)=∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (Ci u) (Cj v) (Ck w)*(zh H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2:=by
  let F:=fun (p:Fin t × Fin t × Fin t) (r:Fin Q × Fin Q × Fin Q)=>zf χ p.1 p.2.1 p.2.2 (Ci r.1) (Cj r.2.1) (Ck r.2.2)*(zh H χ p.1 p.2.1 p.2.2 (Ci r.1) (Cj r.2.1) (Ck r.2.2)) ^ 2
  have h1:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,F (a,b,c) (u,v,w))=∑ p:Fin t × Fin t × Fin t,∑ r:Fin Q × Fin Q × Fin Q,F p r:=by
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun a _=>?_
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun u _=>by rw [Fintype.sum_prod_type]
  have h2:(∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,F (a,b,c) (u,v,w))=∑ r:Fin Q × Fin Q × Fin Q,∑ p:Fin t × Fin t × Fin t,F p r:=by
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun u _=>?_
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun v _=>sum_congr rfl fun w _=>?_
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun a _=>by rw [Fintype.sum_prod_type]
  exact h1.trans (sum_comm.trans h2.symm)
 rw [hq] at hp
 have hr:(0:O)< (K:O):=by exact_mod_cast (show 0< K by omega)
 have hs:(q:O)*(q:O)*(q:O) -
   ((Q*q' : ℕ):O)*((Q*q' : ℕ):O)*((Q*q' : ℕ):O)<= (6/(K:O))*(q:O) ^ 3:=by
  have h1:((K:O)-2)*(q:O)<= (K:O)*((Q*q' : ℕ):O):=by
   have ht:(((K-2)*q : ℕ):O)<= ((K*(Q*q') : ℕ):O):=Nat.cast_le.mpr hKbound
   rw [Nat.cast_mul,Nat.cast_sub (by omega:2<= K),Nat.cast_mul] at ht
   norm_num at ht
   simpa [Nat.cast_mul] using ht
  have h2:((Q*q' : ℕ):O)<= (q:O):=Nat.cast_le.mpr hQq'_le
  have h3:(q:O)-((Q*q' : ℕ):O)<= (2/(K:O))*(q:O):=by
   rw [div_mul_eq_mul_div,le_div_iff₀ hr];linarith
  have h4:(q:O) ^ 2+(q:O)*((Q*q' : ℕ):O)+((Q*q' : ℕ):O) ^ 2<= 3*(q:O) ^ 2:=by
   nlinarith
  have h5:0<= (q:O) ^ 2+(q:O)*((Q*q' : ℕ):O)+((Q*q' : ℕ):O) ^ 2:=by positivity
  calc
   (q:O)*(q:O)*(q:O)-((Q*q' : ℕ):O)*((Q*q' : ℕ):O)*((Q*q' : ℕ):O)
    = ((q:O)-((Q*q' : ℕ):O))*((q:O) ^ 2+(q:O)*((Q*q' : ℕ):O)+((Q*q' : ℕ):O) ^ 2):=by ring
   _ <= ((2/(K:O))*(q:O))*(3*(q:O) ^ 2):=mul_le_mul h3 h4 h5 (by positivity)
   _ = (6/(K:O))*(q:O) ^ 3:=by ring
 have hu:2*((6/(K:O))*(q:O) ^ 3)=(12/(K:O))*(q:O) ^ 3:=by ring
 linarith
lemma z3 {n M B q K t : ℕ} (hM:0< M) (hB:0< B) (hK:4<= K) (hq:B*K ^ 2<= q) (H:Edges n) (χ : Fin n->Fin n->Fin t) (V:Fin M->Finset (Fin n)) (hVcard:∀ i,(V i).card=q) (hVdisj:∀ i j,i≠j->Disjoint (V i) (V j)) (atom:Fin M->Fin B->Finset (Fin n)) (hatom_disj:∀ i r1 r2,r1≠r2->Disjoint (atom i r1) (atom i r2)) (hatom_un:∀ i,univ.biUnion (atom i)=V i) :
  let Q:=B*(K-1)
  let q':=q/(B*K)
  let M':=M*Q
  0< M'/\0< q' ∧
  ∃ V':Fin M'->Finset (Fin n),(∀ idx,(V' idx).card=q')/\(∀ idx1 idx2,idx1≠idx2->Disjoint (V' idx1) (V' idx2))/\(1-2/(K:O))*((M:O)*(q:O))<= (M':O)*(q':O)/\((∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 2)-8/(K:O)<= zk V' χ ∧
   zl H V q χ - 12/(K:O)<= zl H V' q' χ:=by
 intro Q q' M'
 have h0:=fun i:Fin M=>zW hB hK hq (V i) (hVcard i) (atom i)
  (hatom_disj i) (hatom_un i)
 have h4:0< Q:=(h0 ⟨0,hM⟩).1
 have h5:0< q':=(h0 ⟨0,hM⟩).2.1
 have h6:Q*q'<= q:=(h0 ⟨0,hM⟩).2.2.1
 have h7:(K-2)*q<= K*(Q*q'):=(h0 ⟨0,hM⟩).2.2.2.1
 choose C owner hC_sub hC_card hC_disj using fun i=>(h0 i).2.2.2.2
 let eqv:Fin M' ≃ Fin M × Fin Q :=
  {
   toFun:=fun idx=>(⟨idx.val/Q,Nat.div_lt_of_lt_mul (by rw [mul_comm];exact idx.isLt)⟩,⟨idx.val % Q,Nat.mod_lt _ h4⟩)
   invFun:=fun p=>⟨p.1.val*Q+p.2.val,by
    have h1:p.1.val+1<= M:=p.1.isLt
    have h2:(p.1.val+1)*Q<= M*Q:=Nat.mul_le_mul_right Q h1
    have h3:p.1.val*Q+p.2.val< (p.1.val+1)*Q:=by
     rw [add_mul,one_mul];exact Nat.add_lt_add_left p.2.isLt _
    exact lt_of_lt_of_le h3 h2⟩
   left_inv:=fun idx=>Fin.ext (by
    change (idx.val/Q)*Q+idx.val % Q=idx.val
    rw [mul_comm];exact Nat.div_add_mod idx.val Q)
   right_inv:=fun ⟨i,u⟩=>by
    ext
    .
     change (i.val*Q+u.val)/Q=i.val
     rw [mul_comm i.val Q,Nat.mul_add_div h4,Nat.div_eq_of_lt u.isLt,add_zero]
    .
     change (i.val*Q+u.val) % Q=u.val
     rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt u.isLt] }
 let V':Fin M'->Finset (Fin n):=fun idx=>C (eqv idx).1 (eqv idx).2
 have h8:∀ i u,C i u⊆V i:=fun i u=>(hC_sub i u).trans (by rw [<- hatom_un i];exact Finset.subset_biUnion_of_mem _ (mem_univ _))
 have h9:∀ idx,(V' idx).card=q':=fun idx=>hC_card (eqv idx).1 (eqv idx).2
 have ha:∀ idx1 idx2,idx1≠idx2->Disjoint (V' idx1) (V' idx2):=by
  intro idx1 idx2 hne
  by_cases hp:(eqv idx1).1=(eqv idx2).1
  .
   have hu:(eqv idx1).2≠(eqv idx2).2:=fun h=>hne (eqv.injective (Prod.ext hp h))
   dsimp only [V'];rw [hp];exact hC_disj (eqv idx2).1 (eqv idx1).2 (eqv idx2).2 hu
  . exact Disjoint.mono (h8 _ _) (h8 _ _) (hVdisj _ _ hp)
 have hb:(0:O)< (K:O):=by exact_mod_cast (show 0< K by omega)
 have hc:(0:O)< (M:O):=Nat.cast_pos.mpr hM
 have hd:(0:O)< (q:O):=by
  have:0< q:=lt_of_lt_of_le (Nat.mul_pos hB (by positivity)) hq
  exact Nat.cast_pos.mpr this
 have he:(M':O)*(q':O)<= (M:O)*(q:O):=by
  have hf:M'*q'<= M*q:=by
   dsimp only [M'];rw [mul_assoc];exact Nat.mul_le_mul_left M h6
  exact_mod_cast hf
 have hg:0< (M':O)*(q':O):=by
  have:0< M'*q':=Nat.mul_pos (Nat.mul_pos hM h4) h5
  exact_mod_cast this
 have hh:(1-2/(K:O))*((M:O)*(q:O))<= (M':O)*(q':O):=by
  have h1:((K:O)-2)*(q:O)<= (K:O)*((Q:O)*(q':O)):=by
   have hi:(((K-2)*q : ℕ):O)<= ((K*(Q*q') : ℕ):O):=Nat.cast_le.mpr h7
   rw [Nat.cast_mul,Nat.cast_sub (by omega:2<= K),Nat.cast_mul,Nat.cast_mul] at hi
   norm_num at hi;exact hi
  have h2:(1-2/(K:O))*(q:O)<= (Q:O)*(q':O):=by
   have hj:(1-2/(K:O))*(K:O)=(K:O)-2:=by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hb.ne']
   have hk:((1-2/(K:O))*(q:O))*(K:O)<= ((Q:O)*(q':O))*(K:O):=by
    calc
     ((1-2/(K:O))*(q:O))*(K:O)
      = ((1-2/(K:O))*(K:O))*(q:O):=by ring
     _ = ((K:O)-2)*(q:O):=by rw [hj]
     _ <= (K:O)*((Q:O)*(q':O)):=h1
     _ = ((Q:O)*(q':O))*(K:O):=by ring
   exact le_of_mul_le_mul_right hk hb
  have h3:(M':O)*(q':O)=(M:O)*((Q:O)*(q':O)):=by
   simp only [M',Nat.cast_mul];ring
  rw [h3]
  calc
   (1-2/(K:O))*((M:O)*(q:O))
    = (M:O)*((1-2/(K:O))*(q:O)):=by ring
   _ <= (M:O)*((Q:O)*(q':O)):=mul_le_mul_of_nonneg_left h2 hc.le
 have he2:((∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 2)-8/(K:O)<= zk V' χ:=by
  have hl:zk V' χ=(∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0)/((M':O)*(q':O)) ^ 2:=by
   unfold zk
   have hm:(q':O) ^ 2≠0:=by
    have:(0:O)< q':=Nat.cast_pos.mpr h5;positivity
   have hk:(∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0)=(q':O) ^ 2*∑ idx1:Fin M',∑ idx2:Fin M',
     if idx1≠idx2 then ∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2 else 0:=by
    rw [mul_sum]
    refine sum_congr rfl fun idx1 _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun idx2 _=>?_
    split_ifs
    . rw [h9 idx1,h9 idx2];ring
    . ring
   rw [hk,mul_pow,mul_comm ((q':O) ^ 2),mul_div_mul_right _ _ hm]
  rw [hl]
  have hn:(∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0) =
    ∑ i:Fin M,∑ j:Fin M,∑ u:Fin Q,∑ v:Fin Q,if (i,u)≠(j,v) then ((C i u).card:O)*((C j v).card:O)*∑ a:Fin t,(za χ a (C i u) (C j v)) ^ 2
     else 0:=by
   rw [<- Equiv.sum_comp eqv.symm]
   simp_rw [<- Equiv.sum_comp eqv.symm]
   simp only [V',Equiv.apply_symm_apply,eqv.symm.injective.ne_iff]
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun i _=>?_
   have h1:∀ u:Fin Q,(∑ x:Fin M × Fin Q,if (i,u)≠x then ((C i u).card:O)*((C x.1 x.2).card:O)*∑ a:Fin t,(za χ a (C i u) (C x.1 x.2)) ^ 2 else 0)=∑ j:Fin M,∑ v:Fin Q,if (i,u)≠(j,v) then ((C i u).card:O)*((C j v).card:O)*∑ a:Fin t,(za χ a (C i u) (C j v)) ^ 2 else 0:=fun u=>Fintype.sum_prod_type _
   simp_rw [h1]
   exact sum_comm
  have ho:(∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ u:Fin Q,∑ v:Fin Q,((C i u).card:O)*((C j v).card:O)*∑ a:Fin t,(za χ a (C i u) (C j v)) ^ 2
    else 0) ≤
    ∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0:=by
   rw [hn]
   refine sum_le_sum fun i _=>sum_le_sum fun j _=>?_
   by_cases hij:i≠j
   .
    rw [if_pos hij]
    refine sum_le_sum fun u _=>sum_le_sum fun v _=>?_
    have hne:(i,u)≠(j,v):=fun h=>hij (congrArg Prod.fst h)
    rw [if_pos hne]
   .
    rw [if_neg hij]
    refine sum_nonneg fun u _=>sum_nonneg fun v _=>?_
    split_ifs
    . exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>sq_nonneg _)
    . exact le_rfl
  have hr:(∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2
    else 0)-(8/(K:O))*((M:O)*(q:O)) ^ 2 ≤
    ∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ u:Fin Q,∑ v:Fin Q,((C i u).card:O)*((C j v).card:O)*∑ a:Fin t,(za χ a (C i u) (C j v)) ^ 2
    else 0:=by
   have hs:∀ i j:Fin M,(if i≠j then ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2 else 0) -
      (8/(K:O))*(q:O) ^ 2 ≤
     if i≠j then ∑ u:Fin Q,∑ v:Fin Q,((C i u).card:O)*((C j v).card:O)*∑ a:Fin t,(za χ a (C i u) (C j v)) ^ 2 else 0:=by
    intro i j
    by_cases hij:i≠j
    .
     rw [if_pos hij,if_pos hij]
     exact zY χ (V i) (V j) (hVcard i) (hVcard j)
      (atom i) (atom j) (hatom_disj i) (hatom_un i) (hatom_disj j) (hatom_un j)
      (C i) (C j) (owner i) (owner j) (hC_sub i) (hC_card i) (hC_disj i)
      (hC_sub j) (hC_card j) (hC_disj j) hK h6 h7
    . rw [if_neg hij,if_neg hij];have:0<= (8/(K:O))*(q:O) ^ 2:=(by positivity);linarith
   have ht:=sum_le_sum (s:=(univ:Finset (Fin M))) fun i _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun j _=>hs i j
   simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
   have heq:(M:O)*((M:O)*((8/(K:O))*(q:O) ^ 2))=(8/(K:O))*((M:O)*(q:O)) ^ 2:=by ring
   linarith
  have hv:=hr.trans ho
  have hw:((∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 2)-8/(K:O) ≤
    (∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0)/((M:O)*(q:O)) ^ 2:=by
   have hx:0< ((M:O)*(q:O)) ^ 2:=by positivity
   rw [<- mul_div_cancel_right₀ (8/(K:O)) hx.ne',<- sub_div]
   exact div_le_div_of_nonneg_right hv hx.le
  have hy:(∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0)/((M:O)*(q:O)) ^ 2 ≤
    (∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0)/((M':O)*(q':O)) ^ 2:=by
   have hz:0<= ∑ idx1:Fin M',∑ idx2:Fin M',if idx1≠idx2 then ((V' idx1).card:O)*((V' idx2).card:O)*∑ a:Fin t,(za χ a (V' idx1) (V' idx2)) ^ 2
     else 0:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
    split_ifs
    . exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>sq_nonneg _)
    . exact le_rfl
   have hA:((M':O)*(q':O)) ^ 2<= ((M:O)*(q:O)) ^ 2:=pow_le_pow_left₀ hg.le he 2
   exact div_le_div_of_nonneg_left hz (by positivity) hA
  exact hw.trans hy
 have he3:zl H V q χ - 12/(K:O)<= zl H V' q' χ:=by
  unfold zl
  have hC:(∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
    else 0) =
   ∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,if (i,u)≠(j,v)/\(j,v)≠(k,w)/\(i,u)≠(k,w) then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (C i u) (C j v) (C k w)*(zh H χ a b c (C i u) (C j v) (C k w)) ^ 2
    else 0:=by
   let F:=fun (p1 p2 p3:Fin M × Fin Q)=>if p1≠p2/\p2≠p3/\p1≠p3 then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (C p1.1 p1.2) (C p2.1 p2.2) (C p3.1 p3.2)*(zh H χ a b c (C p1.1 p1.2) (C p2.1 p2.2) (C p3.1 p3.2)) ^ 2
    else 0
   have h1:(∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
      ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
     else 0)=∑ p1:Fin M × Fin Q,∑ p2:Fin M × Fin Q,∑ p3:Fin M × Fin Q,F p1 p2 p3:=by
    rw [<- Equiv.sum_comp eqv.symm]
    refine sum_congr rfl fun p1 _=>?_
    rw [<- Equiv.sum_comp eqv.symm]
    refine sum_congr rfl fun p2 _=>?_
    rw [<- Equiv.sum_comp eqv.symm]
    refine sum_congr rfl fun p3 _=>?_
    simp only [F,V',Equiv.apply_symm_apply,eqv.symm.injective.ne_iff]
   rw [h1,Fintype.sum_prod_type]
   refine sum_congr rfl fun i _=>?_
   have h2:∀ u:Fin Q,(∑ p2:Fin M × Fin Q,∑ p3:Fin M × Fin Q,F (i,u) p2 p3)=∑ j:Fin M,∑ k:Fin M,∑ v:Fin Q,∑ w:Fin Q,F (i,u) (j,v) (k,w):=by
    intro u
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _=>?_
    have h3:∀ v:Fin Q,(∑ p3:Fin M × Fin Q,F (i,u) (j,v) p3)=∑ k:Fin M,∑ w:Fin Q,F (i,u) (j,v) (k,w):=fun v=>Fintype.sum_prod_type _
    simp_rw [h3]
    exact sum_comm
   simp_rw [h2]
   rw [sum_comm]
   refine sum_congr rfl fun j _=>sum_comm
  have hD:(∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (C i u) (C j v) (C k w)*(zh H χ a b c (C i u) (C j v) (C k w)) ^ 2
    else 0) ≤
   ∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
    else 0:=by
   rw [hC]
   refine sum_le_sum fun i _=>sum_le_sum fun j _=>sum_le_sum fun k _=>?_
   by_cases hijk:i≠j/\j≠k/\i≠k
   .
    rw [if_pos hijk]
    refine sum_le_sum fun u _=>sum_le_sum fun v _=>sum_le_sum fun w _=>?_
    have hne:(i,u)≠(j,v)/\(j,v)≠(k,w)/\(i,u)≠(k,w):=⟨fun h=>hijk.1 (congrArg Prod.fst h),fun h=>hijk.2.1 (congrArg Prod.fst h),fun h=>hijk.2.2 (congrArg Prod.fst h)⟩
    rw [if_pos hne]
   .
    rw [if_neg hijk]
    refine sum_nonneg fun u _=>sum_nonneg fun v _=>sum_nonneg fun w _=>?_
    split_ifs
    . exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (zz _ _ _ _ _ _ _) (sq_nonneg _)
    . exact le_rfl
  have hE:(∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
    else 0)-(12/(K:O))*((M:O)*(q:O)) ^ 3 ≤
   ∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (C i u) (C j v) (C k w)*(zh H χ a b c (C i u) (C j v) (C k w)) ^ 2
    else 0:=by
   have hs:∀ i j k:Fin M,(if i≠j/\j≠k/\i≠k then
      ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
     else 0)-(12/(K:O))*(q:O) ^ 3 ≤
     if i≠j/\j≠k/\i≠k then
      ∑ u:Fin Q,∑ v:Fin Q,∑ w:Fin Q,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (C i u) (C j v) (C k w)*(zh H χ a b c (C i u) (C j v) (C k w)) ^ 2
     else 0:=by
    intro i j k
    by_cases hijk:i≠j/\j≠k/\i≠k
    .
     rw [if_pos hijk,if_pos hijk]
     exact zZ H χ (V i) (V j) (V k) (hVcard i) (hVcard j) (hVcard k)
      (C i) (C j) (C k) (h8 i) (hC_card i) (hC_disj i)
      (h8 j) (hC_card j) (hC_disj j) (h8 k) (hC_card k) (hC_disj k)
      hK h6 h7
    . rw [if_neg hijk,if_neg hijk];have:0<= (12/(K:O))*(q:O) ^ 3:=(by positivity);linarith
   have ht:=sum_le_sum (s:=(univ:Finset (Fin M))) fun i _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun j _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun k _=>hs i j k
   simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
   have heq:(M:O)*((M:O)*((M:O)*((12/(K:O))*(q:O) ^ 3)))=(12/(K:O))*((M:O)*(q:O)) ^ 3:=by ring
   linarith
  have hF:=hE.trans hD
  have hG:0< ((M:O)*(q:O)) ^ 3:=by positivity
  have hw:((∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 3)-12/(K:O) ≤
   (∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 3:=by
   rw [<- mul_div_cancel_right₀ (12/(K:O)) hG.ne',<- sub_div]
   exact div_le_div_of_nonneg_right hF hG.le
  have hy:(∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 3 ≤
   (∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
    else 0)/((M':O)*(q':O)) ^ 3:=by
   have hnn:0<= ∑ idx1:Fin M',∑ idx2:Fin M',∑ idx3:Fin M',if idx1≠idx2/\idx2≠idx3/\idx1≠idx3 then
      ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V' idx1) (V' idx2) (V' idx3)*(zh H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
     else 0:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
    split_ifs
    . exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (zz _ _ _ _ _ _ _) (sq_nonneg _)
    . exact le_rfl
   have hH:((M':O)*(q':O)) ^ 3<= ((M:O)*(q:O)) ^ 3:=pow_le_pow_left₀ hg.le he 3
   exact div_le_div_of_nonneg_left hnn (by positivity) hH
  exact hw.trans hy
 exact ⟨Nat.mul_pos hM h4,h5,V',h9,ha,hh,he2,he3⟩
lemma z4 {n M q K t : ℕ} (hM:0< M) (hK:4<= K) (hq:4 ^ M*K ^ 2<= q) (H:Edges n) (χ : Fin n->Fin n->Fin t) (V:Fin M->Finset (Fin n)) (hVcard:∀ i,(V i).card=q) (hVdisj:∀ i j,i≠j->Disjoint (V i) (V j)) (γ η : O) (hη : 0< η) (hirreg : γ*(M:O) ^ 2<= (zm V χ η : O)) :
  let B:=4 ^ M
  let Q:=B*(K-1)
  let q':=q/(B*K)
  let M':=M*Q
  0< M'/\0< q' ∧
  ∃ V':Fin M'->Finset (Fin n),(∀ idx,(V' idx).card=q')/\(∀ idx1 idx2,idx1≠idx2->Disjoint (V' idx1) (V' idx2))/\(1-2/(K:O))*((M:O)*(q:O))<= (M':O)*(q':O)/\zk V χ+γ*η ^ 8-8/(K:O)<= zk V' χ/\zl H V q χ - 12/(K:O)<= zl H V' q' χ:=by
 classical
 intro B Q q' M'
 have h0:0< B:=by positivity
 have h3:0< q:=lt_of_lt_of_le (Nat.mul_pos h0 (by positivity)) hq
 have h4:∀ i:Fin M,(V i).Nonempty:=fun i=>card_pos.mp (by rw [hVcard i];exact h3)
 let IsBadPair:Fin M->Fin M->Prop:=fun i j=>i≠j/\∃ a:Fin t,¬ zc χ a (V i) (V j) η
 have h5:∀ i j:Fin M,IsBadPair i j->∃ (a:Fin t) (x1 y1:Fin n),x1∈V i/\y1∈V j/\((V i).card:O)*((V j).card:O)*((za χ a (V i) (V j)) ^ 2+η ^ 8)<= ∑ r:Bool,∑ s:Bool,(((V i).filter fun x=>decide (χ x y1=a)=r).card:O)*(((V j).filter fun y=>decide (χ x1 y=a)=s).card:O)*(za χ a ((V i).filter fun x=>decide (χ x y1=a)=r)
             ((V j).filter fun y=>decide (χ x1 y=a)=s)) ^ 2:=by
  intro i j ⟨_,a,ha⟩
  obtain ⟨x1,hx1,y1,hy1,hinc⟩:=zV χ a (V i) (V j) η hη (h4 i) (h4 j) ha
  exact ⟨a,x1,y1,hx1,hy1,hinc⟩
 let pred:Fin M->Fin (2*M)->Fin n->Bool:=fun i k x=>if hk:k.val< M then
   let j:Fin M:=⟨k.val,hk⟩
   if h:IsBadPair i j then
    let a:=Classical.choose (h5 i j h)
    let y1:=Classical.choose (Classical.choose_spec (Classical.choose_spec (h5 i j h)))
    decide (χ x y1=a)
   else false
  else
   let j:Fin M:=⟨k.val-M,by omega⟩
   if h:IsBadPair j i then
    let a:=Classical.choose (h5 j i h)
    let x1:=Classical.choose (Classical.choose_spec (h5 j i h))
    decide (χ x1 x=a)
   else false
 have h6:Fintype.card (Fin (2*M)->Bool)=B:=by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  dsimp only [B];rw [pow_mul];norm_num
 let codeEquiv:(Fin (2*M)->Bool) ≃ Fin B:=(Fintype.equivFin _).trans (finCongr h6)
 let codeOf:Fin M->Fin n->Fin B:=fun i x=>codeEquiv (fun k=>pred i k x)
 let atom:Fin M->Fin B->Finset (Fin n):=fun i r=>(V i).filter fun x=>codeOf i x=r
 have h7:∀ i r1 r2,r1≠r2->Disjoint (atom i r1) (atom i r2):=by
  intro i r1 r2 hne
  rw [disjoint_left];intro x h1 h2
  simp only [atom,mem_filter] at h1 h2;exact hne (h1.2.symm.trans h2.2)
 have h8:∀ i,univ.biUnion (atom i)=V i:=by
  intro i;ext x;simp [atom]
 have h9:∀ (i j:Fin M) (a:Fin t) (pX:Fin n->Bool) (pY:Fin n->Bool),(∃ kX:Fin (2*M),∀ x∈V i,pred i kX x=pX x)->(∃ kY:Fin (2*M),∀ y∈V j,pred j kY y=pY y)->∑ r0:Bool,∑ s0:Bool,(((V i).filter fun x=>pX x=r0).card:O)*(((V j).filter fun y=>pY y=s0).card:O)*(za χ a ((V i).filter fun x=>pX x=r0) ((V j).filter fun y=>pY y=s0)) ^ 2<= ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2:=by
  intro i j a pX pY ⟨kX,hkX⟩ ⟨kY,hkY⟩
  let mapX:Fin B->Bool:=fun r=>(codeEquiv.symm r) kX
  let mapY:Fin B->Bool:=fun s=>(codeEquiv.symm s) kY
  have hc:∀ r0:Bool,(V i).filter (fun x=>pX x=r0)=(univ.filter fun r:Fin B=>mapX r=r0).biUnion (atom i):=by
   intro r0;ext x
   simp only [mem_filter,mem_biUnion,mem_univ,true_and,atom,mapX]
   constructor
   .
    rintro ⟨hx,hpx⟩
    refine ⟨codeOf i x,?_,hx,rfl⟩
    simp only [codeOf,Equiv.symm_apply_apply];rw [hkX x hx,hpx]
   .
    rintro ⟨r,hr,hx,hcx⟩
    refine ⟨hx,?_⟩
    rw [<- hkX x hx];have:=congrArg (fun u=>(codeEquiv.symm u) kX) hcx
    simpa only [codeOf,Equiv.symm_apply_apply] using this.trans hr
  have hd:∀ s0:Bool,(V j).filter (fun y=>pY y=s0)=(univ.filter fun s:Fin B=>mapY s=s0).biUnion (atom j):=by
   intro s0;ext y
   simp only [mem_filter,mem_biUnion,mem_univ,true_and,atom,mapY]
   constructor
   .
    rintro ⟨hy,hpy⟩
    refine ⟨codeOf j y,?_,hy,rfl⟩
    simp only [codeOf,Equiv.symm_apply_apply];rw [hkY y hy,hpy]
   .
    rintro ⟨s,hs,hy,hcy⟩
    refine ⟨hy,?_⟩
    rw [<- hkY y hy];have:=congrArg (fun u=>(codeEquiv.symm u) kY) hcy
    simpa only [codeOf,Equiv.symm_apply_apply] using this.trans hs
  have he:∀ r0 s0:Bool,(((V i).filter fun x=>pX x=r0).card:O)*(((V j).filter fun y=>pY y=s0).card:O)*(za χ a ((V i).filter fun x=>pX x=r0) ((V j).filter fun y=>pY y=s0)) ^ 2<= ∑ r∈univ.filter (fun r=>mapX r=r0),∑ s∈univ.filter (fun s=>mapY s=s0),((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2:=by
   intro r0 s0
   rw [hc r0,hd s0]
   exact zX χ a _ _ (atom i) (atom j)
    (fun r1 _ r2 _ h=>h7 i r1 r2 h) (fun s1 _ s2 _ h=>h7 j s1 s2 h)
  have hf:=sum_le_sum (s:=(univ:Finset Bool)) fun r0 _=>sum_le_sum (s:=(univ:Finset Bool)) fun s0 _=>he r0 s0
  refine hf.trans (le_of_eq ?_)
  have h1:∀ r0:Bool,(∑ s0:Bool,∑ r∈univ.filter (fun r=>mapX r=r0),∑ s∈univ.filter (fun s=>mapY s=s0),((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2)=∑ r∈univ.filter (fun r=>mapX r=r0),∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2:=by
   intro r0;rw [sum_comm]
   exact sum_congr rfl fun r _=>Finset.sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
 have hg:∀ (i j:Fin M) (a:Fin t),((V i).card:O)*((V j).card:O)*(za χ a (V i) (V j)) ^ 2<= ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2:=by
  intro i j a
  rw [<- h8 i,<- h8 j]
  exact zX χ a univ univ (atom i) (atom j)
   (fun r1 _ r2 _ h=>h7 i r1 r2 h) (fun s1 _ s2 _ h=>h7 j s1 s2 h)
 have hh:zk V χ+γ*η ^ 8<= (∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 2:=by
  have hi:∀ i j:Fin M,(if i≠j then (q:O) ^ 2*∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0)+(if IsBadPair i j then (q:O) ^ 2*η ^ 8 else 0)<= if i≠j then ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2 else 0:=by
   intro i j
   by_cases hij:i≠j
   .
    rw [if_pos hij,if_pos hij]
    have hj:(∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2)=∑ a:Fin t,∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2:=by
     simp_rw [mul_sum]
     have h1:∀ r:Fin B,(∑ s:Fin B,∑ a:Fin t,((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2)=∑ a:Fin t,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*(za χ a (atom i r) (atom j s)) ^ 2:=fun r=>sum_comm
     simp_rw [h1];exact sum_comm
    rw [hj]
    by_cases hbad:IsBadPair i j
    .
     rw [if_pos hbad]
     let a0:=Classical.choose (h5 i j hbad)
     let x1:=Classical.choose (Classical.choose_spec (h5 i j hbad))
     let y1:=Classical.choose (Classical.choose_spec (Classical.choose_spec (h5 i j hbad)))
     have hl:=Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h5 i j hbad)))
     have hm:(q:O) ^ 2*((za χ a0 (V i) (V j)) ^ 2+η ^ 8)<= ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*(za χ a0 (atom i r) (atom j s)) ^ 2:=by
      have h1:(q:O) ^ 2*((za χ a0 (V i) (V j)) ^ 2+η ^ 8)<= ∑ r:Bool,∑ s:Bool,(((V i).filter fun x=>decide (χ x y1=a0)=r).card:O)*(((V j).filter fun y=>decide (χ x1 y=a0)=s).card:O)*(za χ a0 ((V i).filter fun x=>decide (χ x y1=a0)=r)
                ((V j).filter fun y=>decide (χ x1 y=a0)=s)) ^ 2:=by
       simpa only [a0,x1,y1,hVcard i,hVcard j,<- sq] using hl.2.2
      refine h1.trans (h9 i j a0 (fun x=>decide (χ x y1=a0))
       (fun y=>decide (χ x1 y=a0)) ?_ ?_)
      .
       refine ⟨⟨j.val,by omega⟩,fun x _=>?_⟩
       have hn:j.val< M:=j.isLt
       simp only [pred,hn,↓reduceDIte,Fin.eta,hbad,a0,y1]
      .
       refine ⟨⟨M+i.val,by omega⟩,fun y _=>?_⟩
       have ho : ¬ M+i.val< M:=by omega
       have hp:M+i.val-M=i.val:=by omega
       simp only [pred,ho,↓reduceDIte]
       have heq:(⟨M+i.val-M,by omega⟩ : Fin M)=i:=Fin.ext hp
       simp only [heq,hbad,↓reduceDIte,a0,x1]
     have ht:(q:O) ^ 2*(∑ a:Fin t,(za χ a (V i) (V j)) ^ 2)+(q:O) ^ 2*η ^ 8=∑ a:Fin t,((q:O) ^ 2*(za χ a (V i) (V j)) ^ 2+if a=a0 then (q:O) ^ 2*η ^ 8 else 0):=by
      rw [sum_add_distrib,<- mul_sum,sum_ite_eq',if_pos (mem_univ a0)]
     rw [ht]
     refine sum_le_sum fun a _=>?_
     by_cases ha:a=a0
     . subst ha;rw [if_pos rfl];linarith
     .
      rw [if_neg ha,add_zero]
      have hb:=hg i j a
      rw [hVcard i,hVcard j,<- sq] at hb;exact hb
    .
     rw [if_neg hbad,add_zero,mul_sum]
     refine sum_le_sum fun a _=>?_
     have hb:=hg i j a
     rw [hVcard i,hVcard j,<- sq] at hb;exact hb
   .
    have hnb : ¬ IsBadPair i j:=fun h=>hij h.1
    rw [if_neg hij,if_neg hnb,if_neg hij,add_zero]
  have hu:=sum_le_sum (s:=(univ:Finset (Fin M))) fun i _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun j _=>hi i j
  simp only [sum_add_distrib] at hu
  have hv:(∑ i:Fin M,∑ j:Fin M,if IsBadPair i j then (q:O) ^ 2*η ^ 8 else 0)=(zm V χ η : O)*((q:O) ^ 2*η ^ 8):=by
   unfold zm
   rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type,sum_mul]
   refine sum_congr rfl fun i _=>?_
   rw [sum_mul]
   refine sum_congr rfl fun j _=>?_
   simp only [IsBadPair];split_ifs <;> simp
  have hw:(∑ i:Fin M,∑ j:Fin M,if i≠j then (q:O) ^ 2*∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0)=(q:O) ^ 2*(∑ i:Fin M,∑ j:Fin M,if i≠j then ∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0):=by
   rw [mul_sum]
   refine sum_congr rfl fun i _=>?_
   rw [mul_sum]
   refine sum_congr rfl fun j _=>by split_ifs <;> ring
  rw [hw,hv] at hu
  have hz:(0:O)< (M:O):=Nat.cast_pos.mpr hM
  have hA:(0:O)< (q:O):=Nat.cast_pos.mpr h3
  have hB:0< ((M:O)*(q:O)) ^ 2:=by positivity
  have hC:(q:O) ^ 2≠0:=by positivity
  have hge:(zk V χ+γ*η ^ 8)*((M:O)*(q:O)) ^ 2<= ∑ i:Fin M,∑ j:Fin M,if i≠j then
     ∑ r:Fin B,∑ s:Fin B,((atom i r).card:O)*((atom j s).card:O)*∑ a:Fin t,(za χ a (atom i r) (atom j s)) ^ 2
    else 0:=by
   have h1:zk V χ*((M:O)*(q:O)) ^ 2=(q:O) ^ 2*(∑ i:Fin M,∑ j:Fin M,if i≠j then ∑ a:Fin t,(za χ a (V i) (V j)) ^ 2 else 0):=by
    unfold zk
    have hD:(M:O) ^ 2≠0:=by positivity
    rw [mul_pow,div_mul_eq_mul_div,mul_comm ((M:O) ^ 2),<- mul_assoc,mul_div_cancel_right₀ _ hD]
    ring
   have h2:(γ*η ^ 8)*((M:O)*(q:O)) ^ 2<= (zm V χ η : O)*((q:O) ^ 2*η ^ 8):=by
    calc
     (γ*η ^ 8)*((M:O)*(q:O)) ^ 2
      = (γ*(M:O) ^ 2)*((q:O) ^ 2*η ^ 8):=by ring
     _ <= (zm V χ η : O)*((q:O) ^ 2*η ^ 8):=mul_le_mul_of_nonneg_right hirreg (by positivity)
   rw [add_mul,h1];linarith
  exact (le_div_iff₀ hB).mpr hge
 obtain ⟨hM',hq',V',hV'c,hV'd,hvert,he2_chunk,he3_chunk⟩:=z3 hM h0 hK hq H χ V hVcard hVdisj atom h7 h8
 exact ⟨hM',hq',V',hV'c,hV'd,hvert,by linarith,he3_chunk⟩
lemma z5 (γ η ρ_e3 ρ_v:O) (hγ : 0< γ) (hη : 0< η) (hρe:0< ρ_e3) (hρv:0< ρ_v):∀ (steps : ℕ) (M : ℕ),0< M->∃ (M_max q_min : ℕ),0< q_min/\∀ {n q t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t),q_min<= q->∀ V:Fin M->Finset (Fin n),(∀ i,(V i).card=q)->(∀ i j,i≠j->Disjoint (V i) (V j))->1-(steps:O)*(γ*η ^ 8/2)<= zk V χ->∃ (M' q' : ℕ) (V':Fin M'->Finset (Fin n)),M<= M'/\M'<= M_max/\0< q'/\(∀ i,(V' i).card=q')/\(∀ i j,i≠j->Disjoint (V' i) (V' j))/\(1-(steps:O)*ρ_v)*((M:O)*(q:O))<= (M':O)*(q':O)/\zl H V q χ - (steps:O)*ρ_e3<= zl H V' q' χ/\(zm V' χ η : O)< γ*(M':O) ^ 2:=by
 have h3:∃ K : ℕ,4<= K/\8/(K:O)<= γ*η ^ 8/2/\12/(K:O)<= ρ_e3/\2/(K:O)<= ρ_v:=by
  let K0 : ℕ:=max 4 (max (Nat.ceil (16/(γ*η ^ 8))+1)
   (max (Nat.ceil (12 / ρ_e3)+1) (Nat.ceil (2 / ρ_v)+1)))
  have hK4:4<= K0:=le_max_left _ _
  have h4:(0:O)< (K0:O):=by exact_mod_cast (show 0< K0 by omega)
  refine ⟨K0,hK4,?_,?_,?_⟩
  .
   have h1:16/(γ*η ^ 8)<= (K0:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
   have h2:16<= (K0:O)*(γ*η ^ 8):=(div_le_iff₀ (by positivity)).mp h1
   rw [div_le_iff₀ h4];linarith
  .
   have h1:12 / ρ_e3<= (K0:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
     ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
   have h2:12<= (K0:O)*ρ_e3:=(div_le_iff₀ hρe).mp h1
   rw [div_le_iff₀ h4];linarith
  .
   have h1:2 / ρ_v<= (K0:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
     ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
   have h2:2<= (K0:O)*ρ_v:=(div_le_iff₀ hρv).mp h1
   rw [div_le_iff₀ h4];linarith
 obtain ⟨K,hK4,h8K,h12K,h2K⟩:=h3
 intro steps
 induction steps with
 | zero =>
  intro M hM
  refine ⟨M,max 1 (4 ^ M*K ^ 2),lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_⟩
  intro n q t H χ hq V hVcard hVdisj he2
  have h5:0< q:=lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hq
  have h6:(zm V χ η : O)< γ*(M:O) ^ 2:=by
   by_contra hge
   push Not at hge
   obtain ⟨_,_,V',_,_,_,he2',_⟩:=z4 hM hK4 (le_trans (le_max_right _ _) hq) H χ V hVcard hVdisj γ η hη hge
   have h7:=zu V' χ
   simp only [Nat.cast_zero,zero_mul,sub_zero] at he2
   have:0< γ*η ^ 8/2:=by positivity
   linarith
  refine ⟨M,q,V,le_rfl,le_rfl,h5,hVcard,hVdisj,by simp,by simp,h6⟩
 | succ s ih =>
  intro M hM
  let B:=4 ^ M
  let Q:=B*(K-1)
  let M1:=M*Q
  have h8:0< B:=by positivity
  have h9:0< Q:=Nat.mul_pos h8 (by omega)
  have ha:0< M1:=Nat.mul_pos hM h9
  obtain ⟨M_max_ih,q_min_ih,hqmin_ih_pos,hih⟩:=ih M1 ha
  let q_min:=max (B*K ^ 2) (B*K*q_min_ih)
  have hb:0< q_min:=lt_of_lt_of_le (Nat.mul_pos h8 (by positivity)) (le_max_left _ _)
  refine ⟨max M M_max_ih,q_min,hb,?_⟩
  intro n q t H χ hq V hVcard hVdisj he2
  have h5:0< q:=lt_of_lt_of_le hb hq
  by_cases hgood:(zm V χ η : O)< γ*(M:O) ^ 2
  .
   refine ⟨M,q,V,le_rfl,le_max_left _ _,h5,hVcard,hVdisj,?_,?_,hgood⟩
   .
    have h1:1-((s+1 : ℕ):O)*ρ_v<= 1:=by
     have:0<= ((s+1 : ℕ):O)*ρ_v:=by positivity
     linarith
    nlinarith [show (0:O)<= (M:O)*(q:O) by positivity]
   .
    have:0<= ((s+1 : ℕ):O)*ρ_e3:=by positivity
    linarith
  .
   push Not at hgood
   have hc:B*K ^ 2<= q:=(le_max_left _ _).trans hq
   obtain ⟨_,hq1_pos,V1,hV1card,hV1disj,hvert1,he2_1,he3_1⟩:=z4 hM hK4 hc H χ V hVcard hVdisj γ η hη hgood
   have hd:q_min_ih<= q/(B*K):=by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos h8 (by omega))]
    rw [mul_comm];exact (le_max_right _ _).trans hq
   have he:1-(s:O)*(γ*η ^ 8/2)<= zk V1 χ:=by
    simp only [Nat.cast_add,Nat.cast_one] at he2;linarith
   obtain ⟨M',q',V',hM1_le,hM'_le,hq'_pos,hV'card,hV'disj,hvert_ih,he3_ih,h6'⟩:=hih H χ hd V1 hV1card hV1disj he
   have hf:M<= M1:=Nat.le_mul_of_pos_right M h9
   have hg:(1-((s+1 : ℕ):O)*ρ_v)*((M:O)*(q:O))<= (M':O)*(q':O):=by
    have h1:(1 - ρ_v)*((M:O)*(q:O))<= (M1:O)*((q/(B*K) : ℕ):O):=by
     have:(1 - ρ_v)*((M:O)*(q:O))<= (1-2/(K:O))*((M:O)*(q:O)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
     exact this.trans hvert1
    have hh:0<= (M:O)*(q:O):=by positivity
    by_cases hneg:1-(s:O)*ρ_v<= 0
    .
     have hi:1-((s+1 : ℕ):O)*ρ_v<= 0:=by
      simp only [Nat.cast_add,Nat.cast_one];linarith
     have h0:(1-((s+1 : ℕ):O)*ρ_v)*((M:O)*(q:O))<= 0:=mul_nonpos_of_nonpos_of_nonneg hi hh
     exact h0.trans (by positivity)
    .
     push Not at hneg
     have hj:(1-((s+1 : ℕ):O)*ρ_v)<= (1-(s:O)*ρ_v)*(1 - ρ_v):=by
      simp only [Nat.cast_add,Nat.cast_one]
      have:0<= (s:O)*ρ_v*ρ_v:=by positivity
      linarith
     calc
      (1-((s+1 : ℕ):O)*ρ_v)*((M:O)*(q:O))
       <= ((1-(s:O)*ρ_v)*(1 - ρ_v))*((M:O)*(q:O)):=mul_le_mul_of_nonneg_right hj hh
      _ = (1-(s:O)*ρ_v)*((1 - ρ_v)*((M:O)*(q:O))):=by ring
      _ <= (1-(s:O)*ρ_v)*((M1:O)*((q/(B*K) : ℕ):O)):=mul_le_mul_of_nonneg_left h1 hneg.le
      _ <= (M':O)*(q':O):=hvert_ih
   have hk:zl H V q χ - ((s+1 : ℕ):O)*ρ_e3<= zl H V' q' χ:=by
    simp only [Nat.cast_add,Nat.cast_one];linarith
   exact ⟨M',q',V',hf.trans hM1_le,hM'_le.trans (le_max_right _ _),hq'_pos,hV'card,hV'disj,hg,hk,h6'⟩
lemma z6 (M : ℕ) (hM:0< M) (γ η ρ_e3 ρ_v:O) (hγ : 0< γ) (hη : 0< η) (hρe:0< ρ_e3) (hρv:0< ρ_v):∃ (M_max q_min : ℕ),0< q_min/\∀ {n q t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t),q_min<= q->∀ V:Fin M->Finset (Fin n),(∀ i,(V i).card=q)->(∀ i j,i≠j->Disjoint (V i) (V j))->∃ (M' q' : ℕ) (V':Fin M'->Finset (Fin n)),M<= M'/\M'<= M_max/\0< q'/\(∀ i,(V' i).card=q')/\(∀ i j,i≠j->Disjoint (V' i) (V' j))/\(1 - ρ_v)*((M:O)*(q:O))<= (M':O)*(q':O)/\zl H V q χ - ρ_e3<= zl H V' q' χ/\(zm V' χ η : O)< γ*(M':O) ^ 2:=by
 let R : ℕ:=Nat.ceil (2/(γ*η ^ 8))+1
 have h0:(0:O)< (R:O):=Nat.cast_pos.mpr (Nat.succ_pos _)
 obtain ⟨M_max,q_min,hq_pos,hiter⟩:=z5 γ η (ρ_e3/(R:O)) (ρ_v/(R:O)) hγ hη (by positivity) (by positivity) R M hM
 refine ⟨M_max,q_min,hq_pos,fun H χ hq V hVcard hVdisj=>?_⟩
 have h9:1-(R:O)*(γ*η ^ 8/2)<= zk V χ:=by
  have h1:2/(γ*η ^ 8)<= (R:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h2:2<= (R:O)*(γ*η ^ 8):=(div_le_iff₀ (by positivity)).mp h1
  linarith [zt V χ]
 obtain ⟨M',q',V',h1,h2,h3,h4,h5,h6,h7,h8⟩:=hiter H χ hq V hVcard hVdisj h9
 rw [mul_div_cancel₀ _ h0.ne'] at h6 h7
 exact ⟨M',q',V',h1,h2,h3,h4,h5,h6,h7,h8⟩
lemma z7 {α : Type*} [DecidableEq α] {r : ℕ} (T:Finset α) (i:Fin r) (h : α->O):∑ samp∈Fintype.piFinset (fun _:Fin r=>T),h (samp i)=(T.card:O) ^ (r-1)*∑ s∈T,h s:=by
 let S:=Fintype.piFinset (fun _:{w:Fin r // w≠i}=>T)
 have h0:∑ samp∈Fintype.piFinset (fun _:Fin r=>T),h (samp i)=∑ p∈S ×ˢ T,h p.2:=by
  symm
  refine sum_bij (fun p _ w=>if hw:w=i then p.2 else p.1 ⟨w,hw⟩) ?_ ?_ ?_ ?_
  .
   intro p hp;simp only [S,mem_product,Fintype.mem_piFinset] at hp ⊢
   intro w;by_cases hw:w=i <;> simp [hw,hp.1,hp.2]
  .
   intro p1 _ p2 _ heq
   have hi:=congrFun heq i;simp only [↓reduceDIte] at hi
   refine Prod.ext (funext fun ⟨w,hw⟩=>?_) hi
   have:=congrFun heq w;simpa [hw] using this
  .
   intro samp hs
   simp only [Fintype.mem_piFinset] at hs
   refine ⟨(fun w=>samp w.1,samp i),?_,?_⟩
   . simp only [S,mem_product,Fintype.mem_piFinset];exact ⟨fun w=>hs w.1,hs i⟩
   . funext w;by_cases hw:w=i <;> simp [hw]
  . intro p _;simp
 rw [h0,sum_product]
 dsimp only
 rw [sum_const,nsmul_eq_mul]
 congr 1
 have h2:S.card=T.card ^ (r-1):=by
  simp only [S,Fintype.card_piFinset,prod_const,card_univ]
  have hc:Fintype.card {w:Fin r // w≠i}=r-1:=by
   rw [Fintype.card_subtype_compl,Fintype.card_fin]
   have h1:Fintype.card {w:Fin r // w=i}=1:=Fintype.card_unique
   omega
  rw [hc]
 exact_mod_cast h2
lemma z8 {α : Type*} [DecidableEq α] {r : ℕ} (T:Finset α) {i j:Fin r} (hij:i≠j) (h : α->α->O):∑ samp∈Fintype.piFinset (fun _:Fin r=>T),h (samp i) (samp j)=(T.card:O) ^ (r-2)*∑ s∈T,∑ s'∈T,h s s':=by
 rw [zM (fun _:Fin r=>T) hij]
 simp only [↓reduceDIte,hij.symm,sum_const,nsmul_eq_mul]
 congr 1
 have h0:(Fintype.piFinset (fun _:{w:Fin r // w≠i/\w≠j}=>T)).card=T.card ^ (r-2):=by
  simp only [Fintype.card_piFinset,prod_const,card_univ]
  have hc:Fintype.card {w:Fin r // w≠i/\w≠j}=r-2:=by
   rw [Fintype.card_subtype]
   have heq:(univ.filter fun w:Fin r=>w≠i/\w≠j)=(univ.erase i).erase j:=by
    ext w;simp [and_comm]
   rw [heq,card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
   omega
  rw [hc]
 exact_mod_cast h0
noncomputable def z9 {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (s u:Fin n × Fin n × Fin n):O :=
 let α:=zh H χ a b c X Y Z
 let f:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α)*ze χ a b c x y z
 f s.1 s.2.1 s.2.2 *
 (f u.1 s.2.1 s.2.2*f u.1 u.2.1 s.2.2) *
 (f s.1 u.2.1 s.2.2*f s.1 u.2.1 u.2.2) *
 (f s.1 s.2.1 u.2.2*f u.1 s.2.1 u.2.2)
lemma ja {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (s u:Fin n × Fin n × Fin n):ze χ a b c u.1 u.2.1 u.2.2*(z9 H χ a b c X Y Z s u) ^ 2<= zS χ a b c s u:=by
 let α:=zh H χ a b c X Y Z
 let f:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α)*ze χ a b c x y z
 have h5:∀ x y z,|f x y z|<= ze χ a b c x y z:=by
  intro x y z
  have h1:=zx H x y z;have h2:=zy H x y z
  have h3:=zC H χ a b c X Y Z;have h4:=zD H χ a b c X Y Z
  have h6 : |zd H x y z - α|<= 1:=by rw [abs_le];constructor <;> linarith
  rw [show f x y z=(zd H x y z - α)*ze χ a b c x y z from rfl,abs_mul,abs_of_nonneg (zv χ a b c x y z)]
  exact mul_le_of_le_one_left (zv χ a b c x y z) h6
 have h7:∀ (c0:Fin t) (x y:Fin n),x9 χ c0 x y*x9 χ c0 x y=x9 χ c0 x y:=by
  intro c0 x y;unfold x9;split_ifs <;> norm_num
 have h8:∀ x y z,ze χ a b c x y z*ze χ a b c x y z=ze χ a b c x y z:=by
  intro x y z;unfold ze
  calc _ = (x9 χ a x y*x9 χ a x y)*(x9 χ b y z*x9 χ b y z)*(x9 χ c x z*x9 χ c x z):=by ring
   _ = _:=by rw [h7,h7,h7]
 have h9:∀ x y z,(f x y z) ^ 2<= ze χ a b c x y z:=by
  intro x y z
  have h1:=pow_le_pow_left₀ (abs_nonneg _) (h5 x y z) 2
  rw [sq_abs,sq (ze χ a b c x y z),h8] at h1;exact h1
 have ha :
   ze χ a b c u.1 u.2.1 u.2.2 *
   (ze χ a b c s.1 s.2.1 s.2.2*(ze χ a b c u.1 s.2.1 s.2.2*ze χ a b c u.1 u.2.1 s.2.2)*(ze χ a b c s.1 u.2.1 s.2.2*ze χ a b c s.1 u.2.1 u.2.2)*(ze χ a b c s.1 s.2.1 u.2.2*ze χ a b c u.1 s.2.1 u.2.2)) =
   zS χ a b c s u:=by
  unfold ze zS
  have h4:∀ (c0:Fin t) (x y:Fin n),x9 χ c0 x y*x9 χ c0 x y=x9 χ c0 x y:=h7
  calc _ = (x9 χ a s.1 s.2.1*x9 χ a s.1 s.2.1)*(x9 χ a s.1 u.2.1*x9 χ a s.1 u.2.1)*(x9 χ a u.1 s.2.1*x9 χ a u.1 s.2.1)*(x9 χ a u.1 u.2.1*x9 χ a u.1 u.2.1)*(x9 χ b s.2.1 s.2.2*x9 χ b s.2.1 s.2.2)*(x9 χ b s.2.1 u.2.2*x9 χ b s.2.1 u.2.2)*(x9 χ b u.2.1 s.2.2*x9 χ b u.2.1 s.2.2)*(x9 χ b u.2.1 u.2.2*x9 χ b u.2.1 u.2.2)*(x9 χ c s.1 s.2.2*x9 χ c s.1 s.2.2)*(x9 χ c s.1 u.2.2*x9 χ c s.1 u.2.2)*(x9 χ c u.1 s.2.2*x9 χ c u.1 s.2.2)*(x9 χ c u.1 u.2.2*x9 χ c u.1 u.2.2):=by ring
   _ = _:=by simp only [h4]
 rw [<- ha]
 have hb:∀ {x1 x2 y1 y2:O},0<= x1->x1<= y1->0<= x2->x2<= y2->x1*x2<= y1*y2:=fun h1 h2 h3 h4=>mul_le_mul h2 h4 h3 (h1.trans h2)
 have h0:0<= ze χ a b c u.1 u.2.1 u.2.2:=zv χ a b c _ _ _
 apply mul_le_mul_of_nonneg_left _ h0
 change (f s.1 s.2.1 s.2.2*(f u.1 s.2.1 s.2.2*f u.1 u.2.1 s.2.2)*(f s.1 u.2.1 s.2.2*f s.1 u.2.1 u.2.2)*(f s.1 s.2.1 u.2.2*f u.1 s.2.1 u.2.2)) ^ 2<= _
 simp only [mul_pow]
 have hm2:∀ {a1 a2 b1 b2:O},0<= a1->a1<= b1->0<= a2->a2<= b2->0<= a1*a2/\a1*a2<= b1*b2:=fun h1 h2 h3 h4=>⟨mul_nonneg h1 h3,hb h1 h2 h3 h4⟩
 have hp1:=hm2 (sq_nonneg _) (h9 u.1 s.2.1 s.2.2) (sq_nonneg _) (h9 u.1 u.2.1 s.2.2)
 have hp2:=hm2 (sq_nonneg _) (h9 s.1 u.2.1 s.2.2) (sq_nonneg _) (h9 s.1 u.2.1 u.2.2)
 have hp3:=hm2 (sq_nonneg _) (h9 s.1 s.2.1 u.2.2) (sq_nonneg _) (h9 u.1 s.2.1 u.2.2)
 have hq1:=hm2 (sq_nonneg _) (h9 s.1 s.2.1 s.2.2) hp1.1 hp1.2
 have hq2:=hm2 hq1.1 hq1.2 hp2.1 hp2.2
 exact hb hq2.1 hq2.2 hp3.1 hp3.2
lemma jb {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (s s' u:Fin n × Fin n × Fin n):ze χ a b c u.1 u.2.1 u.2.2*(z9 H χ a b c X Y Z s u*z9 H χ a b c X Y Z s' u)<= zS χ a b c s u*zS χ a b c s' u:=by
 have h1:=ja H χ a b c X Y Z s u
 have h2:=ja H χ a b c X Y Z s' u
 have h0:0<= ze χ a b c u.1 u.2.1 u.2.2:=zv χ a b c _ _ _
 have hnn:0<= zS χ a b c s u*zS χ a b c s' u:=mul_nonneg ((mul_nonneg h0 (sq_nonneg _)).trans h1) ((mul_nonneg h0 (sq_nonneg _)).trans h2)
 have hsq:(ze χ a b c u.1 u.2.1 u.2.2*(z9 H χ a b c X Y Z s u*z9 H χ a b c X Y Z s' u)) ^ 2<= (zS χ a b c s u*zS χ a b c s' u) ^ 2:=by
  have h3:(ze χ a b c u.1 u.2.1 u.2.2*(z9 H χ a b c X Y Z s u*z9 H χ a b c X Y Z s' u)) ^ 2=(ze χ a b c u.1 u.2.1 u.2.2*(z9 H χ a b c X Y Z s u) ^ 2)*(ze χ a b c u.1 u.2.1 u.2.2*(z9 H χ a b c X Y Z s' u) ^ 2):=by ring
  have h4:∀ v,(zS χ a b c v u) ^ 2=zS χ a b c v u:=by
   intro v;unfold zS
   have hpi:∀ (c0:Fin t) (x y:Fin n),x9 χ c0 x y ^ 2=x9 χ c0 x y:=by
    intro c0 x y;unfold x9;split_ifs <;> norm_num
   simp only [mul_pow,hpi]
  rw [h3,mul_pow,h4 s,h4 s']
  exact mul_le_mul h1 h2 (mul_nonneg h0 (sq_nonneg _)) ((mul_nonneg h0 (sq_nonneg _)).trans h1)
 exact le_of_sq_le_sq hsq hnn
lemma jc {n t r : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (hX:X.Nonempty) (hY:Y.Nonempty) (hZ:Z.Nonempty) (δ η : O) (hδ : 0< δ) (hη : 0<= η) (h12:zc χ a X Y η) (h23:zc χ b Y Z η) (h13:zc χ c X Z η) (hirreg : ¬ zj H χ a b c X Y Z δ) (hDpos:0< za χ a X Y*za χ b Y Z*za χ c X Z) (hη_small : η<= (za χ a X Y*za χ b Y Z*za χ c X Z) ^ 7/100) (hr_pos:0< r) (hr_lo:1<= (r:O)*(za χ a X Y*za χ b Y Z*za χ c X Z) ^ 3) (hr_hi:(r:O)*(za χ a X Y*za χ b Y Z*za χ c X Z) ^ 3<= 2) :
  let D:=za χ a X Y*za χ b Y Z*za χ c X Z
  let α:=zh H χ a b c X Y Z
  let f:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α)*ze χ a b c x y z
  ∃ samp:Fin r->Fin n × Fin n × Fin n,(∀ i,samp i∈X ×ˢ (Y ×ˢ Z))/\(δ ^ 8/2)*D*((X.card:O)*(Y.card:O)*(Z.card:O))<= (∑ u∈X ×ˢ (Y ×ˢ Z),f u.1 u.2.1 u.2.2*∑ i:Fin r,z9 H χ a b c X Y Z (samp i) u) -
    (δ ^ 8/8)*∑ u∈X ×ˢ (Y ×ˢ Z),ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,z9 H χ a b c X Y Z (samp i) u) ^ 2:=by
 intro D α f
 let T:=X ×ˢ (Y ×ˢ Z)
 let P:=Fintype.piFinset (fun _:Fin r=>T)
 have h0:T.Nonempty:=hX.product (hY.product hZ)
 have h6:P.Nonempty:=Fintype.piFinset_nonempty.mpr fun _=>h0
 have h7:(T.card:O)=(X.card:O)*(Y.card:O)*(Z.card:O):=by
  simp [T,mul_assoc]
 have h8:(0:O)< (T.card:O):=Nat.cast_pos.mpr h0.card_pos
 have h9:(P.card:O)=(T.card:O) ^ r:=by
  simp [P,Fintype.card_piFinset]
 let g:=z9 H χ a b c X Y Z
 have ha:∑ s∈T,∑ u∈T,f u.1 u.2.1 u.2.2*g s u=zi X Y Z f:=by
  unfold zi
  have hL:∑ s∈T,∑ u∈T,f u.1 u.2.1 u.2.2*g s u=∑ x0∈X,∑ y0∈Y,∑ z0∈Z,∑ x1∈X,∑ y1∈Y,∑ z1∈Z,f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1:=by
   simp only [T,sum_product]
   refine sum_congr rfl fun x0 _=>sum_congr rfl fun y0 _=>sum_congr rfl fun z0 _=>sum_congr rfl fun x1 _=>sum_congr rfl fun y1 _=>sum_congr rfl fun z1 _=>?_
   dsimp only [g,z9,f,α];ring
  rw [hL]
  refine sum_congr rfl fun x0 _=>?_
  have h1:∀ y0∈Y,∑ z0∈Z,∑ x1∈X,∑ y1∈Y,∑ z1∈Z,f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1=∑ x1∈X,∑ y1∈Y,∑ z0∈Z,∑ z1∈Z,f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1:=by
   intro y0 _;rw [sum_comm]
   exact sum_congr rfl fun x1 _=>sum_comm
  rw [sum_congr rfl h1,sum_comm]
 have hb : δ ^ 8*D ^ 4*(T.card:O) ^ 2< zi X Y Z f:=by
  have h:=lt_of_not_ge hirreg
  rw [h7]
  have heq : δ ^ 8*D ^ 4*((X.card:O)*(Y.card:O)*(Z.card:O)) ^ 2=δ ^ 8*D ^ 4*(X.card:O) ^ 2*(Y.card:O) ^ 2*(Z.card:O) ^ 2:=by ring
  rw [heq];exact h
 have hc:(T.card:O) ^ r*((r:O)*δ ^ 8*D ^ 4*(T.card:O)) <
   ∑ samp∈P,∑ u∈T,f u.1 u.2.1 u.2.2*∑ i:Fin r,g (samp i) u:=by
  have hd:(∑ samp∈P,∑ u∈T,f u.1 u.2.1 u.2.2*∑ i:Fin r,g (samp i) u)=∑ i:Fin r,∑ samp∈P,∑ u∈T,f u.1 u.2.1 u.2.2*g (samp i) u:=by
   have h1:∀ samp:Fin r->Fin n × Fin n × Fin n,(∑ u∈T,f u.1 u.2.1 u.2.2*∑ i:Fin r,g (samp i) u)=∑ i:Fin r,∑ u∈T,f u.1 u.2.1 u.2.2*g (samp i) u:=by
    intro samp;simp_rw [mul_sum];exact sum_comm
   simp_rw [h1];exact sum_comm
  rw [hd]
  have he:∀ i:Fin r,(∑ samp∈P,∑ u∈T,f u.1 u.2.1 u.2.2*g (samp i) u)=(T.card:O) ^ (r-1)*zi X Y Z f:=by
   intro i
   rw [z7 T i (fun s=>∑ u∈T,f u.1 u.2.1 u.2.2*g s u),ha]
  simp_rw [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hf:(T.card:O) ^ (r-1)*(T.card:O)=(T.card:O) ^ r:=by
   rw [<- pow_succ,Nat.sub_add_cancel hr_pos]
  have hg:(r:O)*((T.card:O) ^ (r-1)*(δ ^ 8*D ^ 4*(T.card:O) ^ 2)) <
    (r:O)*((T.card:O) ^ (r-1)*zi X Y Z f) :=
   mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hb (by positivity)) (Nat.cast_pos.mpr hr_pos)
  have hh:(r:O)*((T.card:O) ^ (r-1)*(δ ^ 8*D ^ 4*(T.card:O) ^ 2))=(T.card:O) ^ r*((r:O)*δ ^ 8*D ^ 4*(T.card:O)):=by
   calc _ = ((T.card:O) ^ (r-1)*(T.card:O))*((r:O)*δ ^ 8*D ^ 4*(T.card:O)):=by ring
    _ = _:=by rw [hf]
  linarith
 have hk:(∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2)<= (T.card:O) ^ r*(4*(r:O)*D ^ 4*(T.card:O)):=by
  have hl:(∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2)=(∑ i:Fin r,∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u) ^ 2)+(∑ i:Fin r,∑ j:Fin r,if i≠j then
     ∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u) else 0):=by
   have hpt:∀ samp:Fin r->Fin n × Fin n × Fin n,(∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2)=(∑ i:Fin r,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u) ^ 2)+(∑ i:Fin r,∑ j:Fin r,if i≠j then
      ∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u) else 0):=by
    intro samp
    have h1:∀ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2=(∑ i:Fin r,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u) ^ 2)+(∑ i:Fin r,∑ j:Fin r,if i≠j then
       ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u) else 0):=by
     intro u _
     rw [sq,Finset.sum_mul_sum,mul_sum]
     have hm:∀ i:Fin r,(∑ j:Fin r,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u))=ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u) ^ 2+∑ j:Fin r,if i≠j then ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u) else 0:=by
      intro i
      rw [<- Finset.add_sum_erase _ _ (mem_univ i),sq]
      congr 1
      rw [<- Finset.filter_ne' univ i,sum_filter]
      exact sum_congr rfl fun j _=>by by_cases h:i=j <;> simp [h,Ne.symm]
     simp_rw [mul_sum,hm,sum_add_distrib]
    rw [sum_congr rfl h1,sum_add_distrib,sum_comm]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>by split_ifs <;> simp
   simp_rw [hpt,sum_add_distrib]
   congr 1
   . exact sum_comm
   .
    rw [sum_comm]
    refine sum_congr rfl fun i _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>by split_ifs <;> simp
  rw [hl]
  have hn:∀ i:Fin r,(∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u) ^ 2)<= (T.card:O) ^ r*((D ^ 4+12*η)*(T.card:O)):=by
   intro i
   rw [z7 T i (fun s=>∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g s u) ^ 2)]
   have h1:(∑ s∈T,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g s u) ^ 2)<= (D ^ 4+12*η)*(T.card:O) ^ 2:=by
    have hle:=sum_le_sum (s:=T) fun s _=>sum_le_sum (s:=T) fun u _=>ja H χ a b c X Y Z s u
    have ho:=zT χ a b c X Y Z η hη h12 h23 h13
    have hT2:(T.card:O) ^ 2=(X.card:O) ^ 2*(Y.card:O) ^ 2*(Z.card:O) ^ 2:=by
     rw [h7];ring
    rw [hT2];exact hle.trans ho
   have hf:(T.card:O) ^ (r-1)*(T.card:O)=(T.card:O) ^ r:=by
    rw [<- pow_succ,Nat.sub_add_cancel hr_pos]
   calc (T.card:O) ^ (r-1)*_ <= (T.card:O) ^ (r-1)*((D ^ 4+12*η)*(T.card:O) ^ 2):=mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((T.card:O) ^ (r-1)*(T.card:O))*((D ^ 4+12*η)*(T.card:O)):=by ring
    _ = (T.card:O) ^ r*((D ^ 4+12*η)*(T.card:O)):=by rw [hf]
  have hp:∀ i j:Fin r,i≠j->(∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u))<= (T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O)):=by
   intro i j hij
   have hr2:2<= r:=by
    have hi:=i.isLt;have hj:=j.isLt;have:i.val≠j.val:=Fin.val_ne_of_ne hij;omega
   rw [z8 T hij (fun s s'=>∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g s u*g s' u))]
   have h1:(∑ s∈T,∑ s'∈T,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g s u*g s' u))<= (D ^ 7+21*η)*(T.card:O) ^ 3:=by
    have hle:=sum_le_sum (s:=T) fun s _=>sum_le_sum (s:=T) fun s' _=>sum_le_sum (s:=T) fun u _=>jb H χ a b c X Y Z s s' u
    have ho:=zU χ a b c X Y Z η hη h12 h23 h13
    have hT3:(T.card:O) ^ 3=(X.card:O) ^ 3*(Y.card:O) ^ 3*(Z.card:O) ^ 3:=by
     rw [h7];ring
    rw [hT3];exact hle.trans ho
   have hf:(T.card:O) ^ (r-2)*(T.card:O) ^ 2=(T.card:O) ^ r:=by
    rw [<- pow_add,Nat.sub_add_cancel hr2]
   calc (T.card:O) ^ (r-2)*_ <= (T.card:O) ^ (r-2)*((D ^ 7+21*η)*(T.card:O) ^ 3):=mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((T.card:O) ^ (r-2)*(T.card:O) ^ 2)*((D ^ 7+21*η)*(T.card:O)):=by ring
    _ = (T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O)):=by rw [hf]
  have hq:(∑ i:Fin r,∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u) ^ 2)<= (r:O)*((T.card:O) ^ r*((D ^ 4+12*η)*(T.card:O))):=by
   calc _ <= ∑ _i:Fin r,((T.card:O) ^ r*((D ^ 4+12*η)*(T.card:O))):=sum_le_sum fun i _=>hn i
    _ = _:=by simp
  have hr:(∑ i:Fin r,∑ j:Fin r,if i≠j then
     ∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u) else 0) ≤
    (r:O) ^ 2*((T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O))):=by
   have hpt:∀ i j:Fin r,(if i≠j then ∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(g (samp i) u*g (samp j) u) else 0)<= (T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O)):=by
    intro i j;by_cases hij:i≠j
    . rw [if_pos hij];exact hp i j hij
    . rw [if_neg hij];positivity
   calc _ <= ∑ _i:Fin r,∑ _j:Fin r,((T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O))):=sum_le_sum fun i _=>sum_le_sum fun j _=>hpt i j
    _ = _:=by simp [sq,mul_assoc]
  have hs:(r:O)*(D ^ 4+12*η)+(r:O) ^ 2*(D ^ 7+21*η)<= 4*(r:O)*D ^ 4:=by
   have ht:(r:O) ^ 2*D ^ 7=((r:O)*D ^ 3)*((r:O)*D ^ 4):=by ring
   have h1:(r:O) ^ 2*D ^ 7<= 2*((r:O)*D ^ 4):=by
    rw [ht];exact mul_le_mul_of_nonneg_right hr_hi (by positivity)
   have hu:(1:O)<= (r:O):=Nat.one_le_cast.mpr hr_pos
   have h2:12*(r:O)*η+21*(r:O) ^ 2*η<= (r:O)*D ^ 4:=by
    have hv:(r:O)<= (r:O) ^ 2:=by nlinarith
    have h12:12*(r:O)*η<= 12*(r:O) ^ 2*η:=by
     have:=mul_le_mul_of_nonneg_right hv hη;linarith
    have h33:12*(r:O)*η+21*(r:O) ^ 2*η<= 33*(r:O) ^ 2*η:=by linarith
    have h3:33*(r:O) ^ 2*η<= 33*(r:O) ^ 2*(D ^ 7/100):=mul_le_mul_of_nonneg_left hη_small (by positivity)
    have h4:33*(r:O) ^ 2*(D ^ 7/100)=(33/100:O)*((r:O) ^ 2*D ^ 7):=by ring
    have h5:0<= (r:O)*D ^ 4:=by positivity
    linarith
   linarith
  have hw:(r:O)*((T.card:O) ^ r*((D ^ 4+12*η)*(T.card:O)))+(r:O) ^ 2*((T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O)))<= (T.card:O) ^ r*(4*(r:O)*D ^ 4*(T.card:O)):=by
   have hx:(r:O)*((T.card:O) ^ r*((D ^ 4+12*η)*(T.card:O)))+(r:O) ^ 2*((T.card:O) ^ r*((D ^ 7+21*η)*(T.card:O)))=((T.card:O) ^ r*(T.card:O))*((r:O)*(D ^ 4+12*η)+(r:O) ^ 2*(D ^ 7+21*η)):=by ring
   have hy:(T.card:O) ^ r*(4*(r:O)*D ^ 4*(T.card:O))=((T.card:O) ^ r*(T.card:O))*(4*(r:O)*D ^ 4):=by ring
   rw [hx,hy]
   exact mul_le_mul_of_nonneg_left hs (by positivity)
  linarith
 let Ψ : (Fin r->Fin n × Fin n × Fin n)->O:=fun samp=>(∑ u∈T,f u.1 u.2.1 u.2.2*∑ i:Fin r,g (samp i) u) -
  (δ ^ 8/8)*∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2
 have hsum_Ψ : (T.card:O) ^ r*((δ ^ 8/2)*D*(T.card:O))< ∑ samp∈P,Ψ samp:=by
  have hz:∑ samp∈P,Ψ samp=(∑ samp∈P,∑ u∈T,f u.1 u.2.1 u.2.2*∑ i:Fin r,g (samp i) u) -
    (δ ^ 8/8)*∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2:=by
   simp only [Ψ,sum_sub_distrib,<- mul_sum]
  rw [hz]
  have hA:(δ ^ 8/8)*(∑ samp∈P,∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(∑ i:Fin r,g (samp i) u) ^ 2)<= (T.card:O) ^ r*((δ ^ 8/2)*(r:O)*D ^ 4*(T.card:O)):=by
   calc _ <= (δ ^ 8/8)*((T.card:O) ^ r*(4*(r:O)*D ^ 4*(T.card:O))):=mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (T.card:O) ^ r*((δ ^ 8/2)*(r:O)*D ^ 4*(T.card:O)):=by ring
  have hrD:(δ ^ 8/2)*D<= (δ ^ 8/2)*(r:O)*D ^ 4:=by
   have:(δ ^ 8/2)*(r:O)*D ^ 4=((δ ^ 8/2)*D)*((r:O)*D ^ 3):=by ring
   rw [this];exact le_mul_of_one_le_right (by positivity) hr_lo
  have h1:(T.card:O) ^ r*((δ ^ 8/2)*D*(T.card:O))<= (T.card:O) ^ r*((δ ^ 8/2)*(r:O)*D ^ 4*(T.card:O)):=by
   have:(δ ^ 8/2)*D*(T.card:O)<= (δ ^ 8/2)*(r:O)*D ^ 4*(T.card:O):=mul_le_mul_of_nonneg_right hrD h8.le
   exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2:(T.card:O) ^ r*((r:O)*δ ^ 8*D ^ 4*(T.card:O)) -
    (T.card:O) ^ r*((δ ^ 8/2)*(r:O)*D ^ 4*(T.card:O)) =
    (T.card:O) ^ r*((δ ^ 8/2)*(r:O)*D ^ 4*(T.card:O)):=by ring
  linarith
 by_contra hnone
 push Not at hnone
 have hB:∑ samp∈P,Ψ samp< (P.card:O)*((δ ^ 8/2)*D*(T.card:O)):=by
  calc
   ∑ samp∈P,Ψ samp
    < ∑ _samp∈P,((δ ^ 8/2)*D*(T.card:O)):=sum_lt_sum_of_nonempty h6 fun samp hsamp=>by
      have:=hnone samp (Fintype.mem_piFinset.mp hsamp)
      rw [<- h7] at this;exact this
   _ = (P.card:O)*((δ ^ 8/2)*D*(T.card:O)):=by simp
 rw [h9] at hB
 linarith
lemma jd {n t t' : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (χ':Fin n->Fin n->Fin t') (proj:Fin t'->Fin t) (hproj:∀ x y,proj (χ' x y)=χ x y) (a b c:Fin t) (X Y Z:Finset (Fin n)):zf χ a b c X Y Z*(zh H χ a b c X Y Z) ^ 2<= ∑ a'∈univ.filter (fun u:Fin t'=>proj u=a),∑ b'∈univ.filter (fun v:Fin t'=>proj v=b),∑ c'∈univ.filter (fun w:Fin t'=>proj w=c),zf χ' a' b' c' X Y Z*(zh H χ' a' b' c' X Y Z) ^ 2:=by
 let Ia:=univ.filter (fun u:Fin t'=>proj u=a)
 let Ib:=univ.filter (fun v:Fin t'=>proj v=b)
 let Ic:=univ.filter (fun w:Fin t'=>proj w=c)
 have h3:∀ (c0:Fin t) (x y:Fin n),∑ u∈univ.filter (fun u:Fin t'=>proj u=c0),x9 χ' u x y=x9 χ c0 x y:=by
  intro c0 x y
  unfold x9
  by_cases h : χ x y=c0
  .
   rw [if_pos h]
   have h4 : χ' x y∈univ.filter (fun u:Fin t'=>proj u=c0):=mem_filter.mpr ⟨mem_univ _,(hproj x y).trans h⟩
   rw [sum_ite_eq,if_pos h4]
  .
   rw [if_neg h]
   refine sum_eq_zero fun u hu=>if_neg fun heq=>h ?_
   rw [<- hproj x y,heq];exact (mem_filter.mp hu).2
 have h5:∀ x y z:Fin n,∑ p∈Ia ×ˢ (Ib ×ˢ Ic),ze χ' p.1 p.2.1 p.2.2 x y z=ze χ a b c x y z:=by
  intro x y z
  rw [sum_product]
  simp_rw [sum_product]
  unfold ze
  have h1:∀ u v,(∑ w∈Ic,x9 χ' u x y*x9 χ' v y z*x9 χ' w x z)=x9 χ' u x y*x9 χ' v y z*x9 χ c x z:=fun u v=>by
   rw [<- mul_sum,h3]
  simp_rw [h1]
  have h2:∀ u,(∑ v∈Ib,x9 χ' u x y*x9 χ' v y z*x9 χ c x z)=x9 χ' u x y*x9 χ b y z*x9 χ c x z:=fun u=>by
   calc _ = ∑ v∈Ib,(x9 χ' u x y*x9 χ c x z)*x9 χ' v y z:=sum_congr rfl fun v _=>by ring
    _ = (x9 χ' u x y*x9 χ c x z)*∑ v∈Ib,x9 χ' v y z:=(mul_sum _ _ _).symm
    _ = x9 χ' u x y*x9 χ b y z*x9 χ c x z:=by rw [h3];ring
  simp_rw [h2]
  calc
   _ = (∑ u∈Ia,x9 χ' u x y)*(x9 χ b y z*x9 χ c x z):=by
     rw [sum_mul];exact sum_congr rfl fun u _=>by ring
   _ = _:=by rw [h3];ring
 have h6:zf χ a b c X Y Z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),zf χ' p.1 p.2.1 p.2.2 X Y Z:=by
  unfold zf
  simp_rw [<- h5]
  have h1:∀ x∈X,∀ y∈Y,∑ z∈Z,∑ p∈Ia ×ˢ (Ib ×ˢ Ic),ze χ' p.1 p.2.1 p.2.2 x y z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),∑ z∈Z,ze χ' p.1 p.2.1 p.2.2 x y z:=fun _ _ _ _=>sum_comm
  have h2:∀ x∈X,∑ y∈Y,∑ z∈Z,∑ p∈Ia ×ˢ (Ib ×ˢ Ic),ze χ' p.1 p.2.1 p.2.2 x y z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),∑ y∈Y,∑ z∈Z,ze χ' p.1 p.2.1 p.2.2 x y z:=fun x hx=>by
   rw [sum_congr rfl (h1 x hx)];exact sum_comm
  rw [sum_congr rfl h2];exact sum_comm
 have h7:zg H χ a b c X Y Z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),zg H χ' p.1 p.2.1 p.2.2 X Y Z:=by
  unfold zg
  have hpt:∀ x y z,zd H x y z*ze χ a b c x y z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),zd H x y z*ze χ' p.1 p.2.1 p.2.2 x y z:=fun x y z=>by rw [<- h5,mul_sum]
  simp_rw [hpt]
  have h1:∀ x∈X,∀ y∈Y,∑ z∈Z,∑ p∈Ia ×ˢ (Ib ×ˢ Ic),zd H x y z*ze χ' p.1 p.2.1 p.2.2 x y z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),∑ z∈Z,zd H x y z*ze χ' p.1 p.2.1 p.2.2 x y z:=fun _ _ _ _=>sum_comm
  have h2:∀ x∈X,∑ y∈Y,∑ z∈Z,∑ p∈Ia ×ˢ (Ib ×ˢ Ic),zd H x y z*ze χ' p.1 p.2.1 p.2.2 x y z=∑ p∈Ia ×ˢ (Ib ×ˢ Ic),∑ y∈Y,∑ z∈Z,zd H x y z*ze χ' p.1 p.2.1 p.2.2 x y z:=fun x hx=>by
   rw [sum_congr rfl (h1 x hx)];exact sum_comm
  rw [sum_congr rfl h2];exact sum_comm
 rw [zE,h6,h7]
 have h8:=zI (Ia ×ˢ (Ib ×ˢ Ic))
  (fun p=>zg H χ' p.1 p.2.1 p.2.2 X Y Z)
  (fun p=>zf χ' p.1 p.2.1 p.2.2 X Y Z)
  (fun p _=>zz _ _ _ _ _ _ _)
  (fun p _ h0=>le_antisymm (h0 ▸ zB _ _ _ _ _ _ _ _)
   (zA _ _ _ _ _ _ _ _))
 refine h8.trans (le_of_eq ?_)
 rw [sum_product]
 refine sum_congr rfl fun a' _=>?_
 rw [sum_product]
 exact sum_congr rfl fun b' _=>sum_congr rfl fun c' _=>(zE H χ' a' b' c' X Y Z).symm
lemma je {n t t' : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (χ':Fin n->Fin n->Fin t') (proj:Fin t'->Fin t) (hproj:∀ x y,proj (χ' x y)=χ x y) (a b c:Fin t) (X Y Z:Finset (Fin n)) (δ : O) (G:Fin n × Fin n × Fin n->O) (hG_const:∀ u1 u2:Fin n × Fin n × Fin n,u1∈X ×ˢ (Y ×ˢ Z)->u2∈X ×ˢ (Y ×ˢ Z)->χ u1.1 u1.2.1=a->χ u1.2.1 u1.2.2=b->χ u1.1 u1.2.2=c->χ' u1.1 u1.2.1=χ' u2.1 u2.2.1->χ' u1.2.1 u1.2.2=χ' u2.2.1 u2.2.2->χ' u1.1 u1.2.2=χ' u2.1 u2.2.2->G u1=G u2) :
  let α:=zh H χ a b c X Y Z
  let f:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α)*ze χ a b c x y z
  zf χ a b c X Y Z*α ^ 2+(δ ^ 8/2)*((∑ u∈X ×ˢ (Y ×ˢ Z),f u.1 u.2.1 u.2.2*G u) -
    (δ ^ 8/8)*∑ u∈X ×ˢ (Y ×ˢ Z),ze χ a b c u.1 u.2.1 u.2.2*(G u) ^ 2) ≤
  ∑ a'∈univ.filter (fun u:Fin t'=>proj u=a),∑ b'∈univ.filter (fun v:Fin t'=>proj v=b),∑ c'∈univ.filter (fun w:Fin t'=>proj w=c),zf χ' a' b' c' X Y Z*(zh H χ' a' b' c' X Y Z) ^ 2:=by
 intro α f
 let T:=X ×ˢ (Y ×ˢ Z)
 let Ia:=univ.filter (fun u:Fin t'=>proj u=a)
 let Ib:=univ.filter (fun v:Fin t'=>proj v=b)
 let Ic:=univ.filter (fun w:Fin t'=>proj w=c)
 let P:=Ia ×ˢ (Ib ×ˢ Ic)
 let c0:O:=δ ^ 8/4
 have h4:∀ (c1:Fin t) (x y:Fin n),∑ u∈univ.filter (fun u:Fin t'=>proj u=c1),x9 χ' u x y=x9 χ c1 x y:=by
  intro c1 x y;unfold x9
  by_cases h : χ x y=c1
  .
   have h5 : χ' x y∈univ.filter (fun u:Fin t'=>proj u=c1):=mem_filter.mpr ⟨mem_univ _,(hproj x y).trans h⟩
   rw [if_pos h,sum_ite_eq,if_pos h5]
  . rw [if_neg h];exact sum_eq_zero fun u hu=>if_neg fun heq=>h (by rw [<- hproj x y,heq];exact (mem_filter.mp hu).2)
 have h6:∀ x y z:Fin n,∑ p∈P,ze χ' p.1 p.2.1 p.2.2 x y z=ze χ a b c x y z:=by
  intro x y z;simp only [P,sum_product];unfold ze
  have h1:∀ u v,(∑ w∈Ic,x9 χ' u x y*x9 χ' v y z*x9 χ' w x z)=x9 χ' u x y*x9 χ' v y z*x9 χ c x z:=fun u v=>by rw [<- mul_sum,h4]
  simp_rw [h1]
  have h2:∀ u,(∑ v∈Ib,x9 χ' u x y*x9 χ' v y z*x9 χ c x z)=x9 χ' u x y*x9 χ b y z*x9 χ c x z:=fun u=>by
   calc _ = ∑ v∈Ib,(x9 χ' u x y*x9 χ c x z)*x9 χ' v y z:=sum_congr rfl fun v _=>by ring
    _ = (x9 χ' u x y*x9 χ c x z)*∑ v∈Ib,x9 χ' v y z:=(mul_sum _ _ _).symm
    _ = _:=by rw [h4];ring
  simp_rw [h2]
  calc
   _ = (∑ u∈Ia,x9 χ' u x y)*(x9 χ b y z*x9 χ c x z):=by
     rw [sum_mul];exact sum_congr rfl fun u _=>by ring
   _ = _:=by rw [h4];ring
 have h7:0<= ∑ p∈P,∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0*G u) ^ 2:=sum_nonneg fun p _=>sum_nonneg fun u _=>mul_nonneg (zv _ _ _ _ _ _ _) (sq_nonneg _)
 have h8:∀ p:Fin t' × Fin t' × Fin t',∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2=zf χ' p.1 p.2.1 p.2.2 X Y Z:=by
  intro p;simp only [T,sum_product];rfl
 have h9:∀ p:Fin t' × Fin t' × Fin t',∑ u∈T,zd H u.1 u.2.1 u.2.2*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2=zg H χ' p.1 p.2.1 p.2.2 X Y Z:=by
  intro p;simp only [T,sum_product];rfl
 have hd:∀ p:Fin t' × Fin t' × Fin t',zf χ' p.1 p.2.1 p.2.2 X Y Z*zh H χ' p.1 p.2.1 p.2.2 X Y Z=zg H χ' p.1 p.2.1 p.2.2 X Y Z:=by
  intro p;unfold zh
  by_cases h0:zf χ' p.1 p.2.1 p.2.2 X Y Z=0
  .
   rw [h0,zero_mul]
   exact (le_antisymm (h0 ▸ zB _ _ _ _ _ _ _ _) (zA _ _ _ _ _ _ _ _)).symm
  . exact mul_div_cancel₀ _ h0
 have he:∀ p∈P,∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α)*G u=∑ u∈T,(zd H u.1 u.2.1 u.2.2 - α)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*G u:=by
  intro p hp
  simp only [P,Ia,Ib,Ic,mem_product,mem_filter,mem_univ,true_and] at hp
  by_cases hex:∃ u0∈T,ze χ' p.1 p.2.1 p.2.2 u0.1 u0.2.1 u0.2.2≠0
  .
   obtain ⟨u0,hu0,hne0⟩:=hex
   have hf:∀ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2≠0->G u=G u0:=by
    intro u hu hne
    have hg:∀ v:Fin n × Fin n × Fin n,ze χ' p.1 p.2.1 p.2.2 v.1 v.2.1 v.2.2≠0->χ' v.1 v.2.1=p.1/\χ' v.2.1 v.2.2=p.2.1/\χ' v.1 v.2.2=p.2.2:=by
     intro v hv;unfold ze x9 at hv
     refine ⟨?_,?_,?_⟩
     . by_contra h1;exact hv (by simp [h1])
     . by_contra h2;exact hv (by simp [h2])
     . by_contra h3;exact hv (by simp [h3])
    have hc1:=hg u hne;have hc0:=hg u0 hne0
    have ha : χ u.1 u.2.1=a:=by rw [<- hproj,hc1.1,hp.1]
    have hb : χ u.2.1 u.2.2=b:=by rw [<- hproj,hc1.2.1,hp.2.1]
    have hc : χ u.1 u.2.2=c:=by rw [<- hproj,hc1.2.2,hp.2.2]
    exact hG_const u u0 hu hu0 ha hb hc (hc1.1.trans hc0.1.symm) (hc1.2.1.trans hc0.2.1.symm) (hc1.2.2.trans hc0.2.2.symm)
   have hL:(∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α)*G u)=G u0*((zh H χ' p.1 p.2.1 p.2.2 X Y Z - α)*zf χ' p.1 p.2.1 p.2.2 X Y Z):=by
    have h1:∀ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α)*G u=(G u0*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α))*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2:=by
     intro u hu
     by_cases h0:ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2=0
     . simp [h0]
     . rw [hf u hu h0];ring
    rw [sum_congr rfl h1,<- mul_sum,h8];ring
   have hR:(∑ u∈T,(zd H u.1 u.2.1 u.2.2 - α)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*G u)=G u0*(zg H χ' p.1 p.2.1 p.2.2 X Y Z - α*zf χ' p.1 p.2.1 p.2.2 X Y Z):=by
    have h1:∀ u∈T,(zd H u.1 u.2.1 u.2.2 - α)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*G u=G u0*(zd H u.1 u.2.1 u.2.2*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 -
       α*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2):=by
     intro u hu
     by_cases h0:ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2=0
     . simp [h0]
     . rw [hf u hu h0];ring
    rw [sum_congr rfl h1,<- mul_sum,sum_sub_distrib,<- mul_sum,h9,h8]
   rw [hL,hR,sub_mul,mul_comm (zh _ _ _ _ _ _ _ _),hd]
  .
   push Not at hex
   rw [sum_eq_zero (fun u hu=>by simp [hex u hu]),sum_eq_zero (fun u hu=>by simp [hex u hu])]
 have hh:(∑ p∈P,∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0*G u) ^ 2)=((∑ p∈P,zf χ' p.1 p.2.1 p.2.2 X Y Z*(zh H χ' p.1 p.2.1 p.2.2 X Y Z) ^ 2) -
    zf χ a b c X Y Z*α ^ 2) -
   2*c0*(∑ u∈T,f u.1 u.2.1 u.2.2*G u) +
   c0 ^ 2*(∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(G u) ^ 2):=by
  have hpt:∀ p∈P,∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0*G u) ^ 2=(zf χ' p.1 p.2.1 p.2.2 X Y Z*(zh H χ' p.1 p.2.1 p.2.2 X Y Z) ^ 2 -
     2*α*zg H χ' p.1 p.2.1 p.2.2 X Y Z+α ^ 2*zf χ' p.1 p.2.1 p.2.2 X Y Z) -
    2*c0*(∑ u∈T,(zd H u.1 u.2.1 u.2.2 - α)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*G u) +
    c0 ^ 2*(∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(G u) ^ 2):=by
   intro p hp
   have hi:∀ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0*G u) ^ 2=((zh H χ' p.1 p.2.1 p.2.2 X Y Z - α) ^ 2*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2) -
     (2*c0)*(ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(zh H χ' p.1 p.2.1 p.2.2 X Y Z - α)*G u) +
     c0 ^ 2*(ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(G u) ^ 2):=fun u _=>by ring
   rw [sum_congr rfl hi,sum_add_distrib,sum_sub_distrib,<- mul_sum,<- mul_sum,<- mul_sum,h8,he p hp]
   congr 1;congr 1
   have hcv:=hd p
   linear_combination -2*α*hcv
  rw [sum_congr rfl hpt,sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,<- mul_sum,<- mul_sum,<- mul_sum,<- mul_sum]
  have hj:∑ p∈P,zf χ' p.1 p.2.1 p.2.2 X Y Z=zf χ a b c X Y Z:=by
   simp_rw [<- h8];rw [sum_comm];simp_rw [h6]
   simp only [T,sum_product];rfl
  have hk:∑ p∈P,zg H χ' p.1 p.2.1 p.2.2 X Y Z=zg H χ a b c X Y Z:=by
   simp_rw [<- h9];rw [sum_comm]
   have h1:∀ u∈T,∑ p∈P,zd H u.1 u.2.1 u.2.2*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2=zd H u.1 u.2.1 u.2.2*ze χ a b c u.1 u.2.1 u.2.2:=fun u _=>by rw [<- mul_sum,h6]
   rw [sum_congr rfl h1];simp only [T,sum_product];rfl
  have hl:(∑ p∈P,∑ u∈T,(zd H u.1 u.2.1 u.2.2 - α)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*G u)=∑ u∈T,f u.1 u.2.1 u.2.2*G u:=by
   rw [sum_comm]
   refine sum_congr rfl fun u _=>?_
   have h1:∀ p∈P,(zd H u.1 u.2.1 u.2.2 - α)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*G u=((zd H u.1 u.2.1 u.2.2 - α)*G u)*ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2:=fun _ _=>by ring
   rw [sum_congr rfl h1,<- mul_sum,h6];dsimp only [f];ring
  have hm:(∑ p∈P,∑ u∈T,ze χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2*(G u) ^ 2)=∑ u∈T,ze χ a b c u.1 u.2.1 u.2.2*(G u) ^ 2:=by
   rw [sum_comm]
   refine sum_congr rfl fun u _=>by rw [<- sum_mul,h6]
  have hn:zf χ a b c X Y Z*α=zg H χ a b c X Y Z:=by
   unfold α zh
   by_cases h0:zf χ a b c X Y Z=0
   .
    rw [h0,zero_mul]
    exact (le_antisymm (h0 ▸ zB _ _ _ _ _ _ _ _) (zA _ _ _ _ _ _ _ _)).symm
   . exact mul_div_cancel₀ _ h0
  rw [hj,hk,hl,hm]
  linear_combination 2*α*hn
 rw [hh] at h7
 have ho:(∑ p∈P,zf χ' p.1 p.2.1 p.2.2 X Y Z*(zh H χ' p.1 p.2.1 p.2.2 X Y Z) ^ 2)=∑ a'∈Ia,∑ b'∈Ib,∑ c'∈Ic,zf χ' a' b' c' X Y Z*(zh H χ' a' b' c' X Y Z) ^ 2:=by
  simp only [P,sum_product]
 rw [<- ho]
 have hq:2*c0=δ ^ 8/2/\c0 ^ 2=(δ ^ 8/2)*(δ ^ 8/8):=by
  dsimp only [c0];constructor <;> ring
 rw [hq.1,hq.2] at h7
 linarith
noncomputable def jf {n M t : ℕ} (H:Edges n) (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (δ η : O):O:=by
  classical
  exact ∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\zj H χ a b c (V i) (V j) (V k) δ)
      then zf χ a b c (V i) (V j) (V k) else 0
    else 0
noncomputable def jg {n M t : ℕ} (H:Edges n) (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (δ γ3 η : O):O:=by
  classical
  exact ∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\γ3/(20*(t:O))<= za χ a (V i) (V j)/\γ3/(20*(t:O))<= za χ b (V j) (V k)/\γ3/(20*(t:O))<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
      then zf χ a b c (V i) (V j) (V k) else 0
    else 0
lemma jh {n q t : ℕ} (χ : Fin n->Fin n->Fin t) (X Y Z:Finset (Fin n)) (hX:X.card=q) (hY:Y.card=q) (hZ:Z.card=q) (d_cut:O) (hd:0<= d_cut):((∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ a X Y< d_cut then zf χ a b c X Y Z else 0)<= (t:O)*d_cut*(q:O) ^ 3)/\((∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ b Y Z< d_cut then zf χ a b c X Y Z else 0)<= (t:O)*d_cut*(q:O) ^ 3)/\((∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ c X Z< d_cut then zf χ a b c X Y Z else 0)<= (t:O)*d_cut*(q:O) ^ 3):=by
 classical
 have h0:∀ (A B C:Finset (Fin n)),A.card=q->B.card=q->C.card=q->(∑ a:Fin t,if za χ a A B< d_cut then ∑ x∈A,∑ y∈B,∑ _z∈C,x9 χ a x y else 0)<= (t:O)*d_cut*(q:O) ^ 3:=by
  intro A B C hA hB hC
  have h3:∀ a:Fin t,(if za χ a A B< d_cut then
    ∑ x∈A,∑ y∈B,∑ _z∈C,x9 χ a x y else 0)<= d_cut*(q:O) ^ 3:=by
   intro a;split_ifs with hlt
   .
    simp only [sum_const,nsmul_eq_mul,hC]
    have heq:(∑ x∈A,∑ y∈B,(q:O)*x9 χ a x y)=(q:O)*∑ x∈A,∑ y∈B,x9 χ a x y:=by
     rw [mul_sum];exact sum_congr rfl fun _ _=>(mul_sum _ _ _).symm
    rw [heq]
    by_cases hq0:q=0
    . subst hq0;simp
    .
     have h4:(0:O)< (q:O):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
     have hle:∑ x∈A,∑ y∈B,x9 χ a x y<= d_cut*((q:O)*(q:O)):=by
      unfold za at hlt;rw [hA,hB] at hlt;exact ((div_lt_iff₀ (by positivity)).mp hlt).le
     nlinarith
   . positivity
  calc _ <= ∑ _a:Fin t,(d_cut*(q:O) ^ 3):=sum_le_sum fun a _=>h3 a
   _ = (t:O)*d_cut*(q:O) ^ 3:=by simp [mul_assoc]
 refine ⟨?_,?_,?_⟩
 .
  have heq:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ a X Y< d_cut then zf χ a b c X Y Z else 0)=∑ a:Fin t,if za χ a X Y< d_cut then ∑ x∈X,∑ y∈Y,∑ _z∈Z,x9 χ a x y else 0:=by
   refine sum_congr rfl fun a _=>?_;split_ifs
   .
    unfold zf ze
    have h1:∀ b:Fin t,(∑ c:Fin t,∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z*x9 χ c x z)=∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z:=by
     intro b;rw [sum_comm];refine sum_congr rfl fun x _=>?_
     rw [sum_comm];refine sum_congr rfl fun y _=>?_
     rw [sum_comm];refine sum_congr rfl fun z _=>by rw [<- mul_sum,zp,mul_one]
    simp_rw [h1];rw [sum_comm];refine sum_congr rfl fun x _=>?_
    rw [sum_comm];refine sum_congr rfl fun y _=>?_
    rw [sum_comm];refine sum_congr rfl fun z _=>by rw [<- mul_sum,zp,mul_one]
   . simp
  rw [heq];exact h0 X Y Z hX hY hZ
 .
  have heq:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ b Y Z< d_cut then zf χ a b c X Y Z else 0)=∑ b:Fin t,if za χ b Y Z< d_cut then ∑ y∈Y,∑ z∈Z,∑ _x∈X,x9 χ b y z else 0:=by
   rw [sum_comm];refine sum_congr rfl fun b _=>?_;split_ifs
   .
    unfold zf ze
    have h1:∀ a:Fin t,(∑ c:Fin t,∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z*x9 χ c x z)=∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z:=by
     intro a;rw [sum_comm];refine sum_congr rfl fun x _=>?_
     rw [sum_comm];refine sum_congr rfl fun y _=>?_
     rw [sum_comm];refine sum_congr rfl fun z _=>by rw [<- mul_sum,zp,mul_one]
    simp_rw [h1];rw [sum_comm]
    have h2:∀ x∈X,(∑ a:Fin t,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z)=∑ y∈Y,∑ z∈Z,x9 χ b y z:=fun _ _=>by
     rw [sum_comm];refine sum_congr rfl fun y _=>?_
     rw [sum_comm];refine sum_congr rfl fun z _=>by rw [<- sum_mul,zp,one_mul]
    rw [sum_congr rfl h2,sum_comm];exact sum_congr rfl fun _ _=>sum_comm
   . simp
  rw [heq];exact h0 Y Z X hY hZ hX
 .
  have heq:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ c X Z< d_cut then zf χ a b c X Y Z else 0)=∑ c:Fin t,if za χ c X Z< d_cut then ∑ x∈X,∑ z∈Z,∑ _y∈Y,x9 χ c x z else 0:=by
   have hsw:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ c X Z< d_cut then zf χ a b c X Y Z else 0)=∑ c:Fin t,∑ a:Fin t,∑ b:Fin t,if za χ c X Z< d_cut then zf χ a b c X Y Z else 0:=by
    have h1:∀ a:Fin t,(∑ b:Fin t,∑ c:Fin t,if za χ c X Z< d_cut then zf χ a b c X Y Z else 0)=∑ c:Fin t,∑ b:Fin t,if za χ c X Z< d_cut then zf χ a b c X Y Z else 0:=fun _=>sum_comm
    simp_rw [h1];exact sum_comm
   rw [hsw];refine sum_congr rfl fun c _=>?_;split_ifs
   .
    unfold zf ze
    have h1:∀ a:Fin t,(∑ b:Fin t,∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ b y z*x9 χ c x z)=∑ x∈X,∑ y∈Y,∑ z∈Z,x9 χ a x y*x9 χ c x z:=by
     intro a;rw [sum_comm];refine sum_congr rfl fun x _=>?_
     rw [sum_comm];refine sum_congr rfl fun y _=>?_
     rw [sum_comm];refine sum_congr rfl fun z _=>by
      have hrw:∀ b:Fin t,x9 χ a x y*x9 χ b y z*x9 χ c x z=(x9 χ a x y*x9 χ c x z)*x9 χ b y z:=fun _=>by ring
      simp_rw [hrw,<- mul_sum,zp,mul_one]
    simp_rw [h1];rw [sum_comm];refine sum_congr rfl fun x _=>?_
    rw [sum_comm]
    have h2:∀ y∈Y,(∑ a:Fin t,∑ z∈Z,x9 χ a x y*x9 χ c x z)=∑ z∈Z,x9 χ c x z:=fun _ _=>by
     rw [sum_comm];refine sum_congr rfl fun z _=>by rw [<- sum_mul,zp,one_mul]
    rw [sum_congr rfl h2,sum_comm]
   . simp
  rw [heq];exact h0 X Z Y hX hZ hY
lemma ji {n M q t : ℕ} (ht:0< t) (H:Edges n) (V:Fin M->Finset (Fin n)) (hVcard:∀ i,(V i).card=q) (χ : Fin n->Fin n->Fin t) (δ γ3 η : O) (hγ3:0< γ3) (hirr2:(zm V χ η : O)< (γ3/20)*(M:O) ^ 2) (hbad3 : γ3*((M:O)*(q:O)) ^ 3<= jf H V χ δ η):(7/10:O)*γ3*((M:O)*(q:O)) ^ 3<= jg H V χ δ γ3 η:=by
 classical
 let h0:=γ3/(20*(t:O))
 let h5:Fin M->Fin M->Prop:=fun i j=>i≠j/\∃ a:Fin t,¬ zc χ a (V i) (V j) η
 have h6:(∑ i:Fin M,∑ j:Fin M,if h5 i j then (1:O) else 0)=(zm V χ η : O):=by
  unfold zm;rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by simp only [h5];split_ifs <;> simp
 have hA:(∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
    if h5 i j\/h5 j k\/h5 i k then (q:O) ^ 3 else 0
   else 0)<= (3/20:O)*γ3*((M:O)*(q:O)) ^ 3:=by
  have hpt:∀ i j k:Fin M,(if i≠j/\j≠k/\i≠k then if h5 i j\/h5 j k\/h5 i k then (q:O) ^ 3 else 0 else 0)<= ((if h5 i j then (1:O) else 0)+(if h5 j k then 1 else 0)+(if h5 i k then 1 else 0))*(q:O) ^ 3:=by
   intro i j k;have hq3:0<= (q:O) ^ 3:=by positivity
   by_cases h1:i≠j/\j≠k/\i≠k
   .
    rw [if_pos h1]
    by_cases h2:h5 i j
    .
     rw [if_pos (Or.inl h2),if_pos h2]
     have:0<= (if h5 j k then (1:O) else 0)+(if h5 i k then 1 else 0):=by split_ifs <;> norm_num
     nlinarith
    .
     by_cases h3:h5 j k
     .
      rw [if_pos (Or.inr (Or.inl h3)),if_neg h2,if_pos h3]
      have:0<= (if h5 i k then (1:O) else 0):=by split_ifs <;> norm_num
      nlinarith
     .
      by_cases h4:h5 i k
      . rw [if_pos (Or.inr (Or.inr h4)),if_neg h2,if_neg h3,if_pos h4];linarith
      . rw [if_neg (by tauto),if_neg h2,if_neg h3,if_neg h4];norm_num
   .
    rw [if_neg h1]
    have:0<= (if h5 i j then (1:O) else 0)+(if h5 j k then 1 else 0)+(if h5 i k then 1 else 0):=by
     split_ifs <;> norm_num
    nlinarith
  have h1:=sum_le_sum (s:=(univ:Finset (Fin M))) fun i _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun j _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun k _=>hpt i j k
  have hs1:(∑ i:Fin M,∑ j:Fin M,∑ _k:Fin M,if h5 i j then (1:O) else 0)=(M:O)*(zm V χ η : O):=by
   simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,<- mul_sum,h6]
  have hs2:(∑ _i:Fin M,∑ j:Fin M,∑ k:Fin M,if h5 j k then (1:O) else 0)=(M:O)*(zm V χ η : O):=by
   simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h6]
  have hs3:(∑ i:Fin M,∑ _j:Fin M,∑ k:Fin M,if h5 i k then (1:O) else 0)=(M:O)*(zm V χ η : O):=by
   have h7:(∑ i:Fin M,∑ _j:Fin M,∑ k:Fin M,if h5 i k then (1:O) else 0)=∑ _j:Fin M,∑ i:Fin M,∑ k:Fin M,if h5 i k then (1:O) else 0:=sum_comm
   rw [h7];simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h6]
  have h8:(∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,((if h5 i j then (1:O) else 0)+(if h5 j k then 1 else 0)+(if h5 i k then 1 else 0))*(q:O) ^ 3)=3*(M:O)*(zm V χ η : O)*(q:O) ^ 3:=by
   simp_rw [<- sum_mul,sum_add_distrib];rw [hs1,hs2,hs3];ring
  rw [h8] at h1
  have h9:3*(M:O)*(zm V χ η : O)*(q:O) ^ 3<= 3*(M:O)*((γ3/20)*(M:O) ^ 2)*(q:O) ^ 3:=by
   have hnn:0<= 3*(M:O)*(q:O) ^ 3:=by positivity
   calc _ = (3*(M:O)*(q:O) ^ 3)*(zm V χ η : O):=by ring
    _ <= (3*(M:O)*(q:O) ^ 3)*((γ3/20)*(M:O) ^ 2):=mul_le_mul_of_nonneg_left hirr2.le hnn
    _ = _:=by ring
  have heq:3*(M:O)*((γ3/20)*(M:O) ^ 2)*(q:O) ^ 3=(3/20:O)*γ3*((M:O)*(q:O)) ^ 3:=by ring
  linarith
 have ha:∀ i j k:Fin M,(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if za χ a (V i) (V j)< h0\/za χ b (V j) (V k)< h0\/za χ c (V i) (V k)< h0
    then zf χ a b c (V i) (V j) (V k) else 0)<= (3/20:O)*γ3*(q:O) ^ 3:=by
  intro i j k
  have hpt:∀ a b c:Fin t,(if za χ a (V i) (V j)< h0\/za χ b (V j) (V k)< h0\/za χ c (V i) (V k)< h0
     then zf χ a b c (V i) (V j) (V k) else 0) ≤
    (if za χ a (V i) (V j)< h0 then zf χ a b c (V i) (V j) (V k) else 0) +
    (if za χ b (V j) (V k)< h0 then zf χ a b c (V i) (V j) (V k) else 0) +
    (if za χ c (V i) (V k)< h0 then zf χ a b c (V i) (V j) (V k) else 0):=by
   intro a b c;have hn:=zz χ a b c (V i) (V j) (V k);split_ifs <;> first | tauto | linarith
  have h1:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hpt a b c
  have hb:(0:O)< (t:O):=Nat.cast_pos.mpr ht
  have htd:(t:O)*h0*(q:O) ^ 3=(γ3/20)*(q:O) ^ 3:=by
   dsimp only [h0];field_simp [hb.ne']
  obtain ⟨hL1,hL2,hL3⟩:=jh χ (V i) (V j) (V k) (hVcard i) (hVcard j) (hVcard k) h0 (by dsimp only [h0];positivity)
  rw [htd] at hL1 hL2 hL3
  simp only [sum_add_distrib] at h1
  linarith
 have hc:∀ i j k:Fin M,i≠j/\j≠k/\i≠k->(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\zj H χ a b c (V i) (V j) (V k) δ)
    then zf χ a b c (V i) (V j) (V k) else 0) ≤
   (if h5 i j\/h5 j k\/h5 i k then (q:O) ^ 3 else 0) +
   (3/20:O)*γ3*(q:O) ^ 3 +
   (∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\h0<= za χ a (V i) (V j)/\h0<= za χ b (V j) (V k)/\h0<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
    then zf χ a b c (V i) (V j) (V k) else 0):=by
  intro i j k hijk
  by_cases hbp:h5 i j\/h5 j k\/h5 i k
  .
   rw [if_pos hbp]
   have hd:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\zj H χ a b c (V i) (V j) (V k) δ)
     then zf χ a b c (V i) (V j) (V k) else 0)<= (q:O) ^ 3:=by
    calc
     _ <= ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k):=sum_le_sum fun a _=>sum_le_sum fun b _=>sum_le_sum fun c _=>by
        split_ifs <;> first | exact le_rfl | exact zz _ _ _ _ _ _ _
     _ = (q:O) ^ 3:=by rw [zF,hVcard i,hVcard j,hVcard k];ring
   have he:0<= (3/20:O)*γ3*(q:O) ^ 3:=by positivity
   have hf:0<= ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\h0<= za χ a (V i) (V j)/\h0<= za χ b (V j) (V k)/\h0<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
     then zf χ a b c (V i) (V j) (V k) else 0 :=
    sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
     split_ifs;exact zz _ _ _ _ _ _ _;exact le_rfl
   linarith
  .
   rw [if_neg hbp,zero_add]
   have hg:∀ a b c:Fin t,zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η:=by
    intro a b c;push Not at hbp
    refine ⟨?_,?_,?_⟩
    . by_contra h;exact hbp.1 ⟨hijk.1,a,h⟩
    . by_contra h;exact hbp.2.1 ⟨hijk.2.1,b,h⟩
    . by_contra h;exact hbp.2.2 ⟨hijk.2.2,c,h⟩
   have hpt:∀ a b c:Fin t,(if ¬ (zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\zj H χ a b c (V i) (V j) (V k) δ)
      then zf χ a b c (V i) (V j) (V k) else 0) ≤
     (if za χ a (V i) (V j)< h0\/za χ b (V j) (V k)< h0\/za χ c (V i) (V k)< h0
      then zf χ a b c (V i) (V j) (V k) else 0) +
     (if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\h0<= za χ a (V i) (V j)/\h0<= za χ b (V j) (V k)/\h0<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
      then zf χ a b c (V i) (V j) (V k) else 0):=by
    intro a b c
    have hr:=hg a b c
    have hn:=zz χ a b c (V i) (V j) (V k)
    by_cases h1:h0<= za χ a (V i) (V j)/\h0<= za χ b (V j) (V k)/\h0<= za χ c (V i) (V k)
    .
     by_cases hoct:zj H χ a b c (V i) (V j) (V k) δ
     . simp [hr,hoct];split_ifs <;> linarith
     .
      have hnl : ¬ (za χ a (V i) (V j)< h0\/za χ b (V j) (V k)< h0\/za χ c (V i) (V k)< h0):=by push Not;exact h1
      simp [hr,h1,hoct,hnl]
    .
     have hl:za χ a (V i) (V j)< h0\/za χ b (V j) (V k)< h0\/za χ c (V i) (V k)< h0:=by
      by_contra hnl;push Not at hnl;exact h1 hnl
     split_ifs <;> linarith
   have hh:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hpt a b c
   simp only [sum_add_distrib] at hh
   linarith [ha i j k]
 have hd:=sum_le_sum (s:=(univ:Finset (Fin M))) fun i _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun j _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun k _=>show (if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\zj H χ a b c (V i) (V j) (V k) δ)
      then zf χ a b c (V i) (V j) (V k) else 0 else 0) ≤
     (if i≠j/\j≠k/\i≠k then if h5 i j\/h5 j k\/h5 i k then (q:O) ^ 3 else 0 else 0) +
     (3/20:O)*γ3*(q:O) ^ 3 +
     (if i≠j/\j≠k/\i≠k then
      ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\h0<= za χ a (V i) (V j)/\h0<= za χ b (V j) (V k)/\h0<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
       then zf χ a b c (V i) (V j) (V k) else 0 else 0) by
     by_cases hijk:i≠j/\j≠k/\i≠k
     . rw [if_pos hijk,if_pos hijk,if_pos hijk];exact hc i j k hijk
     . rw [if_neg hijk,if_neg hijk,if_neg hijk];positivity
 simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
 have hB:(M:O)*((M:O)*((M:O)*((3/20:O)*γ3*(q:O) ^ 3)))=(3/20:O)*γ3*((M:O)*(q:O)) ^ 3:=by ring
 unfold jf at hbad3
 unfold jg
 linarith
noncomputable def jj (t : ℕ) (γ3:O) : ℕ:=Nat.ceil (((γ3/(20*(t:O))) ^ 3)⁻¹ ^ 3)+1
noncomputable def jk (M t : ℕ) (γ3:O) : ℕ:=Fintype.card (Fin t × (Fin 6 × Fin M × Fin t × Fin t × Fin (jj t γ3)->(Bool × Bool) × (Bool × Bool)))
lemma jl {M t : ℕ} (ht:0< t) (γ3:O):0< jk M t γ3:=by
 unfold jk
 have:Nonempty (Fin t):=⟨⟨0,ht⟩⟩
 exact Fintype.card_pos
noncomputable def jm {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (x y z:Fin n):Bool × Bool:=by
  classical
  exact (decide (ze χ a b c x y z=1),decide (zd H x y z=1))
lemma jn {n t : ℕ} (H:Edges n) (χ : Fin n->Fin n->Fin t) (a b c:Fin t) (X Y Z:Finset (Fin n)) (x1 y1 z1 x2 y2 z2:Fin n) (heq:jm H χ a b c x1 y1 z1=jm H χ a b c x2 y2 z2):(zd H x1 y1 z1-zh H χ a b c X Y Z)*ze χ a b c x1 y1 z1=(zd H x2 y2 z2-zh H χ a b c X Y Z)*ze χ a b c x2 y2 z2:=by
 classical
 have h0:∀ x y z,ze χ a b c x y z=0\/ze χ a b c x y z=1:=by
  intro x y z;unfold ze x9;split_ifs <;> norm_num
 have h3:∀ x y z,zd H x y z=0\/zd H x y z=1:=by
  intro x y z;unfold zd;split_ifs <;> norm_num
 have h1:=congrArg Prod.fst heq;have h2:=congrArg Prod.snd heq
 simp only [jm,decide_eq_decide] at h1 h2
 have hti:ze χ a b c x1 y1 z1=ze χ a b c x2 y2 z2:=by
  rcases h0 x1 y1 z1 with h | h <;> rcases h0 x2 y2 z2 with h' | h'
  . rw [h,h']
  . exfalso;have:=h1.mpr h';linarith
  . exfalso;have:=h1.mp h;linarith
  . rw [h,h']
 have hhi:zd H x1 y1 z1=zd H x2 y2 z2:=by
  rcases h3 x1 y1 z1 with h | h <;> rcases h3 x2 y2 z2 with h' | h'
  . rw [h,h']
  . exfalso;have:=h2.mpr h';linarith
  . exfalso;have:=h2.mp h;linarith
  . rw [h,h']
 rw [hti,hhi]
lemma jo {n M q t : ℕ} (hM:0< M) (hq:0< q) (ht:0< t) (H:Edges n) (V:Fin M->Finset (Fin n)) (hVcard:∀ i,(V i).card=q) (hVdisj:∀ i j,i≠j->Disjoint (V i) (V j)) (χ : Fin n->Fin n->Fin t) (hχ_symm:∀ x y,χ x y=χ y x) (δ γ3 η : O) (hδ : 0< δ) (hγ3:0< γ3) (hγ3_1 : γ3<= 1) (hη : 0<= η) (hη_small : η<= (γ3/(20*(t:O))) ^ 21/100) (hirr2:(zm V χ η : O)< (γ3/20)*(M:O) ^ 2) (hbad3 : γ3*((M:O)*(q:O)) ^ 3<= jf H V χ δ η):∃ χ':Fin n->Fin n->Fin (jk M t γ3),(∀ x y,χ' x y=χ' y x)/\zl H V q χ+(δ ^ 16/10)*γ3<= zl H V q χ':=by
 classical
 let h0:O:=γ3/(20*(t:O))
 let h4 : ℕ:=jj t γ3
 have h5:(0:O)< (t:O):=Nat.cast_pos.mpr ht
 have h6:0< h0:=by positivity
 have h7:h0<= 1:=by
  have h1:(1:O)<= (t:O):=Nat.one_le_cast.mpr ht
  rw [show h0=γ3/(20*(t:O)) from rfl,div_le_one (by positivity)];linarith
 have h8:∀ i:Fin M,(V i).Nonempty:=fun i=>card_pos.mp (by rw [hVcard i];exact hq)
 let h9:Fin M->Fin M->Fin M->Fin t->Fin t->Fin t->Prop:=fun i j k a b c=>i≠j/\j≠k/\i≠k/\zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\h0<= za χ a (V i) (V j)/\h0<= za χ b (V j) (V k)/\h0<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
 have ha:∀ i j k a b c,h9 i j k a b c->∃ (r : ℕ) (samp:Fin r->Fin n × Fin n × Fin n),r<= h4/\(∀ u,samp u∈V i ×ˢ (V j ×ˢ V k)) ∧
    let D:=za χ a (V i) (V j)*za χ b (V j) (V k)*za χ c (V i) (V k)
    let α:=zh H χ a b c (V i) (V j) (V k)
    let f:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α)*ze χ a b c x y z
    (δ ^ 8/2)*D*(q:O) ^ 3<= (∑ u∈V i ×ˢ (V j ×ˢ V k),f u.1 u.2.1 u.2.2*∑ s:Fin r,z9 H χ a b c (V i) (V j) (V k) (samp s) u) -
     (δ ^ 8/8)*∑ u∈V i ×ˢ (V j ×ˢ V k),ze χ a b c u.1 u.2.1 u.2.2*(∑ s:Fin r,z9 H χ a b c (V i) (V j) (V k) (samp s) u) ^ 2:=by
  intro i j k a b c hrb
  rcases hrb with ⟨_,_,_,hr1,hr2,hr3,hd1,hd2,hd3,hnoct⟩
  let D:=za χ a (V i) (V j)*za χ b (V j) (V k)*za χ c (V i) (V k)
  have hb:h0 ^ 3<= D:=by
   have h12:h0*h0<= za χ a (V i) (V j)*za χ b (V j) (V k):=mul_le_mul hd1 hd2 h6.le (zq _ _ _ _)
   have hc:=mul_le_mul h12 hd3 h6.le
    (mul_nonneg (zq _ _ _ _) (zq _ _ _ _))
   simpa [D,pow_succ,mul_assoc] using hc
  have hd:0< D:=lt_of_lt_of_le (by positivity) hb
  have he:D<= 1:=by
   have h1:=zr χ a (V i) (V j);have h2:=zr χ b (V j) (V k)
   have h3:=zr χ c (V i) (V k)
   have h12:za χ a (V i) (V j)*za χ b (V j) (V k)<= 1:=mul_le_one₀ h1 (zq _ _ _ _) h2
   exact mul_le_one₀ h12 (zq _ _ _ _) h3
  have hηD : η<= D ^ 7/100:=by
   have hf:h0 ^ 21<= D ^ 7:=by
    calc h0 ^ 21=(h0 ^ 3) ^ 7:=by ring
     _ <= D ^ 7:=pow_le_pow_left₀ (by positivity) hb 7
   linarith
  let r : ℕ:=Nat.ceil (D⁻¹ ^ 3)
  have hg:1<= D⁻¹ ^ 3:=by
   have:1<= D⁻¹:=one_le_inv₀ hd |>.mpr he
   exact one_le_pow₀ this
  have hh:0< r:=Nat.ceil_pos.mpr (by positivity)
  have hi:r<= h4:=by
   have hj:D⁻¹<= (h0 ^ 3)⁻¹:=(inv_le_inv₀ hd (by positivity)).mpr hb
   have hk:D⁻¹ ^ 3<= (h0 ^ 3)⁻¹ ^ 3:=pow_le_pow_left₀ (by positivity) hj 3
   exact (Nat.ceil_mono hk).trans (Nat.le_succ _)
  have hl:1<= (r:O)*D ^ 3:=by
   have h1:D⁻¹ ^ 3<= (r:O):=Nat.le_ceil _
   have h2:=mul_le_mul_of_nonneg_right h1 (by positivity:0<= D ^ 3)
   rw [inv_pow,inv_mul_cancel₀ (by positivity)] at h2;exact h2
  have hm:(r:O)*D ^ 3<= 2:=by
   have h1:(r:O)< D⁻¹ ^ 3+1:=Nat.ceil_lt_add_one (by positivity)
   have h2:(r:O)<= 2*D⁻¹ ^ 3:=by linarith
   have h3:=mul_le_mul_of_nonneg_right h2 (by positivity:0<= D ^ 3)
   rw [mul_assoc,inv_pow,inv_mul_cancel₀ (by positivity),mul_one] at h3;exact h3
  obtain ⟨samp,hsamp,hbound⟩:=jc H χ a b c (V i) (V j) (V k)
   (h8 i) (h8 j) (h8 k) δ η hδ hη hr1 hr2 hr3 hnoct hd hηD hh hl hm
  refine ⟨r,samp,hi,hsamp,?_⟩
  have hq3:((V i).card:O)*((V j).card:O)*((V k).card:O)=(q:O) ^ 3:=by
   rw [hVcard i,hVcard j,hVcard k];ring
  rw [hq3] at hbound;exact hbound
 let ho:Fin n->Option (Fin M):=fun x=>if h:∃ i:Fin M,x∈V i then some (Classical.choose h) else none
 have hp:∀ (i:Fin M) (x:Fin n),x∈V i->ho x=some i:=by
  intro i x hx
  have hex:∃ j:Fin M,x∈V j:=⟨i,hx⟩
  simp only [ho,hex,↓reduceDIte]
  congr 1
  by_contra hne
  exact disjoint_left.mp (hVdisj _ _ hne) (Classical.choose_spec hex) hx
 let hr:=jm H χ
 have hu:=jn H χ
 let Role:=Fin 6 × Fin M × Fin t × Fin t × Fin h4
 let hv:Fin M->Fin M->Fin n->Fin n->Role->(Bool × Bool) × (Bool × Bool):=fun u v x y ⟨pos,w,b1,b2,sidx⟩ =>
   let a_uv:=χ x y
   if pos=0 then
    if h:h9 u v w a_uv b1 b2 then
     let r:=Classical.choose (ha u v w a_uv b1 b2 h)
     let samp:=Classical.choose (Classical.choose_spec (ha u v w a_uv b1 b2 h))
     if hs:sidx.val< r then
      let s:=samp ⟨sidx.val,hs⟩
      (hr a_uv b1 b2 x s.2.1 s.2.2,hr a_uv b1 b2 x y s.2.2)
     else ((false,false),(false,false))
    else ((false,false),(false,false))
   else if pos=1 then
    if h:h9 v u w a_uv b1 b2 then
     let r:=Classical.choose (ha v u w a_uv b1 b2 h)
     let samp:=Classical.choose (Classical.choose_spec (ha v u w a_uv b1 b2 h))
     if hs:sidx.val< r then
      let s:=samp ⟨sidx.val,hs⟩
      (hr a_uv b1 b2 y s.2.1 s.2.2,hr a_uv b1 b2 y x s.2.2)
     else ((false,false),(false,false))
    else ((false,false),(false,false))
   else if pos=2 then
    if h:h9 w u v b1 a_uv b2 then
     let r:=Classical.choose (ha w u v b1 a_uv b2 h)
     let samp:=Classical.choose (Classical.choose_spec (ha w u v b1 a_uv b2 h))
     if hs:sidx.val< r then
      let s:=samp ⟨sidx.val,hs⟩
      (hr b1 a_uv b2 s.1 x s.2.2,hr b1 a_uv b2 s.1 x y)
     else ((false,false),(false,false))
    else ((false,false),(false,false))
   else if pos=3 then
    if h:h9 w v u b1 a_uv b2 then
     let r:=Classical.choose (ha w v u b1 a_uv b2 h)
     let samp:=Classical.choose (Classical.choose_spec (ha w v u b1 a_uv b2 h))
     if hs:sidx.val< r then
      let s:=samp ⟨sidx.val,hs⟩
      (hr b1 a_uv b2 s.1 y s.2.2,hr b1 a_uv b2 s.1 y x)
     else ((false,false),(false,false))
    else ((false,false),(false,false))
   else if pos=4 then
    if h:h9 u w v b1 b2 a_uv then
     let r:=Classical.choose (ha u w v b1 b2 a_uv h)
     let samp:=Classical.choose (Classical.choose_spec (ha u w v b1 b2 a_uv h))
     if hs:sidx.val< r then
      let s:=samp ⟨sidx.val,hs⟩
      (hr b1 b2 a_uv s.1 s.2.1 y,hr b1 b2 a_uv x s.2.1 y)
     else ((false,false),(false,false))
    else ((false,false),(false,false))
   else
    if h:h9 v w u b1 b2 a_uv then
     let r:=Classical.choose (ha v w u b1 b2 a_uv h)
     let samp:=Classical.choose (Classical.choose_spec (ha v w u b1 b2 a_uv h))
     if hs:sidx.val< r then
      let s:=samp ⟨sidx.val,hs⟩
      (hr b1 b2 a_uv s.1 s.2.1 x,hr b1 b2 a_uv y s.2.1 x)
     else ((false,false),(false,false))
    else ((false,false),(false,false))
 let hw:=Fin t × (Role->(Bool × Bool) × (Bool × Bool))
 let eqvC:hw ≃ Fin (jk M t γ3):=Fintype.equivFin hw
 let hA:Fin n->Fin n->hw:=fun x y =>
  match ho x,ho y with
  | some u,some v=>if u< v then (χ x y,hv u v x y)
   else if v< u then (χ y x,hv v u y x)
   else (χ x y,fun _=>((false,false),(false,false)))
  | _,_=>(χ x y,fun _=>((false,false),(false,false)))
 let χ':Fin n->Fin n->Fin (jk M t γ3):=fun x y=>eqvC (hA x y)
 let proj:Fin (jk M t γ3)->Fin t:=fun c'=>(eqvC.symm c').1
 have hχ'_symm:∀ x y,χ' x y=χ' y x:=by
  intro x y;apply congrArg eqvC;dsimp only [hA]
  cases ho x <;> cases ho y
  . simp [hχ_symm x y]
  . simp [hχ_symm x y]
  . simp [hχ_symm x y]
  .
   rename_i u v
   rcases lt_trichotomy u v with hlt | rfl | hgt
   .
    have hn : ¬ v< u:=not_lt.mpr hlt.le
    simp [hlt,hn]
   . simp [hχ_symm x y]
   .
    have hn : ¬ u< v:=not_lt.mpr hgt.le
    simp [hgt,hn]
 have hB:∀ x y,proj (χ' x y)=χ x y:=by
  intro x y;simp only [proj,χ',Equiv.symm_apply_apply,hA]
  cases ho x <;> cases ho y <;> try rfl
  rename_i u v;dsimp only;split_ifs <;> simp [hχ_symm]
 have hC:∀ i j k:Fin M,i≠j/\j≠k/\i≠k->∀ a b c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2+(if h9 i j k a b c then (δ ^ 16/6)*zf χ a b c (V i) (V j) (V k) else 0)<= ∑ a'∈univ.filter (fun u=>proj u=a),∑ b'∈univ.filter (fun v=>proj v=b),∑ c'∈univ.filter (fun w=>proj w=c),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2:=by
  intro i j k hijk a b c
  by_cases hrb:h9 i j k a b c
  .
   rw [if_pos hrb]
   let r:=Classical.choose (ha i j k a b c hrb)
   let samp:=Classical.choose (Classical.choose_spec (ha i j k a b c hrb))
   have hsp:=Classical.choose_spec (Classical.choose_spec (ha i j k a b c hrb))
   let G:Fin n × Fin n × Fin n->O:=fun u=>∑ s:Fin r,z9 H χ a b c (V i) (V j) (V k) (samp s) u
   have hD:∀ u1 u2:Fin n × Fin n × Fin n,u1∈V i ×ˢ (V j ×ˢ V k)->u2∈V i ×ˢ (V j ×ˢ V k)->χ u1.1 u1.2.1=a->χ u1.2.1 u1.2.2=b->χ u1.1 u1.2.2=c->χ' u1.1 u1.2.1=χ' u2.1 u2.2.1->χ' u1.2.1 u1.2.2=χ' u2.2.1 u2.2.2->χ' u1.1 u1.2.2=χ' u2.1 u2.2.2->G u1=G u2:=by
    intro ⟨x1,y1,z1⟩ ⟨x2,y2,z2⟩ hu1 hu2 ha1 hb1 hc1 h12 h23 h13
    simp only [mem_product] at hu1 hu2
    have ha2 : χ x2 y2=a:=by
     have:=congrArg proj h12;rw [hB,hB] at this;exact this.symm.trans ha1
    have hb2 : χ y2 z2=b:=by
     have:=congrArg proj h23;rw [hB,hB] at this;exact this.symm.trans hb1
    have hc2 : χ x2 z2=c:=by
     have:=congrArg proj h13;rw [hB,hB] at this;exact this.symm.trans hc1
    have hE:∀ r0,(hA x1 y1).2 r0=(hA x2 y2).2 r0:=fun r0=>congrFun (congrArg Prod.snd (eqvC.injective h12)) r0
    have hF:∀ r0,(hA y1 z1).2 r0=(hA y2 z2).2 r0:=fun r0=>congrFun (congrArg Prod.snd (eqvC.injective h23)) r0
    have hG:∀ r0,(hA x1 z1).2 r0=(hA x2 z2).2 r0:=fun r0=>congrFun (congrArg Prod.snd (eqvC.injective h13)) r0
    dsimp only [G]
    refine sum_congr rfl fun s _=>?_
    let sidx:Fin h4:=⟨s.val,lt_of_lt_of_le s.isLt hsp.1⟩
    have hH:sidx.val< r:=s.isLt
    have hI:(hr a b c x1 (samp s).2.1 (samp s).2.2,hr a b c x1 y1 (samp s).2.2)=(hr a b c x2 (samp s).2.1 (samp s).2.2,hr a b c x2 y2 (samp s).2.2):=by
     rcases lt_or_gt_of_ne hijk.1 with hij | hji
     .
      have hJ:∀ x y,x∈V i->y∈V j->χ x y=a->(hA x y).2 (0,k,b,c,sidx)=(hr a b c x (samp s).2.1 (samp s).2.2,hr a b c x y (samp s).2.2):=by
       intro x y hx hy hxy
       have h1:(hA x y).2 (0,k,b,c,sidx)=hv i j x y (0,k,b,c,sidx):=by
        dsimp only [hA];rw [hp i x hx,hp j y hy];dsimp only;rw [if_pos hij]
       rw [h1];dsimp only [hv];rw [if_pos rfl]
       have hrb':h9 i j k (χ x y) b c:=hxy.symm ▸ hrb
       rw [dif_pos hrb'];revert hrb';rw [hxy];intro hrb'
       rw [dif_pos hH]
      rw [<- hJ x1 y1 hu1.1 hu1.2.1 ha1,<- hJ x2 y2 hu2.1 hu2.2.1 ha2]
      exact hE (0,k,b,c,sidx)
     .
      have hni : ¬ i< j:=not_lt.mpr hji.le
      have h10:(1:Fin 6)≠0:=by decide
      have hJ:∀ x y,x∈V i->y∈V j->χ y x=a->(hA x y).2 (1,k,b,c,sidx)=(hr a b c x (samp s).2.1 (samp s).2.2,hr a b c x y (samp s).2.2):=by
       intro x y hx hy hxy
       have h1:(hA x y).2 (1,k,b,c,sidx)=hv j i y x (1,k,b,c,sidx):=by
        dsimp only [hA];rw [hp i x hx,hp j y hy];dsimp only;rw [if_neg hni,if_pos hji]
       rw [h1];dsimp only [hv];rw [if_neg h10,if_pos rfl]
       have hrb':h9 i j k (χ y x) b c:=hxy.symm ▸ hrb
       rw [dif_pos hrb'];revert hrb';rw [hxy];intro hrb'
       rw [dif_pos hH]
      rw [<- hJ x1 y1 hu1.1 hu1.2.1 ((hχ_symm y1 x1).trans ha1),<- hJ x2 y2 hu2.1 hu2.2.1 ((hχ_symm y2 x2).trans ha2)]
      exact hE (1,k,b,c,sidx)
    have hL:(hr a b c (samp s).1 y1 (samp s).2.2,hr a b c (samp s).1 y1 z1)=(hr a b c (samp s).1 y2 (samp s).2.2,hr a b c (samp s).1 y2 z2):=by
     rcases lt_or_gt_of_ne hijk.2.1 with hjk | hkj
     .
      have h20:(2:Fin 6)≠0:=by decide
      have h21:(2:Fin 6)≠1:=by decide
      have hJ:∀ y z,y∈V j->z∈V k->χ y z=b->(hA y z).2 (2,i,a,c,sidx)=(hr a b c (samp s).1 y (samp s).2.2,hr a b c (samp s).1 y z):=by
       intro y z hy hz hyz
       have h1:(hA y z).2 (2,i,a,c,sidx)=hv j k y z (2,i,a,c,sidx):=by
        dsimp only [hA];rw [hp j y hy,hp k z hz];dsimp only;rw [if_pos hjk]
       rw [h1];dsimp only [hv];rw [if_neg h20,if_neg h21,if_pos rfl]
       have hrb':h9 i j k a (χ y z) c:=hyz.symm ▸ hrb
       rw [dif_pos hrb'];revert hrb';rw [hyz];intro hrb'
       rw [dif_pos hH]
      rw [<- hJ y1 z1 hu1.2.1 hu1.2.2 hb1,<- hJ y2 z2 hu2.2.1 hu2.2.2 hb2]
      exact hF (2,i,a,c,sidx)
     .
      have hnj : ¬ j< k:=not_lt.mpr hkj.le
      have h30:(3:Fin 6)≠0:=by decide
      have h31:(3:Fin 6)≠1:=by decide
      have h32:(3:Fin 6)≠2:=by decide
      have hJ:∀ y z,y∈V j->z∈V k->χ z y=b->(hA y z).2 (3,i,a,c,sidx)=(hr a b c (samp s).1 y (samp s).2.2,hr a b c (samp s).1 y z):=by
       intro y z hy hz hyz
       have h1:(hA y z).2 (3,i,a,c,sidx)=hv k j z y (3,i,a,c,sidx):=by
        dsimp only [hA];rw [hp j y hy,hp k z hz];dsimp only;rw [if_neg hnj,if_pos hkj]
       rw [h1];dsimp only [hv];rw [if_neg h30,if_neg h31,if_neg h32,if_pos rfl]
       have hrb':h9 i j k a (χ z y) c:=hyz.symm ▸ hrb
       rw [dif_pos hrb'];revert hrb';rw [hyz];intro hrb'
       rw [dif_pos hH]
      rw [<- hJ y1 z1 hu1.2.1 hu1.2.2 ((hχ_symm z1 y1).trans hb1),<- hJ y2 z2 hu2.2.1 hu2.2.2 ((hχ_symm z2 y2).trans hb2)]
      exact hF (3,i,a,c,sidx)
    have hN:(hr a b c (samp s).1 (samp s).2.1 z1,hr a b c x1 (samp s).2.1 z1)=(hr a b c (samp s).1 (samp s).2.1 z2,hr a b c x2 (samp s).2.1 z2):=by
     rcases lt_or_gt_of_ne hijk.2.2 with hik | hki
     .
      have h40:(4:Fin 6)≠0:=by decide
      have h41:(4:Fin 6)≠1:=by decide
      have h42:(4:Fin 6)≠2:=by decide
      have h43:(4:Fin 6)≠3:=by decide
      have hJ:∀ x z,x∈V i->z∈V k->χ x z=c->(hA x z).2 (4,j,a,b,sidx)=(hr a b c (samp s).1 (samp s).2.1 z,hr a b c x (samp s).2.1 z):=by
       intro x z hx hz hxz
       have h1:(hA x z).2 (4,j,a,b,sidx)=hv i k x z (4,j,a,b,sidx):=by
        dsimp only [hA];rw [hp i x hx,hp k z hz];dsimp only;rw [if_pos hik]
       rw [h1];dsimp only [hv];rw [if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_pos rfl]
       have hrb':h9 i j k a b (χ x z):=hxz.symm ▸ hrb
       rw [dif_pos hrb'];revert hrb';rw [hxz];intro hrb'
       rw [dif_pos hH]
      rw [<- hJ x1 z1 hu1.1 hu1.2.2 hc1,<- hJ x2 z2 hu2.1 hu2.2.2 hc2]
      exact hG (4,j,a,b,sidx)
     .
      have hni : ¬ i< k:=not_lt.mpr hki.le
      have h50:(5:Fin 6)≠0:=by decide
      have h51:(5:Fin 6)≠1:=by decide
      have h52:(5:Fin 6)≠2:=by decide
      have h53:(5:Fin 6)≠3:=by decide
      have h54:(5:Fin 6)≠4:=by decide
      have hJ:∀ x z,x∈V i->z∈V k->χ z x=c->(hA x z).2 (5,j,a,b,sidx)=(hr a b c (samp s).1 (samp s).2.1 z,hr a b c x (samp s).2.1 z):=by
       intro x z hx hz hxz
       have h1:(hA x z).2 (5,j,a,b,sidx)=hv k i z x (5,j,a,b,sidx):=by
        dsimp only [hA];rw [hp i x hx,hp k z hz];dsimp only;rw [if_neg hni,if_pos hki]
       rw [h1];dsimp only [hv];rw [if_neg h50,if_neg h51,if_neg h52,if_neg h53,if_neg h54]
       have hrb':h9 i j k a b (χ z x):=hxz.symm ▸ hrb
       rw [dif_pos hrb'];revert hrb';rw [hxz];intro hrb'
       rw [dif_pos hH]
      rw [<- hJ x1 z1 hu1.1 hu1.2.2 ((hχ_symm z1 x1).trans hc1),<- hJ x2 z2 hu2.1 hu2.2.2 ((hχ_symm z2 x2).trans hc2)]
      exact hG (5,j,a,b,sidx)
    dsimp only [z9]
    rw [hu a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.fst hI),hu a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.snd hI),hu a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.fst hL),hu a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.snd hL),hu a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.fst hN),hu a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.snd hN)]
   have hcs:=je H χ χ' proj hB a b c (V i) (V j) (V k) δ G hD
   let D:=za χ a (V i) (V j)*za χ b (V j) (V k)*za χ c (V i) (V k)
   have hb:h0 ^ 3<= D:=by
    have h12:h0*h0<= za χ a (V i) (V j)*za χ b (V j) (V k):=mul_le_mul hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 h6.le (zq _ _ _ _)
    have hc:=mul_le_mul h12 hrb.2.2.2.2.2.2.2.2.1 h6.le
     (mul_nonneg (zq _ _ _ _) (zq _ _ _ _))
    simpa [D,pow_succ,mul_assoc] using hc
   have he:D<= 1:=by
    have h12:za χ a (V i) (V j)*za χ b (V j) (V k)<= 1:=mul_le_one₀ (zr _ _ _ _) (zq _ _ _ _) (zr _ _ _ _)
    exact mul_le_one₀ h12 (zq _ _ _ _) (zr _ _ _ _)
   have hη_le_D : η<= D/100:=by
    have h1:h0 ^ 21<= D ^ 7:=by
     calc h0 ^ 21=(h0 ^ 3) ^ 7:=by ring
      _ <= D ^ 7:=pow_le_pow_left₀ (by positivity) hb 7
    have h2:D ^ 7<= D:=by
     have hnn:0<= D:=le_trans (by positivity) hb
     calc D ^ 7=D*D ^ 6:=by ring
      _ <= D*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hnn he) hnn
      _ = D:=mul_one D
    linarith
   have hO:=zR χ a b c (V i) (V j) (V k) η hη
    hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1
   have hP:zf χ a b c (V i) (V j) (V k)<= (3/2:O)*D*(q:O) ^ 3:=by
    have hq3:((V i).card:O)*((V j).card:O)*((V k).card:O)=(q:O) ^ 3:=by
     rw [hVcard i,hVcard j,hVcard k];ring
    rw [hq3] at hO
    have hup:=(abs_le.mp hO).2
    have h3η : 3*η*(q:O) ^ 3<= (1/2:O)*D*(q:O) ^ 3:=by
     have hQ:0<= (q:O) ^ 3:=by positivity
     have:3*η<= (1/2:O)*D:=by linarith
     nlinarith
    dsimp only [D] at h3η ⊢;linarith
   have hR:(δ ^ 16/4)*(D*(q:O) ^ 3)<= (δ ^ 8/2)*((∑ u∈V i ×ˢ (V j ×ˢ V k),((zd H u.1 u.2.1 u.2.2-zh H χ a b c (V i) (V j) (V k))*ze χ a b c u.1 u.2.1 u.2.2)*G u) -
      (δ ^ 8/8)*∑ u∈V i ×ˢ (V j ×ˢ V k),ze χ a b c u.1 u.2.1 u.2.2*(G u) ^ 2):=by
    have hS:=mul_le_mul_of_nonneg_left hsp.2.2 (by positivity:0<= δ ^ 8/2)
    have hT:(δ ^ 8/2)*((δ ^ 8/2)*D*(q:O) ^ 3)=(δ ^ 16/4)*(D*(q:O) ^ 3):=by ring
    rw [<- hT];exact hS
   have hU:(δ ^ 16/6)*zf χ a b c (V i) (V j) (V k)<= (δ ^ 16/4)*(D*(q:O) ^ 3):=by
    have h1:(δ ^ 16/6)*zf χ a b c (V i) (V j) (V k)<= (δ ^ 16/6)*((3/2:O)*D*(q:O) ^ 3):=mul_le_mul_of_nonneg_left hP (by positivity)
    have h2:(δ ^ 16/6)*((3/2:O)*D*(q:O) ^ 3)=(δ ^ 16/4)*(D*(q:O) ^ 3):=by ring
    linarith
   linarith
  .
   rw [if_neg hrb,add_zero]
   exact jd H χ χ' proj hB a b c (V i) (V j) (V k)
 refine ⟨χ',hχ'_symm,?_⟩
 have hV:∀ i j k:Fin M,(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,∑ a'∈univ.filter (fun u=>proj u=a),∑ b'∈univ.filter (fun v=>proj v=b),∑ c'∈univ.filter (fun w=>proj w=c),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2)=∑ a':Fin (jk M t γ3),∑ b':Fin (jk M t γ3),∑ c':Fin (jk M t γ3),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2:=by
  intro i j k
  have hW:∀ (f:Fin (jk M t γ3)->O),(∑ c:Fin t,∑ c'∈univ.filter (fun w=>proj w=c),f c')=∑ c',f c':=by
   intro f
   rw [<- sum_biUnion]
   . congr 1;ext w;simp
   .
    intro c1 _ c2 _ hne;dsimp only [Function.onFun];rw [disjoint_left];intro w hw1 hw2
    simp only [mem_filter] at hw1 hw2;exact hne (hw1.2.symm.trans hw2.2)
  have h1:∀ a b:Fin t,(∑ c:Fin t,∑ a'∈univ.filter (fun u=>proj u=a),∑ b'∈univ.filter (fun v=>proj v=b),∑ c'∈univ.filter (fun w=>proj w=c),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2)=∑ a'∈univ.filter (fun u=>proj u=a),∑ b'∈univ.filter (fun v=>proj v=b),∑ c':Fin (jk M t γ3),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2:=by
   intro a b
   rw [sum_comm];refine sum_congr rfl fun a' _=>?_
   rw [sum_comm];refine sum_congr rfl fun b' _=>?_
   exact hW _
  simp_rw [h1]
  have h2:∀ a:Fin t,(∑ b:Fin t,∑ a'∈univ.filter (fun u=>proj u=a),∑ b'∈univ.filter (fun v=>proj v=b),∑ c':Fin (jk M t γ3),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2)=∑ a'∈univ.filter (fun u=>proj u=a),∑ b':Fin (jk M t γ3),∑ c':Fin (jk M t γ3),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2:=by
   intro a;rw [sum_comm];refine sum_congr rfl fun a' _=>hW _
  simp_rw [h2]
  exact hW _
 have hX:∀ i j k:Fin M,(if i≠j/\j≠k/\i≠k then
    ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2 else 0) +
   (δ ^ 16/6)*(if i≠j/\j≠k/\i≠k then
    ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\γ3/(20*(t:O))<= za χ a (V i) (V j)/\γ3/(20*(t:O))<= za χ b (V j) (V k)/\γ3/(20*(t:O))<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
     then zf χ a b c (V i) (V j) (V k) else 0 else 0) ≤
   if i≠j/\j≠k/\i≠k then
    ∑ a':Fin (jk M t γ3),∑ b':Fin (jk M t γ3),∑ c':Fin (jk M t γ3),zf χ' a' b' c' (V i) (V j) (V k)*(zh H χ' a' b' c' (V i) (V j) (V k)) ^ 2
   else 0:=by
  intro i j k
  by_cases hijk:i≠j/\j≠k/\i≠k
  .
   rw [if_pos hijk,if_pos hijk,if_pos hijk,<- hV i j k]
   have h1:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hC i j k hijk a b c
   simp only [sum_add_distrib] at h1
   have h2:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if h9 i j k a b c then (δ ^ 16/6)*zf χ a b c (V i) (V j) (V k) else 0)=(δ ^ 16/6)*∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\γ3/(20*(t:O))<= za χ a (V i) (V j)/\γ3/(20*(t:O))<= za χ b (V j) (V k)/\γ3/(20*(t:O))<= za χ c (V i) (V k)/\¬ zj H χ a b c (V i) (V j) (V k) δ
      then zf χ a b c (V i) (V j) (V k) else 0:=by
    rw [mul_sum];refine sum_congr rfl fun a _=>?_
    rw [mul_sum];refine sum_congr rfl fun b _=>?_
    rw [mul_sum];refine sum_congr rfl fun c _=>?_
    rw [mul_ite,mul_zero]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h=>h.2.2.2,fun h=>⟨hijk.1,hijk.2.1,hijk.2.2,h⟩⟩
   rw [<- h2];exact h1
  . rw [if_neg hijk,if_neg hijk,if_neg hijk];simp
 have hY:=sum_le_sum (s:=(univ:Finset (Fin M))) fun i _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun j _=>sum_le_sum (s:=(univ:Finset (Fin M))) fun k _=>hX i j k
 simp only [sum_add_distrib,<- mul_sum] at hY
 have hZ:=ji ht H V hVcard χ δ γ3 η hγ3 hirr2 hbad3
 unfold jg at hZ
 have h11:(0:O)< ((M:O)*(q:O)) ^ 3:=by
  have hM':(0:O)< M:=Nat.cast_pos.mpr hM
  have hq':(0:O)< q:=Nat.cast_pos.mpr hq
  positivity
 unfold zl
 rw [show (∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
    else 0)/((M:O)*(q:O)) ^ 3+(δ ^ 16/10)*γ3 =
   ((∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,if i≠j/\j≠k/\i≠k then
     ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V i) (V j) (V k)*(zh H χ a b c (V i) (V j) (V k)) ^ 2
    else 0)+(δ ^ 16/10)*γ3*((M:O)*(q:O)) ^ 3)/((M:O)*(q:O)) ^ 3 by
  rw [add_div,mul_div_cancel_right₀ _ h11.ne']]
 apply div_le_div_of_nonneg_right _ h11.le
 have h14:(δ ^ 16/10)*γ3*((M:O)*(q:O)) ^ 3<= (δ ^ 16/6)*((7/10:O)*γ3*((M:O)*(q:O)) ^ 3):=by
  have hnn:0<= δ ^ 16*γ3*((M:O)*(q:O)) ^ 3:=by positivity
  linarith
 have h15:=mul_le_mul_of_nonneg_left hZ (by positivity:0<= δ ^ 16/6)
 linarith
lemma jp {n t : ℕ} {χ : Fin n->Fin n->Fin t} {a:Fin t}
  {X Y:Finset (Fin n)} {η1 η2:O} (h1:0<= η1) (hle : η1<= η2)
  (hreg:zc χ a X Y η1):zc χ a X Y η2:=by
 unfold zc at hreg ⊢
 have h0 : η1 ^ 4<= η2 ^ 4:=pow_le_pow_left₀ h1 hle 4
 exact hreg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (sq_nonneg _)) (sq_nonneg _))
lemma jq {n M t : ℕ} (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) {η1 η2:O} (h1:0<= η1) (hle : η1<= η2):zm V χ η2<= zm V χ η1:=by
 classical
 unfold zm
 refine card_le_card fun p hp=>?_
 simp only [mem_filter,mem_univ,true_and] at hp ⊢
 exact ⟨hp.1,let ⟨a,ha⟩:=hp.2;⟨a,fun h=>ha (jp h1 hle h)⟩⟩
lemma jr {n M t : ℕ} (H:Edges n) (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (δ : O) {η1 η2:O} (h1:0<= η1) (hle : η1<= η2):jf H V χ δ η2<= jf H V χ δ η1:=by
 classical
 unfold jf
 refine sum_le_sum fun i _=>sum_le_sum fun j _=>sum_le_sum fun k _=>?_
 split_ifs
 .
  refine sum_le_sum fun a _=>sum_le_sum fun b _=>sum_le_sum fun c _=>?_
  by_cases hA:zc χ a (V i) (V j) η2/\zc χ b (V j) (V k) η2/\zc χ c (V i) (V k) η2/\zj H χ a b c (V i) (V j) (V k) δ
  . rw [if_neg (not_not.mpr hA)];split_ifs;exact le_rfl;exact zz _ _ _ _ _ _ _
  .
   rw [if_pos hA]
   have hB : ¬ (zc χ a (V i) (V j) η1/\zc χ b (V j) (V k) η1/\zc χ c (V i) (V k) η1/\zj H χ a b c (V i) (V j) (V k) δ):=fun h=>hA ⟨jp h1 hle h.1,jp h1 hle h.2.1,jp h1 hle h.2.2.1,h.2.2.2⟩
   rw [if_pos hB]
 . exact le_rfl
lemma js (δ γ3:O) (hδ : 0< δ) (hγ3:0< γ3) (hγ3_1 : γ3<= 1) (η_fn : ℕ->O) (hη_pos:∀ t,0< t->0< η_fn t) (γ2_fn : ℕ->O) (hγ2_pos:∀ t,0< t->0< γ2_fn t) (ρ_v:O) (hρv:0< ρ_v) (hρv1 : ρ_v<= 1/2) (steps : ℕ):∀ (M t : ℕ),0< M->0< t->∃ (M_max t_max q_min : ℕ),0< q_min/\∀ {n q : ℕ} (H:Edges n),q_min<= q->∀ (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t),(∀ i,(V i).card=q)->(∀ i j,i≠j->Disjoint (V i) (V j))->(∀ x y,χ x y=χ y x)->(zm V χ (min (η_fn t) ((γ3/(20*(t:O))) ^ 21/100)):O)< min (γ2_fn t) (γ3/20)*(M:O) ^ 2->1-(steps:O)*((δ ^ 16/20)*γ3)<= zl H V q χ->∃ (M' q' t' : ℕ) (V':Fin M'->Finset (Fin n)) (χ':Fin n->Fin n->Fin t'),M<= M'/\M'<= M_max/\0< q'/\0< t'/\t'<= t_max/\(∀ i,(V' i).card=q')/\(∀ i j,i≠j->Disjoint (V' i) (V' j))/\(∀ x y,χ' x y=χ' y x)/\(1-(steps:O)*ρ_v)*((M:O)*(q:O))<= (M':O)*(q':O)/\(zm V' χ' (η_fn t'):O)< γ2_fn t'*(M':O) ^ 2/\jf H V' χ' δ (η_fn t')< γ3*((M':O)*(q':O)) ^ 3:=by
 induction steps with
 | zero =>
  intro M t hM ht
  refine ⟨M,t,1,Nat.zero_lt_one,fun {n q} H hq V χ hVcard hVdisj hχ_symm hirr he3=>?_⟩
  let η_eff:=min (η_fn t) ((γ3/(20*(t:O))) ^ 21/100)
  have h0:(0:O)< (t:O):=Nat.cast_pos.mpr ht
  have hη_eff_pos:0< η_eff:=lt_min (hη_pos t ht) (by positivity)
  have hirr_γ3:(zm V χ η_eff:O)< (γ3/20)*(M:O) ^ 2:=lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have h2:jf H V χ δ η_eff< γ3*((M:O)*(q:O)) ^ 3:=by
   by_contra hge;push Not at hge
   obtain ⟨χ',_,he3'⟩:=jo hM hq ht H V hVcard hVdisj χ hχ_symm
    δ γ3 η_eff hδ hγ3 hγ3_1 hη_eff_pos.le (min_le_right _ _) hirr_γ3 hge
   have h3:=zH H V hVcard χ'
   simp only [Nat.cast_zero,zero_mul,sub_zero] at he3
   have:0< (δ ^ 16/10)*γ3:=by positivity
   linarith
  have h4:(zm V χ (η_fn t):O)< γ2_fn t*(M:O) ^ 2:=by
   have hm:(zm V χ (η_fn t):O)<= (zm V χ η_eff:O):=Nat.cast_le.mpr (jq V χ hη_eff_pos.le (min_le_left _ _))
   exact lt_of_le_of_lt hm (lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have h5:jf H V χ δ (η_fn t)< γ3*((M:O)*(q:O)) ^ 3:=lt_of_le_of_lt (jr H V χ δ hη_eff_pos.le (min_le_left _ _)) h2
  exact ⟨M,q,t,V,χ,le_rfl,le_rfl,hq,ht,le_rfl,hVcard,hVdisj,hχ_symm,by simp,h4,h5⟩
 | succ s ih =>
  intro M t hM ht
  let t1:=jk M t γ3
  have ht1:0< t1:=jl ht γ3
  have h6:(0:O)< (t1:O):=Nat.cast_pos.mpr ht1
  let η1:=min (η_fn t1) ((γ3/(20*(t1:O))) ^ 21/100)
  let γ2_1:=min (γ2_fn t1) (γ3/20)
  have hη1_pos:0< η1:=lt_min (hη_pos t1 ht1) (by positivity)
  have hγ2_1_pos:0< γ2_1:=lt_min (hγ2_pos t1 ht1) (by positivity)
  obtain ⟨M_mid_max,q_c4_min,_,hc4⟩:=z6 M hM γ2_1 η1 ((δ ^ 16/20)*γ3) ρ_v hγ2_1_pos hη1_pos (by positivity) hρv
  let M_cap:=max M M_mid_max
  have h7:∀ k:Fin M_cap,∃ (M_k t_k q_k : ℕ),0< q_k/\∀ {n q : ℕ} (H:Edges n),q_k<= q->∀ (V:Fin (k.val+1)->Finset (Fin n)) (χ : Fin n->Fin n->Fin t1),(∀ i,(V i).card=q)->(∀ i j,i≠j->Disjoint (V i) (V j))->(∀ x y,χ x y=χ y x)->(zm V χ η1:O)< γ2_1*((k.val+1 : ℕ):O) ^ 2->1-(s:O)*((δ ^ 16/20)*γ3)<= zl H V q χ->∃ (M' q' t' : ℕ) (V':Fin M'->Finset (Fin n)) (χ':Fin n->Fin n->Fin t'),k.val+1<= M'/\M'<= M_k/\0< q'/\0< t'/\t'<= t_k/\(∀ i,(V' i).card=q')/\(∀ i j,i≠j->Disjoint (V' i) (V' j))/\(∀ x y,χ' x y=χ' y x)/\(1-(s:O)*ρ_v)*(((k.val+1 : ℕ):O)*(q:O))<= (M':O)*(q':O)/\(zm V' χ' (η_fn t'):O)< γ2_fn t'*(M':O) ^ 2/\jf H V' χ' δ (η_fn t')< γ3*((M':O)*(q':O)) ^ 3:=fun k=>ih (k.val+1) t1 (Nat.succ_pos _) ht1
  let M_k_fn:Fin M_cap->ℕ:=fun k=>Classical.choose (h7 k)
  let t_k_fn:Fin M_cap->ℕ:=fun k=>Classical.choose (Classical.choose_spec (h7 k))
  let q_k_fn:Fin M_cap->ℕ:=fun k=>Classical.choose (Classical.choose_spec (Classical.choose_spec (h7 k)))
  have h8:=fun k=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h7 k)))
  let M_ih_max:=univ.sup M_k_fn
  let t_ih_max:=univ.sup t_k_fn
  let Q_ih:=univ.sup q_k_fn
  let q_min:=max q_c4_min (2*M_cap*Q_ih+1)
  have h9:0< q_min:=lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  refine ⟨max M M_ih_max,max t t_ih_max,q_min,h9,fun {n q} H hq V χ hVcard hVdisj hχ_symm hirr he3=>?_⟩
  have ha:0< q:=lt_of_lt_of_le h9 hq
  let η_eff:=min (η_fn t) ((γ3/(20*(t:O))) ^ 21/100)
  have h0:(0:O)< (t:O):=Nat.cast_pos.mpr ht
  have hη_eff_pos:0< η_eff:=lt_min (hη_pos t ht) (by positivity)
  by_cases hgood:jf H V χ δ η_eff< γ3*((M:O)*(q:O)) ^ 3
  .
   have h4:(zm V χ (η_fn t):O)< γ2_fn t*(M:O) ^ 2:=by
    have hm:(zm V χ (η_fn t):O)<= (zm V χ η_eff:O):=Nat.cast_le.mpr (jq V χ hη_eff_pos.le (min_le_left _ _))
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
   have h5:jf H V χ δ (η_fn t)< γ3*((M:O)*(q:O)) ^ 3:=lt_of_le_of_lt (jr H V χ δ hη_eff_pos.le (min_le_left _ _)) hgood
   have hb:(1-((s+1 : ℕ):O)*ρ_v)*((M:O)*(q:O))<= (M:O)*(q:O):=by
    have:0<= ((s+1 : ℕ):O)*ρ_v:=by positivity
    nlinarith [show (0:O)<= (M:O)*(q:O) by positivity]
   exact ⟨M,q,t,V,χ,le_rfl,le_max_left _ _,ha,ht,le_max_left _ _,hVcard,hVdisj,hχ_symm,hb,h4,h5⟩
  .
   push Not at hgood
   have hirr_γ3:(zm V χ η_eff:O)< (γ3/20)*(M:O) ^ 2:=lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
   obtain ⟨χ1,hχ1_symm,he3_1⟩:=jo hM ha ht H V hVcard hVdisj χ hχ_symm
    δ γ3 η_eff hδ hγ3 hγ3_1 hη_eff_pos.le (min_le_right _ _) hirr_γ3 hgood
   obtain ⟨M1,q1,V1,hM_le_M1,hM1_le_mid,hq1_pos,hV1card,hV1disj,hvert1,he3_c4,hirr1⟩:=hc4 H χ1 ((le_max_left _ _).trans hq) V hVcard hVdisj
   have hc:0< M1:=lt_of_lt_of_le hM hM_le_M1
   have hd:M1<= M_cap:=hM1_le_mid.trans (le_max_right _ _)
   let k:Fin M_cap:=⟨M1-1,by omega⟩
   have he:k.val+1=M1:=by dsimp only [k];omega
   have hf:Q_ih<= q1:=by
    have hg:(2:O)*(M_cap:O)*(Q_ih:O)<= (q:O):=by
     have:2*M_cap*Q_ih<= q:=le_trans (Nat.le_succ _) ((le_max_right _ _).trans hq)
     exact_mod_cast this
    have hh:(0:O)< (M1:O):=Nat.cast_pos.mpr hc
    have hi:(1:O)<= (M:O):=Nat.one_le_cast.mpr hM
    have hj:(M1:O)<= (M_cap:O):=Nat.cast_le.mpr hd
    have hk:(M1:O)*(Q_ih:O)<= (M1:O)*(q1:O):=by
     calc (M1:O)*(Q_ih:O)<= (M_cap:O)*(Q_ih:O):=mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)
      _ = (1/2:O)*(1*(2*(M_cap:O)*(Q_ih:O))):=by ring
      _ <= (1 - ρ_v)*((M:O)*(q:O)):=by
        have h1:(1:O)*(2*(M_cap:O)*(Q_ih:O))<= (M:O)*(q:O):=mul_le_mul hi hg (by positivity) (by positivity)
        exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ <= (M1:O)*(q1:O):=hvert1
    exact Nat.cast_le.mp (le_of_mul_le_mul_left hk hh)
   have hl:q_k_fn k<= q1:=(Finset.le_sup (f:=q_k_fn) (mem_univ k)).trans hf
   have hn:1-(s:O)*((δ ^ 16/20)*γ3)<= zl H V1 q1 χ1:=by
    simp only [Nat.cast_add,Nat.cast_one] at he3;linarith
   let V1':Fin (k.val+1)->Finset (Fin n):=fun i=>V1 (Fin.cast he i)
   have ho:∀ i,(V1' i).card=q1:=fun i=>hV1card _
   have hr:∀ i j,i≠j->Disjoint (V1' i) (V1' j):=fun i j hij=>hV1disj _ _ (fun h=>hij (Fin.cast_injective he h))
   have hirr1':(zm V1' χ1 η1:O)< γ2_1*((k.val+1 : ℕ):O) ^ 2:=by
    have hu:zm V1' χ1 η1=zm V1 χ1 η1:=by
     classical
     unfold zm
     refine card_bij (fun p _=>(Fin.cast he p.1,Fin.cast he p.2)) ?_ ?_ ?_
     .
      intro p hp;simp only [mem_filter,mem_univ,true_and,V1'] at hp ⊢
      exact ⟨fun h=>hp.1 (Fin.cast_injective he h),hp.2⟩
     .
      intro p1 _ p2 _ h;exact Prod.ext (Fin.cast_injective he (congrArg Prod.fst h))
       (Fin.cast_injective he (congrArg Prod.snd h))
     .
      intro p hp;simp only [mem_filter,mem_univ,true_and] at hp
      refine ⟨(Fin.cast he.symm p.1,Fin.cast he.symm p.2),?_,by simp⟩
      simp only [mem_filter,mem_univ,true_and,V1',Fin.cast_cast,Fin.cast_eq_self]
      exact ⟨fun h=>hp.1 (by have:=congrArg (Fin.cast he) h;simpa using this),hp.2⟩
    rw [hu,he];exact hirr1
   have hn':1-(s:O)*((δ ^ 16/20)*γ3)<= zl H V1' q1 χ1:=by
    have hEq:zl H V1' q1 χ1=zl H V1 q1 χ1:=by
     unfold zl
     have hw:(((k.val+1 : ℕ):O)*(q1:O)) ^ 3=((M1:O)*(q1:O)) ^ 3:=by rw [he]
     rw [hw];congr 1
     refine sum_bij (fun i _=>Fin.cast he i) (fun _ _=>mem_univ _)
      (fun _ _ _ _ h=>Fin.cast_injective he h)
      (fun i _=>⟨Fin.cast he.symm i,mem_univ _,by simp⟩) fun i _=>?_
     refine sum_bij (fun j _=>Fin.cast he j) (fun _ _=>mem_univ _)
      (fun _ _ _ _ h=>Fin.cast_injective he h)
      (fun j _=>⟨Fin.cast he.symm j,mem_univ _,by simp⟩) fun j _=>?_
     refine sum_bij (fun l _=>Fin.cast he l) (fun _ _=>mem_univ _)
      (fun _ _ _ _ h=>Fin.cast_injective he h)
      (fun l _=>⟨Fin.cast he.symm l,mem_univ _,by simp⟩) fun l _=>?_
     have hne:(i≠j/\j≠l/\i≠l)<->(Fin.cast he i≠Fin.cast he j/\Fin.cast he j≠Fin.cast he l/\Fin.cast he i≠Fin.cast he l):=by
      simp only [ne_eq,(Fin.cast_injective he).eq_iff]
     simp only [V1',hne]
    rw [hEq];exact hn
   obtain ⟨M',q',t',V',χ',hk_le_M',hM'_le_k,hq'_pos,ht'_pos,ht'_le_k,hV'card,hV'disj,hχ'_symm,hvert_ih,hirr',hbad'⟩:=(h8 k).2 H hl V1' χ1 ho hr hχ1_symm hirr1' hn'
   rw [he] at hk_le_M' hvert_ih
   have hx:(1-((s+1 : ℕ):O)*ρ_v)*((M:O)*(q:O))<= (M':O)*(q':O):=by
    have hy:0<= (M:O)*(q:O):=by positivity
    by_cases hneg:1-(s:O)*ρ_v<= 0
    .
     have hz:1-((s+1 : ℕ):O)*ρ_v<= 0:=by simp only [Nat.cast_add,Nat.cast_one];linarith
     exact (mul_nonpos_of_nonpos_of_nonneg hz hy).trans (by positivity)
    .
     push Not at hneg
     have hA:1-((s+1 : ℕ):O)*ρ_v<= (1-(s:O)*ρ_v)*(1 - ρ_v):=by
      simp only [Nat.cast_add,Nat.cast_one]
      have:0<= (s:O)*ρ_v*ρ_v:=by positivity
      linarith
     calc
      (1-((s+1 : ℕ):O)*ρ_v)*((M:O)*(q:O))
       <= ((1-(s:O)*ρ_v)*(1 - ρ_v))*((M:O)*(q:O)):=mul_le_mul_of_nonneg_right hA hy
      _ = (1-(s:O)*ρ_v)*((1 - ρ_v)*((M:O)*(q:O))):=by ring
      _ <= (1-(s:O)*ρ_v)*((M1:O)*(q1:O)):=mul_le_mul_of_nonneg_left hvert1 hneg.le
      _ <= (M':O)*(q':O):=hvert_ih
   exact ⟨M',q',t',V',χ',hM_le_M1.trans hk_le_M',(hM'_le_k.trans (Finset.le_sup (f:=M_k_fn) (mem_univ k))).trans (le_max_right _ _),hq'_pos,ht'_pos,(ht'_le_k.trans (Finset.le_sup (f:=t_k_fn) (mem_univ k))).trans (le_max_right _ _),hV'card,hV'disj,hχ'_symm,hx,hirr',hbad'⟩
lemma jt (M0 : ℕ) (hM0:0< M0) (δ γ3:O) (hδ : 0< δ) (hγ3:0< γ3) (hγ3_1 : γ3<= 1) (η_fn : ℕ->O) (hη_pos:∀ t,0< t->0< η_fn t) (γ2_fn : ℕ->O) (hγ2_pos:∀ t,0< t->0< γ2_fn t):∃ (M_max t_max n_min : ℕ),0< n_min/\∀ {n : ℕ} (H:Edges n),n_min<= n->∃ (M q t : ℕ) (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t),M0<= M/\M<= M_max/\0< q/\0< t/\t<= t_max/\(∀ i,(V i).card=q)/\(∀ i j,i≠j->Disjoint (V i) (V j))/\(∀ x y,χ x y=χ y x)/\(n:O)/2<= (M:O)*(q:O)/\(zm V χ (η_fn t):O)< γ2_fn t*(M:O) ^ 2/\jf H V χ δ (η_fn t)< γ3*((M:O)*(q:O)) ^ 3:=by
 let R3 : ℕ:=Nat.ceil (20/(δ ^ 16*γ3))+1
 have h0:(0:O)< (R3:O):=Nat.cast_pos.mpr (Nat.succ_pos _)
 let ρ_v:O:=min (1/2) (1/(4*(R3:O)))
 have hρv_pos:0< ρ_v:=lt_min (by norm_num) (by positivity)
 have hρv1 : ρ_v<= 1/2:=min_le_left _ _
 obtain ⟨M_max,t_max,q_min,hqmin_pos,hiter⟩:=js δ γ3 hδ hγ3 hγ3_1 η_fn hη_pos γ2_fn hγ2_pos ρ_v hρv_pos hρv1 R3 M0 1 hM0 Nat.zero_lt_one
 let n_min:=max (4*M0) (M0*q_min)
 have h5:0< n_min:=lt_of_lt_of_le (Nat.mul_pos (by norm_num) hM0) (le_max_left _ _)
 refine ⟨M_max,t_max,n_min,h5,fun {n} H hn=>?_⟩
 let q0:=n/M0
 have h6:q_min<= q0:=by
  rw [Nat.le_div_iff_mul_le hM0,mul_comm];exact (le_max_right _ _).trans hn
 have h7:0< q0:=lt_of_lt_of_le hqmin_pos h6
 have h8:M0*q0<= n:=Nat.mul_div_le n M0
 have h9:(3/4:O)*(n:O)<= (M0:O)*(q0:O):=by
  have hb:n< M0*q0+M0:=by
   have h1:=Nat.div_add_mod n M0
   have h2:=Nat.mod_lt n hM0
   dsimp only [q0];omega
  have h4:4*M0<= n:=(le_max_left _ _).trans hn
  have hc:(n:O)<= (M0:O)*(q0:O)+(M0:O):=by exact_mod_cast hb.le
  have hd:4*(M0:O)<= (n:O):=by exact_mod_cast h4
  linarith
 let V0:Fin M0->Finset (Fin n):=fun i=>(univ:Finset (Fin q0)).map
   ⟨fun j=>⟨i.val*q0+j.val,by
     have h1:i.val*q0+j.val< (i.val+1)*q0:=by rw [add_mul,one_mul];omega
     exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_right q0 i.isLt).trans h8)⟩,
    fun j1 j2 h=>Fin.ext (by
     have:=congrArg Fin.val h;dsimp only at this;omega)⟩
 have he:∀ i,(V0 i).card=q0:=fun i=>by simp [V0]
 have hf:∀ i1 i2,i1≠i2->Disjoint (V0 i1) (V0 i2):=by
  intro i1 i2 hne;rw [disjoint_left];intro x hx1 hx2
  simp only [V0,Finset.mem_map,mem_univ,true_and] at hx1 hx2
  obtain ⟨j1,hj1⟩:=hx1;obtain ⟨j2,hj2⟩:=hx2
  have heq:i1.val*q0+j1.val=i2.val*q0+j2.val:=congrArg Fin.val (hj1.trans hj2.symm)
  have hg:(q0*i1.val+j1.val)/q0=(q0*i2.val+j2.val)/q0:=by
   rw [mul_comm q0,mul_comm q0];exact congrArg (· / q0) heq
  rw [Nat.mul_add_div h7,Nat.mul_add_div h7,Nat.div_eq_of_lt j1.isLt,Nat.div_eq_of_lt j2.isLt,add_zero,add_zero] at hg
  exact hne (Fin.ext hg)
 let χ0:Fin n->Fin n->Fin 1:=fun _ _=>0
 have hh:(zm V0 χ0 (min (η_fn 1) ((γ3/(20*((1 : ℕ):O))) ^ 21/100)):O) <
   min (γ2_fn 1) (γ3/20)*(M0:O) ^ 2:=by
  have hi:zm V0 χ0 (min (η_fn 1) ((γ3/(20*((1 : ℕ):O))) ^ 21/100))=0:=by
   classical
   unfold zm;rw [card_eq_zero,Finset.filter_eq_empty_iff]
   intro p _ ⟨_,a,ha⟩
   apply ha;unfold zc
   have ha0:a=0:=Fin.eq_zero a
   have hpi:∀ x y,x9 χ0 a x y=1:=fun x y=>by simp [x9,χ0,ha0]
   have hpd:za χ0 a (V0 p.1) (V0 p.2)=1:=by
    unfold za;simp only [hpi,sum_const,nsmul_eq_mul,mul_one,he]
    have hj:(0:O)< (q0:O):=Nat.cast_pos.mpr h7
    exact div_self (by positivity)
   have hc4:zb (V0 p.1) (V0 p.2) (fun x y=>x9 χ0 a x y-za χ0 a (V0 p.1) (V0 p.2))=0:=by
    unfold zb;simp [hpi,hpd]
   rw [hc4];positivity
  rw [hi,Nat.cast_zero]
  have hγ2_pos1:0< min (γ2_fn 1) (γ3/20):=lt_min (hγ2_pos 1 Nat.zero_lt_one) (by positivity)
  have hk:(0:O)< (M0:O):=Nat.cast_pos.mpr hM0
  positivity
 have hl:1-(R3:O)*((δ ^ 16/20)*γ3)<= zl H V0 q0 χ0:=by
  have h1:20/(δ ^ 16*γ3)<= (R3:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h2:20<= (R3:O)*(δ ^ 16*γ3):=(div_le_iff₀ (by positivity)).mp h1
  have h3:1-(R3:O)*((δ ^ 16/20)*γ3)<= 0:=by linarith
  exact h3.trans (zG H V0 q0 χ0)
 obtain ⟨M,q,t,V,χ,hM0_le,hM_le,hq_pos,ht_pos,ht_le,hVcard,hVdisj,hχ_symm,hvert,hirr,hbad⟩:=hiter H h6 V0 χ0 he hf (fun _ _=>rfl) hh hl
 have hm:(n:O)/2<= (M:O)*(q:O):=by
  have hRρ : (R3:O)*ρ_v<= 1/4:=by
   have h1 : ρ_v<= 1/(4*(R3:O)):=min_le_right _ _
   have h2:=mul_le_mul_of_nonneg_left h1 h0.le
   rw [show (R3:O)*(1/(4*(R3:O)))=1/4 by field_simp] at h2
   exact h2
  calc (n:O)/2<= (3/4:O)*((3/4:O)*(n:O)):=by nlinarith [show (0:O)<= (n:O) by positivity]
   _ <= (1-(R3:O)*ρ_v)*((M0:O)*(q0:O)):=mul_le_mul (by linarith) h9 (by positivity) (by linarith)
   _ <= (M:O)*(q:O):=hvert
 exact ⟨M,q,t,V,χ,hM0_le,hM_le,hq_pos,ht_pos,ht_le,hVcard,hVdisj,hχ_symm,hm,hirr,hbad⟩
lemma ju {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (A : α->Finset γ) (B : β->Finset γ) (F:(α ⊕ β->γ)->O):∑ x∈Fintype.piFinset (Sum.elim A B),F x=∑ a∈Fintype.piFinset A,∑ b∈Fintype.piFinset B,F (Sum.elim a b):=by
 rw [<- sum_product']
 symm
 refine sum_bij (fun p _=>Sum.elim p.1 p.2) ?_ ?_ ?_ (fun _ _=>rfl)
 .
  intro p hp;simp only [mem_product,Fintype.mem_piFinset] at hp ⊢
  intro u;cases u with
  | inl a=>exact hp.1 a
  | inr b=>exact hp.2 b
 .
  intro p1 _ p2 _ heq
  exact Prod.ext (funext fun a=>congrFun heq (Sum.inl a))
   (funext fun b=>congrFun heq (Sum.inr b))
 .
  intro x hx;simp only [Fintype.mem_piFinset] at hx
  refine ⟨(fun a=>x (Sum.inl a),fun b=>x (Sum.inr b)),?_,?_⟩
  .
   simp only [mem_product,Fintype.mem_piFinset]
   exact ⟨fun a=>hx (Sum.inl a),fun b=>hx (Sum.inr b)⟩
  . funext u;cases u <;> rfl
lemma jv {α : Type*} (l:List α) (p : α->Bool):(l.filter p).length+(l.filter fun a=>!p a).length=l.length:=by
 induction l with
 | nil=>simp
 | cons a t ih=>cases hp:p a <;> simp [hp] <;> omega
lemma jw {α : Type*} (l:List α) (f : α->List O):(l.flatMap f).prod=(l.map fun a=>(f a).prod).prod:=by
 induction l with
 | nil=>simp
 | cons a t ih=>simp [List.flatMap_cons,List.prod_append,ih]
lemma jx {α β γ : Type*} {p : α->Prop} {l:List α} (hp:∀ a∈l,p a) (f:∀ a,p a->β) (g : β->γ) (k : α->γ) (h:∀ a (ha:a∈l),g (f a (hp a ha))=k a):(l.pmap f hp).map g=l.map k:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.pmap,List.map_cons,List.cons.injEq]
  exact ⟨h a (List.mem_cons_self ..),ih (fun b hb=>hp b (List.mem_cons_of_mem _ hb))
   (fun b hb=>h b (List.mem_cons_of_mem _ hb))⟩
lemma jy {α : Type*} (l:List α) (p : α->Bool) (f : α->O):(l.map f).prod=((l.filter p).map f).prod*((l.filter fun a=>!p a).map f).prod:=by
 induction l with
 | nil=>simp
 | cons a t ih=>cases hp:p a <;> simp [hp,ih] <;> ring
lemma jz {α : Type*} [DecidableEq α] {l:List α} {x : α} (hnd:l.Nodup) (hx:x∈l):l.filter (fun a=>decide (a=x))=[x]:=by
 induction l with
 | nil=>simp at hx
 | cons a t ih =>
  rw [List.nodup_cons] at hnd
  rcases List.mem_cons.mp hx with rfl | hxt
  .
   simp only [List.filter_cons,decide_true,↓reduceIte,List.cons.injEq,true_and]
   rw [List.filter_eq_nil_iff]
   intro y hy;simp only [decide_eq_true_eq];intro h;subst h;exact hnd.1 hy
  .
   have hne:a≠x:=fun h=>hnd.1 (h ▸ hxt)
   simp only [List.filter_cons,decide_eq_false hne,Bool.false_eq_true,↓reduceIte]
   exact ih hnd.2 hxt
lemma jA {α : Type*} {l:List α} {f : α->O} (hf:∀ a∈l,0<= f a):0<= (l.map f).prod:=by
 induction l with
 | nil=>simp
 | cons a t ih =>
  simp only [List.map_cons,List.prod_cons]
  exact mul_nonneg (hf a (List.mem_cons_self ..)) (ih fun b hb=>hf b (List.mem_cons_of_mem _ hb))
lemma jB {α : Type*} {l:List α} {f : α->O} (h0:∀ a∈l,0<= f a) (h1:∀ a∈l,f a<= 1):(l.map f).prod<= 1:=by
 induction l with
 | nil=>simp
 | cons a t ih =>
  simp only [List.map_cons,List.prod_cons]
  exact mul_le_one₀ (h1 a (List.mem_cons_self ..))
   (jA fun b hb=>h0 b (List.mem_cons_of_mem _ hb))
   (ih (fun b hb=>h0 b (List.mem_cons_of_mem _ hb)) (fun b hb=>h1 b (List.mem_cons_of_mem _ hb)))
lemma jC {α : Type*} {l:List α} {f : α->O} (hf:∀ a∈l,f a*f a=f a):(l.map f).prod*(l.map f).prod=(l.map f).prod:=by
 induction l with
 | nil=>simp
 | cons a t ih =>
  simp only [List.map_cons,List.prod_cons]
  calc
   (f a*(t.map f).prod)*(f a*(t.map f).prod)
    = (f a*f a)*((t.map f).prod*(t.map f).prod):=by ring
   _ = f a*(t.map f).prod:=by
     rw [hf a (List.mem_cons_self ..),ih fun b hb=>hf b (List.mem_cons_of_mem _ hb)]
lemma jD {m : ℕ} {a b c x y z:Fin m} (hab:a< b) (hbc:b< c) (hxy:x< y) (hyz:y< z) (ha:a=x\/a=y\/a=z) (hb:b=x\/b=y\/b=z) (hc:c=x\/c=y\/c=z):a=x/\b=y/\c=z:=by
 have hav:a.val< b.val:=hab;have hbv:b.val< c.val:=hbc
 have hxv:x.val< y.val:=hxy;have hyv:y.val< z.val:=hyz
 have h1:x.val<= a.val:=by rcases ha with rfl | rfl | rfl <;> omega
 have h2:c.val<= z.val:=by rcases hc with rfl | rfl | rfl <;> omega
 have ha':a=x:=by
  rcases ha with rfl | rfl | rfl
  . rfl
  . exfalso;rcases hb with rfl | rfl | rfl <;> omega
  . exfalso;omega
 have hc':c=z:=by
  rcases hc with rfl | rfl | rfl
  . exfalso;omega
  . exfalso;rcases hb with rfl | rfl | rfl <;> omega
  . rfl
 have hb':b=y:=by rcases hb with rfl | rfl | rfl <;> first | rfl | (exfalso;subst ha';subst hc';omega)
 exact ⟨ha',hb',hc'⟩
lemma jE {m n t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (V:Fin m->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (S2:List (Fin m × Fin m)) (η : O) (hη : 0<= η) (hS2_reg:∀ e∈S2,zc χ (col e.1 e.2) (V e.1) (V e.2) η) (π : ι->Fin m) (E:List (ι × ι)) (hE_lt:∀ e∈E,π e.1< π e.2) (hE_nd:E.Nodup) (hE_mem:∀ e∈E,(π e.1,π e.2)∈S2) : |∑ x∈Fintype.piFinset (fun u : ι=>V (π u)),(E.map fun e=>x9 χ (col (π e.1) (π e.2)) (x e.1) (x e.2)).prod-(E.map fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod*∏ u : ι,((V (π u)).card:O)|<= (E.length:O)*η*∏ u : ι,((V (π u)).card:O):=by
 have hne:∀ e∈E,e.1≠e.2:=fun e he h=>ne_of_lt (hE_lt e he) (congrArg π h)
 have hpw:E.Pairwise (fun e1 e2=>¬(e1.1=e2.1/\e1.2=e2.2)/\¬(e1.1=e2.2/\e1.2=e2.1)):=by
  refine (List.nodup_iff_pairwise_ne.mp hE_nd).imp_of_mem fun {e1 e2} h1 h2 hne12=>⟨fun h=>hne12 (Prod.ext h.1 h.2),fun h=>?_⟩
  have h0:=hE_lt e1 h1;have h3:=hE_lt e2 h2
  rw [h.1,h.2] at h0;exact lt_asymm h0 h3
 exact zQ (fun u : ι=>V (π u)) E hne hpw
  (fun e x y=>x9 χ (col (π e.1) (π e.2)) x y)
  (fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))) η hη
  (fun e _ x _ y _=>by
   rw [abs_of_nonneg (zn _ _ _ _)];exact zo _ _ _ _)
  (fun e _=>by
   rw [abs_of_nonneg (zq _ _ _ _)];exact zr _ _ _ _)
  (fun e he=>hS2_reg (π e.1,π e.2) (hE_mem e he))
lemma jF {ω α β γ : Type*} [DecidableEq ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (WW:Finset ω) (X:Finset α) (Y:Finset β) (Z:Finset γ) (gW : ω->O) (gA : ω->α->O) (gB : ω->β->O) (gC : ω->γ->O) (pA : α->β->O) (pB : β->γ->O) (pC : α->γ->O) (u : ω->α->β->O) (v : ω->β->γ->O) (r : ω->α->γ->O) (f : α->β->γ->O) (hgW0:∀ w,0<= gW w) (hgW2:∀ w,gW w*gW w=gW w) (hgA0:∀ w x,0<= gA w x) (hgA2:∀ w x,gA w x*gA w x=gA w x) (hgB0:∀ w y,0<= gB w y) (hgB2:∀ w y,gB w y*gB w y=gB w y) (hgC0:∀ w z,0<= gC w z) (hgC2:∀ w z,gC w z*gC w z=gC w z) (hpA0:∀ x y,0<= pA x y) (hpA2:∀ x y,pA x y*pA x y=pA x y) (hpB0:∀ y z,0<= pB y z) (hpB2:∀ y z,pB y z*pB y z=pB y z) (hpC0:∀ x z,0<= pC x z) (hpC2:∀ x z,pC x z*pC x z=pC x z) (hu:∀ w x y,|u w x y|<= 1) (hv:∀ w y z,|v w y z|<= 1) (hr:∀ w x z,|r w x z|<= 1) (hfA:∀ x y z,pA x y*f x y z=f x y z) (hfB:∀ x y z,pB y z*f x y z=f x y z) (hfC:∀ x y z,pC x z*f x y z=f x y z):(∑ w∈WW,∑ x∈X,∑ y∈Y,∑ z∈Z,gW w*gA w x*gB w y*gC w z*u w x y*v w y z*r w x z*f x y z) ^ 8<= (∑ w∈WW,∑ x∈X,∑ y∈Y,gW w*gA w x*gB w y*pA x y) ^ 4*(∑ w∈WW,∑ y∈Y,∑ z0∈Z,∑ z1∈Z,gW w*gB w y*gC w z0*gC w z1*pB y z0*pB y z1) ^ 2*(∑ w∈WW,∑ x0∈X,∑ x1∈X,∑ z0∈Z,∑ z1∈Z,gW w*gA w x0*gA w x1*gC w z0*gC w z1*pC x0 z0*pC x0 z1*pC x1 z0*pC x1 z1)*(∑ x0∈X,∑ x1∈X,∑ y0∈Y,∑ y1∈Y,∑ z0∈Z,∑ z1∈Z,(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1)):=by
 let Δ:=∑ w∈WW,∑ x∈X,∑ y∈Y,∑ z∈Z,gW w*gA w x*gB w y*gC w z*u w x y*v w y z*r w x z*f x y z
 let E1:=∑ w∈WW,∑ x∈X,∑ y∈Y,gW w*gA w x*gB w y*pA x y
 let S1:=∑ w∈WW,∑ x∈X,∑ y∈Y,gW w*gA w x*gB w y*(∑ z∈Z,gC w z*v w y z*r w x z*f x y z) ^ 2
 let E2:=∑ w∈WW,∑ y∈Y,∑ z0∈Z,∑ z1∈Z,gW w*gB w y*gC w z0*gC w z1*pB y z0*pB y z1
 let S2c:=∑ w∈WW,∑ y∈Y,∑ z0∈Z,∑ z1∈Z,gW w*gB w y*gC w z0*gC w z1*(∑ x∈X,gA w x*r w x z0*r w x z1*f x y z0*f x y z1) ^ 2
 let E3c:=∑ w∈WW,∑ x0∈X,∑ x1∈X,∑ z0∈Z,∑ z1∈Z,gW w*gA w x0*gA w x1*gC w z0*gC w z1*pC x0 z0*pC x0 z1*pC x1 z0*pC x1 z1
 let I3:=∑ x0∈X,∑ x1∈X,∑ y0∈Y,∑ y1∈Y,∑ z0∈Z,∑ z1∈Z,(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1)
 have h0:∀ t:O,|t|<= 1->t ^ 2<= 1:=fun t ht=>by
  have:=pow_le_pow_left₀ (abs_nonneg t) ht 2;simpa [sq_abs] using this
 have h4 : Δ ^ 2<= E1*S1:=by
  let T1:=WW ×ˢ (X ×ˢ Y)
  let a1 : ω × α × β->O:=fun q=>gW q.1*gA q.1 q.2.1*gB q.1 q.2.2*pA q.2.1 q.2.2*u q.1 q.2.1 q.2.2
  let b1 : ω × α × β->O:=fun q=>gW q.1*gA q.1 q.2.1*gB q.1 q.2.2*∑ z∈Z,gC q.1 z*v q.1 q.2.2 z*r q.1 q.2.1 z*f q.2.1 q.2.2 z
  have hΔ_eq : Δ=∑ q∈T1,a1 q*b1 q:=by
   simp only [T1,sum_product]
   refine sum_congr rfl fun w _=>sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
   dsimp only [a1,b1]
   rw [mul_sum,mul_sum]
   refine sum_congr rfl fun z _=>?_
   calc
    gW w*gA w x*gB w y*gC w z*u w x y*v w y z*r w x z*f x y z
     = (gW w*gW w)*(gA w x*gA w x)*(gB w y*gB w y)*gC w z*u w x y*v w y z*r w x z*(pA x y*f x y z):=by rw [hgW2,hgA2,hgB2,hfA]
    _ = _:=by ring
  have h5:∑ q∈T1,(a1 q) ^ 2<= E1:=by
   simp only [T1,E1,sum_product]
   refine sum_le_sum fun w _=>sum_le_sum fun x _=>sum_le_sum fun y _=>?_
   have h1:(a1 (w,x,y)) ^ 2=(gW w*gA w x*gB w y*pA x y)*(u w x y) ^ 2:=by
    dsimp only [a1]
    calc _ = (gW w*gW w)*(gA w x*gA w x)*(gB w y*gB w y)*(pA x y*pA x y)*(u w x y) ^ 2:=by ring
     _ = _:=by rw [hgW2,hgA2,hgB2,hpA2]
   rw [h1]
   exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgA0 w x)) (hgB0 w y)) (hpA0 x y))
    (h0 _ (hu w x y))
  have h6:∑ q∈T1,(b1 q) ^ 2=S1:=by
   simp only [T1,S1,sum_product]
   refine sum_congr rfl fun w _=>sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
   dsimp only [b1]
   calc _ = (gW w*gW w)*(gA w x*gA w x)*(gB w y*gB w y)*(∑ z∈Z,gC w z*v w y z*r w x z*f x y z) ^ 2:=by ring
    _ = _:=by rw [hgW2,hgA2,hgB2]
  have hcs:=sum_mul_sq_le_sq_mul_sq T1 a1 b1
  rw [<- hΔ_eq,h6] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h5 (by rw [<- h6];exact sum_nonneg fun _ _=>sq_nonneg _))
 have h7:S1 ^ 2<= E2*S2c:=by
  let T2:=WW ×ˢ (Y ×ˢ (Z ×ˢ Z))
  let a2 : ω × β × γ × γ->O:=fun q=>gW q.1*gB q.1 q.2.1*gC q.1 q.2.2.1*gC q.1 q.2.2.2*pB q.2.1 q.2.2.1*pB q.2.1 q.2.2.2*v q.1 q.2.1 q.2.2.1*v q.1 q.2.1 q.2.2.2
  let b2 : ω × β × γ × γ->O:=fun q=>gW q.1*gB q.1 q.2.1*gC q.1 q.2.2.1*gC q.1 q.2.2.2*∑ x∈X,gA q.1 x*r q.1 x q.2.2.1*r q.1 x q.2.2.2*f x q.2.1 q.2.2.1*f x q.2.1 q.2.2.2
  have h8:S1=∑ q∈T2,a2 q*b2 q:=by
   simp only [T2,sum_product];dsimp only [S1]
   refine sum_congr rfl fun w _=>?_;rw [sum_comm]
   refine sum_congr rfl fun y _=>?_
   have h9:∀ x∈X,gW w*gA w x*gB w y*(∑ z∈Z,gC w z*v w y z*r w x z*f x y z) ^ 2=∑ z0∈Z,∑ z1∈Z,a2 (w,y,z0,z1)*(gW w*gB w y*gC w z0*gC w z1*(gA w x*r w x z0*r w x z1*f x y z0*f x y z1)):=by
    intro x _;rw [sq,sum_mul,mul_sum]
    refine sum_congr rfl fun z0 _=>?_;rw [mul_sum,mul_sum]
    refine sum_congr rfl fun z1 _=>?_;dsimp only [a2]
    calc
     gW w*gA w x*gB w y*(gC w z0*v w y z0*r w x z0*f x y z0*(gC w z1*v w y z1*r w x z1*f x y z1))
      = (gW w*gW w)*(gB w y*gB w y)*(gC w z0*gC w z0)*(gC w z1*gC w z1)*gA w x*v w y z0*v w y z1*r w x z0*r w x z1*(pB y z0*f x y z0)*(pB y z1*f x y z1):=by rw [hgW2,hgB2,hgC2,hgC2,hfB,hfB];ring
     _ = _:=by ring
   rw [sum_congr rfl h9,sum_comm]
   refine sum_congr rfl fun z0 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun z1 _=>?_;dsimp only [b2];rw [<- mul_sum,<- mul_sum]
  have ha:∑ q∈T2,(a2 q) ^ 2<= E2:=by
   simp only [T2,E2,sum_product]
   refine sum_le_sum fun w _=>sum_le_sum fun y _=>sum_le_sum fun z0 _=>sum_le_sum fun z1 _=>?_
   have h1:(a2 (w,y,z0,z1)) ^ 2=(gW w*gB w y*gC w z0*gC w z1*pB y z0*pB y z1)*((v w y z0) ^ 2*(v w y z1) ^ 2):=by
    dsimp only [a2]
    calc _ = (gW w*gW w)*(gB w y*gB w y)*(gC w z0*gC w z0)*(gC w z1*gC w z1)*(pB y z0*pB y z0)*(pB y z1*pB y z1)*((v w y z0) ^ 2*(v w y z1) ^ 2):=by ring
     _ = _:=by rw [hgW2,hgB2,hgC2,hgC2,hpB2,hpB2]
   rw [h1]
   exact mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgB0 w y))
     (hgC0 w z0)) (hgC0 w z1)) (hpB0 y z0)) (hpB0 y z1))
    (mul_le_one₀ (h0 _ (hv w y z0)) (sq_nonneg _) (h0 _ (hv w y z1)))
  have hb:∑ q∈T2,(b2 q) ^ 2=S2c:=by
   simp only [T2,S2c,sum_product]
   refine sum_congr rfl fun w _=>sum_congr rfl fun y _=>sum_congr rfl fun z0 _=>sum_congr rfl fun z1 _=>?_
   dsimp only [b2]
   calc _ = (gW w*gW w)*(gB w y*gB w y)*(gC w z0*gC w z0)*(gC w z1*gC w z1)*(∑ x∈X,gA w x*r w x z0*r w x z1*f x y z0*f x y z1) ^ 2:=by ring
    _ = _:=by rw [hgW2,hgB2,hgC2,hgC2]
  have hcs:=sum_mul_sq_le_sq_mul_sq T2 a2 b2
  rw [<- h8,hb] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right ha (by rw [<- hb];exact sum_nonneg fun _ _=>sq_nonneg _))
 have hc:S2c ^ 2<= E3c*I3:=by
  let T3:=WW ×ˢ (X ×ˢ (X ×ˢ (Z ×ˢ Z)))
  let a3 : ω × α × α × γ × γ->O:=fun q=>gW q.1*gA q.1 q.2.1*gA q.1 q.2.2.1*gC q.1 q.2.2.2.1*gC q.1 q.2.2.2.2*pC q.2.1 q.2.2.2.1*pC q.2.1 q.2.2.2.2*pC q.2.2.1 q.2.2.2.1*pC q.2.2.1 q.2.2.2.2*(r q.1 q.2.1 q.2.2.2.1*r q.1 q.2.1 q.2.2.2.2*r q.1 q.2.2.1 q.2.2.2.1*r q.1 q.2.2.1 q.2.2.2.2)
  let b3 : ω × α × α × γ × γ->O:=fun q=>gW q.1*gA q.1 q.2.1*gA q.1 q.2.2.1*gC q.1 q.2.2.2.1*gC q.1 q.2.2.2.2*∑ y∈Y,gB q.1 y*f q.2.1 y q.2.2.2.1*f q.2.1 y q.2.2.2.2*f q.2.2.1 y q.2.2.2.1*f q.2.2.1 y q.2.2.2.2
  have hd:S2c=∑ q∈T3,a3 q*b3 q:=by
   simp only [T3,sum_product];dsimp only [S2c]
   refine sum_congr rfl fun w _=>?_
   have h9:∀ y∈Y,∑ z0∈Z,∑ z1∈Z,gW w*gB w y*gC w z0*gC w z1*(∑ x∈X,gA w x*r w x z0*r w x z1*f x y z0*f x y z1) ^ 2=∑ x0∈X,∑ x1∈X,∑ z0∈Z,∑ z1∈Z,a3 (w,x0,x1,z0,z1)*(gW w*gA w x0*gA w x1*gC w z0*gC w z1*(gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1)):=by
    intro y _
    have h1:∀ z0∈Z,∀ z1∈Z,gW w*gB w y*gC w z0*gC w z1*(∑ x∈X,gA w x*r w x z0*r w x z1*f x y z0*f x y z1) ^ 2=∑ x0∈X,∑ x1∈X,a3 (w,x0,x1,z0,z1)*(gW w*gA w x0*gA w x1*gC w z0*gC w z1*(gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1)):=by
     intro z0 _ z1 _;rw [sq,sum_mul,mul_sum]
     refine sum_congr rfl fun x0 _=>?_;rw [mul_sum,mul_sum]
     refine sum_congr rfl fun x1 _=>?_;dsimp only [a3]
     calc
      gW w*gB w y*gC w z0*gC w z1*(gA w x0*r w x0 z0*r w x0 z1*f x0 y z0*f x0 y z1*(gA w x1*r w x1 z0*r w x1 z1*f x1 y z0*f x1 y z1))
       = (gW w*gW w)*(gA w x0*gA w x0)*(gA w x1*gA w x1)*(gC w z0*gC w z0)*(gC w z1*gC w z1)*gB w y*(r w x0 z0*r w x0 z1*r w x1 z0*r w x1 z1)*(pC x0 z0*f x0 y z0)*(pC x0 z1*f x0 y z1)*(pC x1 z0*f x1 y z0)*(pC x1 z1*f x1 y z1):=by
         rw [hgW2,hgA2,hgA2,hgC2,hgC2,hfC,hfC,hfC,hfC];ring
      _ = _:=by ring
    have h2:∀ z0∈Z,∑ z1∈Z,∑ x0∈X,∑ x1∈X,a3 (w,x0,x1,z0,z1)*(gW w*gA w x0*gA w x1*gC w z0*gC w z1*(gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1))=∑ x0∈X,∑ x1∈X,∑ z1∈Z,a3 (w,x0,x1,z0,z1)*(gW w*gA w x0*gA w x1*gC w z0*gC w z1*(gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1)):=by
     intro z0 _;rw [sum_comm];exact sum_congr rfl fun _ _=>sum_comm
    rw [sum_congr rfl fun z0 hz0=>sum_congr rfl fun z1 hz1=>h1 z0 hz0 z1 hz1,sum_congr rfl h2,sum_comm]
    exact sum_congr rfl fun _ _=>sum_comm
   rw [sum_congr rfl h9,sum_comm]
   refine sum_congr rfl fun x0 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun x1 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun z0 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun z1 _=>?_;dsimp only [b3];rw [<- mul_sum,<- mul_sum]
  have he:∑ q∈T3,(a3 q) ^ 2<= E3c:=by
   simp only [T3,E3c,sum_product]
   refine sum_le_sum fun w _=>sum_le_sum fun x0 _=>sum_le_sum fun x1 _=>sum_le_sum fun z0 _=>sum_le_sum fun z1 _=>?_
   have h1:(a3 (w,x0,x1,z0,z1)) ^ 2=(gW w*gA w x0*gA w x1*gC w z0*gC w z1*pC x0 z0*pC x0 z1*pC x1 z0*pC x1 z1)*(((r w x0 z0) ^ 2*(r w x0 z1) ^ 2)*((r w x1 z0) ^ 2*(r w x1 z1) ^ 2)):=by
    dsimp only [a3]
    calc _ = (gW w*gW w)*(gA w x0*gA w x0)*(gA w x1*gA w x1)*(gC w z0*gC w z0)*(gC w z1*gC w z1)*(pC x0 z0*pC x0 z0)*(pC x0 z1*pC x0 z1)*(pC x1 z0*pC x1 z0)*(pC x1 z1*pC x1 z1)*(((r w x0 z0) ^ 2*(r w x0 z1) ^ 2)*((r w x1 z0) ^ 2*(r w x1 z1) ^ 2)):=by ring
     _ = _:=by rw [hgW2,hgA2,hgA2,hgC2,hgC2,hpC2,hpC2,hpC2,hpC2]
   rw [h1]
   exact mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
     (hgW0 w) (hgA0 w x0)) (hgA0 w x1)) (hgC0 w z0)) (hgC0 w z1))
     (hpC0 x0 z0)) (hpC0 x0 z1)) (hpC0 x1 z0)) (hpC0 x1 z1))
    (mul_le_one₀ (mul_le_one₀ (h0 _ (hr w x0 z0)) (sq_nonneg _) (h0 _ (hr w x0 z1)))
     (mul_nonneg (sq_nonneg _) (sq_nonneg _))
     (mul_le_one₀ (h0 _ (hr w x1 z0)) (sq_nonneg _) (h0 _ (hr w x1 z1))))
  have hf:∑ q∈T3,(b3 q) ^ 2=I3:=by
   simp only [T3,sum_product]
   have hg:∀ w∈WW,∀ x0∈X,∀ x1∈X,∀ z0∈Z,∀ z1∈Z,(b3 (w,x0,x1,z0,z1)) ^ 2=∑ y0∈Y,∑ y1∈Y,(gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1):=by
    intro w _ x0 _ x1 _ z0 _ z1 _;dsimp only [b3]
    have hsq':(gW w*gA w x0*gA w x1*gC w z0*gC w z1*∑ y∈Y,gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1) ^ 2=gW w*gA w x0*gA w x1*gC w z0*gC w z1*(∑ y∈Y,gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1) ^ 2:=by
     calc _ = (gW w*gW w)*(gA w x0*gA w x0)*(gA w x1*gA w x1)*(gC w z0*gC w z0)*(gC w z1*gC w z1)*(∑ y∈Y,gB w y*f x0 y z0*f x0 y z1*f x1 y z0*f x1 y z1) ^ 2:=by ring
      _ = _:=by rw [hgW2,hgA2,hgA2,hgC2,hgC2]
    rw [hsq',sq,sum_mul,mul_sum]
    refine sum_congr rfl fun y0 _=>?_;rw [mul_sum,mul_sum]
    exact sum_congr rfl fun y1 _=>by ring
   have hL:(∑ w∈WW,∑ x0∈X,∑ x1∈X,∑ z0∈Z,∑ z1∈Z,(b3 (w,x0,x1,z0,z1)) ^ 2)=∑ w∈WW,∑ x0∈X,∑ x1∈X,∑ y0∈Y,∑ y1∈Y,∑ z0∈Z,∑ z1∈Z,(gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1):=by
    refine sum_congr rfl fun w hw=>sum_congr rfl fun x0 hx0=>sum_congr rfl fun x1 hx1=>?_
    have h1:∀ z0∈Z,∑ z1∈Z,(b3 (w,x0,x1,z0,z1)) ^ 2=∑ y0∈Y,∑ y1∈Y,∑ z1∈Z,(gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f x0 y0 z0*f x0 y0 z1*f x0 y1 z0*f x0 y1 z1*f x1 y0 z0*f x1 y0 z1*f x1 y1 z0*f x1 y1 z1):=by
     intro z0 hz0
     rw [sum_congr rfl fun z1 hz1=>hg w hw x0 hx0 x1 hx1 z0 hz0 z1 hz1,sum_comm]
     exact sum_congr rfl fun _ _=>sum_comm
    rw [sum_congr rfl h1,sum_comm]
    exact sum_congr rfl fun _ _=>sum_comm
   rw [hL,sum_comm]
   refine sum_congr rfl fun x0 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun x1 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun y0 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun y1 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun z0 _=>?_;rw [sum_comm]
   refine sum_congr rfl fun z1 _=>?_;rw [<- sum_mul]
  have hcs:=sum_mul_sq_le_sq_mul_sq T3 a3 b3
  rw [<- hd,hf] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right he (by rw [<- hf];exact sum_nonneg fun _ _=>sq_nonneg _))
 have hi:0<= E1:=sum_nonneg fun w _=>sum_nonneg fun x _=>sum_nonneg fun y _=>mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgA0 w x)) (hgB0 w y)) (hpA0 x y)
 have hj:0<= E2:=sum_nonneg fun w _=>sum_nonneg fun y _=>sum_nonneg fun z0 _=>sum_nonneg fun z1 _=>mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgB0 w y))
    (hgC0 w z0)) (hgC0 w z1)) (hpB0 y z0)) (hpB0 y z1)
 have h1 : Δ ^ 8<= (E1*S1) ^ 4:=by
  rw [show Δ ^ 8=(Δ ^ 2) ^ 4 by ring];exact pow_le_pow_left₀ (sq_nonneg _) h4 4
 have h2:(E1*S1) ^ 4<= E1 ^ 4*(E2*S2c) ^ 2:=by
  rw [mul_pow,show S1 ^ 4=(S1 ^ 2) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h7 2) (pow_nonneg hi 4)
 have h3:E1 ^ 4*(E2*S2c) ^ 2<= E1 ^ 4*E2 ^ 2*E3c*I3:=by
  rw [mul_pow,show E1 ^ 4*E2 ^ 2*E3c*I3=E1 ^ 4*(E2 ^ 2*(E3c*I3)) by ring]
  exact mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hc (pow_nonneg hj 2)) (pow_nonneg hi 4)
 exact h1.trans (h2.trans h3)
noncomputable def jG {m n t : ℕ} (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (i0 j0 k0:Fin m) (SW:List (Fin m × Fin m)) (w:{w:Fin m // w≠i0/\w≠j0/\w≠k0}->Fin n):O:=(SW.map fun e=>if h1:e.1≠i0/\e.1≠j0/\e.1≠k0 then if h2:e.2≠i0/\e.2≠j0/\e.2≠k0 then x9 χ (col e.1 e.2) (w ⟨e.1,h1⟩) (w ⟨e.2,h2⟩) else 0 else 0).prod
noncomputable def jH {m n t : ℕ} (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (i0 j0 k0:Fin m) (L:List (Fin m × Fin m)) (w:{w:Fin m // w≠i0/\w≠j0/\w≠k0}->Fin n) (val:Fin n):O:=(L.map fun e=>if h1:e.1≠i0/\e.1≠j0/\e.1≠k0 then x9 χ (col e.1 e.2) (w ⟨e.1,h1⟩) val else if h2:e.2≠i0/\e.2≠j0/\e.2≠k0 then x9 χ (col e.1 e.2) val (w ⟨e.2,h2⟩) else 0).prod
lemma jI {m n t r : ℕ} (V:Fin m->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (S2:List (Fin m × Fin m)) (hS2_lt:∀ e∈S2,e.1< e.2) (η : O) (hη : 0<= η) (hS2_reg:∀ e∈S2,zc χ (col e.1 e.2) (V e.1) (V e.2) η) (i0 j0 k0:Fin m) (SW:List (Fin m × Fin m)) (hSW_nd:SW.Nodup) (hSW:∀ e∈SW,e∈S2/\e.1≠i0/\e.1≠j0/\e.1≠k0/\e.2≠i0/\e.2≠j0/\e.2≠k0) (tgt:Fin r->Fin m) (htgt:∀ u,tgt u=i0\/tgt u=j0\/tgt u=k0) (S_arm:Fin r->List (Fin m × Fin m)) (hSarm_nd:∀ u,(S_arm u).Nodup) (hSarm:∀ u,∀ e∈S_arm u,e∈S2/\((e.1=tgt u/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=tgt u/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (extra:List (Fin r × Fin r)) (hex_nd:extra.Nodup) (hex_mem:∀ p∈extra,(tgt p.1,tgt p.2)∈S2) :
  let W:={w:Fin m // w≠i0/\w≠j0/\w≠k0}
  let WW:=Fintype.piFinset (fun w:W=>V w.1)
  let BR:=Fintype.piFinset (fun u:Fin r=>V (tgt u))
  let gW:=jG χ col i0 j0 k0 SW
  let gArm:(u:Fin r)->(W->Fin n)->Fin n->O:=fun u=>jH χ col i0 j0 k0 (S_arm u)
  let DW:=(SW.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Darm:=∏ u:Fin r,((S_arm u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Dex:=(extra.map fun p=>za χ (col (tgt p.1) (tgt p.2)) (V (tgt p.1)) (V (tgt p.2))).prod
  let VW:=∏ u:W,((V u.1).card:O)
  let VR:=∏ u:Fin r,((V (tgt u)).card:O)
  let Ltot : ℕ:=SW.length+(∑ u:Fin r,(S_arm u).length)+extra.length
  (|∑ b∈BR,(∑ w∈WW,gW w*∏ u:Fin r,gArm u w (b u))*(extra.map fun p=>x9 χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod -
   DW*Darm*Dex*(VW*VR)|<= (Ltot:O)*η*(VW*VR)) ∧
  (extra=[]->∑ b∈BR,(∑ w∈WW,gW w*∏ u:Fin r,gArm u w (b u)) ^ 2<= ((DW*Darm) ^ 2+2*(Ltot:O)*η)*(VW ^ 2*VR)):=by
 classical
 intro W WW BR gW gArm DW Darm Dex VW VR Ltot
 let π : W ⊕ Fin r->Fin m:=Sum.elim Subtype.val tgt
 let mkW:Fin m->Option W:=fun v=>if h:v≠i0/\v≠j0/\v≠k0 then some ⟨v,h⟩ else none
 let E_W:List ((W ⊕ Fin r) × (W ⊕ Fin r)):=SW.pmap (fun e he=>(Sum.inl ⟨e.1,(hSW e he).2.1,(hSW e he).2.2.1,(hSW e he).2.2.2.1⟩,Sum.inl ⟨e.2,(hSW e he).2.2.2.2.1,(hSW e he).2.2.2.2.2.1,(hSW e he).2.2.2.2.2.2⟩)) (fun _ h=>h)
 let E_arm:Fin r->List ((W ⊕ Fin r) × (W ⊕ Fin r)):=fun u=>(S_arm u).pmap (fun e he=>if h1:e.1≠i0/\e.1≠j0/\e.1≠k0 then (Sum.inl ⟨e.1,h1⟩,Sum.inr u)
   else (Sum.inr u,Sum.inl ⟨e.2,by
    rcases (hSarm u e he).2 with ⟨_,h⟩ | ⟨_,h⟩
    . exact h
    . exact absurd h h1⟩)) (fun _ h=>h)
 let E_ex:List ((W ⊕ Fin r) × (W ⊕ Fin r)):=extra.map fun p=>(Sum.inr p.1,Sum.inr p.2)
 let E_arms:List ((W ⊕ Fin r) × (W ⊕ Fin r)):=(List.finRange r).flatMap E_arm
 let E_all:List ((W ⊕ Fin r) × (W ⊕ Fin r)):=E_W ++ E_arms ++ E_ex
 have h0:∀ p∈E_W,(π p.1,π p.2)∈S2/\(∃ w,p.1=Sum.inl w)/\(∃ w,p.2=Sum.inl w):=by
  intro p hp;obtain ⟨e,he,rfl⟩:=List.mem_pmap.mp hp
  exact ⟨(hSW e he).1,⟨_,rfl⟩,⟨_,rfl⟩⟩
 have h3:∀ u,∀ p∈E_arm u,(π p.1,π p.2)∈S2/\((p.1=Sum.inr u/\∃ w,p.2=Sum.inl w)\/(p.2=Sum.inr u/\∃ w,p.1=Sum.inl w)):=by
  intro u p hp;obtain ⟨e,he,rfl⟩:=List.mem_pmap.mp hp
  have htu:=htgt u
  split_ifs with h1
  .
   have h2:e.2=tgt u:=by rcases (hSarm u e he).2 with ⟨h,_⟩ | ⟨h,_⟩;exact absurd h1 (by rw [h];tauto);exact h
   exact ⟨by simpa [π,<- h2] using (hSarm u e he).1,Or.inr ⟨rfl,_,rfl⟩⟩
  .
   have h2:e.1=tgt u:=by rcases (hSarm u e he).2 with ⟨h,_⟩ | ⟨h,_⟩;exact h;exact absurd h1 (by tauto)
   exact ⟨by simpa [π,<- h2] using (hSarm u e he).1,Or.inl ⟨rfl,_,rfl⟩⟩
 have h4:∀ p∈E_ex,(π p.1,π p.2)∈S2/\(∃ u,p.1=Sum.inr u)/\(∃ u,p.2=Sum.inr u):=by
  intro p hp;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  exact ⟨hex_mem q hq,⟨q.1,rfl⟩,⟨q.2,rfl⟩⟩
 have h5:∀ p∈E_all,(π p.1,π p.2)∈S2:=by
  intro p hp;simp only [E_all,E_arms,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and] at hp
  rcases hp with (h | ⟨u,h⟩) | h
  . exact (h0 p h).1
  . exact (h3 u p h).1
  . exact (h4 p h).1
 have h6:E_W.Nodup:=by
  refine List.Nodup.pmap (fun e1 h1 e2 h2 heq=>?_) hSW_nd
  exact Prod.ext (congrArg (fun p:(W ⊕ Fin r) × (W ⊕ Fin r)=>π p.1) heq)
   (congrArg (fun p:(W ⊕ Fin r) × (W ⊕ Fin r)=>π p.2) heq)
 have h7:∀ u,(E_arm u).Nodup:=fun u=>by
  have htu:=htgt u
  refine List.Nodup.pmap (fun e1 h1 e2 h2 heq=>?_) (hSarm_nd u)
  have hπ1:∀ (e:Fin m × Fin m) (he:e∈S_arm u),π (if h:e.1≠i0/\e.1≠j0/\e.1≠k0 then (Sum.inl (⟨e.1,h⟩ : W),Sum.inr u)
     else (Sum.inr u,Sum.inl (⟨e.2,by rcases (hSarm u e he).2 with ⟨_,h'⟩ | ⟨_,h'⟩;exact h';exact absurd h' h⟩ : W))).1=e.1 ∧
    π (if h:e.1≠i0/\e.1≠j0/\e.1≠k0 then (Sum.inl (⟨e.1,h⟩ : W),Sum.inr u)
     else (Sum.inr u,Sum.inl (⟨e.2,by rcases (hSarm u e he).2 with ⟨_,h'⟩ | ⟨_,h'⟩;exact h';exact absurd h' h⟩ : W))).2=e.2:=by
   intro e he;split_ifs with h
   .
    rcases (hSarm u e he).2 with ⟨he1,_⟩ | ⟨he2,_⟩
    . exact absurd h (by rw [he1];tauto)
    . exact ⟨rfl,he2.symm⟩
   .
    rcases (hSarm u e he).2 with ⟨he1,_⟩ | ⟨_,h'⟩
    . exact ⟨he1.symm,rfl⟩
    . exact absurd h' h
  have hf:=congrArg (fun p:(W ⊕ Fin r) × (W ⊕ Fin r)=>π p.1) heq
  have hs:=congrArg (fun p:(W ⊕ Fin r) × (W ⊕ Fin r)=>π p.2) heq
  rw [(hπ1 e1 h1).1,(hπ1 e2 h2).1] at hf;rw [(hπ1 e1 h1).2,(hπ1 e2 h2).2] at hs
  exact Prod.ext hf hs
 have h8:E_arms.Nodup:=by
  rw [List.nodup_flatMap]
  refine ⟨fun u _=>h7 u,(List.nodup_finRange r).imp fun {u1 u2} hne p hp1 hp2=>?_⟩
  rcases (h3 u1 p hp1).2 with ⟨h1,_,hw1⟩ | ⟨h1,_,hw1⟩ <;>
   rcases (h3 u2 p hp2).2 with ⟨h2,_,hw2⟩ | ⟨h2,_,hw2⟩
  . exact hne (Sum.inr.inj (h1.symm.trans h2))
  . exact nomatch (h1.symm.trans hw2)
  . exact nomatch (h2.symm.trans hw1)
  . exact hne (Sum.inr.inj (h1.symm.trans h2))
 have h9:E_ex.Nodup:=hex_nd.map fun p1 p2 h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))
 have ha:E_all.Nodup:=by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h6,h8,?_⟩,h9,?_⟩
  .
   intro p hp1 q hp2 hpq;subst hpq
   obtain ⟨_,⟨_,h1⟩,⟨_,h2⟩⟩:=h0 p hp1
   obtain ⟨u,_,hu⟩:=List.mem_flatMap.mp hp2
   rcases (h3 u p hu).2 with ⟨h,_⟩ | ⟨h,_⟩
   . exact nomatch (h1.symm.trans h)
   . exact nomatch (h2.symm.trans h)
  .
   intro p hp1 q hp2 hpq;subst hpq
   obtain ⟨_,⟨_,h1⟩,⟨_,h2⟩⟩:=h4 p hp2
   rcases List.mem_append.mp hp1 with h | h
   . obtain ⟨_,⟨_,hw⟩,_⟩:=h0 p h;exact nomatch (hw.symm.trans h1)
   .
    obtain ⟨u,_,hu⟩:=List.mem_flatMap.mp h
    rcases (h3 u p hu).2 with ⟨_,_,hw⟩ | ⟨_,_,hw⟩
    . exact nomatch (hw.symm.trans h2)
    . exact nomatch (hw.symm.trans h1)
 have hb:E_all.length=Ltot:=by
  simp only [E_all,E_W,E_arms,E_arm,E_ex,Ltot,List.length_append,List.length_pmap,List.length_map,List.length_flatMap]
  congr 2
 have hc:(E_all.map fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod=DW*Darm*Dex:=by
  simp only [E_all,List.map_append,List.prod_append]
  have hW:(E_W.map fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod=DW:=by
   dsimp only [E_W,DW];congr 1
   exact jx _ _ _ _ fun _ _=>rfl
  have hA:(E_arms.map fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod=Darm:=by
   dsimp only [E_arms,Darm]
   rw [List.map_flatMap,jw]
   have h1:∀ u:Fin r,((E_arm u).map fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod=((S_arm u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod:=fun u=>by
    have htu:=htgt u
    dsimp only [E_arm];congr 1
    refine jx _ _ _ _ fun e he=>?_
    split_ifs with h1
    . rcases (hSarm u e he).2 with ⟨he1,_⟩ | ⟨he2,_⟩;exact absurd h1 (by rw [he1];tauto);simp [π,<- he2]
    . rcases (hSarm u e he).2 with ⟨he1,_⟩ | ⟨_,h'⟩;simp [π,<- he1];exact absurd h' h1
   simp only [h1]
   exact (Fin.prod_univ_def _).symm
  have hX:(E_ex.map fun e=>za χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod=Dex:=by
   simp [E_ex,Dex,π,Function.comp_def]
  rw [hW,hA,hX]
 have hd:∀ (w:W->Fin n) (b:Fin r->Fin n),(E_all.map fun e=>x9 χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod=gW w*(∏ u:Fin r,gArm u w (b u))*(extra.map fun p=>x9 χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod:=by
  intro w b
  simp only [E_all,List.map_append,List.prod_append]
  have hW:(E_W.map fun e=>x9 χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod=gW w:=by
   dsimp only [E_W,gW,jG];congr 1
   refine jx _ _ _ _ fun e he=>?_
   have m:=hSW e he
   have h1:e.1≠i0/\e.1≠j0/\e.1≠k0:=⟨m.2.1,m.2.2.1,m.2.2.2.1⟩
   have h2:e.2≠i0/\e.2≠j0/\e.2≠k0:=⟨m.2.2.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2⟩
   simp [π,h1,h2]
  have hA:(E_arms.map fun e=>x9 χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod=∏ u:Fin r,gArm u w (b u):=by
   dsimp only [E_arms]
   rw [List.map_flatMap,jw]
   have h1:∀ u:Fin r,((E_arm u).map fun e=>x9 χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod=gArm u w (b u):=fun u=>by
    have htu:=htgt u
    dsimp only [E_arm,gArm,jH];congr 1
    refine jx _ _ _ _ fun e he=>?_
    by_cases h1:e.1≠i0/\e.1≠j0/\e.1≠k0
    .
     rw [dif_pos h1,dif_pos h1]
     rcases (hSarm u e he).2 with ⟨he1,_⟩ | ⟨he2,_⟩
     . exact absurd h1 (by rw [he1];tauto)
     . simp [π,<- he2]
    .
     rcases (hSarm u e he).2 with ⟨he1,h2⟩ | ⟨_,h'⟩
     . rw [dif_neg h1,dif_neg h1,dif_pos h2];simp [π,<- he1]
     . exact absurd h' h1
   simp only [h1]
   exact (Fin.prod_univ_def _).symm
  have hX:(E_ex.map fun e=>x9 χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod=(extra.map fun p=>x9 χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod:=by
   simp [E_ex,π,Function.comp_def]
  rw [hW,hA,hX]
 constructor
 .
  have hg:=jE V χ col S2 η hη hS2_reg π E_all
   (fun e he=>hS2_lt _ (h5 e he)) ha h5
  have hh:(∏ u:W ⊕ Fin r,((V (π u)).card:O))=VW*VR:=by
   rw [Fintype.prod_sum_type];rfl
  have hi:(fun u:W ⊕ Fin r=>V (π u))=Sum.elim (fun w:W=>V w.1) (fun u:Fin r=>V (tgt u)):=by
   funext u;cases u <;> rfl
  have hj:(∑ x∈Fintype.piFinset (fun u:W ⊕ Fin r=>V (π u)),(E_all.map fun e=>x9 χ (col (π e.1) (π e.2)) (x e.1) (x e.2)).prod)=∑ b∈BR,(∑ w∈WW,gW w*∏ u:Fin r,gArm u w (b u))*(extra.map fun p=>x9 χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod:=by
   rw [hi,ju,sum_comm]
   refine sum_congr rfl fun b _=>?_
   rw [sum_mul];exact sum_congr rfl fun w _=>hd w b
  rwa [hj,hc,hh,hb] at hg
 .
  intro hex_nil
  let π2:(W ⊕ W) ⊕ Fin r->Fin m:=Sum.elim (Sum.elim Subtype.val Subtype.val) tgt
  let embL:W ⊕ Fin r->(W ⊕ W) ⊕ Fin r:=Sum.map Sum.inl id
  let embR:W ⊕ Fin r->(W ⊕ W) ⊕ Fin r:=Sum.map Sum.inr id
  have hπL:∀ u,π2 (embL u)=π u:=fun u=>by cases u <;> rfl
  have hπR:∀ u,π2 (embR u)=π u:=fun u=>by cases u <;> rfl
  let E2:=(E_all.map fun e=>(embL e.1,embL e.2)) ++ (E_all.map fun e=>(embR e.1,embR e.2))
  have hk:∀ p∈E_all,(∃ w,p.1=Sum.inl w)\/(∃ w,p.2=Sum.inl w):=by
   intro p hp;simp only [E_all,E_ex,hex_nil,List.map_nil,List.append_nil,List.mem_append,E_arms,List.mem_flatMap,List.mem_finRange,true_and] at hp
   rcases hp with h | ⟨u,h⟩
   . exact Or.inl (h0 p h).2.1
   . rcases (h3 u p h).2 with ⟨_,w⟩ | ⟨_,w⟩;exact Or.inr w;exact Or.inl w
  have hl:E2.Nodup:=by
   have hm:Function.Injective (fun e:(W ⊕ Fin r) × (W ⊕ Fin r)=>(embL e.1,embL e.2)):=fun e1 e2 h=>Prod.ext (Sum.map_injective.mpr ⟨Sum.inl_injective,Function.injective_id⟩ (congrArg Prod.fst h))
     (Sum.map_injective.mpr ⟨Sum.inl_injective,Function.injective_id⟩ (congrArg Prod.snd h))
   have hn:Function.Injective (fun e:(W ⊕ Fin r) × (W ⊕ Fin r)=>(embR e.1,embR e.2)):=fun e1 e2 h=>Prod.ext (Sum.map_injective.mpr ⟨Sum.inr_injective,Function.injective_id⟩ (congrArg Prod.fst h))
     (Sum.map_injective.mpr ⟨Sum.inr_injective,Function.injective_id⟩ (congrArg Prod.snd h))
   refine List.nodup_append.mpr ⟨ha.map hm,ha.map hn,fun p hp1 q hp2 hpq=>?_⟩
   subst hpq
   obtain ⟨e1,he1,rfl⟩:=List.mem_map.mp hp1
   obtain ⟨e2,_,heq⟩:=List.mem_map.mp hp2
   rcases hk e1 he1 with ⟨w,hw⟩ | ⟨w,hw⟩
   .
    have h1:=congrArg Prod.fst heq;rw [hw] at h1
    cases h2:e2.1 with
    | inl _=>rw [h2] at h1;exact nomatch (Sum.inl.inj h1)
    | inr _=>rw [h2] at h1;exact nomatch h1
   .
    have h1:=congrArg Prod.snd heq;rw [hw] at h1
    cases h2:e2.2 with
    | inl _=>rw [h2] at h1;exact nomatch (Sum.inl.inj h1)
    | inr _=>rw [h2] at h1;exact nomatch h1
  have ho:∀ e∈E2,(π2 e.1,π2 e.2)∈S2:=by
   intro e he;rcases List.mem_append.mp he with h | h
   . obtain ⟨e',he',rfl⟩:=List.mem_map.mp h;rw [hπL,hπL];exact h5 e' he'
   . obtain ⟨e',he',rfl⟩:=List.mem_map.mp h;rw [hπR,hπR];exact h5 e' he'
  have hg:=jE V χ col S2 η hη hS2_reg π2 E2
   (fun e he=>hS2_lt _ (ho e he)) hl ho
  have hh:(∏ u:(W ⊕ W) ⊕ Fin r,((V (π2 u)).card:O))=VW ^ 2*VR:=by
   rw [Fintype.prod_sum_type,Fintype.prod_sum_type];dsimp only [π2,VW,VR];simp [sq]
  have hr:(E2.map fun e=>za χ (col (π2 e.1) (π2 e.2)) (V (π2 e.1)) (V (π2 e.2))).prod=(DW*Darm) ^ 2:=by
   simp only [E2,List.map_append,List.map_map,List.prod_append,Function.comp_def,hπL,hπR]
   rw [hc];simp [Dex,hex_nil,sq]
  have hj:(∑ x∈Fintype.piFinset (fun u:(W ⊕ W) ⊕ Fin r=>V (π2 u)),(E2.map fun e=>x9 χ (col (π2 e.1) (π2 e.2)) (x e.1) (x e.2)).prod)=∑ b∈BR,(∑ w∈WW,gW w*∏ u:Fin r,gArm u w (b u)) ^ 2:=by
   have hi:(fun u:(W ⊕ W) ⊕ Fin r=>V (π2 u))=Sum.elim (Sum.elim (fun w:W=>V w.1) (fun w:W=>V w.1)) (fun u:Fin r=>V (tgt u)):=by
    funext u;cases u with | inl u'=>cases u' <;> rfl | inr _=>rfl
   rw [hi,ju,sum_comm]
   refine sum_congr rfl fun b _=>?_
   rw [ju]
   have hpt:∀ w1∈WW,∀ w2∈WW,(E2.map fun e=>x9 χ (col (π2 e.1) (π2 e.2))
      (Sum.elim (Sum.elim w1 w2) b e.1) (Sum.elim (Sum.elim w1 w2) b e.2)).prod =
     (gW w1*∏ u:Fin r,gArm u w1 (b u))*(gW w2*∏ u:Fin r,gArm u w2 (b u)):=by
    intro w1 _ w2 _
    simp only [E2,List.map_append,List.map_map,List.prod_append,Function.comp_def,hπL,hπR]
    have hL1:∀ u,Sum.elim (Sum.elim w1 w2) b (embL u)=Sum.elim w1 b u:=fun u=>by cases u <;> rfl
    have hR1:∀ u,Sum.elim (Sum.elim w1 w2) b (embR u)=Sum.elim w2 b u:=fun u=>by cases u <;> rfl
    simp only [hL1,hR1,hd,hex_nil,List.map_nil,List.prod_nil,mul_one]
   rw [sum_congr rfl fun w1 hw1=>sum_congr rfl fun w2 hw2=>hpt w1 hw1 w2 hw2]
   simp only [<- mul_sum,<- sum_mul,sq]
  have ht:(E2.length:O)=2*(Ltot:O):=by
   have:E2.length=2*Ltot:=by simp [E2,hb];omega
   exact_mod_cast this
  rw [hj,hr,hh,ht] at hg
  linarith [(abs_le.mp hg).2]
lemma jJ {m n t : ℕ} (V:Fin m->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (S2:List (Fin m × Fin m)) (hS2_lt:∀ e∈S2,e.1< e.2) (η : O) (hη : 0<= η) (hS2_reg:∀ e∈S2,zc χ (col e.1 e.2) (V e.1) (V e.2) η) (i0 j0 k0:Fin m) (SW Sa Sb Sc:List (Fin m × Fin m)) (hnd_SW:SW.Nodup) (hnd_Sa:Sa.Nodup) (hnd_Sb:Sb.Nodup) (hnd_Sc:Sc.Nodup) (hSW_ok:∀ e∈SW,e∈S2/\e.1≠i0/\e.1≠j0/\e.1≠k0/\e.2≠i0/\e.2≠j0/\e.2≠k0) (hSa_ok:∀ e∈Sa,e∈S2/\((e.1=i0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=i0/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (hSb_ok:∀ e∈Sb,e∈S2/\((e.1=j0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=j0/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (hSc_ok:∀ e∈Sc,e∈S2/\((e.1=k0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=k0/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (hlen_sum:SW.length+Sa.length+Sb.length+Sc.length<= S2.length) (hij_S2:(i0,j0)∈S2) (hjk_S2:(j0,k0)∈S2) (hik_S2:(i0,k0)∈S2) :
  let W:={w:Fin m // w≠i0/\w≠j0/\w≠k0}
  let WW:=Fintype.piFinset (fun w:W=>V w.1)
  let gW:=jG χ col i0 j0 k0 SW
  let gA:=jH χ col i0 j0 k0 Sa;let gB:=jH χ col i0 j0 k0 Sb;let gC:=jH χ col i0 j0 k0 Sc
  let DW:=(SW.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Da:=(Sa.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Db:=(Sb.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Dc:=(Sc.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let dab:=za χ (col i0 j0) (V i0) (V j0)
  let dbc:=za χ (col j0 k0) (V j0) (V k0)
  let dac:=za χ (col i0 k0) (V i0) (V k0)
  let VW:O:=∏ u:W,((V u.1).card:O)
  let Xc:O:=((V i0).card:O);let Yc:O:=((V j0).card:O);let Zc:O:=((V k0).card:O)
  ((∑ w∈WW,∑ x∈V i0,∑ y∈V j0,gW w*gA w x*gB w y*x9 χ (col i0 j0) x y)<= (DW*Da*Db*dab+((S2.length:O)+1)*η)*(VW*Xc*Yc)) ∧
  ((∑ w∈WW,∑ y∈V j0,∑ z0∈V k0,∑ z1∈V k0,gW w*gB w y*gC w z0*gC w z1*x9 χ (col j0 k0) y z0*x9 χ (col j0 k0) y z1)<= (DW*Db*Dc ^ 2*dbc ^ 2+2*((S2.length:O)+1)*η)*(VW*Yc*Zc ^ 2)) ∧
  ((∑ w∈WW,∑ x0∈V i0,∑ x1∈V i0,∑ z0∈V k0,∑ z1∈V k0,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1)<= (DW*Da ^ 2*Dc ^ 2*dac ^ 4+4*((S2.length:O)+1)*η)*(VW*Xc ^ 2*Zc ^ 2)):=by
 classical
 intro W WW gW gA gB gC DW Da Db Dc dab dbc dac VW Xc Yc Zc
 have h0:0<= VW:=prod_nonneg fun _ _=>Nat.cast_nonneg _
 have h4:0<= Xc:=Nat.cast_nonneg _;have h5:0<= Yc:=Nat.cast_nonneg _;have h6:0<= Zc:=Nat.cast_nonneg _
 have h7:Fintype.piFinset (fun w:W=>V w.1)=WW:=rfl
 have h8:jG χ col i0 j0 k0 SW=gW:=rfl
 have h9:(SW.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod=DW:=rfl
 have ha:(∏ u:W,((V u.1).card:O))=VW:=rfl
 refine ⟨?_,?_,?_⟩
 .
  have hbl:=(jI V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
   ![i0,j0] (fun u=>by fin_cases u;exact Or.inl rfl;exact Or.inr (Or.inl rfl))
   ![Sa,Sb] (fun u=>by fin_cases u;exact hnd_Sa;exact hnd_Sb)
   (fun u=>by fin_cases u;exact hSa_ok;exact hSb_ok)
   [(0,1)] (by simp) (by simp;exact hij_S2)).1
  have hb:(∑ b2∈Fintype.piFinset (fun u:Fin 2=>V (![i0,j0] u)),(∑ w∈WW,gW w*∏ u:Fin 2,jH χ col i0 j0 k0 (![Sa,Sb] u) w (b2 u))*([(0,1)].map fun p:Fin 2 × Fin 2=>x9 χ (col (![i0,j0] p.1) (![i0,j0] p.2)) (b2 p.1) (b2 p.2)).prod)=∑ w∈WW,∑ x∈V i0,∑ y∈V j0,gW w*gA w x*gB w y*x9 χ (col i0 j0) x y:=by
   have hc:(∑ b2∈Fintype.piFinset (fun u:Fin 2=>V (![i0,j0] u)),(∑ w∈WW,gW w*∏ u:Fin 2,jH χ col i0 j0 k0 (![Sa,Sb] u) w (b2 u))*([(0,1)].map fun p:Fin 2 × Fin 2=>x9 χ (col (![i0,j0] p.1) (![i0,j0] p.2)) (b2 p.1) (b2 p.2)).prod)=∑ p∈V i0 ×ˢ V j0,(∑ w∈WW,gW w*gA w p.1*gB w p.2)*x9 χ (col i0 j0) p.1 p.2:=by
    refine sum_bij (fun b2 _=>(b2 0,b2 1))
     (fun b2 hb2=>by simp only [Fintype.mem_piFinset,mem_product] at hb2 ⊢;exact ⟨hb2 0,hb2 1⟩)
     (fun _ _ _ _ h=>funext fun u=>by fin_cases u;exact congrArg Prod.fst h;exact congrArg Prod.snd h)
     (fun ⟨x,y⟩ hp=>⟨![x,y],by simp only [mem_product] at hp;simp only [Fintype.mem_piFinset];intro u;fin_cases u <;> simp [hp],rfl⟩)
     (fun b2 _=>by simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one];congr 1;exact sum_congr rfl fun _ _=>by dsimp only [gA,gB];ring)
   rw [hc,sum_product];simp_rw [sum_mul]
   rw [sum_congr rfl fun _ _=>sum_comm,sum_comm]
  have hVR:(∏ u:Fin 2,((V (![i0,j0] u)).card:O))=Xc*Yc:=by simp [Fin.prod_univ_two,Xc,Yc]
  have hDa':(∏ u:Fin 2,((![Sa,Sb] u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod)=Da*Db:=by
   simp [Fin.prod_univ_two,Da,Db]
  have he:([(0,1)].map fun p:Fin 2 × Fin 2=>za χ (col (![i0,j0] p.1) (![i0,j0] p.2)) (V (![i0,j0] p.1)) (V (![i0,j0] p.2))).prod=dab:=by
   simp [dab]
  have hL:((SW.length+∑ u:Fin 2,(![Sa,Sb] u).length+([(0,1)]:List (Fin 2 × Fin 2)).length : ℕ):O)<= (S2.length:O)+1:=by
   have:SW.length+(∑ u:Fin 2,(![Sa,Sb] u).length)+1<= S2.length+1:=by simp [Fin.sum_univ_two];omega
   exact_mod_cast this
  dsimp only at hbl;rw [h7,h8,h9,ha,hb,hVR,hDa',he] at hbl
  have hup:=(abs_le.mp hbl).2
  have hf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hη) (mul_nonneg h0 (mul_nonneg h4 h5))
  have h1:(DW*Da*Db*dab+((S2.length:O)+1)*η)*(VW*Xc*Yc)=DW*(Da*Db)*dab*(VW*(Xc*Yc))+((S2.length:O)+1)*η*(VW*(Xc*Yc)):=by ring
  linarith
 .
  have hbl:=(jI V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
   ![j0,k0,k0] (fun u=>by fin_cases u;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr rfl);exact Or.inr (Or.inr rfl))
   ![Sb,Sc,Sc] (fun u=>by fin_cases u;exact hnd_Sb;exact hnd_Sc;exact hnd_Sc)
   (fun u=>by fin_cases u;exact hSb_ok;exact hSc_ok;exact hSc_ok)
   [(0,1),(0,2)] (by decide) (by intro p hp;simp at hp;rcases hp with rfl | rfl <;> exact hjk_S2)).1
  have hb:(∑ b3∈Fintype.piFinset (fun u:Fin 3=>V (![j0,k0,k0] u)),(∑ w∈WW,gW w*∏ u:Fin 3,jH χ col i0 j0 k0 (![Sb,Sc,Sc] u) w (b3 u))*([(0,1),(0,2)].map fun p:Fin 3 × Fin 3=>x9 χ (col (![j0,k0,k0] p.1) (![j0,k0,k0] p.2)) (b3 p.1) (b3 p.2)).prod)=∑ w∈WW,∑ y∈V j0,∑ z0∈V k0,∑ z1∈V k0,gW w*gB w y*gC w z0*gC w z1*x9 χ (col j0 k0) y z0*x9 χ (col j0 k0) y z1:=by
   have hc:(∑ b3∈Fintype.piFinset (fun u:Fin 3=>V (![j0,k0,k0] u)),(∑ w∈WW,gW w*∏ u:Fin 3,jH χ col i0 j0 k0 (![Sb,Sc,Sc] u) w (b3 u))*([(0,1),(0,2)].map fun p:Fin 3 × Fin 3=>x9 χ (col (![j0,k0,k0] p.1) (![j0,k0,k0] p.2)) (b3 p.1) (b3 p.2)).prod)=∑ p∈V j0 ×ˢ (V k0 ×ˢ V k0),(∑ w∈WW,gW w*gB w p.1*gC w p.2.1*gC w p.2.2)*(x9 χ (col j0 k0) p.1 p.2.1*x9 χ (col j0 k0) p.1 p.2.2):=by
    refine sum_bij (fun b3 _=>(b3 0,b3 1,b3 2))
     (fun b3 hb3=>by simp only [Fintype.mem_piFinset,mem_product] at hb3 ⊢;exact ⟨hb3 0,hb3 1,hb3 2⟩)
     (fun _ _ _ _ h=>funext fun u=>by fin_cases u;exact congrArg Prod.fst h;exact congrArg (fun q=>q.2.1) h;exact congrArg (fun q=>q.2.2) h)
     (fun ⟨y,z0,z1⟩ hp=>⟨![y,z0,z1],by simp only [mem_product] at hp;simp only [Fintype.mem_piFinset];intro u;fin_cases u <;> simp [hp],rfl⟩)
     (fun b3 _=>by
      simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      congr 1;exact sum_congr rfl fun _ _=>by dsimp only [gB,gC];ring)
   rw [hc];simp only [sum_product]
   have h1:∀ y∈V j0,∀ z0∈V k0,∀ z1∈V k0,(∑ w∈WW,gW w*gB w y*gC w z0*gC w z1)*(x9 χ (col j0 k0) y z0*x9 χ (col j0 k0) y z1)=∑ w∈WW,gW w*gB w y*gC w z0*gC w z1*x9 χ (col j0 k0) y z0*x9 χ (col j0 k0) y z1:=fun _ _ _ _ _ _=>by rw [sum_mul];exact sum_congr rfl fun _ _=>by ring
   rw [sum_congr rfl fun y hy=>sum_congr rfl fun z0 hz0=>sum_congr rfl fun z1 hz1=>h1 y hy z0 hz0 z1 hz1]
   have h2:∀ y∈V j0,∑ z0∈V k0,∑ z1∈V k0,∑ w∈WW,gW w*gB w y*gC w z0*gC w z1*x9 χ (col j0 k0) y z0*x9 χ (col j0 k0) y z1=∑ w∈WW,∑ z0∈V k0,∑ z1∈V k0,gW w*gB w y*gC w z0*gC w z1*x9 χ (col j0 k0) y z0*x9 χ (col j0 k0) y z1:=fun _ _=>by rw [sum_congr rfl fun _ _=>sum_comm,sum_comm]
   rw [sum_congr rfl h2,sum_comm]
  have hVR:(∏ u:Fin 3,((V (![j0,k0,k0] u)).card:O))=Yc*Zc ^ 2:=by simp [Fin.prod_univ_three,Yc,Zc];ring
  have hDa':(∏ u:Fin 3,((![Sb,Sc,Sc] u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod)=Db*Dc ^ 2:=by
   simp [Fin.prod_univ_three,Db,Dc];ring
  have he:([(0,1),(0,2)].map fun p:Fin 3 × Fin 3=>za χ (col (![j0,k0,k0] p.1) (![j0,k0,k0] p.2)) (V (![j0,k0,k0] p.1)) (V (![j0,k0,k0] p.2))).prod=dbc ^ 2:=by
   simp [dbc,sq]
  have hL:((SW.length+∑ u:Fin 3,(![Sb,Sc,Sc] u).length+([(0,1),(0,2)]:List (Fin 3 × Fin 3)).length : ℕ):O)<= 2*((S2.length:O)+1):=by
   have:SW.length+(∑ u:Fin 3,(![Sb,Sc,Sc] u).length)+2<= 2*(S2.length+1):=by simp [Fin.sum_univ_three];omega
   exact_mod_cast this
  dsimp only at hbl;rw [h7,h8,h9,ha,hb,hVR,hDa',he] at hbl
  have hup:=(abs_le.mp hbl).2
  have hf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hη) (mul_nonneg h0 (mul_nonneg h5 (sq_nonneg Zc)))
  have h1:(DW*Db*Dc ^ 2*dbc ^ 2+2*((S2.length:O)+1)*η)*(VW*Yc*Zc ^ 2)=DW*(Db*Dc ^ 2)*dbc ^ 2*(VW*(Yc*Zc ^ 2))+2*((S2.length:O)+1)*η*(VW*(Yc*Zc ^ 2)):=by ring
  linarith
 .
  have hbl:=(jI V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
   ![i0,i0,k0,k0] (fun u=>by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr (Or.inr rfl))
   ![Sa,Sa,Sc,Sc]
   (fun u=>by fin_cases u <;> first | exact hnd_Sa | exact hnd_Sc)
   (fun u=>by fin_cases u <;> first | exact hSa_ok | exact hSc_ok)
   [(0,2),(0,3),(1,2),(1,3)] (by decide)
   (by intro p hp;simp at hp;rcases hp with rfl | rfl | rfl | rfl <;> exact hik_S2)).1
  have hb:(∑ b4∈Fintype.piFinset (fun u:Fin 4=>V (![i0,i0,k0,k0] u)),(∑ w∈WW,gW w*∏ u:Fin 4,jH χ col i0 j0 k0 (![Sa,Sa,Sc,Sc] u) w (b4 u))*([(0,2),(0,3),(1,2),(1,3)].map fun p:Fin 4 × Fin 4=>x9 χ (col (![i0,i0,k0,k0] p.1) (![i0,i0,k0,k0] p.2)) (b4 p.1) (b4 p.2)).prod)=∑ w∈WW,∑ x0∈V i0,∑ x1∈V i0,∑ z0∈V k0,∑ z1∈V k0,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1:=by
   have hc:(∑ b4∈Fintype.piFinset (fun u:Fin 4=>V (![i0,i0,k0,k0] u)),(∑ w∈WW,gW w*∏ u:Fin 4,jH χ col i0 j0 k0 (![Sa,Sa,Sc,Sc] u) w (b4 u))*([(0,2),(0,3),(1,2),(1,3)].map fun p:Fin 4 × Fin 4=>x9 χ (col (![i0,i0,k0,k0] p.1) (![i0,i0,k0,k0] p.2)) (b4 p.1) (b4 p.2)).prod)=∑ p∈V i0 ×ˢ (V i0 ×ˢ (V k0 ×ˢ V k0)),(∑ w∈WW,gW w*gA w p.1*gA w p.2.1*gC w p.2.2.1*gC w p.2.2.2)*(x9 χ (col i0 k0) p.1 p.2.2.1*x9 χ (col i0 k0) p.1 p.2.2.2*x9 χ (col i0 k0) p.2.1 p.2.2.1*x9 χ (col i0 k0) p.2.1 p.2.2.2):=by
    refine sum_bij (fun b4 _=>(b4 0,b4 1,b4 2,b4 3))
     (fun b4 hb4=>by simp only [Fintype.mem_piFinset,mem_product] at hb4 ⊢;exact ⟨hb4 0,hb4 1,hb4 2,hb4 3⟩)
     (fun _ _ _ _ h=>funext fun u=>by
      fin_cases u;exact congrArg Prod.fst h;exact congrArg (fun q=>q.2.1) h
      exact congrArg (fun q=>q.2.2.1) h;exact congrArg (fun q=>q.2.2.2) h)
     (fun ⟨x0,x1,z0,z1⟩ hp=>⟨![x0,x1,z0,z1],by simp only [mem_product] at hp;simp only [Fintype.mem_piFinset];intro u;fin_cases u <;> simp [hp],rfl⟩)
     (fun b4 _=>by
      simp only [Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,show (![Sa,Sa,Sc,Sc]:Fin 4->List (Fin m × Fin m)) 3=Sc from rfl,show (![i0,i0,k0,k0]:Fin 4->Fin m) 3=k0 from rfl,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      have hr:(∑ w∈WW,gW w*(gA w (b4 0)*gA w (b4 1)*gC w (b4 2)*gC w (b4 3)))=∑ w∈WW,gW w*gA w (b4 0)*gA w (b4 1)*gC w (b4 2)*gC w (b4 3):=sum_congr rfl fun _ _=>by ring
      dsimp only [gA,gC] at hr ⊢;rw [hr];ring)
   rw [hc];simp only [sum_product]
   have h1:∀ x0∈V i0,∀ x1∈V i0,∀ z0∈V k0,∀ z1∈V k0,(∑ w∈WW,gW w*gA w x0*gA w x1*gC w z0*gC w z1)*(x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1)=∑ w∈WW,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1:=fun _ _ _ _ _ _ _ _=>by rw [sum_mul];exact sum_congr rfl fun _ _=>by ring
   rw [sum_congr rfl fun x0 hx0=>sum_congr rfl fun x1 hx1=>sum_congr rfl fun z0 hz0=>sum_congr rfl fun z1 hz1=>h1 x0 hx0 x1 hx1 z0 hz0 z1 hz1]
   have h2:∀ x0∈V i0,∀ x1∈V i0,∑ z0∈V k0,∑ z1∈V k0,∑ w∈WW,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1=∑ w∈WW,∑ z0∈V k0,∑ z1∈V k0,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1:=fun _ _ _ _=>by rw [sum_congr rfl fun _ _=>sum_comm,sum_comm]
   have h3:∀ x0∈V i0,∑ x1∈V i0,∑ w∈WW,∑ z0∈V k0,∑ z1∈V k0,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1=∑ w∈WW,∑ x1∈V i0,∑ z0∈V k0,∑ z1∈V k0,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ (col i0 k0) x0 z0*x9 χ (col i0 k0) x0 z1*x9 χ (col i0 k0) x1 z0*x9 χ (col i0 k0) x1 z1:=fun _ _=>sum_comm
   rw [sum_congr rfl fun x0 hx0=>sum_congr rfl fun x1 hx1=>h2 x0 hx0 x1 hx1,sum_congr rfl h3,sum_comm]
  have hVR:(∏ u:Fin 4,((V (![i0,i0,k0,k0] u)).card:O))=Xc ^ 2*Zc ^ 2:=by simp [Fin.prod_univ_four,Xc,Zc];ring
  have hDa':(∏ u:Fin 4,((![Sa,Sa,Sc,Sc] u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod)=Da ^ 2*Dc ^ 2:=by
   simp [Fin.prod_univ_four,Da,Dc];ring
  have he:([(0,2),(0,3),(1,2),(1,3)].map fun p:Fin 4 × Fin 4=>za χ (col (![i0,i0,k0,k0] p.1) (![i0,i0,k0,k0] p.2)) (V (![i0,i0,k0,k0] p.1)) (V (![i0,i0,k0,k0] p.2))).prod=dac ^ 4:=by
   simp [dac];ring
  have hL:((SW.length+∑ u:Fin 4,(![Sa,Sa,Sc,Sc] u).length+([(0,2),(0,3),(1,2),(1,3)]:List (Fin 4 × Fin 4)).length : ℕ):O)<= 4*((S2.length:O)+1):=by
   have:SW.length+(∑ u:Fin 4,(![Sa,Sa,Sc,Sc] u).length)+4<= 4*(S2.length+1):=by simp [Fin.sum_univ_four];omega
   exact_mod_cast this
  dsimp only at hbl;rw [h7,h8,h9,ha,hb,hVR,hDa',he] at hbl
  have hup:=(abs_le.mp hbl).2
  have hf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hη) (mul_nonneg h0 (mul_nonneg (sq_nonneg Xc) (sq_nonneg Zc)))
  have h1:(DW*Da ^ 2*Dc ^ 2*dac ^ 4+4*((S2.length:O)+1)*η)*(VW*Xc ^ 2*Zc ^ 2)=DW*(Da ^ 2*Dc ^ 2)*dac ^ 4*(VW*(Xc ^ 2*Zc ^ 2))+4*((S2.length:O)+1)*η*(VW*(Xc ^ 2*Zc ^ 2)):=by ring
  linarith
lemma jK {m n t : ℕ} (H:Edges n) (V:Fin m->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (S2:List (Fin m × Fin m)) (hS2_lt:∀ e∈S2,e.1< e.2) (η : O) (hη : 0<= η) (hS2_reg:∀ e∈S2,zc χ (col e.1 e.2) (V e.1) (V e.2) η) (i0 j0 k0:Fin m) (SW Sa Sb Sc:List (Fin m × Fin m)) (hnd_SW:SW.Nodup) (hnd_Sa:Sa.Nodup) (hnd_Sb:Sb.Nodup) (hnd_Sc:Sc.Nodup) (hSW_ok:∀ e∈SW,e∈S2/\e.1≠i0/\e.1≠j0/\e.1≠k0/\e.2≠i0/\e.2≠j0/\e.2≠k0) (hSa_ok:∀ e∈Sa,e∈S2/\((e.1=i0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=i0/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (hSb_ok:∀ e∈Sb,e∈S2/\((e.1=j0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=j0/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (hSc_ok:∀ e∈Sc,e∈S2/\((e.1=k0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=k0/\e.1≠i0/\e.1≠j0/\e.1≠k0))) (hlen_sum:SW.length+Sa.length+Sb.length+Sc.length<= S2.length) (δ : O) (he0_oct:zj H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0) δ) :
  let W:={w:Fin m // w≠i0/\w≠j0/\w≠k0}
  let WW:=Fintype.piFinset (fun w:W=>V w.1)
  let gW:=jG χ col i0 j0 k0 SW
  let gA:=jH χ col i0 j0 k0 Sa;let gB:=jH χ col i0 j0 k0 Sb;let gC:=jH χ col i0 j0 k0 Sc
  let DW:=(SW.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Da:=(Sa.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Db:=(Sb.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Dc:=(Sc.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let dab:=za χ (col i0 j0) (V i0) (V j0)
  let dbc:=za χ (col j0 k0) (V j0) (V k0)
  let dac:=za χ (col i0 k0) (V i0) (V k0)
  let VW:O:=∏ u:W,((V u.1).card:O)
  let Xc:O:=((V i0).card:O);let Yc:O:=((V j0).card:O);let Zc:O:=((V k0).card:O)
  let α0:=zh H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0)
  let f0:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α0)*ze χ (col i0 j0) (col j0 k0) (col i0 k0) x y z
  (∑ x0∈V i0,∑ x1∈V i0,∑ y0∈V j0,∑ y1∈V j0,∑ z0∈V k0,∑ z1∈V k0,(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f0 x0 y0 z0*f0 x0 y0 z1*f0 x0 y1 z0*f0 x0 y1 z1*f0 x1 y0 z0*f0 x1 y0 z1*f0 x1 y1 z0*f0 x1 y1 z1)) ≤
  (DW*Da ^ 2*Db ^ 2*Dc ^ 2*(δ ^ 8*(dab*dbc*dac) ^ 4)+Real.sqrt (8*((S2.length:O)+1)*η))*(VW*Xc ^ 2*Yc ^ 2*Zc ^ 2):=by
 classical
 intro W WW gW gA gB gC DW Da Db Dc dab dbc dac VW Xc Yc Zc α0 f0
 have h0:0<= VW:=prod_nonneg fun _ _=>Nat.cast_nonneg _
 have h7:0<= DW:=jA fun _ _=>zq _ _ _ _
 have h8:DW<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have h9:0<= Da:=jA fun _ _=>zq _ _ _ _
 have ha:Da<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have hb:0<= Db:=jA fun _ _=>zq _ _ _ _
 have hc:Db<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have hd:0<= Dc:=jA fun _ _=>zq _ _ _ _
 have he:Dc<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 let hf:Fin 6->Fin m:=![i0,i0,j0,j0,k0,k0]
 let hg:Fin 6->List (Fin m × Fin m):=![Sa,Sa,Sb,Sb,Sc,Sc]
 have hh:=jI V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
  hf (fun u=>by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
  hg (fun u=>by fin_cases u <;> first | exact hnd_Sa | exact hnd_Sb | exact hnd_Sc)
  (fun u=>by fin_cases u <;> first | exact hSa_ok | exact hSb_ok | exact hSc_ok)
  [] List.nodup_nil (fun _ h=>nomatch h)
 let BR6:=Fintype.piFinset (fun u:Fin 6=>V (hf u))
 let ψ6:(Fin 6->Fin n)->O:=fun b6=>∑ w∈WW,gW w*∏ u:Fin 6,jH χ col i0 j0 k0 (hg u) w (b6 u)
 let μ_ψ : O:=DW*Da ^ 2*Db ^ 2*Dc ^ 2*VW
 have hi:(∏ u:Fin 6,((V (hf u)).card:O))=Xc ^ 2*Yc ^ 2*Zc ^ 2:=by simp [Fin.prod_univ_six,hf,Xc,Yc,Zc];ring
 have hj:(BR6.card:O)=Xc ^ 2*Yc ^ 2*Zc ^ 2:=by rw [<- hi];simp [BR6,Fintype.card_piFinset]
 have hk:0<= (BR6.card:O):=Nat.cast_nonneg _
 have hl:(∏ u:Fin 6,((hg u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod)=Da ^ 2*Db ^ 2*Dc ^ 2:=by simp [Fin.prod_univ_six,hg,Da,Db,Dc];ring
 have hL6:((SW.length+∑ u:Fin 6,(hg u).length+([]:List (Fin 6 × Fin 6)).length : ℕ):O)<= 2*(S2.length:O):=by
  have:SW.length+(∑ u:Fin 6,(hg u).length)+0<= 2*S2.length:=by simp [Fin.sum_univ_six,hg];omega
  exact_mod_cast this
 have hψ_lo : μ_ψ*(BR6.card:O)-2*(S2.length:O)*η*(VW*(BR6.card:O))<= ∑ b6∈BR6,ψ6 b6:=by
  have h1:=hh.1;dsimp only at h1;simp only [List.map_nil,List.prod_nil,mul_one] at h1
  change |∑ b6∈BR6,ψ6 b6-DW*(∏ u:Fin 6,((hg u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod)*(VW*∏ u:Fin 6,((V (hf u)).card:O))|<= _*η*(VW*∏ u:Fin 6,((V (hf u)).card:O)) at h1
  rw [hi,<- hj,hl] at h1
  have hlo:=(abs_le.mp h1).1
  have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL6 hη) (mul_nonneg h0 hk)
  have hμeq:DW*(Da ^ 2*Db ^ 2*Dc ^ 2)*(VW*(BR6.card:O))=μ_ψ*(BR6.card:O):=by dsimp only [μ_ψ];ring
  linarith
 have hψ2_hi:∑ b6∈BR6,(ψ6 b6) ^ 2<= μ_ψ ^ 2*(BR6.card:O)+4*(S2.length:O)*η*(VW ^ 2*(BR6.card:O)):=by
  have h2:=hh.2 rfl;dsimp only at h2
  change ∑ b6∈BR6,(ψ6 b6) ^ 2<= ((DW*∏ u:Fin 6,((hg u).map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod) ^ 2+2*_*η)*(VW ^ 2*∏ u:Fin 6,((V (hf u)).card:O)) at h2
  rw [hi,<- hj,hl] at h2
  have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2*((SW.length+∑ u:Fin 6,(hg u).length+([]:List (Fin 6 × Fin 6)).length : ℕ):O)<= 4*(S2.length:O) by linarith) hη)
   (mul_nonneg (sq_nonneg VW) hk)
  have hμ2:(DW*(Da ^ 2*Db ^ 2*Dc ^ 2)) ^ 2*(VW ^ 2*(BR6.card:O))=μ_ψ ^ 2*(BR6.card:O):=by dsimp only [μ_ψ];ring
  linarith
 have hμ_nn:0<= μ_ψ:=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h7 (sq_nonneg Da)) (sq_nonneg Db)) (sq_nonneg Dc)) h0
 have hn:∑ b6∈BR6,(ψ6 b6 - μ_ψ) ^ 2<= 8*((S2.length:O)+1)*η*(VW ^ 2*(BR6.card:O)):=by
  have ho:∑ b6∈BR6,(ψ6 b6 - μ_ψ) ^ 2=(∑ b6∈BR6,(ψ6 b6) ^ 2)-2*μ_ψ*(∑ b6∈BR6,ψ6 b6)+μ_ψ ^ 2*(BR6.card:O):=by
   rw [sum_congr rfl fun _ _=>show (ψ6 _ - μ_ψ) ^ 2=(ψ6 _) ^ 2-2*μ_ψ*ψ6 _+μ_ψ ^ 2 by ring,sum_add_distrib,sum_sub_distrib,<- mul_sum,sum_const,nsmul_eq_mul];ring
  rw [ho]
  have hμ_le : μ_ψ<= VW:=by
   dsimp only [μ_ψ]
   exact mul_le_of_le_one_left h0
    (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h8 (sq_nonneg _) (by nlinarith)) (sq_nonneg _) (by nlinarith)) (sq_nonneg _) (by nlinarith))
  have h2μ:=mul_le_mul_of_nonneg_left hψ_lo (by linarith:0<= 2*μ_ψ)
  have h4μ : 4*μ_ψ*(S2.length:O)*η*(VW*(BR6.card:O))<= 4*(S2.length:O)*η*(VW ^ 2*(BR6.card:O)):=by
   have h1 : μ_ψ*VW<= VW ^ 2:=by rw [sq];exact mul_le_mul_of_nonneg_right hμ_le h0
   calc _ = (4*(S2.length:O)*η*(BR6.card:O))*(μ_ψ*VW):=by ring
    _ <= (4*(S2.length:O)*η*(BR6.card:O))*VW ^ 2:=mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _:=by ring
  have hq:8*(S2.length:O)*η*(VW ^ 2*(BR6.card:O))<= 8*((S2.length:O)+1)*η*(VW ^ 2*(BR6.card:O)):=by
   have:0<= 8*η*(VW ^ 2*(BR6.card:O)):=mul_nonneg (by positivity) (mul_nonneg (sq_nonneg VW) hk)
   linarith
  linarith
 let F6:(Fin 6->Fin n)->O:=fun b6=>f0 (b6 0) (b6 2) (b6 4)*f0 (b6 0) (b6 2) (b6 5)*f0 (b6 0) (b6 3) (b6 4)*f0 (b6 0) (b6 3) (b6 5)*f0 (b6 1) (b6 2) (b6 4)*f0 (b6 1) (b6 2) (b6 5)*f0 (b6 1) (b6 3) (b6 4)*f0 (b6 1) (b6 3) (b6 5)
 have hr:∀ H6:Fin n->Fin n->Fin n->Fin n->Fin n->Fin n->O,∑ b6∈BR6,H6 (b6 0) (b6 1) (b6 2) (b6 3) (b6 4) (b6 5)=∑ x0∈V i0,∑ x1∈V i0,∑ y0∈V j0,∑ y1∈V j0,∑ z0∈V k0,∑ z1∈V k0,H6 x0 x1 y0 y1 z0 z1:=by
  intro H6
  have h1:(∑ b6∈BR6,H6 (b6 0) (b6 1) (b6 2) (b6 3) (b6 4) (b6 5))=∑ q∈V i0 ×ˢ (V i0 ×ˢ (V j0 ×ˢ (V j0 ×ˢ (V k0 ×ˢ V k0)))),H6 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2:=sum_bij (fun b6 _=>(b6 0,b6 1,b6 2,b6 3,b6 4,b6 5))
    (fun b6 hb6=>by simp only [BR6,Fintype.mem_piFinset,mem_product] at hb6 ⊢;exact ⟨hb6 0,hb6 1,hb6 2,hb6 3,hb6 4,hb6 5⟩)
    (fun _ _ _ _ h=>funext fun u=>by
     fin_cases u;exact congrArg Prod.fst h;exact congrArg (fun q=>q.2.1) h
     exact congrArg (fun q=>q.2.2.1) h;exact congrArg (fun q=>q.2.2.2.1) h
     exact congrArg (fun q=>q.2.2.2.2.1) h;exact congrArg (fun q=>q.2.2.2.2.2) h)
    (fun ⟨x0,x1,y0,y1,z0,z1⟩ hp=>⟨![x0,x1,y0,y1,z0,z1],
     by simp only [mem_product] at hp;simp only [BR6,Fintype.mem_piFinset];intro u;fin_cases u <;> simp [hf,hp],rfl⟩)
    (fun _ _=>rfl)
  rw [h1];simp only [sum_product]
 have hs:(∑ x0∈V i0,∑ x1∈V i0,∑ y0∈V j0,∑ y1∈V j0,∑ z0∈V k0,∑ z1∈V k0,(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f0 x0 y0 z0*f0 x0 y0 z1*f0 x0 y1 z0*f0 x0 y1 z1*f0 x1 y0 z0*f0 x1 y0 z1*f0 x1 y1 z0*f0 x1 y1 z1))=μ_ψ*zi (V i0) (V j0) (V k0) f0+∑ b6∈BR6,(ψ6 b6 - μ_ψ)*F6 b6:=by
  have hψeq:∀ b6,ψ6 b6=∑ w∈WW,gW w*gA w (b6 0)*gA w (b6 1)*gB w (b6 2)*gB w (b6 3)*gC w (b6 4)*gC w (b6 5):=fun b6=>sum_congr rfl fun _ _=>by simp [Fin.prod_univ_six,hg,gA,gB,gC];ring
  have hL:(∑ x0∈V i0,∑ x1∈V i0,∑ y0∈V j0,∑ y1∈V j0,∑ z0∈V k0,∑ z1∈V k0,(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f0 x0 y0 z0*f0 x0 y0 z1*f0 x0 y1 z0*f0 x0 y1 z1*f0 x1 y0 z0*f0 x1 y0 z1*f0 x1 y1 z0*f0 x1 y1 z1))=∑ b6∈BR6,ψ6 b6*F6 b6:=by
   rw [<- hr (fun x0 x1 y0 y1 z0 z1=>(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f0 x0 y0 z0*f0 x0 y0 z1*f0 x0 y1 z0*f0 x0 y1 z1*f0 x1 y0 z0*f0 x1 y0 z1*f0 x1 y1 z0*f0 x1 y1 z1))]
   exact sum_congr rfl fun b6 _=>by rw [hψeq b6]
  have hO:∑ b6∈BR6,F6 b6=zi (V i0) (V j0) (V k0) f0:=hr (fun x0 x1 y0 y1 z0 z1=>f0 x0 y0 z0*f0 x0 y0 z1*f0 x0 y1 z0*f0 x0 y1 z1*f0 x1 y0 z0*f0 x1 y0 z1*f0 x1 y1 z0*f0 x1 y1 z1)
  rw [hL,<- hO,mul_sum,<- sum_add_distrib]
  exact sum_congr rfl fun _ _=>by ring
 have ht:∑ b6∈BR6,(ψ6 b6 - μ_ψ)*F6 b6<= Real.sqrt (8*((S2.length:O)+1)*η)*(VW*(BR6.card:O)):=by
  have hu:∀ x y z,(f0 x y z) ^ 2<= 1:=fun x y z=>by
   dsimp only [f0]
   have h1:=zx H x y z;have h2:=zy H x y z
   have h3:=zC H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0)
   have h4:=zD H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0)
   have h5:=zv χ (col i0 j0) (col j0 k0) (col i0 k0) x y z
   have h6:=zw χ (col i0 j0) (col j0 k0) (col i0 k0) x y z
   have hv : |(zd H x y z - α0)*ze χ (col i0 j0) (col j0 k0) (col i0 k0) x y z|<= 1:=by
    rw [abs_mul,abs_of_nonneg h5];exact mul_le_one₀ (abs_le.mpr ⟨by linarith,by linarith⟩) h5 h6
   have:=pow_le_pow_left₀ (abs_nonneg _) hv 2;simpa [sq_abs] using this
  have hw:∀ b6,(F6 b6) ^ 2<= 1:=fun b6=>by
   dsimp only [F6];simp only [mul_pow]
   have m:∀ {x y:O},x<= 1->0<= y->y<= 1->x*y<= 1:=fun hx hy0 hy=>mul_le_one₀ hx hy0 hy
   exact m (m (m (m (m (m (m (hu _ _ _) (sq_nonneg _) (hu _ _ _)) (sq_nonneg _) (hu _ _ _))
    (sq_nonneg _) (hu _ _ _)) (sq_nonneg _) (hu _ _ _)) (sq_nonneg _) (hu _ _ _))
    (sq_nonneg _) (hu _ _ _)) (sq_nonneg _) (hu _ _ _)
  have hz:∑ b6∈BR6,(F6 b6) ^ 2<= (BR6.card:O):=(sum_le_sum fun b6 _=>hw b6).trans (by simp)
  have hA:(∑ b6∈BR6,(ψ6 b6 - μ_ψ)*F6 b6) ^ 2<= (Real.sqrt (8*((S2.length:O)+1)*η)*(VW*(BR6.card:O))) ^ 2:=by
   rw [mul_pow,Real.sq_sqrt (by positivity)]
   calc _ <= (∑ b6∈BR6,(ψ6 b6 - μ_ψ) ^ 2)*(∑ b6∈BR6,(F6 b6) ^ 2):=sum_mul_sq_le_sq_mul_sq BR6 (fun b6=>ψ6 b6 - μ_ψ) F6
    _ <= (8*((S2.length:O)+1)*η*(VW ^ 2*(BR6.card:O)))*(BR6.card:O):=mul_le_mul hn hz (sum_nonneg fun _ _=>sq_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg VW) hk))
    _ = _:=by ring
  exact le_of_sq_le_sq hA (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg h0 hk))
 rw [hs]
 have hB : μ_ψ*zi (V i0) (V j0) (V k0) f0<= DW*Da ^ 2*Db ^ 2*Dc ^ 2*(δ ^ 8*(dab*dbc*dac) ^ 4)*(VW*Xc ^ 2*Yc ^ 2*Zc ^ 2):=by
  have h1:=mul_le_mul_of_nonneg_left he0_oct hμ_nn
  have heq : μ_ψ*(δ ^ 8*(dab*dbc*dac) ^ 4*Xc ^ 2*Yc ^ 2*Zc ^ 2)=DW*Da ^ 2*Db ^ 2*Dc ^ 2*(δ ^ 8*(dab*dbc*dac) ^ 4)*(VW*Xc ^ 2*Yc ^ 2*Zc ^ 2):=by
   dsimp only [μ_ψ,Xc,Yc,Zc,dab,dbc,dac];ring
  rw [<- heq];exact h1
 rw [hj] at ht
 have hC:Real.sqrt (8*((S2.length:O)+1)*η)*(VW*(Xc ^ 2*Yc ^ 2*Zc ^ 2))=Real.sqrt (8*((S2.length:O)+1)*η)*(VW*Xc ^ 2*Yc ^ 2*Zc ^ 2):=by ring
 linarith
lemma jL {m n t : ℕ} (H:Edges n) (V:Fin m->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (S2:List (Fin m × Fin m)) (hS2_lt:∀ e∈S2,e.1< e.2) (hS2_nd:S2.Nodup) (e0:Fin m × Fin m × Fin m) (E3':List (Fin m × Fin m × Fin m)) (he0_lt:e0.1< e0.2.1/\e0.2.1< e0.2.2) (he0_not:e0 ∉ E3') (hE3'_lt:∀ e∈E3',e.1< e.2.1/\e.2.1< e.2.2) (he0_S2:(e0.1,e0.2.1)∈S2/\(e0.2.1,e0.2.2)∈S2/\(e0.1,e0.2.2)∈S2) (δ η D_lb:O) (hδ : 0< δ) (hδ1 : δ<= 1) (hη : 0<= η) (hD_pos:0< D_lb) (hD_le:D_lb<= (S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod) (hη_small : η<= δ ^ 16*D_lb ^ 8/(16*((S2.length:O)+1))) (hS2_reg:∀ e∈S2,zc χ (col e.1 e.2) (V e.1) (V e.2) η) (he0_oct:zj H χ (col e0.1 e0.2.1) (col e0.2.1 e0.2.2) (col e0.1 e0.2.2) (V e0.1) (V e0.2.1) (V e0.2.2) δ) :
  let α0:=zh H χ (col e0.1 e0.2.1) (col e0.2.1 e0.2.2) (col e0.1 e0.2.2)
   (V e0.1) (V e0.2.1) (V e0.2.2)
  |∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x e0.1) (x e0.2.1) (x e0.2.2) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod|<= 2*δ*(S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod*∏ i:Fin m,((V i).card:O):=by
 classical
 intro α0
 let i0:=e0.1;let j0:=e0.2.1;let k0:=e0.2.2
 have hij:i0< j0:=he0_lt.1;have hjk:j0< k0:=he0_lt.2;have hik:i0< k0:=hij.trans hjk
 let a:=col i0 j0;let b:=col j0 k0;let c:=col i0 k0
 let D_S2:=(S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
 have h5:D_lb<= 1:=hD_le.trans
  (jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _))
 let S2_1:=S2.filter fun e=>!decide (e=(i0,j0))
 let S2_2:=S2_1.filter fun e=>!decide (e=(j0,k0))
 let S2':=S2_2.filter fun e=>!decide (e=(i0,k0))
 let Sa:=S2'.filter fun e=>decide (e.1=i0\/e.2=i0)
 let S2_a:=S2'.filter fun e=>!decide (e.1=i0\/e.2=i0)
 let Sb:=S2_a.filter fun e=>decide (e.1=j0\/e.2=j0)
 let S2_b:=S2_a.filter fun e=>!decide (e.1=j0\/e.2=j0)
 let Sc:=S2_b.filter fun e=>decide (e.1=k0\/e.2=k0)
 let SW:=S2_b.filter fun e=>!decide (e.1=k0\/e.2=k0)
 have h6:∀ h:Fin m × Fin m->O,(S2.map h).prod=h (i0,j0)*h (j0,k0)*h (i0,k0)*((SW.map h).prod*(Sa.map h).prod*(Sb.map h).prod*(Sc.map h).prod):=by
  intro h
  have h1:=jy S2 (fun e=>decide (e=(i0,j0))) h
  rw [jz hS2_nd he0_S2.1] at h1
  have h7:S2_1.Nodup:=hS2_nd.filter _
  have h2:=jy S2_1 (fun e=>decide (e=(j0,k0))) h
  have hm2:(j0,k0)∈S2_1:=List.mem_filter.mpr ⟨he0_S2.2.1,
   by simp only [Bool.not_eq_true',decide_eq_false_iff_not];intro h;exact hij.ne' (congrArg Prod.fst h)⟩
  rw [jz h7 hm2] at h2
  have h8:S2_2.Nodup:=h7.filter _
  have h3:=jy S2_2 (fun e=>decide (e=(i0,k0))) h
  have hm3:(i0,k0)∈S2_2:=List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he0_S2.2.2,
   by simp only [Bool.not_eq_true',decide_eq_false_iff_not];intro h;exact hjk.ne' (congrArg Prod.snd h)⟩,
   by simp only [Bool.not_eq_true',decide_eq_false_iff_not];intro h;exact hij.ne (congrArg Prod.fst h)⟩
  rw [jz h8 hm3] at h3
  have ha:=jy S2' (fun e=>decide (e.1=i0\/e.2=i0)) h
  have hb:=jy S2_a (fun e=>decide (e.1=j0\/e.2=j0)) h
  have hc:=jy S2_b (fun e=>decide (e.1=k0\/e.2=k0)) h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h1 h2 h3
  rw [h1,h2,h3,ha,hb,hc];ring
 have hsub_S2':∀ e∈S2',e∈S2/\e≠(i0,j0)/\e≠(j0,k0)/\e≠(i0,k0):=by
  intro e he;simp only [S2',S2_2,S2_1,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at he
  exact ⟨he.1.1.1,he.1.1.2,he.1.2,he.2⟩
 have hnd_S2':S2'.Nodup:=((hS2_nd.filter _).filter _).filter _
 have hf:Sa.Nodup:=hnd_S2'.filter _
 have hg:Sb.Nodup:=(hnd_S2'.filter _).filter _
 have hh:Sc.Nodup:=((hnd_S2'.filter _).filter _).filter _
 have hl:SW.Nodup:=((hnd_S2'.filter _).filter _).filter _
 have hm:∀ e∈SW,e∈S2/\e.1≠i0/\e.1≠j0/\e.1≠k0/\e.2≠i0/\e.2≠j0/\e.2≠k0:=by
  intro e he;simp only [SW,S2_b,S2_a,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,not_or] at he
  exact ⟨(hsub_S2' e he.1.1.1).1,he.1.1.2.1,he.1.2.1,he.2.1,he.1.1.2.2,he.1.2.2,he.2.2⟩
 have ho:∀ e∈Sa,e∈S2/\((e.1=i0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=i0/\e.1≠i0/\e.1≠j0/\e.1≠k0)):=by
  intro e he;simp only [Sa,List.mem_filter,decide_eq_true_eq] at he
  have hs:=hsub_S2' e he.1;have hlt:=hS2_lt e hs.1
  refine ⟨hs.1,?_⟩
  rcases he.2 with h1 | h2
  . exact Or.inl ⟨h1,fun h=>hlt.ne (h1.trans h.symm),fun h=>hs.2.1 (Prod.ext h1 h),fun h=>hs.2.2.2 (Prod.ext h1 h)⟩
  . exact Or.inr ⟨h2,fun h=>hlt.ne (h.trans h2.symm),fun h=>lt_asymm hlt (h ▸ h2 ▸ hij),fun h=>lt_asymm hlt (h ▸ h2 ▸ hik)⟩
 have hp:∀ e∈Sb,e∈S2/\((e.1=j0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=j0/\e.1≠i0/\e.1≠j0/\e.1≠k0)):=by
  intro e he;simp only [Sb,S2_a,List.mem_filter,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,not_or] at he
  have hs:=hsub_S2' e he.1.1;have hlt:=hS2_lt e hs.1
  refine ⟨hs.1,?_⟩
  rcases he.2 with h1 | h2
  . exact Or.inl ⟨h1,he.1.2.2,fun h=>hlt.ne (h1.trans h.symm),fun h=>hs.2.2.1 (Prod.ext h1 h)⟩
  . exact Or.inr ⟨h2,he.1.2.1,fun h=>hlt.ne (h.trans h2.symm),fun h=>lt_asymm hlt (h ▸ h2 ▸ hjk)⟩
 have hr:∀ e∈Sc,e∈S2/\((e.1=k0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=k0/\e.1≠i0/\e.1≠j0/\e.1≠k0)):=by
  intro e he;simp only [Sc,S2_b,S2_a,List.mem_filter,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,not_or] at he
  have hs:=hsub_S2' e he.1.1.1;have hlt:=hS2_lt e hs.1
  refine ⟨hs.1,?_⟩
  rcases he.2 with h1 | h2
  . exact Or.inl ⟨h1,he.1.1.2.2,he.1.2.2,fun h=>hlt.ne (h1.trans h.symm)⟩
  . exact Or.inr ⟨h2,he.1.1.2.1,he.1.2.1,fun h=>hlt.ne (h.trans h2.symm)⟩
 have ht:SW.length+Sa.length+Sb.length+Sc.length<= S2.length:=by
  have h1:Sa.length+S2_a.length=S2'.length:=jv S2' _
  have h2:Sb.length+S2_b.length=S2_a.length:=jv S2_a _
  have h3:Sc.length+SW.length=S2_b.length:=jv S2_b _
  have h4:S2'.length<= S2.length:=(List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (List.length_filter_le _ _))
  omega
 let E_no_k:=E3'.filter fun e=>decide (e.1≠k0/\e.2.1≠k0/\e.2.2≠k0)
 let E_has_k:=E3'.filter fun e=>!decide (e.1≠k0/\e.2.1≠k0/\e.2.2≠k0)
 let E_no_i:=E_has_k.filter fun e=>decide (e.1≠i0/\e.2.1≠i0/\e.2.2≠i0)
 let E_no_j:=E_has_k.filter fun e=>!decide (e.1≠i0/\e.2.1≠i0/\e.2.2≠i0)
 have hu:∀ e∈E_no_j,e.1≠j0/\e.2.1≠j0/\e.2.2≠j0:=by
  intro e he
  simp only [E_no_j,E_has_k,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at he
  have hlt:=hE3'_lt e he.1.1
  have hx:i0=e.1\/i0=e.2.1\/i0=e.2.2:=by by_contra h;push Not at h;exact he.2 ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  have hy:k0=e.1\/k0=e.2.1\/k0=e.2.2:=by by_contra h;push Not at h;exact he.1.2 ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  by_contra hj
  have hz:j0=e.1\/j0=e.2.1\/j0=e.2.2:=by by_contra h;push Not at h;exact hj ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  obtain ⟨h1,h2,h3⟩:=jD hij hjk hlt.1 hlt.2 hx hz hy
  exact he0_not ((Prod.ext h1 (Prod.ext h2 h3):e0=e) ▸ he.1.1)
 let W:={w:Fin m // w≠i0/\w≠j0/\w≠k0}
 let WW:=Fintype.piFinset (fun w:W=>V w.1)
 let mkX:(W->Fin n)->Fin n->Fin n->Fin n->(Fin m->Fin n):=fun w x y z v=>if hv:v≠i0/\v≠j0/\v≠k0 then w ⟨v,hv⟩
  else if v=i0 then x else if v=j0 then y else z
 let d0:Fin n:=⟨0,by
  by_cases hn0:0< n
  . exact hn0
  .
   exfalso;have hn:n=0:=Nat.eq_zero_of_not_pos hn0;subst hn
   have h0:V i0=∅:=eq_empty_of_isEmpty _
   have hA:za χ (col i0 j0) (V i0) (V j0)=0:=by simp [za,h0]
   have hB:D_S2=0:=List.prod_eq_zero (List.mem_map.mpr ⟨(i0,j0),he0_S2.1,hA⟩)
   linarith⟩
 let gW:=jG χ col i0 j0 k0 SW
 let gArmOf:List (Fin m × Fin m)->(W->Fin n)->Fin n->O:=jH χ col i0 j0 k0
 let gA:=gArmOf Sa;let gB:=gArmOf Sb;let gC:=gArmOf Sc
 let uFn:(W->Fin n)->Fin n->Fin n->O:=fun w x y=>(E_no_k.map fun e=>zd H (mkX w x y d0 e.1) (mkX w x y d0 e.2.1) (mkX w x y d0 e.2.2)).prod
 let vFn:(W->Fin n)->Fin n->Fin n->O:=fun w y z=>(E_no_i.map fun e=>zd H (mkX w d0 y z e.1) (mkX w d0 y z e.2.1) (mkX w d0 y z e.2.2)).prod
 let rFn:(W->Fin n)->Fin n->Fin n->O:=fun w x z=>(E_no_j.map fun e=>zd H (mkX w x d0 z e.1) (mkX w x d0 z e.2.1) (mkX w x d0 z e.2.2)).prod
 let f0:Fin n->Fin n->Fin n->O:=fun x y z=>(zd H x y z - α0)*ze χ a b c x y z
 have hC :
   (∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x i0) (x j0) (x k0) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod) =
   ∑ w∈WW,∑ x∈V i0,∑ y∈V j0,∑ z∈V k0,gW w*gA w x*gB w y*gC w z*uFn w x y*vFn w y z*rFn w x z*f0 x y z:=by
  have hD:∀ w x y z,mkX w x y z i0=x:=fun _ _ _ _=>by simp [mkX]
  have hE:∀ w x y z,mkX w x y z j0=y:=fun _ _ _ _=>by simp [mkX,hij.ne']
  have hF:∀ w x y z,mkX w x y z k0=z:=fun _ _ _ _=>by simp [mkX,hik.ne',hjk.ne']
  have hG:∀ w x y z (u:W),mkX w x y z u.1=w u:=fun _ _ _ _ u=>by simp [mkX,u.2]
  have hH:∀ w x1 x2 y z v,v≠i0->mkX w x1 y z v=mkX w x2 y z v:=fun _ _ _ _ _ v hv=>by
   dsimp only [mkX]
   by_cases h1:v≠i0/\v≠j0/\v≠k0
   . rw [dif_pos h1,dif_pos h1]
   . rw [dif_neg h1,dif_neg h1,if_neg hv,if_neg hv]
  have hI:∀ w x y1 y2 z v,v≠j0->mkX w x y1 z v=mkX w x y2 z v:=fun _ _ _ _ _ v hv=>by
   dsimp only [mkX]
   by_cases h1:v≠i0/\v≠j0/\v≠k0
   . rw [dif_pos h1,dif_pos h1]
   .
    rw [dif_neg h1,dif_neg h1]
    by_cases h2:v=i0
    . rw [if_pos h2,if_pos h2]
    . rw [if_neg h2,if_neg h2,if_neg hv,if_neg hv]
  have hJ:∀ w x y z1 z2 v,v≠k0->mkX w x y z1 v=mkX w x y z2 v:=fun _ _ _ _ _ v hv=>by
   dsimp only [mkX]
   by_cases h1:v≠i0/\v≠j0/\v≠k0
   . rw [dif_pos h1,dif_pos h1]
   .
    rw [dif_neg h1,dif_neg h1]
    by_cases h2:v=i0
    . rw [if_pos h2,if_pos h2]
    .
     by_cases h3:v=j0
     . rw [if_neg h2,if_neg h2,if_pos h3,if_pos h3]
     . exfalso;exact h1 ⟨h2,h3,hv⟩
  have hK:(∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x i0) (x j0) (x k0) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod)=∑ q∈WW ×ˢ (V i0 ×ˢ (V j0 ×ˢ V k0)),gW q.1*gA q.1 q.2.1*gB q.1 q.2.2.1*gC q.1 q.2.2.2*uFn q.1 q.2.1 q.2.2.1*vFn q.1 q.2.2.1 q.2.2.2*rFn q.1 q.2.1 q.2.2.2*f0 q.2.1 q.2.2.1 q.2.2.2:=by
   symm
   refine sum_bij (fun q _=>mkX q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ ?_ ?_ ?_
   .
    intro q hq;simp only [WW,mem_product,Fintype.mem_piFinset] at hq ⊢
    intro v;dsimp only [mkX]
    by_cases hv1:v≠i0/\v≠j0/\v≠k0
    . rw [dif_pos hv1];exact hq.1 ⟨v,hv1⟩
    .
     rw [dif_neg hv1]
     by_cases hv2:v=i0
     . rw [if_pos hv2,hv2];exact hq.2.1
     .
      rw [if_neg hv2]
      by_cases hv3:v=j0
      . rw [if_pos hv3,hv3];exact hq.2.2.1
      .
       rw [if_neg hv3]
       have hv4:v=k0:=by by_contra h;exact hv1 ⟨hv2,hv3,h⟩
       rw [hv4];exact hq.2.2.2
   .
    intro ⟨w1,x1,y1,z1⟩ _ ⟨w2,x2,y2,z2⟩ _ heq
    have hi:x1=x2:=(hD w1 x1 y1 z1).symm.trans ((congrFun heq i0).trans (hD w2 x2 y2 z2))
    have hj:y1=y2:=(hE w1 x1 y1 z1).symm.trans ((congrFun heq j0).trans (hE w2 x2 y2 z2))
    have hk:z1=z2:=(hF w1 x1 y1 z1).symm.trans ((congrFun heq k0).trans (hF w2 x2 y2 z2))
    have hw:w1=w2:=funext fun u=>(hG w1 x1 y1 z1 u).symm.trans ((congrFun heq u.1).trans (hG w2 x2 y2 z2 u))
    exact Prod.ext hw (Prod.ext hi (Prod.ext hj hk))
   .
    intro xv hxv;simp only [Fintype.mem_piFinset] at hxv
    refine ⟨(fun u=>xv u.1,xv i0,xv j0,xv k0),?_,funext fun v=>?_⟩
    . simp only [WW,mem_product,Fintype.mem_piFinset];exact ⟨fun u=>hxv u.1,hxv i0,hxv j0,hxv k0⟩
    .
     dsimp only [mkX]
     by_cases hv1:v≠i0/\v≠j0/\v≠k0
     . rw [dif_pos hv1]
     .
      rw [dif_neg hv1]
      by_cases hv2:v=i0
      . rw [if_pos hv2,hv2]
      .
       rw [if_neg hv2]
       by_cases hv3:v=j0
       . rw [if_pos hv3,hv3]
       .
        rw [if_neg hv3]
        have hv4:v=k0:=by by_contra h;exact hv1 ⟨hv2,hv3,h⟩
        rw [hv4]
   .
    intro ⟨w,x,y,z⟩ _
    rw [h6,hD,hE,hF]
    have hSW':(SW.map fun e=>x9 χ (col e.1 e.2) (mkX w x y z e.1) (mkX w x y z e.2)).prod=gW w:=by
     dsimp only [gW,jG];congr 1;refine List.map_congr_left fun e he=>?_
     have m:=hm e he
     have h1:e.1≠i0/\e.1≠j0/\e.1≠k0:=⟨m.2.1,m.2.2.1,m.2.2.2.1⟩
     have h2:e.2≠i0/\e.2≠j0/\e.2≠k0:=⟨m.2.2.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2⟩
     simp [mkX,h1,h2]
    have hArm_eq':∀ (L:List (Fin m × Fin m)) (v0:Fin m) (val:Fin n),(v0=i0\/v0=j0\/v0=k0)->mkX w x y z v0=val->(∀ e∈L,(e.1=v0/\e.2≠i0/\e.2≠j0/\e.2≠k0)\/(e.2=v0/\e.1≠i0/\e.1≠j0/\e.1≠k0))->(L.map fun e=>x9 χ (col e.1 e.2) (mkX w x y z e.1) (mkX w x y z e.2)).prod=gArmOf L w val:=by
     intro L v0 val hv0 hval hL;dsimp only [gArmOf,jH];congr 1;refine List.map_congr_left fun e he=>?_
     rcases hL e he with ⟨h1,h2⟩ | ⟨h1,h2⟩
     .
      have hO : ¬ (e.1≠i0/\e.1≠j0/\e.1≠k0):=by
       rw [h1];rintro ⟨x1,x2,x3⟩;rcases hv0 with rfl | rfl | rfl;exact x1 rfl;exact x2 rfl;exact x3 rfl
      rw [dif_neg hO,dif_pos h2,h1,hval,hG w x y z ⟨e.2,h2⟩]
     . rw [dif_pos h2,h1,hval,hG w x y z ⟨e.1,h2⟩]
    have hP:(E3'.map fun e=>zd H (mkX w x y z e.1) (mkX w x y z e.2.1) (mkX w x y z e.2.2)).prod=uFn w x y*vFn w y z*rFn w x z:=by
     rw [jy E3' (fun e=>decide (e.1≠k0/\e.2.1≠k0/\e.2.2≠k0)),jy E_has_k (fun e=>decide (e.1≠i0/\e.2.1≠i0/\e.2.2≠i0)),<- mul_assoc]
     congr 1;congr 1
     .
      congr 1;refine List.map_congr_left fun e he=>?_
      simp only [List.mem_filter,decide_eq_true_eq] at he
      rw [hJ w x y z d0 e.1 he.2.1,hJ w x y z d0 e.2.1 he.2.2.1,hJ w x y z d0 e.2.2 he.2.2.2]
     .
      congr 1;refine List.map_congr_left fun e he=>?_
      simp only [List.mem_filter,decide_eq_true_eq] at he
      rw [hH w x d0 y z e.1 he.2.1,hH w x d0 y z e.2.1 he.2.2.1,hH w x d0 y z e.2.2 he.2.2.2]
     .
      congr 1;refine List.map_congr_left fun e he=>?_
      have hnj:=hu e he
      rw [hI w x y d0 z e.1 hnj.1,hI w x y d0 z e.2.1 hnj.2.1,hI w x y d0 z e.2.2 hnj.2.2]
    rw [hSW',hArm_eq' Sa i0 x (Or.inl rfl) (hD ..) (fun e h=>(ho e h).2),hArm_eq' Sb j0 y (Or.inr (Or.inl rfl)) (hE ..) (fun e h=>(hp e h).2),hArm_eq' Sc k0 z (Or.inr (Or.inr rfl)) (hF ..) (fun e h=>(hr e h).2),hP]
    dsimp only [gA,gB,gC,f0,ze,a,b,c];ring
  rw [hK];simp only [sum_product]
 have hQ:∀ (c0:Fin t) (x y:Fin n),x9 χ c0 x y*x9 χ c0 x y=x9 χ c0 x y:=by
  intro c0 x y;unfold x9;split_ifs <;> norm_num
 have hR:∀ w,0<= gW w:=fun w=>by
  dsimp only [gW,jG];exact jA fun e _=>by split_ifs;exact zn _ _ _ _;exact le_rfl;exact le_rfl
 have hS:∀ w,gW w*gW w=gW w:=fun w=>by
  dsimp only [gW,jG];exact jC fun e _=>by split_ifs;exact hQ _ _ _;norm_num;norm_num
 have hT:∀ L w val,0<= gArmOf L w val:=fun L w val=>by
  dsimp only [gArmOf,jH];exact jA fun e _=>by split_ifs;exact zn _ _ _ _;exact zn _ _ _ _;exact le_rfl
 have hU:∀ L w val,gArmOf L w val*gArmOf L w val=gArmOf L w val:=fun L w val=>by
  dsimp only [gArmOf,jH];exact jC fun e _=>by split_ifs;exact hQ _ _ _;exact hQ _ _ _;norm_num
 have hV:=jF WW (V i0) (V j0) (V k0) gW gA gB gC
  (x9 χ a) (x9 χ b) (x9 χ c) uFn vFn rFn f0
  hR hS (hT Sa) (hU Sa) (hT Sb) (hU Sb) (hT Sc) (hU Sc)
  (zn χ a) (hQ a) (zn χ b) (hQ b) (zn χ c) (hQ c)
  (fun w x y=>by rw [abs_of_nonneg (jA fun _ _=>zx _ _ _ _)];exact jB (fun _ _=>zx _ _ _ _) (fun _ _=>zy _ _ _ _))
  (fun w y z=>by rw [abs_of_nonneg (jA fun _ _=>zx _ _ _ _)];exact jB (fun _ _=>zx _ _ _ _) (fun _ _=>zy _ _ _ _))
  (fun w x z=>by rw [abs_of_nonneg (jA fun _ _=>zx _ _ _ _)];exact jB (fun _ _=>zx _ _ _ _) (fun _ _=>zy _ _ _ _))
  (fun x y z=>by dsimp only [f0,ze];calc _ = (zd H x y z - α0)*((x9 χ a x y*x9 χ a x y)*x9 χ b y z*x9 χ c x z):=by ring
   _ = _:=by rw [hQ])
  (fun x y z=>by dsimp only [f0,ze];calc _ = (zd H x y z - α0)*(x9 χ a x y*(x9 χ b y z*x9 χ b y z)*x9 χ c x z):=by ring
   _ = _:=by rw [hQ])
  (fun x y z=>by dsimp only [f0,ze];calc _ = (zd H x y z - α0)*(x9 χ a x y*x9 χ b y z*(x9 χ c x z*x9 χ c x z)):=by ring
   _ = _:=by rw [hQ])
 let DW:=(SW.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
 let Da:=(Sa.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
 let Db:=(Sb.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
 let Dc:=(Sc.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
 let dab:=za χ a (V i0) (V j0);let dbc:=za χ b (V j0) (V k0);let dac:=za χ c (V i0) (V k0)
 have hW:D_S2=dab*dbc*dac*(DW*Da*Db*Dc):=h6 _
 have hX:0<= DW:=jA fun _ _=>zq _ _ _ _
 have hY:DW<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have hZ:0<= Da:=jA fun _ _=>zq _ _ _ _
 have h10:Da<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have h11:0<= Db:=jA fun _ _=>zq _ _ _ _
 have h13:Db<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have h14:0<= Dc:=jA fun _ _=>zq _ _ _ _
 have h15:Dc<= 1:=jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _)
 have h16:0<= dab:=zq _ _ _ _;have h17:dab<= 1:=zr _ _ _ _
 have h18:0<= dbc:=zq _ _ _ _;have h19:dbc<= 1:=zr _ _ _ _
 have h20:0<= dac:=zq _ _ _ _;have h21:dac<= 1:=zr _ _ _ _
 let VW:O:=∏ u:W,((V u.1).card:O)
 let Xc:O:=((V i0).card:O);let Yc:O:=((V j0).card:O);let Zc:O:=((V k0).card:O)
 have h22:(∏ i:Fin m,((V i).card:O))=VW*Xc*Yc*Zc:=by
  have hK:(∏ i:Fin m,((V i).card:O))=∏ u:W ⊕ Fin 3,((V (Sum.elim Subtype.val ![i0,j0,k0] u)).card:O):=by
   symm
   refine prod_bij (fun u _=>Sum.elim Subtype.val ![i0,j0,k0] u)
    (fun _ _=>mem_univ _) ?_ ?_ (fun _ _=>rfl)
   .
    intro u1 _ u2 _ heq;cases u1 with
    | inl w1=>cases u2 with
     | inl w2=>exact congrArg Sum.inl (Subtype.ext heq)
     | inr r2 =>
           fin_cases r2
           . exact absurd heq w1.2.1
           . exact absurd heq w1.2.2.1
           . exact absurd heq w1.2.2.2
    | inr r1=>cases u2 with
     | inl w2 =>
           fin_cases r1
           . exact absurd heq.symm w2.2.1
           . exact absurd heq.symm w2.2.2.1
           . exact absurd heq.symm w2.2.2.2
     | inr r2 =>
           fin_cases r1 <;> fin_cases r2 <;>
           first | rfl | exact absurd heq hij.ne | exact absurd heq hij.ne' |
               exact absurd heq hjk.ne | exact absurd heq hjk.ne' |
               exact absurd heq hik.ne | exact absurd heq hik.ne'
   .
    intro v _
    by_cases hv:v≠i0/\v≠j0/\v≠k0
    . exact ⟨Sum.inl ⟨v,hv⟩,mem_univ _,rfl⟩
    .
     by_cases hi:v=i0
     . exact ⟨Sum.inr 0,mem_univ _,hi.symm⟩
     .
      by_cases hj:v=j0
      . exact ⟨Sum.inr 1,mem_univ _,hj.symm⟩
      . exact ⟨Sum.inr 2,mem_univ _,(show v=k0 by by_contra h;exact hv ⟨hi,hj,h⟩).symm⟩
  rw [hK,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  dsimp only [VW,Xc,Yc,Zc];ring
 have h23:0<= VW:=prod_nonneg fun _ _=>Nat.cast_nonneg _
 have h24:0<= Xc:=Nat.cast_nonneg _;have h25:0<= Yc:=Nat.cast_nonneg _;have h26:0<= Zc:=Nat.cast_nonneg _
 obtain ⟨hE1_bd,hE2_bd,hE3c_bd⟩:=jJ V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0
  SW Sa Sb Sc hl hf hg hh hm ho hp hr ht he0_S2.1 he0_S2.2.1 he0_S2.2.2
 have h27:=jK H V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0
  SW Sa Sb Sc hl hf hg hh hm ho hp hr ht δ he0_oct
 let M1:=DW*Da*Db*dab;let M2:=DW*Db*Dc ^ 2*dbc ^ 2
 let M3:=DW*Da ^ 2*Dc ^ 2*dac ^ 4;let M4:=DW*Da ^ 2*Db ^ 2*Dc ^ 2*(δ ^ 8*(dab*dbc*dac) ^ 4)
 have h28:0<= M1:=mul_nonneg (mul_nonneg (mul_nonneg hX hZ) h11) h16
 have h29:0<= M2:=mul_nonneg (mul_nonneg (mul_nonneg hX h11) (sq_nonneg Dc)) (sq_nonneg dbc)
 have h30:0<= M3:=mul_nonneg (mul_nonneg (mul_nonneg hX (sq_nonneg Da)) (sq_nonneg Dc)) (pow_nonneg h20 4)
 have h31:0<= M4:=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hX (sq_nonneg Da)) (sq_nonneg Db)) (sq_nonneg Dc))
  (mul_nonneg (pow_nonneg hδ.le 8) (pow_nonneg (mul_nonneg (mul_nonneg h16 h18) h20) 4))
 change D_lb<= D_S2 at hD_le
 have h32:D_lb<= M1:=hD_le.trans (by
  rw [hW];have h1:dbc*dac*Dc<= 1:=mul_le_one₀ (mul_le_one₀ h19 h20 h21) h14 h15
  calc dab*dbc*dac*(DW*Da*Db*Dc)=M1*(dbc*dac*Dc):=by dsimp only [M1];ring
   _ <= M1*1:=mul_le_mul_of_nonneg_left h1 h28
   _ = M1:=mul_one _)
 have h33:D_lb ^ 2<= M2:=(pow_le_pow_left₀ hD_pos.le hD_le 2).trans (by
  rw [hW];have h1:DW*(Da ^ 2*Db*dab ^ 2*dac ^ 2)<= 1:=mul_le_one₀ hY (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Da) h11) (sq_nonneg dab)) (sq_nonneg dac))
    (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hZ h10) h11 h13) (sq_nonneg dab) (pow_le_one₀ h16 h17)) (sq_nonneg dac) (pow_le_one₀ h20 h21))
  calc (dab*dbc*dac*(DW*Da*Db*Dc)) ^ 2=M2*(DW*(Da ^ 2*Db*dab ^ 2*dac ^ 2)):=by dsimp only [M2];ring
   _ <= M2*1:=mul_le_mul_of_nonneg_left h1 h29
   _ = M2:=mul_one _)
 have h34:D_lb ^ 4<= M3:=(pow_le_pow_left₀ hD_pos.le hD_le 4).trans (by
  rw [hW]
  have h1:DW ^ 3*Da ^ 2*Db ^ 4*Dc ^ 2*dab ^ 4*dbc ^ 4<= 1:=mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hX hY)
    (pow_nonneg hZ 2) (pow_le_one₀ hZ h10)) (pow_nonneg h11 4) (pow_le_one₀ h11 h13))
    (pow_nonneg h14 2) (pow_le_one₀ h14 h15)) (pow_nonneg h16 4) (pow_le_one₀ h16 h17))
    (pow_nonneg h18 4) (pow_le_one₀ h18 h19)
  calc (dab*dbc*dac*(DW*Da*Db*Dc)) ^ 4=M3*(DW ^ 3*Da ^ 2*Db ^ 4*Dc ^ 2*dab ^ 4*dbc ^ 4):=by dsimp only [M3];ring
   _ <= M3*1:=mul_le_mul_of_nonneg_left h1 h30
   _ = M3:=mul_one _)
 have h35 : δ ^ 8*D_lb ^ 4<= M4:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hD_le 4) (pow_nonneg hδ.le 8)).trans (by
   rw [hW]
   have h1:DW ^ 3*Da ^ 2*Db ^ 2*Dc ^ 2<= 1:=mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hX hY)
     (pow_nonneg hZ 2) (pow_le_one₀ hZ h10)) (pow_nonneg h11 2) (pow_le_one₀ h11 h13))
     (pow_nonneg h14 2) (pow_le_one₀ h14 h15)
   calc δ ^ 8*(dab*dbc*dac*(DW*Da*Db*Dc)) ^ 4=M4*(DW ^ 3*Da ^ 2*Db ^ 2*Dc ^ 2):=by dsimp only [M4];ring
    _ <= M4*1:=mul_le_mul_of_nonneg_left h1 h31
    _ = M4:=mul_one _)
 have hLη : ((S2.length:O)+1)*η<= δ ^ 16*D_lb ^ 8/16:=by
  have h36:(0:O)< (S2.length:O)+1:=by positivity
  have h1:=mul_le_mul_of_nonneg_left hη_small h36.le
  rwa [show ((S2.length:O)+1)*(δ ^ 16*D_lb ^ 8/(16*((S2.length:O)+1)))=δ ^ 16*D_lb ^ 8/16 by field_simp] at h1
 have h37 : δ ^ 16*D_lb ^ 8<= D_lb ^ 4:=by
  calc δ ^ 16*D_lb ^ 8=(δ ^ 16*D_lb ^ 4)*D_lb ^ 4:=by ring
   _ <= 1*D_lb ^ 4:=mul_le_mul_of_nonneg_right (mul_le_one₀ (pow_le_one₀ hδ.le hδ1) (by positivity) (pow_le_one₀ hD_pos.le h5)) (by positivity)
   _ = D_lb ^ 4:=one_mul _
 have h38:D_lb ^ 4<= D_lb ^ 2:=by
  calc D_lb ^ 4=D_lb ^ 2*D_lb ^ 2:=by ring
   _ <= 1*D_lb ^ 2:=mul_le_mul_of_nonneg_right (pow_le_one₀ hD_pos.le h5) (by positivity)
   _ = D_lb ^ 2:=one_mul _
 have h39:D_lb ^ 2<= D_lb:=by
  calc D_lb ^ 2=D_lb*D_lb:=by ring
   _ <= 1*D_lb:=mul_le_mul_of_nonneg_right h5 hD_pos.le
   _ = D_lb:=one_mul _
 let E1:=∑ w∈WW,∑ x∈V i0,∑ y∈V j0,gW w*gA w x*gB w y*x9 χ a x y
 let E2:=∑ w∈WW,∑ y∈V j0,∑ z0∈V k0,∑ z1∈V k0,gW w*gB w y*gC w z0*gC w z1*x9 χ b y z0*x9 χ b y z1
 let E3c:=∑ w∈WW,∑ x0∈V i0,∑ x1∈V i0,∑ z0∈V k0,∑ z1∈V k0,gW w*gA w x0*gA w x1*gC w z0*gC w z1*x9 χ c x0 z0*x9 χ c x0 z1*x9 χ c x1 z0*x9 χ c x1 z1
 let I3:=∑ x0∈V i0,∑ x1∈V i0,∑ y0∈V j0,∑ y1∈V j0,∑ z0∈V k0,∑ z1∈V k0,(∑ w∈WW,gW w*gA w x0*gA w x1*gB w y0*gB w y1*gC w z0*gC w z1)*(f0 x0 y0 z0*f0 x0 y0 z1*f0 x0 y1 z0*f0 x0 y1 z1*f0 x1 y0 z0*f0 x1 y0 z1*f0 x1 y1 z0*f0 x1 y1 z1)
 have hF1:E1<= 2*M1*(VW*Xc*Yc):=by
  change E1<= (M1+((S2.length:O)+1)*η)*(VW*Xc*Yc) at hE1_bd
  exact hE1_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg h23 h24) h25))
 have hF2:E2<= 2*M2*(VW*Yc*Zc ^ 2):=by
  change E2<= (M2+2*((S2.length:O)+1)*η)*(VW*Yc*Zc ^ 2) at hE2_bd
  exact hE2_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg h23 h25) (sq_nonneg Zc)))
 have hF3:E3c<= 2*M3*(VW*Xc ^ 2*Zc ^ 2):=by
  change E3c<= (M3+4*((S2.length:O)+1)*η)*(VW*Xc ^ 2*Zc ^ 2) at hE3c_bd
  exact hE3c_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg h23 (sq_nonneg Xc)) (sq_nonneg Zc)))
 have hF4:I3<= 2*M4*(VW*Xc ^ 2*Yc ^ 2*Zc ^ 2):=by
  change I3<= (M4+Real.sqrt (8*((S2.length:O)+1)*η))*(VW*Xc ^ 2*Yc ^ 2*Zc ^ 2) at h27
  have h40:8*((S2.length:O)+1)*η<= (δ ^ 8*D_lb ^ 4) ^ 2:=by
   calc 8*((S2.length:O)+1)*η=8*(((S2.length:O)+1)*η):=by ring
    _ <= 8*(δ ^ 16*D_lb ^ 8/16):=by linarith
    _ <= δ ^ 16*D_lb ^ 8:=by have:0<= δ ^ 16*D_lb ^ 8:=mul_nonneg (pow_nonneg hδ.le 16) (pow_nonneg hD_pos.le 8);linarith
    _ = (δ ^ 8*D_lb ^ 4) ^ 2:=by ring
  have hsq:Real.sqrt (8*((S2.length:O)+1)*η)<= M4:=(Real.sqrt_le_sqrt h40).trans
    ((Real.sqrt_sq (mul_nonneg (pow_nonneg hδ.le 8) (pow_nonneg hD_pos.le 4))).le.trans h35)
  exact h27.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg h23 (sq_nonneg Xc)) (sq_nonneg Yc)) (sq_nonneg Zc)))
 have h41:0<= E1:=sum_nonneg fun w _=>sum_nonneg fun x _=>sum_nonneg fun y _=>mul_nonneg (mul_nonneg (mul_nonneg (hR w) (hT Sa w x)) (hT Sb w y)) (zn _ _ _ _)
 have h42:0<= E2:=sum_nonneg fun w _=>sum_nonneg fun y _=>sum_nonneg fun z0 _=>sum_nonneg fun z1 _=>mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hR w) (hT Sb w y))
   (hT Sc w z0)) (hT Sc w z1)) (zn _ _ _ _)) (zn _ _ _ _)
 have h43:0<= E3c:=sum_nonneg fun w _=>sum_nonneg fun x0 _=>sum_nonneg fun x1 _=>sum_nonneg fun z0 _=>sum_nonneg fun z1 _=>mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (hR w) (hT Sa w x0)) (hT Sa w x1)) (hT Sc w z0)) (hT Sc w z1))
    (zn _ _ _ _)) (zn _ _ _ _)) (zn _ _ _ _)) (zn _ _ _ _)
 have h44:(∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x i0) (x j0) (x k0) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod) ^ 8<= (2*δ*D_S2*∏ i:Fin m,((V i).card:O)) ^ 8:=by
  rw [hC]
  by_cases hI3_nn:0<= I3
  .
   have h12:=mul_le_mul (pow_le_pow_left₀ h41 hF1 4) (pow_le_pow_left₀ h42 hF2 2)
    (pow_nonneg h42 2) (pow_nonneg (h41.trans hF1) 4)
   have h45:=mul_le_mul h12 hF3 h43 (mul_nonneg (pow_nonneg (h41.trans hF1) 4) (pow_nonneg (h42.trans hF2) 2))
   have h46:=mul_le_mul h45 hF4 hI3_nn (mul_nonneg (mul_nonneg (pow_nonneg (h41.trans hF1) 4) (pow_nonneg (h42.trans hF2) 2)) (h43.trans hF3))
   refine hV.trans (h46.trans (le_of_eq ?_))
   rw [h22,hW];dsimp only [M1,M2,M3,M4];ring
  .
   push Not at hI3_nn
   have h47:0<= E1 ^ 4*E2 ^ 2*E3c:=mul_nonneg (mul_nonneg (pow_nonneg h41 4) (pow_nonneg h42 2)) h43
   exact hV.trans ((mul_nonpos_of_nonneg_of_nonpos h47 hI3_nn.le).trans (Even.pow_nonneg (by decide) _))
 have h48 : |∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x i0) (x j0) (x k0) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod| ^ 8<= (2*δ*D_S2*∏ i:Fin m,((V i).card:O)) ^ 8:=by
  have hpe:∀ r:O,|r| ^ 8=r ^ 8:=fun r=>by
   rw [show (8 : ℕ)=2*4 by norm_num,pow_mul,sq_abs,<- pow_mul]
  rw [hpe];exact h44
 exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (jA fun _ _=>zq _ _ _ _))
  (prod_nonneg fun _ _=>Nat.cast_nonneg _)) (by norm_num:8≠0)).mp h48
lemma jM {m n t : ℕ} (H:Edges n) (V:Fin m->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (S2:List (Fin m × Fin m)) (hS2_lt:∀ e∈S2,e.1< e.2) (hS2_nd:S2.Nodup) (δ η D_lb:O) (hδ : 0< δ) (hδ1 : δ<= 1) (hη : 0<= η) (hD_pos:0< D_lb) (hD_le:D_lb<= (S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod) (hη_small : η<= δ ^ 16*D_lb ^ 8/(16*((S2.length:O)+1))) (hS2_reg:∀ e∈S2,zc χ (col e.1 e.2) (V e.1) (V e.2) η) (E3:List (Fin m × Fin m × Fin m)) (hE3_nd:E3.Nodup) (hE3_lt:∀ e∈E3,e.1< e.2.1/\e.2.1< e.2.2) (hE3_S2:∀ e∈E3,(e.1,e.2.1)∈S2/\(e.2.1,e.2.2)∈S2/\(e.1,e.2.2)∈S2) (hE3_oct:∀ e∈E3,zj H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2) (V e.1) (V e.2.1) (V e.2.2) δ) : |∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(E3.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod-(E3.map fun e=>zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2) (V e.1) (V e.2.1) (V e.2.2)).prod*(S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod*∏ i:Fin m,((V i).card:O)|<= (2*(E3.length:O)+1)*δ*(S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod*∏ i:Fin m,((V i).card:O):=by
 let D_S2:=(S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod
 let Vp:=∏ i:Fin m,((V i).card:O)
 induction E3 with
 | nil =>
  simp only [List.map_nil,List.prod_nil,mul_one,one_mul,List.length_nil,Nat.cast_zero,mul_zero,zero_add]
  have h0:=jE V χ col S2 η hη hS2_reg id S2 hS2_lt hS2_nd (fun e he=>he)
  have h6:D_lb<= 1:=hD_le.trans (jB (fun _ _=>zq _ _ _ _) (fun _ _=>zr _ _ _ _))
  have hLη : (S2.length:O)*η<= δ*D_S2:=by
   have h7:(0:O)< (S2.length:O)+1:=by positivity
   have h1:((S2.length:O)+1)*η<= δ ^ 16*D_lb ^ 8/16:=by
    have h:=mul_le_mul_of_nonneg_left hη_small h7.le
    rwa [show ((S2.length:O)+1)*(δ ^ 16*D_lb ^ 8/(16*((S2.length:O)+1)))=δ ^ 16*D_lb ^ 8/16 by field_simp] at h
   have h2 : δ ^ 16*D_lb ^ 8<= δ*D_lb:=by
    calc δ ^ 16*D_lb ^ 8=(δ*D_lb)*(δ ^ 15*D_lb ^ 7):=by ring
     _ <= (δ*D_lb)*1:=mul_le_mul_of_nonneg_left (mul_le_one₀ (pow_le_one₀ hδ.le hδ1) (by positivity) (pow_le_one₀ hD_pos.le h6)) (by positivity)
     _ = δ*D_lb:=mul_one _
   have h3 : δ*D_lb<= δ*D_S2:=mul_le_mul_of_nonneg_left hD_le hδ.le
   have h4:(S2.length:O)*η<= ((S2.length:O)+1)*η:=by nlinarith
   have h5:0<= δ ^ 16*D_lb ^ 8:=by positivity
   linarith
  exact h0.trans (mul_le_mul_of_nonneg_right hLη (prod_nonneg fun _ _=>Nat.cast_nonneg _))
 | cons e0 E3' ih =>
  rw [List.nodup_cons] at hE3_nd
  have hih:=ih hE3_nd.2 (fun e he=>hE3_lt e (List.mem_cons_of_mem _ he))
   (fun e he=>hE3_S2 e (List.mem_cons_of_mem _ he))
   (fun e he=>hE3_oct e (List.mem_cons_of_mem _ he))
  have h8:=jL H V χ col S2 hS2_lt hS2_nd e0 E3'
   (hE3_lt e0 (List.mem_cons_self ..)) hE3_nd.1 (fun e he=>hE3_lt e (List.mem_cons_of_mem _ he))
   (hE3_S2 e0 (List.mem_cons_self ..)) δ η D_lb hδ hδ1 hη hD_pos hD_le hη_small hS2_reg
   (hE3_oct e0 (List.mem_cons_self ..))
  let α0:=zh H χ (col e0.1 e0.2.1) (col e0.2.1 e0.2.2) (col e0.1 e0.2.2) (V e0.1) (V e0.2.1) (V e0.2.2)
  have hα0_0:0<= α0:=zC _ _ _ _ _ _ _ _
  have hα0_1 : α0<= 1:=zD _ _ _ _ _ _ _ _
  let A:=∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x e0.1) (x e0.2.1) (x e0.2.2) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod
  let B:=(∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod) -
   (E3'.map fun e=>zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
    (V e.1) (V e.2.1) (V e.2.2)).prod*D_S2*Vp
  have h9:(∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*((e0 :: E3').map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod) -
    ((e0 :: E3').map fun e=>zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
     (V e.1) (V e.2.1) (V e.2.2)).prod*D_S2*Vp=A+α0*B:=by
   dsimp only [A,B];simp only [List.map_cons,List.prod_cons]
   have h1:∀ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x e0.1) (x e0.2.1) (x e0.2.2)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod)=(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(zd H (x e0.1) (x e0.2.1) (x e0.2.2) - α0)*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod+α0*((S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(E3'.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod):=fun _ _=>by ring
   rw [sum_congr rfl h1,sum_add_distrib,<- mul_sum];ring
  have ha : |α0*B|<= (2*(E3'.length:O)+1)*δ*D_S2*Vp:=by
   rw [abs_mul,abs_of_nonneg hα0_0]
   exact (mul_le_mul_of_nonneg_left hih hα0_0).trans
    (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity)
     (jA fun _ _=>zq _ _ _ _)) (prod_nonneg fun _ _=>Nat.cast_nonneg _)) hα0_1)
  rw [show (S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod=D_S2 from rfl,show (∏ i:Fin m,((V i).card:O))=Vp from rfl,h9]
  have hb:=(abs_add_le A (α0*B)).trans (add_le_add h8 ha)
  refine hb.trans (le_of_eq ?_)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring
lemma jN {m n t : ℕ} (F:Edges m) (hF:∀ s∈F,s.card=3) (H:Edges n) (V:Fin m->Finset (Fin n)) (hVne:∀ i,(V i).Nonempty) (hVdisj:∀ i j,i≠j->Disjoint (V i) (V j)) (χ : Fin n->Fin n->Fin t) (col:Fin m->Fin m->Fin t) (α0 dmin δ η : O) (hα0:0< α0) (hα0_1 : α0<= 1) (hdmin:0< dmin) (hdmin_1:dmin<= 1) (hδ : 0< δ) (hδ1 : δ<= 1) (hη : 0<= η) (hδ_small : δ<= α0 ^ (m ^ 3)/(4*(m:O) ^ 3+2)) (hη_small : η<= δ ^ 16*dmin ^ (8*m ^ 2)/(16*((m:O) ^ 2+1))) (hpair_reg:∀ i j:Fin m,i< j->zc χ (col i j) (V i) (V j) η) (hpair_dens:∀ i j:Fin m,i< j->dmin<= za χ (col i j) (V i) (V j)) (htriad_reg:∀ i j k:Fin m,i< j->j< k->({i,j,k} : Finset (Fin m))∈F->zj H χ (col i j) (col j k) (col i k) (V i) (V j) (V k) δ) (htriad_dens:∀ i j k:Fin m,i< j->j< k->({i,j,k} : Finset (Fin m))∈F->α0<= zh H χ (col i j) (col j k) (col i k) (V i) (V j) (V k)):∃ emb:Fin m ↪ Fin n,∀ s∈F,s.map emb∈H:=by
 classical
 let S2fin:Finset (Fin m × Fin m):=univ.filter fun e=>e.1< e.2
 let S2:List (Fin m × Fin m):=S2fin.toList
 have h4:S2.Nodup:=Finset.nodup_toList _
 have h5:∀ e:Fin m × Fin m,e∈S2<->e.1< e.2:=fun e=>by simp [S2,S2fin]
 have h6:S2.length<= m ^ 2:=by
  rw [Finset.length_toList];exact (card_filter_le _ _).trans (by simp [sq])
 let E3fin:Finset (Fin m × Fin m × Fin m):=univ.filter fun e=>e.1< e.2.1/\e.2.1< e.2.2/\({e.1,e.2.1,e.2.2} : Finset (Fin m))∈F
 let E3:List (Fin m × Fin m × Fin m):=E3fin.toList
 have h7:E3.Nodup:=Finset.nodup_toList _
 have h8:∀ e:Fin m × Fin m × Fin m,e∈E3<->e.1< e.2.1/\e.2.1< e.2.2/\({e.1,e.2.1,e.2.2} : Finset (Fin m))∈F:=fun e=>by
  simp [E3,E3fin]
 have h9:E3.length<= m ^ 3:=by
  rw [Finset.length_toList];exact (card_filter_le _ _).trans (by simp [pow_succ,mul_assoc])
 let D_lb:=dmin ^ (m ^ 2)
 have ha:0< D_lb:=pow_pos hdmin _
 have hc:D_lb<= (S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod:=by
  have hd:∀ (L:List (Fin m × Fin m)),(∀ e∈L,dmin<= za χ (col e.1 e.2) (V e.1) (V e.2))->dmin ^ L.length<= (L.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod:=by
   intro L;induction L with
   | nil=>intro _;simp
   | cons e t ih =>
    intro hL;simp only [List.length_cons,pow_succ',List.map_cons,List.prod_cons]
    exact mul_le_mul (hL e (List.mem_cons_self ..)) (ih fun b hb=>hL b (List.mem_cons_of_mem _ hb))
     (pow_nonneg hdmin.le _) (zq _ _ _ _)
  exact (pow_le_pow_of_le_one hdmin.le hdmin_1 h6).trans
   (hd S2 fun e he=>hpair_dens e.1 e.2 ((h5 e).mp he))
 have hη' : η<= δ ^ 16*D_lb ^ 8/(16*((S2.length:O)+1)):=by
  have hf:D_lb ^ 8=dmin ^ (8*m ^ 2):=by dsimp only [D_lb];rw [<- pow_mul,mul_comm]
  rw [hf]
  have hg:(S2.length:O)+1<= (m:O) ^ 2+1:=by
   have:(S2.length:O)<= (m:O) ^ 2:=by exact_mod_cast h6
   linarith
  exact hη_small.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
 have hh:=jM H V χ col S2 (fun e he=>(h5 e).mp he) h4
  δ η D_lb hδ hδ1 hη ha hc hη'
  (fun e he=>hpair_reg e.1 e.2 ((h5 e).mp he)) E3 h7
  (fun e he=>⟨((h8 e).mp he).1,((h8 e).mp he).2.1⟩)
  (fun e he=>let h:=(h8 e).mp he;⟨(h5 _).mpr h.1,(h5 _).mpr h.2.1,(h5 _).mpr (h.1.trans h.2.1)⟩)
  (fun e he=>let h:=(h8 e).mp he;htriad_reg e.1 e.2.1 e.2.2 h.1 h.2.1 h.2.2)
 have hα_ge : α0 ^ (m ^ 3)<= (E3.map fun e=>zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
    (V e.1) (V e.2.1) (V e.2.2)).prod:=by
  have hd:∀ (L:List (Fin m × Fin m × Fin m)),(∀ e∈L,α0<= zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2) (V e.1) (V e.2.1) (V e.2.2))->α0 ^ L.length<= (L.map fun e=>zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2) (V e.1) (V e.2.1) (V e.2.2)).prod:=by
   intro L;induction L with
   | nil=>intro _;simp
   | cons e t ih =>
    intro hL;simp only [List.length_cons,pow_succ',List.map_cons,List.prod_cons]
    exact mul_le_mul (hL e (List.mem_cons_self ..)) (ih fun b hb=>hL b (List.mem_cons_of_mem _ hb))
     (pow_nonneg hα0.le _) (zC _ _ _ _ _ _ _ _)
  exact (pow_le_pow_of_le_one hα0.le hα0_1 h9).trans
   (hd E3 fun e he=>let h:=(h8 e).mp he;htriad_dens e.1 e.2.1 e.2.2 h.1 h.2.1 h.2.2)
 have hi:(2*(E3.length:O)+1)*δ< α0 ^ (m ^ 3):=by
  have hj:(E3.length:O)<= (m:O) ^ 3:=by exact_mod_cast h9
  have h1:=mul_le_mul (show 2*(E3.length:O)+1<= 2*(m:O) ^ 3+1 by linarith) hδ_small hδ.le (by positivity)
  have h2:(2*(m:O) ^ 3+1)*(α0 ^ (m ^ 3)/(4*(m:O) ^ 3+2))=α0 ^ (m ^ 3)/2:=by
   have hne:(2*(m:O) ^ 3+1)≠0:=by positivity
   rw [show 4*(m:O) ^ 3+2=2*(2*(m:O) ^ 3+1) by ring];field_simp
  have h3:0< α0 ^ (m ^ 3):=pow_pos hα0 _
  linarith
 have hk:0< ∏ i:Fin m,((V i).card:O):=Finset.prod_pos fun i _=>Nat.cast_pos.mpr (hVne i).card_pos
 have hl:0< (S2.map fun e=>za χ (col e.1 e.2) (V e.1) (V e.2)).prod:=lt_of_lt_of_le ha hc
 have hm:0< ∑ x∈Fintype.piFinset V,(S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(E3.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod:=by
  have hlo:=(abs_le.mp hh).1
  have hn:=mul_pos (show 0< (E3.map fun e=>zh H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
    (V e.1) (V e.2.1) (V e.2.2)).prod-(2*(E3.length:O)+1)*δ by linarith) (mul_pos hl hk)
  linarith
 have hex:∃ x∈Fintype.piFinset V,0< (S2.map fun e=>x9 χ (col e.1 e.2) (x e.1) (x e.2)).prod*(E3.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod:=by
  by_contra hall;push Not at hall;linarith [Finset.sum_nonpos hall]
 obtain ⟨x,hx_mem,hx_pos⟩:=hex
 simp only [Fintype.mem_piFinset] at hx_mem
 have ho:Function.Injective x:=fun i j hij=>by
  by_contra hne;exact disjoint_left.mp (hVdisj i j hne) (hx_mem i) (hij ▸ hx_mem j)
 refine ⟨⟨x,ho⟩,fun s hs=>?_⟩
 obtain ⟨u,v,w,huv,huw,hvw,rfl⟩:=card_eq_three.mp (hF s hs)
 have hp:∃ a' b' c':Fin m,a'< b'/\b'< c'/\({a',b',c'} : Finset (Fin m))={u,v,w}:=by
  rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huw with h2 | h2 <;>
   rcases lt_or_gt_of_ne hvw with h3 | h3
  . exact ⟨u,v,w,h1,h3,rfl⟩
  . exact ⟨u,w,v,h2,h3,by ext z;simp;tauto⟩
  . exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  . exact ⟨w,u,v,h2,h1,by ext z;simp;tauto⟩
  . exact ⟨v,u,w,h1,h2,by ext z;simp;tauto⟩
  . exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  . exact ⟨v,w,u,h3,h2,by ext z;simp;tauto⟩
  . exact ⟨w,v,u,h3,h1,by ext z;simp;tauto⟩
 obtain ⟨a',b',c',hab,hbc,hset⟩:=hp
 have hq:(a',b',c')∈E3:=(h8 _).mpr ⟨hab,hbc,hset.symm ▸ hs⟩
 have hr:zd H (x a') (x b') (x c')≠0:=by
  intro h0
  have ht:(E3.map fun e=>zd H (x e.1) (x e.2.1) (x e.2.2)).prod=0:=List.prod_eq_zero (List.mem_map.mpr ⟨(a',b',c'),hq,h0⟩)
  rw [ht,mul_zero] at hx_pos;exact lt_irrefl 0 hx_pos
 have hu:({x a',x b',x c'} : Finset (Fin n))∈H:=by
  unfold zd at hr;by_contra hnot;exact hr (by simp [hnot])
 rw [<- hset];simpa [map_insert,map_singleton] using hu
lemma jO {α : Type*} [DecidableEq α] {r : ℕ} (T:Finset α) {i j k:Fin r} (hij:i≠j) (hjk:j≠k) (hik:i≠k) (h : α->α->α->O):∑ samp∈Fintype.piFinset (fun _:Fin r=>T),h (samp i) (samp j) (samp k)=(T.card:O) ^ (r-3)*∑ a∈T,∑ b∈T,∑ c∈T,h a b c:=by
 let W:={w:Fin r // w≠i/\w≠j/\w≠k}
 let SW:=Fintype.piFinset (fun _:W=>T)
 have h0:∑ samp∈Fintype.piFinset (fun _:Fin r=>T),h (samp i) (samp j) (samp k)=∑ p∈SW ×ˢ (T ×ˢ (T ×ˢ T)),h p.2.1 p.2.2.1 p.2.2.2:=by
  symm
  refine sum_bij
   (fun p _ w=>if hw:w≠i/\w≠j/\w≠k then p.1 ⟨w,hw⟩
    else if w=i then p.2.1 else if w=j then p.2.2.1 else p.2.2.2) ?_ ?_ ?_ ?_
  .
   intro p hp;simp only [SW,mem_product,Fintype.mem_piFinset] at hp ⊢
   intro w;split_ifs with h1 h2 h3
   . exact hp.1 ⟨w,h1⟩
   . exact hp.2.1
   . exact hp.2.2.1
   . exact hp.2.2.2
  .
   intro p1 _ p2 _ heq
   have hi:=congrFun heq i;simp only [ne_eq,not_true_eq_false,false_and,↓reduceDIte,↓reduceIte] at hi
   have hj:=congrFun heq j;simp only [ne_eq,not_true_eq_false,false_and,and_false,↓reduceDIte,hij.symm,↓reduceIte] at hj
   have hk:=congrFun heq k;simp only [ne_eq,not_true_eq_false,and_false,↓reduceDIte,hik.symm,hjk.symm,↓reduceIte] at hk
   refine Prod.ext (funext fun ⟨w,hw⟩=>?_) (Prod.ext hi (Prod.ext hj hk))
   have:=congrFun heq w;simpa [hw] using this
  .
   intro samp hs;simp only [Fintype.mem_piFinset] at hs
   refine ⟨(fun w=>samp w.1,samp i,samp j,samp k),by simp [SW,hs],funext fun w=>?_⟩
   split_ifs with h1 h2 h3
   . rfl
   . subst h2;rfl
   . subst h3;rfl
   .
    have h4:w=k:=by tauto
    subst h4;rfl
  . intro p _;simp [hij.symm,hik.symm,hjk.symm]
 rw [h0,sum_product]
 have hr:∀ x∈SW,∑ y∈T ×ˢ (T ×ˢ T),h (x,y).2.1 (x,y).2.2.1 (x,y).2.2.2=∑ a∈T,∑ b∈T,∑ c∈T,h a b c:=fun _ _=>by simp only [sum_product]
 rw [sum_congr rfl hr,sum_const,nsmul_eq_mul]
 congr 1
 have h5:SW.card=T.card ^ (r-3):=by
  simp only [SW,Fintype.card_piFinset,prod_const,card_univ]
  have hc:Fintype.card W=r-3:=by
   rw [Fintype.card_subtype]
   have heq:(univ.filter fun w:Fin r=>w≠i/\w≠j/\w≠k)=((univ.erase i).erase j).erase k:=by
    ext w;simp;tauto
   rw [heq,card_erase_of_mem (by simp [hik.symm,hjk.symm]),card_erase_of_mem (by simp [hij.symm]),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
   omega
  rw [hc]
 exact_mod_cast h5
lemma jP {n R M q t : ℕ} (hR:3<= R) (hM:4*R ^ 2<= M) (hq:0< q) (H:Edges n) (V:Fin M->Finset (Fin n)) (χ : Fin n->Fin n->Fin t) (δ η γ_tr:O) (hγ : 0< γ_tr) (hirr2:(zm V χ η : O)< (1/(4*(R:O) ^ 2))*(M:O) ^ 2) (hbad3:jf H V χ δ η< (γ_tr/(4*(R:O) ^ 3))*((M:O)*(q:O)) ^ 3):∃ f:Fin R->Fin M,StrictMono f/\(∀ u v:Fin R,u≠v->∀ a:Fin t,zc χ a (V (f u)) (V (f v)) η)/\(∀ u v w:Fin R,u≠v->v≠w->u≠w->(by classical
     exact ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V (f u)) (V (f v)) η/\zc χ b (V (f v)) (V (f w)) η/\zc χ c (V (f u)) (V (f w)) η/\zj H χ a b c (V (f u)) (V (f v)) (V (f w)) δ)
      then zf χ a b c (V (f u)) (V (f v)) (V (f w)) else 0)<= γ_tr*(q:O) ^ 3):=by
 classical
 have h5:0< M:=by nlinarith
 have h6:(0:O)< (M:O):=Nat.cast_pos.mpr h5
 have h7:(0:O)< (R:O):=Nat.cast_pos.mpr (by omega)
 have h8:(0:O)< (q:O):=Nat.cast_pos.mpr hq
 let Ω : Finset (Fin R->Fin M):=Fintype.piFinset (fun _:Fin R=>(univ:Finset (Fin M)))
 have hΩ_card:(Ω.card:O)=(M:O) ^ R:=by simp [Ω]
 let h9:Fin M->Fin M->Fin M->O:=fun i j k=>if i≠j/\j≠k/\i≠k then
   ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V i) (V j) η/\zc χ b (V j) (V k) η/\zc χ c (V i) (V k) η/\zj H χ a b c (V i) (V j) (V k) δ)
    then zf χ a b c (V i) (V j) (V k) else 0
  else 0
 let ha:Fin M->Fin M->O:=fun i j=>if i≠j/\∃ a:Fin t,¬ zc χ a (V i) (V j) η then 1 else 0
 let cost:(Fin R->Fin M)->O:=fun g=>(∑ u:Fin R,∑ v:Fin R,if u≠v then (if g u=g v then (1:O) else 0) else 0)+(∑ u:Fin R,∑ v:Fin R,if u≠v then ha (g u) (g v) else 0)+(∑ u:Fin R,∑ v:Fin R,∑ w:Fin R,if u≠v/\v≠w/\u≠w then h9 (g u) (g v) (g w)/(γ_tr*(q:O) ^ 3) else 0)
 have hb:(∑ g∈Ω,∑ u:Fin R,∑ v:Fin R,if u≠v then (if g u=g v then (1:O) else 0) else 0)<= (1/4:O)*(M:O) ^ R:=by
  have hsw:(∑ g∈Ω,∑ u:Fin R,∑ v:Fin R,if u≠v then (if g u=g v then (1:O) else 0) else 0)=∑ u:Fin R,∑ v:Fin R,if u≠v then ∑ g∈Ω,(if g u=g v then (1:O) else 0) else 0:=by
   rw [sum_comm];refine sum_congr rfl fun u _=>?_
   rw [sum_comm];refine sum_congr rfl fun v _=>?_
   by_cases huv:u≠v <;> simp [huv]
  rw [hsw]
  have hc:∀ u v:Fin R,(if u≠v then ∑ g∈Ω,(if g u=g v then (1:O) else 0) else 0)<= (M:O) ^ (R-1):=by
   intro u v;by_cases huv:u≠v
   .
    rw [if_pos huv,z8 univ huv (fun a b=>if a=b then (1:O) else 0)]
    have hd:(∑ a:Fin M,∑ b:Fin M,if a=b then (1:O) else 0)=(M:O):=by simp
    rw [hd,card_univ,Fintype.card_fin,<- pow_succ,show R-2+1=R-1 by omega]
   . rw [if_neg huv];positivity
  calc _ <= ∑ _u:Fin R,∑ _v:Fin R,(M:O) ^ (R-1):=sum_le_sum fun u _=>sum_le_sum fun v _=>hc u v
   _ = (R:O) ^ 2*(M:O) ^ (R-1):=by simp [sq,mul_assoc]
   _ <= ((1/4:O)*(M:O))*(M:O) ^ (R-1):=by
     have h4:4*(R:O) ^ 2<= (M:O):=by exact_mod_cast hM
     exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   _ = (1/4:O)*(M:O) ^ R:=by
     rw [mul_assoc,<- pow_succ',show R-1+1=R by omega]
 have he:(∑ g∈Ω,∑ u:Fin R,∑ v:Fin R,if u≠v then ha (g u) (g v) else 0) <
   (1/4:O)*(M:O) ^ R:=by
  have hsw:(∑ g∈Ω,∑ u:Fin R,∑ v:Fin R,if u≠v then ha (g u) (g v) else 0)=∑ u:Fin R,∑ v:Fin R,if u≠v then ∑ g∈Ω,ha (g u) (g v) else 0:=by
   rw [sum_comm];refine sum_congr rfl fun u _=>?_
   rw [sum_comm];refine sum_congr rfl fun v _=>?_
   by_cases huv:u≠v <;> simp [huv]
  rw [hsw]
  have hf:∑ i:Fin M,∑ j:Fin M,ha i j=(zm V χ η : O):=by
   unfold zm;rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
   exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by dsimp only [ha];split_ifs <;> simp
  have hc:∀ u v:Fin R,(if u≠v then ∑ g∈Ω,ha (g u) (g v) else 0)<= (M:O) ^ (R-2)*(zm V χ η : O):=by
   intro u v;by_cases huv:u≠v
   . rw [if_pos huv,z8 univ huv ha,hf,card_univ,Fintype.card_fin]
   . rw [if_neg huv];positivity
  have hle:(∑ u:Fin R,∑ v:Fin R,if u≠v then ∑ g∈Ω,ha (g u) (g v) else 0)<= (R:O) ^ 2*((M:O) ^ (R-2)*(zm V χ η : O)):=by
   calc _ <= ∑ _u:Fin R,∑ _v:Fin R,((M:O) ^ (R-2)*(zm V χ η : O)):=sum_le_sum fun u _=>sum_le_sum fun v _=>hc u v
    _ = _:=by simp [sq,mul_assoc]
  have hlt:(R:O) ^ 2*((M:O) ^ (R-2)*(zm V χ η : O)) <
    (R:O) ^ 2*((M:O) ^ (R-2)*((1/(4*(R:O) ^ 2))*(M:O) ^ 2)) :=
   mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hirr2 (by positivity)) (by positivity)
  have heq:(R:O) ^ 2*((M:O) ^ (R-2)*((1/(4*(R:O) ^ 2))*(M:O) ^ 2))=(1/4:O)*(M:O) ^ R:=by
   have hg:(M:O) ^ (R-2)*(M:O) ^ 2=(M:O) ^ R:=by rw [<- pow_add,show R-2+2=R by omega]
   calc _ = ((R:O) ^ 2*(1/(4*(R:O) ^ 2)))*((M:O) ^ (R-2)*(M:O) ^ 2):=by ring
    _ = (1/4:O)*(M:O) ^ R:=by rw [hg];field_simp
  linarith
 have hh:(∑ g∈Ω,∑ u:Fin R,∑ v:Fin R,∑ w:Fin R,if u≠v/\v≠w/\u≠w then h9 (g u) (g v) (g w)/(γ_tr*(q:O) ^ 3) else 0) <
   (1/4:O)*(M:O) ^ R:=by
  have hsw:(∑ g∈Ω,∑ u:Fin R,∑ v:Fin R,∑ w:Fin R,if u≠v/\v≠w/\u≠w then h9 (g u) (g v) (g w)/(γ_tr*(q:O) ^ 3) else 0)=∑ u:Fin R,∑ v:Fin R,∑ w:Fin R,if u≠v/\v≠w/\u≠w then (∑ g∈Ω,h9 (g u) (g v) (g w))/(γ_tr*(q:O) ^ 3) else 0:=by
   rw [sum_comm];refine sum_congr rfl fun u _=>?_
   rw [sum_comm];refine sum_congr rfl fun v _=>?_
   rw [sum_comm];refine sum_congr rfl fun w _=>?_
   by_cases h:u≠v/\v≠w/\u≠w
   . simp only [if_pos h,sum_div]
   . simp [h]
  rw [hsw]
  have hi:∑ i:Fin M,∑ j:Fin M,∑ k:Fin M,h9 i j k=jf H V χ δ η:=rfl
  have hc:∀ u v w:Fin R,(if u≠v/\v≠w/\u≠w then (∑ g∈Ω,h9 (g u) (g v) (g w))/(γ_tr*(q:O) ^ 3) else 0)<= ((M:O) ^ (R-3)*jf H V χ δ η)/(γ_tr*(q:O) ^ 3):=by
   intro u v w;by_cases h:u≠v/\v≠w/\u≠w
   . rw [if_pos h,jO univ h.1 h.2.1 h.2.2 h9,hi,card_univ,Fintype.card_fin]
   .
    rw [if_neg h]
    refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
    unfold jf
    exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
     split_ifs;exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
      split_ifs;exact le_rfl;exact zz _ _ _ _ _ _ _
     exact le_rfl
  have hle:(∑ u:Fin R,∑ v:Fin R,∑ w:Fin R,if u≠v/\v≠w/\u≠w then (∑ g∈Ω,h9 (g u) (g v) (g w))/(γ_tr*(q:O) ^ 3) else 0)<= (R:O) ^ 3*(((M:O) ^ (R-3)*jf H V χ δ η)/(γ_tr*(q:O) ^ 3)):=by
   calc _ <= ∑ _u:Fin R,∑ _v:Fin R,∑ _w:Fin R,(((M:O) ^ (R-3)*jf H V χ δ η)/(γ_tr*(q:O) ^ 3)):=sum_le_sum fun u _=>sum_le_sum fun v _=>sum_le_sum fun w _=>hc u v w
    _ = _:=by simp [pow_succ,mul_assoc]
  have hlt:(R:O) ^ 3*(((M:O) ^ (R-3)*jf H V χ δ η)/(γ_tr*(q:O) ^ 3)) <
    (R:O) ^ 3*(((M:O) ^ (R-3)*((γ_tr/(4*(R:O) ^ 3))*((M:O)*(q:O)) ^ 3))/(γ_tr*(q:O) ^ 3)) :=
   mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hbad3 (by positivity)) (by positivity)) (by positivity)
  have heq:(R:O) ^ 3*(((M:O) ^ (R-3)*((γ_tr/(4*(R:O) ^ 3))*((M:O)*(q:O)) ^ 3))/(γ_tr*(q:O) ^ 3))=(1/4:O)*(M:O) ^ R:=by
   have hg:(M:O) ^ (R-3)*(M:O) ^ 3=(M:O) ^ R:=by rw [<- pow_add,show R-3+3=R by omega]
   have hq3:(q:O) ^ 3≠0:=by positivity
   have hR3:(R:O) ^ 3≠0:=by positivity
   calc _ = ((R:O) ^ 3*(γ_tr/(4*(R:O) ^ 3))*(q:O) ^ 3/(γ_tr*(q:O) ^ 3))*((M:O) ^ (R-3)*(M:O) ^ 3):=by ring
    _ = (1/4:O)*(M:O) ^ R:=by rw [hg];field_simp [hγ.ne',hq3,hR3]
  linarith
 have hj:∑ g∈Ω,cost g< (M:O) ^ R:=by
  simp only [cost,sum_add_distrib]
  have:0< (M:O) ^ R:=by positivity
  linarith
 have hex:∃ g∈Ω,cost g< 1:=by
  by_contra hall;push Not at hall
  have hge:(M:O) ^ R<= ∑ g∈Ω,cost g:=by
   calc (M:O) ^ R=∑ _g∈Ω,(1:O):=by simp [hΩ_card]
    _ <= ∑ g∈Ω,cost g:=sum_le_sum hall
  linarith
 obtain ⟨g,_,hcost⟩:=hex
 have hk:0<= ∑ u:Fin R,∑ v:Fin R,if u≠v then (if g u=g v then (1:O) else 0) else 0:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num
 have hl:0<= ∑ u:Fin R,∑ v:Fin R,if u≠v then ha (g u) (g v) else 0:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>by dsimp only [ha];split_ifs <;> norm_num
 have hm:0<= ∑ u:Fin R,∑ v:Fin R,∑ w:Fin R,if u≠v/\v≠w/\u≠w then h9 (g u) (g v) (g w)/(γ_tr*(q:O) ^ 3) else 0:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
   split_ifs
   .
    refine div_nonneg ?_ (by positivity)
    dsimp only [h9];split_ifs
    .
     exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
      split_ifs;exact le_rfl;exact zz _ _ _ _ _ _ _
    . exact le_rfl
   . exact le_rfl
 have hn:Function.Injective g:=by
  intro u v heq;by_contra huv
  have h1:(1:O)<= ∑ u':Fin R,∑ v':Fin R,if u'≠v' then (if g u'=g v' then (1:O) else 0) else 0:=by
   have ho:=single_le_sum (f:=fun v':Fin R=>if u≠v' then (if g u=g v' then (1:O) else 0) else 0)
    (fun _ _=>by split_ifs <;> norm_num) (mem_univ v)
   have hp:=single_le_sum (f:=fun u':Fin R=>∑ v':Fin R,if u'≠v' then (if g u'=g v' then (1:O) else 0) else 0)
    (fun _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num) (mem_univ u)
   simpa [huv,heq] using ho.trans hp
  linarith
 have hr:∀ u v:Fin R,u≠v->∀ a:Fin t,zc χ a (V (g u)) (V (g v)) η:=by
  intro u v huv a;by_contra hnot
  have h1:(1:O)<= ∑ u':Fin R,∑ v':Fin R,if u'≠v' then ha (g u') (g v') else 0:=by
   have hbp:ha (g u) (g v)=1:=by dsimp only [ha];rw [if_pos ⟨hn.ne huv,⟨a,hnot⟩⟩]
   have ho:=single_le_sum (f:=fun v':Fin R=>if u≠v' then ha (g u) (g v') else 0)
    (fun _ _=>by dsimp only [ha];split_ifs <;> norm_num) (mem_univ v)
   have hp:=single_le_sum (f:=fun u':Fin R=>∑ v':Fin R,if u'≠v' then ha (g u') (g v') else 0)
    (fun _ _=>sum_nonneg fun _ _=>by dsimp only [ha];split_ifs <;> norm_num) (mem_univ u)
   simpa [huv,hbp] using ho.trans hp
  linarith
 have hs:∀ u v w:Fin R,u≠v->v≠w->u≠w->h9 (g u) (g v) (g w)<= γ_tr*(q:O) ^ 3:=by
  intro u v w huv hvw huw
  have ht:∀ u' v' w':Fin R,0<= (if u'≠v'/\v'≠w'/\u'≠w' then h9 (g u') (g v') (g w')/(γ_tr*(q:O) ^ 3) else 0):=fun _ _ _=>by
    split_ifs
    .
     refine div_nonneg ?_ (by positivity)
     dsimp only [h9];split_ifs
     .
      exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by
       split_ifs;exact le_rfl;exact zz _ _ _ _ _ _ _
     . exact le_rfl
    . exact le_rfl
  have ho:=single_le_sum (f:=fun w'=>if u≠v/\v≠w'/\u≠w' then h9 (g u) (g v) (g w')/(γ_tr*(q:O) ^ 3) else 0)
   (fun w' _=>ht u v w') (mem_univ w)
  have hp:=single_le_sum (f:=fun v'=>∑ w',if u≠v'/\v'≠w'/\u≠w' then h9 (g u) (g v') (g w')/(γ_tr*(q:O) ^ 3) else 0)
   (fun v' _=>sum_nonneg fun w' _=>ht u v' w') (mem_univ v)
  have hx:=single_le_sum (f:=fun u'=>∑ v',∑ w',if u'≠v'/\v'≠w'/\u'≠w' then h9 (g u') (g v') (g w')/(γ_tr*(q:O) ^ 3) else 0)
   (fun u' _=>sum_nonneg fun v' _=>sum_nonneg fun w' _=>ht u' v' w') (mem_univ u)
  have hy:h9 (g u) (g v) (g w)/(γ_tr*(q:O) ^ 3)< 1:=by
   have h0:h9 (g u) (g v) (g w)/(γ_tr*(q:O) ^ 3)<= ∑ u':Fin R,∑ v':Fin R,∑ w':Fin R,if u'≠v'/\v'≠w'/\u'≠w' then h9 (g u') (g v') (g w')/(γ_tr*(q:O) ^ 3) else 0:=by
    simpa [huv,hvw,huw] using (ho.trans hp).trans hx
   linarith
  exact ((div_lt_one (by positivity)).mp hy).le
 let S:=(univ:Finset (Fin R)).image g
 have hz:S.card=R:=by rw [card_image_of_injective _ hn,card_univ,Fintype.card_fin]
 let f:Fin R->Fin M:=fun u=>(S.orderIsoOfFin hz u:Fin M)
 have hA:StrictMono f:=fun u v huv=>(S.orderIsoOfFin hz).lt_iff_lt.mpr huv
 have hB:∀ u:Fin R,∃ u':Fin R,f u=g u':=fun u=>by
  have:=(S.orderIsoOfFin hz u).2;simp only [S,mem_image,mem_univ,true_and] at this
  obtain ⟨u',hu'⟩:=this;exact ⟨u',hu'.symm⟩
 refine ⟨f,hA,fun u v huv a=>?_,fun u v w huv hvw huw=>?_⟩
 .
  obtain ⟨u',hu'⟩:=hB u;obtain ⟨v',hv'⟩:=hB v
  have hne:u'≠v':=fun h=>hA.injective.ne huv (hu'.trans ((congrArg g h).trans hv'.symm))
  rw [hu',hv'];exact hr u' v' hne a
 .
  obtain ⟨u',hu'⟩:=hB u;obtain ⟨v',hv'⟩:=hB v;obtain ⟨w',hw'⟩:=hB w
  have h1:u'≠v':=fun h=>hA.injective.ne huv (hu'.trans ((congrArg g h).trans hv'.symm))
  have h2:v'≠w':=fun h=>hA.injective.ne hvw (hv'.trans ((congrArg g h).trans hw'.symm))
  have h3:u'≠w':=fun h=>hA.injective.ne huw (hu'.trans ((congrArg g h).trans hw'.symm))
  have hbd:=hs u' v' w' h1 h2 h3
  dsimp only [h9] at hbd
  rw [if_pos ⟨hn.ne h1,hn.ne h2,hn.ne h3⟩] at hbd
  simpa [hu',hv',hw'] using hbd
lemma jQ {n M q K : ℕ} (H:Edges n) (hH3:∀ s∈H,s.card=3) (V:Fin M->Finset (Fin n)) (h:Fin K->Fin M) (d ε : O) (hsparse:∀ a b c:Fin K,a< b->b< c->(∑ x∈V (h a),∑ y∈V (h b),∑ z∈V (h c),zd H x y z)< (d+3*ε / 4)*(q:O) ^ 3) (Hcross:Finset (Finset (Fin n))) (hHcross:∀ s∈Hcross,s∈H/\s⊆(univ.biUnion fun a:Fin K=>V (h a))/\∀ a:Fin K,(s ∩ V (h a)).card<= 1):(Hcross.card:O)<= (K.choose 3:O)*((d+3*ε / 4)*(q:O) ^ 3):=by
 classical
 let T3:=(univ:Finset (Fin K × Fin K × Fin K)).filter fun p=>p.1< p.2.1/\p.2.1< p.2.2
 let Sp:Fin K × Fin K × Fin K->Finset (Finset (Fin n)):=fun p=>((V (h p.1) ×ˢ (V (h p.2.1) ×ˢ V (h p.2.2))).filter fun t=>({t.1,t.2.1,t.2.2} : Finset (Fin n))∈H).image
   fun t=>({t.1,t.2.1,t.2.2} : Finset (Fin n))
 have h0:Hcross⊆T3.biUnion Sp:=by
  intro s hs
  obtain ⟨hsH,hsU,hle1⟩:=hHcross s hs
  obtain ⟨x1,x2,x3,hx12,hx13,hx23,rfl⟩:=card_eq_three.mp (hH3 s hsH)
  have hcl:∀ x∈({x1,x2,x3} : Finset (Fin n)),∃ a:Fin K,x∈V (h a):=fun x hx=>by
   have:=hsU hx;simp only [mem_biUnion,mem_univ,true_and] at this;exact this
  obtain ⟨a1,ha1⟩:=hcl x1 (by simp);obtain ⟨a2,ha2⟩:=hcl x2 (by simp);obtain ⟨a3,ha3⟩:=hcl x3 (by simp)
  have h4:a1≠a2:=fun heq=>by
   have h2:2<= (({x1,x2,x3} : Finset (Fin n)) ∩ V (h a1)).card:=by
    rw [<- card_pair hx12]
    exact card_le_card fun u hu=>by
     simp at hu ⊢;rcases hu with rfl | rfl;exact ⟨Or.inl rfl,ha1⟩;exact ⟨Or.inr (Or.inl rfl),heq ▸ ha2⟩
   have:=hle1 a1;omega
  have h5:a1≠a3:=fun heq=>by
   have h2:2<= (({x1,x2,x3} : Finset (Fin n)) ∩ V (h a1)).card:=by
    rw [<- card_pair hx13]
    exact card_le_card fun u hu=>by
     simp at hu ⊢;rcases hu with rfl | rfl;exact ⟨Or.inl rfl,ha1⟩;exact ⟨Or.inr (Or.inr rfl),heq ▸ ha3⟩
   have:=hle1 a1;omega
  have h6:a2≠a3:=fun heq=>by
   have h2:2<= (({x1,x2,x3} : Finset (Fin n)) ∩ V (h a2)).card:=by
    rw [<- card_pair hx23]
    exact card_le_card fun u hu=>by
     simp at hu ⊢;rcases hu with rfl | rfl;exact ⟨Or.inr (Or.inl rfl),ha2⟩;exact ⟨Or.inr (Or.inr rfl),heq ▸ ha3⟩
   have:=hle1 a2;omega
  have h7:∃ (b1 b2 b3:Fin K) (y1 y2 y3:Fin n),b1< b2/\b2< b3/\y1∈V (h b1)/\y2∈V (h b2)/\y3∈V (h b3)/\({y1,y2,y3} : Finset (Fin n))={x1,x2,x3}:=by
   rcases lt_or_gt_of_ne h4 with h1 | h1 <;> rcases lt_or_gt_of_ne h5 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h6 with h3 | h3
   . exact ⟨a1,a2,a3,x1,x2,x3,h1,h3,ha1,ha2,ha3,rfl⟩
   . exact ⟨a1,a3,a2,x1,x3,x2,h2,h3,ha1,ha3,ha2,by ext u;simp;tauto⟩
   . exact absurd (h1.trans h3) (not_lt.mpr h2.le)
   . exact ⟨a3,a1,a2,x3,x1,x2,h2,h1,ha3,ha1,ha2,by ext u;simp;tauto⟩
   . exact ⟨a2,a1,a3,x2,x1,x3,h1,h2,ha2,ha1,ha3,by ext u;simp;tauto⟩
   . exact absurd (h3.trans h1) (not_lt.mpr h2.le)
   . exact ⟨a2,a3,a1,x2,x3,x1,h3,h2,ha2,ha3,ha1,by ext u;simp;tauto⟩
   . exact ⟨a3,a2,a1,x3,x2,x1,h3,h1,ha3,ha2,ha1,by ext u;simp;tauto⟩
  obtain ⟨b1,b2,b3,y1,y2,y3,hb12,hb23,hy1,hy2,hy3,hset⟩:=h7
  simp only [mem_biUnion,T3,Sp,mem_filter,mem_univ,true_and,mem_image,mem_product]
  exact ⟨(b1,b2,b3),⟨hb12,hb23⟩,(y1,y2,y3),⟨⟨hy1,hy2,hy3⟩,hset.symm ▸ hsH⟩,hset⟩
 have h8:∀ p∈T3,((Sp p).card:O)<= (d+3*ε / 4)*(q:O) ^ 3:=by
  intro p hp;simp only [T3,mem_filter,mem_univ,true_and] at hp
  have h1:(Sp p).card<= ((V (h p.1) ×ˢ (V (h p.2.1) ×ˢ V (h p.2.2))).filter fun t=>({t.1,t.2.1,t.2.2} : Finset (Fin n))∈H).card:=card_image_le
  have h2:(((V (h p.1) ×ˢ (V (h p.2.1) ×ˢ V (h p.2.2))).filter fun t=>({t.1,t.2.1,t.2.2} : Finset (Fin n))∈H).card:O)=∑ x∈V (h p.1),∑ y∈V (h p.2.1),∑ z∈V (h p.2.2),zd H x y z:=by
   rw [card_filter,Nat.cast_sum,sum_product]
   refine sum_congr rfl fun x _=>?_;rw [sum_product]
   exact sum_congr rfl fun y _=>sum_congr rfl fun z _=>by unfold zd;split_ifs <;> simp
  exact (Nat.cast_le.mpr h1).trans (h2 ▸ (hsparse p.1 p.2.1 p.2.2 hp.1 hp.2).le)
 have h9:T3.card=K.choose 3:=by
  have ha:(powersetCard 3 (univ:Finset (Fin K))).card=K.choose 3:=by
   rw [Finset.card_powersetCard,card_univ,Fintype.card_fin]
  rw [<- ha]
  refine card_bij (fun p _=>({p.1,p.2.1,p.2.2} : Finset (Fin K))) ?_ ?_ ?_
  .
   intro p hp;simp only [T3,mem_filter,mem_univ,true_and] at hp
   rw [mem_powersetCard];refine ⟨subset_univ _,?_⟩
   rw [card_insert_of_notMem (by simp [hp.1.ne,(hp.1.trans hp.2).ne]),card_insert_of_notMem (by simp [hp.2.ne]),card_singleton]
  .
   intro p1 hp1 p2 hp2 heq;simp only [T3,mem_filter,mem_univ,true_and] at hp1 hp2
   have hb:∀ z,z∈({p1.1,p1.2.1,p1.2.2} : Finset (Fin K))->z∈({p2.1,p2.2.1,p2.2.2} : Finset (Fin K)):=fun z hz=>heq ▸ hz
   have h1:p1.1=p2.1\/p1.1=p2.2.1\/p1.1=p2.2.2:=by simpa using hb p1.1 (by simp)
   have h2:p1.2.1=p2.1\/p1.2.1=p2.2.1\/p1.2.1=p2.2.2:=by simpa using hb p1.2.1 (by simp)
   have h3:p1.2.2=p2.1\/p1.2.2=p2.2.1\/p1.2.2=p2.2.2:=by simpa using hb p1.2.2 (by simp)
   obtain ⟨e1,e2,e3⟩:=jD hp1.1 hp1.2 hp2.1 hp2.2 h1 h2 h3
   exact Prod.ext e1 (Prod.ext e2 e3)
  .
   intro s hs;rw [mem_powersetCard] at hs
   let iso:=s.orderIsoOfFin hs.2
   refine ⟨(iso 0,iso 1,iso 2),?_,?_⟩
   .
    simp only [T3,mem_filter,mem_univ,true_and]
    exact ⟨iso.lt_iff_lt.mpr (by decide),iso.lt_iff_lt.mpr (by decide)⟩
   .
    ext u;simp only [mem_insert,mem_singleton]
    constructor
    . rintro (rfl | rfl | rfl) <;> exact (iso _).2
    .
     intro hu
     obtain ⟨idx,hidx⟩ : ∃ idx:Fin 3,iso idx=⟨u,hu⟩:=⟨iso.symm ⟨u,hu⟩,iso.apply_symm_apply _⟩
     have hc:(iso idx:Fin K)=u:=congrArg Subtype.val hidx
     fin_cases idx
     . exact Or.inl hc.symm
     . exact Or.inr (Or.inl hc.symm)
     . exact Or.inr (Or.inr hc.symm)
 calc (Hcross.card:O)<= ((T3.biUnion Sp).card:O):=Nat.cast_le.mpr (card_le_card h0)
  _ <= ∑ p∈T3,((Sp p).card:O):=by exact_mod_cast card_biUnion_le
  _ <= ∑ _p∈T3,((d+3*ε / 4)*(q:O) ^ 3):=sum_le_sum h8
  _ = (K.choose 3:O)*((d+3*ε / 4)*(q:O) ^ 3):=by simp [h9]
lemma jR {n M q K : ℕ} (hK4:4<= K) (hq:0< q) (hM:0< M) (H:Edges n) (hH3:∀ s∈H,s.card=3) (V:Fin M->Finset (Fin n)) (hVcard:∀ i,(V i).card=q) (hVdisj:∀ i j,i≠j->Disjoint (V i) (V j)) (h:Fin K->Fin M) (hh:StrictMono h) (d ε μ : O) (hd:0<= d) (hε : 0< ε) (hdε : d+ε<= 1) (hret:(n:O)/2<= (M:O)*(q:O)) (hK:96 / ε<= (K:O)) (hμ : μ<= (ε / 96)*((K:O)/(2*(M:O))) ^ 3) (hud:∀ U:Finset (Fin n),(d+ε)*(U.card.choose 3:O) - μ*(n:O) ^ 3<= ((H.filter fun s=>s⊆U).card:O)) (hsparse:∀ a b c:Fin K,a< b->b< c->(∑ x∈V (h a),∑ y∈V (h b),∑ z∈V (h c),zd H x y z)< (d+3*ε / 4)*(q:O) ^ 3):False:=by
 classical
 let U:Finset (Fin n):=univ.biUnion fun a:Fin K=>V (h a)
 have h0:U.card=K*q:=by
  rw [card_biUnion (fun a _ b _ hab=>hVdisj (h a) (h b) (hh.injective.ne hab))]
  simp [hVcard]
 let HU:=H.filter fun s=>s⊆U
 let h4:=HU.filter fun s=>∀ a:Fin K,(s ∩ V (h a)).card<= 1
 let h5:=HU.filter fun s=>¬ ∀ a:Fin K,(s ∩ V (h a)).card<= 1
 have h6:HU.card=h4.card+h5.card:=by
  rw [<- card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2=>h2 h1)]
  congr 1;ext s;simp only [mem_union,mem_filter];tauto
 have h7:h5.card<= K ^ 2*q ^ 3:=by
  let h8:=(univ:Finset (Fin K)).biUnion fun a=>((V (h a) ×ˢ V (h a)) ×ˢ U).image fun p=>({p.1.1,p.1.2,p.2} : Finset (Fin n))
  have h9:h5⊆h8:=by
   intro s hs;simp only [h5,HU,mem_filter] at hs
   push Not at hs
   obtain ⟨⟨hsH,hsU⟩,a,ha⟩:=hs
   obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp ha
   simp only [mem_inter] at hx hy
   have h3:=hH3 s hsH
   have hb:(s \ {x,y}).Nonempty:=card_pos.mp (by
    have hc:({x,y} : Finset (Fin n))⊆s:=by intro u hu;simp at hu;rcases hu with rfl | rfl;exact hx.1;exact hy.1
    rw [card_sdiff_of_subset hc,card_pair hxy,h3];omega)
   obtain ⟨z,hz⟩:=hb
   simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz
   have hseq':({x,y,z} : Finset (Fin n))=s:=by
    refine eq_of_subset_of_card_le ?_ ?_
    . intro u hu;simp at hu;rcases hu with rfl | rfl | rfl;exact hx.1;exact hy.1;exact hz.1
    . rw [h3,card_insert_of_notMem (by simp [hxy,Ne.symm hz.2.1]),card_insert_of_notMem (by simp [Ne.symm hz.2.2]),card_singleton]
   simp only [h8,mem_biUnion,mem_univ,true_and,mem_image,mem_product]
   exact ⟨a,((x,y),z),⟨⟨hx.2,hy.2⟩,hsU hz.1⟩,hseq'⟩
  calc h5.card<= h8.card:=card_le_card h9
   _ <= ∑ a:Fin K,(((V (h a) ×ˢ V (h a)) ×ˢ U).image fun p=>({p.1.1,p.1.2,p.2} : Finset (Fin n))).card:=card_biUnion_le
   _ <= ∑ a:Fin K,((V (h a) ×ˢ V (h a)) ×ˢ U).card:=sum_le_sum fun _ _=>card_image_le
   _ = K ^ 2*q ^ 3:=by simp [hVcard,h0];ring
 have hf:(h4.card:O)<= (K.choose 3:O)*((d+3*ε / 4)*(q:O) ^ 3):=jQ H hH3 V h d ε hsparse h4 (fun s hs=>by
   simp only [h4,HU,mem_filter] at hs;exact ⟨hs.1.1,hs.1.2,hs.2⟩)
 have hg:(0:O)< (K:O)*(q:O):=by
  have:(0:O)< K:=Nat.cast_pos.mpr (by omega)
  have:(0:O)< q:=Nat.cast_pos.mpr hq
  positivity
 have hi:(0:O)< (K:O):=Nat.cast_pos.mpr (by omega)
 have hj:(0:O)< (M:O):=Nat.cast_pos.mpr hM
 have hk:(h5.card:O)<= (ε / 96)*((K:O)*(q:O)) ^ 3:=by
  have h1:(h5.card:O)<= (K:O) ^ 2*(q:O) ^ 3:=by exact_mod_cast h7
  have h2:1/(K:O)<= ε / 96:=by
   have:96<= ε*(K:O):=by have:=(div_le_iff₀ hε).mp hK;linarith
   rw [div_le_div_iff₀ hi (by norm_num)];linarith
  calc
   (h5.card:O)<= (1/(K:O))*((K:O)*(q:O)) ^ 3:=by
     have:(1/(K:O))*((K:O)*(q:O)) ^ 3=(K:O) ^ 2*(q:O) ^ 3:=by field_simp
     linarith
   _ <= (ε / 96)*((K:O)*(q:O)) ^ 3:=mul_le_mul_of_nonneg_right h2 (by positivity)
 have hl:(h4.card:O)<= (d+3*ε / 4)*((K:O)*(q:O)) ^ 3/6:=by
  have hch:=OMA.R_arxiv_2112_01385_R1.choose_three_le_cube_div_six K
  calc (h4.card:O)<= ((K:O) ^ 3/6)*((d+3*ε / 4)*(q:O) ^ 3):=hf.trans (mul_le_mul_of_nonneg_right hch (by positivity))
   _ = (d+3*ε / 4)*((K:O)*(q:O)) ^ 3/6:=by ring
 have hμn3 : μ*(n:O) ^ 3<= (ε / 96)*((K:O)*(q:O)) ^ 3:=by
  have hm:(n:O)<= 2*(M:O)*(q:O):=by linarith
  have hn3:(n:O) ^ 3<= (2*(M:O)*(q:O)) ^ 3:=pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
  calc μ*(n:O) ^ 3<= ((ε / 96)*((K:O)/(2*(M:O))) ^ 3)*(2*(M:O)*(q:O)) ^ 3:=mul_le_mul hμ hn3 (by positivity) (by positivity)
   _ = (ε / 96)*((K:O)*(q:O)) ^ 3:=by field_simp [hj.ne']
 have hn:((K:O)*(q:O)) ^ 3/6-(ε / 96)*((K:O)*(q:O)) ^ 3<= (U.card.choose 3:O):=by
  have ho:3<= K*q:=by nlinarith
  have hlo:=OMA.R_arxiv_2112_01385_R1.cube_sub_two_div_six_le_choose_three ho
  rw [h0]
  have h1:(((K*q : ℕ):O)-2) ^ 3/6 >= ((K:O)*(q:O)) ^ 3/6-((K:O)*(q:O)) ^ 2:=by
   push_cast
   have hp:(1:O)<= (K:O)*(q:O):=by
    have:1<= K*q:=by nlinarith
    exact_mod_cast this
   nlinarith
  have h2:((K:O)*(q:O)) ^ 2<= (ε / 96)*((K:O)*(q:O)) ^ 3:=by
   have hq1:(1:O)<= (q:O):=Nat.one_le_cast.mpr hq
   have h96:96<= ε*(K:O):=by have:=(div_le_iff₀ hε).mp hK;linarith
   have h96':96<= ε*((K:O)*(q:O)):=by nlinarith
   nlinarith [sq_nonneg ((K:O)*(q:O))]
  linarith
 have ht:=hud U
 have hv:((H.filter fun s=>s⊆U).card:O)=(h4.card:O)+(h5.card:O):=by
  exact_mod_cast h6
 have hlo_dε : (d+ε)*(((K:O)*(q:O)) ^ 3/6)-(ε / 96)*((K:O)*(q:O)) ^ 3<= (d+ε)*(U.card.choose 3:O):=by
  have h1:=mul_le_mul_of_nonneg_left hn (by linarith:0<= d+ε)
  have h2:(d+ε)*((ε / 96)*((K:O)*(q:O)) ^ 3)<= (ε / 96)*((K:O)*(q:O)) ^ 3:=mul_le_of_le_one_left (by positivity) hdε
  linarith
 have hw:0< (ε / 96)*((K:O)*(q:O)) ^ 3:=by positivity
 linarith
lemma jS {n N M q t : ℕ} (hq:0< q) (ht:0< t) (H:Edges n) (V:Fin M->Finset (Fin n)) (hVcard:∀ i,(V i).card=q) (χ : Fin n->Fin n->Fin t) (g:Fin N->Fin M) (d ε δ η : O) (hε : 0< ε) (hη : 0<= η) (hη_small : η<= ε / (192*(t:O) ^ 3)) (hpair_reg:∀ i j:Fin N,i< j->∀ a:Fin t,zc χ a (V (g i)) (V (g j)) η) (hdense:∀ i j k:Fin N,i< j->j< k->(d+3*ε / 4)*(q:O) ^ 3<= ∑ x∈V (g i),∑ y∈V (g j),∑ z∈V (g k),zd H x y z) (hbad_tr:∀ i j k:Fin N,i< j->j< k->(by classical
    exact ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if ¬ (zc χ a (V (g i)) (V (g j)) η/\zc χ b (V (g j)) (V (g k)) η/\zc χ c (V (g i)) (V (g k)) η/\zj H χ a b c (V (g i)) (V (g j)) (V (g k)) δ)
     then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0)<= (ε / 64)*(q:O) ^ 3) :
  ∃ (T : ℕ) (colOf:Fin N->Fin N->Fin T->Option (Fin t))
   (A:Fin N->Fin N->Fin N->Finset (Fin T × Fin T × Fin T)),
   0< T ∧
   (∀ i j k:Fin N,i< j->j< k->(d+ε / 2)*(T:O) ^ 3<= ((A i j k).card:O)) ∧
   (∀ i j k:Fin N,i< j->j< k->∀ r1 r2 r3:Fin T,(r1,r2,r3)∈A i j k->∃ a b c:Fin t,colOf i j r1=some a/\colOf j k r2=some b/\colOf i k r3=some c/\ε / (64*(t:O))<= za χ a (V (g i)) (V (g j))/\ε / (64*(t:O))<= za χ b (V (g j)) (V (g k))/\ε / (64*(t:O))<= za χ c (V (g i)) (V (g k))/\zj H χ a b c (V (g i)) (V (g j)) (V (g k)) δ/\ε / 16<= zh H χ a b c (V (g i)) (V (g j)) (V (g k))):=by
 classical
 let dmin:O:=ε / (64*(t:O))
 let α0:O:=ε / 16
 let T : ℕ:=max 1 (Nat.ceil (64*(t:O) / ε)+1)
 have h6:0< T:=lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
 have h7:(0:O)< (t:O):=Nat.cast_pos.mpr ht
 have h8:(0:O)< (q:O):=Nat.cast_pos.mpr hq
 have h9:(0:O)< (T:O):=Nat.cast_pos.mpr h6
 have ha:∀ i:Fin M,(V i).Nonempty:=fun i=>card_pos.mp (by rw [hVcard i];exact hq)
 let cnt:Fin N->Fin N->Fin t->ℕ:=fun i j a=>Nat.floor ((T:O)*za χ a (V (g i)) (V (g j)))
 let pref:Fin N->Fin N->Fin t->ℕ:=fun i j a=>∑ a'∈Iio a,cnt i j a'
 have hb:∀ i j:Fin N,∑ a:Fin t,cnt i j a<= T:=by
  intro i j
  have h1:((∑ a:Fin t,cnt i j a : ℕ):O)<= (T:O):=by
   rw [Nat.cast_sum]
   calc
    ∑ a:Fin t,(cnt i j a:O)
     <= ∑ a:Fin t,(T:O)*za χ a (V (g i)) (V (g j)):=sum_le_sum fun a _=>Nat.floor_le (mul_nonneg h9.le (zq _ _ _ _))
    _ = (T:O)*∑ a:Fin t,za χ a (V (g i)) (V (g j)):=(mul_sum ..).symm
    _ = (T:O):=by rw [zs χ (ha _) (ha _),mul_one]
  exact Nat.cast_le.mp h1
 let colOf:Fin N->Fin N->Fin T->Option (Fin t):=fun i j r=>if h:∃ a:Fin t,pref i j a<= r.val/\r.val< pref i j a+cnt i j a then some (Classical.choose h) else none
 have hc:∀ i j a1 a2 (r:Fin T),pref i j a1<= r.val->r.val< pref i j a1+cnt i j a1->pref i j a2<= r.val->r.val< pref i j a2+cnt i j a2->a1=a2:=by
  intro i j a1 a2 r h1 h2 h3 h4
  have hd:∀ x y:Fin t,x< y->pref i j x+cnt i j x<= pref i j y:=fun x y hxy=>by
   dsimp only [pref]
   have he:insert x (Iio x)⊆Iio y:=by
    intro z hz;simp only [mem_insert,Finset.mem_Iio] at hz ⊢
    rcases hz with rfl | hz;exact hxy;exact hz.trans hxy
   have h1:=sum_le_sum_of_subset he (f:=cnt i j)
   rw [sum_insert (by simp)] at h1;omega
  rcases lt_trichotomy a1 a2 with hlt | heq | hgt
  . have:=hd a1 a2 hlt;omega
  . exact heq
  . have:=hd a2 a1 hgt;omega
 have hf:∀ i j a,((univ:Finset (Fin T)).filter fun r=>colOf i j r=some a).card=cnt i j a:=by
  intro i j a
  have hg:pref i j a+cnt i j a<= T:=by
   have he:insert a (Iio a)⊆univ:=subset_univ _
   have h1:=sum_le_sum_of_subset he (f:=cnt i j)
   rw [sum_insert (by simp)] at h1
   exact (show pref i j a+cnt i j a=cnt i j a+∑ x∈Iio a,cnt i j x by dsimp only [pref];omega) ▸
    h1.trans (hb i j)
  have hh:∀ r:Fin T,colOf i j r=some a<->pref i j a<= r.val/\r.val< pref i j a+cnt i j a:=by
   intro r;dsimp only [colOf];constructor
   .
    intro h
    by_cases hex:∃ a',pref i j a'<= r.val/\r.val< pref i j a'+cnt i j a'
    . rw [dif_pos hex] at h;have heq:=Option.some.inj h;subst heq;exact Classical.choose_spec hex
    . rw [dif_neg hex] at h;exact nomatch h
   .
    intro hr;have hex:∃ a',pref i j a'<= r.val/\r.val< pref i j a'+cnt i j a':=⟨a,hr⟩
    rw [dif_pos hex];congr 1
    have hsp:=Classical.choose_spec hex
    exact hc i j _ a r hsp.1 hsp.2 hr.1 hr.2
  rw [<- Fintype.card_fin (cnt i j a)]
  symm
  refine card_bij (fun (u:Fin (cnt i j a)) _=>(⟨pref i j a+u.val,by omega⟩ : Fin T)) ?_ ?_ ?_
  . intro u _;simp only [mem_filter,mem_univ,true_and,hh];omega
  . intro u1 _ u2 _ heq;exact Fin.ext (by have:=congrArg Fin.val heq;dsimp only at this;omega)
  .
   intro r hr;simp only [mem_filter,mem_univ,true_and,hh] at hr
   refine ⟨⟨r.val-pref i j a,by omega⟩,mem_univ _,Fin.ext (by dsimp only;omega)⟩
 let Good:Fin N->Fin N->Fin N->Fin t->Fin t->Fin t->Prop:=fun i j k a b c=>dmin<= za χ a (V (g i)) (V (g j))/\dmin<= za χ b (V (g j)) (V (g k))/\dmin<= za χ c (V (g i)) (V (g k))/\zj H χ a b c (V (g i)) (V (g j)) (V (g k)) δ/\α0<= zh H χ a b c (V (g i)) (V (g j)) (V (g k))
 let A:Fin N->Fin N->Fin N->Finset (Fin T × Fin T × Fin T):=fun i j k=>univ.filter fun r=>∃ a b c:Fin t,colOf i j r.1=some a/\colOf j k r.2.1=some b/\colOf i k r.2.2=some c/\Good i j k a b c
 refine ⟨T,colOf,A,h6,?_,?_⟩
 .
  intro i j k hij hjk
  have hik:i< k:=hij.trans hjk
  have hi:d+39*ε / 64<= ∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k)) else 0:=by
   have hj:∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zg H χ a b c (V (g i)) (V (g j)) (V (g k))=∑ x∈V (g i),∑ y∈V (g j),∑ z∈V (g k),zd H x y z:=by
    unfold zg ze
    have hpt:∀ x y z,∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zd H x y z*(x9 χ a x y*x9 χ b y z*x9 χ c x z)=zd H x y z:=by
     intro x y z
     have h1:∀ a b,(∑ c:Fin t,zd H x y z*(x9 χ a x y*x9 χ b y z*x9 χ c x z))=zd H x y z*(x9 χ a x y*x9 χ b y z):=fun a b=>by
      calc _ = ∑ c:Fin t,(zd H x y z*(x9 χ a x y*x9 χ b y z))*x9 χ c x z:=sum_congr rfl fun _ _=>by ring
       _ = _:=by rw [<- mul_sum,zp,mul_one]
     simp_rw [h1]
     have h2:∀ a,(∑ b:Fin t,zd H x y z*(x9 χ a x y*x9 χ b y z))=zd H x y z*x9 χ a x y:=fun a=>by
      calc _ = ∑ b:Fin t,(zd H x y z*x9 χ a x y)*x9 χ b y z:=sum_congr rfl fun _ _=>by ring
       _ = _:=by rw [<- mul_sum,zp,mul_one]
     simp_rw [h2];rw [<- mul_sum,zp,mul_one]
    let F:=fun (p:Fin t × Fin t × Fin t) (u:Fin n × Fin n × Fin n)=>zd H u.1 u.2.1 u.2.2*(x9 χ p.1 u.1 u.2.1*x9 χ p.2.1 u.2.1 u.2.2*x9 χ p.2.2 u.1 u.2.2)
    have hL:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,∑ x∈V (g i),∑ y∈V (g j),∑ z∈V (g k),zd H x y z*(x9 χ a x y*x9 χ b y z*x9 χ c x z))=∑ p:Fin t × Fin t × Fin t,∑ u∈V (g i) ×ˢ (V (g j) ×ˢ V (g k)),F p u:=by
     rw [Fintype.sum_prod_type];refine sum_congr rfl fun _ _=>?_
     rw [Fintype.sum_prod_type];refine sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>?_
     simp only [sum_product];rfl
    rw [hL,sum_comm]
    have hR:∀ u∈V (g i) ×ˢ (V (g j) ×ˢ V (g k)),∑ p:Fin t × Fin t × Fin t,F p u=zd H u.1 u.2.1 u.2.2:=by
     intro ⟨x,y,z⟩ _;rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_prod_type];exact hpt x y z
    rw [sum_congr rfl hR];simp only [sum_product]
   have hk:((V (g i)).card:O)*((V (g j)).card:O)*((V (g k)).card:O)=(q:O) ^ 3:=by
    rw [hVcard,hVcard,hVcard];ring
   have hl:∀ a b c:Fin t,zg H χ a b c (V (g i)) (V (g j)) (V (g k))<= (if Good i j k a b c then
      (za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+3*η)*(q:O) ^ 3
      else 0) +
     (if ¬ (zc χ a (V (g i)) (V (g j)) η/\zc χ b (V (g j)) (V (g k)) η/\zc χ c (V (g i)) (V (g k)) η/\zj H χ a b c (V (g i)) (V (g j)) (V (g k)) δ)
      then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
     (if za χ a (V (g i)) (V (g j))< dmin then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
     (if za χ b (V (g j)) (V (g k))< dmin then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
     (if za χ c (V (g i)) (V (g k))< dmin then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
     α0*zf χ a b c (V (g i)) (V (g j)) (V (g k)):=by
    intro a b c
    have hn:=zB H χ a b c (V (g i)) (V (g j)) (V (g k))
    have ho:=zz χ a b c (V (g i)) (V (g j)) (V (g k))
    have hp:0<= if Good i j k a b c then (za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+3*η)*(q:O) ^ 3 else 0:=by
     split_ifs;exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (zq _ _ _ _) (zq _ _ _ _)) (zq _ _ _ _)) (by linarith)) (by positivity);exact le_rfl
    have hs:0<= if ¬ (zc χ a (V (g i)) (V (g j)) η/\zc χ b (V (g j)) (V (g k)) η/\zc χ c (V (g i)) (V (g k)) η/\zj H χ a b c (V (g i)) (V (g j)) (V (g k)) δ)
      then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0:=by split_ifs;exact le_rfl;exact ho
    have hu:0<= if za χ a (V (g i)) (V (g j))< dmin then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0:=by split_ifs;exact ho;exact le_rfl
    have hv:0<= if za χ b (V (g j)) (V (g k))< dmin then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0:=by split_ifs;exact ho;exact le_rfl
    have hw:0<= if za χ c (V (g i)) (V (g k))< dmin then zf χ a b c (V (g i)) (V (g j)) (V (g k)) else 0:=by split_ifs;exact ho;exact le_rfl
    have hnn_α : 0<= α0*zf χ a b c (V (g i)) (V (g j)) (V (g k)):=mul_nonneg (by dsimp only [α0];positivity) ho
    by_cases hG:Good i j k a b c
    .
     have hx:=zR χ a b c (V (g i)) (V (g j)) (V (g k)) η hη
      (hpair_reg i j hij a) (hpair_reg j k hjk b) (hpair_reg i k hik c)
     rw [hk] at hx
     have hup:=(abs_le.mp hx).2
     rw [if_pos hG];linarith
    .
     by_cases hda:za χ a (V (g i)) (V (g j))< dmin
     . rw [if_pos hda];linarith
     .
      by_cases hdb:za χ b (V (g j)) (V (g k))< dmin
      . rw [if_pos hdb];linarith
      .
       by_cases hdc:za χ c (V (g i)) (V (g k))< dmin
       . rw [if_pos hdc];linarith
       .
        by_cases hoct:zj H χ a b c (V (g i)) (V (g j)) (V (g k)) δ
        .
         have hα_lt:zh H χ a b c (V (g i)) (V (g j)) (V (g k))< α0:=by
          by_contra hge;push Not at hda hdb hdc hge
          exact hG ⟨hda,hdb,hdc,hoct,hge⟩
         have hy:zg H χ a b c (V (g i)) (V (g j)) (V (g k))<= α0*zf χ a b c (V (g i)) (V (g j)) (V (g k)):=by
          by_cases h0:zf χ a b c (V (g i)) (V (g j)) (V (g k))=0
          . rw [h0,mul_zero];exact h0 ▸ hn
          .
           have hA:0< zf χ a b c (V (g i)) (V (g j)) (V (g k)):=lt_of_le_of_ne ho (Ne.symm h0)
           unfold zh at hα_lt;exact ((div_lt_iff₀ hA).mp hα_lt).le
         linarith
        . rw [if_pos (fun h=>hoct h.2.2.2)];linarith
   have hB:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hl a b c
   simp only [sum_add_distrib,<- mul_sum] at hB
   have htd:(t:O)*dmin*(q:O) ^ 3=(ε / 64)*(q:O) ^ 3:=by
    dsimp only [dmin];field_simp [h7.ne']
   obtain ⟨hL1,hL2,hL3⟩:=jh χ (V (g i)) (V (g j)) (V (g k)) (hVcard _) (hVcard _) (hVcard _) dmin (by dsimp only [dmin];positivity)
   rw [htd] at hL1 hL2 hL3
   have hC:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then
      (za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+3*η)*(q:O) ^ 3
     else 0) ≤
     (∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then
       za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))
      else 0)*(q:O) ^ 3+(ε / 64)*(q:O) ^ 3:=by
    have hpt:∀ a b c:Fin t,(if Good i j k a b c then
       (za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+3*η)*(q:O) ^ 3
       else 0) ≤
      (if Good i j k a b c then
       za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))
       else 0)*(q:O) ^ 3+3*η*(q:O) ^ 3:=fun a b c=>by
     split_ifs
     . linarith
     . simp;positivity
    have h1:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hpt a b c
    simp only [sum_add_distrib,<- sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    have hη3:(t:O)*((t:O)*((t:O)*(3*η*(q:O) ^ 3)))<= (ε / 64)*(q:O) ^ 3:=by
     have h2:3*(t:O) ^ 3*η<= ε / 64:=by
      have h3:=mul_le_mul_of_nonneg_left hη_small (show 0<= 3*(t:O) ^ 3 by positivity)
      rwa [show 3*(t:O) ^ 3*(ε / (192*(t:O) ^ 3))=ε / 64 by field_simp [h7.ne'];ring] at h3
     have h4:=mul_le_mul_of_nonneg_right h2 (show 0<= (q:O) ^ 3 by positivity)
     have h5:(t:O)*((t:O)*((t:O)*(3*η*(q:O) ^ 3)))=3*(t:O) ^ 3*η*(q:O) ^ 3:=by ring
     linarith
    linarith
   have hα_tot : α0*∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,zf χ a b c (V (g i)) (V (g j)) (V (g k))=(4*ε / 64)*(q:O) ^ 3:=by
    rw [zF,hk];dsimp only [α0];ring
   have hD:=hbad_tr i j k hij hjk
   have hE:=hdense i j k hij hjk
   rw [hj] at hB
   have hF:(0:O)< (q:O) ^ 3:=by positivity
   have hH:(d+39*ε / 64)*(q:O) ^ 3<= (∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then
       za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))
      else 0)*(q:O) ^ 3:=by linarith
   exact le_of_mul_le_mul_right hH hF
  have hI:((A i j k).card:O)=∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then (cnt i j a:O)*(cnt j k b:O)*(cnt i k c:O) else 0:=by
   let S_a:Fin t × Fin t × Fin t->Finset (Fin T × Fin T × Fin T):=fun p=>if Good i j k p.1 p.2.1 p.2.2 then
     (univ.filter fun r=>colOf i j r=some p.1) ×ˢ
     ((univ.filter fun r=>colOf j k r=some p.2.1) ×ˢ
      (univ.filter fun r=>colOf i k r=some p.2.2))
    else ∅
   have hJ:A i j k=univ.biUnion S_a:=by
    ext ⟨r1,r2,r3⟩
    simp only [A,S_a,mem_filter,mem_univ,true_and,mem_biUnion]
    constructor
    .
     rintro ⟨a,b,c,h1,h2,h3,hG⟩
     refine ⟨(a,b,c),?_⟩;rw [if_pos hG];simp [h1,h2,h3]
    .
     rintro ⟨⟨a,b,c⟩,hm⟩
     by_cases hG:Good i j k a b c
     .
      rw [if_pos hG] at hm;simp only [mem_product,mem_filter,mem_univ,true_and] at hm
      exact ⟨a,b,c,hm.1,hm.2.1,hm.2.2,hG⟩
     . rw [if_neg hG] at hm;simp at hm
   have hK:Set.PairwiseDisjoint (univ:Finset (Fin t × Fin t × Fin t)) S_a:=by
    intro p1 _ p2 _ hne;dsimp only [Function.onFun];rw [disjoint_left]
    intro ⟨r1,r2,r3⟩ h1 h2;dsimp only [S_a] at h1 h2
    by_cases hG1:Good i j k p1.1 p1.2.1 p1.2.2
    swap;· rw [if_neg hG1] at h1;exact nomatch (notMem_empty _ h1)
    by_cases hG2:Good i j k p2.1 p2.2.1 p2.2.2
    swap;· rw [if_neg hG2] at h2;exact nomatch (notMem_empty _ h2)
    rw [if_pos hG1] at h1;rw [if_pos hG2] at h2
    simp only [mem_product,mem_filter,mem_univ,true_and] at h1 h2
    exact hne (Prod.ext (Option.some.inj (h1.1.symm.trans h2.1))
     (Prod.ext (Option.some.inj (h1.2.1.symm.trans h2.2.1)) (Option.some.inj (h1.2.2.symm.trans h2.2.2))))
   rw [hJ,card_biUnion hK,Nat.cast_sum,Fintype.sum_prod_type]
   refine sum_congr rfl fun a _=>?_;rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
   dsimp only [S_a];split_ifs
   . simp only [card_product,hf,Nat.cast_mul];ring
   . simp
  have hM:∀ a b c:Fin t,(if Good i j k a b c then
     (T:O) ^ 3*(za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))) -
      (cnt i j a:O)*(cnt j k b:O)*(cnt i k c:O) else 0) ≤
    (T:O) ^ 2*(za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))):=by
   intro a b c
   let x:=(T:O)*za χ a (V (g i)) (V (g j));let u:=(cnt i j a:O)
   let y:=(T:O)*za χ b (V (g j)) (V (g k));let v:=(cnt j k b:O)
   let z:=(T:O)*za χ c (V (g i)) (V (g k));let w:=(cnt i k c:O)
   have hx0:0<= x:=mul_nonneg h9.le (zq _ _ _ _)
   have hy0:0<= y:=mul_nonneg h9.le (zq _ _ _ _)
   have hz0:0<= z:=mul_nonneg h9.le (zq _ _ _ _)
   have hu0:0<= u:=Nat.cast_nonneg _;have hv0:0<= v:=Nat.cast_nonneg _
   have hN:u<= x:=Nat.floor_le hx0;have hO:v<= y:=Nat.floor_le hy0
   have hxu:x-u<= 1:=by linarith [Nat.lt_floor_add_one x]
   have hyv:y-v<= 1:=by linarith [Nat.lt_floor_add_one y]
   have hzw:z-w<= 1:=by linarith [Nat.lt_floor_add_one z]
   split_ifs
   .
    have hid:x*y*z-u*v*w=(x-u)*(y*z)+(y-v)*(u*z)+(z-w)*(u*v):=by ring
    have h1:(x-u)*(y*z)<= y*z:=mul_le_of_le_one_left (mul_nonneg hy0 hz0) hxu
    have h2:(y-v)*(u*z)<= x*z:=(mul_le_of_le_one_left (mul_nonneg hu0 hz0) hyv).trans (mul_le_mul_of_nonneg_right hN hz0)
    have h3:(z-w)*(u*v)<= x*y:=(mul_le_of_le_one_left (mul_nonneg hu0 hv0) hzw).trans (mul_le_mul hN hO hv0 hx0)
    have hP:x*y*z=(T:O) ^ 3*(za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))):=by
     dsimp only [x,y,z];ring
    have hQ:y*z+x*z+x*y=(T:O) ^ 2*(za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))):=by dsimp only [x,y,z];ring
    linarith
   .
    exact mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (zq _ _ _ _) (zq _ _ _ _))
     (mul_nonneg (zq _ _ _ _) (zq _ _ _ _))) (mul_nonneg (zq _ _ _ _) (zq _ _ _ _)))
  have hS:=sum_le_sum (s:=(univ:Finset (Fin t))) fun a _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun b _=>sum_le_sum (s:=(univ:Finset (Fin t))) fun c _=>hM a b c
  have hT:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,(T:O) ^ 2*(za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))))=3*(t:O)*(T:O) ^ 2:=by
   have hp1:∑ a:Fin t,za χ a (V (g i)) (V (g j))=1:=zs χ (ha _) (ha _)
   have hp2:∑ b:Fin t,za χ b (V (g j)) (V (g k))=1:=zs χ (ha _) (ha _)
   have hp3:∑ c:Fin t,za χ c (V (g i)) (V (g k))=1:=zs χ (ha _) (ha _)
   have hs1:(∑ _a:Fin t,∑ b:Fin t,∑ c:Fin t,za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k)))=(t:O):=by
    simp only [<- mul_sum,hp3,mul_one,hp2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have hs2:(∑ a:Fin t,∑ _b:Fin t,∑ c:Fin t,za χ a (V (g i)) (V (g j))*za χ c (V (g i)) (V (g k)))=(t:O):=by
    simp only [<- mul_sum,hp3,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [hp1,mul_one]
   have hs3:(∑ a:Fin t,∑ b:Fin t,∑ _c:Fin t,za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k)))=(t:O):=by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
     _ = (t:O)*∑ a:Fin t,za χ a (V (g i)) (V (g j))*∑ b:Fin t,za χ b (V (g j)) (V (g k)):=by
       simp only [mul_sum]
     _ = (t:O):=by rw [hp2];simp [hp1]
   calc
    _ = (T:O) ^ 2*∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,(za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ c (V (g i)) (V (g k))+za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))):=by
      simp only [<- mul_sum]
    _ = (T:O) ^ 2*((∑ _a:Fin t,∑ b:Fin t,∑ c:Fin t,za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k)))+(∑ a:Fin t,∑ _b:Fin t,∑ c:Fin t,za χ a (V (g i)) (V (g j))*za χ c (V (g i)) (V (g k)))+(∑ a:Fin t,∑ b:Fin t,∑ _c:Fin t,za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k)))):=by
      congr 1;simp only [sum_add_distrib]
    _ = 3*(t:O)*(T:O) ^ 2:=by rw [hs1,hs2,hs3];ring
  have hU:(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then
     (T:O) ^ 3*(za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k))) -
      (cnt i j a:O)*(cnt j k b:O)*(cnt i k c:O) else 0) =
    (T:O) ^ 3*(∑ a:Fin t,∑ b:Fin t,∑ c:Fin t,if Good i j k a b c then za χ a (V (g i)) (V (g j))*za χ b (V (g j)) (V (g k))*za χ c (V (g i)) (V (g k)) else 0) -
    ((A i j k).card:O):=by
   rw [hI,mul_sum]
   simp only [mul_sum,<- sum_sub_distrib]
   refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
   split_ifs <;> ring
  rw [hU,hT] at hS
  have hV:64*(t:O) / ε<= (T:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
  have hW:3*(t:O)*(T:O) ^ 2<= (3*ε / 64)*(T:O) ^ 3:=by
   have h1:64*(t:O)<= ε*(T:O):=by have:=(div_le_iff₀ hε).mp hV;linarith
   nlinarith [sq_nonneg (T:O)]
  have hX:=mul_le_mul_of_nonneg_left hi (show 0<= (T:O) ^ 3 by positivity)
  have hεT3:0<= ε*(T:O) ^ 3:=by positivity
  linarith
 .
  intro i j k _ _ r1 r2 r3 hmem
  simp only [A,mem_filter,mem_univ,true_and] at hmem
  obtain ⟨a,b,c,h1,h2,h3,hG⟩:=hmem
  exact ⟨a,b,c,h1,h2,h3,hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2⟩
theorem reduced_3graph_transfer (m : ℕ) (F:Edges m) (hF:∀ s∈F,s.card=3) (d ε : O) (hd:0<= d) (hε : 0< ε) (hred:∃ N : ℕ,∀ (t : ℕ),0< t->∀ A:Fin N->Fin N->Fin N->Finset (Fin t × Fin t × Fin t),(∀ i j k:Fin N,i< j->j< k->(d+ε / 2)*(t:O) ^ 3<= ((A i j k).card:O))->∃ (e:Fin m ≃ Fin m) (φ : Fin m->Fin N) (c:Fin m->Fin m->Fin t),StrictMono φ/\∀ i j k:Fin m,i< j->j< k->({e i,e j,e k} : Finset (Fin m))∈F->(c i j,c j k,c i k)∈A (φ i) (φ j) (φ k)):∃ μ : O,0< μ/\∃ n₀ : ℕ,∀ n ≥ n₀,∀ H:Edges n,(∀ s∈H,s.card=3)->(∀ U:Finset (Fin n),(d+ε)*(U.card.choose 3:O) - μ*(n:O) ^ 3<= ((H.filter fun s=>s⊆U).card:O))->∃ emb:Fin m ↪ Fin n,∀ s∈F,s.map emb∈H:=by
 classical
 by_cases hdε : 1< d+ε
 .
  refine ⟨(d+ε - 1)/96,by linarith,6,fun n hn H hH3 hUD=>?_⟩
  exfalso
  have hU:=hUD univ
  have h0:H.card<= n.choose 3:=by
   have h3:H⊆powersetCard 3 (univ:Finset (Fin n)):=fun s hs=>mem_powersetCard.mpr ⟨subset_univ s,hH3 s hs⟩
   exact (card_le_card h3).trans (by rw [Finset.card_powersetCard,card_univ,Fintype.card_fin])
  have h4:(H.filter fun s=>s⊆univ).card=H.card:=by simp
  have h5:(n:O) ^ 3/48<= (n.choose 3:O):=by
   have h1:=OMA.R_arxiv_2112_01385_R1.cube_sub_two_div_six_le_choose_three (show 3<= n by omega)
   have hn6:(6:O)<= (n:O):=by exact_mod_cast hn
   have h2:((n:O)/2) ^ 3<= ((n:O)-2) ^ 3:=pow_le_pow_left₀ (by linarith) (by linarith) 3
   linarith
  have h6:(H.card:O)<= (n.choose 3:O):=by exact_mod_cast h0
  rw [h4,card_univ,Fintype.card_fin] at hU
  have h7:(0:O)< (n:O) ^ 3:=by
   have:(0:O)< n:=Nat.cast_pos.mpr (by omega)
   positivity
  nlinarith
 push Not at hdε
 obtain ⟨N,hN_red⟩:=hred
 let K : ℕ:=max 4 (Nat.ceil (96 / ε)+1)
 have hK4:4<= K:=le_max_left _ _
 have h8:96 / ε<= (K:O):=(Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
 obtain ⟨R_ram,hRam⟩:=xK 3 (max N K) Bool
 have h9:3<= R_ram:=by
  obtain ⟨_,U,hUcard,_⟩:=hRam (fun _=>true)
  have hle:U.card<= R_ram:=(card_le_univ U).trans (by simp)
  have:4<= max N K:=le_trans hK4 (le_max_right _ _)
  omega
 let M0 : ℕ:=4*R_ram ^ 2
 have he:0< M0:=by dsimp only [M0];positivity
 have hε1 : ε<= 1:=by linarith
 let α0:O:=ε / 16
 have hα0_pos:0< α0:=by dsimp only [α0];positivity
 have hα0_1 : α0<= 1:=by dsimp only [α0];linarith
 let δ : O:=min 1 (α0 ^ (m ^ 3)/(4*(m:O) ^ 3+2))
 have hδ_pos:0< δ:=lt_min zero_lt_one (by positivity)
 have hδ_1 : δ<= 1:=min_le_left _ _
 let γ3:O:=(ε / 64)/(4*(R_ram:O) ^ 3)
 have hf:(0:O)< (R_ram:O):=Nat.cast_pos.mpr (by omega)
 have hγ3_pos:0< γ3:=by dsimp only [γ3];positivity
 have hγ3_1 : γ3<= 1:=by
  dsimp only [γ3];rw [div_le_one (by positivity)]
  have hR1:(1:O)<= (R_ram:O):=Nat.one_le_cast.mpr (by omega)
  have hR3:(1:O)<= (R_ram:O) ^ 3:=one_le_pow₀ hR1
  linarith
 let γ2_fn : ℕ->O:=fun _=>1/(4*(R_ram:O) ^ 2)
 let η_fn : ℕ->O:=fun t=>min (ε / (192*(t:O) ^ 3))
   (δ ^ 16*(ε / (64*(t:O))) ^ (8*m ^ 2)/(16*((m:O) ^ 2+1)))
 have hη_pos:∀ t,0< t->0< η_fn t:=fun t ht=>by
  have:(0:O)< t:=Nat.cast_pos.mpr ht
  exact lt_min (by positivity) (by positivity)
 obtain ⟨M_max,_,n_min,_,hreg⟩:=jt M0 he δ γ3 hδ_pos hγ3_pos hγ3_1
  η_fn hη_pos γ2_fn (fun _ _=>by dsimp only [γ2_fn];positivity)
 have hg:0< M_max:=by
  obtain ⟨M,_,_,_,_,hM0_le,hM_le,_⟩:=hreg (∅ : Edges n_min) le_rfl
  omega
 let μ : O:=(ε / 96)*((K:O)/(2*(M_max:O))) ^ 3
 have hμ_pos:0< μ:=by
  have:(0:O)< K:=Nat.cast_pos.mpr (by omega)
  have:(0:O)< M_max:=Nat.cast_pos.mpr hg
  dsimp only [μ];positivity
 refine ⟨μ,hμ_pos,n_min,fun n hn H hH3 hUD=>?_⟩
 obtain ⟨M,q,t,V,χ,hM0_le,hM_le,hq_pos,ht_pos,_,hVcard,hVdisj,_,hret,hirr2,hbad3⟩:=hreg H hn
 have hh:0< M:=lt_of_lt_of_le he hM0_le
 obtain ⟨f,hf_mono,hf_reg,hf_bad⟩:=jP h9 hM0_le hq_pos H V χ δ (η_fn t) (ε / 64)
  (by positivity) hirr2 hbad3
 let χ_tri:Finset (Fin R_ram)->Bool:=fun s=>if hs:s.card=3 then
   let iso:=s.orderIsoOfFin hs
   decide ((d+3*ε / 4)*(q:O) ^ 3<= ∑ x∈V (f (iso 0)),∑ y∈V (f (iso 1)),∑ z∈V (f (iso 2)),zd H x y z)
  else false
 obtain ⟨colB,U,hUcard,hUmono⟩:=hRam χ_tri
 have hi:∀ (a b c:Fin R_ram),a< b->b< c->a∈U->b∈U->c∈U->χ_tri ({a,b,c} : Finset (Fin R_ram))=colB/\(χ_tri ({a,b,c} : Finset (Fin R_ram))=true<->(d+3*ε / 4)*(q:O) ^ 3<= ∑ x∈V (f a),∑ y∈V (f b),∑ z∈V (f c),zd H x y z):=by
  intro a b c hab hbc ha hb hc
  have hj:({a,b,c} : Finset (Fin R_ram)).card=3:=by
   rw [card_insert_of_notMem (by simp [hab.ne,(hab.trans hbc).ne]),card_insert_of_notMem (by simp [hbc.ne]),card_singleton]
  have h3:({a,b,c} : Finset (Fin R_ram))⊆U:=by
   intro u hu;simp at hu;rcases hu with rfl | rfl | rfl;exact ha;exact hb;exact hc
  refine ⟨hUmono _ h3 hj,?_⟩
  dsimp only [χ_tri];rw [dif_pos hj]
  let iso:=({a,b,c} : Finset (Fin R_ram)).orderIsoOfFin hj
  have h01:(iso 0:Fin R_ram)< iso 1:=iso.lt_iff_lt.mpr (by decide)
  have h12:(iso 1:Fin R_ram)< iso 2:=iso.lt_iff_lt.mpr (by decide)
  have hm0:(iso 0:Fin R_ram)=a\/(iso 0:Fin R_ram)=b\/(iso 0:Fin R_ram)=c:=by
   simpa only [mem_insert,mem_singleton] using (iso 0).2
  have hm1:(iso 1:Fin R_ram)=a\/(iso 1:Fin R_ram)=b\/(iso 1:Fin R_ram)=c:=by
   simpa only [mem_insert,mem_singleton] using (iso 1).2
  have hm2:(iso 2:Fin R_ram)=a\/(iso 2:Fin R_ram)=b\/(iso 2:Fin R_ram)=c:=by
   simpa only [mem_insert,mem_singleton] using (iso 2).2
  obtain ⟨e0,e1,e2⟩:=jD h01 h12 hab hbc hm0 hm1 hm2
  simp [iso,e0,e1,e2]
 have hk:colB=true:=by
  by_contra hne
  have hl:colB=false:=by cases colB;rfl;exact absurd rfl hne
  let isoU:=U.orderIsoOfFin hUcard
  let ho:Fin K->Fin M:=fun i=>f (isoU ⟨i.val,lt_of_lt_of_le i.isLt (le_max_right N K)⟩)
  have hp:StrictMono ho:=fun i j hij=>hf_mono (isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hij))
  have hμ_le : μ<= (ε / 96)*((K:O)/(2*(M:O))) ^ 3:=by
   dsimp only [μ]
   have hq:(M:O)<= (M_max:O):=Nat.cast_le.mpr hM_le
   have hr:(0:O)< (M:O):=Nat.cast_pos.mpr hh
   have hv:(K:O)/(2*(M_max:O))<= (K:O)/(2*(M:O)):=div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 3) (by positivity)
  exact jR hK4 hq_pos hh H hH3 V hVcard hVdisj ho hp
   d ε μ hd hε hdε hret h8 hμ_le hUD fun a b c hab hbc=>by
    let a':=(isoU ⟨a.val,lt_of_lt_of_le a.isLt (le_max_right N K)⟩ : Fin R_ram)
    let b':=(isoU ⟨b.val,lt_of_lt_of_le b.isLt (le_max_right N K)⟩ : Fin R_ram)
    let c':=(isoU ⟨c.val,lt_of_lt_of_le c.isLt (le_max_right N K)⟩ : Fin R_ram)
    have htv:=hi a' b' c' (isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hab))
     (isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hbc)) (isoU _).2 (isoU _).2 (isoU _).2
    by_contra hge;push Not at hge
    have ht1:=htv.2.mpr hge
    rw [htv.1,hl] at ht1;exact Bool.noConfusion ht1
 let isoU:=U.orderIsoOfFin hUcard
 have hw:∀ {u v:Fin N},u< v->(isoU ⟨u.val,lt_of_lt_of_le u.isLt (le_max_left N K)⟩ : Fin R_ram) <
   (isoU ⟨v.val,lt_of_lt_of_le v.isLt (le_max_left N K)⟩ : Fin R_ram) :=
  fun huv=>isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr huv)
 let g:Fin N->Fin M:=fun i=>f (isoU ⟨i.val,lt_of_lt_of_le i.isLt (le_max_left N K)⟩)
 have hx:StrictMono g:=fun _ _ hij=>hf_mono (hw hij)
 have hη_le1 : η_fn t<= ε / (192*(t:O) ^ 3):=min_le_left _ _
 have hη_le2 : η_fn t<= δ ^ 16*(ε / (64*(t:O))) ^ (8*m ^ 2)/(16*((m:O) ^ 2+1)):=min_le_right _ _
 obtain ⟨T,colOf,A,hT_pos,hAdens,hAmem⟩:=jS hq_pos ht_pos H V hVcard χ g
  d ε δ (η_fn t) hε (hη_pos t ht_pos).le hη_le1
  (fun _ _ hij a=>hf_reg _ _ (hw hij).ne a)
  (fun _ _ _ hij hjk=>by
   have htv:=hi _ _ _ (hw hij) (hw hjk) (isoU _).2 (isoU _).2 (isoU _).2
   exact htv.2.mp (htv.1.trans hk))
  (fun _ _ _ hij hjk=>hf_bad _ _ _ (hw hij).ne (hw hjk).ne (hw (hij.trans hjk)).ne)
 obtain ⟨e,φ,c,hφ_mono,hφ_emb⟩:=hN_red T hT_pos A hAdens
 let dmin:O:=ε / (64*(t:O))
 have hy:0< dmin:=by have:(0:O)< t:=Nat.cast_pos.mpr ht_pos;dsimp only [dmin];positivity
 have hz:dmin<= 1:=by
  have:(1:O)<= t:=Nat.one_le_cast.mpr ht_pos
  dsimp only [dmin];rw [div_le_one (by positivity)];linarith
 have hB:∀ i:Fin M,(V i).Nonempty:=fun i=>card_pos.mp (by rw [hVcard i];exact hq_pos)
 have hC:∀ u v:Fin m,∃ a:Fin t,dmin<= za χ a (V (g (φ u))) (V (g (φ v))):=by
  intro u v;by_contra hall;push Not at hall
  have hlt:∑ a:Fin t,za χ a (V (g (φ u))) (V (g (φ v)))< ∑ _a:Fin t,dmin:=sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0,ht_pos⟩⟩) (fun a _=>hall a)
  rw [zs χ (hB _) (hB _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
  have heq:(t:O)*dmin=ε / 64:=by
   have hD:(0:O)< t:=Nat.cast_pos.mpr ht_pos
   dsimp only [dmin];field_simp [hD.ne']
  linarith
 let hE:Fin m->Fin m->Fin t:=fun u v =>
  match colOf (φ u) (φ v) (c u v) with
  | some a=>if dmin<= za χ a (V (g (φ u))) (V (g (φ v))) then a else Classical.choose (hC u v)
  | none=>Classical.choose (hC u v)
 have hG:∀ u v:Fin m,dmin<= za χ (hE u v) (V (g (φ u))) (V (g (φ v))):=by
  intro u v;dsimp only [hE];cases colOf (φ u) (φ v) (c u v)
  . exact Classical.choose_spec (hC u v)
  . rename_i a;dsimp only;split_ifs with h;exact h;exact Classical.choose_spec (hC u v)
 let F':Edges m:=F.image (Finset.map e.symm.toEmbedding)
 have hH:∀ s∈F',s.card=3:=by
  intro s hs;simp only [F',mem_image] at hs;obtain ⟨s0,hs0,rfl⟩:=hs
  rw [card_map];exact hF s0 hs0
 have hI:∀ i j k:Fin m,({i,j,k} : Finset (Fin m))∈F'<->({e i,e j,e k} : Finset (Fin m))∈F:=by
  intro i j k;simp only [F',mem_image];constructor
  .
   rintro ⟨s0,hs0,heq⟩
   have hJ:({e i,e j,e k} : Finset (Fin m))=s0:=by
    have:=congrArg (Finset.map e.toEmbedding) heq
    have hK:(s0.map e.symm.toEmbedding).map e.toEmbedding=s0:=by
     ext x;simp
    rw [hK] at this;simpa [map_insert,map_singleton] using this.symm
   exact hJ ▸ hs0
  .
   intro h;refine ⟨{e i,e j,e k},h,?_⟩
   simp [map_insert,map_singleton]
 have hL:∀ i j k:Fin m,i< j->j< k->({i,j,k} : Finset (Fin m))∈F'->zj H χ (hE i j) (hE j k) (hE i k) (V (g (φ i))) (V (g (φ j))) (V (g (φ k))) δ/\α0<= zh H χ (hE i j) (hE j k) (hE i k) (V (g (φ i))) (V (g (φ j))) (V (g (φ k))):=by
  intro i j k hij hjk hmem
  have hA:=hφ_emb i j k hij hjk ((hI i j k).mp hmem)
  obtain ⟨a,b,c0,ha,hb,hc0,hda,hdb,hdc,hoct,hdens⟩:=hAmem (φ i) (φ j) (φ k) (hφ_mono hij) (hφ_mono hjk) (c i j) (c j k) (c i k) hA
  have hM:hE i j=a:=by dsimp only [hE,dmin];rw [ha];dsimp only;rw [if_pos hda]
  have hN:hE j k=b:=by dsimp only [hE,dmin];rw [hb];dsimp only;rw [if_pos hdb]
  have hO:hE i k=c0:=by dsimp only [hE,dmin];rw [hc0];dsimp only;rw [if_pos hdc]
  rw [hM,hN,hO];exact ⟨hoct,hdens⟩
 obtain ⟨emb',hemb'⟩:=jN F' hH H (fun i=>V (g (φ i))) (fun i=>hB _)
  (fun i j hij=>hVdisj _ _ (hx.injective.ne (hφ_mono.injective.ne hij)))
  χ hE α0 dmin δ (η_fn t) hα0_pos hα0_1 hy hz hδ_pos hδ_1 (hη_pos t ht_pos).le
  (min_le_right _ _) hη_le2
  (fun i j hij=>hf_reg _ _ (hw (hφ_mono hij)).ne (hE i j))
  (fun i j _=>hG i j)
  (fun i j k hij hjk hm=>(hL i j k hij hjk hm).1)
  (fun i j k hij hjk hm=>(hL i j k hij hjk hm).2)
 refine ⟨e.symm.toEmbedding.trans emb',fun s hs=>?_⟩
 have h1:=hemb' (s.map e.symm.toEmbedding) (mem_image.mpr ⟨s,hs,rfl⟩)
 rwa [map_map] at h1
end TightCycleUpperBound
theorem OMA.solution : OMA.R_arxiv_2112_01385_R1.H2 := by
 intro ell hell hndiv p ⟨hp0,hp1,hatt⟩
 by_contra hlt
 push Not at hlt
 let ε:ℝ:=p-(4/27:ℝ)
 have hε:0< ε:=by dsimp only [ε];linarith
 have hF3:∀ s∈TightCycleUpperBound.tightCycleEdges ell,s.card=3:=by
  intro s hs
  simp only [TightCycleUpperBound.tightCycleEdges,Finset.mem_image,Finset.mem_univ,true_and] at hs
  rcases hs with ⟨i,rfl⟩
  have hi:i.val< ell:=i.isLt
  have hshift:∀ a b:ℕ,a< b->b< ell->OMA.S_arxiv_2112_01385.cyclicShift i a≠OMA.S_arxiv_2112_01385.cyclicShift i b:=by
   intro a b hab hbl h
   have h1:=congrArg Fin.val h
   dsimp only [OMA.S_arxiv_2112_01385.cyclicShift] at h1
   by_cases ha:i.val+a< ell <;> by_cases hb:i.val+b< ell
   . rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h1;omega
   . rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h1;omega
   . omega
   . rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h1;omega
  have h0eq:OMA.S_arxiv_2112_01385.cyclicShift i 0=i:=Fin.ext (by dsimp [OMA.S_arxiv_2112_01385.cyclicShift];rw [Nat.mod_eq_of_lt hi])
  have h01:i≠OMA.S_arxiv_2112_01385.cyclicShift i 1:=fun h=>hshift 0 1 (by omega) (by omega) (h0eq.trans h)
  have h02:i≠OMA.S_arxiv_2112_01385.cyclicShift i 2:=fun h=>hshift 0 2 (by omega) (by omega) (h0eq.trans h)
  have h12:OMA.S_arxiv_2112_01385.cyclicShift i 1≠OMA.S_arxiv_2112_01385.cyclicShift i 2:=hshift 1 2 (by omega) (by omega)
  rw [Finset.card_insert_of_notMem (by simp [h01,h02]),Finset.card_insert_of_notMem (by simp [h12]),Finset.card_singleton]
 have hred:=TightCycleUpperBound.reduced_four_twenty_sevenths hell hndiv (ε/2) (by positivity)
 obtain ⟨μ,hμ,n₀,hn₀⟩:=TightCycleUpperBound.reduced_3graph_transfer ell (TightCycleUpperBound.tightCycleEdges ell) hF3 (4/27:ℝ) ε (by norm_num) hε hred
 let εa:ℝ:=min 1 μ
 have hεa:0< εa:=lt_min zero_lt_one hμ
 obtain ⟨n,E,hn,hE3,hnoCyc,hdense⟩:=hatt εa hεa n₀
 have hUD:∀ U:Finset (Fin n),((4/27:ℝ)+ε)*(U.card.choose 3:ℝ)-μ*(n:ℝ)^3<= ((E.filter fun s=>s⊆U).card:ℝ):=by
  intro U
  have hpe:(4/27:ℝ)+ε=p:=by dsimp only [ε];ring
  rw [hpe]
  by_cases hbig:εa*(n:ℝ)<= (U.card:ℝ)
  .
   have h1:=hdense U hbig
   have h2:0<= μ*(n:ℝ)^3:=by positivity
   exact (sub_le_self _ h2).trans h1
  .
   push Not at hbig
   have hch:(U.card.choose 3:ℝ)<= (U.card:ℝ)^3/6:=OMA.R_arxiv_2112_01385_R1.choose_three_le_cube_div_six U.card
   have hU3:(U.card:ℝ)^3<= (εa*(n:ℝ))^3:=pow_le_pow_left₀ (Nat.cast_nonneg _) hbig.le 3
   have hε3:εa^3<= μ:=by
    have h1:εa<= 1:=min_le_left _ _
    have h2:εa<= μ:=min_le_right _ _
    calc εa^3=εa*(εa*εa):=by ring
     _ <= μ*(1*1):=mul_le_mul h2 (mul_le_mul h1 h1 hεa.le zero_le_one) (by positivity) hμ.le
     _ = μ:=by ring
   have hle0:p*(U.card.choose 3:ℝ)<= μ*(n:ℝ)^3:=by
    calc p*(U.card.choose 3:ℝ)<= 1*((U.card:ℝ)^3/6):=mul_le_mul hp1 hch (Nat.cast_nonneg _) zero_le_one
     _ <= (εa*(n:ℝ))^3/6:=by linarith
     _ = (εa^3/6)*(n:ℝ)^3:=by ring
     _ <= (μ/6)*(n:ℝ)^3:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
     _ <= μ*(n:ℝ)^3:=mul_le_mul_of_nonneg_right (show μ/6<= μ by linarith) (by positivity)
   have hnn:(0:ℝ)<= ((E.filter fun s=>s⊆U).card:ℝ):=Nat.cast_nonneg _
   linarith
 obtain ⟨emb,hemb⟩:=hn₀ n hn E hE3 hUD
 apply hnoCyc
 refine ⟨emb,fun i=>?_⟩
 have hmem:({i,OMA.S_arxiv_2112_01385.cyclicShift i 1,OMA.S_arxiv_2112_01385.cyclicShift i 2}:Finset (Fin ell))∈TightCycleUpperBound.tightCycleEdges ell:=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
 simpa [Finset.map_insert,Finset.map_singleton] using hemb _ hmem
