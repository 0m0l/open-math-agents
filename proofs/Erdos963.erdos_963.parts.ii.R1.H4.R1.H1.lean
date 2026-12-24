import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1
import Mathlib
alias Qa:=Finset.disjoint_left
alias Qb:=Finset.mem_filter
alias Qc:=if_false
alias Qd:=Finset.mem_image
alias Qe:=Finset.insert_subset
alias Qf:=Finset.card_image_of_injective
alias Qg:=Finset.mem_insert_of_mem
alias Qh:=Finset.mem_union_right
alias Qi:=Finset.filter_subset
alias Qj:=Finset.mem_union_left
alias Qk:=Finset.card_union_of_disjoint
alias Ql:=Finset.card_filter_add_card_filter_not
alias Qm:=Finset.sum_insert
alias Qn:=Finset.mem_insert_self
alias Qo:=Finset.card_le_card
alias Qp:=Finset.mem_insert
alias Qq:=Submodule.subset_span
alias Qr:=Int.emod_two_eq_zero_or_one
alias Qs:=Finset.mem_singleton_self
alias Qt:=Finset.image_subset_image
alias Qu:=Finset.mem_singleton
alias Qv:=Int.mul_ediv_cancel'
alias Qw:=Finset.eq_of_subset_of_card_le
alias Qx:=Finset.subset_union_left
alias Qy:=Finset.mem_inter
alias Qz:=Finset.exists_subset_card_eq
alias Q0:=Finset.card_pos
alias Q1:=ne_of_lt
alias Q3:=Finset.mem_image_of_mem
alias Q4:=Finset.union_subset
alias Q5:=Int.mul_ediv_cancel_left
alias Q6:=Finset.subset_union_right
alias Q7:=Finset.card_image_le
alias Q8:=Finset.card_singleton
alias Q9:=Finset.coe_subset
alias QC:=Finset.singleton_subset_iff
alias QD:=Finset.card_eq_zero
alias QE:=Finset.card_empty
alias QF:=neg_injective
alias QG:=Finset.sum_singleton
alias QH:=dvd_sub
alias QI:=Finset.union_comm
alias QJ:=Finset.inter_subset_left
alias QK:=subset_refl
alias QL:=Finset.sum_congr
alias QM:=Finset.insert_subset_insert
alias QN:=Finset.subset_insert
alias QO:=lt_or_gt_of_ne
alias QP:=dvd_add
alias QQ:=Finset.card_eq_one
alias QR:=Finset.card_erase_of_mem
alias QS:=Dvd.dvd.mul_left
alias QT:=add_left_injective
alias QU:=Finset.card_sdiff_add_card_eq_card
alias QV:=one_ne_zero
alias QW:=Finset.card_union_le
alias QX:=sub_left_injective
alias QY:=Nat.pos_of_ne_zero
alias QZ:=Nat.eq_zero_or_pos
alias Za:=Finset.sum_sub_distrib
alias Zb:=Finset.sum_pair
alias Zc:=Finset.filter_union_filter_not_eq
alias Zd:=Finset.mem_sdiff
alias Ze:=Finset.card_pair
alias Zf:=Finset.mem_union
alias Zg:=Finset.card_union_add_card_inter
alias Zh:=Finset.nonempty_iff_ne_empty
alias Zi:=Finset.inter_eq_right
alias Zj:=Finset.sum_image
alias Zk:=Finset.mem_erase
alias Zl:=dvd_mul_of_dvd_right
alias Zm:=abs_of_pos
alias Zn:=Int.mul_emod_right
alias Zo:=Finset.sum_ite_mem
alias Zp:=Finset.dvd_sum
alias Zq:=Finset.card_insert_le
alias Zr:=Submodule.add_mem
alias Zs:=abs_of_nonneg
alias Zt:=Finset.erase_subset
alias Zu:=ne_of_gt
alias Zv:=Finset.union_subset_union
alias Zw:=Finset.one_lt_card
alias Zx:=Finset.card_eq_two
alias Zy:=Finset.sum_erase_add
alias Zz:=Int.not_even_iff_odd
alias Z0:=add_right_injective
alias Z1:=abs_of_nonpos
alias Z2:=Finset.disjoint_filter
alias Z3:=zero_add
alias Z4:=pow_succ
alias Z5:=Int.mul_emod
alias Z6:=Finset.mem_product
alias Z7:=Finset.disjoint_image
alias Z8:=Finset.card_sdiff_of_subset
alias Z9:=if_neg
alias ZA:=Module.Finite.span_of_finite
alias ZB:=add_zero
alias ZC:=Finset.sum_mul
alias ZD:=Finset.min'_mem
alias ZE:=Finset.max'_mem
alias ZF:=Nat.find_spec
alias ZG:=Finset.sum_sdiff
alias ZH:=Finset.mem_of_mem_erase
alias ZI:=not_or
alias ZJ:=if_pos
alias ZK:=Pi.add_apply
alias ZL:=Finset.union_empty
alias ZM:=Finset.sum_neg_distrib
alias ZN:=Finset.min'_le
alias ZO:=Finset.le_max'
alias ZP:=Finset.card_le_card_sdiff_add_card
alias ZQ:=Nat.lt_two_pow_self
alias ZR:=Submodule.zero_mem
alias ZS:=Submodule.smul_mem
alias ZT:=List.pairwise_cons
alias ZU:=Submodule.sum_mem
alias ZV:=Nat.succ_le_succ
alias ZW:=Finset.sum_union
section
namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1
open Finset
def H1:Prop:=
 ∀W:Finset ℤ,(∀w∈W,w%4=1)→
  (∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ))→W.card≤32
def H2:Prop:=
 ∀P:Finset ℤ,(∀x∈P,0<x)→
  (∀D⊆P,D.card=6→ ¬AddDissociated (D:Set ℤ))→P.card<2^5
theorem pas_sub_image {D T:Finset ℤ} {f:ℤ→ℤ} (h:T⊆D.image f):
  ∃T'⊆D,T=T'.image f:=by
 classical
 refine ⟨D.filter (λ x↦ f x∈T),Qi _ _, ?_⟩
 ext y
 simp only [Qd,Qb]
 constructor
 ·intro hy
  obtain ⟨x,hx,rfl⟩:=Qd.mp (h hy)
  exact ⟨x,⟨hx,hy⟩,rfl⟩
 ·rintro ⟨x,⟨_,hx⟩,rfl⟩
  exact hx
theorem pas_diss_image {D:Finset ℤ} {f:ℤ→ℤ} {c:ℤ} (hc:c≠0)
  (hf: ∀x∈D,f x=c*x∨f x= -(c*x)) (o7:Set.InjOn f D)
  (hD:AddDissociated (D:Set ℤ)):AddDissociated ((D.image f:Finset ℤ):Set ℤ):=by
 classical
 by_contra hn
 obtain ⟨t,u,ht,hu,hd,c6,hs⟩:=not_addDissociated_iff_exists_disjoint.mp hn
 obtain ⟨t0,gw,rfl⟩:=pas_sub_image (Q9.mp ht)
 obtain ⟨u0,j9,rfl⟩:=pas_sub_image (Q9.mp hu)
 have it:Set.InjOn f t0:=o7.mono (Q9.mpr gw)
 have iu:Set.InjOn f u0:=o7.mono (Q9.mpr j9)
 have split: ∀s⊆D,Set.InjOn f s→ ∑y∈s.image f,y=
   c* ∑x∈s.filter (λ x↦ f x=c*x),x-
    c* ∑x∈s.filter (λ x↦ ¬f x=c*x),x:=by
  intro s hs hi
  rw [Zj hi,←sum_filter_add_sum_filter_not s (λ x↦ f x=c*x),mul_sum,mul_sum,
   sub_eq_add_neg,←ZM]
  congr 1
  ·exact QL rfl λ x hx↦ (Qb.mp hx).2
  ·refine QL rfl λ x hx↦ ?_
   obtain ⟨am,dy⟩:=Qb.mp hx
   rcases hf x (hs am) with h| h
   ·exact absurd h dy
   ·exact h
 rw [split t0 gw it,split u0 j9 iu] at hs
 have jg: ∑x∈t0.filter (λ x↦ f x=c*x),x+
   ∑x∈u0.filter (λ x↦ ¬f x=c*x),x=
   ∑x∈u0.filter (λ x↦ f x=c*x),x+
   ∑x∈t0.filter (λ x↦ ¬f x=c*x),x:=by
  have h2:=mul_left_cancel₀ hc (show c*(∑x∈t0.filter (λ x↦ f x=c*x),x-
    ∑x∈t0.filter (λ x↦ ¬f x=c*x),x)=
   c*(∑x∈u0.filter (λ x↦ f x=c*x),x-
    ∑x∈u0.filter (λ x↦ ¬f x=c*x),x) by rw [mul_sub,mul_sub];exact hs)
  linarith
 have cw:Disjoint t0 u0:=by
  rw [Qa]
  intro x mf ol
  exact Qa.mp hd (Q3 f mf) (Q3 f ol)
 have dTU:Disjoint (t0.filter (λ x↦ f x=c*x)∪u0.filter (λ x↦ ¬f x=c*x))
   (u0.filter (λ x↦ f x=c*x)∪t0.filter (λ x↦ ¬f x=c*x)):=by
  rw [Qa]
  intro x hx m8
  simp only [mem_union,Qb] at hx m8
  rcases hx with ⟨h1,h2⟩| ⟨h1,h2⟩<;>rcases m8 with ⟨h3,h4⟩| ⟨h3,h4⟩
  ·exact Qa.mp cw h1 h3
  ·exact h4 h2
  ·exact h2 h4
  ·exact Qa.mp cw h3 h1
 have d1:Disjoint (t0.filter (λ x↦ f x=c*x)) (u0.filter (λ x↦ ¬f x=c*x)):=
  disjoint_filter_filter cw
 have d2:Disjoint (u0.filter (λ x↦ f x=c*x)) (t0.filter (λ x↦ ¬f x=c*x)):=
  disjoint_filter_filter cw.symm
 refine (not_addDissociated_iff_exists_disjoint.mpr ⟨_,_, ?_, ?_,dTU, ?_, ?_⟩) hD
 ·exact Q9.mpr (Q4 ((Qi _ _).trans gw)
   ((Qi _ _).trans j9))
 ·exact Q9.mpr (Q4 ((Qi _ _).trans j9)
   ((Qi _ _).trans gw))
 ·intro hTU
  apply c6
  have hT:t0.filter (λ x↦ f x=c*x)∪u0.filter (λ x↦ ¬f x=c*x)= ∅ :=
   disjoint_self.mp (hTU▸dTU)
  have hU:u0.filter (λ x↦ f x=c*x)∪t0.filter (λ x↦ ¬f x=c*x)= ∅ :=by
   rw [←hTU];exact hT
  rw [union_eq_empty] at hT hU
  have et:t0= ∅ :=by
   rw [←Zc (λ x↦ f x=c*x) t0,hT.1,hU.2,ZL]
  have eu:u0= ∅ :=by
   rw [←Zc (λ x↦ f x=c*x) u0,hU.1,hT.2,ZL]
  rw [et,eu]
 ·rw [ZW d1,ZW d2]
  exact jg
theorem pas_insert_odd {D:Finset ℤ} {o:ℤ} (bh: ∀x∈D,Even x) (ho:Odd o)
  (hD:AddDissociated (D:Set ℤ)):AddDissociated ((insert o D:Finset ℤ):Set ℤ):=by
 classical
 have sy:o∉D:=fun h=>(Zz.mpr ho) (bh o h)
 by_contra hn
 obtain ⟨t,u,ht,hu,hd,c6,hs⟩:=not_addDissociated_iff_exists_disjoint.mp hn
 have i3:t⊆insert o D:=Q9.mp ht
 have m9:u⊆insert o D:=Q9.mp hu
 have evsum: ∀s⊆insert o D,o∉s→Even (∑x∈s,x):=by
  intro s hs hos
  refine even_sum _ λ x hx↦ bh x ?_
  rcases Qp.mp (hs hx) with rfl| h
  ·exact absurd hx hos
  ·exact h
 have oddsum: ∀s⊆insert o D,o∈s→Odd (∑x∈s,x):=by
  intro s hs hos
  rw [←add_sum_erase s _ hos]
  exact ho.add_even (evsum _ ((Zt _ _).trans hs) (notMem_erase o s))
 by_cases fj:o∈t
 ·have dm:o∉u:=fun h=>Qa.mp hd fj h
  exact (Zz.mpr (oddsum t i3 fj)) (hs▸evsum u m9 dm)
 ·by_cases dm:o∈u
  ·exact (Zz.mpr (oddsum u m9 dm)) (hs▸evsum t i3 fj)
  ·have htD:t⊆D:=fun x hx=>(Qp.mp (i3 hx)).resolve_left
    (λ h↦ fj (h▸hx))
   have huD:u⊆D:=fun x hx=>(Qp.mp (m9 hx)).resolve_left
    (λ h↦ dm (h▸hx))
   exact (not_addDissociated_iff_exists_disjoint.mpr
    ⟨t,u,Q9.mpr htD,Q9.mpr huD,hd,c6,hs⟩) hD
theorem pas_halves {P:Finset ℤ} (bh: ∀x∈P,x%2=0):
  (P.image (λ x↦ x/2)).card=P.card∧
   ∀D⊆P.image (λ x↦ x/2),AddDissociated (D:Set ℤ)→
    D.image (λ y↦ 2*y)⊆P∧(D.image (λ y↦ 2*y)).card=D.card∧
     AddDissociated ((D.image (λ y↦ 2*y):Finset ℤ):Set ℤ):=by
 have cj: ∀x∈P,2*(x/2)=x:=fun x hx=>by have:=bh x hx;omega
 have o7:Set.InjOn (λ x:ℤ↦ x/2) P:=fun x hx y hy f8=>by
  have h1:=cj x hx;have h2:=cj y hy
  simp only at f8
  rw [←h1,←h2,f8]
 have dinj: ∀D:Finset ℤ,Set.InjOn (λ y:ℤ↦ 2*y) D:=fun D x _ y _ f8=>by
  simp only at f8
  omega
 refine ⟨card_image_of_injOn o7,λ D ds aa↦ ⟨?_,card_image_of_injOn (dinj D), ?_⟩⟩
 ·intro z hz
  obtain ⟨y,hy,rfl⟩:=Qd.mp hz
  obtain ⟨x,hx,rfl⟩:=Qd.mp (ds hy)
  rw [cj x hx]
  exact hx
 ·exact pas_diss_image (c:=2) (by norm_num) (λ x _↦ Or.inl rfl) (dinj D) aa
theorem main:H1→H2→OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1.H1:=by
 intro hw hd
 suffices key: ∀n:ℕ,∀P:Finset ℤ,(∀x∈P,0<x)→ ∑x∈P,x≤n→
   (∀D⊆P,D.card=7→ ¬AddDissociated (D:Set ℤ))→P.card<2^6 by
  intro P hP hD
  exact key (∑x∈P,x).toNat P hP (Int.self_le_toNat _) hD
 intro n
 induction n using Nat.strong_induction_on with
 |_ n ih=>
 intro P hP hn hD
 classical
 by_cases bh: ∀x∈P,x%2=0
 ·
  rcases P.eq_empty_or_nonempty with rfl| ⟨x0,n8⟩
  ·simp
  obtain ⟨f6,nw⟩:=pas_halves bh
  have cj: ∀x∈P,2*(x/2)=x:=fun x hx=>by have:=bh x hx;omega
  have o7:Set.InjOn (λ x:ℤ↦ x/2) P:=fun x hx y hy f8=>by
   have h1:=cj x hx;have h2:=cj y hy
   simp only at f8
   rw [←h1,←h2,f8]
  have oc: ∀y∈P.image (λ x↦ x/2),0<y:=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=Qd.mp hy
   have:=hP x hx;have:=cj x hx;omega
  have d64:2* ∑y∈P.image (λ x↦ x/2),y= ∑x∈P,x:=by
   rw [Zj o7,mul_sum]
   exact QL rfl λ x hx↦ cj x hx
  have eh:0< ∑x∈P,x:=sum_pos (λ x hx↦ hP x hx) ⟨x0,n8⟩
  have hQD: ∀D⊆P.image (λ x↦ x/2),D.card=7→ ¬AddDissociated (D:Set ℤ):=by
   intro D ik g9 aa
   obtain ⟨h1,h2,h3⟩:=nw D ik aa
   exact hD _ h1 (by rw [h2,g9]) h3
  rw [←f6]
  refine ih _ ?_ _ oc (Int.self_le_toNat _) hQD
  have h0:0≤ ∑y∈P.image (λ x↦ x/2),y:=by omega
  omega
 ·
  push Not at bh
  obtain ⟨o,ho,n9⟩:=bh
  by_contra rr
  have h64:64≤P.card:=by
   have: ¬P.card<64:=by simpa using rr
   omega
  set O:=P.filter (λ x↦ x%2=1) with d66
  set E:=P.filter (λ x↦ ¬x%2=1) with d68
  have hOE:O.card+E.card=P.card:=Ql _
  have hO:O.card≤32:=by
   have ginj:Set.InjOn (λ x:ℤ↦ if x%4=1 then x else-x) O:=by
    intro x hx y hy f8
    have px:=hP x (Qb.mp hx).1
    have py:=hP y (Qb.mp hy).1
    simp only at f8
    split_ifs at f8<;>omega
   have hW:=hw (O.image (λ x↦ if x%4=1 then x else-x)) (by
    intro w r4
    obtain ⟨x,hx,rfl⟩:=Qd.mp r4
    have h2:=(Qb.mp hx).2
    split_ifs with h4<;>omega) (by
    intro D hDW g9 aa
    obtain ⟨D0,u8,rfl⟩:=pas_sub_image hDW
    have c08:(D0.image (λ x↦ if x%4=1 then x else-x)).image (λ y↦ |y|)=
      D0:=by
     ext x
     simp only [Qd]
     constructor
     ·rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      have pz:=hP z (Qb.mp (u8 hz)).1
      split_ifs<;>simpa [Zm pz] using hz
     ·intro hx
      have px:=hP x (Qb.mp (u8 hx)).1
      refine ⟨_,⟨x,hx,rfl⟩, ?_⟩
      split_ifs<;>simp [Zm px]
    have ainj:Set.InjOn (λ y:ℤ↦ |y|)
      (D0.image (λ x↦ if x%4=1 then x else-x)):=by
     intro y hy y' al ah
     obtain ⟨z,hz,rfl⟩:=Qd.mp hy
     obtain ⟨z',dw,rfl⟩:=Qd.mp al
     have pz:=hP z (Qb.mp (u8 hz)).1
     have pz':=hP z' (Qb.mp (u8 dw)).1
     simp only at ah⊢
     split_ifs at ah⊢ <;>simp [Zm pz,Zm pz',abs_neg] at ah<;>omega
    have a73:=pas_diss_image (c:=1) QV
     (λ y _↦ by rcases abs_choice y with h| h<;>simp [h]) ainj aa
    rw [c08] at a73
    refine hD D0 (u8.trans (Qi _ _)) ?_ a73
    rw [←g9,card_image_of_injOn (ginj.mono (Q9.mpr u8))])
   rwa [card_image_of_injOn ginj] at hW
  have bh: ∀x∈E,x%2=0:=fun x hx=>by have:=(Qb.mp hx).2;omega
  obtain ⟨f6,nw⟩:=pas_halves bh
  have oc: ∀y∈E.image (λ x↦ x/2),0<y:=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=Qd.mp hy
   have:=hP x (Qb.mp hx).1;have:=bh x hx;omega
  obtain ⟨D,ik,g9,aa⟩: ∃D⊆E.image (λ x↦ x/2),D.card=6∧
    AddDissociated (D:Set ℤ):=by
   by_contra m6
   push Not at m6
   have:=hd _ oc m6
   have h32:(2:ℕ)^5=32:=by norm_num
   omega
  obtain ⟨h1,h2,h3⟩:=nw D ik aa
  have hoE:o∉D.image (λ y↦ 2*y):=by
   intro h
   obtain ⟨y,-,hy⟩:=Qd.mp h
   omega
  refine hD (insert o (D.image (λ y↦ 2*y))) (Qe ho (h1.trans (Qi _ _)))
   (by rw [card_insert_of_notMem hoE,h2,g9]) (pas_insert_odd ?_ ?_ h3)
  ·intro x hx
   obtain ⟨y,-,rfl⟩:=Qd.mp hx
   exact even_two_mul y
  ·rw [Int.odd_iff];omega
end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1
end
section
open Finset
namespace W33
def L (M:Finset ℤ):Prop:=
 ∀T⊆M,∀S⊆M,Disjoint T S→T.card=S.card→T.sum id=S.sum id→T=S
lemma zA {M:Finset ℤ} (hM:M.card≤3):L M:=by
 intro T hT S hS d4 hc a6
 have g6:T.card+S.card≤M.card:=by
  rw [←Qk d4]
  exact Qo (Q4 hT hS)
 by_cases h0:T.card=0
 ·rw [QD.mp h0,QD.mp (by omega:S.card=0)]
 ·have h1:T.card=1:=by omega
  obtain ⟨x,rfl⟩:=QQ.mp h1
  obtain ⟨y,rfl⟩:=QQ.mp (by omega:S.card=1)
  simp only [QG,id_eq] at a6
  rw [a6]
lemma L.mono {M N:Finset ℤ} (h:M⊆N) (hN:L N):L M:=
 λ T hT S hS hd hc hs↦ hN T (hT.trans h) S (hS.trans h) hd hc hs
lemma wp {x r q:ℤ} (h:x≡r [ZMOD q]):
  (x≡r [ZMOD 2*q])∨(x≡r+q [ZMOD 2*q]):=by
 obtain ⟨k,hk⟩:=h.symm.dvd
 by_cases ci:k%2=0
 ·left
  refine Int.modEq_iff_dvd.mpr ⟨-(k/2), ?_⟩
  have he:k=2*(k/2):=by omega
  rw [show r-x= -(x-r) by ring,hk]
  nth_rw 1 [he]
  ring
 ·right
  refine Int.modEq_iff_dvd.mpr ⟨-(k/2), ?_⟩
  have he:k=2*(k/2)+1:=by omega
  rw [show r+q-x=q-(x-r) by ring,hk]
  nth_rw 1 [he]
  ring
lemma zE {X:Finset ℤ} (hX:2≤X.card):
  ∃(X₀ X₁:Finset ℤ) (q r:ℤ),0<q∧X₀⊆X∧X₁⊆X∧Disjoint X₀ X₁∧
   X₀∪X₁=X∧X₀.Nonempty∧X₁.Nonempty∧X₁.card≤X₀.card∧
   (∀x∈X₀,x≡r [ZMOD 2*q])∧(∀x∈X₁,x≡r+q [ZMOD 2*q]):=by
 classical
 obtain ⟨x₀,hx₀,x₁,iw,c6⟩:=Zw.mp (show 1<X.card by omega)
 let bad (m:ℕ):Prop:= ¬(∀x∈X,x≡x₀ [ZMOD (2:ℤ)^m])
 have ib: ∃m,bad m:=by
  refine ⟨(x₀-x₁).natAbs, ?_⟩
  intro j0
  have hd:=(j0 x₁ iw).dvd
  have a7:(2:ℕ)^(x₀-x₁).natAbs∣(x₀-x₁).natAbs:=by
   simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hp:0<(x₀-x₁).natAbs:=Int.natAbs_pos.mpr (sub_ne_zero.mpr c6)
  have g6:=Nat.le_of_dvd hp a7
  have ax:(x₀-x₁).natAbs<2^(x₀-x₁).natAbs:=ZQ
  omega
 let m:=Nat.find ib
 have gz:0< m:=by
  by_contra h
  have hm:m=0:=by omega
  have hf:bad m:=ZF ib
  rw [hm] at hf
  exact hf (λ x _↦by simp [Int.ModEq])
 let q:ℤ:=(2:ℤ)^(m-1)
 have hq:0<q:=by positivity
 have hXq: ∀x∈X,x≡x₀ [ZMOD q]:=by
  by_contra hh
  exact Nat.find_min ib (show m-1< m by omega) hh
 have gs: ¬(∀x∈X,x≡x₀ [ZMOD 2*q]):=by
  have b91:2*q=(2:ℤ)^m:=by
   dsimp only [q]
   rw [←pow_succ']
   congr 1
   omega
  rw [b91]
  exact ZF ib
 let A:=X.filter (λ x↦x≡x₀ [ZMOD 2*q])
 let B:=X.filter (λ x↦ ¬(x≡x₀ [ZMOD 2*q]))
 have hA:A⊆X:=Qi _ _
 have hB:B⊆X:=Qi _ _
 have d4:Disjoint A B:=Z2.mpr (λ _ _ h1 h2↦h2 h1)
 have f5:A∪B=X:=Zc _ _
 have ab:A.Nonempty:=⟨x₀,Qb.mpr ⟨hx₀,Int.ModEq.refl _⟩⟩
 have p9:B.Nonempty:=by
  push Not at gs
  obtain ⟨y,hyX,hyn⟩:=gs
  exact ⟨y,Qb.mpr ⟨hyX,hyn⟩⟩
 have ud: ∀x∈A,x≡x₀ [ZMOD 2*q]:=fun x hx↦(Qb.mp hx).2
 have ua: ∀x∈B,x≡x₀+q [ZMOD 2*q]:=fun x hx↦
  (wp (hXq x (hB hx))).resolve_left (Qb.mp hx).2
 by_cases g6:B.card≤A.card
 ·exact ⟨A,B,q,x₀,hq,hA,hB,d4,f5,ab,p9,g6,ud,ua⟩
 ·refine ⟨B,A,q,x₀+q,hq,hB,hA,d4.symm,by rw [QI,f5],
   p9,ab,by omega,ua, ?_⟩
  intro x hx
  exact (ud x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
lemma subset_sum_congr {F T:Finset ℤ} (hT:T⊆F) {q r:ℤ}
  (hF: ∀x∈F,x≡r [ZMOD q]):T.sum id≡(T.card:ℤ)*r [ZMOD q]:=by
 simpa using (Int.ModEq.sum (s:=T) (f:=id) (g:=fun _↦r)
  (λ x hx↦hF x (hT hx)))
lemma yQ {A B:Finset ℤ} {q r:ℤ} (hq:0<q)
  (hA: ∀x∈A,x≡r [ZMOD 2*q]) (hB: ∀x∈B,x≡r+q [ZMOD 2*q]):
  Disjoint A B∧
  ∀T⊆A∪B,∀S⊆A∪B,T.card=S.card→T.sum id=S.sum id→
   (T∩B).card%2=(S∩B).card%2:=by
 have dt:Disjoint A B:=by
  rw [Qa]
  intro x hxA hxB
  have h:=(hA x hxA).symm.trans (hB x hxB)
  obtain ⟨k,hk⟩:=h.dvd
  have:q=2*q*k:=by linarith
  have:2*k=1:=mul_left_cancel₀ (Zu hq) (by linarith)
  omega
 refine ⟨dt, ?_⟩
 have mn: ∀U⊆A∪B,
   U.sum id≡(U.card:ℤ)*r+((U∩B).card:ℤ)*q [ZMOD 2*q]:=by
  intro U hU
  have he:(U∩A)∪(U∩B)=U:=by
   ext z
   simp only [mem_union,mem_inter]
   constructor
   ·rintro (⟨h1,_⟩| ⟨h1,_⟩)<;>exact h1
   ·intro hz
    rcases Zf.mp (hU hz) with h1| h1
    ·exact Or.inl ⟨hz,h1⟩
    ·exact Or.inr ⟨hz,h1⟩
  have hd:Disjoint (U∩A) (U∩B):=dt.mono inter_subset_right inter_subset_right
  have a91:U.sum id=(U∩A).sum id+(U∩B).sum id:=by
   rw [←ZW hd,he]
  have a31:U.card=(U∩A).card+(U∩B).card:=by
   rw [←Qk hd,he]
  have h1:=subset_sum_congr (inter_subset_right:U∩A⊆A) hA
  have h2:=subset_sum_congr (inter_subset_right:U∩B⊆B) hB
  have h3:=h1.add h2
  rw [←a91] at h3
  convert h3 using 1
  rw [a31]
  push_cast
  ring
 intro T hT S hS hc a6
 have h1:=(mn T hT).symm.trans (a6▸mn S hS)
 rw [hc] at h1
 have h2:=Int.ModEq.add_left_cancel' ((S.card:ℤ)*r) h1
 obtain ⟨k,hk⟩:=h2.dvd
 have d77:((S∩B).card:ℤ)-((T∩B).card:ℤ)=2*k:=by
  apply mul_left_cancel₀ (Zu hq)
  linarith
 omega
lemma aff_insert_of_split {F:Finset ℤ} {a q r:ℤ} (hq:0<q)
  (hF: ∀x∈F,x≡r [ZMOD 2*q]) (hA:a≡r+q [ZMOD 2*q]) (j3:L F):
  a∉F∧L (insert a F):=by
 have hB: ∀x∈({a}:Finset ℤ),x≡r+q [ZMOD 2*q]:=by
  intro x hx;rw [Qu.mp hx];exact hA
 obtain ⟨d4,i7⟩:=yQ hq hF hB
 have r5:a∉F:=fun hm↦Qa.mp d4 hm (Qs a)
 refine ⟨r5, ?_⟩
 intro T hT S hS hTS hc a6
 have hU:insert a F=F∪{a}:=by rw [QI,singleton_union]
 rw [hU] at hT hS
 have hp:=i7 T hT S hS hc a6
 have g6:(T∩{a}).card+(S∩{a}).card≤1:=by
  rw [←Qk (hTS.mono QJ QJ)]
  exact (Qo (Q4 inter_subset_right inter_subset_right)).trans (by simp)
 have hT0:(T∩{a}).card=0:=by omega
 have gn:(S∩{a}).card=0:=by omega
 have pn:a∉T:=by
  intro hm
  have:a∈T∩{a}:=Qy.mpr ⟨hm,Qs a⟩
  rw [QD.mp hT0] at this
  exact notMem_empty a this
 have hSa:a∉S:=by
  intro hm
  have:a∈S∩{a}:=Qy.mpr ⟨hm,Qs a⟩
  rw [QD.mp gn] at this
  exact notMem_empty a this
 have p8:T⊆F:=fun x hx↦
  (Zf.mp (hT hx)).resolve_right (λ h↦pn (Qu.mp h▸hx))
 have hS':S⊆F:=fun x hx↦
  (Zf.mp (hS hx)).resolve_right (λ h↦hSa (Qu.mp h▸hx))
 exact j3 T p8 S hS' hTS hc a6
lemma zn {X:Finset ℤ} (hX:5≤X.card):
  ∃D⊆X,D.card=4∧L D:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,_,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=X.card:=by rw [←Qk d4,f5]
 obtain ⟨F,hF,r6⟩:=Qz (show 3≤X₀.card by omega)
 obtain ⟨a,ha⟩:=o9
 obtain ⟨r5,j3⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a ha)
  (zA (by omega))
 exact ⟨insert a F,Qe (j8 ha) (hF.trans j7),
  by rw [card_insert_of_notMem r5,r6],j3⟩
lemma yS {M:Finset ℤ}:
  (M.sort (· ≤ ·)).length=M.card∧
  (M.sort (· ≤ ·)).Pairwise (· < ·)∧
  ∀x,x∈M.sort (· ≤ ·)↔x∈M:=by
 refine ⟨length_sort (· ≤ ·), ?_,λ x↦mem_sort (· ≤ ·)⟩
 have hp:=pairwise_sort M (· ≤ ·)
 have gx:=sort_nodup M (· ≤ ·)
 exact (hp.and gx).imp (λ h↦lt_of_le_of_ne h.1 h.2)
lemma zS {M:Finset ℤ} (hM:M.card=3):
  ∃a b c:ℤ,a<b∧b<c∧M={a,b,c}:=by
 obtain ⟨fv,hp,r9⟩:=yS (M:=M)
 rw [hM] at fv
 match hl:M.sort (· ≤ ·) with
 |[a,b,c]=>
  rw [hl] at hp r9
  simp only [ZT,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hp
  refine ⟨a,b,c,hp.1.1,hp.2.1, ?_⟩
  ext x
  rw [←r9]
  simp [List.mem_cons]
 |[]| [_]| [_,_]| _::_::_::_::_=>
  rw [hl] at fv;simp at fv
lemma zx {M:Finset ℤ} (hM:M.card=4):
  ∃a b c d:ℤ,a<b∧b<c∧c<d∧M={a,b,c,d}:=by
 obtain ⟨fv,hp,r9⟩:=yS (M:=M)
 rw [hM] at fv
 match hl:M.sort (· ≤ ·) with
 |[a,b,c,d]=>
  rw [hl] at hp r9
  simp only [ZT,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hp
  refine ⟨a,b,c,d,hp.1.1,hp.2.1.1,hp.2.2.1, ?_⟩
  ext x
  rw [←r9]
  simp [List.mem_cons]
 |[]| [_]| [_,_]| [_,_,_]| _::_::_::_::_::_=>
  rw [hl] at fv;simp at fv
lemma zw {a b c d:ℤ} (b9:a<b) (c7:b<c) (d5:c<d):
  L ({a,b,c,d}:Finset ℤ)↔a+d≠b+c:=by
 constructor
 ·intro j3 p6
  have d4:Disjoint ({a,d}:Finset ℤ) ({b,c}:Finset ℤ):=by
   rw [Qa]
   intro x am dy
   simp only [mem_insert,mem_singleton] at am dy
   omega
  have hT:({a,d}:Finset ℤ)⊆{a,b,c,d}:=by
   intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
  have hS:({b,c}:Finset ℤ)⊆{a,b,c,d}:=by
   intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
  have hc:({a,d}:Finset ℤ).card=({b,c}:Finset ℤ).card:=by
   rw [Ze (by omega),Ze (by omega)]
  have hs:({a,d}:Finset ℤ).sum id=({b,c}:Finset ℤ).sum id:=by
   rw [Zb (by omega),Zb (by omega)]
   simpa using p6
  have hEq:=j3 _ hT _ hS d4 hc hs
  have ha:a∈({b,c}:Finset ℤ):=hEq▸(by simp)
  simp only [mem_insert,mem_singleton] at ha
  omega
 ·intro c6 T hT S hS d4 hc a6
  have a62:({a,b,c,d}:Finset ℤ).card=4:=by
   simp [show a≠b by omega,show a≠c by omega,show a≠d by omega,
    show b≠c by omega,show b≠d by omega,show c≠d by omega]
  have g6:T.card+S.card≤4:=by
   rw [←Qk d4,←a62]
   exact Qo (Q4 hT hS)
  by_cases h0:T.card=0
  ·rw [QD.mp h0,QD.mp (by omega:S.card=0)]
  by_cases h1:T.card=1
  ·obtain ⟨x,rfl⟩:=QQ.mp h1
   obtain ⟨y,rfl⟩:=QQ.mp (by omega:S.card=1)
   simp only [QG,id_eq] at a6
   rw [a6]
  ·have h2T:T.card=2:=by omega
   have h2S:S.card=2:=by omega
   obtain ⟨x₁,x₂,b76,rfl⟩:=Zx.mp h2T
   obtain ⟨y₁,y₂,b73,rfl⟩:=Zx.mp h2S
   have iw:x₁∈({a,b,c,d}:Finset ℤ):=hT (by simp)
   have oj:x₂∈({a,b,c,d}:Finset ℤ):=hT (by simp)
   have hy₁:y₁∈({a,b,c,d}:Finset ℤ):=hS (by simp)
   have hy₂:y₂∈({a,b,c,d}:Finset ℤ):=hS (by simp)
   have d85:x₁≠y₁:=fun h↦by
    subst h;exact (Qa.mp d4) (by simp:x₁∈({x₁,x₂}:Finset ℤ)) (by simp)
   have d84:x₁≠y₂:=fun h↦by
    subst h;exact (Qa.mp d4) (by simp:x₁∈({x₁,x₂}:Finset ℤ)) (by simp)
   have d82:x₂≠y₁:=fun h↦by
    subst h;exact (Qa.mp d4) (by simp:x₂∈({x₁,x₂}:Finset ℤ)) (by simp)
   have d81:x₂≠y₂:=fun h↦by
    subst h;exact (Qa.mp d4) (by simp:x₂∈({x₁,x₂}:Finset ℤ)) (by simp)
   rw [Zb b76,Zb b73] at a6
   simp only [id_eq] at a6
   simp only [mem_insert,mem_singleton] at iw oj hy₁ hy₂
   exfalso
   rcases iw with rfl| rfl| rfl| rfl<;>
    rcases oj with rfl| rfl| rfl| rfl<;>
    rcases hy₁ with rfl| rfl| rfl| rfl<;>
    rcases hy₂ with rfl| rfl| rfl| rfl<;>
    omega
lemma qL {M:Finset ℤ} (hM:L M):L (M.image Neg.neg):=by
 intro T hT S hS d4 hc a6
 have o7:Function.Injective (Neg.neg:ℤ→ℤ):=QF
 let T':=T.image Neg.neg
 let S':=S.image Neg.neg
 have p8:T'⊆M:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Qd.mp hx
  obtain ⟨z,hz,rfl⟩:=Qd.mp (hT hy)
  simpa using hz
 have hS':S'⊆M:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Qd.mp hx
  obtain ⟨z,hz,rfl⟩:=Qd.mp (hS hy)
  simpa using hz
 have a7:Disjoint T' S':=by
  rw [Qa]
  intro x hxT hxS
  obtain ⟨y,hy,rfl⟩:=Qd.mp hxT
  obtain ⟨z,hz,hzy⟩:=Qd.mp hxS
  have:y=z:=QF hzy.symm
  exact Qa.mp d4 hy (this▸hz)
 have a8:T'.card=S'.card:=by
  simp only [T',S',Qf _ o7,hc]
 have jg:T'.sum id=S'.sum id:=by
  simp only [T',S',Zj (λ _ _ _ _ h↦o7 h),id_eq]
  have h1:(∑x∈T,-x)= -(∑x∈T,x):=ZM (f:=fun x:ℤ↦x)
  have h2:(∑x∈S,-x)= -(∑x∈S,x):=ZM (f:=fun x:ℤ↦x)
  change (∑x∈T,x)=(∑x∈S,x) at a6
  omega
 have p6:=hM T' p8 S' hS' a7 a8 jg
 ext x
 have: -x∈T'↔ -x∈S':=by rw [p6]
 simp only [T',S',Qd] at this
 constructor
 ·intro hx
  obtain ⟨y,hy,oh⟩:=this.mp ⟨x,hx,rfl⟩
  exact (QF oh)▸hy
 ·intro hx
  obtain ⟨y,hy,oh⟩:=this.mpr ⟨x,hx,rfl⟩
  exact (QF oh)▸hy
lemma zC {T₀ T₁:Finset ℤ} {q r:ℤ} (hq:0<q)
  (h0: ∀x∈T₀,x≡r [ZMOD 2*q]) (h1: ∀y∈T₁,y≡r+q [ZMOD 2*q])
  (s8:T₀.card≤3) (bi:T₁.card≤3)
  (bp: ∀x∈T₀,∀x'∈T₀,x≠x'→ ∀y∈T₁,∀y'∈T₁,y≠y'→ |x-x'| ≠ |y-y'|)
  (a6: ∀x∈T₀,∀x'∈T₀,x≠x'→ ∀y∈T₁,∀y'∈T₁,y≠y'→x+x'≠y+y'):
  Disjoint T₀ T₁∧L (T₀∪T₁):=by
 obtain ⟨d4,i7⟩:=yQ hq h0 h1
 refine ⟨d4, ?_⟩
 intro U hU V hV tm hc hs
 have hp:=i7 U hU V hV hc hs
 have u6: ∀W⊆T₀∪T₁,W.card=(W∩T₀).card+(W∩T₁).card∧
   W.sum id=(W∩T₀).sum id+(W∩T₁).sum id:=by
  intro W hW
  have he:(W∩T₀)∪(W∩T₁)=W:=by
   ext z
   simp only [mem_union,mem_inter]
   constructor
   ·rintro (⟨h,_⟩| ⟨h,_⟩)<;>exact h
   ·intro hz
    rcases Zf.mp (hW hz) with h| h
    ·exact Or.inl ⟨hz,h⟩
    ·exact Or.inr ⟨hz,h⟩
  have hd:=d4.mono (inter_subset_right (s₁:=W)) (inter_subset_right (s₁:=W))
  exact ⟨by rw [←Qk hd,he],by rw [←ZW hd,he]⟩
 obtain ⟨jp,ms⟩:=u6 U hU
 obtain ⟨fr,mr⟩:=u6 V hV
 have d80:(U∩T₀).card+(V∩T₀).card≤T₀.card:=by
  rw [←Qk (tm.mono QJ QJ)]
  exact Qo (Q4 inter_subset_right inter_subset_right)
 have d79:(U∩T₁).card+(V∩T₁).card≤T₁.card:=by
  rw [←Qk (tm.mono QJ QJ)]
  exact Qo (Q4 inter_subset_right inter_subset_right)
 by_cases a33:U.card=0
 ·rw [QD.mp a33,QD.mp (by omega:V.card=0)]
 by_cases a32:U.card=1
 ·obtain ⟨x,rfl⟩:=QQ.mp a32
  obtain ⟨y,rfl⟩:=QQ.mp (by omega:V.card=1)
  simp only [QG,id_eq] at hs
  rw [hs]
 ·have c83:U.card=2:=by omega
  exfalso
  by_cases hu1:(U∩T₁).card=1
  ·have ff:(V∩T₁).card=1:=by omega
   have j9:(U∩T₀).card=1:=by omega
   have aw:(V∩T₀).card=1:=by omega
   obtain ⟨x,hx⟩:=QQ.mp j9
   obtain ⟨x',m8⟩:=QQ.mp aw
   obtain ⟨y,hy⟩:=QQ.mp hu1
   obtain ⟨y',al⟩:=QQ.mp ff
   have hxU:x∈U∩T₀:=hx▸Qs x
   have uu:x'∈V∩T₀:=m8▸Qs x'
   have hyU:y∈U∩T₁:=hy▸Qs y
   have uq:y'∈V∩T₁:=al▸Qs y'
   have t9:x≠x':=fun h↦
    Qa.mp tm (Qy.mp hxU).1 (h▸(Qy.mp uu).1)
   have t8:y≠y':=fun h↦
    Qa.mp tm (Qy.mp hyU).1 (h▸(Qy.mp uq).1)
   rw [hx,hy] at ms
   rw [m8,al] at mr
   simp only [QG,id_eq] at ms mr hs
   have p6:x-x'= -(y-y'):=by omega
   exact bp x (Qy.mp hxU).2 x' (Qy.mp uu).2 t9
    y (Qy.mp hyU).2 y' (Qy.mp uq).2 t8 (by rw [p6,abs_neg])
  ·by_cases hu2:(U∩T₁).card=0
   ·have ff:(V∩T₁).card=2:=by omega
    have j9:(U∩T₀).card=2:=by omega
    have aw:(V∩T₀).card=0:=by omega
    obtain ⟨x,x',t9,hx⟩:=Zx.mp j9
    obtain ⟨y,y',t8,hy⟩:=Zx.mp ff
    have n8:x∈T₀:=(Qy.mp (hx▸(by simp:x∈({x,x'}:Finset ℤ)))).2
    have ri:x'∈T₀:=(Qy.mp (hx▸(by simp:x'∈({x,x'}:Finset ℤ)))).2
    have t6:y∈T₁:=(Qy.mp (hy▸(by simp:y∈({y,y'}:Finset ℤ)))).2
    have rg:y'∈T₁:=(Qy.mp (hy▸(by simp:y'∈({y,y'}:Finset ℤ)))).2
    rw [hx,QD.mp hu2,Zb t9,sum_empty,ZB] at ms
    rw [hy,QD.mp aw,Zb t8,sum_empty,Z3] at mr
    simp only [id_eq] at ms mr hs
    exact a6 x n8 x' ri t9 y t6 y' rg t8 (by omega)
   ·have b80:(U∩T₁).card=2:=by omega
    have ff:(V∩T₁).card=0:=by omega
    have j9:(U∩T₀).card=0:=by omega
    have aw:(V∩T₀).card=2:=by omega
    obtain ⟨x,x',t9,hx⟩:=Zx.mp aw
    obtain ⟨y,y',t8,hy⟩:=Zx.mp b80
    have n8:x∈T₀:=(Qy.mp (hx▸(by simp:x∈({x,x'}:Finset ℤ)))).2
    have ri:x'∈T₀:=(Qy.mp (hx▸(by simp:x'∈({x,x'}:Finset ℤ)))).2
    have t6:y∈T₁:=(Qy.mp (hy▸(by simp:y∈({y,y'}:Finset ℤ)))).2
    have rg:y'∈T₁:=(Qy.mp (hy▸(by simp:y'∈({y,y'}:Finset ℤ)))).2
    rw [hy,QD.mp j9,Zb t8,sum_empty,Z3] at ms
    rw [hx,QD.mp ff,Zb t9,sum_empty,ZB] at mr
    simp only [id_eq] at ms mr hs
    exact a6 x n8 x' ri t9 y t6 y' rg t8 (by omega)
lemma zm {x y z u v:ℤ} (h1:x<y) (h2:y<z)
  (hu:u∈({x,y,z}:Finset ℤ)) (hv:v∈({x,y,z}:Finset ℤ)) (c6:u≠v):
  (|u-v| =y-x∨ |u-v| =z-y∨ |u-v| =z-x)∧
  (u+v=x+y∨u+v=x+z∨u+v=y+z):=by
 simp only [mem_insert,mem_singleton] at hu hv
 have f8: |x-y| =y-x:=by rw [Z1 (by omega)];ring
 have oh: |y-x| =y-x:=Zs (by omega)
 have gu: |x-z| =z-x:=by rw [Z1 (by omega)];ring
 have hzx: |z-x| =z-x:=Zs (by omega)
 have sj: |y-z| =z-y:=by rw [Z1 (by omega)];ring
 have hzy: |z-y| =z-y:=Zs (by omega)
 rcases hu with rfl| rfl| rfl<;>rcases hv with rfl| rfl| rfl<;>
  (try exact absurd rfl c6)<;>
  exact ⟨by omega,by omega⟩
lemma zH {x y u v:ℤ} (h1:x<y)
  (hu:u∈({x,y}:Finset ℤ)) (hv:v∈({x,y}:Finset ℤ)) (c6:u≠v):
  |u-v| =y-x∧u+v=x+y:=by
 simp only [mem_insert,mem_singleton] at hu hv
 have f8: |x-y| =y-x:=by rw [Z1 (by omega)];ring
 have oh: |y-x| =y-x:=Zs (by omega)
 rcases hu with rfl| rfl<;>rcases hv with rfl| rfl<;>
  (try exact absurd rfl c6)<;>
  exact ⟨by omega,by omega⟩
lemma zR {X₀ X₁:Finset ℤ} {q r:ℤ}
  (hq:0<q) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  {p₀ a b q₀ c d:ℤ} (ha:0<a) (b9:a<b) (hc:0<c) (d5:c<d)
  (j7:X₀={p₀,p₀+a,p₀+b,p₀+a+b})
  (j8:X₁={q₀,q₀+c,q₀+d,q₀+c+d})
  (rl:2*p₀+a+b<2*q₀+c+d∨
   (2*p₀+a+b=2*q₀+c+d∧a+b≤c+d)):
  ∃D⊆X₀∪X₁,D.card=5∧L D:=by
 have d4:Disjoint X₀ X₁:=(yQ hq h0 h1).1
 have finish (u₁ u₂ u₃ v₁ v₂:ℤ)
   (jd:u₁<u₂) (jb:u₂<u₃) (iz:v₁<v₂)
   (hU:({u₁,u₂,u₃}:Finset ℤ)⊆X₀) (hV:({v₁,v₂}:Finset ℤ)⊆X₁)
   (j4:u₂-u₁≠v₂-v₁) (t7:u₃-u₂≠v₂-v₁) (pj:u₃-u₁≠v₂-v₁)
   (an:u₁+u₂≠v₁+v₂) (fi:u₁+u₃≠v₁+v₂) (sr:u₂+u₃≠v₁+v₂):
   ∃D⊆X₀∪X₁,D.card=5∧L D:=by
  have jp:({u₁,u₂,u₃}:Finset ℤ).card=3:=by
   simp [show u₁≠u₂ by omega,show u₁≠u₃ by omega,show u₂≠u₃ by omega]
  have fr:({v₁,v₂}:Finset ℤ).card=2:=Ze (by omega)
  obtain ⟨fy,j3⟩:=zC hq
   (λ x hx↦h0 x (hU hx)) (λ y hy↦h1 y (hV hy)) (by omega) (by omega)
   (by
    intro x hx x' m8 t9 y hy y' al t8
    have ct:=(zm jd jb hx m8 t9).1
    have gh:=(zH iz hy al t8).1
    omega)
   (by
    intro x hx x' m8 t9 y hy y' al t8
    have ct:=(zm jd jb hx m8 t9).2
    have gh:=(zH iz hy al t8).2
    omega)
  refine ⟨{u₁,u₂,u₃}∪{v₁,v₂},Zv hU hV, ?_,j3⟩
  rw [Qk fy,jp,fr]
 have pn:({p₀,p₀+a,p₀+b}:Finset ℤ)⊆X₀:=by
  rw [j7];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have hTb:({p₀,p₀+a,p₀+a+b}:Finset ℤ)⊆X₀:=by
  rw [j7];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have a49:({q₀+c,q₀+c+d}:Finset ℤ)⊆X₁:=by
  rw [j8];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have rv:({q₀+d,q₀+c+d}:Finset ℤ)⊆X₁:=by
  rw [j8];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have c17:({q₀,q₀+c+d}:Finset ℤ)⊆X₁:=by
  rw [j8];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 by_cases hd:d≠a∧d≠b-a∧d≠b
 ·exact finish p₀ (p₀+a) (p₀+b) (q₀+c) (q₀+c+d) (by omega) (by omega) (by omega)
   pn a49 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases a8:c≠a∧c≠b-a∧c≠b
 ·exact finish p₀ (p₀+a) (p₀+b) (q₀+d) (q₀+c+d) (by omega) (by omega) (by omega)
   pn rv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases d87:c=a∧d=b
 ·have ax:2*p₀+a+b<2*q₀+c+d:=by
   rcases rl with h| ⟨p6,_⟩
   ·exact h
   ·exfalso
    have hpq:p₀=q₀:=by omega
    have hp:p₀∈X₀:=by rw [j7];simp
    have af:p₀∈X₁:=by rw [j8,hpq];simp
    exact Qa.mp d4 hp af
  exact finish p₀ (p₀+a) (p₀+b) q₀ (q₀+c+d) (by omega) (by omega) (by omega)
   pn c17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases d62:c=b-a∧d=b
 ·exact finish p₀ (p₀+a) (p₀+a+b) (q₀+d) (q₀+c+d) (by omega) (by omega) (by omega)
   hTb rv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases d63:c=a∧d=b-a
 ·exact finish p₀ (p₀+a) (p₀+a+b) (q₀+c) (q₀+c+d) (by omega) (by omega) (by omega)
   hTb a49 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 ·have mo:c=b-a∧d=a:=by omega
  exact finish p₀ (p₀+a) (p₀+a+b) (q₀+d) (q₀+c+d) (by omega) (by omega) (by omega)
   hTb rv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma yO {X:Finset ℤ} (hX:8≤X.card):
  ∃D⊆X,D.card=5∧L D:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,ck,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=X.card:=by rw [←Qk d4,f5]
 by_cases h5:5≤X₀.card
 ·obtain ⟨F,hF,r6,u5⟩:=zn h5
  obtain ⟨a,ha⟩:=o9
  obtain ⟨r5,j3⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a ha) u5
  exact ⟨insert a F,Qe (j8 ha) (hF.trans j7),
   by rw [card_insert_of_notMem r5,r6],j3⟩
 ·have s8:X₀.card=4:=by omega
  have bi:X₁.card=4:=by omega
  by_cases iq:L X₀
  ·obtain ⟨a,ha⟩:=o9
   obtain ⟨r5,j3⟩:=aff_insert_of_split hq h0 (h1 a ha) iq
   exact ⟨insert a X₀,Qe (j8 ha) j7,
    by rw [card_insert_of_notMem r5,s8],j3⟩
  by_cases bc:L X₁
  ·obtain ⟨a,ha⟩:=ck
   have gq: ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
   obtain ⟨r5,j3⟩:=aff_insert_of_split hq h1 (gq a ha) bc
   exact ⟨insert a X₁,Qe (j7 ha) j8,
    by rw [card_insert_of_notMem r5,bi],j3⟩
  ·obtain ⟨p₀,p₁,p₂,p₃,bu,bn,dl,u9⟩:=zx s8
   obtain ⟨q₀,q₁,q₂,q₃,hq1,cs,hq3,a09⟩:=zx bi
   have b93:p₀+p₃=p₁+p₂:=by
    by_contra c6
    exact iq (u9▸(zw bu bn dl).mpr c6)
   have d73:q₀+q₃=q₁+q₂:=by
    by_contra c6
    exact bc (a09▸(zw hq1 cs hq3).mpr c6)
   let a:=p₁-p₀
   let b:=p₂-p₀
   let c:=q₁-q₀
   let d:=q₂-q₀
   have sw:X₀={p₀,p₀+a,p₀+b,p₀+a+b}:=by
    have h1:p₁=p₀+a:=by omega
    have h2:p₂=p₀+b:=by omega
    have h3:p₃=p₀+a+b:=by omega
    rw [u9,h1,h2,h3]
   have ss:X₁={q₀,q₀+c,q₀+d,q₀+c+d}:=by
    have h1:q₁=q₀+c:=by omega
    have h2:q₂=q₀+d:=by omega
    have h3:q₃=q₀+c+d:=by omega
    rw [a09,h1,h2,h3]
   by_cases rl:2*p₀+a+b<2*q₀+c+d∨
     (2*p₀+a+b=2*q₀+c+d∧a+b≤c+d)
   ·obtain ⟨D,hD,g9,r8⟩:=zR hq h0 h1
     (by omega) (by omega) (by omega) (by omega) sw ss rl
    exact ⟨D,hD.trans (by rw [f5]),g9,r8⟩
   ·have gq: ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
     (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
    have a92:2*q₀+c+d<2*p₀+a+b∨
      (2*q₀+c+d=2*p₀+a+b∧c+d≤a+b):=by omega
    obtain ⟨D,hD,g9,r8⟩:=zR hq h1 gq
     (by omega) (by omega) (by omega) (by omega) ss sw a92
    exact ⟨D,hD.trans (by rw [QI,f5]),g9,r8⟩
lemma wv (x s t:ℤ):
  ({x-(s+t),x-s,x+s,x+(s+t)}:Finset ℤ)∪{x-t,x,x+t}=
   {x,x-s,x+s,x-t,x+t,x-(s+t),x+(s+t)}:=by
 ext z
 simp only [mem_union,mem_insert,mem_singleton]
 constructor
 ·rintro ((h| h| h| h)| (h| h| h))<;>simp only [h,true_or,or_true]
 ·rintro (h| h| h| h| h| h| h)<;>simp only [h,true_or,or_true]
lemma wu (x s t:ℤ):
  ({x-(t+s),x-s,x+s,x+(t+s)}:Finset ℤ)∪{x-t,x,x+t}=
   {x,x-t,x+t,x-s,x+s,x-(t+s),x+(t+s)}:=by
 ext z
 simp only [mem_union,mem_insert,mem_singleton]
 constructor
 ·rintro ((h| h| h| h)| (h| h| h))<;>simp only [h,true_or,or_true]
 ·rintro (h| h| h| h| h| h| h)<;>simp only [h,true_or,or_true]
lemma wt (x s t:ℤ):
  ({x-t,x-s,x+s,x+t}:Finset ℤ)∪{x-(s+t),x,x+(s+t)}=
   {x,x-s,x+s,x-t,x+t,x-(s+t),x+(s+t)}:=by
 ext z
 simp only [mem_union,mem_insert,mem_singleton]
 constructor
 ·rintro ((h| h| h| h)| (h| h| h))<;>simp only [h,true_or,or_true]
 ·rintro (h| h| h| h| h| h| h)<;>simp only [h,true_or,or_true]
lemma yu {X X₀ X₁:Finset ℤ} {q r u v u₁ u₂ u₃:ℤ} (hq:0<q)
  (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  (f5:X₀∪X₁=X) (m6: ∀F⊆X,F.card=5→ ¬L F)
  (i9:u<v) (hu:u∈X₁) (hv:v∈X₁) (b6:u₁<u₂) (b8:u₂<u₃)
  (hU:({u₁,u₂,u₃}:Finset ℤ)⊆X₀):
  (v-u=u₂-u₁∨v-u=u₃-u₂∨v-u=u₃-u₁)∨
   (u+v=u₁+u₂∨u+v=u₁+u₃∨u+v=u₂+u₃):=by
 by_contra sx
 simp only [ZI] at sx
 obtain ⟨⟨j4,t7,pj⟩,an,fi,sr⟩:=sx
 have jp:({u₁,u₂,u₃}:Finset ℤ).card=3:=by
  rw [card_insert_of_notMem,Ze (Q1 b8)]
  simp only [mem_insert,mem_singleton,ZI]
  exact ⟨Q1 b6,Q1 (b6.trans b8)⟩
 have fr:({u,v}:Finset ℤ).card=2:=Ze (Q1 i9)
 have hV:({u,v}:Finset ℤ)⊆X₁:=Qe hu (QC.mpr hv)
 obtain ⟨fy,j3⟩:=zC hq
  (λ x hx↦h0 x (hU hx)) (λ y hy↦h1 y (hV hy)) (by rw [jp]) (by rw [fr];omega)
  (by
   intro x hx x' m8 t9 y hy y' al t8 p6
   have ct:=(zm b6 b8 hx m8 t9).1
   have gh:=(zH i9 hy al t8).1
   rw [p6,gh] at ct
   rcases ct with h| h| h
   ·exact j4 h
   ·exact t7 h
   ·exact pj h)
  (by
   intro x hx x' m8 t9 y hy y' al t8 p6
   have ct:=(zm b6 b8 hx m8 t9).2
   have gh:=(zH i9 hy al t8).2
   rw [p6,gh] at ct
   rcases ct with h| h| h
   ·exact an h
   ·exact fi h
   ·exact sr h)
 exact m6 ({u₁,u₂,u₃}∪{u,v}) ((Zv hU hV).trans (by rw [f5]))
  (by rw [Qk fy,jp,fr]) j3
lemma wk {u v p₀ p₁ p₂ p₃ a b:ℤ} (ha:0<a) (b9:a<b)
  (bu:p₁=p₀+a) (bn:p₂=p₀+b) (dl:p₃=p₀+a+b)
  (hs:u+v≠2*p₀+a+b) (ic:v-u≠a) (cv:v-u≠b)
  (c1:(v-u=p₁-p₀∨v-u=p₂-p₁∨v-u=p₂-p₀)∨
   (u+v=p₀+p₁∨u+v=p₀+p₂∨u+v=p₁+p₂))
  (c2:(v-u=p₂-p₁∨v-u=p₃-p₂∨v-u=p₃-p₁)∨
   (u+v=p₁+p₂∨u+v=p₁+p₃∨u+v=p₂+p₃))
  (c3:(v-u=p₁-p₀∨v-u=p₃-p₁∨v-u=p₃-p₀)∨
   (u+v=p₀+p₁∨u+v=p₀+p₃∨u+v=p₁+p₃))
  (c4:(v-u=p₂-p₀∨v-u=p₃-p₂∨v-u=p₃-p₀)∨
   (u+v=p₀+p₂∨u+v=p₀+p₃∨u+v=p₂+p₃)):False:=by
 subst bu bn dl
 by_cases hD:v-u=b-a
 ·clear c1 c2
  rcases c3 with (h| h| h)| (h| h| h)
  ·exact ic (by linarith)
  ·exact cv (by linarith)
  ·linarith
  ·rcases c4 with (h'| h'| h')| (h'| h'| h')
   ·exact cv (by linarith)
   ·exact ic (by linarith)
   ·linarith
   ·linarith
   ·exact hs (by linarith)
   ·linarith
  ·exact hs (by linarith)
  ·rcases c4 with (h'| h'| h')| (h'| h'| h')
   ·exact cv (by linarith)
   ·exact ic (by linarith)
   ·linarith
   ·linarith
   ·exact hs (by linarith)
   ·linarith
 ·clear c3 c4
  rcases c1 with (h| h| h)| (h| h| h)
  ·exact ic (by linarith)
  ·exact hD (by linarith)
  ·exact cv (by linarith)
  ·rcases c2 with (h'| h'| h')| (h'| h'| h')
   ·exact hD (by linarith)
   ·exact ic (by linarith)
   ·exact cv (by linarith)
   ·exact hs (by linarith)
   ·linarith
   ·linarith
  ·rcases c2 with (h'| h'| h')| (h'| h'| h')
   ·exact hD (by linarith)
   ·exact ic (by linarith)
   ·exact cv (by linarith)
   ·exact hs (by linarith)
   ·linarith
   ·linarith
  ·exact hs (by linarith)
lemma vd {y₀ y₁ y₂ a b S:ℤ} (t6:y₀<y₁) (av:y₁<y₂) (ha:0<a) (b9:a<b)
  (ae:y₀+y₁=S∨y₁-y₀=a∨y₁-y₀=b)
  (b6:y₁+y₂=S∨y₂-y₁=a∨y₂-y₁=b)
  (gp:y₀+y₂=S∨y₂-y₀=a∨y₂-y₀=b):
  (y₁-y₀=a∧y₂-y₁=a∧y₀+y₂=S)∨(y₁-y₀=b∧y₂-y₁=b∧y₀+y₂=S)∨
   (y₁-y₀=a∧y₂-y₁=a∧y₂-y₀=b)∨(y₀+y₁=S∧y₁-y₀=b-a)∨
   (y₁+y₂=S∧y₂-y₁=b-a)∨(y₀+y₂=S∧y₂-y₀=a+b):=by
 rcases gp with gp| gp| gp
 ·rcases ae with ae| ae| ae
  ·exfalso;linarith
  ·rcases b6 with b6| b6| b6
   ·exfalso;linarith
   ·exact Or.inl ⟨ae,b6,gp⟩
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨gp,by linarith⟩))))
  ·rcases b6 with b6| b6| b6
   ·exfalso;linarith
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨gp,by linarith⟩))))
   ·exact Or.inr (Or.inl ⟨ae,b6,gp⟩)
 ·exfalso
  rcases ae with ae| ae| ae<;>rcases b6 with b6| b6| b6<;>linarith
 ·rcases ae with ae| ae| ae
  ·rcases b6 with b6| b6| b6
   ·exfalso;linarith
   ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ae,by linarith⟩)))
   ·exfalso;linarith
  ·rcases b6 with b6| b6| b6
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b6,by linarith⟩))))
   ·exact Or.inr (Or.inr (Or.inl ⟨ae,b6,gp⟩))
   ·exfalso;linarith
  ·exfalso;linarith
lemma wa {X X₀ X₁:Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b:ℤ}
  (f5:X₀∪X₁=X) (u9:X₀={p₀,p₁,p₂,p₃}) (aj:X₁={y₀,y₁,y₂})
  (ha:0<a) (b9:a<b) (bt:p₁=p₀+a) (ej:p₂=p₀+b)
  (bs:p₃=p₀+a+b) (eo:y₀≠p₁)
  (j4:y₁-y₀=a) (t7:y₂-y₁=a) (a6:y₀+y₂=2*p₀+a+b):
  ∃x a' b':ℤ,0<a'∧a'<b'∧
   X={x,x-a',x+a',x-b',x+b',x-(a'+b'),x+(a'+b')}:=by
 have sg:2*y₁=2*p₀+a+b:=by linear_combination a6+j4-t7
 obtain ⟨u,j9⟩: ∃u,y₁=p₀+a+u:=⟨y₁-p₀-a,by ring⟩
 have hu:2*u=b-a:=by linear_combination sg-2*j9
 have a00:0<u:=by linarith
 have a89:u≠a:=fun p6↦eo (by linear_combination-j4+j9-bt+p6)
 have ep1:p₁=y₁-u:=by linear_combination bt-j9
 have ep2:p₂=y₁+u:=by linear_combination ej-j9-hu
 have ey0:y₀=y₁-a:=by linear_combination-j4
 have ey2:y₂=y₁+a:=by linear_combination t7
 rcases QO a89 with uz| uz
 ·refine ⟨y₁,u,a,a00,uz, ?_⟩
  have ep0:p₀=y₁-(u+a):=by linear_combination-j9
  have ep3:p₃=y₁+(u+a):=by linear_combination bs-j9-hu
  rw [←f5,u9,aj,ep0,ep1,ep2,ep3,ey0,ey2]
  exact wv y₁ u a
 ·refine ⟨y₁,a,u,ha,uz, ?_⟩
  have ep0:p₀=y₁-(a+u):=by linear_combination-j9
  have ep3:p₃=y₁+(a+u):=by linear_combination bs-j9-hu
  rw [←f5,u9,aj,ep0,ep1,ep2,ep3,ey0,ey2]
  exact wu y₁ u a
lemma ve {X X₀ X₁:Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b:ℤ}
  (f5:X₀∪X₁=X) (u9:X₀={p₀,p₁,p₂,p₃}) (aj:X₁={y₀,y₁,y₂})
  (ha:0<a) (b9:a<b) (bt:p₁=p₀+a) (ej:p₂=p₀+b)
  (bs:p₃=p₀+a+b)
  (j4:y₁-y₀=b) (t7:y₂-y₁=b) (a6:y₀+y₂=2*p₀+a+b):
  ∃x a' b':ℤ,0<a'∧a'<b'∧
   X={x,x-a',x+a',x-b',x+b',x-(a'+b'),x+(a'+b')}:=by
 have sg:2*y₁=2*p₀+a+b:=by linear_combination a6+j4-t7
 obtain ⟨v,aw⟩: ∃v,y₁=p₀+v:=⟨y₁-p₀,by ring⟩
 obtain ⟨u,j9⟩: ∃u,v=a+u:=⟨v-a,by ring⟩
 have hv:2*v=a+b:=by linear_combination sg-2*aw
 have hu:2*u=b-a:=by linear_combination hv-2*j9
 refine ⟨y₁,u,v,by linarith,by linarith, ?_⟩
 have ep0:p₀=y₁-v:=by linear_combination-aw
 have ep1:p₁=y₁-u:=by linear_combination bt-aw-j9
 have ep2:p₂=y₁+u:=by linear_combination ej-aw-hv+j9
 have ep3:p₃=y₁+v:=by linear_combination bs-aw-hv
 have ey0:y₀=y₁-(u+v):=by linear_combination-j4+hv-j9
 have ey2:y₂=y₁+(u+v):=by linear_combination t7-hv+j9
 rw [←f5,u9,aj,ep0,ep1,ep2,ep3,ey0,ey2]
 exact wt y₁ u v
lemma vZ {X X₀ X₁:Finset ℤ} {q r p₀ p₁ p₃ y₀ y₁ y₂ a b:ℤ} (hq:0<q)
  (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  (f5:X₀∪X₁=X) (m6: ∀F⊆X,F.card=5→ ¬L F)
  (aj:X₁={y₀,y₁,y₂}) (t6:y₀<y₁) (av:y₁<y₂) (bi:X₁.card=3)
  (gz:p₀∈X₀) (fl:p₃∈X₀) (ha:0<a) (b9:a<b)
  (bt:p₁=p₀+a) (bs:p₃=p₀+a+b) (nu:y₀≠p₀) (eo:y₀≠p₁)
  (e1:y₁-y₀=a) (e2:y₂-y₁=a) (e3:y₂-y₀=b):
  y₀+y₂=2*p₀+a+b:=by
 by_contra c6
 have gq: ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
  (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
 have hV:({p₀,p₃}:Finset ℤ)⊆X₀:=Qe gz (QC.mpr fl)
 have rk:p₀<p₃:=by linarith
 have fr:({p₀,p₃}:Finset ℤ).card=2:=Ze (Q1 rk)
 obtain ⟨fy,j3⟩:=zC hq
  h1 (λ x hx↦gq x (hV hx)) (by rw [bi]) (by rw [fr];omega)
  (by
   intro x hx x' m8 t9 y hy y' al t8 p6
   rw [aj] at hx m8
   have ct:=(zm t6 av hx m8 t9).1
   have gh:=(zH rk hy al t8).1
   rw [p6,gh] at ct
   rcases ct with h| h| h<;>linarith)
  (by
   intro x hx x' m8 t9 y hy y' al t8 p6
   rw [aj] at hx m8
   have ct:=(zm t6 av hx m8 t9).2
   have gh:=(zH rk hy al t8).2
   rw [p6,gh] at ct
   rcases ct with h| h| h
   ·exact eo (by linarith)
   ·exact c6 (by linarith)
   ·exact nu (by linarith))
 exact m6 (X₁∪{p₀,p₃})
  ((Zv (Subset.refl X₁) hV).trans (by rw [QI,f5]))
  (by rw [Qk fy,bi,fr]) j3
lemma yj {X:Finset ℤ} (hXc:X.card=7)
  (m6: ∀F⊆X,F.card=5→ ¬L F):
  ∃x a b:ℤ,0<a∧a<b∧
   X={x,x-a,x+a,x-b,x+b,x-(a+b),x+(a+b)}:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,_,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=7:=by rw [←Qk d4,f5,hXc]
 have d61: ¬(5≤X₀.card):=by
  intro h5
  obtain ⟨F,hF,r6,u5⟩:=zn h5
  obtain ⟨a,ha⟩:=o9
  obtain ⟨r5,j3⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a ha) u5
  exact m6 (insert a F) (Qe (j8 ha) (hF.trans j7))
   (by rw [card_insert_of_notMem r5,r6]) j3
 have s8:X₀.card=4:=by omega
 have bi:X₁.card=3:=by omega
 have iq: ¬L X₀:=by
  intro j3
  obtain ⟨a,ha⟩:=o9
  obtain ⟨r5,a99⟩:=aff_insert_of_split hq h0 (h1 a ha) j3
  exact m6 (insert a X₀) (Qe (j8 ha) j7)
   (by rw [card_insert_of_notMem r5,s8]) a99
 obtain ⟨p₀,p₁,p₂,p₃,bu,bn,dl,u9⟩:=zx s8
 obtain ⟨y₀,y₁,y₂,t6,av,aj⟩:=zS bi
 have b93:p₀+p₃=p₁+p₂:=by
  by_contra c6
  exact iq (u9▸(zw bu bn dl).mpr c6)
 let a:=p₁-p₀
 let b:=p₂-p₀
 have ha:0<a:=by omega
 have b9:a<b:=by omega
 have bt:p₁=p₀+a:=by omega
 have ej:p₂=p₀+b:=by omega
 have bs:p₃=p₀+a+b:=by omega
 have gz:p₀∈X₀:=by rw [u9];exact Qn _ _
 have hm1:p₁∈X₀:=by rw [u9];exact Qg (Qn _ _)
 have ox:p₂∈X₀:=by
  rw [u9];exact Qg (Qg (Qn _ _))
 have fl:p₃∈X₀:=by
  rw [u9]
  exact Qg (Qg (Qg (Qs _)))
 have ei: ∀u v:ℤ,u<v→u∈X₁→v∈X₁→
   u+v=2*p₀+a+b∨v-u=a∨v-u=b:=by
  intro u v i9 hu hv
  by_contra c9
  simp only [ZI] at c9
  obtain ⟨hs,ic,cv⟩:=c9
  exact wk ha b9 bt ej bs hs ic cv
   (yu hq h0 h1 f5 m6 i9 hu hv bu bn
    (Qe gz (Qe hm1 (QC.mpr ox))))
   (yu hq h0 h1 f5 m6 i9 hu hv bn dl
    (Qe hm1 (Qe ox (QC.mpr fl))))
   (yu hq h0 h1 f5 m6 i9 hu hv bu (bn.trans dl)
    (Qe gz (Qe hm1 (QC.mpr fl))))
   (yu hq h0 h1 f5 m6 i9 hu hv (bu.trans bn) dl
    (Qe gz (Qe ox (QC.mpr fl))))
 have rf:y₀∈X₁:=by rw [aj];exact Qn _ _
 have re:y₁∈X₁:=by rw [aj];exact Qg (Qn _ _)
 have up:y₂∈X₁:=by
  rw [aj];exact Qg (Qg (Qs _))
 have mj: ∀y∈X₁,y≠p₀∧y≠p₁∧y≠p₂∧y≠p₃:=by
  intro y hy
  have hn:y∉X₀:=fun hm↦Qa.mp d4 hm hy
  rw [u9] at hn
  simp only [mem_insert,mem_singleton,ZI] at hn
  exact hn
 obtain ⟨nu,eo,-,-⟩:=mj y₀ rf
 obtain ⟨-,b98,-,-⟩:=mj y₁ re
 rcases vd t6 av ha b9 (ei y₀ y₁ t6 rf re)
   (ei y₁ y₂ av re up) (ei y₀ y₂ (t6.trans av) rf up) with
  ⟨e1,e2,e3⟩| ⟨e1,e2,e3⟩| ⟨e1,e2,e3⟩| ⟨e1,e2⟩| ⟨e1,e2⟩| ⟨e1,e2⟩
 ·exact wa f5 u9 aj ha b9 bt ej bs eo e1 e2 e3
 ·exact ve f5 u9 aj ha b9 bt ej bs e1 e2 e3
 ·exact wa f5 u9 aj ha b9 bt ej bs eo e1 e2
   (vZ hq h0 h1 f5 m6 aj t6 av bi gz fl ha b9 bt bs nu eo
    e1 e2 e3)
 ·exact absurd (by linarith:y₀=p₁) eo
 ·exact absurd (by linarith:y₁=p₁) b98
 ·exact absurd (by linarith:y₀=p₀) nu
lemma y7 {X₀ X₁:Finset ℤ} {q r:ℤ}
  (hq:0<q) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  {x a b y c d:ℤ} (ha:0<a) (b9:a<b) (hc:0<c) (d5:c<d)
  (j7:X₀={x,x-a,x+a,x-b,x+b,x-(a+b),x+(a+b)})
  (j8:X₁={y,y-c,y+c,y-d,y+d,y-(c+d),y+(c+d)})
  (g6:a+b≤c+d) (f8:x<y):
  ∃D⊆X₀∪X₁,D.card=6∧L D:=by
 have finish (u₁ u₂ u₃ v₁ v₂ v₃:ℤ)
   (jd:u₁<u₂) (jb:u₂<u₃) (iz:v₁<v₂) (uy:v₂<v₃)
   (hU:({u₁,u₂,u₃}:Finset ℤ)⊆X₀) (hV:({v₁,v₂,v₃}:Finset ℤ)⊆X₁)
   (bp: ∀du dv:ℤ,
    (du=u₂-u₁∨du=u₃-u₂∨du=u₃-u₁)→
    (dv=v₂-v₁∨dv=v₃-v₂∨dv=v₃-v₁)→du≠dv)
   (a6: ∀su sv:ℤ,
    (su=u₁+u₂∨su=u₁+u₃∨su=u₂+u₃)→
    (sv=v₁+v₂∨sv=v₁+v₃∨sv=v₂+v₃)→su≠sv):
   ∃D⊆X₀∪X₁,D.card=6∧L D:=by
  have jp:({u₁,u₂,u₃}:Finset ℤ).card=3:=by
   simp [show u₁≠u₂ by omega,show u₁≠u₃ by omega,show u₂≠u₃ by omega]
  have fr:({v₁,v₂,v₃}:Finset ℤ).card=3:=by
   simp [show v₁≠v₂ by omega,show v₁≠v₃ by omega,show v₂≠v₃ by omega]
  obtain ⟨fy,j3⟩:=zC hq
   (λ z hz↦h0 z (hU hz)) (λ z hz↦h1 z (hV hz)) (by omega) (by omega)
   (by
    intro z₁ um z₂ ul c6 w₁ uw w₂ uv dh
    exact bp _ _ (zm jd jb um ul c6).1
     (zm iz uy uw uv dh).1)
   (by
    intro z₁ um z₂ ul c6 w₁ uw w₂ uv dh
    exact a6 _ _ (zm jd jb um ul c6).2
     (zm iz uy uw uv dh).2)
  refine ⟨{u₁,u₂,u₃}∪{v₁,v₂,v₃},Zv hU hV, ?_,j3⟩
  rw [Qk fy,jp,fr]
 have fs:({y-(c+d),y,y+(c+d)}:Finset ℤ)⊆X₁:=by
  rw [j8];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
 have jq:({x-(a+b),x-b,x-a}:Finset ℤ)⊆X₀:=by
  rw [j7];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
 by_cases b94:2*y-(c+d)≠2*x-(a+b)
 ·by_cases p6:a+b=c+d
  ·exact finish (x-(a+b)) (x-b) (x-a) (y-(c+d)) y (y+(c+d))
    (by omega) (by omega) (by omega) (by omega) jq fs
    (λ _ _ h1 h2↦by omega) (λ _ _ h1 h2↦by omega)
  ·have ax:a+b<c+d:=by omega
   let s:=2*y-(c+d)
   have hU3:({x-b,x-a,x}:Finset ℤ)⊆X₀:=by
    rw [j7];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
   by_cases an:s≠2*x-(a+2*b)∧s≠2*x-(2*a+b)
   ·exact finish (x-(a+b)) (x-b) (x-a) (y-(c+d)) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) jq fs
     (λ _ _ h1 h2↦by omega) (λ _ _ h1 h2↦by omega)
   ·exact finish (x-b) (x-a) x (y-(c+d)) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) hU3 fs
     (λ _ _ h1 h2↦by omega) (λ _ _ h1 h2↦by omega)
 ·push Not at b94
  by_cases h2k:2*(y-x)≠a
  ·have hUa:({x-a,x,x+a}:Finset ℤ)⊆X₀:=by
    rw [j7];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
   exact finish (x-a) x (x+a) (y-(c+d)) y (y+(c+d))
    (by omega) (by omega) (by omega) (by omega) hUa fs
    (λ _ _ h1 h2↦by omega) (λ _ _ h1 h2↦by omega)
  ·push Not at h2k
   by_cases c06:b≠2*a
   ·have hUb:({x-b,x,x+b}:Finset ℤ)⊆X₀:=by
     rw [j7];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
    exact finish (x-b) x (x+b) (y-(c+d)) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) hUb fs
     (λ _ _ h1 h2↦by omega) (λ _ _ h1 h2↦by omega)
   ·push Not at c06
    have c18:({y-d,y,y+(c+d)}:Finset ℤ)⊆X₁:=by
     rw [j8];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
    exact finish (x-(a+b)) (x-b) (x-a) (y-d) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) jq c18
     (λ _ _ h1 h2↦by omega) (λ _ _ h1 h2↦by omega)
lemma yW {X₀ X₁:Finset ℤ} {q r:ℤ}
  (hq:0<q) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  {x a b y c d:ℤ} (ha:0<a) (b9:a<b) (hc:0<c) (d5:c<d)
  (j7:X₀={x,x-a,x+a,x-b,x+b,x-(a+b),x+(a+b)})
  (j8:X₁={y,y-c,y+c,y-d,y+d,y-(c+d),y+(c+d)}):
  ∃D⊆X₀∪X₁,D.card=6∧L D:=by
 have d4:Disjoint X₀ X₁:=(yQ hq h0 h1).1
 have ok:x≠y:=by
  intro h
  have hx:x∈X₀:=by rw [j7];simp
  have hy:x∈X₁:=by rw [j8,h];simp
  exact Qa.mp d4 hx hy
 have solve_ordered {A B:Finset ℤ} {r':ℤ}
   (hA: ∀z∈A,z≡r' [ZMOD 2*q]) (hB: ∀z∈B,z≡r'+q [ZMOD 2*q])
   {x' a' b' y' c' d':ℤ} (a9:0<a') (a41:a'<b') (a8:0<c') (a30:c'<d')
   (a80:A={x',x'-a',x'+a',x'-b',x'+b',x'-(a'+b'),x'+(a'+b')})
   (a79:B={y',y'-c',y'+c',y'-d',y'+d',y'-(c'+d'),y'+(c'+d')})
   (g6:a'+b'≤c'+d') (c6:x'≠y'):
   ∃D⊆A∪B,D.card=6∧L D:=by
  by_cases ax:x'<y'
  ·exact y7 hq hA hB a9 a41 a8 a30 a80 a79 g6 ax
  ·have hgt: -x'< -y':=by omega
   let A':=A.image Neg.neg
   let B':=B.image Neg.neg
   have hA': ∀z∈A',z≡ -r' [ZMOD 2*q]:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Qd.mp hz
    exact (hA w hw).neg
   have hB': ∀z∈B',z≡ -r'+q [ZMOD 2*q]:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Qd.mp hz
    exact (hB w hw).neg.trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
   have b11:A'={-x',-x'-a',-x'+a',-x'-b',-x'+b',
     -x'-(a'+b'),-x'+(a'+b')}:=by
    dsimp only [A'];rw [a80]
    ext z;simp only [Qd,mem_insert,mem_singleton]
    constructor
    ·rintro ⟨w,hw,rfl⟩
     rcases hw with rfl| rfl| rfl| rfl| rfl| rfl| rfl
     ·exact Or.inl rfl
     ·exact Or.inr (Or.inr (Or.inl (by ring)))
     ·exact Or.inr (Or.inl (by ring))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
    ·intro hz
     rcases hz with rfl| rfl| rfl| rfl| rfl| rfl| rfl
     ·exact ⟨x',Or.inl rfl,by ring⟩
     ·exact ⟨x'+a',Or.inr (Or.inr (Or.inl rfl)),by ring⟩
     ·exact ⟨x'-a',Or.inr (Or.inl rfl),by ring⟩
     ·exact ⟨x'+b',Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),by ring⟩
     ·exact ⟨x'-b',Or.inr (Or.inr (Or.inr (Or.inl rfl))),by ring⟩
     ·exact ⟨x'+(a'+b'),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
       by ring⟩
     ·exact ⟨x'-(a'+b'),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
       by ring⟩
   have b09:B'={-y',-y'-c',-y'+c',-y'-d',-y'+d',
     -y'-(c'+d'),-y'+(c'+d')}:=by
    dsimp only [B'];rw [a79]
    ext z;simp only [Qd,mem_insert,mem_singleton]
    constructor
    ·rintro ⟨w,hw,rfl⟩
     rcases hw with rfl| rfl| rfl| rfl| rfl| rfl| rfl
     ·exact Or.inl rfl
     ·exact Or.inr (Or.inr (Or.inl (by ring)))
     ·exact Or.inr (Or.inl (by ring))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
    ·intro hz
     rcases hz with rfl| rfl| rfl| rfl| rfl| rfl| rfl
     ·exact ⟨y',Or.inl rfl,by ring⟩
     ·exact ⟨y'+c',Or.inr (Or.inr (Or.inl rfl)),by ring⟩
     ·exact ⟨y'-c',Or.inr (Or.inl rfl),by ring⟩
     ·exact ⟨y'+d',Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),by ring⟩
     ·exact ⟨y'-d',Or.inr (Or.inr (Or.inr (Or.inl rfl))),by ring⟩
     ·exact ⟨y'+(c'+d'),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
       by ring⟩
     ·exact ⟨y'-(c'+d'),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
       by ring⟩
   obtain ⟨D',df,c28,c29⟩:=
    y7 hq hA' hB' a9 a41 a8 a30 b11 b09 g6 hgt
   refine ⟨D'.image Neg.neg, ?_, ?_,qL c29⟩
   ·intro z hz
    obtain ⟨w,hw,rfl⟩:=Qd.mp hz
    rcases Zf.mp (df hw) with hwA| hwB
    ·obtain ⟨u,hu,rfl⟩:=Qd.mp hwA
     simpa using Qj B hu
    ·obtain ⟨u,hu,rfl⟩:=Qd.mp hwB
     simpa using Qh A hu
   ·rw [Qf _ QF,c28]
 by_cases g6:a+b≤c+d
 ·exact solve_ordered h0 h1 ha b9 hc d5 j7 j8 g6 ok
 ·have gq: ∀z∈X₀,z≡(r+q)+q [ZMOD 2*q]:=fun z hz↦
   (h0 z hz).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
  obtain ⟨D,hD,g9,r8⟩:=
   solve_ordered h1 gq hc d5 ha b9 j8 j7 (by omega) ok.symm
  exact ⟨D,by rwa [QI] at hD,g9,r8⟩
lemma yU {X:Finset ℤ} (hX:14≤X.card):
  ∃D⊆X,D.card=6∧L D:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,ck,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=X.card:=by rw [←Qk d4,f5]
 by_cases h8:8≤X₀.card
 ·obtain ⟨F,hF,r6,u5⟩:=yO h8
  obtain ⟨a,ha⟩:=o9
  obtain ⟨r5,j3⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a ha) u5
  exact ⟨insert a F,Qe (j8 ha) (hF.trans j7),
   by rw [card_insert_of_notMem r5,r6],j3⟩
 ·have s8:X₀.card=7:=by omega
  have bi:X₁.card=7:=by omega
  by_cases h50: ∃F⊆X₀,F.card=5∧L F
  ·obtain ⟨F,hF,r6,u5⟩:=h50
   obtain ⟨a,ha⟩:=o9
   obtain ⟨r5,j3⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a ha) u5
   exact ⟨insert a F,Qe (j8 ha) (hF.trans j7),
    by rw [card_insert_of_notMem r5,r6],j3⟩
  by_cases h51: ∃F⊆X₁,F.card=5∧L F
  ·obtain ⟨F,hF,r6,u5⟩:=h51
   obtain ⟨a,ha⟩:=ck
   have gq: ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
   obtain ⟨r5,j3⟩:=aff_insert_of_split hq (λ x hx↦h1 x (hF hx)) (gq a ha) u5
   exact ⟨insert a F,Qe (j7 ha) (hF.trans j8),
    by rw [card_insert_of_notMem r5,r6],j3⟩
  ·push Not at h50 h51
   obtain ⟨x,a,b,ha,b9,b04⟩:=yj s8 h50
   obtain ⟨y,c,d,hc,d5,b03⟩:=yj bi h51
   obtain ⟨D,hD,g9,r8⟩:=
    yW hq h0 h1 ha b9 hc d5 b04 b03
   exact ⟨D,hD.trans (by rw [f5]),g9,r8⟩
lemma zy {X:Finset ℤ} (hX:5≤X.card):
  ∃D⊆X,∃E⊆X,D.card=4∧E.card=4∧L D∧L E∧D.sum id≠E.sum id:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,_,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=X.card:=by rw [←Qk d4,f5]
 by_cases h2:2≤X₁.card
 ·obtain ⟨F,hF,r6⟩:=Qz (show 3≤X₀.card by omega)
  obtain ⟨a₁,pl,a₂,pk,c6⟩:=Zw.mp (show 1<X₁.card by omega)
  have u5:=zA (by omega:F.card≤3)
  obtain ⟨bv,bc⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a₁ pl) u5
  obtain ⟨en,di⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a₂ pk) u5
  refine ⟨insert a₁ F,Qe (j8 pl) (hF.trans j7),
   insert a₂ F,Qe (j8 pk) (hF.trans j7),
   by rw [card_insert_of_notMem bv,r6],by rw [card_insert_of_notMem en,r6],
   bc,di, ?_⟩
  rw [Qm bv,Qm en]
  simp only [id_eq]
  omega
 ·obtain ⟨a,ha⟩:=o9
  obtain ⟨G,hG,d9⟩:=Qz (show 4≤X₀.card by omega)
  obtain ⟨x₁,iw,x₂,oj,c6⟩:=Zw.mp (show 1<G.card by omega)
  let F₁:=G.erase x₁
  let F₂:=G.erase x₂
  have sc:F₁.card=3:=by rw [QR iw,d9]
  have sb:F₂.card=3:=by rw [QR oj,d9]
  have pw:F₁⊆X₀:=(Zt _ _).trans hG
  have pt:F₂⊆X₀:=(Zt _ _).trans hG
  obtain ⟨bv,bc⟩:=aff_insert_of_split hq (λ x hx↦h0 x (pw hx)) (h1 a ha)
   (zA (by omega))
  obtain ⟨en,di⟩:=aff_insert_of_split hq (λ x hx↦h0 x (pt hx)) (h1 a ha)
   (zA (by omega))
  have an:=Zy G id iw
  have fi:=Zy G id oj
  refine ⟨insert a F₁,Qe (j8 ha) (pw.trans j7),
   insert a F₂,Qe (j8 ha) (pt.trans j7),
   by rw [card_insert_of_notMem bv,sc],by rw [card_insert_of_notMem en,sb],
   bc,di, ?_⟩
  rw [Qm bv,Qm en]
  dsimp only [F₁,F₂]
  simp only [id_eq] at an fi⊢
  omega
lemma xA {X:Finset ℤ} (hX:9≤X.card):
  ∃D⊆X,∃E⊆X,D.card=5∧E.card=5∧L D∧L E∧D.sum id≠E.sum id:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,_,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=X.card:=by rw [←Qk d4,f5]
 by_cases h2:2≤X₁.card
 ·obtain ⟨F,hF,r6,u5⟩:=zn (show 5≤X₀.card by omega)
  obtain ⟨a₁,pl,a₂,pk,c6⟩:=Zw.mp (show 1<X₁.card by omega)
  obtain ⟨bv,bc⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a₁ pl) u5
  obtain ⟨en,di⟩:=aff_insert_of_split hq (λ x hx↦h0 x (hF hx)) (h1 a₂ pk) u5
  refine ⟨insert a₁ F,Qe (j8 pl) (hF.trans j7),
   insert a₂ F,Qe (j8 pk) (hF.trans j7),
   by rw [card_insert_of_notMem bv,r6],by rw [card_insert_of_notMem en,r6],
   bc,di, ?_⟩
  rw [Qm bv,Qm en]
  simp only [id_eq]
  omega
 ·obtain ⟨a,ha⟩:=o9
  obtain ⟨F₁,pw,F₂,pt,sc,sb,c24,c23,b08⟩:=
   zy (show 5≤X₀.card by omega)
  obtain ⟨bv,bc⟩:=aff_insert_of_split hq (λ x hx↦h0 x (pw hx)) (h1 a ha) c24
  obtain ⟨en,di⟩:=aff_insert_of_split hq (λ x hx↦h0 x (pt hx)) (h1 a ha) c23
  refine ⟨insert a F₁,Qe (j8 ha) (pw.trans j7),
   insert a F₂,Qe (j8 ha) (pt.trans j7),
   by rw [card_insert_of_notMem bv,sc],by rw [card_insert_of_notMem en,sb],
   bc,di, ?_⟩
  rw [Qm bv,Qm en]
  simp only [id_eq] at b08⊢
  omega
def I (G:Finset ℤ) (σ v:ℤ):Prop:=
 ∃T⊆G,∃S⊆G,Disjoint T S∧(T.card:ℤ)-S.card=σ∧v=T.sum id-S.sum id
lemma xK {σ v:ℤ}:I ∅ σ v↔σ=0∧v=0:=by
 constructor
 ·rintro ⟨T,hT,S,hS,-,hc,hv⟩
  rw [subset_empty.mp hT,subset_empty.mp hS] at hc hv
  simp at hc hv
  exact ⟨hc.symm,hv⟩
 ·rintro ⟨rfl,rfl⟩
  exact ⟨∅,empty_subset _, ∅,empty_subset _,disjoint_empty_left _,by simp,by simp⟩
lemma z7 {G:Finset ℤ} {a σ v:ℤ} (ha:a∉G):
  I (insert a G) σ v↔I G σ v∨I G (σ-1) (v-a)∨I G (σ+1) (v+a):=by
 constructor
 ·rintro ⟨T,hT,S,hS,hd,hc,hv⟩
  by_cases er:a∈T
  ·have bz:a∉S:=fun h=>Qa.mp hd er h
   have p8:T.erase a⊆G:=fun x hx=>by
    have:=hT (ZH hx)
    rcases Qp.mp this with rfl| h
    ·exact absurd hx (notMem_erase _ _)
    ·exact h
   have hS':S⊆G:=fun x hx=>by
    rcases Qp.mp (hS hx) with rfl| h
    ·exact absurd hx bz
    ·exact h
   refine Or.inr (Or.inl ⟨T.erase a,p8,S,hS',hd.mono_left (Zt _ _), ?_, ?_⟩)
   ·rw [QR er]
    have:=Q0.mpr ⟨a,er⟩
    push_cast [Nat.cast_sub (by omega:1≤T.card)]
    omega
   ·have:=Zy T id er
    simp only [id_eq] at this hv⊢
    linarith
  ·by_cases bz:a∈S
   ·have p8:T⊆G:=fun x hx=>by
     rcases Qp.mp (hT hx) with rfl| h
     ·exact absurd hx er
     ·exact h
    have hS':S.erase a⊆G:=fun x hx=>by
     have:=hS (ZH hx)
     rcases Qp.mp this with rfl| h
     ·exact absurd hx (notMem_erase _ _)
     ·exact h
    refine Or.inr (Or.inr ⟨T,p8,S.erase a,hS',hd.mono_right (Zt _ _), ?_, ?_⟩)
    ·rw [QR bz]
     have:=Q0.mpr ⟨a,bz⟩
     push_cast [Nat.cast_sub (by omega:1≤S.card)]
     omega
    ·have:=Zy S id bz
     simp only [id_eq] at this hv⊢
     linarith
   ·have p8:T⊆G:=fun x hx=>by
     rcases Qp.mp (hT hx) with rfl| h
     ·exact absurd hx er
     ·exact h
    have hS':S⊆G:=fun x hx=>by
     rcases Qp.mp (hS hx) with rfl| h
     ·exact absurd hx bz
     ·exact h
    exact Or.inl ⟨T,p8,S,hS',hd,hc,hv⟩
 ·rintro (⟨T,hT,S,hS,hd,hc,hv⟩| ⟨T,hT,S,hS,hd,hc,hv⟩| ⟨T,hT,S,hS,hd,hc,hv⟩)
  ·exact ⟨T,hT.trans (QN _ _),S,hS.trans (QN _ _),hd,hc,hv⟩
  ·have er:a∉T:=fun h=>ha (hT h)
   have bz:a∉S:=fun h=>ha (hS h)
   refine ⟨insert a T,QM _ hT,S,hS.trans (QN _ _), ?_, ?_, ?_⟩
   ·rw [disjoint_insert_left];exact ⟨bz,hd⟩
   ·rw [card_insert_of_notMem er];push_cast;omega
   ·rw [Qm er];simp only [id_eq] at hv⊢;linarith
  ·have er:a∉T:=fun h=>ha (hT h)
   have bz:a∉S:=fun h=>ha (hS h)
   refine ⟨T,hT.trans (QN _ _),insert a S,QM _ hS, ?_, ?_, ?_⟩
   ·rw [disjoint_insert_right];exact ⟨er,hd⟩
   ·rw [card_insert_of_notMem bz];push_cast;omega
   ·rw [Qm bz];simp only [id_eq] at hv⊢;linarith
lemma y4 {a σ v:ℤ}:
  I {a} σ v↔(σ=0∧v=0)∨(σ=1∧v=a)∨(σ= -1∧v= -a):=by
 rw [←insert_empty_eq a,z7 (notMem_empty a),xK,xK,xK]
 constructor
 ·rintro (h| ⟨h1,h2⟩| ⟨h1,h2⟩)
  ·exact Or.inl h
  ·exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  ·exact Or.inr (Or.inr ⟨by omega,by omega⟩)
 ·rintro (h| ⟨h1,h2⟩| ⟨h1,h2⟩)
  ·exact Or.inl h
  ·exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  ·exact Or.inr (Or.inr ⟨by omega,by omega⟩)
lemma zi {a b c d v:ℤ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (c7:b≠c)
  (i5:b≠d) (d5:c≠d) (h:I {a,b,c,d} 3 v):
  v=b+c+d∨v=a+c+d∨v=a+b+d∨v=a+b+c:=by
 simp only [z7 (show a∉({b,c,d}:Finset ℤ) by simp [b9,g8,i8]),
  z7 (show b∉({c,d}:Finset ℤ) by simp [c7,i5]),
  z7 (show c∉({d}:Finset ℤ) by simp [d5]),y4] at h
 omega
def zX (r q:ℤ) (x:ℤ):ℤ:=r+q*x
lemma zT {r q:ℤ} (hq:q≠0):Function.Injective (zX r q):=by
 intro x y h
 simp only [zX] at h
 exact mul_left_cancel₀ hq (by linarith)
lemma z4 {r q:ℤ} (hq:q≠0) (T:Finset ℤ):
  (T.image (zX r q)).card=T.card:=
 Qf _ (zT hq)
lemma zk {r q:ℤ} (hq:q≠0) (T:Finset ℤ):
  (T.image (zX r q)).sum id=T.card*r+q*T.sum id:=by
 rw [Zj (λ x _ y _ h↦ zT hq h)]
 simp only [zX,id_eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
lemma zt {r q:ℤ} {T G:Finset ℤ} (h:T⊆G.image (zX r q)):
  ∃T'⊆G,T=T'.image (zX r q):=by
 classical
 refine ⟨G.filter (λ x↦ zX r q x∈T),Qi _ _, ?_⟩
 ext y
 simp only [Qd,Qb]
 constructor
 ·intro hy
  obtain ⟨x,hx,rfl⟩:=Qd.mp (h hy)
  exact ⟨x,⟨hx,hy⟩,rfl⟩
 ·rintro ⟨x,⟨_,hx⟩,rfl⟩
  exact hx
lemma z9 {G:Finset ℤ} {r q σ v:ℤ} (hq:q≠0):
  I (G.image (zX r q)) σ v↔ ∃w,v=σ*r+q*w∧I G σ w:=by
 constructor
 ·rintro ⟨T,hT,S,hS,hd,hc,hv⟩
  obtain ⟨T',p8,rfl⟩:=zt hT
  obtain ⟨S',hS',rfl⟩:=zt hS
  rw [z4 hq,z4 hq] at hc
  rw [zk hq,zk hq] at hv
  refine ⟨T'.sum id-S'.sum id, ?_,T',p8,S',hS', ?_,hc,rfl⟩
  ·rw [←hc];linear_combination hv
  ·exact (Z7 (zT hq)).mp hd
 ·rintro ⟨w,rfl,T,hT,S,hS,hd,hc,hw⟩
  refine ⟨T.image (zX r q),Qt hT,S.image (zX r q),Qt hS,
   (Z7 (zT hq)).mpr hd, ?_, ?_⟩
  ·rw [z4 hq,z4 hq];exact hc
  ·rw [zk hq,zk hq,hw,←hc];ring
lemma zd {G:Finset ℤ} {r q:ℤ} (hq:q≠0):
  L (G.image (zX r q))↔L G:=by
 constructor
 ·intro h T hT S hS hd hc hs
  have:=h (T.image (zX r q)) (Qt hT) (S.image (zX r q))
   (Qt hS) ((Z7 (zT hq)).mpr hd)
   (by rw [z4 hq,z4 hq,hc])
   (by rw [zk hq,zk hq,hc,hs])
  exact image_injective (zT hq) this
 ·intro h T hT S hS hd hc hs
  obtain ⟨T',p8,rfl⟩:=zt hT
  obtain ⟨S',hS',rfl⟩:=zt hS
  rw [z4 hq,z4 hq] at hc
  rw [zk hq,zk hq,hc] at hs
  have jg:T'.sum id=S'.sum id:=mul_left_cancel₀ hq (by linarith)
  rw [h T' p8 S' hS' ((Z7 (zT hq)).mp hd) hc jg]
lemma xp {X₀ X₁:Finset ℤ} {q r:ℤ} (hq:0<q)
  (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀x∈X₁,x≡r+q [ZMOD 2*q]):
  ∃Z₀ Z₁:Finset ℤ,(∀z∈Z₀,z%2=0)∧(∀z∈Z₁,z%2=1)∧
   X₀=Z₀.image (zX r q)∧X₁=Z₁.image (zX r q):=by
 have key: ∀x:ℤ,q∣x-r→x=zX r q ((x-r)/q):=by
  intro x hx
  simp only [zX]
  rw [Qv hx];ring
 refine ⟨X₀.image (λ x↦ (x-r)/q),X₁.image (λ x↦ (x-r)/q), ?_, ?_, ?_, ?_⟩
 ·intro z hz
  obtain ⟨x,hx,rfl⟩:=Qd.mp hz
  obtain ⟨k,hk⟩:=(h0 x hx).symm.dvd
  have:x-r=q*(2*k):=by linarith
  rw [this,Q5 _ hq.ne']
  omega
 ·intro z hz
  obtain ⟨x,hx,rfl⟩:=Qd.mp hz
  obtain ⟨k,hk⟩:=(h1 x hx).symm.dvd
  have:x-r=q*(2*k+1):=by linarith
  rw [this,Q5 _ hq.ne']
  omega
 ·rw [image_image]
  ext x
  simp only [Qd,Function.comp]
  constructor
  ·intro hx
   obtain ⟨k,hk⟩:=(h0 x hx).symm.dvd
   exact ⟨x,hx,(key x ⟨2*k,by linarith⟩).symm⟩
  ·rintro ⟨y,hy,rfl⟩
   obtain ⟨k,hk⟩:=(h0 y hy).symm.dvd
   rw [←key y ⟨2*k,by linarith⟩];exact hy
 ·rw [image_image]
  ext x
  simp only [Qd,Function.comp]
  constructor
  ·intro hx
   obtain ⟨k,hk⟩:=(h1 x hx).symm.dvd
   exact ⟨x,hx,(key x ⟨2*k+1,by linarith⟩).symm⟩
  ·rintro ⟨y,hy,rfl⟩
   obtain ⟨k,hk⟩:=(h1 y hy).symm.dvd
   rw [←key y ⟨2*k+1,by linarith⟩];exact hy
lemma xm {Y X₀ X₁:Finset ℤ} {q r:ℤ} {k:ℕ} (hq:0<q) (j7:X₀⊆Y)
  (j8:X₁⊆Y) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀x∈X₁,x≡r+q [ZMOD 2*q])
  (c6:X₁.Nonempty) (hY: ∀F⊆Y,F.card=k+1→ ¬L F):
  ∀F⊆X₀,F.card=k→ ¬L F:=by
 intro F hF hc ha
 obtain ⟨y,hy⟩:=c6
 obtain ⟨hyF,a9⟩:=aff_insert_of_split hq (λ x hx↦ h0 x (hF hx)) (h1 y hy) ha
 exact hY (insert y F) (Qe (j8 hy) (hF.trans j7))
  (by rw [card_insert_of_notMem hyF,hc]) a9
lemma w9 {Y X₀ X₁:Finset ℤ} {q r:ℤ} {k:ℕ} (hq:0<q) (j7:X₀⊆Y)
  (j8:X₁⊆Y) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀x∈X₁,x≡r+q [ZMOD 2*q])
  (c6:X₀.Nonempty) (hY: ∀F⊆Y,F.card=k+1→ ¬L F):
  ∀F⊆X₁,F.card=k→ ¬L F:=by
 refine xm (X₁:=X₀) (r:=r+q) hq j8 j7 h1 (λ x hx↦ ?_) c6 hY
 exact (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
lemma ne_of_emod_ne {x y:ℤ} (h:x%2≠y%2):x≠y:=fun e=>h (by rw [e])
lemma yM {X:Finset ℤ} (h: ∀F⊆X,F.card=4→ ¬L F):X.card≤4:=by
 by_contra hc
 obtain ⟨D,hD,g9,r8⟩:=zn (by omega:5≤X.card)
 exact h D hD g9 r8
lemma xE {a b c y:ℤ} (b9:a≠b) (g8:a≠c) (c7:b≠c)
  (hpa:a%2=b%2) (hpb:b%2=c%2) (hy:y%2≠a%2):
  L ({a,b,c,y}:Finset ℤ):=by
 have hK:L ({a,b,c}:Finset ℤ):=zA (card_le_three)
 have jh: ∀x∈({a,b,c}:Finset ℤ),x≡a%2 [ZMOD 2*1]:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  simp only [Int.ModEq]
  rcases hx with rfl| rfl| rfl<;>omega
 have hya:y≡a%2+1 [ZMOD 2*1]:=by simp only [Int.ModEq];omega
 obtain ⟨_,h⟩:=aff_insert_of_split (by norm_num) jh hya hK
 have he:({a,b,c,y}:Finset ℤ)=insert y {a,b,c}:=by
  ext x;simp only [mem_insert,mem_singleton];tauto
 rw [he];exact h
lemma xS {a b c d t:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (h1:t=c+d∨t=b+d∨t=b+c)
  (h2:t=c+d∨t=a+d∨t=a+c) (h3:t=b+d∨t=a+d∨t=a+b)
  (h4:t=b+c∨t=a+c∨t=a+b):t=a+d:=by
 rcases h1 with h1| h1| h1<;>rcases h2 with h2| h2| h2<;>omega
lemma qM {a b c d y1 y2 w:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2)
  (F: ∀y,y=y1∨y=y2→I {2*b,2*c,2*d,2*y+1} 3 w∧
   I {2*a,2*c,2*d,2*y+1} 3 w∧I {2*a,2*b,2*d,2*y+1} 3 w∧
   I {2*a,2*b,2*c,2*y+1} 3 w):False:=by
 have key: ∀y,y=y1∨y=y2→
   (∀e,w=2*e→False)∧(∀e,w=2*e+1→e-y=a+d):=by
  intro y ah
  obtain ⟨f1,f2,f3,f4⟩:=F y ah
  have g1:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
  have g2:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
  have g3:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
  have g4:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
  clear f1 f2 f3 f4 F hy
  constructor
  ·intro e he
   subst he
   clear g3 g4
   omega
  ·intro e he
   subst he
   apply xS b9 c7 d5 i2<;>omega
 rcases Qr w with hw| hw
 ·exact (key y1 (Or.inl rfl)).1 (w/2) (by omega)
 ·have:=(key y1 (Or.inl rfl)).2 (w/2) (by omega)
  have:=(key y2 (Or.inr rfl)).2 (w/2) (by omega)
  omega
lemma ze {x y:ℤ} (h:x≠y):2*x≠2*y:=fun e↦h (by omega)
lemma zj {x y:ℤ} (h:x≠y):2*x+1≠2*y+1:=fun e↦h (by omega)
lemma zl (x y:ℤ):2*x≠2*y+1:=by omega
lemma zr (x y:ℤ):2*y+1≠2*x:=by omega
lemma vB (c t:ℤ) (h:2*c=2*t+3):False:=by omega
lemma vv {x1 x2 x3 y w c:ℤ} (hw:w=2*c)
  (h:w=2*x2+2*x3+(2*y+1)∨w=2*x1+2*x3+(2*y+1)∨
   w=2*x1+2*x2+(2*y+1)∨w=2*x1+2*x2+2*x3):
  c=x1+x2+x3:=by
 subst hw
 rcases h with h| h| h| h<;>omega
lemma xV {x1 x2 x3 y w c:ℤ} (hw:w=2*c+1)
  (h:w=2*x2+2*x3+(2*y+1)∨w=2*x1+2*x3+(2*y+1)∨
   w=2*x1+2*x2+(2*y+1)∨w=2*x1+2*x2+2*x3):
  c=x2+x3+y∨c=x1+x3+y∨c=x1+x2+y:=by
 subst hw
 rcases h with h| h| h| h
 ·exact Or.inl (by omega)
 ·exact Or.inr (Or.inl (by omega))
 ·exact Or.inr (Or.inr (by omega))
 ·exfalso;omega
lemma xJ {y1 y2 y3 x w c:ℤ} (hw:w=2*c)
  (h:w=2*y2+1+(2*y3+1)+2*x∨w=2*y1+1+(2*y3+1)+2*x∨
   w=2*y1+1+(2*y2+1)+2*x∨w=2*y1+1+(2*y2+1)+(2*y3+1)):
  c=y2+y3+1+x∨c=y1+y3+1+x∨c=y1+y2+1+x:=by
 subst hw
 rcases h with h| h| h| h
 ·exact Or.inl (by omega)
 ·exact Or.inr (Or.inl (by omega))
 ·exact Or.inr (Or.inr (by omega))
 ·exfalso;omega
lemma vM {y1 y2 y3 x w c:ℤ} (hw:w=2*c+1)
  (h:w=2*y2+1+(2*y3+1)+2*x∨w=2*y1+1+(2*y3+1)+2*x∨
   w=2*y1+1+(2*y2+1)+2*x∨w=2*y1+1+(2*y2+1)+(2*y3+1)):
  c=y1+y2+y3+1:=by
 subst hw
 rcases h with h| h| h| h<;>omega
lemma wC {x1 x2 x3 p1 p2 p3 c:ℤ} (b6:x1≠x2) (d6:x1≠x3) (b8:x2≠x3)
  (e1:c=p1+x1∨c=p2+x1∨c=p3+x1)
  (e2:c=p1+x2∨c=p2+x2∨c=p3+x2)
  (e3:c=p1+x3∨c=p2+x3∨c=p3+x3)
  (fc:c+c+c≠p1+p2+p3+(x1+x2+x3)):False:=by
 rcases e1 with h1| h1| h1<;>rcases e2 with h2| h2| h2
 ·exact b6 (by linear_combination h2-h1)
 ·rcases e3 with h3| h3| h3
  ·exact d6 (by linear_combination h3-h1)
  ·exact b8 (by linear_combination h3-h2)
  ·exact fc (by linear_combination h1+h2+h3)
 ·rcases e3 with h3| h3| h3
  ·exact d6 (by linear_combination h3-h1)
  ·exact fc (by linear_combination h1+h2+h3)
  ·exact b8 (by linear_combination h3-h2)
 ·rcases e3 with h3| h3| h3
  ·exact b8 (by linear_combination h3-h2)
  ·exact d6 (by linear_combination h3-h1)
  ·exact fc (by linear_combination h1+h2+h3)
 ·exact b6 (by linear_combination h2-h1)
 ·rcases e3 with h3| h3| h3
  ·exact fc (by linear_combination h1+h2+h3)
  ·exact d6 (by linear_combination h3-h1)
  ·exact b8 (by linear_combination h3-h2)
 ·rcases e3 with h3| h3| h3
  ·exact b8 (by linear_combination h3-h2)
  ·exact fc (by linear_combination h1+h2+h3)
  ·exact d6 (by linear_combination h3-h1)
 ·rcases e3 with h3| h3| h3
  ·exact fc (by linear_combination h1+h2+h3)
  ·exact b8 (by linear_combination h3-h2)
  ·exact d6 (by linear_combination h3-h1)
 ·exact b6 (by linear_combination h2-h1)
lemma qx {a1 a2 a3 b1 b2 b3 w:ℤ} (b6:a1≠a2) (d6:a1≠a3) (b8:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3)
  (F1:I {2*a1,2*a2,2*a3,2*b1+1} 3 w)
  (G1:I {2*b1+1,2*b2+1,2*b3+1,2*a1} 3 w)
  (G2:I {2*b1+1,2*b2+1,2*b3+1,2*a2} 3 w)
  (G3:I {2*b1+1,2*b2+1,2*b3+1,2*a3} 3 w)
  (F2:I {2*a1,2*a2,2*a3,2*b2+1} 3 w)
  (F3:I {2*a1,2*a2,2*a3,2*b3+1} 3 w):False:=by
 have k1:=zi (ze b6) (ze d6) (zl a1 b1)
  (ze b8) (zl a2 b1) (zl a3 b1) F1
 have k2:=zi (ze b6) (ze d6) (zl a1 b2)
  (ze b8) (zl a2 b2) (zl a3 b2) F2
 have k3:=zi (ze b6) (ze d6) (zl a1 b3)
  (ze b8) (zl a2 b3) (zl a3 b3) F3
 have e1:=zi (zj g12) (zj g13) (zr a1 b1)
  (zj g23) (zr a1 b2) (zr a1 b3) G1
 have e2:=zi (zj g12) (zj g13) (zr a2 b1)
  (zj g23) (zr a2 b2) (zr a2 b3) G2
 have e3:=zi (zj g12) (zj g13) (zr a3 b1)
  (zj g23) (zr a3 b2) (zr a3 b3) G3
 obtain ⟨c,hc| hc⟩:=Int.even_or_odd' w
 ·exact wC b6 d6 b8 (xJ hc e1) (xJ hc e2) (xJ hc e3)
   λ h↦vB c (b1+b2+b3) (by linear_combination h-vv hc k1)
 ·exact wC g12 g13 g23 (xV hc k1) (xV hc k2) (xV hc k3)
   λ h↦vB c (a1+a2+a3-2) (by linear_combination h-vM hc e1)
lemma zL {Y Z:Finset ℤ} {r q σ v:ℤ} {k:ℕ} (hq:q≠0)
  (fq:Y=Z.image (zX r q)) (hv: ∀H⊆Y,H.card=k→L H→I H σ v)
  {H0:Finset ℤ} (ai:H0⊆Z) (ar:H0.card=k) (ba:L H0):
  ∃w,v=σ*r+q*w∧ ∀H⊆Z,H.card=k→L H→I H σ w:=by
 have jj: ∀H⊆Z,H.card=k→L H→ ∃w,v=σ*r+q*w∧I H σ w:=by
  intro H hH hc ha
  exact (z9 hq).mp (hv _ (fq▸Qt hH)
   (by rw [z4 hq];exact hc) ((zd hq).mpr ha))
 obtain ⟨w,hw,-⟩:=jj H0 ai ar ba
 refine ⟨w,hw,λ H hH hc ha↦ ?_⟩
 obtain ⟨w',r4,hf⟩:=jj H hH hc ha
 have:w'=w:=mul_left_cancel₀ hq (by linarith)
 rwa [this] at hf
lemma zI {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=0) (hc:Z.card=4):
  ∃a b c d:ℤ,a<b∧b<c∧c<d∧Z={2*a,2*b,2*c,2*d}:=by
 obtain ⟨a,b,c,d,b9,c7,d5,rfl⟩:=zx hc
 have ha:=hZ a (by simp);have hb:=hZ b (by simp)
 have a8:=hZ c (by simp);have hd:=hZ d (by simp)
 refine ⟨a/2,b/2,c/2,d/2,by omega,by omega,by omega, ?_⟩
 rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,
  show 2*(c/2)=c by omega,show 2*(d/2)=d by omega]
lemma zM {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=0) (hc:Z.card=3):
  ∃a b c:ℤ,a<b∧b<c∧Z={2*a,2*b,2*c}:=by
 obtain ⟨a,b,c,b9,c7,rfl⟩:=zS hc
 have ha:=hZ a (by simp);have hb:=hZ b (by simp);have a8:=hZ c (by simp)
 refine ⟨a/2,b/2,c/2,by omega,by omega, ?_⟩
 rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,
  show 2*(c/2)=c by omega]
lemma ym {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=1) (hc:Z.card=3):
  ∃a b c:ℤ,a<b∧b<c∧Z={2*a+1,2*b+1,2*c+1}:=by
 obtain ⟨a,b,c,b9,c7,rfl⟩:=zS hc
 have ha:=hZ a (by simp);have hb:=hZ b (by simp);have a8:=hZ c (by simp)
 refine ⟨a/2,b/2,c/2,by omega,by omega, ?_⟩
 rw [show 2*(a/2)+1=a by omega,show 2*(b/2)+1=b by omega,
  show 2*(c/2)+1=c by omega]
lemma yC {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=1) (hc:2≤Z.card):
  ∃a b:ℤ,a≠b∧2*a+1∈Z∧2*b+1∈Z:=by
 obtain ⟨x,hx,y,hy,f8⟩:=Zw.mp (show 1<Z.card by omega)
 have h1:=hZ x hx;have h2:=hZ y hy
 refine ⟨x/2,y/2,by omega, ?_, ?_⟩
 ·rw [show 2*(x/2)+1=x by omega];exact hx
 ·rw [show 2*(y/2)+1=y by omega];exact hy
lemma zf {a b c d:ℤ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (c7:b≠c)
  (i5:b≠d) (d5:c≠d):({a,b,c,d}:Finset ℤ).card=4:=by
 rw [card_insert_of_notMem (by simp [b9,g8,i8]),
  card_insert_of_notMem (by simp [c7,i5]),Ze d5]
lemma zB {a b c y:ℤ} (b9:a≠b) (g8:a≠c) (c7:b≠c):
  L ({2*a,2*b,2*c,2*y+1}:Finset ℤ):=
 xE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma xj {a b c y:ℤ} (b9:a≠b) (g8:a≠c) (c7:b≠c):
  L ({2*a+1,2*b+1,2*c+1,2*y}:Finset ℤ):=
 xE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem K1 {Y:Finset ℤ} (hY: ∀F⊆Y,F.card=5→ ¬L F) (h6:6≤Y.card) {v:ℤ}
  (hv: ∀H⊆Y,H.card=4→L H→I H 3 v):False:=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,ck,o9,g6,h0,h1⟩:=
  zE (by omega:2≤Y.card)
 have f6:X₀.card+X₁.card=Y.card:=by rw [←Qk d4,f5]
 have f0:=xm hq j7 j8 h0 h1 o9 hY
 have f1:=w9 hq j7 j8 h0 h1 ck hY
 have c0:=yM f0
 have c1:=yM f1
 obtain ⟨Z₀,Z₁,e0,o1,rfl,rfl⟩:=xp hq h0 h1
 have af:q≠0:=hq.ne'
 rw [z4 af] at c0 g6 f6
 rw [z4 af] at c1 g6 f6
 have fq:Y=(Z₀∪Z₁).image (zX r q):=by rw [image_union,f5]
 have h3:3≤Z₀.card:=by omega
 obtain ⟨K,hK,hKc⟩:=Qz h3
 obtain ⟨a,b,c,b9,c7,rfl⟩:=zM (λ z hz↦ e0 z (hK hz)) hKc
 obtain ⟨y,hy⟩:=(Q0.mp (show 0<Z₁.card by
  have:=Q0.mpr o9;rwa [z4 af] at this))
 obtain ⟨y',rfl⟩: ∃y',y=2*y'+1:=⟨y/2,by have:=o1 y hy;omega⟩
 have ai:({2*a,2*b,2*c,2*y'+1}:Finset ℤ)⊆Z₀∪Z₁:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl| rfl
  ·exact Qj _ (hK (by simp))
  ·exact Qj _ (hK (by simp))
  ·exact Qj _ (hK (by simp))
  ·exact Qh _ hy
 obtain ⟨w,-,hw⟩:=zL af fq hv ai
  (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  (zB (by omega) (by omega) (by omega))
 clear hK hKc ai hy
 rcases (show Z₀.card=4∨(Z₀.card=3∧Z₁.card=3) by omega) with h4| ⟨ag,c34⟩
 ·obtain ⟨α,β,γ,δ,uj,h2',ag,rfl⟩:=zI e0 h4
  have r5: ¬L ({2*α,2*β,2*γ,2*δ}:Finset ℤ):=by
   intro ha
   exact f0 _ (QK _) (by rw [z4 af,h4])
    ((zd af).mpr ha)
  have i2:α+δ=β+γ:=by
   by_contra c6
   exact r5 ((zw (by omega) (by omega) (by omega)).mpr (by omega))
  obtain ⟨y1,y2,b74,t6,av⟩:=yC o1 (by omega)
  refine qM (w:=w) uj h2' ag i2 b74 (λ t ht↦ ?_)
  have hyt:2*t+1∈Z₁:=by rcases ht with rfl| rfl<;>assumption
  have mem: ∀x∈({2*α,2*β,2*γ,2*δ}:Finset ℤ),x∈
    ({2*α,2*β,2*γ,2*δ}:Finset ℤ)∪Z₁:=fun x hx=>Qj _ hx
  have sub: ∀u v' z:ℤ,u∈({2*α,2*β,2*γ,2*δ}:Finset ℤ)→
    v'∈({2*α,2*β,2*γ,2*δ}:Finset ℤ)→
    z∈({2*α,2*β,2*γ,2*δ}:Finset ℤ)→
    ({u,v',z,2*t+1}:Finset ℤ)⊆{2*α,2*β,2*γ,2*δ}∪Z₁:=by
   intro u v' z hu ee hz x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with h| h| h| h<;>rw [h]
   ·exact mem _ hu
   ·exact mem _ ee
   ·exact mem _ hz
   ·exact Qh _ hyt
  refine ⟨hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega)),
   hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega)),
   hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega)),
   hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega))⟩
 ·obtain ⟨a1,a2,a3,g1,g2,rfl⟩:=zM e0 ag
  obtain ⟨b1,b2,b3,k1,k2,rfl⟩:=ym o1 c34
  have sub1: ∀z,z∈({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ)→
    ({2*a1,2*a2,2*a3,z}:Finset ℤ)⊆
     {2*a1,2*a2,2*a3}∪{2*b1+1,2*b2+1,2*b3+1}:=by
   intro z hz x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact Qj _ (by simp)
   ·exact Qj _ (by simp)
   ·exact Qj _ (by simp)
   ·exact Qh _ hz
  have sub2: ∀z,z∈({2*a1,2*a2,2*a3}:Finset ℤ)→
    ({2*b1+1,2*b2+1,2*b3+1,z}:Finset ℤ)⊆
     {2*a1,2*a2,2*a3}∪{2*b1+1,2*b2+1,2*b3+1}:=by
   intro z hz x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact Qh _ (by simp)
   ·exact Qh _ (by simp)
   ·exact Qh _ (by simp)
   ·exact Qj _ hz
  exact qx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (hw _ (sub1 _ (by simp)) (zf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (zB (by omega) (by omega) (by omega)))
   (hw _ (sub2 _ (by simp)) (zf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (xj (by omega) (by omega) (by omega)))
   (hw _ (sub2 _ (by simp)) (zf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (xj (by omega) (by omega) (by omega)))
   (hw _ (sub2 _ (by simp)) (zf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (xj (by omega) (by omega) (by omega)))
   (hw _ (sub1 _ (by simp)) (zf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (zB (by omega) (by omega) (by omega)))
   (hw _ (sub1 _ (by simp)) (zf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)) (zB (by omega) (by omega) (by omega)))
lemma wS {a b c d y w:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c)
  (f1:I {2*b,2*c,2*d,2*y+1} 3 w) (f2:I {2*a,2*c,2*d,2*y+1} 3 w)
  (f3:I {2*a,2*b,2*d,2*y+1} 3 w) (f4:I {2*a,2*b,2*c,2*y+1} 3 w):
  w=2*y+1+2*(a+d):=by
 have g1:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
 have g2:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
 have g3:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
 have g4:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
 clear f1 f2 f3 f4
 rcases Qr w with hw| hw
 ·exfalso;clear g3 g4;omega
 ·obtain ⟨e,rfl⟩: ∃e,w=2*e+1:=⟨w/2,by omega⟩
  clear hw
  have:=xS (t:=e-y) b9 c7 d5 i2 (by omega) (by omega) (by omega) (by omega)
  omega
lemma wA {u1 u2 u3 p1 p2 p3:ℤ} (b6:u1≠u2) (d6:u1≠u3) (b8:u2≠u3)
  (k1:u1=p1∨u1=p2∨u1=p3) (k2:u2=p1∨u2=p2∨u2=p3)
  (k3:u3=p1∨u3=p2∨u3=p3):u1+u2+u3=p1+p2+p3:=by
 rcases k1 with k1| k1| k1<;>rcases k2 with k2| k2| k2<;>
  rcases k3 with k3| k3| k3<;>omega
lemma ww {a1 a2 a3 y1 y2 w1 w2 w3 w4:ℤ} (b6:a1≠a2) (d6:a1≠a3)
  (b8:a2≠a3) (hy:y1≠y2)
  (hw: ∀w,w=w1∨w=w2∨w=w3∨w=w4→
   I {2*a1,2*a2,2*a3,2*y1+1} 3 w∧I {2*a1,2*a2,2*a3,2*y2+1} 3 w)
  (d12:w1≠w2) (d13:w1≠w3) (d14:w1≠w4) (d23:w2≠w3) (d24:w2≠w4)
  (d34:w3≠w4):False:=by
 have key: ∀w,w=w1∨w=w2∨w=w3∨w=w4→
   w=2*(a1+a2+a3)∨ ∃x,w=2*x+1∧
    (x-y1=a2+a3∨x-y1=a1+a3∨x-y1=a1+a2)∧
    (x-y2=a2+a3∨x-y2=a1+a3∨x-y2=a1+a2):=by
  intro w r4
  obtain ⟨f1,f2⟩:=hw w r4
  clear hw r4 d12 d13 d14 d23 d24 d34
  have e12:2*a1≠2*a2:=by omega
  have e13:2*a1≠2*a3:=by omega
  have e23:2*a2≠2*a3:=by omega
  have o1: ∀a y:ℤ,2*a≠2*y+1:=fun a y=>by omega
  have g1:=zi e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f1
  have g2:=zi e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f2
  clear f1 f2 e12 e13 e23 o1 b6 d6 b8 hy
  rcases Qr w with h| h
  ·left;clear g2;omega
  ·right
   refine ⟨w/2,by omega, ?_, ?_⟩
   ·clear g2;omega
   ·clear g1;omega
 have d76:a2+a3≠a1+a3:=by omega
 have d75:a2+a3≠a1+a2:=by omega
 have d74:a1+a3≠a1+a2:=by omega
 have three: ∀x x' x'':ℤ,x≠x'→x≠x''→x'≠x''→
   ((x-y1=a2+a3∨x-y1=a1+a3∨x-y1=a1+a2)∧
    (x-y2=a2+a3∨x-y2=a1+a3∨x-y2=a1+a2))→
   ((x'-y1=a2+a3∨x'-y1=a1+a3∨x'-y1=a1+a2)∧
    (x'-y2=a2+a3∨x'-y2=a1+a3∨x'-y2=a1+a2))→
   ((x''-y1=a2+a3∨x''-y1=a1+a3∨x''-y1=a1+a2)∧
    (x''-y2=a2+a3∨x''-y2=a1+a3∨x''-y2=a1+a2))→False:=by
  intro x x' x'' n1 n2 n3 ⟨u1,v1⟩ ⟨u2,v2⟩ ⟨u3,v3⟩
  have s1:=wA (QX.ne n1) (QX.ne n2)
   (QX.ne n3) u1 u2 u3
  have s2:=wA (QX.ne n1) (QX.ne n2)
   (QX.ne n3) v1 v2 v3
  exact hy (by linarith)
 have odd_of: ∀w,(w=w1∨w=w2∨w=w3∨w=w4)→w≠2*(a1+a2+a3)→
   ∃x,w=2*x+1∧
    ((x-y1=a2+a3∨x-y1=a1+a3∨x-y1=a1+a2)∧
    (x-y2=a2+a3∨x-y2=a1+a3∨x-y2=a1+a2)):=by
  intro w r4 c6
  rcases key w r4 with h| ⟨x,hx,h⟩
  ·exact absurd h c6
  ·exact ⟨x,hx,h⟩
 have dist: ∀x x':ℤ,2*x+1≠2*x'+1→x≠x':=fun x x' h e=>h (by rw [e])
 have m1:w1=w1∨w1=w2∨w1=w3∨w1=w4:=Or.inl rfl
 have m2:w2=w1∨w2=w2∨w2=w3∨w2=w4:=Or.inr (Or.inl rfl)
 have m3:w3=w1∨w3=w2∨w3=w3∨w3=w4:=Or.inr (Or.inr (Or.inl rfl))
 have m4:w4=w1∨w4=w2∨w4=w3∨w4=w4:=Or.inr (Or.inr (Or.inr rfl))
 by_cases e1:w1=2*(a1+a2+a3)
 ·obtain ⟨x2,rfl,p2⟩:=odd_of _ m2 (λ h↦ d12 (by rw [e1,h]))
  obtain ⟨x3,rfl,p3⟩:=odd_of _ m3 (λ h↦ d13 (by rw [e1,h]))
  obtain ⟨x4,rfl,p4⟩:=odd_of _ m4 (λ h↦ d14 (by rw [e1,h]))
  exact three _ _ _ (dist _ _ d23) (dist _ _ d24) (dist _ _ d34) p2 p3 p4
 ·obtain ⟨x1,rfl,p1⟩:=odd_of _ m1 e1
  by_cases e2:w2=2*(a1+a2+a3)
  ·obtain ⟨x3,rfl,p3⟩:=odd_of _ m3 (λ h↦ d23 (by rw [e2,h]))
   obtain ⟨x4,rfl,p4⟩:=odd_of _ m4 (λ h↦ d24 (by rw [e2,h]))
   exact three _ _ _ (dist _ _ d13) (dist _ _ d14) (dist _ _ d34) p1 p3 p4
  ·obtain ⟨x2,rfl,p2⟩:=odd_of _ m2 e2
   by_cases e3:w3=2*(a1+a2+a3)
   ·obtain ⟨x4,rfl,p4⟩:=odd_of _ m4 (λ h↦ d34 (by rw [e3,h]))
    exact three _ _ _ (dist _ _ d12) (dist _ _ d14) (dist _ _ d24) p1 p2 p4
   ·obtain ⟨x3,rfl,p3⟩:=odd_of _ m3 e3
    exact three _ _ _ (dist _ _ d12) (dist _ _ d13) (dist _ _ d23) p1 p2 p3
lemma yE {G:Finset ℤ} {c n σ v:ℤ} (hG: ∀x∈G,x≡c [ZMOD n])
  (h:I G σ v):v≡σ*c [ZMOD n]:=by
 obtain ⟨T,hT,S,hS,-,hc,rfl⟩:=h
 have h1:=subset_sum_congr hT hG
 have h2:=subset_sum_congr hS hG
 have:=h1.sub h2
 rw [←hc]
 convert this using 1
 ring
lemma zv {G:Finset ℤ} {σ v:ℤ} (h:I G σ v): |σ| ≤G.card:=by
 obtain ⟨T,hT,S,hS,hd,hc,-⟩:=h
 have:T.card+S.card≤G.card:=by
  rw [←Qk hd];exact Qo (Q4 hT hS)
 rw [abs_le];constructor<;>omega
lemma xu {F:Finset ℤ} {r:ℤ} (hr:r%2=1) (hF: ∀x∈F,x%8=r%8)
  (hc:F.card≤7) (ha:L F):AddDissociated (F:Set ℤ):=by
 rw [←not_not (a:=AddDissociated _),not_addDissociated_iff_exists_disjoint]
 rintro ⟨T,S,hT,hS,hd,c6,hs⟩
 rw [Q9] at hT hS
 have hTS:T.card+S.card≤7:=by
  rw [←Qk hd];exact (Qo (Q4 hT hS)).trans hc
 have tt: ∀x∈F,x≡r [ZMOD 8]:=fun x hx=>hF x hx
 have ap:=(subset_sum_congr hT tt).symm.trans (hs▸subset_sum_congr hS tt)
 have f6:T.card=S.card:=by
  have h1:=ap.dvd
  obtain ⟨k,hk⟩:=h1
  have:((S.card:ℤ)-T.card)*r=8*k:=by linarith
  have n9:((S.card:ℤ)-T.card)%8=0:=by
   have h2:(((S.card:ℤ)-T.card)*r)%8=0:=by rw [this];simp
   have hr8:r%8=1∨r%8=3∨r%8=5∨r%8=7:=by omega
   rcases hr8 with h| h| h| h<;>
    ·rw [Z5,h] at h2;omega
  omega
 exact c6 (ha T hT S hS hd f6 hs)
lemma yw {D:Finset ℤ} {p r:ℤ} (hr:r%2=1) (hD: ∀x∈D,x%8=r%8)
  (hp:p%8=(r+4)%8) (hc:D.card=6) (ha:L D)
  (o8: ¬AddDissociated ((insert p D:Finset ℤ):Set ℤ)):
  I D 5 p∨I D (-3) p:=by
 have hpD:p∉D:=fun h=>by have:=hD p h;omega
 rw [not_addDissociated_iff_exists_disjoint] at o8
 obtain ⟨T,S,hT,hS,hd,c6,hs⟩:=o8
 rw [Q9] at hT hS
 have a70:=xu hr hD (by omega) ha
 have key: ∀T S:Finset ℤ,T⊆insert p D→S⊆insert p D→Disjoint T S→
   T.sum id=S.sum id→p∈T→I D 5 p∨I D (-3) p:=by
  intro T S hT hS hd hs os
  have st:p∉S:=fun h=>Qa.mp hd os h
  have p8:T.erase p⊆D:=fun x hx=>by
   rcases Qp.mp (hT (ZH hx)) with rfl| h
   ·exact absurd hx (notMem_erase _ _)
   ·exact h
  have hS':S⊆D:=fun x hx=>by
   rcases Qp.mp (hS hx) with rfl| h
   ·exact absurd hx st
   ·exact h
  have a6:p=S.sum id-(T.erase p).sum id:=by
   have:=Zy T id os
   simp only [id_eq] at this hs⊢
   linarith
  have fe:I D ((S.card:ℤ)-(T.erase p).card) p:=
   ⟨S,hS',T.erase p,p8,(hd.mono_left (Zt _ _)).symm,rfl,a6⟩
  have bo: ∀x∈D,x≡r [ZMOD 8]:=fun x hx=>hD x hx
  have hm:=yE bo fe
  have g6:=zv fe
  rw [hc] at g6
  set σ:ℤ:=(S.card:ℤ)-(T.erase p).card with hσ
  have hσ5:σ=5∨σ= -3:=by
   have h1:p%8=(σ*r)%8:=hm
   rw [abs_le] at g6
   have hr8:r%8=1∨r%8=3∨r%8=5∨r%8=7:=by omega
   obtain ⟨hlo,hhi⟩:=g6
   have og:σ= -6∨σ= -5∨σ= -4∨σ= -3∨σ= -2∨σ= -1∨σ=0∨σ=1∨
     σ=2∨σ=3∨σ=4∨σ=5∨σ=6:=by omega
   rcases og with h| h| h| h| h| h| h| h| h| h| h| h| h<;>rw [h] at h1<;>
    rcases hr8 with h'| h'| h'| h'<;>omega
  rcases hσ5 with h5| h3
  ·left;rw [←h5];exact fe
  ·right;rw [←h3];exact fe
 by_cases os:p∈T
 ·exact key T S hT hS hd hs os
 ·by_cases st:p∈S
  ·exact key S T hS hT hd.symm hs.symm st
  ·have p8:T⊆D:=fun x hx=>by
    rcases Qp.mp (hT hx) with rfl| h
    ·exact absurd hx os
    ·exact h
   have hS':S⊆D:=fun x hx=>by
    rcases Qp.mp (hS hx) with rfl| h
    ·exact absurd hx st
    ·exact h
   exact absurd (a70 (Q9.mpr p8) (Q9.mpr hS') hs) c6
lemma cycle {G:Finset ℤ} {p u c:ℤ} (hc:c%2=1) (hp:p%16=c%16)
  (hG: ∀x∈G,x%16=(5*c)%16) (hu:u%16=(5*c+8)%16)
  (d9:G.card=5) (ha:L G)
  (o8: ¬AddDissociated ((insert p (insert u G):Finset ℤ):Set ℤ)):
  I G (-3) p∨I G 4 (p-u):=by
 have rz: ∀x∈G,x≡5*c [ZMOD 2*8]:=fun x hx=>hG x hx
 have jc:u≡5*c+8 [ZMOD 2*8]:=hu
 obtain ⟨ef,j3⟩:=aff_insert_of_split (by norm_num) rz jc ha
 have bo: ∀x∈insert u G,x%8=(5*c)%8:=by
  intro x hx
  rcases Qp.mp hx with rfl| h
  ·omega
  ·have:=hG x h;omega
 have hcr:=yw (r:=5*c) (by omega) bo (by omega)
  (by rw [card_insert_of_notMem ef,d9]) j3 o8
 have ni: ∀x∈G,x≡5*c [ZMOD 16]:=fun x hx=>hG x hx
 rcases hcr with h| h
 ·rcases (z7 ef).mp h with h1| h1| h1
  ·have:=yE ni h1
   simp only [Int.ModEq] at this;omega
  ·right;simpa using h1
  ·have:=zv h1
   rw [d9] at this;norm_num at this
 ·rcases (z7 ef).mp h with h1| h1| h1
  ·left;exact h1
  ·have:=yE ni h1
   simp only [Int.ModEq] at this;omega
  ·have:=yE ni h1
   simp only [Int.ModEq] at this;omega
def Free (k:ℕ) (X:Finset ℤ):Prop:= ∀F⊆X,F.card=k→ ¬L F
lemma yd {G:Finset ℤ} {σ v:ℤ} (h:I G σ v):I G (-σ) (-v):=by
 obtain ⟨T,hT,S,hS,hd,hc,hv⟩:=h
 exact ⟨S,hS,T,hT,hd.symm,by linarith,by linarith⟩
lemma zu {X:Finset ℤ} (h:Free 6 X):X.card≤13:=by
 by_contra hc
 obtain ⟨D,hD,g9,r8⟩:=yU (by omega:14≤X.card)
 exact h D hD g9 r8
lemma yP {X:Finset ℤ} (h:Free 7 X):X.card≤26:=by
 by_contra hc
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,-,o9,g6,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have f6:X₀.card+X₁.card=X.card:=by rw [←Qk d4,f5]
 have:=zu (xm (k:=6) hq j7 j8 h0 h1 o9 h)
 omega
lemma yT {W C:Finset ℤ} {r:ℤ} (hr:r%2=1) (hC:C⊆W)
  (hCr: ∀x∈C,x%8=r%8)
  (d8: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ)):Free 7 C:=by
 intro F hF r6 ra
 exact d8 F (hF.trans hC) r6 (xu hr (λ x hx↦ hCr x (hF hx)) (by omega) ra)
lemma xW {W C:Finset ℤ} {x u:ℤ} (hx:x%2=1) (hC:C⊆W)
  (hCx: ∀y∈C,y%16=x%16) (hu:u∈W) (fg:u%16=(x+8)%16)
  (d8: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ)):Free 6 C:=by
 intro F hF r6 ra
 have nm: ∀y∈F,y≡x [ZMOD 2*8]:=fun y hy=>hCx y (hF hy)
 have jc:u≡x+8 [ZMOD 2*8]:=fg
 obtain ⟨huF,j3⟩:=aff_insert_of_split (by norm_num) nm jc ra
 have h8: ∀y∈insert u F,y%8=x%8:=by
  intro y hy
  rcases Qp.mp hy with rfl| h
  ·omega
  ·have:=hCx y (hF h);omega
 have f6:(insert u F).card=7:=by rw [card_insert_of_notMem huF,r6]
 exact d8 (insert u F) (Qe hu (hF.trans hC)) f6
  (xu hx h8 (by omega) j3)
lemma qs {G:Finset ℤ} {p u x:ℤ} (hx:x%2=1) (hp:p%16=(5*x)%16)
  (hG: ∀y∈G,y%16=x%16) (hu:u%16=(x+8)%16)
  (d9:G.card=5) (ha:L G)
  (o8: ¬AddDissociated ((insert p (insert u G):Finset ℤ):Set ℤ)):
  I G 5 p∨I G 4 (u-p)∨I G (-2) (p+u):=by
 have rz: ∀y∈G,y≡x [ZMOD 2*8]:=fun y hy=>hG y hy
 have jc:u≡x+8 [ZMOD 2*8]:=hu
 obtain ⟨ef,j3⟩:=aff_insert_of_split (by norm_num) rz jc ha
 have bo: ∀y∈insert u G,y%8=x%8:=by
  intro y hy
  rcases Qp.mp hy with rfl| h
  ·omega
  ·have:=hG y h;omega
 have hcr:=yw (r:=x) hx bo (by omega)
  (by rw [card_insert_of_notMem ef,d9]) j3 o8
 have ni: ∀y∈G,y≡x [ZMOD 16]:=fun y hy=>hG y hy
 rcases hcr with h| h
 ·rcases (z7 ef).mp h with h1| h1| h1
  ·exact Or.inl h1
  ·have:=yE ni h1
   simp only [Int.ModEq] at this;omega
  ·have:=zv h1
   rw [d9] at this;norm_num at this
 ·rcases (z7 ef).mp h with h1| h1| h1
  ·have:=yE ni h1
   simp only [Int.ModEq] at this;omega
  ·have h2:=yd h1
   refine Or.inr (Or.inl ?_)
   convert h2 using 1<;>ring
  ·exact Or.inr (Or.inr (by convert h1 using 1;norm_num))
lemma vV {D:Finset ℤ} {p x:ℤ} (hx:x%2=1) (hD: ∀y∈D,y%16=x%16)
  (g9:D.card=6) (ha:L D)
  (o8: ¬AddDissociated ((insert p D:Finset ℤ):Set ℤ)):
  (p%16=(5*x)%16→I D 5 p)∧(p%16=(13*x)%16→I D (-3) p):=by
 have bo: ∀y∈D,y%8=x%8:=fun y hy=>by have:=hD y hy;omega
 have hDm: ∀y∈D,y≡x [ZMOD 16]:=fun y hy=>hD y hy
 constructor
 ·intro hp
  rcases yw hx bo (by omega) g9 ha o8 with h| h
  ·exact h
  ·have:=yE hDm h;simp only [Int.ModEq] at this;omega
 ·intro hp
  rcases yw hx bo (by omega) g9 ha o8 with h| h
  ·have:=yE hDm h;simp only [Int.ModEq] at this;omega
  ·exact h
lemma vQ {D:Finset ℤ} {p:ℤ} (hc:D.card=6) (h:I D 5 p):
  ∃d∈D,p=D.sum id-d:=by
 obtain ⟨T,hT,S,hS,hd,f6,hv⟩:=h
 have g6:T.card+S.card≤6:=by
  rw [←hc,←Qk hd];exact Qo (Q4 hT hS)
 have gn:S.card=0:=by omega
 have hT5:T.card=5:=by omega
 rw [QD.mp gn,sum_empty,sub_zero] at hv
 have bp:(D\T).card=1:=by rw [Z8 hT,hc,hT5]
 obtain ⟨d,a7⟩:=QQ.mp bp
 refine ⟨d,(Zd.mp (a7▸Qs d)).1, ?_⟩
 have:=ZG hT (f:=id)
 rw [a7,QG] at this
 simp only [id_eq] at this hv⊢;linarith
lemma wi {G:Finset ℤ} {v:ℤ} (hc:G.card=5) (h:I G 4 v):
  ∃g∈G,v=G.sum id-g:=by
 obtain ⟨T,hT,S,hS,hd,f6,hv⟩:=h
 have g6:T.card+S.card≤5:=by
  rw [←hc,←Qk hd];exact Qo (Q4 hT hS)
 have gn:S.card=0:=by omega
 have hT4:T.card=4:=by omega
 rw [QD.mp gn,sum_empty,sub_zero] at hv
 have bp:(G\T).card=1:=by rw [Z8 hT,hc,hT4]
 obtain ⟨g,hg⟩:=QQ.mp bp
 refine ⟨g,(Zd.mp (hg▸Qs g)).1, ?_⟩
 have:=ZG hT (f:=id)
 rw [hg,QG] at this
 simp only [id_eq] at this hv⊢;linarith
lemma xT {D P:Finset ℤ} (hc:D.card=6) (hP: ∀p∈P,I D 5 p):
  P.card≤6:=by
 have f9:P⊆D.image (λ d↦ D.sum id-d):=by
  intro p hp
  obtain ⟨d,hd,rfl⟩:=vQ hc (hP p hp)
  exact Q3 _ hd
 calc P.card≤(D.image (λ d↦ D.sum id-d)).card:=Qo f9
  _≤D.card:=Q7
  _=6:=hc
def kt (X:Finset ℤ) (p:ℤ):Prop:= ∀G⊆X,G.card=5→L G→I G (-3) p
def kH (X:Finset ℤ) (u p:ℤ):Prop:=
 ∀G⊆X,G.card=5→L G→I G (-3) p∨I G 4 (p-u)
def kw (X:Finset ℤ) (u p:ℤ):Prop:=
 ∀G⊆X,G.card=5→L G→I G 5 p∨I G 4 (u-p)∨I G (-2) (p+u)
lemma wz {X C:Finset ℤ} {p:ℤ} (hC:6≤C.card) (h: ∀u∈C,kH X u p):
  kt X p:=by
 intro G hG d9 f7
 by_contra hn
 have f9:C.image (λ u↦ p-u)⊆G.image (λ g↦ G.sum id-g):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=Qd.mp hv
  obtain ⟨g,hg,he⟩:=wi d9 ((h u hu G hG d9 f7).resolve_left hn)
  exact Qd.mpr ⟨g,hg,he.symm⟩
 have h1:(C.image (λ u↦ p-u)).card=C.card:=
  Qf _ (λ a b b9↦ by simpa using b9)
 have h2:=Qo f9
 have h3:(G.image (λ g↦ G.sum id-g)).card≤5:=Q7.trans d9.le
 omega
lemma Free.mono {k:ℕ} {Y Z:Finset ℤ} (h:Free k Y) (hZ:Z⊆Y):Free k Z:=
 λ F hF hc ha↦ h F (hF.trans hZ) hc ha
lemma yi {k:ℕ} {Z:Finset ℤ} {r q:ℤ} (hq:q≠0):
  Free k (Z.image (zX r q))↔Free k Z:=by
 constructor
 ·intro h F hF hc ha
  exact h (F.image (zX r q)) (Qt hF) (by rw [z4 hq,hc])
   ((zd hq).mpr ha)
 ·intro h F hF hc ha
  classical
  obtain ⟨F',hF',rfl⟩: ∃F'⊆Z,F=F'.image (zX r q):=by
   refine ⟨Z.filter (λ x↦ zX r q x∈F),Qi _ _, ?_⟩
   ext y
   simp only [Qd,Qb]
   constructor
   ·intro hy
    obtain ⟨x,hx,rfl⟩:=Qd.mp (hF hy)
    exact ⟨x,⟨hx,hy⟩,rfl⟩
   ·rintro ⟨x,⟨_,hx⟩,rfl⟩
    exact hx
  exact h F' hF' (by rwa [z4 hq] at hc) ((zd hq).mp ha)
lemma z8 {X:Finset ℤ} (h:Free 5 X):X.card≤7:=by
 by_contra hc
 obtain ⟨D,hD,g9,r8⟩:=yO (by omega:8≤X.card)
 exact h D hD g9 r8
lemma zg {X:Finset ℤ} (h:Free 4 X):X.card≤4:=by
 by_contra hc
 obtain ⟨D,hD,g9,r8⟩:=zn (by omega:5≤X.card)
 exact h D hD g9 r8
lemma zp {Y:Finset ℤ} (hY:2≤Y.card):
  ∃(A B:Finset ℤ) (r q:ℤ),0<q∧(∀z∈A,z%2=0)∧(∀z∈B,z%2=1)∧
   A.Nonempty∧B.Nonempty∧B.card≤A.card∧A.card+B.card=Y.card∧
   Y=(A∪B).image (zX r q)∧(∀k,Free (k+1) Y→Free k A∧Free k B):=by
 obtain ⟨X₀,X₁,q,r,hq,j7,j8,d4,f5,ck,o9,g6,h0,h1⟩:=
  zE hY
 have f6:X₀.card+X₁.card=Y.card:=by rw [←Qk d4,f5]
 obtain ⟨A,B,eA,oB,hA,hB⟩:=xp hq h0 h1
 have af:q≠0:=hq.ne'
 refine ⟨A,B,r,q,hq,eA,oB, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·obtain ⟨x,hx⟩:=ck
  rw [hA] at hx
  obtain ⟨z,hz,-⟩:=Qd.mp hx
  exact ⟨z,hz⟩
 ·obtain ⟨x,hx⟩:=o9
  rw [hB] at hx
  obtain ⟨z,hz,-⟩:=Qd.mp hx
  exact ⟨z,hz⟩
 ·rw [hA,hB,z4 af,z4 af] at g6;exact g6
 ·rw [hA,hB,z4 af,z4 af] at f6;exact f6
 ·rw [image_union,←hA,←hB,f5]
 ·intro k hk
  have f0:=xm hq j7 j8 h0 h1 o9 hk
  have f1:=w9 hq j7 j8 h0 h1 ck hk
  rw [hA] at f0
  rw [hB] at f1
  exact ⟨(yi af).mp f0,(yi af).mp f1⟩
lemma zZ {G:Finset ℤ} {v:ℤ} (h:I G (G.card:ℤ) v):v=G.sum id:=by
 obtain ⟨T,hT,S,hS,hd,f6,hv⟩:=h
 have g6:T.card+S.card≤G.card:=by
  rw [←Qk hd];exact Qo (Q4 hT hS)
 have p8:T.card≤G.card:=Qo hT
 have gn:S.card=0:=by omega
 have hTG:T=G:=Qw hT (by omega)
 rw [QD.mp gn,sum_empty,sub_zero,hTG] at hv
 exact hv
lemma yR {G:Finset ℤ} {v:ℤ} (h:I G ((G.card:ℤ)-1) v):
  ∃g∈G,v=G.sum id-g:=by
 obtain ⟨T,hT,S,hS,hd,f6,hv⟩:=h
 have g6:T.card+S.card≤G.card:=by
  rw [←Qk hd];exact Qo (Q4 hT hS)
 have gn:S.card=0:=by omega
 have fs:T.card+1=G.card:=by omega
 rw [QD.mp gn,sum_empty,sub_zero] at hv
 have bp:(G\T).card=1:=by rw [Z8 hT];omega
 obtain ⟨g,hg⟩:=QQ.mp bp
 refine ⟨g,(Zd.mp (hg▸Qs g)).1, ?_⟩
 have:=ZG hT (f:=id)
 rw [hg,QG] at this
 simp only [id_eq] at this hv⊢;linarith
lemma z5 {G:Finset ℤ} {c σ v:ℤ} (hG: ∀x∈G,x%2=c%2) (h:I G σ v):
  v%2=(σ*c)%2:=
 yE (n:=2) (λ x hx↦ hG x hx) h
lemma zc {G:Finset ℤ} {a c:ℤ} (hG: ∀x∈G,x%2=c%2)
  (ha:a%2≠c%2) (f7:L G):a∉G∧L (insert a G):=by
 refine aff_insert_of_split (q:=1) (r:=c) (by norm_num) (λ x hx↦ ?_) ?_ f7
 ·have:=hG x hx;simp only [Int.ModEq];omega
 ·simp only [Int.ModEq];omega
lemma yG {G C:Finset ℤ} (d9:G.card=5) {f:ℤ→ℤ}
  (hf:Function.Injective f) (h: ∀u∈C,I G 4 (f u)):C.card≤5:=by
 have f9:C.image f⊆G.image (λ g↦ G.sum id-g):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=Qd.mp hv
  obtain ⟨g,hg,he⟩:=wi d9 (h u hu)
  exact Qd.mpr ⟨g,hg,he.symm⟩
 have h1:=Qo f9
 rw [Qf _ hf] at h1
 exact h1.trans (Q7.trans d9.le)
lemma kl {Y:Finset ℤ} (hY:Free 6 Y) (h11:11≤Y.card) {t:ℤ}
  (ht: ∀G⊆Y,G.card=5→L G→I G 4 t):False:=by
 obtain ⟨A,B,r,q,hq,eA,oB,ab,p9,g6,f6,ru,d8⟩:=zp
  (by omega:2≤Y.card)
 obtain ⟨fA,fB⟩:=d8 5 hY
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨H0,ai,ar,ba⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,j5⟩:=p9
 have i7: ∀x∈H0,x%2=0%2:=fun x hx=>by have:=eA x (ai hx);omega
 obtain ⟨fx,cq⟩:=zc (a:=b0) i7 (by have:=oB b0 j5;omega) ba
 obtain ⟨t',-,i3⟩:=zL hq.ne' ru ht
  (H0:=insert b0 H0) (Qe (Qh _ j5) (ai.trans Qx))
  (by rw [card_insert_of_notMem fx,ar]) cq
 have tree: ∀H⊆A,H.card=4→L H→ ∀b∈B,I H 4 t'∨I H 3 (t'-b):=by
  intro H hH b7 c5 b hb
  have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
  obtain ⟨u7,f7⟩:=zc (a:=b) hp (by have:=oB b hb;omega) c5
  have hf:=i3 (insert b H) (Qe (Qh _ hb) (hH.trans Qx))
   (by rw [card_insert_of_notMem u7,b7]) f7
  rcases (z7 u7).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [b7] at this;norm_num at this
 rcases Qr t' with he| ho
 ·
  obtain ⟨D,hD,E,hE,g9,au,r8,db,c6⟩:=zy (by omega:5≤A.card)
  have key: ∀H⊆A,H.card=4→L H→t'=H.sum id:=by
   intro H hH b7 c5
   have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
   rcases tree H hH b7 c5 b0 j5 with h| h
   ·exact zZ (by rw [b7];exact h)
   ·have:=z5 hp h;have:=oB b0 j5;omega
  exact c6 ((key D hD g9 r8).symm.trans (key E hE au db))
 ·
  refine K1 fA (by omega) (v:=t'-b0) (λ H hH b7 c5↦ ?_)
  have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
  rcases tree H hH b7 c5 b0 j5 with h| h
  ·have:=z5 hp h;omega
  ·exact h
theorem kN {X:Finset ℤ} (hX:Free 7 X) (nm:16≤X.card) (q:ℤ):
  ¬ ∀D⊆X,D.card=6→L D→I D 5 q:=by
 intro hq
 obtain ⟨A,B,r,s,hs,eA,oB,ab,p9,g6,f6,s5,d8⟩:=zp
  (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=d8 6 hX
 have cA:=zu fA
 have cB:=zu fB
 obtain ⟨G0,jz,jy,cq⟩:=yO (by omega:8≤A.card)
 obtain ⟨b0,j5⟩:=p9
 have i6: ∀G⊆A,∀x∈G,x%2=0%2:=fun G hG x hx=>by
  have:=eA x (hG hx);omega
 have p5: ∀G⊆B,∀x∈G,x%2=1%2:=fun G hG x hx=>by
  have:=oB x (hG hx);omega
 obtain ⟨c07,sd⟩:=zc (a:=b0) (i6 G0 jz)
  (by have:=oB b0 j5;omega) cq
 obtain ⟨w,-,hw⟩:=zL hs.ne' s5 hq
  (H0:=insert b0 G0) (Qe (Qh _ j5) (jz.trans Qx))
  (by rw [card_insert_of_notMem c07,jy]) sd
 have treeA: ∀G⊆A,G.card=5→L G→ ∀b∈B,I G 5 w∨I G 4 (w-b):=by
  intro G hG d9 f7 b hb
  obtain ⟨cx,r8⟩:=zc (a:=b) (i6 G hG) (by have:=oB b hb;omega) f7
  have hf:=hw (insert b G) (Qe (Qh _ hb) (hG.trans Qx))
   (by rw [card_insert_of_notMem cx,d9]) r8
  rcases (z7 cx).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [d9] at this;norm_num at this
 have treeB: ∀G⊆B,G.card=5→L G→ ∀a∈A,I G 5 w∨I G 4 (w-a):=by
  intro G hG d9 f7 a ha
  obtain ⟨haG,r8⟩:=zc (a:=a) (p5 G hG) (by have:=eA a ha;omega) f7
  have hf:=hw (insert a G) (Qe (Qj _ ha) (hG.trans Q6))
   (by rw [card_insert_of_notMem haG,d9]) r8
  rcases (z7 haG).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [d9] at this;norm_num at this
 rcases Qr w with he| ho
 ·
  have sumA: ∀G⊆A,G.card=5→L G→w=G.sum id:=by
   intro G hG d9 f7
   rcases treeA G hG d9 f7 b0 j5 with h| h
   ·exact zZ (by rw [d9];exact h)
   ·have:=z5 (i6 G hG) h;have:=oB b0 j5;omega
  by_cases nl: ∃G⊆B,G.card=5∧L G
  ·obtain ⟨G,hG,d9,f7⟩:=nl
   have uf:A.card≤5:=yG d9 (f:=fun a=>w-a)
    (λ x y h↦ by simpa using h) (λ a ha↦ by
     rcases treeB G hG d9 f7 a ha with h| h
     ·have:=z5 (p5 G hG) h;omega
     ·exact h)
   omega
  ·have fB5:Free 5 B:=fun F hF r6 ra=>nl ⟨F,hF,r6,ra⟩
   have:=z8 fB5
   obtain ⟨D,hD,E,hE,g9,au,r8,db,c6⟩:=xA (by omega:9≤A.card)
   exact c6 ((sumA D hD g9 r8).symm.trans (sumA E hE au db))
 ·
  have t4A: ∀G⊆A,G.card=5→L G→ ∀b∈B,I G 4 (w-b):=by
   intro G hG d9 f7 b hb
   rcases treeA G hG d9 f7 b hb with h| h
   ·have:=z5 (i6 G hG) h;omega
   ·exact h
  have nl:B.card≤5:=yG jy (f:=fun b=>w-b)
   (λ x y h↦ by simpa using h) (λ b hb↦ t4A G0 jz jy cq b hb)
  exact kl fA (by omega) (t:=w-b0) (λ G hG d9 f7↦ t4A G hG d9 f7 b0 j5)
lemma zs (a b c d e f g:ℤ):({a,b,c,d,e,f,g}:Finset ℤ).card≤7:=by
 have:({a,b,c,d,e,f,g}:Finset ℤ)=[a,b,c,d,e,f,g].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
lemma zG (a b c:ℤ):({a,b,c}:Finset ℤ).card≤3:=by
 have:({a,b,c}:Finset ℤ)=[a,b,c].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
lemma xM {a b c d:ℤ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (c7:b≠c)
  (i5:b≠d) (d5:c≠d):({a,b,c,d}:Finset ℤ).sum id=a+b+c+d:=by
 rw [Qm (by simp [b9,g8,i8]),Qm (by simp [c7,i5]),Zb d5]
 simp only [id_eq];ring
lemma xt {a b c d v:ℤ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (c7:b≠c)
  (i5:b≠d) (d5:c≠d) (h:I {a,b,c,d} (-2) v):
  v= -(a+b)∨v= -(a+c)∨v= -(a+d)∨v= -(b+c)∨v= -(b+d)∨v= -(c+d)∨
  v=a-b-c-d∨v=b-a-c-d∨v=c-a-b-d∨v=d-a-b-c:=by
 simp [z7 (show a∉({b,c,d}:Finset ℤ) by simp [b9,g8,i8]),
  z7 (show b∉({c,d}:Finset ℤ) by simp [c7,i5]),
  z7 (show c∉({d}:Finset ℤ) by simp [d5]),y4,←eq_sub_iff_add_eq,
  sub_eq_iff_eq_add] at h
 rcases h with (h| h| h)| h| (h| h)| h| h| h| h<;>subst h<;>omega
lemma y6 {T D S:Finset ℤ} (hD:D.Nonempty) (h: ∀t∈T,∀d∈D,t+d∈S):
  T.card+D.card≤S.card+1∨T.card=0:=by
 rcases T.eq_empty_or_nonempty with hT| hT
 ·right;rw [hT];rfl
 left
 have hdm:D.min' hD∈D:=ZD D hD
 have je:T.max' hT∈T:=ZE T hT
 have hU1:T.image (· +D.min' hD)⊆S:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  exact h t ht _ hdm
 have hU2:D.image (T.max' hT+ ·)⊆S:=by
  intro x hx
  obtain ⟨d,hd,rfl⟩:=Qd.mp hx
  exact h _ je d hd
 have hI:T.image (· +D.min' hD)∩D.image (T.max' hT+ ·)⊆{T.max' hT+D.min' hD}:=by
  intro x hx
  obtain ⟨am,dy⟩:=Qy.mp hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp am
  obtain ⟨d,hd,he⟩:=Qd.mp dy
  have h1:t≤T.max' hT:=ZO T t ht
  have h2:D.min' hD≤d:=ZN D d hd
  rw [mem_singleton]
  linarith
 have c1:(T.image (· +D.min' hD)).card=T.card:=
  Qf _ (QT _)
 have c2:(D.image (T.max' hT+ ·)).card=D.card:=
  Qf _ (Z0 _)
 have h3:=Zg (T.image (· +D.min' hD)) (D.image (T.max' hT+ ·))
 have h4:=Qo (Q4 hU1 hU2)
 have h5:=Qo hI
 rw [Q8] at h5
 omega
lemma wI {T D Se So:Finset ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Se)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈So) (nf:So.card≤7):
  (Se.card≤3→4≤D.card→T.card≤4)∧(Se.card≤3→3≤D.card→T.card≤6)∧
  (Se.card≤1→2≤D.card→T.card≤6):=by
 have hT:(T.filter (λ t↦ t%2=0)).card+(T.filter (λ t↦ ¬t%2=0)).card=
   T.card:=Ql _
 have hD:(D.filter (λ t↦ t%2=0)).card+(D.filter (λ t↦ ¬t%2=0)).card=
   D.card:=Ql _
 have k1:(D.filter (λ t↦ t%2=0)).Nonempty→
   (T.filter (λ t↦ t%2=0)).card+(D.filter (λ t↦ t%2=0)).card≤Se.card+1∨
   (T.filter (λ t↦ t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact he t r7 d j4 (by omega))
 have k2:(D.filter (λ t↦ ¬t%2=0)).Nonempty→
   (T.filter (λ t↦ t%2=0)).card+(D.filter (λ t↦ ¬t%2=0)).card≤
    So.card+1∨(T.filter (λ t↦ t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact ho t r7 d j4 (by omega))
 have k3:(D.filter (λ t↦ t%2=0)).Nonempty→
   (T.filter (λ t↦ ¬t%2=0)).card+(D.filter (λ t↦ t%2=0)).card≤
    So.card+1∨(T.filter (λ t↦ ¬t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact ho t r7 d j4 (by omega))
 have k4:(D.filter (λ t↦ ¬t%2=0)).Nonempty→
   (T.filter (λ t↦ ¬t%2=0)).card+(D.filter (λ t↦ ¬t%2=0)).card≤
    Se.card+1∨(T.filter (λ t↦ ¬t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact he t r7 d j4 (by omega))
 generalize (T.filter (λ t↦ t%2=0)).card=te at hT k1 k2
 generalize (T.filter (λ t↦ ¬t%2=0)).card=tod at hT k3 k4
 rcases (D.filter (λ t↦ t%2=0)).eq_empty_or_nonempty with z1| p1<;>
  rcases (D.filter (λ t↦ ¬t%2=0)).eq_empty_or_nonempty with z2| p2
 ·simp only [z1,z2,QE] at hD
  refine ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
 ·have a2:=k2 p2
  have a4:=k4 p2
  simp only [z1,QE] at hD
  refine ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
 ·have a1:=k1 p1
  have a3:=k3 p1
  simp only [z2,QE] at hD
  refine ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
 ·have a1:=k1 p1
  have a2:=k2 p2
  have a3:=k3 p1
  have a4:=k4 p2
  have q1:=Q0.mpr p1
  have q2:=Q0.mpr p2
  refine ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
lemma qD {E:Finset ℤ} {r2 q2 w b:ℤ} (cs:0<q2) (gr:q2%2=0)
  (mi:r2%2=0) (hb:b%2=1)
  {H1 H2:Finset ℤ} (cm:H1⊆E) (dr:H2⊆E) (az:H1.card=4) (co:H2.card=4)
  (bl:L H1) (cp:L H2) (c6:H1.sum id≠H2.sum id)
  (aq: ∀H⊆E,H.card=4→L H→
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z'):
  q2∣(w+b+2*r2)∧ ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H⊆E,H.card=4→L H→I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=by
 have g7:q2≠0:=cs.ne'
 by_cases hP:q2∣(w+b+2*r2)
 ·refine ⟨hP, ?_⟩
  obtain ⟨z,hz⟩:=hP
  have un:(w+b+2*r2)/q2=z:=by rw [hz];exact Q5 z g7
  rw [un]
  have R2: ∀H⊆E,H.card=4→L H→
    (∃z',w+b= -2*r2+q2*z'∧I H (-2) z')→I H (-2) z:=by
   rintro H- - -⟨z',dw,hf⟩
   have:z'=z:=mul_left_cancel₀ g7 (by linarith)
   rwa [this] at hf
  by_cases hQ:q2∣(w-b+4*r2)
  ·obtain ⟨y,hy⟩:=hQ
   refine ⟨-y, ?_,λ H hH b7 c5↦ ?_⟩
   ·have h1:q2*(z-y)=2*b-2*r2:=by linarith
    by_contra i7
    obtain ⟨k,hk⟩: ∃k,z-y=2*k:=⟨(z-y)/2,by omega⟩
    obtain ⟨m,hm⟩: ∃m,q2=2*m:=⟨q2/2,by omega⟩
    rw [hk,hm] at h1
    have h2:b-r2=2*(m*k):=by linarith
    have h3:(b-r2)%2=0:=by rw [h2];exact Zn 2 (m*k)
    omega
   ·rcases aq H hH b7 c5 with h| h
    ·right
     apply mul_left_cancel₀ g7
     linarith
    ·left;exact R2 H hH b7 c5 h
  ·refine ⟨z+1,by omega,λ H hH b7 c5↦ ?_⟩
   rcases aq H hH b7 c5 with h| h
   ·exact absurd ⟨-(H.sum id),by linarith⟩ hQ
   ·left;exact R2 H hH b7 c5 h
 ·exfalso
  have R1: ∀H⊆E,H.card=4→L H→w-b= -(4*r2+q2*H.sum id):=by
   intro H hH b7 c5
   rcases aq H hH b7 c5 with h| ⟨z',dw,-⟩
   ·exact h
   ·exact absurd ⟨z',by linarith⟩ hP
  have e1:=R1 H1 cm az bl
  have e2:=R1 H2 dr co cp
  exact c6 (mul_left_cancel₀ g7 (by linarith))
lemma zP {x y:ℤ} (h:x<y):2*x<2*y:=by omega
lemma xF {p q r u v:ℤ} (h:u≠v):p+q+r+(2*u+1)≠p+q+r+(2*v+1):=
 λ e↦h (by omega)
lemma zO {C D:Finset ℤ} {u v t y:ℤ} (hu:2*u∈C) (hv:2*v∈C) (ht:2*t∈C)
  (hy:2*y+1∈D) (i9:u≠v) (cg:u≠t) (cf:v≠t):
  ({2*u,2*v,2*t,2*y+1}:Finset ℤ)⊆C∪D∧
   ({2*u,2*v,2*t,2*y+1}:Finset ℤ).card=4∧
   L ({2*u,2*v,2*t,2*y+1}:Finset ℤ):=
 ⟨Qe            (Qj             _ hu) (Qe            (Qj             _ hv)
   (Qe (Qj _ ht) (QC.2 (Qh _ hy)))),
  zf (ze i9) (ze cg) (zl u y) (ze cf)
   (zl v y) (zl t y),
  zB i9 cg cf⟩
lemma x7 {u v t y:ℤ} (i9:u≠v) (cg:u≠t) (cf:v≠t):
  ({2*u,2*v,2*t,2*y+1}:Finset ℤ).sum id=2*u+2*v+2*t+(2*y+1):=
 xM (ze i9) (ze cg) (zl u y) (ze cf) (zl v y)
  (zl t y)
lemma yN {u v t y z s:ℤ} (i9:u≠v) (cg:u≠t) (cf:v≠t)
  (bd:(z+s)%2=1)
  (h:I {2*u,2*v,2*t,2*y+1} (-2) z∨
   ({2*u,2*v,2*t,2*y+1}:Finset ℤ).sum id=s):
  (z%2=0→(z= -(2*u+2*v)∨z= -(2*u+2*t)∨z= -(2*v+2*t))∨
    2*u+2*v+2*t+(2*y+1)=s)∧
  (z%2=1→z∈({-(2*u+(2*y+1)),-(2*v+(2*y+1)),-(2*t+(2*y+1)),
   2*u-2*v-2*t-(2*y+1),2*v-2*u-2*t-(2*y+1),
   2*t-2*u-2*v-(2*y+1),(2*y+1)-2*u-2*v-2*t}:Finset ℤ)):=by
 rcases h with h| h
 ·have k:=xt (ze i9) (ze cg) (zl u y) (ze cf)
   (zl v y) (zl t y) h
  clear h bd i9 cg cf
  simp only [mem_insert,mem_singleton]
  rcases k with k| k| k| k| k| k| k| k| k| k
  ·exact ⟨λ _↦Or.inl (Or.inl k),λ hz↦absurd hz (by omega)⟩
  ·exact ⟨λ _↦Or.inl (Or.inr (Or.inl k)),λ hz↦absurd hz (by omega)⟩
  ·exact ⟨λ hz↦absurd hz (by omega),λ _↦Or.inl k⟩
  ·exact ⟨λ _↦Or.inl (Or.inr (Or.inr k)),λ hz↦absurd hz (by omega)⟩
  ·exact ⟨λ hz↦absurd hz (by omega),λ _↦Or.inr (Or.inl k)⟩
  ·exact ⟨λ hz↦absurd hz (by omega),λ _↦Or.inr (Or.inr (Or.inl k))⟩
  ·exact ⟨λ hz↦absurd hz (by omega),λ _↦Or.inr (Or.inr (Or.inr (Or.inl k)))⟩
  ·exact ⟨λ hz↦absurd hz (by omega),
    λ _↦Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))⟩
  ·exact ⟨λ hz↦absurd hz (by omega),
    λ _↦Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k)))))⟩
  ·exact ⟨λ hz↦absurd hz (by omega),
    λ _↦Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k)))))⟩
 ·rw [x7 i9 cg cf] at h
  clear i9 cg cf
  exact ⟨λ _↦Or.inr h,λ hz↦absurd hz (by omega)⟩
lemma xL {a b c d y z s:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c)
  (T1:(z= -(2*b+2*c)∨z= -(2*b+2*d)∨z= -(2*c+2*d))∨
   2*b+2*c+2*d+(2*y+1)=s)
  (T2:(z= -(2*a+2*c)∨z= -(2*a+2*d)∨z= -(2*c+2*d))∨
   2*a+2*c+2*d+(2*y+1)=s)
  (T3:(z= -(2*a+2*b)∨z= -(2*a+2*d)∨z= -(2*b+2*d))∨
   2*a+2*b+2*d+(2*y+1)=s)
  (T4:(z= -(2*a+2*b)∨z= -(2*a+2*c)∨z= -(2*b+2*c))∨
   2*a+2*b+2*c+(2*y+1)=s):
  z= -(2*a+2*d):=by
 rcases T1 with (h1| h1| h1)| h1
 ·linarith
 ·rcases T2 with (h2| h2| h2)| h2
  ·linarith
  ·exact h2
  ·linarith
  ·rcases T4 with (h4| h4| h4)| h4<;>linarith
 ·rcases T3 with (h3| h3| h3)| h3
  ·linarith
  ·exact h3
  ·linarith
  ·rcases T4 with (h4| h4| h4)| h4<;>linarith
 ·rcases T2 with (h2| h2| h2)| h2
  ·rcases T3 with (h3| h3| h3)| h3
   ·linarith
   ·exact h3
   ·linarith
   ·linarith
  ·exact h2
  ·rcases T3 with (h3| h3| h3)| h3
   ·linarith
   ·exact h3
   ·linarith
   ·linarith
  ·linarith
lemma ky {C D:Finset ℤ} (eC: ∀z∈C,z%2=0) (oD: ∀z∈D,z%2=1)
  (fC:Free 4 C) (g6:D.card≤C.card) (h5:5≤C.card+D.card) (cC:C.card≤4):
  ∃Se So:Finset ℤ,(4≤C.card→Se.card≤1)∧Se.card≤3∧So.card≤7∧
   ∀z s:ℤ,(z+s)%2=1→
    (∀H⊆C∪D,H.card=4→L H→I H (-2) z∨H.sum id=s)→
    (z%2=0→z∈Se)∧(z%2=1→z∈So):=by
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·obtain ⟨a,b,c,d,b9,c7,d5,hC⟩:=zI eC h4
  have g8:=b9.trans c7
  have i5:=c7.trans d5
  have i8:=b9.trans i5
  have i2:a+d=b+c:=by
   by_contra c6
   exact fC C (QK _) h4 (hC▸(zw (zP b9) (zP c7)
    (zP d5)).mpr λ e↦c6 (by linarith only [e]))
  obtain ⟨y0,s6⟩:=Q0.mp (show 0<D.card by omega)
  obtain ⟨y,rfl⟩: ∃y,y0=2*y+1:=⟨y0/2,by have:=oD y0 s6;omega⟩
  have ma:2*a∈C:=by rw [hC];exact Qn _ _
  have mb:2*b∈C:=by rw [hC];exact Qg (Qn _ _)
  have mc:2*c∈C:=by
   rw [hC];exact Qg (Qg (Qn _ _))
  have md:2*d∈C:=by
   rw [hC]
   exact Qg (Qg (Qg (Qs _)))
  refine ⟨{-(2*a+2*d)},{-(2*a+(2*y+1)),-(2*b+(2*y+1)),
   -(2*c+(2*y+1)),2*a-2*b-2*c-(2*y+1),2*b-2*a-2*c-(2*y+1),
   2*c-2*a-2*b-(2*y+1),(2*y+1)-2*a-2*b-2*c},
   λ _↦(Q8 _).le,(Q8 _).trans_le (by norm_num),
   zs _ _ _ _ _ _ _, ?_⟩
  intro z s bd hH
  have P1:=zO mb mc md s6 c7.ne i5.ne d5.ne
  have P2:=zO ma mc md s6 g8.ne i8.ne d5.ne
  have P3:=zO ma mb md s6 b9.ne i8.ne i5.ne
  have P4:=zO ma mb mc s6 b9.ne g8.ne c7.ne
  have V1:=yN c7.ne i5.ne d5.ne bd (hH _ P1.1 P1.2.1 P1.2.2)
  have V2:=yN g8.ne i8.ne d5.ne bd (hH _ P2.1 P2.2.1 P2.2.2)
  have V3:=yN b9.ne i8.ne i5.ne bd (hH _ P3.1 P3.2.1 P3.2.2)
  have V4:=yN b9.ne g8.ne c7.ne bd (hH _ P4.1 P4.2.1 P4.2.2)
  exact ⟨λ hz↦mem_singleton.2
   (xL b9 c7 d5 i2 (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)),V4.2⟩
 ·obtain ⟨a1,a2,a3,b6,b8,hC⟩:=zM eC h3
  obtain ⟨y1,y2,hy,t6,av⟩:=yC oD (by omega)
  have d6:=b6.trans b8
  have m1:2*a1∈C:=by rw [hC];exact Qn _ _
  have m2:2*a2∈C:=by rw [hC];exact Qg (Qn _ _)
  have m3:2*a3∈C:=by
   rw [hC];exact Qg (Qg (Qs _))
  refine ⟨{-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)},
   {-(2*a1+(2*y1+1)),-(2*a2+(2*y1+1)),-(2*a3+(2*y1+1)),
    2*a1-2*a2-2*a3-(2*y1+1),2*a2-2*a1-2*a3-(2*y1+1),
    2*a3-2*a1-2*a2-(2*y1+1),(2*y1+1)-2*a1-2*a2-2*a3},
   λ h↦absurd h (by rw [h3];norm_num),zG _ _ _,zs _ _ _ _ _ _ _,
   ?_⟩
  intro z s bd hH
  have P1:=zO m1 m2 m3 t6 b6.ne d6.ne b8.ne
  have P2:=zO m1 m2 m3 av b6.ne d6.ne b8.ne
  have V1:=yN b6.ne d6.ne b8.ne bd (hH _ P1.1 P1.2.1 P1.2.2)
  have V2:=yN b6.ne d6.ne b8.ne bd (hH _ P2.1 P2.2.1 P2.2.2)
  refine ⟨λ hz↦ ?_,V1.2⟩
  simp only [mem_insert,mem_singleton]
  rcases V1.1 hz with h1| h1
  ·exact h1
  ·rcases V2.1 hz with h2| h2
   ·exact h2
   ·exact absurd (h1.trans h2.symm) (xF hy)
theorem qm {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (uf:5≤A.card)
  (oB: ∀x∈B,x%2=1) (hB2:2≤B.card) (h9:9≤A.card+B.card)
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   w-b= -H.sum id∨I H (-2) (w+b)):
  Q.card≤6∧(4≤B.card→Q.card≤4):=by
 obtain ⟨C,D,r2,q2,cs,eC,oD,cb,gf,g6,f6,bm,d8⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=d8 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have g7:q2≠0:=cs.ne'
 obtain ⟨c0,s8⟩:=cb
 obtain ⟨d0,cw⟩:=gf
 have rq:zX r2 q2 c0∈A:=by
  rw [bm];exact Q3 (zX r2 q2) (Qj _ s8)
 have rp:zX r2 q2 d0∈A:=by
  rw [bm];exact Q3 (zX r2 q2) (Qh _ cw)
 obtain ⟨k,hk⟩: ∃k,c0=2*k:=⟨c0/2,by have:=eC c0 s8;omega⟩
 obtain ⟨j,hj⟩: ∃j,d0=2*j+1:=⟨d0/2,by have:=oD d0 cw;omega⟩
 have e1:=eA _ rq
 have e2:=eA _ rp
 simp only [zX] at e1 e2
 rw [hk,show q2*(2*k)=2*(q2*k) by ring] at e1
 rw [hj,show q2*(2*j+1)=q2+2*(q2*j) by ring] at e2
 have mi:r2%2=0:=by omega
 have gr:q2%2=0:=by omega
 have jl:Disjoint C D:=Qa.mpr λ x hx m8↦ by
  have:=eC x hx;have:=oD x m8;omega
 have a76:(C∪D).card=A.card:=by rw [Qk jl];omega
 obtain ⟨H1,cm,H2,dr,az,co,bl,cp,c6⟩:=
  zy (by omega:5≤(C∪D).card)
 have aq: ∀w∈Q,∀b∈B,∀H⊆C∪D,H.card=4→L H→
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z':=by
  intro w hw b hb H hH b7 c5
  have jv:H.image (zX r2 q2)⊆A:=by rw [bm];exact Qt hH
  rcases hQ w hw _ jv (by rw [z4 g7,b7]) ((zd g7).mpr c5) b hb
   with h| h
  ·left
   rw [zk g7,b7] at h
   push_cast at h
   linarith
  ·right
   obtain ⟨z',dw,hf⟩:=(z9 g7).mp h
   exact ⟨z',by linarith,hf⟩
 have bg: ∀w∈Q,∀b∈B,q2∣(w+b+2*r2)∧
   ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H⊆C∪D,H.card=4→L H→I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=
  λ   w hw b hb↦ qD cs gr mi (oB b hb) cm dr az co bl cp c6
   (λ H hH b7 c5↦ aq w hw b hb H hH b7 c5)
 obtain ⟨Se,So,oa,fz,nf,hz⟩:=ky eC oD fC g6 (by omega) cC
 rcases Q.eq_empty_or_nonempty with js| ⟨w0,dk⟩
 ·rw [js,QE];exact ⟨by omega,λ _↦ by omega⟩
 obtain ⟨b1,s9⟩:=Q0.mp (show 0<B.card by omega)
 have bw: ∀b∈B,q2∣(b-b1):=by
  intro b hb
  have:=QH (bg w0 dk b hb).1 (bg w0 dk b1 s9).1
  rwa [show w0+b+2*r2-(w0+b1+2*r2)=b-b1 by ring] at this
 have g5: ∀x:ℤ,q2∣x→q2*(x/q2)=x:=fun x hx=>Qv hx
 set T:=Q.image (λ w↦ (w+b1+2*r2)/q2) with nz
 set D':=B.image (λ b↦ (b-b1)/q2) with a74
 have jr:T.card=Q.card:=by
  refine card_image_of_injOn (λ w hw w' r4 he↦ ?_)
  have h1:=g5 _ (bg w hw b1 s9).1
  have h2:=g5 _ (bg w' r4 b1 s9).1
  rw [he] at h1
  linarith
 have g9:D'.card=B.card:=by
  refine card_image_of_injOn (λ b hb b' b5 he↦ ?_)
  have h1:=g5 _ (bw b hb)
  have h2:=g5 _ (bw b' b5)
  rw [he] at h1
  linarith
 have a6: ∀w∈Q,∀b∈B,
   (w+b1+2*r2)/q2+(b-b1)/q2=(w+b+2*r2)/q2:=by
  intro w hw b hb
  have h1:=g5 _ (bg w hw b1 s9).1
  have h2:=g5 _ (bw b hb)
  have h3:=g5 _ (bg w hw b hb).1
  apply mul_left_cancel₀ g7
  rw [mul_add]
  linarith
 have he: ∀t∈T,∀d∈D',(t+d)%2=0→t+d∈Se:=by
  intro t ht d hd i7
  obtain ⟨w,hw,rfl⟩:=Qd.mp ht
  obtain ⟨b,hb,rfl⟩:=Qd.mp hd
  rw [a6 w hw b hb] at i7⊢
  obtain ⟨-,s,hs,hH⟩:=bg w hw b hb
  exact (hz _ s hs hH).1 i7
 have ho: ∀t∈T,∀d∈D',(t+d)%2=1→t+d∈So:=by
  intro t ht d hd i7
  obtain ⟨w,hw,rfl⟩:=Qd.mp ht
  obtain ⟨b,hb,rfl⟩:=Qd.mp hd
  rw [a6 w hw b hb] at i7⊢
  obtain ⟨-,s,hs,hH⟩:=bg w hw b hb
  exact (hz _ s hs hH).2 i7
 obtain ⟨k4,k3,k2⟩:=wI he ho nf
 rw [jr,g9] at*
 refine ⟨?_,λ h4↦ k4 fz h4⟩
 rcases (show 4≤B.card∨B.card=3∨B.card=2 by omega) with h| h| h
 ·have:=k4 fz h;omega
 ·exact k3 fz (by omega)
 ·
  exact k2 (oa (by omega)) (by omega)
theorem kv {Y V:Finset ℤ} (fY:Free 5 Y) (h5:Y.card=5)
  (hV: ∀v∈V,∀H⊆Y,H.card=4→L H→I H 3 v):V.card≤3:=by
 obtain ⟨C,D,r,q,hq,eC,oD,cb,gf,g6,f6,hY,d8⟩:=
  zp (by omega:2≤Y.card)
 obtain ⟨fC,-⟩:=d8 4 fY
 have cC:=zg fC
 have g7:q≠0:=hq.ne'
 by_contra hV4
 obtain ⟨V4,c15,c16⟩:=Qz (show 4≤V.card by omega)
 obtain ⟨v1,v2,v3,v4,b6,b8,j6,hV4⟩:=zx c16
 have mV: ∀v,v=v1∨v=v2∨v=v3∨v=v4→v∈V:=by
  intro v hv;apply c15;rw [hV4];simp only [mem_insert,mem_singleton];exact hv
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·obtain ⟨a,b,c,d,b9,c7,d5,hC⟩:=zI eC h4
  have i2:a+d=b+c:=by
   by_contra c6
   exact fC C (QK _) h4 (hC▸(zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨y0,s6⟩:=gf
  obtain ⟨y,rfl⟩: ∃y,y0=2*y+1:=⟨y0/2,by have:=oD y0 s6;omega⟩
  have sub: ∀u v t:ℤ,u∈C→v∈C→t∈C→
    ({u,v,t,2*y+1}:Finset ℤ)⊆C∪D:=by
   intro u v t hu hv ht x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact Qj _ hu
   ·exact Qj _ hv
   ·exact Qj _ ht
   ·exact Qh _ s6
  have mC: ∀x,x=2*a∨x=2*b∨x=2*c∨x=2*d→x∈C:=by
   intro x hx;rw [hC];simp only [mem_insert,mem_singleton];exact hx
  have key: ∀v∈V,∃w,v=3*r+q*w∧w=2*y+1+2*(a+d):=by
   intro v hv
   obtain ⟨w,hw,j0⟩:=zL g7 hY (hV v hv) (H0:={2*a,2*b,2*c,2*y+1})
    (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega))
   refine ⟨w,hw,wS b9 c7 d5 i2 ?_ ?_ ?_ ?_⟩
   ·exact j0 _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
   ·exact j0 _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
   ·exact j0 _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
   ·exact j0 _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
  obtain ⟨w1,e1,f1⟩:=key v1 (mV _ (by tauto))
  obtain ⟨w2,e2,f2⟩:=key v2 (mV _ (by tauto))
  rw [f1] at e1
  rw [f2] at e2
  linarith
 ·obtain ⟨a1,a2,a3,a86,a85,hC⟩:=zM eC h3
  obtain ⟨y1,y2,hy,t6,av⟩:=yC oD (by omega)
  have sub: ∀yy,2*yy+1∈D→
    ({2*a1,2*a2,2*a3,2*yy+1}:Finset ℤ)⊆C∪D:=by
   intro yy ah x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact Qj _ (by rw [hC];simp)
   ·exact Qj _ (by rw [hC];simp)
   ·exact Qj _ (by rw [hC];simp)
   ·exact Qh _ ah
  have key: ∀v∈V,∃w,v=3*r+q*w∧I {2*a1,2*a2,2*a3,2*y1+1} 3 w∧
    I {2*a1,2*a2,2*a3,2*y2+1} 3 w:=by
   intro v hv
   obtain ⟨w,hw,j0⟩:=zL g7 hY (hV v hv) (sub y1 t6)
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega))
   exact ⟨w,hw,j0 _ (sub y1 t6)
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega)),j0 _ (sub y2 av)
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega))⟩
  obtain ⟨w1,e1,f1,g1⟩:=key v1 (mV _ (by tauto))
  obtain ⟨w2,e2,f2,g2⟩:=key v2 (mV _ (by tauto))
  obtain ⟨w3,e3,f3,g3⟩:=key v3 (mV _ (by tauto))
  obtain ⟨w4,e4,f4,g4⟩:=key v4 (mV _ (by tauto))
  have dne: ∀{x x' y y':ℤ},x<x'→x=3*r+q*y→x'=3*r+q*y'→y≠y':=
   λ ax hx m8 ah↦ by rw [ah] at hx;linarith
  refine ww (a1:=a1) (a2:=a2) (a3:=a3) (y1:=y1) (y2:=y2)
   (by omega) (by omega) (by omega) hy (λ w hw↦ ?_)
   (dne b6 e1 e2) (dne (by omega) e1 e3) (dne (by omega) e1 e4) (dne b8 e2 e3)
   (dne (by omega) e2 e4) (dne j6 e3 e4)
  rcases hw with rfl| rfl| rfl| rfl
  ·exact ⟨f1,g1⟩
  ·exact ⟨f2,g2⟩
  ·exact ⟨f3,g3⟩
  ·exact ⟨f4,g4⟩
lemma zN {H V:Finset ℤ} (hH:H.card=4) (hV: ∀v∈V,I H 3 v):
  V.card≤4:=by
 have h3:((H.card:ℤ)-1)=3:=by rw [hH];norm_num
 have f9:V⊆H.image (λ h↦ H.sum id-h):=by
  intro v hv
  obtain ⟨g,hg,he⟩:=yR (G:=H) (by rw [h3];exact hV v hv)
  exact Qd.mpr ⟨g,hg,he.symm⟩
 exact (Qo f9).trans (Q7.trans hH.le)
theorem kz {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fA:Free 5 A) (fB:Free 5 B) (g6:B.card≤A.card) (p9:B.Nonempty)
  (h9:9≤A.card+B.card)
  (hQ: ∀w∈Q,∀G⊆A∪B,G.card=5→L G→I G (-3) w):
  Q.card+A.card+B.card≤16∧
   (11≤A.card+B.card→Q.card+A.card+B.card≤15):=by
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨b0,j5⟩:=p9
 obtain ⟨a0,dq⟩:A.Nonempty:=Q0.mp (by omega)
 have i6: ∀H⊆A,∀x∈H,x%2=0%2:=fun H hH x hx=>by
  have:=eA x (hH hx);omega
 have p5: ∀H⊆B,∀x∈H,x%2=1%2:=fun H hH x hx=>by
  have:=oB x (hH hx);omega
 have ng:(Q.filter (λ w↦ w%2=0)).card+(Q.filter (λ w↦ ¬w%2=0)).card=
   Q.card:=Ql _
 have treeA: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   I H (-3) w∨I H (-4) (w-b)∨I H (-2) (w+b):=by
  intro w hw H hH b7 c5 b hb
  obtain ⟨u7,f7⟩:=zc (a:=b) (i6 H hH) (by have:=oB b hb;omega) c5
  have hf:=hQ w hw (insert b H)
   (Qe (Qh _ hb) (hH.trans Qx))
   (by rw [card_insert_of_notMem u7,b7]) f7
  rcases (z7 u7).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have treeB: ∀w∈Q,∀H⊆B,H.card=4→L H→ ∀a∈A,
   I H (-3) w∨I H (-4) (w-a)∨I H (-2) (w+a):=by
  intro w hw H hH b7 c5 a ha
  obtain ⟨ay,f7⟩:=zc (a:=a) (p5 H hH) (by have:=eA a ha;omega) c5
  have hf:=hQ w hw (insert a H)
   (Qe (Qj _ ha) (hH.trans Q6))
   (by rw [card_insert_of_notMem ay,b7]) f7
  rcases (z7 ay).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have cy: ∀w∈Q.filter (λ w↦ w%2=0),∀H⊆A,H.card=4→L H→
   I H 3 (-w):=by
  intro w hw H hH b7 c5
  obtain ⟨s7,dz⟩:=Qb.mp hw
  rcases treeA w s7 H hH b7 c5 b0 j5 with h| h| h
  ·simpa using yd h
  ·have:=z5 (i6 H hH) h;have:=oB b0 j5;omega
  ·have:=z5 (i6 H hH) h;have:=oB b0 j5;omega
 have ge: ∀w∈Q.filter (λ w↦ ¬w%2=0),∀H⊆B,H.card=4→L H→
   I H 3 (-w):=by
  intro w hw H hH b7 c5
  obtain ⟨s7,ix⟩:=Qb.mp hw
  rcases treeB w s7 H hH b7 c5 a0 dq with h| h| h
  ·simpa using yd h
  ·have:=z5 (p5 H hH) h;have:=eA a0 dq;omega
  ·have:=z5 (p5 H hH) h;have:=eA a0 dq;omega
 have jt: ∀w∈Q.filter (λ w↦ ¬w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
   w-b= -H.sum id∨I H (-2) (w+b):=by
  intro w hw H hH b7 c5 b hb
  obtain ⟨s7,ix⟩:=Qb.mp hw
  rcases treeA w s7 H hH b7 c5 b hb with h| h| h
  ·have:=z5 (i6 H hH) h;omega
  ·left
   have h':=yd h
   have h4: -(-4:ℤ)=(H.card:ℤ):=by rw [b7];norm_num
   rw [h4] at h'
   have:=zZ h'
   linarith
  ·exact Or.inr h
 have bQ0:(Q.filter (λ w↦ w%2=0)).card≤3∧
   (6≤A.card→(Q.filter (λ w↦ w%2=0)).card=0):=by
  have z6:6≤A.card→(Q.filter (λ w↦ w%2=0)).card=0:=by
   intro h6
   by_contra c6
   obtain ⟨w,hw⟩:=Q0.mp (QY c6)
   exact K1 fA h6 (v:= -w) (λ H hH b7 c5↦ cy w hw H hH b7 c5)
  refine ⟨?_,z6⟩
  rcases (show A.card=5∨6≤A.card by omega) with h| h
  ·have:=kv fA h (V:=(Q.filter (λ w↦ w%2=0)).image Neg.neg)
    (λ v hv H hH b7 c5↦ by
     obtain ⟨w,hw,rfl⟩:=Qd.mp hv
     exact cy w hw H hH b7 c5)
   rwa [Qf _ QF] at this
  ·rw [z6 h];omega
 have bQ1:(6≤B.card→(Q.filter (λ w↦ ¬w%2=0)).card=0)∧
   (B.card=5→(Q.filter (λ w↦ ¬w%2=0)).card≤3)∧
   (B.card≤4→(Q.filter (λ w↦ ¬w%2=0)).card≤6∧
    (B.card=4→(Q.filter (λ w↦ ¬w%2=0)).card≤4)):=by
  refine ⟨λ h6↦ ?_,λ h5↦ ?_,λ h4↦ ?_⟩
  ·by_contra c6
   obtain ⟨w,hw⟩:=Q0.mp (QY c6)
   exact K1 fB h6 (v:= -w) (λ H hH b7 c5↦ ge w hw H hH b7 c5)
  ·have:=kv fB h5 (V:=(Q.filter (λ w↦ ¬w%2=0)).image Neg.neg)
    (λ v hv H hH b7 c5↦ by
     obtain ⟨w,hw,rfl⟩:=Qd.mp hv
     exact ge w hw H hH b7 c5)
   rwa [Qf _ QF] at this
  ·have dn:=qm eA fA (by omega) oB (by omega) h9 jt
   by_cases rb:B.card=4∧L B
   ·have:=zN rb.1 (V:=(Q.filter (λ w↦ ¬w%2=0)).image Neg.neg)
     (λ v hv↦ by
      obtain ⟨w,hw,rfl⟩:=Qd.mp hv
      exact ge w hw B (QK _) rb.1 rb.2)
    rw [Qf _ QF] at this
    exact ⟨dn.1,λ _↦ this⟩
   ·exact ⟨dn.1,λ h↦ dn.2 (by omega)⟩
 obtain ⟨b0a,b0b⟩:=bQ0
 obtain ⟨b1a,b1b,b1c⟩:=bQ1
 rcases (show 6≤B.card∨B.card=5∨B.card=4∨B.card≤3 by omega) with h| h| h| h
 ·have:=b1a h;have:=b0b (by omega);exact ⟨by omega,λ _↦ by omega⟩
 ·have:=b1b h
  rcases (show A.card=5∨6≤A.card by omega) with ha| ha
  ·exact ⟨by omega,λ _↦ by omega⟩
  ·have:=b0b ha;exact ⟨by omega,λ _↦ by omega⟩
 ·have:=(b1c (by omega)).2 h
  rcases (show A.card=5∨6≤A.card by omega) with ha| ha
  ·exact ⟨by omega,λ _↦ by omega⟩
  ·have:=b0b ha;exact ⟨by omega,λ _↦ by omega⟩
 ·have:=(b1c (by omega)).1
  have:=b0b (by omega)
  exact ⟨by omega,λ _↦ by omega⟩
theorem wl {X P:Finset ℤ} (hX:Free 6 X) (h9:9≤X.card) (hP: ∀p∈P,kt X p):
  P.card+X.card≤16∧(11≤X.card→P.card+X.card≤15):=by
 obtain ⟨A,B,r,s,hs,eA,oB,ab,p9,g6,f6,s5,d8⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=d8 5 hX
 have cA:=z8 fA
 have i4:s≠0:=hs.ne'
 obtain ⟨H0,ai,ar,ba⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,j5⟩:=p9
 obtain ⟨fx,cq⟩:=zc (a:=b0) (c:=0)
  (λ x hx↦ by have:=eA x (ai hx);omega) (by have:=oB b0 j5;omega) ba
 have jz:insert b0 H0⊆A∪B:=
  Qe (Qh _ j5) (ai.trans Qx)
 have key: ∀p∈P,p= -3*r+s*((p+3*r)/s)∧
   ∀G⊆A∪B,G.card=5→L G→I G (-3) ((p+3*r)/s):=by
  intro p hp
  obtain ⟨w,hw,j0⟩:=zL i4 s5 (hP p hp) jz
   (by rw [card_insert_of_notMem fx,ar]) cq
  have r4:(p+3*r)/s=w:=by
   rw [show p+3*r=s*w by linarith]
   exact Q5 w i4
  rw [r4]
  exact ⟨by linarith,j0⟩
 have ng:(P.image (λ p↦ (p+3*r)/s)).card=P.card:=by
  refine card_image_of_injOn (λ p hp p' cu he↦ ?_)
  have h1:=(key p hp).1
  have h2:=(key p' cu).1
  rw [he] at h1
  linarith
 have:=kz eA oB fA fB g6 ⟨b0,j5⟩ (by omega) (Q:=P.image (λ p↦ (p+3*r)/s))
  (λ w hw G hG d9 f7↦ by
   obtain ⟨p,hp,rfl⟩:=Qd.mp hw
   exact (key p hp).2 G hG d9 f7)
 rw [ng] at this
 constructor
 ·omega
 ·intro h;have:=this.2 (by omega);omega
lemma qC {Y:Finset ℤ} (hY:Free 6 Y) (ft:10≤Y.card) {t:ℤ}
  (ht: ∀G⊆Y,G.card=5→L G→I G 4 t):False:=by
 rcases (show 11≤Y.card∨Y.card=10 by omega) with h| h
 ·exact kl hY h ht
 obtain ⟨A,B,r,q,hq,eA,oB,ab,p9,g6,f6,ru,d8⟩:=zp
  (by omega:2≤Y.card)
 obtain ⟨fA,fB⟩:=d8 5 hY
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨H0,ai,ar,ba⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,j5⟩:=p9
 have i7: ∀x∈H0,x%2=0%2:=fun x hx=>by have:=eA x (ai hx);omega
 obtain ⟨fx,cq⟩:=zc (a:=b0) i7 (by have:=oB b0 j5;omega) ba
 obtain ⟨t',-,i3⟩:=zL hq.ne' ru ht
  (H0:=insert b0 H0) (Qe (Qh _ j5) (ai.trans Qx))
  (by rw [card_insert_of_notMem fx,ar]) cq
 have tree: ∀H⊆A,H.card=4→L H→ ∀b∈B,I H 4 t'∨I H 3 (t'-b):=by
  intro H hH b7 c5 b hb
  have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
  obtain ⟨u7,f7⟩:=zc (a:=b) hp (by have:=oB b hb;omega) c5
  have hf:=i3 (insert b H) (Qe (Qh _ hb) (hH.trans Qx))
   (by rw [card_insert_of_notMem u7,b7]) f7
  rcases (z7 u7).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [b7] at this;norm_num at this
 rcases Qr t' with he| ho
 ·obtain ⟨D,hD,E,hE,g9,au,r8,db,c6⟩:=zy (by omega:5≤A.card)
  have key: ∀H⊆A,H.card=4→L H→t'=H.sum id:=by
   intro H hH b7 c5
   have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
   rcases tree H hH b7 c5 b0 j5 with h| h
   ·exact zZ (by rw [b7];exact h)
   ·have:=z5 hp h;have:=oB b0 j5;omega
  exact c6 ((key D hD g9 r8).symm.trans (key E hE au db))
 ·have odd3: ∀b∈B,∀H⊆A,H.card=4→L H→I H 3 (t'-b):=by
   intro b hb H hH b7 c5
   have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
   rcases tree H hH b7 c5 b hb with h| h
   ·have:=z5 hp h;omega
   ·exact h
  rcases (show 6≤A.card∨A.card=5 by omega) with hA| hA
  ·exact K1 fA hA (v:=t'-b0) (λ H hH b7 c5↦ odd3 b0 j5 H hH b7 c5)
  ·have:=kv fA hA (V:=B.image (λ b↦ t'-b)) (λ v hv H hH b7 c5↦ by
    obtain ⟨b,hb,rfl⟩:=Qd.mp hv
    exact odd3 b hb H hH b7 c5)
   rw [Qf _ (λ x y f8↦ by simpa using f8)] at this
   omega
lemma qw {a b c d y1 y2 t σ:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2)
  (F: ∀y,y=y1∨y=y2→
   (I {2*b,2*c,2*d,2*y+1} 3 t∨2*b+2*c+2*d+(2*y+1)=σ)∧
   (I {2*a,2*c,2*d,2*y+1} 3 t∨2*a+2*c+2*d+(2*y+1)=σ)∧
   (I {2*a,2*b,2*d,2*y+1} 3 t∨2*a+2*b+2*d+(2*y+1)=σ)∧
   (I {2*a,2*b,2*c,2*y+1} 3 t∨2*a+2*b+2*c+(2*y+1)=σ)):
  False:=by
 have key: ∀y,y=y1∨y=y2→t%2=1∧t-(2*y+1)=2*a+2*d:=by
  intro y ah
  obtain ⟨f1,f2,f3,f4⟩:=F y ah
  have V: ∀u v w:ℤ,u<v→v<w→
    (I {2*u,2*v,2*w,2*y+1} 3 t∨2*u+2*v+2*w+(2*y+1)=σ)→
    t=2*u+2*v+2*w∨t=2*v+2*w+(2*y+1)∨
     t=2*u+2*w+(2*y+1)∨t=2*u+2*v+(2*y+1)∨
     2*u+2*v+2*w+(2*y+1)=σ:=by
   intro u v w i9 bf h
   rcases h with h| h
   ·have:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
   ·exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have g1:=V b c d c7 d5 f1
  have g2:=V a c d (by omega) d5 f2
  have g3:=V a b d b9 (by omega) f3
  have g4:=V a b c b9 c7 f4
  clear f1 f2 f3 f4 V F hy
  rcases Qr t with ht| ht
  ·exfalso
   rcases g1 with g1| g1| g1| g1| g1<;>rcases g2 with g2| g2| g2| g2| g2<;>omega
  ·refine ⟨ht, ?_⟩
   rcases g1 with g1| g1| g1| g1| g1<;>rcases g2 with g2| g2| g2| g2| g2<;>omega
 have k1:=key y1 (Or.inl rfl)
 have k2:=key y2 (Or.inr rfl)
 omega
lemma q8 {a1 a2 a3 b1 b2 b3 t σ:ℤ} (b6:a1≠a2) (d6:a1≠a3) (b8:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3)
  (F: ∀b,b=b1∨b=b2∨b=b3→
   I {2*a1,2*a2,2*a3,2*b+1} 3 t∨2*a1+2*a2+2*a3+(2*b+1)=σ)
  (G: ∀a,a=a1∨a=a2∨a=a3→
   I {2*b1+1,2*b2+1,2*b3+1,2*a} 3 t∨
    (2*b1+1)+(2*b2+1)+(2*b3+1)+2*a=σ):
  t=2*a1+2*a2+2*a3∨t=(2*b1+1)+(2*b2+1)+(2*b3+1):=by
 rcases Qr t with ht| ht
 ·left
  have e: ∀b,b=b1∨b=b2∨b=b3→2*a1+2*a2+2*a3+(2*b+1)≠σ→
    t=2*a1+2*a2+2*a3:=by
   intro b hb hs
   rcases F b hb with h| h
   ·have:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
   ·exact absurd h hs
  by_cases hs:2*a1+2*a2+2*a3+(2*b1+1)=σ
  ·exact e b2 (by tauto) (by omega)
  ·exact e b1 (by tauto) hs
 ·right
  have e: ∀a,a=a1∨a=a2∨a=a3→
    (2*b1+1)+(2*b2+1)+(2*b3+1)+2*a≠σ→
    t=(2*b1+1)+(2*b2+1)+(2*b3+1):=by
   intro a ha hs
   rcases G a ha with h| h
   ·have:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
   ·exact absurd h hs
  by_cases hs:(2*b1+1)+(2*b2+1)+(2*b3+1)+2*a1=σ
  ·exact e a2 (by tauto) (by omega)
  ·exact e a1 (by tauto) hs
lemma vt {C D:Finset ℤ} {u v t x:ℤ} (hu:2*u+1∈D) (hv:2*v+1∈D)
  (ht:2*t+1∈D) (hx:2*x∈C) (i9:u≠v) (cg:u≠t) (cf:v≠t):
  ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ)⊆C∪D∧
   ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ).card=4∧
   L ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ):=
 ⟨Qe            (Qh              _ hu) (Qe            (Qh              _ hv)
   (Qe (Qh _ ht) (QC.2 (Qj _ hx)))),
  zf (zj i9) (zj cg) (zr x u) (zj cf)
   (zr x v) (zr x t),
  xj i9 cg cf⟩
lemma vu {u v t x:ℤ} (i9:u≠v) (cg:u≠t) (cf:v≠t):
  ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ).sum id=
   (2*u+1)+(2*v+1)+(2*t+1)+2*x:=
 xM (zj i9) (zj cg) (zr x u) (zj cf) (zr x v)
  (zr x t)
theorem ku {A Q:Finset ℤ} (fA:Free 5 A) (h6:6≤A.card)
  (hQ: ∀w∈Q,∃s,∀H⊆A,H.card=4→L H→I H 3 w∨H.sum id=s):
  Q.card≤2∧(A.card=7→Q.card=0):=by
 obtain ⟨C,D,r,q,hq,eC,oD,cb,gf,g6,f6,bm,d8⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=d8 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have g7:q≠0:=hq.ne'
 have jl:Disjoint C D:=Qa.mpr λ x hx m8↦ by
  have:=eC x hx;have:=oD x m8;omega
 have a76:(C∪D).card=A.card:=by rw [Qk jl];omega
 obtain ⟨H1,cm,H2,dr,az,co,bl,cp,c6⟩:=
  zy (by omega:5≤(C∪D).card)
 have sz: ∀w∈Q,∃t σ:ℤ,w=3*r+q*t∧
   ∀H⊆C∪D,H.card=4→L H→I H 3 t∨H.sum id=σ:=by
  intro w hw
  obtain ⟨s,hs⟩:=hQ w hw
  have img: ∀H⊆C∪D,H.card=4→L H→
    (∃t',w=3*r+q*t'∧I H 3 t')∨4*r+q*H.sum id=s:=by
   intro H hH b7 c5
   have jv:H.image (zX r q)⊆A:=by rw [bm];exact Qt hH
   rcases hs _ jv (by rw [z4 g7,b7]) ((zd g7).mpr c5) with
    h| h
   ·left
    obtain ⟨t',i3,hf⟩:=(z9 g7).mp h
    exact ⟨t',by linarith,hf⟩
   ·right
    rw [zk g7,b7] at h
    push_cast at h
    linarith
  obtain ⟨t,ht⟩: ∃t,w=3*r+q*t:=by
   rcases img H1 cm az bl with ⟨t',i3,-⟩| h1
   ·exact ⟨t',i3⟩
   rcases img H2 dr co cp with ⟨t',i3,-⟩| h2
   ·exact ⟨t',i3⟩
   exact absurd (mul_left_cancel₀ g7 (by linarith)) c6
  by_cases hd:q∣(s-4*r)
  ·obtain ⟨σ,hσ⟩:=hd
   refine ⟨t,σ,ht,λ H hH b7 c5↦ ?_⟩
   rcases img H hH b7 c5 with ⟨t',i3,hf⟩| h
   ·left
    have:t'=t:=mul_left_cancel₀ g7 (by linarith)
    rwa [this] at hf
   ·right
    exact mul_left_cancel₀ g7 (by linarith)
  ·refine ⟨t,0,ht,λ H hH b7 c5↦ ?_⟩
   rcases img H hH b7 c5 with ⟨t',i3,hf⟩| h
   ·left
    have:t'=t:=mul_left_cancel₀ g7 (by linarith)
    rwa [this] at hf
   ·exact absurd ⟨H.sum id,by linarith⟩ hd
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·
  obtain ⟨a,b,c,d,b9,c7,d5,hC⟩:=zI eC h4
  have g8:=b9.trans c7
  have i5:=c7.trans d5
  have i8:=b9.trans i5
  have i2:a+d=b+c:=by
   by_contra dh
   exact fC C (QK _) h4 (hC▸(zw (zP b9) (zP c7)
    (zP d5)).mpr λ e↦dh (by linarith only [e]))
  obtain ⟨y1,y2,hy,t6,av⟩:=yC oD (by omega)
  have ma:2*a∈C:=hC▸Qn _ _
  have mb:2*b∈C:=hC▸Qg (Qn _ _)
  have mc:2*c∈C:=hC▸Qg (Qg (Qn _ _))
  have md:2*d∈C:=
   hC▸Qg (Qg (Qg (Qs _)))
  have empty:Q= ∅ :=by
   rw [eq_empty_iff_forall_notMem]
   intro w hw
   obtain ⟨t,σ,-,j0⟩:=sz w hw
   refine qw (t:=t) (σ:=σ) b9 c7 d5 i2 hy (λ y ah↦ ?_)
   have gg:2*y+1∈D:=by rcases ah with rfl| rfl<;>assumption
   obtain ⟨s1,c1,a1⟩:=zO mb mc md gg c7.ne i5.ne d5.ne
   obtain ⟨s2,c2,a2⟩:=zO ma mc md gg g8.ne i8.ne d5.ne
   obtain ⟨s3,c3,a3⟩:=zO ma mb md gg b9.ne i8.ne i5.ne
   obtain ⟨s4,c4,a4⟩:=zO ma mb mc gg b9.ne g8.ne c7.ne
   rw [←x7 c7.ne i5.ne d5.ne,←x7 g8.ne i8.ne d5.ne,
    ←x7 b9.ne i8.ne i5.ne,←x7 b9.ne g8.ne c7.ne]
   exact ⟨j0 _ s1 c1 a1,j0 _ s2 c2 a2,j0 _ s3 c3 a3,j0 _ s4 c4 a4⟩
  rw [empty,QE]
  exact ⟨by omega,λ _↦ rfl⟩
 ·
  have bk:D.card=3:=by omega
  obtain ⟨a1,a2,a3,b6,b8,hC⟩:=zM eC h3
  obtain ⟨b1,b2,b3,g12,g23,hD⟩:=ym oD bk
  have d6:=b6.trans b8
  have g13:=g12.trans g23
  have mC: ∀a,a=a1∨a=a2∨a=a3→2*a∈C:=by
   rintro a (rfl| rfl| rfl)<;>rw [hC]
   ·exact Qn _ _
   ·exact Qg (Qn _ _)
   ·exact Qg (Qg (Qs _))
  have mD: ∀b,b=b1∨b=b2∨b=b3→2*b+1∈D:=by
   rintro b (rfl| rfl| rfl)<;>rw [hD]
   ·exact Qn _ _
   ·exact Qg (Qn _ _)
   ·exact Qg (Qg (Qs _))
  have f9:Q⊆{3*r+q*(2*a1+2*a2+2*a3),
    3*r+q*((2*b1+1)+(2*b2+1)+(2*b3+1))}:=by
   intro w hw
   obtain ⟨t,σ,ht,j0⟩:=sz w hw
   have key:=q8 (t:=t) (σ:=σ) b6.ne d6.ne b8.ne g12.ne g13.ne g23.ne
    (λ   b hb↦by
     obtain ⟨s,c,f⟩:=zO (mC _ (.inl rfl)) (mC _ (.inr (.inl rfl)))
      (mC _ (.inr (.inr rfl))) (mD b hb) b6.ne d6.ne b8.ne
     rw [←x7 b6.ne d6.ne b8.ne]
     exact j0 _ s c f)
    (λ   a ha↦by
     obtain ⟨s,c,f⟩:=vt (mD _ (.inl rfl)) (mD _ (.inr (.inl rfl)))
      (mD _ (.inr (.inr rfl))) (mC a ha) g12.ne g13.ne g23.ne
     rw [←vu g12.ne g13.ne g23.ne]
     exact j0 _ s c f)
   simp only [mem_insert,mem_singleton]
   rcases key with h| h
   ·left;rw [ht,h]
   ·right;rw [ht,h]
  refine ⟨(Qo f9).trans (card_le_two),λ h7↦ by omega⟩
lemma xw (a b c d:Finset ℤ):
  ({a,b,c,d}:Finset (Finset ℤ)).card≤4:=by
 have:({a,b,c,d}:Finset (Finset ℤ))=[a,b,c,d].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
lemma wn {T D Se So:Finset ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Se)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈So) (nf:So.card≤7):
  (Se.card≤3→4≤D.card→T.card≤4)∧(Se.card≤3→3≤D.card→T.card≤6)∧
  (Se.card≤1→2≤D.card→T.card≤6)∧(Se.card≤1→3≤D.card→T.card≤5):=by
 have hT:(T.filter (λ t↦ t%2=0)).card+(T.filter (λ t↦ ¬t%2=0)).card=
   T.card:=Ql _
 have hD:(D.filter (λ t↦ t%2=0)).card+(D.filter (λ t↦ ¬t%2=0)).card=
   D.card:=Ql _
 have k1:(D.filter (λ t↦ t%2=0)).Nonempty→
   (T.filter (λ t↦ t%2=0)).card+(D.filter (λ t↦ t%2=0)).card≤Se.card+1∨
   (T.filter (λ t↦ t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact he t r7 d j4 (by omega))
 have k2:(D.filter (λ t↦ ¬t%2=0)).Nonempty→
   (T.filter (λ t↦ t%2=0)).card+(D.filter (λ t↦ ¬t%2=0)).card≤
    So.card+1∨(T.filter (λ t↦ t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact ho t r7 d j4 (by omega))
 have k3:(D.filter (λ t↦ t%2=0)).Nonempty→
   (T.filter (λ t↦ ¬t%2=0)).card+(D.filter (λ t↦ t%2=0)).card≤
    So.card+1∨(T.filter (λ t↦ ¬t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact ho t r7 d j4 (by omega))
 have k4:(D.filter (λ t↦ ¬t%2=0)).Nonempty→
   (T.filter (λ t↦ ¬t%2=0)).card+(D.filter (λ t↦ ¬t%2=0)).card≤
    Se.card+1∨(T.filter (λ t↦ ¬t%2=0)).card=0:=fun c6=>
  y6 c6 (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact he t r7 d j4 (by omega))
 generalize (T.filter (λ t↦ t%2=0)).card=te at hT k1 k2
 generalize (T.filter (λ t↦ ¬t%2=0)).card=tod at hT k3 k4
 rcases (D.filter (λ t↦ t%2=0)).eq_empty_or_nonempty with z1| p1<;>
  rcases (D.filter (λ t↦ ¬t%2=0)).eq_empty_or_nonempty with z2| p2
 ·simp only [z1,z2,QE] at hD
  exact ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
 ·have a2:=k2 p2
  have a4:=k4 p2
  simp only [z1,QE] at hD
  exact ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
 ·have a1:=k1 p1
  have a3:=k3 p1
  simp only [z2,QE] at hD
  exact ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
 ·have a1:=k1 p1
  have a2:=k2 p2
  have a3:=k3 p1
  have a4:=k4 p2
  have q1:=Q0.mpr p1
  have q2:=Q0.mpr p2
  exact ⟨λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega,λ _ h↦ by omega⟩
lemma qn {P:Finset ℤ→Prop} {r2 q2 w b:ℤ} (cs:0<q2) (gr:q2%2=0)
  (mi:r2%2=0) (hb:b%2=1)
  {H1 H2:Finset ℤ} (cz:P H1) (hP2:P H2) (c6:H1.sum id≠H2.sum id)
  (aq: ∀H,P H→
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z'):
  q2∣(w+b+2*r2)∧ ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H,P H→I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=by
 have g7:q2≠0:=cs.ne'
 by_cases hP:q2∣(w+b+2*r2)
 ·refine ⟨hP, ?_⟩
  obtain ⟨z,hz⟩:=hP
  have un:(w+b+2*r2)/q2=z:=by rw [hz];exact Q5 z g7
  rw [un]
  have R2: ∀H,(∃z',w+b= -2*r2+q2*z'∧I H (-2) z')→I H (-2) z:=by
   rintro H ⟨z',dw,hf⟩
   have:z'=z:=mul_left_cancel₀ g7 (by linarith)
   rwa [this] at hf
  by_cases hQ:q2∣(w-b+4*r2)
  ·obtain ⟨y,hy⟩:=hQ
   refine ⟨-y, ?_,λ H hH↦ ?_⟩
   ·have h1:q2*(z-y)=2*b-2*r2:=by linarith
    by_contra i7
    obtain ⟨k,hk⟩: ∃k,z-y=2*k:=⟨(z-y)/2,by omega⟩
    obtain ⟨m,hm⟩: ∃m,q2=2*m:=⟨q2/2,by omega⟩
    rw [hk,hm] at h1
    have h2:b-r2=2*(m*k):=by linarith
    have h3:(b-r2)%2=0:=by rw [h2];exact Zn 2 (m*k)
    omega
   ·rcases aq H hH with h| h
    ·right
     apply mul_left_cancel₀ g7
     linarith
    ·left;exact R2 H h
  ·refine ⟨z+1,by omega,λ H hH↦ ?_⟩
   rcases aq H hH with h| h
   ·exact absurd ⟨-(H.sum id),by linarith⟩ hQ
   ·left;exact R2 H h
 ·exfalso
  have R1: ∀H,P H→w-b= -(4*r2+q2*H.sum id):=by
   intro H hH
   rcases aq H hH with h| ⟨z',dw,-⟩
   ·exact h
   ·exact absurd ⟨z',by linarith⟩ hP
  have e1:=R1 H1 cz
  have e2:=R1 H2 hP2
  exact c6 (mul_left_cancel₀ g7 (by linarith))
lemma wT {u v p q r:ℤ} (h:u≠v):2*u+p+q+r≠2*v+p+q+r:=
 λ e↦h (by omega)
lemma ke {C D:Finset ℤ} (eC: ∀z∈C,z%2=0) (oD: ∀z∈D,z%2=1)
  (fC:Free 4 C) (g6:D.card≤C.card) (h5:5≤C.card+D.card) (cC:C.card≤4):
  ∃(Se So:Finset ℤ) (F:Finset (Finset ℤ)),(4≤C.card→Se.card≤1)∧Se.card≤3∧
   So.card≤7∧F.card≤4∧(∀H∈F,H⊆C∪D∧H.card=4∧L H)∧
   (∃H1∈F,∃H2∈F,H1.sum id≠H2.sum id)∧
   ∀z s:ℤ,(z+s)%2=1→(∀H∈F,I H (-2) z∨H.sum id=s)→
    (z%2=0→z∈Se)∧(z%2=1→z∈So):=by
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·obtain ⟨a,b,c,d,b9,c7,d5,hC⟩:=zI eC h4
  have g8:=b9.trans c7
  have i5:=c7.trans d5
  have i8:=b9.trans i5
  have i2:a+d=b+c:=by
   by_contra c6
   exact fC C (QK _) h4 (hC▸(zw (zP b9) (zP c7)
    (zP d5)).mpr λ e↦c6 (by linarith only [e]))
  obtain ⟨y0,s6⟩:=Q0.mp (show 0<D.card by omega)
  obtain ⟨y,rfl⟩: ∃y,y0=2*y+1:=⟨y0/2,by have:=oD y0 s6;omega⟩
  have ma:2*a∈C:=by rw [hC];exact Qn _ _
  have mb:2*b∈C:=by rw [hC];exact Qg (Qn _ _)
  have mc:2*c∈C:=by
   rw [hC];exact Qg (Qg (Qn _ _))
  have md:2*d∈C:=by
   rw [hC]
   exact Qg (Qg (Qg (Qs _)))
  refine ⟨{-(2*a+2*d)},{-(2*a+(2*y+1)),-(2*b+(2*y+1)),
   -(2*c+(2*y+1)),2*a-2*b-2*c-(2*y+1),2*b-2*a-2*c-(2*y+1),
   2*c-2*a-2*b-(2*y+1),(2*y+1)-2*a-2*b-2*c},
   {{2*b,2*c,2*d,2*y+1},{2*a,2*c,2*d,2*y+1},
    {2*a,2*b,2*d,2*y+1},{2*a,2*b,2*c,2*y+1}},
   λ _↦(Q8 _).le,(Q8 _).trans_le (by norm_num),
   zs _ _ _ _ _ _ _,xw _ _ _ _, ?_,
   ⟨{2*b,2*c,2*d,2*y+1},Qn _ _,{2*a,2*c,2*d,2*y+1},
    Qg (Qn _ _),by
    rw [x7 c7.ne i5.ne d5.ne,x7 g8.ne i8.ne d5.ne];exact wT b9.ne'⟩,
   ?_⟩
  ·intro H hH
   simp only [mem_insert,mem_singleton] at hH
   rcases hH with rfl| rfl| rfl| rfl
   ·exact zO mb mc md s6 c7.ne i5.ne d5.ne
   ·exact zO ma mc md s6 g8.ne i8.ne d5.ne
   ·exact zO ma mb md s6 b9.ne i8.ne i5.ne
   ·exact zO ma mb mc s6 b9.ne g8.ne c7.ne
  intro z s bd hH
  have V1:=yN c7.ne i5.ne d5.ne bd (hH _ (Qn _ _))
  have V2:=yN g8.ne i8.ne d5.ne bd (hH _ (Qg (Qn _ _)))
  have V3:=yN b9.ne i8.ne i5.ne bd
   (hH _ (Qg (Qg (Qn _ _))))
  have V4:=yN b9.ne g8.ne c7.ne bd
   (hH _ (Qg (Qg (Qg (Qs _)))))
  exact ⟨λ hz↦mem_singleton.2
   (xL b9 c7 d5 i2 (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)),V4.2⟩
 ·obtain ⟨a1,a2,a3,b6,b8,hC⟩:=zM eC h3
  obtain ⟨y1,y2,hy,t6,av⟩:=yC oD (by omega)
  have d6:=b6.trans b8
  have m1:2*a1∈C:=by rw [hC];exact Qn _ _
  have m2:2*a2∈C:=by rw [hC];exact Qg (Qn _ _)
  have m3:2*a3∈C:=by
   rw [hC];exact Qg (Qg (Qs _))
  refine ⟨{-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)},
   {-(2*a1+(2*y1+1)),-(2*a2+(2*y1+1)),-(2*a3+(2*y1+1)),
    2*a1-2*a2-2*a3-(2*y1+1),2*a2-2*a1-2*a3-(2*y1+1),
    2*a3-2*a1-2*a2-(2*y1+1),(2*y1+1)-2*a1-2*a2-2*a3},
   {{2*a1,2*a2,2*a3,2*y1+1},{2*a1,2*a2,2*a3,2*y2+1}},
   λ h↦absurd h (by rw [h3];norm_num),zG _ _ _,zs _ _ _ _ _ _ _,
   (Zq _ _).trans (by simp), ?_,
   ⟨{2*a1,2*a2,2*a3,2*y1+1},Qn _ _,
    {2*a1,2*a2,2*a3,2*y2+1},Qg (Qs _),by
    rw [x7 b6.ne d6.ne b8.ne,x7 b6.ne d6.ne b8.ne];exact xF hy⟩, ?_⟩
  ·intro H hH
   simp only [mem_insert,mem_singleton] at hH
   rcases hH with rfl| rfl
   ·exact zO m1 m2 m3 t6 b6.ne d6.ne b8.ne
   ·exact zO m1 m2 m3 av b6.ne d6.ne b8.ne
  intro z s bd hH
  have V1:=yN b6.ne d6.ne b8.ne bd (hH _ (Qn _ _))
  have V2:=yN b6.ne d6.ne b8.ne bd (hH _ (Qg (Qs _)))
  refine ⟨λ hz↦ ?_,V1.2⟩
  simp only [mem_insert,mem_singleton]
  rcases V1.1 hz with h1| h1
  ·exact h1
  ·rcases V2.1 hz with h2| h2
   ·exact h2
   ·exact absurd (h1.trans h2.symm) (xF hy)
theorem k9 {A B:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (uf:5≤A.card)
  (oB: ∀x∈B,x%2=1) (hB2:2≤B.card) (h9:9≤A.card+B.card):
  ∃F:Finset (Finset ℤ),F.card≤4∧(∀H∈F,H⊆A∧H.card=4∧L H)∧
   ∀Q:Finset ℤ,(∀w∈Q,∀H∈F,∀b∈B,w-b= -H.sum id∨I H (-2) (w+b))→
    Q.card≤6∧(4≤B.card→Q.card≤4)∧(7≤A.card→3≤B.card→Q.card≤5):=by
 obtain ⟨C,D,r2,q2,cs,eC,oD,cb,gf,g6,f6,bm,d8⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=d8 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have g7:q2≠0:=cs.ne'
 obtain ⟨c0,s8⟩:=cb
 obtain ⟨d0,cw⟩:=gf
 have rq:zX r2 q2 c0∈A:=by
  rw [bm];exact Q3 (zX r2 q2) (Qj _ s8)
 have rp:zX r2 q2 d0∈A:=by
  rw [bm];exact Q3 (zX r2 q2) (Qh _ cw)
 obtain ⟨k,hk⟩: ∃k,c0=2*k:=⟨c0/2,by have:=eC c0 s8;omega⟩
 obtain ⟨j,hj⟩: ∃j,d0=2*j+1:=⟨d0/2,by have:=oD d0 cw;omega⟩
 have e1:=eA _ rq
 have e2:=eA _ rp
 simp only [zX] at e1 e2
 rw [hk,show q2*(2*k)=2*(q2*k) by ring] at e1
 rw [hj,show q2*(2*j+1)=q2+2*(q2*j) by ring] at e2
 have mi:r2%2=0:=by omega
 have gr:q2%2=0:=by omega
 obtain ⟨Se,So,F,oa,fz,nf,r6,hF,⟨H1,cm,H2,dr,c6⟩,hz⟩:=
  ke eC oD fC g6 (by omega) cC
 refine ⟨F.image (λ H↦ H.image (zX r2 q2)),Q7.trans r6, ?_, ?_⟩
 ·intro H' ps
  obtain ⟨H,hH,rfl⟩:=Qd.mp ps
  obtain ⟨hHs,b7,c5⟩:=hF H hH
  exact ⟨by rw [bm];exact Qt hHs,by rw [z4 g7,b7],
   (zd g7).mpr c5⟩
 intro Q hQ
 have aq: ∀w∈Q,∀b∈B,∀H∈F,
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z':=by
  intro w hw b hb H hH
  have b7:=(hF H hH).2.1
  rcases hQ w hw _ (Q3 _ hH) b hb with h| h
  ·left
   rw [zk g7,b7] at h
   push_cast at h
   linarith
  ·right
   obtain ⟨z',dw,hf⟩:=(z9 g7).mp h
   exact ⟨z',by linarith,hf⟩
 have bg: ∀w∈Q,∀b∈B,q2∣(w+b+2*r2)∧
   ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H∈F,I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=
  λ   w hw b hb↦ qn (P:=fun H=>H∈F) cs gr mi (oB b hb) cm dr c6
   (λ H hH↦ aq w hw b hb H hH)
 rcases Q.eq_empty_or_nonempty with js| ⟨w0,dk⟩
 ·rw [js,QE];exact ⟨by omega,λ _↦ by omega,λ _ _↦ by omega⟩
 obtain ⟨b1,s9⟩:=Q0.mp (show 0<B.card by omega)
 have bw: ∀b∈B,q2∣(b-b1):=by
  intro b hb
  have:=QH (bg w0 dk b hb).1 (bg w0 dk b1 s9).1
  rwa [show w0+b+2*r2-(w0+b1+2*r2)=b-b1 by ring] at this
 have g5: ∀x:ℤ,q2∣x→q2*(x/q2)=x:=fun x hx=>Qv hx
 have jr:(Q.image (λ w↦ (w+b1+2*r2)/q2)).card=Q.card:=by
  refine card_image_of_injOn (λ w hw w' r4 he↦ ?_)
  have h1:=g5 _ (bg w hw b1 s9).1
  have h2:=g5 _ (bg w' r4 b1 s9).1
  rw [he] at h1
  linarith
 have g9:(B.image (λ b↦ (b-b1)/q2)).card=B.card:=by
  refine card_image_of_injOn (λ b hb b' b5 he↦ ?_)
  have h1:=g5 _ (bw b hb)
  have h2:=g5 _ (bw b' b5)
  rw [he] at h1
  linarith
 have a6: ∀w∈Q,∀b∈B,
   (w+b1+2*r2)/q2+(b-b1)/q2=(w+b+2*r2)/q2:=by
  intro w hw b hb
  have h1:=g5 _ (bg w hw b1 s9).1
  have h2:=g5 _ (bw b hb)
  have h3:=g5 _ (bg w hw b hb).1
  apply mul_left_cancel₀ g7
  rw [mul_add]
  linarith
 have he: ∀t∈Q.image (λ w↦ (w+b1+2*r2)/q2),∀d∈B.image (λ b↦ (b-b1)/q2),
   (t+d)%2=0→t+d∈Se:=by
  intro t ht d hd i7
  obtain ⟨w,hw,rfl⟩:=Qd.mp ht
  obtain ⟨b,hb,rfl⟩:=Qd.mp hd
  rw [a6 w hw b hb] at i7⊢
  obtain ⟨-,s,hs,hH⟩:=bg w hw b hb
  exact (hz _ s hs hH).1 i7
 have ho: ∀t∈Q.image (λ w↦ (w+b1+2*r2)/q2),∀d∈B.image (λ b↦ (b-b1)/q2),
   (t+d)%2=1→t+d∈So:=by
  intro t ht d hd i7
  obtain ⟨w,hw,rfl⟩:=Qd.mp ht
  obtain ⟨b,hb,rfl⟩:=Qd.mp hd
  rw [a6 w hw b hb] at i7⊢
  obtain ⟨-,s,hs,hH⟩:=bg w hw b hb
  exact (hz _ s hs hH).2 i7
 obtain ⟨k4,k3,k2,k5⟩:=wn he ho nf
 rw [jr,g9] at k4 k3 k2 k5
 refine ⟨?_,λ h4↦ k4 fz h4,λ h7 h3↦ k5 (oa (by omega)) h3⟩
 rcases (show 4≤B.card∨B.card=3∨B.card=2 by omega) with h| h| h
 ·have:=k4 fz h;omega
 ·exact k3 fz (by omega)
 ·exact k2 (oa (by omega)) (by omega)
theorem vS {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (es:6≤A.card)
  (oB: ∀x∈B,x%2=1) (uc:3≤B.card) (hB4:B.card≤4)
  (d93:B.card=4→ ¬L B) (ft:10≤A.card+B.card) {c:ℤ} (hc:c%2=1)
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   w-b= -H.sum id∨I H (-2) (w+b)∨w-c=H.sum id):
  (A.card=6→Q.card≤9)∧(A.card=7→Q.card+B.card≤12):=by
 have cA:=z8 fA
 obtain ⟨F,r6,hF,hb⟩:=k9 eA fA (by omega) oB (by omega) (by omega)
 have hS:(F.image (λ H↦ H.sum id)).card≤4:=Q7.trans r6
 have u6:(Q.filter (λ w↦ w-c∈F.image (λ H↦ H.sum id))).card+
   (Q.filter (λ w↦ ¬(w-c∈F.image (λ H↦ H.sum id)))).card=Q.card:=
  Ql _
 have hQx:(Q.filter (λ w↦ w-c∈F.image (λ H↦ H.sum id))).card≤4:=by
  have f9:(Q.filter (λ w↦ w-c∈F.image (λ H↦ H.sum id))).image (λ w↦ w-c)⊆
    F.image (λ H↦ H.sum id):=by
   intro v hv
   obtain ⟨w,hw,rfl⟩:=Qd.mp hv
   exact (Qb.mp hw).2
  have:=Qo f9
  rw [Qf _ (λ x y f8↦ by simpa using f8)] at this
  omega
 have cy:=hb (Q.filter (λ w↦ ¬(w-c∈F.image (λ H↦ H.sum id)))) (by
  intro w hw H hH bb ep
  obtain ⟨s7,mg⟩:=Qb.mp hw
  obtain ⟨hHs,b7,c5⟩:=hF H hH
  rcases hQ w s7 H hHs b7 c5 bb ep with h| h| h
  ·exact Or.inl h
  ·exact Or.inr h
  ·exact absurd (Qd.mpr ⟨H,hH,h.symm⟩) mg)
 obtain ⟨q6,q4,q5⟩:=cy
 refine ⟨λ h6↦ ?_,λ h7↦ ?_⟩
 ·have:=q4 (by omega);omega
 ·rcases (show B.card=4∨B.card=3 by omega) with h| h
  ·have:=q4 (by omega);omega
  ·have:=q5 (by omega) (by omega);omega
lemma vj {a b c d y1 y2 t:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2) (E1 E2 E3 E4:ℤ→Prop)
  (b6: ∀y,¬(E1 y∧E2 y)) (d6: ∀y,¬(E1 y∧E3 y)) (t5: ∀y,¬(E1 y∧E4 y))
  (b8: ∀y,¬(E2 y∧E3 y)) (t4: ∀y,¬(E2 y∧E4 y)) (j6: ∀y,¬(E3 y∧E4 y))
  (F: ∀y,y=y1∨y=y2→
   (I {2*b,2*c,2*d,2*y+1} 3 t∨E1 y)∧
   (I {2*a,2*c,2*d,2*y+1} 3 t∨E2 y)∧
   (I {2*a,2*b,2*d,2*y+1} 3 t∨E3 y)∧
   (I {2*a,2*b,2*c,2*y+1} 3 t∨E4 y)):False:=by
 have V: ∀u v w y:ℤ,u<v→v<w→I {2*u,2*v,2*w,2*y+1} 3 t→
   t=2*u+2*v+2*w∨t=2*v+2*w+(2*y+1)∨
    t=2*u+2*w+(2*y+1)∨t=2*u+2*v+(2*y+1):=by
  intro u v w y i9 bf h
  have:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  omega
 have key: ∀y,y=y1∨y=y2→t%2=1∧t-(2*y+1)=2*a+2*d:=by
  intro y ah
  obtain ⟨f1,f2,f3,f4⟩:=F y ah
  have three:(I {2*b,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*c,2*d,2*y+1} 3 t∧I {2*a,2*b,2*d,2*y+1} 3 t)∨
    (I {2*b,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*c,2*d,2*y+1} 3 t∧I {2*a,2*b,2*c,2*y+1} 3 t)∨
    (I {2*b,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*b,2*d,2*y+1} 3 t∧I {2*a,2*b,2*c,2*y+1} 3 t)∨
    (I {2*a,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*b,2*d,2*y+1} 3 t∧I {2*a,2*b,2*c,2*y+1} 3 t):=by
   have k12:=b6 y
   have k13:=d6 y
   have k14:=t5 y
   have k23:=b8 y
   have k24:=t4 y
   have k34:=j6 y
   by_cases g1:E1 y
   ·exact Or.inr (Or.inr (Or.inr ⟨f2.resolve_right (λ e↦ k12 ⟨g1,e⟩),
     f3.resolve_right (λ e↦ k13 ⟨g1,e⟩),f4.resolve_right (λ e↦ k14 ⟨g1,e⟩)⟩))
   have f1':=f1.resolve_right g1
   by_cases g2:E2 y
   ·exact Or.inr (Or.inr (Or.inl ⟨f1',f3.resolve_right (λ e↦ k23 ⟨g2,e⟩),
     f4.resolve_right (λ e↦ k24 ⟨g2,e⟩)⟩))
   have f2':=f2.resolve_right g2
   by_cases g3:E3 y
   ·exact Or.inr (Or.inl ⟨f1',f2',f4.resolve_right (λ e↦ k34 ⟨g3,e⟩)⟩)
   exact Or.inl ⟨f1',f2',f3.resolve_right g3⟩
  rcases three with ⟨g1,g2,g3⟩| ⟨g1,g2,g3⟩| ⟨g1,g2,g3⟩| ⟨g1,g2,g3⟩
  ·have v1:=V b c d y c7 d5 g1
   have v2:=V a c d y (by omega) d5 g2
   have v3:=V a b d y b9 (by omega) g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
  ·have v1:=V b c d y c7 d5 g1
   have v2:=V a c d y (by omega) d5 g2
   have v3:=V a b c y b9 c7 g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
  ·have v1:=V b c d y c7 d5 g1
   have v2:=V a b d y b9 (by omega) g2
   have v3:=V a b c y b9 c7 g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
  ·have v1:=V a c d y (by omega) d5 g1
   have v2:=V a b d y b9 (by omega) g2
   have v3:=V a b c y b9 c7 g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
 have k1:=key y1 (Or.inl rfl)
 have k2:=key y2 (Or.inr rfl)
 omega
lemma qf {u v x z Y t1 t2 t3:ℤ} (i9:u≠v) (fg:u≠x) (sm:v≠x) (sn:u≠z)
  (sl:v≠z) (gu:x≠z) (hu:u%2=0) (hv:v%2=0) (hx:x%2=0)
  (hz:z%2=0) (hY:Y%2=1) (d12:t1≠t2) (d13:t1≠t3) (d23:t2≠t3)
  (A1:I {u,v,x,Y} 3 t1) (A2:I {u,v,x,Y} 3 t2) (A3:I {u,v,x,Y} 3 t3)
  (B1:I {u,v,z,Y} 3 t1) (B2:I {u,v,z,Y} 3 t2) (B3:I {u,v,z,Y} 3 t3):
  False:=by
 have C: ∀t:ℤ,I {u,v,x,Y} 3 t→I {u,v,z,Y} 3 t→
   t=u+v+Y∨t=u+x+Y∧u+x=v+z∨t=v+x+Y∧v+x=u+z:=by
  intro t ha hb
  have e2:=zi i9 sn (by omega) sl (by omega) (by omega) hb
  rcases zi i9 fg (by omega) sm (by omega) (by omega) ha with h| h| h| h<;>
   rcases e2 with k| k| k| k
  all_goals first
   |exact .inl h| exact .inl k| exact absurd (by linarith) gu
   |exact .inr (.inl ⟨h,by linarith⟩)| exact .inr (.inr ⟨h,by linarith⟩)| (exfalso;omega)
 have c1:=C t1 A1 B1
 have c2:=C t2 A2 B2
 have c3:=C t3 A3 B3
 clear i9 fg sm sn sl hu hv hx hz hY
 omega
lemma wc (x:ℤ):2*x%2=0:=by omega
lemma qY (y:ℤ):(2*y+1)%2=1:=by omega
lemma yb {p q r Y σ v:ℤ} (h:I {p,q,r,Y} σ v):I {q,r,p,Y} σ v:=by
 rwa [insert_comm p q,insert_comm p r] at h
lemma ya {p q r Y σ v:ℤ} (h:I {p,q,r,Y} σ v):I {p,r,q,Y} σ v:=by
 rwa [insert_comm q r] at h
lemma xe {u v x z y t1 t2 t3:ℤ} (i9:u≠v) (fg:u≠x) (sm:v≠x) (sn:u≠z)
  (sl:v≠z) (gu:x≠z) (d12:t1≠t2) (d13:t1≠t3) (d23:t2≠t3)
  (A1:I {2*u,2*v,2*x,2*y+1} 3 t1) (A2:I {2*u,2*v,2*x,2*y+1} 3 t2)
  (A3:I {2*u,2*v,2*x,2*y+1} 3 t3) (B1:I {2*u,2*v,2*z,2*y+1} 3 t1)
  (B2:I {2*u,2*v,2*z,2*y+1} 3 t2) (B3:I {2*u,2*v,2*z,2*y+1} 3 t3):
  False:=
 qf (ze i9) (ze fg) (ze sm) (ze sn) (ze sl)
  (ze gu) (wc u) (wc v) (wc x) (wc z) (qY y) d12 d13 d23
  A1 A2 A3 B1 B2 B3
theorem kM {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (ue:A.card=7)
  (oB: ∀x∈B,x%2=1) (uc:B.card=3) {c:ℤ}
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   I H 3 (-w)∨I H 3 (w-c-b)):Q.card=0:=by
 obtain ⟨C,D,r,q,hq,eC,oD,cb,gf,g6,f6,bm,d8⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=d8 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have g7:q≠0:=hq.ne'
 have jl:Disjoint C D:=Qa.mpr λ x hx m8↦ by
  have:=eC x hx;have:=oD x m8;omega
 have a76:(C∪D).card=A.card:=by rw [Qk jl];omega
 have fCD:Free 5 (C∪D):=(yi g7).mp (bm▸fA)
 have h4:C.card=4:=by omega
 obtain ⟨a,b,cc,d,b9,c7,d5,hC⟩:=zI eC h4
 have g8:=b9.trans c7
 have i5:=c7.trans d5
 have i8:=b9.trans i5
 have i2:a+d=b+cc:=by
  by_contra dh
  exact fC C (QK _) h4 (hC▸(zw (zP b9) (zP c7)
   (zP d5)).mpr λ e↦dh (by linarith only [e]))
 obtain ⟨y1,y2,hy,t6,av⟩:=yC oD (by omega)
 suffices js:Q= ∅ by rw [js,QE]
 rw [eq_empty_iff_forall_notMem]
 intro w hw
 have img: ∀H⊆C∪D,H.card=4→L H→ ∀bb∈B,
   (∃t,-w=3*r+q*t∧I H 3 t)∨(∃t,w-c-bb=3*r+q*t∧I H 3 t):=by
  intro H hH b7 c5 bb ep
  have jv:H.image (zX r q)⊆A:=by rw [bm];exact Qt hH
  rcases hQ w hw _ jv (by rw [z4 g7,b7]) ((zd g7).mpr c5) bb ep
   with h| h
  ·exact Or.inl ((z9 g7).mp h)
  ·exact Or.inr ((z9 g7).mp h)
 have ma:2*a∈C:=by rw [hC];exact Qn _ _
 have mb:2*b∈C:=by rw [hC];exact Qg (Qn _ _)
 have mc:2*cc∈C:=by
  rw [hC];exact Qg (Qg (Qn _ _))
 have md:2*d∈C:=by
  rw [hC]
  exact Qg (Qg (Qg (Qs _)))
 obtain ⟨b0,j5⟩:=Q0.mp (show 0<B.card by omega)
 obtain ⟨S1,S1c,S1a⟩:=zO ma mb mc t6 b9.ne g8.ne c7.ne
 have ht: ∃t,-w=3*r+q*t:=by
  by_contra hn
  push Not at hn
  have opt2: ∀H⊆C∪D,H.card=4→L H→ ∃t,w-c-b0=3*r+q*t∧I H 3 t:=
   λ   H hH b7 c5↦ (img H hH b7 c5 b0 j5).resolve_left
    (λ ⟨t,ht,_⟩↦ hn t ht)
  obtain ⟨t0,gw,-⟩:=opt2 _ S1 S1c S1a
  refine K1 fCD (by omega) (v:=t0) (λ H hH b7 c5↦ ?_)
  obtain ⟨t1,r7,hf⟩:=opt2 H hH b7 c5
  have:t1=t0:=mul_left_cancel₀ g7 (by linarith)
  rwa [this] at hf
 obtain ⟨t,ht⟩:=ht
 have b5: ∀bb∈B,∃t',w-c-bb=3*r+q*t':=by
  intro bb ep
  by_contra hn
  push Not at hn
  refine K1 fCD (by omega) (v:=t) (λ H hH b7 c5↦ ?_)
  rcases img H hH b7 c5 bb ep with ⟨t1,r7,hf⟩| ⟨t1,r7,-⟩
  ·have:t1=t:=mul_left_cancel₀ g7 (by linarith)
   rwa [this] at hf
  ·exact absurd r7 (hn t1)
 obtain ⟨bb1,a37,bb2,a36,bb3,a35,a86,h13',a85,-⟩: ∃x∈B,∃y∈B,∃z∈B,
   x≠y∧x≠z∧y≠z∧True:=by
  obtain ⟨x,y,z,f8,gu,sj,hB⟩:=card_eq_three.mp uc
  exact ⟨x,by rw [hB];simp,y,by rw [hB];simp,z,by rw [hB];simp,f8,gu,sj,trivial⟩
 obtain ⟨s1,an⟩:=b5 bb1 a37
 obtain ⟨s2,fi⟩:=b5 bb2 a36
 obtain ⟨s3,sr⟩:=b5 bb3 a35
 have ds12:s1≠s2:=fun h=>a86 (by rw [h] at an;linarith)
 have ds13:s1≠s3:=fun h=>h13' (by rw [h] at an;linarith)
 have ds23:s2≠s3:=fun h=>a85 (by rw [h] at fi;linarith)
 have per: ∀H⊆C∪D,H.card=4→L H→
   I H 3 t∨(I H 3 s1∧I H 3 s2∧I H 3 s3):=by
  intro H hH b7 c5
  by_cases hf:I H 3 t
  ·exact Or.inl hf
  ·right
   have get: ∀bb∈B,∀s,w-c-bb=3*r+q*s→I H 3 s:=by
    intro bb ep s hs
    rcases img H hH b7 c5 bb ep with ⟨t1,r7,tg⟩| ⟨t1,r7,tg⟩
    ·have:t1=t:=mul_left_cancel₀ g7 (by linarith)
     rw [this] at tg;exact absurd tg hf
    ·have:t1=s:=mul_left_cancel₀ g7 (by linarith)
     rwa [this] at tg
   exact ⟨get bb1 a37 s1 an,get bb2 a36 s2 fi,get bb3 a35 s3 sr⟩
 refine vj (t:=t) b9 c7 d5 i2 hy
  (λ y↦ I {2*b,2*cc,2*d,2*y+1} 3 s1∧
   I {2*b,2*cc,2*d,2*y+1} 3 s2∧I {2*b,2*cc,2*d,2*y+1} 3 s3)
  (λ y↦ I {2*a,2*cc,2*d,2*y+1} 3 s1∧
   I {2*a,2*cc,2*d,2*y+1} 3 s2∧I {2*a,2*cc,2*d,2*y+1} 3 s3)
  (λ y↦ I {2*a,2*b,2*d,2*y+1} 3 s1∧
   I {2*a,2*b,2*d,2*y+1} 3 s2∧I {2*a,2*b,2*d,2*y+1} 3 s3)
  (λ y↦ I {2*a,2*b,2*cc,2*y+1} 3 s1∧
   I {2*a,2*b,2*cc,2*y+1} 3 s2∧I {2*a,2*b,2*cc,2*y+1} 3 s3)
  ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe d5.ne c7.ne' i5.ne' g8.ne' i8.ne' b9.ne' ds12 ds13 ds23 (yb f1)
   (yb f2) (yb f3) (yb g1) (yb g2) (yb g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe i5.ne c7.ne d5.ne' b9.ne' i8.ne' g8.ne' ds12 ds13 ds23 (ya f1)
   (ya f2) (ya f3) (yb g1) (yb g2) (yb g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe c7.ne i5.ne d5.ne b9.ne' g8.ne' i8.ne' ds12 ds13 ds23 f1 f2 f3
   (yb g1) (yb g2) (yb g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe i8.ne g8.ne d5.ne' b9.ne i5.ne' c7.ne' ds12 ds13 ds23 (ya f1)
   (ya f2) (ya f3) (ya g1) (ya g2) (ya g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe g8.ne i8.ne d5.ne b9.ne c7.ne' i5.ne' ds12 ds13 ds23 f1 f2 f3
   (ya g1) (ya g2) (ya g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe b9.ne i8.ne i5.ne g8.ne c7.ne d5.ne' ds12 ds13 ds23 f1 f2 f3 g1 g2 g3
 ·intro y ah
  have gg:2*y+1∈D:=by rcases ah with rfl| rfl<;>assumption
  have P1:=zO mb mc md gg c7.ne i5.ne d5.ne
  have P2:=zO ma mc md gg g8.ne i8.ne d5.ne
  have P3:=zO ma mb md gg b9.ne i8.ne i5.ne
  have P4:=zO ma mb mc gg b9.ne g8.ne c7.ne
  exact ⟨per _ P1.1 P1.2.1 P1.2.2,per _ P2.1 P2.2.1 P2.2.2,per _ P3.1 P3.2.1 P3.2.2,
   per _ P4.1 P4.2.1 P4.2.2⟩
lemma y8 (S:Finset ℤ) (k:ℤ):
  (S.image (λ x↦ k-x)).sum id=S.card*k-S.sum id:=by
 rw [Zj (λ x _ y _ h↦ by simpa using h)]
 simp only [id_eq]
 rw [Za,sum_const,nsmul_eq_mul]
lemma ys {H V:Finset ℤ} (hH:H.card=4) {e:ℤ}
  (hV: ∀v∈V,I H 3 (-v)∨v=e):V.card≤5:=by
 have h3:((H.card:ℤ)-1)=3:=by rw [hH];norm_num
 have f9:V⊆insert e (H.image (λ h↦ -(H.sum id-h))):=by
  intro v hv
  rcases hV v hv with h| h
  ·obtain ⟨g,hg,he⟩:=yR (G:=H) (by rw [h3];exact h)
   exact Qg (Qd.mpr ⟨g,hg,by linarith⟩)
  ·rw [h];exact Qn _ _
 exact (Qo f9).trans ((Zq _ _).trans (by
  have:=Q7 (s:=H) (f:=fun h=> -(H.sum id-h));omega))
lemma zF {H C:Finset ℤ} (hH:H.card=4) {f:ℤ→ℤ}
  (hf:Function.Injective f) (h: ∀u∈C,I H 3 (f u)):C.card≤4:=by
 have:=zN hH (V:=C.image f) (λ v hv↦ by
  obtain ⟨u,hu,rfl⟩:=Qd.mp hv;exact h u hu)
 rwa [Qf _ hf] at this
def TC (H:Finset ℤ) (x y ψ:ℤ):Prop:=I H (-2) x∨I H 3 y∨y=ψ-H.sum id
lemma wy {u v w e x y ψ p:ℤ} (i9:u≠v) (cr:u≠w) (bf:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=0)
  (hy:y%2=p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+v)∨x= -(u+w)∨x= -(v+w)∨y=u+v+w∨y=ψ-(u+v+w+e):=by
 have ja:u≠e:=fun h=>by omega
 have iy:v≠e:=fun h=>by omega
 have dz:w≠e:=fun h=>by omega
 obtain ⟨q,g7,hq1,hpq⟩: ∃q,0≤q∧q≤1∧p%2=q:=⟨p%2,by omega,by omega,rfl⟩
 obtain ⟨u1,rfl⟩: ∃u1,u=2*u1+q:=⟨u/2,by omega⟩
 obtain ⟨v1,rfl⟩: ∃v1,v=2*v1+q:=⟨v/2,by omega⟩
 obtain ⟨w1,rfl⟩: ∃w1,w=2*w1+q:=⟨w/2,by omega⟩
 obtain ⟨e1,rfl⟩: ∃e1,e=2*e1+1-q:=⟨e/2,by omega⟩
 obtain ⟨x1,rfl⟩: ∃x1,x=2*x1:=⟨x/2,by omega⟩
 obtain ⟨y1,rfl⟩: ∃y1,y=2*y1+q:=⟨y/2,by omega⟩
 clear hu hv hw he hx hy hpq
 rcases h with h| h| h
 ·rcases xt i9 cr ja bf iy dz h with h1| h1| h1| h1| h1| h1| h1| h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr (Or.inl h1)
  ·exfalso;omega
  ·exact Or.inr (Or.inr (Or.inl h1))
  all_goals exfalso;omega
 ·rcases zi i9 cr ja bf iy dz h with h1| h1| h1| h1
  ·exfalso;omega
  ·exfalso;omega
  ·exfalso;omega
  ·exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
 ·rw [xM i9 cr ja bf iy dz] at h
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))
lemma vo {u v w e x y ψ p:ℤ} (i9:u≠v) (cr:u≠w) (bf:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (h:TC {u,v,w,e} x y ψ):
  (x= -(u+v)∨x= -(u+w)∨x= -(u+e)∨x= -(v+w)∨x= -(v+e)∨x= -(w+e)∨
   x=u-v-w-e∨x=v-u-w-e∨x=w-u-v-e∨x=e-u-v-w)∨
  (y=v+w+e∨y=u+w+e∨y=u+v+e∨y=u+v+w)∨y=ψ-(u+v+w+e):=by
 have ja:u≠e:=fun h↦by omega
 have iy:v≠e:=fun h↦by omega
 have dz:w≠e:=fun h↦by omega
 exact Or.imp (xt i9 cr ja bf iy dz) (Or.imp (zi i9 cr ja bf iy dz)
  λ h↦by rwa [xM i9 cr ja bf iy dz] at h) h
lemma vA {u v w e x y ψ p:ℤ} (i9:u≠v) (cr:u≠w) (bf:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=0)
  (hy:y%2≠p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+v)∨x= -(u+w)∨x= -(v+w)∨y=v+w+e∨y=u+w+e∨y=u+v+e∨
   y=ψ-(u+v+w+e):=by
 rcases vo i9 cr bf hu hv hw he h with (h| h| h| h| h| h| h| h| h| h)|
  (h| h| h| h)| h<;>first| (simp only [h,true_or,or_true];done)| (exfalso;omega)
lemma qd {u v w e x y ψ p:ℤ} (i9:u≠v) (cr:u≠w) (bf:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=1)
  (hy:y%2=p%2) (hψ:ψ%2=p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+e)∨x= -(v+e)∨x= -(w+e)∨x=u-v-w-e∨x=v-u-w-e∨
   x=w-u-v-e∨x=e-u-v-w∨y=u+v+w:=by
 rcases vo i9 cr bf hu hv hw he h with (h| h| h| h| h| h| h| h| h| h)|
  (h| h| h| h)| h<;>first| (simp only [h,true_or,or_true];done)| (exfalso;omega)
lemma kg {u v w e x y ψ p:ℤ} (i9:u≠v) (cr:u≠w) (bf:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=1)
  (hy:y%2≠p%2) (hψ:ψ%2≠p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+e)∨x= -(v+e)∨x= -(w+e)∨x=u-v-w-e∨x=v-u-w-e∨
   x=w-u-v-e∨x=e-u-v-w∨y=v+w+e∨y=u+w+e∨y=u+v+e:=by
 rcases vo i9 cr bf hu hv hw he h with (h| h| h| h| h| h| h| h| h| h)|
  (h| h| h| h)| h<;>first| (simp only [h,true_or,or_true];done)| (exfalso;omega)
lemma wL {x y p1 p2 p3 s s1 s2:ℤ} (k1:x=p1∨x=p2∨x=p3∨y=s∨y=s1)
  (k2:x=p1∨x=p2∨x=p3∨y=s∨y=s2) (hs:s1≠s2):
  (x=p1∨x=p2∨x=p3)∨y=s:=by
 rcases k1 with h| h| h| h| h
 ·exact Or.inl (Or.inl h)
 ·exact Or.inl (Or.inr (Or.inl h))
 ·exact Or.inl (Or.inr (Or.inr h))
 ·exact Or.inr h
 ·rcases k2 with h'| h'| h'| h'| h'
  ·exact Or.inl (Or.inl h')
  ·exact Or.inl (Or.inr (Or.inl h'))
  ·exact Or.inl (Or.inr (Or.inr h'))
  ·exact Or.inr h'
  ·exact absurd (h.symm.trans h') hs
lemma wK {x y q1 q2 q3 q4 q5 q6 q7 s:ℤ}
  (k:x=q1∨x=q2∨x=q3∨x=q4∨x=q5∨x=q6∨x=q7∨y=s):
  (x=q1∨x=q2∨x=q3∨x=q4∨x=q5∨x=q6∨x=q7)∨y=s:=by
 rcases k with h| h| h| h| h| h| h| h
 ·exact Or.inl (Or.inl h)
 ·exact Or.inl (Or.inr (Or.inl h))
 ·exact Or.inl (Or.inr (Or.inr (Or.inl h)))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
 ·exact Or.inr h
lemma qi {a1 a2 a3 b1 b2 b3:ℤ} (b6:a1≠a2) (d6:a1≠a3) (b8:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3) (δ ψ:ℤ) (hψ:(ψ+δ)%2=1):
  ∃Pe Se Po So:Finset ℤ,Pe.card≤3∧Se.card≤1∧Po.card≤7∧So.card≤1∧
   ∀x y:ℤ,(x+y)%2=δ%2→
    (∀b,b=b1∨b=b2∨b=b3→TC {2*a1,2*a2,2*a3,2*b+1} x y ψ)→
    (∀a,a=a1∨a=a2∨a=a3→TC {2*b1+1,2*b2+1,2*b3+1,2*a} x y ψ)→
    (x%2=0→x∈Pe∨y∈Se)∧(x%2=1→x∈Po∨y∈So):=by
 rcases Qr δ with hδ| hδ
 ·refine ⟨{-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)},
   {2*a1+2*a2+2*a3},
   {-((2*b1+1)+2*a1),-((2*b2+1)+2*a1),-((2*b3+1)+2*a1),
    (2*b1+1)-(2*b2+1)-(2*b3+1)-2*a1,
    (2*b2+1)-(2*b1+1)-(2*b3+1)-2*a1,
    (2*b3+1)-(2*b1+1)-(2*b2+1)-2*a1,
    2*a1-(2*b1+1)-(2*b2+1)-(2*b3+1)},
   {(2*b1+1)+(2*b2+1)+(2*b3+1)},
   zG _ _ _,by simp,zs _ _ _ _ _ _ _,by simp, ?_⟩
  intro x y f8 F G
  constructor
  ·intro hx
   have k1:=wy (p:=0) (ze b6) (ze d6) (ze b8) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (F b1 (.inl rfl))
   have k2:=wy (p:=0) (ze b6) (ze d6) (ze b8) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (F b2 (by simp))
   simp only [mem_insert,mem_singleton]
   exact wL k1 k2 λ h↦g12 (by linarith)
  ·intro hx
   have k:=qd (p:=1) (zj g12) (zj g13) (zj g23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (by omega) (G a1 (.inl rfl))
   simp only [mem_insert,mem_singleton]
   exact wK k
 ·refine ⟨{-((2*b1+1)+(2*b2+1)),-((2*b1+1)+(2*b3+1)),
    -((2*b2+1)+(2*b3+1))},
   {(2*b1+1)+(2*b2+1)+(2*b3+1)},
   {-(2*a1+(2*b1+1)),-(2*a2+(2*b1+1)),-(2*a3+(2*b1+1)),
    2*a1-2*a2-2*a3-(2*b1+1),2*a2-2*a1-2*a3-(2*b1+1),
    2*a3-2*a1-2*a2-(2*b1+1),(2*b1+1)-2*a1-2*a2-2*a3},
   {2*a1+2*a2+2*a3},
   zG _ _ _,by simp,zs _ _ _ _ _ _ _,by simp, ?_⟩
  intro x y f8 F G
  constructor
  ·intro hx
   have k1:=wy (p:=1) (zj g12) (zj g13) (zj g23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (G a1 (.inl rfl))
   have k2:=wy (p:=1) (zj g12) (zj g13) (zj g23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (G a2 (by simp))
   simp only [mem_insert,mem_singleton]
   exact wL k1 k2 λ h↦b6 (by linarith)
  ·intro hx
   have k:=qd (p:=0) (ze b6) (ze d6) (ze b8) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (by omega) (F b1 (.inl rfl))
   simp only [mem_insert,mem_singleton]
   exact wK k
lemma yz {T D P S:Finset ℤ} {δ:ℤ} (h: ∀t∈T,∀d∈D,t+d∈P∨t-d-δ∈S):
  T.card+D.card≤P.card+1+2*S.card∨T.card=0∨D.card=0:=by
 rcases T.eq_empty_or_nonempty with hT| hT
 ·right;left;rw [hT];rfl
 rcases D.eq_empty_or_nonempty with hD| hD
 ·right;right;rw [hD];rfl
 left
 set d0:=D.min' hD with cw
 set t1:=T.max' hT with r7
 have hdm:d0∈D:=ZD D hD
 have je:t1∈T:=ZE T hT
 have hX1:(T.filter (λ t↦ t-d0-δ∈S)).card≤S.card:=by
  have f9:(T.filter (λ t↦ t-d0-δ∈S)).image (λ t↦ t-d0-δ)⊆S:=by
   intro x hx
   obtain ⟨t,ht,rfl⟩:=Qd.mp hx
   exact (Qb.mp ht).2
  have:=Qo f9
  rwa [Qf _ (λ x y f8↦ by simpa using f8)] at this
 have hX2:(D.filter (λ d↦ t1-d-δ∈S)).card≤S.card:=by
  have f9:(D.filter (λ d↦ t1-d-δ∈S)).image (λ d↦ t1-d-δ)⊆S:=by
   intro x hx
   obtain ⟨d,hd,rfl⟩:=Qd.mp hx
   exact (Qb.mp hd).2
  have:=Qo f9
  rwa [Qf _ (λ x y f8↦ by simpa using f8)] at this
 have hU1:(T.filter (λ t↦ ¬t-d0-δ∈S)).image (· +d0)⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨jf,br⟩:=Qb.mp ht
  exact (h t jf d0 hdm).resolve_right br
 have hU2:(D.filter (λ d↦ ¬t1-d-δ∈S)).image (t1+ ·)⊆P:=by
  intro x hx
  obtain ⟨d,hd,rfl⟩:=Qd.mp hx
  obtain ⟨j4,t7⟩:=Qb.mp hd
  exact (h t1 je d j4).resolve_right t7
 have hI:(T.filter (λ t↦ ¬t-d0-δ∈S)).image (· +d0)∩
   (D.filter (λ d↦ ¬t1-d-δ∈S)).image (t1+ ·)⊆{t1+d0}:=by
  intro x hx
  obtain ⟨am,dy⟩:=Qy.mp hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp am
  obtain ⟨d,hd,he⟩:=Qd.mp dy
  have h1:t≤t1:=ZO T t (Qb.mp ht).1
  have h2:d0≤d:=ZN D d (Qb.mp hd).1
  rw [mem_singleton]
  linarith
 have c1:((T.filter (λ t↦ ¬t-d0-δ∈S)).image (· +d0)).card=
   (T.filter (λ t↦ ¬t-d0-δ∈S)).card:=
  Qf _ (QT _)
 have c2:((D.filter (λ d↦ ¬t1-d-δ∈S)).image (t1+ ·)).card=
   (D.filter (λ d↦ ¬t1-d-δ∈S)).card:=
  Qf _ (Z0 _)
 have s1:=Ql (s:=T) (λ t↦ t-d0-δ∈S)
 have s2:=Ql (s:=D) (λ d↦ t1-d-δ∈S)
 have h3:=Zg ((T.filter (λ t↦ ¬t-d0-δ∈S)).image (· +d0))
  ((D.filter (λ d↦ ¬t1-d-δ∈S)).image (t1+ ·))
 have h4:=Qo (Q4 hU1 hU2)
 have h5:=Qo hI
 rw [Q8] at h5
 omega
lemma yl {T D Pe Se Po So:Finset ℤ} {δ:ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Pe∨t-d-δ∈Se)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈Po∨t-d-δ∈So):
  ∃te tod de dod:ℕ,te+tod=T.card∧de+dod=D.card∧
   (te+de≤Pe.card+1+2*Se.card∨te=0∨de=0)∧
   (te+dod≤Po.card+1+2*So.card∨te=0∨dod=0)∧
   (tod+de≤Po.card+1+2*So.card∨tod=0∨de=0)∧
   (tod+dod≤Pe.card+1+2*Se.card∨tod=0∨dod=0):=by
 refine ⟨(T.filter (λ t↦ t%2=0)).card,(T.filter (λ t↦ ¬t%2=0)).card,
  (D.filter (λ t↦ t%2=0)).card,(D.filter (λ t↦ ¬t%2=0)).card,
  Ql _,Ql _, ?_, ?_, ?_, ?_⟩
 ·exact yz (δ:=δ) (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact he t r7 d j4 (by omega))
 ·exact yz (δ:=δ) (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact ho t r7 d j4 (by omega))
 ·exact yz (δ:=δ) (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact ho t r7 d j4 (by omega))
 ·exact yz (δ:=δ) (λ t ht d hd↦ by
   obtain ⟨r7,br⟩:=Qb.mp ht
   obtain ⟨j4,t7⟩:=Qb.mp hd
   exact he t r7 d j4 (by omega))
lemma qj {a1 a2 a3 b1 b2 b3:ℤ} (b6:a1≠a2) (d6:a1≠a3) (b8:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3) {T D:Finset ℤ} {δ ψ:ℤ}
  (hψ:(ψ+δ)%2=1)
  (hF: ∀t∈T,∀d∈D,∀b,b=b1∨b=b2∨b=b3→
   TC {2*a1,2*a2,2*a3,2*b+1} (t+d) (t-d-δ) ψ)
  (hG: ∀t∈T,∀d∈D,∀a,a=a1∨a=a2∨a=a3→
   TC {2*b1+1,2*b2+1,2*b3+1,2*a} (t+d) (t-d-δ) ψ)
  (hD:D.card=3∨D.card=4):T.card+2*D.card≤16:=by
 obtain ⟨Pe,Se,Po,So,c1,c2,c3,c4,key⟩:=qi b6 d6 b8 g12 g13 g23 δ ψ hψ
 have he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Pe∨t-d-δ∈Se:=
  λ t ht d hd hp↦ (key (t+d) (t-d-δ) (by omega) (hF t ht d hd) (hG t ht d hd)).1 hp
 have ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈Po∨t-d-δ∈So:=
  λ t ht d hd hp↦ (key (t+d) (t-d-δ) (by omega) (hF t ht d hd) (hG t ht d hd)).2 hp
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 omega
lemma qZ {a b c d x y:ℤ} (b9:a<b) (c7:b<c) (d5:c<d) (i2:a+d=b+c)
  (f1:(x= -(2*b+2*c)∨x= -(2*b+2*d)∨x= -(2*c+2*d))∨
   y=2*b+2*c+2*d)
  (f2:(x= -(2*a+2*c)∨x= -(2*a+2*d)∨x= -(2*c+2*d))∨
   y=2*a+2*c+2*d)
  (f3:(x= -(2*a+2*b)∨x= -(2*a+2*d)∨x= -(2*b+2*d))∨
   y=2*a+2*b+2*d)
  (f4:(x= -(2*a+2*b)∨x= -(2*a+2*c)∨x= -(2*b+2*c))∨
   y=2*a+2*b+2*c):
  x= -(2*a+2*d):=by
 rcases f1 with f1| f1<;>rcases f2 with f2| f2<;>rcases f3 with f3| f3<;>
  rcases f4 with f4| f4<;>omega
lemma kf {a b c d o y ψ:ℤ} (b9:a<b) (c7:b<c) (d5:c<d) (i2:a+d=b+c)
  (f1:y=2*c+2*d+o∨y=2*b+2*d+o∨y=2*b+2*c+o∨
   y=ψ-(2*b+2*c+2*d+o))
  (f2:y=2*c+2*d+o∨y=2*a+2*d+o∨y=2*a+2*c+o∨
   y=ψ-(2*a+2*c+2*d+o))
  (f3:y=2*b+2*d+o∨y=2*a+2*d+o∨y=2*a+2*b+o∨
   y=ψ-(2*a+2*b+2*d+o))
  (f4:y=2*b+2*c+o∨y=2*a+2*c+o∨y=2*a+2*b+o∨
   y=ψ-(2*a+2*b+2*c+o)):
  y=2*a+2*d+o:=by
 rcases f1 with f1| f1| f1| f1<;>rcases f2 with f2| f2| f2| f2<;>
  rcases f3 with f3| f3| f3| f3<;>rcases f4 with f4| f4| f4| f4<;>omega
lemma vD {x y p1 p2 p3 q1 q2 q3 q4:ℤ}
  (k:x=p1∨x=p2∨x=p3∨y=q1∨y=q2∨y=q3∨y=q4) (h1:x≠p1) (h2:x≠p2)
  (h3:x≠p3):y=q1∨y=q2∨y=q3∨y=q4:=by
 rcases k with h| h| h| h
 ·exact absurd h h1
 ·exact absurd h h2
 ·exact absurd h h3
 ·exact h
lemma qB {x y q1 q2 q3 q4 q5 q6 q7 s1 s2 s3:ℤ}
  (k:x=q1∨x=q2∨x=q3∨x=q4∨x=q5∨x=q6∨x=q7∨y=s1∨y=s2∨y=s3):
  (x=q1∨x=q2∨x=q3∨x=q4∨x=q5∨x=q6∨x=q7)∨
   (y=s1∨y=s2∨y=s3):=by
 rcases k with h| h| h| h| h| h| h| h
 ·exact Or.inl (Or.inl h)
 ·exact Or.inl (Or.inr (Or.inl h))
 ·exact Or.inl (Or.inr (Or.inr (Or.inl h)))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
 ·exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
 ·exact Or.inr h
lemma xx {S:Finset ℤ} (hS:S.Nonempty) {Δ:ℤ} (hΔ:Δ≠0):
  (S.filter (λ s↦ s+Δ∈S)).card<S.card:=by
 rcases QO hΔ with h| h
 ·have hm:S.min' hS∉S.filter (λ s↦ s+Δ∈S):=by
   intro hm
   have:=ZN S _ (Qb.mp hm).2
   linarith
  calc (S.filter (λ s↦ s+Δ∈S)).card≤(S.erase (S.min' hS)).card:=
     Qo (λ x hx↦ Zk.mpr ⟨by rintro rfl;exact hm hx,(Qb.mp hx).1⟩)
   _<S.card:=card_erase_lt_of_mem (ZD S hS)
 ·have hm:S.max' hS∉S.filter (λ s↦ s+Δ∈S):=by
   intro hm
   have:=ZO S _ (Qb.mp hm).2
   linarith
  calc (S.filter (λ s↦ s+Δ∈S)).card≤(S.erase (S.max' hS)).card:=
     Qo (λ x hx↦ Zk.mpr ⟨by rintro rfl;exact hm hx,(Qb.mp hx).1⟩)
   _<S.card:=card_erase_lt_of_mem (ZE S hS)
def wR (a b c d y1 y2 x y ψ:ℤ):Prop:=
 ∀yy,yy=y1∨yy=y2→
  TC {2*b,2*c,2*d,2*yy+1} x y ψ∧TC {2*a,2*c,2*d,2*yy+1} x y ψ∧
   TC {2*a,2*b,2*d,2*yy+1} x y ψ∧TC {2*a,2*b,2*c,2*yy+1} x y ψ
lemma qe {a b c d y1 y2 x y ψ:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2) (hx:x%2=0) (s6:y%2=0)
  (h:wR a b c d y1 y2 x y ψ):x= -(2*a+2*d):=by
 obtain ⟨u1,u2,u3,u4⟩:=h y1 (Or.inl rfl)
 obtain ⟨v1,v2,v3,v4⟩:=h y2 (Or.inr rfl)
 have k:=fun (u v w:ℤ) (i9:u<v) (bf:v<w) (hu:TC {2*u,2*v,2*w,2*y1+1} x y ψ)
   (hv:TC {2*u,2*v,2*w,2*y2+1} x y ψ)=>
  wL (wy (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hx (by omega) hu)
   (wy (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hx (by omega) hv) (by omega)
 exact qZ b9 c7 d5 i2 (k b c d c7 d5 u1 v1) (k a c d (by omega) d5 u2 v2)
  (k a b d b9 (by omega) u3 v3) (k a b c b9 c7 u4 v4)
lemma qV {a b c d y1 y2 x y ψ:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2) (hx:x%2=0) (t6:y%2=1)
  (h:wR a b c d y1 y2 x y ψ):
  x= -(2*a+2*b)∨x= -(2*a+2*c)∨x= -(2*a+2*d)∨x= -(2*b+2*d)∨
   x= -(2*c+2*d):=by
 by_contra hn
 push_neg at hn
 obtain ⟨n1,n2,n3,n4,n5⟩:=hn
 have mid: ∀yy,yy=y1∨yy=y2→y=2*a+2*d+(2*yy+1):=by
  intro yy ah
  obtain ⟨u1,u2,u3,u4⟩:=h yy ah
  have e1:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u1) (by omega) (by omega) (by omega)
  have e2:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u2) (by omega) (by omega) (by omega)
  have e3:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u3) (by omega) (by omega) (by omega)
  have e4:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u4) (by omega) (by omega) (by omega)
  exact kf b9 c7 d5 i2 e1 e2 e3 e4
 have m1:=mid y1 (Or.inl rfl)
 have m2:=mid y2 (Or.inr rfl)
 omega
lemma ws (a b c d e:ℤ):({a,b,c,d,e}:Finset ℤ).card≤5:=by
 have:({a,b,c,d,e}:Finset ℤ)=[a,b,c,d,e].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
def vi (b c d o:ℤ):Finset ℤ:=
 {-(2*b+o),-(2*c+o),-(2*d+o),2*b-2*c-2*d-o,2*c-2*b-2*d-o,
  2*d-2*b-2*c-o,o-2*b-2*c-2*d}
lemma xY (b c d o:ℤ):(vi b c d o).card≤7:=zs _ _ _ _ _ _ _
lemma vp {a b c d y1 y2 x y ψ:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (hx:x%2=1) (t6:y%2=1) (hψ:ψ%2=1) (h:wR a b c d y1 y2 x y ψ):
  x∈vi b c d (2*y1+1)∨
   y∈({2*c+2*d+(2*y1+1),2*b+2*d+(2*y1+1),
    2*b+2*c+(2*y1+1)}:Finset ℤ):=by
 have k:=kg (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) hx (by omega) (by omega) (h y1 (Or.inl rfl)).1
 simp only [vi,mem_insert,mem_singleton]
 exact qB k
lemma qU {a b c d y1 y2 x y ψ:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (hx:x%2=1) (s6:y%2=0) (hψ:ψ%2=0) (h:wR a b c d y1 y2 x y ψ):
  x∈vi b c d (2*y1+1)∨y∈({2*b+2*c+2*d}:Finset ℤ):=by
 have k:=qd (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) hx (by omega) (by omega) (h y1 (Or.inl rfl)).1
 simp only [vi,mem_insert,mem_singleton]
 exact wK k
lemma vO {a b c d y1 y2:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2) {T D:Finset ℤ} {δ ψ:ℤ} (hδ:δ%2=1)
  (hψ:ψ%2=0) (hT: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ) ψ)
  (hD:D.card=4):T.card≤8:=by
 have he: ∀t∈T,∀d'∈D,(t+d')%2=0→
   t+d'∈({-(2*a+2*b),-(2*a+2*c),-(2*a+2*d),-(2*b+2*d),
    -(2*c+2*d)}:Finset ℤ)∨t-d'-δ∈(∅ :Finset ℤ):=by
  intro t ht d' hd hp
  left
  simp only [mem_insert,mem_singleton]
  exact qV b9 c7 d5 i2 hy hp (by omega) (hT t ht d' hd)
 have ho: ∀t∈T,∀d'∈D,(t+d')%2=1→
   t+d'∈vi b c d (2*y1+1)∨t-d'-δ∈({2*b+2*c+2*d}:Finset ℤ):=
  λ t ht d' hd hp↦ qU b9 c7 d5 hp (by omega) hψ (hT t ht d' hd)
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 have c1:({-(2*a+2*b),-(2*a+2*c),-(2*a+2*d),-(2*b+2*d),
   -(2*c+2*d)}:Finset ℤ).card≤5:=ws _ _ _ _ _
 have c2:=xY b c d (2*y1+1)
 simp only [QE,Q8] at k1 k2 k3 k4
 omega
lemma vP {a b c d y1 y2:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2) {T D:Finset ℤ} {δ ψ:ℤ} (hδ:δ%2=0)
  (hψ:ψ%2=1) (hT: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ) ψ)
  (hD:D.card=4):T.card≤10:=by
 have he: ∀t∈T,∀d'∈D,(t+d')%2=0→
   t+d'∈({-(2*a+2*d)}:Finset ℤ)∨t-d'-δ∈(∅ :Finset ℤ):=by
  intro t ht d' hd hp
  left
  rw [mem_singleton]
  exact qe b9 c7 d5 i2 hy hp (by omega) (hT t ht d' hd)
 have ho: ∀t∈T,∀d'∈D,(t+d')%2=1→
   t+d'∈vi b c d (2*y1+1)∨
    t-d'-δ∈({2*c+2*d+(2*y1+1),2*b+2*d+(2*y1+1),
     2*b+2*c+(2*y1+1)}:Finset ℤ):=
  λ t ht d' hd hp↦ vp b9 c7 d5 hp (by omega) hψ (hT t ht d' hd)
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 have c2:=xY b c d (2*y1+1)
 have c3:=zG (2*c+2*d+(2*y1+1)) (2*b+2*d+(2*y1+1))
  (2*b+2*c+(2*y1+1))
 simp only [QE,Q8] at k1 k2 k3 k4
 omega
lemma vN {a b c d y1 y2:ℤ} (b9:a<b) (c7:b<c) (d5:c<d)
  (i2:a+d=b+c) (hy:y1≠y2) {T D:Finset ℤ} {δ1 ψ1 δ2 ψ2:ℤ} (hδ1:δ1%2=0)
  (hδ2:δ2%2=0) (hδ:δ1≠δ2) (hψ1:ψ1%2=1) (hψ2:ψ2%2=1)
  (fs: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ1) ψ1)
  (hT2: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ2) ψ2)
  (hD:D.card=4):T.card≤8:=by
 set So:Finset ℤ:={2*c+2*d+(2*y1+1),2*b+2*d+(2*y1+1),
  2*b+2*c+(2*y1+1)} with nf
 have he: ∀t∈T,∀d'∈D,(t+d')%2=0→
   t+d'∈({-(2*a+2*d)}:Finset ℤ)∨t-d'-δ1∈(∅ :Finset ℤ):=by
  intro t ht d' hd hp
  left
  rw [mem_singleton]
  exact qe b9 c7 d5 i2 hy hp (by omega) (fs t ht d' hd)
 have ho: ∀t∈T,∀d'∈D,(t+d')%2=1→
   t+d'∈vi b c d (2*y1+1)∨
    t-d'-δ1∈So.filter (λ s↦ s+(δ1-δ2)∈So):=by
  intro t ht d' hd hp
  rcases vp b9 c7 d5 hp (by omega) hψ1 (fs t ht d' hd) with h1| h1
  ·exact Or.inl h1
  rcases vp b9 c7 d5 hp (by omega) hψ2 (hT2 t ht d' hd) with h2| h2
  ·exact Or.inl h2
  right
  refine Qb.mpr ⟨h1, ?_⟩
  rwa [show t-d'-δ1+(δ1-δ2)=t-d'-δ2 by omega]
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 have c2:=xY b c d (2*y1+1)
 have c3:So.card≤3:=zG _ _ _
 have c4:=xx (S:=So) ⟨_,Qn _ _⟩ (Δ:=δ1-δ2) (by omega)
 simp only [QE,Q8] at k1 k2 k3 k4
 omega
theorem km {C O T D Cs:Finset ℤ} (eC: ∀z∈C,z%2=0) (oO: ∀z∈O,z%2=1)
  (fC:Free 4 C) (g6:O.card≤C.card) (h6:6≤C.card+O.card) (h7:C.card+O.card≤7)
  (cC:C.card≤4) {δf ψf:ℤ→ℤ} (hψ: ∀c∈Cs,(ψf c+δf c)%2=1)
  (hδ: ∀c∈Cs,∀c'∈Cs,δf c=δf c'→c=c')
  (hT: ∀t∈T,∀d∈D,∀c∈Cs,∀H⊆C∪O,H.card=4→L H→
   TC H (t+d) (t-d-δf c) (ψf c))
  (nk:Cs.Nonempty) (hk:Cs.card≤4) (hD:D.card=3∨D.card=4)
  (hD4:C.card+O.card=6→D.card=4):
  (C.card+O.card=6→T.card+Cs.card≤12)∧
   (C.card+O.card=7→T.card+2*D.card≤16):=by
 obtain ⟨c0,s8⟩:=nk
 have j33: ∀a1 a2 a3 b1 b2 b3:ℤ,a1<a2→a2<a3→b1<b2→b2<b3→
   2*a1∈C→2*a2∈C→2*a3∈C→2*b1+1∈O→2*b2+1∈O→
   2*b3+1∈O→T.card+2*D.card≤16:=by
  intro a1 a2 a3 b1 b2 b3 b6 b8 g12 g23 m1 m2 m3 n1 n2 n3
  refine qj (a1:=a1) (a2:=a2) (a3:=a3) (b1:=b1) (b2:=b2) (b3:=b3) (T:=T)
   (D:=D) (δ:=δf c0) (ψ:=ψf c0) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (hψ c0 s8) (λ t ht d hd b hb↦ ?_) (λ t ht d hd a ha↦ ?_) hD
  ·have hbO:2*b+1∈O:=by rcases hb with rfl| rfl| rfl<;>assumption
   refine hT t ht d hd c0 s8 _ (λ x hx↦ ?_) (zf (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega))
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact Qj _ m1
   ·exact Qj _ m2
   ·exact Qj _ m3
   ·exact Qh _ hbO
  ·have haC:2*a∈C:=by rcases ha with rfl| rfl| rfl<;>assumption
   refine hT t ht d hd c0 s8 _ (λ x hx↦ ?_) (zf (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (xj (by omega) (by omega) (by omega))
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact Qh _ n1
   ·exact Qh _ n2
   ·exact Qh _ n3
   ·exact Qj _ haC
 rcases (show (C.card=3∧O.card=3)∨(C.card=4∧O.card=2)∨
   (C.card=4∧O.card=3) by omega) with ⟨hC,hO⟩| ⟨hC,hO⟩| ⟨hC,hO⟩
 ·obtain ⟨a1,a2,a3,b6,b8,rfl⟩:=zM eC hC
  obtain ⟨b1,b2,b3,g12,g23,rfl⟩:=ym oO hO
  have:=j33 a1 a2 a3 b1 b2 b3 b6 b8 g12 g23 (by simp) (by simp) (by simp) (by simp)
   (by simp) (by simp)
  refine ⟨λ h↦ ?_,λ h↦ by omega⟩
  have:=hD4 h
  omega
 ·obtain ⟨e1,e2,e3,e4,b6,b8,j6,rfl⟩:=zI eC hC
  have i2:e1+e4=e2+e3:=by
   by_contra c6
   exact fC _ (QK _) hC ((zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨y1,y2,hy,t6,av⟩:=yC oO (by omega)
  have df:=hD4 (by omega)
  have ug: ∀c∈Cs,∀t∈T,∀d'∈D,
    wR e1 e2 e3 e4 y1 y2 (t+d') (t-d'-δf c) (ψf c):=by
   intro c hc t ht d' hd yy ah
   have hyO:2*yy+1∈O:=by rcases ah with rfl| rfl<;>assumption
   have tri: ∀u v w:ℤ,u<v→v<w→2*u∈({2*e1,2*e2,2*e3,2*e4}:Finset ℤ)→
     2*v∈({2*e1,2*e2,2*e3,2*e4}:Finset ℤ)→
     2*w∈({2*e1,2*e2,2*e3,2*e4}:Finset ℤ)→
     TC {2*u,2*v,2*w,2*yy+1} (t+d') (t-d'-δf c) (ψf c):=by
    intro u v w i9 bf mu mv mw
    refine hT t ht d' hd c hc _ (λ x hx↦ ?_) (zf (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega))
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl| rfl| rfl| rfl
    ·exact Qj _ mu
    ·exact Qj _ mv
    ·exact Qj _ mw
    ·exact Qh _ hyO
   exact ⟨tri e2 e3 e4 b8 j6 (by simp) (by simp) (by simp),
    tri e1 e3 e4 (by omega) j6 (by simp) (by simp) (by simp),
    tri e1 e2 e4 b6 (by omega) (by simp) (by simp) (by simp),
    tri e1 e2 e3 b6 b8 (by simp) (by simp) (by simp)⟩
  refine ⟨λ _↦ ?_,λ h↦ by omega⟩
  by_cases n9: ∃c∈Cs,δf c%2=1
  ·obtain ⟨c,hc,hδc⟩:=n9
   have:=vO b6 b8 j6 i2 hy hδc (by have:=hψ c hc;omega) (ug c hc) df
   omega
  ·push_neg at n9
   by_cases hk2:Cs.card≤2
   ·have:=vP b6 b8 j6 i2 hy (by have:=n9 c0 s8;omega)
     (by have:=hψ c0 s8;have:=n9 c0 s8;omega) (ug c0 s8) df
    omega
   ·obtain ⟨c,hc,c',a8,c6⟩:=Zw.mp (by omega:1<Cs.card)
    have:=vN b6 b8 j6 i2 hy (by have:=n9 c hc;omega)
     (by have:=n9 c' a8;omega) (λ he↦ c6 (hδ c hc c' a8 he))
     (by have:=hψ c hc;have:=n9 c hc;omega)
     (by have:=hψ c' a8;have:=n9 c' a8;omega) (ug c hc) (ug c' a8) df
    omega
 ·obtain ⟨e1,e2,e3,e4,b6,b8,j6,rfl⟩:=zI eC hC
  obtain ⟨b1,b2,b3,g12,g23,rfl⟩:=ym oO hO
  have:=j33 e1 e2 e3 b1 b2 b3 b6 b8 g12 g23 (by simp) (by simp) (by simp) (by simp)
   (by simp) (by simp)
  exact ⟨λ h↦ by omega,λ _↦ this⟩
set_option maxHeartbeats 1000000 in
theorem vR {A B Q Cs:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A)
  (es:6≤A.card) (oB: ∀x∈B,x%2=1) (uc:3≤B.card) (hB4:B.card≤4)
  (ft:10≤A.card+B.card) (nk:Cs.Nonempty) (hk:Cs.card≤5)
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,∀c∈Cs,
   w-b= -H.sum id∨I H (-2) (w+b)∨I H 3 (w-c-b)):
  (A.card=6→Q.card+Cs.card≤12)∧(A.card=7→Q.card+B.card+Cs.card≤17):=by
 have cA:=z8 fA
 obtain ⟨c0,s8⟩:=nk
 by_cases h5:Cs.card=5
 ·have js: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
    w-b= -H.sum id∨I H (-2) (w+b):=by
   intro w hw H hH b7 c5 b hb
   by_contra hn
   push_neg at hn
   have:=zN b7 (V:=Cs.image (λ c↦ w-c-b)) (λ v hv↦ by
    obtain ⟨c,hc,rfl⟩:=Qd.mp hv
    rcases hQ w hw H hH b7 c5 b hb c hc with h| h| h
    ·exact absurd h hn.1
    ·exact absurd h hn.2
    ·exact h)
   rw [Qf _ (λ x y f8↦ by simpa using f8)] at this
   omega
  have:=qm eA fA (by omega) oB (by omega) (by omega) js
  exact ⟨λ h6↦ by have:=this.2 (by omega);omega,λ h7↦ by omega⟩
 have hk4:Cs.card≤4:=by omega
 obtain ⟨C,O,r2,q2,cs,eC,oO,cb,ju,g6,f6,of,d8⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fO⟩:=d8 4 fA
 have cC:=zg fC
 have g7:q2≠0:=cs.ne'
 obtain ⟨x0,n8⟩:=cb
 obtain ⟨y0,s6⟩:=ju
 have b78:zX r2 q2 x0∈A:=by
  rw [of];exact Q3 (zX r2 q2) (Qj _ n8)
 have b75:zX r2 q2 y0∈A:=by
  rw [of];exact Q3 (zX r2 q2) (Qh _ s6)
 obtain ⟨k,ji⟩: ∃k,x0=2*k:=⟨x0/2,by have:=eC x0 n8;omega⟩
 obtain ⟨j,hj⟩: ∃j,y0=2*j+1:=⟨y0/2,by have:=oO y0 s6;omega⟩
 have e1:=eA _ b78
 have e2:=eA _ b75
 simp only [zX] at e1 e2
 rw [ji,show q2*(2*k)=2*(q2*k) by ring] at e1
 rw [hj,show q2*(2*j+1)=q2+2*(q2*j) by ring] at e2
 have mi:r2%2=0:=by omega
 have gr:q2%2=0:=by omega
 have lift: ∀H⊆A,H.card=4→L H→
   ∃H'⊆C∪O,H'.card=4∧L H'∧H=H'.image (zX r2 q2):=by
  intro H hH b7 c5
  obtain ⟨H',ps,rfl⟩:=zt (of▸hH)
  exact ⟨H',ps,by rwa [z4 g7] at b7,(zd g7).mp c5,rfl⟩
 have dv1: ∀H⊆A,H.card=4→L H→q2∣H.sum id-4*r2:=by
  intro H hH b7 c5
  obtain ⟨H',-,od,-,rfl⟩:=lift H hH b7 c5
  rw [zk g7,od]
  exact ⟨H'.sum id,by push_cast;ring⟩
 have dv2: ∀H⊆A,H.card=4→L H→ ∀v,I H (-2) v→q2∣v+2*r2:=by
  intro H hH b7 c5 v hv
  obtain ⟨H',-,-,-,rfl⟩:=lift H hH b7 c5
  obtain ⟨z,hz,-⟩:=(z9 g7).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have dv3: ∀H⊆A,H.card=4→L H→ ∀v,I H 3 v→q2∣v-3*r2:=by
  intro H hH b7 c5 v hv
  obtain ⟨H',-,-,-,rfl⟩:=lift H hH b7 c5
  obtain ⟨z,hz,-⟩:=(z9 g7).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have R: ∀w∈Q,∀b∈B,¬q2∣w+b+2*r2→
   q2∣w-b+4*r2∧(∀c∈Cs,q2∣c+7*r2)∧
    ∀c∈Cs,∀H⊆A,H.card=4→L H→I H 3 (w-c-b)∨H.sum id=b-w:=by
  intro w hw b hb hn
  have alt: ∀c∈Cs,∀H⊆A,H.card=4→L H→
    w-b= -H.sum id∨I H 3 (w-c-b):=by
   intro c hc H hH b7 c5
   rcases hQ w hw H hH b7 c5 b hb c hc with h| h| h
   ·exact Or.inl h
   ·exact absurd (dv2 H hH b7 c5 _ h) hn
   ·exact Or.inr h
  have d1:q2∣w-b+4*r2:=by
   by_contra j4
   refine K1 fA (by omega) (v:=w-c0-b) (λ H hH b7 c5↦ ?_)
   rcases alt c0 s8 H hH b7 c5 with h| h
   ·exfalso
    apply j4
    have:=dv1 H hH b7 c5
    rw [show w-b+4*r2= -(H.sum id-4*r2) by linarith]
    exact (dvd_neg).mpr this
   ·exact h
  refine ⟨d1,λ c hc↦ ?_,λ c hc H hH b7 c5↦ ?_⟩
  ·have d3:q2∣w-c-b-3*r2:=by
    by_contra pj
    obtain ⟨H1,cm,H2,dr,az,co,bl,cp,c6⟩:=
     zy (by omega:5≤A.card)
    have f1:=(alt c hc H1 cm az bl).resolve_right
     (λ h↦ pj (dv3 H1 cm az bl _ h))
    have f2:=(alt c hc H2 dr co cp).resolve_right
     (λ h↦ pj (dv3 H2 dr co cp _ h))
    exact c6 (by linarith)
   have:=QH d1 d3
   rwa [show w-b+4*r2-(w-c-b-3*r2)=c+7*r2 by ring] at this
  ·rcases alt c hc H hH b7 c5 with h| h
   ·right;linarith
   ·left;exact h
 have kx: ∀b∈B,(Q.filter (λ w↦ ¬q2∣w+b+2*r2)).card≤2∧
   (A.card=7→(Q.filter (λ w↦ ¬q2∣w+b+2*r2)).card=0):=by
  intro b hb
  have:=ku fA es (Q:=(Q.filter (λ w↦ ¬q2∣w+b+2*r2)).image
   (λ w↦ w-c0-b)) (λ v hv↦ by
    obtain ⟨w,hw,rfl⟩:=Qd.mp hv
    obtain ⟨s7,mg⟩:=Qb.mp hw
    exact ⟨b-w,(R w s7 b hb mg).2.2 c0 s8⟩)
  rwa [Qf _ (λ x y f8↦ by simpa using f8)] at this
 obtain ⟨b1,s9⟩:=Q0.mp (by omega:0<B.card)
 by_cases ak: ∀b∈B,q2∣b-b1
 swap
 ·
  push_neg at ak
  obtain ⟨b2,ie,b97⟩:=ak
  have c04:Q⊆Q.filter (λ w↦ ¬q2∣w+b1+2*r2)∪
    Q.filter (λ w↦ ¬q2∣w+b2+2*r2):=by
   intro w hw
   by_cases h1:q2∣w+b1+2*r2
   ·refine Qh _ (Qb.mpr ⟨hw,λ h2↦ b97 ?_⟩)
    have:=QH h2 h1
    rwa [show w+b2+2*r2-(w+b1+2*r2)=b2-b1 by ring] at this
   ·exact Qj _ (Qb.mpr ⟨hw,h1⟩)
  have c1:=(Qo c04).trans (QW _ _)
  obtain ⟨k1,k1'⟩:=kx b1 s9
  obtain ⟨k2,k2'⟩:=kx b2 ie
  exact ⟨λ _↦ by omega,λ h7↦ by have:=k1' h7;have:=k2' h7;omega⟩
 have hD2: ∀w,q2∣w+b1+2*r2→ ∀b∈B,q2∣w+b+2*r2:=by
  intro w h b hb
  have:=QP h (ak b hb)
  rwa [show w+b1+2*r2+(b-b1)=w+b+2*r2 by ring] at this
 have u6:=Ql (s:=Q) (λ w↦ q2∣w+b1+2*r2)
 obtain ⟨kn,kn'⟩:=kx b1 s9
 by_cases pp: ∀c∈Cs,q2∣2*b1+c+5*r2
 swap
 ·
  push_neg at pp
  obtain ⟨c1,bi,hn3⟩:=pp
  have c19: ∀w∈Q.filter (λ w↦ q2∣w+b1+2*r2),∀H⊆A,H.card=4→L H→
    ∀b∈B,w-b= -H.sum id∨I H (-2) (w+b):=by
   intro w hw H hH b7 c5 b hb
   obtain ⟨s7,ed⟩:=Qb.mp hw
   rcases hQ w s7 H hH b7 c5 b hb c1 bi with h| h| h
   ·exact Or.inl h
   ·exact Or.inr h
   ·exfalso
    apply hn3
    have d3:=dv3 H hH b7 c5 _ h
    have d2:=hD2 w ed b hb
    have:=QH (QH d2 d3) (Zl (ak b hb) 2)
    rwa [show w+b+2*r2-(w-c1-b-3*r2)-2*(b-b1)=2*b1+c1+5*r2 by
     ring] at this
  have:=qm eA fA (by omega) oB (by omega) (by omega) c19
  exact ⟨λ h6↦ by have:=this.2 (by omega);omega,
   λ h7↦ by have:=kn' h7;omega⟩
 have hQn:(Q.filter (λ w↦ ¬q2∣w+b1+2*r2)).card=0:=by
  rw [QD]
  refine eq_empty_of_forall_notMem (λ w hw↦ ?_)
  obtain ⟨s7,mg⟩:=Qb.mp hw
  obtain ⟨d1,d7,-⟩:=R w s7 b1 s9 mg
  apply mg
  have:=QP d1 (QH (pp c0 s8) (d7 c0 s8))
  rwa [show w-b1+4*r2+(2*b1+c0+5*r2-(c0+7*r2))=w+b1+2*r2 by
   ring] at this
 classical
 set Q2:=Q.filter (λ w↦ q2∣w+b1+2*r2) with d27
 let δf:ℤ→ℤ:=fun c=>(2*b1+c+5*r2)/q2
 let ψf:ℤ→ℤ:=fun c=>
  if q2∣2*(b1-r2) then (-(c+7*r2))/q2 else (2*b1+c+5*r2)/q2+1
 have g5: ∀x:ℤ,q2∣x→q2*(x/q2)=x:=fun x hx=>Qv hx
 have sh: ∀c∈Cs,q2*δf c=2*b1+c+5*r2:=fun c hc=>g5 _ (pp c hc)
 have hψq:q2∣2*(b1-r2)→ ∀c∈Cs,q2*ψf c= -(c+7*r2):=by
  intro cz c hc
  simp only [ψf,ZJ cz]
  apply g5
  have:=QH (pp c hc) cz
  rw [dvd_neg]
  rwa [show 2*b1+c+5*r2-2*(b1-r2)=c+7*r2 by ring] at this
 have hψ: ∀c∈Cs,(ψf c+δf c)%2=1:=by
  intro c hc
  by_cases cz:q2∣2*(b1-r2)
  ·have hs:q2*(ψf c+δf c)=2*(b1-r2):=by
    rw [mul_add,hψq cz c hc,sh c hc];ring
   by_contra i7
   obtain ⟨m,hm⟩: ∃m,ψf c+δf c=2*m:=⟨(ψf c+δf c)/2,by omega⟩
   obtain ⟨n,hn⟩: ∃n,q2=2*n:=⟨q2/2,by omega⟩
   rw [hm,hn] at hs
   have h2:b1-r2=2*(n*m):=by linarith
   have h3:(b1-r2)%2=0:=by rw [h2];exact Zn 2 (n*m)
   have:=oB b1 s9
   omega
  ·simp only [ψf,Z9 cz,δf]
   omega
 have a88: ∀c∈Cs,∀c'∈Cs,δf c=δf c'→c=c':=by
  intro c hc c' a8 he
  have h1:=sh c hc
  have h2:=sh c' a8
  rw [he] at h1
  linarith
 set T:=Q2.image (λ w↦ (w+b1+2*r2)/q2) with nz
 set D':=B.image (λ b↦ (b-b1)/q2) with a74
 have jr:T.card=Q2.card:=by
  refine card_image_of_injOn (λ w hw w' r4 he↦ ?_)
  have h1:=g5 _ (Qb.mp hw).2
  have h2:=g5 _ (Qb.mp r4).2
  rw [he] at h1
  linarith
 have g9:D'.card=B.card:=by
  refine card_image_of_injOn (λ b hb b' b5 he↦ ?_)
  have h1:=g5 _ (ak b hb)
  have h2:=g5 _ (ak b' b5)
  rw [he] at h1
  linarith
 have hT: ∀t∈T,∀d∈D',∀c∈Cs,∀H⊆C∪O,H.card=4→L H→
   TC H (t+d) (t-d-δf c) (ψf c):=by
  intro t ht d hd c hc H' ps od c21
  obtain ⟨w,hw,rfl⟩:=Qd.mp ht
  obtain ⟨b,hb,rfl⟩:=Qd.mp hd
  obtain ⟨s7,ed⟩:=Qb.mp hw
  have jv:H'.image (zX r2 q2)⊆A:=by rw [of];exact Qt ps
  have b7:(H'.image (zX r2 q2)).card=4:=by rw [z4 g7,od]
  have c5:L (H'.image (zX r2 q2)):=(zd g7).mpr c21
  have i3:=g5 _ ed
  have a7:=g5 _ (ak b hb)
  have hδ':=sh c hc
  rcases hQ w s7 _ jv b7 c5 b hb c hc with h| h| h
  ·
   have hs:=zk (r:=r2) g7 H'
   rw [od] at hs
   push_cast at hs
   have c20:q2*((w+b1+2*r2)/q2+H'.sum id-(b-b1)/q2)=2*(b1-r2):=by
    rw [mul_sub,mul_add,i3,a7];linarith
   have cz:q2∣2*(b1-r2):=⟨_,c20.symm⟩
   right;right
   apply mul_left_cancel₀ g7
   rw [mul_sub,mul_sub,mul_sub,i3,a7,hδ',hψq cz c hc]
   linarith
  ·left
   obtain ⟨z,hz,hf⟩:=(z9 g7).mp h
   have:z=(w+b1+2*r2)/q2+(b-b1)/q2:=
    mul_left_cancel₀ g7 (by rw [mul_add,i3,a7];linarith)
   rwa [this] at hf
  ·right;left
   obtain ⟨z,hz,hf⟩:=(z9 g7).mp h
   have:z=(w+b1+2*r2)/q2-(b-b1)/q2-δf c:=
    mul_left_cancel₀ g7 (by rw [mul_sub,mul_sub,i3,a7,hδ'];linarith)
   rwa [this] at hf
 have J:=km eC oO fC g6 (by omega) (by omega) cC hψ a88 hT ⟨c0,s8⟩ hk4
  (by omega) (λ h↦ by omega)
 rw [jr,g9] at J
 constructor
 ·intro h6
  have:=J.1 (by omega)
  omega
 ·intro h7
  have:=J.2 (by omega)
  omega
set_option maxHeartbeats 2000000 in
theorem kK {A B Q Cs:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fA:Free 5 A) (fB:Free 5 B) (g6:B.card≤A.card) (p9:B.Nonempty)
  (ft:10≤A.card+B.card) (nk:Cs.Nonempty) (hk:Cs.card≤5)
  (hQ': ∀c∈Cs,∀w∈Q,∀G⊆A∪B,G.card=5→L G→
   I G (-3) w∨I G 4 (w-c)):
  Q.card+A.card+B.card+Cs.card≤24:=by
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨b0,j5⟩:=p9
 obtain ⟨a0,dq⟩:A.Nonempty:=Q0.mp (by omega)
 have i6: ∀H⊆A,∀x∈H,x%2=0%2:=fun H hH x hx=>by
  have:=eA x (hH hx);omega
 have p5: ∀H⊆B,∀x∈H,x%2=1%2:=fun H hH x hx=>by
  have:=oB x (hH hx);omega
 obtain ⟨c,hcCs,hcpar⟩: ∃c∈Cs,c%2=1∨ ∀c'∈Cs,c'%2=0:=by
  by_cases n9: ∃c∈Cs,c%2=1
  ·obtain ⟨c,hc,h⟩:=n9
   exact ⟨c,hc,Or.inl h⟩
  ·push_neg at n9
   obtain ⟨c,hc⟩:=nk
   exact ⟨c,hc,Or.inr (λ c' a8↦ by have:=n9 c' a8;omega)⟩
 have hQ:=hQ' c hcCs
 have treeA': ∀c'∈Cs,∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   I H (-3) w∨I H (-4) (w-b)∨I H (-2) (w+b)∨I H 4 (w-c')∨
    I H 3 (w-c'-b):=by
  intro c' a8 w hw H hH b7 c5 b hb
  obtain ⟨u7,f7⟩:=zc (a:=b) (i6 H hH) (by have:=oB b hb;omega) c5
  rcases hQ' c' a8 w hw (insert b H)
   (Qe (Qh _ hb) (hH.trans Qx))
   (by rw [card_insert_of_notMem u7,b7]) f7 with hf| hf
  ·rcases (z7 u7).mp hf with h| h| h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
   ·exact Or.inr (Or.inr (Or.inl (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h)))
  ·rcases (z7 u7).mp hf with h| h| h
   ·exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [show (3:ℤ)=4-1 by norm_num];exact h))))
   ·have:=zv h;rw [b7] at this;norm_num at this
 have treeA:=treeA' c hcCs
 have treeB: ∀w∈Q,∀H⊆B,H.card=4→L H→ ∀a∈A,
   I H (-3) w∨I H (-4) (w-a)∨I H (-2) (w+a)∨I H 4 (w-c)∨
    I H 3 (w-c-a):=by
  intro w hw H hH b7 c5 a ha
  obtain ⟨ay,f7⟩:=zc (a:=a) (p5 H hH) (by have:=eA a ha;omega) c5
  rcases hQ w hw (insert a H)
   (Qe (Qj _ ha) (hH.trans Q6))
   (by rw [card_insert_of_notMem ay,b7]) f7 with hf| hf
  ·rcases (z7 ay).mp hf with h| h| h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
   ·exact Or.inr (Or.inr (Or.inl (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h)))
  ·rcases (z7 ay).mp hf with h| h| h
   ·exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [show (3:ℤ)=4-1 by norm_num];exact h))))
   ·have:=zv h;rw [b7] at this;norm_num at this
 have ng:(Q.filter (λ w↦ w%2=0)).card+(Q.filter (λ w↦ ¬w%2=0)).card=
   Q.card:=Ql _
 have ub:5≤B.card∨(B.card=4∧L B)→ ∃H⊆B,H.card=4∧L H:=by
  rintro (h| ⟨h,ha⟩)
  ·exact zn h
  ·exact ⟨B,QK _,h,ha⟩
 have sideB3: ∀w∈Q,∀H⊆B,H.card=4→L H→
   (∀a∈A,I H 3 (-w)∨I H 3 (w-c-a))→I H 3 (-w):=by
  intro w hw H hH b7 c5 j0
  by_contra hn
  have:=zF b7 (C:=A) (f:=fun a=>w-c-a)
   (λ x y f8↦ by simpa using f8) (λ a ha↦ (j0 a ha).resolve_left hn)
  omega
 rcases Qr c with hc| hc
 ·
  have cy: ∀w∈Q.filter (λ w↦ w%2=0),∀H⊆A,H.card=4→L H→
    I H 3 (-w)∨H.sum id=w-c:=by
   intro w hw H hH b7 c5
   obtain ⟨s7,dz⟩:=Qb.mp hw
   rcases treeA w s7 H hH b7 c5 b0 j5 with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (i6 H hH) h;have:=oB b0 j5;omega
   ·have:=z5 (i6 H hH) h;have:=oB b0 j5;omega
   ·right;have:=zZ (G:=H) (by rw [b7];exact h);linarith
   ·have:=z5 (i6 H hH) h;have:=oB b0 j5;omega
  have bQ0:(Q.filter (λ w↦ w%2=0)).card≤5∧
    (6≤A.card→(Q.filter (λ w↦ w%2=0)).card≤2)∧
    (A.card=7→(Q.filter (λ w↦ w%2=0)).card=0):=by
   have kx:6≤A.card→(Q.filter (λ w↦ w%2=0)).card≤2∧
     (A.card=7→(Q.filter (λ w↦ w%2=0)).card=0):=by
    intro h6
    have:=ku fA h6 (Q:=(Q.filter (λ w↦ w%2=0)).image Neg.neg)
     (λ v hv↦ by
      obtain ⟨w,hw,rfl⟩:=Qd.mp hv
      exact ⟨w-c,λ H hH b7 c5↦ cy w hw H hH b7 c5⟩)
    rwa [Qf _ QF] at this
   refine ⟨?_,λ h6↦ (kx h6).1,λ h7↦ (kx (by omega)).2 h7⟩
   obtain ⟨H1,cm,az,bl⟩:=zn (by omega:5≤A.card)
   exact ys az (e:=c+H1.sum id) (λ v hv↦ by
    rcases cy v hv H1 cm az bl with h| h
    ·exact Or.inl h
    ·right;linarith)
  have ge: ∀w∈Q.filter (λ w↦ ¬w%2=0),∀H⊆B,H.card=4→L H→
    I H 3 (-w):=by
   intro w hw H hH b7 c5
   obtain ⟨s7,ix⟩:=Qb.mp hw
   refine sideB3 w s7 H hH b7 c5 (λ a ha↦ ?_)
   rcases treeB w s7 H hH b7 c5 a ha with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (p5 H hH) h;have:=eA a ha;omega
   ·have:=z5 (p5 H hH) h;have:=eA a ha;omega
   ·have:=z5 (p5 H hH) h;omega
   ·right;exact h
  have bh: ∀c'∈Cs,c'%2=0:=hcpar.resolve_left (by omega)
  have jt: ∀w∈Q.filter (λ w↦ ¬w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
    ∀c'∈Cs,w-b= -H.sum id∨I H (-2) (w+b)∨I H 3 (w-c'-b):=by
   intro w hw H hH b7 c5 b hb c' a8
   obtain ⟨s7,ix⟩:=Qb.mp hw
   have d88:=bh c' a8
   rcases treeA' c' a8 w s7 H hH b7 c5 b hb with h| h| h| h| h
   ·have:=z5 (i6 H hH) h;omega
   ·left
    have h':=yd h
    have h4: -(-4:ℤ)=(H.card:ℤ):=by rw [b7];norm_num
    rw [h4] at h'
    have:=zZ h'
    linarith
   ·exact Or.inr (Or.inl h)
   ·have:=z5 (i6 H hH) h;omega
   ·exact Or.inr (Or.inr h)
  have bQ1:(6≤B.card→(Q.filter (λ w↦ ¬w%2=0)).card=0)∧
    (B.card=5→(Q.filter (λ w↦ ¬w%2=0)).card≤3)∧
    (B.card=4→L B→(Q.filter (λ w↦ ¬w%2=0)).card≤4):=by
   refine ⟨λ h6↦ ?_,λ h5↦ ?_,λ h4 rb↦ ?_⟩
   ·by_contra c6
    obtain ⟨w,hw⟩:=Q0.mp (QY c6)
    exact K1 fB h6 (v:= -w) (λ H hH b7 c5↦ ge w hw H hH b7 c5)
   ·have:=kv fB h5 (V:=(Q.filter (λ w↦ ¬w%2=0)).image Neg.neg)
     (λ v hv H hH b7 c5↦ by
      obtain ⟨w,hw,rfl⟩:=Qd.mp hv
      exact ge w hw H hH b7 c5)
    rwa [Qf _ QF] at this
   ·have:=zN h4 (V:=(Q.filter (λ w↦ ¬w%2=0)).image Neg.neg)
     (λ v hv↦ by
      obtain ⟨w,hw,rfl⟩:=Qd.mp hv
      exact ge w hw B (QK _) h4 rb)
    rwa [Qf _ QF] at this
  obtain ⟨e5,e6,e7⟩:=bQ0
  obtain ⟨o6,o5,o4⟩:=bQ1
  rcases (show 6≤B.card∨B.card=5∨(B.card=4∧L B)∨
    (B.card≤4∧(B.card=4→ ¬L B)) by
    by_cases h:B.card=4∧L B
    ·exact Or.inr (Or.inr (Or.inl h))
    ·rcases (show 6≤B.card∨B.card=5∨B.card≤4 by omega) with h1| h1| h1
     ·exact Or.inl h1
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Or.inr ⟨h1,λ h4 ha↦ h ⟨h4,ha⟩⟩))) with
   h| h| ⟨h,ha⟩| ⟨h,r5⟩
  ·have:=o6 h;have:=e6 (by omega);omega
  ·have:=o5 h
   rcases (show A.card=5∨A.card=6∨A.card=7 by omega) with ha| ha| ha
   ·omega
   ·have:=e6 (by omega);omega
   ·have:=e7 ha;omega
  ·have:=o4 h ha
   rcases (show A.card=6∨A.card=7 by omega) with a9| a9
   ·have:=e6 (by omega);omega
   ·have:=e7 a9;omega
  ·have dn:=vR eA fA (by omega) oB (by omega) h ft nk hk jt
   rcases (show A.card=6∨A.card=7 by omega) with a9| a9
   ·have:=dn.1 a9;have:=e6 (by omega);omega
   ·have:=dn.2 a9;have:=e7 a9;omega
 ·
  have cy: ∀w∈Q.filter (λ w↦ w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
    I H 3 (-w)∨I H 3 (w-c-b):=by
   intro w hw H hH b7 c5 b hb
   obtain ⟨s7,dz⟩:=Qb.mp hw
   rcases treeA w s7 H hH b7 c5 b hb with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (i6 H hH) h;have:=oB b hb;omega
   ·have:=z5 (i6 H hH) h;have:=oB b hb;omega
   ·have:=z5 (i6 H hH) h;omega
   ·right;exact h
  have bQ0:(5≤B.card→6≤A.card→(Q.filter (λ w↦ w%2=0)).card=0)∧
    (5≤B.card→A.card=5→(Q.filter (λ w↦ w%2=0)).card≤3)∧
    (B.card=4→6≤A.card→(Q.filter (λ w↦ w%2=0)).card≤2∧
     (A.card=7→(Q.filter (λ w↦ w%2=0)).card=0))∧
    (B.card=3→A.card=7→(Q.filter (λ w↦ w%2=0)).card=0):=by
   have big:5≤B.card→ ∀w∈Q.filter (λ w↦ w%2=0),∀H⊆A,H.card=4→
     L H→I H 3 (-w):=by
    intro h5 w hw H hH b7 c5
    by_contra hn
    have:=zF b7 (C:=B) (f:=fun b=>w-c-b)
     (λ x y f8↦ by simpa using f8) (λ b hb↦ (cy w hw H hH b7 c5 b hb).resolve_left hn)
    omega
   refine ⟨λ h5 h6↦ ?_,λ h5 ha5↦ ?_,λ h4 h6↦ ?_,λ h3 h7↦ ?_⟩
   ·by_contra c6
    obtain ⟨w,hw⟩:=Q0.mp (QY c6)
    exact K1 fA h6 (v:= -w) (λ H hH b7 c5↦ big h5 w hw H hH b7 c5)
   ·have:=kv fA ha5 (V:=(Q.filter (λ w↦ w%2=0)).image Neg.neg)
     (λ v hv H hH b7 c5↦ by
      obtain ⟨w,hw,rfl⟩:=Qd.mp hv
      exact big h5 w hw H hH b7 c5)
    rwa [Qf _ QF] at this
   ·
    have:=ku fA h6 (Q:=(Q.filter (λ w↦ w%2=0)).image Neg.neg) (λ v hv↦ by
     obtain ⟨w,hw,rfl⟩:=Qd.mp hv
     by_cases hd:(3:ℤ)∣(4*(w-c)-B.sum id)
     ·obtain ⟨s,hs⟩:=hd
      refine ⟨s,λ H hH b7 c5↦ ?_⟩
      by_cases hf:I H 3 (-w)
      ·exact Or.inl (by simpa using hf)
      ·right
       have f9:B.image (λ b↦ w-c-b)⊆H.image (λ h↦ H.sum id-h):=by
        intro v ee
        obtain ⟨b,hb,rfl⟩:=Qd.mp ee
        have h3:((H.card:ℤ)-1)=3:=by rw [b7];norm_num
        obtain ⟨g,hg,he⟩:=yR (G:=H)
         (by rw [h3];exact (cy w hw H hH b7 c5 b hb).resolve_left hf)
        exact Qd.mpr ⟨g,hg,he.symm⟩
       have hcB:(B.image (λ b↦ w-c-b)).card=4:=by
        rw [Qf _ (λ x y f8↦ by simpa using f8),h4]
       have hcH:(H.image (λ h↦ H.sum id-h)).card=4:=by
        rw [Qf _ (λ x y f8↦ by simpa using f8),b7]
       have p6:=Qw f9 (by omega)
       have an:=congrArg (λ S↦ S.sum id) p6
       rw [y8,y8,h4,b7] at an
       push_cast at an
       linarith
     ·refine ⟨0,λ H hH b7 c5↦ ?_⟩
      by_cases hf:I H 3 (-w)
      ·exact Or.inl (by simpa using hf)
      ·exfalso
       apply hd
       have f9:B.image (λ b↦ w-c-b)⊆H.image (λ h↦ H.sum id-h):=by
        intro v ee
        obtain ⟨b,hb,rfl⟩:=Qd.mp ee
        have h3:((H.card:ℤ)-1)=3:=by rw [b7];norm_num
        obtain ⟨g,hg,he⟩:=yR (G:=H)
         (by rw [h3];exact (cy w hw H hH b7 c5 b hb).resolve_left hf)
        exact Qd.mpr ⟨g,hg,he.symm⟩
       have hcB:(B.image (λ b↦ w-c-b)).card=4:=by
        rw [Qf _ (λ x y f8↦ by simpa using f8),h4]
       have hcH:(H.image (λ h↦ H.sum id-h)).card=4:=by
        rw [Qf _ (λ x y f8↦ by simpa using f8),b7]
       have p6:=Qw f9 (by omega)
       have an:=congrArg (λ S↦ S.sum id) p6
       rw [y8,y8,h4,b7] at an
       push_cast at an
       exact ⟨H.sum id,by linarith⟩)
    rwa [Qf _ QF] at this
   ·exact kM eA fA h7 oB h3 (c:=c) cy
  have jt: ∀w∈Q.filter (λ w↦ ¬w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
    w-b= -H.sum id∨I H (-2) (w+b)∨w-c=H.sum id:=by
   intro w hw H hH b7 c5 b hb
   obtain ⟨s7,ix⟩:=Qb.mp hw
   rcases treeA w s7 H hH b7 c5 b hb with h| h| h| h| h
   ·have:=z5 (i6 H hH) h;omega
   ·left
    have h':=yd h
    have h4: -(-4:ℤ)=(H.card:ℤ):=by rw [b7];norm_num
    rw [h4] at h'
    have:=zZ h'
    linarith
   ·exact Or.inr (Or.inl h)
   ·right;right;exact zZ (G:=H) (by rw [b7];exact h)
   ·have:=z5 (i6 H hH) h;have:=oB b hb;omega
  have bQ1:(∃H⊆B,H.card=4∧L H)→(Q.filter (λ w↦ ¬w%2=0)).card≤5:=by
   rintro ⟨H,hH,b7,c5⟩
   refine ys b7 (e:=c+H.sum id) (λ v hv↦ ?_)
   obtain ⟨s7,ix⟩:=Qb.mp hv
   rcases treeB v s7 H hH b7 c5 a0 dq with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (p5 H hH) h;have:=eA a0 dq;omega
   ·have:=z5 (p5 H hH) h;have:=eA a0 dq;omega
   ·right;have:=zZ (G:=H) (by rw [b7];exact h);linarith
   ·have:=z5 (p5 H hH) h;have:=eA a0 dq;omega
  obtain ⟨p1,p2,p3,p4⟩:=bQ0
  rcases (show 5≤B.card∨(B.card=4∧L B)∨
    (B.card≤4∧(B.card=4→ ¬L B)) by
    by_cases h:B.card=4∧L B
    ·exact Or.inr (Or.inl h)
    ·rcases (show 5≤B.card∨B.card≤4 by omega) with h1| h1
     ·exact Or.inl h1
     ·exact Or.inr (Or.inr ⟨h1,λ h4 ha↦ h ⟨h4,ha⟩⟩)) with
   h| ⟨h,ha⟩| ⟨h,r5⟩
  ·have:=bQ1 (ub (Or.inl h))
   rcases (show A.card=5∨6≤A.card by omega) with ha| ha
   ·have:=p2 h ha;omega
   ·have:=p1 h ha;omega
  ·have:=bQ1 (ub (Or.inr ⟨h,ha⟩))
   rcases (show A.card=6∨A.card=7 by omega) with a9| a9
   ·have:=(p3 h (by omega)).1;omega
   ·have:=(p3 h (by omega)).2 a9;omega
  ·have dn:=vS eA fA (by omega) oB (by omega) h r5 ft hc jt
   rcases (show A.card=6∨A.card=7 by omega) with a9| a9
   ·
    have h4:B.card=4:=by omega
    have:=dn.1 a9
    have z:(Q.filter (λ w↦ w%2=0)).card=0:=by
     by_contra c6
     obtain ⟨w,hw⟩:=Q0.mp (QY c6)
     refine K1 fA (by omega) (v:= -w) (λ H hH b7 c5↦ ?_)
     by_contra hn
     apply r5 h4
     have f9:B.image (λ b↦ w-c-b)⊆H.image (λ h↦ H.sum id-h):=by
      intro v ee
      obtain ⟨b,hb,rfl⟩:=Qd.mp ee
      have h3:((H.card:ℤ)-1)=3:=by rw [b7];norm_num
      obtain ⟨g,hg,he⟩:=yR (G:=H)
       (by rw [h3];exact (cy w hw H hH b7 c5 b hb).resolve_left hn)
      exact Qd.mpr ⟨g,hg,he.symm⟩
     have p6:=Qw f9 (by
      rw [Qf _ (λ x y f8↦ by simpa using f8),
       Qf _ (λ x y f8↦ by simpa using f8),h4,b7])
     have hB:B=H.image (zX (w-c-H.sum id) 1):=by
      ext x
      constructor
      ·intro hx
       have:w-c-x∈H.image (λ h↦ H.sum id-h):=p6▸Q3 _ hx
       obtain ⟨g,hg,he⟩:=Qd.mp this
       exact Qd.mpr ⟨g,hg,by simp only [zX];linarith⟩
      ·intro hx
       obtain ⟨g,hg,rfl⟩:=Qd.mp hx
       have:H.sum id-g∈B.image (λ b↦ w-c-b):=p6.symm▸Q3 _ hg
       obtain ⟨b,hb,he⟩:=Qd.mp this
       have:zX (w-c-H.sum id) 1 g=b:=by simp only [zX];linarith
       rw [this];exact hb
     rw [hB]
     exact (zd QV).mpr c5
    omega
   ·have:=dn.2 a9
    rcases (show B.card=4∨B.card=3 by omega) with h4| h3
    ·have:=(p3 h4 (by omega)).2 a9;omega
    ·have:=p4 h3 a9;omega
theorem kd {X P U:Finset ℤ} (hX:Free 6 X) (ft:10≤X.card) (hU:U.Nonempty)
  (hU5:U.card≤5)
  (hP: ∀p∈P,∀u∈U,∀G⊆X,G.card=5→L G→I G (-3) p∨I G 4 (p-u)):
  P.card+X.card+U.card≤24:=by
 obtain ⟨u,hu⟩:=hU
 obtain ⟨A,B,r,s,hs,eA,oB,ab,p9,g6,f6,s5,d8⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=d8 5 hX
 have cA:=z8 fA
 have i4:s≠0:=hs.ne'
 have nx:Disjoint A B:=Qa.mpr λ x hx m8↦ by
  have:=eA x hx;have:=oB x m8;omega
 have d94:(A∪B).card=X.card:=by rw [Qk nx];omega
 have fAB:Free 6 (A∪B):=(yi i4).mp (s5▸hX)
 obtain ⟨H0,ai,ar,ba⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,j5⟩:=p9
 obtain ⟨fx,cq⟩:=zc (a:=b0) (c:=0)
  (λ x hx↦ by have:=eA x (ai hx);omega) (by have:=oB b0 j5;omega) ba
 have jz:insert b0 H0⊆A∪B:=
  Qe (Qh _ j5) (ai.trans Qx)
 have jy:(insert b0 H0).card=5:=by rw [card_insert_of_notMem fx,ar]
 have img: ∀p∈P,∀u'∈U,∀G⊆A∪B,G.card=5→L G→
   (∃w,p= -3*r+s*w∧I G (-3) w)∨
    (∃t,p-u'=4*r+s*t∧I G 4 t):=by
  intro p hp u' m9 G hG d9 f7
  have jx:G.image (zX r s)⊆X:=by rw [s5];exact Qt hG
  rcases hP p hp u' m9 _ jx (by rw [z4 i4,d9])
   ((zd i4).mpr f7) with h| h
  ·left
   obtain ⟨w,hw,hf⟩:=(z9 i4).mp h
   exact ⟨w,by linarith,hf⟩
  ·right
   obtain ⟨t,ht,hf⟩:=(z9 i4).mp h
   exact ⟨t,by linarith,hf⟩
 have cz: ∀p∈P,s∣p+3*r:=by
  intro p hp
  by_contra gx
  have opt2: ∀G⊆A∪B,G.card=5→L G→ ∃t,p-u=4*r+s*t∧I G 4 t:=by
   intro G hG d9 f7
   rcases img p hp u hu G hG d9 f7 with ⟨w,hw,-⟩| h
   ·exact absurd ⟨w,by linarith⟩ gx
   ·exact h
  obtain ⟨t,ht,-⟩:=opt2 _ jz jy cq
  refine qC fAB (by omega) (t:=t) (λ G hG d9 f7↦ ?_)
  obtain ⟨t',i3,hf⟩:=opt2 G hG d9 f7
  have:t'=t:=mul_left_cancel₀ i4 (by linarith)
  rwa [this] at hf
 by_cases hc: ∀u'∈U,s∣u'+7*r
 ·
  have hcu: ∀u'∈U,s*((u'+7*r)/s)=u'+7*r:=
   λ u' m9↦ Qv (hc u' m9)
  have key: ∀p∈P,p= -3*r+s*((p+3*r)/s)∧ ∀u'∈U,
    ∀G⊆A∪B,G.card=5→L G→
     I G (-3) ((p+3*r)/s)∨I G 4 ((p+3*r)/s-(u'+7*r)/s):=by
   intro p hp
   have hpw:s*((p+3*r)/s)=p+3*r:=Qv (cz p hp)
   refine ⟨by linarith,λ u' m9 G hG d9 f7↦ ?_⟩
   have a8:=hcu u' m9
   rcases img p hp u' m9 G hG d9 f7 with ⟨w,hw,hf⟩| ⟨t,ht,hf⟩
   ·left
    have:w=(p+3*r)/s:=mul_left_cancel₀ i4 (by linarith)
    rwa [←this]
   ·right
    have:t=(p+3*r)/s-(u'+7*r)/s:=
     mul_left_cancel₀ i4 (by rw [mul_sub];linarith)
    rwa [←this]
  have ng:(P.image (λ p↦ (p+3*r)/s)).card=P.card:=by
   refine card_image_of_injOn (λ p hp p' cu he↦ ?_)
   have h1:=(key p hp).1
   have h2:=(key p' cu).1
   rw [he] at h1
   linarith
  have hCc:(U.image (λ u'↦ (u'+7*r)/s)).card=U.card:=by
   refine card_image_of_injOn (λ u' m9 u'' b81 he↦ ?_)
   have h1:=hcu u' m9
   have h2:=hcu u'' b81
   rw [he] at h1
   linarith
  have:=kK eA oB fA fB g6 ⟨b0,j5⟩ (by omega)
   (Cs:=U.image (λ u'↦ (u'+7*r)/s)) ⟨_,Q3 _ hu⟩ (by rw [hCc];omega)
   (Q:=P.image (λ p↦ (p+3*r)/s)) (λ c a8 w hw G hG d9 f7↦ by
    obtain ⟨u',m9,rfl⟩:=Qd.mp a8
    obtain ⟨p,hp,rfl⟩:=Qd.mp hw
    exact (key p hp).2 u' m9 G hG d9 f7)
  rw [ng,hCc] at this
  omega
 ·
  push_neg at hc
  obtain ⟨u1,hu1,bv⟩:=hc
  have b83: ∀p∈P,∀G⊆X,G.card=5→L G→I G (-3) p:=by
   intro p hp G hG d9 f7
   rcases hP p hp u1 hu1 G hG d9 f7 with h| h
   ·exact h
   ·exfalso
    obtain ⟨G',ts,rfl⟩:=zt (s5▸hG)
    obtain ⟨t,ht,-⟩:=(z9 i4).mp h
    obtain ⟨k,hk⟩:=cz p hp
    exact bv ⟨k-t,by linarith⟩
  have:=(wl hX (by omega) b83).1
  omega
lemma yf {H:Finset ℤ} {c:ℤ} (hH: ∀x∈H,x%2=c%2) (hc:H.card=4):
  H.sum id%2=0:=by
 have hf:I H (H.card:ℤ) (H.sum id):=
  ⟨H,QK _, ∅,empty_subset _,disjoint_empty_right _,by simp,by simp⟩
 have:=z5 hH hf
 rw [hc] at this
 push_cast at this
 omega
lemma qO {X:Finset ℤ} (hX:Free 6 X) (b6:12≤X.card) {v σ:ℤ}
  (h: ∀G⊆X,G.card=5→L G→I G 4 v∨G.sum id=σ):False:=by
 obtain ⟨A,B,r,s,hs,eA,oB,ab,p9,g6,f6,s5,d8⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=d8 5 hX
 have cA:=z8 fA
 have i4:s≠0:=hs.ne'
 have i6: ∀H⊆A,∀x∈H,x%2=0%2:=fun H hH x hx=>by
  have:=eA x (hH hx);omega
 have p5: ∀H⊆B,∀x∈H,x%2=1%2:=fun H hH x hx=>by
  have:=oB x (hH hx);omega
 have img: ∀G⊆A∪B,G.card=5→L G→
   (∃g∈G,v-4*r=s*(G.sum id-g))∨5*r+s*G.sum id=σ:=by
  intro G hG d9 f7
  have jx:G.image (zX r s)⊆X:=by rw [s5];exact Qt hG
  rcases h _ jx (by rw [z4 i4,d9]) ((zd i4).mpr f7) with
   hf| hf
  ·left
   obtain ⟨t,ht,hft⟩:=(z9 i4).mp hf
   have h4:((G.card:ℤ)-1)=4:=by rw [d9];norm_num
   obtain ⟨g,hg,ml⟩:=yR (G:=G) (by rw [h4];exact hft)
   exact ⟨g,hg,by rw [←ml];linarith⟩
  ·right
   rw [zk i4,d9] at hf
   push_cast at hf
   linarith
 have kill: ∀Y Z:Finset ℤ,Disjoint Y Z→5≤Y.card→5≤Z.card→
   (∀H⊆Y,H.card=4→L H→ ∀z∈Z,
    ∃g∈insert z H,v-4*r=s*((insert z H).sum id-g))→False:=by
  intro Y Z fq hY5 hZ5 j0
  have key: ∀H⊆Y,H.card=4→L H→v-4*r=s*H.sum id:=by
   intro H hH b7 c5
   by_contra c6
   have f9:Z⊆H.image (λ h↦ (v-4*r)/s-H.sum id+h):=by
    intro z hz
    have iv:z∉H:=fun dw=>Qa.mp fq (hH dw) hz
    obtain ⟨g,hg,ml⟩:=j0 H hH b7 c5 z hz
    rw [Qm iv,id_eq] at ml
    rcases Qp.mp hg with rfl| hgH
    ·exact absurd (by rw [ml];ring) c6
    ·have g5:s∣v-4*r:=⟨z+H.sum id-g,ml⟩
     have hq:=Qv g5
     have h1:s*((v-4*r)/s)=s*(z+H.sum id-g):=by rw [hq,ml]
     have h2:=mul_left_cancel₀ i4 h1
     exact Qd.mpr ⟨g,hgH,by linarith⟩
   have:=(Qo f9).trans Q7
   omega
  obtain ⟨H1,cm,H2,dr,az,co,bl,cp,c6⟩:=zy hY5
  have k1:=key H1 cm az bl
  have k2:=key H2 dr co cp
  exact c6 (mul_left_cancel₀ i4 (by linarith))
 have nx:Disjoint A B:=Qa.mpr λ x hx m8↦ by
  have:=eA x hx;have:=oB x m8;omega
 have treeA: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   insert b H⊆A∪B∧(insert b H).card=5∧L (insert b H)∧b∉H:=by
  intro H hH b7 c5 b hb
  obtain ⟨u7,f7⟩:=zc (a:=b) (i6 H hH) (by have:=oB b hb;omega) c5
  exact ⟨Qe (Qh _ hb) (hH.trans Qx),
   by rw [card_insert_of_notMem u7,b7],f7,u7⟩
 have treeB: ∀H⊆B,H.card=4→L H→ ∀a∈A,
   insert a H⊆A∪B∧(insert a H).card=5∧L (insert a H)∧a∉H:=by
  intro H hH b7 c5 a ha
  obtain ⟨ay,f7⟩:=zc (a:=a) (p5 H hH) (by have:=eA a ha;omega) c5
  exact ⟨Qe (Qj _ ha) (hH.trans Q6),
   by rw [card_insert_of_notMem ay,b7],f7,ay⟩
 by_cases hσ: ∃H⊆A,H.card=4∧L H∧ ∃b∈B,5*r+s*(insert b H).sum id=σ
 ·
  obtain ⟨H0,ai,ar,ba,b0,j5,a06⟩:=hσ
  refine kill B A nx.symm (by omega) (by omega) (λ H hH b7 c5 a ha↦ ?_)
  obtain ⟨an,bi,bj,ay⟩:=treeB H hH b7 c5 a ha
  rcases img _ an bi bj with h1| h1
  ·exact h1
  ·exfalso
   obtain ⟨-,-,-,c05⟩:=treeA H0 ai ar ba b0 j5
   rw [Qm ay,id_eq] at h1
   rw [Qm c05,id_eq] at a06
   have e1:=yf (p5 H hH) b7
   have e2:=yf (i6 H0 ai) ar
   have e3:=eA a ha
   have e4:=oB b0 j5
   have h2:s*(a+H.sum id)=s*(b0+H0.sum id):=by linear_combination h1-a06
   have h3:=mul_left_cancel₀ i4 h2
   omega
 ·push_neg at hσ
  refine kill A B nx (by omega) (by omega) (λ H hH b7 c5 b hb↦ ?_)
  obtain ⟨an,bi,bj,-⟩:=treeA H hH b7 c5 b hb
  rcases img _ an bi bj with h1| h1
  ·exact h1
  ·exact absurd h1 (hσ H hH b7 c5 b hb)
lemma xn (a b c d e f:ℤ):({a,b,c,d,e,f}:Finset ℤ).card≤6:=by
 have:({a,b,c,d,e,f}:Finset ℤ)=[a,b,c,d,e,f].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
def zD (a1 a2 a3 b:ℤ):Finset ℤ:=
 {-(2*a1+(2*b+1)),-(2*a2+(2*b+1)),-(2*a3+(2*b+1)),
  2*a1-2*a2-2*a3-(2*b+1),2*a2-2*a1-2*a3-(2*b+1),
  2*a3-2*a1-2*a2-(2*b+1),(2*b+1)-2*a1-2*a2-2*a3}
lemma v7 {a1 a2 a3 b1 b2:ℤ} (b6:a1<a2) (b8:a2<a3) (hb:b1<b2):
  (zD a1 a2 a3 b1∩zD a1 a2 a3 b2).card≤6:=by
 by_contra hc
 push_neg at hc
 have c1:(zD a1 a2 a3 b1).card≤7:=zs _ _ _ _ _ _ _
 have c2:(zD a1 a2 a3 b2).card≤7:=zs _ _ _ _ _ _ _
 have e1:zD a1 a2 a3 b1∩zD a1 a2 a3 b2=zD a1 a2 a3 b1:=
  Qw QJ (by omega)
 have e2:zD a1 a2 a3 b1∩zD a1 a2 a3 b2=zD a1 a2 a3 b2:=
  Qw inter_subset_right (by omega)
 have m1:2*a3-2*a1-2*a2-(2*b1+1)∈zD a1 a2 a3 b2:=by
  rw [←e2,e1];simp [zD]
 have m2:2*a1-2*a2-2*a3-(2*b2+1)∈zD a1 a2 a3 b1:=by
  rw [←e1,e2];simp [zD]
 simp only [zD,mem_insert,mem_singleton] at m1 m2
 have e1:2*a3=b1+b2+1:=by clear m2;omega
 have e2:2*a1=b1+b2+1:=by clear m1;omega
 omega
lemma zK {a1 a2 a3 b w:ℤ} (b6:a1≠a2) (d6:a1≠a3) (b8:a2≠a3)
  (h:I {2*a1,2*a2,2*a3,2*b+1} (-2) w):
  (w%2=0→w= -(2*a1+2*a2)∨w= -(2*a1+2*a3)∨w= -(2*a2+2*a3))∧
  (w%2=1→w∈zD a1 a2 a3 b):=by
 have k:=xt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
 constructor
 ·intro he
  rcases k with k| k| k| k| k| k| k| k| k| k
  ·exact Or.inl k
  ·exact Or.inr (Or.inl k)
  ·exfalso;omega
  ·exact Or.inr (Or.inr k)
  all_goals exfalso;omega
 ·intro ho
  rcases k with k| k| k| k| k| k| k| k| k| k<;>
   first| (exfalso;omega)| (rw [k];simp [zD])
lemma wX {b1 b2 b3 a w:ℤ} (b6:b1≠b2) (d6:b1≠b3) (b8:b2≠b3)
  (h:I {2*b1+1,2*b2+1,2*b3+1,2*a} (-2) w) (he:w%2=0):
  w= -((2*b1+1)+(2*b2+1))∨w= -((2*b1+1)+(2*b3+1))∨
   w= -((2*b2+1)+(2*b3+1)):=by
 have k:=xt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
 rcases k with k| k| k| k| k| k| k| k| k| k
 ·exact Or.inl k
 ·exact Or.inr (Or.inl k)
 ·exfalso;omega
 ·exact Or.inr (Or.inr k)
 all_goals exfalso;omega
lemma vG {a1 a2 a3 b1 b2:ℤ} (b6:a1<a2) (b8:a2<a3) (hb:b1<b2)
  {W:Finset ℤ}
  (hW: ∀w∈W,I {2*a1,2*a2,2*a3,2*b1+1} (-2) w∧
   I {2*a1,2*a2,2*a3,2*b2+1} (-2) w):W.card≤9:=by
 have f9:W⊆({-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)}:Finset ℤ)∪
   (zD a1 a2 a3 b1∩zD a1 a2 a3 b2):=by
  intro w hw
  obtain ⟨f1,f2⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  rcases Qr w with he| ho
  ·refine Qj _ ?_
   rcases s1.1 he with h| h| h<;>(rw [h];simp)
  ·exact Qh _ (Qy.mpr ⟨s1.2 ho,s2.2 ho⟩)
 have:=Qo f9
 have:=QW ({-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)}:Finset ℤ)
  (zD a1 a2 a3 b1∩zD a1 a2 a3 b2)
 have:=zG (-(2*a1+2*a2)) (-(2*a1+2*a3)) (-(2*a2+2*a3))
 have:=v7 b6 b8 hb
 omega
lemma kb {e1 e2 e3 e4 y:ℤ} (b6:e1<e2) (b8:e2<e3) (j6:e3<e4)
  (i2:e1+e4=e2+e3) {W:Finset ℤ}
  (hW: ∀w∈W,I {2*e1,2*e2,2*e3,2*y+1} (-2) w∧
   I {2*e1,2*e2,2*e4,2*y+1} (-2) w):W.card≤9:=by
 have f9:W⊆({-(2*e1+2*e2),-(2*e2+2*e3)}:Finset ℤ)∪zD e1 e2 e3 y:=by
  intro w hw
  obtain ⟨f1,f2⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  rcases Qr w with he| ho
  ·refine Qj _ ?_
   have k2:=s2.1 he
   rcases s1.1 he with h| h| h
   ·rw [h];simp
   ·exfalso;omega
   ·rw [h];simp
  ·exact Qh _ (s1.2 ho)
 have:=Qo f9
 have:=QW ({-(2*e1+2*e2),-(2*e2+2*e3)}:Finset ℤ) (zD e1 e2 e3 y)
 have:({-(2*e1+2*e2),-(2*e2+2*e3)}:Finset ℤ).card≤2:=card_le_two
 have:=zs (-(2*e1+(2*y+1))) (-(2*e2+(2*y+1)))
  (-(2*e3+(2*y+1))) (2*e1-2*e2-2*e3-(2*y+1))
  (2*e2-2*e1-2*e3-(2*y+1)) (2*e3-2*e1-2*e2-(2*y+1))
  ((2*y+1)-2*e1-2*e2-2*e3)
 simp only [zD] at*
 omega
lemma vF {e1 e2 e3 e4 y1 y2:ℤ} (b6:e1<e2) (b8:e2<e3) (j6:e3<e4)
  (i2:e1+e4=e2+e3) (hy:y1<y2) {W:Finset ℤ}
  (hW: ∀w∈W,I {2*e1,2*e2,2*e3,2*y1+1} (-2) w∧
   I {2*e1,2*e2,2*e3,2*y2+1} (-2) w∧
   I {2*e1,2*e2,2*e4,2*y1+1} (-2) w∧
   I {2*e1,2*e3,2*e4,2*y1+1} (-2) w):W.card≤7:=by
 have f9:W⊆({-(2*e2+2*e3)}:Finset ℤ)∪
   (zD e1 e2 e3 y1∩zD e1 e2 e3 y2):=by
  intro w hw
  obtain ⟨f1,f2,f3,f4⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  have s3:=zK (by omega) (by omega) (by omega) f3
  have s4:=zK (by omega) (by omega) (by omega) f4
  rcases Qr w with he| ho
  ·refine Qj _ ?_
   have k3:=s3.1 he
   have k4:=s4.1 he
   rcases s1.1 he with h| h| h
   ·exfalso;clear k3;omega
   ·exfalso;clear k4;omega
   ·rw [h];simp
  ·exact Qh _ (Qy.mpr ⟨s1.2 ho,s2.2 ho⟩)
 have:=Qo f9
 have:=QW ({-(2*e2+2*e3)}:Finset ℤ) (zD e1 e2 e3 y1∩zD e1 e2 e3 y2)
 rw [Q8] at this
 have:=v7 b6 b8 hy
 omega
def zh (u α β κ:ℤ):Finset ℤ:=
 {u,u+α,u+2*α,u+α+β,u+2*α+β,u+2*α+2*β,κ-u}
lemma vm {u α β κ:ℤ} (h:α=β):(zh u α β κ).card≤6:=by
 refine (Qo (s:=zh u α β κ)
  (t:={u,u+α,u+2*α,u+2*α+β,u+2*α+2*β,κ-u})
  (λ x hx↦ ?_)).trans (xn _ _ _ _ _ _)
 simp only [zh,mem_insert,mem_singleton] at hx⊢
 omega
lemma wU {u α β κ:ℤ} (h:κ-u=u+2*α+2*β):(zh u α β κ).card≤6:=by
 refine (Qo (s:=zh u α β κ)
  (t:={u,u+α,u+2*α,u+α+β,u+2*α+β,u+2*α+2*β})
  (λ x hx↦ ?_)).trans (xn _ _ _ _ _ _)
 simp only [zh,mem_insert,mem_singleton] at hx⊢
 omega
lemma wV {u α β κ:ℤ} (h:κ-u=u):(zh u α β κ).card≤6:=by
 refine (Qo (s:=zh u α β κ)
  (t:={u,u+α,u+2*α,u+α+β,u+2*α+β,u+2*α+2*β})
  (λ x hx↦ ?_)).trans (xn _ _ _ _ _ _)
 simp only [zh,mem_insert,mem_singleton] at hx⊢
 omega
lemma vJ {u1 u3 α β κ:ℤ} (hα:0<α) (hβ:0<β) (d6:u3<u1) (hαβ:α≠β)
  (k1:κ-u1≠u3) (k3:κ-u3≠u1+2*α+2*β)
  (F1:u1=u3∨u1=u3+α∨u1=u3+2*α∨u1=u3+α+β∨u1=u3+2*α+β∨
   u1=u3+2*α+2*β∨u1=κ-u3)
  (F2:u1+α=u3∨u1+α=u3+α∨u1+α=u3+2*α∨u1+α=u3+α+β∨
   u1+α=u3+2*α+β∨u1+α=u3+2*α+2*β∨u1+α=κ-u3)
  (F3:u1+2*α=u3∨u1+2*α=u3+α∨u1+2*α=u3+2*α∨
   u1+2*α=u3+α+β∨u1+2*α=u3+2*α+β∨u1+2*α=u3+2*α+2*β∨
   u1+2*α=κ-u3)
  (F4:u1+α+β=u3∨u1+α+β=u3+α∨u1+α+β=u3+2*α∨
   u1+α+β=u3+α+β∨u1+α+β=u3+2*α+β∨
   u1+α+β=u3+2*α+2*β∨u1+α+β=κ-u3)
  (F5:u1+2*α+β=u3∨u1+2*α+β=u3+α∨u1+2*α+β=u3+2*α∨
   u1+2*α+β=u3+α+β∨u1+2*α+β=u3+2*α+β∨
   u1+2*α+β=u3+2*α+2*β∨u1+2*α+β=κ-u3)
  (G1:u3+2*α+2*β=u1∨u3+2*α+2*β=u1+α∨
   u3+2*α+2*β=u1+2*α∨u3+2*α+2*β=u1+α+β∨
   u3+2*α+2*β=u1+2*α+β∨u3+2*α+2*β=u1+2*α+2*β∨
   u3+2*α+2*β=κ-u1)
  (G2:u3+α=u1∨u3+α=u1+α∨u3+α=u1+2*α∨u3+α=u1+α+β∨
   u3+α=u1+2*α+β∨u3+α=u1+2*α+2*β∨u3+α=κ-u1)
  (G4:u3+α+β=u1∨u3+α+β=u1+α∨u3+α+β=u1+2*α∨
   u3+α+β=u1+α+β∨u3+α+β=u1+2*α+β∨
   u3+α+β=u1+2*α+2*β∨u3+α+β=κ-u1):False:=by
 have j4:u1-u3=α∨u1-u3=2*α∨u1-u3=α+β∨u1-u3=2*α+β∨
   u1-u3=2*α+2*β:=by clear F2 F3 F4 F5 G1 G2 G4;omega
 have t7:u1-u3=2*α+2*β∨u1-u3=α+2*β∨u1-u3=2*β∨
   u1-u3=α+β∨u1-u3=β:=by clear F1 F2 F3 F4 F5 G2 G4;omega
 have hd:u1-u3=α+β∨u1-u3=2*α+2*β∨(u1-u3=α∧α=2*β)∨
   (u1-u3=2*α∧(β=2*α∨α=2*β))∨(u1-u3=2*α+β∧β=2*α):=by
  clear F1 F2 F3 F4 F5 G1 G2 G4;omega
 clear F1 G1 j4 t7
 rcases hd with hd| hd| ⟨hd,hr⟩| ⟨hd,hr| hr⟩| ⟨hd,hr⟩
 ·have e3:u1+2*α=κ-u3:=by clear F2 F4 F5 G2 G4;omega
  have e5:u1+2*α+β=κ-u3:=by clear F2 F3 F4 G2 G4;omega
  omega
 ·have e2:u1+α=κ-u3:=by clear F3 F4 F5 G2 G4;omega
  have e3:u1+2*α=κ-u3:=by clear F2 F4 F5 G2 G4;omega
  omega
 ·have e5:u1+2*α+β=κ-u3:=by clear F2 F3 F4 G2 G4;omega
  have g4:u3+α+β=κ-u1:=by clear F2 F3 F4 F5 G2;omega
  omega
 ·have e4:u1+α+β=κ-u3:=by clear F2 F3 F5 G2 G4;omega
  have g2:u3+α=κ-u1:=by clear F2 F3 F4 F5 G4;omega
  omega
 ·have e3:u1+2*α=κ-u3:=by clear F2 F4 F5 G2 G4;omega
  have e4:u1+α+β=κ-u3:=by clear F2 F3 F5 G2 G4;omega
  omega
 ·have e2:u1+α=κ-u3:=by clear F3 F4 F5 G2 G4;omega
  have e4:u1+α+β=κ-u3:=by clear F2 F3 F5 G2 G4;omega
  omega
lemma vs {u α β κ x:ℤ} (h:x=u∨x=u+α∨x=u+2*α∨x=u+α+β∨
  x=u+2*α+β∨x=u+2*α+2*β∨x=κ-u):x∈zh u α β κ:=by
 simp only [zh,mem_insert,mem_singleton];exact h
lemma xH {a1 a2 a3 b w:ℤ} (h:w∈zD a1 a2 a3 b):
  w-(2*a1-2*a2-2*a3)∈
   zh (-(2*b+1)) (2*a2-2*a1) (2*a3-2*a2) (-(4*a1)):=by
 apply vs
 simp only [zD,mem_insert,mem_singleton] at h
 rcases h with h| h| h| h| h| h| h
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
 ·exact Or.inr (Or.inl (by linarith))
 ·exact Or.inl (by linarith)
 ·exact Or.inr (Or.inr (Or.inl (by linarith)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))
lemma qa (u α β κ:ℤ):u∈zh u α β κ∧u+α∈zh u α β κ∧
  u+2*α∈zh u α β κ∧u+α+β∈zh u α β κ∧u+2*α+β∈zh u α β κ∧
  u+2*α+2*β∈zh u α β κ∧κ-u∈zh u α β κ:=by
 simp only [zh,mem_insert,mem_singleton,true_or,or_true,and_self]
lemma wG {v x α β κ:ℤ} (hα:0<α) (hβ:0<β) (h:x∈zh v α β κ)
  (hx:x<v∨v+2*α+2*β<x):x=κ-v:=by
 simp only [zh,mem_insert,mem_singleton] at h
 rcases h with h| h| h| h| h| h| h<;>first| exact h| omega
lemma vl {u1 u2 u3 α β κ:ℤ} (hα:0<α) (hβ:0<β) (b6:u2<u1)
  (b8:u3<u2):
  (zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ).card≤5:=by
 by_contra hc
 push Not at hc
 have c1:(zh u1 α β κ).card≤7:=zs _ _ _ _ _ _ _
 have c3:(zh u3 α β κ).card≤7:=zs _ _ _ _ _ _ _
 have hM:u1+2*α+2*β∉zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ:=fun hm↦by
  linarith [wG hα hβ (Qy.mp (Qy.mp hm).1).2 (.inr (by linarith)),
   wG hα hβ (Qy.mp hm).2 (.inr (by linarith))]
 have hm:u3∉zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ:=fun hm↦by
  linarith [wG hα hβ (Qy.mp (Qy.mp hm).1).1 (.inl (b8.trans b6)),
   wG hα hβ (Qy.mp (Qy.mp hm).1).2 (.inl b8)]
 obtain ⟨m1,m2,m3,m4,m5,hM1,m7⟩:=qa u1 α β κ
 obtain ⟨fl,n2,-,n4,-,n6,n7⟩:=qa u3 α β κ
 have e1:zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ=
   (zh u1 α β κ).erase (u1+2*α+2*β):=by
  apply Qw
  ·intro x hx
   exact Zk.mpr ⟨by rintro rfl;exact hM hx,(Qy.mp (Qy.mp hx).1).1⟩
  ·rw [QR hM1];omega
 have e3:zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ=
   (zh u3 α β κ).erase u3:=by
  apply Qw
  ·intro x hx
   exact Zk.mpr ⟨by rintro rfl;exact hm hx,(Qy.mp hx).2⟩
  ·rw [QR fl];omega
 have s1:7≤(zh u1 α β κ).card:=by
  have:=congrArg card e1;rw [QR hM1] at this;omega
 have s3:7≤(zh u3 α β κ).card:=by
  have:=congrArg card e3;rw [QR fl] at this;omega
 have hαβ:α≠β:=fun h=>by have:=vm (u:=u1) (κ:=κ) h;omega
 have am:κ-u1≠u1+2*α+2*β:=fun h=>by have:=wU h;omega
 have hx3:κ-u3≠u3:=fun h=>by have:=wV (α:=α) (β:=β) h;omega
 have t13: ∀p∈zh u1 α β κ,p≠u1+2*α+2*β→p∈zh u3 α β κ∧p≠u3:=by
  intro p hp c6
  have:p∈(zh u3 α β κ).erase u3:=by rw [←e3,e1];exact Zk.mpr ⟨c6,hp⟩
  exact ⟨(Zk.mp this).2,(Zk.mp this).1⟩
 have t31: ∀p∈zh u3 α β κ,p≠u3→p∈zh u1 α β κ∧p≠u1+2*α+2*β:=by
  intro p hp c6
  have:p∈(zh u1 α β κ).erase (u1+2*α+2*β):=by
   rw [←e1,e3];exact Zk.mpr ⟨c6,hp⟩
  exact ⟨(Zk.mp this).2,(Zk.mp this).1⟩
 have k1:=(t13 _ m7 am).2
 have k3:=(t31 _ n7 hx3).2
 have F1:=(t13 _ m1 (Q1 (by linarith))).1
 have F2:=(t13 _ m2 (Q1 (by linarith))).1
 have F3:=(t13 _ m3 (Q1 (by linarith))).1
 have F4:=(t13 _ m4 (Q1 (by linarith))).1
 have F5:=(t13 _ m5 (Q1 (by linarith))).1
 have G1:=(t31 _ n6 (Zu (by linarith))).1
 have G2:=(t31 _ n2 (Zu (by linarith))).1
 have G4:=(t31 _ n4 (Zu (by linarith))).1
 clear t13 t31 e1 e3 s1 s3 hc c1 c3 hM hm hM1 fl
 simp only [zh,mem_insert,mem_singleton] at F1 F2 F3 F4 F5 G1 G2 G4
 exact vJ hα hβ (b8.trans b6) hαβ k1 k3 F1 F2 F3 F4 F5 G1 G2 G4
lemma qG {a1 a2 a3 b1 b2 b3:ℤ} (b6:a1<a2) (b8:a2<a3) (g12:b1<b2)
  (g23:b2<b3) {W:Finset ℤ}
  (hW: ∀w∈W,I {2*a1,2*a2,2*a3,2*b1+1} (-2) w∧
   I {2*a1,2*a2,2*a3,2*b2+1} (-2) w∧
   I {2*a1,2*a2,2*a3,2*b3+1} (-2) w∧
   I {2*b1+1,2*b2+1,2*b3+1,2*a1} (-2) w):W.card≤7:=by
 set EC:Finset ℤ:={-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)} with tu
 set EO:Finset ℤ:={-((2*b1+1)+(2*b2+1)),-((2*b1+1)+(2*b3+1)),
  -((2*b2+1)+(2*b3+1))} with hEO
 set m0:=2*a1-2*a2-2*a3 with gz
 set α:=2*a2-2*a1 with hα
 set β:=2*a3-2*a2 with hβ
 set κ:= -(4*a1) with hκ
 have hE:(EC∩EO).card≤2:=by
  by_contra hc
  push_neg at hc
  have cE:EC.card≤3:=zG _ _ _
  have e:EC∩EO=EC:=Qw QJ (by omega)
  have m1: -(2*a1+2*a2)∈EO:=by
   have: -(2*a1+2*a2)∈EC∩EO:=by rw [e];simp [tu]
   exact (Qy.mp this).2
  have m2: -(2*a1+2*a3)∈EO:=by
   have: -(2*a1+2*a3)∈EC∩EO:=by rw [e];simp [tu]
   exact (Qy.mp this).2
  have m3: -(2*a2+2*a3)∈EO:=by
   have: -(2*a2+2*a3)∈EC∩EO:=by rw [e];simp [tu]
   exact (Qy.mp this).2
  simp only [hEO,mem_insert,mem_singleton] at m1 m2 m3
  omega
 have hO:=vl (u1:= -(2*b1+1)) (u2:= -(2*b2+1)) (u3:= -(2*b3+1))
  (α:=α) (β:=β) (κ:=κ) (by omega) (by omega) (by omega) (by omega)
 have f9:W⊆(EC∩EO)∪
   ((zh (-(2*b1+1)) α β κ∩zh (-(2*b2+1)) α β κ∩
    zh (-(2*b3+1)) α β κ).image (· +m0)):=by
  intro w hw
  obtain ⟨f1,f2,f3,f4⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  have s3:=zK (by omega) (by omega) (by omega) f3
  rcases Qr w with he| ho
  ·refine Qj _ (Qy.mpr ⟨?_, ?_⟩)
   ·rcases s1.1 he with h| h| h<;>(rw [h];simp [tu])
   ·rcases wX (by omega) (by omega) (by omega) f4 he with h| h| h<;>
     (rw [h];simp [hEO])
  ·exact Qh _ (Qd.mpr ⟨w-m0,Qy.mpr ⟨Qy.mpr
    ⟨xH (s1.2 ho),xH (s2.2 ho)⟩,xH (s3.2 ho)⟩,by ring⟩)
 have:=Qo f9
 have:=QW (EC∩EO) ((zh (-(2*b1+1)) α β κ∩
  zh (-(2*b2+1)) α β κ∩zh (-(2*b3+1)) α β κ).image (· +m0))
 have:=Q7 (s:=zh (-(2*b1+1)) α β κ∩zh (-(2*b2+1)) α β κ∩
  zh (-(2*b3+1)) α β κ) (f:=(· +m0))
 omega
theorem vy {Y Z:Finset ℤ} (fY:Free 5 Y) (hY5:5≤Y.card)
  (hZ: ∀z∈Z,∀H⊆Y,H.card=4→L H→I H (-2) z):
  Z.card≤9∧(6≤Y.card→Z.card≤7):=by
 obtain ⟨C,O,r,q,hq,eC,oO,cb,ju,g6,f6,hY,d8⟩:=
  zp (by omega:2≤Y.card)
 obtain ⟨fC,-⟩:=d8 4 fY
 have cC:=zg fC
 have g7:q≠0:=hq.ne'
 have c02:Disjoint C O:=Qa.mpr λ x hx m8↦ by
  have:=eC x hx;have:=oO x m8;omega
 have key: ∀z∈Z,∀H⊆C∪O,H.card=4→L H→
   ∃w,z= -2*r+q*w∧I H (-2) w:=by
  intro z hz H hH b7 c5
  have hHY:H.image (zX r q)⊆Y:=by rw [hY];exact Qt hH
  obtain ⟨w,hw,hf⟩:=(z9 g7).mp
   (hZ z hz _ hHY (by rw [z4 g7,b7]) ((zd g7).mpr c5))
  exact ⟨w,by linarith,hf⟩
 obtain ⟨H0,ai,ar,ba⟩:=zn (X:=C∪O)
  (by rw [Qk c02];omega)
 have g5: ∀z∈Z,q∣z+2*r:=fun z hz=>by
  obtain ⟨w,hw,-⟩:=key z hz H0 ai ar ba
  exact ⟨w,by rw [hw];ring⟩
 set W:=Z.image (λ z↦ (z+2*r)/q) with b05
 have gm:W.card=Z.card:=by
  refine card_image_of_injOn (λ z hz z' dw he↦ ?_)
  have h1:=Qv (g5 z hz)
  have h2:=Qv (g5 z' dw)
  rw [he] at h1
  linarith
 have hW: ∀w∈W,∀H⊆C∪O,H.card=4→L H→I H (-2) w:=by
  intro w hw H hH b7 c5
  obtain ⟨z,hz,rfl⟩:=Qd.mp hw
  obtain ⟨w',r4,hf⟩:=key z hz H hH b7 c5
  have:(z+2*r)/q=w':=by
   rw [r4,show-2*r+q*w'+2*r=q*w' by ring]
   exact Q5 w' g7
  rw [this];exact hf
 rw [←gm]
 have treeC: ∀a1 a2 a3 b:ℤ,a1≠a2→a1≠a3→a2≠a3→2*a1∈C→2*a2∈C→
   2*a3∈C→2*b+1∈O→ ∀w∈W,I {2*a1,2*a2,2*a3,2*b+1} (-2) w:=by
  intro a1 a2 a3 b b6 d6 b8 m1 m2 m3 mb w hw
  refine hW w hw _ (λ x hx↦ ?_) (zf (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega)) (zB b6 d6 b8)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl| rfl
  ·exact Qj _ m1
  ·exact Qj _ m2
  ·exact Qj _ m3
  ·exact Qh _ mb
 have wY: ∀b1 b2 b3 a:ℤ,b1≠b2→b1≠b3→b2≠b3→2*b1+1∈O→
   2*b2+1∈O→2*b3+1∈O→2*a∈C→
   ∀w∈W,I {2*b1+1,2*b2+1,2*b3+1,2*a} (-2) w:=by
  intro b1 b2 b3 a b6 d6 b8 m1 m2 m3 ma w hw
  refine hW w hw _ (λ x hx↦ ?_) (zf (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega)) (xj b6 d6 b8)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl| rfl
  ·exact Qh _ m1
  ·exact Qh _ m2
  ·exact Qh _ m3
  ·exact Qj _ ma
 rcases (show (C.card=3∧O.card=2)∨(C.card=3∧O.card=3)∨(C.card=4∧O.card=1)∨
   (C.card=4∧2≤O.card) by omega) with ⟨hC,hO⟩| ⟨hC,hO⟩| ⟨hC,hO⟩| ⟨hC,hO⟩
 ·
  obtain ⟨a1,a2,a3,b6,b8,rfl⟩:=zM eC hC
  obtain ⟨b,b',ep,mb,mb'⟩:=yC oO (by omega)
  have m1:2*a1∈({2*a1,2*a2,2*a3}:Finset ℤ):=by simp
  have m2:2*a2∈({2*a1,2*a2,2*a3}:Finset ℤ):=by simp
  have m3:2*a3∈({2*a1,2*a2,2*a3}:Finset ℤ):=by simp
  have k:W.card≤9:=by
   rcases QO ep with ax| ax
   ·exact vG b6 b8 ax (λ w hw↦
     ⟨treeC a1 a2 a3 b (by omega) (by omega) (by omega) m1 m2 m3 mb w hw,
      treeC a1 a2 a3 b' (by omega) (by omega) (by omega) m1 m2 m3 mb' w hw⟩)
   ·exact vG b6 b8 ax (λ w hw↦
     ⟨treeC a1 a2 a3 b' (by omega) (by omega) (by omega) m1 m2 m3 mb' w hw,
      treeC a1 a2 a3 b (by omega) (by omega) (by omega) m1 m2 m3 mb w hw⟩)
  exact ⟨k,λ h↦ by omega⟩
 ·
  obtain ⟨a1,a2,a3,b6,b8,rfl⟩:=zM eC hC
  obtain ⟨b1,b2,b3,g12,g23,rfl⟩:=ym oO hO
  have k:=qG b6 b8 g12 g23 (W:=W) (λ w hw↦
   ⟨treeC a1 a2 a3 b1 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw,
    treeC a1 a2 a3 b2 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw,
    treeC a1 a2 a3 b3 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw,
    wY b1 b2 b3 a1 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw⟩)
  exact ⟨by omega,λ _↦ k⟩
 ·
  obtain ⟨e1,e2,e3,e4,b6,b8,j6,rfl⟩:=zI eC hC
  have i2:e1+e4=e2+e3:=by
   by_contra c6
   exact fC _ (QK _) hC ((zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨y,hy⟩:=ju
  obtain ⟨b,rfl⟩: ∃b,y=2*b+1:=⟨y/2,by have:=oO y hy;omega⟩
  have k:=kb b6 b8 j6 i2 (W:=W) (λ w hw↦
   ⟨treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) hy w hw,
    treeC e1 e2 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) hy w hw⟩)
  exact ⟨k,λ h↦ by omega⟩
 ·
  obtain ⟨e1,e2,e3,e4,b6,b8,j6,rfl⟩:=zI eC hC
  have i2:e1+e4=e2+e3:=by
   by_contra c6
   exact fC _ (QK _) hC ((zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨b,b',ep,mb,mb'⟩:=yC oO (by omega)
  have k:W.card≤7:=by
   rcases QO ep with ax| ax
   ·exact vF b6 b8 j6 i2 ax (λ w hw↦
     ⟨treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw,
      treeC e1 e2 e3 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw,
      treeC e1 e2 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw,
      treeC e1 e3 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw⟩)
   ·exact vF b6 b8 j6 i2 ax (λ w hw↦
     ⟨treeC e1 e2 e3 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw,
      treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw,
      treeC e1 e2 e4 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw,
      treeC e1 e3 e4 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw⟩)
  exact ⟨by omega,λ _↦ k⟩
lemma vz {T D P Bt Bd:Finset ℤ} {tr dc:ℤ}
  (hov: ∀t∈T,∀d∈D,t+dc=tr+d→t=tr)
  (hc: ∀t∈T,t∉Bt→t+dc∈P) (hr: ∀d∈D,d∉Bd→tr+d∈P):
  T.card+D.card≤P.card+1+Bt.card+Bd.card:=by
 classical
 have h1:(T\Bt).image (· +dc)⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨r7,br⟩:=Zd.mp ht
  exact hc t r7 br
 have h2:(D\Bd).image (tr+ ·)⊆P:=by
  intro x hx
  obtain ⟨d,hd,rfl⟩:=Qd.mp hx
  obtain ⟨j4,t7⟩:=Zd.mp hd
  exact hr d j4 t7
 have h3:(T\Bt).image (· +dc)∩(D\Bd).image (tr+ ·)⊆{tr+dc}:=by
  intro x hx
  obtain ⟨am,dy⟩:=Qy.mp hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp am
  obtain ⟨d,hd,he⟩:=Qd.mp dy
  have:=hov t (Zd.mp ht).1 d (Zd.mp hd).1 he.symm
  rw [mem_singleton,this]
 have c1:((T\Bt).image (· +dc)).card=(T\Bt).card:=
  Qf _ (QT _)
 have c2:((D\Bd).image (tr+ ·)).card=(D\Bd).card:=
  Qf _ (Z0 _)
 have s1:T.card≤(T\Bt).card+Bt.card:=ZP
 have s2:D.card≤(D\Bd).card+Bd.card:=ZP
 have h4:=Zg ((T\Bt).image (· +dc)) ((D\Bd).image (tr+ ·))
 have h5:=Qo (Q4 h1 h2)
 have h6:=Qo h3
 rw [Q8] at h6
 omega
lemma xQ {S:Finset ℤ} {δ c:ℤ}:
  (S.filter (λ s↦ c≤ s+δ)).card+(S.filter (λ s↦ s+δ≤c)).card≤S.card+1:=by
 classical
 have h1:=Zg (S.filter (λ s↦ c≤ s+δ))
  (S.filter (λ s↦ s+δ≤c))
 have h2:S.filter (λ s↦ c≤ s+δ)∪S.filter (λ s↦ s+δ≤c)⊆S:=
  Q4 (Qi _ _) (Qi _ _)
 have h3:S.filter (λ s↦ c≤ s+δ)∩S.filter (λ s↦ s+δ≤c)⊆{c-δ}:=by
  intro x hx
  obtain ⟨am,dy⟩:=Qy.mp hx
  have:=(Qb.mp am).2
  have:=(Qb.mp dy).2
  rw [mem_singleton]
  omega
 have h4:=Qo h2
 have h5:=Qo h3
 rw [Q8] at h5
 omega
lemma xG {T D P S:Finset ℤ} {δ:ℤ}
  (h: ∀t∈T,∀d∈D,t+d∈P∨t-d-δ∈S):
  T.card+D.card≤P.card+S.card+2∨T.card=0∨D.card=0:=by
 classical
 rcases T.eq_empty_or_nonempty with hT| hT
 ·right;left;rw [hT];rfl
 rcases D.eq_empty_or_nonempty with hD| hD
 ·right;right;rw [hD];rfl
 left
 set t0:=T.min' hT with b85
 set t1:=T.max' hT with b84
 set d0:=D.min' hD with d86
 set d1:=D.max' hD with d83
 have mt0:t0∈T:=ZD T hT
 have mt1:t1∈T:=ZE T hT
 have md0:d0∈D:=ZD D hD
 have md1:d1∈D:=ZE D hD
 have lt0: ∀t∈T,t0≤t:=fun t ht=>ZN T t ht
 have lt1: ∀t∈T,t≤t1:=fun t ht=>ZO T t ht
 have ld0: ∀d∈D,d0≤d:=fun d hd=>ZN D d hd
 have ld1: ∀d∈D,d≤d1:=fun d hd=>ZO D d hd
 have L1:=vz (P:=P) (Bt:=T.filter (λ t↦ t-d0-δ∈S))
  (Bd:=D.filter (λ d↦ t1-d-δ∈S)) (tr:=t1) (dc:=d0)
  (λ t ht d hd he↦ by have:=lt1 t ht;have:=ld0 d hd;omega)
  (λ t ht hn↦ (h t ht d0 md0).resolve_right λ hs↦ hn (Qb.mpr ⟨ht,hs⟩))
  (λ d hd hn↦ (h t1 mt1 d hd).resolve_right λ hs↦ hn (Qb.mpr ⟨hd,hs⟩))
 have L2:=vz (P:=P) (Bt:=T.filter (λ t↦ t-d1-δ∈S))
  (Bd:=D.filter (λ d↦ t0-d-δ∈S)) (tr:=t0) (dc:=d1)
  (λ t ht d hd he↦ by have:=lt0 t ht;have:=ld1 d hd;omega)
  (λ t ht hn↦ (h t ht d1 md1).resolve_right λ hs↦ hn (Qb.mpr ⟨ht,hs⟩))
  (λ d hd hn↦ (h t0 mt0 d hd).resolve_right λ hs↦ hn (Qb.mpr ⟨hd,hs⟩))
 have b1:(T.filter (λ t↦ t-d0-δ∈S)).card≤
   (S.filter (λ s↦ t0-d0≤ s+δ)).card:=by
  rw [←Qf _ (λ x y f8↦ by simpa using f8:
   Function.Injective (λ t:ℤ↦ t-d0-δ))]
  refine Qo λ x hx↦ ?_
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨jf,hs⟩:=Qb.mp ht
  exact Qb.mpr ⟨hs,by have:=lt0 t jf;omega⟩
 have b2:(D.filter (λ d↦ t1-d-δ∈S)).card≤
   (S.filter (λ s↦ t1-d1≤ s+δ)).card:=by
  rw [←Qf _ (λ x y f8↦ by simpa using f8:
   Function.Injective (λ d:ℤ↦ t1-d-δ))]
  refine Qo λ x hx↦ ?_
  obtain ⟨d,hd,rfl⟩:=Qd.mp hx
  obtain ⟨ro,hs⟩:=Qb.mp hd
  exact Qb.mpr ⟨hs,by have:=ld1 d ro;omega⟩
 have b3:(T.filter (λ t↦ t-d1-δ∈S)).card≤
   (S.filter (λ s↦ s+δ≤t1-d1)).card:=by
  rw [←Qf _ (λ x y f8↦ by simpa using f8:
   Function.Injective (λ t:ℤ↦ t-d1-δ))]
  refine Qo λ x hx↦ ?_
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨jf,hs⟩:=Qb.mp ht
  exact Qb.mpr ⟨hs,by have:=lt1 t jf;omega⟩
 have b4:(D.filter (λ d↦ t0-d-δ∈S)).card≤
   (S.filter (λ s↦ s+δ≤t0-d0)).card:=by
  rw [←Qf _ (λ x y f8↦ by simpa using f8:
   Function.Injective (λ d:ℤ↦ t0-d-δ))]
  refine Qo λ x hx↦ ?_
  obtain ⟨d,hd,rfl⟩:=Qd.mp hx
  obtain ⟨ro,hs⟩:=Qb.mp hd
  exact Qb.mpr ⟨hs,by have:=ld0 d ro;omega⟩
 have e1:=xQ (S:=S) (δ:=δ) (c:=t0-d0)
 have e2:=xQ (S:=S) (δ:=δ) (c:=t1-d1)
 omega
lemma zQ {X P:Finset ℤ} {a:ℤ} (hX:X⊆P) (ha:a∈P) (hn:a∉X):
  X.card+1≤P.card:=by
 have:=Qo (Qe ha hX)
 rwa [card_insert_of_notMem hn] at this
lemma xq {X P:Finset ℤ} {a b:ℤ} (hX:X⊆P) (ha:a∈P) (hb:b∈P)
  (r5:a∉X) (hnb:b∉X) (b9:a≠b):X.card+2≤P.card:=by
 have h1:b∉insert a X:=by
  rw [mem_insert];push Not;exact ⟨λ h↦ b9 h.symm,hnb⟩
 have:=Qo (Qe hb (Qe ha hX))
 rw [card_insert_of_notMem h1,card_insert_of_notMem r5] at this
 omega
lemma x9 (X:Finset ℤ) (c:ℤ):
  ∑x∈X.image (· +c),x= ∑x∈X,x+X.card*c:=by
 rw [Zj (λ x _ y _ h↦ by simpa using h),sum_add_distrib,sum_const,nsmul_eq_mul]
lemma kB {T P K:Finset ℤ} {d1 d2 d3:ℤ} (b6:d1<d2) (b8:d2<d3)
  (hP6:P.card≤6) (cK:K.card≤3)
  (ek: ∀t∈T,∀d d':ℤ,(d=d1∨d=d2∨d=d3)→(d'=d1∨d'=d2∨d'=d3)→
   t+d∉P→t+d'∉P→d=d')
  (dg: ∀t∈T,∀d:ℤ,(d=d1∨d=d2∨d=d3)→t+d∉P→t-d∈K):
  T.card≤P.card+1:=by
 classical
 rcases T.eq_empty_or_nonempty with hT| hT
 ·rw [hT,QE];omega
 by_contra ax
 have d78:P.card+2≤T.card:=by omega
 set t0:=T.min' hT with b85
 set t1:=T.max' hT with b84
 have mt0:t0∈T:=ZD T hT
 have mt1:t1∈T:=ZE T hT
 have lt0: ∀t∈T,t0≤t:=fun t ht=>ZN T t ht
 have lt1: ∀t∈T,t≤t1:=fun t ht=>ZO T t ht
 set A:=T.filter (λ t↦ t+d1∉P) with hA
 set B:=T.filter (λ t↦ t+d2∉P) with hB
 set Cc:=T.filter (λ t↦ t+d3∉P) with hC
 have sA:A⊆T:=Qi _ _
 have sB:B⊆T:=Qi _ _
 have sC:Cc⊆T:=Qi _ _
 have injS: ∀c:ℤ,Function.Injective (λ t:ℤ↦ t-c):=
  λ c x y f8↦ by simpa using f8
 have iA:A.image (λ t↦ t-d1)⊆K:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨i3,hn⟩:=Qb.mp ht
  exact dg t i3 d1 (Or.inl rfl) hn
 have iB:B.image (λ t↦ t-d2)⊆K:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨i3,hn⟩:=Qb.mp ht
  exact dg t i3 d2 (Or.inr (Or.inl rfl)) hn
 have iC:Cc.image (λ t↦ t-d3)⊆K:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨i3,hn⟩:=Qb.mp ht
  exact dg t i3 d3 (Or.inr (Or.inr rfl)) hn
 have ciA:=Qf A (injS d1)
 have ciB:=Qf B (injS d2)
 have ciC:=Qf Cc (injS d3)
 have cA:A.card≤3:=by have:=Qo iA;omega
 have cB:B.card≤3:=by have:=Qo iB;omega
 have cC:Cc.card≤3:=by have:=Qo iC;omega
 have b1: ∀t∈T,t+d1∉P→t∈A:=fun t ht hn=>Qb.mpr ⟨ht,hn⟩
 have b2: ∀t∈T,t+d2∉P→t∈B:=fun t ht hn=>Qb.mpr ⟨ht,hn⟩
 have b3: ∀t∈T,t+d3∉P→t∈Cc:=fun t ht hn=>Qb.mpr ⟨ht,hn⟩
 have nA: ∀t∈A,t+d1∉P:=fun t ht=>(Qb.mp ht).2
 have nB: ∀t∈B,t+d2∉P:=fun t ht=>(Qb.mp ht).2
 have nC: ∀t∈Cc,t+d3∉P:=fun t ht=>(Qb.mp ht).2
 have dAB:Disjoint A B:=Qa.mpr λ t ha hb↦ by
  have:=ek t (sA ha) d1 d2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (nA t ha) (nB t hb);omega
 have dAC:Disjoint A Cc:=Qa.mpr λ t ha hc↦ by
  have:=ek t (sA ha) d1 d3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (nA t ha) (nC t hc);omega
 have dBC:Disjoint B Cc:=Qa.mpr λ t hb hc↦ by
  have:=ek t (sB hb) d2 d3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (nB t hb) (nC t hc)
  omega
 set X1:=(T\A).image (· +d1) with hX1
 set X2:=(T\Cc).image (· +d3) with hX2
 set X3:=(T\B).image (· +d2) with hX3
 have sX1:X1⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨i3,hn⟩:=Zd.mp ht
  by_contra hc;exact hn (b1 t i3 hc)
 have sX2:X2⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨i3,hn⟩:=Zd.mp ht
  by_contra hc;exact hn (b3 t i3 hc)
 have sX3:X3⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=Qd.mp hx
  obtain ⟨i3,hn⟩:=Zd.mp ht
  by_contra hc;exact hn (b2 t i3 hc)
 have cX1:X1.card+A.card=T.card:=by
  rw [hX1,Qf _ (QT _),QU sA]
 have cX2:X2.card+Cc.card=T.card:=by
  rw [hX2,Qf _ (QT _),QU sC]
 have cX3:X3.card+B.card=T.card:=by
  rw [hX3,Qf _ (QT _),QU sB]
 have gk: ∀e,t1+d1<e→e∉X1:=by
  intro e he hm
  obtain ⟨t,ht,rfl⟩:=Qd.mp hm
  have:=lt1 t (Zd.mp ht).1;omega
 have gj: ∀e,e<t0+d3→e∉X2:=by
  intro e he hm
  obtain ⟨t,ht,rfl⟩:=Qd.mp hm
  have:=lt0 t (Zd.mp ht).1;omega
 have r1:t1+d2∈P∨t1+d3∈P:=by
  by_contra hc
  push Not at hc
  have:=ek t1 mt1 d2 d3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hc.1 hc.2;omega
 have r0:t0+d1∈P∨t0+d2∈P:=by
  by_contra hc
  push Not at hc
  have:=ek t0 mt0 d1 d2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hc.1 hc.2;omega
 have nb1: ¬(t1+d2∈P∧t1+d3∈P):=by
  rintro ⟨h2,h3⟩
  have:=xq sX1 h2 h3 (gk _ (by omega)) (gk _ (by omega)) (by omega)
  omega
 have nb0: ¬(t0+d1∈P∧t0+d2∈P):=by
  rintro ⟨h1,h2⟩
  have:=xq sX2 h1 h2 (gj _ (by omega)) (gj _ (by omega)) (by omega)
  omega
 have eA:A.card=3:=by
  rcases r1 with h| h
  ·have:=zQ sX1 h (gk _ (by omega));omega
  ·have:=zQ sX1 h (gk _ (by omega));omega
 have eC:Cc.card=3:=by
  rcases r0 with h| h
  ·have:=zQ sX2 h (gj _ (by omega));omega
  ·have:=zQ sX2 h (gj _ (by omega));omega
 have kA:A.image (λ t↦ t-d1)=K:=
  Qw iA (by omega)
 have kC:Cc.image (λ t↦ t-d3)=K:=
  Qw iC (by omega)
 have g12:t1+d2∈P:=by
  by_contra hn
  have hk:=dg t1 mt1 d2 (Or.inr (Or.inl rfl)) hn
  rw [←kC] at hk
  obtain ⟨x,hx,ur⟩:=Qd.mp hk
  have:=lt1 x (sC hx);omega
 have g02:t0+d2∈P:=by
  by_contra hn
  have hk:=dg t0 mt0 d2 (Or.inr (Or.inl rfl)) hn
  rw [←kA] at hk
  obtain ⟨x,hx,ur⟩:=Qd.mp hk
  have:=lt0 x (sA hx);omega
 have g13:t1+d3∉P:=fun h=>nb1 ⟨g12,h⟩
 have g01:t0+d1∉P:=fun h=>nb0 ⟨h,g02⟩
 have t1C:t1∈Cc:=b3 t1 mt1 g13
 have t0A:t0∈A:=b1 t0 mt0 g01
 have hB2:2≤B.card:=by have:=Qo sX3;omega
 have d95:A.card+B.card+Cc.card≤T.card:=by
  have h1:=Qk dAB
  have h2:=Qk (disjoint_union_left.mpr ⟨dAC,dBC⟩)
  have h3:=Qo (Q4 (Q4 sA sB) sC)
  omega
 have c1':=zQ sX1 g12 (gk _ (by omega))
 have c2':=zQ sX2 g02 (gj _ (by omega))
 have hT8:T.card=8:=by omega
 have d91:P.card=6:=by omega
 have eP1:insert (t1+d2) X1=P:=
  Qw                      (Qe            g12 sX1)
   (by rw [card_insert_of_notMem (gk _ (by omega))];omega)
 have eP2:insert (t0+d2) X2=P:=
  Qw                      (Qe            g02 sX2)
   (by rw [card_insert_of_notMem (gj _ (by omega))];omega)
 have tAC: ∀a∈A,a+(d3-d1)∈Cc:=by
  intro a ha
  have hk:a-d1∈K:=by rw [←kA];exact Q3 _ ha
  rw [←kC] at hk
  obtain ⟨x,hx,ur⟩:=Qd.mp hk
  have d72:x-d3=a-d1:=ur
  have:x=a+(d3-d1):=by omega
  rw [←this];exact hx
 have eAC:A.image (· +(d3-d1))=Cc:=
  Qw
   (λ x hx↦ by obtain ⟨a,ha,rfl⟩:=Qd.mp hx;exact tAC a ha)
   (by rw [Qf _ (QT _)];omega)
 have sAC: ∑x∈Cc,x= ∑x∈A,x+3*(d3-d1):=by
  rw [←eAC,x9,eA];push_cast;ring
 have sP1: ∑x∈P,x=t1+d2+(∑x∈T,x- ∑x∈A,x)+5*d1:=by
  rw [←eP1,Qm (gk _ (by omega)),hX1,x9]
  have h1:=ZG (f:=fun x:ℤ=>x) sA
  have h2:(T\A).card=5:=by have:=QU sA;omega
  rw [h2];push_cast;linarith
 have sP2: ∑x∈P,x=t0+d2+(∑x∈T,x- ∑x∈Cc,x)+5*d3:=by
  rw [←eP2,Qm (gj _ (by omega)),hX2,x9]
  have h1:=ZG (f:=fun x:ℤ=>x) sC
  have h2:(T\Cc).card=5:=by have:=QU sC;omega
  rw [h2];push_cast;linarith
 have key:t1=t0+2*(d3-d1):=by linarith
 have m1:t0+(d3-d1)∈Cc:=tAC t0 t0A
 have m2:t0+(d3-d1)∈A:=by
  rw [←eAC] at t1C
  obtain ⟨a,ha,dp⟩:=Qd.mp t1C
  have d89:a+(d3-d1)=t1:=dp
  have:a=t0+(d3-d1):=by omega
  rw [←this];exact ha
 exact Qa.mp dAC m2 m1
lemma wJ {D:Finset ℤ} (hD:3≤D.card):
  ∃d1 d2 d3:ℤ,d1∈D∧d2∈D∧d3∈D∧d1<d2∧d2<d3:=by
 obtain ⟨E,hE,au⟩:=Qz hD
 obtain ⟨x,y,z,f8,gu,sj,rfl⟩:=card_eq_three.mp au
 have mx:x∈D:=hE (by simp)
 have my:y∈D:=hE (by simp)
 have mz:z∈D:=hE (by simp)
 rcases QO f8 with h1| h1<;>rcases QO sj with h2| h2<;>
  rcases QO gu with h3| h3
 all_goals first
  |exact ⟨x,y,z,mx,my,mz,by omega,by omega⟩
  |exact ⟨x,z,y,mx,mz,my,by omega,by omega⟩
  |exact ⟨y,x,z,my,mx,mz,by omega,by omega⟩
  |exact ⟨y,z,x,my,mz,mx,by omega,by omega⟩
  |exact ⟨z,x,y,mz,mx,my,by omega,by omega⟩
  |exact ⟨z,y,x,mz,my,mx,by omega,by omega⟩
def zq (k1 k2 k3:ℤ):Finset ℤ:=
 {-k1,-k2,-k3,k1-k2-k3,k2-k1-k3,k3-k1-k2}
def zo (k1 k2 k3:ℤ):Finset ℤ:={-(k1+k2),-(k1+k3),-(k2+k3)}
def yV (k1 k2 k3 a b:ℤ):Finset ℤ:=
 (zo k1 k2 k3).image (· -a)∩(zo k1 k2 k3).image (· -b)
lemma yh {k1 k2 k3 w:ℤ}:
  w∈zo k1 k2 k3↔w= -(k1+k2)∨w= -(k1+k3)∨w= -(k2+k3):=by
 simp [zo]
lemma xg {k1 k2 k3 a b w:ℤ}:
  w∈yV k1 k2 k3 a b↔w+a∈zo k1 k2 k3∧w+b∈zo k1 k2 k3:=by
 simp only [yV,mem_inter,Qd]
 constructor
 ·rintro ⟨⟨e,he,rfl⟩,⟨f,hf,hfe⟩⟩
  refine ⟨by simpa using he, ?_⟩
  have:e-a+b=f:=by linarith
  rw [this];exact hf
 ·rintro ⟨h1,h2⟩
  exact ⟨⟨w+a,h1,by ring⟩,⟨w+b,h2,by ring⟩⟩
lemma yk {k1 k2 k3 a b:ℤ} (b6:k1<k2) (b8:k2<k3)
  (r5:k2-k1≠k3-k2) (b9:a≠b):(yV k1 k2 k3 a b).card≤1:=by
 rw [card_le_one]
 intro x hx y hy
 rw [xg,yh,yh] at hx hy
 omega
lemma qo {k1 g p p' w:ℤ} (c6:p≠p')
  (h1:w+p∈zo k1 (k1+g) (k1+2*g)) (h2:w+p'∈zo k1 (k1+g) (k1+2*g)):
  p'=p+g∨p'=p-g∨p'=p+2*g∨p'=p-2*g:=by
 rw [yh] at h1 h2
 rcases h1 with h1| h1| h1<;>rcases h2 with h2| h2| h2
 all_goals first
  |(exfalso;omega)
  |(left;omega)
  |(right;left;omega)
  |(right;right;left;omega)
  |(right;right;right;omega)
lemma k7 {k1 g p p' m w:ℤ} (hg:0<g) (hm:2*m=p+p')
  (hd:p'=p+2*g∨p'=p-2*g)
  (h1:w+p∈zo k1 (k1+g) (k1+2*g)) (h2:w+p'∈zo k1 (k1+g) (k1+2*g)):
  w+m∈zo k1 (k1+g) (k1+2*g):=by
 rw [yh] at h1 h2⊢
 right;left
 rcases hd with hd| hd<;>rcases h1 with h1| h1| h1<;>rcases h2 with h2| h2| h2<;>
  omega
lemma qz {k1 k2 k3 o1 o2 o3:ℤ} (b6:k1<k2) (fp:k2-k1=k3-k2)
  (nt:o1≠o2) (ns:o1≠o3) (nr:o2≠o3):
  (yV k1 k2 k3 o1 o2∪yV k1 k2 k3 o1 o3∪yV k1 k2 k3 o2 o3).card≤3:=by
 classical
 have cE: ∀c:ℤ,((zo k1 k2 k3).image (· -c)).card≤3:=fun c=>
  Q7.trans card_le_three
 by_cases e23:yV k1 k2 k3 o2 o3= ∅
 ·refine (Qo ?_).trans (cE o1)
  rw [e23,ZL]
  exact Q4 QJ QJ
 by_cases e13:yV k1 k2 k3 o1 o3= ∅
 ·refine (Qo ?_).trans (cE o2)
  rw [e13,ZL]
  exact Q4 inter_subset_right QJ
 by_cases e12:yV k1 k2 k3 o1 o2= ∅
 ·refine (Qo ?_).trans (cE o3)
  rw [e12,empty_union]
  exact Q4 inter_subset_right inter_subset_right
 obtain ⟨x,hx⟩:=Zh.mpr e12
 obtain ⟨y,hy⟩:=Zh.mpr e13
 obtain ⟨z,hz⟩:=Zh.mpr e23
 obtain ⟨g,hg,rfl⟩: ∃g,0<g∧k2=k1+g:=⟨k2-k1,by omega,by ring⟩
 obtain rfl:k3=k1+2*g:=by omega
 rw [xg] at hx hy hz
 have f12:=qo nt hx.1 hx.2
 have f13:=qo ns hy.1 hy.2
 have f23:=qo nr hz.1 hz.2
 clear hx hy hz
 have sub: ∀c:ℤ,(∀w,((w+o1∈zo k1 (k1+g) (k1+2*g)∧
   w+o2∈zo k1 (k1+g) (k1+2*g))∨
   (w+o1∈zo k1 (k1+g) (k1+2*g)∧w+o3∈zo k1 (k1+g) (k1+2*g))∨
   (w+o2∈zo k1 (k1+g) (k1+2*g)∧w+o3∈zo k1 (k1+g) (k1+2*g)))→
    w+c∈zo k1 (k1+g) (k1+2*g))→
   (yV k1 (k1+g) (k1+2*g) o1 o2∪yV k1 (k1+g) (k1+2*g) o1 o3∪
    yV k1 (k1+g) (k1+2*g) o2 o3).card≤3:=by
  intro c hc
  refine (Qo λ w hw↦ ?_).trans (cE c)
  rw [mem_union,mem_union,xg,xg,xg] at hw
  exact Qd.mpr ⟨w+c,hc w (or_assoc.mp hw),by ring⟩
 rcases f12 with h1| h1| h1| h1<;>rcases f13 with h2| h2| h2| h2
 all_goals first
  |(exfalso;rcases f23 with h3| h3| h3| h3<;>omega)
  |(have hm:2*o2=o1+o3:=by omega
    have hd:o3=o1+2*g∨o3=o1-2*g:=by omega
    exact sub o2 λ w hw↦ by
     rcases hw with h| h| h
     ·exact h.2
     ·exact k7 hg hm hd h.1 h.2
     ·exact h.1)
  |(have hm:2*o1=o2+o3:=by omega
    have hd:o3=o2+2*g∨o3=o2-2*g:=by omega
    exact sub o1 λ w hw↦ by
     rcases hw with h| h| h
     ·exact h.1
     ·exact h.1
     ·exact k7 hg hm hd h.1 h.2)
  |(have hm:2*o3=o1+o2:=by omega
    have hd:o2=o1+2*g∨o2=o1-2*g:=by omega
    exact sub o3 λ w hw↦ by
     rcases hw with h| h| h
     ·exact k7 hg hm hd h.1 h.2
     ·exact h.2
     ·exact h.2)
lemma wW {S D:Finset ℤ} {k1 k2 k3 o1 o2 o3:ℤ} (b6:k1<k2) (b8:k2<k3)
  (nt:o1≠o2) (ns:o1≠o3) (nr:o2≠o3) (hD:3≤D.card)
  (i7: ∀s∈S,∀d∈D,(s+d)%2=0)
  (h: ∀s∈S,∃a b:ℤ,((a=o1∧b=o2)∨(a=o1∧b=o3)∨(a=o2∧b=o3))∧
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
    u∈zq k1 k2 k3∨(v+a∈zo k1 k2 k3∧v+b∈zo k1 k2 k3)):
  S.card≤7:=by
 classical
 obtain ⟨d1,d2,d3,m1,m2,m3,l12,l23⟩:=wJ hD
 choose a b b9 bq using h
 set P:=(zq k1 k2 k3).image (2* ·) with hP
 set X:=yV k1 k2 k3 o1 o2∪yV k1 k2 k3 o1 o3∪yV k1 k2 k3 o2 o3 with hX
 have inj2:Function.Injective (λ x:ℤ↦ 2*x):=fun x y h=>by simpa using h
 have bad: ∀s (hs:s∈S),∀d∈D,s+d∉P→
   s-d=2*((s-d)/2)∧(s-d)/2∈yV k1 k2 k3 (a s hs) (b s hs):=by
  intro s hs d hd hn
  have e1:s+d=2*((s+d)/2):=by have:=i7 s hs d hd;omega
  have e2:s-d=2*((s-d)/2):=by have:=i7 s hs d hd;omega
  refine ⟨e2, ?_⟩
  rcases bq s hs d hd _ _ e1 e2 with hu| hv
  ·exact absurd (Qd.mpr ⟨_,hu,e1.symm⟩) hn
  ·exact xg.mpr hv
 have subX: ∀s (hs:s∈S),yV k1 k2 k3 (a s hs) (b s hs)⊆X:=by
  intro s hs
  rcases b9 s hs with ⟨ha,hb⟩| ⟨ha,hb⟩| ⟨ha,hb⟩<;>rw [ha,hb,hX]
  ·exact Qx.trans Qx
  ·exact Q6.trans Qx
  ·exact Q6
 have dgX: ∀s∈S,∀d∈D,s+d∉P→s-d∈X.image (2* ·):=by
  intro s hs d hd hn
  obtain ⟨e2,hm⟩:=bad s hs d hd hn
  exact Qd.mpr ⟨_,subX s hs hm,e2.symm⟩
 have bk:(({d1,d2,d3}:Finset ℤ)).card=3:=by
  rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
   Q8]
 have mD: ∀d,(d=d1∨d=d2∨d=d3)→d∈D:=by
  rintro d (rfl| rfl| rfl)<;>assumption
 by_cases fp:k2-k1=k3-k2
 ·
  have cG:(zq k1 k2 k3).card≤5:=by
   have:zq k1 k2 k3⊆{-k1,-k2,-k3,k1-k2-k3,k3-k1-k2}:=by
    intro x hx
    simp only [zq,mem_insert,mem_singleton] at hx⊢
    omega
   exact (Qo this).trans card_le_five
  have cP:P.card≤5:=Q7.trans cG
  have cX:(X.image (2* ·)).card≤3:=
   Q7.trans (qz b6 fp nt ns nr)
  have:=xG (T:=S) (D:={d1,d2,d3}) (P:=P) (S:=X.image (2* ·)) (δ:=0)
   (λ s hs d hd↦ by
    have a7:d∈D:=mD d (by simpa using hd)
    by_cases hn:s+d∈P
    ·exact Or.inl hn
    ·right;rw [sub_zero];exact dgX s hs d a7 hn)
  rw [bk] at this
  omega
 ·
  have cG:(zq k1 k2 k3).card≤6:=card_le_six
  have cP:P.card≤6:=Q7.trans cG
  have c1:=yk (a:=o1) (b:=o2) b6 b8 fp nt
  have c2:=yk (a:=o1) (b:=o3) b6 b8 fp ns
  have c3:=yk (a:=o2) (b:=o3) b6 b8 fp nr
  have cX:(X.image (2* ·)).card≤3:=by
   refine Q7.trans ?_
   rw [hX]
   have:=QW (yV k1 k2 k3 o1 o2∪yV k1 k2 k3 o1 o3) (yV k1 k2 k3 o2 o3)
   have:=QW (yV k1 k2 k3 o1 o2) (yV k1 k2 k3 o1 o3)
   omega
  have:=kB (T:=S) (P:=P) (K:=X.image (2* ·)) l12 l23 cP cX
   (λ   s hs d d' hd a7 hn hn'↦ by
    obtain ⟨e,hm⟩:=bad s hs d (mD d hd) hn
    obtain ⟨e',oy⟩:=bad s hs d' (mD d' a7) hn'
    have c6:a s hs≠b s hs:=by
     rcases b9 s hs with ⟨ha,hb⟩| ⟨ha,hb⟩| ⟨ha,hb⟩<;>rw [ha,hb]<;>assumption
    have:=card_le_one.mp (yk b6 b8 fp c6) _ hm _ oy
    omega)
   (λ s hs d hd hn↦ dgX s hs d (mD d hd) hn)
  omega
lemma va {k1 k2 k3 w:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (h:I {k1,k2,k3} (-1) w):w∈zq k1 k2 k3:=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 simp only [zq,mem_insert,mem_singleton]
 omega
lemma xP {k1 k2 k3 w:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (h:I {k1,k2,k3} (-2) w):w∈zo k1 k2 k3:=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 simp only [zo,mem_insert,mem_singleton]
 omega
lemma xk {k1 k2 k3 o u c:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hu:u%2=c%2) (h:I (insert o {k1,k2,k3}) (-1) u):u∈zq k1 k2 k3:=by
 have no:o∉({k1,k2,k3}:Finset ℤ):=by
  simp only [mem_insert,mem_singleton];omega
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 rcases (z7 no).mp h with h1| h1| h1
 ·exact va b6 d6 b8 h1
 ·have:=z5 hK h1;omega
 ·have:=z5 hK h1;omega
lemma qA {k1 k2 k3 o v c:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hv:v%2≠c%2) (h:I (insert o {k1,k2,k3}) (-3) v):
  v+o∈zo k1 k2 k3:=by
 have no:o∉({k1,k2,k3}:Finset ℤ):=by
  simp only [mem_insert,mem_singleton];omega
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 have c3:({k1,k2,k3}:Finset ℤ).card≤3:=card_le_three
 rcases (z7 no).mp h with h1| h1| h1
 ·have:=z5 hK h1;omega
 ·have:=zv h1;norm_num at this;omega
 ·exact xP b6 d6 b8 (by rw [show (-3:ℤ)+1= -2 by norm_num] at h1;exact h1)
lemma qc {k1 k2 k3 o u v c:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hu:u%2=c%2) (hv:v%2≠c%2)
  (h:I (insert o {k1,k2,k3}) (-1) u∨I (insert o {k1,k2,k3}) (-3) v):
  u∈zq k1 k2 k3∨v+o∈zo k1 k2 k3:=
 h.imp (xk b6 d6 b8 p1 p2 p3 po hu) (qA b6 d6 b8 p1 p2 p3 po hv)
lemma wx {T D Ge Go:Finset ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Ge)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈Go):
  ∃t0 t1 d0 d1:ℕ,T.card=t0+t1∧D.card=d0+d1∧
   (t0+d0≤Ge.card+1∨t0=0∨d0=0)∧(t1+d1≤Ge.card+1∨t1=0∨d1=0)∧
   (t0+d1≤Go.card+1∨t0=0∨d1=0)∧(t1+d0≤Go.card+1∨t1=0∨d0=0):=by
 classical
 set T0:=T.filter (λ t↦ t%2=0)
 set T1:=T.filter (λ t↦ ¬t%2=0)
 set D0:=D.filter (λ t↦ t%2=0)
 set D1:=D.filter (λ t↦ ¬t%2=0)
 have blk: ∀(T' D' G:Finset ℤ),(∀t∈T',∀d∈D',t+d∈G)→
   T'.card+D'.card≤G.card+1∨T'.card=0∨D'.card=0:=by
  intro T' D' G h
  rcases yz (T:=T') (D:=D') (P:=G) (S:= ∅) (δ:=0)
   (λ t ht d hd↦ Or.inl (h t ht d hd)) with h1| h1| h1
  ·rw [QE] at h1;omega
  ·exact Or.inr (Or.inl h1)
  ·exact Or.inr (Or.inr h1)
 refine ⟨T0.card,T1.card,D0.card,D1.card,(Ql _).symm,
  (Ql _).symm, ?_, ?_, ?_, ?_⟩
 ·exact blk T0 D0 Ge (λ t ht d hd↦ he t (Qb.mp ht).1 d (Qb.mp hd).1
   (by have:=(Qb.mp ht).2;have:=(Qb.mp hd).2;omega))
 ·exact blk T1 D1 Ge (λ t ht d hd↦ he t (Qb.mp ht).1 d (Qb.mp hd).1
   (by have:=(Qb.mp ht).2;have:=(Qb.mp hd).2;omega))
 ·exact blk T0 D1 Go (λ t ht d hd↦ ho t (Qb.mp ht).1 d (Qb.mp hd).1
   (by have:=(Qb.mp ht).2;have:=(Qb.mp hd).2;omega))
 ·exact blk T1 D0 Go (λ t ht d hd↦ ho t (Qb.mp ht).1 d (Qb.mp hd).1
   (by have:=(Qb.mp ht).2;have:=(Qb.mp hd).2;omega))
lemma kj {a b c b1 b2 b3 s σ:ℤ} {D:Finset ℤ} (b9:a<b) (c7:b<c)
  (b6:b1<b2) (b8:b2<b3) (hs:s%2=1)
  (bq:    ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
   ∀j,(j=b1∨j=b2∨j=b3)→2*a+2*b+2*c+(2*j+1)≠σ→
    I (insert (2*j+1) {2*a,2*b,2*c}) (-1) u∨
     I (insert (2*j+1) {2*a,2*b,2*c}) (-3) v):
  ∃x y:ℤ,((x=2*b1+1∧y=2*b2+1)∨(x=2*b1+1∧y=2*b3+1)∨
    (x=2*b2+1∧y=2*b3+1))∧
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
    u∈zq (2*a) (2*b) (2*c)∨
     (v+x∈zo (2*a) (2*b) (2*c)∧v+y∈zo (2*a) (2*b) (2*c)):=by
 have one: ∀j,(j=b1∨j=b2∨j=b3)→2*a+2*b+2*c+(2*j+1)≠σ→
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
    u∈zq (2*a) (2*b) (2*c)∨v+(2*j+1)∈zo (2*a) (2*b) (2*c):=by
  intro j hj hσ d hd u v e1 e2 hu
  exact qc (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (bq d hd u v e1 e2 hu j hj hσ)
 have two: ∀j j',(j=b1∨j=b2∨j=b3)→(j'=b1∨j'=b2∨j'=b3)→
   2*a+2*b+2*c+(2*j+1)≠σ→2*a+2*b+2*c+(2*j'+1)≠σ→
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
    u∈zq (2*a) (2*b) (2*c)∨(v+(2*j+1)∈zo (2*a) (2*b) (2*c)∧
     v+(2*j'+1)∈zo (2*a) (2*b) (2*c)):=by
  intro j j' hj hj' hσ og d hd u v e1 e2 hu
  rcases one j hj hσ d hd u v e1 e2 hu with k| k
  ·exact Or.inl k
  rcases one j' hj' og d hd u v e1 e2 hu with k'| k'
  ·exact Or.inl k'
  exact Or.inr ⟨k,k'⟩
 by_cases e1:2*a+2*b+2*c+(2*b1+1)=σ
 ·exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),
   two b2 b3 (by tauto) (by tauto) (by omega) (by omega)⟩
 by_cases e2:2*a+2*b+2*c+(2*b2+1)=σ
 ·exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),two b1 b3 (by tauto) (by tauto) e1 (by omega)⟩
 ·exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,two b1 b2 (by tauto) (by tauto) e1 e2⟩
lemma ki {a b c b1 b2 b3 s σ:ℤ} {D:Finset ℤ} (b9:a<b) (c7:b<c)
  (b6:b1<b2) (b8:b2<b3) (hs:s%2=1)
  (bq:    ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
   ∀i,(i=a∨i=b∨i=c)→(2*b1+1)+(2*b2+1)+(2*b3+1)+2*i≠σ→
    I (insert (2*i) {2*b1+1,2*b2+1,2*b3+1}) (-1) u∨
     I (insert (2*i) {2*b1+1,2*b2+1,2*b3+1}) (-3) v):
  ∃x y:ℤ,((x=2*a∧y=2*b)∨(x=2*a∧y=2*c)∨(x=2*b∧y=2*c))∧
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
    u∈zq (2*b1+1) (2*b2+1) (2*b3+1)∨
     (v+x∈zo (2*b1+1) (2*b2+1) (2*b3+1)∧
      v+y∈zo (2*b1+1) (2*b2+1) (2*b3+1)):=by
 have one: ∀i,(i=a∨i=b∨i=c)→
   (2*b1+1)+(2*b2+1)+(2*b3+1)+2*i≠σ→
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
    u∈zq (2*b1+1) (2*b2+1) (2*b3+1)∨
     v+2*i∈zo (2*b1+1) (2*b2+1) (2*b3+1):=by
  intro i hi hσ d hd u v e1 e2 hu
  exact qc (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (bq d hd u v e1 e2 hu i hi hσ)
 have two: ∀i i',(i=a∨i=b∨i=c)→(i'=a∨i'=b∨i'=c)→
   (2*b1+1)+(2*b2+1)+(2*b3+1)+2*i≠σ→
   (2*b1+1)+(2*b2+1)+(2*b3+1)+2*i'≠σ→
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
    u∈zq (2*b1+1) (2*b2+1) (2*b3+1)∨
     (v+2*i∈zo (2*b1+1) (2*b2+1) (2*b3+1)∧
      v+2*i'∈zo (2*b1+1) (2*b2+1) (2*b3+1)):=by
  intro i i' hi hi' hσ og d hd u v e1 e2 hu
  rcases one i hi hσ d hd u v e1 e2 hu with k| k
  ·exact Or.inl k
  rcases one i' hi' og d hd u v e1 e2 hu with k'| k'
  ·exact Or.inl k'
  exact Or.inr ⟨k,k'⟩
 by_cases e1:(2*b1+1)+(2*b2+1)+(2*b3+1)+2*a=σ
 ·exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),two b c (by tauto) (by tauto) (by omega) (by omega)⟩
 by_cases e2:(2*b1+1)+(2*b2+1)+(2*b3+1)+2*b=σ
 ·exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),two a c (by tauto) (by tauto) e1 (by omega)⟩
 ·exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,two a b (by tauto) (by tauto) e1 e2⟩
lemma qE {S D:Finset ℤ} {a b c b1 b2 b3:ℤ} (b9:a<b) (c7:b<c)
  (b6:b1<b2) (b8:b2<b3)
  (oS: ∀s∈S,s%2=1) (oD: ∀d∈D,d%2=1) (ty:5≤D.card)
  (ao:   ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
   (∀j,(j=b1∨j=b2∨j=b3)→2*a+2*b+2*c+(2*j+1)≠σ→
    I (insert (2*j+1) {2*a,2*b,2*c}) (-1) u∨
     I (insert (2*j+1) {2*a,2*b,2*c}) (-3) v)∧
   (∀i,(i=a∨i=b∨i=c)→(2*b1+1)+(2*b2+1)+(2*b3+1)+2*i≠σ→
    I (insert (2*i) {2*b1+1,2*b2+1,2*b3+1}) (-1) u∨
     I (insert (2*i) {2*b1+1,2*b2+1,2*b3+1}) (-3) v)):
  S.card≤14:=by
 classical
 choose σ hσ using ao
 set D1:=D.filter (λ d↦ d%4=1) with hD1
 set D3:=D.filter (λ d↦ ¬d%4=1) with bk
 set S1:=S.filter (λ s↦ s%4=1) with hS1
 set S3:=S.filter (λ s↦ ¬s%4=1) with hS3
 have cD:D1.card+D3.card=D.card:=Ql _
 have cS:S1.card+S3.card=S.card:=Ql _
 have m4: ∀x:ℤ,x%2=1→ ¬x%4=1→x%4=3:=fun x h1 h2=>by omega
 have blockE: ∀(S' D':Finset ℤ),S'⊆S→D'⊆D→3≤D'.card→
   (∀s∈S',∀d∈D',(s+d)%4=0)→S'.card≤7:=by
  intro S' D' hS' df hc h4
  refine wW (k1:=2*a) (k2:=2*b) (k3:=2*c) (o1:=2*b1+1)
   (o2:=2*b2+1) (o3:=2*b3+1) (by omega) (by omega) (by omega) (by omega)
   (by omega) hc (λ s hs d hd↦ by have:=h4 s hs d hd;omega) (λ s hs↦ ?_)
  obtain ⟨x,y,f8,bq⟩:=kj (D:=D') (σ:=σ s (hS' hs)) b9 c7 b6 b8
   (oS s (hS' hs)) (λ d hd u v e1 e2 _↦ (hσ s (hS' hs) d (df hd) u v e1 e2).1)
  refine ⟨x,y,f8,λ d hd u v e1 e2↦ bq d hd u v e1 e2 ?_⟩
  have:=h4 s hs d hd;omega
 have blockO: ∀(S' D':Finset ℤ),S'⊆S→D'⊆D→3≤D'.card→
   (∀s∈S',∀d∈D',(s+d)%4=2)→S'.card≤7:=by
  intro S' D' hS' df hc h4
  refine wW (k1:=2*b1+1) (k2:=2*b2+1) (k3:=2*b3+1) (o1:=2*a)
   (o2:=2*b) (o3:=2*c) (by omega) (by omega) (by omega) (by omega)
   (by omega) hc (λ s hs d hd↦ by have:=h4 s hs d hd;omega) (λ s hs↦ ?_)
  obtain ⟨x,y,f8,bq⟩:=ki (D:=D') (σ:=σ s (hS' hs)) b9 c7 b6 b8
   (oS s (hS' hs)) (λ d hd u v e1 e2 _↦ (hσ s (hS' hs) d (df hd) u v e1 e2).2)
  refine ⟨x,y,f8,λ d hd u v e1 e2↦ bq d hd u v e1 e2 ?_⟩
  have:=h4 s hs d hd;omega
 have mS1: ∀s∈S1,s%4=1:=fun s hs=>(Qb.mp hs).2
 have mS3: ∀s∈S3,s%4=3:=fun s hs=>
  m4 s (oS s (Qb.mp hs).1) (Qb.mp hs).2
 have mD1: ∀d∈D1,d%4=1:=fun d hd=>(Qb.mp hd).2
 have mD3: ∀d∈D3,d%4=3:=fun d hd=>
  m4 d (oD d (Qb.mp hd).1) (Qb.mp hd).2
 rcases (show 3≤D3.card∨3≤D1.card by omega) with h3| h3
 ·have k1:=blockE S1 D3 (Qi _ _) (Qi _ _) h3 (λ s hs d hd↦ by
   have:=mS1 s hs;have:=mD3 d hd;omega)
  have k3:=blockO S3 D3 (Qi _ _) (Qi _ _) h3 (λ s hs d hd↦ by
   have:=mS3 s hs;have:=mD3 d hd;omega)
  omega
 ·have k3:=blockE S3 D1 (Qi _ _) (Qi _ _) h3 (λ s hs d hd↦ by
   have:=mS3 s hs;have:=mD1 d hd;omega)
  have k1:=blockO S1 D1 (Qi _ _) (Qi _ _) h3 (λ s hs d hd↦ by
   have:=mS1 s hs;have:=mD1 d hd;omega)
  omega
lemma x8 {W:Finset ℤ} {k1 k2 k3 o c:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hW:insert o {k1,k2,k3}⊆W):
  insert o {k1,k2,k3}⊆W∧(insert o {k1,k2,k3}:Finset ℤ).card=4∧
   L (insert o {k1,k2,k3})∧
   (insert o {k1,k2,k3}:Finset ℤ).sum id=k1+k2+k3+o:=by
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 obtain ⟨m6,j3⟩:=zc hK po (zA card_le_three)
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 refine ⟨hW,by rw [card_insert_of_notMem m6,card_insert_of_notMem n1,Ze b8],j3,
  ?_⟩
 rw [Qm m6,Qm n1,Zb b8]
 simp only [id]
 ring
lemma vW {H':Finset ℤ} {r q x z u v:ℤ} (hq:q≠0) (hu:q*u=x+z+r)
  (hv:q*v=x-z+3*r)
  (h:I (H'.image (zX r q)) (-1) (x+z)∨I (H'.image (zX r q)) (-3) (x-z)):
  I H' (-1) u∨I H' (-3) v:=by
 rcases h with h| h
 ·obtain ⟨w,hw,hf⟩:=(z9 hq).mp h
  have:w=u:=mul_left_cancel₀ hq (by linarith)
  rw [this] at hf;exact Or.inl hf
 ·obtain ⟨w,hw,hf⟩:=(z9 hq).mp h
  have:w=v:=mul_left_cancel₀ hq (by linarith)
  rw [this] at hf;exact Or.inr hf
lemma vU {Y W Z X:Finset ℤ} {c0 r q' x0 z0:ℤ} (af:q'≠0)
  (hYW:Y=W.image (zX r (2*q'))) (pr:r%2=c0%2)
  (hZ: ∀z∈Z,z%2≠c0%2) (n8:x0∈X) (ce:z0∈Z)
  (F1: ∀x∈X,∀z∈Z,2*q'∣x+z+r) (jn:2*q'∣2*z0-2*r)
  (hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)):
  ∃S D:Finset ℤ,S.card=X.card∧D.card=Z.card∧(∀s∈S,s%2=1)∧
   (∀d∈D,d%2=1)∧ ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→
    s-d=2*v→ ∀H⊆W,H.card=4→L H→H.sum id≠σ→
     I H (-1) u∨I H (-3) v:=by
 classical
 have hq:(2*q':ℤ)≠0:=by omega
 have zz: ∀z∈Z,2*q'∣z-z0:=by
  intro z hz
  have:=QH (F1 x0 n8 z hz) (F1 x0 n8 z0 ce)
  rwa [show x0+z+r-(x0+z0+r)=z-z0 by ring] at this
 have dX: ∀x∈X,2*q'∣2*x+4*r:=by
  intro x hx
  have:=QH (Zl (F1 x hx z0 ce) 2) jn
  rwa [show 2*(x+z0+r)-(2*z0-2*r)=2*x+4*r by ring] at this
 have dZ: ∀z∈Z,2*q'∣2*z-2*r:=by
  intro z hz
  have:=QP (Zl (zz z hz) 2) jn
  rwa [show 2*(z-z0)+(2*z0-2*r)=2*z-2*r by ring] at this
 have kX: ∀x∈X,2*q'*((2*x+4*r)/(2*q'))=2*x+4*r:=
  λ x hx↦ Qv (dX x hx)
 have kZ: ∀z∈Z,2*q'*((2*z-2*r)/(2*q'))=2*z-2*r:=
  λ z hz↦ Qv (dZ z hz)
 have oX: ∀x∈X,x%2=1:=by
  intro x hx
  obtain ⟨k,hk⟩:=F1 x hx z0 ce
  have:=hZ z0 ce
  have:2*q'*k=2*(q'*k):=by ring
  omega
 refine ⟨X.image (λ x↦ (2*x+4*r)/(2*q')),
  Z.image (λ z↦ (2*z-2*r)/(2*q')), ?_, ?_, ?_, ?_, ?_⟩
 ·refine card_image_of_injOn λ x hx y hy he↦ ?_
  have h1:=kX x hx;have h2:=kX y hy
  have a5:(2*x+4*r)/(2*q')=(2*y+4*r)/(2*q'):=he
  rw [a5] at h1;linarith
 ·refine card_image_of_injOn λ x hx y hy he↦ ?_
  have h1:=kZ x hx;have h2:=kZ y hy
  have a5:(2*x-2*r)/(2*q')=(2*y-2*r)/(2*q'):=he
  rw [a5] at h1;linarith
 ·intro s hs
  obtain ⟨x,hx,rfl⟩:=Qd.mp hs
  have h1:=kX x hx
  have h2:=oX x hx
  set m:=(2*x+4*r)/(2*q')
  have:2*q'*m=2*(q'*m):=by ring
  rcases Qr m with hm| hm
  ·obtain ⟨m',oy⟩: ∃m',m=2*m':=⟨m/2,by omega⟩
   have:q'*m=2*(q'*m'):=by rw [oy];ring
   omega
  ·exact hm
 ·intro s hs
  obtain ⟨z,hz,rfl⟩:=Qd.mp hs
  have h1:=kZ z hz
  have h2:=hZ z hz
  set m:=(2*z-2*r)/(2*q')
  rcases Qr m with hm| hm
  ·obtain ⟨m',oy⟩: ∃m',m=2*m':=⟨m/2,by omega⟩
   have:2*q'*m=2*(2*(q'*m')):=by rw [oy];ring
   omega
  ·exact hm
 ·intro s hs
  obtain ⟨x,hx,rfl⟩:=Qd.mp hs
  obtain ⟨σ,hσ⟩:=hX x hx
  refine ⟨(σ-4*r)/(2*q'),λ dd hdd u v hu hv H hH b7 c5 c6↦ ?_⟩
  obtain ⟨z,hz,rfl⟩:=Qd.mp hdd
  have k1:=kX x hx
  have k2:=kZ z hz
  have qu:2*q'*u=x+z+r:=by
   have:2*q'*(2*u)=2*q'*((2*x+4*r)/(2*q'))+
    2*q'*((2*z-2*r)/(2*q')):=by rw [←hu];ring
   linarith
  have qv:2*q'*v=x-z+3*r:=by
   have:2*q'*(2*v)=2*q'*((2*x+4*r)/(2*q'))-
    2*q'*((2*z-2*r)/(2*q')):=by rw [←hv];ring
   linarith
  have a6:(H.image (zX r (2*q'))).sum id=4*r+2*q'*H.sum id:=by
   rw [zk hq,b7];push_cast;ring
  have rn:(H.image (zX r (2*q'))).sum id≠σ:=by
   rw [a6]
   intro he
   apply c6
   rw [←he,show 4*r+2*q'*H.sum id-4*r=2*q'*H.sum id by ring]
   exact (Q5 _ hq).symm
  exact vW hq qu qv (hσ _ (by rw [hYW];exact Qt hH)
   (by rw [z4 hq,b7]) ((zd hq).mpr c5) rn z hz)
lemma qk {Y W Z X:Finset ℤ} {r q' x0 z0:ℤ} (af:q'≠0)
  (hYW:Y=W.image (zX r (2*q'))) (n8:x0∈X) (ce:z0∈Z)
  (F1: ∀x∈X,∀z∈Z,2*q'∣x+z+r) (jn: ¬2*q'∣2*z0-2*r)
  (hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)):
  ∃T D:Finset ℤ,T.card=X.card∧D.card=Z.card∧ ∀t∈T,∃σ:ℤ,∀d∈D,
   ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) (t+d):=by
 classical
 have hq:(2*q':ℤ)≠0:=by omega
 have zz: ∀z∈Z,2*q'∣z-z0:=by
  intro z hz
  have:=QH (F1 x0 n8 z hz) (F1 x0 n8 z0 ce)
  rwa [show x0+z+r-(x0+z0+r)=z-z0 by ring] at this
 have kX: ∀x∈X,2*q'*((x+z0+r)/(2*q'))=x+z0+r:=
  λ x hx↦ Qv (F1 x hx z0 ce)
 have kZ: ∀z∈Z,2*q'*((z-z0)/(2*q'))=z-z0:=
  λ z hz↦ Qv (zz z hz)
 refine ⟨X.image (λ x↦ (x+z0+r)/(2*q')),Z.image (λ z↦ (z-z0)/(2*q')),
  ?_, ?_, ?_⟩
 ·refine card_image_of_injOn λ x hx y hy he↦ ?_
  have h1:=kX x hx;have h2:=kX y hy
  have a5:(x+z0+r)/(2*q')=(y+z0+r)/(2*q'):=he
  rw [a5] at h1;linarith
 ·refine card_image_of_injOn λ x hx y hy he↦ ?_
  have h1:=kZ x hx;have h2:=kZ y hy
  have a5:(x-z0)/(2*q')=(y-z0)/(2*q'):=he
  rw [a5] at h1;linarith
 ·intro t ht
  obtain ⟨x,hx,rfl⟩:=Qd.mp ht
  obtain ⟨σ,hσ⟩:=hX x hx
  refine ⟨(σ-4*r)/(2*q'),λ dd hdd H hH b7 c5 c6↦ ?_⟩
  obtain ⟨z,hz,rfl⟩:=Qd.mp hdd
  have a6:(H.image (zX r (2*q'))).sum id=4*r+2*q'*H.sum id:=by
   rw [zk hq,b7];push_cast;ring
  have rn:(H.image (zX r (2*q'))).sum id≠σ:=by
   rw [a6]
   intro he
   apply c6
   rw [←he,show 4*r+2*q'*H.sum id-4*r=2*q'*H.sum id by ring]
   exact (Q5 _ hq).symm
  rcases hσ _ (by rw [hYW];exact Qt hH) (by rw [z4 hq,b7])
   ((zd hq).mpr c5) rn z hz with h| h
  ·obtain ⟨w,hw,hf⟩:=(z9 hq).mp h
   have:w=(x+z0+r)/(2*q')+(z-z0)/(2*q'):=by
    have k1:=kX x hx;have k2:=kZ z hz
    apply mul_left_cancel₀ hq
    rw [mul_add];linarith
   rw [this] at hf;exact hf
  ·exfalso
   obtain ⟨w,hw,-⟩:=(z9 hq).mp h
   apply jn
   have h1:=F1 x hx z hz
   have h2:=F1 x hx z0 ce
   have:2*q'∣(x-z+3*r):=⟨w,by linarith⟩
   have h3:=QH (QP h1 this) (Zl h2 2)
   rw [show x+z+r+(x-z+3*r)-2*(x+z0+r)= -(2*z0-2*r) by ring] at h3
   exact (dvd_neg).mp h3
lemma xy {W H1 H2:Finset ℤ} {σ ξ:ℤ}
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) ξ)
  (s1:H1⊆W) (c1:H1.card=4) (a1:L H1) (s2:H2⊆W) (c2:H2.card=4)
  (a2:L H2) (c6:H1.sum id≠H2.sum id):I H1 (-1) ξ∨I H2 (-1) ξ:=by
 by_cases e:H1.sum id=σ
 ·exact Or.inr (h H2 s2 c2 a2 λ e'↦ c6 (e.trans e'.symm))
 ·exact Or.inl (h H1 s1 c1 a1 e)
lemma vE {W S D:Finset ℤ} {a b c b1 b2 b3:ℤ} (b9:a<b) (c7:b<c)
  (b6:b1<b2) (b8:b2<b3) (cd:({2*a,2*b,2*c}:Finset ℤ)⊆W)
  (cl:({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ)⊆W)
  (oS: ∀s∈S,s%2=1) (oD: ∀d∈D,d%2=1) (ty:5≤D.card)
  (ao: ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
   ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  S.card≤14:=by
 refine qE b9 c7 b6 b8 oS oD ty (λ s hs↦ ?_)
 obtain ⟨σ,hσ⟩:=ao s hs
 refine ⟨σ,λ d hd u v hu hv↦ ⟨λ j hj c6↦ ?_,λ i hi c6↦ ?_⟩⟩
 ·have hj':2*j+1∈({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ):=by
   rcases hj with rfl| rfl| rfl<;>simp
  obtain ⟨h1,h2,h3,h4⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (Qe (cl hj') cd)
  exact hσ d hd u v hu hv _ h1 h2 h3 (by rw [h4];exact c6)
 ·have hi':2*i∈({2*a,2*b,2*c}:Finset ℤ):=by
   rcases hi with rfl| rfl| rfl<;>simp
  obtain ⟨h1,h2,h3,h4⟩:=x8 (c:=1) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (Qe (cd hi') cl)
  exact hσ d hd u v hu hv _ h1 h2 h3 (by rw [h4];exact c6)
lemma ql {W T D:Finset ℤ} {a b c b1 b2 b3:ℤ} (b9:a<b) (c7:b<c)
  (b6:b1<b2) (b8:b2<b3) (cd:({2*a,2*b,2*c}:Finset ℤ)⊆W)
  (cl:({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ)⊆W) (ty:5≤D.card)
  (hT: ∀t∈T,∃σ:ℤ,∀d∈D,∀H⊆W,H.card=4→L H→H.sum id≠σ→
   I H (-1) (t+d)):T.card≤8:=by
 obtain ⟨s1,c1,a1,e1⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (Qe (cl (by simp)) cd:
   insert (2*b1+1) {2*a,2*b,2*c}⊆W)
 obtain ⟨s2,c2,a2,e2⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (Qe (cl (by simp)) cd:
   insert (2*b2+1) {2*a,2*b,2*c}⊆W)
 obtain ⟨s3,c3,a3,e3⟩:=x8 (c:=1) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (Qe (cd (by simp)) cl:
   insert (2*a) {2*b1+1,2*b2+1,2*b3+1}⊆W)
 obtain ⟨s4,c4,a4,e4⟩:=x8 (c:=1) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (Qe (cd (by simp)) cl:
   insert (2*b) {2*b1+1,2*b2+1,2*b3+1}⊆W)
 obtain ⟨t0,t1,d0,d1,k1,k2,k3,k4,k5,k6⟩:=wx (T:=T) (D:=D)
  (Ge:=zq (2*a) (2*b) (2*c)) (Go:=zq (2*b1+1) (2*b2+1) (2*b3+1))
  (λ   t ht d hd i7↦ by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) s1 c1 a1 s2 c2 a2 (by rw [e1,e2];omega) with h| h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
  (λ   t ht d hd i7↦ by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) s3 c3 a3 s4 c4 a4 (by rw [e3,e4];omega) with h| h
   ·exact xk (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h
   ·exact xk (c:=1) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
 have g1:(zq (2*a) (2*b) (2*c)).card≤6:=card_le_six
 have g2:(zq (2*b1+1) (2*b2+1) (2*b3+1)).card≤6:=card_le_six
 omega
def xz (k1 k2 k3:ℤ):Finset ℤ:={0,k1-k2,k2-k1,k1-k3,k3-k1,k2-k3,k3-k2}
lemma xO {k1 k2 k3 w:ℤ}:
  w∈xz k1 k2 k3↔w=0∨w=k1-k2∨w=k2-k1∨w=k1-k3∨w=k3-k1∨
   w=k2-k3∨w=k3-k2:=by
 simp only [xz,mem_insert,mem_singleton]
lemma vY (k1 k2 k3:ℤ):(xz k1 k2 k3).card≤7:=
 (Zq _ _).trans (ZV card_le_six)
lemma yL {k1 k2 k3 w:ℤ}:
  w∈zq k1 k2 k3↔w= -k1∨w= -k2∨w= -k3∨w=k1-k2-k3∨w=k2-k1-k3∨
   w=k3-k1-k2:=by
 simp only [zq,mem_insert,mem_singleton]
lemma vC {k1 k2 k3 w:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (h:I {k1,k2,k3} 0 w):w∈xz k1 k2 k3:=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 rw [xO]
 omega
lemma v9 {k1 k2 k3 w:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (h:I {k1,k2,k3} (-3) w):w= -(k1+k2+k3):=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 omega
lemma vn {k1 k2 k3 o u c:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hu:u%2≠c%2) (h:I (insert o {k1,k2,k3}) (-1) u):
  u-o∈zo k1 k2 k3∨u+o∈xz k1 k2 k3:=by
 have no:o∉({k1,k2,k3}:Finset ℤ):=by
  simp only [mem_insert,mem_singleton];omega
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 rcases (z7 no).mp h with h1| h1| h1
 ·have:=z5 hK h1;omega
 ·left
  exact xP b6 d6 b8 (by rw [show (-1:ℤ)-1= -2 by norm_num] at h1;exact h1)
 ·right
  exact vC b6 d6 b8 (by rw [show (-1:ℤ)+1=0 by norm_num] at h1;exact h1)
lemma qT {k1 k2 k3 o v c:ℤ} (b6:k1≠k2) (d6:k1≠k3) (b8:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hv:v%2=c%2) (h:I (insert o {k1,k2,k3}) (-3) v):
  v= -(k1+k2+k3):=by
 have no:o∉({k1,k2,k3}:Finset ℤ):=by
  simp only [mem_insert,mem_singleton];omega
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 have c3:({k1,k2,k3}:Finset ℤ).card≤3:=card_le_three
 rcases (z7 no).mp h with h1| h1| h1
 ·exact v9 b6 d6 b8 h1
 ·have:=zv h1;norm_num at this;omega
 ·have:=z5 hK h1;omega
def y5 (e1 e2 e3 e4 o:ℤ):Finset ℤ:=
 {o-(e2+e3),o-(e2+e4),o-(e3+e4),o-(e1+e3),o-(e1+e2),-o,
  -o+(e2-e1),-o-(e2-e1),-o+(e3-e1),-o-(e3-e1),-o+(e3-e2),
  -o-(e3-e2),-o+(e4-e1),-o-(e4-e1)}
lemma wE (e1 e2 e3 e4 o:ℤ):(y5 e1 e2 e3 e4 o).card≤14:=by
 have:y5 e1 e2 e3 e4 o=[o-(e2+e3),o-(e2+e4),o-(e3+e4),o-(e1+e3),
   o-(e1+e2),-o,-o+(e2-e1),-o-(e2-e1),-o+(e3-e1),-o-(e3-e1),
   -o+(e3-e2),-o-(e3-e2),-o+(e4-e1),-o-(e4-e1)].toFinset:=by
  simp [y5]
 rw [this]
 exact List.toFinset_card_le _
lemma kG {e1 e2 e3 e4 o u:ℤ} (hp:e1+e4=e2+e3)
  (h:u-o∈zo e2 e3 e4∨u+o∈xz e2 e3 e4):u∈y5 e1 e2 e3 e4 o:=by
 rw [yh,xO] at h
 rcases h with (h| h| h)| (h| h| h| h| h| h| h)
 ·rw [show u=o-(e2+e3) by omega];simp [y5]
 ·rw [show u=o-(e2+e4) by omega];simp [y5]
 ·rw [show u=o-(e3+e4) by omega];simp [y5]
 ·rw [show u= -o by omega];simp [y5]
 ·rw [show u= -o-(e3-e2) by omega];simp [y5]
 ·rw [show u= -o+(e3-e2) by omega];simp [y5]
 ·rw [show u= -o-(e3-e1) by omega];simp [y5]
 ·rw [show u= -o+(e3-e1) by omega];simp [y5]
 ·rw [show u= -o-(e2-e1) by omega];simp [y5]
 ·rw [show u= -o+(e2-e1) by omega];simp [y5]
lemma kF {e1 e2 e3 e4 o u:ℤ} (hp:e1+e4=e2+e3)
  (h:u-o∈zo e1 e3 e4∨u+o∈xz e1 e3 e4):u∈y5 e1 e2 e3 e4 o:=by
 rw [yh,xO] at h
 rcases h with (h| h| h)| (h| h| h| h| h| h| h)
 ·rw [show u=o-(e1+e3) by omega];simp [y5]
 ·rw [show u=o-(e2+e3) by omega];simp [y5]
 ·rw [show u=o-(e3+e4) by omega];simp [y5]
 ·rw [show u= -o by omega];simp [y5]
 ·rw [show u= -o-(e3-e1) by omega];simp [y5]
 ·rw [show u= -o+(e3-e1) by omega];simp [y5]
 ·rw [show u= -o-(e4-e1) by omega];simp [y5]
 ·rw [show u= -o+(e4-e1) by omega];simp [y5]
 ·rw [show u= -o-(e2-e1) by omega];simp [y5]
 ·rw [show u= -o+(e2-e1) by omega];simp [y5]
lemma kL {e1 e2 e3 e4 o u:ℤ}
  (h:u-o∈zo e1 e2 e3∨u+o∈xz e1 e2 e3):u∈y5 e1 e2 e3 e4 o:=by
 rw [yh,xO] at h
 rcases h with (h| h| h)| (h| h| h| h| h| h| h)
 ·rw [show u=o-(e1+e2) by omega];simp [y5]
 ·rw [show u=o-(e1+e3) by omega];simp [y5]
 ·rw [show u=o-(e2+e3) by omega];simp [y5]
 ·rw [show u= -o by omega];simp [y5]
 ·rw [show u= -o-(e2-e1) by omega];simp [y5]
 ·rw [show u= -o+(e2-e1) by omega];simp [y5]
 ·rw [show u= -o-(e3-e1) by omega];simp [y5]
 ·rw [show u= -o+(e3-e1) by omega];simp [y5]
 ·rw [show u= -o-(e3-e2) by omega];simp [y5]
 ·rw [show u= -o+(e3-e2) by omega];simp [y5]
lemma qH {e1 e2 e3 e4 o σ u v:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3)
  (fa:e2+e3+e4+o=σ∨(u-o∈zo e2 e3 e4∨u+o∈xz e2 e3 e4)∨
   v= -(e2+e3+e4))
  (fb:e1+e3+e4+o=σ∨(u-o∈zo e1 e3 e4∨u+o∈xz e1 e3 e4)∨
   v= -(e1+e3+e4))
  (fd:e1+e2+e3+o=σ∨(u-o∈zo e1 e2 e3∨u+o∈xz e1 e2 e3)∨
   v= -(e1+e2+e3)):
  u∈y5 e1 e2 e3 e4 o:=by
 by_contra hn
 have ga:e2+e3+e4+o=σ∨v= -(e2+e3+e4):=
  fa.imp_right λ h↦ h.resolve_left λ h'↦ hn (kG hp h')
 have gb:e1+e3+e4+o=σ∨v= -(e1+e3+e4):=
  fb.imp_right λ h↦ h.resolve_left λ h'↦ hn (kF hp h')
 have gd:e1+e2+e3+o=σ∨v= -(e1+e2+e3):=
  fd.imp_right λ h↦ h.resolve_left λ h'↦ hn (kL h')
 clear fa fb fd hn
 omega
lemma za {a b c:Prop} (h:a∨b∨c) (hb: ¬b):a∨c:=
 h.imp_right λ h'↦ h'.resolve_left hb
lemma kh {e1 e2 e3 e4 u:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (r5:e3-e1≠2*(e2-e1))
  (n1: ¬u= -e1) (n2: ¬u= -e2) (n3: ¬u= -e3) (n4: ¬u= -e4)
  (n5: ¬u=e3-e2-e4):
  (u∉zq e1 e3 e4∧u∉zq e1 e2 e4∧u∉zq e1 e2 e3)∨
   (u∉zq e2 e3 e4∧u∉zq e1 e2 e4∧u∉zq e1 e2 e3)∨
   (u∉zq e2 e3 e4∧u∉zq e1 e3 e4∧u∉zq e1 e2 e3)∨
   (u∉zq e2 e3 e4∧u∉zq e1 e3 e4∧u∉zq e1 e2 e4):=by
 have pa:u∈zq e2 e3 e4→u=e2-e3-e4:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact absurd h n2
  ·exact absurd h n3
  ·exact absurd h n4
  ·exact h
  ·exact absurd h n5
  ·exact absurd (by omega:u= -e1) n1
 have pb:u∈zq e1 e3 e4→u=e1-e3-e4∨u=e4-e1-e3:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact absurd h n1
  ·exact absurd h n3
  ·exact absurd h n4
  ·exact Or.inl h
  ·exact absurd (by omega:u= -e2) n2
  ·exact Or.inr h
 have pc:u∈zq e1 e2 e4→u=e1-e2-e4∨u=e4-e1-e2:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact absurd h n1
  ·exact absurd h n2
  ·exact absurd h n4
  ·exact Or.inl h
  ·exact absurd (by omega:u= -e3) n3
  ·exact Or.inr h
 have pd:u∈zq e1 e2 e3→u=e2-e1-e3∨u=e3-e1-e2:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact absurd h n1
  ·exact absurd h n2
  ·exact absurd h n3
  ·exact absurd (by omega:u= -e4) n4
  ·exact Or.inl h
  ·exact Or.inr h
 clear n1 n2 n3 n4 n5
 by_cases ga:u∈zq e2 e3 e4
 ·have ha:=pa ga
  refine Or.inl ⟨λ h↦ ?_,λ h↦ ?_,λ h↦ ?_⟩
  ·rcases pb h with h'| h'<;>omega
  ·rcases pc h with h'| h'
   ·exact r5 (by omega)
   ·omega
  ·rcases pd h with h'| h'<;>omega
 ·by_cases gb:u∈zq e1 e3 e4
  ·have hb:=pb gb
   refine Or.inr (Or.inl ⟨ga,λ h↦ ?_,λ h↦ ?_⟩)
   ·rcases hb with h1| h1<;>rcases pc h with h'| h'<;>omega
   ·rcases hb with h1| h1<;>rcases pd h with h'| h'
    ·omega
    ·omega
    ·omega
    ·exact r5 (by omega)
  ·by_cases gc:u∈zq e1 e2 e4
   ·have hc:=pc gc
    refine Or.inr (Or.inr (Or.inl ⟨ga,gb,λ h↦ ?_⟩))
    rcases hc with h1| h1<;>rcases pd h with h'| h'<;>omega
   ·exact Or.inr (Or.inr (Or.inr ⟨ga,gb,gc⟩))
lemma qR {e1 e2 e3 e4 o σ w:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (hw:w≠ -(e1+e4))
  (gb:e1+e3+e4+o=σ∨w∈zo e1 e3 e4)
  (gc:e1+e2+e4+o=σ∨w∈zo e1 e2 e4)
  (gd:e1+e2+e3+o=σ∨w∈zo e1 e2 e3):
  (e1+e3+e4+o=σ∧w= -(e1+e2))∨(e1+e2+e4+o=σ∧w= -(e1+e3)):=by
 rw [yh] at gb gc gd
 by_cases xb:e1+e3+e4+o=σ
 ·have tc:=gc.resolve_left (by omega)
  have td:=gd.resolve_left (by omega)
  clear gb gc gd
  exact Or.inl ⟨xb,by omega⟩
 ·have tb:=gb.resolve_left xb
  by_cases xc:e1+e2+e4+o=σ
  ·have td:=gd.resolve_left (by omega)
   clear gb gc gd xb
   exact Or.inr ⟨xc,by omega⟩
  ·have tc:=gc.resolve_left xc
   clear gb gc gd xb xc
   exfalso
   omega
lemma vI {e1 e2 e3 e4 o σ w:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (hw:w≠ -(e1+e4))
  (ga:e2+e3+e4+o=σ∨w∈zo e2 e3 e4)
  (gc:e1+e2+e4+o=σ∨w∈zo e1 e2 e4)
  (gd:e1+e2+e3+o=σ∨w∈zo e1 e2 e3):
  (e2+e3+e4+o=σ∧w= -(e1+e2))∨(e1+e2+e3+o=σ∧w= -(e2+e4)):=by
 rw [yh] at ga gc gd
 by_cases xa:e2+e3+e4+o=σ
 ·have tc:=gc.resolve_left (by omega)
  have td:=gd.resolve_left (by omega)
  clear ga gc gd
  exact Or.inl ⟨xa,by omega⟩
 ·have ta:=ga.resolve_left xa
  by_cases xd:e1+e2+e3+o=σ
  ·have tc:=gc.resolve_left (by omega)
   clear ga gc gd xa
   exact Or.inr ⟨xd,by omega⟩
  ·have td:=gd.resolve_left xd
   clear ga gc gd xa xd
   exfalso
   omega
lemma vH {e1 e2 e3 e4 o σ w:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (hw:w≠ -(e1+e4))
  (ga:e2+e3+e4+o=σ∨w∈zo e2 e3 e4)
  (gb:e1+e3+e4+o=σ∨w∈zo e1 e3 e4)
  (gd:e1+e2+e3+o=σ∨w∈zo e1 e2 e3):
  (e2+e3+e4+o=σ∧w= -(e1+e3))∨(e1+e2+e3+o=σ∧w= -(e3+e4)):=by
 rw [yh] at ga gb gd
 by_cases xa:e2+e3+e4+o=σ
 ·have tb:=gb.resolve_left (by omega)
  have td:=gd.resolve_left (by omega)
  clear ga gb gd
  exact Or.inl ⟨xa,by omega⟩
 ·have ta:=ga.resolve_left xa
  by_cases xd:e1+e2+e3+o=σ
  ·have tb:=gb.resolve_left (by omega)
   clear ga gb gd xa
   exact Or.inr ⟨xd,by omega⟩
  ·have td:=gd.resolve_left xd
   clear ga gb gd xa xd
   exfalso
   omega
lemma qQ {e1 e2 e3 e4 o σ w:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (hw:w≠ -(e1+e4))
  (ga:e2+e3+e4+o=σ∨w∈zo e2 e3 e4)
  (gb:e1+e3+e4+o=σ∨w∈zo e1 e3 e4)
  (gc:e1+e2+e4+o=σ∨w∈zo e1 e2 e4):
  (e1+e3+e4+o=σ∧w= -(e2+e4))∨(e1+e2+e4+o=σ∧w= -(e3+e4)):=by
 rw [yh] at ga gb gc
 by_cases xb:e1+e3+e4+o=σ
 ·have ta:=ga.resolve_left (by omega)
  have tc:=gc.resolve_left (by omega)
  clear ga gb gc
  exact Or.inl ⟨xb,by omega⟩
 ·have tb:=gb.resolve_left xb
  by_cases xc:e1+e2+e4+o=σ
  ·have ta:=ga.resolve_left (by omega)
   clear ga gb gc xb
   exact Or.inr ⟨xc,by omega⟩
  ·have tc:=gc.resolve_left xc
   clear ga gb gc xb xc
   exfalso
   omega
lemma qI {e1 e2 e3 e4 o1 o2 σ u v:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (r5:e3-e1≠2*(e2-e1)) (ho:o1<o2)
  (fa1:e2+e3+e4+o1=σ∨u∈zq e2 e3 e4∨v+o1∈zo e2 e3 e4)
  (fa2:e2+e3+e4+o2=σ∨u∈zq e2 e3 e4∨v+o2∈zo e2 e3 e4)
  (fb1:e1+e3+e4+o1=σ∨u∈zq e1 e3 e4∨v+o1∈zo e1 e3 e4)
  (fb2:e1+e3+e4+o2=σ∨u∈zq e1 e3 e4∨v+o2∈zo e1 e3 e4)
  (fc1:e1+e2+e4+o1=σ∨u∈zq e1 e2 e4∨v+o1∈zo e1 e2 e4)
  (fc2:e1+e2+e4+o2=σ∨u∈zq e1 e2 e4∨v+o2∈zo e1 e2 e4)
  (fd1:e1+e2+e3+o1=σ∨u∈zq e1 e2 e3∨v+o1∈zo e1 e2 e3)
  (fd2:e1+e2+e3+o2=σ∨u∈zq e1 e2 e3∨v+o2∈zo e1 e2 e3):
  u∈({-e1,-e2,-e3,-e4,e3-e2-e4}:Finset ℤ)∨v+o1= -(e1+e4)∨
   v+o2= -(e1+e4):=by
 by_contra jm
 simp only [mem_insert,mem_singleton,ZI] at jm
 obtain ⟨⟨n1,n2,n3,n4,n5⟩,hw1,ed⟩:=jm
 rcases kh b6 b8 hp r5 n1 n2 n3 n4 n5 with
  ⟨nb,nc,nd⟩| ⟨na,nc,nd⟩| ⟨na,nb,nd⟩| ⟨na,nb,nc⟩
 ·rcases qR b6 b8 hp hw1 (za fb1 nb) (za fc1 nc)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases qR b6 b8 hp ed (za fb2 nb) (za fc2 nc)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases vI b6 b8 hp hw1 (za fa1 na) (za fc1 nc)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vI b6 b8 hp ed (za fa2 na) (za fc2 nc)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases vH b6 b8 hp hw1 (za fa1 na) (za fb1 nb)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vH b6 b8 hp ed (za fa2 na) (za fb2 nb)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases qQ b6 b8 hp hw1 (za fa1 na) (za fb1 nb)
    (za fc1 nc) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases qQ b6 b8 hp ed (za fa2 na) (za fb2 nb)
    (za fc2 nc) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
lemma vX {e1 e2 e3 e4 o1 o2 σ u v:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (fp:e3-e1=2*(e2-e1)) (ho:o1<o2)
  (fa1:e2+e3+e4+o1=σ∨u∈zq e2 e3 e4∨v+o1∈zo e2 e3 e4)
  (fa2:e2+e3+e4+o2=σ∨u∈zq e2 e3 e4∨v+o2∈zo e2 e3 e4)
  (fb1:e1+e3+e4+o1=σ∨u∈zq e1 e3 e4∨v+o1∈zo e1 e3 e4)
  (fb2:e1+e3+e4+o2=σ∨u∈zq e1 e3 e4∨v+o2∈zo e1 e3 e4)
  (fc1:e1+e2+e4+o1=σ∨u∈zq e1 e2 e4∨v+o1∈zo e1 e2 e4)
  (fc2:e1+e2+e4+o2=σ∨u∈zq e1 e2 e4∨v+o2∈zo e1 e2 e4)
  (fd1:e1+e2+e3+o1=σ∨u∈zq e1 e2 e3∨v+o1∈zo e1 e2 e3)
  (fd2:e1+e2+e3+o2=σ∨u∈zq e1 e2 e3∨v+o2∈zo e1 e2 e3):
  u∈({-e1,-e2,-e3,-e4,e2-e3-e4,e4-e1-e3}:Finset ℤ)∨
   v+o1= -(e1+e4)∨v+o2= -(e1+e4):=by
 by_contra jm
 simp only [mem_insert,mem_singleton,ZI] at jm
 obtain ⟨⟨n1,n2,n3,n4,n5,n6⟩,hw1,ed⟩:=jm
 have na:u∉zq e2 e3 e4:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact n2 h
  ·exact n3 h
  ·exact n4 h
  ·exact n5 h
  ·exact n3 (by omega)
  ·exact n1 (by omega)
 have nd:u∉zq e1 e2 e3:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact n1 h
  ·exact n2 h
  ·exact n3 h
  ·exact n4 (by omega)
  ·exact n2 (by omega)
  ·exact n6 (by omega)
 have pb:u∈zq e1 e3 e4→u=e1-e3-e4:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact absurd h n1
  ·exact absurd h n3
  ·exact absurd h n4
  ·exact h
  ·exact absurd (by omega:u= -e2) n2
  ·exact absurd h n6
 have pc:u∈zq e1 e2 e4→u=e4-e1-e2:=by
  intro h
  rw [yL] at h
  rcases h with h| h| h| h| h| h
  ·exact absurd h n1
  ·exact absurd h n2
  ·exact absurd h n4
  ·exact absurd (by omega:u=e2-e3-e4) n5
  ·exact absurd (by omega:u= -e3) n3
  ·exact h
 by_cases gc:u∈zq e1 e2 e4
 ·have nb:u∉zq e1 e3 e4:=fun h=>by have:=pb h;have:=pc gc;omega
  rcases vH b6 b8 hp hw1 (za fa1 na) (za fb1 nb)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vH b6 b8 hp ed (za fa2 na) (za fb2 nb)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases vI b6 b8 hp hw1 (za fa1 na) (za fc1 gc)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vI b6 b8 hp ed (za fa2 na) (za fc2 gc)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
lemma qb {W:Finset ℤ} {k1 k2 k3 o σ u v:ℤ} (b6:k1<k2) (b8:k2<k3)
  (p1:k1%2=0) (p2:k2%2=0) (p3:k3%2=0) (po:o%2=1)
  (hW:insert o {k1,k2,k3}⊆W)
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  k1+k2+k3+o=σ∨
   I (insert o {k1,k2,k3}) (-1) u∨I (insert o {k1,k2,k3}) (-3) v:=by
 obtain ⟨hs,hc,ha,a6⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) hW
 by_cases he:k1+k2+k3+o=σ
 ·exact Or.inl he
 ·exact Or.inr (h _ hs hc ha (by rw [a6];exact he))
lemma w7 {W:Finset ℤ} {k1 k2 k3 o σ u v:ℤ} (b6:k1<k2) (b8:k2<k3)
  (p1:k1%2=0) (p2:k2%2=0) (p3:k3%2=0) (po:o%2=1)
  (pu:u%2=0) (pv:v%2=1) (hW:insert o {k1,k2,k3}⊆W)
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  k1+k2+k3+o=σ∨u∈zq k1 k2 k3∨v+o∈zo k1 k2 k3:=
 (qb b6 b8 p1 p2 p3 po hW h).imp_right (qc (c:=0) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
lemma wY {W:Finset ℤ} {k1 k2 k3 o σ u v:ℤ} (b6:k1<k2) (b8:k2<k3)
  (p1:k1%2=0) (p2:k2%2=0) (p3:k3%2=0) (po:o%2=1)
  (pu:u%2=1) (pv:v%2=0) (hW:insert o {k1,k2,k3}⊆W)
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  k1+k2+k3+o=σ∨(u-o∈zo k1 k2 k3∨u+o∈xz k1 k2 k3)∨
   v= -(k1+k2+k3):=
 (qb b6 b8 p1 p2 p3 po hW h).imp_right λ h'↦ h'.imp
  (vn (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega))
  (qT (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega))
lemma qF {W S D:Finset ℤ} {e1 e2 e3 e4 o1 o2:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (ho:o1<o2)
  (p1:e1%2=0) (p2:e2%2=0) (p3:e3%2=0) (p4:e4%2=0)
  (q1:o1%2=1) (q2:o2%2=1)
  (cd:({e1,e2,e3,e4}:Finset ℤ)⊆W) (cl:({o1,o2}:Finset ℤ)⊆W)
  (oS: ∀s∈S,s%2=1) (oD: ∀d∈D,d%2=1) (hD6:6≤D.card)
  (ao: ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
   ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  S.card≤14:=by
 classical
 have j6:e3<e4:=by omega
 have tA:({e2,e3,e4}:Finset ℤ)⊆W:=(QN _ _).trans cd
 have tB:({e1,e3,e4}:Finset ℤ)⊆W:=
  (QM _ (QN _ _)).trans cd
 have tC:({e1,e2,e4}:Finset ℤ)⊆W:=
  (QM _ (QM _ (QN _ _))).trans cd
 have tD:({e1,e2,e3}:Finset ℤ)⊆W:=(QM _ (QM _
  (QC.mpr (Qn _ _)))).trans cd
 have m1:o1∈W:=cl (Qn _ _)
 have m2:o2∈W:=cl (Qg (Qs _))
 obtain ⟨G,cG,hG⟩: ∃G:Finset ℤ,G.card≤6∧ ∀σ u v:ℤ,
   (e2+e3+e4+o1=σ∨u∈zq e2 e3 e4∨v+o1∈zo e2 e3 e4)→
   (e2+e3+e4+o2=σ∨u∈zq e2 e3 e4∨v+o2∈zo e2 e3 e4)→
   (e1+e3+e4+o1=σ∨u∈zq e1 e3 e4∨v+o1∈zo e1 e3 e4)→
   (e1+e3+e4+o2=σ∨u∈zq e1 e3 e4∨v+o2∈zo e1 e3 e4)→
   (e1+e2+e4+o1=σ∨u∈zq e1 e2 e4∨v+o1∈zo e1 e2 e4)→
   (e1+e2+e4+o2=σ∨u∈zq e1 e2 e4∨v+o2∈zo e1 e2 e4)→
   (e1+e2+e3+o1=σ∨u∈zq e1 e2 e3∨v+o1∈zo e1 e2 e3)→
   (e1+e2+e3+o2=σ∨u∈zq e1 e2 e3∨v+o2∈zo e1 e2 e3)→
   u∈G∨v+o1= -(e1+e4)∨v+o2= -(e1+e4):=by
  by_cases fp:e3-e1=2*(e2-e1)
  ·exact ⟨{-e1,-e2,-e3,-e4,e2-e3-e4,e4-e1-e3},card_le_six,
    λ   σ u v fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2↦
     vX b6 b8 hp fp ho fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2⟩
  ·exact ⟨{-e1,-e2,-e3,-e4,e3-e2-e4},card_le_five.trans (by norm_num),
    λ   σ u v fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2↦
     qI b6 b8 hp fp ho fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2⟩
 have even: ∀s∈S,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
   u∈G∨v∈({-(e1+e4)-o1,-(e1+e4)-o2}:Finset ℤ):=by
  intro s hs d hd u v hu hv pu
  obtain ⟨σ,hσ⟩:=ao s hs
  have h:=hσ d hd u v hu hv
  have pv:v%2=1:=by have:=oS s hs;have:=oD d hd;omega
  have d6:e1<e3:=b6.trans b8
  have t4:e2<e4:=b8.trans j6
  rcases hG σ u v
    (w7 b8 j6 p2 p3 p4 q1 pu pv (Qe m1 tA) h)
    (w7 b8 j6 p2 p3 p4 q2 pu pv (Qe m2 tA) h)
    (w7 d6 j6 p1 p3 p4 q1 pu pv (Qe m1 tB) h)
    (w7 d6 j6 p1 p3 p4 q2 pu pv (Qe m2 tB) h)
    (w7 b6 t4 p1 p2 p4 q1 pu pv (Qe m1 tC) h)
    (w7 b6 t4 p1 p2 p4 q2 pu pv (Qe m2 tC) h)
    (w7 b6 b8 p1 p2 p3 q1 pu pv (Qe m1 tD) h)
    (w7 b6 b8 p1 p2 p3 q2 pu pv (Qe m2 tD) h)
   with h'| h'| h'
  ·exact Or.inl h'
  ·right;rw [mem_insert];left;omega
  ·right;rw [mem_insert,mem_singleton];right;omega
 have odd: ∀s∈S,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
   u∈y5 e1 e2 e3 e4 o1:=by
  intro s hs d hd u v hu hv pu
  obtain ⟨σ,hσ⟩:=ao s hs
  have h:=hσ d hd u v hu hv
  have pv:v%2=0:=by have:=oS s hs;have:=oD d hd;omega
  exact qH b6 b8 hp
   (wY b8 j6 p2 p3 p4 q1 pu pv (Qe m1 tA) h)
   (wY (b6.trans b8) j6 p1 p3 p4 q1 pu pv (Qe m1 tB) h)
   (wY b6 b8 p1 p2 p3 q1 pu pv (Qe m1 tD) h)
 have blockE: ∀S' D':Finset ℤ,S'⊆S→D'⊆D→(∀s∈S',∀d∈D',(s+d)%4=0)→
   S'.card+D'.card≤10∨S'.card=0∨D'.card=0:=by
  intro S' D' hS' df h4
  have:=xG (T:=S') (D:=D') (P:=G.image (2* ·))
   (S:=({-(e1+e4)-o1,-(e1+e4)-o2}:Finset ℤ).image (2* ·)) (δ:=0)
   (λ s hs d hd↦ by
    have e1':s+d=2*((s+d)/2):=by have:=h4 s hs d hd;omega
    have e2':s-d=2*((s-d)/2):=by have:=h4 s hs d hd;omega
    rcases even s (hS' hs) d (df hd) _ _ e1' e2' (by have:=h4 s hs d hd;omega) with h| h
    ·exact Or.inl (Qd.mpr ⟨_,h,e1'.symm⟩)
    ·exact Or.inr (Qd.mpr ⟨_,h,by rw [sub_zero];exact e2'.symm⟩))
  have c1:(G.image (2* ·)).card≤6:=Q7.trans cG
  have c2:(({-(e1+e4)-o1,-(e1+e4)-o2}:Finset ℤ).image (2* ·)).card≤2:=
   Q7.trans card_le_two
  omega
 have blockO: ∀S' D':Finset ℤ,S'⊆S→D'⊆D→(∀s∈S',∀d∈D',(s+d)%4=2)→
   S'.card+D'.card≤15∨S'.card=0∨D'.card=0:=by
  intro S' D' hS' df h4
  have:=yz (T:=S') (D:=D') (P:=(y5 e1 e2 e3 e4 o1).image (2* ·)) (S:= ∅)
   (δ:=0) (λ s hs d hd↦ by
    have e1':s+d=2*((s+d)/2):=by have:=h4 s hs d hd;omega
    have e2':s-d=2*((s-d)/2):=by have:=h4 s hs d hd;omega
    exact Or.inl (Qd.mpr ⟨_,odd s (hS' hs) d (df hd) _ _ e1' e2'
     (by have:=h4 s hs d hd;omega),e1'.symm⟩))
  have c1:((y5 e1 e2 e3 e4 o1).image (2* ·)).card≤14:=
   Q7.trans (wE _ _ _ _ _)
  rw [QE] at this
  omega
 set D1:=D.filter (λ d↦ d%4=1) with hD1
 set D3:=D.filter (λ d↦ ¬d%4=1) with bk
 set S1:=S.filter (λ s↦ s%4=1) with hS1
 set S3:=S.filter (λ s↦ ¬s%4=1) with hS3
 have cD:D1.card+D3.card=D.card:=Ql _
 have cS:S1.card+S3.card=S.card:=Ql _
 have mS1: ∀s∈S1,s%4=1:=fun s hs=>(Qb.mp hs).2
 have mS3: ∀s∈S3,s%4=3:=fun s hs=>by
  have:=oS s (Qb.mp hs).1;have:=(Qb.mp hs).2;omega
 have mD1: ∀d∈D1,d%4=1:=fun d hd=>(Qb.mp hd).2
 have mD3: ∀d∈D3,d%4=3:=fun d hd=>by
  have:=oD d (Qb.mp hd).1;have:=(Qb.mp hd).2;omega
 have k1:=blockE S1 D3 (Qi _ _) (Qi _ _) (λ s hs d hd↦ by
  have:=mS1 s hs;have:=mD3 d hd;omega)
 have k2:=blockE S3 D1 (Qi _ _) (Qi _ _) (λ s hs d hd↦ by
  have:=mS3 s hs;have:=mD1 d hd;omega)
 have k3:=blockO S1 D1 (Qi _ _) (Qi _ _) (λ s hs d hd↦ by
  have:=mS1 s hs;have:=mD1 d hd;omega)
 have k4:=blockO S3 D3 (Qi _ _) (Qi _ _) (λ s hs d hd↦ by
  have:=mS3 s hs;have:=mD3 d hd;omega)
 omega
lemma k8 {W T D:Finset ℤ} {e1 e2 e3 e4 o1 o2:ℤ} (b6:e1<e2) (b8:e2<e3)
  (hp:e1+e4=e2+e3) (ho:o1<o2)
  (p1:e1%2=0) (p2:e2%2=0) (p3:e3%2=0) (p4:e4%2=0)
  (q1:o1%2=1) (q2:o2%2=1)
  (cd:({e1,e2,e3,e4}:Finset ℤ)⊆W) (cl:({o1,o2}:Finset ℤ)⊆W)
  (hD6:6≤D.card)
  (hT: ∀t∈T,∃σ:ℤ,∀d∈D,∀H⊆W,H.card=4→L H→H.sum id≠σ→
   I H (-1) (t+d)):T.card≤10:=by
 have tA:({e2,e3,e4}:Finset ℤ)⊆W:=(QN _ _).trans cd
 have sA1:insert o1 {e2,e3,e4}⊆W:=Qe (cl (Qn _ _)) tA
 have sA2:insert o2 {e2,e3,e4}⊆W:=
  Qe (cl (Qg (Qs _))) tA
 have sB1:insert o1 {e1,e3,e4}⊆W:=Qe (cl (Qn _ _))
  ((QM _ (QN _ _)).trans cd)
 obtain ⟨a1s,a1c,a1a,a1e⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) sA1
 obtain ⟨a2s,a2c,a2a,a2e⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) sA2
 obtain ⟨b1s,b1c,b1a,b1e⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) sB1
 obtain ⟨t0,t1,d0,d1,k1,k2,k3,k4,k5,k6⟩:=wx (T:=T) (D:=D)
  (Ge:=zq e2 e3 e4) (Go:=y5 e1 e2 e3 e4 o1)
  (λ   t ht d hd i7↦ by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) a1s a1c a1a a2s a2c a2a (by rw [a1e,a2e];omega) with h| h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
  (λ   t ht d hd i7↦ by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) a1s a1c a1a b1s b1c b1a (by rw [a1e,b1e];omega) with h| h
   ·exact kG hp (vn (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
   ·exact kF hp (vn (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h))
 have g1:(zq e2 e3 e4).card≤6:=card_le_six
 have g2:=wE e1 e2 e3 e4 o1
 omega
theorem qJ {H S X:Finset ℤ} (b7:H.card=4) (hS7:7≤S.card)
  (hX: ∀x∈X,∀s∈S,I H (-1) (x+s)∨I H (-3) (x-s)):X.card≤15:=by
 classical
 obtain ⟨h1,h2,h3,h4,l12,l23,l34,rfl⟩:=zx b7
 have n1:h1∉({h2,h3,h4}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have mP: ∀v,I (insert h1 {h2,h3,h4}) (-1) v→v∈zq h2 h3 h4∪
   (zo h2 h3 h4).image (· +h1)∪(xz h2 h3 h4).image (· -h1):=by
  intro v h
  rcases (z7 n1).mp h with h'| h'| h'
  ·exact Qj _ (Qj _ (va (by omega) (by omega) (by omega) h'))
  ·refine Qj _ (Qh _ (Qd.mpr ⟨v-h1,xP (by omega)
    (by omega) (by omega) (by rwa [show (-1:ℤ)-1= -2 by norm_num] at h'),by ring⟩))
  ·exact Qh _ (Qd.mpr ⟨v+h1,vC (by omega) (by omega) (by omega)
    (by rwa [show (-1:ℤ)+1=0 by norm_num] at h'),by ring⟩)
 have mQ: ∀v,I (insert h1 {h2,h3,h4}) (-3) v→
   v∈insert (-(h2+h3+h4)) ((zo h2 h3 h4).image (· -h1)):=by
  intro v h
  rcases (z7 n1).mp h with h'| h'| h'
  ·exact Qp.mpr (Or.inl (v9 (by omega) (by omega) (by omega) h'))
  ·have:=zv h'
   have c3:({h2,h3,h4}:Finset ℤ).card≤3:=card_le_three
   norm_num at this;omega
  ·exact Qg (Qd.mpr ⟨v+h1,xP (by omega) (by omega) (by omega)
    (by rwa [show (-3:ℤ)+1= -2 by norm_num] at h'),by ring⟩)
 have cP:(zq h2 h3 h4∪(zo h2 h3 h4).image (· +h1)∪
   (xz h2 h3 h4).image (· -h1)).card≤16:=by
  have u1:=QW (zq h2 h3 h4∪(zo h2 h3 h4).image (· +h1))
   ((xz h2 h3 h4).image (· -h1))
  have u2:=QW (zq h2 h3 h4) ((zo h2 h3 h4).image (· +h1))
  have g:(zq h2 h3 h4).card≤6:=card_le_six
  have e:((zo h2 h3 h4).image (· +h1)).card≤3:=Q7.trans card_le_three
  have d:((xz h2 h3 h4).image (· -h1)).card≤7:=
   Q7.trans (vY _ _ _)
  omega
 have cQ:(insert (-(h2+h3+h4)) ((zo h2 h3 h4).image (· -h1))).card≤4:=by
  have e:((zo h2 h3 h4).image (· -h1)).card≤3:=Q7.trans card_le_three
  have:=Zq (-(h2+h3+h4)) ((zo h2 h3 h4).image (· -h1))
  omega
 rcases xG (T:=X) (D:=S) (δ:=0) (λ x hx s hs↦ by
  rcases hX x hx s hs with h| h
  ·exact Or.inl (mP _ h)
  ·right;rw [sub_zero];exact mQ _ h) with h| h| h
 ·omega
 ·omega
 ·omega
theorem qK {Y Z X:Finset ℤ} {c0:ℤ} (hY: ∀y∈Y,y%2=c0%2)
  (hZ: ∀z∈Z,z%2≠c0%2) (fY:Free 5 Y) (tk:6≤Y.card) (hZ5:5≤Z.card)
  (fq:Y.card=6→6≤Z.card)
  (hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)):
  X.card≤14:=by
 classical
 rcases X.eq_empty_or_nonempty with hXe| ⟨x0,n8⟩
 ·rw [hXe,QE];omega
 obtain ⟨z0,ce⟩:Z.Nonempty:=Q0.mp (by omega)
 have cY:=z8 fY
 obtain ⟨C,O,r,q,hq,eC,oO,cb,ju,g6,f6,jo,d8⟩:=
  zp (by omega:2≤Y.card)
 obtain ⟨fC,-⟩:=d8 4 fY
 have cC:=zg fC
 have g7:q≠0:=hq.ne'
 obtain ⟨pq,pr⟩:q%2=0∧r%2=c0%2:=by
  obtain ⟨e,he⟩:=cb
  obtain ⟨o,ho⟩:=ju
  have ye:=hY (zX r q e) (by rw [jo];exact Q3 _ (Qj _ he))
  have yo:=hY (zX r q o) (by rw [jo];exact Q3 _ (Qh _ ho))
  have pe:=eC e he
  have po:=oO o ho
  simp only [zX] at ye yo
  obtain ⟨e',rfl⟩: ∃e',e=2*e':=⟨e/2,by omega⟩
  obtain ⟨o',rfl⟩: ∃o',o=2*o'+1:=⟨o/2,by omega⟩
  have m1:q*(2*e')=2*(q*e'):=by ring
  have m2:q*(2*o'+1)=2*(q*o')+q:=by ring
  omega
 choose σf hσf using hX
 have k1: ∀x (hx:x∈X),∀z∈Z,¬q∣x+z+r→
   ∀H⊆Y,H.card=4→L H→I H 3 (z-x)∨H.sum id=σf x hx:=by
  intro x hx z hz hn H hH b7 c5
  by_cases hs:H.sum id=σf x hx
  ·exact Or.inr hs
  ·left
   rcases hσf x hx H hH b7 c5 hs z hz with h| h
   ·exfalso
    obtain ⟨H',-,rfl⟩:=zt (jo▸hH)
    obtain ⟨w',r4,-⟩:=(z9 g7).mp h
    exact hn ⟨w',by linarith⟩
   ·have h':=yd h
    rwa [show-(x-z)=z-x by ring,neg_neg] at h'
 have bad2: ∀x∈X,(Z.filter (λ z↦ ¬q∣x+z+r)).card≤2:=by
  intro x hx
  have h:=(ku (Q:=(Z.filter (λ z↦ ¬q∣x+z+r)).image (λ z↦ z-x)) fY tk
   (λ w hw↦ by
    obtain ⟨z,hz,rfl⟩:=Qd.mp hw
    obtain ⟨si,uo⟩:=Qb.mp hz
    exact ⟨σf x hx,k1 x hx z si uo⟩)).1
  rwa [Qf _ (λ a b b9↦ by simpa using b9)] at h
 have cong: ∀x∈X,q∣x-x0:=by
  intro x hx
  obtain ⟨z,hz,h1,h2⟩: ∃z∈Z,q∣x+z+r∧q∣x0+z+r:=by
   by_contra hn
   push Not at hn
   have f9:Z.filter (λ z↦ ¬ ¬q∣x+z+r)⊆
     Z.filter (λ z↦ ¬q∣x0+z+r):=by
    intro z hz
    obtain ⟨si,uo⟩:=Qb.mp hz
    exact Qb.mpr ⟨si,hn z si (not_not.mp uo)⟩
   have s1:=Ql (s:=Z) (λ z↦ ¬q∣x+z+r)
   have:=Qo f9
   have:=bad2 x hx
   have:=bad2 x0 n8
   omega
  have:=QH h1 h2
  rwa [show x+z+r-(x0+z+r)=x-x0 by ring] at this
 by_cases hb: ∃z∈Z,¬q∣x0+z+r
 ·obtain ⟨zb,hzb,hnb⟩:=hb
  have nb: ∀x∈X,¬q∣x+zb+r:=by
   intro x hx hd
   apply hnb
   have:=QH hd (cong x hx)
   rwa [show x+zb+r-(x-x0)=x0+zb+r by ring] at this
  have h:=(ku (Q:=X.image (λ x↦ zb-x)) fY tk (λ w hw↦ by
   obtain ⟨x,hx,rfl⟩:=Qd.mp hw
   exact ⟨σf x hx,k1 x hx zb hzb (nb x hx)⟩)).1
  rw [Qf _ (λ a b b9↦ by simpa using b9)] at h
  omega
 push Not at hb
 have F1: ∀x∈X,∀z∈Z,q∣x+z+r:=by
  intro x hx z hz
  have:=QP (hb z hz) (cong x hx)
  rwa [show x0+z+r+(x-x0)=x+z+r by ring] at this
 obtain ⟨q',rfl⟩: ∃q',q=2*q':=⟨q/2,by omega⟩
 have af:q'≠0:=by omega
 have hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z):=fun x hx=>⟨σf x hx,hσf x hx⟩
 have fh:(C.card=4∧O.card=3)∨(C.card=3∧O.card=3)∨
   (C.card=4∧O.card=2):=by omega
 by_cases jn:2*q'∣2*z0-2*r
 ·obtain ⟨S,D,cS,cD,oS,oD,ao⟩:=vU af jo pr hZ n8 ce F1 jn hX
  rw [←cS]
  rcases fh with ⟨h4,h3⟩| ⟨h3,ag⟩| ⟨h4,h2⟩
  ·obtain ⟨a,b,c,d,b9,c7,d5,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,b3,b6,b8,rfl⟩:=ym oO h3
   exact vE b9 c7 b6 b8 (λ x hx↦ Qj _ (by
    simp only [mem_insert,mem_singleton] at hx⊢;tauto)) Q6 oS oD
    (by omega) ao
  ·obtain ⟨a,b,c,b9,c7,rfl⟩:=zM eC h3
   obtain ⟨b1,b2,b3,b6,b8,rfl⟩:=ym oO ag
   exact vE b9 c7 b6 b8 Qx Q6 oS oD (by omega) ao
  ·obtain ⟨a,b,c,d,b9,c7,d5,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,l12,m1,m2⟩: ∃b1 b2:ℤ,b1<b2∧2*b1+1∈O∧2*b2+1∈O:=by
    obtain ⟨a',b',c6,ma,mb⟩:=yC oO (by omega)
    rcases QO c6 with h| h
    ·exact ⟨a',b',h,ma,mb⟩
    ·exact ⟨b',a',h,mb,ma⟩
   have hp:2*a+2*d=2*b+2*c:=by
    have h:=fC _ (QK _) h4
    rw [zw (by omega) (by omega) (by omega)] at h
    omega
   exact qF (by omega) (by omega) hp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) Qx
    (Qe (Qh _ m1) (QC.mpr (Qh _ m2)))
    oS oD (by have:=fq (by omega);omega) ao
 ·obtain ⟨T,D,cT,cD,ao⟩:=qk af jo n8 ce F1 jn hX
  rw [←cT]
  rcases fh with ⟨h4,h3⟩| ⟨h3,ag⟩| ⟨h4,h2⟩
  ·obtain ⟨a,b,c,d,b9,c7,d5,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,b3,b6,b8,rfl⟩:=ym oO h3
   exact (ql b9 c7 b6 b8 (λ x hx↦ Qj _ (by
    simp only [mem_insert,mem_singleton] at hx⊢;tauto)) Q6
    (by omega) ao).trans (by norm_num)
  ·obtain ⟨a,b,c,b9,c7,rfl⟩:=zM eC h3
   obtain ⟨b1,b2,b3,b6,b8,rfl⟩:=ym oO ag
   exact (ql b9 c7 b6 b8 Qx Q6 (by omega)
    ao).trans (by norm_num)
  ·obtain ⟨a,b,c,d,b9,c7,d5,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,l12,m1,m2⟩: ∃b1 b2:ℤ,b1<b2∧2*b1+1∈O∧2*b2+1∈O:=by
    obtain ⟨a',b',c6,ma,mb⟩:=yC oO (by omega)
    rcases QO c6 with h| h
    ·exact ⟨a',b',h,ma,mb⟩
    ·exact ⟨b',a',h,mb,ma⟩
   have hp:2*a+2*d=2*b+2*c:=by
    have h:=fC _ (QK _) h4
    rw [zw (by omega) (by omega) (by omega)] at h
    omega
   exact (k8 (by omega) (by omega) hp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) Qx
    (Qe (Qh _ m1) (QC.mpr (Qh _ m2)))
    (by have:=fq (by omega);omega) ao).trans (by norm_num)
lemma xX {H:Finset ℤ} {z c x y:ℤ} (hH: ∀h∈H,h%2=c%2) (hz:z%2≠c%2)
  (b7:H.card=4) (hx:x%2=0) (hy:y%2=1) (hn: ¬I H (-2) x)
  (h:I (insert z H) (-2) x∨I (insert z H) 4 y):I H 3 (y-z):=by
 have iv:z∉H:=fun hm=>hz (hH z hm)
 rcases h with h| h
 ·rcases (z7 iv).mp h with h1| h1| h1
  ·exact absurd h1 hn
  ·have:=z5 hH h1;omega
  ·have:=z5 hH h1;omega
 ·rcases (z7 iv).mp h with h1| h1| h1
  ·have h4:((H.card:ℤ))=4:=by rw [b7];norm_num
   have:=zZ (G:=H) (by rw [h4];exact h1)
   have:=yf hH b7
   omega
  ·rwa [show (4:ℤ)-1=3 by norm_num] at h1
  ·have:=zv h1;rw [b7] at this;norm_num at this
lemma qg {H:Finset ℤ} {z c x y:ℤ} (hH: ∀h∈H,h%2=c%2) (hz:z%2≠c%2)
  (b7:H.card=4) (hx:x%2=1) (hy:y%2=0)
  (h:I (insert z H) (-2) x∨I (insert z H) 4 y):
  (I H (-1) (x+z)∨I H (-3) (x-z))∨y=H.sum id:=by
 have iv:z∉H:=fun hm=>hz (hH z hm)
 rcases h with h| h
 ·rcases (z7 iv).mp h with h1| h1| h1
  ·have:=z5 hH h1;omega
  ·left;right;rwa [show (-2:ℤ)-1= -3 by norm_num] at h1
  ·left;left;rwa [show (-2:ℤ)+1= -1 by norm_num] at h1
 ·rcases (z7 iv).mp h with h1| h1| h1
  ·right
   have h4:((H.card:ℤ))=4:=by rw [b7];norm_num
   exact zZ (G:=H) (by rw [h4];exact h1)
  ·have:=z5 hH h1;omega
  ·have:=zv h1;rw [b7] at this;norm_num at this
lemma kp {A B:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (es:6≤A.card) {x y σ:ℤ} (hx:x%2=0) (hy:y%2=1)
  (h: ∀H⊆B,H.card=4→L H→ ∀a∈A,
   I (insert a H) (-2) x∨I (insert a H) 4 y∨(insert a H).sum id=σ):
  ∀H⊆B,H.card=4→L H→I H (-2) x:=by
 classical
 intro H hH b7 c5
 by_contra hn
 have i7: ∀h∈H,h%2=1%2:=fun h hh=>by have:=oB h (hH hh);omega
 have key: ∀a∈A,I H 3 (y-a)∨a=σ-H.sum id:=by
  intro a ha
  have ay:a∉H:=fun hm=>by have:=eA a ha;have:=oB a (hH hm);omega
  have hz:a%2≠1%2:=by have:=eA a ha;omega
  rcases h H hH b7 c5 a ha with h1| h1| h1
  ·exact Or.inl (xX i7 hz b7 hx hy hn (Or.inl h1))
  ·exact Or.inl (xX i7 hz b7 hx hy hn (Or.inr h1))
  ·right;rw [Qm ay,id_eq] at h1;linarith
 have h1:(A.filter (λ a↦ I H 3 (y-a))).card≤4:=
  zF b7 (f:=fun a=>y-a) (λ a b b9↦ by simpa using b9)
   (λ u hu↦ (Qb.mp hu).2)
 have h2:A.filter (λ a↦ ¬I H 3 (y-a))⊆{σ-H.sum id}:=by
  intro a ha
  obtain ⟨bj,tj⟩:=Qb.mp ha
  exact Qu.mpr ((key a bj).resolve_left tj)
 have h3:=Qo h2
 rw [Q8] at h3
 have:=Ql (s:=A) (λ a↦ I H 3 (y-a))
 omega
lemma qP {A B:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (nl:5≤B.card) {x y:ℤ} (hx:x%2=0) (hy:y%2=1)
  (h: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   I (insert b H) (-2) x∨I (insert b H) 4 y):
  ∀H⊆A,H.card=4→L H→I H (-2) x:=by
 intro H hH b7 c5
 by_contra hn
 have i7: ∀h∈H,h%2=0%2:=fun h hh=>by have:=eA h (hH hh);omega
 have:=zF b7 (C:=B) (f:=fun b=>y-b)
  (λ a b b9↦ by simpa using b9)
  (λ b hb↦ xX i7 (by have:=oB b hb;omega) b7 hx hy hn (h H hH b7 c5 b hb))
 omega
lemma xI {H Z:Finset ℤ} {c x y:ℤ} (hH: ∀h∈H,h%2=c%2)
  (hZ: ∀z∈Z,z%2≠c%2) (b7:H.card=4) (hx:x%2=1) (hy:y%2=0)
  (h: ∀z∈Z,I (insert z H) (-2) x∨I (insert z H) 4 y):
  (∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z))∨y=H.sum id:=by
 by_cases hyH:y=H.sum id
 ·exact Or.inr hyH
 ·left
  intro z hz
  rcases qg hH (hZ z hz) b7 hx hy (h z hz) with h1| h1
  ·exact h1
  ·exact absurd h1 hyH
lemma vL {H Z T D:Finset ℤ} {κ:ℤ} (b7:H.card=4) (hZ7:7≤Z.card)
  (h: ∀t∈T,∀d∈D,(∀z∈Z,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨
   κ-t+d=H.sum id):
  T.card+D.card≤18∨T.card=0∨D.card=0:=by
 classical
 set P:=((T×ˢ D).image (λ q↦ q.1+q.2)).filter
  (λ x↦ ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)) with hP
 have hPc:P.card≤15:=qJ b7 hZ7 (λ x hx↦ (Qb.mp hx).2)
 have:=yz (T:=T) (D:=D) (P:=P) (S:={0}) (δ:=κ-H.sum id)
  (λ   t ht d hd↦ by
   rcases h t ht d hd with h1| h1
   ·left
    exact Qb.mpr ⟨Qd.mpr ⟨(t,d),Z6.mpr ⟨ht,hd⟩,rfl⟩,h1⟩
   ·right;rw [mem_singleton];linarith)
 rw [Q8] at this
 omega
lemma yK {T D P:Finset ℤ} (h: ∀t∈T,∀d∈D,t+d∈P):
  T.card+D.card≤P.card+1∨T.card=0∨D.card=0:=by
 have:=yz (T:=T) (D:=D) (P:=P) (S:= ∅) (δ:=0)
  (λ t ht d hd↦ Or.inl (h t ht d hd))
 rw [QE] at this
 omega
lemma xU {Y Z T D:Finset ℤ} {c κ:ℤ} (hY: ∀y∈Y,y%2=c%2)
  (hZ: ∀z∈Z,z%2≠c%2) (fY:Free 5 Y) (tk:6≤Y.card) (hZ5:5≤Z.card)
  (fq:Y.card=6→6≤Z.card)
  (h: ∀t∈T,∀d∈D,∀H⊆Y,H.card=4→L H→
   (∀z∈Z,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨κ-t+d=H.sum id):
  T.card+D.card≤15∨T.card=0∨D.card=0:=by
 classical
 set P:=((T×ˢ D).image (λ q↦ q.1+q.2)).filter
  (λ x↦ ∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)) with hP
 have hPc:P.card≤14:=qK hY hZ fY tk hZ5 fq (λ x hx↦ (Qb.mp hx).2)
 have:=yK (T:=T) (D:=D) (P:=P) (λ t ht d hd↦ by
  refine Qb.mpr ⟨Qd.mpr ⟨(t,d),Z6.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine ⟨κ-t+d,λ H hH b7 c5 c6 z hz↦ ?_⟩
  rcases h t ht d hd H hH b7 c5 with h1| h1
  ·exact h1 z hz
  ·exact absurd h1.symm c6)
 omega
lemma xZ {T D I0 I1:Finset ℤ} {e0:ℤ} {k0 k1 o0 o1:ℕ} (hI0:I0.card≤k0)
  (hI1:I1.card≤k1)
  (pg: ∀t∈T,(t-e0)%2=0→ ∀d∈D,(t+d)%2=0→t+d∈I0)
  (gl: ∀t∈T,(t-e0)%2=1→ ∀d∈D,(t+d)%2=0→t+d∈I1)
  (ow: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=0)→T'.card+D.card≤o0∨T'.card=0)
  (el: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→T'.card+D.card≤o1∨T'.card=0)
  (hD:0<D.card) (bo:D.card≤8):
  T.card+D.card≤k0+k1+2∨T.card+D.card≤k0+8∨T.card+D.card≤k1+8∨
   T.card+2*D.card≤o0+k1+1∨T.card+2*D.card≤o1+k0+1∨
   T.card+D.card≤o0∨T.card+D.card≤o1:=by
 set T0:=T.filter (λ t↦ t%2=0) with hT0
 set T1:=T.filter (λ t↦ ¬t%2=0) with fs
 set D0:=D.filter (λ d↦ d%2=0) with u8
 set D1:=D.filter (λ d↦ ¬d%2=0) with hD1
 have sT:T0.card+T1.card=T.card:=Ql _
 have sD:D0.card+D1.card=D.card:=Ql _
 have mT0: ∀t∈T0,t∈T∧t%2=0:=fun t ht=>Qb.mp ht
 have mT1: ∀t∈T1,t∈T∧t%2=1:=fun t ht=>by
  obtain ⟨h1,h2⟩:=Qb.mp ht;exact ⟨h1,by omega⟩
 have mD0: ∀d∈D0,d∈D∧d%2=0:=fun d hd=>Qb.mp hd
 have mD1: ∀d∈D1,d∈D∧d%2=1:=fun d hd=>by
  obtain ⟨h1,h2⟩:=Qb.mp hd;exact ⟨h1,by omega⟩
 have all0:D1.card=0→ ∀d∈D,d%2=0%2:=fun h0 d hd=>by
  by_contra c6
  have hm:d∈D1:=Qb.mpr ⟨hd,by omega⟩
  rw [QD] at h0
  rw [h0] at hm
  simp at hm
 have all1:D0.card=0→ ∀d∈D,d%2=1%2:=fun h0 d hd=>by
  by_contra c6
  have hm:d∈D0:=Qb.mpr ⟨hd,by omega⟩
  rw [QD] at h0
  rw [h0] at hm
  simp at hm
 rcases Qr e0 with he| he
 ·
  have g00:T0.card+D0.card≤I0.card+1∨T0.card=0∨D0.card=0:=
   yK (λ t ht d hd↦ pg t (mT0 t ht).1 (by have:=(mT0 t ht).2;omega) d
    (mD0 d hd).1 (by have:=(mT0 t ht).2;have:=(mD0 d hd).2;omega))
  have g11:T1.card+D1.card≤I1.card+1∨T1.card=0∨D1.card=0:=
   yK (λ t ht d hd↦ gl t (mT1 t ht).1 (by have:=(mT1 t ht).2;omega) d
    (mD1 d hd).1 (by have:=(mT1 t ht).2;have:=(mD1 d hd).2;omega))
  have q1:D1.card=0→T1.card+D.card≤o1∨T1.card=0:=fun h0=>
   el  0 (all0 h0) T1 (Qi _ _) (λ t ht↦ by
    have:=(mT1 t ht).2;omega)
  have q0:D0.card=0→T0.card+D.card≤o0∨T0.card=0:=fun h0=>
   ow  1 (all1 h0) T0 (Qi _ _) (λ t ht↦ by
    have:=(mT0 t ht).2;omega)
  omega
 ·
  have g00:T0.card+D0.card≤I1.card+1∨T0.card=0∨D0.card=0:=
   yK (λ t ht d hd↦ gl t (mT0 t ht).1 (by have:=(mT0 t ht).2;omega) d
    (mD0 d hd).1 (by have:=(mT0 t ht).2;have:=(mD0 d hd).2;omega))
  have g11:T1.card+D1.card≤I0.card+1∨T1.card=0∨D1.card=0:=
   yK (λ t ht d hd↦ pg t (mT1 t ht).1 (by have:=(mT1 t ht).2;omega) d
    (mD1 d hd).1 (by have:=(mT1 t ht).2;have:=(mD1 d hd).2;omega))
  have q1:D1.card=0→T1.card+D.card≤o0∨T1.card=0:=fun h0=>
   ow  0 (all0 h0) T1 (Qi _ _) (λ t ht↦ by
    have:=(mT1 t ht).2;omega)
  have q0:D0.card=0→T0.card+D.card≤o1∨T0.card=0:=fun h0=>
   el  1 (all1 h0) T0 (Qi _ _) (λ t ht↦ by
    have:=(mT0 t ht).2;omega)
  omega
theorem vf {A B T D:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fAB:Free 6 (A∪B)) (fA:Free 5 A) (fB:Free 5 B) (g6:B.card≤A.card)
  (b6:12≤A.card+B.card) (ty:5≤D.card) (bo:D.card≤8)
  (a72:A.card+B.card=12→D.card=6∨D.card=8) {κ e0:ℤ} (hκ:κ%2=1)
  (hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d)∨G.sum id=t-e0):
  T.card+D.card+A.card+B.card≤32:=by
 classical
 have cA:=z8 fA
 have dt:Disjoint A B:=Qa.mpr λ x hx m8↦ by
  have:=eA x hx;have:=oB x m8;omega
 have c13:A.card+B.card≤13:=by
  have:=zu fAB;rwa [Qk dt] at this
 have i6: ∀H⊆A,∀h∈H,h%2=0%2:=fun H hH h hh=>by
  have:=eA h (hH hh);omega
 have p5: ∀H⊆B,∀h∈H,h%2=1%2:=fun H hH h hh=>by
  have:=oB h (hH hh);omega
 have treeA: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   insert b H⊆A∪B∧(insert b H).card=5∧L (insert b H)∧b∉H:=by
  intro H hH b7 c5 b hb
  obtain ⟨u7,f7⟩:=zc (a:=b) (i6 H hH) (by have:=oB b hb;omega) c5
  exact ⟨Qe (Qh _ hb) (hH.trans Qx),
   by rw [card_insert_of_notMem u7,b7],f7,u7⟩
 have treeB: ∀H⊆B,H.card=4→L H→ ∀a∈A,
   insert a H⊆A∪B∧(insert a H).card=5∧L (insert a H)∧a∉H:=by
  intro H hH b7 c5 a ha
  obtain ⟨ay,f7⟩:=zc (a:=a) (p5 H hH) (by have:=eA a ha;omega) c5
  exact ⟨Qe (Qj _ ha) (hH.trans Q6),
   by rw [card_insert_of_notMem ay,b7],f7,ay⟩
 set I0:=((T×ˢ D).image (λ q↦ q.1+q.2)).filter
  (λ z↦ ∀H⊆A,H.card=4→L H→I H (-2) z) with d35
 have pg: ∀t∈T,(t-e0)%2=0→ ∀d∈D,(t+d)%2=0→t+d∈I0:=by
  intro t ht hq d hd hx
  refine Qb.mpr ⟨Qd.mpr ⟨(t,d),Z6.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine qP eA oB (by omega) hx (y:=κ-t+d) (by omega) (λ H hH b7 c5 b hb↦ ?_)
  obtain ⟨hs,hc,eq,u7⟩:=treeA H hH b7 c5 b hb
  rcases hT t ht d hd _ hs hc eq with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·exfalso
   rw [Qm u7,id_eq] at h1
   have uj:b+H.sum id=t-e0:=h1
   have:=yf (i6 H hH) b7
   have:=oB b hb
   omega
 have a67:=(vy fA (by omega) (Z:=I0) (λ z hz↦ (Qb.mp hz).2)).2 (by omega)
 set I1:=((T×ˢ D).image (λ q↦ q.1+q.2)).filter
  (λ z↦ ∀H⊆B,H.card=4→L H→I H (-2) z) with d33
 have gl: ∀t∈T,(t-e0)%2=1→ ∀d∈D,(t+d)%2=0→t+d∈I1:=by
  intro t ht _ d hd hx
  refine Qb.mpr ⟨Qd.mpr ⟨(t,d),Z6.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine kp eA oB (by omega) hx (y:=κ-t+d) (by omega) (σ:=t-e0)
   (λ H hH b7 c5 a ha↦ ?_)
  obtain ⟨hs,hc,eq,-⟩:=treeB H hH b7 c5 a ha
  exact hT t ht d hd _ hs hc eq
 have a66:=vy fB (by omega) (Z:=I1) (λ z hz↦ (Qb.mp hz).2)
 have f8: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀t∈T,(t+p)%2=1→ ∀d∈D,
   (t+d)%2=1∧(κ-t+d)%2=0:=fun p hp t _ htp d hd=>by
  have:=hp d hd;omega
 have ow: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=0)→T'.card+D.card≤15∨T'.card=0:=by
  intro p hp T' p8 ca
  have factA: ∀t∈T',∀d∈D,∀H⊆A,H.card=4→L H→
    (∀z∈B,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨
     κ-t+d=H.sum id:=by
   intro t ht d hd H hH b7 c5
   obtain ⟨x1,x2⟩:=f8 p hp t (p8 ht) (ca t ht).1 d hd
   refine xI (i6 H hH) (λ z hz↦ by have:=oB z hz;omega) b7 x1 x2
    (λ b hb↦ ?_)
   obtain ⟨hs,hc,eq,u7⟩:=treeA H hH b7 c5 b hb
   rcases hT t (p8 ht) d hd _ hs hc eq with h1| h1| h1
   ·exact Or.inl h1
   ·exact Or.inr h1
   ·exfalso
    rw [Qm u7,id_eq] at h1
    have uj:b+H.sum id=t-e0:=h1
    have:=yf (i6 H hH) b7
    have:=oB b hb
    have:=(ca t ht).2
    omega
  rcases xU (c:=0) (λ y hy↦ by have:=eA y hy;omega)
    (λ z hz↦ by have:=oB z hz;omega) fA (by omega) (by omega) (λ _↦ by omega)
    factA with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·omega
 have factB: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→ ∀t∈T',∀d∈D,∀H⊆B,
    H.card=4→L H→(∀z∈A,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨
     κ-t+d=H.sum id:=by
  intro p hp T' p8 ca t ht d hd H hH b7 c5
  obtain ⟨x1,x2⟩:=f8 p hp t (p8 ht) (ca t ht).1 d hd
  refine xI (p5 H hH) (λ z hz↦ by have:=eA z hz;omega) b7 x1 x2
   (λ a ha↦ ?_)
  obtain ⟨hs,hc,eq,ay⟩:=treeB H hH b7 c5 a ha
  rcases hT t (p8 ht) d hd _ hs hc eq with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·exfalso
   rw [Qm ay,id_eq] at h1
   have uj:a+H.sum id=t-e0:=h1
   have:=yf (p5 H hH) b7
   have:=eA a ha
   have:=(ca t ht).2
   omega
 have u8:0<D.card:=by omega
 rcases (show 6≤B.card∨B.card=5 by omega) with hB6| nl
 ·
  have el: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
    (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→
     T'.card+D.card≤15∨T'.card=0:=by
   intro p hp T' p8 ca
   rcases xU (c:=1) (λ y hy↦ by have:=oB y hy;omega)
     (λ z hz↦ by have:=eA z hz;omega) fB hB6 (by omega) (λ _↦ by omega)
     (factB p hp T' p8 ca) with h1| h1| h1
   ·exact Or.inl h1
   ·exact Or.inr h1
   ·omega
  have:=xZ a67 (a66.2 hB6) pg gl ow el u8 bo
  rcases (show A.card+B.card=12∨A.card+B.card=13 by omega) with hX| hX
  ·have:=a72 hX;omega
  ·omega
 ·
  obtain ⟨H,hH,b7,c5⟩:=zn (by omega:5≤B.card)
  have el: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
    (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→
     T'.card+D.card≤18∨T'.card=0:=by
   intro p hp T' p8 ca
   rcases vL b7 (by omega)
     (λ t ht d hd↦ factB p hp T' p8 ca t ht d hd H hH b7 c5) with h1| h1| h1
   ·exact Or.inl h1
   ·exact Or.inr h1
   ·omega
  have:=xZ a67 a66.1 pg gl ow el u8 bo
  have:=a72 (by omega)
  omega
theorem vg {A B T D:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fA:Free 5 A) (g6:B.card≤A.card)
  (b6:12≤A.card+B.card) (hD7:7≤D.card) (bo:D.card≤8) {κ:ℤ} (hκ:κ%2=1)
  (hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d)):
  T.card+D.card≤17:=by
 classical
 have cA:=z8 fA
 have i6: ∀H⊆A,∀h∈H,h%2=0%2:=fun H hH h hh=>by
  have:=eA h (hH hh);omega
 have treeA: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   insert b H⊆A∪B∧(insert b H).card=5∧L (insert b H)∧b∉H:=by
  intro H hH b7 c5 b hb
  obtain ⟨u7,f7⟩:=zc (a:=b) (i6 H hH) (by have:=oB b hb;omega) c5
  exact ⟨Qe (Qh _ hb) (hH.trans Qx),
   by rw [card_insert_of_notMem u7,b7],f7,u7⟩
 set Ie:=((T×ˢ D).image (λ q↦ q.1+q.2)).filter
  (λ z↦ ∀H⊆A,H.card=4→L H→I H (-2) z) with d32
 have he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Ie:=by
  intro t ht d hd hx
  refine Qb.mpr ⟨Qd.mpr ⟨(t,d),Z6.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine qP eA oB (by omega) hx (y:=κ-t+d) (by omega) (λ H hH b7 c5 b hb↦ ?_)
  obtain ⟨hs,hc,eq,-⟩:=treeA H hH b7 c5 b hb
  exact hT t ht d hd _ hs hc eq
 have hIc:=(vy fA (by omega) (Z:=Ie) (λ z hz↦ (Qb.mp hz).2)).2 (by omega)
 have ho: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,(∀t∈T',(t+p)%2=1)→
   T'.card+D.card≤15∨T'.card=0:=by
  intro p hp T' p8 ca
  have factAll: ∀t∈T',∀d∈D,∀H⊆A,H.card=4→L H→
    (∀z∈B,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨κ-t+d=H.sum id:=by
   intro t ht d hd H hH b7 c5
   have hx:(t+d)%2=1:=by have:=ca t ht;have:=hp d hd;omega
   refine xI (i6 H hH) (λ z hz↦ by have:=oB z hz;omega) b7 hx
    (by omega) (λ b hb↦ ?_)
   obtain ⟨hs,hc,eq,-⟩:=treeA H hH b7 c5 b hb
   exact hT t (p8 ht) d hd _ hs hc eq
  rcases xU (c:=0) (λ y hy↦ by have:=eA y hy;omega)
    (λ z hz↦ by have:=oB z hz;omega) fA (by omega) (by omega) (λ _↦ by omega)
    factAll with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·omega
 have:=xZ (e0:=0) hIc hIc (λ t ht _ d hd hx↦ he t ht d hd hx)
  (λ t ht _ d hd hx↦ he t ht d hd hx)
  (λ p hp T' p8 h↦ ho p hp T' p8 λ t ht↦ (h t ht).1)
  (λ p hp T' p8 h↦ ho p hp T' p8 λ t ht↦ (h t ht).1) (by omega) bo
 omega
lemma wB {X U A B:Finset ℤ} {r s u0:ℤ} (hs:0<s)
  (s5:X=(A∪B).image (zX r s)) (eA: ∀z∈A,z%2=0) (oB: ∀z∈B,z%2=1)
  (ab:A.Nonempty) (p9:B.Nonempty) (j9:u0∈U)
  (ak: ∀s:ℤ,0<s→ ∀x∈X,∀y∈X,s∣y-x→((y-x)/s)%2=1→
   ∀u∈U,¬s∣u-x):
  ∃κ:ℤ,κ%2=1∧(s∣2*u0-2*r→s*κ=2*u0-2*r):=by
 obtain ⟨a0,dq⟩:=ab
 obtain ⟨b0,j5⟩:=p9
 have n8:zX r s a0∈X:=by rw [s5];exact Q3 _ (Qj _ dq)
 have s6:zX r s b0∈X:=by rw [s5];exact Q3 _ (Qh _ j5)
 have hq:zX r s b0-zX r s a0=s*(b0-a0):=by simp only [zX];ring
 have gx: ¬s∣u0-zX r s a0:=by
  refine ak s hs _ n8 _ s6 ⟨b0-a0,hq⟩ ?_ u0 j9
  rw [hq,Q5 _ hs.ne']
  have:=eA a0 dq;have:=oB b0 j5;omega
 by_cases hk:s∣2*u0-2*r
 ·obtain ⟨m,hm⟩:=hk
  refine ⟨m, ?_,λ _↦ hm.symm⟩
  by_contra bh
  apply gx
  refine ⟨m/2-a0, ?_⟩
  have ox:m=2*(m/2):=by omega
  rw [ox] at hm
  have h2:2*(u0-zX r s a0)=2*(s*(m/2-a0)):=by
   simp only [zX];linear_combination hm
  exact mul_left_cancel₀ (by norm_num:(2:ℤ)≠0) h2
 ·exact ⟨1,by norm_num,λ h↦ absurd h hk⟩
theorem qy {X P U:Finset ℤ} (hX:Free 6 X) (b6:12≤X.card) (hU5:5≤U.card)
  (hU8:U.card≤8) (rx:X.card=12→U.card=6∨U.card=8)
  (ak: ∀s:ℤ,0<s→ ∀x∈X,∀y∈X,s∣y-x→((y-x)/s)%2=1→
   ∀u∈U,¬s∣u-x)
  (hP: ∀p∈P,∀u∈U,∀G⊆X,G.card=5→L G→
   I G 5 p∨I G 4 (u-p)∨I G (-2) (p+u)):
  P.card+U.card+X.card≤32:=by
 have c13:=zu hX
 rcases P.eq_empty_or_nonempty with hPe| ⟨p0,ot⟩
 ·rw [hPe,QE];omega
 obtain ⟨A,B,r,s,hs,eA,oB,ab,p9,g6,f6,s5,d8⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=d8 5 hX
 have i4:s≠0:=hs.ne'
 have opt3: ∀G⊆X,G.card=5→L G→ ∀v,I G (-2) v→s∣v+2*r:=by
  intro G hG d9 f7 v hv
  obtain ⟨G',-,rfl⟩:=zt (s5▸hG)
  obtain ⟨z,hz,-⟩:=(z9 i4).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have bk: ∀p∈P,∀u∈U,s∣p+u+2*r:=by
  intro p hp u hu
  by_contra hn
  refine qO hX b6 (v:=u-p) (σ:=p) (λ G hG d9 f7↦ ?_)
  rcases hP p hp u hu G hG d9 f7 with h| h| h
  ·right
   have h5:((G.card:ℤ))=5:=by rw [d9];norm_num
   exact (zZ (G:=G) (by rw [h5];exact h)).symm
  ·exact Or.inl h
  ·exact absurd (opt3 G hG d9 f7 _ h) hn
 obtain ⟨u0,j9⟩:U.Nonempty:=Q0.mp (by omega)
 have fh: ∀u∈U,s∣u-u0:=by
  intro u hu
  have:=QH (bk p0 ot u hu) (bk p0 ot u0 j9)
  rwa [show p0+u+2*r-(p0+u0+2*r)=u-u0 by ring] at this
 have g5: ∀x:ℤ,s∣x→s*(x/s)=x:=fun x hx=>Qv hx
 set T:=P.image (λ p↦ (p+u0+2*r)/s) with nz
 set D:=U.image (λ u↦ (u-u0)/s) with tv
 have jr:T.card=P.card:=by
  refine card_image_of_injOn (λ p hp p' cu he↦ ?_)
  have h1:=g5 _ (bk p hp u0 j9)
  have h2:=g5 _ (bk p' cu u0 j9)
  rw [he] at h1
  linarith
 have g9:D.card=U.card:=by
  refine card_image_of_injOn (λ u hu u' m9 he↦ ?_)
  have h1:=g5 _ (fh u hu)
  have h2:=g5 _ (fh u' m9)
  rw [he] at h1
  linarith
 obtain ⟨κ,hκ,uk⟩:=wB hs s5 eA oB ab p9 j9 ak
 have hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d)∨G.sum id=t-(u0+7*r)/s:=by
  intro t ht d hd G' ts oe sa
  obtain ⟨p,hp,rfl⟩:=Qd.mp ht
  obtain ⟨u,hu,rfl⟩:=Qd.mp hd
  have jx:G'.image (zX r s)⊆X:=by rw [s5];exact Qt ts
  have d9:(G'.image (zX r s)).card=5:=by rw [z4 i4,oe]
  have f7:L (G'.image (zX r s)):=(zd i4).mpr sa
  have i3:=g5 _ (bk p hp u0 j9)
  have a7:=g5 _ (fh u hu)
  rcases hP p hp u hu _ jx d9 f7 with h| h| h
  ·
   have h5:(((G'.image (zX r s)).card:ℤ))=5:=by rw [d9];norm_num
   have hp5:=zZ (G:=G'.image (zX r s)) (by rw [h5];exact h)
   rw [zk i4,oe] at hp5
   push_cast at hp5
   have he:s∣u0+7*r:=
    ⟨(p+u0+2*r)/s-G'.sum id,by rw [mul_sub,i3];linarith⟩
   have a5:=g5 _ he
   right;right
   apply mul_left_cancel₀ i4
   rw [mul_sub,i3,a5]
   linarith
  ·
   obtain ⟨y,hy,hf⟩:=(z9 i4).mp h
   have hk:s∣2*u0-2*r:=
    ⟨y+(p+u0+2*r)/s-(u-u0)/s,by rw [mul_sub,mul_add,i3,a7];linarith⟩
   have ji:=uk hk
   right;left
   have:y=κ-(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ i4 (by rw [mul_add,mul_sub,ji,i3,a7];linarith)
   rwa [this] at hf
  ·
   obtain ⟨z,hz,hf⟩:=(z9 i4).mp h
   left
   have:z=(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ i4 (by rw [mul_add,i3,a7];linarith)
   rwa [this] at hf
 have fAB:Free 6 (A∪B):=(yi i4).mp (s5▸hX)
 have:=vf eA oB fAB fA fB g6 (by omega) (by omega) (by omega)
  (λ h↦ by rw [g9];exact rx (by omega)) hκ hT
 omega
theorem q9 {X P U:Finset ℤ} (hX:Free 6 X) (b6:12≤X.card) (hU7:7≤U.card)
  (hU8:U.card≤8)
  (ak: ∀s:ℤ,0<s→ ∀x∈X,∀y∈X,s∣y-x→((y-x)/s)%2=1→
   ∀u∈U,¬s∣u-x)
  (hP: ∀p∈P,∀u∈U,∀G⊆X,G.card=5→L G→
   I G 4 (u-p)∨I G (-2) (p+u)):P.card+U.card≤17:=by
 rcases P.eq_empty_or_nonempty with hPe| ⟨p0,ot⟩
 ·rw [hPe,QE];omega
 obtain ⟨A,B,r,s,hs,eA,oB,ab,p9,g6,f6,s5,d8⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,-⟩:=d8 5 hX
 have i4:s≠0:=hs.ne'
 have opt3: ∀G⊆X,G.card=5→L G→ ∀v,I G (-2) v→s∣v+2*r:=by
  intro G hG d9 f7 v hv
  obtain ⟨G',-,rfl⟩:=zt (s5▸hG)
  obtain ⟨z,hz,-⟩:=(z9 i4).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have bk: ∀p∈P,∀u∈U,s∣p+u+2*r:=by
  intro p hp u hu
  by_contra hn
  refine qO hX b6 (v:=u-p) (σ:=0) (λ G hG d9 f7↦ ?_)
  rcases hP p hp u hu G hG d9 f7 with h| h
  ·exact Or.inl h
  ·exact absurd (opt3 G hG d9 f7 _ h) hn
 obtain ⟨u0,j9⟩:U.Nonempty:=Q0.mp (by omega)
 have fh: ∀u∈U,s∣u-u0:=by
  intro u hu
  have:=QH (bk p0 ot u hu) (bk p0 ot u0 j9)
  rwa [show p0+u+2*r-(p0+u0+2*r)=u-u0 by ring] at this
 have g5: ∀x:ℤ,s∣x→s*(x/s)=x:=fun x hx=>Qv hx
 set T:=P.image (λ p↦ (p+u0+2*r)/s) with nz
 set D:=U.image (λ u↦ (u-u0)/s) with tv
 have jr:T.card=P.card:=by
  refine card_image_of_injOn (λ p hp p' cu he↦ ?_)
  have h1:=g5 _ (bk p hp u0 j9)
  have h2:=g5 _ (bk p' cu u0 j9)
  rw [he] at h1
  linarith
 have g9:D.card=U.card:=by
  refine card_image_of_injOn (λ u hu u' m9 he↦ ?_)
  have h1:=g5 _ (fh u hu)
  have h2:=g5 _ (fh u' m9)
  rw [he] at h1
  linarith
 obtain ⟨κ,hκ,uk⟩:=wB hs s5 eA oB ab p9 j9 ak
 have hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d):=by
  intro t ht d hd G' ts oe sa
  obtain ⟨p,hp,rfl⟩:=Qd.mp ht
  obtain ⟨u,hu,rfl⟩:=Qd.mp hd
  have jx:G'.image (zX r s)⊆X:=by rw [s5];exact Qt ts
  have d9:(G'.image (zX r s)).card=5:=by rw [z4 i4,oe]
  have f7:L (G'.image (zX r s)):=(zd i4).mpr sa
  have i3:=g5 _ (bk p hp u0 j9)
  have a7:=g5 _ (fh u hu)
  rcases hP p hp u hu _ jx d9 f7 with h| h
  ·
   obtain ⟨y,hy,hf⟩:=(z9 i4).mp h
   have hk:s∣2*u0-2*r:=
    ⟨y+(p+u0+2*r)/s-(u-u0)/s,by rw [mul_sub,mul_add,i3,a7];linarith⟩
   have ji:=uk hk
   right
   have:y=κ-(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ i4 (by rw [mul_add,mul_sub,ji,i3,a7];linarith)
   rwa [this] at hf
  ·
   obtain ⟨z,hz,hf⟩:=(z9 i4).mp h
   left
   have:z=(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ i4 (by rw [mul_add,i3,a7];linarith)
   rwa [this] at hf
 have:=vg eA oB fA g6 (by omega) (by omega) (by omega) hκ hT
 omega
theorem kO {X P:Finset ℤ} (hX:Free 7 X) (h20:20≤X.card)
  (hP: ∀q∈P,∀D⊆X,D.card=6→L D→I D (-3) q):P.card+X.card≤32:=by
 obtain ⟨Y0,Y1,r,s,hs,e0,o1,b02,b01,g6,f6,tl,d8⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨f0,f1⟩:=d8 6 hX
 have c0:=zu f0
 have c1:=zu f1
 have i4:s≠0:=hs.ne'
 obtain ⟨D0,u8,c27,sd⟩:=yU (by omega:14≤X.card)
 have jh: ∀q∈P,s∣q+3*r:=by
  intro q hq
  obtain ⟨D0',-,rfl⟩:=zt (tl▸u8)
  obtain ⟨w,hw,-⟩:=(z9 i4).mp (hP q hq _ u8 c27 sd)
  exact ⟨w,by rw [hw];ring⟩
 have key: ∀q∈P,∀D⊆Y0∪Y1,D.card=6→L D→I D (-3) ((q+3*r)/s):=by
  intro q hq D hD g9 r8
  have ij:D.image (zX r s)⊆X:=by rw [tl];exact Qt hD
  obtain ⟨w,hw,hf⟩:=(z9 i4).mp
   (hP q hq _ ij (by rw [z4 i4,g9]) ((zd i4).mpr r8))
  have h1:=Qv (jh q hq)
  have:w=(q+3*r)/s:=mul_left_cancel₀ i4 (by linarith)
  rwa [←this]
 set W:=P.image (λ q↦ (q+3*r)/s) with b05
 have gm:W.card=P.card:=by
  refine card_image_of_injOn (λ q hq q' af he↦ ?_)
  have h1:=Qv (jh q hq)
  have h2:=Qv (jh q' af)
  rw [he] at h1
  linarith
 have hW: ∀w∈W,∀D⊆Y0∪Y1,D.card=6→L D→I D (-3) w:=by
  intro w hw
  obtain ⟨q,hq,rfl⟩:=Qd.mp hw
  exact key q hq
 have io: ∀G⊆Y0,∀x∈G,x%2=0%2:=fun G hG x hx=>by
  have:=e0 x (hG hx);omega
 have nq: ∀G⊆Y1,∀x∈G,x%2=1%2:=fun G hG x hx=>by
  have:=o1 x (hG hx);omega
 have tree0: ∀w∈W,∀G⊆Y0,G.card=5→L G→ ∀y∈Y1,
   I G (-3) w∨I G (-4) (w-y)∨I G (-2) (w+y):=by
  intro w hw G hG d9 f7 y hy
  obtain ⟨oi,r8⟩:=zc (a:=y) (io G hG) (by have:=o1 y hy;omega) f7
  rcases (z7 oi).mp (hW w hw (insert y G)
   (Qe (Qh _ hy) (hG.trans Qx))
   (by rw [card_insert_of_notMem oi,d9]) r8) with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have tree1: ∀w∈W,∀G⊆Y1,G.card=5→L G→ ∀y∈Y0,
   I G (-3) w∨I G (-4) (w-y)∨I G (-2) (w+y):=by
  intro w hw G hG d9 f7 y hy
  obtain ⟨oi,r8⟩:=zc (a:=y) (nq G hG) (by have:=e0 y hy;omega) f7
  rcases (z7 oi).mp (hW w hw (insert y G)
   (Qe (Qj _ hy) (hG.trans Q6))
   (by rw [card_insert_of_notMem oi,d9]) r8) with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have hWe: ∀w∈W.filter (λ w↦ w%2=0),∀G⊆Y0,G.card=5→L G→
   I G (-3) w:=by
  intro w hw G hG d9 f7
  obtain ⟨op,dz⟩:=Qb.mp hw
  obtain ⟨y,hy⟩:=b01
  rcases tree0 w op G hG d9 f7 y hy with h| h| h
  ·exact h
  ·have:=z5 (io G hG) h;have:=o1 y hy;omega
  ·have:=z5 (io G hG) h;have:=o1 y hy;omega
 have c11: ∀w∈W.filter (λ w↦ ¬w%2=0),∀G⊆Y1,G.card=5→L G→
   I G (-3) w:=by
  intro w hw G hG d9 f7
  obtain ⟨op,ix⟩:=Qb.mp hw
  obtain ⟨y,hy⟩:=b02
  rcases tree1 w op G hG d9 f7 y hy with h| h| h
  ·exact h
  ·have:=z5 (nq G hG) h;have:=e0 y hy;omega
  ·have:=z5 (nq G hG) h;have:=e0 y hy;omega
 have c12: ∀w∈W.filter (λ w↦ ¬w%2=0),∀y∈Y1,∀G⊆Y0,G.card=5→L G→
   I G 4 (y-w)∨I G (-2) (w+y):=by
  intro w hw y hy G hG d9 f7
  obtain ⟨op,ix⟩:=Qb.mp hw
  rcases tree0 w op G hG d9 f7 y hy with h| h| h
  ·have:=z5 (io G hG) h;omega
  ·left
   have h':=yd h
   rwa [show-(-4:ℤ)=4 by norm_num,show-(w-y)=y-w by ring] at h'
  ·right;exact h
 have ak: ∀s':ℤ,0<s'→ ∀x∈Y0,∀y∈Y0,s'∣y-x→((y-x)/s')%2=1→
   ∀u∈Y1,¬s'∣u-x:=by
  intro s' jg x hx y hy f8 n9 u hu fg
  obtain ⟨m,hm⟩:=f8
  rw [hm,Q5 _ jg.ne'] at n9
  have bh:(s'*m)%2=0:=by rw [←hm];have:=e0 x hx;have:=e0 y hy;omega
  have fi:s'%2=0:=by rw [Z5,n9] at bh;omega
  obtain ⟨k,hk⟩:=fg
  have hk2:(s'*k)%2=0:=by rw [Z5,fi];simp
  rw [←hk] at hk2
  have:=e0 x hx;have:=o1 u hu;omega
 have u6:=Ql (s:=W) (λ w↦ w%2=0)
 have te:=wl f0 (by omega:9≤Y0.card) hWe
 rw [←gm]
 rcases (show 9≤Y1.card∨Y1.card≤8 by omega) with h9| h8
 ·have tw:=wl f1 h9 c11
  have:=te.1
  have:=tw.1
  omega
 ·have tb:=q9 f0 (by omega:12≤Y0.card) (by omega:7≤Y1.card) h8 ak c12
  have:=te.2 (by omega)
  omega
lemma wQ {s m:ℤ} (hm:m%2=1) (h:16∣s*m):16∣s:=by
 have h1:s%16*(m%16)%16=0:=by rw [←Z5];exact Int.emod_eq_zero_of_dvd h
 obtain ⟨a,ha⟩: ∃a,a=s%16:=⟨_,rfl⟩
 obtain ⟨b,hb⟩: ∃b,b=m%16:=⟨_,rfl⟩
 rw [←ha,←hb] at h1
 have dq:0≤a:=by omega
 have bj:a<16:=by omega
 have j5:0≤b:=by omega
 have s9:b<16:=by omega
 have mq:b%2=1:=by omega
 have a9:a=0:=by
  interval_cases a<;>interval_cases b<;>omega
 exact Int.dvd_of_emod_eq_zero (by omega)
theorem yA {W:Finset ℤ}
  (d8: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ))
  {a b c d:ℤ} (ha:a%2=1) (hb:b%16=(5*a)%16) (hc:c%16=(a+8)%16)
  (hd:d%16=(13*a)%16):
  (0<(W.filter (λ w↦ w%16=c%16)).card→
    (W.filter (λ w↦ w%16=a%16)).card≤13)∧
  (6≤(W.filter (λ w↦ w%16=c%16)).card→
    9≤(W.filter (λ w↦ w%16=a%16)).card→
    (W.filter (λ w↦ w%16=d%16)).card+
     (W.filter (λ w↦ w%16=a%16)).card≤16)∧
  (6≤(W.filter (λ w↦ w%16=c%16)).card→
    11≤(W.filter (λ w↦ w%16=a%16)).card→
    (W.filter (λ w↦ w%16=d%16)).card+
     (W.filter (λ w↦ w%16=a%16)).card≤15)∧
  (0<(W.filter (λ w↦ w%16=c%16)).card→
    (W.filter (λ w↦ w%16=c%16)).card≤5→
    10≤(W.filter (λ w↦ w%16=a%16)).card→
    (W.filter (λ w↦ w%16=d%16)).card+
     (W.filter (λ w↦ w%16=a%16)).card+
     (W.filter (λ w↦ w%16=c%16)).card≤24)∧
  (5≤(W.filter (λ w↦ w%16=c%16)).card→
    (W.filter (λ w↦ w%16=c%16)).card≤8→
    12≤(W.filter (λ w↦ w%16=a%16)).card→
    ((W.filter (λ w↦ w%16=a%16)).card=12→
     (W.filter (λ w↦ w%16=c%16)).card=6∨
      (W.filter (λ w↦ w%16=c%16)).card=8)→
    (W.filter (λ w↦ w%16=a%16)).card+(W.filter (λ w↦ w%16=b%16)).card+
     (W.filter (λ w↦ w%16=c%16)).card≤32)∧
  (14≤(W.filter (λ w↦ w%16=a%16)).card→
    (W.filter (λ w↦ w%16=b%16)).card≤6)∧
  (16≤(W.filter (λ w↦ w%16=a%16)).card→
    (W.filter (λ w↦ w%16=b%16)).card=0)∧
  (20≤(W.filter (λ w↦ w%16=a%16)).card→
    (W.filter (λ w↦ w%16=d%16)).card+
     (W.filter (λ w↦ w%16=a%16)).card≤32):=by
 set A:=W.filter (λ w↦ w%16=a%16) with d71
 set B:=W.filter (λ w↦ w%16=b%16) with d70
 set C:=W.filter (λ w↦ w%16=c%16) with d69
 set D:=W.filter (λ w↦ w%16=d%16) with tv
 have mA: ∀y∈A,y∈W∧y%16=a%16:=fun y hy=>Qb.mp hy
 have mB: ∀y∈B,y∈W∧y%16=b%16:=fun y hy=>Qb.mp hy
 have mC: ∀y∈C,y∈W∧y%16=c%16:=fun y hy=>Qb.mp hy
 have mD: ∀y∈D,y∈W∧y%16=d%16:=fun y hy=>Qb.mp hy
 have ue:Free 7 A:=yT (r:=a) ha (Qi _ _)
  (λ y hy↦ by have:=(mA y hy).2;omega) d8
 have es:0<C.card→Free 6 A:=by
  intro hC
  obtain ⟨u,hu⟩:=Q0.mp hC
  exact xW ha (Qi _ _) (λ y hy↦ (mA y hy).2) (mC u hu).1
   (by have:=(mC u hu).2;omega) d8
 have hOm: ∀u∈C,∀p∈D,kH A u p:=by
  intro u hu p hp G hG d9 f7
  have m9:=mC u hu
  have cu:=mD p hp
  have jw: ∀y∈G,y%16=a%16:=fun y hy=>(mA y (hG hy)).2
  have ef:u∉G:=fun h=>by have:=jw u h;omega
  have hpG:p∉insert u G:=by
   intro h
   rcases Qp.mp h with h| h
   ·omega
   ·have:=jw p h;omega
  refine cycle (c:=13*a) (by omega) (by omega) (λ y hy↦ by have:=jw y hy;omega)
   (by omega) d9 f7 ?_
  refine d8 _ ?_ (by rw [card_insert_of_notMem hpG,card_insert_of_notMem ef,d9])
  intro y hy
  rcases Qp.mp hy with rfl| hy
  ·exact cu.1
  rcases Qp.mp hy with rfl| hy
  ·exact m9.1
  ·exact (mA y (hG hy)).1
 have hBe: ∀u∈C,∀p∈B,kw A u p:=by
  intro u hu p hp G hG d9 f7
  have m9:=mC u hu
  have cu:=mB p hp
  have jw: ∀y∈G,y%16=a%16:=fun y hy=>(mA y (hG hy)).2
  have ef:u∉G:=fun h=>by have:=jw u h;omega
  have hpG:p∉insert u G:=by
   intro h
   rcases Qp.mp h with h| h
   ·omega
   ·have:=jw p h;omega
  refine qs (x:=a) ha (by omega) jw (by omega) d9 f7 ?_
  refine d8 _ ?_ (by rw [card_insert_of_notMem hpG,card_insert_of_notMem ef,d9])
  intro y hy
  rcases Qp.mp hy with rfl| hy
  ·exact cu.1
  rcases Qp.mp hy with rfl| hy
  ·exact m9.1
  ·exact (mA y (hG hy)).1
 have hCl: ∀p∈W,∀E⊆A,E.card=6→L E→
   (p%16=(5*a)%16→I E 5 p)∧(p%16=(13*a)%16→I E (-3) p):=by
  intro p hp E hE au db
  have hEr: ∀y∈E,y%16=a%16:=fun y hy=>(mA y (hE hy)).2
  by_cases hpE:p∈E
  ·have:=hEr p hpE
   constructor<;>intro h<;>omega
  refine vV ha hEr au db (d8 _ ?_ (by rw [card_insert_of_notMem hpE,au]))
  intro y hy
  rcases Qp.mp hy with rfl| hy
  ·exact hp
  ·exact (mA y (hE hy)).1
 have a98: ∀s:ℤ,0<s→ ∀x∈A,∀y∈A,s∣y-x→((y-x)/s)%2=1→
   ∀u∈C,¬s∣u-x:=by
  intro s hs x hx y hy f8 n9 u hu fg
  obtain ⟨m,hm⟩:=f8
  rw [hm,Q5 _ hs.ne'] at n9
  have nm:(16:ℤ)∣s*m:=by
   rw [←hm];have:=(mA x hx).2;have:=(mA y hy).2;omega
  obtain ⟨k,hk⟩:=wQ n9 nm
  obtain ⟨j,hj⟩:=fg
  have h0:(u-x)%16=0:=by rw [hj,hk,mul_assoc];exact Zn _ _
  have:=(mA x hx).2;have:=(mC u hu).2
  omega
 refine ⟨λ hC↦ zu (es hC),λ hC h9↦ ?_,λ hC h11↦ ?_,
  λ hC hC5 ft↦ ?_,λ hC5 hC8 b6 rx↦ ?_,λ t5↦ ?_,λ nm↦ ?_,
  λ h20↦ ?_⟩
 ·have hC0:0<C.card:=by omega
  exact (wl (es hC0) h9 (λ p hp↦ wz hC (λ u hu↦ hOm u hu p hp))).1
 ·have hC0:0<C.card:=by omega
  exact (wl (es hC0) (by omega)
   (λ p hp↦ wz hC (λ u hu↦ hOm u hu p hp))).2 h11
 ·exact kd (es hC) ft (Q0.mp hC) hC5 (λ p hp u hu↦ hOm u hu p hp)
 ·have:=qy (es (by omega)) b6 hC5 hC8 rx a98 (λ p hp u hu↦ hBe u hu p hp)
  omega
 ·obtain ⟨E,hE,au,db⟩:=yU t5
  exact xT au (λ p hp↦
   (hCl p (mB p hp).1 E hE au db).1 (by have:=(mB p hp).2;omega))
 ·by_contra c6
  obtain ⟨p,hp⟩:=Q0.mp (QY c6)
  exact kN ue nm p (λ E hE au db↦
   (hCl p (mB p hp).1 E hE au db).1 (by have:=(mB p hp).2;omega))
 ·exact kO ue h20 (λ q hq E hE au db↦
   (hCl q (mD q hq).1 E hE au db).2 (by have:=(mD q hq).2;omega))
def kD (n0 n1 n2 n3:ℕ):Bool:=
 (!decide (6≤n2∧9≤n0)||decide (n3+n0≤16))&&
 (!decide (6≤n3∧9≤n1)||decide (n0+n1≤16))&&
 (!decide (6≤n0∧9≤n2)||decide (n1+n2≤16))&&
 (!decide (6≤n1∧9≤n3)||decide (n2+n3≤16))&&
 (!decide (6≤n2∧11≤n0)||decide (n3+n0≤15))&&
 (!decide (6≤n3∧11≤n1)||decide (n0+n1≤15))&&
 (!decide (6≤n0∧11≤n2)||decide (n1+n2≤15))&&
 (!decide (6≤n1∧11≤n3)||decide (n2+n3≤15))&&
 (!decide (n2≤5∧10≤n0)||decide (n3+n0+n2≤24))&&
 (!decide (n3≤5∧10≤n1)||decide (n0+n1+n3≤24))&&
 (!decide (n0≤5∧10≤n2)||decide (n1+n2+n0≤24))&&
 (!decide (n1≤5∧10≤n3)||decide (n2+n3+n1≤24))
def qr:Bool:=
 (List.range 14).all λ n0↦ (List.range 14).all λ n1↦ (List.range 14).all λ n2↦
  !decide (0<n0∧0<n1∧0<n2∧0<33-n0-n1-n2∧33-n0-n1-n2≤13∧
   n0+n1+n2≤33)|| !kD n0 n1 n2 (33-n0-n1-n2)
theorem vc:qr=true:=by decide+kernel
lemma yc {P Q:Prop} [Decidable P] [Decidable Q] (h:P→Q):
  (!decide P||decide Q)=true:=by
 by_cases hp:P<;>simp [hp,h]
theorem ka (n0 n1 n2 n3:ℕ) (a6:n0+n1+n2+n3=33)
  (p0:0<n0) (p1:0<n1) (p2:0<n2) (p3:0<n3)
  (c0:n0≤13) (c1:n1≤13) (c2:n2≤13) (c3:n3≤13)
  (t0:6≤n2→9≤n0→n3+n0≤16) (t1:6≤n3→9≤n1→n0+n1≤16)
  (t2:6≤n0→9≤n2→n1+n2≤16) (t3:6≤n1→9≤n3→n2+n3≤16)
  (s0:6≤n2→11≤n0→n3+n0≤15) (s1:6≤n3→11≤n1→n0+n1≤15)
  (s2:6≤n0→11≤n2→n1+n2≤15) (s3:6≤n1→11≤n3→n2+n3≤15)
  (o0:n2≤5→10≤n0→n3+n0+n2≤24) (o1:n3≤5→10≤n1→n0+n1+n3≤24)
  (o2:n0≤5→10≤n2→n1+n2+n0≤24) (o3:n1≤5→10≤n3→n2+n3+n1≤24):
  False:=by
 have h3:n3=33-n0-n1-n2:=by omega
 have key:=vc
 simp only [qr,List.all_eq_true,List.mem_range] at key
 have k:=key n0 (by omega) n1 (by omega) n2 (by omega)
 rw [←h3] at k
 have b90:decide (0<n0∧0<n1∧0<n2∧0<n3∧n3≤13∧n0+n1+n2≤33)=true:=
  decide_eq_true ⟨p0,p1,p2,p3,c3,by omega⟩
 rw [b90] at k
 have sx:kD n0 n1 n2 n3=true:=by
  simp only [kD,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨yc λ h↦ t0 h.1 h.2,yc λ h↦ t1 h.1 h.2⟩,
   yc λ h↦ t2 h.1 h.2⟩,yc λ h↦ t3 h.1 h.2⟩,
   yc λ h↦ s0 h.1 h.2⟩,yc λ h↦ s1 h.1 h.2⟩,
   yc λ h↦ s2 h.1 h.2⟩,yc λ h↦ s3 h.1 h.2⟩,
   yc λ h↦ o0 h.1 h.2⟩,yc λ h↦ o1 h.1 h.2⟩,
   yc λ h↦ o2 h.1 h.2⟩,yc λ h↦ o3 h.1 h.2⟩
 rw [sx] at k
 exact absurd k (by decide)
theorem we (n0 n1 n2:ℕ) (a6:n0+n1+n2=33)
  (p0:0<n0) (p2:0<n2) (c0:n0≤13) (c2:n2≤13) (d1:n1≤26)
  (t2:6≤n0→9≤n2→n1+n2≤16)
  (b0:5≤n2→n2≤8→12≤n0→(n0=12→n2=6∨n2=8)→n0+n1+n2≤32)
  (f1:14≤n1→n2≤6) (g1:16≤n1→n2=0):False:=by
 omega
theorem wd (n0 n1:ℕ) (a6:n0+n1=33) (d0:n0≤26) (d1:n1≤26)
  (f0:14≤n0→n1≤6) (h1:20≤n1→n0+n1≤32):False:=by
 omega
theorem qq (n0 n1 n2 n3:ℕ) (a6:n0+n1+n2+n3=33)
  (e0:n0+n2≤26) (e1:n1+n3≤26)
  (c0:0<n2→n0≤13) (c1:0<n3→n1≤13) (c2:0<n0→n2≤13)
  (c3:0<n1→n3≤13)
  (t0:6≤n2→9≤n0→n3+n0≤16) (t1:6≤n3→9≤n1→n0+n1≤16)
  (t2:6≤n0→9≤n2→n1+n2≤16) (t3:6≤n1→9≤n3→n2+n3≤16)
  (s0:6≤n2→11≤n0→n3+n0≤15) (s1:6≤n3→11≤n1→n0+n1≤15)
  (s2:6≤n0→11≤n2→n1+n2≤15) (s3:6≤n1→11≤n3→n2+n3≤15)
  (o0:0<n2→n2≤5→10≤n0→n3+n0+n2≤24)
  (o1:0<n3→n3≤5→10≤n1→n0+n1+n3≤24)
  (o2:0<n0→n0≤5→10≤n2→n1+n2+n0≤24)
  (o3:0<n1→n1≤5→10≤n3→n2+n3+n1≤24)
  (b0:5≤n2→n2≤8→12≤n0→(n0=12→n2=6∨n2=8)→n0+n1+n2≤32)
  (b1:5≤n3→n3≤8→12≤n1→(n1=12→n3=6∨n3=8)→n1+n2+n3≤32)
  (b2:5≤n0→n0≤8→12≤n2→(n2=12→n0=6∨n0=8)→n2+n3+n0≤32)
  (b3:5≤n1→n1≤8→12≤n3→(n3=12→n1=6∨n1=8)→n3+n0+n1≤32)
  (f0:14≤n0→n1≤6) (f1:14≤n1→n2≤6) (f2:14≤n2→n3≤6)
  (f3:14≤n3→n0≤6)
  (g0:16≤n0→n1=0) (g1:16≤n1→n2=0) (g2:16≤n2→n3=0)
  (g3:16≤n3→n0=0)
  (h0:20≤n0→n3+n0≤32) (h1:20≤n1→n0+n1≤32)
  (h2:20≤n2→n1+n2≤32) (h3:20≤n3→n2+n3≤32):False:=by
 rcases QZ n0 with z0| p0<;>rcases QZ n1 with z1| p1<;>
  rcases QZ n2 with z2| p2<;>rcases QZ n3 with z3| p3
 all_goals first
  |exact ka n0 n1 n2 n3 a6 p0 p1 p2 p3 (c0 p2) (c1 p3) (c2 p0) (c3 p1) t0 t1 t2 t3
    s0 s1 s2 s3 (o0 p2) (o1 p3) (o2 p0) (o3 p1)
  |exact we n0 n1 n2 (by linarith) p0 p2 (c0 p2) (c2 p0) (by linarith) t2 b0 f1 g1
  |exact we n1 n2 n3 (by linarith) p1 p3 (c1 p3) (c3 p1) (by linarith) t3 b1 f2 g2
  |exact we n2 n3 n0 (by linarith) p2 p0 (c2 p0) (c0 p2) (by linarith) t0 b2 f3 g3
  |exact we n3 n0 n1 (by linarith) p3 p1 (c3 p1) (c1 p3) (by linarith) t1 b3 f0 g0
  |exact wd n0 n1 (by linarith) (by linarith) (by linarith) f0 h1
  |exact wd n1 n2 (by linarith) (by linarith) (by linarith) f1 h2
  |exact wd n2 n3 (by linarith) (by linarith) (by linarith) f2 h3
  |exact wd n3 n0 (by linarith) (by linarith) (by linarith) f3 h0
theorem kI (W:Finset ℤ) (hW: ∀w∈W,w%4=1)
  (d8: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ)):W.card≤32:=by
 by_contra ax
 obtain ⟨W',hW',c14⟩:=Qz (show 33≤W.card by omega)
 have hW1: ∀w∈W',w%4=1:=fun w hw=>hW w (hW' hw)
 have a23: ∀D⊆W',D.card=7→ ¬AddDissociated (D:Set ℤ):=
  λ D hD↦ d8 D (hD.trans hW')
 clear d8 hW ax hW' W
 rename' W'=>W,a23=>d8,hW1=>hW,c14=>gm
 have r0:=yA d8 (a:=1) (b:=5) (c:=9) (d:=13) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 have r1:=yA d8 (a:=5) (b:=9) (c:=13) (d:=1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 have r2:=yA d8 (a:=9) (b:=13) (c:=1) (d:=5) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 have r3:=yA d8 (a:=13) (b:=1) (c:=5) (d:=9) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 set V0:=W.filter (λ w↦ w%16=1%16) with hV0
 set V1:=W.filter (λ w↦ w%16=5%16) with hV1
 set V2:=W.filter (λ w↦ w%16=9%16) with hV2
 set V3:=W.filter (λ w↦ w%16=13%16) with hV3
 have d02:Disjoint V0 V2:=Z2.mpr (λ w _ h1 h2↦ by omega)
 have d13:Disjoint V1 V3:=Z2.mpr (λ w _ h1 h2↦ by omega)
 have e0:V0.card+V2.card≤26:=by
  rw [←Qk d02]
  refine yP (yT (r:=1) (W:=W) (by norm_num)
   (Q4 (Qi _ _) (Qi _ _)) (λ y hy↦ ?_) d8)
  rcases Zf.mp hy with h| h
  ·have:=(Qb.mp h).2;omega
  ·have:=(Qb.mp h).2;omega
 have e1:V1.card+V3.card≤26:=by
  rw [←Qk d13]
  refine yP (yT (r:=5) (W:=W) (by norm_num)
   (Q4 (Qi _ _) (Qi _ _)) (λ y hy↦ ?_) d8)
  rcases Zf.mp hy with h| h
  ·have:=(Qb.mp h).2;omega
  ·have:=(Qb.mp h).2;omega
 have u6:V0.card+V1.card+V2.card+V3.card=33:=by
  have hU:W=(V0∪V2)∪(V1∪V3):=by
   ext w
   simp only [hV0,hV1,hV2,hV3,mem_union,Qb]
   constructor
   ·intro hw
    have h4:=hW w hw
    have:w%16=1%16∨w%16=9%16∨w%16=5%16∨w%16=13%16:=by
     omega
    rcases this with h| h| h| h
    ·exact Or.inl (Or.inl ⟨hw,h⟩)
    ·exact Or.inl (Or.inr ⟨hw,h⟩)
    ·exact Or.inr (Or.inl ⟨hw,h⟩)
    ·exact Or.inr (Or.inr ⟨hw,h⟩)
   ·rintro ((⟨h,-⟩| ⟨h,-⟩)| (⟨h,-⟩| ⟨h,-⟩))<;>exact h
  have hd:Disjoint (V0∪V2) (V1∪V3):=by
   rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
   refine ⟨⟨?_, ?_⟩, ?_, ?_⟩<;>exact Z2.mpr (λ w _ h1 h2↦ by omega)
  rw [←gm,hU,Qk hd,Qk d02,
   Qk d13]
  ring
 obtain ⟨c0,t0,s0,o0,b0,f0,g0,h0⟩:=r0
 obtain ⟨c1,t1,s1,o1,b1,f1,g1,h1⟩:=r1
 obtain ⟨c2,t2,s2,o2,b2,f2,g2,h2⟩:=r2
 obtain ⟨c3,t3,s3,o3,b3,f3,g3,h3⟩:=r3
 exact qq V0.card V1.card V2.card V3.card u6 e0 e1 c0 c1 c2 c3 t0 t1 t2 t3
  s0 s1 s2 s3 o0 o1 o2 o3 b0 b1 b2 b3 f0 f1 f2 f3 g0 g1 g2 g3 h0 h1 h2 h3
end W33
theorem qX:OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.H1:=W33.kI
end
section
namespace Erdos963Le63
abbrev kc (a b c d:ℝ):Prop:=(d=a+b+c)∨(d=a+b)∨(c=a+b)∨(d=a+c)∨(d=b+c)∨(a+d=b+c)
theorem kq (s:Fin 7→ℝ) (h0:0<s 0) (hs:StrictMono s)
  (o8: ∀i j k l:Fin 7,i<j→j<k→k<l→kc (s i) (s j) (s k) (s l)):
  False:=by
 have o0:s 0<s 1:=hs (by decide)
 have o1:s 1<s 2:=hs (by decide)
 have o2:s 2<s 3:=hs (by decide)
 have o3:s 3<s 4:=hs (by decide)
 have o4:s 4<s 5:=hs (by decide)
 have o5:s 5<s 6:=hs (by decide)
 rcases o8 0 1 4 6 (by decide) (by decide) (by decide) with e0| e0| e0| e0| e0| e0
 ·rcases o8 0 1 2 6 (by decide) (by decide) (by decide) with e1| e1| e1| e1| e1| e1
  ·linarith
  ·linarith
  ·rcases o8 0 1 3 6 (by decide) (by decide) (by decide) with e2| e2| e2| e2| e2| e2
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·linarith
  ·linarith
 ·rcases o8 0 1 2 3 (by decide) (by decide) (by decide) with e3| e3| e3| e3| e3| e3
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases o8 0 1 2 4 (by decide) (by decide) (by decide) with e4| e4| e4| e4| e4| e4
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases o8 0 2 3 4 (by decide) (by decide) (by decide) with e5| e5| e5| e5| e5| e5
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases o8 1 2 3 4 (by decide) (by decide) (by decide) with e6| e6| e6| e6| e6| e6
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases o8 1 4 5 6 (by decide) (by decide) (by decide) with e7| e7| e7| e7| e7| e7
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases o8 2 4 5 6 (by decide) (by decide) (by decide) with e8| e8| e8| e8| e8| e8
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases o8 2 4 5 6 (by decide) (by decide) (by decide) with e9| e9| e9| e9| e9| e9
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases o8 3 4 5 6 (by decide) (by decide) (by decide) with e10| e10| e10| e10| e10| e10
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases o8 1 4 5 6 (by decide) (by decide) (by decide) with e11| e11| e11| e11| e11| e11
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases o8 2 4 5 6 (by decide) (by decide) (by decide) with e12| e12| e12| e12| e12| e12
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
open Finset
lemma v5 {a b c d:ℝ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (c7:b≠c)
  (i5:b≠d) (d5:c≠d) {t:Finset ℝ} (ht:t⊆{a,b,c,d}):
  ∑x∈t,x=(if a∈t then a else 0)+(if b∈t then b else 0)+
   (if c∈t then c else 0)+(if d∈t then d else 0):=by
 have h1: ∑x∈t,x= ∑x∈({a,b,c,d}:Finset ℝ),(if x∈t then x else 0):=by
  rw [Zo,Zi.2 ht]
 rw [h1,Qm (by simp [b9,g8,i8]),Qm (by simp [c7,i5]),
  Qm (by simp [d5]),QG]
 ring
lemma xi {a b c d:ℝ} {t:Finset ℝ} (ht:t⊆{a,b,c,d}) (ha:a∉t)
  (hb:b∉t) (hc:c∉t) (hd:d∉t):t= ∅ :=by
 refine Finset.eq_empty_of_forall_notMem λ x hx↦ ?_
 have:=ht hx
 simp only [Qp,Qu] at this
 rcases this with rfl| rfl| rfl| rfl<;>contradiction
lemma x5 {t s:Finset ℝ} (h:(t:Set ℝ)⊆(s:Set ℝ)):t⊆s:=by
 exact_mod_cast h
lemma vb {a b c d:ℝ} (h0:0<a) (h1:a<b) (h2:b<c) (h3:c<d)
  (h: ¬AddDissociated ((({a,b,c,d}:Finset ℝ)):Set ℝ)):kc a b c d:=by
 rw [not_addDissociated_iff_exists_disjoint] at h
 obtain ⟨t,u,ht,hu,c8,c6,a6⟩:=h
 have i3:t⊆{a,b,c,d}:=x5 ht
 have m9:u⊆{a,b,c,d}:=x5 hu
 have b9:a≠b:=Q1 h1
 have g8:a≠c:=Q1 (h1.trans h2)
 have i8:a≠d:=Q1 (h1.trans (h2.trans h3))
 have c7:b≠c:=Q1 h2
 have i5:b≠d:=Q1 (h2.trans h3)
 have d5:c≠d:=Q1 h3
 rw [v5 b9 g8 i8 c7 i5 d5 i3,v5 b9 g8 i8 c7 i5 d5 m9] at a6
 unfold kc
 by_cases ha:a∈t<;>by_cases hb:b∈t<;>by_cases hc:c∈t<;>by_cases hd:d∈t<;>
 by_cases a9:a∈u<;>by_cases b5:b∈u<;>by_cases a8:c∈u<;>
 by_cases a7:d∈u<;>
 simp only [ha,hb,hc,hd,a9,b5,a8,a7,if_true,Qc] at a6<;>
 first
  |exact absurd a9 (Qa.1 c8 ha)
  |exact absurd b5 (Qa.1 c8 hb)
  |exact absurd a8 (Qa.1 c8 hc)
  |exact absurd a7 (Qa.1 c8 hd)
  |exact absurd ((xi i3 ha hb hc hd).trans
    (xi m9 a9 b5 a8 a7).symm) c6
  |(exfalso;linarith)
  |(left;linarith)
  |(right;left;linarith)
  |(right;right;left;linarith)
  |(right;right;right;left;linarith)
  |(right;right;right;right;left;linarith)
  |(right;right;right;right;right;linarith)
lemma ks {a b c d:ℝ} (h1:a<b) (h2:b<c) (h3:c<d):
  ({a,b,c,d}:Finset ℝ).card=4:=by
 have b9:a≠b:=Q1 h1
 have g8:a≠c:=Q1 (h1.trans h2)
 have i8:a≠d:=Q1 (h1.trans (h2.trans h3))
 have c7:b≠c:=Q1 h2
 have i5:b≠d:=Q1 (h2.trans h3)
 have d5:c≠d:=Q1 h3
 rw [Finset.card_insert_of_notMem (by simp [b9,g8,i8]),
  Finset.card_insert_of_notMem (by simp [c7,i5]),
  Finset.card_insert_of_notMem (by simp [d5]),Q8]
lemma wP (P:Finset ℝ) (hP: ∀x∈P,0<x) (hc:7≤P.card):
  ∃B⊆P,B.card=4∧AddDissociated (B:Set ℝ):=by
 obtain ⟨Q,hQP,hQ⟩:=Qz hc
 set s:=Q.orderEmbOfFin hQ with d59
 have r9: ∀i,s i∈P:=fun i=>hQP (Q.orderEmbOfFin_mem hQ i)
 have a94:StrictMono (λ i↦ s i):=s.strictMono
 by_contra m6
 simp only [not_exists,not_and] at m6
 refine kq (λ i↦ s i) (hP _ (r9 0)) a94 ?_
 intro i j k l hij hjk hkl
 have h1:s i<s j:=s.strictMono hij
 have h2:s j<s k:=s.strictMono hjk
 have h3:s k<s l:=s.strictMono hkl
 refine vb (hP _ (r9 i)) h1 h2 h3 ?_
 refine m6 _ ?_ (ks h1 h2 h3)
 intro x hx
 simp only [Qp,Qu] at hx
 rcases hx with rfl| rfl| rfl| rfl<;>exact r9 _
lemma wZ {a b c d e:ℝ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (dp:a≠e)
  (c7:b≠c) (i5:b≠d) (fo:b≠e) (d5:c≠d) (fn:c≠e) (fm:d≠e)
  {t:Finset ℝ} (ht:t⊆{a,b,c,d,e}):
  ∑x∈t,x=(if a∈t then a else 0)+(if b∈t then b else 0)+
   (if c∈t then c else 0)+(if d∈t then d else 0)+(if e∈t then e else 0):=by
 have h1: ∑x∈t,x= ∑x∈({a,b,c,d,e}:Finset ℝ),(if x∈t then x else 0):=by
  rw [Zo,Zi.2 ht]
 rw [h1,Qm (by simp [b9,g8,i8,dp]),
  Qm (by simp [c7,i5,fo]),Qm (by simp [d5,fn]),
  Qm (by simp [fm]),QG]
 ring
lemma wD {a b c d e:ℝ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (dp:a≠e)
  (c7:b≠c) (i5:b≠d) (fo:b≠e) (d5:c≠d) (fn:c≠e) (fm:d≠e)
  {t:Finset ℝ} (ht:t⊆{a,b,c,d,e}):
  t.card=(if a∈t then 1 else 0)+(if b∈t then 1 else 0)+(if c∈t then 1 else 0)+
   (if d∈t then 1 else 0)+(if e∈t then 1 else 0):=by
 have h1:t.card= ∑x∈({a,b,c,d,e}:Finset ℝ),(if x∈t then 1 else 0):=by
  rw [Zo,Zi.2 ht,Finset.card_eq_sum_ones]
 rw [h1,Qm (by simp [b9,g8,i8,dp]),
  Qm (by simp [c7,i5,fo]),Qm (by simp [d5,fn]),
  Qm (by simp [fm]),QG]
 ring
lemma xh {a b c d e:ℝ} {t:Finset ℝ} (ht:t⊆{a,b,c,d,e}) (ha:a∉t)
  (hb:b∉t) (hc:c∉t) (hd:d∉t) (he:e∉t):t= ∅ :=by
 refine Finset.eq_empty_of_forall_notMem λ x hx↦ ?_
 have:=ht hx
 simp only [Qp,Qu] at this
 rcases this with rfl| rfl| rfl| rfl| rfl<;>contradiction
lemma kr {a b c d e:ℝ} (h1:a<b) (h2:b<c) (h3:c<d) (h4:d<e):
  ({a,b,c,d,e}:Finset ℝ).card=5:=by
 have b9:a≠b:=Q1 h1
 have g8:a≠c:=Q1 (h1.trans h2)
 have i8:a≠d:=Q1 (h1.trans (h2.trans h3))
 have dp:a≠e:=Q1 (h1.trans (h2.trans (h3.trans h4)))
 have c7:b≠c:=Q1 h2
 have i5:b≠d:=Q1 (h2.trans h3)
 have fo:b≠e:=Q1 (h2.trans (h3.trans h4))
 have d5:c≠d:=Q1 h3
 have fn:c≠e:=Q1 (h3.trans h4)
 have fm:d≠e:=Q1 h4
 rw [Finset.card_insert_of_notMem (by simp [b9,g8,i8,dp]),
  Finset.card_insert_of_notMem (by simp [c7,i5,fo]),
  Finset.card_insert_of_notMem (by simp [d5,fn]),
  Finset.card_insert_of_notMem (by simp [fm]),Q8]
def qN (a b c d e:ℝ):Prop:=
 (e=b+c+d)∨(b+e=c+d)∨(e=a+c+d)∨(a+e=c+d)∨(e=a+b+d)∨
  (a+e=b+d)∨(e=a+b+c)∨(a+e=b+c)∨(d=a+b+c)∨(a+d=b+c)
set_option maxHeartbeats 0 in
theorem kE (o:Fin 8→ℝ) (h0:0<o 0) (hs:StrictMono o)
  (c9: ∀i j k l m:Fin 8,i<j→j<k→k<l→l< m→
   qN (o i) (o j) (o k) (o l) (o m))
  (i7: ∀i j:Fin 8,o j≠2*o i):False:=by
 have o0:o 0<o 1:=hs (by decide)
 have o1:o 1<o 2:=hs (by decide)
 have o2:o 2<o 3:=hs (by decide)
 have o3:o 3<o 4:=hs (by decide)
 have o4:o 4<o 5:=hs (by decide)
 have o5:o 5<o 6:=hs (by decide)
 have o6:o 6<o 7:=hs (by decide)
 unfold qN at c9
 rcases c9 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e0| e0| e0| e0| e0| e0| e0| e0| e0| e0
 ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e1| e1| e1| e1| e1| e1| e1| e1| e1| e1
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e2| e2| e2| e2| e2| e2| e2| e2| e2| e2
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e3| e3| e3| e3| e3| e3| e3| e3| e3| e3
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e4| e4| e4| e4| e4| e4| e4| e4| e4| e4
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e5| e5| e5| e5| e5| e5| e5| e5| e5| e5
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e6| e6| e6| e6| e6| e6| e6| e6| e6| e6
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e7| e7| e7| e7| e7| e7| e7| e7| e7| e7
    ·linarith
    ·rcases c9 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide) with e8| e8| e8| e8| e8| e8| e8| e8| e8| e8
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases c9 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide) with e9| e9| e9| e9| e9| e9| e9| e9| e9| e9
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
     ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·rcases c9 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e10| e10| e10| e10| e10| e10| e10| e10| e10| e10
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·rcases c9 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e11| e11| e11| e11| e11| e11| e11| e11| e11| e11
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e12| e12| e12| e12| e12| e12| e12| e12| e12| e12
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
    ·rcases c9 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e13| e13| e13| e13| e13| e13| e13| e13| e13| e13
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases c9 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) with e14| e14| e14| e14| e14| e14| e14| e14| e14| e14
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e15| e15| e15| e15| e15| e15| e15| e15| e15| e15
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
      ·linarith
      ·rcases c9 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide) with e16| e16| e16| e16| e16| e16| e16| e16| e16| e16
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
      ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
    ·linarith
    ·linarith
  ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e17| e17| e17| e17| e17| e17| e17| e17| e17| e17
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e18| e18| e18| e18| e18| e18| e18| e18| e18| e18
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·rcases c9 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e19| e19| e19| e19| e19| e19| e19| e19| e19| e19
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
  ·rcases c9 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e20| e20| e20| e20| e20| e20| e20| e20| e20| e20
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e21| e21| e21| e21| e21| e21| e21| e21| e21| e21
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide) with e22| e22| e22| e22| e22| e22| e22| e22| e22| e22
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·rcases c9 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e23| e23| e23| e23| e23| e23| e23| e23| e23| e23
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
  ·rcases c9 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e24| e24| e24| e24| e24| e24| e24| e24| e24| e24
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e25| e25| e25| e25| e25| e25| e25| e25| e25| e25
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·rcases c9 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e26| e26| e26| e26| e26| e26| e26| e26| e26| e26
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e27| e27| e27| e27| e27| e27| e27| e27| e27| e27
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
    ·rcases c9 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) with e28| e28| e28| e28| e28| e28| e28| e28| e28| e28
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases c9 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e29| e29| e29| e29| e29| e29| e29| e29| e29| e29
      ·linarith
      ·rcases c9 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) with e30| e30| e30| e30| e30| e30| e30| e30| e30| e30
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·exact i7 0 1 (by linarith)
       ·linarith
       ·linarith
       ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
    ·linarith
    ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e31| e31| e31| e31| e31| e31| e31| e31| e31| e31
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e32| e32| e32| e32| e32| e32| e32| e32| e32| e32
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e33| e33| e33| e33| e33| e33| e33| e33| e33| e33
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e34| e34| e34| e34| e34| e34| e34| e34| e34| e34
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e35| e35| e35| e35| e35| e35| e35| e35| e35| e35
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e36| e36| e36| e36| e36| e36| e36| e36| e36| e36
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e37| e37| e37| e37| e37| e37| e37| e37| e37| e37
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·rcases c9 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e38| e38| e38| e38| e38| e38| e38| e38| e38| e38
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e39| e39| e39| e39| e39| e39| e39| e39| e39| e39
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
  ·linarith
  ·rcases c9 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) with e40| e40| e40| e40| e40| e40| e40| e40| e40| e40
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e41| e41| e41| e41| e41| e41| e41| e41| e41| e41
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e42| e42| e42| e42| e42| e42| e42| e42| e42| e42
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e43| e43| e43| e43| e43| e43| e43| e43| e43| e43
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·rcases c9 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e44| e44| e44| e44| e44| e44| e44| e44| e44| e44
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e45| e45| e45| e45| e45| e45| e45| e45| e45| e45
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e46| e46| e46| e46| e46| e46| e46| e46| e46| e46
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e47| e47| e47| e47| e47| e47| e47| e47| e47| e47
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e48| e48| e48| e48| e48| e48| e48| e48| e48| e48
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 1 2 4 6 7 (by decide) (by decide) (by decide) (by decide) with e49| e49| e49| e49| e49| e49| e49| e49| e49| e49
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e50| e50| e50| e50| e50| e50| e50| e50| e50| e50
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·rcases c9 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) with e51| e51| e51| e51| e51| e51| e51| e51| e51| e51
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 1 2 3 6 7 (by decide) (by decide) (by decide) (by decide) with e52| e52| e52| e52| e52| e52| e52| e52| e52| e52
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
  ·linarith
  ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e53| e53| e53| e53| e53| e53| e53| e53| e53| e53
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e54| e54| e54| e54| e54| e54| e54| e54| e54| e54
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·rcases c9 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e55| e55| e55| e55| e55| e55| e55| e55| e55| e55
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
  ·rcases c9 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e56| e56| e56| e56| e56| e56| e56| e56| e56| e56
   ·linarith
   ·rcases c9 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide) with e57| e57| e57| e57| e57| e57| e57| e57| e57| e57
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e58| e58| e58| e58| e58| e58| e58| e58| e58| e58
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e59| e59| e59| e59| e59| e59| e59| e59| e59| e59
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e60| e60| e60| e60| e60| e60| e60| e60| e60| e60
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e61| e61| e61| e61| e61| e61| e61| e61| e61| e61
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide) with e62| e62| e62| e62| e62| e62| e62| e62| e62| e62
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e63| e63| e63| e63| e63| e63| e63| e63| e63| e63
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·rcases c9 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide) with e64| e64| e64| e64| e64| e64| e64| e64| e64| e64
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e65| e65| e65| e65| e65| e65| e65| e65| e65| e65
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e66| e66| e66| e66| e66| e66| e66| e66| e66| e66
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases c9 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e67| e67| e67| e67| e67| e67| e67| e67| e67| e67
      ·linarith
      ·rcases c9 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e68| e68| e68| e68| e68| e68| e68| e68| e68| e68
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·exact i7 0 1 (by linarith)
      ·linarith
      ·linarith
      ·linarith
      ·rcases c9 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide) with e69| e69| e69| e69| e69| e69| e69| e69| e69| e69
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·rcases c9 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e70| e70| e70| e70| e70| e70| e70| e70| e70| e70
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·exact i7 0 1 (by linarith)
    ·linarith
  ·linarith
  ·rcases c9 1 2 4 5 7 (by decide) (by decide) (by decide) (by decide) with e71| e71| e71| e71| e71| e71| e71| e71| e71| e71
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) with e72| e72| e72| e72| e72| e72| e72| e72| e72| e72
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) with e73| e73| e73| e73| e73| e73| e73| e73| e73| e73
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e74| e74| e74| e74| e74| e74| e74| e74| e74| e74
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·rcases c9 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e75| e75| e75| e75| e75| e75| e75| e75| e75| e75
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases c9 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide) with e76| e76| e76| e76| e76| e76| e76| e76| e76| e76
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases c9 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) with e77| e77| e77| e77| e77| e77| e77| e77| e77| e77
      ·linarith
      ·linarith
      ·rcases c9 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e78| e78| e78| e78| e78| e78| e78| e78| e78| e78
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
      ·rcases c9 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e79| e79| e79| e79| e79| e79| e79| e79| e79| e79
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
      ·rcases c9 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e80| e80| e80| e80| e80| e80| e80| e80| e80| e80
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e81| e81| e81| e81| e81| e81| e81| e81| e81| e81
  ·rcases c9 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e82| e82| e82| e82| e82| e82| e82| e82| e82| e82
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide) with e83| e83| e83| e83| e83| e83| e83| e83| e83| e83
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e84| e84| e84| e84| e84| e84| e84| e84| e84| e84
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases c9 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) with e85| e85| e85| e85| e85| e85| e85| e85| e85| e85
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e86| e86| e86| e86| e86| e86| e86| e86| e86| e86
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·rcases c9 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide) with e87| e87| e87| e87| e87| e87| e87| e87| e87| e87
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) with e88| e88| e88| e88| e88| e88| e88| e88| e88| e88
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
  ·linarith
  ·rcases c9 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e89| e89| e89| e89| e89| e89| e89| e89| e89| e89
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e90| e90| e90| e90| e90| e90| e90| e90| e90| e90
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·rcases c9 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) with e91| e91| e91| e91| e91| e91| e91| e91| e91| e91
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases c9 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e92| e92| e92| e92| e92| e92| e92| e92| e92| e92
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·rcases c9 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e93| e93| e93| e93| e93| e93| e93| e93| e93| e93
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
   ·linarith
   ·linarith
   ·linarith
lemma vh {a b c d e:ℝ} (h0:0<a) (h1:a<b) (h2:b<c) (h3:c<d)
  (h4:d<e)
  (i7: ∀t u:Finset ℝ,t⊆{a,b,c,d,e}→u⊆{a,b,c,d,e}→
   ∑x∈t,x= ∑x∈u,x→t.card%2=u.card%2)
  (h: ¬AddDissociated ((({a,b,c,d,e}:Finset ℝ)):Set ℝ)):qN a b c d e:=by
 rw [not_addDissociated_iff_exists_disjoint] at h
 obtain ⟨t,u,ht,hu,c8,c6,a6⟩:=h
 have i3:t⊆{a,b,c,d,e}:=x5 ht
 have m9:u⊆{a,b,c,d,e}:=x5 hu
 have hp:=i7 t u i3 m9 a6
 have b9:a≠b:=Q1 h1
 have g8:a≠c:=Q1 (h1.trans h2)
 have i8:a≠d:=Q1 (h1.trans (h2.trans h3))
 have dp:a≠e:=Q1 (h1.trans (h2.trans (h3.trans h4)))
 have c7:b≠c:=Q1 h2
 have i5:b≠d:=Q1 (h2.trans h3)
 have fo:b≠e:=Q1 (h2.trans (h3.trans h4))
 have d5:c≠d:=Q1 h3
 have fn:c≠e:=Q1 (h3.trans h4)
 have fm:d≠e:=Q1 h4
 rw [wZ b9 g8 i8 dp c7 i5 fo d5 fn fm i3,
  wZ b9 g8 i8 dp c7 i5 fo d5 fn fm m9] at a6
 rw [wD b9 g8 i8 dp c7 i5 fo d5 fn fm i3,
  wD b9 g8 i8 dp c7 i5 fo d5 fn fm m9] at hp
 unfold qN
 by_cases ha:a∈t
 ·have a9:a∉u:=Qa.1  c8  ha
  by_cases hb:b∈t
  ·have b5:b∉u:=Qa.1  c8  hb
   by_cases hc:c∈t
   ·have a8:c∉u:=Qa.1 c8 hc
    by_cases hd:d∈t
    ·have a7:d∉u:=Qa.1 c8 hd
     by_cases he:e∈t
     ·have a5:e∉u:=Qa.1 c8 he
      simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
      norm_num at hp
     ·by_cases a5:e∈u
      ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       norm_num at hp
      ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       exfalso;linarith
    ·by_cases a7:d∈u
     ·by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       norm_num at hp
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
     ·by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       exfalso;linarith
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
   ·by_cases a8:c∈u
    ·by_cases hd:d∈t
     ·have a7:d∉u:=Qa.1 c8 hd
      by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       norm_num at hp
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
     ·by_cases a7:d∈u
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
    ·by_cases hd:d∈t
     ·have a7:d∉u:=Qa.1 c8 hd
      by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       exfalso;linarith
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
     ·by_cases a7:d∈u
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
  ·by_cases b5:b∈u
   ·by_cases hc:c∈t
    ·have a8:c∉u:=Qa.1 c8 hc
     by_cases hd:d∈t
     ·have a7:d∉u:=Qa.1 c8 hd
      by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       norm_num at hp
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
     ·by_cases a7:d∈u
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
    ·by_cases a8:c∈u
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))))))
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
   ·by_cases hc:c∈t
    ·have a8:c∉u:=Qa.1 c8 hc
     by_cases hd:d∈t
     ·have a7:d∉u:=Qa.1 c8 hd
      by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       exfalso;linarith
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exact (Or.inr (Or.inr (Or.inl (by linarith))))
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
     ·by_cases a7:d∈u
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
    ·by_cases a8:c∈u
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
 ·by_cases a9:a∈u
  ·by_cases hb:b∈t
   ·have b5:b∉u:=Qa.1  c8  hb
    by_cases hc:c∈t
    ·have a8:c∉u:=Qa.1 c8 hc
     by_cases hd:d∈t
     ·have a7:d∉u:=Qa.1 c8 hd
      by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       norm_num at hp
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
     ·by_cases a7:d∈u
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))))))
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
    ·by_cases a8:c∈u
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
   ·by_cases b5:b∈u
    ·by_cases hc:c∈t
     ·have a8:c∉u:=Qa.1 c8 hc
      by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
     ·by_cases a8:c∈u
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
    ·by_cases hc:c∈t
     ·have a8:c∉u:=Qa.1 c8 hc
      by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
     ·by_cases a8:c∈u
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exact (Or.inr (Or.inr (Or.inl (by linarith))))
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
  ·by_cases hb:b∈t
   ·have b5:b∉u:=Qa.1  c8  hb
    by_cases hc:c∈t
    ·have a8:c∉u:=Qa.1 c8 hc
     by_cases hd:d∈t
     ·have a7:d∉u:=Qa.1 c8 hd
      by_cases he:e∈t
      ·have a5:e∉u:=Qa.1 c8 he
       simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
       exfalso;linarith
      ·by_cases a5:e∈u
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exact (Or.inl (by linarith))
       ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
     ·by_cases a7:d∈u
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
    ·by_cases a8:c∈u
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inl (by linarith)))
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
     ·by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
   ·by_cases b5:b∈u
    ·by_cases hc:c∈t
     ·have a8:c∉u:=Qa.1 c8 hc
      by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        exfalso;linarith
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exact (Or.inr (Or.inl (by linarith)))
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
     ·by_cases a8:c∈u
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exact (Or.inl (by linarith))
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
    ·by_cases hc:c∈t
     ·have a8:c∉u:=Qa.1 c8 hc
      by_cases hd:d∈t
      ·have a7:d∉u:=Qa.1 c8 hd
       by_cases he:e∈t
       ·have a5:e∉u:=Qa.1 c8 he
        simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
        norm_num at hp
       ·by_cases a5:e∈u
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
      ·by_cases a7:d∈u
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
     ·by_cases a8:c∈u
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         norm_num at hp
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
      ·by_cases hd:d∈t
       ·have a7:d∉u:=Qa.1 c8 hd
        by_cases he:e∈t
        ·have a5:e∉u:=Qa.1 c8 he
         simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
         exfalso;linarith
        ·by_cases a5:e∈u
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
       ·by_cases a7:d∈u
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          exfalso;linarith
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           exfalso;linarith
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have a5:e∉u:=Qa.1 c8 he
          simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
          norm_num at hp
         ·by_cases a5:e∈u
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,if_true,Qc] at a6 hp
           norm_num at hp
          ·simp only [ha,a9,hb,b5,hc,a8,hd,a7,he,a5,Qc] at a6 hp
           exact absurd ((xh i3 ha hb hc hd he).trans (xh m9 a9 b5 a8 a7 a5).symm) c6
lemma vw (S:Finset ℝ) (s:ℝ) (hs:s∈S) (i4:s≠0):
  ∃χ:Submodule.span ℤ (S:Set ℝ)→+ZMod 2,
   ∃s0∈S,∃h:s0∈Submodule.span ℤ (S:Set ℝ),χ ⟨s0,h⟩=1:=by
 set M:=Submodule.span ℤ (S:Set ℝ) with hM
 have:Module.Finite ℤ M:=ZA ℤ S.finite_toSet
 obtain ⟨n,bas⟩:=Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=M)
 have hn:0<n:=by
  rcases QZ n with h| h
  ·subst h
   exfalso
   have mh:s∈M:=Qq hs
   have:(⟨s,mh⟩:M)=0:=by
    rw [←bas.sum_repr ⟨s,mh⟩]
    simp
   exact i4 (congrArg Subtype.val this)
  ·exact h
 let i0:Fin n:=⟨0,hn⟩
 let χ:M→+ZMod 2:=
  (Int.castAddHom (ZMod 2)).comp
   ((Finsupp.applyAddHom i0).comp bas.repr.toLinearMap.toAddMonoidHom)
 have hχ:χ (bas i0)=1:=by simp [χ]
 refine ⟨χ, ?_⟩
 by_contra m6
 push Not at m6
 have rm: ∀x (hx:x∈(S:Set ℝ)),χ ⟨x,Qq hx⟩=0:=by
  intro x hx
  have h1:=m6 x hx (Qq hx)
  generalize χ ⟨x,Qq hx⟩=z at h1⊢
  revert z
  decide
 have nn: ∀y (hy:y∈M),χ ⟨y,hy⟩=0:=by
  intro y hy
  induction hy using Submodule.span_induction with
  |mem x hx=>exact rm x hx
  |zero=>exact χ.map_zero
  |add x y hx hy ihx ihy=>
   have:(⟨x+y,Zr _ hx hy⟩:M)=⟨x,hx⟩+⟨y,hy⟩:=rfl
   rw [this,χ.map_add,ihx,ihy,ZB]
  |smul a x hx ih=>
   have:(⟨a•x,ZS _ a hx⟩:M)=a•(⟨x,hx⟩:M):=rfl
   rw [this,map_zsmul,ih,smul_zero]
 have:=nn (bas i0).1 (bas i0).2
 rw [hχ] at this
 exact QV this
lemma wq (S:Finset ℝ) (hS: ∀x∈S,0<x) (c6:S.Nonempty):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧
   (∀x∈S,g (2*x)=0)∧(∃s0∈S,g s0=1):=by
 classical
 obtain ⟨s,hs⟩:=c6
 obtain ⟨χ,s0,i4,b87,hχ⟩:=vw S s hs (Zu (hS s hs))
 let g:ℝ→ZMod 2:=fun x=>
  if h:x∈Submodule.span ℤ (S:Set ℝ) then χ ⟨x,h⟩ else 0
 have gM: ∀x (h:x∈Submodule.span ℤ (S:Set ℝ)),g x=χ ⟨x,h⟩:=fun x h=>dif_pos h
 have gadd: ∀x y,x∈Submodule.span ℤ (S:Set ℝ)→y∈Submodule.span ℤ (S:Set ℝ)→
   g (x+y)=g x+g y:=by
  intro x y hx hy
  rw [gM x hx,gM y hy,gM (x+y) (Zr _ hx hy),←χ.map_add]
  rfl
 refine ⟨g, ?_, ?_,⟨s0,i4,by rw [gM s0 b87];exact hχ⟩⟩
 ·intro t
  induction t using Finset.induction_on with
  |empty=>
   intro _
   rw [Finset.sum_empty,Finset.sum_empty,gM 0 (ZR _)]
   exact χ.map_zero
  |insert a t ha ih=>
   intro ht
   have bz:a∈S:=ht (Qn a t)
   have or:t⊆S:=(QN a t).trans ht
   have je: ∑x∈t,x∈Submodule.span ℤ (S:Set ℝ):=
    ZU _ λ x hx↦ Qq (or hx)
   rw [Qm ha,Qm ha,
    gadd a _ (Qq bz) je,ih or]
 ·intro x hx
  have oo:x∈Submodule.span ℤ (S:Set ℝ):=Qq hx
  rw [two_mul,gadd x x oo oo]
  generalize g x=z
  revert z
  decide
lemma yg {g:ℝ→ZMod 2} {S D:Finset ℝ} {o:ℝ}
  (gsum: ∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)
  (tx:D⊆S) (ov:o∈S) (u8: ∀x∈D,g x=0) (ho:g o=1)
  (hD:AddDissociated (D:Set ℝ)):AddDissociated ((insert o D:Finset ℝ):Set ℝ):=by
 classical
 by_contra h
 rw [not_addDissociated_iff_exists_disjoint] at h
 obtain ⟨t,u,ht,hu,c8,c6,a6⟩:=h
 have i3:t⊆insert o D:=by exact_mod_cast ht
 have m9:u⊆insert o D:=by exact_mod_cast hu
 have hIS:insert o D⊆S:=Qe ov tx
 have key: ∀w⊆insert o D,∑x∈w,g x=if o∈w then 1 else 0:=by
  intro w hw
  split_ifs with how
  ·rw [Finset.sum_eq_single_of_mem o how]
   ·exact ho
   ·intro b hb mq
    rcases Qp.1 (hw hb) with h| h
    ·exact absurd h mq
    ·exact u8 b h
  ·apply Finset.sum_eq_zero
   intro b hb
   rcases Qp.1 (hw hb) with rfl| h
   ·exact absurd hb how
   ·exact u8 b h
 have hg:=congrArg g a6
 rw [gsum t (i3.trans hIS),gsum u (m9.trans hIS),key t i3,key u m9] at hg
 have fj:o∉t:=by
  intro fj
  have dm:o∈u:=by
   by_contra dm
   rw [ZJ fj,Z9 dm] at hg
   exact QV hg
  exact Qa.1 c8 fj dm
 have dm:o∉u:=by
  intro dm
  rw [Z9 fj,ZJ dm] at hg
  exact zero_ne_one hg
 have htD:t⊆D:=fun x hx=>by
  rcases Qp.1 (i3 hx) with rfl| h
  ·exact absurd hx fj
  ·exact h
 have huD:u⊆D:=fun x hx=>by
  rcases Qp.1 (m9 hx) with rfl| h
  ·exact absurd hx dm
  ·exact h
 exact c6 (hD (Q9.2 htD) (Q9.2 huD) a6)
lemma wN (S:Finset ℝ) (hS: ∀x∈S,0<x) (c6:S.Nonempty):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧(∀x∈S,g (2*x)=0)∧
   (∃s0∈S,g s0=1)∧
   (S.filter (λ x↦ g x=0)).card+(S.filter (λ x↦ g x=1)).card=S.card:=by
 classical
 obtain ⟨g,gsum,g2,i4⟩:=wq S hS c6
 refine ⟨g,gsum,g2,i4, ?_⟩
 have g01: ∀x,g x=0∨g x=1:=fun x=>by
  generalize g x=z
  revert z
  decide
 have h:=Ql (s:=S) (λ x↦ g x=0)
 have hO':S.filter (λ x↦ ¬g x=0)=S.filter (λ x↦ g x=1):=by
  ext x
  simp only [Qb]
  constructor
  ·rintro ⟨hx,h⟩
   exact ⟨hx,(g01 x).resolve_left h⟩
  ·rintro ⟨hx,h⟩
   refine ⟨hx, ?_⟩
   rw [h]
   decide
 rw [hO'] at h
 exact h
lemma w8 {g:ℝ→ZMod 2} {S D:Finset ℝ} {s0:ℝ}
  (gsum: ∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x) (i4:s0∈S) (gs0:g s0=1)
  (nj:D⊆S.filter (λ x↦ g x=0)) (aa:AddDissociated (D:Set ℝ)):
  AddDissociated ((insert s0 D:Finset ℝ):Set ℝ)∧(insert s0 D).card=D.card+1∧
   insert s0 D⊆S:=by
 have tx:D⊆S:=nj.trans (Qi _ _)
 have u8: ∀x∈D,g x=0:=fun x hx=>(Qb.1 (nj hx)).2
 have b88:s0∉D:=fun h=>by
  have:=u8 s0 h
  rw [gs0] at this
  exact QV this
 exact ⟨yg gsum tx i4 u8 gs0 aa,Finset.card_insert_of_notMem b88,
  Qe i4 tx⟩
lemma yp {g:ℝ→ZMod 2} {S:Finset ℝ}
  (gsum: ∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x) (g2: ∀x∈S,g (2*x)=0)
  (hS: ∀x∈S,0<x) (O:Finset ℝ) (da:O⊆S) (hO1: ∀x∈O,g x=1)
  (h8:8≤O.card): ∃D⊆O,D.card=5∧AddDissociated (D:Set ℝ):=by
 by_contra m6
 simp only [not_exists,not_and] at m6
 obtain ⟨Q,hQO,hQ⟩:=Qz h8
 set o:=Q.orderEmbOfFin hQ with d60
 have fk: ∀i,o i∈O:=fun i=>hQO (Q.orderEmbOfFin_mem hQ i)
 have ov: ∀i,o i∈S:=fun i=>da (fk i)
 have el: ∀i,g (o i)=1:=fun i=>hO1 _ (fk i)
 refine kE (λ i↦ o i) (hS _ (ov 0)) o.strictMono ?_ ?_
 ·intro i j k l m hij hjk hkl hlm
  have h1:o i<o j:=o.strictMono hij
  have h2:o j<o k:=o.strictMono hjk
  have h3:o k<o l:=o.strictMono hkl
  have h4:o l<o m:=o.strictMono hlm
  have np:({o i,o j,o k,o l,o m}:Finset ℝ)⊆O:=by
   intro x hx
   simp only [Qp,Qu] at hx
   rcases hx with rfl| rfl| rfl| rfl| rfl<;>exact fk _
  have f9:=np.trans da
  refine vh (hS _ (ov i)) h1 h2 h3 h4 ?_ (m6 _ np (kr h1 h2 h3 h4))
  intro t u ht hu a6
  have hg:=congrArg g a6
  rw [gsum t (ht.trans f9),gsum u (hu.trans f9)] at hg
  have ek: ∀w⊆({o i,o j,o k,o l,o m}:Finset ℝ),
    ∑x∈w,g x=(w.card:ZMod 2):=by
   intro w hw
   rw [QL rfl (g:=fun _=>(1:ZMod 2)) (λ x hx↦ hO1 x (np (hw hx)))]
   simp
  rw [ek t ht,ek u hu] at hg
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hg
 ·intro i j h
  have:=g2 (o i) (ov i)
  rw [←h,el j] at this
  exact QV this
lemma wO (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:14≤S.card):
  ∃D⊆S,D.card=5∧AddDissociated (D:Set ℝ):=by
 classical
 obtain ⟨g,gsum,g2,⟨s0,i4,gs0⟩,f6⟩:=
  wN S hS (Q0.1 (by omega))
 by_cases h7:7≤(S.filter (λ x↦ g x=0)).card
 ·obtain ⟨D,nj,g9,aa⟩:=
   wP _ (λ x hx↦ hS x (Qi _ _ hx)) h7
  obtain ⟨hd,a8,f9⟩:=w8 gsum i4 gs0 nj aa
  exact ⟨insert s0 D,f9,by rw [a8,g9],hd⟩
 ·obtain ⟨D,hDO,g9,aa⟩:=yp gsum g2 hS _ (Qi _ _)
   (λ x hx↦ (Qb.1 hx).2) (by omega)
  exact ⟨D,hDO.trans (Qi _ _),g9,aa⟩
end Erdos963Le63
namespace Erdos963Le127
open Erdos963Le63
lemma yB (S:Finset ℝ) (χ:Submodule.span ℤ (S:Set ℝ)→+ZMod 2):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧(∀x∈S,g (2*x)=0)∧
   ∀x (hx:x∈S),g x=χ ⟨x,Qq hx⟩:=by
 classical
 let g:ℝ→ZMod 2:=fun x=>
  if h:x∈Submodule.span ℤ (S:Set ℝ) then χ ⟨x,h⟩ else 0
 have gM: ∀x (h:x∈Submodule.span ℤ (S:Set ℝ)),g x=χ ⟨x,h⟩:=fun x h=>dif_pos h
 have gadd: ∀x y,x∈Submodule.span ℤ (S:Set ℝ)→y∈Submodule.span ℤ (S:Set ℝ)→
   g (x+y)=g x+g y:=by
  intro x y hx hy
  rw [gM x hx,gM y hy,gM (x+y) (Zr _ hx hy),←χ.map_add]
  rfl
 refine ⟨g, ?_, ?_,λ x hx↦ gM x _⟩
 ·intro t
  induction t using Finset.induction_on with
  |empty=>
   intro _
   rw [Finset.sum_empty,Finset.sum_empty,gM 0 (ZR _)]
   exact χ.map_zero
  |insert a t ha ih=>
   intro ht
   have bz:a∈S:=ht (Qn a t)
   have or:t⊆S:=(QN a t).trans ht
   have je: ∑x∈t,x∈Submodule.span ℤ (S:Set ℝ):=
    ZU _ λ x hx↦ Qq (or hx)
   rw [Qm ha,Qm ha,
    gadd a _ (Qq bz) je,ih or]
 ·intro x hx
  have oo:x∈Submodule.span ℤ (S:Set ℝ):=Qq hx
  rw [two_mul,gadd x x oo oo]
  generalize g x=z
  revert z
  decide
lemma x6 (S:Finset ℝ) (χ:Submodule.span ℤ (S:Set ℝ)→+ZMod 2)
  (m:Submodule.span ℤ (S:Set ℝ)) (hm:χ m=1):
  ∃x,∃hx:x∈S,χ ⟨x,Qq hx⟩=1:=by
 by_contra m6
 push Not at m6
 have rm: ∀x (hx:x∈(S:Set ℝ)),χ ⟨x,Qq hx⟩=0:=by
  intro x hx
  have h1:=m6 x hx
  generalize χ ⟨x,Qq hx⟩=z at h1⊢
  revert z
  decide
 have nn: ∀y (hy:y∈Submodule.span ℤ (S:Set ℝ)),χ ⟨y,hy⟩=0:=by
  intro y hy
  induction hy using Submodule.span_induction with
  |mem x hx=>exact rm x hx
  |zero=>exact χ.map_zero
  |add x y hx hy ihx ihy=>
   have:(⟨x+y,Zr _ hx hy⟩:Submodule.span ℤ (S:Set ℝ))=
     ⟨x,hx⟩+⟨y,hy⟩:=rfl
   rw [this,χ.map_add,ihx,ihy,ZB]
  |smul a x hx ih=>
   have:(⟨a•x,ZS _ a hx⟩:Submodule.span ℤ (S:Set ℝ))=
     a•(⟨x,hx⟩:Submodule.span ℤ (S:Set ℝ)):=rfl
   rw [this,map_zsmul,ih,smul_zero]
 have:=nn m.1 m.2
 rw [hm] at this
 exact QV this
lemma yx (z:ZMod 2):z=0∨z=1:=by
 revert z
 decide
lemma xo (S:Finset ℝ) (g:ℝ→ZMod 2):
  (S.filter (λ x↦ g x=0)).card+(S.filter (λ x↦ g x=1)).card=S.card:=by
 classical
 have h:=Ql (s:=S) (λ x↦ g x=0)
 have hO':S.filter (λ x↦ ¬g x=0)=S.filter (λ x↦ g x=1):=by
  ext x
  simp only [Qb]
  constructor
  ·rintro ⟨hx,h⟩
   exact ⟨hx,(yx (g x)).resolve_left h⟩
  ·rintro ⟨hx,h⟩
   refine ⟨hx, ?_⟩
   rw [h]
   decide
 rw [hO'] at h
 exact h
lemma xs {mu:ℝ→ZMod 2} {S:Finset ℝ}
  (msum: ∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x) (hS: ∀x∈S,0<x)
  (t5:14≤(S.filter (λ x↦ mu x=0)).card) (o:ℝ) (ho:o∈S) (gy:mu o=1):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=by
 obtain ⟨D,nj,g9,aa⟩:=
  wO _ (λ x hx↦ hS x (Qi _ _ hx)) t5
 obtain ⟨hd,a8,f9⟩:=w8 msum ho gy nj aa
 exact ⟨insert o D,f9,by rw [a8,g9],hd⟩
lemma wM {lam mu:ℝ→ZMod 2} {S:Finset ℝ}
  (lsum: ∀t⊆S,lam (∑x∈t,x)= ∑x∈t,lam x) (l2: ∀x∈S,lam (2*x)=0)
  (msum: ∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x) (hS: ∀x∈S,0<x)
  (O:Finset ℝ) (da:O⊆S) (hO: ∀x∈O,lam x=1) (h15:15≤O.card)
  (x0 y0:ℝ) (n8:x0∈O) (s6:y0∈O) (f8:mu x0≠mu y0):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=by
 classical
 set P0:=O.filter (λ x↦ mu x=0) with hP0
 set P1:=O.filter (λ x↦ mu x=1) with cz
 have f6:P0.card+P1.card=O.card:=xo O mu
 have c6: ∃a∈O,mu a=0:=by
  rcases yx (mu x0) with h| h
  ·exact ⟨x0,n8,h⟩
  ·rcases yx (mu y0) with h'| h'
   ·exact ⟨y0,s6,h'⟩
   ·exact absurd (h.trans h'.symm) f8
 have b96: ∃a∈O,mu a=1:=by
  rcases yx (mu x0) with h| h
  ·rcases yx (mu y0) with h'| h'
   ·exact absurd (h.trans h'.symm) f8
   ·exact ⟨y0,s6,h'⟩
  ·exact ⟨x0,n8,h⟩
 have lmsum: ∀t⊆S,(lam+mu) (∑x∈t,x)= ∑x∈t,(lam+mu) x:=by
  intro t ht
  simp only [ZK,Finset.sum_add_distrib,lsum t ht,msum t ht]
 by_cases h8:8≤P0.card
 ·obtain ⟨D,ds,g9,aa⟩:=yp lsum l2 hS P0
   ((Qi _ _).trans da) (λ x hx↦ hO x (Qi _ _ hx)) h8
  obtain ⟨o,fk,gy⟩:=b96
  have u8: ∀x∈D,mu x=0:=fun x hx=>(Qb.1 (ds hx)).2
  have sy:o∉D:=fun h=>by
   have:=u8 o h
   rw [gy] at this
   exact QV this
  refine ⟨insert o D,Qe (da fk)
   (ds.trans ((Qi _ _).trans da)), ?_, ?_⟩
  ·rw [Finset.card_insert_of_notMem sy,g9]
  ·exact yg msum (ds.trans ((Qi _ _).trans da))
    (da fk) u8 gy aa
 ·have il:8≤P1.card:=by omega
  obtain ⟨D,ds,g9,aa⟩:=yp lsum l2 hS P1
   ((Qi _ _).trans da) (λ x hx↦ hO x (Qi _ _ hx)) il
  obtain ⟨o,fk,gy⟩:=c6
  have u8: ∀x∈D,(lam+mu) x=0:=by
   intro x hx
   have h1:=(Qb.1 (ds hx)).2
   have h2:=hO x (Qi _ _ (ds hx))
   simp only [ZK,h1,h2]
   decide
  have el:(lam+mu) o=1:=by
   simp only [ZK,hO o fk,gy,ZB]
  have sy:o∉D:=fun h=>by
   have:=u8 o h
   rw [el] at this
   exact QV this
  refine ⟨insert o D,Qe (da fk)
   (ds.trans ((Qi _ _).trans da)), ?_, ?_⟩
  ·rw [Finset.card_insert_of_notMem sy,g9]
  ·exact yg lmsum (ds.trans ((Qi _ _).trans da))
    (da fk) u8 el aa
theorem vq (S:Finset ℝ) (hS: ∀x∈S,0<x) (c6:S.Nonempty):
  (∃u:ℝ,0<u∧(∀x∈S,∃k:ℤ,0<k∧x=k*u)∧
    ∃x∈S,∃k:ℤ,Odd k∧x=k*u)∨
   ∃lam:ℝ→ZMod 2,(∀t⊆S,lam (∑x∈t,x)= ∑x∈t,lam x)∧
    (∀x∈S,lam (2*x)=0)∧(∃o∈S,lam o=1)∧
    ∃mu:ℝ→ZMod 2,(∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x)∧
     ((∃x∈S,∃y∈S,lam x=1∧lam y=1∧mu x≠mu y)∨
      ((∀x∈S,lam x=1→mu x=0)∧ ∃o∈S,mu o=1)):=by
 classical
 set M:=Submodule.span ℤ (S:Set ℝ) with hM
 have:Module.Finite ℤ M:=ZA ℤ S.finite_toSet
 obtain ⟨n,bas⟩:=Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=M)
 obtain ⟨s,hs⟩:=c6
 have mh:s∈M:=Qq hs
 let c:Fin n→(M→+ZMod 2):=fun i=>
  (Int.castAddHom (ZMod 2)).comp
   ((Finsupp.applyAddHom i).comp bas.repr.toLinearMap.toAddMonoidHom)
 have hcv: ∀i (m:M),c i m=((bas.repr m i:ℤ):ZMod 2):=fun i m=>rfl
 have mo: ∀i j,c i (bas j)=if j=i then 1 else 0:=by
  intro i j
  rw [hcv,bas.repr_self,Finsupp.single_apply]
  split_ifs<;>simp
 rcases Nat.lt_or_ge n 2 with hn| hn
 ·
  left
  have bv:n=1:=by
   rcases Nat.lt_or_ge n 1 with h0| h1
   ·exfalso
    have hn0:n=0:=by omega
    subst hn0
    have:(⟨s,mh⟩:M)=0:=by
     rw [←bas.sum_repr ⟨s,mh⟩]
     simp
    exact (Zu (hS s hs)) (congrArg Subtype.val this)
   ·omega
  subst bv
  set u0:ℝ:=((bas 0:M):ℝ) with j9
  have fu: ∀x (hx:x∈M),x=((bas.repr ⟨x,hx⟩ 0:ℤ):ℝ)*u0:=by
   intro x hx
   have h:=bas.sum_repr ⟨x,hx⟩
   rw [Fin.sum_univ_one] at h
   have h':=congrArg Subtype.val h
   simp only [Submodule.coe_smul] at h'
   rw [zsmul_eq_mul] at h'
   exact h'.symm
  have a90:u0≠0:=by
   intro h0
   have:=fu s mh
   rw [h0,mul_zero] at this
   exact (Zu (hS s hs)) this
  obtain ⟨x1,am,us⟩:=x6 S (c 0) (bas 0) (by rw [mo];simp)
  rw [hcv] at us
  have n9:Odd (bas.repr ⟨x1,Qq am⟩ 0):=
   (ZMod.intCast_eq_one_iff_odd).1 us
  rcases QO a90 with b95| eh
  ·refine ⟨-u0,by linarith, ?_,⟨x1,am,-(bas.repr ⟨x1,Qq am⟩ 0),
    n9.neg, ?_⟩⟩
   ·intro x hx
    refine ⟨-(bas.repr ⟨x,Qq hx⟩ 0), ?_, ?_⟩
    ·have h1:=fu x (Qq hx)
     have h2:=hS x hx
     by_contra hk
     push Not at hk
     have ci:(0:ℝ)≤((bas.repr ⟨x,Qq hx⟩ 0:ℤ):ℝ):=by
      exact_mod_cast (by omega:(0:ℤ)≤bas.repr ⟨x,Qq hx⟩ 0)
     have:=mul_nonpos_of_nonneg_of_nonpos ci b95.le
     linarith
    ·have h1:=fu x (Qq hx)
     push_cast
     linarith
   ·have h1:=fu x1 (Qq am)
    push_cast
    linarith
  ·refine ⟨u0,eh, ?_,⟨x1,am,bas.repr ⟨x1,Qq am⟩ 0,n9,
    fu x1 _⟩⟩
   intro x hx
   refine ⟨bas.repr ⟨x,Qq hx⟩ 0, ?_,fu x _⟩
   have h1:=fu x (Qq hx)
   have h2:=hS x hx
   by_contra hk
   push Not at hk
   have ji:((bas.repr ⟨x,Qq hx⟩ 0:ℤ):ℝ)≤0:=by exact_mod_cast hk
   have:=mul_nonpos_of_nonpos_of_nonneg ji eh.le
   linarith
 ·
  right
  let i0:Fin n:=⟨0,by omega⟩
  let i1:Fin n:=⟨1,by omega⟩
  have c01:i1≠i0:=by simp [i0,i1,Fin.ext_iff]
  obtain ⟨lam,lsum,l2,lval⟩:=yB S (c i0)
  obtain ⟨xl,om,b77⟩:=x6 S (c i0) (bas i0) (by rw [mo];simp)
  have rh:lam xl=1:=by rw [lval xl om];exact b77
  refine ⟨lam,lsum,l2,⟨xl,om,rh⟩, ?_⟩
  by_cases u6: ∃i:Fin n,∃x,∃hx:x∈S,∃y,∃hy:y∈S,lam x=1∧lam y=1∧
    c i ⟨x,Qq hx⟩≠c i ⟨y,Qq hy⟩
  ·obtain ⟨i,x,hx,y,hy,ia,oz,f8⟩:=u6
   obtain ⟨mu,msum,-,mval⟩:=yB S (c i)
   exact ⟨mu,msum,Or.inl ⟨x,hx,y,hy,ia,oz,by rw [mval x hx,mval y hy];exact f8⟩⟩
  ·push Not at u6
   rcases yx (c i1 ⟨xl,Qq om⟩) with h0| h1
   ·
    obtain ⟨mu,msum,-,mval⟩:=yB S (c i1)
    obtain ⟨o,ho,hoc⟩:=x6 S (c i1) (bas i1) (by rw [mo];simp)
    refine ⟨mu,msum,Or.inr ⟨λ x hx ia↦ ?_,o,ho,by rw [mval o ho];exact hoc⟩⟩
    rw [mval x hx,u6 i1 x hx xl om ia rh,h0]
   ·
    obtain ⟨mu,msum,-,mval⟩:=yB S (c i0+c i1)
    obtain ⟨o,ho,hoc⟩:=x6 S (c i0+c i1) (bas i0)
     (by rw [AddMonoidHom.add_apply,mo,mo,ZJ rfl,Z9 (Ne.symm c01)];simp)
    refine ⟨mu,msum,Or.inr ⟨λ x hx ia↦ ?_,o,ho,by rw [mval o ho];exact hoc⟩⟩
    rw [mval x hx,AddMonoidHom.add_apply,u6 i1 x hx xl om ia rh,h1]
    have hl:=ia
    rw [lval x hx] at hl
    rw [hl]
    decide
theorem wg (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:32≤S.card):
  (∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ))∨
   ∃u:ℝ,0<u∧(∀x∈S,∃k:ℤ,0<k∧x=k*u)∧
    ∃x∈S,∃k:ℤ,Odd k∧x=k*u:=by
 rcases vq S hS (Q0.1 (by omega)) with c03|
   ⟨lam,lsum,l2,⟨o,ho,hlo⟩,mu,msum,hmu⟩
 ·exact Or.inr c03
 left
 by_cases t5:14≤(S.filter (λ x↦ lam x=0)).card
 ·exact xs lsum hS t5 o ho hlo
 have hOc:19≤(S.filter (λ x↦ lam x=1)).card:=by
  have:=xo S lam
  omega
 rcases hmu with ⟨x,hx,y,hy,ia,oz,f8⟩| ⟨b99,o',ho',c00⟩
 ·exact wM lsum l2 msum hS _ (Qi _ _)
   (λ z hz↦ (Qb.1 hz).2) (by omega) x y (Qb.2 ⟨hx,ia⟩)
   (Qb.2 ⟨hy,oz⟩) f8
 ·have f9:S.filter (λ x↦ lam x=1)⊆S.filter (λ x↦ mu x=0):=fun z hz=>
   Qb.2                ⟨(Qb.1                hz).1,
    b99 z (Qb.1 hz).1 (Qb.1 hz).2⟩
  exact xs msum hS ((by omega:14≤19).trans (hOc.trans
   (Qo f9))) o' ho' c00
end Erdos963Le127
namespace Erdos963Le127
def qS (F:Finset ℤ) (e:ℤ→ℤ):Prop:=
 (∀x∈F,e x= -1∨e x=0∨e x=1)∧(∃x∈F,e x≠0)∧ ∑x∈F,e x*x=0
def Indep (F:Finset ℤ):Prop:= ∀e,¬qS F e
lemma Indep.mono {F G:Finset ℤ} (h:F⊆G) (hG:Indep G):Indep F:=by
 classical
 intro e he
 apply hG (λ x↦ if x∈F then e x else 0)
 obtain ⟨h1,⟨x,hx,n8⟩,h3⟩:=he
 refine ⟨λ y _↦ ?_,⟨x,h hx,by simp [hx,n8]⟩, ?_⟩
 ·by_cases hy:y∈F
  ·simp [hy,h1 y hy]
  ·simp [hy]
 ·have: ∑x∈G,(if x∈F then e x else 0)*x= ∑x∈F,e x*x:=by
   simp only [ite_mul,zero_mul]
   rw [Zo,Zi.2 h]
  rw [this,h3]
lemma xr {F:Finset ℤ} {e:ℤ→ℤ} (h1: ∀x∈F,e x= -1∨e x=0∨e x=1):
  |∑x∈F,e x| ≤F.card:=by
 calc|∑x∈F,e x| ≤ ∑x∈F,|e x| :=Finset.abs_sum_le_sum_abs _ _
  _≤ ∑x∈F,(1:ℤ):=Finset.sum_le_sum λ x hx↦ by
    rcases h1 x hx with h| h| h<;>simp [h]
  _=F.card:=by simp
lemma sum_mul_sub (F:Finset ℤ) (e:ℤ→ℤ) (c:ℤ):
  ∑x∈F,e x*(x-c)= ∑x∈F,e x*x-(∑x∈F,e x)*c:=by
 rw [ZC,←Za]
 exact QL rfl λ x _↦ by ring
lemma yH {F:Finset ℤ} {e:ℤ→ℤ} {r:ℤ} (hr:r=1∨r=5)
  (hF: ∀x∈F,x%8=r) (hc:F.card≤7) (he:qS F e): ∑x∈F,e x=0:=by
 obtain ⟨h1,-,h3⟩:=he
 have bw:(8:ℤ)∣ ∑x∈F,e x*(x-r):=
  Zp λ x hx↦ QS (by have:=hF x hx;omega) _
 rw [sum_mul_sub,h3] at bw
 have a8:(F.card:ℤ)≤7:=by exact_mod_cast hc
 have hb:=abs_le.1 ((xr h1).trans a8)
 rcases hr with rfl| rfl<;>omega
lemma yt (M:ℕ): ¬(2:ℤ)^(M+1)∣2^M:=by
 intro h
 have eh:(0:ℤ)<2^M:=by positivity
 have:=Int.le_of_dvd eh h
 rw [Z4] at this
 linarith
def Split (M:ℕ) (A B:Finset ℤ):Prop:=
 (∀x∈A,∀y∈A,(2:ℤ)^(M+1)∣x-y)∧(∀x∈B,∀y∈B,(2:ℤ)^(M+1)∣x-y)∧
  ∀x∈A,∀y∈B,(2:ℤ)^(M+1)∣y-x-2^M
lemma Split.symm {M:ℕ} {A B:Finset ℤ} (h:Split M A B):Split M B A:=by
 obtain ⟨h1,h2,h3⟩:=h
 refine ⟨h2,h1,λ x hx y hy↦ ?_⟩
 have h:=h3 y hy x hx
 have e:y-x-2^M= -(x-y-2^M)-2^(M+1):=by ring
 rw [e]
 exact QH (dvd_neg.2 h) dvd_rfl
lemma zY {M:ℕ} {b:ℤ} (h: ¬(2:ℤ)^(M+1)∣2^M*b):Odd b:=by
 rcases Int.even_or_odd b with ⟨k,hk⟩| hb
 ·exfalso
  apply h
  rw [hk,Z4]
  exact ⟨k,by ring⟩
 ·exact hb
lemma yI {M:ℕ} {b:ℤ} (hb:Odd b):(2:ℤ)^(M+1)∣2^M*b-2^M:=by
 obtain ⟨k,rfl⟩:=hb
 rw [Z4]
 exact ⟨k,by ring⟩
lemma xR (C:Finset ℤ) (x0 y0:ℤ) (n8:x0∈C) (s6:y0∈C) (c6:x0≠y0):
  ∃M:ℕ,∃A B:Finset ℤ,A∪B=C∧Disjoint A B∧x0∈A∧B.Nonempty∧
   Split M A B:=by
 classical
 have ib: ∃M:ℕ,∃x∈C,¬(2:ℤ)^(M+1)∣x-x0:=by
  refine ⟨(y0-x0).natAbs,y0,s6,λ h↦ ?_⟩
  have dh:y0-x0≠0:=sub_ne_zero.2 (Ne.symm c6)
  have h1:=Int.le_of_dvd (abs_pos.2 dh) ((dvd_abs _ _).2 h)
  have h2:(y0-x0).natAbs+1<2^((y0-x0).natAbs+1):=ZQ
  have h3:((y0-x0).natAbs:ℤ)+1<2^((y0-x0).natAbs+1):=by exact_mod_cast h2
  rw [Int.abs_eq_natAbs] at h1
  linarith
 let M:=Nat.find ib
 have hM: ∃x∈C,¬(2:ℤ)^(M+1)∣x-x0:=ZF ib
 have j0: ∀x∈C,(2:ℤ)^M∣x-x0:=by
  intro x hx
  rcases QZ M with h0| eh
  ·rw [h0,pow_zero]
   exact one_dvd _
  ·have ax:M-1<M:=Nat.sub_lt eh one_pos
   have:=Nat.find_min ib ax
   push Not at this
   have h':=this x hx
   rwa [Nat.sub_add_cancel eh] at h'
 refine ⟨M,C.filter (λ x↦ (2:ℤ)^(M+1)∣x-x0),
  C.filter (λ x↦ ¬(2:ℤ)^(M+1)∣x-x0),Zc _ _,
  Finset.disjoint_filter_filter_not _ _ _,Qb.2 ⟨n8,by simp⟩, ?_, ?_⟩
 ·obtain ⟨x,hx,hxd⟩:=hM
  exact ⟨x,Qb.2 ⟨hx,hxd⟩⟩
 ·refine ⟨λ x hx y hy↦ ?_,λ x hx y hy↦ ?_,λ x hx y hy↦ ?_⟩
  ·rw [Qb] at hx hy
   have:=QH hx.2 hy.2
   rwa [sub_sub_sub_cancel_right] at this
  ·rw [Qb] at hx hy
   obtain ⟨a,ha⟩:=j0 x hx.1
   obtain ⟨b,hb⟩:=j0 y hy.1
   have hao:Odd a:=zY (by rw [←ha];exact hx.2)
   have mq:Odd b:=zY (by rw [←hb];exact hy.2)
   have e:x-y=(2^M*a-2^M)-(2^M*b-2^M):=by linarith
   rw [e]
   exact QH (yI hao) (yI mq)
  ·rw [Qb] at hx hy
   obtain ⟨b,hb⟩:=j0 y hy.1
   have mq:Odd b:=zY (by rw [←hb];exact hy.2)
   have e:y-x-2^M=(2^M*b-2^M)-(x-x0):=by linarith
   rw [e]
   exact QH (yI mq) hx.2
lemma yD {F:Finset ℤ} {a b:ℤ} {M:ℕ} {r:ℤ} (hr:r=1∨r=5)
  (ap: ∀x∈insert b F,x%8=r) (f6:(insert b F).card≤7)
  (hF: ∀x∈F,(2:ℤ)^(M+1)∣x-a) (hb:(2:ℤ)^(M+1)∣b-a-2^M)
  (hbF:b∉F) (fw:Indep F):Indep (insert b F):=by
 intro e he
 have hs:=yH hr ap f6 he
 obtain ⟨h1,⟨x,hx,n8⟩,h3⟩:=he
 have h4: ∑x∈insert b F,e x*(x-a)=0:=by
  rw [sum_mul_sub,h3,hs]
  ring
 rw [Qm hbF] at h4 h3
 have hdF:(2:ℤ)^(M+1)∣ ∑x∈F,e x*(x-a):=
  Zp λ x hx↦ QS (hF x hx) _
 have hd:(2:ℤ)^(M+1)∣e b*(b-a):=by
  have:e b*(b-a)= - ∑x∈F,e x*(x-a):=by linarith
  rw [this]
  exact hdF.neg_right
 have hba: ¬(2:ℤ)^(M+1)∣b-a:=fun h=>by
  apply yt M
  have:=QH h hb
  rwa [show b-a-(b-a-2^M)=(2:ℤ)^M by ring] at this
 have heb:e b=0:=by
  rcases h1 b (Qn b F) with h| h| h
  ·exfalso
   rw [h,neg_one_mul] at hd
   exact hba (dvd_neg.1 hd)
  ·exact h
  ·exfalso
   rw [h,one_mul] at hd
   exact hba hd
 apply fw e
 refine ⟨λ y hy↦ h1 y (Qg hy), ?_, ?_⟩
 ·rcases Qp.1 hx with rfl| m8
  ·exact absurd heb n8
  ·exact ⟨x,m8,n8⟩
 ·rw [heb,zero_mul,Z3] at h3
  exact h3
lemma card_four {a b c d:ℤ} (b9:a≠b) (g8:a≠c) (i8:a≠d) (c7:b≠c)
  (i5:b≠d) (d5:c≠d):({a,b,c,d}:Finset ℤ).card=4:=by
 rw [Finset.card_insert_of_notMem (by simp [b9,g8,i8]),
  Finset.card_insert_of_notMem (by simp [c7,i5]),Ze d5]
lemma yJ {a b c:ℤ} (b9:a≠b) (g8:a≠c) (c7:b≠c):
  ({a,b,c}:Finset ℤ).card=3:=by
 rw [Finset.card_insert_of_notMem (by simp [b9,g8]),Ze c7]
lemma v8 {a b c r:ℤ} (hr:r=1∨r=5) (ha:a%8=r) (hb:b%8=r)
  (hc:c%8=r) (b9:a≠b) (g8:a≠c) (c7:b≠c):Indep {a,b,c}:=by
 intro e he
 have ap: ∀x∈({a,b,c}:Finset ℤ),x%8=r:=by
  intro x hx
  simp only [Qp,Qu] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 have hs:=yH hr ap (by rw [yJ b9 g8 c7];norm_num) he
 obtain ⟨h1,⟨x,hx,n8⟩,h3⟩:=he
 have hnz:e a≠0∨e b≠0∨e c≠0:=by
  simp only [Qp,Qu] at hx
  rcases hx with rfl| rfl| rfl
  ·exact Or.inl n8
  ·exact Or.inr (Or.inl n8)
  ·exact Or.inr (Or.inr n8)
 rw [Qm (by simp [b9,g8]),Qm (by simp [c7]),
  QG] at hs h3
 have ea:=h1 a (by simp)
 have eb:=h1 b (by simp)
 have ec:=h1 c (by simp)
 rcases ea with ea| ea| ea<;>rcases eb with eb| eb| eb<;>rcases ec with ec| ec| ec<;>
  simp only [ea,eb,ec] at hs h3 hnz<;>omega
lemma wh {w x y z r:ℤ} (hr:r=1∨r=5) (hw:w%8=r) (hx:x%8=r)
  (hy:y%8=r) (hz:z%8=r) (h1:w<x) (h2:x<y) (h3:y<z)
  (hq:w+z≠x+y):Indep {w,x,y,z}:=by
 intro e he
 have ap: ∀v∈({w,x,y,z}:Finset ℤ),v%8=r:=by
  intro v hv
  simp only [Qp,Qu] at hv
  rcases hv with rfl| rfl| rfl| rfl<;>assumption
 have hs:=yH hr ap
  (by rw [card_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];norm_num)
  he
 obtain ⟨ff,⟨v,hv,aw⟩,hv3⟩:=he
 have hnz:e w≠0∨e x≠0∨e y≠0∨e z≠0:=by
  simp only [Qp,Qu] at hv
  rcases hv with rfl| rfl| rfl| rfl
  ·exact Or.inl aw
  ·exact Or.inr (Or.inl aw)
  ·exact Or.inr (Or.inr (Or.inl aw))
  ·exact Or.inr (Or.inr (Or.inr aw))
 rw [Qm (by simp;omega),Qm (by simp;omega),
  Qm (by simp;omega),QG] at hs hv3
 have ew:=ff w (by simp)
 have ex:=ff x (by simp)
 have ey:=ff y (by simp)
 have ez:=ff z (by simp)
 rcases ew with ew| ew| ew<;>rcases ex with ex| ex| ex<;>rcases ey with ey| ey| ey<;>
  rcases ez with ez| ez| ez<;>simp only [ew,ex,ey,ez] at hs hv3 hnz<;>omega
lemma yY {T:Finset ℤ} {r:ℤ} (hr:r=1∨r=5) (hT: ∀x∈T,x%8=r)
  (h5:5≤T.card): ∃G⊆T,G.card=4∧Indep G:=by
 obtain ⟨T5,hT5,hc5⟩:=Qz h5
 set s:=T5.orderEmbOfFin hc5 with hs
 have hm: ∀i,s i∈T:=fun i=>hT5 (T5.orderEmbOfFin_mem hc5 i)
 have ae:s 0<s 1:=s.strictMono (by decide)
 have b6:s 1<s 2:=s.strictMono (by decide)
 have b8:s 2<s 3:=s.strictMono (by decide)
 have j6:s 3<s 4:=s.strictMono (by decide)
 by_cases hq:s 0+s 3=s 1+s 2
 ·refine ⟨{s 0,s 1,s 2,s 4}, ?_,card_four (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega),wh hr (hT _ (hm 0)) (hT _ (hm 1)) (hT _ (hm 2))
   (hT _ (hm 4)) ae b6 (by omega) (by omega)⟩
  intro v hv
  simp only [Qp,Qu] at hv
  rcases hv with rfl| rfl| rfl| rfl<;>exact hm _
 ·refine ⟨{s 0,s 1,s 2,s 3}, ?_,card_four (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega),wh hr (hT _ (hm 0)) (hT _ (hm 1)) (hT _ (hm 2))
   (hT _ (hm 3)) ae b6 b8 hq⟩
  intro v hv
  simp only [Qp,Qu] at hv
  rcases hv with rfl| rfl| rfl| rfl<;>exact hm _
lemma yw {D:Finset ℤ} {q r r':ℤ} (eg:(r=1∧r'=5)∨(r=5∧r'=1))
  (hD: ∀x∈D,x%8=r) (hq:q%8=r') (f6:D.card≤5) (fw:Indep D)
  (o8: ¬Indep (insert q D)):
  ∃d:ℤ→ℤ,(∀x∈D,d x= -1∨d x=0∨d x=1)∧q= ∑x∈D,d x*x∧
   (∑x∈D,d x=5∨ ∑x∈D,d x= -3):=by
 have hqD:q∉D:=fun h=>by
  have:=hD q h
  omega
 unfold Indep at o8
 push Not at o8
 obtain ⟨e,h1,⟨x,hx,n8⟩,h3⟩:=o8
 rw [Qm hqD] at h3
 have p6:e q≠0:=by
  intro h0
  apply fw e
  refine ⟨λ y hy↦ h1 y (Qg hy), ?_, ?_⟩
  ·rcases Qp.1 hx with rfl| m8
   ·exact absurd h0 n8
   ·exact ⟨x,m8,n8⟩
  ·rw [h0,zero_mul,Z3] at h3
   exact h3
 have gl: ∀y∈D,e y= -1∨e y=0∨e y=1:=
  λ y hy↦ h1 y (Qg hy)
 have bw:(8:ℤ)∣ ∑y∈D,e y*(y-r):=
  Zp λ y hy↦ QS (by have:=hD y hy;omega) _
 rw [sum_mul_sub] at bw
 have a8:(D.card:ℤ)≤5:=by exact_mod_cast f6
 have hb:=abs_le.1 ((xr gl).trans a8)
 refine ⟨λ y↦ -(e q)*e y,λ y hy↦ ?_, ?_, ?_⟩
 ·rcases h1 q (Qn q D) with h| h| h
  ·rcases gl y hy with h'| h'| h'<;>simp [h,h']
  ·exact absurd h p6
  ·rcases gl y hy with h'| h'| h'<;>simp [h,h']
 ·have a6: ∑y∈D,-(e q)*e y*y= -(e q)* ∑y∈D,e y*y:=by
   rw [Finset.mul_sum]
   exact QL rfl λ y _↦ by ring
  rw [a6]
  rcases h1 q (Qn q D) with h| h| h
  ·rw [h] at h3⊢
   linarith
  ·exact absurd h p6
  ·rw [h] at h3⊢
   linarith
 ·have a6: ∑y∈D,-(e q)*e y= -(e q)* ∑y∈D,e y:=by
   rw [Finset.mul_sum]
  rw [a6]
  rcases h1 q (Qn q D) with h| h| h
  ·rw [h] at h3⊢
   rcases eg with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩<;>omega
  ·exact absurd h p6
  ·rw [h] at h3⊢
   rcases eg with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩<;>omega
lemma yq {F:Finset ℤ} {d:ℤ→ℤ} (hc:F.card=5)
  (h1: ∀x∈F,d x= -1∨d x=0∨d x=1) (hs: ∑x∈F,d x=5):
  ∑x∈F,d x*x= ∑x∈F,x:=by
 have g6: ∀x∈F,0≤1-d x:=fun x hx=>by rcases h1 x hx with h| h| h<;>omega
 have hz: ∑x∈F,(1-d x)=0:=by
  rw [Za,hs]
  simp [hc]
 have j0:=(Finset.sum_eq_zero_iff_of_nonneg g6).1 hz
 exact QL rfl λ x hx↦ by
  have:=j0 x hx
  rw [show d x=1 by omega,one_mul]
lemma zW {M:ℕ} {x:ℤ} (h:(2:ℤ)^(M+1)∣x):(2:ℤ)^M∣x:=
 (pow_dvd_pow 2 (Nat.le_succ M)).trans h
lemma xf {M:ℕ} {x:ℤ} (h:(2:ℤ)^(M+1)∣x-2^M):
  ¬(2:ℤ)^(M+1)∣x:=fun h'=>by
 apply yt M
 have:=QH h' h
 rwa [show x-(x-2^M)=(2:ℤ)^M by ring] at this
lemma w6 {A B:Finset ℤ} {M:ℕ} {r r' a q g1 g2 g3 g4 b1 b2:ℤ}
  (eg:(r=1∧r'=5)∨(r=5∧r'=1))
  (go: ∀x∈A,x%8=r) (me: ∀x∈B,x%8=r) (hq8:q%8=r')
  (p7:Split M A B) (d4:Disjoint A B) (ha:a∈A)
  (cn:insert g4 ({g1,g2,g3}:Finset ℤ)⊆A)
  (b6:g1≠g2) (d6:g1≠g3) (t5:g1≠g4) (b8:g2≠g3) (t4:g2≠g4)
  (j6:g3≠g4) (ig:Indep (insert g4 ({g1,g2,g3}:Finset ℤ)))
  (s9:b1∈B) (ie:b2∈B) (ny:b1≠b2)
  (o8: ∀b∈B,¬Indep (insert q (insert b (insert g4 ({g1,g2,g3}:Finset ℤ))))):
  (2:ℤ)^M∣q+3*a∧((2:ℤ)^(M+1)∣q+3*a→
   q+(g2+g3+g4)=0∨q+(g1+g3+g4)=0∨q+(g1+g2+g4)=0∨
    q+(g1+g2+g3)=0):=by
 set G:=insert g4 ({g1,g2,g3}:Finset ℤ) with dj
 have hr:r=1∨r=5:=by rcases eg with ⟨h,-⟩| ⟨h,-⟩<;>simp [h]
 have d9:G.card=4:=by
  rw [dj,Finset.card_insert_of_notMem (by simp [Ne.symm t5,Ne.symm t4,Ne.symm j6]),
   yJ b6 d6 b8]
 have d67: ∑x∈G,x=g4+(g1+(g2+g3)):=by
  rw [dj,Qm (by simp [Ne.symm t5,Ne.symm t4,Ne.symm j6]),
   Qm (by simp [b6,d6]),Zb b8]
 have key: ∀b∈B,∃d:ℤ→ℤ,(∀x∈insert b G,d x= -1∨d x=0∨d x=1)∧
   q= ∑x∈insert b G,d x*x∧
    (∑x∈insert b G,d x=5∨ ∑x∈insert b G,d x= -3):=by
  intro b hb
  have cx:b∉G:=fun h=>Qa.1 d4 (cn h) hb
  have ap: ∀x∈insert b G,x%8=r:=by
   intro x hx
   rcases Qp.1 hx with rfl| m8
   ·exact me x hb
   ·exact go x (cn m8)
  have fw:Indep (insert b G):=
   yD hr ap (by rw [Finset.card_insert_of_notMem cx,d9];norm_num)
    (λ x hx↦ p7.1 x (cn hx) a ha) (p7.2.2 a ha b hb) cx ig
  exact yw eg ap hq8 (by rw [Finset.card_insert_of_notMem cx,d9]) fw
   (o8 b hb)
 obtain ⟨b,hb,d,j4,hdq,mm⟩: ∃b∈B,∃d:ℤ→ℤ,
   (∀x∈insert b G,d x= -1∨d x=0∨d x=1)∧q= ∑x∈insert b G,d x*x∧
    ∑x∈insert b G,d x= -3:=by
  obtain ⟨d1,h1a,h1b,ui⟩:=key b1 s9
  obtain ⟨d2,h2a,h2b,uh⟩:=key b2 ie
  rcases ui with h5| h3
  ·rcases uh with h5'| ag
   ·exfalso
    have a40:b1∉G:=fun h=>Qa.1 d4 (cn h) s9
    have a39:b2∉G:=fun h=>Qa.1 d4 (cn h) ie
    have e1:=h1b.trans
     (yq (by rw [Finset.card_insert_of_notMem a40,d9]) h1a h5)
    have e2:=h2b.trans
     (yq (by rw [Finset.card_insert_of_notMem a39,d9]) h2a h5')
    rw [Qm a40] at e1
    rw [Qm a39] at e2
    exact ny (by linarith)
   ·exact ⟨b2,ie,d2,h2a,h2b,ag⟩
  ·exact ⟨b1,s9,d1,h1a,h1b,h3⟩
 have cx:b∉G:=fun h=>Qa.1 d4 (cn h) hb
 have hqa:q+3*a= ∑x∈insert b G,d x*(x-a):=by
  rw [sum_mul_sub,mm,←hdq]
  ring
 have tq:(2:ℤ)^(M+1)∣ ∑x∈G,d x*(x-a):=
  Zp λ x hx↦ QS (p7.1 x (cn hx) a ha) _
 have a34:=p7.2.2 a ha b hb
 refine ⟨?_,λ g5↦ ?_⟩
 ·rw [hqa,Qm cx]
  refine QP (QS ?_ _) (zW tq)
  have:=QP (zW a34) (dvd_refl ((2:ℤ)^M))
  rwa [sub_add_cancel] at this
 ·rw [hqa,Qm cx] at g5
  have cv:(2:ℤ)^(M+1)∣d b*(b-a):=by
   have:=QH g5 tq
   rwa [add_sub_cancel_right] at this
  have gs:=xf a34
  have j5:d b=0:=by
   rcases j4 b (Qn b G) with h| h| h
   ·exfalso
    rw [h,neg_one_mul] at cv
    exact gs (dvd_neg.1 cv)
   ·exact h
   ·exfalso
    rw [h,one_mul] at cv
    exact gs cv
  rw [Qm cx,j5,zero_mul,Z3] at hdq
  rw [Qm cx,j5,Z3] at mm
  rw [dj,Qm (by simp [Ne.symm t5,Ne.symm t4,Ne.symm j6]),
   Qm (by simp [b6,d6]),Zb b8] at hdq mm
  have e1:=j4 g1 (by simp [dj])
  have e2:=j4 g2 (by simp [dj])
  have e3:=j4 g3 (by simp [dj])
  have e4:=j4 g4 (by simp [dj])
  rcases e1 with e1| e1| e1<;>rcases e2 with e2| e2| e2<;>
   rcases e3 with e3| e3| e3<;>rcases e4 with e4| e4| e4<;>
   simp only [e1,e2,e3,e4] at hdq mm<;>omega
lemma wH {c1 c2 c3 d1 d2 d3:ℤ} (b6:c1≠c2) (d6:c1≠c3) (b8:c2≠c3)
  (k12:d1≠d2) (k13:d1≠d3) (k23:d2≠d3)
  (n11:c1≠d1) (n12:c1≠d2) (n13:c1≠d3) (n21:c2≠d1) (n22:c2≠d2)
  (n23:c2≠d3) (n31:c3≠d1) (n32:c3≠d2) (n33:c3≠d3)
  (e1:c2+c3=d1+d2∨c2+c3=d1+d3∨c2+c3=d2+d3)
  (e2:c1+c3=d1+d2∨c1+c3=d1+d3∨c1+c3=d2+d3)
  (e3:c1+c2=d1+d2∨c1+c2=d1+d3∨c1+c2=d2+d3):False:=by
 omega
lemma yX {c1 c2 c3 c4 s:ℤ} (b8:c2≠c3) (t4:c2≠c4) (j6:c3≠c4)
  (e1:s=c1+c2∨s=c1+c3∨s=c2+c3)
  (e2:s=c1+c2∨s=c1+c4∨s=c2+c4)
  (e3:s=c1+c3∨s=c1+c4∨s=c3+c4)
  (e4:s=c2+c3∨s=c2+c4∨s=c3+c4):
  (c1+c2=s∧c3+c4=s)∨(c1+c3=s∧c2+c4=s)∨(c1+c4=s∧c2+c3=s):=by
 omega
lemma wm {c1 c2 c3 c4 s t:ℤ} (so:s≠t)
  (hs:(c1+c2=s∧c3+c4=s)∨(c1+c3=s∧c2+c4=s)∨(c1+c4=s∧c2+c3=s))
  (ht:(c1+c2=t∧c3+c4=t)∨(c1+c3=t∧c2+c4=t)∨(c1+c4=t∧c2+c3=t)):
  False:=by
 omega
lemma wj {M:ℕ} {v a p p' x:ℤ} (hv:(2:ℤ)^(M+1)∣v-3*a)
  (hp:(2:ℤ)^(M+1)∣p-a) (cu:(2:ℤ)^(M+1)∣p'-a)
  (hx:(2:ℤ)^(M+1)∣x-a-2^M):v≠p+p'+x:=by
 intro h
 apply yt M
 have h1:=QP (QP hp cu) hx
 have h2:=QH hv h1
 rw [h,show p+p'+x-3*a-(p-a+(p'-a)+(x-a-2^M))=(2:ℤ)^M by ring]
  at h2
 exact h2
lemma vx {M:ℕ} {v a x1 x2 x3:ℤ} (hv:(2:ℤ)^(M+1)∣v-3*a)
  (h1:(2:ℤ)^(M+1)∣x1-a-2^M) (h2:(2:ℤ)^(M+1)∣x2-a-2^M)
  (h3:(2:ℤ)^(M+1)∣x3-a-2^M):v≠x1+x2+x3:=by
 intro h
 apply yt M
 have h4:=QP (QP h1 h2) h3
 have h5:=QH hv h4
 have h6:(2:ℤ)^(M+1)∣2*2^M:=⟨1,by rw [Z4];ring⟩
 have h7:=QH h5 h6
 rw [h,show x1+x2+x3-3*a-(x1-a-2^M+(x2-a-2^M)+(x3-a-2^M))-
  2*2^M=(2:ℤ)^M by ring] at h7
 exact h7
lemma zJ {s:Finset ℤ} (h:2≤ s.card):
  ∃a b,a∈s∧b∈s∧a≠b:=by
 obtain ⟨t,oq,gv⟩:=Qz h
 set f:=t.orderEmbOfFin gv
 have hm: ∀i,f i∈s:=fun i=>oq (t.orderEmbOfFin_mem gv i)
 exact ⟨f 0,f 1,hm 0,hm 1,(f.strictMono (by decide:(0:Fin 2)<1)).ne⟩
lemma y9 {s:Finset ℤ} (h:3≤ s.card):
  ∃a b c,a∈s∧b∈s∧c∈s∧a≠b∧a≠c∧b≠c:=by
 obtain ⟨t,oq,gv⟩:=Qz h
 set f:=t.orderEmbOfFin gv
 have hm: ∀i,f i∈s:=fun i=>oq (t.orderEmbOfFin_mem gv i)
 have ae:f 0<f 1:=f.strictMono (by decide)
 have b6:f 1<f 2:=f.strictMono (by decide)
 exact ⟨f 0,f 1,f 2,hm 0,hm 1,hm 2,ae.ne,(ae.trans b6).ne,b6.ne⟩
lemma yF {s:Finset ℤ} (h:4≤ s.card):
  ∃a b c d,a∈s∧b∈s∧c∈s∧d∈s∧a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧
   c≠d:=by
 obtain ⟨t,oq,gv⟩:=Qz h
 set f:=t.orderEmbOfFin gv
 have hm: ∀i,f i∈s:=fun i=>oq (t.orderEmbOfFin_mem gv i)
 have ae:f 0<f 1:=f.strictMono (by decide)
 have b6:f 1<f 2:=f.strictMono (by decide)
 have b8:f 2<f 3:=f.strictMono (by decide)
 exact ⟨f 0,f 1,f 2,f 3,hm 0,hm 1,hm 2,hm 3,by omega,by omega,by omega,by omega,
  by omega,by omega⟩
def vk (X:Finset ℤ) (v:ℤ):Prop:=
 ∀g1 g2 g3 g4:ℤ,g1≠g2→ g1≠g3→ g1≠g4→ g2≠g3→ g2≠g4→ g3≠g4→
  insert g4 ({g1,g2,g3}:Finset ℤ)⊆X→Indep (insert g4 ({g1,g2,g3}:Finset ℤ))→
   v=g2+g3+g4∨v=g1+g3+g4∨v=g1+g2+g4∨v=g1+g2+g3
lemma zV {X:Finset ℤ} {g1 g2 g3 g4:ℤ} (h1:g1∈X) (h2:g2∈X)
  (h3:g3∈X) (h4:g4∈X):insert g4 ({g1,g2,g3}:Finset ℤ)⊆X:=by
 intro y hy
 simp only [Qp,Qu] at hy
 rcases hy with rfl| rfl| rfl| rfl<;>assumption
lemma yn {X Y:Finset ℤ} {M:ℕ} {r a p1 p2 p3 x:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈X∪Y,y%8=r) (p7:Split M X Y) (d4:Disjoint X Y) (ha:a∈X)
  (bu:p1∈X) (bn:p2∈X) (dl:p3∈X) (hx:x∈Y) (b6:p1≠p2) (d6:p1≠p3)
  (b8:p2≠p3):Indep (insert x ({p1,p2,p3}:Finset ℤ)):=by
 have hxP:x∉({p1,p2,p3}:Finset ℤ):=by
  simp only [Qp,Qu]
  rintro (rfl| rfl| rfl)<;>exact Qa.1 d4 ‹_› hx
 have ap: ∀y∈insert x ({p1,p2,p3}:Finset ℤ),y%8=r:=fun y hy=>
  h8 y (Zf.2 (by
   simp only [Qp,Qu] at hy
   rcases hy with rfl| rfl| rfl| rfl
   ·exact Or.inr hx
   ·exact Or.inl bu
   ·exact Or.inl bn
   ·exact Or.inl dl))
 refine yD hr ap ?_ ?_ (p7.2.2 a ha x hx) hxP
  (v8 hr (h8 _ (Qj _ bu)) (h8 _ (Qj _ bn))
   (h8 _ (Qj _ dl)) b6 d6 b8)
 ·rw [Finset.card_insert_of_notMem hxP,yJ b6 d6 b8]
  norm_num
 ·intro y hy
  simp only [Qp,Qu] at hy
  rcases hy with rfl| rfl| rfl
  ·exact p7.1 _ bu a ha
  ·exact p7.1 _ bn a ha
  ·exact p7.1 _ dl a ha
lemma qt {X Y:Finset ℤ} {M:ℕ} {r a v:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈X∪Y,y%8=r) (p7:Split M X Y) (d4:Disjoint X Y) (ha:a∈X)
  (hXc:X.card≤4) (hYc:Y.card≤4) (hc:6≤X.card+Y.card) (hv:vk (X∪Y) v)
  (hE:(2:ℤ)^(M+1)∣v-3*a):False:=by
 have hX: ∀y∈X,(2:ℤ)^(M+1)∣y-a:=fun y hy=>p7.1 y hy a ha
 have hY: ∀y∈Y,(2:ℤ)^(M+1)∣y-a-2^M:=fun y hy=>p7.2.2 a ha y hy
 have c6: ∀x∈X,∀y∈Y,x≠y:=fun x hx y hy h=>by
  rw [h] at hx
  exact Qa.1 d4 hx hy
 have instX: ∀p1 p2 p3 x,p1∈X→p2∈X→p3∈X→x∈Y→p1≠p2→p1≠p3→
   p2≠p3→v=p1+p2+p3:=by
  intro p1 p2 p3 x h1 h2 h3 hx b6 d6 b8
  have hi:=yn hr h8 p7 d4 ha h1 h2 h3 hx b6 d6 b8
  have:=hv p1 p2 p3 x b6 d6 (c6 _ h1 _ hx) b8 (c6 _ h2 _ hx) (c6 _ h3 _ hx)
   (zV (Qj _ h1) (Qj _ h2)
    (Qj _ h3) (Qh _ hx)) hi
  have e1:=wj hE (hX _ h2) (hX _ h3) (hY _ hx)
  have e2:=wj hE (hX _ h1) (hX _ h3) (hY _ hx)
  have e3:=wj hE (hX _ h1) (hX _ h2) (hY _ hx)
  omega
 have b86:=p7.symm
 have il: ∀y∈Y∪X,y%8=r:=fun y hy=>h8 y (by rwa [QI])
 have instY: ∀p1 p2 p3 x,p1∈Y→p2∈Y→p3∈Y→x∈X→p1≠p2→p1≠p3→
   p2≠p3→v-x=p2+p3∨v-x=p1+p3∨v-x=p1+p2:=by
  intro p1 p2 p3 x h1 h2 h3 hx b6 d6 b8
  have hi:=yn hr il b86 d4.symm h1 h1 h2 h3 hx b6 d6 b8
  have:=hv p1 p2 p3 x b6 d6 (c6 _ hx _ h1).symm b8 (c6 _ hx _ h2).symm
   (c6 _ hx _ h3).symm
   (zV (Qh _ h1) (Qh _ h2)
    (Qh _ h3) (Qj _ hx)) hi
  have e:=vx hE (hY _ h1) (hY _ h2) (hY _ h3)
  omega
 by_cases h4:4≤X.card
 ·obtain ⟨c1,c2,c3,c4,h1,h2,h3,im,b6,d6,t5,b8,t4,j6⟩:=yF h4
  obtain ⟨x,hx⟩:Y.Nonempty:=Q0.1 (by omega)
  have e1:=instX c1 c2 c3 x h1 h2 h3 hx b6 d6 b8
  have e2:=instX c1 c2 c4 x h1 h2 im hx b6 t5 t4
  omega
 by_cases h3:3≤X.card
 ·obtain ⟨c1,c2,c3,h1,h2,ag,b6,d6,b8⟩:=y9 h3
  obtain ⟨d1,d2,d3,k1,k2,k3,k12,k13,k23⟩:=y9 (by omega:3≤Y.card)
  have ev:=instX c1 c2 c3 d1 h1 h2 ag k1 b6 d6 b8
  have f1:=instY d1 d2 d3 c1 k1 k2 k3 h1 k12 k13 k23
  have f2:=instY d1 d2 d3 c2 k1 k2 k3 h2 k12 k13 k23
  have f3:=instY d1 d2 d3 c3 k1 k2 k3 ag k12 k13 k23
  exact wH b6 d6 b8 k12 k13 k23 (c6 _ h1 _ k1) (c6 _ h1 _ k2) (c6 _ h1 _ k3)
   (c6 _ h2 _ k1) (c6 _ h2 _ k2) (c6 _ h2 _ k3) (c6 _ ag _ k1) (c6 _ ag _ k2)
   (c6 _ ag _ k3) (by omega) (by omega) (by omega)
 ·obtain ⟨y1,y2,j1,j2,j12⟩:=zJ (by omega:2≤X.card)
  obtain ⟨c1,c2,c3,c4,h1,h2,ag,im,b6,d6,t5,b8,t4,j6⟩:=
   yF (by omega:4≤Y.card)
  have m1:=yX (c1:=c1) (s:=v-y1) b8 t4 j6
   (by have:=instY c1 c2 c3 y1 h1 h2 ag j1 b6 d6 b8;omega)
   (by have:=instY c1 c2 c4 y1 h1 h2 im j1 b6 t5 t4;omega)
   (by have:=instY c1 c3 c4 y1 h1 ag im j1 d6 t5 j6;omega)
   (by have:=instY c2 c3 c4 y1 h2 ag im j1 b8 t4 j6;omega)
  have m2:=yX (c1:=c1) (s:=v-y2) b8 t4 j6
   (by have:=instY c1 c2 c3 y2 h1 h2 ag j2 b6 d6 b8;omega)
   (by have:=instY c1 c2 c4 y2 h1 h2 im j2 b6 t5 t4;omega)
   (by have:=instY c1 c3 c4 y2 h1 ag im j2 d6 t5 j6;omega)
   (by have:=instY c2 c3 c4 y2 h2 ag im j2 b8 t4 j6;omega)
  exact wm (by omega) m1 m2
lemma qh {A A1 A2:Finset ℤ} {M:ℕ} {r v a1:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈A,y%8=r) (hU:A1∪A2=A) (d4:Disjoint A1 A2) (bj:a1∈A1)
  (p7:Split M A1 A2) (ui:A1.card≤4) (uh:A2.card≤4) (hc:6≤A.card)
  (hv:vk A v):False:=by
 have f6:A1.card+A2.card=A.card:=by
  rw [←hU,Qk d4]
 have il: ∀y∈A1∪A2,y%8=r:=by rw [hU];exact h8
 have ee:vk (A1∪A2) v:=by rw [hU];exact hv
 have j0: ∀y∈A1∪A2,(2:ℤ)^M∣y-a1:=by
  intro y hy
  rcases Zf.1 hy with hy| hy
  ·exact zW (p7.1 y hy a1 bj)
  ·have:=QP (zW (p7.2.2 a1 bj y hy)) (dvd_refl ((2:ℤ)^M))
   rwa [sub_add_cancel] at this
 have hvM:(2:ℤ)^M∣v-3*a1:=by
  have key: ∃p1 p2 p3 x,p1∈A1∪A2∧p2∈A1∪A2∧p3∈A1∪A2∧x∈A1∪A2∧
    p1≠p2∧p1≠p3∧p1≠x∧p2≠p3∧p2≠x∧p3≠x∧
    Indep (insert x ({p1,p2,p3}:Finset ℤ)):=by
   have c6: ∀y∈A1,∀z∈A2,y≠z:=fun y hy z hz h=>by
    rw [h] at hy
    exact Qa.1 d4 hy hz
   by_cases h3:3≤A1.card
   ·obtain ⟨p1,p2,p3,k1,k2,k3,k12,k13,k23⟩:=y9 h3
    obtain ⟨x,hx⟩:A2.Nonempty:=Q0.1 (by omega)
    exact ⟨p1,p2,p3,x,Qj _ k1,Qj _ k2,
     Qj _ k3,Qh _ hx,k12,k13,c6 _ k1 _ hx,k23,
     c6 _ k2 _ hx,c6 _ k3 _ hx,
     yn hr il p7 d4 bj k1 k2 k3 hx k12 k13 k23⟩
   ·obtain ⟨p1,p2,p3,k1,k2,k3,k12,k13,k23⟩:=
     y9 (by omega:3≤A2.card)
    have se: ∀y∈A2∪A1,y%8=r:=fun y hy=>il y (by rwa [QI])
    exact ⟨p1,p2,p3,a1,Qh _ k1,Qh _ k2,
     Qh _ k3,Qj _ bj,k12,k13,
     (c6 _ bj _ k1).symm,k23,(c6 _ bj _ k2).symm,(c6 _ bj _ k3).symm,
     yn hr se p7.symm d4.symm k1 k1 k2 k3 bj k12 k13 k23⟩
  obtain ⟨p1,p2,p3,x,k1,k2,k3,kx,k12,k13,k1x,k23,k2x,k3x,hi⟩:=key
  have:=ee p1 p2 p3 x k12 k13 k1x k23 k2x k3x (zV k1 k2 k3 kx) hi
  have d1:=j0 _ k1
  have d2:=j0 _ k2
  have d3:=j0 _ k3
  have dx:=j0 _ kx
  rcases this with h| h| h| h<;>rw [h]
  ·have:=QP (QP d2 d3) dx
   rwa [show p2-a1+(p3-a1)+(x-a1)=p2+p3+x-3*a1 by ring] at this
  ·have:=QP (QP d1 d3) dx
   rwa [show p1-a1+(p3-a1)+(x-a1)=p1+p3+x-3*a1 by ring] at this
  ·have:=QP (QP d1 d2) dx
   rwa [show p1-a1+(p2-a1)+(x-a1)=p1+p2+x-3*a1 by ring] at this
  ·have:=QP (QP d1 d2) d3
   rwa [show p1-a1+(p2-a1)+(p3-a1)=p1+p2+p3-3*a1 by ring] at this
 by_cases hE:(2:ℤ)^(M+1)∣v-3*a1
 ·exact qt hr il p7 d4 bj ui uh (by omega) ee hE
 ·obtain ⟨a2,tj⟩:A2.Nonempty:=Q0.1 (by omega)
  obtain ⟨o,ho⟩:=hvM
  have ou:Odd o:=zY (by rw [←ho];exact hE)
  have h1:(2:ℤ)^(M+1)∣v-3*a1-2^M:=by rw [ho];exact yI ou
  have h2:=p7.2.2 a1 bj a2 tj
  have h3:(2:ℤ)^(M+1)∣2*2^M:=⟨1,by rw [Z4];ring⟩
  have hE':(2:ℤ)^(M+1)∣v-3*a2:=by
   have:=QH (QH h1 (QS h2 3)) h3
   rwa [show v-3*a1-2^M-3*(a2-a1-2^M)-2*2^M=v-3*a2 by ring]
    at this
  have se: ∀y∈A2∪A1,y%8=r:=fun y hy=>il y (by rwa [QI])
  have b79:vk (A2∪A1) v:=by rw [QI];exact ee
  exact qt hr se p7.symm d4.symm tj uh ui (by omega) b79 hE'
lemma yv {T:Finset ℤ} {r:ℤ} (hr:r=1∨r=5) (hT: ∀x∈T,x%8=r)
  (h5:5≤T.card): ∃g1 g2 g3 g4:ℤ,g1≠g2∧g1≠g3∧g1≠g4∧g2≠g3∧g2≠g4∧
   g3≠g4∧insert g4 ({g1,g2,g3}:Finset ℤ)⊆T∧
    Indep (insert g4 ({g1,g2,g3}:Finset ℤ)):=by
 obtain ⟨G,hGT,d9,ig⟩:=yY hr hT h5
 obtain ⟨g1,g2,g3,g4,h1,h2,h3,h4,b6,d6,t5,b8,t4,j6⟩:=
  yF (by omega:4≤G.card)
 have f9:insert g4 ({g1,g2,g3}:Finset ℤ)⊆G:=zV h1 h2 h3 h4
 have p6:insert g4 ({g1,g2,g3}:Finset ℤ)=G:=Qw f9 (by
  rw [d9,Finset.card_insert_of_notMem (by simp [Ne.symm t5,Ne.symm t4,Ne.symm j6]),
   yJ b6 d6 b8])
 exact ⟨g1,g2,g3,g4,b6,d6,t5,b8,t4,j6,p6▸hGT,p6▸ig⟩
lemma xD (a b c d:ℤ):({a,b,c,d}:Finset ℤ).card≤4:=
 (Zq _ _).trans (ZV Finset.card_le_three)
lemma xv {W X Y:Finset ℤ} {M:ℕ} {r:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈X∪Y,y%8=r) (p7:Split M X Y) (d4:Disjoint X Y) (rt:Y.Nonempty)
  (hW:X∪Y⊆W) (m6: ∀F⊆W,F.card=6→ ¬Indep F)
  (ch: ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D):X.card≤7:=by
 by_contra h
 push Not at h
 obtain ⟨D,ij,g9,hDi⟩:=ch X ((Finset.subset_union_left).trans hW) (by omega)
 obtain ⟨b,hb⟩:=rt
 obtain ⟨a,ha⟩:D.Nonempty:=Q0.1 (by omega)
 have hbD:b∉D:=fun h=>Qa.1 d4 (ij h) hb
 have ap: ∀x∈insert b D,x%8=r:=by
  intro x hx
  rcases Qp.1 hx with rfl| m8
  ·exact h8 x (Qh _ hb)
  ·exact h8 x (Qj _ (ij m8))
 have hi:=yD hr ap (by rw [Finset.card_insert_of_notMem hbD,g9];norm_num)
  (λ x hx↦ p7.1 x (ij hx) a (ij ha)) (p7.2.2 a (ij ha) b hb) hbD hDi
 refine m6 (insert b D) (Qe (hW (Qh _ hb))
  ((ij.trans Finset.subset_union_left).trans hW)) ?_ hi
 rw [Finset.card_insert_of_notMem hbD,g9]
lemma wF {W P Q:Finset ℤ} {r r':ℤ} (eg:(r=1∧r'=5)∨(r=5∧r'=1))
  (hP: ∀x∈P,x%8=r) (hQ: ∀x∈Q,x%8=r') (nh:P⊆W) (hQW:Q⊆W)
  (m6: ∀F⊆W,F.card=6→ ¬Indep F)
  (ch: ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D)
  (d92:10≤P.card):P.card+Q.card≤18:=by
 classical
 have hr:r=1∨r=5:=by rcases eg with ⟨h,-⟩| ⟨h,-⟩<;>simp [h]
 have b89:(r'=1∧r=5)∨(r'=5∧r=1):=by
  rcases eg with ⟨h1,h2⟩| ⟨h1,h2⟩
  ·exact Or.inr ⟨h2,h1⟩
  ·exact Or.inl ⟨h2,h1⟩
 have hPQ: ∀x∈P,x∉Q:=fun x hx hxQ=>by
  have:=hP x hx
  have:=hQ x hxQ
  rcases eg with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩<;>omega
 have ti: ∀F⊆P,F.card=5→ ∀q∈Q,¬Indep (insert q F):=by
  intro F hF r6 q hq
  have hqF:q∉F:=fun h=>hPQ q (hF h) hq
  exact m6 _ (Qe (hQW hq) (hF.trans nh))
   (by rw [Finset.card_insert_of_notMem hqF,r6])
 have a25: ∀F⊆Q,F.card=5→ ∀p∈P,¬Indep (insert p F):=by
  intro F hF r6 p hp
  have hpF:p∉F:=fun h=>hPQ p hp (hF h)
  exact m6 _ (Qe (nh hp) (hF.trans hQW))
   (by rw [Finset.card_insert_of_notMem hpF,r6])
 obtain ⟨x0,y0,n8,s6,f8⟩:=zJ (by omega:2≤P.card)
 obtain ⟨M,C1,C2,hU,ph,ut,tz,a05⟩:=xR P x0 y0 n8 s6 f8
 obtain ⟨A,B,dt,d4,p7,hBA,ab,p9⟩: ∃A B:Finset ℤ,A∪B=P∧
   Disjoint A B∧Split M A B∧B.card≤A.card∧A.Nonempty∧B.Nonempty:=by
  by_cases g6:C2.card≤C1.card
  ·exact ⟨C1,C2,hU,ph,a05,g6,⟨x0,ut⟩,tz⟩
  ·exact ⟨C2,C1,by rw [QI];exact hU,ph.symm,a05.symm,by omega,
    tz,⟨x0,ut⟩⟩
 have f6:A.card+B.card=P.card:=by rw [←dt,Qk d4]
 have rd:A⊆P:=dt▸Finset.subset_union_left
 have rc:B⊆P:=dt▸Q6
 have go: ∀x∈A,x%8=r:=fun x hx=>hP x (rd hx)
 have me: ∀x∈B,x%8=r:=fun x hx=>hP x (rc hx)
 have c33: ∀y∈A∪B,y%8=r:=by rw [dt];exact hP
 have c32: ∀y∈B∪A,y%8=r:=by rw [QI,dt];exact hP
 have ue:A.card≤7:=xv hr c33 p7 d4 p9 (dt▸nh) m6 ch
 have hB7:B.card≤7:=
  xv hr c32 p7.symm d4.symm ab (by rw [QI,dt];exact nh)
   m6 ch
 have uf:5≤A.card:=by omega
 have uc:3≤B.card:=by omega
 obtain ⟨a,ha⟩:=ab
 obtain ⟨b1,b2,s9,ie,ny⟩:=zJ (by omega:2≤B.card)
 obtain ⟨a1',a2',c10,c09,b00⟩:=zJ (by omega:2≤A.card)
 have jk: ∀q∈Q,∀g1 g2 g3 g4:ℤ,g1≠g2→ g1≠g3→ g1≠g4→ g2≠g3→
   g2≠g4→ g3≠g4→insert g4 ({g1,g2,g3}:Finset ℤ)⊆A→
   Indep (insert g4 ({g1,g2,g3}:Finset ℤ))→
   (2:ℤ)^M∣q+3*a∧((2:ℤ)^(M+1)∣q+3*a→
    q+(g2+g3+g4)=0∨q+(g1+g3+g4)=0∨q+(g1+g2+g4)=0∨
     q+(g1+g2+g3)=0):=by
  intro q hq g1 g2 g3 g4 b6 d6 t5 b8 t4 j6 cn ig
  refine w6 eg go me (hQ q hq) p7 d4 ha cn b6 d6 t5 b8 t4 j6 ig
   s9 ie ny (λ b hb↦ ti _ ?_ ?_ q hq)
  ·exact Qe (rc hb) (cn.trans rd)
  ·have cx:b∉insert g4 ({g1,g2,g3}:Finset ℤ):=
    λ h↦ Qa.1 d4 (cn h) hb
   rw [Finset.card_insert_of_notMem cx,Finset.card_insert_of_notMem
    (by simp [Ne.symm t5,Ne.symm t4,Ne.symm j6]),yJ b6 d6 b8]
 obtain ⟨g1,g2,g3,g4,b6,d6,t5,b8,t4,j6,cn,ig⟩:=
  yv hr go uf
 have th: ∀q∈Q,(2:ℤ)^M∣q+3*a:=
  λ q hq↦ (jk q hq g1 g2 g3 g4 b6 d6 t5 b8 t4 j6 cn ig).1
 set QA:=Q.filter (λ q↦ (2:ℤ)^(M+1)∣q+3*a) with hQA
 set QB:=Q.filter (λ q↦ ¬(2:ℤ)^(M+1)∣q+3*a) with hQB
 have ng:QA.card+QB.card=Q.card:=Ql _
 have d90:QA.card≤4:=by
  have f9:QA.image (λ q↦ -q)⊆
    ({g2+g3+g4,g1+g3+g4,g1+g2+g4,g1+g2+g3}:Finset ℤ):=by
   intro y hy
   obtain ⟨q,hq,rfl⟩:=Qd.1 hy
   rw [Qb] at hq
   have:=(jk q hq.1 g1 g2 g3 g4 b6 d6 t5 b8 t4 j6 cn ig).2 hq.2
   simp only [Qp,Qu]
   omega
  have:=(Qo f9).trans (xD _ _ _ _)
  rwa [Qf _ QF] at this
 have a56:(∃k1  k2 k3 k4:ℤ,k1≠k2∧k1≠k3∧k1≠k4∧k2≠k3∧k2≠k4∧k3≠k4∧
   insert k4 ({k1,k2,k3}:Finset ℤ)⊆B∧Indep (insert k4 ({k1,k2,k3}:Finset ℤ)))→
   QB.card≤4:=by
  rintro ⟨k1,k2,k3,k4,k12,k13,k14,k23,k24,k34,hKB,hKi⟩
  obtain ⟨b0,j5⟩:B.Nonempty:=⟨b1,s9⟩
  have f9:QB.image (λ q↦ -q)⊆
    ({k2+k3+k4,k1+k3+k4,k1+k2+k4,k1+k2+k3}:Finset ℤ):=by
   intro y hy
   obtain ⟨q,hq,rfl⟩:=Qd.1 hy
   rw [Qb] at hq
   have fe:=w6 eg me go (hQ q hq.1) p7.symm d4.symm j5 hKB k12 k13 k14
    k23 k24 k34 hKi c10 c09 b00 (λ a' a9↦ ti _ (Qe (rd a9)
     (hKB.trans rc)) (by
      have haK:a'∉insert k4 ({k1,k2,k3}:Finset ℤ):=
       λ h↦ Qa.1 d4 a9 (hKB h)
      rw [Finset.card_insert_of_notMem haK,Finset.card_insert_of_notMem
       (by simp [Ne.symm k14,Ne.symm k24,Ne.symm k34]),yJ k12 k13 k23]) q hq.1)
   have g5:(2:ℤ)^(M+1)∣q+3*b0:=by
    obtain ⟨o,ho⟩:=th q hq.1
    have ou:Odd o:=zY (by rw [←ho];exact hq.2)
    have e1:(2:ℤ)^(M+1)∣q+3*a-2^M:=by rw [ho];exact yI ou
    have e2:=p7.2.2 a ha b0 j5
    have e3:(2:ℤ)^(M+1)∣4*2^M:=⟨2,by rw [Z4];ring⟩
    have:=QP (QP e1 (QS e2 3)) e3
    rwa [show q+3*a-2^M+3*(b0-a-2^M)+4*2^M=q+3*b0 by ring]
     at this
   have:=fe.2 g5
   simp only [Qp,Qu]
   omega
  have:=(Qo f9).trans (xD _ _ _ _)
  rwa [Qf _ QF] at this
 by_cases es:6≤A.card
 ·
  have a57:QA=  ∅ :=by
   by_contra c6
   obtain ⟨q,hq⟩:=Zh.2 c6
   rw [Qb] at hq
   obtain ⟨u0,v0,j9,aw,i9⟩:=zJ (by omega:2≤A.card)
   obtain ⟨MA,A1,A2,pm,hdA,a03,b10,rj⟩:=xR A u0 v0 j9 aw i9
   have a82:A1⊆A:=pm▸Finset.subset_union_left
   have a81:A2⊆A:=pm▸Q6
   have b13: ∀y∈A1∪A2,y%8=r:=by rw [pm];exact go
   have b12: ∀y∈A2∪A1,y%8=r:=by rw [QI,pm];exact go
   have hgc: ∀X Y:Finset ℤ,X⊆A→Y⊆A→Disjoint X Y→Y.Nonempty→
     (∀y∈X∪Y,y%8=r)→Split MA X Y→X.card≤4:=by
    intro X Y hXA hYA tl rt a44 sp
    by_contra hX
    push Not at hX
    have hX8: ∀x∈X,x%8=r:=fun x hx=>a44 x (Qj _ hx)
    obtain ⟨G4,gt,ry,c22⟩:=yY hr hX8 (by omega)
    obtain ⟨x,hx⟩:=rt
    obtain ⟨z0,ce⟩:G4.Nonempty:=Q0.1 (by omega)
    have sk:x∉G4:=fun h=>Qa.1 tl (gt h) hx
    have a96: ∀y∈insert x G4,y%8=r:=by
     intro y hy
     rcases Qp.1 hy with rfl| al
     ·exact a44 y (Qh _ hx)
     ·exact hX8 y (gt al)
    have gk:=yD hr a96 (by rw [Finset.card_insert_of_notMem sk,ry];norm_num)
     (λ y hy↦ sp.1 y (gt hy) z0 (gt ce)) (sp.2.2 z0 (gt ce) x hx) sk c22
    have tp:insert x G4⊆A:=Qe (hYA hx) (gt.trans hXA)
    have rs:b1∉insert x G4:=fun h=>Qa.1 d4 (tp h) s9
    have a95: ∀y∈insert b1 (insert x G4),y%8=r:=by
     intro y hy
     rcases Qp.1 hy with rfl| al
     ·exact me y s9
     ·exact go y (tp al)
    have gj:=yD hr a95
     (by rw [Finset.card_insert_of_notMem rs,Finset.card_insert_of_notMem sk,ry]
         norm_num)
     (λ y hy↦ p7.1 y (tp hy) a ha) (p7.2.2 a ha b1 s9) rs gk
    refine m6 _ (Qe (nh (rc s9)) ((tp.trans rd).trans nh)) ?_ gj
    rw [Finset.card_insert_of_notMem rs,Finset.card_insert_of_notMem sk,ry]
   have c31:=hgc A1 A2 a82 a81 hdA b10 b13 rj
   have c30:=hgc A2 A1 a81 a82 hdA.symm ⟨u0,a03⟩ b12 rj.symm
   have hv:vk A (-q):=by
    intro k1 k2 k3 k4 k12 k13 k14 k23 k24 k34 hKA hKi
    have:=(jk q hq.1 k1 k2 k3 k4 k12 k13 k14 k23 k24 k34 hKA hKi).2 hq.2
    omega
   exact qh hr go pm hdA a03 rj c31 c30 es hv
  have d65:QA.card=0:=by rw [a57,QE]
  by_cases hBG: ∃k1 k2 k3 k4:ℤ,k1≠k2∧k1≠k3∧k1≠k4∧k2≠k3∧k2≠k4∧
    k3≠k4∧insert k4 ({k1,k2,k3}:Finset ℤ)⊆B∧
     Indep (insert k4 ({k1,k2,k3}:Finset ℤ))
  ·have:=a56 hBG
   omega
  ·
   have hB4:B.card≤4:=by
    by_contra h
    push Not at h
    exact hBG (yv hr me (by omega))
   by_contra rr
   push Not at rr
   obtain ⟨D,ik,g9,hDi⟩:=ch Q hQW (by omega)
   have tn: ∀q∈Q,(2:ℤ)^(M+1)∣q+3*a-2^M:=by
    intro q hq
    have hqB:q∈QB:=by
     rw [Qb]
     refine ⟨hq,λ hd↦ ?_⟩
     have:q∈QA:=Qb.2 ⟨hq,hd⟩
     rw [a57] at this
     exact Finset.notMem_empty q this
    obtain ⟨o,ho⟩:=th q hq
    have ou:Odd o:=zY (by rw [←ho];exact (Qb.1 hqB).2)
    rw [ho]
    exact yI ou
   obtain ⟨d0,cw⟩:D.Nonempty:=Q0.1 (by omega)
   have bo: ∀x∈D,x%8=r':=fun x hx=>hQ x (ik hx)
   have hZ: ∀p∈P,p≠ ∑x∈D,x→(2:ℤ)^(M+1)∣p+3*d0:=by
    intro p hp b92
    obtain ⟨d,j4,hdp,mm⟩:=yw b89 bo (hP p hp) (by omega) hDi
     (a25 D ik g9 p hp)
    rcases mm with h5| h3
    ·exact absurd (hdp.trans (yq g9 j4 h5)) b92
    ·have p6:p+3*d0= ∑x∈D,d x*(x-d0):=by
      rw [sum_mul_sub,h3,←hdp]
      ring
     rw [p6]
     refine Zp λ x hx↦ QS ?_ _
     have:=QH (tn x (ik hx)) (tn d0 (ik cw))
     rwa [show x+3*a-2^M-(d0+3*a-2^M)=x-d0 by ring] at this
   obtain ⟨p1,bu,hp1ne⟩: ∃p∈A,p≠ ∑x∈D,x:=by
    obtain ⟨u,v,hu,hv,i9⟩:=zJ (by omega:2≤A.card)
    by_cases m9:u= ∑x∈D,x
    ·exact ⟨v,hv,λ h↦ i9 (m9.trans h.symm)⟩
    ·exact ⟨u,hu,m9⟩
   obtain ⟨p2,bn,hp2ne⟩: ∃p∈B,p≠ ∑x∈D,x:=by
    by_cases m9:b1= ∑x∈D,x
    ·exact ⟨b2,ie,λ h↦ ny (m9.trans h.symm)⟩
    ·exact ⟨b1,s9,m9⟩
   have z1:=hZ p1 (rd bu) hp1ne
   have z2:=hZ p2 (rc bn) hp2ne
   apply xf (p7.2.2 p1 bu p2 bn)
   have:=QH z2 z1
   rwa [show p2+3*d0-(p1+3*d0)=p2-p1 by ring] at this
 ·
  have d96:A.card=5:=by omega
  have nl:B.card=5:=by omega
  have:=a56 (yv hr me (by omega))
  omega
theorem kJ (W:Finset ℤ) (hW: ∀w∈W,w%4=1)
  (ch: ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D) (hc:19≤W.card):
  ∃F⊆W,F.card=6∧Indep F:=by
 classical
 by_contra m6
 push Not at m6
 have hPQ:(W.filter (λ w↦ w%8=1)).card+(W.filter (λ w↦ w%8=5)).card=
   W.card:=by
  have h:=Ql (s:=W) (λ w↦ w%8=1)
  have p6:W.filter (λ w↦ ¬w%8=1)=W.filter (λ w↦ w%8=5):=by
   ext w
   simp only [Qb]
   constructor
   ·rintro ⟨hw,h⟩
    exact ⟨hw,by have:=hW w hw;omega⟩
   ·rintro ⟨hw,h⟩
    exact ⟨hw,by omega⟩
  rw [p6] at h
  exact h
 have hP8: ∀x∈W.filter (λ w↦ w%8=1),x%8=1:=
  λ x hx↦ (Qb.1 hx).2
 have hQ8: ∀x∈W.filter (λ w↦ w%8=5),x%8=5:=
  λ x hx↦ (Qb.1 hx).2
 by_cases ft:10≤(W.filter (λ w↦ w%8=1)).card
 ·have:=wF (Or.inl ⟨rfl,rfl⟩) hP8 hQ8 (Qi _ _)
   (Qi _ _) m6 ch ft
  omega
 ·have:=wF (Or.inr ⟨rfl,rfl⟩) hQ8 hP8 (Qi _ _)
   (Qi _ _) m6 ch (by omega)
  omega
lemma zU {F:Finset ℤ} {f:ℤ→ℝ} (o7:Set.InjOn f F) {T:Finset ℝ}
  (hT:T⊆F.image f): ∑x∈T,x= ∑w∈F,(if f w∈T then f w else 0):=by
 classical
 rw [←Finset.sum_filter]
 have hTe:T=(F.filter (λ w↦ f w∈T)).image f:=by
  ext x
  constructor
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Qd.1 (hT hx)
   exact Qd.2 ⟨w,Qb.2 ⟨hw,hx⟩,rfl⟩
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Qd.1 hx
   exact (Qb.1 hw).2
 conv_lhs=>rw [hTe]
 rw [Zj (λ w hw w' r4 h↦ o7 (Qb.1 hw).1
  (Qb.1 r4).1 h)]
lemma yr {F:Finset ℤ} {f:ℤ→ℝ} {s:ℤ→ℤ} {c:ℝ} (hc:c≠0)
  (hs: ∀w∈F,s w=1∨s w= -1) (hf: ∀w∈F,f w=((s w*w:ℤ):ℝ)*c)
  (o7:Set.InjOn f F):Indep F↔AddDissociated ((F.image f:Finset ℝ):Set ℝ):=by
 classical
 constructor
 ·intro fw
  by_contra gx
  rw [not_addDissociated_iff_exists_disjoint] at gx
  obtain ⟨t,u,ht,hu,c8,c6,a6⟩:=gx
  rw [Q9] at ht hu
  apply fw (λ w↦ s w*((if f w∈t then 1 else 0)-(if f w∈u then 1 else 0)))
  refine ⟨λ w hw↦ ?_, ?_, ?_⟩
  ·have gs: ¬(f w∈t∧f w∈u):=fun h=>Qa.1 c8 h.1 h.2
   rcases hs w hw with h| h<;>by_cases h1:f w∈t<;>by_cases h2:f w∈u<;>
    simp_all
  ·by_contra j0
   push Not at j0
   apply c6
   have f9: ∀x,x∈t↔x∈u:=by
    intro x
    constructor
    ·intro hx
     obtain ⟨w,hw,rfl⟩:=Qd.1 (ht hx)
     have:=j0 w hw
     by_contra ol
     rcases hs w hw with h| h<;>simp [h,hx,ol] at this
    ·intro hx
     obtain ⟨w,hw,rfl⟩:=Qd.1 (hu hx)
     have:=j0 w hw
     by_contra mf
     rcases hs w hw with h| h<;>simp [h,hx,mf] at this
   ext x
   exact f9 x
  ·have h1:=zU o7 ht
   have h2:=zU o7 hu
   have key:((∑w∈F,s w*((if f w∈t then 1 else 0)-(if f w∈u then 1 else 0))*w:
     ℤ):ℝ)*c= ∑x∈t,x- ∑x∈u,x:=by
    rw [h1,h2,←Za]
    push_cast
    rw [ZC]
    refine QL rfl λ w hw↦ ?_
    rw [hf w hw]
    push_cast
    split_ifs<;>ring
   rw [a6,sub_self] at key
   have:=(mul_eq_zero.1 key).resolve_right hc
   exact_mod_cast this
 ·intro hd e he
  obtain ⟨h1,⟨w0,dk,hw00⟩,h3⟩:=he
  have dn: ∀w∈F,e w*s w= -1∨e w*s w=0∨e w*s w=1:=by
   intro w hw
   rcases hs w hw with h| h<;>rcases h1 w hw with h'| h'| h'<;>simp [h,h']
  set t:=(F.filter (λ w↦ e w*s w=1)).image f with d58
  set u:=(F.filter (λ w↦ e w*s w= -1)).image f with d57
  have ht:t⊆F.image f:=Qt (Qi _ _)
  have hu:u⊆F.image f:=Qt (Qi _ _)
  have r9: ∀w∈F,(f w∈t↔e w*s w=1)∧(f w∈u↔e w*s w= -1):=by
   intro w hw
   constructor
   ·constructor
    ·intro hx
     obtain ⟨w',r4,ux⟩:=Qd.1 hx
     rw [Qb] at r4
     rw [←o7 r4.1 hw ux]
     exact r4.2
    ·intro h
     exact Qd.2 ⟨w,Qb.2 ⟨hw,h⟩,rfl⟩
   ·constructor
    ·intro hx
     obtain ⟨w',r4,ux⟩:=Qd.1 hx
     rw [Qb] at r4
     rw [←o7 r4.1 hw ux]
     exact r4.2
    ·intro h
     exact Qd.2 ⟨w,Qb.2 ⟨hw,h⟩,rfl⟩
  apply (not_addDissociated_iff_exists_disjoint.2 ⟨t,u,by exact_mod_cast ht,
   by exact_mod_cast hu, ?_, ?_, ?_⟩) hd
  ·rw [Qa]
   intro x mf ol
   obtain ⟨w,hw,rfl⟩:=Qd.1 (ht mf)
   have:=((r9 w hw).1.1 mf).symm.trans ((r9 w hw).2.1 ol)
   norm_num at this
  ·intro c8
   rcases dn w0 dk with h| h| h
   ·have j9:f w0∈u:=(r9 w0 dk).2.2 h
    rw [←c8] at j9
    have:=((r9 w0 dk).1.1 j9).symm.trans h
    norm_num at this
   ·exfalso
    rcases hs w0 dk with h'| h'<;>rw [h'] at h<;>simp at h<;>exact hw00 h
   ·have gw:f w0∈t:=(r9 w0 dk).1.2 h
    rw [c8] at gw
    have:=((r9 w0 dk).2.1 gw).symm.trans h
    norm_num at this
  ·rw [zU o7 ht,zU o7 hu]
   have key: ∑w∈F,(if f w∈t then f w else 0)- ∑w∈F,(if f w∈u then f w else 0)=
     ((∑w∈F,e w*w:ℤ):ℝ)*c:=by
    rw [←Za]
    push_cast
    rw [ZC]
    refine QL rfl λ w hw↦ ?_
    have fi:s w*s w=1:=by rcases hs w hw with h| h<;>simp [h]
    rcases dn w hw with h| h| h
    ·rw [Z9 (λ hx↦ by have:=(r9 w hw).1.1 hx;omega),
      ZJ ((r9 w hw).2.2 h),hf w hw]
     have:(e w:ℝ)= -(s w:ℝ):=by
      have:e w= -s w:=by
       rcases hs w hw with h'| h'<;>rw [h'] at h⊢ <;>linarith
      exact_mod_cast this
     rw [this]
     push_cast
     ring
    ·rw [Z9 (λ hx↦ by have:=(r9 w hw).1.1 hx;omega),
      Z9 (λ hx↦ by have:=(r9 w hw).2.1 hx;omega)]
     have:e w=0:=by
      rcases hs w hw with h'| h'<;>rw [h'] at h<;>simpa using h
     rw [this]
     push_cast
     ring
    ·rw [ZJ ((r9 w hw).1.2 h),
      Z9 (λ hx↦ by have:=(r9 w hw).2.1 hx;omega),hf w hw]
     have:(e w:ℝ)=(s w:ℝ):=by
      have:e w=s w:=by
       rcases hs w hw with h'| h'<;>rw [h'] at h⊢ <;>linarith
      exact_mod_cast this
     rw [this]
     push_cast
     ring
   have h0:((∑w∈F,e w*w:ℤ):ℝ)=0:=by exact_mod_cast h3
   rw [h0,zero_mul] at key
   linarith
end Erdos963Le127
namespace Erdos963Le127
open Erdos963Le63
def xC (k:ℤ):ℤ:=if k%4=1 then k else-k
lemma vK {k:ℤ} (hk:Odd k):xC k%4=1:=by
 unfold xC
 obtain ⟨m,rfl⟩:=hk
 split_ifs with h<;>omega
lemma w5 (k:ℤ): |xC k| = |k| :=by
 unfold xC
 split_ifs<;>simp
def v6 (w:ℤ):ℤ:=if 0≤w then 1 else-1
lemma xN (w:ℤ):v6 w*w= |w| :=by
 unfold v6
 split_ifs with h
 ·rw [Zs h]
  ring
 ·rw [abs_of_neg (by omega)]
  ring
lemma wf (w:ℤ):v6 w=1∨v6 w= -1:=by
 unfold v6
 split_ifs<;>simp
lemma yZ {w w':ℤ} (hw:w%4=1) (r4:w'%4=1) (h: |w| = |w'|):
  w=w':=by
 rcases abs_eq_abs.1 h with h| h
 ·exact h
 ·omega
lemma kk (W:Finset ℤ) (hW: ∀w∈W,w%4=1):
  ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D:=by
 classical
 intro F ii tt
 set f:ℤ→ℝ:=fun w=>((v6 w*w:ℤ):ℝ)*1 with ip
 have o7:Set.InjOn f F:=by
  intro w hw w' r4 h
  simp only [ip,mul_one,Int.cast_inj,xN] at h
  exact yZ (hW w (ii hw)) (hW w' (ii r4)) h
 set R:=F.image f with hR
 have ob: ∀x∈R,∃w∈F,x=((|w| :ℤ):ℝ):=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=Qd.1 hx
  exact ⟨w,hw,by simp [ip,xN]⟩
 have pf: ∀x∈R,((⌊x⌋:ℤ):ℝ)=x:=by
  intro x hx
  obtain ⟨w,-,rfl⟩:=ob x hx
  rw [Int.floor_intCast]
 set g:ℝ→ZMod 2:=fun x=>((⌊x⌋:ℤ):ZMod 2) with nv
 have gsum: ∀t⊆R,g (∑x∈t,x)= ∑x∈t,g x:=by
  intro t ht
  have so: ∑x∈t,x=((∑x∈t,⌊x⌋:ℤ):ℝ):=by
   push_cast
   exact QL rfl λ x hx↦ (pf x (ht hx)).symm
  simp only [nv]
  rw [so,Int.floor_intCast]
  push_cast
  rfl
 have g2: ∀x∈R,g (2*x)=0:=by
  intro x hx
  simp only [nv]
  have:2*x=((2*⌊x⌋:ℤ):ℝ):=by
   push_cast
   rw [pf x hx]
  rw [this,Int.floor_intCast]
  push_cast
  rw [show (2:ZMod 2)=0 from rfl,zero_mul]
 have b07: ∀x∈R,0<x:=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=ob x hx
  have:w≠0:=by
   have:=hW w (ii hw)
   omega
  exact_mod_cast abs_pos.2 this
 have hg1: ∀x∈R,g x=1:=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=ob x hx
  simp only [nv,Int.floor_intCast]
  rw [ZMod.intCast_eq_one_iff_odd,Int.odd_iff]
  have:=hW w (ii hw)
  rcases abs_cases w with ⟨h,-⟩| ⟨h,-⟩<;>rw [h]<;>omega
 obtain ⟨DR,hDR,c26,c25⟩:=yp gsum g2 b07 R (QK _) hg1
  (by rw [hR,Finset.card_image_of_injOn o7];exact tt)
 set D:=F.filter (λ w↦ f w∈DR) with hD
 have hDF:D⊆F:=Qi _ _
 have ir:D.image f=DR:=by
  ext x
  constructor
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Qd.1 hx
   exact (Qb.1 hw).2
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Qd.1 (hDR hx)
   exact Qd.2 ⟨w,Qb.2 ⟨hw,hx⟩,rfl⟩
 have tf:Set.InjOn f D:=o7.mono (Q9.2 hDF)
 refine ⟨D,hDF, ?_, ?_⟩
 ·rw [←c26,←ir,Finset.card_image_of_injOn tf]
 ·rw [yr QV (λ w _↦ wf w) (λ w _↦ rfl) tf,
   ir]
  exact c25
lemma wo {m N:ℕ}
  (hWN: ∀W:Finset ℤ,(∀w∈W,w%4=1)→N≤W.card→ ∃F⊆W,F.card=m∧Indep F)
  (O:Finset ℝ) (u:ℝ) (hu:0<u)
  (hO: ∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u) (hc:N≤O.card):
  ∃D⊆O,D.card=m∧AddDissociated (D:Set ℝ):=by
 classical
 have hκ: ∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u∧⌊x/u⌋=k:=by
  intro x hx
  obtain ⟨k,hk,ci,be⟩:=hO x hx
  refine ⟨k,hk,ci,be, ?_⟩
  rw [be,mul_div_cancel_right₀ _ hu.ne',Int.floor_intCast]
 set φ:ℝ→ℤ:=fun x=>xC ⌊x/u⌋ with hφ
 have a87:Set.InjOn φ O:=by
  intro x hx y hy h
  obtain ⟨k,-,ci,be,gi⟩:=hκ x hx
  obtain ⟨l,-,hl0,hyl,oz⟩:=hκ y hy
  have h':xC k=xC l:=by
   have:φ x=φ y:=h
   simp only [hφ,gi,oz] at this
   exact this
  have:=congrArg abs h'
  rw [w5,w5,Zm ci,Zm hl0] at this
  rw [be,hyl,this]
 set W:=O.image φ with hW
 have hW4: ∀w∈W,w%4=1:=by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=Qd.1 hw
  obtain ⟨k,hk,-,-,gi⟩:=hκ x hx
  show xC ⌊x/u⌋%4=1
  rw [gi]
  exact vK hk
 have gm:N≤W.card:=by
  rw [hW,Finset.card_image_of_injOn a87]
  exact hc
 obtain ⟨F,ii,r6,hFi⟩:=hWN W hW4 gm
 set f:ℤ→ℝ:=fun w=>((v6 w*w:ℤ):ℝ)*u with ip
 have o7:Set.InjOn f F:=by
  intro w hw w' r4 h
  have h1:((|w| :ℤ):ℝ)*u=((|w'| :ℤ):ℝ)*u:=by
   have:f w=f w':=h
   simp only [ip,xN] at this
   exact this
  have h2:((|w| :ℤ):ℝ)=((|w'| :ℤ):ℝ):=mul_right_cancel₀ hu.ne' h1
  exact yZ (hW4 w (ii hw)) (hW4 w' (ii r4)) (by exact_mod_cast h2)
 have f9:F.image f⊆O:=by
  intro y hy
  obtain ⟨w,hw,rfl⟩:=Qd.1 hy
  obtain ⟨x,hx,rfl⟩:=Qd.1 (ii hw)
  obtain ⟨k,-,ci,be,gi⟩:=hκ x hx
  have:f (φ x)=x:=by
   show ((v6 (xC ⌊x/u⌋)*xC ⌊x/u⌋:ℤ):ℝ)*u=x
   rw [xN,w5,gi,Zm ci,be]
  rw [this]
  exact hx
 refine ⟨F.image f,f9,by rw [Finset.card_image_of_injOn o7,r6], ?_⟩
 exact (yr hu.ne' (λ w _↦ wf w) (λ w _↦ rfl) o7).1 hFi
theorem vr (O:Finset ℝ) (u:ℝ) (hu:0<u)
  (hO: ∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u) (hc:19≤O.card):
  ∃D⊆O,D.card=6∧AddDissociated (D:Set ℝ):=
 wo (λ W hW gm↦ kJ W hW (kk W hW) gm) O u hu hO hc
lemma wr {S:Finset ℝ} {u:ℝ} (hu:0<u)
  (hk: ∀x∈S,∃k:ℤ,0<k∧x=k*u):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧
   ∀x∈S,∃k:ℤ,0<k∧x=k*u∧g x=(k:ZMod 2):=by
 classical
 have hfl: ∀x∈S,∃k:ℤ,0<k∧x=k*u∧⌊x/u⌋=k:=by
  intro x hx
  obtain ⟨k,ci,be⟩:=hk x hx
  refine ⟨k,ci,be, ?_⟩
  rw [be,mul_div_cancel_right₀ _ hu.ne',Int.floor_intCast]
 have g5: ∀x∈S,x/u=((⌊x/u⌋:ℤ):ℝ):=by
  intro x hx
  obtain ⟨k,-,be,gi⟩:=hfl x hx
  rw [gi,be,mul_div_cancel_right₀ _ hu.ne']
 refine ⟨λ x↦ ((⌊x/u⌋:ℤ):ZMod 2),λ t ht↦ ?_,λ x hx↦ ?_⟩
 ·have so:(∑x∈t,x)/u=((∑x∈t,⌊x/u⌋:ℤ):ℝ):=by
   rw [Finset.sum_div]
   push_cast
   exact QL rfl λ x hx↦ g5 x (ht hx)
  show ((⌊(∑x∈t,x)/u⌋:ℤ):ZMod 2)= ∑x∈t,((⌊x/u⌋:ℤ):ZMod 2)
  rw [so,Int.floor_intCast]
  push_cast
  rfl
 ·obtain ⟨k,ci,be,gi⟩:=hfl x hx
  exact ⟨k,ci,be,by show ((⌊x/u⌋:ℤ):ZMod 2)=(k:ZMod 2);rw [gi]⟩
lemma vT {m NE NO:ℕ}
  (a97:   ∀(mu:ℝ→ZMod 2) (S:Finset ℝ),(∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x)→
   (∀x∈S,0<x)→NE≤(S.filter (λ x↦ mu x=0)).card→ ∀o∈S,mu o=1→
    ∃D⊆S,D.card=m∧AddDissociated (D:Set ℝ))
  (a93: ∀(O:Finset ℝ) (u:ℝ),0<u→(∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u)→
   NO≤O.card→ ∃D⊆O,D.card=m∧AddDissociated (D:Set ℝ))
  (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:NE+NO≤S.card+1) (u:ℝ) (hu:0<u)
  (hk: ∀x∈S,∃k:ℤ,0<k∧x=k*u) (n9: ∃x∈S,∃k:ℤ,Odd k∧x=k*u):
  ∃D⊆S,D.card=m∧AddDissociated (D:Set ℝ):=by
 classical
 obtain ⟨g,gsum,hgk⟩:=wr hu hk
 obtain ⟨o,ho,ko,hko,hox⟩:=n9
 have hgo:g o=1:=by
  obtain ⟨k,-,be,hgx⟩:=hgk o ho
  have:k=ko:=by
   have h:=be.symm.trans hox
   exact_mod_cast mul_right_cancel₀ hu.ne' h
  rw [hgx,this]
  exact (ZMod.intCast_eq_one_iff_odd).2 hko
 by_cases hE:NE≤(S.filter (λ x↦ g x=0)).card
 ·exact a97 g S gsum hS hE o ho hgo
 ·have hO:NO≤(S.filter (λ x↦ g x=1)).card:=by
   have:=xo S g
   omega
  obtain ⟨D,hDO,g9,aa⟩:=a93 (S.filter (λ x↦ g x=1)) u hu (by
   intro x hx
   rw [Qb] at hx
   obtain ⟨k,ci,be,hgx⟩:=hgk x hx.1
   have h1:=hx.2
   rw [hgx] at h1
   exact ⟨k,(ZMod.intCast_eq_one_iff_odd).1 h1,ci,be⟩) hO
  exact ⟨D,hDO.trans (Qi _ _),g9,aa⟩
theorem qp (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:32≤S.card) (u:ℝ) (hu:0<u)
  (hk: ∀x∈S,∃k:ℤ,0<k∧x=k*u) (n9: ∃x∈S,∃k:ℤ,Odd k∧x=k*u):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=
 vT (NE:=14) (NO:=19)
  (λ _ _ msum hS' h o ho gy↦ xs msum hS' h o ho gy) vr
  S hS (by omega) u hu hk n9
theorem wb (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:32≤S.card):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=by
 rcases wg S hS hc with h| ⟨u,hu,hk,n9⟩
 ·exact h
 ·exact qp S hS hc u hu hk n9
end Erdos963Le127
namespace Erdos963Le127
theorem xB (P:Finset ℤ) (hP: ∀x∈P,0<x) (hc:32≤P.card):
  ∃D⊆P,D.card=6∧AddDissociated (D:Set ℤ):=by
 classical
 have o7:Function.Injective (λ x:ℤ↦ (x:ℝ)):=Int.cast_injective
 set S:Finset ℝ:=P.image (λ x:ℤ↦ (x:ℝ)) with hS
 have b06: ∀y∈S,0<y:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Qd.1 hy
  exact Int.cast_pos.2 (hP x hx)
 have hSc:32≤S.card:=by rw [hS,Qf _ o7];exact hc
 obtain ⟨E,hES,au,hEd⟩:=wb S b06 hSc
 set D:Finset ℤ:=P.filter (λ x:ℤ↦ (x:ℝ)∈E) with hD
 have ir:D.image (λ x:ℤ↦ (x:ℝ))=E:=by
  ext y
  constructor
  ·intro hy
   obtain ⟨x,hx,rfl⟩:=Qd.1 hy
   exact (Qb.1 hx).2
  ·intro hy
   obtain ⟨x,hx,rfl⟩:=Qd.1 (hES hy)
   exact Qd.2 ⟨x,Qb.2 ⟨hx,hy⟩,rfl⟩
 have jj: ∀w⊆D,((w.image (λ x:ℤ↦ (x:ℝ)):Finset ℝ):Set ℝ)⊆(E:Set ℝ):=by
  intro w hw y hy
  obtain ⟨x,hx,rfl⟩:=Qd.1 (Finset.mem_coe.1 hy)
  exact Finset.mem_coe.2 (Qb.1 (hw hx)).2
 have a6: ∀w:Finset ℤ,
   ∑y∈w.image (λ x:ℤ↦ (x:ℝ)),y=((∑x∈w,x:ℤ):ℝ):=by
  intro w
  rw [Zj (λ x _ y _ h↦ o7 h),Int.cast_sum]
 refine ⟨D,Qi _ _, ?_, ?_⟩
 ·rw [←au,←ir,Qf _ o7]
 ·intro t ht u hu c8
  have i3:t⊆D:=Q9.1 ht
  have m9:u⊆D:=Q9.1 hu
  have b82: ∑x∈t,x= ∑x∈u,x:=c8
  have a07: ∑y∈t.image (λ x:ℤ↦ (x:ℝ)),y=
    ∑y∈u.image (λ x:ℤ↦ (x:ℝ)),y:=by
   rw [a6 t,a6 u,b82]
  exact Finset.image_injective o7 (hEd (jj t i3) (jj u m9) a07)
end Erdos963Le127
theorem qW:OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.H2:=by
 unfold OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.H2
 intro P hP m6
 by_contra hc
 have h32:32≤P.card:=by
  have h:=Nat.le_of_not_lt hc
  norm_num at h
  exact h
 obtain ⟨D,ds,g9,aa⟩:=Erdos963Le127.xB P hP h32
 exact m6 D ds g9 aa
end
theorem OMA.solution:OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1.H1:=
 OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.main qX qW
