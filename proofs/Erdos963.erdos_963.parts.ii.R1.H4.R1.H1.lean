import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1
import Mathlib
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
 refine ⟨D.filter (fun x=>f x∈T),filter_subset _ _, ?_⟩
 ext y
 simp only [mem_image,mem_filter]
 constructor
 ·intro hy
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (h hy)
  exact ⟨x,⟨hx,hy⟩,rfl⟩
 ·rintro ⟨x,⟨_,hx⟩,rfl⟩
  exact hx
theorem pas_diss_image {D:Finset ℤ} {f:ℤ→ℤ} {c:ℤ} (hc:c≠0)
  (hf: ∀x∈D,f x=c*x∨f x= -(c*x)) (hinj:Set.InjOn f D)
  (hD:AddDissociated (D:Set ℤ)):AddDissociated ((D.image f:Finset ℤ):Set ℤ):=by
 classical
 by_contra hn
 obtain ⟨t,u,ht,hu,hd,hne,hs⟩:=not_addDissociated_iff_exists_disjoint.mp hn
 obtain ⟨t0,ht0,rfl⟩:=pas_sub_image (coe_subset.mp ht)
 obtain ⟨u0,hu0,rfl⟩:=pas_sub_image (coe_subset.mp hu)
 have it:Set.InjOn f t0:=hinj.mono (coe_subset.mpr ht0)
 have iu:Set.InjOn f u0:=hinj.mono (coe_subset.mpr hu0)
 have split: ∀s⊆D,Set.InjOn f s→ ∑y∈s.image f,y=
   c* ∑x∈s.filter (fun x=>f x=c*x),x-
    c* ∑x∈s.filter (fun x=> ¬f x=c*x),x:=by
  intro s hs hi
  rw [sum_image hi,←sum_filter_add_sum_filter_not s (fun x=>f x=c*x),mul_sum,mul_sum,
   sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  ·exact sum_congr rfl fun x hx=>(mem_filter.mp hx).2
  ·refine sum_congr rfl fun x hx=> ?_
   obtain ⟨hx1,hx2⟩:=mem_filter.mp hx
   rcases hf x (hs hx1) with h| h
   ·exact absurd h hx2
   ·exact h
 rw [split t0 ht0 it,split u0 hu0 iu] at hs
 have hs': ∑x∈t0.filter (fun x=>f x=c*x),x+
   ∑x∈u0.filter (fun x=> ¬f x=c*x),x=
   ∑x∈u0.filter (fun x=>f x=c*x),x+
   ∑x∈t0.filter (fun x=> ¬f x=c*x),x:=by
  have h2:=mul_left_cancel₀ hc (show c*(∑x∈t0.filter (fun x=>f x=c*x),x-
    ∑x∈t0.filter (fun x=> ¬f x=c*x),x)=
   c*(∑x∈u0.filter (fun x=>f x=c*x),x-
    ∑x∈u0.filter (fun x=> ¬f x=c*x),x) by rw [mul_sub,mul_sub];exact hs)
  linarith
 have hd0:Disjoint t0 u0:=by
  rw [disjoint_left]
  intro x hxt hxu
  exact disjoint_left.mp hd (mem_image_of_mem f hxt) (mem_image_of_mem f hxu)
 have dTU:Disjoint (t0.filter (fun x=>f x=c*x)∪u0.filter (fun x=> ¬f x=c*x))
   (u0.filter (fun x=>f x=c*x)∪t0.filter (fun x=> ¬f x=c*x)):=by
  rw [disjoint_left]
  intro x hx hx'
  simp only [mem_union,mem_filter] at hx hx'
  rcases hx with ⟨h1,h2⟩| ⟨h1,h2⟩<;>rcases hx' with ⟨h3,h4⟩| ⟨h3,h4⟩
  ·exact disjoint_left.mp hd0 h1 h3
  ·exact h4 h2
  ·exact h2 h4
  ·exact disjoint_left.mp hd0 h3 h1
 have d1:Disjoint (t0.filter (fun x=>f x=c*x)) (u0.filter (fun x=> ¬f x=c*x)):=
  disjoint_filter_filter hd0
 have d2:Disjoint (u0.filter (fun x=>f x=c*x)) (t0.filter (fun x=> ¬f x=c*x)):=
  disjoint_filter_filter hd0.symm
 refine (not_addDissociated_iff_exists_disjoint.mpr ⟨_,_, ?_, ?_,dTU, ?_, ?_⟩) hD
 ·exact coe_subset.mpr (union_subset ((filter_subset _ _).trans ht0)
   ((filter_subset _ _).trans hu0))
 ·exact coe_subset.mpr (union_subset ((filter_subset _ _).trans hu0)
   ((filter_subset _ _).trans ht0))
 ·intro hTU
  apply hne
  have hT:t0.filter (fun x=>f x=c*x)∪u0.filter (fun x=> ¬f x=c*x)= ∅ :=
   disjoint_self.mp (hTU▸dTU)
  have hU:u0.filter (fun x=>f x=c*x)∪t0.filter (fun x=> ¬f x=c*x)= ∅ :=by
   rw [←hTU];exact hT
  rw [union_eq_empty] at hT hU
  have et:t0= ∅ :=by
   rw [←filter_union_filter_not_eq (fun x=>f x=c*x) t0,hT.1,hU.2,union_empty]
  have eu:u0= ∅ :=by
   rw [←filter_union_filter_not_eq (fun x=>f x=c*x) u0,hU.1,hT.2,union_empty]
  rw [et,eu]
 ·rw [sum_union d1,sum_union d2]
  exact hs'
theorem pas_insert_odd {D:Finset ℤ} {o:ℤ} (hev: ∀x∈D,Even x) (ho:Odd o)
  (hD:AddDissociated (D:Set ℤ)):AddDissociated ((insert o D:Finset ℤ):Set ℤ):=by
 classical
 have hoD:o∉D:=fun h=>(Int.not_even_iff_odd.mpr ho) (hev o h)
 by_contra hn
 obtain ⟨t,u,ht,hu,hd,hne,hs⟩:=not_addDissociated_iff_exists_disjoint.mp hn
 have ht':t⊆insert o D:=coe_subset.mp ht
 have hu':u⊆insert o D:=coe_subset.mp hu
 have evsum: ∀s⊆insert o D,o∉s→Even (∑x∈s,x):=by
  intro s hs hos
  refine even_sum _ fun x hx=>hev x ?_
  rcases mem_insert.mp (hs hx) with rfl| h
  ·exact absurd hx hos
  ·exact h
 have oddsum: ∀s⊆insert o D,o∈s→Odd (∑x∈s,x):=by
  intro s hs hos
  rw [←add_sum_erase s _ hos]
  exact ho.add_even (evsum _ ((erase_subset _ _).trans hs) (notMem_erase o s))
 by_cases hot:o∈t
 ·have hou:o∉u:=fun h=>disjoint_left.mp hd hot h
  exact (Int.not_even_iff_odd.mpr (oddsum t ht' hot)) (hs▸evsum u hu' hou)
 ·by_cases hou:o∈u
  ·exact (Int.not_even_iff_odd.mpr (oddsum u hu' hou)) (hs▸evsum t ht' hot)
  ·have htD:t⊆D:=fun x hx=>(mem_insert.mp (ht' hx)).resolve_left
    (fun h=>hot (h▸hx))
   have huD:u⊆D:=fun x hx=>(mem_insert.mp (hu' hx)).resolve_left
    (fun h=>hou (h▸hx))
   exact (not_addDissociated_iff_exists_disjoint.mpr
    ⟨t,u,coe_subset.mpr htD,coe_subset.mpr huD,hd,hne,hs⟩) hD
theorem pas_halves {P:Finset ℤ} (hev: ∀x∈P,x%2=0):
  (P.image (fun x=>x/2)).card=P.card∧
   ∀D⊆P.image (fun x=>x/2),AddDissociated (D:Set ℤ)→
    D.image (fun y=>2*y)⊆P∧(D.image (fun y=>2*y)).card=D.card∧
     AddDissociated ((D.image (fun y=>2*y):Finset ℤ):Set ℤ):=by
 have hhalf: ∀x∈P,2*(x/2)=x:=fun x hx=>by have:=hev x hx;omega
 have hinj:Set.InjOn (fun x:ℤ=>x/2) P:=fun x hx y hy hxy=>by
  have h1:=hhalf x hx;have h2:=hhalf y hy
  simp only at hxy
  rw [←h1,←h2,hxy]
 have dinj: ∀D:Finset ℤ,Set.InjOn (fun y:ℤ=>2*y) D:=fun D x _ y _ hxy=>by
  simp only at hxy
  omega
 refine ⟨card_image_of_injOn hinj,fun D hDP hDd=>⟨?_,card_image_of_injOn (dinj D), ?_⟩⟩
 ·intro z hz
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (hDP hy)
  rw [hhalf x hx]
  exact hx
 ·exact pas_diss_image (c:=2) (by norm_num) (fun x _=>Or.inl rfl) (dinj D) hDd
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
 by_cases hev: ∀x∈P,x%2=0
 ·
  rcases P.eq_empty_or_nonempty with rfl| ⟨x0,hx0⟩
  ·simp
  obtain ⟨hcard,hdiss⟩:=pas_halves hev
  have hhalf: ∀x∈P,2*(x/2)=x:=fun x hx=>by have:=hev x hx;omega
  have hinj:Set.InjOn (fun x:ℤ=>x/2) P:=fun x hx y hy hxy=>by
   have h1:=hhalf x hx;have h2:=hhalf y hy
   simp only at hxy
   rw [←h1,←h2,hxy]
  have hQpos: ∀y∈P.image (fun x=>x/2),0<y:=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
   have:=hP x hx;have:=hhalf x hx;omega
  have hQsum:2* ∑y∈P.image (fun x=>x/2),y= ∑x∈P,x:=by
   rw [sum_image hinj,mul_sum]
   exact sum_congr rfl fun x hx=>hhalf x hx
  have hpos:0< ∑x∈P,x:=sum_pos (fun x hx=>hP x hx) ⟨x0,hx0⟩
  have hQD: ∀D⊆P.image (fun x=>x/2),D.card=7→ ¬AddDissociated (D:Set ℤ):=by
   intro D hDQ hDc hDd
   obtain ⟨h1,h2,h3⟩:=hdiss D hDQ hDd
   exact hD _ h1 (by rw [h2,hDc]) h3
  rw [←hcard]
  refine ih _ ?_ _ hQpos (Int.self_le_toNat _) hQD
  have h0:0≤ ∑y∈P.image (fun x=>x/2),y:=by omega
  omega
 ·
  push Not at hev
  obtain ⟨o,ho,hodd⟩:=hev
  by_contra hbig
  have h64:64≤P.card:=by
   have: ¬P.card<64:=by simpa using hbig
   omega
  set O:=P.filter (fun x=>x%2=1) with hOdef
  set E:=P.filter (fun x=> ¬x%2=1) with hEdef
  have hOE:O.card+E.card=P.card:=card_filter_add_card_filter_not _
  have hO:O.card≤32:=by
   have ginj:Set.InjOn (fun x:ℤ=>if x%4=1 then x else-x) O:=by
    intro x hx y hy hxy
    have px:=hP x (mem_filter.mp hx).1
    have py:=hP y (mem_filter.mp hy).1
    simp only at hxy
    split_ifs at hxy<;>omega
   have hW:=hw (O.image (fun x=>if x%4=1 then x else-x)) (by
    intro w hw'
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hw'
    have h2:=(mem_filter.mp hx).2
    split_ifs with h4<;>omega) (by
    intro D hDW hDc hDd
    obtain ⟨D0,hD0,rfl⟩:=pas_sub_image hDW
    have habs:(D0.image (fun x=>if x%4=1 then x else-x)).image (fun y=> |y|)=
      D0:=by
     ext x
     simp only [mem_image]
     constructor
     ·rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      have pz:=hP z (mem_filter.mp (hD0 hz)).1
      split_ifs<;>simpa [abs_of_pos pz] using hz
     ·intro hx
      have px:=hP x (mem_filter.mp (hD0 hx)).1
      refine ⟨_,⟨x,hx,rfl⟩, ?_⟩
      split_ifs<;>simp [abs_of_pos px]
    have ainj:Set.InjOn (fun y:ℤ=> |y|)
      (D0.image (fun x=>if x%4=1 then x else-x)):=by
     intro y hy y' hy' hyy
     obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
     obtain ⟨z',hz',rfl⟩:=mem_image.mp hy'
     have pz:=hP z (mem_filter.mp (hD0 hz)).1
     have pz':=hP z' (mem_filter.mp (hD0 hz')).1
     simp only at hyy⊢
     split_ifs at hyy⊢ <;>simp [abs_of_pos pz,abs_of_pos pz',abs_neg] at hyy<;>omega
    have hD0d:=pas_diss_image (c:=1) one_ne_zero
     (fun y _=>by rcases abs_choice y with h| h<;>simp [h]) ainj hDd
    rw [habs] at hD0d
    refine hD D0 (hD0.trans (filter_subset _ _)) ?_ hD0d
    rw [←hDc,card_image_of_injOn (ginj.mono (coe_subset.mpr hD0))])
   rwa [card_image_of_injOn ginj] at hW
  have hev: ∀x∈E,x%2=0:=fun x hx=>by have:=(mem_filter.mp hx).2;omega
  obtain ⟨hcard,hdiss⟩:=pas_halves hev
  have hQpos: ∀y∈E.image (fun x=>x/2),0<y:=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
   have:=hP x (mem_filter.mp hx).1;have:=hev x hx;omega
  obtain ⟨D,hDQ,hDc,hDd⟩: ∃D⊆E.image (fun x=>x/2),D.card=6∧
    AddDissociated (D:Set ℤ):=by
   by_contra hno
   push Not at hno
   have:=hd _ hQpos hno
   have h32:(2:ℕ)^5=32:=by norm_num
   omega
  obtain ⟨h1,h2,h3⟩:=hdiss D hDQ hDd
  have hoE:o∉D.image (fun y=>2*y):=by
   intro h
   obtain ⟨y,-,hy⟩:=mem_image.mp h
   omega
  refine hD (insert o (D.image (fun y=>2*y))) (insert_subset ho (h1.trans (filter_subset _ _)))
   (by rw [card_insert_of_notMem hoE,h2,hDc]) (pas_insert_odd ?_ ?_ h3)
  ·intro x hx
   obtain ⟨y,-,rfl⟩:=mem_image.mp hx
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
 intro T hT S hS hdisj hc hsum
 have hle:T.card+S.card≤M.card:=by
  rw [←card_union_of_disjoint hdisj]
  exact card_le_card (union_subset hT hS)
 by_cases h0:T.card=0
 ·rw [card_eq_zero.mp h0,card_eq_zero.mp (by omega:S.card=0)]
 ·have h1:T.card=1:=by omega
  obtain ⟨x,rfl⟩:=card_eq_one.mp h1
  obtain ⟨y,rfl⟩:=card_eq_one.mp (by omega:S.card=1)
  simp only [sum_singleton,id_eq] at hsum
  rw [hsum]
lemma L.mono {M N:Finset ℤ} (h:M⊆N) (hN:L N):L M:=
 fun T hT S hS hd hc hs=>hN T (hT.trans h) S (hS.trans h) hd hc hs
lemma wp {x r q:ℤ} (h:x≡r [ZMOD q]):
  (x≡r [ZMOD 2*q])∨(x≡r+q [ZMOD 2*q]):=by
 obtain ⟨k,hk⟩:=h.symm.dvd
 by_cases hk0:k%2=0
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
 obtain ⟨x₀,hx₀,x₁,hx₁,hne⟩:=one_lt_card.mp (show 1<X.card by omega)
 let bad (m:ℕ):Prop:= ¬(∀x∈X,x≡x₀ [ZMOD (2:ℤ)^m])
 have hex: ∃m,bad m:=by
  refine ⟨(x₀-x₁).natAbs, ?_⟩
  intro hall
  have hd:=(hall x₁ hx₁).dvd
  have hd':(2:ℕ)^(x₀-x₁).natAbs∣(x₀-x₁).natAbs:=by
   simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hp:0<(x₀-x₁).natAbs:=Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle:=Nat.le_of_dvd hp hd'
  have hlt:(x₀-x₁).natAbs<2^(x₀-x₁).natAbs:=Nat.lt_two_pow_self
  omega
 let m:=Nat.find hex
 have hm0:0< m:=by
  by_contra h
  have hm:m=0:=by omega
  have hf:bad m:=Nat.find_spec hex
  rw [hm] at hf
  exact hf (fun x _↦by simp [Int.ModEq])
 let q:ℤ:=(2:ℤ)^(m-1)
 have hq:0<q:=by positivity
 have hXq: ∀x∈X,x≡x₀ [ZMOD q]:=by
  by_contra hh
  exact Nat.find_min hex (show m-1< m by omega) hh
 have hnot: ¬(∀x∈X,x≡x₀ [ZMOD 2*q]):=by
  have hpow:2*q=(2:ℤ)^m:=by
   dsimp only [q]
   rw [←pow_succ']
   congr 1
   omega
  rw [hpow]
  exact Nat.find_spec hex
 let A:=X.filter (fun x↦x≡x₀ [ZMOD 2*q])
 let B:=X.filter (fun x↦ ¬(x≡x₀ [ZMOD 2*q]))
 have hA:A⊆X:=filter_subset _ _
 have hB:B⊆X:=filter_subset _ _
 have hdisj:Disjoint A B:=disjoint_filter.mpr (fun _ _ h1 h2↦h2 h1)
 have hunion:A∪B=X:=filter_union_filter_not_eq _ _
 have hAne:A.Nonempty:=⟨x₀,mem_filter.mpr ⟨hx₀,Int.ModEq.refl _⟩⟩
 have hBne:B.Nonempty:=by
  push Not at hnot
  obtain ⟨y,hyX,hyn⟩:=hnot
  exact ⟨y,mem_filter.mpr ⟨hyX,hyn⟩⟩
 have hAmod: ∀x∈A,x≡x₀ [ZMOD 2*q]:=fun x hx↦(mem_filter.mp hx).2
 have hBmod: ∀x∈B,x≡x₀+q [ZMOD 2*q]:=fun x hx↦
  (wp (hXq x (hB hx))).resolve_left (mem_filter.mp hx).2
 by_cases hle:B.card≤A.card
 ·exact ⟨A,B,q,x₀,hq,hA,hB,hdisj,hunion,hAne,hBne,hle,hAmod,hBmod⟩
 ·refine ⟨B,A,q,x₀+q,hq,hB,hA,hdisj.symm,by rw [union_comm,hunion],
   hBne,hAne,by omega,hBmod, ?_⟩
  intro x hx
  exact (hAmod x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
lemma subset_sum_congr {F T:Finset ℤ} (hT:T⊆F) {q r:ℤ}
  (hF: ∀x∈F,x≡r [ZMOD q]):T.sum id≡(T.card:ℤ)*r [ZMOD q]:=by
 simpa using (Int.ModEq.sum (s:=T) (f:=id) (g:=fun _↦r)
  (fun x hx↦hF x (hT hx)))
lemma yQ {A B:Finset ℤ} {q r:ℤ} (hq:0<q)
  (hA: ∀x∈A,x≡r [ZMOD 2*q]) (hB: ∀x∈B,x≡r+q [ZMOD 2*q]):
  Disjoint A B∧
  ∀T⊆A∪B,∀S⊆A∪B,T.card=S.card→T.sum id=S.sum id→
   (T∩B).card%2=(S∩B).card%2:=by
 have hAB:Disjoint A B:=by
  rw [disjoint_left]
  intro x hxA hxB
  have h:=(hA x hxA).symm.trans (hB x hxB)
  obtain ⟨k,hk⟩:=h.dvd
  have:q=2*q*k:=by linarith
  have:2*k=1:=mul_left_cancel₀ (ne_of_gt hq) (by linarith)
  omega
 refine ⟨hAB, ?_⟩
 have hdecomp: ∀U⊆A∪B,
   U.sum id≡(U.card:ℤ)*r+((U∩B).card:ℤ)*q [ZMOD 2*q]:=by
  intro U hU
  have he:(U∩A)∪(U∩B)=U:=by
   ext z
   simp only [mem_union,mem_inter]
   constructor
   ·rintro (⟨h1,_⟩| ⟨h1,_⟩)<;>exact h1
   ·intro hz
    rcases mem_union.mp (hU hz) with h1| h1
    ·exact Or.inl ⟨hz,h1⟩
    ·exact Or.inr ⟨hz,h1⟩
  have hd:Disjoint (U∩A) (U∩B):=hAB.mono inter_subset_right inter_subset_right
  have hsumU:U.sum id=(U∩A).sum id+(U∩B).sum id:=by
   rw [←sum_union hd,he]
  have hcardU:U.card=(U∩A).card+(U∩B).card:=by
   rw [←card_union_of_disjoint hd,he]
  have h1:=subset_sum_congr (inter_subset_right:U∩A⊆A) hA
  have h2:=subset_sum_congr (inter_subset_right:U∩B⊆B) hB
  have h3:=h1.add h2
  rw [←hsumU] at h3
  convert h3 using 1
  rw [hcardU]
  push_cast
  ring
 intro T hT S hS hc hsum
 have h1:=(hdecomp T hT).symm.trans (hsum▸hdecomp S hS)
 rw [hc] at h1
 have h2:=Int.ModEq.add_left_cancel' ((S.card:ℤ)*r) h1
 obtain ⟨k,hk⟩:=h2.dvd
 have hmul:((S∩B).card:ℤ)-((T∩B).card:ℤ)=2*k:=by
  apply mul_left_cancel₀ (ne_of_gt hq)
  linarith
 omega
lemma aff_insert_of_split {F:Finset ℤ} {a q r:ℤ} (hq:0<q)
  (hF: ∀x∈F,x≡r [ZMOD 2*q]) (hA:a≡r+q [ZMOD 2*q]) (haff:L F):
  a∉F∧L (insert a F):=by
 have hB: ∀x∈({a}:Finset ℤ),x≡r+q [ZMOD 2*q]:=by
  intro x hx;rw [mem_singleton.mp hx];exact hA
 obtain ⟨hdisj,hpar⟩:=yQ hq hF hB
 have hna:a∉F:=fun hm↦disjoint_left.mp hdisj hm (mem_singleton_self a)
 refine ⟨hna, ?_⟩
 intro T hT S hS hTS hc hsum
 have hU:insert a F=F∪{a}:=by rw [union_comm,singleton_union]
 rw [hU] at hT hS
 have hp:=hpar T hT S hS hc hsum
 have hle:(T∩{a}).card+(S∩{a}).card≤1:=by
  rw [←card_union_of_disjoint (hTS.mono inter_subset_left inter_subset_left)]
  exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by simp)
 have hT0:(T∩{a}).card=0:=by omega
 have hS0:(S∩{a}).card=0:=by omega
 have hTa:a∉T:=by
  intro hm
  have:a∈T∩{a}:=mem_inter.mpr ⟨hm,mem_singleton_self a⟩
  rw [card_eq_zero.mp hT0] at this
  exact notMem_empty a this
 have hSa:a∉S:=by
  intro hm
  have:a∈S∩{a}:=mem_inter.mpr ⟨hm,mem_singleton_self a⟩
  rw [card_eq_zero.mp hS0] at this
  exact notMem_empty a this
 have hT':T⊆F:=fun x hx↦
  (mem_union.mp (hT hx)).resolve_right (fun h↦hTa (mem_singleton.mp h▸hx))
 have hS':S⊆F:=fun x hx↦
  (mem_union.mp (hS hx)).resolve_right (fun h↦hSa (mem_singleton.mp h▸hx))
 exact haff T hT' S hS' hTS hc hsum
lemma zn {X:Finset ℤ} (hX:5≤X.card):
  ∃D⊆X,D.card=4∧L D:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,_,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=X.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 obtain ⟨F,hF,hFc⟩:=exists_subset_card_eq (show 3≤X₀.card by omega)
 obtain ⟨a,ha⟩:=hX₁ne
 obtain ⟨hna,haff⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a ha)
  (zA (by omega))
 exact ⟨insert a F,insert_subset (hX₁ ha) (hF.trans hX₀),
  by rw [card_insert_of_notMem hna,hFc],haff⟩
lemma yS {M:Finset ℤ}:
  (M.sort (· ≤ ·)).length=M.card∧
  (M.sort (· ≤ ·)).Pairwise (· < ·)∧
  ∀x,x∈M.sort (· ≤ ·)↔x∈M:=by
 refine ⟨length_sort (· ≤ ·), ?_,fun x↦mem_sort (· ≤ ·)⟩
 have hp:=pairwise_sort M (· ≤ ·)
 have hnd:=sort_nodup M (· ≤ ·)
 exact (hp.and hnd).imp (fun h↦lt_of_le_of_ne h.1 h.2)
lemma zS {M:Finset ℤ} (hM:M.card=3):
  ∃a b c:ℤ,a<b∧b<c∧M={a,b,c}:=by
 obtain ⟨hlen,hp,hmem⟩:=yS (M:=M)
 rw [hM] at hlen
 match hl:M.sort (· ≤ ·) with
 |[a,b,c]=>
  rw [hl] at hp hmem
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hp
  refine ⟨a,b,c,hp.1.1,hp.2.1, ?_⟩
  ext x
  rw [←hmem]
  simp [List.mem_cons]
 |[]| [_]| [_,_]| _::_::_::_::_=>
  rw [hl] at hlen;simp at hlen
lemma zx {M:Finset ℤ} (hM:M.card=4):
  ∃a b c d:ℤ,a<b∧b<c∧c<d∧M={a,b,c,d}:=by
 obtain ⟨hlen,hp,hmem⟩:=yS (M:=M)
 rw [hM] at hlen
 match hl:M.sort (· ≤ ·) with
 |[a,b,c,d]=>
  rw [hl] at hp hmem
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
   forall_eq,List.Pairwise.nil,and_true] at hp
  refine ⟨a,b,c,d,hp.1.1,hp.2.1.1,hp.2.2.1, ?_⟩
  ext x
  rw [←hmem]
  simp [List.mem_cons]
 |[]| [_]| [_,_]| [_,_,_]| _::_::_::_::_::_=>
  rw [hl] at hlen;simp at hlen
lemma zw {a b c d:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d):
  L ({a,b,c,d}:Finset ℤ)↔a+d≠b+c:=by
 constructor
 ·intro haff heq
  have hdisj:Disjoint ({a,d}:Finset ℤ) ({b,c}:Finset ℤ):=by
   rw [disjoint_left]
   intro x hx1 hx2
   simp only [mem_insert,mem_singleton] at hx1 hx2
   omega
  have hT:({a,d}:Finset ℤ)⊆{a,b,c,d}:=by
   intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
  have hS:({b,c}:Finset ℤ)⊆{a,b,c,d}:=by
   intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
  have hc:({a,d}:Finset ℤ).card=({b,c}:Finset ℤ).card:=by
   rw [card_pair (by omega),card_pair (by omega)]
  have hs:({a,d}:Finset ℤ).sum id=({b,c}:Finset ℤ).sum id:=by
   rw [sum_pair (by omega),sum_pair (by omega)]
   simpa using heq
  have hEq:=haff _ hT _ hS hdisj hc hs
  have ha:a∈({b,c}:Finset ℤ):=hEq▸(by simp)
  simp only [mem_insert,mem_singleton] at ha
  omega
 ·intro hne T hT S hS hdisj hc hsum
  have hMcard:({a,b,c,d}:Finset ℤ).card=4:=by
   simp [show a≠b by omega,show a≠c by omega,show a≠d by omega,
    show b≠c by omega,show b≠d by omega,show c≠d by omega]
  have hle:T.card+S.card≤4:=by
   rw [←card_union_of_disjoint hdisj,←hMcard]
   exact card_le_card (union_subset hT hS)
  by_cases h0:T.card=0
  ·rw [card_eq_zero.mp h0,card_eq_zero.mp (by omega:S.card=0)]
  by_cases h1:T.card=1
  ·obtain ⟨x,rfl⟩:=card_eq_one.mp h1
   obtain ⟨y,rfl⟩:=card_eq_one.mp (by omega:S.card=1)
   simp only [sum_singleton,id_eq] at hsum
   rw [hsum]
  ·have h2T:T.card=2:=by omega
   have h2S:S.card=2:=by omega
   obtain ⟨x₁,x₂,hxne,rfl⟩:=card_eq_two.mp h2T
   obtain ⟨y₁,y₂,hyne,rfl⟩:=card_eq_two.mp h2S
   have hx₁:x₁∈({a,b,c,d}:Finset ℤ):=hT (by simp)
   have hx₂:x₂∈({a,b,c,d}:Finset ℤ):=hT (by simp)
   have hy₁:y₁∈({a,b,c,d}:Finset ℤ):=hS (by simp)
   have hy₂:y₂∈({a,b,c,d}:Finset ℤ):=hS (by simp)
   have hd11:x₁≠y₁:=fun h↦by
    subst h;exact (disjoint_left.mp hdisj) (by simp:x₁∈({x₁,x₂}:Finset ℤ)) (by simp)
   have hd12:x₁≠y₂:=fun h↦by
    subst h;exact (disjoint_left.mp hdisj) (by simp:x₁∈({x₁,x₂}:Finset ℤ)) (by simp)
   have hd21:x₂≠y₁:=fun h↦by
    subst h;exact (disjoint_left.mp hdisj) (by simp:x₂∈({x₁,x₂}:Finset ℤ)) (by simp)
   have hd22:x₂≠y₂:=fun h↦by
    subst h;exact (disjoint_left.mp hdisj) (by simp:x₂∈({x₁,x₂}:Finset ℤ)) (by simp)
   rw [sum_pair hxne,sum_pair hyne] at hsum
   simp only [id_eq] at hsum
   simp only [mem_insert,mem_singleton] at hx₁ hx₂ hy₁ hy₂
   exfalso
   rcases hx₁ with rfl| rfl| rfl| rfl<;>
    rcases hx₂ with rfl| rfl| rfl| rfl<;>
    rcases hy₁ with rfl| rfl| rfl| rfl<;>
    rcases hy₂ with rfl| rfl| rfl| rfl<;>
    omega
lemma qL {M:Finset ℤ} (hM:L M):L (M.image Neg.neg):=by
 intro T hT S hS hdisj hc hsum
 have hinj:Function.Injective (Neg.neg:ℤ→ℤ):=neg_injective
 let T':=T.image Neg.neg
 let S':=S.image Neg.neg
 have hT':T'⊆M:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
  obtain ⟨z,hz,rfl⟩:=mem_image.mp (hT hy)
  simpa using hz
 have hS':S'⊆M:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
  obtain ⟨z,hz,rfl⟩:=mem_image.mp (hS hy)
  simpa using hz
 have hd':Disjoint T' S':=by
  rw [disjoint_left]
  intro x hxT hxS
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hxT
  obtain ⟨z,hz,hzy⟩:=mem_image.mp hxS
  have:y=z:=neg_injective hzy.symm
  exact disjoint_left.mp hdisj hy (this▸hz)
 have hc':T'.card=S'.card:=by
  simp only [T',S',card_image_of_injective _ hinj,hc]
 have hs':T'.sum id=S'.sum id:=by
  simp only [T',S',sum_image (fun _ _ _ _ h↦hinj h),id_eq]
  have h1:(∑x∈T,-x)= -(∑x∈T,x):=sum_neg_distrib (f:=fun x:ℤ↦x)
  have h2:(∑x∈S,-x)= -(∑x∈S,x):=sum_neg_distrib (f:=fun x:ℤ↦x)
  change (∑x∈T,x)=(∑x∈S,x) at hsum
  omega
 have heq:=hM T' hT' S' hS' hd' hc' hs'
 ext x
 have: -x∈T'↔ -x∈S':=by rw [heq]
 simp only [T',S',mem_image] at this
 constructor
 ·intro hx
  obtain ⟨y,hy,hyx⟩:=this.mp ⟨x,hx,rfl⟩
  exact (neg_injective hyx)▸hy
 ·intro hx
  obtain ⟨y,hy,hyx⟩:=this.mpr ⟨x,hx,rfl⟩
  exact (neg_injective hyx)▸hy
lemma zC {T₀ T₁:Finset ℤ} {q r:ℤ} (hq:0<q)
  (h0: ∀x∈T₀,x≡r [ZMOD 2*q]) (h1: ∀y∈T₁,y≡r+q [ZMOD 2*q])
  (hc0:T₀.card≤3) (hc1:T₁.card≤3)
  (hdiff: ∀x∈T₀,∀x'∈T₀,x≠x'→ ∀y∈T₁,∀y'∈T₁,y≠y'→ |x-x'| ≠ |y-y'|)
  (hsum: ∀x∈T₀,∀x'∈T₀,x≠x'→ ∀y∈T₁,∀y'∈T₁,y≠y'→x+x'≠y+y'):
  Disjoint T₀ T₁∧L (T₀∪T₁):=by
 obtain ⟨hdisj,hpar⟩:=yQ hq h0 h1
 refine ⟨hdisj, ?_⟩
 intro U hU V hV hUV hc hs
 have hp:=hpar U hU V hV hc hs
 have hsplit: ∀W⊆T₀∪T₁,W.card=(W∩T₀).card+(W∩T₁).card∧
   W.sum id=(W∩T₀).sum id+(W∩T₁).sum id:=by
  intro W hW
  have he:(W∩T₀)∪(W∩T₁)=W:=by
   ext z
   simp only [mem_union,mem_inter]
   constructor
   ·rintro (⟨h,_⟩| ⟨h,_⟩)<;>exact h
   ·intro hz
    rcases mem_union.mp (hW hz) with h| h
    ·exact Or.inl ⟨hz,h⟩
    ·exact Or.inr ⟨hz,h⟩
  have hd:=hdisj.mono (inter_subset_right (s₁:=W)) (inter_subset_right (s₁:=W))
  exact ⟨by rw [←card_union_of_disjoint hd,he],by rw [←sum_union hd,he]⟩
 obtain ⟨hUc,hUs⟩:=hsplit U hU
 obtain ⟨hVc,hVs⟩:=hsplit V hV
 have hle0:(U∩T₀).card+(V∩T₀).card≤T₀.card:=by
  rw [←card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)
 have hle1:(U∩T₁).card+(V∩T₁).card≤T₁.card:=by
  rw [←card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)
 by_cases hcard0:U.card=0
 ·rw [card_eq_zero.mp hcard0,card_eq_zero.mp (by omega:V.card=0)]
 by_cases hcard1:U.card=1
 ·obtain ⟨x,rfl⟩:=card_eq_one.mp hcard1
  obtain ⟨y,rfl⟩:=card_eq_one.mp (by omega:V.card=1)
  simp only [sum_singleton,id_eq] at hs
  rw [hs]
 ·have hcard2:U.card=2:=by omega
  exfalso
  by_cases hu1:(U∩T₁).card=1
  ·have hv1:(V∩T₁).card=1:=by omega
   have hu0:(U∩T₀).card=1:=by omega
   have hv0:(V∩T₀).card=1:=by omega
   obtain ⟨x,hx⟩:=card_eq_one.mp hu0
   obtain ⟨x',hx'⟩:=card_eq_one.mp hv0
   obtain ⟨y,hy⟩:=card_eq_one.mp hu1
   obtain ⟨y',hy'⟩:=card_eq_one.mp hv1
   have hxU:x∈U∩T₀:=hx▸mem_singleton_self x
   have hx'V:x'∈V∩T₀:=hx'▸mem_singleton_self x'
   have hyU:y∈U∩T₁:=hy▸mem_singleton_self y
   have hy'V:y'∈V∩T₁:=hy'▸mem_singleton_self y'
   have hxx':x≠x':=fun h↦
    disjoint_left.mp hUV (mem_inter.mp hxU).1 (h▸(mem_inter.mp hx'V).1)
   have hyy':y≠y':=fun h↦
    disjoint_left.mp hUV (mem_inter.mp hyU).1 (h▸(mem_inter.mp hy'V).1)
   rw [hx,hy] at hUs
   rw [hx',hy'] at hVs
   simp only [sum_singleton,id_eq] at hUs hVs hs
   have heq:x-x'= -(y-y'):=by omega
   exact hdiff x (mem_inter.mp hxU).2 x' (mem_inter.mp hx'V).2 hxx'
    y (mem_inter.mp hyU).2 y' (mem_inter.mp hy'V).2 hyy' (by rw [heq,abs_neg])
  ·by_cases hu2:(U∩T₁).card=0
   ·have hv1:(V∩T₁).card=2:=by omega
    have hu0:(U∩T₀).card=2:=by omega
    have hv0:(V∩T₀).card=0:=by omega
    obtain ⟨x,x',hxx',hx⟩:=card_eq_two.mp hu0
    obtain ⟨y,y',hyy',hy⟩:=card_eq_two.mp hv1
    have hx0:x∈T₀:=(mem_inter.mp (hx▸(by simp:x∈({x,x'}:Finset ℤ)))).2
    have hx'0:x'∈T₀:=(mem_inter.mp (hx▸(by simp:x'∈({x,x'}:Finset ℤ)))).2
    have hy1:y∈T₁:=(mem_inter.mp (hy▸(by simp:y∈({y,y'}:Finset ℤ)))).2
    have hy'1:y'∈T₁:=(mem_inter.mp (hy▸(by simp:y'∈({y,y'}:Finset ℤ)))).2
    rw [hx,card_eq_zero.mp hu2,sum_pair hxx',sum_empty,add_zero] at hUs
    rw [hy,card_eq_zero.mp hv0,sum_pair hyy',sum_empty,zero_add] at hVs
    simp only [id_eq] at hUs hVs hs
    exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
   ·have hu1':(U∩T₁).card=2:=by omega
    have hv1:(V∩T₁).card=0:=by omega
    have hu0:(U∩T₀).card=0:=by omega
    have hv0:(V∩T₀).card=2:=by omega
    obtain ⟨x,x',hxx',hx⟩:=card_eq_two.mp hv0
    obtain ⟨y,y',hyy',hy⟩:=card_eq_two.mp hu1'
    have hx0:x∈T₀:=(mem_inter.mp (hx▸(by simp:x∈({x,x'}:Finset ℤ)))).2
    have hx'0:x'∈T₀:=(mem_inter.mp (hx▸(by simp:x'∈({x,x'}:Finset ℤ)))).2
    have hy1:y∈T₁:=(mem_inter.mp (hy▸(by simp:y∈({y,y'}:Finset ℤ)))).2
    have hy'1:y'∈T₁:=(mem_inter.mp (hy▸(by simp:y'∈({y,y'}:Finset ℤ)))).2
    rw [hy,card_eq_zero.mp hu0,sum_pair hyy',sum_empty,zero_add] at hUs
    rw [hx,card_eq_zero.mp hv1,sum_pair hxx',sum_empty,add_zero] at hVs
    simp only [id_eq] at hUs hVs hs
    exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
lemma zm {x y z u v:ℤ} (h1:x<y) (h2:y<z)
  (hu:u∈({x,y,z}:Finset ℤ)) (hv:v∈({x,y,z}:Finset ℤ)) (hne:u≠v):
  (|u-v| =y-x∨ |u-v| =z-y∨ |u-v| =z-x)∧
  (u+v=x+y∨u+v=x+z∨u+v=y+z):=by
 simp only [mem_insert,mem_singleton] at hu hv
 have hxy: |x-y| =y-x:=by rw [abs_of_nonpos (by omega)];ring
 have hyx: |y-x| =y-x:=abs_of_nonneg (by omega)
 have hxz: |x-z| =z-x:=by rw [abs_of_nonpos (by omega)];ring
 have hzx: |z-x| =z-x:=abs_of_nonneg (by omega)
 have hyz: |y-z| =z-y:=by rw [abs_of_nonpos (by omega)];ring
 have hzy: |z-y| =z-y:=abs_of_nonneg (by omega)
 rcases hu with rfl| rfl| rfl<;>rcases hv with rfl| rfl| rfl<;>
  (try exact absurd rfl hne)<;>
  exact ⟨by omega,by omega⟩
lemma zH {x y u v:ℤ} (h1:x<y)
  (hu:u∈({x,y}:Finset ℤ)) (hv:v∈({x,y}:Finset ℤ)) (hne:u≠v):
  |u-v| =y-x∧u+v=x+y:=by
 simp only [mem_insert,mem_singleton] at hu hv
 have hxy: |x-y| =y-x:=by rw [abs_of_nonpos (by omega)];ring
 have hyx: |y-x| =y-x:=abs_of_nonneg (by omega)
 rcases hu with rfl| rfl<;>rcases hv with rfl| rfl<;>
  (try exact absurd rfl hne)<;>
  exact ⟨by omega,by omega⟩
lemma zR {X₀ X₁:Finset ℤ} {q r:ℤ}
  (hq:0<q) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  {p₀ a b q₀ c d:ℤ} (ha:0<a) (hab:a<b) (hc:0<c) (hcd:c<d)
  (hX₀:X₀={p₀,p₀+a,p₀+b,p₀+a+b})
  (hX₁:X₁={q₀,q₀+c,q₀+d,q₀+c+d})
  (hord:2*p₀+a+b<2*q₀+c+d∨
   (2*p₀+a+b=2*q₀+c+d∧a+b≤c+d)):
  ∃D⊆X₀∪X₁,D.card=5∧L D:=by
 have hdisj:Disjoint X₀ X₁:=(yQ hq h0 h1).1
 have finish (u₁ u₂ u₃ v₁ v₂:ℤ)
   (hu12:u₁<u₂) (hu23:u₂<u₃) (hv12:v₁<v₂)
   (hU:({u₁,u₂,u₃}:Finset ℤ)⊆X₀) (hV:({v₁,v₂}:Finset ℤ)⊆X₁)
   (hd1:u₂-u₁≠v₂-v₁) (hd2:u₃-u₂≠v₂-v₁) (hd3:u₃-u₁≠v₂-v₁)
   (hs1:u₁+u₂≠v₁+v₂) (hs2:u₁+u₃≠v₁+v₂) (hs3:u₂+u₃≠v₁+v₂):
   ∃D⊆X₀∪X₁,D.card=5∧L D:=by
  have hUc:({u₁,u₂,u₃}:Finset ℤ).card=3:=by
   simp [show u₁≠u₂ by omega,show u₁≠u₃ by omega,show u₂≠u₃ by omega]
  have hVc:({v₁,v₂}:Finset ℤ).card=2:=card_pair (by omega)
  obtain ⟨hUVd,haff⟩:=zC hq
   (fun x hx↦h0 x (hU hx)) (fun y hy↦h1 y (hV hy)) (by omega) (by omega)
   (by
    intro x hx x' hx' hxx' y hy y' hy' hyy'
    have hpx:=(zm hu12 hu23 hx hx' hxx').1
    have hpy:=(zH hv12 hy hy' hyy').1
    omega)
   (by
    intro x hx x' hx' hxx' y hy y' hy' hyy'
    have hpx:=(zm hu12 hu23 hx hx' hxx').2
    have hpy:=(zH hv12 hy hy' hyy').2
    omega)
  refine ⟨{u₁,u₂,u₃}∪{v₁,v₂},union_subset_union hU hV, ?_,haff⟩
  rw [card_union_of_disjoint hUVd,hUc,hVc]
 have hTa:({p₀,p₀+a,p₀+b}:Finset ℤ)⊆X₀:=by
  rw [hX₀];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have hTb:({p₀,p₀+a,p₀+a+b}:Finset ℤ)⊆X₀:=by
  rw [hX₀];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have hV13:({q₀+c,q₀+c+d}:Finset ℤ)⊆X₁:=by
  rw [hX₁];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have hV23:({q₀+d,q₀+c+d}:Finset ℤ)⊆X₁:=by
  rw [hX₁];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 have hV03:({q₀,q₀+c+d}:Finset ℤ)⊆X₁:=by
  rw [hX₁];intro x hx;simp only [mem_insert,mem_singleton] at hx⊢;tauto
 by_cases hd:d≠a∧d≠b-a∧d≠b
 ·exact finish p₀ (p₀+a) (p₀+b) (q₀+c) (q₀+c+d) (by omega) (by omega) (by omega)
   hTa hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases hc':c≠a∧c≠b-a∧c≠b
 ·exact finish p₀ (p₀+a) (p₀+b) (q₀+d) (q₀+c+d) (by omega) (by omega) (by omega)
   hTa hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases hcab:c=a∧d=b
 ·have hlt:2*p₀+a+b<2*q₀+c+d:=by
   rcases hord with h| ⟨heq,_⟩
   ·exact h
   ·exfalso
    have hpq:p₀=q₀:=by omega
    have hp:p₀∈X₀:=by rw [hX₀];simp
    have hq':p₀∈X₁:=by rw [hX₁,hpq];simp
    exact disjoint_left.mp hdisj hp hq'
  exact finish p₀ (p₀+a) (p₀+b) q₀ (q₀+c+d) (by omega) (by omega) (by omega)
   hTa hV03 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases hcbab:c=b-a∧d=b
 ·exact finish p₀ (p₀+a) (p₀+a+b) (q₀+d) (q₀+c+d) (by omega) (by omega) (by omega)
   hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 by_cases hcaba:c=a∧d=b-a
 ·exact finish p₀ (p₀+a) (p₀+a+b) (q₀+c) (q₀+c+d) (by omega) (by omega) (by omega)
   hTb hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 ·have hcb:c=b-a∧d=a:=by omega
  exact finish p₀ (p₀+a) (p₀+a+b) (q₀+d) (q₀+c+d) (by omega) (by omega) (by omega)
   hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma yO {X:Finset ℤ} (hX:8≤X.card):
  ∃D⊆X,D.card=5∧L D:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,hX₀ne,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=X.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 by_cases h5:5≤X₀.card
 ·obtain ⟨F,hF,hFc,hFaff⟩:=zn h5
  obtain ⟨a,ha⟩:=hX₁ne
  obtain ⟨hna,haff⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a ha) hFaff
  exact ⟨insert a F,insert_subset (hX₁ ha) (hF.trans hX₀),
   by rw [card_insert_of_notMem hna,hFc],haff⟩
 ·have hc0:X₀.card=4:=by omega
  have hc1:X₁.card=4:=by omega
  by_cases haff0:L X₀
  ·obtain ⟨a,ha⟩:=hX₁ne
   obtain ⟨hna,haff⟩:=aff_insert_of_split hq h0 (h1 a ha) haff0
   exact ⟨insert a X₀,insert_subset (hX₁ ha) hX₀,
    by rw [card_insert_of_notMem hna,hc0],haff⟩
  by_cases haff1:L X₁
  ·obtain ⟨a,ha⟩:=hX₀ne
   have h0': ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
   obtain ⟨hna,haff⟩:=aff_insert_of_split hq h1 (h0' a ha) haff1
   exact ⟨insert a X₁,insert_subset (hX₀ ha) hX₁,
    by rw [card_insert_of_notMem hna,hc1],haff⟩
  ·obtain ⟨p₀,p₁,p₂,p₃,hp1,hp2,hp3,hpEq⟩:=zx hc0
   obtain ⟨q₀,q₁,q₂,q₃,hq1,hq2,hq3,hqEq⟩:=zx hc1
   have hpeq:p₀+p₃=p₁+p₂:=by
    by_contra hne
    exact haff0 (hpEq▸(zw hp1 hp2 hp3).mpr hne)
   have hqeq:q₀+q₃=q₁+q₂:=by
    by_contra hne
    exact haff1 (hqEq▸(zw hq1 hq2 hq3).mpr hne)
   let a:=p₁-p₀
   let b:=p₂-p₀
   let c:=q₁-q₀
   let d:=q₂-q₀
   have hpEq':X₀={p₀,p₀+a,p₀+b,p₀+a+b}:=by
    have h1:p₁=p₀+a:=by omega
    have h2:p₂=p₀+b:=by omega
    have h3:p₃=p₀+a+b:=by omega
    rw [hpEq,h1,h2,h3]
   have hqEq':X₁={q₀,q₀+c,q₀+d,q₀+c+d}:=by
    have h1:q₁=q₀+c:=by omega
    have h2:q₂=q₀+d:=by omega
    have h3:q₃=q₀+c+d:=by omega
    rw [hqEq,h1,h2,h3]
   by_cases hord:2*p₀+a+b<2*q₀+c+d∨
     (2*p₀+a+b=2*q₀+c+d∧a+b≤c+d)
   ·obtain ⟨D,hD,hDc,hDa⟩:=zR hq h0 h1
     (by omega) (by omega) (by omega) (by omega) hpEq' hqEq' hord
    exact ⟨D,hD.trans (by rw [hunion]),hDc,hDa⟩
   ·have h0': ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
     (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
    have hord':2*q₀+c+d<2*p₀+a+b∨
      (2*q₀+c+d=2*p₀+a+b∧c+d≤a+b):=by omega
    obtain ⟨D,hD,hDc,hDa⟩:=zR hq h1 h0'
     (by omega) (by omega) (by omega) (by omega) hqEq' hpEq' hord'
    exact ⟨D,hD.trans (by rw [union_comm,hunion]),hDc,hDa⟩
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
  (hunion:X₀∪X₁=X) (hno: ∀F⊆X,F.card=5→ ¬L F)
  (huv:u<v) (hu:u∈X₁) (hv:v∈X₁) (h12:u₁<u₂) (h23:u₂<u₃)
  (hU:({u₁,u₂,u₃}:Finset ℤ)⊆X₀):
  (v-u=u₂-u₁∨v-u=u₃-u₂∨v-u=u₃-u₁)∨
   (u+v=u₁+u₂∨u+v=u₁+u₃∨u+v=u₂+u₃):=by
 by_contra hok
 simp only [not_or] at hok
 obtain ⟨⟨hd1,hd2,hd3⟩,hs1,hs2,hs3⟩:=hok
 have hUc:({u₁,u₂,u₃}:Finset ℤ).card=3:=by
  rw [card_insert_of_notMem,card_pair (ne_of_lt h23)]
  simp only [mem_insert,mem_singleton,not_or]
  exact ⟨ne_of_lt h12,ne_of_lt (h12.trans h23)⟩
 have hVc:({u,v}:Finset ℤ).card=2:=card_pair (ne_of_lt huv)
 have hV:({u,v}:Finset ℤ)⊆X₁:=insert_subset hu (singleton_subset_iff.mpr hv)
 obtain ⟨hUVd,haff⟩:=zC hq
  (fun x hx↦h0 x (hU hx)) (fun y hy↦h1 y (hV hy)) (by rw [hUc]) (by rw [hVc];omega)
  (by
   intro x hx x' hx' hxx' y hy y' hy' hyy' heq
   have hpx:=(zm h12 h23 hx hx' hxx').1
   have hpy:=(zH huv hy hy' hyy').1
   rw [heq,hpy] at hpx
   rcases hpx with h| h| h
   ·exact hd1 h
   ·exact hd2 h
   ·exact hd3 h)
  (by
   intro x hx x' hx' hxx' y hy y' hy' hyy' heq
   have hpx:=(zm h12 h23 hx hx' hxx').2
   have hpy:=(zH huv hy hy' hyy').2
   rw [heq,hpy] at hpx
   rcases hpx with h| h| h
   ·exact hs1 h
   ·exact hs2 h
   ·exact hs3 h)
 exact hno ({u₁,u₂,u₃}∪{u,v}) ((union_subset_union hU hV).trans (by rw [hunion]))
  (by rw [card_union_of_disjoint hUVd,hUc,hVc]) haff
lemma wk {u v p₀ p₁ p₂ p₃ a b:ℤ} (ha:0<a) (hab:a<b)
  (hp1:p₁=p₀+a) (hp2:p₂=p₀+b) (hp3:p₃=p₀+a+b)
  (hs:u+v≠2*p₀+a+b) (hda:v-u≠a) (hdb:v-u≠b)
  (c1:(v-u=p₁-p₀∨v-u=p₂-p₁∨v-u=p₂-p₀)∨
   (u+v=p₀+p₁∨u+v=p₀+p₂∨u+v=p₁+p₂))
  (c2:(v-u=p₂-p₁∨v-u=p₃-p₂∨v-u=p₃-p₁)∨
   (u+v=p₁+p₂∨u+v=p₁+p₃∨u+v=p₂+p₃))
  (c3:(v-u=p₁-p₀∨v-u=p₃-p₁∨v-u=p₃-p₀)∨
   (u+v=p₀+p₁∨u+v=p₀+p₃∨u+v=p₁+p₃))
  (c4:(v-u=p₂-p₀∨v-u=p₃-p₂∨v-u=p₃-p₀)∨
   (u+v=p₀+p₂∨u+v=p₀+p₃∨u+v=p₂+p₃)):False:=by
 subst hp1 hp2 hp3
 by_cases hD:v-u=b-a
 ·clear c1 c2
  rcases c3 with (h| h| h)| (h| h| h)
  ·exact hda (by linarith)
  ·exact hdb (by linarith)
  ·linarith
  ·rcases c4 with (h'| h'| h')| (h'| h'| h')
   ·exact hdb (by linarith)
   ·exact hda (by linarith)
   ·linarith
   ·linarith
   ·exact hs (by linarith)
   ·linarith
  ·exact hs (by linarith)
  ·rcases c4 with (h'| h'| h')| (h'| h'| h')
   ·exact hdb (by linarith)
   ·exact hda (by linarith)
   ·linarith
   ·linarith
   ·exact hs (by linarith)
   ·linarith
 ·clear c3 c4
  rcases c1 with (h| h| h)| (h| h| h)
  ·exact hda (by linarith)
  ·exact hD (by linarith)
  ·exact hdb (by linarith)
  ·rcases c2 with (h'| h'| h')| (h'| h'| h')
   ·exact hD (by linarith)
   ·exact hda (by linarith)
   ·exact hdb (by linarith)
   ·exact hs (by linarith)
   ·linarith
   ·linarith
  ·rcases c2 with (h'| h'| h')| (h'| h'| h')
   ·exact hD (by linarith)
   ·exact hda (by linarith)
   ·exact hdb (by linarith)
   ·exact hs (by linarith)
   ·linarith
   ·linarith
  ·exact hs (by linarith)
lemma vd {y₀ y₁ y₂ a b S:ℤ} (hy1:y₀<y₁) (hy2:y₁<y₂) (ha:0<a) (hab:a<b)
  (h01:y₀+y₁=S∨y₁-y₀=a∨y₁-y₀=b)
  (h12:y₁+y₂=S∨y₂-y₁=a∨y₂-y₁=b)
  (h02:y₀+y₂=S∨y₂-y₀=a∨y₂-y₀=b):
  (y₁-y₀=a∧y₂-y₁=a∧y₀+y₂=S)∨(y₁-y₀=b∧y₂-y₁=b∧y₀+y₂=S)∨
   (y₁-y₀=a∧y₂-y₁=a∧y₂-y₀=b)∨(y₀+y₁=S∧y₁-y₀=b-a)∨
   (y₁+y₂=S∧y₂-y₁=b-a)∨(y₀+y₂=S∧y₂-y₀=a+b):=by
 rcases h02 with h02| h02| h02
 ·rcases h01 with h01| h01| h01
  ·exfalso;linarith
  ·rcases h12 with h12| h12| h12
   ·exfalso;linarith
   ·exact Or.inl ⟨h01,h12,h02⟩
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02,by linarith⟩))))
  ·rcases h12 with h12| h12| h12
   ·exfalso;linarith
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02,by linarith⟩))))
   ·exact Or.inr (Or.inl ⟨h01,h12,h02⟩)
 ·exfalso
  rcases h01 with h01| h01| h01<;>rcases h12 with h12| h12| h12<;>linarith
 ·rcases h01 with h01| h01| h01
  ·rcases h12 with h12| h12| h12
   ·exfalso;linarith
   ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01,by linarith⟩)))
   ·exfalso;linarith
  ·rcases h12 with h12| h12| h12
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12,by linarith⟩))))
   ·exact Or.inr (Or.inr (Or.inl ⟨h01,h12,h02⟩))
   ·exfalso;linarith
  ·exfalso;linarith
lemma wa {X X₀ X₁:Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b:ℤ}
  (hunion:X₀∪X₁=X) (hpEq:X₀={p₀,p₁,p₂,p₃}) (hyEq:X₁={y₀,y₁,y₂})
  (ha:0<a) (hab:a<b) (hp1':p₁=p₀+a) (hp2':p₂=p₀+b)
  (hp3':p₃=p₀+a+b) (hn01:y₀≠p₁)
  (hd1:y₁-y₀=a) (hd2:y₂-y₁=a) (hsum:y₀+y₂=2*p₀+a+b):
  ∃x a' b':ℤ,0<a'∧a'<b'∧
   X={x,x-a',x+a',x-b',x+b',x-(a'+b'),x+(a'+b')}:=by
 have h2y1:2*y₁=2*p₀+a+b:=by linear_combination hsum+hd1-hd2
 obtain ⟨u,hu0⟩: ∃u,y₁=p₀+a+u:=⟨y₁-p₀-a,by ring⟩
 have hu:2*u=b-a:=by linear_combination h2y1-2*hu0
 have hu_pos:0<u:=by linarith
 have hu_ne:u≠a:=fun heq↦hn01 (by linear_combination-hd1+hu0-hp1'+heq)
 have ep1:p₁=y₁-u:=by linear_combination hp1'-hu0
 have ep2:p₂=y₁+u:=by linear_combination hp2'-hu0-hu
 have ey0:y₀=y₁-a:=by linear_combination-hd1
 have ey2:y₂=y₁+a:=by linear_combination hd2
 rcases lt_or_gt_of_ne hu_ne with hua| hua
 ·refine ⟨y₁,u,a,hu_pos,hua, ?_⟩
  have ep0:p₀=y₁-(u+a):=by linear_combination-hu0
  have ep3:p₃=y₁+(u+a):=by linear_combination hp3'-hu0-hu
  rw [←hunion,hpEq,hyEq,ep0,ep1,ep2,ep3,ey0,ey2]
  exact wv y₁ u a
 ·refine ⟨y₁,a,u,ha,hua, ?_⟩
  have ep0:p₀=y₁-(a+u):=by linear_combination-hu0
  have ep3:p₃=y₁+(a+u):=by linear_combination hp3'-hu0-hu
  rw [←hunion,hpEq,hyEq,ep0,ep1,ep2,ep3,ey0,ey2]
  exact wu y₁ u a
lemma ve {X X₀ X₁:Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b:ℤ}
  (hunion:X₀∪X₁=X) (hpEq:X₀={p₀,p₁,p₂,p₃}) (hyEq:X₁={y₀,y₁,y₂})
  (ha:0<a) (hab:a<b) (hp1':p₁=p₀+a) (hp2':p₂=p₀+b)
  (hp3':p₃=p₀+a+b)
  (hd1:y₁-y₀=b) (hd2:y₂-y₁=b) (hsum:y₀+y₂=2*p₀+a+b):
  ∃x a' b':ℤ,0<a'∧a'<b'∧
   X={x,x-a',x+a',x-b',x+b',x-(a'+b'),x+(a'+b')}:=by
 have h2y1:2*y₁=2*p₀+a+b:=by linear_combination hsum+hd1-hd2
 obtain ⟨v,hv0⟩: ∃v,y₁=p₀+v:=⟨y₁-p₀,by ring⟩
 obtain ⟨u,hu0⟩: ∃u,v=a+u:=⟨v-a,by ring⟩
 have hv:2*v=a+b:=by linear_combination h2y1-2*hv0
 have hu:2*u=b-a:=by linear_combination hv-2*hu0
 refine ⟨y₁,u,v,by linarith,by linarith, ?_⟩
 have ep0:p₀=y₁-v:=by linear_combination-hv0
 have ep1:p₁=y₁-u:=by linear_combination hp1'-hv0-hu0
 have ep2:p₂=y₁+u:=by linear_combination hp2'-hv0-hv+hu0
 have ep3:p₃=y₁+v:=by linear_combination hp3'-hv0-hv
 have ey0:y₀=y₁-(u+v):=by linear_combination-hd1+hv-hu0
 have ey2:y₂=y₁+(u+v):=by linear_combination hd2-hv+hu0
 rw [←hunion,hpEq,hyEq,ep0,ep1,ep2,ep3,ey0,ey2]
 exact wt y₁ u v
lemma vZ {X X₀ X₁:Finset ℤ} {q r p₀ p₁ p₃ y₀ y₁ y₂ a b:ℤ} (hq:0<q)
  (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  (hunion:X₀∪X₁=X) (hno: ∀F⊆X,F.card=5→ ¬L F)
  (hyEq:X₁={y₀,y₁,y₂}) (hy1:y₀<y₁) (hy2:y₁<y₂) (hc1:X₁.card=3)
  (hm0:p₀∈X₀) (hm3:p₃∈X₀) (ha:0<a) (hab:a<b)
  (hp1':p₁=p₀+a) (hp3':p₃=p₀+a+b) (hn00:y₀≠p₀) (hn01:y₀≠p₁)
  (e1:y₁-y₀=a) (e2:y₂-y₁=a) (e3:y₂-y₀=b):
  y₀+y₂=2*p₀+a+b:=by
 by_contra hne
 have h0': ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
  (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
 have hV:({p₀,p₃}:Finset ℤ)⊆X₀:=insert_subset hm0 (singleton_subset_iff.mpr hm3)
 have hp03:p₀<p₃:=by linarith
 have hVc:({p₀,p₃}:Finset ℤ).card=2:=card_pair (ne_of_lt hp03)
 obtain ⟨hUVd,haff⟩:=zC hq
  h1 (fun x hx↦h0' x (hV hx)) (by rw [hc1]) (by rw [hVc];omega)
  (by
   intro x hx x' hx' hxx' y hy y' hy' hyy' heq
   rw [hyEq] at hx hx'
   have hpx:=(zm hy1 hy2 hx hx' hxx').1
   have hpy:=(zH hp03 hy hy' hyy').1
   rw [heq,hpy] at hpx
   rcases hpx with h| h| h<;>linarith)
  (by
   intro x hx x' hx' hxx' y hy y' hy' hyy' heq
   rw [hyEq] at hx hx'
   have hpx:=(zm hy1 hy2 hx hx' hxx').2
   have hpy:=(zH hp03 hy hy' hyy').2
   rw [heq,hpy] at hpx
   rcases hpx with h| h| h
   ·exact hn01 (by linarith)
   ·exact hne (by linarith)
   ·exact hn00 (by linarith))
 exact hno (X₁∪{p₀,p₃})
  ((union_subset_union (Subset.refl X₁) hV).trans (by rw [union_comm,hunion]))
  (by rw [card_union_of_disjoint hUVd,hc1,hVc]) haff
lemma yj {X:Finset ℤ} (hXc:X.card=7)
  (hno: ∀F⊆X,F.card=5→ ¬L F):
  ∃x a b:ℤ,0<a∧a<b∧
   X={x,x-a,x+a,x-b,x+b,x-(a+b),x+(a+b)}:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,_,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=7:=by rw [←card_union_of_disjoint hdisj,hunion,hXc]
 have hnot5: ¬(5≤X₀.card):=by
  intro h5
  obtain ⟨F,hF,hFc,hFaff⟩:=zn h5
  obtain ⟨a,ha⟩:=hX₁ne
  obtain ⟨hna,haff⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a ha) hFaff
  exact hno (insert a F) (insert_subset (hX₁ ha) (hF.trans hX₀))
   (by rw [card_insert_of_notMem hna,hFc]) haff
 have hc0:X₀.card=4:=by omega
 have hc1:X₁.card=3:=by omega
 have haff0: ¬L X₀:=by
  intro haff
  obtain ⟨a,ha⟩:=hX₁ne
  obtain ⟨hna,haff'⟩:=aff_insert_of_split hq h0 (h1 a ha) haff
  exact hno (insert a X₀) (insert_subset (hX₁ ha) hX₀)
   (by rw [card_insert_of_notMem hna,hc0]) haff'
 obtain ⟨p₀,p₁,p₂,p₃,hp1,hp2,hp3,hpEq⟩:=zx hc0
 obtain ⟨y₀,y₁,y₂,hy1,hy2,hyEq⟩:=zS hc1
 have hpeq:p₀+p₃=p₁+p₂:=by
  by_contra hne
  exact haff0 (hpEq▸(zw hp1 hp2 hp3).mpr hne)
 let a:=p₁-p₀
 let b:=p₂-p₀
 have ha:0<a:=by omega
 have hab:a<b:=by omega
 have hp1':p₁=p₀+a:=by omega
 have hp2':p₂=p₀+b:=by omega
 have hp3':p₃=p₀+a+b:=by omega
 have hm0:p₀∈X₀:=by rw [hpEq];exact mem_insert_self _ _
 have hm1:p₁∈X₀:=by rw [hpEq];exact mem_insert_of_mem (mem_insert_self _ _)
 have hm2:p₂∈X₀:=by
  rw [hpEq];exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
 have hm3:p₃∈X₀:=by
  rw [hpEq]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
 have hpair_bad: ∀u v:ℤ,u<v→u∈X₁→v∈X₁→
   u+v=2*p₀+a+b∨v-u=a∨v-u=b:=by
  intro u v huv hu hv
  by_contra hbad
  simp only [not_or] at hbad
  obtain ⟨hs,hda,hdb⟩:=hbad
  exact wk ha hab hp1' hp2' hp3' hs hda hdb
   (yu hq h0 h1 hunion hno huv hu hv hp1 hp2
    (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm2))))
   (yu hq h0 h1 hunion hno huv hu hv hp2 hp3
    (insert_subset hm1 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
   (yu hq h0 h1 hunion hno huv hu hv hp1 (hp2.trans hp3)
    (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm3))))
   (yu hq h0 h1 hunion hno huv hu hv (hp1.trans hp2) hp3
    (insert_subset hm0 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
 have hy0X:y₀∈X₁:=by rw [hyEq];exact mem_insert_self _ _
 have hy1X:y₁∈X₁:=by rw [hyEq];exact mem_insert_of_mem (mem_insert_self _ _)
 have hy2X:y₂∈X₁:=by
  rw [hyEq];exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
 have hnot_in: ∀y∈X₁,y≠p₀∧y≠p₁∧y≠p₂∧y≠p₃:=by
  intro y hy
  have hn:y∉X₀:=fun hm↦disjoint_left.mp hdisj hm hy
  rw [hpEq] at hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact hn
 obtain ⟨hn00,hn01,-,-⟩:=hnot_in y₀ hy0X
 obtain ⟨-,hn11,-,-⟩:=hnot_in y₁ hy1X
 rcases vd hy1 hy2 ha hab (hpair_bad y₀ y₁ hy1 hy0X hy1X)
   (hpair_bad y₁ y₂ hy2 hy1X hy2X) (hpair_bad y₀ y₂ (hy1.trans hy2) hy0X hy2X) with
  ⟨e1,e2,e3⟩| ⟨e1,e2,e3⟩| ⟨e1,e2,e3⟩| ⟨e1,e2⟩| ⟨e1,e2⟩| ⟨e1,e2⟩
 ·exact wa hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2 e3
 ·exact ve hunion hpEq hyEq ha hab hp1' hp2' hp3' e1 e2 e3
 ·exact wa hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2
   (vZ hq h0 h1 hunion hno hyEq hy1 hy2 hc1 hm0 hm3 ha hab hp1' hp3' hn00 hn01
    e1 e2 e3)
 ·exact absurd (by linarith:y₀=p₁) hn01
 ·exact absurd (by linarith:y₁=p₁) hn11
 ·exact absurd (by linarith:y₀=p₀) hn00
lemma y7 {X₀ X₁:Finset ℤ} {q r:ℤ}
  (hq:0<q) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  {x a b y c d:ℤ} (ha:0<a) (hab:a<b) (hc:0<c) (hcd:c<d)
  (hX₀:X₀={x,x-a,x+a,x-b,x+b,x-(a+b),x+(a+b)})
  (hX₁:X₁={y,y-c,y+c,y-d,y+d,y-(c+d),y+(c+d)})
  (hle:a+b≤c+d) (hxy:x<y):
  ∃D⊆X₀∪X₁,D.card=6∧L D:=by
 have finish (u₁ u₂ u₃ v₁ v₂ v₃:ℤ)
   (hu12:u₁<u₂) (hu23:u₂<u₃) (hv12:v₁<v₂) (hv23:v₂<v₃)
   (hU:({u₁,u₂,u₃}:Finset ℤ)⊆X₀) (hV:({v₁,v₂,v₃}:Finset ℤ)⊆X₁)
   (hdiff: ∀du dv:ℤ,
    (du=u₂-u₁∨du=u₃-u₂∨du=u₃-u₁)→
    (dv=v₂-v₁∨dv=v₃-v₂∨dv=v₃-v₁)→du≠dv)
   (hsum: ∀su sv:ℤ,
    (su=u₁+u₂∨su=u₁+u₃∨su=u₂+u₃)→
    (sv=v₁+v₂∨sv=v₁+v₃∨sv=v₂+v₃)→su≠sv):
   ∃D⊆X₀∪X₁,D.card=6∧L D:=by
  have hUc:({u₁,u₂,u₃}:Finset ℤ).card=3:=by
   simp [show u₁≠u₂ by omega,show u₁≠u₃ by omega,show u₂≠u₃ by omega]
  have hVc:({v₁,v₂,v₃}:Finset ℤ).card=3:=by
   simp [show v₁≠v₂ by omega,show v₁≠v₃ by omega,show v₂≠v₃ by omega]
  obtain ⟨hUVd,haff⟩:=zC hq
   (fun z hz↦h0 z (hU hz)) (fun z hz↦h1 z (hV hz)) (by omega) (by omega)
   (by
    intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
    exact hdiff _ _ (zm hu12 hu23 hz₁ hz₂ hne).1
     (zm hv12 hv23 hw₁ hw₂ hne').1)
   (by
    intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
    exact hsum _ _ (zm hu12 hu23 hz₁ hz₂ hne).2
     (zm hv12 hv23 hw₁ hw₂ hne').2)
  refine ⟨{u₁,u₂,u₃}∪{v₁,v₂,v₃},union_subset_union hU hV, ?_,haff⟩
  rw [card_union_of_disjoint hUVd,hUc,hVc]
 have hT1:({y-(c+d),y,y+(c+d)}:Finset ℤ)⊆X₁:=by
  rw [hX₁];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
 have hU_bot:({x-(a+b),x-b,x-a}:Finset ℤ)⊆X₀:=by
  rw [hX₀];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
 by_cases hneq:2*y-(c+d)≠2*x-(a+b)
 ·by_cases heq:a+b=c+d
  ·exact finish (x-(a+b)) (x-b) (x-a) (y-(c+d)) y (y+(c+d))
    (by omega) (by omega) (by omega) (by omega) hU_bot hT1
    (fun _ _ h1 h2↦by omega) (fun _ _ h1 h2↦by omega)
  ·have hlt:a+b<c+d:=by omega
   let s:=2*y-(c+d)
   have hU3:({x-b,x-a,x}:Finset ℤ)⊆X₀:=by
    rw [hX₀];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
   by_cases hs1:s≠2*x-(a+2*b)∧s≠2*x-(2*a+b)
   ·exact finish (x-(a+b)) (x-b) (x-a) (y-(c+d)) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) hU_bot hT1
     (fun _ _ h1 h2↦by omega) (fun _ _ h1 h2↦by omega)
   ·exact finish (x-b) (x-a) x (y-(c+d)) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) hU3 hT1
     (fun _ _ h1 h2↦by omega) (fun _ _ h1 h2↦by omega)
 ·push Not at hneq
  by_cases h2k:2*(y-x)≠a
  ·have hUa:({x-a,x,x+a}:Finset ℤ)⊆X₀:=by
    rw [hX₀];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
   exact finish (x-a) x (x+a) (y-(c+d)) y (y+(c+d))
    (by omega) (by omega) (by omega) (by omega) hUa hT1
    (fun _ _ h1 h2↦by omega) (fun _ _ h1 h2↦by omega)
  ·push Not at h2k
   by_cases hb2a:b≠2*a
   ·have hUb:({x-b,x,x+b}:Finset ℤ)⊆X₀:=by
     rw [hX₀];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
    exact finish (x-b) x (x+b) (y-(c+d)) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) hUb hT1
     (fun _ _ h1 h2↦by omega) (fun _ _ h1 h2↦by omega)
   ·push Not at hb2a
    have hT1':({y-d,y,y+(c+d)}:Finset ℤ)⊆X₁:=by
     rw [hX₁];intro z hz;simp only [mem_insert,mem_singleton] at hz⊢;tauto
    exact finish (x-(a+b)) (x-b) (x-a) (y-d) y (y+(c+d))
     (by omega) (by omega) (by omega) (by omega) hU_bot hT1'
     (fun _ _ h1 h2↦by omega) (fun _ _ h1 h2↦by omega)
lemma yW {X₀ X₁:Finset ℤ} {q r:ℤ}
  (hq:0<q) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀y∈X₁,y≡r+q [ZMOD 2*q])
  {x a b y c d:ℤ} (ha:0<a) (hab:a<b) (hc:0<c) (hcd:c<d)
  (hX₀:X₀={x,x-a,x+a,x-b,x+b,x-(a+b),x+(a+b)})
  (hX₁:X₁={y,y-c,y+c,y-d,y+d,y-(c+d),y+(c+d)}):
  ∃D⊆X₀∪X₁,D.card=6∧L D:=by
 have hdisj:Disjoint X₀ X₁:=(yQ hq h0 h1).1
 have hxy_ne:x≠y:=by
  intro h
  have hx:x∈X₀:=by rw [hX₀];simp
  have hy:x∈X₁:=by rw [hX₁,h];simp
  exact disjoint_left.mp hdisj hx hy
 have solve_ordered {A B:Finset ℤ} {r':ℤ}
   (hA: ∀z∈A,z≡r' [ZMOD 2*q]) (hB: ∀z∈B,z≡r'+q [ZMOD 2*q])
   {x' a' b' y' c' d':ℤ} (ha':0<a') (hab':a'<b') (hc':0<c') (hcd':c'<d')
   (hAeq:A={x',x'-a',x'+a',x'-b',x'+b',x'-(a'+b'),x'+(a'+b')})
   (hBeq:B={y',y'-c',y'+c',y'-d',y'+d',y'-(c'+d'),y'+(c'+d')})
   (hle:a'+b'≤c'+d') (hne:x'≠y'):
   ∃D⊆A∪B,D.card=6∧L D:=by
  by_cases hlt:x'<y'
  ·exact y7 hq hA hB ha' hab' hc' hcd' hAeq hBeq hle hlt
  ·have hgt: -x'< -y':=by omega
   let A':=A.image Neg.neg
   let B':=B.image Neg.neg
   have hA': ∀z∈A',z≡ -r' [ZMOD 2*q]:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    exact (hA w hw).neg
   have hB': ∀z∈B',z≡ -r'+q [ZMOD 2*q]:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    exact (hB w hw).neg.trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
   have hA'eq:A'={-x',-x'-a',-x'+a',-x'-b',-x'+b',
     -x'-(a'+b'),-x'+(a'+b')}:=by
    dsimp only [A'];rw [hAeq]
    ext z;simp only [mem_image,mem_insert,mem_singleton]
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
   have hB'eq:B'={-y',-y'-c',-y'+c',-y'-d',-y'+d',
     -y'-(c'+d'),-y'+(c'+d')}:=by
    dsimp only [B'];rw [hBeq]
    ext z;simp only [mem_image,mem_insert,mem_singleton]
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
   obtain ⟨D',hD',hD'c,hD'a⟩:=
    y7 hq hA' hB' ha' hab' hc' hcd' hA'eq hB'eq hle hgt
   refine ⟨D'.image Neg.neg, ?_, ?_,qL hD'a⟩
   ·intro z hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    rcases mem_union.mp (hD' hw) with hwA| hwB
    ·obtain ⟨u,hu,rfl⟩:=mem_image.mp hwA
     simpa using mem_union_left B hu
    ·obtain ⟨u,hu,rfl⟩:=mem_image.mp hwB
     simpa using mem_union_right A hu
   ·rw [card_image_of_injective _ neg_injective,hD'c]
 by_cases hle:a+b≤c+d
 ·exact solve_ordered h0 h1 ha hab hc hcd hX₀ hX₁ hle hxy_ne
 ·have h0': ∀z∈X₀,z≡(r+q)+q [ZMOD 2*q]:=fun z hz↦
   (h0 z hz).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
  obtain ⟨D,hD,hDc,hDa⟩:=
   solve_ordered h1 h0' hc hcd ha hab hX₁ hX₀ (by omega) hxy_ne.symm
  exact ⟨D,by rwa [union_comm] at hD,hDc,hDa⟩
lemma yU {X:Finset ℤ} (hX:14≤X.card):
  ∃D⊆X,D.card=6∧L D:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,hX₀ne,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=X.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 by_cases h8:8≤X₀.card
 ·obtain ⟨F,hF,hFc,hFaff⟩:=yO h8
  obtain ⟨a,ha⟩:=hX₁ne
  obtain ⟨hna,haff⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a ha) hFaff
  exact ⟨insert a F,insert_subset (hX₁ ha) (hF.trans hX₀),
   by rw [card_insert_of_notMem hna,hFc],haff⟩
 ·have hc0:X₀.card=7:=by omega
  have hc1:X₁.card=7:=by omega
  by_cases h50: ∃F⊆X₀,F.card=5∧L F
  ·obtain ⟨F,hF,hFc,hFaff⟩:=h50
   obtain ⟨a,ha⟩:=hX₁ne
   obtain ⟨hna,haff⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a ha) hFaff
   exact ⟨insert a F,insert_subset (hX₁ ha) (hF.trans hX₀),
    by rw [card_insert_of_notMem hna,hFc],haff⟩
  by_cases h51: ∃F⊆X₁,F.card=5∧L F
  ·obtain ⟨F,hF,hFc,hFaff⟩:=h51
   obtain ⟨a,ha⟩:=hX₀ne
   have h0': ∀x∈X₀,x≡(r+q)+q [ZMOD 2*q]:=fun x hx↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
   obtain ⟨hna,haff⟩:=aff_insert_of_split hq (fun x hx↦h1 x (hF hx)) (h0' a ha) hFaff
   exact ⟨insert a F,insert_subset (hX₀ ha) (hF.trans hX₁),
    by rw [card_insert_of_notMem hna,hFc],haff⟩
  ·push Not at h50 h51
   obtain ⟨x,a,b,ha,hab,hX₀eq⟩:=yj hc0 h50
   obtain ⟨y,c,d,hc,hcd,hX₁eq⟩:=yj hc1 h51
   obtain ⟨D,hD,hDc,hDa⟩:=
    yW hq h0 h1 ha hab hc hcd hX₀eq hX₁eq
   exact ⟨D,hD.trans (by rw [hunion]),hDc,hDa⟩
lemma zy {X:Finset ℤ} (hX:5≤X.card):
  ∃D⊆X,∃E⊆X,D.card=4∧E.card=4∧L D∧L E∧D.sum id≠E.sum id:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,_,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=X.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 by_cases h2:2≤X₁.card
 ·obtain ⟨F,hF,hFc⟩:=exists_subset_card_eq (show 3≤X₀.card by omega)
  obtain ⟨a₁,ha₁,a₂,ha₂,hne⟩:=one_lt_card.mp (show 1<X₁.card by omega)
  have hFaff:=zA (by omega:F.card≤3)
  obtain ⟨hn1,haff1⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a₁ ha₁) hFaff
  obtain ⟨hn2,haff2⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a₂ ha₂) hFaff
  refine ⟨insert a₁ F,insert_subset (hX₁ ha₁) (hF.trans hX₀),
   insert a₂ F,insert_subset (hX₁ ha₂) (hF.trans hX₀),
   by rw [card_insert_of_notMem hn1,hFc],by rw [card_insert_of_notMem hn2,hFc],
   haff1,haff2, ?_⟩
  rw [sum_insert hn1,sum_insert hn2]
  simp only [id_eq]
  omega
 ·obtain ⟨a,ha⟩:=hX₁ne
  obtain ⟨G,hG,hGc⟩:=exists_subset_card_eq (show 4≤X₀.card by omega)
  obtain ⟨x₁,hx₁,x₂,hx₂,hne⟩:=one_lt_card.mp (show 1<G.card by omega)
  let F₁:=G.erase x₁
  let F₂:=G.erase x₂
  have hF₁c:F₁.card=3:=by rw [card_erase_of_mem hx₁,hGc]
  have hF₂c:F₂.card=3:=by rw [card_erase_of_mem hx₂,hGc]
  have hF₁:F₁⊆X₀:=(erase_subset _ _).trans hG
  have hF₂:F₂⊆X₀:=(erase_subset _ _).trans hG
  obtain ⟨hn1,haff1⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF₁ hx)) (h1 a ha)
   (zA (by omega))
  obtain ⟨hn2,haff2⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF₂ hx)) (h1 a ha)
   (zA (by omega))
  have hs1:=sum_erase_add G id hx₁
  have hs2:=sum_erase_add G id hx₂
  refine ⟨insert a F₁,insert_subset (hX₁ ha) (hF₁.trans hX₀),
   insert a F₂,insert_subset (hX₁ ha) (hF₂.trans hX₀),
   by rw [card_insert_of_notMem hn1,hF₁c],by rw [card_insert_of_notMem hn2,hF₂c],
   haff1,haff2, ?_⟩
  rw [sum_insert hn1,sum_insert hn2]
  dsimp only [F₁,F₂]
  simp only [id_eq] at hs1 hs2⊢
  omega
lemma xA {X:Finset ℤ} (hX:9≤X.card):
  ∃D⊆X,∃E⊆X,D.card=5∧E.card=5∧L D∧L E∧D.sum id≠E.sum id:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,_,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=X.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 by_cases h2:2≤X₁.card
 ·obtain ⟨F,hF,hFc,hFaff⟩:=zn (show 5≤X₀.card by omega)
  obtain ⟨a₁,ha₁,a₂,ha₂,hne⟩:=one_lt_card.mp (show 1<X₁.card by omega)
  obtain ⟨hn1,haff1⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a₁ ha₁) hFaff
  obtain ⟨hn2,haff2⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF hx)) (h1 a₂ ha₂) hFaff
  refine ⟨insert a₁ F,insert_subset (hX₁ ha₁) (hF.trans hX₀),
   insert a₂ F,insert_subset (hX₁ ha₂) (hF.trans hX₀),
   by rw [card_insert_of_notMem hn1,hFc],by rw [card_insert_of_notMem hn2,hFc],
   haff1,haff2, ?_⟩
  rw [sum_insert hn1,sum_insert hn2]
  simp only [id_eq]
  omega
 ·obtain ⟨a,ha⟩:=hX₁ne
  obtain ⟨F₁,hF₁,F₂,hF₂,hF₁c,hF₂c,hF₁a,hF₂a,hFsum⟩:=
   zy (show 5≤X₀.card by omega)
  obtain ⟨hn1,haff1⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF₁ hx)) (h1 a ha) hF₁a
  obtain ⟨hn2,haff2⟩:=aff_insert_of_split hq (fun x hx↦h0 x (hF₂ hx)) (h1 a ha) hF₂a
  refine ⟨insert a F₁,insert_subset (hX₁ ha) (hF₁.trans hX₀),
   insert a F₂,insert_subset (hX₁ ha) (hF₂.trans hX₀),
   by rw [card_insert_of_notMem hn1,hF₁c],by rw [card_insert_of_notMem hn2,hF₂c],
   haff1,haff2, ?_⟩
  rw [sum_insert hn1,sum_insert hn2]
  simp only [id_eq] at hFsum⊢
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
  by_cases haT:a∈T
  ·have haS:a∉S:=fun h=>disjoint_left.mp hd haT h
   have hT':T.erase a⊆G:=fun x hx=>by
    have:=hT (mem_of_mem_erase hx)
    rcases mem_insert.mp this with rfl| h
    ·exact absurd hx (notMem_erase _ _)
    ·exact h
   have hS':S⊆G:=fun x hx=>by
    rcases mem_insert.mp (hS hx) with rfl| h
    ·exact absurd hx haS
    ·exact h
   refine Or.inr (Or.inl ⟨T.erase a,hT',S,hS',hd.mono_left (erase_subset _ _), ?_, ?_⟩)
   ·rw [card_erase_of_mem haT]
    have:=card_pos.mpr ⟨a,haT⟩
    push_cast [Nat.cast_sub (by omega:1≤T.card)]
    omega
   ·have:=sum_erase_add T id haT
    simp only [id_eq] at this hv⊢
    linarith
  ·by_cases haS:a∈S
   ·have hT':T⊆G:=fun x hx=>by
     rcases mem_insert.mp (hT hx) with rfl| h
     ·exact absurd hx haT
     ·exact h
    have hS':S.erase a⊆G:=fun x hx=>by
     have:=hS (mem_of_mem_erase hx)
     rcases mem_insert.mp this with rfl| h
     ·exact absurd hx (notMem_erase _ _)
     ·exact h
    refine Or.inr (Or.inr ⟨T,hT',S.erase a,hS',hd.mono_right (erase_subset _ _), ?_, ?_⟩)
    ·rw [card_erase_of_mem haS]
     have:=card_pos.mpr ⟨a,haS⟩
     push_cast [Nat.cast_sub (by omega:1≤S.card)]
     omega
    ·have:=sum_erase_add S id haS
     simp only [id_eq] at this hv⊢
     linarith
   ·have hT':T⊆G:=fun x hx=>by
     rcases mem_insert.mp (hT hx) with rfl| h
     ·exact absurd hx haT
     ·exact h
    have hS':S⊆G:=fun x hx=>by
     rcases mem_insert.mp (hS hx) with rfl| h
     ·exact absurd hx haS
     ·exact h
    exact Or.inl ⟨T,hT',S,hS',hd,hc,hv⟩
 ·rintro (⟨T,hT,S,hS,hd,hc,hv⟩| ⟨T,hT,S,hS,hd,hc,hv⟩| ⟨T,hT,S,hS,hd,hc,hv⟩)
  ·exact ⟨T,hT.trans (subset_insert _ _),S,hS.trans (subset_insert _ _),hd,hc,hv⟩
  ·have haT:a∉T:=fun h=>ha (hT h)
   have haS:a∉S:=fun h=>ha (hS h)
   refine ⟨insert a T,insert_subset_insert _ hT,S,hS.trans (subset_insert _ _), ?_, ?_, ?_⟩
   ·rw [disjoint_insert_left];exact ⟨haS,hd⟩
   ·rw [card_insert_of_notMem haT];push_cast;omega
   ·rw [sum_insert haT];simp only [id_eq] at hv⊢;linarith
  ·have haT:a∉T:=fun h=>ha (hT h)
   have haS:a∉S:=fun h=>ha (hS h)
   refine ⟨T,hT.trans (subset_insert _ _),insert a S,insert_subset_insert _ hS, ?_, ?_, ?_⟩
   ·rw [disjoint_insert_right];exact ⟨haT,hd⟩
   ·rw [card_insert_of_notMem haS];push_cast;omega
   ·rw [sum_insert haS];simp only [id_eq] at hv⊢;linarith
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
lemma zi {a b c d v:ℤ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c)
  (hbd:b≠d) (hcd:c≠d) (h:I {a,b,c,d} 3 v):
  v=b+c+d∨v=a+c+d∨v=a+b+d∨v=a+b+c:=by
 simp only [z7 (show a∉({b,c,d}:Finset ℤ) by simp [hab,hac,had]),
  z7 (show b∉({c,d}:Finset ℤ) by simp [hbc,hbd]),
  z7 (show c∉({d}:Finset ℤ) by simp [hcd]),y4] at h
 omega
def zX (r q:ℤ) (x:ℤ):ℤ:=r+q*x
lemma zT {r q:ℤ} (hq:q≠0):Function.Injective (zX r q):=by
 intro x y h
 simp only [zX] at h
 exact mul_left_cancel₀ hq (by linarith)
lemma z4 {r q:ℤ} (hq:q≠0) (T:Finset ℤ):
  (T.image (zX r q)).card=T.card:=
 card_image_of_injective _ (zT hq)
lemma zk {r q:ℤ} (hq:q≠0) (T:Finset ℤ):
  (T.image (zX r q)).sum id=T.card*r+q*T.sum id:=by
 rw [sum_image (fun x _ y _ h=>zT hq h)]
 simp only [zX,id_eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
lemma zt {r q:ℤ} {T G:Finset ℤ} (h:T⊆G.image (zX r q)):
  ∃T'⊆G,T=T'.image (zX r q):=by
 classical
 refine ⟨G.filter (fun x=>zX r q x∈T),filter_subset _ _, ?_⟩
 ext y
 simp only [mem_image,mem_filter]
 constructor
 ·intro hy
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (h hy)
  exact ⟨x,⟨hx,hy⟩,rfl⟩
 ·rintro ⟨x,⟨_,hx⟩,rfl⟩
  exact hx
lemma z9 {G:Finset ℤ} {r q σ v:ℤ} (hq:q≠0):
  I (G.image (zX r q)) σ v↔ ∃w,v=σ*r+q*w∧I G σ w:=by
 constructor
 ·rintro ⟨T,hT,S,hS,hd,hc,hv⟩
  obtain ⟨T',hT',rfl⟩:=zt hT
  obtain ⟨S',hS',rfl⟩:=zt hS
  rw [z4 hq,z4 hq] at hc
  rw [zk hq,zk hq] at hv
  refine ⟨T'.sum id-S'.sum id, ?_,T',hT',S',hS', ?_,hc,rfl⟩
  ·rw [←hc];linear_combination hv
  ·exact (disjoint_image (zT hq)).mp hd
 ·rintro ⟨w,rfl,T,hT,S,hS,hd,hc,hw⟩
  refine ⟨T.image (zX r q),image_subset_image hT,S.image (zX r q),image_subset_image hS,
   (disjoint_image (zT hq)).mpr hd, ?_, ?_⟩
  ·rw [z4 hq,z4 hq];exact hc
  ·rw [zk hq,zk hq,hw,←hc];ring
lemma zd {G:Finset ℤ} {r q:ℤ} (hq:q≠0):
  L (G.image (zX r q))↔L G:=by
 constructor
 ·intro h T hT S hS hd hc hs
  have:=h (T.image (zX r q)) (image_subset_image hT) (S.image (zX r q))
   (image_subset_image hS) ((disjoint_image (zT hq)).mpr hd)
   (by rw [z4 hq,z4 hq,hc])
   (by rw [zk hq,zk hq,hc,hs])
  exact image_injective (zT hq) this
 ·intro h T hT S hS hd hc hs
  obtain ⟨T',hT',rfl⟩:=zt hT
  obtain ⟨S',hS',rfl⟩:=zt hS
  rw [z4 hq,z4 hq] at hc
  rw [zk hq,zk hq,hc] at hs
  have hs':T'.sum id=S'.sum id:=mul_left_cancel₀ hq (by linarith)
  rw [h T' hT' S' hS' ((disjoint_image (zT hq)).mp hd) hc hs']
lemma xp {X₀ X₁:Finset ℤ} {q r:ℤ} (hq:0<q)
  (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀x∈X₁,x≡r+q [ZMOD 2*q]):
  ∃Z₀ Z₁:Finset ℤ,(∀z∈Z₀,z%2=0)∧(∀z∈Z₁,z%2=1)∧
   X₀=Z₀.image (zX r q)∧X₁=Z₁.image (zX r q):=by
 have key: ∀x:ℤ,q∣x-r→x=zX r q ((x-r)/q):=by
  intro x hx
  simp only [zX]
  rw [Int.mul_ediv_cancel' hx];ring
 refine ⟨X₀.image (fun x=>(x-r)/q),X₁.image (fun x=>(x-r)/q), ?_, ?_, ?_, ?_⟩
 ·intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  obtain ⟨k,hk⟩:=(h0 x hx).symm.dvd
  have:x-r=q*(2*k):=by linarith
  rw [this,Int.mul_ediv_cancel_left _ hq.ne']
  omega
 ·intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  obtain ⟨k,hk⟩:=(h1 x hx).symm.dvd
  have:x-r=q*(2*k+1):=by linarith
  rw [this,Int.mul_ediv_cancel_left _ hq.ne']
  omega
 ·rw [image_image]
  ext x
  simp only [mem_image,Function.comp]
  constructor
  ·intro hx
   obtain ⟨k,hk⟩:=(h0 x hx).symm.dvd
   exact ⟨x,hx,(key x ⟨2*k,by linarith⟩).symm⟩
  ·rintro ⟨y,hy,rfl⟩
   obtain ⟨k,hk⟩:=(h0 y hy).symm.dvd
   rw [←key y ⟨2*k,by linarith⟩];exact hy
 ·rw [image_image]
  ext x
  simp only [mem_image,Function.comp]
  constructor
  ·intro hx
   obtain ⟨k,hk⟩:=(h1 x hx).symm.dvd
   exact ⟨x,hx,(key x ⟨2*k+1,by linarith⟩).symm⟩
  ·rintro ⟨y,hy,rfl⟩
   obtain ⟨k,hk⟩:=(h1 y hy).symm.dvd
   rw [←key y ⟨2*k+1,by linarith⟩];exact hy
lemma xm {Y X₀ X₁:Finset ℤ} {q r:ℤ} {k:ℕ} (hq:0<q) (hX₀:X₀⊆Y)
  (hX₁:X₁⊆Y) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀x∈X₁,x≡r+q [ZMOD 2*q])
  (hne:X₁.Nonempty) (hY: ∀F⊆Y,F.card=k+1→ ¬L F):
  ∀F⊆X₀,F.card=k→ ¬L F:=by
 intro F hF hc ha
 obtain ⟨y,hy⟩:=hne
 obtain ⟨hyF,ha'⟩:=aff_insert_of_split hq (fun x hx=>h0 x (hF hx)) (h1 y hy) ha
 exact hY (insert y F) (insert_subset (hX₁ hy) (hF.trans hX₀))
  (by rw [card_insert_of_notMem hyF,hc]) ha'
lemma w9 {Y X₀ X₁:Finset ℤ} {q r:ℤ} {k:ℕ} (hq:0<q) (hX₀:X₀⊆Y)
  (hX₁:X₁⊆Y) (h0: ∀x∈X₀,x≡r [ZMOD 2*q]) (h1: ∀x∈X₁,x≡r+q [ZMOD 2*q])
  (hne:X₀.Nonempty) (hY: ∀F⊆Y,F.card=k+1→ ¬L F):
  ∀F⊆X₁,F.card=k→ ¬L F:=by
 refine xm (X₁:=X₀) (r:=r+q) hq hX₁ hX₀ h1 (fun x hx=> ?_) hne hY
 exact (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩)
lemma ne_of_emod_ne {x y:ℤ} (h:x%2≠y%2):x≠y:=fun e=>h (by rw [e])
lemma yM {X:Finset ℤ} (h: ∀F⊆X,F.card=4→ ¬L F):X.card≤4:=by
 by_contra hc
 obtain ⟨D,hD,hDc,hDa⟩:=zn (by omega:5≤X.card)
 exact h D hD hDc hDa
lemma xE {a b c y:ℤ} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hpa:a%2=b%2) (hpb:b%2=c%2) (hy:y%2≠a%2):
  L ({a,b,c,y}:Finset ℤ):=by
 have hK:L ({a,b,c}:Finset ℤ):=zA (card_le_three)
 have hres: ∀x∈({a,b,c}:Finset ℤ),x≡a%2 [ZMOD 2*1]:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  simp only [Int.ModEq]
  rcases hx with rfl| rfl| rfl<;>omega
 have hya:y≡a%2+1 [ZMOD 2*1]:=by simp only [Int.ModEq];omega
 obtain ⟨_,h⟩:=aff_insert_of_split (by norm_num) hres hya hK
 have he:({a,b,c,y}:Finset ℤ)=insert y {a,b,c}:=by
  ext x;simp only [mem_insert,mem_singleton];tauto
 rw [he];exact h
lemma xS {a b c d t:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (h1:t=c+d∨t=b+d∨t=b+c)
  (h2:t=c+d∨t=a+d∨t=a+c) (h3:t=b+d∨t=a+d∨t=a+b)
  (h4:t=b+c∨t=a+c∨t=a+b):t=a+d:=by
 rcases h1 with h1| h1| h1<;>rcases h2 with h2| h2| h2<;>omega
lemma qM {a b c d y1 y2 w:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2)
  (F: ∀y,y=y1∨y=y2→I {2*b,2*c,2*d,2*y+1} 3 w∧
   I {2*a,2*c,2*d,2*y+1} 3 w∧I {2*a,2*b,2*d,2*y+1} 3 w∧
   I {2*a,2*b,2*c,2*y+1} 3 w):False:=by
 have key: ∀y,y=y1∨y=y2→
   (∀e,w=2*e→False)∧(∀e,w=2*e+1→e-y=a+d):=by
  intro y hyy
  obtain ⟨f1,f2,f3,f4⟩:=F y hyy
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
   apply xS hab hbc hcd hrel<;>omega
 rcases Int.emod_two_eq_zero_or_one w with hw| hw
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
lemma wC {x1 x2 x3 p1 p2 p3 c:ℤ} (h12:x1≠x2) (h13:x1≠x3) (h23:x2≠x3)
  (e1:c=p1+x1∨c=p2+x1∨c=p3+x1)
  (e2:c=p1+x2∨c=p2+x2∨c=p3+x2)
  (e3:c=p1+x3∨c=p2+x3∨c=p3+x3)
  (hperm:c+c+c≠p1+p2+p3+(x1+x2+x3)):False:=by
 rcases e1 with h1| h1| h1<;>rcases e2 with h2| h2| h2
 ·exact h12 (by linear_combination h2-h1)
 ·rcases e3 with h3| h3| h3
  ·exact h13 (by linear_combination h3-h1)
  ·exact h23 (by linear_combination h3-h2)
  ·exact hperm (by linear_combination h1+h2+h3)
 ·rcases e3 with h3| h3| h3
  ·exact h13 (by linear_combination h3-h1)
  ·exact hperm (by linear_combination h1+h2+h3)
  ·exact h23 (by linear_combination h3-h2)
 ·rcases e3 with h3| h3| h3
  ·exact h23 (by linear_combination h3-h2)
  ·exact h13 (by linear_combination h3-h1)
  ·exact hperm (by linear_combination h1+h2+h3)
 ·exact h12 (by linear_combination h2-h1)
 ·rcases e3 with h3| h3| h3
  ·exact hperm (by linear_combination h1+h2+h3)
  ·exact h13 (by linear_combination h3-h1)
  ·exact h23 (by linear_combination h3-h2)
 ·rcases e3 with h3| h3| h3
  ·exact h23 (by linear_combination h3-h2)
  ·exact hperm (by linear_combination h1+h2+h3)
  ·exact h13 (by linear_combination h3-h1)
 ·rcases e3 with h3| h3| h3
  ·exact hperm (by linear_combination h1+h2+h3)
  ·exact h23 (by linear_combination h3-h2)
  ·exact h13 (by linear_combination h3-h1)
 ·exact h12 (by linear_combination h2-h1)
lemma qx {a1 a2 a3 b1 b2 b3 w:ℤ} (h12:a1≠a2) (h13:a1≠a3) (h23:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3)
  (F1:I {2*a1,2*a2,2*a3,2*b1+1} 3 w)
  (G1:I {2*b1+1,2*b2+1,2*b3+1,2*a1} 3 w)
  (G2:I {2*b1+1,2*b2+1,2*b3+1,2*a2} 3 w)
  (G3:I {2*b1+1,2*b2+1,2*b3+1,2*a3} 3 w)
  (F2:I {2*a1,2*a2,2*a3,2*b2+1} 3 w)
  (F3:I {2*a1,2*a2,2*a3,2*b3+1} 3 w):False:=by
 have k1:=zi (ze h12) (ze h13) (zl a1 b1)
  (ze h23) (zl a2 b1) (zl a3 b1) F1
 have k2:=zi (ze h12) (ze h13) (zl a1 b2)
  (ze h23) (zl a2 b2) (zl a3 b2) F2
 have k3:=zi (ze h12) (ze h13) (zl a1 b3)
  (ze h23) (zl a2 b3) (zl a3 b3) F3
 have e1:=zi (zj g12) (zj g13) (zr a1 b1)
  (zj g23) (zr a1 b2) (zr a1 b3) G1
 have e2:=zi (zj g12) (zj g13) (zr a2 b1)
  (zj g23) (zr a2 b2) (zr a2 b3) G2
 have e3:=zi (zj g12) (zj g13) (zr a3 b1)
  (zj g23) (zr a3 b2) (zr a3 b3) G3
 obtain ⟨c,hc| hc⟩:=Int.even_or_odd' w
 ·exact wC h12 h13 h23 (xJ hc e1) (xJ hc e2) (xJ hc e3)
   fun h↦vB c (b1+b2+b3) (by linear_combination h-vv hc k1)
 ·exact wC g12 g13 g23 (xV hc k1) (xV hc k2) (xV hc k3)
   fun h↦vB c (a1+a2+a3-2) (by linear_combination h-vM hc e1)
lemma zL {Y Z:Finset ℤ} {r q σ v:ℤ} {k:ℕ} (hq:q≠0)
  (hYZ:Y=Z.image (zX r q)) (hv: ∀H⊆Y,H.card=k→L H→I H σ v)
  {H0:Finset ℤ} (hH0:H0⊆Z) (hH0c:H0.card=k) (hH0a:L H0):
  ∃w,v=σ*r+q*w∧ ∀H⊆Z,H.card=k→L H→I H σ w:=by
 have himg: ∀H⊆Z,H.card=k→L H→ ∃w,v=σ*r+q*w∧I H σ w:=by
  intro H hH hc ha
  exact (z9 hq).mp (hv _ (hYZ▸image_subset_image hH)
   (by rw [z4 hq];exact hc) ((zd hq).mpr ha))
 obtain ⟨w,hw,-⟩:=himg H0 hH0 hH0c hH0a
 refine ⟨w,hw,fun H hH hc ha=> ?_⟩
 obtain ⟨w',hw',hf⟩:=himg H hH hc ha
 have:w'=w:=mul_left_cancel₀ hq (by linarith)
 rwa [this] at hf
lemma zI {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=0) (hc:Z.card=4):
  ∃a b c d:ℤ,a<b∧b<c∧c<d∧Z={2*a,2*b,2*c,2*d}:=by
 obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩:=zx hc
 have ha:=hZ a (by simp);have hb:=hZ b (by simp)
 have hc':=hZ c (by simp);have hd:=hZ d (by simp)
 refine ⟨a/2,b/2,c/2,d/2,by omega,by omega,by omega, ?_⟩
 rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,
  show 2*(c/2)=c by omega,show 2*(d/2)=d by omega]
lemma zM {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=0) (hc:Z.card=3):
  ∃a b c:ℤ,a<b∧b<c∧Z={2*a,2*b,2*c}:=by
 obtain ⟨a,b,c,hab,hbc,rfl⟩:=zS hc
 have ha:=hZ a (by simp);have hb:=hZ b (by simp);have hc':=hZ c (by simp)
 refine ⟨a/2,b/2,c/2,by omega,by omega, ?_⟩
 rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,
  show 2*(c/2)=c by omega]
lemma ym {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=1) (hc:Z.card=3):
  ∃a b c:ℤ,a<b∧b<c∧Z={2*a+1,2*b+1,2*c+1}:=by
 obtain ⟨a,b,c,hab,hbc,rfl⟩:=zS hc
 have ha:=hZ a (by simp);have hb:=hZ b (by simp);have hc':=hZ c (by simp)
 refine ⟨a/2,b/2,c/2,by omega,by omega, ?_⟩
 rw [show 2*(a/2)+1=a by omega,show 2*(b/2)+1=b by omega,
  show 2*(c/2)+1=c by omega]
lemma yC {Z:Finset ℤ} (hZ: ∀z∈Z,z%2=1) (hc:2≤Z.card):
  ∃a b:ℤ,a≠b∧2*a+1∈Z∧2*b+1∈Z:=by
 obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp (show 1<Z.card by omega)
 have h1:=hZ x hx;have h2:=hZ y hy
 refine ⟨x/2,y/2,by omega, ?_, ?_⟩
 ·rw [show 2*(x/2)+1=x by omega];exact hx
 ·rw [show 2*(y/2)+1=y by omega];exact hy
lemma zf {a b c d:ℤ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c)
  (hbd:b≠d) (hcd:c≠d):({a,b,c,d}:Finset ℤ).card=4:=by
 rw [card_insert_of_notMem (by simp [hab,hac,had]),
  card_insert_of_notMem (by simp [hbc,hbd]),card_pair hcd]
lemma zB {a b c y:ℤ} (hab:a≠b) (hac:a≠c) (hbc:b≠c):
  L ({2*a,2*b,2*c,2*y+1}:Finset ℤ):=
 xE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma xj {a b c y:ℤ} (hab:a≠b) (hac:a≠c) (hbc:b≠c):
  L ({2*a+1,2*b+1,2*c+1,2*y}:Finset ℤ):=
 xE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem K1 {Y:Finset ℤ} (hY: ∀F⊆Y,F.card=5→ ¬L F) (h6:6≤Y.card) {v:ℤ}
  (hv: ∀H⊆Y,H.card=4→L H→I H 3 v):False:=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,hX₀ne,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤Y.card)
 have hcard:X₀.card+X₁.card=Y.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 have f0:=xm hq hX₀ hX₁ h0 h1 hX₁ne hY
 have f1:=w9 hq hX₀ hX₁ h0 h1 hX₀ne hY
 have c0:=yM f0
 have c1:=yM f1
 obtain ⟨Z₀,Z₁,e0,o1,rfl,rfl⟩:=xp hq h0 h1
 have hq':q≠0:=hq.ne'
 rw [z4 hq'] at c0 hle hcard
 rw [z4 hq'] at c1 hle hcard
 have hYZ:Y=(Z₀∪Z₁).image (zX r q):=by rw [image_union,hunion]
 have h3:3≤Z₀.card:=by omega
 obtain ⟨K,hK,hKc⟩:=exists_subset_card_eq h3
 obtain ⟨a,b,c,hab,hbc,rfl⟩:=zM (fun z hz=>e0 z (hK hz)) hKc
 obtain ⟨y,hy⟩:=(card_pos.mp (show 0<Z₁.card by
  have:=card_pos.mpr hX₁ne;rwa [z4 hq'] at this))
 obtain ⟨y',rfl⟩: ∃y',y=2*y'+1:=⟨y/2,by have:=o1 y hy;omega⟩
 have hH0:({2*a,2*b,2*c,2*y'+1}:Finset ℤ)⊆Z₀∪Z₁:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl| rfl
  ·exact mem_union_left _ (hK (by simp))
  ·exact mem_union_left _ (hK (by simp))
  ·exact mem_union_left _ (hK (by simp))
  ·exact mem_union_right _ hy
 obtain ⟨w,-,hw⟩:=zL hq' hYZ hv hH0
  (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  (zB (by omega) (by omega) (by omega))
 clear hK hKc hH0 hy
 rcases (show Z₀.card=4∨(Z₀.card=3∧Z₁.card=3) by omega) with h4| ⟨h3',h3''⟩
 ·obtain ⟨α,β,γ,δ,h1',h2',h3',rfl⟩:=zI e0 h4
  have hna: ¬L ({2*α,2*β,2*γ,2*δ}:Finset ℤ):=by
   intro ha
   exact f0 _ (subset_refl _) (by rw [z4 hq',h4])
    ((zd hq').mpr ha)
  have hrel:α+δ=β+γ:=by
   by_contra hne
   exact hna ((zw (by omega) (by omega) (by omega)).mpr (by omega))
  obtain ⟨y1,y2,hy12,hy1,hy2⟩:=yC o1 (by omega)
  refine qM (w:=w) h1' h2' h3' hrel hy12 (fun t ht=> ?_)
  have hyt:2*t+1∈Z₁:=by rcases ht with rfl| rfl<;>assumption
  have mem: ∀x∈({2*α,2*β,2*γ,2*δ}:Finset ℤ),x∈
    ({2*α,2*β,2*γ,2*δ}:Finset ℤ)∪Z₁:=fun x hx=>mem_union_left _ hx
  have sub: ∀u v' z:ℤ,u∈({2*α,2*β,2*γ,2*δ}:Finset ℤ)→
    v'∈({2*α,2*β,2*γ,2*δ}:Finset ℤ)→
    z∈({2*α,2*β,2*γ,2*δ}:Finset ℤ)→
    ({u,v',z,2*t+1}:Finset ℤ)⊆{2*α,2*β,2*γ,2*δ}∪Z₁:=by
   intro u v' z hu hv' hz x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with h| h| h| h<;>rw [h]
   ·exact mem _ hu
   ·exact mem _ hv'
   ·exact mem _ hz
   ·exact mem_union_right _ hyt
  refine ⟨hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega)),
   hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega)),
   hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega)),
   hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (zf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega))⟩
 ·obtain ⟨a1,a2,a3,g1,g2,rfl⟩:=zM e0 h3'
  obtain ⟨b1,b2,b3,k1,k2,rfl⟩:=ym o1 h3''
  have sub1: ∀z,z∈({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ)→
    ({2*a1,2*a2,2*a3,z}:Finset ℤ)⊆
     {2*a1,2*a2,2*a3}∪{2*b1+1,2*b2+1,2*b3+1}:=by
   intro z hz x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact mem_union_left _ (by simp)
   ·exact mem_union_left _ (by simp)
   ·exact mem_union_left _ (by simp)
   ·exact mem_union_right _ hz
  have sub2: ∀z,z∈({2*a1,2*a2,2*a3}:Finset ℤ)→
    ({2*b1+1,2*b2+1,2*b3+1,z}:Finset ℤ)⊆
     {2*a1,2*a2,2*a3}∪{2*b1+1,2*b2+1,2*b3+1}:=by
   intro z hz x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact mem_union_right _ (by simp)
   ·exact mem_union_right _ (by simp)
   ·exact mem_union_right _ (by simp)
   ·exact mem_union_left _ hz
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
lemma wS {a b c d y w:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c)
  (f1:I {2*b,2*c,2*d,2*y+1} 3 w) (f2:I {2*a,2*c,2*d,2*y+1} 3 w)
  (f3:I {2*a,2*b,2*d,2*y+1} 3 w) (f4:I {2*a,2*b,2*c,2*y+1} 3 w):
  w=2*y+1+2*(a+d):=by
 have g1:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
 have g2:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
 have g3:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
 have g4:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
 clear f1 f2 f3 f4
 rcases Int.emod_two_eq_zero_or_one w with hw| hw
 ·exfalso;clear g3 g4;omega
 ·obtain ⟨e,rfl⟩: ∃e,w=2*e+1:=⟨w/2,by omega⟩
  clear hw
  have:=xS (t:=e-y) hab hbc hcd hrel (by omega) (by omega) (by omega) (by omega)
  omega
lemma wA {u1 u2 u3 p1 p2 p3:ℤ} (h12:u1≠u2) (h13:u1≠u3) (h23:u2≠u3)
  (k1:u1=p1∨u1=p2∨u1=p3) (k2:u2=p1∨u2=p2∨u2=p3)
  (k3:u3=p1∨u3=p2∨u3=p3):u1+u2+u3=p1+p2+p3:=by
 rcases k1 with k1| k1| k1<;>rcases k2 with k2| k2| k2<;>
  rcases k3 with k3| k3| k3<;>omega
lemma ww {a1 a2 a3 y1 y2 w1 w2 w3 w4:ℤ} (h12:a1≠a2) (h13:a1≠a3)
  (h23:a2≠a3) (hy:y1≠y2)
  (hw: ∀w,w=w1∨w=w2∨w=w3∨w=w4→
   I {2*a1,2*a2,2*a3,2*y1+1} 3 w∧I {2*a1,2*a2,2*a3,2*y2+1} 3 w)
  (d12:w1≠w2) (d13:w1≠w3) (d14:w1≠w4) (d23:w2≠w3) (d24:w2≠w4)
  (d34:w3≠w4):False:=by
 have key: ∀w,w=w1∨w=w2∨w=w3∨w=w4→
   w=2*(a1+a2+a3)∨ ∃x,w=2*x+1∧
    (x-y1=a2+a3∨x-y1=a1+a3∨x-y1=a1+a2)∧
    (x-y2=a2+a3∨x-y2=a1+a3∨x-y2=a1+a2):=by
  intro w hw'
  obtain ⟨f1,f2⟩:=hw w hw'
  clear hw hw' d12 d13 d14 d23 d24 d34
  have e12:2*a1≠2*a2:=by omega
  have e13:2*a1≠2*a3:=by omega
  have e23:2*a2≠2*a3:=by omega
  have o1: ∀a y:ℤ,2*a≠2*y+1:=fun a y=>by omega
  have g1:=zi e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f1
  have g2:=zi e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f2
  clear f1 f2 e12 e13 e23 o1 h12 h13 h23 hy
  rcases Int.emod_two_eq_zero_or_one w with h| h
  ·left;clear g2;omega
  ·right
   refine ⟨w/2,by omega, ?_, ?_⟩
   ·clear g2;omega
   ·clear g1;omega
 have hp12:a2+a3≠a1+a3:=by omega
 have hp13:a2+a3≠a1+a2:=by omega
 have hp23:a1+a3≠a1+a2:=by omega
 have three: ∀x x' x'':ℤ,x≠x'→x≠x''→x'≠x''→
   ((x-y1=a2+a3∨x-y1=a1+a3∨x-y1=a1+a2)∧
    (x-y2=a2+a3∨x-y2=a1+a3∨x-y2=a1+a2))→
   ((x'-y1=a2+a3∨x'-y1=a1+a3∨x'-y1=a1+a2)∧
    (x'-y2=a2+a3∨x'-y2=a1+a3∨x'-y2=a1+a2))→
   ((x''-y1=a2+a3∨x''-y1=a1+a3∨x''-y1=a1+a2)∧
    (x''-y2=a2+a3∨x''-y2=a1+a3∨x''-y2=a1+a2))→False:=by
  intro x x' x'' n1 n2 n3 ⟨u1,v1⟩ ⟨u2,v2⟩ ⟨u3,v3⟩
  have s1:=wA (sub_left_injective.ne n1) (sub_left_injective.ne n2)
   (sub_left_injective.ne n3) u1 u2 u3
  have s2:=wA (sub_left_injective.ne n1) (sub_left_injective.ne n2)
   (sub_left_injective.ne n3) v1 v2 v3
  exact hy (by linarith)
 have odd_of: ∀w,(w=w1∨w=w2∨w=w3∨w=w4)→w≠2*(a1+a2+a3)→
   ∃x,w=2*x+1∧
    ((x-y1=a2+a3∨x-y1=a1+a3∨x-y1=a1+a2)∧
    (x-y2=a2+a3∨x-y2=a1+a3∨x-y2=a1+a2)):=by
  intro w hw' hne
  rcases key w hw' with h| ⟨x,hx,h⟩
  ·exact absurd h hne
  ·exact ⟨x,hx,h⟩
 have dist: ∀x x':ℤ,2*x+1≠2*x'+1→x≠x':=fun x x' h e=>h (by rw [e])
 have m1:w1=w1∨w1=w2∨w1=w3∨w1=w4:=Or.inl rfl
 have m2:w2=w1∨w2=w2∨w2=w3∨w2=w4:=Or.inr (Or.inl rfl)
 have m3:w3=w1∨w3=w2∨w3=w3∨w3=w4:=Or.inr (Or.inr (Or.inl rfl))
 have m4:w4=w1∨w4=w2∨w4=w3∨w4=w4:=Or.inr (Or.inr (Or.inr rfl))
 by_cases e1:w1=2*(a1+a2+a3)
 ·obtain ⟨x2,rfl,p2⟩:=odd_of _ m2 (fun h=>d12 (by rw [e1,h]))
  obtain ⟨x3,rfl,p3⟩:=odd_of _ m3 (fun h=>d13 (by rw [e1,h]))
  obtain ⟨x4,rfl,p4⟩:=odd_of _ m4 (fun h=>d14 (by rw [e1,h]))
  exact three _ _ _ (dist _ _ d23) (dist _ _ d24) (dist _ _ d34) p2 p3 p4
 ·obtain ⟨x1,rfl,p1⟩:=odd_of _ m1 e1
  by_cases e2:w2=2*(a1+a2+a3)
  ·obtain ⟨x3,rfl,p3⟩:=odd_of _ m3 (fun h=>d23 (by rw [e2,h]))
   obtain ⟨x4,rfl,p4⟩:=odd_of _ m4 (fun h=>d24 (by rw [e2,h]))
   exact three _ _ _ (dist _ _ d13) (dist _ _ d14) (dist _ _ d34) p1 p3 p4
  ·obtain ⟨x2,rfl,p2⟩:=odd_of _ m2 e2
   by_cases e3:w3=2*(a1+a2+a3)
   ·obtain ⟨x4,rfl,p4⟩:=odd_of _ m4 (fun h=>d34 (by rw [e3,h]))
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
  rw [←card_union_of_disjoint hd];exact card_le_card (union_subset hT hS)
 rw [abs_le];constructor<;>omega
lemma xu {F:Finset ℤ} {r:ℤ} (hr:r%2=1) (hF: ∀x∈F,x%8=r%8)
  (hc:F.card≤7) (ha:L F):AddDissociated (F:Set ℤ):=by
 rw [←not_not (a:=AddDissociated _),not_addDissociated_iff_exists_disjoint]
 rintro ⟨T,S,hT,hS,hd,hne,hs⟩
 rw [coe_subset] at hT hS
 have hTS:T.card+S.card≤7:=by
  rw [←card_union_of_disjoint hd];exact (card_le_card (union_subset hT hS)).trans hc
 have hF8: ∀x∈F,x≡r [ZMOD 8]:=fun x hx=>hF x hx
 have hmod:=(subset_sum_congr hT hF8).symm.trans (hs▸subset_sum_congr hS hF8)
 have hcard:T.card=S.card:=by
  have h1:=hmod.dvd
  obtain ⟨k,hk⟩:=h1
  have:((S.card:ℤ)-T.card)*r=8*k:=by linarith
  have hodd:((S.card:ℤ)-T.card)%8=0:=by
   have h2:(((S.card:ℤ)-T.card)*r)%8=0:=by rw [this];simp
   have hr8:r%8=1∨r%8=3∨r%8=5∨r%8=7:=by omega
   rcases hr8 with h| h| h| h<;>
    ·rw [Int.mul_emod,h] at h2;omega
  omega
 exact hne (ha T hT S hS hd hcard hs)
lemma yw {D:Finset ℤ} {p r:ℤ} (hr:r%2=1) (hD: ∀x∈D,x%8=r%8)
  (hp:p%8=(r+4)%8) (hc:D.card=6) (ha:L D)
  (hdep: ¬AddDissociated ((insert p D:Finset ℤ):Set ℤ)):
  I D 5 p∨I D (-3) p:=by
 have hpD:p∉D:=fun h=>by have:=hD p h;omega
 rw [not_addDissociated_iff_exists_disjoint] at hdep
 obtain ⟨T,S,hT,hS,hd,hne,hs⟩:=hdep
 rw [coe_subset] at hT hS
 have hDdiss:=xu hr hD (by omega) ha
 have key: ∀T S:Finset ℤ,T⊆insert p D→S⊆insert p D→Disjoint T S→
   T.sum id=S.sum id→p∈T→I D 5 p∨I D (-3) p:=by
  intro T S hT hS hd hs hpT
  have hpS:p∉S:=fun h=>disjoint_left.mp hd hpT h
  have hT':T.erase p⊆D:=fun x hx=>by
   rcases mem_insert.mp (hT (mem_of_mem_erase hx)) with rfl| h
   ·exact absurd hx (notMem_erase _ _)
   ·exact h
  have hS':S⊆D:=fun x hx=>by
   rcases mem_insert.mp (hS hx) with rfl| h
   ·exact absurd hx hpS
   ·exact h
  have hsum:p=S.sum id-(T.erase p).sum id:=by
   have:=sum_erase_add T id hpT
   simp only [id_eq] at this hs⊢
   linarith
  have hform:I D ((S.card:ℤ)-(T.erase p).card) p:=
   ⟨S,hS',T.erase p,hT',(hd.mono_left (erase_subset _ _)).symm,rfl,hsum⟩
  have hD8: ∀x∈D,x≡r [ZMOD 8]:=fun x hx=>hD x hx
  have hm:=yE hD8 hform
  have hle:=zv hform
  rw [hc] at hle
  set σ:ℤ:=(S.card:ℤ)-(T.erase p).card with hσ
  have hσ5:σ=5∨σ= -3:=by
   have h1:p%8=(σ*r)%8:=hm
   rw [abs_le] at hle
   have hr8:r%8=1∨r%8=3∨r%8=5∨r%8=7:=by omega
   obtain ⟨hlo,hhi⟩:=hle
   have hσ':σ= -6∨σ= -5∨σ= -4∨σ= -3∨σ= -2∨σ= -1∨σ=0∨σ=1∨
     σ=2∨σ=3∨σ=4∨σ=5∨σ=6:=by omega
   rcases hσ' with h| h| h| h| h| h| h| h| h| h| h| h| h<;>rw [h] at h1<;>
    rcases hr8 with h'| h'| h'| h'<;>omega
  rcases hσ5 with h5| h3
  ·left;rw [←h5];exact hform
  ·right;rw [←h3];exact hform
 by_cases hpT:p∈T
 ·exact key T S hT hS hd hs hpT
 ·by_cases hpS:p∈S
  ·exact key S T hS hT hd.symm hs.symm hpS
  ·have hT':T⊆D:=fun x hx=>by
    rcases mem_insert.mp (hT hx) with rfl| h
    ·exact absurd hx hpT
    ·exact h
   have hS':S⊆D:=fun x hx=>by
    rcases mem_insert.mp (hS hx) with rfl| h
    ·exact absurd hx hpS
    ·exact h
   exact absurd (hDdiss (coe_subset.mpr hT') (coe_subset.mpr hS') hs) hne
lemma cycle {G:Finset ℤ} {p u c:ℤ} (hc:c%2=1) (hp:p%16=c%16)
  (hG: ∀x∈G,x%16=(5*c)%16) (hu:u%16=(5*c+8)%16)
  (hGc:G.card=5) (ha:L G)
  (hdep: ¬AddDissociated ((insert p (insert u G):Finset ℤ):Set ℤ)):
  I G (-3) p∨I G 4 (p-u):=by
 have hG16: ∀x∈G,x≡5*c [ZMOD 2*8]:=fun x hx=>hG x hx
 have hu16:u≡5*c+8 [ZMOD 2*8]:=hu
 obtain ⟨huG,haff⟩:=aff_insert_of_split (by norm_num) hG16 hu16 ha
 have hD8: ∀x∈insert u G,x%8=(5*c)%8:=by
  intro x hx
  rcases mem_insert.mp hx with rfl| h
  ·omega
  ·have:=hG x h;omega
 have hcr:=yw (r:=5*c) (by omega) hD8 (by omega)
  (by rw [card_insert_of_notMem huG,hGc]) haff hdep
 have hGm: ∀x∈G,x≡5*c [ZMOD 16]:=fun x hx=>hG x hx
 rcases hcr with h| h
 ·rcases (z7 huG).mp h with h1| h1| h1
  ·have:=yE hGm h1
   simp only [Int.ModEq] at this;omega
  ·right;simpa using h1
  ·have:=zv h1
   rw [hGc] at this;norm_num at this
 ·rcases (z7 huG).mp h with h1| h1| h1
  ·left;exact h1
  ·have:=yE hGm h1
   simp only [Int.ModEq] at this;omega
  ·have:=yE hGm h1
   simp only [Int.ModEq] at this;omega
def Free (k:ℕ) (X:Finset ℤ):Prop:= ∀F⊆X,F.card=k→ ¬L F
lemma yd {G:Finset ℤ} {σ v:ℤ} (h:I G σ v):I G (-σ) (-v):=by
 obtain ⟨T,hT,S,hS,hd,hc,hv⟩:=h
 exact ⟨S,hS,T,hT,hd.symm,by linarith,by linarith⟩
lemma zu {X:Finset ℤ} (h:Free 6 X):X.card≤13:=by
 by_contra hc
 obtain ⟨D,hD,hDc,hDa⟩:=yU (by omega:14≤X.card)
 exact h D hD hDc hDa
lemma yP {X:Finset ℤ} (h:Free 7 X):X.card≤26:=by
 by_contra hc
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,-,hX₁ne,hle,h0,h1⟩:=
  zE (by omega:2≤X.card)
 have hcard:X₀.card+X₁.card=X.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 have:=zu (xm (k:=6) hq hX₀ hX₁ h0 h1 hX₁ne h)
 omega
lemma yT {W C:Finset ℤ} {r:ℤ} (hr:r%2=1) (hC:C⊆W)
  (hCr: ∀x∈C,x%8=r%8)
  (hfree: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ)):Free 7 C:=by
 intro F hF hFc hFa
 exact hfree F (hF.trans hC) hFc (xu hr (fun x hx=>hCr x (hF hx)) (by omega) hFa)
lemma xW {W C:Finset ℤ} {x u:ℤ} (hx:x%2=1) (hC:C⊆W)
  (hCx: ∀y∈C,y%16=x%16) (hu:u∈W) (hux:u%16=(x+8)%16)
  (hfree: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ)):Free 6 C:=by
 intro F hF hFc hFa
 have h16: ∀y∈F,y≡x [ZMOD 2*8]:=fun y hy=>hCx y (hF hy)
 have hu16:u≡x+8 [ZMOD 2*8]:=hux
 obtain ⟨huF,haff⟩:=aff_insert_of_split (by norm_num) h16 hu16 hFa
 have h8: ∀y∈insert u F,y%8=x%8:=by
  intro y hy
  rcases mem_insert.mp hy with rfl| h
  ·omega
  ·have:=hCx y (hF h);omega
 have hcard:(insert u F).card=7:=by rw [card_insert_of_notMem huF,hFc]
 exact hfree (insert u F) (insert_subset hu (hF.trans hC)) hcard
  (xu hx h8 (by omega) haff)
lemma qs {G:Finset ℤ} {p u x:ℤ} (hx:x%2=1) (hp:p%16=(5*x)%16)
  (hG: ∀y∈G,y%16=x%16) (hu:u%16=(x+8)%16)
  (hGc:G.card=5) (ha:L G)
  (hdep: ¬AddDissociated ((insert p (insert u G):Finset ℤ):Set ℤ)):
  I G 5 p∨I G 4 (u-p)∨I G (-2) (p+u):=by
 have hG16: ∀y∈G,y≡x [ZMOD 2*8]:=fun y hy=>hG y hy
 have hu16:u≡x+8 [ZMOD 2*8]:=hu
 obtain ⟨huG,haff⟩:=aff_insert_of_split (by norm_num) hG16 hu16 ha
 have hD8: ∀y∈insert u G,y%8=x%8:=by
  intro y hy
  rcases mem_insert.mp hy with rfl| h
  ·omega
  ·have:=hG y h;omega
 have hcr:=yw (r:=x) hx hD8 (by omega)
  (by rw [card_insert_of_notMem huG,hGc]) haff hdep
 have hGm: ∀y∈G,y≡x [ZMOD 16]:=fun y hy=>hG y hy
 rcases hcr with h| h
 ·rcases (z7 huG).mp h with h1| h1| h1
  ·exact Or.inl h1
  ·have:=yE hGm h1
   simp only [Int.ModEq] at this;omega
  ·have:=zv h1
   rw [hGc] at this;norm_num at this
 ·rcases (z7 huG).mp h with h1| h1| h1
  ·have:=yE hGm h1
   simp only [Int.ModEq] at this;omega
  ·have h2:=yd h1
   refine Or.inr (Or.inl ?_)
   convert h2 using 1<;>ring
  ·exact Or.inr (Or.inr (by convert h1 using 1;norm_num))
lemma vV {D:Finset ℤ} {p x:ℤ} (hx:x%2=1) (hD: ∀y∈D,y%16=x%16)
  (hDc:D.card=6) (ha:L D)
  (hdep: ¬AddDissociated ((insert p D:Finset ℤ):Set ℤ)):
  (p%16=(5*x)%16→I D 5 p)∧(p%16=(13*x)%16→I D (-3) p):=by
 have hD8: ∀y∈D,y%8=x%8:=fun y hy=>by have:=hD y hy;omega
 have hDm: ∀y∈D,y≡x [ZMOD 16]:=fun y hy=>hD y hy
 constructor
 ·intro hp
  rcases yw hx hD8 (by omega) hDc ha hdep with h| h
  ·exact h
  ·have:=yE hDm h;simp only [Int.ModEq] at this;omega
 ·intro hp
  rcases yw hx hD8 (by omega) hDc ha hdep with h| h
  ·have:=yE hDm h;simp only [Int.ModEq] at this;omega
  ·exact h
lemma vQ {D:Finset ℤ} {p:ℤ} (hc:D.card=6) (h:I D 5 p):
  ∃d∈D,p=D.sum id-d:=by
 obtain ⟨T,hT,S,hS,hd,hcard,hv⟩:=h
 have hle:T.card+S.card≤6:=by
  rw [←hc,←card_union_of_disjoint hd];exact card_le_card (union_subset hT hS)
 have hS0:S.card=0:=by omega
 have hT5:T.card=5:=by omega
 rw [card_eq_zero.mp hS0,sum_empty,sub_zero] at hv
 have hdiff:(D\T).card=1:=by rw [card_sdiff_of_subset hT,hc,hT5]
 obtain ⟨d,hd'⟩:=card_eq_one.mp hdiff
 refine ⟨d,(mem_sdiff.mp (hd'▸mem_singleton_self d)).1, ?_⟩
 have:=sum_sdiff hT (f:=id)
 rw [hd',sum_singleton] at this
 simp only [id_eq] at this hv⊢;linarith
lemma wi {G:Finset ℤ} {v:ℤ} (hc:G.card=5) (h:I G 4 v):
  ∃g∈G,v=G.sum id-g:=by
 obtain ⟨T,hT,S,hS,hd,hcard,hv⟩:=h
 have hle:T.card+S.card≤5:=by
  rw [←hc,←card_union_of_disjoint hd];exact card_le_card (union_subset hT hS)
 have hS0:S.card=0:=by omega
 have hT4:T.card=4:=by omega
 rw [card_eq_zero.mp hS0,sum_empty,sub_zero] at hv
 have hdiff:(G\T).card=1:=by rw [card_sdiff_of_subset hT,hc,hT4]
 obtain ⟨g,hg⟩:=card_eq_one.mp hdiff
 refine ⟨g,(mem_sdiff.mp (hg▸mem_singleton_self g)).1, ?_⟩
 have:=sum_sdiff hT (f:=id)
 rw [hg,sum_singleton] at this
 simp only [id_eq] at this hv⊢;linarith
lemma xT {D P:Finset ℤ} (hc:D.card=6) (hP: ∀p∈P,I D 5 p):
  P.card≤6:=by
 have hsub:P⊆D.image (fun d=>D.sum id-d):=by
  intro p hp
  obtain ⟨d,hd,rfl⟩:=vQ hc (hP p hp)
  exact mem_image_of_mem _ hd
 calc P.card≤(D.image (fun d=>D.sum id-d)).card:=card_le_card hsub
  _≤D.card:=card_image_le
  _=6:=hc
def kt (X:Finset ℤ) (p:ℤ):Prop:= ∀G⊆X,G.card=5→L G→I G (-3) p
def kH (X:Finset ℤ) (u p:ℤ):Prop:=
 ∀G⊆X,G.card=5→L G→I G (-3) p∨I G 4 (p-u)
def kw (X:Finset ℤ) (u p:ℤ):Prop:=
 ∀G⊆X,G.card=5→L G→I G 5 p∨I G 4 (u-p)∨I G (-2) (p+u)
lemma wz {X C:Finset ℤ} {p:ℤ} (hC:6≤C.card) (h: ∀u∈C,kH X u p):
  kt X p:=by
 intro G hG hGc hGa
 by_contra hn
 have hsub:C.image (fun u=>p-u)⊆G.image (fun g=>G.sum id-g):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
  obtain ⟨g,hg,he⟩:=wi hGc ((h u hu G hG hGc hGa).resolve_left hn)
  exact mem_image.mpr ⟨g,hg,he.symm⟩
 have h1:(C.image (fun u=>p-u)).card=C.card:=
  card_image_of_injective _ (fun a b hab=>by simpa using hab)
 have h2:=card_le_card hsub
 have h3:(G.image (fun g=>G.sum id-g)).card≤5:=card_image_le.trans hGc.le
 omega
lemma Free.mono {k:ℕ} {Y Z:Finset ℤ} (h:Free k Y) (hZ:Z⊆Y):Free k Z:=
 fun F hF hc ha=>h F (hF.trans hZ) hc ha
lemma yi {k:ℕ} {Z:Finset ℤ} {r q:ℤ} (hq:q≠0):
  Free k (Z.image (zX r q))↔Free k Z:=by
 constructor
 ·intro h F hF hc ha
  exact h (F.image (zX r q)) (image_subset_image hF) (by rw [z4 hq,hc])
   ((zd hq).mpr ha)
 ·intro h F hF hc ha
  classical
  obtain ⟨F',hF',rfl⟩: ∃F'⊆Z,F=F'.image (zX r q):=by
   refine ⟨Z.filter (fun x=>zX r q x∈F),filter_subset _ _, ?_⟩
   ext y
   simp only [mem_image,mem_filter]
   constructor
   ·intro hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp (hF hy)
    exact ⟨x,⟨hx,hy⟩,rfl⟩
   ·rintro ⟨x,⟨_,hx⟩,rfl⟩
    exact hx
  exact h F' hF' (by rwa [z4 hq] at hc) ((zd hq).mp ha)
lemma z8 {X:Finset ℤ} (h:Free 5 X):X.card≤7:=by
 by_contra hc
 obtain ⟨D,hD,hDc,hDa⟩:=yO (by omega:8≤X.card)
 exact h D hD hDc hDa
lemma zg {X:Finset ℤ} (h:Free 4 X):X.card≤4:=by
 by_contra hc
 obtain ⟨D,hD,hDc,hDa⟩:=zn (by omega:5≤X.card)
 exact h D hD hDc hDa
lemma zp {Y:Finset ℤ} (hY:2≤Y.card):
  ∃(A B:Finset ℤ) (r q:ℤ),0<q∧(∀z∈A,z%2=0)∧(∀z∈B,z%2=1)∧
   A.Nonempty∧B.Nonempty∧B.card≤A.card∧A.card+B.card=Y.card∧
   Y=(A∪B).image (zX r q)∧(∀k,Free (k+1) Y→Free k A∧Free k B):=by
 obtain ⟨X₀,X₁,q,r,hq,hX₀,hX₁,hdisj,hunion,hX₀ne,hX₁ne,hle,h0,h1⟩:=
  zE hY
 have hcard:X₀.card+X₁.card=Y.card:=by rw [←card_union_of_disjoint hdisj,hunion]
 obtain ⟨A,B,eA,oB,hA,hB⟩:=xp hq h0 h1
 have hq':q≠0:=hq.ne'
 refine ⟨A,B,r,q,hq,eA,oB, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·obtain ⟨x,hx⟩:=hX₀ne
  rw [hA] at hx
  obtain ⟨z,hz,-⟩:=mem_image.mp hx
  exact ⟨z,hz⟩
 ·obtain ⟨x,hx⟩:=hX₁ne
  rw [hB] at hx
  obtain ⟨z,hz,-⟩:=mem_image.mp hx
  exact ⟨z,hz⟩
 ·rw [hA,hB,z4 hq',z4 hq'] at hle;exact hle
 ·rw [hA,hB,z4 hq',z4 hq'] at hcard;exact hcard
 ·rw [image_union,←hA,←hB,hunion]
 ·intro k hk
  have f0:=xm hq hX₀ hX₁ h0 h1 hX₁ne hk
  have f1:=w9 hq hX₀ hX₁ h0 h1 hX₀ne hk
  rw [hA] at f0
  rw [hB] at f1
  exact ⟨(yi hq').mp f0,(yi hq').mp f1⟩
lemma zZ {G:Finset ℤ} {v:ℤ} (h:I G (G.card:ℤ) v):v=G.sum id:=by
 obtain ⟨T,hT,S,hS,hd,hcard,hv⟩:=h
 have hle:T.card+S.card≤G.card:=by
  rw [←card_union_of_disjoint hd];exact card_le_card (union_subset hT hS)
 have hT':T.card≤G.card:=card_le_card hT
 have hS0:S.card=0:=by omega
 have hTG:T=G:=eq_of_subset_of_card_le hT (by omega)
 rw [card_eq_zero.mp hS0,sum_empty,sub_zero,hTG] at hv
 exact hv
lemma yR {G:Finset ℤ} {v:ℤ} (h:I G ((G.card:ℤ)-1) v):
  ∃g∈G,v=G.sum id-g:=by
 obtain ⟨T,hT,S,hS,hd,hcard,hv⟩:=h
 have hle:T.card+S.card≤G.card:=by
  rw [←card_union_of_disjoint hd];exact card_le_card (union_subset hT hS)
 have hS0:S.card=0:=by omega
 have hT1:T.card+1=G.card:=by omega
 rw [card_eq_zero.mp hS0,sum_empty,sub_zero] at hv
 have hdiff:(G\T).card=1:=by rw [card_sdiff_of_subset hT];omega
 obtain ⟨g,hg⟩:=card_eq_one.mp hdiff
 refine ⟨g,(mem_sdiff.mp (hg▸mem_singleton_self g)).1, ?_⟩
 have:=sum_sdiff hT (f:=id)
 rw [hg,sum_singleton] at this
 simp only [id_eq] at this hv⊢;linarith
lemma z5 {G:Finset ℤ} {c σ v:ℤ} (hG: ∀x∈G,x%2=c%2) (h:I G σ v):
  v%2=(σ*c)%2:=
 yE (n:=2) (fun x hx=>hG x hx) h
lemma zc {G:Finset ℤ} {a c:ℤ} (hG: ∀x∈G,x%2=c%2)
  (ha:a%2≠c%2) (hGa:L G):a∉G∧L (insert a G):=by
 refine aff_insert_of_split (q:=1) (r:=c) (by norm_num) (fun x hx=> ?_) ?_ hGa
 ·have:=hG x hx;simp only [Int.ModEq];omega
 ·simp only [Int.ModEq];omega
lemma yG {G C:Finset ℤ} (hGc:G.card=5) {f:ℤ→ℤ}
  (hf:Function.Injective f) (h: ∀u∈C,I G 4 (f u)):C.card≤5:=by
 have hsub:C.image f⊆G.image (fun g=>G.sum id-g):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
  obtain ⟨g,hg,he⟩:=wi hGc (h u hu)
  exact mem_image.mpr ⟨g,hg,he.symm⟩
 have h1:=card_le_card hsub
 rw [card_image_of_injective _ hf] at h1
 exact h1.trans (card_image_le.trans hGc.le)
lemma kl {Y:Finset ℤ} (hY:Free 6 Y) (h11:11≤Y.card) {t:ℤ}
  (ht: ∀G⊆Y,G.card=5→L G→I G 4 t):False:=by
 obtain ⟨A,B,r,q,hq,eA,oB,hAne,hBne,hle,hcard,hYAB,hfree⟩:=zp
  (by omega:2≤Y.card)
 obtain ⟨fA,fB⟩:=hfree 5 hY
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨H0,hH0,hH0c,hH0a⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,hb0⟩:=hBne
 have hpar: ∀x∈H0,x%2=0%2:=fun x hx=>by have:=eA x (hH0 hx);omega
 obtain ⟨hb0H,hG0a⟩:=zc (a:=b0) hpar (by have:=oB b0 hb0;omega) hH0a
 obtain ⟨t',-,ht'⟩:=zL hq.ne' hYAB ht
  (H0:=insert b0 H0) (insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left))
  (by rw [card_insert_of_notMem hb0H,hH0c]) hG0a
 have tree: ∀H⊆A,H.card=4→L H→ ∀b∈B,I H 4 t'∨I H 3 (t'-b):=by
  intro H hH hHc hHa b hb
  have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
  obtain ⟨hbH,hGa⟩:=zc (a:=b) hp (by have:=oB b hb;omega) hHa
  have hf:=ht' (insert b H) (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
   (by rw [card_insert_of_notMem hbH,hHc]) hGa
  rcases (z7 hbH).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [hHc] at this;norm_num at this
 rcases Int.emod_two_eq_zero_or_one t' with he| ho
 ·
  obtain ⟨D,hD,E,hE,hDc,hEc,hDa,hEa,hne⟩:=zy (by omega:5≤A.card)
  have key: ∀H⊆A,H.card=4→L H→t'=H.sum id:=by
   intro H hH hHc hHa
   have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
   rcases tree H hH hHc hHa b0 hb0 with h| h
   ·exact zZ (by rw [hHc];exact h)
   ·have:=z5 hp h;have:=oB b0 hb0;omega
  exact hne ((key D hD hDc hDa).symm.trans (key E hE hEc hEa))
 ·
  refine K1 fA (by omega) (v:=t'-b0) (fun H hH hHc hHa=> ?_)
  have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
  rcases tree H hH hHc hHa b0 hb0 with h| h
  ·have:=z5 hp h;omega
  ·exact h
theorem kN {X:Finset ℤ} (hX:Free 7 X) (h16:16≤X.card) (q:ℤ):
  ¬ ∀D⊆X,D.card=6→L D→I D 5 q:=by
 intro hq
 obtain ⟨A,B,r,s,hs,eA,oB,hAne,hBne,hle,hcard,hXAB,hfree⟩:=zp
  (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=hfree 6 hX
 have cA:=zu fA
 have cB:=zu fB
 obtain ⟨G0,hG0,hG0c,hG0a⟩:=yO (by omega:8≤A.card)
 obtain ⟨b0,hb0⟩:=hBne
 have hparA: ∀G⊆A,∀x∈G,x%2=0%2:=fun G hG x hx=>by
  have:=eA x (hG hx);omega
 have hparB: ∀G⊆B,∀x∈G,x%2=1%2:=fun G hG x hx=>by
  have:=oB x (hG hx);omega
 obtain ⟨hb0G,hD0a⟩:=zc (a:=b0) (hparA G0 hG0)
  (by have:=oB b0 hb0;omega) hG0a
 obtain ⟨w,-,hw⟩:=zL hs.ne' hXAB hq
  (H0:=insert b0 G0) (insert_subset (mem_union_right _ hb0) (hG0.trans subset_union_left))
  (by rw [card_insert_of_notMem hb0G,hG0c]) hD0a
 have treeA: ∀G⊆A,G.card=5→L G→ ∀b∈B,I G 5 w∨I G 4 (w-b):=by
  intro G hG hGc hGa b hb
  obtain ⟨hbG,hDa⟩:=zc (a:=b) (hparA G hG) (by have:=oB b hb;omega) hGa
  have hf:=hw (insert b G) (insert_subset (mem_union_right _ hb) (hG.trans subset_union_left))
   (by rw [card_insert_of_notMem hbG,hGc]) hDa
  rcases (z7 hbG).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [hGc] at this;norm_num at this
 have treeB: ∀G⊆B,G.card=5→L G→ ∀a∈A,I G 5 w∨I G 4 (w-a):=by
  intro G hG hGc hGa a ha
  obtain ⟨haG,hDa⟩:=zc (a:=a) (hparB G hG) (by have:=eA a ha;omega) hGa
  have hf:=hw (insert a G) (insert_subset (mem_union_left _ ha) (hG.trans subset_union_right))
   (by rw [card_insert_of_notMem haG,hGc]) hDa
  rcases (z7 haG).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [hGc] at this;norm_num at this
 rcases Int.emod_two_eq_zero_or_one w with he| ho
 ·
  have sumA: ∀G⊆A,G.card=5→L G→w=G.sum id:=by
   intro G hG hGc hGa
   rcases treeA G hG hGc hGa b0 hb0 with h| h
   ·exact zZ (by rw [hGc];exact h)
   ·have:=z5 (hparA G hG) h;have:=oB b0 hb0;omega
  by_cases hB5: ∃G⊆B,G.card=5∧L G
  ·obtain ⟨G,hG,hGc,hGa⟩:=hB5
   have hA5:A.card≤5:=yG hGc (f:=fun a=>w-a)
    (fun x y h=>by simpa using h) (fun a ha=>by
     rcases treeB G hG hGc hGa a ha with h| h
     ·have:=z5 (hparB G hG) h;omega
     ·exact h)
   omega
  ·have fB5:Free 5 B:=fun F hF hFc hFa=>hB5 ⟨F,hF,hFc,hFa⟩
   have:=z8 fB5
   obtain ⟨D,hD,E,hE,hDc,hEc,hDa,hEa,hne⟩:=xA (by omega:9≤A.card)
   exact hne ((sumA D hD hDc hDa).symm.trans (sumA E hE hEc hEa))
 ·
  have t4A: ∀G⊆A,G.card=5→L G→ ∀b∈B,I G 4 (w-b):=by
   intro G hG hGc hGa b hb
   rcases treeA G hG hGc hGa b hb with h| h
   ·have:=z5 (hparA G hG) h;omega
   ·exact h
  have hB5:B.card≤5:=yG hG0c (f:=fun b=>w-b)
   (fun x y h=>by simpa using h) (fun b hb=>t4A G0 hG0 hG0c hG0a b hb)
  exact kl fA (by omega) (t:=w-b0) (fun G hG hGc hGa=>t4A G hG hGc hGa b0 hb0)
lemma zs (a b c d e f g:ℤ):({a,b,c,d,e,f,g}:Finset ℤ).card≤7:=by
 have:({a,b,c,d,e,f,g}:Finset ℤ)=[a,b,c,d,e,f,g].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
lemma zG (a b c:ℤ):({a,b,c}:Finset ℤ).card≤3:=by
 have:({a,b,c}:Finset ℤ)=[a,b,c].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
lemma xM {a b c d:ℤ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c)
  (hbd:b≠d) (hcd:c≠d):({a,b,c,d}:Finset ℤ).sum id=a+b+c+d:=by
 rw [sum_insert (by simp [hab,hac,had]),sum_insert (by simp [hbc,hbd]),sum_pair hcd]
 simp only [id_eq];ring
lemma xt {a b c d v:ℤ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c)
  (hbd:b≠d) (hcd:c≠d) (h:I {a,b,c,d} (-2) v):
  v= -(a+b)∨v= -(a+c)∨v= -(a+d)∨v= -(b+c)∨v= -(b+d)∨v= -(c+d)∨
  v=a-b-c-d∨v=b-a-c-d∨v=c-a-b-d∨v=d-a-b-c:=by
 simp [z7 (show a∉({b,c,d}:Finset ℤ) by simp [hab,hac,had]),
  z7 (show b∉({c,d}:Finset ℤ) by simp [hbc,hbd]),
  z7 (show c∉({d}:Finset ℤ) by simp [hcd]),y4,←eq_sub_iff_add_eq,
  sub_eq_iff_eq_add] at h
 rcases h with (h| h| h)| h| (h| h)| h| h| h| h<;>subst h<;>omega
lemma y6 {T D S:Finset ℤ} (hD:D.Nonempty) (h: ∀t∈T,∀d∈D,t+d∈S):
  T.card+D.card≤S.card+1∨T.card=0:=by
 rcases T.eq_empty_or_nonempty with hT| hT
 ·right;rw [hT];rfl
 left
 have hdm:D.min' hD∈D:=min'_mem D hD
 have htM:T.max' hT∈T:=max'_mem T hT
 have hU1:T.image (· +D.min' hD)⊆S:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  exact h t ht _ hdm
 have hU2:D.image (T.max' hT+ ·)⊆S:=by
  intro x hx
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  exact h _ htM d hd
 have hI:T.image (· +D.min' hD)∩D.image (T.max' hT+ ·)⊆{T.max' hT+D.min' hD}:=by
  intro x hx
  obtain ⟨hx1,hx2⟩:=mem_inter.mp hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx1
  obtain ⟨d,hd,he⟩:=mem_image.mp hx2
  have h1:t≤T.max' hT:=le_max' T t ht
  have h2:D.min' hD≤d:=min'_le D d hd
  rw [mem_singleton]
  linarith
 have c1:(T.image (· +D.min' hD)).card=T.card:=
  card_image_of_injective _ (add_left_injective _)
 have c2:(D.image (T.max' hT+ ·)).card=D.card:=
  card_image_of_injective _ (add_right_injective _)
 have h3:=card_union_add_card_inter (T.image (· +D.min' hD)) (D.image (T.max' hT+ ·))
 have h4:=card_le_card (union_subset hU1 hU2)
 have h5:=card_le_card hI
 rw [card_singleton] at h5
 omega
lemma wI {T D Se So:Finset ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Se)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈So) (hSo:So.card≤7):
  (Se.card≤3→4≤D.card→T.card≤4)∧(Se.card≤3→3≤D.card→T.card≤6)∧
  (Se.card≤1→2≤D.card→T.card≤6):=by
 have hT:(T.filter (fun t=>t%2=0)).card+(T.filter (fun t=> ¬t%2=0)).card=
   T.card:=card_filter_add_card_filter_not _
 have hD:(D.filter (fun t=>t%2=0)).card+(D.filter (fun t=> ¬t%2=0)).card=
   D.card:=card_filter_add_card_filter_not _
 have k1:(D.filter (fun t=>t%2=0)).Nonempty→
   (T.filter (fun t=>t%2=0)).card+(D.filter (fun t=>t%2=0)).card≤Se.card+1∨
   (T.filter (fun t=>t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact he t ht1 d hd1 (by omega))
 have k2:(D.filter (fun t=> ¬t%2=0)).Nonempty→
   (T.filter (fun t=>t%2=0)).card+(D.filter (fun t=> ¬t%2=0)).card≤
    So.card+1∨(T.filter (fun t=>t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact ho t ht1 d hd1 (by omega))
 have k3:(D.filter (fun t=>t%2=0)).Nonempty→
   (T.filter (fun t=> ¬t%2=0)).card+(D.filter (fun t=>t%2=0)).card≤
    So.card+1∨(T.filter (fun t=> ¬t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact ho t ht1 d hd1 (by omega))
 have k4:(D.filter (fun t=> ¬t%2=0)).Nonempty→
   (T.filter (fun t=> ¬t%2=0)).card+(D.filter (fun t=> ¬t%2=0)).card≤
    Se.card+1∨(T.filter (fun t=> ¬t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact he t ht1 d hd1 (by omega))
 generalize (T.filter (fun t=>t%2=0)).card=te at hT k1 k2
 generalize (T.filter (fun t=> ¬t%2=0)).card=tod at hT k3 k4
 rcases (D.filter (fun t=>t%2=0)).eq_empty_or_nonempty with z1| p1<;>
  rcases (D.filter (fun t=> ¬t%2=0)).eq_empty_or_nonempty with z2| p2
 ·simp only [z1,z2,card_empty] at hD
  refine ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
 ·have a2:=k2 p2
  have a4:=k4 p2
  simp only [z1,card_empty] at hD
  refine ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
 ·have a1:=k1 p1
  have a3:=k3 p1
  simp only [z2,card_empty] at hD
  refine ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
 ·have a1:=k1 p1
  have a2:=k2 p2
  have a3:=k3 p1
  have a4:=k4 p2
  have q1:=card_pos.mpr p1
  have q2:=card_pos.mpr p2
  refine ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
lemma qD {E:Finset ℤ} {r2 q2 w b:ℤ} (hq2:0<q2) (hq2e:q2%2=0)
  (hr2:r2%2=0) (hb:b%2=1)
  {H1 H2:Finset ℤ} (hH1:H1⊆E) (hH2:H2⊆E) (hH1c:H1.card=4) (hH2c:H2.card=4)
  (hH1a:L H1) (hH2a:L H2) (hne:H1.sum id≠H2.sum id)
  (hcond: ∀H⊆E,H.card=4→L H→
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z'):
  q2∣(w+b+2*r2)∧ ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H⊆E,H.card=4→L H→I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=by
 have hq0:q2≠0:=hq2.ne'
 by_cases hP:q2∣(w+b+2*r2)
 ·refine ⟨hP, ?_⟩
  obtain ⟨z,hz⟩:=hP
  have hzq:(w+b+2*r2)/q2=z:=by rw [hz];exact Int.mul_ediv_cancel_left z hq0
  rw [hzq]
  have R2: ∀H⊆E,H.card=4→L H→
    (∃z',w+b= -2*r2+q2*z'∧I H (-2) z')→I H (-2) z:=by
   rintro H- - -⟨z',hz',hf⟩
   have:z'=z:=mul_left_cancel₀ hq0 (by linarith)
   rwa [this] at hf
  by_cases hQ:q2∣(w-b+4*r2)
  ·obtain ⟨y,hy⟩:=hQ
   refine ⟨-y, ?_,fun H hH hHc hHa=> ?_⟩
   ·have h1:q2*(z-y)=2*b-2*r2:=by linarith
    by_contra hpar
    obtain ⟨k,hk⟩: ∃k,z-y=2*k:=⟨(z-y)/2,by omega⟩
    obtain ⟨m,hm⟩: ∃m,q2=2*m:=⟨q2/2,by omega⟩
    rw [hk,hm] at h1
    have h2:b-r2=2*(m*k):=by linarith
    have h3:(b-r2)%2=0:=by rw [h2];exact Int.mul_emod_right 2 (m*k)
    omega
   ·rcases hcond H hH hHc hHa with h| h
    ·right
     apply mul_left_cancel₀ hq0
     linarith
    ·left;exact R2 H hH hHc hHa h
  ·refine ⟨z+1,by omega,fun H hH hHc hHa=> ?_⟩
   rcases hcond H hH hHc hHa with h| h
   ·exact absurd ⟨-(H.sum id),by linarith⟩ hQ
   ·left;exact R2 H hH hHc hHa h
 ·exfalso
  have R1: ∀H⊆E,H.card=4→L H→w-b= -(4*r2+q2*H.sum id):=by
   intro H hH hHc hHa
   rcases hcond H hH hHc hHa with h| ⟨z',hz',-⟩
   ·exact h
   ·exact absurd ⟨z',by linarith⟩ hP
  have e1:=R1 H1 hH1 hH1c hH1a
  have e2:=R1 H2 hH2 hH2c hH2a
  exact hne (mul_left_cancel₀ hq0 (by linarith))
lemma zP {x y:ℤ} (h:x<y):2*x<2*y:=by omega
lemma xF {p q r u v:ℤ} (h:u≠v):p+q+r+(2*u+1)≠p+q+r+(2*v+1):=
 fun e↦h (by omega)
lemma zO {C D:Finset ℤ} {u v t y:ℤ} (hu:2*u∈C) (hv:2*v∈C) (ht:2*t∈C)
  (hy:2*y+1∈D) (huv:u≠v) (hut:u≠t) (hvt:v≠t):
  ({2*u,2*v,2*t,2*y+1}:Finset ℤ)⊆C∪D∧
   ({2*u,2*v,2*t,2*y+1}:Finset ℤ).card=4∧
   L ({2*u,2*v,2*t,2*y+1}:Finset ℤ):=
 ⟨insert_subset (mem_union_left _ hu) (insert_subset (mem_union_left _ hv)
   (insert_subset (mem_union_left _ ht) (singleton_subset_iff.2 (mem_union_right _ hy)))),
  zf (ze huv) (ze hut) (zl u y) (ze hvt)
   (zl v y) (zl t y),
  zB huv hut hvt⟩
lemma x7 {u v t y:ℤ} (huv:u≠v) (hut:u≠t) (hvt:v≠t):
  ({2*u,2*v,2*t,2*y+1}:Finset ℤ).sum id=2*u+2*v+2*t+(2*y+1):=
 xM (ze huv) (ze hut) (zl u y) (ze hvt) (zl v y)
  (zl t y)
lemma yN {u v t y z s:ℤ} (huv:u≠v) (hut:u≠t) (hvt:v≠t)
  (hzs:(z+s)%2=1)
  (h:I {2*u,2*v,2*t,2*y+1} (-2) z∨
   ({2*u,2*v,2*t,2*y+1}:Finset ℤ).sum id=s):
  (z%2=0→(z= -(2*u+2*v)∨z= -(2*u+2*t)∨z= -(2*v+2*t))∨
    2*u+2*v+2*t+(2*y+1)=s)∧
  (z%2=1→z∈({-(2*u+(2*y+1)),-(2*v+(2*y+1)),-(2*t+(2*y+1)),
   2*u-2*v-2*t-(2*y+1),2*v-2*u-2*t-(2*y+1),
   2*t-2*u-2*v-(2*y+1),(2*y+1)-2*u-2*v-2*t}:Finset ℤ)):=by
 rcases h with h| h
 ·have k:=xt (ze huv) (ze hut) (zl u y) (ze hvt)
   (zl v y) (zl t y) h
  clear h hzs huv hut hvt
  simp only [mem_insert,mem_singleton]
  rcases k with k| k| k| k| k| k| k| k| k| k
  ·exact ⟨fun _↦Or.inl (Or.inl k),fun hz↦absurd hz (by omega)⟩
  ·exact ⟨fun _↦Or.inl (Or.inr (Or.inl k)),fun hz↦absurd hz (by omega)⟩
  ·exact ⟨fun hz↦absurd hz (by omega),fun _↦Or.inl k⟩
  ·exact ⟨fun _↦Or.inl (Or.inr (Or.inr k)),fun hz↦absurd hz (by omega)⟩
  ·exact ⟨fun hz↦absurd hz (by omega),fun _↦Or.inr (Or.inl k)⟩
  ·exact ⟨fun hz↦absurd hz (by omega),fun _↦Or.inr (Or.inr (Or.inl k))⟩
  ·exact ⟨fun hz↦absurd hz (by omega),fun _↦Or.inr (Or.inr (Or.inr (Or.inl k)))⟩
  ·exact ⟨fun hz↦absurd hz (by omega),
    fun _↦Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))⟩
  ·exact ⟨fun hz↦absurd hz (by omega),
    fun _↦Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k)))))⟩
  ·exact ⟨fun hz↦absurd hz (by omega),
    fun _↦Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k)))))⟩
 ·rw [x7 huv hut hvt] at h
  clear huv hut hvt
  exact ⟨fun _↦Or.inr h,fun hz↦absurd hz (by omega)⟩
lemma xL {a b c d y z s:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c)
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
  (fC:Free 4 C) (hle:D.card≤C.card) (h5:5≤C.card+D.card) (cC:C.card≤4):
  ∃Se So:Finset ℤ,(4≤C.card→Se.card≤1)∧Se.card≤3∧So.card≤7∧
   ∀z s:ℤ,(z+s)%2=1→
    (∀H⊆C∪D,H.card=4→L H→I H (-2) z∨H.sum id=s)→
    (z%2=0→z∈Se)∧(z%2=1→z∈So):=by
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·obtain ⟨a,b,c,d,hab,hbc,hcd,hC⟩:=zI eC h4
  have hac:=hab.trans hbc
  have hbd:=hbc.trans hcd
  have had:=hab.trans hbd
  have hrel:a+d=b+c:=by
   by_contra hne
   exact fC C (subset_refl _) h4 (hC▸(zw (zP hab) (zP hbc)
    (zP hcd)).mpr fun e↦hne (by linarith only [e]))
  obtain ⟨y0,hy0⟩:=card_pos.mp (show 0<D.card by omega)
  obtain ⟨y,rfl⟩: ∃y,y0=2*y+1:=⟨y0/2,by have:=oD y0 hy0;omega⟩
  have ma:2*a∈C:=by rw [hC];exact mem_insert_self _ _
  have mb:2*b∈C:=by rw [hC];exact mem_insert_of_mem (mem_insert_self _ _)
  have mc:2*c∈C:=by
   rw [hC];exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have md:2*d∈C:=by
   rw [hC]
   exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨{-(2*a+2*d)},{-(2*a+(2*y+1)),-(2*b+(2*y+1)),
   -(2*c+(2*y+1)),2*a-2*b-2*c-(2*y+1),2*b-2*a-2*c-(2*y+1),
   2*c-2*a-2*b-(2*y+1),(2*y+1)-2*a-2*b-2*c},
   fun _↦(card_singleton _).le,(card_singleton _).trans_le (by norm_num),
   zs _ _ _ _ _ _ _, ?_⟩
  intro z s hzs hH
  have P1:=zO mb mc md hy0 hbc.ne hbd.ne hcd.ne
  have P2:=zO ma mc md hy0 hac.ne had.ne hcd.ne
  have P3:=zO ma mb md hy0 hab.ne had.ne hbd.ne
  have P4:=zO ma mb mc hy0 hab.ne hac.ne hbc.ne
  have V1:=yN hbc.ne hbd.ne hcd.ne hzs (hH _ P1.1 P1.2.1 P1.2.2)
  have V2:=yN hac.ne had.ne hcd.ne hzs (hH _ P2.1 P2.2.1 P2.2.2)
  have V3:=yN hab.ne had.ne hbd.ne hzs (hH _ P3.1 P3.2.1 P3.2.2)
  have V4:=yN hab.ne hac.ne hbc.ne hzs (hH _ P4.1 P4.2.1 P4.2.2)
  exact ⟨fun hz↦mem_singleton.2
   (xL hab hbc hcd hrel (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)),V4.2⟩
 ·obtain ⟨a1,a2,a3,h12,h23,hC⟩:=zM eC h3
  obtain ⟨y1,y2,hy,hy1,hy2⟩:=yC oD (by omega)
  have h13:=h12.trans h23
  have m1:2*a1∈C:=by rw [hC];exact mem_insert_self _ _
  have m2:2*a2∈C:=by rw [hC];exact mem_insert_of_mem (mem_insert_self _ _)
  have m3:2*a3∈C:=by
   rw [hC];exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨{-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)},
   {-(2*a1+(2*y1+1)),-(2*a2+(2*y1+1)),-(2*a3+(2*y1+1)),
    2*a1-2*a2-2*a3-(2*y1+1),2*a2-2*a1-2*a3-(2*y1+1),
    2*a3-2*a1-2*a2-(2*y1+1),(2*y1+1)-2*a1-2*a2-2*a3},
   fun h↦absurd h (by rw [h3];norm_num),zG _ _ _,zs _ _ _ _ _ _ _,
   ?_⟩
  intro z s hzs hH
  have P1:=zO m1 m2 m3 hy1 h12.ne h13.ne h23.ne
  have P2:=zO m1 m2 m3 hy2 h12.ne h13.ne h23.ne
  have V1:=yN h12.ne h13.ne h23.ne hzs (hH _ P1.1 P1.2.1 P1.2.2)
  have V2:=yN h12.ne h13.ne h23.ne hzs (hH _ P2.1 P2.2.1 P2.2.2)
  refine ⟨fun hz↦ ?_,V1.2⟩
  simp only [mem_insert,mem_singleton]
  rcases V1.1 hz with h1| h1
  ·exact h1
  ·rcases V2.1 hz with h2| h2
   ·exact h2
   ·exact absurd (h1.trans h2.symm) (xF hy)
theorem qm {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (hA5:5≤A.card)
  (oB: ∀x∈B,x%2=1) (hB2:2≤B.card) (h9:9≤A.card+B.card)
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   w-b= -H.sum id∨I H (-2) (w+b)):
  Q.card≤6∧(4≤B.card→Q.card≤4):=by
 obtain ⟨C,D,r2,q2,hq2,eC,oD,hCne,hDne,hle,hcard,hACD,hfree⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=hfree 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have hq0:q2≠0:=hq2.ne'
 obtain ⟨c0,hc0⟩:=hCne
 obtain ⟨d0,hd0⟩:=hDne
 have hc0A:zX r2 q2 c0∈A:=by
  rw [hACD];exact mem_image_of_mem (zX r2 q2) (mem_union_left _ hc0)
 have hd0A:zX r2 q2 d0∈A:=by
  rw [hACD];exact mem_image_of_mem (zX r2 q2) (mem_union_right _ hd0)
 obtain ⟨k,hk⟩: ∃k,c0=2*k:=⟨c0/2,by have:=eC c0 hc0;omega⟩
 obtain ⟨j,hj⟩: ∃j,d0=2*j+1:=⟨d0/2,by have:=oD d0 hd0;omega⟩
 have e1:=eA _ hc0A
 have e2:=eA _ hd0A
 simp only [zX] at e1 e2
 rw [hk,show q2*(2*k)=2*(q2*k) by ring] at e1
 rw [hj,show q2*(2*j+1)=q2+2*(q2*j) by ring] at e2
 have hr2:r2%2=0:=by omega
 have hq2e:q2%2=0:=by omega
 have hdCD:Disjoint C D:=disjoint_left.mpr fun x hx hx'=>by
  have:=eC x hx;have:=oD x hx';omega
 have hCDc:(C∪D).card=A.card:=by rw [card_union_of_disjoint hdCD];omega
 obtain ⟨H1,hH1,H2,hH2,hH1c,hH2c,hH1a,hH2a,hne⟩:=
  zy (by omega:5≤(C∪D).card)
 have hcond: ∀w∈Q,∀b∈B,∀H⊆C∪D,H.card=4→L H→
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z':=by
  intro w hw b hb H hH hHc hHa
  have hHA:H.image (zX r2 q2)⊆A:=by rw [hACD];exact image_subset_image hH
  rcases hQ w hw _ hHA (by rw [z4 hq0,hHc]) ((zd hq0).mpr hHa) b hb
   with h| h
  ·left
   rw [zk hq0,hHc] at h
   push_cast at h
   linarith
  ·right
   obtain ⟨z',hz',hf⟩:=(z9 hq0).mp h
   exact ⟨z',by linarith,hf⟩
 have hpt: ∀w∈Q,∀b∈B,q2∣(w+b+2*r2)∧
   ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H⊆C∪D,H.card=4→L H→I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=
  fun w hw b hb=>qD hq2 hq2e hr2 (oB b hb) hH1 hH2 hH1c hH2c hH1a hH2a hne
   (fun H hH hHc hHa=>hcond w hw b hb H hH hHc hHa)
 obtain ⟨Se,So,hSe4,hSe3,hSo,hz⟩:=ky eC oD fC hle (by omega) cC
 rcases Q.eq_empty_or_nonempty with hQe| ⟨w0,hw0⟩
 ·rw [hQe,card_empty];exact ⟨by omega,fun _=>by omega⟩
 obtain ⟨b1,hb1⟩:=card_pos.mp (show 0<B.card by omega)
 have hdvd: ∀b∈B,q2∣(b-b1):=by
  intro b hb
  have:=dvd_sub (hpt w0 hw0 b hb).1 (hpt w0 hw0 b1 hb1).1
  rwa [show w0+b+2*r2-(w0+b1+2*r2)=b-b1 by ring] at this
 have hdiv: ∀x:ℤ,q2∣x→q2*(x/q2)=x:=fun x hx=>Int.mul_ediv_cancel' hx
 set T:=Q.image (fun w=>(w+b1+2*r2)/q2) with hTdef
 set D':=B.image (fun b=>(b-b1)/q2) with hD'def
 have hTc:T.card=Q.card:=by
  refine card_image_of_injOn (fun w hw w' hw' he=> ?_)
  have h1:=hdiv _ (hpt w hw b1 hb1).1
  have h2:=hdiv _ (hpt w' hw' b1 hb1).1
  rw [he] at h1
  linarith
 have hDc:D'.card=B.card:=by
  refine card_image_of_injOn (fun b hb b' hb' he=> ?_)
  have h1:=hdiv _ (hdvd b hb)
  have h2:=hdiv _ (hdvd b' hb')
  rw [he] at h1
  linarith
 have hsum: ∀w∈Q,∀b∈B,
   (w+b1+2*r2)/q2+(b-b1)/q2=(w+b+2*r2)/q2:=by
  intro w hw b hb
  have h1:=hdiv _ (hpt w hw b1 hb1).1
  have h2:=hdiv _ (hdvd b hb)
  have h3:=hdiv _ (hpt w hw b hb).1
  apply mul_left_cancel₀ hq0
  rw [mul_add]
  linarith
 have he: ∀t∈T,∀d∈D',(t+d)%2=0→t+d∈Se:=by
  intro t ht d hd hpar
  obtain ⟨w,hw,rfl⟩:=mem_image.mp ht
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
  rw [hsum w hw b hb] at hpar⊢
  obtain ⟨-,s,hs,hH⟩:=hpt w hw b hb
  exact (hz _ s hs hH).1 hpar
 have ho: ∀t∈T,∀d∈D',(t+d)%2=1→t+d∈So:=by
  intro t ht d hd hpar
  obtain ⟨w,hw,rfl⟩:=mem_image.mp ht
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
  rw [hsum w hw b hb] at hpar⊢
  obtain ⟨-,s,hs,hH⟩:=hpt w hw b hb
  exact (hz _ s hs hH).2 hpar
 obtain ⟨k4,k3,k2⟩:=wI he ho hSo
 rw [hTc,hDc] at*
 refine ⟨?_,fun h4=>k4 hSe3 h4⟩
 rcases (show 4≤B.card∨B.card=3∨B.card=2 by omega) with h| h| h
 ·have:=k4 hSe3 h;omega
 ·exact k3 hSe3 (by omega)
 ·
  exact k2 (hSe4 (by omega)) (by omega)
theorem kv {Y V:Finset ℤ} (fY:Free 5 Y) (h5:Y.card=5)
  (hV: ∀v∈V,∀H⊆Y,H.card=4→L H→I H 3 v):V.card≤3:=by
 obtain ⟨C,D,r,q,hq,eC,oD,hCne,hDne,hle,hcard,hY,hfree⟩:=
  zp (by omega:2≤Y.card)
 obtain ⟨fC,-⟩:=hfree 4 fY
 have cC:=zg fC
 have hq0:q≠0:=hq.ne'
 by_contra hV4
 obtain ⟨V4,hV4s,hV4c⟩:=exists_subset_card_eq (show 4≤V.card by omega)
 obtain ⟨v1,v2,v3,v4,h12,h23,h34,hV4⟩:=zx hV4c
 have mV: ∀v,v=v1∨v=v2∨v=v3∨v=v4→v∈V:=by
  intro v hv;apply hV4s;rw [hV4];simp only [mem_insert,mem_singleton];exact hv
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·obtain ⟨a,b,c,d,hab,hbc,hcd,hC⟩:=zI eC h4
  have hrel:a+d=b+c:=by
   by_contra hne
   exact fC C (subset_refl _) h4 (hC▸(zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨y0,hy0⟩:=hDne
  obtain ⟨y,rfl⟩: ∃y,y0=2*y+1:=⟨y0/2,by have:=oD y0 hy0;omega⟩
  have sub: ∀u v t:ℤ,u∈C→v∈C→t∈C→
    ({u,v,t,2*y+1}:Finset ℤ)⊆C∪D:=by
   intro u v t hu hv ht x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact mem_union_left _ hu
   ·exact mem_union_left _ hv
   ·exact mem_union_left _ ht
   ·exact mem_union_right _ hy0
  have mC: ∀x,x=2*a∨x=2*b∨x=2*c∨x=2*d→x∈C:=by
   intro x hx;rw [hC];simp only [mem_insert,mem_singleton];exact hx
  have key: ∀v∈V,∃w,v=3*r+q*w∧w=2*y+1+2*(a+d):=by
   intro v hv
   obtain ⟨w,hw,hall⟩:=zL hq0 hY (hV v hv) (H0:={2*a,2*b,2*c,2*y+1})
    (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega))
   refine ⟨w,hw,wS hab hbc hcd hrel ?_ ?_ ?_ ?_⟩
   ·exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
   ·exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
   ·exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
   ·exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
     (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
     (zB (by omega) (by omega) (by omega))
  obtain ⟨w1,e1,f1⟩:=key v1 (mV _ (by tauto))
  obtain ⟨w2,e2,f2⟩:=key v2 (mV _ (by tauto))
  rw [f1] at e1
  rw [f2] at e2
  linarith
 ·obtain ⟨a1,a2,a3,h12',h23',hC⟩:=zM eC h3
  obtain ⟨y1,y2,hy,hy1,hy2⟩:=yC oD (by omega)
  have sub: ∀yy,2*yy+1∈D→
    ({2*a1,2*a2,2*a3,2*yy+1}:Finset ℤ)⊆C∪D:=by
   intro yy hyy x hx
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact mem_union_left _ (by rw [hC];simp)
   ·exact mem_union_left _ (by rw [hC];simp)
   ·exact mem_union_left _ (by rw [hC];simp)
   ·exact mem_union_right _ hyy
  have key: ∀v∈V,∃w,v=3*r+q*w∧I {2*a1,2*a2,2*a3,2*y1+1} 3 w∧
    I {2*a1,2*a2,2*a3,2*y2+1} 3 w:=by
   intro v hv
   obtain ⟨w,hw,hall⟩:=zL hq0 hY (hV v hv) (sub y1 hy1)
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega))
   exact ⟨w,hw,hall _ (sub y1 hy1)
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega)),hall _ (sub y2 hy2)
    (zf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (zB (by omega) (by omega) (by omega))⟩
  obtain ⟨w1,e1,f1,g1⟩:=key v1 (mV _ (by tauto))
  obtain ⟨w2,e2,f2,g2⟩:=key v2 (mV _ (by tauto))
  obtain ⟨w3,e3,f3,g3⟩:=key v3 (mV _ (by tauto))
  obtain ⟨w4,e4,f4,g4⟩:=key v4 (mV _ (by tauto))
  have dne: ∀{x x' y y':ℤ},x<x'→x=3*r+q*y→x'=3*r+q*y'→y≠y':=
   fun hlt hx hx' hyy=>by rw [hyy] at hx;linarith
  refine ww (a1:=a1) (a2:=a2) (a3:=a3) (y1:=y1) (y2:=y2)
   (by omega) (by omega) (by omega) hy (fun w hw=> ?_)
   (dne h12 e1 e2) (dne (by omega) e1 e3) (dne (by omega) e1 e4) (dne h23 e2 e3)
   (dne (by omega) e2 e4) (dne h34 e3 e4)
  rcases hw with rfl| rfl| rfl| rfl
  ·exact ⟨f1,g1⟩
  ·exact ⟨f2,g2⟩
  ·exact ⟨f3,g3⟩
  ·exact ⟨f4,g4⟩
lemma zN {H V:Finset ℤ} (hH:H.card=4) (hV: ∀v∈V,I H 3 v):
  V.card≤4:=by
 have h3:((H.card:ℤ)-1)=3:=by rw [hH];norm_num
 have hsub:V⊆H.image (fun h=>H.sum id-h):=by
  intro v hv
  obtain ⟨g,hg,he⟩:=yR (G:=H) (by rw [h3];exact hV v hv)
  exact mem_image.mpr ⟨g,hg,he.symm⟩
 exact (card_le_card hsub).trans (card_image_le.trans hH.le)
theorem kz {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fA:Free 5 A) (fB:Free 5 B) (hle:B.card≤A.card) (hBne:B.Nonempty)
  (h9:9≤A.card+B.card)
  (hQ: ∀w∈Q,∀G⊆A∪B,G.card=5→L G→I G (-3) w):
  Q.card+A.card+B.card≤16∧
   (11≤A.card+B.card→Q.card+A.card+B.card≤15):=by
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨b0,hb0⟩:=hBne
 obtain ⟨a0,ha0⟩:A.Nonempty:=card_pos.mp (by omega)
 have hparA: ∀H⊆A,∀x∈H,x%2=0%2:=fun H hH x hx=>by
  have:=eA x (hH hx);omega
 have hparB: ∀H⊆B,∀x∈H,x%2=1%2:=fun H hH x hx=>by
  have:=oB x (hH hx);omega
 have hQc:(Q.filter (fun w=>w%2=0)).card+(Q.filter (fun w=> ¬w%2=0)).card=
   Q.card:=card_filter_add_card_filter_not _
 have treeA: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   I H (-3) w∨I H (-4) (w-b)∨I H (-2) (w+b):=by
  intro w hw H hH hHc hHa b hb
  obtain ⟨hbH,hGa⟩:=zc (a:=b) (hparA H hH) (by have:=oB b hb;omega) hHa
  have hf:=hQ w hw (insert b H)
   (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
   (by rw [card_insert_of_notMem hbH,hHc]) hGa
  rcases (z7 hbH).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have treeB: ∀w∈Q,∀H⊆B,H.card=4→L H→ ∀a∈A,
   I H (-3) w∨I H (-4) (w-a)∨I H (-2) (w+a):=by
  intro w hw H hH hHc hHa a ha
  obtain ⟨haH,hGa⟩:=zc (a:=a) (hparB H hH) (by have:=eA a ha;omega) hHa
  have hf:=hQ w hw (insert a H)
   (insert_subset (mem_union_left _ ha) (hH.trans subset_union_right))
   (by rw [card_insert_of_notMem haH,hHc]) hGa
  rcases (z7 haH).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have hQ0: ∀w∈Q.filter (fun w=>w%2=0),∀H⊆A,H.card=4→L H→
   I H 3 (-w):=by
  intro w hw H hH hHc hHa
  obtain ⟨hwQ,hwe⟩:=mem_filter.mp hw
  rcases treeA w hwQ H hH hHc hHa b0 hb0 with h| h| h
  ·simpa using yd h
  ·have:=z5 (hparA H hH) h;have:=oB b0 hb0;omega
  ·have:=z5 (hparA H hH) h;have:=oB b0 hb0;omega
 have hQ1B: ∀w∈Q.filter (fun w=> ¬w%2=0),∀H⊆B,H.card=4→L H→
   I H 3 (-w):=by
  intro w hw H hH hHc hHa
  obtain ⟨hwQ,hwo⟩:=mem_filter.mp hw
  rcases treeB w hwQ H hH hHc hHa a0 ha0 with h| h| h
  ·simpa using yd h
  ·have:=z5 (hparB H hH) h;have:=eA a0 ha0;omega
  ·have:=z5 (hparB H hH) h;have:=eA a0 ha0;omega
 have hQ1A: ∀w∈Q.filter (fun w=> ¬w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
   w-b= -H.sum id∨I H (-2) (w+b):=by
  intro w hw H hH hHc hHa b hb
  obtain ⟨hwQ,hwo⟩:=mem_filter.mp hw
  rcases treeA w hwQ H hH hHc hHa b hb with h| h| h
  ·have:=z5 (hparA H hH) h;omega
  ·left
   have h':=yd h
   have h4: -(-4:ℤ)=(H.card:ℤ):=by rw [hHc];norm_num
   rw [h4] at h'
   have:=zZ h'
   linarith
  ·exact Or.inr h
 have bQ0:(Q.filter (fun w=>w%2=0)).card≤3∧
   (6≤A.card→(Q.filter (fun w=>w%2=0)).card=0):=by
  have z6:6≤A.card→(Q.filter (fun w=>w%2=0)).card=0:=by
   intro h6
   by_contra hne
   obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
   exact K1 fA h6 (v:= -w) (fun H hH hHc hHa=>hQ0 w hw H hH hHc hHa)
  refine ⟨?_,z6⟩
  rcases (show A.card=5∨6≤A.card by omega) with h| h
  ·have:=kv fA h (V:=(Q.filter (fun w=>w%2=0)).image Neg.neg)
    (fun v hv H hH hHc hHa=>by
     obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
     exact hQ0 w hw H hH hHc hHa)
   rwa [card_image_of_injective _ neg_injective] at this
  ·rw [z6 h];omega
 have bQ1:(6≤B.card→(Q.filter (fun w=> ¬w%2=0)).card=0)∧
   (B.card=5→(Q.filter (fun w=> ¬w%2=0)).card≤3)∧
   (B.card≤4→(Q.filter (fun w=> ¬w%2=0)).card≤6∧
    (B.card=4→(Q.filter (fun w=> ¬w%2=0)).card≤4)):=by
  refine ⟨fun h6=> ?_,fun h5=> ?_,fun h4=> ?_⟩
  ·by_contra hne
   obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
   exact K1 fB h6 (v:= -w) (fun H hH hHc hHa=>hQ1B w hw H hH hHc hHa)
  ·have:=kv fB h5 (V:=(Q.filter (fun w=> ¬w%2=0)).image Neg.neg)
    (fun v hv H hH hHc hHa=>by
     obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
     exact hQ1B w hw H hH hHc hHa)
   rwa [card_image_of_injective _ neg_injective] at this
  ·have hes:=qm eA fA (by omega) oB (by omega) h9 hQ1A
   by_cases hBa:B.card=4∧L B
   ·have:=zN hBa.1 (V:=(Q.filter (fun w=> ¬w%2=0)).image Neg.neg)
     (fun v hv=>by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
      exact hQ1B w hw B (subset_refl _) hBa.1 hBa.2)
    rw [card_image_of_injective _ neg_injective] at this
    exact ⟨hes.1,fun _=>this⟩
   ·exact ⟨hes.1,fun h=>hes.2 (by omega)⟩
 obtain ⟨b0a,b0b⟩:=bQ0
 obtain ⟨b1a,b1b,b1c⟩:=bQ1
 rcases (show 6≤B.card∨B.card=5∨B.card=4∨B.card≤3 by omega) with h| h| h| h
 ·have:=b1a h;have:=b0b (by omega);exact ⟨by omega,fun _=>by omega⟩
 ·have:=b1b h
  rcases (show A.card=5∨6≤A.card by omega) with ha| ha
  ·exact ⟨by omega,fun _=>by omega⟩
  ·have:=b0b ha;exact ⟨by omega,fun _=>by omega⟩
 ·have:=(b1c (by omega)).2 h
  rcases (show A.card=5∨6≤A.card by omega) with ha| ha
  ·exact ⟨by omega,fun _=>by omega⟩
  ·have:=b0b ha;exact ⟨by omega,fun _=>by omega⟩
 ·have:=(b1c (by omega)).1
  have:=b0b (by omega)
  exact ⟨by omega,fun _=>by omega⟩
theorem wl {X P:Finset ℤ} (hX:Free 6 X) (h9:9≤X.card) (hP: ∀p∈P,kt X p):
  P.card+X.card≤16∧(11≤X.card→P.card+X.card≤15):=by
 obtain ⟨A,B,r,s,hs,eA,oB,hAne,hBne,hle,hcard,hXAB,hfree⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=hfree 5 hX
 have cA:=z8 fA
 have hs0:s≠0:=hs.ne'
 obtain ⟨H0,hH0,hH0c,hH0a⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,hb0⟩:=hBne
 obtain ⟨hb0H,hG0a⟩:=zc (a:=b0) (c:=0)
  (fun x hx=>by have:=eA x (hH0 hx);omega) (by have:=oB b0 hb0;omega) hH0a
 have hG0:insert b0 H0⊆A∪B:=
  insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left)
 have key: ∀p∈P,p= -3*r+s*((p+3*r)/s)∧
   ∀G⊆A∪B,G.card=5→L G→I G (-3) ((p+3*r)/s):=by
  intro p hp
  obtain ⟨w,hw,hall⟩:=zL hs0 hXAB (hP p hp) hG0
   (by rw [card_insert_of_notMem hb0H,hH0c]) hG0a
  have hw':(p+3*r)/s=w:=by
   rw [show p+3*r=s*w by linarith]
   exact Int.mul_ediv_cancel_left w hs0
  rw [hw']
  exact ⟨by linarith,hall⟩
 have hQc:(P.image (fun p=>(p+3*r)/s)).card=P.card:=by
  refine card_image_of_injOn (fun p hp p' hp' he=> ?_)
  have h1:=(key p hp).1
  have h2:=(key p' hp').1
  rw [he] at h1
  linarith
 have:=kz eA oB fA fB hle ⟨b0,hb0⟩ (by omega) (Q:=P.image (fun p=>(p+3*r)/s))
  (fun w hw G hG hGc hGa=>by
   obtain ⟨p,hp,rfl⟩:=mem_image.mp hw
   exact (key p hp).2 G hG hGc hGa)
 rw [hQc] at this
 constructor
 ·omega
 ·intro h;have:=this.2 (by omega);omega
lemma qC {Y:Finset ℤ} (hY:Free 6 Y) (h10:10≤Y.card) {t:ℤ}
  (ht: ∀G⊆Y,G.card=5→L G→I G 4 t):False:=by
 rcases (show 11≤Y.card∨Y.card=10 by omega) with h| h
 ·exact kl hY h ht
 obtain ⟨A,B,r,q,hq,eA,oB,hAne,hBne,hle,hcard,hYAB,hfree⟩:=zp
  (by omega:2≤Y.card)
 obtain ⟨fA,fB⟩:=hfree 5 hY
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨H0,hH0,hH0c,hH0a⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,hb0⟩:=hBne
 have hpar: ∀x∈H0,x%2=0%2:=fun x hx=>by have:=eA x (hH0 hx);omega
 obtain ⟨hb0H,hG0a⟩:=zc (a:=b0) hpar (by have:=oB b0 hb0;omega) hH0a
 obtain ⟨t',-,ht'⟩:=zL hq.ne' hYAB ht
  (H0:=insert b0 H0) (insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left))
  (by rw [card_insert_of_notMem hb0H,hH0c]) hG0a
 have tree: ∀H⊆A,H.card=4→L H→ ∀b∈B,I H 4 t'∨I H 3 (t'-b):=by
  intro H hH hHc hHa b hb
  have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
  obtain ⟨hbH,hGa⟩:=zc (a:=b) hp (by have:=oB b hb;omega) hHa
  have hf:=ht' (insert b H) (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
   (by rw [card_insert_of_notMem hbH,hHc]) hGa
  rcases (z7 hbH).mp hf with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (by simpa using h)
  ·have:=zv h;rw [hHc] at this;norm_num at this
 rcases Int.emod_two_eq_zero_or_one t' with he| ho
 ·obtain ⟨D,hD,E,hE,hDc,hEc,hDa,hEa,hne⟩:=zy (by omega:5≤A.card)
  have key: ∀H⊆A,H.card=4→L H→t'=H.sum id:=by
   intro H hH hHc hHa
   have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
   rcases tree H hH hHc hHa b0 hb0 with h| h
   ·exact zZ (by rw [hHc];exact h)
   ·have:=z5 hp h;have:=oB b0 hb0;omega
  exact hne ((key D hD hDc hDa).symm.trans (key E hE hEc hEa))
 ·have odd3: ∀b∈B,∀H⊆A,H.card=4→L H→I H 3 (t'-b):=by
   intro b hb H hH hHc hHa
   have hp: ∀x∈H,x%2=0%2:=fun x hx=>by have:=eA x (hH hx);omega
   rcases tree H hH hHc hHa b hb with h| h
   ·have:=z5 hp h;omega
   ·exact h
  rcases (show 6≤A.card∨A.card=5 by omega) with hA| hA
  ·exact K1 fA hA (v:=t'-b0) (fun H hH hHc hHa=>odd3 b0 hb0 H hH hHc hHa)
  ·have:=kv fA hA (V:=B.image (fun b=>t'-b)) (fun v hv H hH hHc hHa=>by
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hv
    exact odd3 b hb H hH hHc hHa)
   rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy)] at this
   omega
lemma qw {a b c d y1 y2 t σ:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2)
  (F: ∀y,y=y1∨y=y2→
   (I {2*b,2*c,2*d,2*y+1} 3 t∨2*b+2*c+2*d+(2*y+1)=σ)∧
   (I {2*a,2*c,2*d,2*y+1} 3 t∨2*a+2*c+2*d+(2*y+1)=σ)∧
   (I {2*a,2*b,2*d,2*y+1} 3 t∨2*a+2*b+2*d+(2*y+1)=σ)∧
   (I {2*a,2*b,2*c,2*y+1} 3 t∨2*a+2*b+2*c+(2*y+1)=σ)):
  False:=by
 have key: ∀y,y=y1∨y=y2→t%2=1∧t-(2*y+1)=2*a+2*d:=by
  intro y hyy
  obtain ⟨f1,f2,f3,f4⟩:=F y hyy
  have V: ∀u v w:ℤ,u<v→v<w→
    (I {2*u,2*v,2*w,2*y+1} 3 t∨2*u+2*v+2*w+(2*y+1)=σ)→
    t=2*u+2*v+2*w∨t=2*v+2*w+(2*y+1)∨
     t=2*u+2*w+(2*y+1)∨t=2*u+2*v+(2*y+1)∨
     2*u+2*v+2*w+(2*y+1)=σ:=by
   intro u v w huv hvw h
   rcases h with h| h
   ·have:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
   ·exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have g1:=V b c d hbc hcd f1
  have g2:=V a c d (by omega) hcd f2
  have g3:=V a b d hab (by omega) f3
  have g4:=V a b c hab hbc f4
  clear f1 f2 f3 f4 V F hy
  rcases Int.emod_two_eq_zero_or_one t with ht| ht
  ·exfalso
   rcases g1 with g1| g1| g1| g1| g1<;>rcases g2 with g2| g2| g2| g2| g2<;>omega
  ·refine ⟨ht, ?_⟩
   rcases g1 with g1| g1| g1| g1| g1<;>rcases g2 with g2| g2| g2| g2| g2<;>omega
 have k1:=key y1 (Or.inl rfl)
 have k2:=key y2 (Or.inr rfl)
 omega
lemma q8 {a1 a2 a3 b1 b2 b3 t σ:ℤ} (h12:a1≠a2) (h13:a1≠a3) (h23:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3)
  (F: ∀b,b=b1∨b=b2∨b=b3→
   I {2*a1,2*a2,2*a3,2*b+1} 3 t∨2*a1+2*a2+2*a3+(2*b+1)=σ)
  (G: ∀a,a=a1∨a=a2∨a=a3→
   I {2*b1+1,2*b2+1,2*b3+1,2*a} 3 t∨
    (2*b1+1)+(2*b2+1)+(2*b3+1)+2*a=σ):
  t=2*a1+2*a2+2*a3∨t=(2*b1+1)+(2*b2+1)+(2*b3+1):=by
 rcases Int.emod_two_eq_zero_or_one t with ht| ht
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
  (ht:2*t+1∈D) (hx:2*x∈C) (huv:u≠v) (hut:u≠t) (hvt:v≠t):
  ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ)⊆C∪D∧
   ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ).card=4∧
   L ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ):=
 ⟨insert_subset (mem_union_right _ hu) (insert_subset (mem_union_right _ hv)
   (insert_subset (mem_union_right _ ht) (singleton_subset_iff.2 (mem_union_left _ hx)))),
  zf (zj huv) (zj hut) (zr x u) (zj hvt)
   (zr x v) (zr x t),
  xj huv hut hvt⟩
lemma vu {u v t x:ℤ} (huv:u≠v) (hut:u≠t) (hvt:v≠t):
  ({2*u+1,2*v+1,2*t+1,2*x}:Finset ℤ).sum id=
   (2*u+1)+(2*v+1)+(2*t+1)+2*x:=
 xM (zj huv) (zj hut) (zr x u) (zj hvt) (zr x v)
  (zr x t)
theorem ku {A Q:Finset ℤ} (fA:Free 5 A) (h6:6≤A.card)
  (hQ: ∀w∈Q,∃s,∀H⊆A,H.card=4→L H→I H 3 w∨H.sum id=s):
  Q.card≤2∧(A.card=7→Q.card=0):=by
 obtain ⟨C,D,r,q,hq,eC,oD,hCne,hDne,hle,hcard,hACD,hfree⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=hfree 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have hq0:q≠0:=hq.ne'
 have hdCD:Disjoint C D:=disjoint_left.mpr fun x hx hx'=>by
  have:=eC x hx;have:=oD x hx';omega
 have hCDc:(C∪D).card=A.card:=by rw [card_union_of_disjoint hdCD];omega
 obtain ⟨H1,hH1,H2,hH2,hH1c,hH2c,hH1a,hH2a,hne⟩:=
  zy (by omega:5≤(C∪D).card)
 have hnorm: ∀w∈Q,∃t σ:ℤ,w=3*r+q*t∧
   ∀H⊆C∪D,H.card=4→L H→I H 3 t∨H.sum id=σ:=by
  intro w hw
  obtain ⟨s,hs⟩:=hQ w hw
  have img: ∀H⊆C∪D,H.card=4→L H→
    (∃t',w=3*r+q*t'∧I H 3 t')∨4*r+q*H.sum id=s:=by
   intro H hH hHc hHa
   have hHA:H.image (zX r q)⊆A:=by rw [hACD];exact image_subset_image hH
   rcases hs _ hHA (by rw [z4 hq0,hHc]) ((zd hq0).mpr hHa) with
    h| h
   ·left
    obtain ⟨t',ht',hf⟩:=(z9 hq0).mp h
    exact ⟨t',by linarith,hf⟩
   ·right
    rw [zk hq0,hHc] at h
    push_cast at h
    linarith
  obtain ⟨t,ht⟩: ∃t,w=3*r+q*t:=by
   rcases img H1 hH1 hH1c hH1a with ⟨t',ht',-⟩| h1
   ·exact ⟨t',ht'⟩
   rcases img H2 hH2 hH2c hH2a with ⟨t',ht',-⟩| h2
   ·exact ⟨t',ht'⟩
   exact absurd (mul_left_cancel₀ hq0 (by linarith)) hne
  by_cases hd:q∣(s-4*r)
  ·obtain ⟨σ,hσ⟩:=hd
   refine ⟨t,σ,ht,fun H hH hHc hHa=> ?_⟩
   rcases img H hH hHc hHa with ⟨t',ht',hf⟩| h
   ·left
    have:t'=t:=mul_left_cancel₀ hq0 (by linarith)
    rwa [this] at hf
   ·right
    exact mul_left_cancel₀ hq0 (by linarith)
  ·refine ⟨t,0,ht,fun H hH hHc hHa=> ?_⟩
   rcases img H hH hHc hHa with ⟨t',ht',hf⟩| h
   ·left
    have:t'=t:=mul_left_cancel₀ hq0 (by linarith)
    rwa [this] at hf
   ·exact absurd ⟨H.sum id,by linarith⟩ hd
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·
  obtain ⟨a,b,c,d,hab,hbc,hcd,hC⟩:=zI eC h4
  have hac:=hab.trans hbc
  have hbd:=hbc.trans hcd
  have had:=hab.trans hbd
  have hrel:a+d=b+c:=by
   by_contra hne'
   exact fC C (subset_refl _) h4 (hC▸(zw (zP hab) (zP hbc)
    (zP hcd)).mpr fun e↦hne' (by linarith only [e]))
  obtain ⟨y1,y2,hy,hy1,hy2⟩:=yC oD (by omega)
  have ma:2*a∈C:=hC▸mem_insert_self _ _
  have mb:2*b∈C:=hC▸mem_insert_of_mem (mem_insert_self _ _)
  have mc:2*c∈C:=hC▸mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have md:2*d∈C:=
   hC▸mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have empty:Q= ∅ :=by
   rw [eq_empty_iff_forall_notMem]
   intro w hw
   obtain ⟨t,σ,-,hall⟩:=hnorm w hw
   refine qw (t:=t) (σ:=σ) hab hbc hcd hrel hy (fun y hyy=> ?_)
   have hyD:2*y+1∈D:=by rcases hyy with rfl| rfl<;>assumption
   obtain ⟨s1,c1,a1⟩:=zO mb mc md hyD hbc.ne hbd.ne hcd.ne
   obtain ⟨s2,c2,a2⟩:=zO ma mc md hyD hac.ne had.ne hcd.ne
   obtain ⟨s3,c3,a3⟩:=zO ma mb md hyD hab.ne had.ne hbd.ne
   obtain ⟨s4,c4,a4⟩:=zO ma mb mc hyD hab.ne hac.ne hbc.ne
   rw [←x7 hbc.ne hbd.ne hcd.ne,←x7 hac.ne had.ne hcd.ne,
    ←x7 hab.ne had.ne hbd.ne,←x7 hab.ne hac.ne hbc.ne]
   exact ⟨hall _ s1 c1 a1,hall _ s2 c2 a2,hall _ s3 c3 a3,hall _ s4 c4 a4⟩
  rw [empty,card_empty]
  exact ⟨by omega,fun _=>rfl⟩
 ·
  have hD3:D.card=3:=by omega
  obtain ⟨a1,a2,a3,h12,h23,hC⟩:=zM eC h3
  obtain ⟨b1,b2,b3,g12,g23,hD⟩:=ym oD hD3
  have h13:=h12.trans h23
  have g13:=g12.trans g23
  have mC: ∀a,a=a1∨a=a2∨a=a3→2*a∈C:=by
   rintro a (rfl| rfl| rfl)<;>rw [hC]
   ·exact mem_insert_self _ _
   ·exact mem_insert_of_mem (mem_insert_self _ _)
   ·exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have mD: ∀b,b=b1∨b=b2∨b=b3→2*b+1∈D:=by
   rintro b (rfl| rfl| rfl)<;>rw [hD]
   ·exact mem_insert_self _ _
   ·exact mem_insert_of_mem (mem_insert_self _ _)
   ·exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hsub:Q⊆{3*r+q*(2*a1+2*a2+2*a3),
    3*r+q*((2*b1+1)+(2*b2+1)+(2*b3+1))}:=by
   intro w hw
   obtain ⟨t,σ,ht,hall⟩:=hnorm w hw
   have key:=q8 (t:=t) (σ:=σ) h12.ne h13.ne h23.ne g12.ne g13.ne g23.ne
    (fun b hb↦by
     obtain ⟨s,c,f⟩:=zO (mC _ (.inl rfl)) (mC _ (.inr (.inl rfl)))
      (mC _ (.inr (.inr rfl))) (mD b hb) h12.ne h13.ne h23.ne
     rw [←x7 h12.ne h13.ne h23.ne]
     exact hall _ s c f)
    (fun a ha↦by
     obtain ⟨s,c,f⟩:=vt (mD _ (.inl rfl)) (mD _ (.inr (.inl rfl)))
      (mD _ (.inr (.inr rfl))) (mC a ha) g12.ne g13.ne g23.ne
     rw [←vu g12.ne g13.ne g23.ne]
     exact hall _ s c f)
   simp only [mem_insert,mem_singleton]
   rcases key with h| h
   ·left;rw [ht,h]
   ·right;rw [ht,h]
  refine ⟨(card_le_card hsub).trans (card_le_two),fun h7=>by omega⟩
lemma xw (a b c d:Finset ℤ):
  ({a,b,c,d}:Finset (Finset ℤ)).card≤4:=by
 have:({a,b,c,d}:Finset (Finset ℤ))=[a,b,c,d].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
lemma wn {T D Se So:Finset ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Se)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈So) (hSo:So.card≤7):
  (Se.card≤3→4≤D.card→T.card≤4)∧(Se.card≤3→3≤D.card→T.card≤6)∧
  (Se.card≤1→2≤D.card→T.card≤6)∧(Se.card≤1→3≤D.card→T.card≤5):=by
 have hT:(T.filter (fun t=>t%2=0)).card+(T.filter (fun t=> ¬t%2=0)).card=
   T.card:=card_filter_add_card_filter_not _
 have hD:(D.filter (fun t=>t%2=0)).card+(D.filter (fun t=> ¬t%2=0)).card=
   D.card:=card_filter_add_card_filter_not _
 have k1:(D.filter (fun t=>t%2=0)).Nonempty→
   (T.filter (fun t=>t%2=0)).card+(D.filter (fun t=>t%2=0)).card≤Se.card+1∨
   (T.filter (fun t=>t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact he t ht1 d hd1 (by omega))
 have k2:(D.filter (fun t=> ¬t%2=0)).Nonempty→
   (T.filter (fun t=>t%2=0)).card+(D.filter (fun t=> ¬t%2=0)).card≤
    So.card+1∨(T.filter (fun t=>t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact ho t ht1 d hd1 (by omega))
 have k3:(D.filter (fun t=>t%2=0)).Nonempty→
   (T.filter (fun t=> ¬t%2=0)).card+(D.filter (fun t=>t%2=0)).card≤
    So.card+1∨(T.filter (fun t=> ¬t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact ho t ht1 d hd1 (by omega))
 have k4:(D.filter (fun t=> ¬t%2=0)).Nonempty→
   (T.filter (fun t=> ¬t%2=0)).card+(D.filter (fun t=> ¬t%2=0)).card≤
    Se.card+1∨(T.filter (fun t=> ¬t%2=0)).card=0:=fun hne=>
  y6 hne (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact he t ht1 d hd1 (by omega))
 generalize (T.filter (fun t=>t%2=0)).card=te at hT k1 k2
 generalize (T.filter (fun t=> ¬t%2=0)).card=tod at hT k3 k4
 rcases (D.filter (fun t=>t%2=0)).eq_empty_or_nonempty with z1| p1<;>
  rcases (D.filter (fun t=> ¬t%2=0)).eq_empty_or_nonempty with z2| p2
 ·simp only [z1,z2,card_empty] at hD
  exact ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
 ·have a2:=k2 p2
  have a4:=k4 p2
  simp only [z1,card_empty] at hD
  exact ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
 ·have a1:=k1 p1
  have a3:=k3 p1
  simp only [z2,card_empty] at hD
  exact ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
 ·have a1:=k1 p1
  have a2:=k2 p2
  have a3:=k3 p1
  have a4:=k4 p2
  have q1:=card_pos.mpr p1
  have q2:=card_pos.mpr p2
  exact ⟨fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega⟩
lemma qn {P:Finset ℤ→Prop} {r2 q2 w b:ℤ} (hq2:0<q2) (hq2e:q2%2=0)
  (hr2:r2%2=0) (hb:b%2=1)
  {H1 H2:Finset ℤ} (hP1:P H1) (hP2:P H2) (hne:H1.sum id≠H2.sum id)
  (hcond: ∀H,P H→
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z'):
  q2∣(w+b+2*r2)∧ ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H,P H→I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=by
 have hq0:q2≠0:=hq2.ne'
 by_cases hP:q2∣(w+b+2*r2)
 ·refine ⟨hP, ?_⟩
  obtain ⟨z,hz⟩:=hP
  have hzq:(w+b+2*r2)/q2=z:=by rw [hz];exact Int.mul_ediv_cancel_left z hq0
  rw [hzq]
  have R2: ∀H,(∃z',w+b= -2*r2+q2*z'∧I H (-2) z')→I H (-2) z:=by
   rintro H ⟨z',hz',hf⟩
   have:z'=z:=mul_left_cancel₀ hq0 (by linarith)
   rwa [this] at hf
  by_cases hQ:q2∣(w-b+4*r2)
  ·obtain ⟨y,hy⟩:=hQ
   refine ⟨-y, ?_,fun H hH=> ?_⟩
   ·have h1:q2*(z-y)=2*b-2*r2:=by linarith
    by_contra hpar
    obtain ⟨k,hk⟩: ∃k,z-y=2*k:=⟨(z-y)/2,by omega⟩
    obtain ⟨m,hm⟩: ∃m,q2=2*m:=⟨q2/2,by omega⟩
    rw [hk,hm] at h1
    have h2:b-r2=2*(m*k):=by linarith
    have h3:(b-r2)%2=0:=by rw [h2];exact Int.mul_emod_right 2 (m*k)
    omega
   ·rcases hcond H hH with h| h
    ·right
     apply mul_left_cancel₀ hq0
     linarith
    ·left;exact R2 H h
  ·refine ⟨z+1,by omega,fun H hH=> ?_⟩
   rcases hcond H hH with h| h
   ·exact absurd ⟨-(H.sum id),by linarith⟩ hQ
   ·left;exact R2 H h
 ·exfalso
  have R1: ∀H,P H→w-b= -(4*r2+q2*H.sum id):=by
   intro H hH
   rcases hcond H hH with h| ⟨z',hz',-⟩
   ·exact h
   ·exact absurd ⟨z',by linarith⟩ hP
  have e1:=R1 H1 hP1
  have e2:=R1 H2 hP2
  exact hne (mul_left_cancel₀ hq0 (by linarith))
lemma wT {u v p q r:ℤ} (h:u≠v):2*u+p+q+r≠2*v+p+q+r:=
 fun e↦h (by omega)
lemma ke {C D:Finset ℤ} (eC: ∀z∈C,z%2=0) (oD: ∀z∈D,z%2=1)
  (fC:Free 4 C) (hle:D.card≤C.card) (h5:5≤C.card+D.card) (cC:C.card≤4):
  ∃(Se So:Finset ℤ) (F:Finset (Finset ℤ)),(4≤C.card→Se.card≤1)∧Se.card≤3∧
   So.card≤7∧F.card≤4∧(∀H∈F,H⊆C∪D∧H.card=4∧L H)∧
   (∃H1∈F,∃H2∈F,H1.sum id≠H2.sum id)∧
   ∀z s:ℤ,(z+s)%2=1→(∀H∈F,I H (-2) z∨H.sum id=s)→
    (z%2=0→z∈Se)∧(z%2=1→z∈So):=by
 rcases (show C.card=4∨C.card=3 by omega) with h4| h3
 ·obtain ⟨a,b,c,d,hab,hbc,hcd,hC⟩:=zI eC h4
  have hac:=hab.trans hbc
  have hbd:=hbc.trans hcd
  have had:=hab.trans hbd
  have hrel:a+d=b+c:=by
   by_contra hne
   exact fC C (subset_refl _) h4 (hC▸(zw (zP hab) (zP hbc)
    (zP hcd)).mpr fun e↦hne (by linarith only [e]))
  obtain ⟨y0,hy0⟩:=card_pos.mp (show 0<D.card by omega)
  obtain ⟨y,rfl⟩: ∃y,y0=2*y+1:=⟨y0/2,by have:=oD y0 hy0;omega⟩
  have ma:2*a∈C:=by rw [hC];exact mem_insert_self _ _
  have mb:2*b∈C:=by rw [hC];exact mem_insert_of_mem (mem_insert_self _ _)
  have mc:2*c∈C:=by
   rw [hC];exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have md:2*d∈C:=by
   rw [hC]
   exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨{-(2*a+2*d)},{-(2*a+(2*y+1)),-(2*b+(2*y+1)),
   -(2*c+(2*y+1)),2*a-2*b-2*c-(2*y+1),2*b-2*a-2*c-(2*y+1),
   2*c-2*a-2*b-(2*y+1),(2*y+1)-2*a-2*b-2*c},
   {{2*b,2*c,2*d,2*y+1},{2*a,2*c,2*d,2*y+1},
    {2*a,2*b,2*d,2*y+1},{2*a,2*b,2*c,2*y+1}},
   fun _↦(card_singleton _).le,(card_singleton _).trans_le (by norm_num),
   zs _ _ _ _ _ _ _,xw _ _ _ _, ?_,
   ⟨{2*b,2*c,2*d,2*y+1},mem_insert_self _ _,{2*a,2*c,2*d,2*y+1},
    mem_insert_of_mem (mem_insert_self _ _),by
    rw [x7 hbc.ne hbd.ne hcd.ne,x7 hac.ne had.ne hcd.ne];exact wT hab.ne'⟩,
   ?_⟩
  ·intro H hH
   simp only [mem_insert,mem_singleton] at hH
   rcases hH with rfl| rfl| rfl| rfl
   ·exact zO mb mc md hy0 hbc.ne hbd.ne hcd.ne
   ·exact zO ma mc md hy0 hac.ne had.ne hcd.ne
   ·exact zO ma mb md hy0 hab.ne had.ne hbd.ne
   ·exact zO ma mb mc hy0 hab.ne hac.ne hbc.ne
  intro z s hzs hH
  have V1:=yN hbc.ne hbd.ne hcd.ne hzs (hH _ (mem_insert_self _ _))
  have V2:=yN hac.ne had.ne hcd.ne hzs (hH _ (mem_insert_of_mem (mem_insert_self _ _)))
  have V3:=yN hab.ne had.ne hbd.ne hzs
   (hH _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
  have V4:=yN hab.ne hac.ne hbc.ne hzs
   (hH _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
  exact ⟨fun hz↦mem_singleton.2
   (xL hab hbc hcd hrel (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)),V4.2⟩
 ·obtain ⟨a1,a2,a3,h12,h23,hC⟩:=zM eC h3
  obtain ⟨y1,y2,hy,hy1,hy2⟩:=yC oD (by omega)
  have h13:=h12.trans h23
  have m1:2*a1∈C:=by rw [hC];exact mem_insert_self _ _
  have m2:2*a2∈C:=by rw [hC];exact mem_insert_of_mem (mem_insert_self _ _)
  have m3:2*a3∈C:=by
   rw [hC];exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨{-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)},
   {-(2*a1+(2*y1+1)),-(2*a2+(2*y1+1)),-(2*a3+(2*y1+1)),
    2*a1-2*a2-2*a3-(2*y1+1),2*a2-2*a1-2*a3-(2*y1+1),
    2*a3-2*a1-2*a2-(2*y1+1),(2*y1+1)-2*a1-2*a2-2*a3},
   {{2*a1,2*a2,2*a3,2*y1+1},{2*a1,2*a2,2*a3,2*y2+1}},
   fun h↦absurd h (by rw [h3];norm_num),zG _ _ _,zs _ _ _ _ _ _ _,
   (card_insert_le _ _).trans (by simp), ?_,
   ⟨{2*a1,2*a2,2*a3,2*y1+1},mem_insert_self _ _,
    {2*a1,2*a2,2*a3,2*y2+1},mem_insert_of_mem (mem_singleton_self _),by
    rw [x7 h12.ne h13.ne h23.ne,x7 h12.ne h13.ne h23.ne];exact xF hy⟩, ?_⟩
  ·intro H hH
   simp only [mem_insert,mem_singleton] at hH
   rcases hH with rfl| rfl
   ·exact zO m1 m2 m3 hy1 h12.ne h13.ne h23.ne
   ·exact zO m1 m2 m3 hy2 h12.ne h13.ne h23.ne
  intro z s hzs hH
  have V1:=yN h12.ne h13.ne h23.ne hzs (hH _ (mem_insert_self _ _))
  have V2:=yN h12.ne h13.ne h23.ne hzs (hH _ (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨fun hz↦ ?_,V1.2⟩
  simp only [mem_insert,mem_singleton]
  rcases V1.1 hz with h1| h1
  ·exact h1
  ·rcases V2.1 hz with h2| h2
   ·exact h2
   ·exact absurd (h1.trans h2.symm) (xF hy)
theorem k9 {A B:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (hA5:5≤A.card)
  (oB: ∀x∈B,x%2=1) (hB2:2≤B.card) (h9:9≤A.card+B.card):
  ∃F:Finset (Finset ℤ),F.card≤4∧(∀H∈F,H⊆A∧H.card=4∧L H)∧
   ∀Q:Finset ℤ,(∀w∈Q,∀H∈F,∀b∈B,w-b= -H.sum id∨I H (-2) (w+b))→
    Q.card≤6∧(4≤B.card→Q.card≤4)∧(7≤A.card→3≤B.card→Q.card≤5):=by
 obtain ⟨C,D,r2,q2,hq2,eC,oD,hCne,hDne,hle,hcard,hACD,hfree⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=hfree 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have hq0:q2≠0:=hq2.ne'
 obtain ⟨c0,hc0⟩:=hCne
 obtain ⟨d0,hd0⟩:=hDne
 have hc0A:zX r2 q2 c0∈A:=by
  rw [hACD];exact mem_image_of_mem (zX r2 q2) (mem_union_left _ hc0)
 have hd0A:zX r2 q2 d0∈A:=by
  rw [hACD];exact mem_image_of_mem (zX r2 q2) (mem_union_right _ hd0)
 obtain ⟨k,hk⟩: ∃k,c0=2*k:=⟨c0/2,by have:=eC c0 hc0;omega⟩
 obtain ⟨j,hj⟩: ∃j,d0=2*j+1:=⟨d0/2,by have:=oD d0 hd0;omega⟩
 have e1:=eA _ hc0A
 have e2:=eA _ hd0A
 simp only [zX] at e1 e2
 rw [hk,show q2*(2*k)=2*(q2*k) by ring] at e1
 rw [hj,show q2*(2*j+1)=q2+2*(q2*j) by ring] at e2
 have hr2:r2%2=0:=by omega
 have hq2e:q2%2=0:=by omega
 obtain ⟨Se,So,F,hSe4,hSe3,hSo,hFc,hF,⟨H1,hH1,H2,hH2,hne⟩,hz⟩:=
  ke eC oD fC hle (by omega) cC
 refine ⟨F.image (fun H=>H.image (zX r2 q2)),card_image_le.trans hFc, ?_, ?_⟩
 ·intro H' hH'
  obtain ⟨H,hH,rfl⟩:=mem_image.mp hH'
  obtain ⟨hHs,hHc,hHa⟩:=hF H hH
  exact ⟨by rw [hACD];exact image_subset_image hHs,by rw [z4 hq0,hHc],
   (zd hq0).mpr hHa⟩
 intro Q hQ
 have hcond: ∀w∈Q,∀b∈B,∀H∈F,
   w-b= -(4*r2+q2*H.sum id)∨ ∃z',w+b= -2*r2+q2*z'∧I H (-2) z':=by
  intro w hw b hb H hH
  have hHc:=(hF H hH).2.1
  rcases hQ w hw _ (mem_image_of_mem _ hH) b hb with h| h
  ·left
   rw [zk hq0,hHc] at h
   push_cast at h
   linarith
  ·right
   obtain ⟨z',hz',hf⟩:=(z9 hq0).mp h
   exact ⟨z',by linarith,hf⟩
 have hpt: ∀w∈Q,∀b∈B,q2∣(w+b+2*r2)∧
   ∃s,((w+b+2*r2)/q2+s)%2=1∧
   ∀H∈F,I H (-2) ((w+b+2*r2)/q2)∨H.sum id=s:=
  fun w hw b hb=>qn (P:=fun H=>H∈F) hq2 hq2e hr2 (oB b hb) hH1 hH2 hne
   (fun H hH=>hcond w hw b hb H hH)
 rcases Q.eq_empty_or_nonempty with hQe| ⟨w0,hw0⟩
 ·rw [hQe,card_empty];exact ⟨by omega,fun _=>by omega,fun _ _=>by omega⟩
 obtain ⟨b1,hb1⟩:=card_pos.mp (show 0<B.card by omega)
 have hdvd: ∀b∈B,q2∣(b-b1):=by
  intro b hb
  have:=dvd_sub (hpt w0 hw0 b hb).1 (hpt w0 hw0 b1 hb1).1
  rwa [show w0+b+2*r2-(w0+b1+2*r2)=b-b1 by ring] at this
 have hdiv: ∀x:ℤ,q2∣x→q2*(x/q2)=x:=fun x hx=>Int.mul_ediv_cancel' hx
 have hTc:(Q.image (fun w=>(w+b1+2*r2)/q2)).card=Q.card:=by
  refine card_image_of_injOn (fun w hw w' hw' he=> ?_)
  have h1:=hdiv _ (hpt w hw b1 hb1).1
  have h2:=hdiv _ (hpt w' hw' b1 hb1).1
  rw [he] at h1
  linarith
 have hDc:(B.image (fun b=>(b-b1)/q2)).card=B.card:=by
  refine card_image_of_injOn (fun b hb b' hb' he=> ?_)
  have h1:=hdiv _ (hdvd b hb)
  have h2:=hdiv _ (hdvd b' hb')
  rw [he] at h1
  linarith
 have hsum: ∀w∈Q,∀b∈B,
   (w+b1+2*r2)/q2+(b-b1)/q2=(w+b+2*r2)/q2:=by
  intro w hw b hb
  have h1:=hdiv _ (hpt w hw b1 hb1).1
  have h2:=hdiv _ (hdvd b hb)
  have h3:=hdiv _ (hpt w hw b hb).1
  apply mul_left_cancel₀ hq0
  rw [mul_add]
  linarith
 have he: ∀t∈Q.image (fun w=>(w+b1+2*r2)/q2),∀d∈B.image (fun b=>(b-b1)/q2),
   (t+d)%2=0→t+d∈Se:=by
  intro t ht d hd hpar
  obtain ⟨w,hw,rfl⟩:=mem_image.mp ht
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
  rw [hsum w hw b hb] at hpar⊢
  obtain ⟨-,s,hs,hH⟩:=hpt w hw b hb
  exact (hz _ s hs hH).1 hpar
 have ho: ∀t∈Q.image (fun w=>(w+b1+2*r2)/q2),∀d∈B.image (fun b=>(b-b1)/q2),
   (t+d)%2=1→t+d∈So:=by
  intro t ht d hd hpar
  obtain ⟨w,hw,rfl⟩:=mem_image.mp ht
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
  rw [hsum w hw b hb] at hpar⊢
  obtain ⟨-,s,hs,hH⟩:=hpt w hw b hb
  exact (hz _ s hs hH).2 hpar
 obtain ⟨k4,k3,k2,k5⟩:=wn he ho hSo
 rw [hTc,hDc] at k4 k3 k2 k5
 refine ⟨?_,fun h4=>k4 hSe3 h4,fun h7 h3=>k5 (hSe4 (by omega)) h3⟩
 rcases (show 4≤B.card∨B.card=3∨B.card=2 by omega) with h| h| h
 ·have:=k4 hSe3 h;omega
 ·exact k3 hSe3 (by omega)
 ·exact k2 (hSe4 (by omega)) (by omega)
theorem vS {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (hA6:6≤A.card)
  (oB: ∀x∈B,x%2=1) (hB3:3≤B.card) (hB4:B.card≤4)
  (hBna:B.card=4→ ¬L B) (h10:10≤A.card+B.card) {c:ℤ} (hc:c%2=1)
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   w-b= -H.sum id∨I H (-2) (w+b)∨w-c=H.sum id):
  (A.card=6→Q.card≤9)∧(A.card=7→Q.card+B.card≤12):=by
 have cA:=z8 fA
 obtain ⟨F,hFc,hF,hb⟩:=k9 eA fA (by omega) oB (by omega) (by omega)
 have hS:(F.image (fun H=>H.sum id)).card≤4:=card_image_le.trans hFc
 have hsplit:(Q.filter (fun w=>w-c∈F.image (fun H=>H.sum id))).card+
   (Q.filter (fun w=> ¬(w-c∈F.image (fun H=>H.sum id)))).card=Q.card:=
  card_filter_add_card_filter_not _
 have hQx:(Q.filter (fun w=>w-c∈F.image (fun H=>H.sum id))).card≤4:=by
  have hsub:(Q.filter (fun w=>w-c∈F.image (fun H=>H.sum id))).image (fun w=>w-c)⊆
    F.image (fun H=>H.sum id):=by
   intro v hv
   obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
   exact (mem_filter.mp hw).2
  have:=card_le_card hsub
  rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy)] at this
  omega
 have hQ0:=hb (Q.filter (fun w=> ¬(w-c∈F.image (fun H=>H.sum id)))) (by
  intro w hw H hH bb hbb
  obtain ⟨hwQ,hwn⟩:=mem_filter.mp hw
  obtain ⟨hHs,hHc,hHa⟩:=hF H hH
  rcases hQ w hwQ H hHs hHc hHa bb hbb with h| h| h
  ·exact Or.inl h
  ·exact Or.inr h
  ·exact absurd (mem_image.mpr ⟨H,hH,h.symm⟩) hwn)
 obtain ⟨q6,q4,q5⟩:=hQ0
 refine ⟨fun h6=> ?_,fun h7=> ?_⟩
 ·have:=q4 (by omega);omega
 ·rcases (show B.card=4∨B.card=3 by omega) with h| h
  ·have:=q4 (by omega);omega
  ·have:=q5 (by omega) (by omega);omega
lemma vj {a b c d y1 y2 t:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2) (E1 E2 E3 E4:ℤ→Prop)
  (h12: ∀y,¬(E1 y∧E2 y)) (h13: ∀y,¬(E1 y∧E3 y)) (h14: ∀y,¬(E1 y∧E4 y))
  (h23: ∀y,¬(E2 y∧E3 y)) (h24: ∀y,¬(E2 y∧E4 y)) (h34: ∀y,¬(E3 y∧E4 y))
  (F: ∀y,y=y1∨y=y2→
   (I {2*b,2*c,2*d,2*y+1} 3 t∨E1 y)∧
   (I {2*a,2*c,2*d,2*y+1} 3 t∨E2 y)∧
   (I {2*a,2*b,2*d,2*y+1} 3 t∨E3 y)∧
   (I {2*a,2*b,2*c,2*y+1} 3 t∨E4 y)):False:=by
 have V: ∀u v w y:ℤ,u<v→v<w→I {2*u,2*v,2*w,2*y+1} 3 t→
   t=2*u+2*v+2*w∨t=2*v+2*w+(2*y+1)∨
    t=2*u+2*w+(2*y+1)∨t=2*u+2*v+(2*y+1):=by
  intro u v w y huv hvw h
  have:=zi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  omega
 have key: ∀y,y=y1∨y=y2→t%2=1∧t-(2*y+1)=2*a+2*d:=by
  intro y hyy
  obtain ⟨f1,f2,f3,f4⟩:=F y hyy
  have three:(I {2*b,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*c,2*d,2*y+1} 3 t∧I {2*a,2*b,2*d,2*y+1} 3 t)∨
    (I {2*b,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*c,2*d,2*y+1} 3 t∧I {2*a,2*b,2*c,2*y+1} 3 t)∨
    (I {2*b,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*b,2*d,2*y+1} 3 t∧I {2*a,2*b,2*c,2*y+1} 3 t)∨
    (I {2*a,2*c,2*d,2*y+1} 3 t∧
     I {2*a,2*b,2*d,2*y+1} 3 t∧I {2*a,2*b,2*c,2*y+1} 3 t):=by
   have k12:=h12 y
   have k13:=h13 y
   have k14:=h14 y
   have k23:=h23 y
   have k24:=h24 y
   have k34:=h34 y
   by_cases g1:E1 y
   ·exact Or.inr (Or.inr (Or.inr ⟨f2.resolve_right (fun e=>k12 ⟨g1,e⟩),
     f3.resolve_right (fun e=>k13 ⟨g1,e⟩),f4.resolve_right (fun e=>k14 ⟨g1,e⟩)⟩))
   have f1':=f1.resolve_right g1
   by_cases g2:E2 y
   ·exact Or.inr (Or.inr (Or.inl ⟨f1',f3.resolve_right (fun e=>k23 ⟨g2,e⟩),
     f4.resolve_right (fun e=>k24 ⟨g2,e⟩)⟩))
   have f2':=f2.resolve_right g2
   by_cases g3:E3 y
   ·exact Or.inr (Or.inl ⟨f1',f2',f4.resolve_right (fun e=>k34 ⟨g3,e⟩)⟩)
   exact Or.inl ⟨f1',f2',f3.resolve_right g3⟩
  rcases three with ⟨g1,g2,g3⟩| ⟨g1,g2,g3⟩| ⟨g1,g2,g3⟩| ⟨g1,g2,g3⟩
  ·have v1:=V b c d y hbc hcd g1
   have v2:=V a c d y (by omega) hcd g2
   have v3:=V a b d y hab (by omega) g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
  ·have v1:=V b c d y hbc hcd g1
   have v2:=V a c d y (by omega) hcd g2
   have v3:=V a b c y hab hbc g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
  ·have v1:=V b c d y hbc hcd g1
   have v2:=V a b d y hab (by omega) g2
   have v3:=V a b c y hab hbc g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
  ·have v1:=V a c d y (by omega) hcd g1
   have v2:=V a b d y hab (by omega) g2
   have v3:=V a b c y hab hbc g3
   clear g1 g2 g3 f1 f2 f3 f4 F
   constructor<;>omega
 have k1:=key y1 (Or.inl rfl)
 have k2:=key y2 (Or.inr rfl)
 omega
lemma qf {u v x z Y t1 t2 t3:ℤ} (huv:u≠v) (hux:u≠x) (hvx:v≠x) (huz:u≠z)
  (hvz:v≠z) (hxz:x≠z) (hu:u%2=0) (hv:v%2=0) (hx:x%2=0)
  (hz:z%2=0) (hY:Y%2=1) (d12:t1≠t2) (d13:t1≠t3) (d23:t2≠t3)
  (A1:I {u,v,x,Y} 3 t1) (A2:I {u,v,x,Y} 3 t2) (A3:I {u,v,x,Y} 3 t3)
  (B1:I {u,v,z,Y} 3 t1) (B2:I {u,v,z,Y} 3 t2) (B3:I {u,v,z,Y} 3 t3):
  False:=by
 have C: ∀t:ℤ,I {u,v,x,Y} 3 t→I {u,v,z,Y} 3 t→
   t=u+v+Y∨t=u+x+Y∧u+x=v+z∨t=v+x+Y∧v+x=u+z:=by
  intro t ha hb
  have e2:=zi huv huz (by omega) hvz (by omega) (by omega) hb
  rcases zi huv hux (by omega) hvx (by omega) (by omega) ha with h| h| h| h<;>
   rcases e2 with k| k| k| k
  all_goals first
   |exact .inl h| exact .inl k| exact absurd (by linarith) hxz
   |exact .inr (.inl ⟨h,by linarith⟩)| exact .inr (.inr ⟨h,by linarith⟩)| (exfalso;omega)
 have c1:=C t1 A1 B1
 have c2:=C t2 A2 B2
 have c3:=C t3 A3 B3
 clear huv hux hvx huz hvz hu hv hx hz hY
 omega
lemma wc (x:ℤ):2*x%2=0:=by omega
lemma qY (y:ℤ):(2*y+1)%2=1:=by omega
lemma yb {p q r Y σ v:ℤ} (h:I {p,q,r,Y} σ v):I {q,r,p,Y} σ v:=by
 rwa [insert_comm p q,insert_comm p r] at h
lemma ya {p q r Y σ v:ℤ} (h:I {p,q,r,Y} σ v):I {p,r,q,Y} σ v:=by
 rwa [insert_comm q r] at h
lemma xe {u v x z y t1 t2 t3:ℤ} (huv:u≠v) (hux:u≠x) (hvx:v≠x) (huz:u≠z)
  (hvz:v≠z) (hxz:x≠z) (d12:t1≠t2) (d13:t1≠t3) (d23:t2≠t3)
  (A1:I {2*u,2*v,2*x,2*y+1} 3 t1) (A2:I {2*u,2*v,2*x,2*y+1} 3 t2)
  (A3:I {2*u,2*v,2*x,2*y+1} 3 t3) (B1:I {2*u,2*v,2*z,2*y+1} 3 t1)
  (B2:I {2*u,2*v,2*z,2*y+1} 3 t2) (B3:I {2*u,2*v,2*z,2*y+1} 3 t3):
  False:=
 qf (ze huv) (ze hux) (ze hvx) (ze huz) (ze hvz)
  (ze hxz) (wc u) (wc v) (wc x) (wc z) (qY y) d12 d13 d23
  A1 A2 A3 B1 B2 B3
theorem kM {A B Q:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A) (hA7:A.card=7)
  (oB: ∀x∈B,x%2=1) (hB3:B.card=3) {c:ℤ}
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   I H 3 (-w)∨I H 3 (w-c-b)):Q.card=0:=by
 obtain ⟨C,D,r,q,hq,eC,oD,hCne,hDne,hle,hcard,hACD,hfree⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fD⟩:=hfree 4 fA
 have cC:=zg fC
 have cD:=zg fD
 have hq0:q≠0:=hq.ne'
 have hdCD:Disjoint C D:=disjoint_left.mpr fun x hx hx'=>by
  have:=eC x hx;have:=oD x hx';omega
 have hCDc:(C∪D).card=A.card:=by rw [card_union_of_disjoint hdCD];omega
 have fCD:Free 5 (C∪D):=(yi hq0).mp (hACD▸fA)
 have h4:C.card=4:=by omega
 obtain ⟨a,b,cc,d,hab,hbc,hcd,hC⟩:=zI eC h4
 have hac:=hab.trans hbc
 have hbd:=hbc.trans hcd
 have had:=hab.trans hbd
 have hrel:a+d=b+cc:=by
  by_contra hne'
  exact fC C (subset_refl _) h4 (hC▸(zw (zP hab) (zP hbc)
   (zP hcd)).mpr fun e↦hne' (by linarith only [e]))
 obtain ⟨y1,y2,hy,hy1,hy2⟩:=yC oD (by omega)
 suffices hQe:Q= ∅ by rw [hQe,card_empty]
 rw [eq_empty_iff_forall_notMem]
 intro w hw
 have img: ∀H⊆C∪D,H.card=4→L H→ ∀bb∈B,
   (∃t,-w=3*r+q*t∧I H 3 t)∨(∃t,w-c-bb=3*r+q*t∧I H 3 t):=by
  intro H hH hHc hHa bb hbb
  have hHA:H.image (zX r q)⊆A:=by rw [hACD];exact image_subset_image hH
  rcases hQ w hw _ hHA (by rw [z4 hq0,hHc]) ((zd hq0).mpr hHa) bb hbb
   with h| h
  ·exact Or.inl ((z9 hq0).mp h)
  ·exact Or.inr ((z9 hq0).mp h)
 have ma:2*a∈C:=by rw [hC];exact mem_insert_self _ _
 have mb:2*b∈C:=by rw [hC];exact mem_insert_of_mem (mem_insert_self _ _)
 have mc:2*cc∈C:=by
  rw [hC];exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
 have md:2*d∈C:=by
  rw [hC]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
 obtain ⟨b0,hb0⟩:=card_pos.mp (show 0<B.card by omega)
 obtain ⟨S1,S1c,S1a⟩:=zO ma mb mc hy1 hab.ne hac.ne hbc.ne
 have ht: ∃t,-w=3*r+q*t:=by
  by_contra hn
  push Not at hn
  have opt2: ∀H⊆C∪D,H.card=4→L H→ ∃t,w-c-b0=3*r+q*t∧I H 3 t:=
   fun H hH hHc hHa=>(img H hH hHc hHa b0 hb0).resolve_left
    (fun ⟨t,ht,_⟩=>hn t ht)
  obtain ⟨t0,ht0,-⟩:=opt2 _ S1 S1c S1a
  refine K1 fCD (by omega) (v:=t0) (fun H hH hHc hHa=> ?_)
  obtain ⟨t1,ht1,hf⟩:=opt2 H hH hHc hHa
  have:t1=t0:=mul_left_cancel₀ hq0 (by linarith)
  rwa [this] at hf
 obtain ⟨t,ht⟩:=ht
 have hb': ∀bb∈B,∃t',w-c-bb=3*r+q*t':=by
  intro bb hbb
  by_contra hn
  push Not at hn
  refine K1 fCD (by omega) (v:=t) (fun H hH hHc hHa=> ?_)
  rcases img H hH hHc hHa bb hbb with ⟨t1,ht1,hf⟩| ⟨t1,ht1,-⟩
  ·have:t1=t:=mul_left_cancel₀ hq0 (by linarith)
   rwa [this] at hf
  ·exact absurd ht1 (hn t1)
 obtain ⟨bb1,hbb1,bb2,hbb2,bb3,hbb3,h12',h13',h23',-⟩: ∃x∈B,∃y∈B,∃z∈B,
   x≠y∧x≠z∧y≠z∧True:=by
  obtain ⟨x,y,z,hxy,hxz,hyz,hB⟩:=card_eq_three.mp hB3
  exact ⟨x,by rw [hB];simp,y,by rw [hB];simp,z,by rw [hB];simp,hxy,hxz,hyz,trivial⟩
 obtain ⟨s1,hs1⟩:=hb' bb1 hbb1
 obtain ⟨s2,hs2⟩:=hb' bb2 hbb2
 obtain ⟨s3,hs3⟩:=hb' bb3 hbb3
 have ds12:s1≠s2:=fun h=>h12' (by rw [h] at hs1;linarith)
 have ds13:s1≠s3:=fun h=>h13' (by rw [h] at hs1;linarith)
 have ds23:s2≠s3:=fun h=>h23' (by rw [h] at hs2;linarith)
 have per: ∀H⊆C∪D,H.card=4→L H→
   I H 3 t∨(I H 3 s1∧I H 3 s2∧I H 3 s3):=by
  intro H hH hHc hHa
  by_cases hf:I H 3 t
  ·exact Or.inl hf
  ·right
   have get: ∀bb∈B,∀s,w-c-bb=3*r+q*s→I H 3 s:=by
    intro bb hbb s hs
    rcases img H hH hHc hHa bb hbb with ⟨t1,ht1,hf1⟩| ⟨t1,ht1,hf1⟩
    ·have:t1=t:=mul_left_cancel₀ hq0 (by linarith)
     rw [this] at hf1;exact absurd hf1 hf
    ·have:t1=s:=mul_left_cancel₀ hq0 (by linarith)
     rwa [this] at hf1
   exact ⟨get bb1 hbb1 s1 hs1,get bb2 hbb2 s2 hs2,get bb3 hbb3 s3 hs3⟩
 refine vj (t:=t) hab hbc hcd hrel hy
  (fun y=>I {2*b,2*cc,2*d,2*y+1} 3 s1∧
   I {2*b,2*cc,2*d,2*y+1} 3 s2∧I {2*b,2*cc,2*d,2*y+1} 3 s3)
  (fun y=>I {2*a,2*cc,2*d,2*y+1} 3 s1∧
   I {2*a,2*cc,2*d,2*y+1} 3 s2∧I {2*a,2*cc,2*d,2*y+1} 3 s3)
  (fun y=>I {2*a,2*b,2*d,2*y+1} 3 s1∧
   I {2*a,2*b,2*d,2*y+1} 3 s2∧I {2*a,2*b,2*d,2*y+1} 3 s3)
  (fun y=>I {2*a,2*b,2*cc,2*y+1} 3 s1∧
   I {2*a,2*b,2*cc,2*y+1} 3 s2∧I {2*a,2*b,2*cc,2*y+1} 3 s3)
  ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe hcd.ne hbc.ne' hbd.ne' hac.ne' had.ne' hab.ne' ds12 ds13 ds23 (yb f1)
   (yb f2) (yb f3) (yb g1) (yb g2) (yb g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe hbd.ne hbc.ne hcd.ne' hab.ne' had.ne' hac.ne' ds12 ds13 ds23 (ya f1)
   (ya f2) (ya f3) (yb g1) (yb g2) (yb g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe hbc.ne hbd.ne hcd.ne hab.ne' hac.ne' had.ne' ds12 ds13 ds23 f1 f2 f3
   (yb g1) (yb g2) (yb g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe had.ne hac.ne hcd.ne' hab.ne hbd.ne' hbc.ne' ds12 ds13 ds23 (ya f1)
   (ya f2) (ya f3) (ya g1) (ya g2) (ya g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe hac.ne had.ne hcd.ne hab.ne hbc.ne' hbd.ne' ds12 ds13 ds23 f1 f2 f3
   (ya g1) (ya g2) (ya g3)
 ·rintro y ⟨⟨f1,f2,f3⟩,g1,g2,g3⟩
  exact xe hab.ne had.ne hbd.ne hac.ne hbc.ne hcd.ne' ds12 ds13 ds23 f1 f2 f3 g1 g2 g3
 ·intro y hyy
  have hyD:2*y+1∈D:=by rcases hyy with rfl| rfl<;>assumption
  have P1:=zO mb mc md hyD hbc.ne hbd.ne hcd.ne
  have P2:=zO ma mc md hyD hac.ne had.ne hcd.ne
  have P3:=zO ma mb md hyD hab.ne had.ne hbd.ne
  have P4:=zO ma mb mc hyD hab.ne hac.ne hbc.ne
  exact ⟨per _ P1.1 P1.2.1 P1.2.2,per _ P2.1 P2.2.1 P2.2.2,per _ P3.1 P3.2.1 P3.2.2,
   per _ P4.1 P4.2.1 P4.2.2⟩
lemma y8 (S:Finset ℤ) (k:ℤ):
  (S.image (fun x=>k-x)).sum id=S.card*k-S.sum id:=by
 rw [sum_image (fun x _ y _ h=>by simpa using h)]
 simp only [id_eq]
 rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
lemma ys {H V:Finset ℤ} (hH:H.card=4) {e:ℤ}
  (hV: ∀v∈V,I H 3 (-v)∨v=e):V.card≤5:=by
 have h3:((H.card:ℤ)-1)=3:=by rw [hH];norm_num
 have hsub:V⊆insert e (H.image (fun h=> -(H.sum id-h))):=by
  intro v hv
  rcases hV v hv with h| h
  ·obtain ⟨g,hg,he⟩:=yR (G:=H) (by rw [h3];exact h)
   exact mem_insert_of_mem (mem_image.mpr ⟨g,hg,by linarith⟩)
  ·rw [h];exact mem_insert_self _ _
 exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
  have:=card_image_le (s:=H) (f:=fun h=> -(H.sum id-h));omega))
lemma zF {H C:Finset ℤ} (hH:H.card=4) {f:ℤ→ℤ}
  (hf:Function.Injective f) (h: ∀u∈C,I H 3 (f u)):C.card≤4:=by
 have:=zN hH (V:=C.image f) (fun v hv=>by
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv;exact h u hu)
 rwa [card_image_of_injective _ hf] at this
def TC (H:Finset ℤ) (x y ψ:ℤ):Prop:=I H (-2) x∨I H 3 y∨y=ψ-H.sum id
lemma wy {u v w e x y ψ p:ℤ} (huv:u≠v) (huw:u≠w) (hvw:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=0)
  (hy:y%2=p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+v)∨x= -(u+w)∨x= -(v+w)∨y=u+v+w∨y=ψ-(u+v+w+e):=by
 have hue:u≠e:=fun h=>by omega
 have hve:v≠e:=fun h=>by omega
 have hwe:w≠e:=fun h=>by omega
 obtain ⟨q,hq0,hq1,hpq⟩: ∃q,0≤q∧q≤1∧p%2=q:=⟨p%2,by omega,by omega,rfl⟩
 obtain ⟨u1,rfl⟩: ∃u1,u=2*u1+q:=⟨u/2,by omega⟩
 obtain ⟨v1,rfl⟩: ∃v1,v=2*v1+q:=⟨v/2,by omega⟩
 obtain ⟨w1,rfl⟩: ∃w1,w=2*w1+q:=⟨w/2,by omega⟩
 obtain ⟨e1,rfl⟩: ∃e1,e=2*e1+1-q:=⟨e/2,by omega⟩
 obtain ⟨x1,rfl⟩: ∃x1,x=2*x1:=⟨x/2,by omega⟩
 obtain ⟨y1,rfl⟩: ∃y1,y=2*y1+q:=⟨y/2,by omega⟩
 clear hu hv hw he hx hy hpq
 rcases h with h| h| h
 ·rcases xt huv huw hue hvw hve hwe h with h1| h1| h1| h1| h1| h1| h1| h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr (Or.inl h1)
  ·exfalso;omega
  ·exact Or.inr (Or.inr (Or.inl h1))
  all_goals exfalso;omega
 ·rcases zi huv huw hue hvw hve hwe h with h1| h1| h1| h1
  ·exfalso;omega
  ·exfalso;omega
  ·exfalso;omega
  ·exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
 ·rw [xM huv huw hue hvw hve hwe] at h
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))
lemma vo {u v w e x y ψ p:ℤ} (huv:u≠v) (huw:u≠w) (hvw:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (h:TC {u,v,w,e} x y ψ):
  (x= -(u+v)∨x= -(u+w)∨x= -(u+e)∨x= -(v+w)∨x= -(v+e)∨x= -(w+e)∨
   x=u-v-w-e∨x=v-u-w-e∨x=w-u-v-e∨x=e-u-v-w)∨
  (y=v+w+e∨y=u+w+e∨y=u+v+e∨y=u+v+w)∨y=ψ-(u+v+w+e):=by
 have hue:u≠e:=fun h↦by omega
 have hve:v≠e:=fun h↦by omega
 have hwe:w≠e:=fun h↦by omega
 exact Or.imp (xt huv huw hue hvw hve hwe) (Or.imp (zi huv huw hue hvw hve hwe)
  fun h↦by rwa [xM huv huw hue hvw hve hwe] at h) h
lemma vA {u v w e x y ψ p:ℤ} (huv:u≠v) (huw:u≠w) (hvw:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=0)
  (hy:y%2≠p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+v)∨x= -(u+w)∨x= -(v+w)∨y=v+w+e∨y=u+w+e∨y=u+v+e∨
   y=ψ-(u+v+w+e):=by
 rcases vo huv huw hvw hu hv hw he h with (h| h| h| h| h| h| h| h| h| h)|
  (h| h| h| h)| h<;>first| (simp only [h,true_or,or_true];done)| (exfalso;omega)
lemma qd {u v w e x y ψ p:ℤ} (huv:u≠v) (huw:u≠w) (hvw:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=1)
  (hy:y%2=p%2) (hψ:ψ%2=p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+e)∨x= -(v+e)∨x= -(w+e)∨x=u-v-w-e∨x=v-u-w-e∨
   x=w-u-v-e∨x=e-u-v-w∨y=u+v+w:=by
 rcases vo huv huw hvw hu hv hw he h with (h| h| h| h| h| h| h| h| h| h)|
  (h| h| h| h)| h<;>first| (simp only [h,true_or,or_true];done)| (exfalso;omega)
lemma kg {u v w e x y ψ p:ℤ} (huv:u≠v) (huw:u≠w) (hvw:v≠w) (hu:u%2=p%2)
  (hv:v%2=p%2) (hw:w%2=p%2) (he:e%2≠p%2) (hx:x%2=1)
  (hy:y%2≠p%2) (hψ:ψ%2≠p%2) (h:TC {u,v,w,e} x y ψ):
  x= -(u+e)∨x= -(v+e)∨x= -(w+e)∨x=u-v-w-e∨x=v-u-w-e∨
   x=w-u-v-e∨x=e-u-v-w∨y=v+w+e∨y=u+w+e∨y=u+v+e:=by
 rcases vo huv huw hvw hu hv hw he h with (h| h| h| h| h| h| h| h| h| h)|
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
lemma qi {a1 a2 a3 b1 b2 b3:ℤ} (h12:a1≠a2) (h13:a1≠a3) (h23:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3) (δ ψ:ℤ) (hψ:(ψ+δ)%2=1):
  ∃Pe Se Po So:Finset ℤ,Pe.card≤3∧Se.card≤1∧Po.card≤7∧So.card≤1∧
   ∀x y:ℤ,(x+y)%2=δ%2→
    (∀b,b=b1∨b=b2∨b=b3→TC {2*a1,2*a2,2*a3,2*b+1} x y ψ)→
    (∀a,a=a1∨a=a2∨a=a3→TC {2*b1+1,2*b2+1,2*b3+1,2*a} x y ψ)→
    (x%2=0→x∈Pe∨y∈Se)∧(x%2=1→x∈Po∨y∈So):=by
 rcases Int.emod_two_eq_zero_or_one δ with hδ| hδ
 ·refine ⟨{-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)},
   {2*a1+2*a2+2*a3},
   {-((2*b1+1)+2*a1),-((2*b2+1)+2*a1),-((2*b3+1)+2*a1),
    (2*b1+1)-(2*b2+1)-(2*b3+1)-2*a1,
    (2*b2+1)-(2*b1+1)-(2*b3+1)-2*a1,
    (2*b3+1)-(2*b1+1)-(2*b2+1)-2*a1,
    2*a1-(2*b1+1)-(2*b2+1)-(2*b3+1)},
   {(2*b1+1)+(2*b2+1)+(2*b3+1)},
   zG _ _ _,by simp,zs _ _ _ _ _ _ _,by simp, ?_⟩
  intro x y hxy F G
  constructor
  ·intro hx
   have k1:=wy (p:=0) (ze h12) (ze h13) (ze h23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (F b1 (.inl rfl))
   have k2:=wy (p:=0) (ze h12) (ze h13) (ze h23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (F b2 (by simp))
   simp only [mem_insert,mem_singleton]
   exact wL k1 k2 fun h↦g12 (by linarith)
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
  intro x y hxy F G
  constructor
  ·intro hx
   have k1:=wy (p:=1) (zj g12) (zj g13) (zj g23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (G a1 (.inl rfl))
   have k2:=wy (p:=1) (zj g12) (zj g13) (zj g23) (by omega)
    (by omega) (by omega) (by omega) hx (by omega) (G a2 (by simp))
   simp only [mem_insert,mem_singleton]
   exact wL k1 k2 fun h↦h12 (by linarith)
  ·intro hx
   have k:=qd (p:=0) (ze h12) (ze h13) (ze h23) (by omega)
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
 set d0:=D.min' hD with hd0
 set t1:=T.max' hT with ht1
 have hdm:d0∈D:=min'_mem D hD
 have htM:t1∈T:=max'_mem T hT
 have hX1:(T.filter (fun t=>t-d0-δ∈S)).card≤S.card:=by
  have hsub:(T.filter (fun t=>t-d0-δ∈S)).image (fun t=>t-d0-δ)⊆S:=by
   intro x hx
   obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
   exact (mem_filter.mp ht).2
  have:=card_le_card hsub
  rwa [card_image_of_injective _ (fun x y hxy=>by simpa using hxy)] at this
 have hX2:(D.filter (fun d=>t1-d-δ∈S)).card≤S.card:=by
  have hsub:(D.filter (fun d=>t1-d-δ∈S)).image (fun d=>t1-d-δ)⊆S:=by
   intro x hx
   obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
   exact (mem_filter.mp hd).2
  have:=card_le_card hsub
  rwa [card_image_of_injective _ (fun x y hxy=>by simpa using hxy)] at this
 have hU1:(T.filter (fun t=> ¬t-d0-δ∈S)).image (· +d0)⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht1',ht2⟩:=mem_filter.mp ht
  exact (h t ht1' d0 hdm).resolve_right ht2
 have hU2:(D.filter (fun d=> ¬t1-d-δ∈S)).image (t1+ ·)⊆P:=by
  intro x hx
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
  exact (h t1 htM d hd1).resolve_right hd2
 have hI:(T.filter (fun t=> ¬t-d0-δ∈S)).image (· +d0)∩
   (D.filter (fun d=> ¬t1-d-δ∈S)).image (t1+ ·)⊆{t1+d0}:=by
  intro x hx
  obtain ⟨hx1,hx2⟩:=mem_inter.mp hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx1
  obtain ⟨d,hd,he⟩:=mem_image.mp hx2
  have h1:t≤t1:=le_max' T t (mem_filter.mp ht).1
  have h2:d0≤d:=min'_le D d (mem_filter.mp hd).1
  rw [mem_singleton]
  linarith
 have c1:((T.filter (fun t=> ¬t-d0-δ∈S)).image (· +d0)).card=
   (T.filter (fun t=> ¬t-d0-δ∈S)).card:=
  card_image_of_injective _ (add_left_injective _)
 have c2:((D.filter (fun d=> ¬t1-d-δ∈S)).image (t1+ ·)).card=
   (D.filter (fun d=> ¬t1-d-δ∈S)).card:=
  card_image_of_injective _ (add_right_injective _)
 have s1:=card_filter_add_card_filter_not (s:=T) (fun t=>t-d0-δ∈S)
 have s2:=card_filter_add_card_filter_not (s:=D) (fun d=>t1-d-δ∈S)
 have h3:=card_union_add_card_inter ((T.filter (fun t=> ¬t-d0-δ∈S)).image (· +d0))
  ((D.filter (fun d=> ¬t1-d-δ∈S)).image (t1+ ·))
 have h4:=card_le_card (union_subset hU1 hU2)
 have h5:=card_le_card hI
 rw [card_singleton] at h5
 omega
lemma yl {T D Pe Se Po So:Finset ℤ} {δ:ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Pe∨t-d-δ∈Se)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈Po∨t-d-δ∈So):
  ∃te tod de dod:ℕ,te+tod=T.card∧de+dod=D.card∧
   (te+de≤Pe.card+1+2*Se.card∨te=0∨de=0)∧
   (te+dod≤Po.card+1+2*So.card∨te=0∨dod=0)∧
   (tod+de≤Po.card+1+2*So.card∨tod=0∨de=0)∧
   (tod+dod≤Pe.card+1+2*Se.card∨tod=0∨dod=0):=by
 refine ⟨(T.filter (fun t=>t%2=0)).card,(T.filter (fun t=> ¬t%2=0)).card,
  (D.filter (fun t=>t%2=0)).card,(D.filter (fun t=> ¬t%2=0)).card,
  card_filter_add_card_filter_not _,card_filter_add_card_filter_not _, ?_, ?_, ?_, ?_⟩
 ·exact yz (δ:=δ) (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact he t ht1 d hd1 (by omega))
 ·exact yz (δ:=δ) (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact ho t ht1 d hd1 (by omega))
 ·exact yz (δ:=δ) (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact ho t ht1 d hd1 (by omega))
 ·exact yz (δ:=δ) (fun t ht d hd=>by
   obtain ⟨ht1,ht2⟩:=mem_filter.mp ht
   obtain ⟨hd1,hd2⟩:=mem_filter.mp hd
   exact he t ht1 d hd1 (by omega))
lemma qj {a1 a2 a3 b1 b2 b3:ℤ} (h12:a1≠a2) (h13:a1≠a3) (h23:a2≠a3)
  (g12:b1≠b2) (g13:b1≠b3) (g23:b2≠b3) {T D:Finset ℤ} {δ ψ:ℤ}
  (hψ:(ψ+δ)%2=1)
  (hF: ∀t∈T,∀d∈D,∀b,b=b1∨b=b2∨b=b3→
   TC {2*a1,2*a2,2*a3,2*b+1} (t+d) (t-d-δ) ψ)
  (hG: ∀t∈T,∀d∈D,∀a,a=a1∨a=a2∨a=a3→
   TC {2*b1+1,2*b2+1,2*b3+1,2*a} (t+d) (t-d-δ) ψ)
  (hD:D.card=3∨D.card=4):T.card+2*D.card≤16:=by
 obtain ⟨Pe,Se,Po,So,c1,c2,c3,c4,key⟩:=qi h12 h13 h23 g12 g13 g23 δ ψ hψ
 have he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Pe∨t-d-δ∈Se:=
  fun t ht d hd hp=>(key (t+d) (t-d-δ) (by omega) (hF t ht d hd) (hG t ht d hd)).1 hp
 have ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈Po∨t-d-δ∈So:=
  fun t ht d hd hp=>(key (t+d) (t-d-δ) (by omega) (hF t ht d hd) (hG t ht d hd)).2 hp
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 omega
lemma qZ {a b c d x y:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d) (hrel:a+d=b+c)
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
lemma kf {a b c d o y ψ:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d) (hrel:a+d=b+c)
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
  (S.filter (fun s=>s+Δ∈S)).card<S.card:=by
 rcases lt_or_gt_of_ne hΔ with h| h
 ·have hm:S.min' hS∉S.filter (fun s=>s+Δ∈S):=by
   intro hm
   have:=min'_le S _ (mem_filter.mp hm).2
   linarith
  calc (S.filter (fun s=>s+Δ∈S)).card≤(S.erase (S.min' hS)).card:=
     card_le_card (fun x hx=>mem_erase.mpr ⟨by rintro rfl;exact hm hx,(mem_filter.mp hx).1⟩)
   _<S.card:=card_erase_lt_of_mem (min'_mem S hS)
 ·have hm:S.max' hS∉S.filter (fun s=>s+Δ∈S):=by
   intro hm
   have:=le_max' S _ (mem_filter.mp hm).2
   linarith
  calc (S.filter (fun s=>s+Δ∈S)).card≤(S.erase (S.max' hS)).card:=
     card_le_card (fun x hx=>mem_erase.mpr ⟨by rintro rfl;exact hm hx,(mem_filter.mp hx).1⟩)
   _<S.card:=card_erase_lt_of_mem (max'_mem S hS)
def wR (a b c d y1 y2 x y ψ:ℤ):Prop:=
 ∀yy,yy=y1∨yy=y2→
  TC {2*b,2*c,2*d,2*yy+1} x y ψ∧TC {2*a,2*c,2*d,2*yy+1} x y ψ∧
   TC {2*a,2*b,2*d,2*yy+1} x y ψ∧TC {2*a,2*b,2*c,2*yy+1} x y ψ
lemma qe {a b c d y1 y2 x y ψ:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2) (hx:x%2=0) (hy0:y%2=0)
  (h:wR a b c d y1 y2 x y ψ):x= -(2*a+2*d):=by
 obtain ⟨u1,u2,u3,u4⟩:=h y1 (Or.inl rfl)
 obtain ⟨v1,v2,v3,v4⟩:=h y2 (Or.inr rfl)
 have k:=fun (u v w:ℤ) (huv:u<v) (hvw:v<w) (hu:TC {2*u,2*v,2*w,2*y1+1} x y ψ)
   (hv:TC {2*u,2*v,2*w,2*y2+1} x y ψ)=>
  wL (wy (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hx (by omega) hu)
   (wy (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hx (by omega) hv) (by omega)
 exact qZ hab hbc hcd hrel (k b c d hbc hcd u1 v1) (k a c d (by omega) hcd u2 v2)
  (k a b d hab (by omega) u3 v3) (k a b c hab hbc u4 v4)
lemma qV {a b c d y1 y2 x y ψ:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2) (hx:x%2=0) (hy1:y%2=1)
  (h:wR a b c d y1 y2 x y ψ):
  x= -(2*a+2*b)∨x= -(2*a+2*c)∨x= -(2*a+2*d)∨x= -(2*b+2*d)∨
   x= -(2*c+2*d):=by
 by_contra hn
 push_neg at hn
 obtain ⟨n1,n2,n3,n4,n5⟩:=hn
 have mid: ∀yy,yy=y1∨yy=y2→y=2*a+2*d+(2*yy+1):=by
  intro yy hyy
  obtain ⟨u1,u2,u3,u4⟩:=h yy hyy
  have e1:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u1) (by omega) (by omega) (by omega)
  have e2:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u2) (by omega) (by omega) (by omega)
  have e3:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u3) (by omega) (by omega) (by omega)
  have e4:=vD (vA (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) hx (by omega) u4) (by omega) (by omega) (by omega)
  exact kf hab hbc hcd hrel e1 e2 e3 e4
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
lemma vp {a b c d y1 y2 x y ψ:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hx:x%2=1) (hy1:y%2=1) (hψ:ψ%2=1) (h:wR a b c d y1 y2 x y ψ):
  x∈vi b c d (2*y1+1)∨
   y∈({2*c+2*d+(2*y1+1),2*b+2*d+(2*y1+1),
    2*b+2*c+(2*y1+1)}:Finset ℤ):=by
 have k:=kg (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) hx (by omega) (by omega) (h y1 (Or.inl rfl)).1
 simp only [vi,mem_insert,mem_singleton]
 exact qB k
lemma qU {a b c d y1 y2 x y ψ:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hx:x%2=1) (hy0:y%2=0) (hψ:ψ%2=0) (h:wR a b c d y1 y2 x y ψ):
  x∈vi b c d (2*y1+1)∨y∈({2*b+2*c+2*d}:Finset ℤ):=by
 have k:=qd (p:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) hx (by omega) (by omega) (h y1 (Or.inl rfl)).1
 simp only [vi,mem_insert,mem_singleton]
 exact wK k
lemma vO {a b c d y1 y2:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2) {T D:Finset ℤ} {δ ψ:ℤ} (hδ:δ%2=1)
  (hψ:ψ%2=0) (hT: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ) ψ)
  (hD:D.card=4):T.card≤8:=by
 have he: ∀t∈T,∀d'∈D,(t+d')%2=0→
   t+d'∈({-(2*a+2*b),-(2*a+2*c),-(2*a+2*d),-(2*b+2*d),
    -(2*c+2*d)}:Finset ℤ)∨t-d'-δ∈(∅ :Finset ℤ):=by
  intro t ht d' hd hp
  left
  simp only [mem_insert,mem_singleton]
  exact qV hab hbc hcd hrel hy hp (by omega) (hT t ht d' hd)
 have ho: ∀t∈T,∀d'∈D,(t+d')%2=1→
   t+d'∈vi b c d (2*y1+1)∨t-d'-δ∈({2*b+2*c+2*d}:Finset ℤ):=
  fun t ht d' hd hp=>qU hab hbc hcd hp (by omega) hψ (hT t ht d' hd)
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 have c1:({-(2*a+2*b),-(2*a+2*c),-(2*a+2*d),-(2*b+2*d),
   -(2*c+2*d)}:Finset ℤ).card≤5:=ws _ _ _ _ _
 have c2:=xY b c d (2*y1+1)
 simp only [card_empty,card_singleton] at k1 k2 k3 k4
 omega
lemma vP {a b c d y1 y2:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2) {T D:Finset ℤ} {δ ψ:ℤ} (hδ:δ%2=0)
  (hψ:ψ%2=1) (hT: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ) ψ)
  (hD:D.card=4):T.card≤10:=by
 have he: ∀t∈T,∀d'∈D,(t+d')%2=0→
   t+d'∈({-(2*a+2*d)}:Finset ℤ)∨t-d'-δ∈(∅ :Finset ℤ):=by
  intro t ht d' hd hp
  left
  rw [mem_singleton]
  exact qe hab hbc hcd hrel hy hp (by omega) (hT t ht d' hd)
 have ho: ∀t∈T,∀d'∈D,(t+d')%2=1→
   t+d'∈vi b c d (2*y1+1)∨
    t-d'-δ∈({2*c+2*d+(2*y1+1),2*b+2*d+(2*y1+1),
     2*b+2*c+(2*y1+1)}:Finset ℤ):=
  fun t ht d' hd hp=>vp hab hbc hcd hp (by omega) hψ (hT t ht d' hd)
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 have c2:=xY b c d (2*y1+1)
 have c3:=zG (2*c+2*d+(2*y1+1)) (2*b+2*d+(2*y1+1))
  (2*b+2*c+(2*y1+1))
 simp only [card_empty,card_singleton] at k1 k2 k3 k4
 omega
lemma vN {a b c d y1 y2:ℤ} (hab:a<b) (hbc:b<c) (hcd:c<d)
  (hrel:a+d=b+c) (hy:y1≠y2) {T D:Finset ℤ} {δ1 ψ1 δ2 ψ2:ℤ} (hδ1:δ1%2=0)
  (hδ2:δ2%2=0) (hδ:δ1≠δ2) (hψ1:ψ1%2=1) (hψ2:ψ2%2=1)
  (hT1: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ1) ψ1)
  (hT2: ∀t∈T,∀d'∈D,wR a b c d y1 y2 (t+d') (t-d'-δ2) ψ2)
  (hD:D.card=4):T.card≤8:=by
 set So:Finset ℤ:={2*c+2*d+(2*y1+1),2*b+2*d+(2*y1+1),
  2*b+2*c+(2*y1+1)} with hSo
 have he: ∀t∈T,∀d'∈D,(t+d')%2=0→
   t+d'∈({-(2*a+2*d)}:Finset ℤ)∨t-d'-δ1∈(∅ :Finset ℤ):=by
  intro t ht d' hd hp
  left
  rw [mem_singleton]
  exact qe hab hbc hcd hrel hy hp (by omega) (hT1 t ht d' hd)
 have ho: ∀t∈T,∀d'∈D,(t+d')%2=1→
   t+d'∈vi b c d (2*y1+1)∨
    t-d'-δ1∈So.filter (fun s=>s+(δ1-δ2)∈So):=by
  intro t ht d' hd hp
  rcases vp hab hbc hcd hp (by omega) hψ1 (hT1 t ht d' hd) with h1| h1
  ·exact Or.inl h1
  rcases vp hab hbc hcd hp (by omega) hψ2 (hT2 t ht d' hd) with h2| h2
  ·exact Or.inl h2
  right
  refine mem_filter.mpr ⟨h1, ?_⟩
  rwa [show t-d'-δ1+(δ1-δ2)=t-d'-δ2 by omega]
 obtain ⟨te,tod,de,dod,e1,e2,k1,k2,k3,k4⟩:=yl he ho
 have c2:=xY b c d (2*y1+1)
 have c3:So.card≤3:=zG _ _ _
 have c4:=xx (S:=So) ⟨_,mem_insert_self _ _⟩ (Δ:=δ1-δ2) (by omega)
 simp only [card_empty,card_singleton] at k1 k2 k3 k4
 omega
theorem km {C O T D Cs:Finset ℤ} (eC: ∀z∈C,z%2=0) (oO: ∀z∈O,z%2=1)
  (fC:Free 4 C) (hle:O.card≤C.card) (h6:6≤C.card+O.card) (h7:C.card+O.card≤7)
  (cC:C.card≤4) {δf ψf:ℤ→ℤ} (hψ: ∀c∈Cs,(ψf c+δf c)%2=1)
  (hδ: ∀c∈Cs,∀c'∈Cs,δf c=δf c'→c=c')
  (hT: ∀t∈T,∀d∈D,∀c∈Cs,∀H⊆C∪O,H.card=4→L H→
   TC H (t+d) (t-d-δf c) (ψf c))
  (hCs:Cs.Nonempty) (hk:Cs.card≤4) (hD:D.card=3∨D.card=4)
  (hD4:C.card+O.card=6→D.card=4):
  (C.card+O.card=6→T.card+Cs.card≤12)∧
   (C.card+O.card=7→T.card+2*D.card≤16):=by
 obtain ⟨c0,hc0⟩:=hCs
 have j33: ∀a1 a2 a3 b1 b2 b3:ℤ,a1<a2→a2<a3→b1<b2→b2<b3→
   2*a1∈C→2*a2∈C→2*a3∈C→2*b1+1∈O→2*b2+1∈O→
   2*b3+1∈O→T.card+2*D.card≤16:=by
  intro a1 a2 a3 b1 b2 b3 h12 h23 g12 g23 m1 m2 m3 n1 n2 n3
  refine qj (a1:=a1) (a2:=a2) (a3:=a3) (b1:=b1) (b2:=b2) (b3:=b3) (T:=T)
   (D:=D) (δ:=δf c0) (ψ:=ψf c0) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (hψ c0 hc0) (fun t ht d hd b hb=> ?_) (fun t ht d hd a ha=> ?_) hD
  ·have hbO:2*b+1∈O:=by rcases hb with rfl| rfl| rfl<;>assumption
   refine hT t ht d hd c0 hc0 _ (fun x hx=> ?_) (zf (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega))
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact mem_union_left _ m1
   ·exact mem_union_left _ m2
   ·exact mem_union_left _ m3
   ·exact mem_union_right _ hbO
  ·have haC:2*a∈C:=by rcases ha with rfl| rfl| rfl<;>assumption
   refine hT t ht d hd c0 hc0 _ (fun x hx=> ?_) (zf (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (xj (by omega) (by omega) (by omega))
   simp only [mem_insert,mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl
   ·exact mem_union_right _ n1
   ·exact mem_union_right _ n2
   ·exact mem_union_right _ n3
   ·exact mem_union_left _ haC
 rcases (show (C.card=3∧O.card=3)∨(C.card=4∧O.card=2)∨
   (C.card=4∧O.card=3) by omega) with ⟨hC,hO⟩| ⟨hC,hO⟩| ⟨hC,hO⟩
 ·obtain ⟨a1,a2,a3,h12,h23,rfl⟩:=zM eC hC
  obtain ⟨b1,b2,b3,g12,g23,rfl⟩:=ym oO hO
  have:=j33 a1 a2 a3 b1 b2 b3 h12 h23 g12 g23 (by simp) (by simp) (by simp) (by simp)
   (by simp) (by simp)
  refine ⟨fun h=> ?_,fun h=>by omega⟩
  have:=hD4 h
  omega
 ·obtain ⟨e1,e2,e3,e4,h12,h23,h34,rfl⟩:=zI eC hC
  have hrel:e1+e4=e2+e3:=by
   by_contra hne
   exact fC _ (subset_refl _) hC ((zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨y1,y2,hy,hy1,hy2⟩:=yC oO (by omega)
  have hD':=hD4 (by omega)
  have h42: ∀c∈Cs,∀t∈T,∀d'∈D,
    wR e1 e2 e3 e4 y1 y2 (t+d') (t-d'-δf c) (ψf c):=by
   intro c hc t ht d' hd yy hyy
   have hyO:2*yy+1∈O:=by rcases hyy with rfl| rfl<;>assumption
   have tri: ∀u v w:ℤ,u<v→v<w→2*u∈({2*e1,2*e2,2*e3,2*e4}:Finset ℤ)→
     2*v∈({2*e1,2*e2,2*e3,2*e4}:Finset ℤ)→
     2*w∈({2*e1,2*e2,2*e3,2*e4}:Finset ℤ)→
     TC {2*u,2*v,2*w,2*yy+1} (t+d') (t-d'-δf c) (ψf c):=by
    intro u v w huv hvw mu mv mw
    refine hT t ht d' hd c hc _ (fun x hx=> ?_) (zf (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega)) (zB (by omega) (by omega) (by omega))
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl| rfl| rfl| rfl
    ·exact mem_union_left _ mu
    ·exact mem_union_left _ mv
    ·exact mem_union_left _ mw
    ·exact mem_union_right _ hyO
   exact ⟨tri e2 e3 e4 h23 h34 (by simp) (by simp) (by simp),
    tri e1 e3 e4 (by omega) h34 (by simp) (by simp) (by simp),
    tri e1 e2 e4 h12 (by omega) (by simp) (by simp) (by simp),
    tri e1 e2 e3 h12 h23 (by simp) (by simp) (by simp)⟩
  refine ⟨fun _=> ?_,fun h=>by omega⟩
  by_cases hodd: ∃c∈Cs,δf c%2=1
  ·obtain ⟨c,hc,hδc⟩:=hodd
   have:=vO h12 h23 h34 hrel hy hδc (by have:=hψ c hc;omega) (h42 c hc) hD'
   omega
  ·push_neg at hodd
   by_cases hk2:Cs.card≤2
   ·have:=vP h12 h23 h34 hrel hy (by have:=hodd c0 hc0;omega)
     (by have:=hψ c0 hc0;have:=hodd c0 hc0;omega) (h42 c0 hc0) hD'
    omega
   ·obtain ⟨c,hc,c',hc',hne⟩:=one_lt_card.mp (by omega:1<Cs.card)
    have:=vN h12 h23 h34 hrel hy (by have:=hodd c hc;omega)
     (by have:=hodd c' hc';omega) (fun he=>hne (hδ c hc c' hc' he))
     (by have:=hψ c hc;have:=hodd c hc;omega)
     (by have:=hψ c' hc';have:=hodd c' hc';omega) (h42 c hc) (h42 c' hc') hD'
    omega
 ·obtain ⟨e1,e2,e3,e4,h12,h23,h34,rfl⟩:=zI eC hC
  obtain ⟨b1,b2,b3,g12,g23,rfl⟩:=ym oO hO
  have:=j33 e1 e2 e3 b1 b2 b3 h12 h23 g12 g23 (by simp) (by simp) (by simp) (by simp)
   (by simp) (by simp)
  exact ⟨fun h=>by omega,fun _=>this⟩
set_option maxHeartbeats 1000000 in
theorem vR {A B Q Cs:Finset ℤ} (eA: ∀x∈A,x%2=0) (fA:Free 5 A)
  (hA6:6≤A.card) (oB: ∀x∈B,x%2=1) (hB3:3≤B.card) (hB4:B.card≤4)
  (h10:10≤A.card+B.card) (hCs:Cs.Nonempty) (hk:Cs.card≤5)
  (hQ: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,∀c∈Cs,
   w-b= -H.sum id∨I H (-2) (w+b)∨I H 3 (w-c-b)):
  (A.card=6→Q.card+Cs.card≤12)∧(A.card=7→Q.card+B.card+Cs.card≤17):=by
 have cA:=z8 fA
 obtain ⟨c0,hc0⟩:=hCs
 by_cases h5:Cs.card=5
 ·have hQe: ∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
    w-b= -H.sum id∨I H (-2) (w+b):=by
   intro w hw H hH hHc hHa b hb
   by_contra hn
   push_neg at hn
   have:=zN hHc (V:=Cs.image (fun c=>w-c-b)) (fun v hv=>by
    obtain ⟨c,hc,rfl⟩:=mem_image.mp hv
    rcases hQ w hw H hH hHc hHa b hb c hc with h| h| h
    ·exact absurd h hn.1
    ·exact absurd h hn.2
    ·exact h)
   rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy)] at this
   omega
  have:=qm eA fA (by omega) oB (by omega) (by omega) hQe
  exact ⟨fun h6=>by have:=this.2 (by omega);omega,fun h7=>by omega⟩
 have hk4:Cs.card≤4:=by omega
 obtain ⟨C,O,r2,q2,hq2,eC,oO,hCne,hOne,hle,hcard,hACO,hfree⟩:=
  zp (by omega:2≤A.card)
 obtain ⟨fC,fO⟩:=hfree 4 fA
 have cC:=zg fC
 have hq0:q2≠0:=hq2.ne'
 obtain ⟨x0,hx0⟩:=hCne
 obtain ⟨y0,hy0⟩:=hOne
 have hx0A:zX r2 q2 x0∈A:=by
  rw [hACO];exact mem_image_of_mem (zX r2 q2) (mem_union_left _ hx0)
 have hy0A:zX r2 q2 y0∈A:=by
  rw [hACO];exact mem_image_of_mem (zX r2 q2) (mem_union_right _ hy0)
 obtain ⟨k,hk'⟩: ∃k,x0=2*k:=⟨x0/2,by have:=eC x0 hx0;omega⟩
 obtain ⟨j,hj⟩: ∃j,y0=2*j+1:=⟨y0/2,by have:=oO y0 hy0;omega⟩
 have e1:=eA _ hx0A
 have e2:=eA _ hy0A
 simp only [zX] at e1 e2
 rw [hk',show q2*(2*k)=2*(q2*k) by ring] at e1
 rw [hj,show q2*(2*j+1)=q2+2*(q2*j) by ring] at e2
 have hr2:r2%2=0:=by omega
 have hq2e:q2%2=0:=by omega
 have lift: ∀H⊆A,H.card=4→L H→
   ∃H'⊆C∪O,H'.card=4∧L H'∧H=H'.image (zX r2 q2):=by
  intro H hH hHc hHa
  obtain ⟨H',hH',rfl⟩:=zt (hACO▸hH)
  exact ⟨H',hH',by rwa [z4 hq0] at hHc,(zd hq0).mp hHa,rfl⟩
 have dv1: ∀H⊆A,H.card=4→L H→q2∣H.sum id-4*r2:=by
  intro H hH hHc hHa
  obtain ⟨H',-,hH'c,-,rfl⟩:=lift H hH hHc hHa
  rw [zk hq0,hH'c]
  exact ⟨H'.sum id,by push_cast;ring⟩
 have dv2: ∀H⊆A,H.card=4→L H→ ∀v,I H (-2) v→q2∣v+2*r2:=by
  intro H hH hHc hHa v hv
  obtain ⟨H',-,-,-,rfl⟩:=lift H hH hHc hHa
  obtain ⟨z,hz,-⟩:=(z9 hq0).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have dv3: ∀H⊆A,H.card=4→L H→ ∀v,I H 3 v→q2∣v-3*r2:=by
  intro H hH hHc hHa v hv
  obtain ⟨H',-,-,-,rfl⟩:=lift H hH hHc hHa
  obtain ⟨z,hz,-⟩:=(z9 hq0).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have R: ∀w∈Q,∀b∈B,¬q2∣w+b+2*r2→
   q2∣w-b+4*r2∧(∀c∈Cs,q2∣c+7*r2)∧
    ∀c∈Cs,∀H⊆A,H.card=4→L H→I H 3 (w-c-b)∨H.sum id=b-w:=by
  intro w hw b hb hn
  have alt: ∀c∈Cs,∀H⊆A,H.card=4→L H→
    w-b= -H.sum id∨I H 3 (w-c-b):=by
   intro c hc H hH hHc hHa
   rcases hQ w hw H hH hHc hHa b hb c hc with h| h| h
   ·exact Or.inl h
   ·exact absurd (dv2 H hH hHc hHa _ h) hn
   ·exact Or.inr h
  have d1:q2∣w-b+4*r2:=by
   by_contra hd1
   refine K1 fA (by omega) (v:=w-c0-b) (fun H hH hHc hHa=> ?_)
   rcases alt c0 hc0 H hH hHc hHa with h| h
   ·exfalso
    apply hd1
    have:=dv1 H hH hHc hHa
    rw [show w-b+4*r2= -(H.sum id-4*r2) by linarith]
    exact (dvd_neg).mpr this
   ·exact h
  refine ⟨d1,fun c hc=> ?_,fun c hc H hH hHc hHa=> ?_⟩
  ·have d3:q2∣w-c-b-3*r2:=by
    by_contra hd3
    obtain ⟨H1,hH1,H2,hH2,hH1c,hH2c,hH1a,hH2a,hne⟩:=
     zy (by omega:5≤A.card)
    have f1:=(alt c hc H1 hH1 hH1c hH1a).resolve_right
     (fun h=>hd3 (dv3 H1 hH1 hH1c hH1a _ h))
    have f2:=(alt c hc H2 hH2 hH2c hH2a).resolve_right
     (fun h=>hd3 (dv3 H2 hH2 hH2c hH2a _ h))
    exact hne (by linarith)
   have:=dvd_sub d1 d3
   rwa [show w-b+4*r2-(w-c-b-3*r2)=c+7*r2 by ring] at this
  ·rcases alt c hc H hH hHc hHa with h| h
   ·right;linarith
   ·left;exact h
 have kx: ∀b∈B,(Q.filter (fun w=> ¬q2∣w+b+2*r2)).card≤2∧
   (A.card=7→(Q.filter (fun w=> ¬q2∣w+b+2*r2)).card=0):=by
  intro b hb
  have:=ku fA hA6 (Q:=(Q.filter (fun w=> ¬q2∣w+b+2*r2)).image
   (fun w=>w-c0-b)) (fun v hv=>by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
    obtain ⟨hwQ,hwn⟩:=mem_filter.mp hw
    exact ⟨b-w,(R w hwQ b hb hwn).2.2 c0 hc0⟩)
  rwa [card_image_of_injective _ (fun x y hxy=>by simpa using hxy)] at this
 obtain ⟨b1,hb1⟩:=card_pos.mp (by omega:0<B.card)
 by_cases hcls: ∀b∈B,q2∣b-b1
 swap
 ·
  push_neg at hcls
  obtain ⟨b2,hb2,hn12⟩:=hcls
  have hcov:Q⊆Q.filter (fun w=> ¬q2∣w+b1+2*r2)∪
    Q.filter (fun w=> ¬q2∣w+b2+2*r2):=by
   intro w hw
   by_cases h1:q2∣w+b1+2*r2
   ·refine mem_union_right _ (mem_filter.mpr ⟨hw,fun h2=>hn12 ?_⟩)
    have:=dvd_sub h2 h1
    rwa [show w+b2+2*r2-(w+b1+2*r2)=b2-b1 by ring] at this
   ·exact mem_union_left _ (mem_filter.mpr ⟨hw,h1⟩)
  have c1:=(card_le_card hcov).trans (card_union_le _ _)
  obtain ⟨k1,k1'⟩:=kx b1 hb1
  obtain ⟨k2,k2'⟩:=kx b2 hb2
  exact ⟨fun _=>by omega,fun h7=>by have:=k1' h7;have:=k2' h7;omega⟩
 have hD2: ∀w,q2∣w+b1+2*r2→ ∀b∈B,q2∣w+b+2*r2:=by
  intro w h b hb
  have:=dvd_add h (hcls b hb)
  rwa [show w+b1+2*r2+(b-b1)=w+b+2*r2 by ring] at this
 have hsplit:=card_filter_add_card_filter_not (s:=Q) (fun w=>q2∣w+b1+2*r2)
 obtain ⟨kn,kn'⟩:=kx b1 hb1
 by_cases hP3: ∀c∈Cs,q2∣2*b1+c+5*r2
 swap
 ·
  push_neg at hP3
  obtain ⟨c1,hc1,hn3⟩:=hP3
  have hQ2e: ∀w∈Q.filter (fun w=>q2∣w+b1+2*r2),∀H⊆A,H.card=4→L H→
    ∀b∈B,w-b= -H.sum id∨I H (-2) (w+b):=by
   intro w hw H hH hHc hHa b hb
   obtain ⟨hwQ,hw2⟩:=mem_filter.mp hw
   rcases hQ w hwQ H hH hHc hHa b hb c1 hc1 with h| h| h
   ·exact Or.inl h
   ·exact Or.inr h
   ·exfalso
    apply hn3
    have d3:=dv3 H hH hHc hHa _ h
    have d2:=hD2 w hw2 b hb
    have:=dvd_sub (dvd_sub d2 d3) (dvd_mul_of_dvd_right (hcls b hb) 2)
    rwa [show w+b+2*r2-(w-c1-b-3*r2)-2*(b-b1)=2*b1+c1+5*r2 by
     ring] at this
  have:=qm eA fA (by omega) oB (by omega) (by omega) hQ2e
  exact ⟨fun h6=>by have:=this.2 (by omega);omega,
   fun h7=>by have:=kn' h7;omega⟩
 have hQn:(Q.filter (fun w=> ¬q2∣w+b1+2*r2)).card=0:=by
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem (fun w hw=> ?_)
  obtain ⟨hwQ,hwn⟩:=mem_filter.mp hw
  obtain ⟨d1,d7,-⟩:=R w hwQ b1 hb1 hwn
  apply hwn
  have:=dvd_add d1 (dvd_sub (hP3 c0 hc0) (d7 c0 hc0))
  rwa [show w-b1+4*r2+(2*b1+c0+5*r2-(c0+7*r2))=w+b1+2*r2 by
   ring] at this
 classical
 set Q2:=Q.filter (fun w=>q2∣w+b1+2*r2) with hQ2def
 let δf:ℤ→ℤ:=fun c=>(2*b1+c+5*r2)/q2
 let ψf:ℤ→ℤ:=fun c=>
  if q2∣2*(b1-r2) then (-(c+7*r2))/q2 else (2*b1+c+5*r2)/q2+1
 have hdiv: ∀x:ℤ,q2∣x→q2*(x/q2)=x:=fun x hx=>Int.mul_ediv_cancel' hx
 have hδq: ∀c∈Cs,q2*δf c=2*b1+c+5*r2:=fun c hc=>hdiv _ (hP3 c hc)
 have hψq:q2∣2*(b1-r2)→ ∀c∈Cs,q2*ψf c= -(c+7*r2):=by
  intro hP1 c hc
  simp only [ψf,if_pos hP1]
  apply hdiv
  have:=dvd_sub (hP3 c hc) hP1
  rw [dvd_neg]
  rwa [show 2*b1+c+5*r2-2*(b1-r2)=c+7*r2 by ring] at this
 have hψ: ∀c∈Cs,(ψf c+δf c)%2=1:=by
  intro c hc
  by_cases hP1:q2∣2*(b1-r2)
  ·have hs:q2*(ψf c+δf c)=2*(b1-r2):=by
    rw [mul_add,hψq hP1 c hc,hδq c hc];ring
   by_contra hpar
   obtain ⟨m,hm⟩: ∃m,ψf c+δf c=2*m:=⟨(ψf c+δf c)/2,by omega⟩
   obtain ⟨n,hn⟩: ∃n,q2=2*n:=⟨q2/2,by omega⟩
   rw [hm,hn] at hs
   have h2:b1-r2=2*(n*m):=by linarith
   have h3:(b1-r2)%2=0:=by rw [h2];exact Int.mul_emod_right 2 (n*m)
   have:=oB b1 hb1
   omega
  ·simp only [ψf,if_neg hP1,δf]
   omega
 have hδinj: ∀c∈Cs,∀c'∈Cs,δf c=δf c'→c=c':=by
  intro c hc c' hc' he
  have h1:=hδq c hc
  have h2:=hδq c' hc'
  rw [he] at h1
  linarith
 set T:=Q2.image (fun w=>(w+b1+2*r2)/q2) with hTdef
 set D':=B.image (fun b=>(b-b1)/q2) with hD'def
 have hTc:T.card=Q2.card:=by
  refine card_image_of_injOn (fun w hw w' hw' he=> ?_)
  have h1:=hdiv _ (mem_filter.mp hw).2
  have h2:=hdiv _ (mem_filter.mp hw').2
  rw [he] at h1
  linarith
 have hDc:D'.card=B.card:=by
  refine card_image_of_injOn (fun b hb b' hb' he=> ?_)
  have h1:=hdiv _ (hcls b hb)
  have h2:=hdiv _ (hcls b' hb')
  rw [he] at h1
  linarith
 have hT: ∀t∈T,∀d∈D',∀c∈Cs,∀H⊆C∪O,H.card=4→L H→
   TC H (t+d) (t-d-δf c) (ψf c):=by
  intro t ht d hd c hc H' hH' hH'c hH'a
  obtain ⟨w,hw,rfl⟩:=mem_image.mp ht
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hd
  obtain ⟨hwQ,hw2⟩:=mem_filter.mp hw
  have hHA:H'.image (zX r2 q2)⊆A:=by rw [hACO];exact image_subset_image hH'
  have hHc:(H'.image (zX r2 q2)).card=4:=by rw [z4 hq0,hH'c]
  have hHa:L (H'.image (zX r2 q2)):=(zd hq0).mpr hH'a
  have ht':=hdiv _ hw2
  have hd':=hdiv _ (hcls b hb)
  have hδ':=hδq c hc
  rcases hQ w hwQ _ hHA hHc hHa b hb c hc with h| h| h
  ·
   have hs:=zk (r:=r2) hq0 H'
   rw [hH'c] at hs
   push_cast at hs
   have hP1':q2*((w+b1+2*r2)/q2+H'.sum id-(b-b1)/q2)=2*(b1-r2):=by
    rw [mul_sub,mul_add,ht',hd'];linarith
   have hP1:q2∣2*(b1-r2):=⟨_,hP1'.symm⟩
   right;right
   apply mul_left_cancel₀ hq0
   rw [mul_sub,mul_sub,mul_sub,ht',hd',hδ',hψq hP1 c hc]
   linarith
  ·left
   obtain ⟨z,hz,hf⟩:=(z9 hq0).mp h
   have:z=(w+b1+2*r2)/q2+(b-b1)/q2:=
    mul_left_cancel₀ hq0 (by rw [mul_add,ht',hd'];linarith)
   rwa [this] at hf
  ·right;left
   obtain ⟨z,hz,hf⟩:=(z9 hq0).mp h
   have:z=(w+b1+2*r2)/q2-(b-b1)/q2-δf c:=
    mul_left_cancel₀ hq0 (by rw [mul_sub,mul_sub,ht',hd',hδ'];linarith)
   rwa [this] at hf
 have J:=km eC oO fC hle (by omega) (by omega) cC hψ hδinj hT ⟨c0,hc0⟩ hk4
  (by omega) (fun h=>by omega)
 rw [hTc,hDc] at J
 constructor
 ·intro h6
  have:=J.1 (by omega)
  omega
 ·intro h7
  have:=J.2 (by omega)
  omega
set_option maxHeartbeats 2000000 in
theorem kK {A B Q Cs:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fA:Free 5 A) (fB:Free 5 B) (hle:B.card≤A.card) (hBne:B.Nonempty)
  (h10:10≤A.card+B.card) (hCs:Cs.Nonempty) (hk:Cs.card≤5)
  (hQ': ∀c∈Cs,∀w∈Q,∀G⊆A∪B,G.card=5→L G→
   I G (-3) w∨I G 4 (w-c)):
  Q.card+A.card+B.card+Cs.card≤24:=by
 have cA:=z8 fA
 have cB:=z8 fB
 obtain ⟨b0,hb0⟩:=hBne
 obtain ⟨a0,ha0⟩:A.Nonempty:=card_pos.mp (by omega)
 have hparA: ∀H⊆A,∀x∈H,x%2=0%2:=fun H hH x hx=>by
  have:=eA x (hH hx);omega
 have hparB: ∀H⊆B,∀x∈H,x%2=1%2:=fun H hH x hx=>by
  have:=oB x (hH hx);omega
 obtain ⟨c,hcCs,hcpar⟩: ∃c∈Cs,c%2=1∨ ∀c'∈Cs,c'%2=0:=by
  by_cases hodd: ∃c∈Cs,c%2=1
  ·obtain ⟨c,hc,h⟩:=hodd
   exact ⟨c,hc,Or.inl h⟩
  ·push_neg at hodd
   obtain ⟨c,hc⟩:=hCs
   exact ⟨c,hc,Or.inr (fun c' hc'=>by have:=hodd c' hc';omega)⟩
 have hQ:=hQ' c hcCs
 have treeA': ∀c'∈Cs,∀w∈Q,∀H⊆A,H.card=4→L H→ ∀b∈B,
   I H (-3) w∨I H (-4) (w-b)∨I H (-2) (w+b)∨I H 4 (w-c')∨
    I H 3 (w-c'-b):=by
  intro c' hc' w hw H hH hHc hHa b hb
  obtain ⟨hbH,hGa⟩:=zc (a:=b) (hparA H hH) (by have:=oB b hb;omega) hHa
  rcases hQ' c' hc' w hw (insert b H)
   (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
   (by rw [card_insert_of_notMem hbH,hHc]) hGa with hf| hf
  ·rcases (z7 hbH).mp hf with h| h| h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
   ·exact Or.inr (Or.inr (Or.inl (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h)))
  ·rcases (z7 hbH).mp hf with h| h| h
   ·exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [show (3:ℤ)=4-1 by norm_num];exact h))))
   ·have:=zv h;rw [hHc] at this;norm_num at this
 have treeA:=treeA' c hcCs
 have treeB: ∀w∈Q,∀H⊆B,H.card=4→L H→ ∀a∈A,
   I H (-3) w∨I H (-4) (w-a)∨I H (-2) (w+a)∨I H 4 (w-c)∨
    I H 3 (w-c-a):=by
  intro w hw H hH hHc hHa a ha
  obtain ⟨haH,hGa⟩:=zc (a:=a) (hparB H hH) (by have:=eA a ha;omega) hHa
  rcases hQ w hw (insert a H)
   (insert_subset (mem_union_left _ ha) (hH.trans subset_union_right))
   (by rw [card_insert_of_notMem haH,hHc]) hGa with hf| hf
  ·rcases (z7 haH).mp hf with h| h| h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
   ·exact Or.inr (Or.inr (Or.inl (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h)))
  ·rcases (z7 haH).mp hf with h| h| h
   ·exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   ·exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [show (3:ℤ)=4-1 by norm_num];exact h))))
   ·have:=zv h;rw [hHc] at this;norm_num at this
 have hQc:(Q.filter (fun w=>w%2=0)).card+(Q.filter (fun w=> ¬w%2=0)).card=
   Q.card:=card_filter_add_card_filter_not _
 have hBaff:5≤B.card∨(B.card=4∧L B)→ ∃H⊆B,H.card=4∧L H:=by
  rintro (h| ⟨h,ha⟩)
  ·exact zn h
  ·exact ⟨B,subset_refl _,h,ha⟩
 have sideB3: ∀w∈Q,∀H⊆B,H.card=4→L H→
   (∀a∈A,I H 3 (-w)∨I H 3 (w-c-a))→I H 3 (-w):=by
  intro w hw H hH hHc hHa hall
  by_contra hn
  have:=zF hHc (C:=A) (f:=fun a=>w-c-a)
   (fun x y hxy=>by simpa using hxy) (fun a ha=>(hall a ha).resolve_left hn)
  omega
 rcases Int.emod_two_eq_zero_or_one c with hc| hc
 ·
  have hQ0: ∀w∈Q.filter (fun w=>w%2=0),∀H⊆A,H.card=4→L H→
    I H 3 (-w)∨H.sum id=w-c:=by
   intro w hw H hH hHc hHa
   obtain ⟨hwQ,hwe⟩:=mem_filter.mp hw
   rcases treeA w hwQ H hH hHc hHa b0 hb0 with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (hparA H hH) h;have:=oB b0 hb0;omega
   ·have:=z5 (hparA H hH) h;have:=oB b0 hb0;omega
   ·right;have:=zZ (G:=H) (by rw [hHc];exact h);linarith
   ·have:=z5 (hparA H hH) h;have:=oB b0 hb0;omega
  have bQ0:(Q.filter (fun w=>w%2=0)).card≤5∧
    (6≤A.card→(Q.filter (fun w=>w%2=0)).card≤2)∧
    (A.card=7→(Q.filter (fun w=>w%2=0)).card=0):=by
   have kx:6≤A.card→(Q.filter (fun w=>w%2=0)).card≤2∧
     (A.card=7→(Q.filter (fun w=>w%2=0)).card=0):=by
    intro h6
    have:=ku fA h6 (Q:=(Q.filter (fun w=>w%2=0)).image Neg.neg)
     (fun v hv=>by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
      exact ⟨w-c,fun H hH hHc hHa=>hQ0 w hw H hH hHc hHa⟩)
    rwa [card_image_of_injective _ neg_injective] at this
   refine ⟨?_,fun h6=>(kx h6).1,fun h7=>(kx (by omega)).2 h7⟩
   obtain ⟨H1,hH1,hH1c,hH1a⟩:=zn (by omega:5≤A.card)
   exact ys hH1c (e:=c+H1.sum id) (fun v hv=>by
    rcases hQ0 v hv H1 hH1 hH1c hH1a with h| h
    ·exact Or.inl h
    ·right;linarith)
  have hQ1B: ∀w∈Q.filter (fun w=> ¬w%2=0),∀H⊆B,H.card=4→L H→
    I H 3 (-w):=by
   intro w hw H hH hHc hHa
   obtain ⟨hwQ,hwo⟩:=mem_filter.mp hw
   refine sideB3 w hwQ H hH hHc hHa (fun a ha=> ?_)
   rcases treeB w hwQ H hH hHc hHa a ha with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (hparB H hH) h;have:=eA a ha;omega
   ·have:=z5 (hparB H hH) h;have:=eA a ha;omega
   ·have:=z5 (hparB H hH) h;omega
   ·right;exact h
  have hev: ∀c'∈Cs,c'%2=0:=hcpar.resolve_left (by omega)
  have hQ1A: ∀w∈Q.filter (fun w=> ¬w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
    ∀c'∈Cs,w-b= -H.sum id∨I H (-2) (w+b)∨I H 3 (w-c'-b):=by
   intro w hw H hH hHc hHa b hb c' hc'
   obtain ⟨hwQ,hwo⟩:=mem_filter.mp hw
   have hc'e:=hev c' hc'
   rcases treeA' c' hc' w hwQ H hH hHc hHa b hb with h| h| h| h| h
   ·have:=z5 (hparA H hH) h;omega
   ·left
    have h':=yd h
    have h4: -(-4:ℤ)=(H.card:ℤ):=by rw [hHc];norm_num
    rw [h4] at h'
    have:=zZ h'
    linarith
   ·exact Or.inr (Or.inl h)
   ·have:=z5 (hparA H hH) h;omega
   ·exact Or.inr (Or.inr h)
  have bQ1:(6≤B.card→(Q.filter (fun w=> ¬w%2=0)).card=0)∧
    (B.card=5→(Q.filter (fun w=> ¬w%2=0)).card≤3)∧
    (B.card=4→L B→(Q.filter (fun w=> ¬w%2=0)).card≤4):=by
   refine ⟨fun h6=> ?_,fun h5=> ?_,fun h4 hBa=> ?_⟩
   ·by_contra hne
    obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
    exact K1 fB h6 (v:= -w) (fun H hH hHc hHa=>hQ1B w hw H hH hHc hHa)
   ·have:=kv fB h5 (V:=(Q.filter (fun w=> ¬w%2=0)).image Neg.neg)
     (fun v hv H hH hHc hHa=>by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
      exact hQ1B w hw H hH hHc hHa)
    rwa [card_image_of_injective _ neg_injective] at this
   ·have:=zN h4 (V:=(Q.filter (fun w=> ¬w%2=0)).image Neg.neg)
     (fun v hv=>by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
      exact hQ1B w hw B (subset_refl _) h4 hBa)
    rwa [card_image_of_injective _ neg_injective] at this
  obtain ⟨e5,e6,e7⟩:=bQ0
  obtain ⟨o6,o5,o4⟩:=bQ1
  rcases (show 6≤B.card∨B.card=5∨(B.card=4∧L B)∨
    (B.card≤4∧(B.card=4→ ¬L B)) by
    by_cases h:B.card=4∧L B
    ·exact Or.inr (Or.inr (Or.inl h))
    ·rcases (show 6≤B.card∨B.card=5∨B.card≤4 by omega) with h1| h1| h1
     ·exact Or.inl h1
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Or.inr ⟨h1,fun h4 ha=>h ⟨h4,ha⟩⟩))) with
   h| h| ⟨h,ha⟩| ⟨h,hna⟩
  ·have:=o6 h;have:=e6 (by omega);omega
  ·have:=o5 h
   rcases (show A.card=5∨A.card=6∨A.card=7 by omega) with ha| ha| ha
   ·omega
   ·have:=e6 (by omega);omega
   ·have:=e7 ha;omega
  ·have:=o4 h ha
   rcases (show A.card=6∨A.card=7 by omega) with ha'| ha'
   ·have:=e6 (by omega);omega
   ·have:=e7 ha';omega
  ·have hes:=vR eA fA (by omega) oB (by omega) h h10 hCs hk hQ1A
   rcases (show A.card=6∨A.card=7 by omega) with ha'| ha'
   ·have:=hes.1 ha';have:=e6 (by omega);omega
   ·have:=hes.2 ha';have:=e7 ha';omega
 ·
  have hQ0: ∀w∈Q.filter (fun w=>w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
    I H 3 (-w)∨I H 3 (w-c-b):=by
   intro w hw H hH hHc hHa b hb
   obtain ⟨hwQ,hwe⟩:=mem_filter.mp hw
   rcases treeA w hwQ H hH hHc hHa b hb with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (hparA H hH) h;have:=oB b hb;omega
   ·have:=z5 (hparA H hH) h;have:=oB b hb;omega
   ·have:=z5 (hparA H hH) h;omega
   ·right;exact h
  have bQ0:(5≤B.card→6≤A.card→(Q.filter (fun w=>w%2=0)).card=0)∧
    (5≤B.card→A.card=5→(Q.filter (fun w=>w%2=0)).card≤3)∧
    (B.card=4→6≤A.card→(Q.filter (fun w=>w%2=0)).card≤2∧
     (A.card=7→(Q.filter (fun w=>w%2=0)).card=0))∧
    (B.card=3→A.card=7→(Q.filter (fun w=>w%2=0)).card=0):=by
   have big:5≤B.card→ ∀w∈Q.filter (fun w=>w%2=0),∀H⊆A,H.card=4→
     L H→I H 3 (-w):=by
    intro h5 w hw H hH hHc hHa
    by_contra hn
    have:=zF hHc (C:=B) (f:=fun b=>w-c-b)
     (fun x y hxy=>by simpa using hxy) (fun b hb=>(hQ0 w hw H hH hHc hHa b hb).resolve_left hn)
    omega
   refine ⟨fun h5 h6=> ?_,fun h5 ha5=> ?_,fun h4 h6=> ?_,fun h3 h7=> ?_⟩
   ·by_contra hne
    obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
    exact K1 fA h6 (v:= -w) (fun H hH hHc hHa=>big h5 w hw H hH hHc hHa)
   ·have:=kv fA ha5 (V:=(Q.filter (fun w=>w%2=0)).image Neg.neg)
     (fun v hv H hH hHc hHa=>by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
      exact big h5 w hw H hH hHc hHa)
    rwa [card_image_of_injective _ neg_injective] at this
   ·
    have:=ku fA h6 (Q:=(Q.filter (fun w=>w%2=0)).image Neg.neg) (fun v hv=>by
     obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
     by_cases hd:(3:ℤ)∣(4*(w-c)-B.sum id)
     ·obtain ⟨s,hs⟩:=hd
      refine ⟨s,fun H hH hHc hHa=> ?_⟩
      by_cases hf:I H 3 (-w)
      ·exact Or.inl (by simpa using hf)
      ·right
       have hsub:B.image (fun b=>w-c-b)⊆H.image (fun h=>H.sum id-h):=by
        intro v hv'
        obtain ⟨b,hb,rfl⟩:=mem_image.mp hv'
        have h3:((H.card:ℤ)-1)=3:=by rw [hHc];norm_num
        obtain ⟨g,hg,he⟩:=yR (G:=H)
         (by rw [h3];exact (hQ0 w hw H hH hHc hHa b hb).resolve_left hf)
        exact mem_image.mpr ⟨g,hg,he.symm⟩
       have hcB:(B.image (fun b=>w-c-b)).card=4:=by
        rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy),h4]
       have hcH:(H.image (fun h=>H.sum id-h)).card=4:=by
        rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy),hHc]
       have heq:=eq_of_subset_of_card_le hsub (by omega)
       have hs1:=congrArg (fun S=>S.sum id) heq
       rw [y8,y8,h4,hHc] at hs1
       push_cast at hs1
       linarith
     ·refine ⟨0,fun H hH hHc hHa=> ?_⟩
      by_cases hf:I H 3 (-w)
      ·exact Or.inl (by simpa using hf)
      ·exfalso
       apply hd
       have hsub:B.image (fun b=>w-c-b)⊆H.image (fun h=>H.sum id-h):=by
        intro v hv'
        obtain ⟨b,hb,rfl⟩:=mem_image.mp hv'
        have h3:((H.card:ℤ)-1)=3:=by rw [hHc];norm_num
        obtain ⟨g,hg,he⟩:=yR (G:=H)
         (by rw [h3];exact (hQ0 w hw H hH hHc hHa b hb).resolve_left hf)
        exact mem_image.mpr ⟨g,hg,he.symm⟩
       have hcB:(B.image (fun b=>w-c-b)).card=4:=by
        rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy),h4]
       have hcH:(H.image (fun h=>H.sum id-h)).card=4:=by
        rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy),hHc]
       have heq:=eq_of_subset_of_card_le hsub (by omega)
       have hs1:=congrArg (fun S=>S.sum id) heq
       rw [y8,y8,h4,hHc] at hs1
       push_cast at hs1
       exact ⟨H.sum id,by linarith⟩)
    rwa [card_image_of_injective _ neg_injective] at this
   ·exact kM eA fA h7 oB h3 (c:=c) hQ0
  have hQ1A: ∀w∈Q.filter (fun w=> ¬w%2=0),∀H⊆A,H.card=4→L H→ ∀b∈B,
    w-b= -H.sum id∨I H (-2) (w+b)∨w-c=H.sum id:=by
   intro w hw H hH hHc hHa b hb
   obtain ⟨hwQ,hwo⟩:=mem_filter.mp hw
   rcases treeA w hwQ H hH hHc hHa b hb with h| h| h| h| h
   ·have:=z5 (hparA H hH) h;omega
   ·left
    have h':=yd h
    have h4: -(-4:ℤ)=(H.card:ℤ):=by rw [hHc];norm_num
    rw [h4] at h'
    have:=zZ h'
    linarith
   ·exact Or.inr (Or.inl h)
   ·right;right;exact zZ (G:=H) (by rw [hHc];exact h)
   ·have:=z5 (hparA H hH) h;have:=oB b hb;omega
  have bQ1:(∃H⊆B,H.card=4∧L H)→(Q.filter (fun w=> ¬w%2=0)).card≤5:=by
   rintro ⟨H,hH,hHc,hHa⟩
   refine ys hHc (e:=c+H.sum id) (fun v hv=> ?_)
   obtain ⟨hwQ,hwo⟩:=mem_filter.mp hv
   rcases treeB v hwQ H hH hHc hHa a0 ha0 with h| h| h| h| h
   ·left;simpa using yd h
   ·have:=z5 (hparB H hH) h;have:=eA a0 ha0;omega
   ·have:=z5 (hparB H hH) h;have:=eA a0 ha0;omega
   ·right;have:=zZ (G:=H) (by rw [hHc];exact h);linarith
   ·have:=z5 (hparB H hH) h;have:=eA a0 ha0;omega
  obtain ⟨p1,p2,p3,p4⟩:=bQ0
  rcases (show 5≤B.card∨(B.card=4∧L B)∨
    (B.card≤4∧(B.card=4→ ¬L B)) by
    by_cases h:B.card=4∧L B
    ·exact Or.inr (Or.inl h)
    ·rcases (show 5≤B.card∨B.card≤4 by omega) with h1| h1
     ·exact Or.inl h1
     ·exact Or.inr (Or.inr ⟨h1,fun h4 ha=>h ⟨h4,ha⟩⟩)) with
   h| ⟨h,ha⟩| ⟨h,hna⟩
  ·have:=bQ1 (hBaff (Or.inl h))
   rcases (show A.card=5∨6≤A.card by omega) with ha| ha
   ·have:=p2 h ha;omega
   ·have:=p1 h ha;omega
  ·have:=bQ1 (hBaff (Or.inr ⟨h,ha⟩))
   rcases (show A.card=6∨A.card=7 by omega) with ha'| ha'
   ·have:=(p3 h (by omega)).1;omega
   ·have:=(p3 h (by omega)).2 ha';omega
  ·have hes:=vS eA fA (by omega) oB (by omega) h hna h10 hc hQ1A
   rcases (show A.card=6∨A.card=7 by omega) with ha'| ha'
   ·
    have h4:B.card=4:=by omega
    have:=hes.1 ha'
    have z:(Q.filter (fun w=>w%2=0)).card=0:=by
     by_contra hne
     obtain ⟨w,hw⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
     refine K1 fA (by omega) (v:= -w) (fun H hH hHc hHa=> ?_)
     by_contra hn
     apply hna h4
     have hsub:B.image (fun b=>w-c-b)⊆H.image (fun h=>H.sum id-h):=by
      intro v hv'
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hv'
      have h3:((H.card:ℤ)-1)=3:=by rw [hHc];norm_num
      obtain ⟨g,hg,he⟩:=yR (G:=H)
       (by rw [h3];exact (hQ0 w hw H hH hHc hHa b hb).resolve_left hn)
      exact mem_image.mpr ⟨g,hg,he.symm⟩
     have heq:=eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ (fun x y hxy=>by simpa using hxy),
       card_image_of_injective _ (fun x y hxy=>by simpa using hxy),h4,hHc])
     have hB:B=H.image (zX (w-c-H.sum id) 1):=by
      ext x
      constructor
      ·intro hx
       have:w-c-x∈H.image (fun h=>H.sum id-h):=heq▸mem_image_of_mem _ hx
       obtain ⟨g,hg,he⟩:=mem_image.mp this
       exact mem_image.mpr ⟨g,hg,by simp only [zX];linarith⟩
      ·intro hx
       obtain ⟨g,hg,rfl⟩:=mem_image.mp hx
       have:H.sum id-g∈B.image (fun b=>w-c-b):=heq.symm▸mem_image_of_mem _ hg
       obtain ⟨b,hb,he⟩:=mem_image.mp this
       have:zX (w-c-H.sum id) 1 g=b:=by simp only [zX];linarith
       rw [this];exact hb
     rw [hB]
     exact (zd one_ne_zero).mpr hHa
    omega
   ·have:=hes.2 ha'
    rcases (show B.card=4∨B.card=3 by omega) with h4| h3
    ·have:=(p3 h4 (by omega)).2 ha';omega
    ·have:=p4 h3 ha';omega
theorem kd {X P U:Finset ℤ} (hX:Free 6 X) (h10:10≤X.card) (hU:U.Nonempty)
  (hU5:U.card≤5)
  (hP: ∀p∈P,∀u∈U,∀G⊆X,G.card=5→L G→I G (-3) p∨I G 4 (p-u)):
  P.card+X.card+U.card≤24:=by
 obtain ⟨u,hu⟩:=hU
 obtain ⟨A,B,r,s,hs,eA,oB,hAne,hBne,hle,hcard,hXAB,hfree⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=hfree 5 hX
 have cA:=z8 fA
 have hs0:s≠0:=hs.ne'
 have hdAB:Disjoint A B:=disjoint_left.mpr fun x hx hx'=>by
  have:=eA x hx;have:=oB x hx';omega
 have hABc:(A∪B).card=X.card:=by rw [card_union_of_disjoint hdAB];omega
 have fAB:Free 6 (A∪B):=(yi hs0).mp (hXAB▸hX)
 obtain ⟨H0,hH0,hH0c,hH0a⟩:=zn (by omega:5≤A.card)
 obtain ⟨b0,hb0⟩:=hBne
 obtain ⟨hb0H,hG0a⟩:=zc (a:=b0) (c:=0)
  (fun x hx=>by have:=eA x (hH0 hx);omega) (by have:=oB b0 hb0;omega) hH0a
 have hG0:insert b0 H0⊆A∪B:=
  insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left)
 have hG0c:(insert b0 H0).card=5:=by rw [card_insert_of_notMem hb0H,hH0c]
 have img: ∀p∈P,∀u'∈U,∀G⊆A∪B,G.card=5→L G→
   (∃w,p= -3*r+s*w∧I G (-3) w)∨
    (∃t,p-u'=4*r+s*t∧I G 4 t):=by
  intro p hp u' hu' G hG hGc hGa
  have hGX:G.image (zX r s)⊆X:=by rw [hXAB];exact image_subset_image hG
  rcases hP p hp u' hu' _ hGX (by rw [z4 hs0,hGc])
   ((zd hs0).mpr hGa) with h| h
  ·left
   obtain ⟨w,hw,hf⟩:=(z9 hs0).mp h
   exact ⟨w,by linarith,hf⟩
  ·right
   obtain ⟨t,ht,hf⟩:=(z9 hs0).mp h
   exact ⟨t,by linarith,hf⟩
 have hP1: ∀p∈P,s∣p+3*r:=by
  intro p hp
  by_contra hnd
  have opt2: ∀G⊆A∪B,G.card=5→L G→ ∃t,p-u=4*r+s*t∧I G 4 t:=by
   intro G hG hGc hGa
   rcases img p hp u hu G hG hGc hGa with ⟨w,hw,-⟩| h
   ·exact absurd ⟨w,by linarith⟩ hnd
   ·exact h
  obtain ⟨t,ht,-⟩:=opt2 _ hG0 hG0c hG0a
  refine qC fAB (by omega) (t:=t) (fun G hG hGc hGa=> ?_)
  obtain ⟨t',ht',hf⟩:=opt2 G hG hGc hGa
  have:t'=t:=mul_left_cancel₀ hs0 (by linarith)
  rwa [this] at hf
 by_cases hc: ∀u'∈U,s∣u'+7*r
 ·
  have hcu: ∀u'∈U,s*((u'+7*r)/s)=u'+7*r:=
   fun u' hu'=>Int.mul_ediv_cancel' (hc u' hu')
  have key: ∀p∈P,p= -3*r+s*((p+3*r)/s)∧ ∀u'∈U,
    ∀G⊆A∪B,G.card=5→L G→
     I G (-3) ((p+3*r)/s)∨I G 4 ((p+3*r)/s-(u'+7*r)/s):=by
   intro p hp
   have hpw:s*((p+3*r)/s)=p+3*r:=Int.mul_ediv_cancel' (hP1 p hp)
   refine ⟨by linarith,fun u' hu' G hG hGc hGa=> ?_⟩
   have hc':=hcu u' hu'
   rcases img p hp u' hu' G hG hGc hGa with ⟨w,hw,hf⟩| ⟨t,ht,hf⟩
   ·left
    have:w=(p+3*r)/s:=mul_left_cancel₀ hs0 (by linarith)
    rwa [←this]
   ·right
    have:t=(p+3*r)/s-(u'+7*r)/s:=
     mul_left_cancel₀ hs0 (by rw [mul_sub];linarith)
    rwa [←this]
  have hQc:(P.image (fun p=>(p+3*r)/s)).card=P.card:=by
   refine card_image_of_injOn (fun p hp p' hp' he=> ?_)
   have h1:=(key p hp).1
   have h2:=(key p' hp').1
   rw [he] at h1
   linarith
  have hCc:(U.image (fun u'=>(u'+7*r)/s)).card=U.card:=by
   refine card_image_of_injOn (fun u' hu' u'' hu'' he=> ?_)
   have h1:=hcu u' hu'
   have h2:=hcu u'' hu''
   rw [he] at h1
   linarith
  have:=kK eA oB fA fB hle ⟨b0,hb0⟩ (by omega)
   (Cs:=U.image (fun u'=>(u'+7*r)/s)) ⟨_,mem_image_of_mem _ hu⟩ (by rw [hCc];omega)
   (Q:=P.image (fun p=>(p+3*r)/s)) (fun c hc' w hw G hG hGc hGa=>by
    obtain ⟨u',hu',rfl⟩:=mem_image.mp hc'
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hw
    exact (key p hp).2 u' hu' G hG hGc hGa)
  rw [hQc,hCc] at this
  omega
 ·
  push_neg at hc
  obtain ⟨u1,hu1,hn1⟩:=hc
  have htau: ∀p∈P,∀G⊆X,G.card=5→L G→I G (-3) p:=by
   intro p hp G hG hGc hGa
   rcases hP p hp u1 hu1 G hG hGc hGa with h| h
   ·exact h
   ·exfalso
    obtain ⟨G',hG',rfl⟩:=zt (hXAB▸hG)
    obtain ⟨t,ht,-⟩:=(z9 hs0).mp h
    obtain ⟨k,hk⟩:=hP1 p hp
    exact hn1 ⟨k-t,by linarith⟩
  have:=(wl hX (by omega) htau).1
  omega
lemma yf {H:Finset ℤ} {c:ℤ} (hH: ∀x∈H,x%2=c%2) (hc:H.card=4):
  H.sum id%2=0:=by
 have hf:I H (H.card:ℤ) (H.sum id):=
  ⟨H,subset_refl _, ∅,empty_subset _,disjoint_empty_right _,by simp,by simp⟩
 have:=z5 hH hf
 rw [hc] at this
 push_cast at this
 omega
lemma qO {X:Finset ℤ} (hX:Free 6 X) (h12:12≤X.card) {v σ:ℤ}
  (h: ∀G⊆X,G.card=5→L G→I G 4 v∨G.sum id=σ):False:=by
 obtain ⟨A,B,r,s,hs,eA,oB,hAne,hBne,hle,hcard,hXAB,hfree⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=hfree 5 hX
 have cA:=z8 fA
 have hs0:s≠0:=hs.ne'
 have hparA: ∀H⊆A,∀x∈H,x%2=0%2:=fun H hH x hx=>by
  have:=eA x (hH hx);omega
 have hparB: ∀H⊆B,∀x∈H,x%2=1%2:=fun H hH x hx=>by
  have:=oB x (hH hx);omega
 have img: ∀G⊆A∪B,G.card=5→L G→
   (∃g∈G,v-4*r=s*(G.sum id-g))∨5*r+s*G.sum id=σ:=by
  intro G hG hGc hGa
  have hGX:G.image (zX r s)⊆X:=by rw [hXAB];exact image_subset_image hG
  rcases h _ hGX (by rw [z4 hs0,hGc]) ((zd hs0).mpr hGa) with
   hf| hf
  ·left
   obtain ⟨t,ht,hft⟩:=(z9 hs0).mp hf
   have h4:((G.card:ℤ)-1)=4:=by rw [hGc];norm_num
   obtain ⟨g,hg,hge⟩:=yR (G:=G) (by rw [h4];exact hft)
   exact ⟨g,hg,by rw [←hge];linarith⟩
  ·right
   rw [zk hs0,hGc] at hf
   push_cast at hf
   linarith
 have kill: ∀Y Z:Finset ℤ,Disjoint Y Z→5≤Y.card→5≤Z.card→
   (∀H⊆Y,H.card=4→L H→ ∀z∈Z,
    ∃g∈insert z H,v-4*r=s*((insert z H).sum id-g))→False:=by
  intro Y Z hYZ hY5 hZ5 hall
  have key: ∀H⊆Y,H.card=4→L H→v-4*r=s*H.sum id:=by
   intro H hH hHc hHa
   by_contra hne
   have hsub:Z⊆H.image (fun h=>(v-4*r)/s-H.sum id+h):=by
    intro z hz
    have hzH:z∉H:=fun hz'=>disjoint_left.mp hYZ (hH hz') hz
    obtain ⟨g,hg,hge⟩:=hall H hH hHc hHa z hz
    rw [sum_insert hzH,id_eq] at hge
    rcases mem_insert.mp hg with rfl| hgH
    ·exact absurd (by rw [hge];ring) hne
    ·have hdiv:s∣v-4*r:=⟨z+H.sum id-g,hge⟩
     have hq:=Int.mul_ediv_cancel' hdiv
     have h1:s*((v-4*r)/s)=s*(z+H.sum id-g):=by rw [hq,hge]
     have h2:=mul_left_cancel₀ hs0 h1
     exact mem_image.mpr ⟨g,hgH,by linarith⟩
   have:=(card_le_card hsub).trans card_image_le
   omega
  obtain ⟨H1,hH1,H2,hH2,hH1c,hH2c,hH1a,hH2a,hne⟩:=zy hY5
  have k1:=key H1 hH1 hH1c hH1a
  have k2:=key H2 hH2 hH2c hH2a
  exact hne (mul_left_cancel₀ hs0 (by linarith))
 have hdAB:Disjoint A B:=disjoint_left.mpr fun x hx hx'=>by
  have:=eA x hx;have:=oB x hx';omega
 have treeA: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   insert b H⊆A∪B∧(insert b H).card=5∧L (insert b H)∧b∉H:=by
  intro H hH hHc hHa b hb
  obtain ⟨hbH,hGa⟩:=zc (a:=b) (hparA H hH) (by have:=oB b hb;omega) hHa
  exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
   by rw [card_insert_of_notMem hbH,hHc],hGa,hbH⟩
 have treeB: ∀H⊆B,H.card=4→L H→ ∀a∈A,
   insert a H⊆A∪B∧(insert a H).card=5∧L (insert a H)∧a∉H:=by
  intro H hH hHc hHa a ha
  obtain ⟨haH,hGa⟩:=zc (a:=a) (hparB H hH) (by have:=eA a ha;omega) hHa
  exact ⟨insert_subset (mem_union_left _ ha) (hH.trans subset_union_right),
   by rw [card_insert_of_notMem haH,hHc],hGa,haH⟩
 by_cases hσ: ∃H⊆A,H.card=4∧L H∧ ∃b∈B,5*r+s*(insert b H).sum id=σ
 ·
  obtain ⟨H0,hH0,hH0c,hH0a,b0,hb0,hs0'⟩:=hσ
  refine kill B A hdAB.symm (by omega) (by omega) (fun H hH hHc hHa a ha=> ?_)
  obtain ⟨hs1,hc1,ha1,haH⟩:=treeB H hH hHc hHa a ha
  rcases img _ hs1 hc1 ha1 with h1| h1
  ·exact h1
  ·exfalso
   obtain ⟨-,-,-,hbH0⟩:=treeA H0 hH0 hH0c hH0a b0 hb0
   rw [sum_insert haH,id_eq] at h1
   rw [sum_insert hbH0,id_eq] at hs0'
   have e1:=yf (hparB H hH) hHc
   have e2:=yf (hparA H0 hH0) hH0c
   have e3:=eA a ha
   have e4:=oB b0 hb0
   have h2:s*(a+H.sum id)=s*(b0+H0.sum id):=by linear_combination h1-hs0'
   have h3:=mul_left_cancel₀ hs0 h2
   omega
 ·push_neg at hσ
  refine kill A B hdAB (by omega) (by omega) (fun H hH hHc hHa b hb=> ?_)
  obtain ⟨hs1,hc1,ha1,-⟩:=treeA H hH hHc hHa b hb
  rcases img _ hs1 hc1 ha1 with h1| h1
  ·exact h1
  ·exact absurd h1 (hσ H hH hHc hHa b hb)
lemma xn (a b c d e f:ℤ):({a,b,c,d,e,f}:Finset ℤ).card≤6:=by
 have:({a,b,c,d,e,f}:Finset ℤ)=[a,b,c,d,e,f].toFinset:=by simp
 rw [this];exact List.toFinset_card_le _
def zD (a1 a2 a3 b:ℤ):Finset ℤ:=
 {-(2*a1+(2*b+1)),-(2*a2+(2*b+1)),-(2*a3+(2*b+1)),
  2*a1-2*a2-2*a3-(2*b+1),2*a2-2*a1-2*a3-(2*b+1),
  2*a3-2*a1-2*a2-(2*b+1),(2*b+1)-2*a1-2*a2-2*a3}
lemma v7 {a1 a2 a3 b1 b2:ℤ} (h12:a1<a2) (h23:a2<a3) (hb:b1<b2):
  (zD a1 a2 a3 b1∩zD a1 a2 a3 b2).card≤6:=by
 by_contra hc
 push_neg at hc
 have c1:(zD a1 a2 a3 b1).card≤7:=zs _ _ _ _ _ _ _
 have c2:(zD a1 a2 a3 b2).card≤7:=zs _ _ _ _ _ _ _
 have e1:zD a1 a2 a3 b1∩zD a1 a2 a3 b2=zD a1 a2 a3 b1:=
  eq_of_subset_of_card_le inter_subset_left (by omega)
 have e2:zD a1 a2 a3 b1∩zD a1 a2 a3 b2=zD a1 a2 a3 b2:=
  eq_of_subset_of_card_le inter_subset_right (by omega)
 have m1:2*a3-2*a1-2*a2-(2*b1+1)∈zD a1 a2 a3 b2:=by
  rw [←e2,e1];simp [zD]
 have m2:2*a1-2*a2-2*a3-(2*b2+1)∈zD a1 a2 a3 b1:=by
  rw [←e1,e2];simp [zD]
 simp only [zD,mem_insert,mem_singleton] at m1 m2
 have e1:2*a3=b1+b2+1:=by clear m2;omega
 have e2:2*a1=b1+b2+1:=by clear m1;omega
 omega
lemma zK {a1 a2 a3 b w:ℤ} (h12:a1≠a2) (h13:a1≠a3) (h23:a2≠a3)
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
lemma wX {b1 b2 b3 a w:ℤ} (h12:b1≠b2) (h13:b1≠b3) (h23:b2≠b3)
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
lemma vG {a1 a2 a3 b1 b2:ℤ} (h12:a1<a2) (h23:a2<a3) (hb:b1<b2)
  {W:Finset ℤ}
  (hW: ∀w∈W,I {2*a1,2*a2,2*a3,2*b1+1} (-2) w∧
   I {2*a1,2*a2,2*a3,2*b2+1} (-2) w):W.card≤9:=by
 have hsub:W⊆({-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)}:Finset ℤ)∪
   (zD a1 a2 a3 b1∩zD a1 a2 a3 b2):=by
  intro w hw
  obtain ⟨f1,f2⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  rcases Int.emod_two_eq_zero_or_one w with he| ho
  ·refine mem_union_left _ ?_
   rcases s1.1 he with h| h| h<;>(rw [h];simp)
  ·exact mem_union_right _ (mem_inter.mpr ⟨s1.2 ho,s2.2 ho⟩)
 have:=card_le_card hsub
 have:=card_union_le ({-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)}:Finset ℤ)
  (zD a1 a2 a3 b1∩zD a1 a2 a3 b2)
 have:=zG (-(2*a1+2*a2)) (-(2*a1+2*a3)) (-(2*a2+2*a3))
 have:=v7 h12 h23 hb
 omega
lemma kb {e1 e2 e3 e4 y:ℤ} (h12:e1<e2) (h23:e2<e3) (h34:e3<e4)
  (hrel:e1+e4=e2+e3) {W:Finset ℤ}
  (hW: ∀w∈W,I {2*e1,2*e2,2*e3,2*y+1} (-2) w∧
   I {2*e1,2*e2,2*e4,2*y+1} (-2) w):W.card≤9:=by
 have hsub:W⊆({-(2*e1+2*e2),-(2*e2+2*e3)}:Finset ℤ)∪zD e1 e2 e3 y:=by
  intro w hw
  obtain ⟨f1,f2⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  rcases Int.emod_two_eq_zero_or_one w with he| ho
  ·refine mem_union_left _ ?_
   have k2:=s2.1 he
   rcases s1.1 he with h| h| h
   ·rw [h];simp
   ·exfalso;omega
   ·rw [h];simp
  ·exact mem_union_right _ (s1.2 ho)
 have:=card_le_card hsub
 have:=card_union_le ({-(2*e1+2*e2),-(2*e2+2*e3)}:Finset ℤ) (zD e1 e2 e3 y)
 have:({-(2*e1+2*e2),-(2*e2+2*e3)}:Finset ℤ).card≤2:=card_le_two
 have:=zs (-(2*e1+(2*y+1))) (-(2*e2+(2*y+1)))
  (-(2*e3+(2*y+1))) (2*e1-2*e2-2*e3-(2*y+1))
  (2*e2-2*e1-2*e3-(2*y+1)) (2*e3-2*e1-2*e2-(2*y+1))
  ((2*y+1)-2*e1-2*e2-2*e3)
 simp only [zD] at*
 omega
lemma vF {e1 e2 e3 e4 y1 y2:ℤ} (h12:e1<e2) (h23:e2<e3) (h34:e3<e4)
  (hrel:e1+e4=e2+e3) (hy:y1<y2) {W:Finset ℤ}
  (hW: ∀w∈W,I {2*e1,2*e2,2*e3,2*y1+1} (-2) w∧
   I {2*e1,2*e2,2*e3,2*y2+1} (-2) w∧
   I {2*e1,2*e2,2*e4,2*y1+1} (-2) w∧
   I {2*e1,2*e3,2*e4,2*y1+1} (-2) w):W.card≤7:=by
 have hsub:W⊆({-(2*e2+2*e3)}:Finset ℤ)∪
   (zD e1 e2 e3 y1∩zD e1 e2 e3 y2):=by
  intro w hw
  obtain ⟨f1,f2,f3,f4⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  have s3:=zK (by omega) (by omega) (by omega) f3
  have s4:=zK (by omega) (by omega) (by omega) f4
  rcases Int.emod_two_eq_zero_or_one w with he| ho
  ·refine mem_union_left _ ?_
   have k3:=s3.1 he
   have k4:=s4.1 he
   rcases s1.1 he with h| h| h
   ·exfalso;clear k3;omega
   ·exfalso;clear k4;omega
   ·rw [h];simp
  ·exact mem_union_right _ (mem_inter.mpr ⟨s1.2 ho,s2.2 ho⟩)
 have:=card_le_card hsub
 have:=card_union_le ({-(2*e2+2*e3)}:Finset ℤ) (zD e1 e2 e3 y1∩zD e1 e2 e3 y2)
 rw [card_singleton] at this
 have:=v7 h12 h23 hy
 omega
def zh (u α β κ:ℤ):Finset ℤ:=
 {u,u+α,u+2*α,u+α+β,u+2*α+β,u+2*α+2*β,κ-u}
lemma vm {u α β κ:ℤ} (h:α=β):(zh u α β κ).card≤6:=by
 refine (card_le_card (s:=zh u α β κ)
  (t:={u,u+α,u+2*α,u+2*α+β,u+2*α+2*β,κ-u})
  (fun x hx=> ?_)).trans (xn _ _ _ _ _ _)
 simp only [zh,mem_insert,mem_singleton] at hx⊢
 omega
lemma wU {u α β κ:ℤ} (h:κ-u=u+2*α+2*β):(zh u α β κ).card≤6:=by
 refine (card_le_card (s:=zh u α β κ)
  (t:={u,u+α,u+2*α,u+α+β,u+2*α+β,u+2*α+2*β})
  (fun x hx=> ?_)).trans (xn _ _ _ _ _ _)
 simp only [zh,mem_insert,mem_singleton] at hx⊢
 omega
lemma wV {u α β κ:ℤ} (h:κ-u=u):(zh u α β κ).card≤6:=by
 refine (card_le_card (s:=zh u α β κ)
  (t:={u,u+α,u+2*α,u+α+β,u+2*α+β,u+2*α+2*β})
  (fun x hx=> ?_)).trans (xn _ _ _ _ _ _)
 simp only [zh,mem_insert,mem_singleton] at hx⊢
 omega
lemma vJ {u1 u3 α β κ:ℤ} (hα:0<α) (hβ:0<β) (h13:u3<u1) (hαβ:α≠β)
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
 have hd1:u1-u3=α∨u1-u3=2*α∨u1-u3=α+β∨u1-u3=2*α+β∨
   u1-u3=2*α+2*β:=by clear F2 F3 F4 F5 G1 G2 G4;omega
 have hd2:u1-u3=2*α+2*β∨u1-u3=α+2*β∨u1-u3=2*β∨
   u1-u3=α+β∨u1-u3=β:=by clear F1 F2 F3 F4 F5 G2 G4;omega
 have hd:u1-u3=α+β∨u1-u3=2*α+2*β∨(u1-u3=α∧α=2*β)∨
   (u1-u3=2*α∧(β=2*α∨α=2*β))∨(u1-u3=2*α+β∧β=2*α):=by
  clear F1 F2 F3 F4 F5 G1 G2 G4;omega
 clear F1 G1 hd1 hd2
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
lemma vl {u1 u2 u3 α β κ:ℤ} (hα:0<α) (hβ:0<β) (h12:u2<u1)
  (h23:u3<u2):
  (zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ).card≤5:=by
 by_contra hc
 push Not at hc
 have c1:(zh u1 α β κ).card≤7:=zs _ _ _ _ _ _ _
 have c3:(zh u3 α β κ).card≤7:=zs _ _ _ _ _ _ _
 have hM:u1+2*α+2*β∉zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ:=fun hm↦by
  linarith [wG hα hβ (mem_inter.mp (mem_inter.mp hm).1).2 (.inr (by linarith)),
   wG hα hβ (mem_inter.mp hm).2 (.inr (by linarith))]
 have hm:u3∉zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ:=fun hm↦by
  linarith [wG hα hβ (mem_inter.mp (mem_inter.mp hm).1).1 (.inl (h23.trans h12)),
   wG hα hβ (mem_inter.mp (mem_inter.mp hm).1).2 (.inl h23)]
 obtain ⟨m1,m2,m3,m4,m5,hM1,m7⟩:=qa u1 α β κ
 obtain ⟨hm3,n2,-,n4,-,n6,n7⟩:=qa u3 α β κ
 have e1:zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ=
   (zh u1 α β κ).erase (u1+2*α+2*β):=by
  apply eq_of_subset_of_card_le
  ·intro x hx
   exact mem_erase.mpr ⟨by rintro rfl;exact hM hx,(mem_inter.mp (mem_inter.mp hx).1).1⟩
  ·rw [card_erase_of_mem hM1];omega
 have e3:zh u1 α β κ∩zh u2 α β κ∩zh u3 α β κ=
   (zh u3 α β κ).erase u3:=by
  apply eq_of_subset_of_card_le
  ·intro x hx
   exact mem_erase.mpr ⟨by rintro rfl;exact hm hx,(mem_inter.mp hx).2⟩
  ·rw [card_erase_of_mem hm3];omega
 have s1:7≤(zh u1 α β κ).card:=by
  have:=congrArg card e1;rw [card_erase_of_mem hM1] at this;omega
 have s3:7≤(zh u3 α β κ).card:=by
  have:=congrArg card e3;rw [card_erase_of_mem hm3] at this;omega
 have hαβ:α≠β:=fun h=>by have:=vm (u:=u1) (κ:=κ) h;omega
 have hx1:κ-u1≠u1+2*α+2*β:=fun h=>by have:=wU h;omega
 have hx3:κ-u3≠u3:=fun h=>by have:=wV (α:=α) (β:=β) h;omega
 have t13: ∀p∈zh u1 α β κ,p≠u1+2*α+2*β→p∈zh u3 α β κ∧p≠u3:=by
  intro p hp hne
  have:p∈(zh u3 α β κ).erase u3:=by rw [←e3,e1];exact mem_erase.mpr ⟨hne,hp⟩
  exact ⟨(mem_erase.mp this).2,(mem_erase.mp this).1⟩
 have t31: ∀p∈zh u3 α β κ,p≠u3→p∈zh u1 α β κ∧p≠u1+2*α+2*β:=by
  intro p hp hne
  have:p∈(zh u1 α β κ).erase (u1+2*α+2*β):=by
   rw [←e1,e3];exact mem_erase.mpr ⟨hne,hp⟩
  exact ⟨(mem_erase.mp this).2,(mem_erase.mp this).1⟩
 have k1:=(t13 _ m7 hx1).2
 have k3:=(t31 _ n7 hx3).2
 have F1:=(t13 _ m1 (ne_of_lt (by linarith))).1
 have F2:=(t13 _ m2 (ne_of_lt (by linarith))).1
 have F3:=(t13 _ m3 (ne_of_lt (by linarith))).1
 have F4:=(t13 _ m4 (ne_of_lt (by linarith))).1
 have F5:=(t13 _ m5 (ne_of_lt (by linarith))).1
 have G1:=(t31 _ n6 (ne_of_gt (by linarith))).1
 have G2:=(t31 _ n2 (ne_of_gt (by linarith))).1
 have G4:=(t31 _ n4 (ne_of_gt (by linarith))).1
 clear t13 t31 e1 e3 s1 s3 hc c1 c3 hM hm hM1 hm3
 simp only [zh,mem_insert,mem_singleton] at F1 F2 F3 F4 F5 G1 G2 G4
 exact vJ hα hβ (h23.trans h12) hαβ k1 k3 F1 F2 F3 F4 F5 G1 G2 G4
lemma qG {a1 a2 a3 b1 b2 b3:ℤ} (h12:a1<a2) (h23:a2<a3) (g12:b1<b2)
  (g23:b2<b3) {W:Finset ℤ}
  (hW: ∀w∈W,I {2*a1,2*a2,2*a3,2*b1+1} (-2) w∧
   I {2*a1,2*a2,2*a3,2*b2+1} (-2) w∧
   I {2*a1,2*a2,2*a3,2*b3+1} (-2) w∧
   I {2*b1+1,2*b2+1,2*b3+1,2*a1} (-2) w):W.card≤7:=by
 set EC:Finset ℤ:={-(2*a1+2*a2),-(2*a1+2*a3),-(2*a2+2*a3)} with hEC
 set EO:Finset ℤ:={-((2*b1+1)+(2*b2+1)),-((2*b1+1)+(2*b3+1)),
  -((2*b2+1)+(2*b3+1))} with hEO
 set m0:=2*a1-2*a2-2*a3 with hm0
 set α:=2*a2-2*a1 with hα
 set β:=2*a3-2*a2 with hβ
 set κ:= -(4*a1) with hκ
 have hE:(EC∩EO).card≤2:=by
  by_contra hc
  push_neg at hc
  have cE:EC.card≤3:=zG _ _ _
  have e:EC∩EO=EC:=eq_of_subset_of_card_le inter_subset_left (by omega)
  have m1: -(2*a1+2*a2)∈EO:=by
   have: -(2*a1+2*a2)∈EC∩EO:=by rw [e];simp [hEC]
   exact (mem_inter.mp this).2
  have m2: -(2*a1+2*a3)∈EO:=by
   have: -(2*a1+2*a3)∈EC∩EO:=by rw [e];simp [hEC]
   exact (mem_inter.mp this).2
  have m3: -(2*a2+2*a3)∈EO:=by
   have: -(2*a2+2*a3)∈EC∩EO:=by rw [e];simp [hEC]
   exact (mem_inter.mp this).2
  simp only [hEO,mem_insert,mem_singleton] at m1 m2 m3
  omega
 have hO:=vl (u1:= -(2*b1+1)) (u2:= -(2*b2+1)) (u3:= -(2*b3+1))
  (α:=α) (β:=β) (κ:=κ) (by omega) (by omega) (by omega) (by omega)
 have hsub:W⊆(EC∩EO)∪
   ((zh (-(2*b1+1)) α β κ∩zh (-(2*b2+1)) α β κ∩
    zh (-(2*b3+1)) α β κ).image (· +m0)):=by
  intro w hw
  obtain ⟨f1,f2,f3,f4⟩:=hW w hw
  have s1:=zK (by omega) (by omega) (by omega) f1
  have s2:=zK (by omega) (by omega) (by omega) f2
  have s3:=zK (by omega) (by omega) (by omega) f3
  rcases Int.emod_two_eq_zero_or_one w with he| ho
  ·refine mem_union_left _ (mem_inter.mpr ⟨?_, ?_⟩)
   ·rcases s1.1 he with h| h| h<;>(rw [h];simp [hEC])
   ·rcases wX (by omega) (by omega) (by omega) f4 he with h| h| h<;>
     (rw [h];simp [hEO])
  ·exact mem_union_right _ (mem_image.mpr ⟨w-m0,mem_inter.mpr ⟨mem_inter.mpr
    ⟨xH (s1.2 ho),xH (s2.2 ho)⟩,xH (s3.2 ho)⟩,by ring⟩)
 have:=card_le_card hsub
 have:=card_union_le (EC∩EO) ((zh (-(2*b1+1)) α β κ∩
  zh (-(2*b2+1)) α β κ∩zh (-(2*b3+1)) α β κ).image (· +m0))
 have:=card_image_le (s:=zh (-(2*b1+1)) α β κ∩zh (-(2*b2+1)) α β κ∩
  zh (-(2*b3+1)) α β κ) (f:=(· +m0))
 omega
theorem vy {Y Z:Finset ℤ} (fY:Free 5 Y) (hY5:5≤Y.card)
  (hZ: ∀z∈Z,∀H⊆Y,H.card=4→L H→I H (-2) z):
  Z.card≤9∧(6≤Y.card→Z.card≤7):=by
 obtain ⟨C,O,r,q,hq,eC,oO,hCne,hOne,hle,hcard,hY,hfree⟩:=
  zp (by omega:2≤Y.card)
 obtain ⟨fC,-⟩:=hfree 4 fY
 have cC:=zg fC
 have hq0:q≠0:=hq.ne'
 have hdCO:Disjoint C O:=disjoint_left.mpr fun x hx hx'=>by
  have:=eC x hx;have:=oO x hx';omega
 have key: ∀z∈Z,∀H⊆C∪O,H.card=4→L H→
   ∃w,z= -2*r+q*w∧I H (-2) w:=by
  intro z hz H hH hHc hHa
  have hHY:H.image (zX r q)⊆Y:=by rw [hY];exact image_subset_image hH
  obtain ⟨w,hw,hf⟩:=(z9 hq0).mp
   (hZ z hz _ hHY (by rw [z4 hq0,hHc]) ((zd hq0).mpr hHa))
  exact ⟨w,by linarith,hf⟩
 obtain ⟨H0,hH0,hH0c,hH0a⟩:=zn (X:=C∪O)
  (by rw [card_union_of_disjoint hdCO];omega)
 have hdiv: ∀z∈Z,q∣z+2*r:=fun z hz=>by
  obtain ⟨w,hw,-⟩:=key z hz H0 hH0 hH0c hH0a
  exact ⟨w,by rw [hw];ring⟩
 set W:=Z.image (fun z=>(z+2*r)/q) with hWdef
 have hWc:W.card=Z.card:=by
  refine card_image_of_injOn (fun z hz z' hz' he=> ?_)
  have h1:=Int.mul_ediv_cancel' (hdiv z hz)
  have h2:=Int.mul_ediv_cancel' (hdiv z' hz')
  rw [he] at h1
  linarith
 have hW: ∀w∈W,∀H⊆C∪O,H.card=4→L H→I H (-2) w:=by
  intro w hw H hH hHc hHa
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hw
  obtain ⟨w',hw',hf⟩:=key z hz H hH hHc hHa
  have:(z+2*r)/q=w':=by
   rw [hw',show-2*r+q*w'+2*r=q*w' by ring]
   exact Int.mul_ediv_cancel_left w' hq0
  rw [this];exact hf
 rw [←hWc]
 have treeC: ∀a1 a2 a3 b:ℤ,a1≠a2→a1≠a3→a2≠a3→2*a1∈C→2*a2∈C→
   2*a3∈C→2*b+1∈O→ ∀w∈W,I {2*a1,2*a2,2*a3,2*b+1} (-2) w:=by
  intro a1 a2 a3 b h12 h13 h23 m1 m2 m3 mb w hw
  refine hW w hw _ (fun x hx=> ?_) (zf (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega)) (zB h12 h13 h23)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl| rfl
  ·exact mem_union_left _ m1
  ·exact mem_union_left _ m2
  ·exact mem_union_left _ m3
  ·exact mem_union_right _ mb
 have wY: ∀b1 b2 b3 a:ℤ,b1≠b2→b1≠b3→b2≠b3→2*b1+1∈O→
   2*b2+1∈O→2*b3+1∈O→2*a∈C→
   ∀w∈W,I {2*b1+1,2*b2+1,2*b3+1,2*a} (-2) w:=by
  intro b1 b2 b3 a h12 h13 h23 m1 m2 m3 ma w hw
  refine hW w hw _ (fun x hx=> ?_) (zf (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega)) (xj h12 h13 h23)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl| rfl
  ·exact mem_union_right _ m1
  ·exact mem_union_right _ m2
  ·exact mem_union_right _ m3
  ·exact mem_union_left _ ma
 rcases (show (C.card=3∧O.card=2)∨(C.card=3∧O.card=3)∨(C.card=4∧O.card=1)∨
   (C.card=4∧2≤O.card) by omega) with ⟨hC,hO⟩| ⟨hC,hO⟩| ⟨hC,hO⟩| ⟨hC,hO⟩
 ·
  obtain ⟨a1,a2,a3,h12,h23,rfl⟩:=zM eC hC
  obtain ⟨b,b',hbb,mb,mb'⟩:=yC oO (by omega)
  have m1:2*a1∈({2*a1,2*a2,2*a3}:Finset ℤ):=by simp
  have m2:2*a2∈({2*a1,2*a2,2*a3}:Finset ℤ):=by simp
  have m3:2*a3∈({2*a1,2*a2,2*a3}:Finset ℤ):=by simp
  have k:W.card≤9:=by
   rcases lt_or_gt_of_ne hbb with hlt| hlt
   ·exact vG h12 h23 hlt (fun w hw=>
     ⟨treeC a1 a2 a3 b (by omega) (by omega) (by omega) m1 m2 m3 mb w hw,
      treeC a1 a2 a3 b' (by omega) (by omega) (by omega) m1 m2 m3 mb' w hw⟩)
   ·exact vG h12 h23 hlt (fun w hw=>
     ⟨treeC a1 a2 a3 b' (by omega) (by omega) (by omega) m1 m2 m3 mb' w hw,
      treeC a1 a2 a3 b (by omega) (by omega) (by omega) m1 m2 m3 mb w hw⟩)
  exact ⟨k,fun h=>by omega⟩
 ·
  obtain ⟨a1,a2,a3,h12,h23,rfl⟩:=zM eC hC
  obtain ⟨b1,b2,b3,g12,g23,rfl⟩:=ym oO hO
  have k:=qG h12 h23 g12 g23 (W:=W) (fun w hw=>
   ⟨treeC a1 a2 a3 b1 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw,
    treeC a1 a2 a3 b2 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw,
    treeC a1 a2 a3 b3 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw,
    wY b1 b2 b3 a1 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
     (by simp) w hw⟩)
  exact ⟨by omega,fun _=>k⟩
 ·
  obtain ⟨e1,e2,e3,e4,h12,h23,h34,rfl⟩:=zI eC hC
  have hrel:e1+e4=e2+e3:=by
   by_contra hne
   exact fC _ (subset_refl _) hC ((zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨y,hy⟩:=hOne
  obtain ⟨b,rfl⟩: ∃b,y=2*b+1:=⟨y/2,by have:=oO y hy;omega⟩
  have k:=kb h12 h23 h34 hrel (W:=W) (fun w hw=>
   ⟨treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) hy w hw,
    treeC e1 e2 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) hy w hw⟩)
  exact ⟨k,fun h=>by omega⟩
 ·
  obtain ⟨e1,e2,e3,e4,h12,h23,h34,rfl⟩:=zI eC hC
  have hrel:e1+e4=e2+e3:=by
   by_contra hne
   exact fC _ (subset_refl _) hC ((zw (by omega) (by omega) (by omega)).mpr
    (by omega))
  obtain ⟨b,b',hbb,mb,mb'⟩:=yC oO (by omega)
  have k:W.card≤7:=by
   rcases lt_or_gt_of_ne hbb with hlt| hlt
   ·exact vF h12 h23 h34 hrel hlt (fun w hw=>
     ⟨treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw,
      treeC e1 e2 e3 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw,
      treeC e1 e2 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw,
      treeC e1 e3 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw⟩)
   ·exact vF h12 h23 h34 hrel hlt (fun w hw=>
     ⟨treeC e1 e2 e3 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw,
      treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb w hw,
      treeC e1 e2 e4 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw,
      treeC e1 e3 e4 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
       mb' w hw⟩)
  exact ⟨by omega,fun _=>k⟩
lemma vz {T D P Bt Bd:Finset ℤ} {tr dc:ℤ}
  (hov: ∀t∈T,∀d∈D,t+dc=tr+d→t=tr)
  (hc: ∀t∈T,t∉Bt→t+dc∈P) (hr: ∀d∈D,d∉Bd→tr+d∈P):
  T.card+D.card≤P.card+1+Bt.card+Bd.card:=by
 classical
 have h1:(T\Bt).image (· +dc)⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht1,ht2⟩:=mem_sdiff.mp ht
  exact hc t ht1 ht2
 have h2:(D\Bd).image (tr+ ·)⊆P:=by
  intro x hx
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  obtain ⟨hd1,hd2⟩:=mem_sdiff.mp hd
  exact hr d hd1 hd2
 have h3:(T\Bt).image (· +dc)∩(D\Bd).image (tr+ ·)⊆{tr+dc}:=by
  intro x hx
  obtain ⟨hx1,hx2⟩:=mem_inter.mp hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx1
  obtain ⟨d,hd,he⟩:=mem_image.mp hx2
  have:=hov t (mem_sdiff.mp ht).1 d (mem_sdiff.mp hd).1 he.symm
  rw [mem_singleton,this]
 have c1:((T\Bt).image (· +dc)).card=(T\Bt).card:=
  card_image_of_injective _ (add_left_injective _)
 have c2:((D\Bd).image (tr+ ·)).card=(D\Bd).card:=
  card_image_of_injective _ (add_right_injective _)
 have s1:T.card≤(T\Bt).card+Bt.card:=card_le_card_sdiff_add_card
 have s2:D.card≤(D\Bd).card+Bd.card:=card_le_card_sdiff_add_card
 have h4:=card_union_add_card_inter ((T\Bt).image (· +dc)) ((D\Bd).image (tr+ ·))
 have h5:=card_le_card (union_subset h1 h2)
 have h6:=card_le_card h3
 rw [card_singleton] at h6
 omega
lemma xQ {S:Finset ℤ} {δ c:ℤ}:
  (S.filter (fun s=>c≤ s+δ)).card+(S.filter (fun s=>s+δ≤c)).card≤S.card+1:=by
 classical
 have h1:=card_union_add_card_inter (S.filter (fun s=>c≤ s+δ))
  (S.filter (fun s=>s+δ≤c))
 have h2:S.filter (fun s=>c≤ s+δ)∪S.filter (fun s=>s+δ≤c)⊆S:=
  union_subset (filter_subset _ _) (filter_subset _ _)
 have h3:S.filter (fun s=>c≤ s+δ)∩S.filter (fun s=>s+δ≤c)⊆{c-δ}:=by
  intro x hx
  obtain ⟨hx1,hx2⟩:=mem_inter.mp hx
  have:=(mem_filter.mp hx1).2
  have:=(mem_filter.mp hx2).2
  rw [mem_singleton]
  omega
 have h4:=card_le_card h2
 have h5:=card_le_card h3
 rw [card_singleton] at h5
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
 set t0:=T.min' hT with ht0d
 set t1:=T.max' hT with ht1d
 set d0:=D.min' hD with hd0d
 set d1:=D.max' hD with hd1d
 have mt0:t0∈T:=min'_mem T hT
 have mt1:t1∈T:=max'_mem T hT
 have md0:d0∈D:=min'_mem D hD
 have md1:d1∈D:=max'_mem D hD
 have lt0: ∀t∈T,t0≤t:=fun t ht=>min'_le T t ht
 have lt1: ∀t∈T,t≤t1:=fun t ht=>le_max' T t ht
 have ld0: ∀d∈D,d0≤d:=fun d hd=>min'_le D d hd
 have ld1: ∀d∈D,d≤d1:=fun d hd=>le_max' D d hd
 have L1:=vz (P:=P) (Bt:=T.filter (fun t=>t-d0-δ∈S))
  (Bd:=D.filter (fun d=>t1-d-δ∈S)) (tr:=t1) (dc:=d0)
  (fun t ht d hd he=>by have:=lt1 t ht;have:=ld0 d hd;omega)
  (fun t ht hn=>(h t ht d0 md0).resolve_right fun hs=>hn (mem_filter.mpr ⟨ht,hs⟩))
  (fun d hd hn=>(h t1 mt1 d hd).resolve_right fun hs=>hn (mem_filter.mpr ⟨hd,hs⟩))
 have L2:=vz (P:=P) (Bt:=T.filter (fun t=>t-d1-δ∈S))
  (Bd:=D.filter (fun d=>t0-d-δ∈S)) (tr:=t0) (dc:=d1)
  (fun t ht d hd he=>by have:=lt0 t ht;have:=ld1 d hd;omega)
  (fun t ht hn=>(h t ht d1 md1).resolve_right fun hs=>hn (mem_filter.mpr ⟨ht,hs⟩))
  (fun d hd hn=>(h t0 mt0 d hd).resolve_right fun hs=>hn (mem_filter.mpr ⟨hd,hs⟩))
 have b1:(T.filter (fun t=>t-d0-δ∈S)).card≤
   (S.filter (fun s=>t0-d0≤ s+δ)).card:=by
  rw [←card_image_of_injective _ (fun x y hxy=>by simpa using hxy:
   Function.Injective (fun t:ℤ=>t-d0-δ))]
  refine card_le_card fun x hx=> ?_
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht1',hs⟩:=mem_filter.mp ht
  exact mem_filter.mpr ⟨hs,by have:=lt0 t ht1';omega⟩
 have b2:(D.filter (fun d=>t1-d-δ∈S)).card≤
   (S.filter (fun s=>t1-d1≤ s+δ)).card:=by
  rw [←card_image_of_injective _ (fun x y hxy=>by simpa using hxy:
   Function.Injective (fun d:ℤ=>t1-d-δ))]
  refine card_le_card fun x hx=> ?_
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  obtain ⟨hd1',hs⟩:=mem_filter.mp hd
  exact mem_filter.mpr ⟨hs,by have:=ld1 d hd1';omega⟩
 have b3:(T.filter (fun t=>t-d1-δ∈S)).card≤
   (S.filter (fun s=>s+δ≤t1-d1)).card:=by
  rw [←card_image_of_injective _ (fun x y hxy=>by simpa using hxy:
   Function.Injective (fun t:ℤ=>t-d1-δ))]
  refine card_le_card fun x hx=> ?_
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht1',hs⟩:=mem_filter.mp ht
  exact mem_filter.mpr ⟨hs,by have:=lt1 t ht1';omega⟩
 have b4:(D.filter (fun d=>t0-d-δ∈S)).card≤
   (S.filter (fun s=>s+δ≤t0-d0)).card:=by
  rw [←card_image_of_injective _ (fun x y hxy=>by simpa using hxy:
   Function.Injective (fun d:ℤ=>t0-d-δ))]
  refine card_le_card fun x hx=> ?_
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
  obtain ⟨hd1',hs⟩:=mem_filter.mp hd
  exact mem_filter.mpr ⟨hs,by have:=ld0 d hd1';omega⟩
 have e1:=xQ (S:=S) (δ:=δ) (c:=t0-d0)
 have e2:=xQ (S:=S) (δ:=δ) (c:=t1-d1)
 omega
lemma zQ {X P:Finset ℤ} {a:ℤ} (hX:X⊆P) (ha:a∈P) (hn:a∉X):
  X.card+1≤P.card:=by
 have:=card_le_card (insert_subset ha hX)
 rwa [card_insert_of_notMem hn] at this
lemma xq {X P:Finset ℤ} {a b:ℤ} (hX:X⊆P) (ha:a∈P) (hb:b∈P)
  (hna:a∉X) (hnb:b∉X) (hab:a≠b):X.card+2≤P.card:=by
 have h1:b∉insert a X:=by
  rw [mem_insert];push Not;exact ⟨fun h=>hab h.symm,hnb⟩
 have:=card_le_card (insert_subset hb (insert_subset ha hX))
 rw [card_insert_of_notMem h1,card_insert_of_notMem hna] at this
 omega
lemma x9 (X:Finset ℤ) (c:ℤ):
  ∑x∈X.image (· +c),x= ∑x∈X,x+X.card*c:=by
 rw [sum_image (fun x _ y _ h=>by simpa using h),sum_add_distrib,sum_const,nsmul_eq_mul]
lemma kB {T P K:Finset ℤ} {d1 d2 d3:ℤ} (h12:d1<d2) (h23:d2<d3)
  (hP6:P.card≤6) (cK:K.card≤3)
  (hone: ∀t∈T,∀d d':ℤ,(d=d1∨d=d2∨d=d3)→(d'=d1∨d'=d2∨d'=d3)→
   t+d∉P→t+d'∉P→d=d')
  (dg: ∀t∈T,∀d:ℤ,(d=d1∨d=d2∨d=d3)→t+d∉P→t-d∈K):
  T.card≤P.card+1:=by
 classical
 rcases T.eq_empty_or_nonempty with hT| hT
 ·rw [hT,card_empty];omega
 by_contra hlt
 have hlt':P.card+2≤T.card:=by omega
 set t0:=T.min' hT with ht0d
 set t1:=T.max' hT with ht1d
 have mt0:t0∈T:=min'_mem T hT
 have mt1:t1∈T:=max'_mem T hT
 have lt0: ∀t∈T,t0≤t:=fun t ht=>min'_le T t ht
 have lt1: ∀t∈T,t≤t1:=fun t ht=>le_max' T t ht
 set A:=T.filter (fun t=>t+d1∉P) with hA
 set B:=T.filter (fun t=>t+d2∉P) with hB
 set Cc:=T.filter (fun t=>t+d3∉P) with hC
 have sA:A⊆T:=filter_subset _ _
 have sB:B⊆T:=filter_subset _ _
 have sC:Cc⊆T:=filter_subset _ _
 have injS: ∀c:ℤ,Function.Injective (fun t:ℤ=>t-c):=
  fun c x y hxy=>by simpa using hxy
 have iA:A.image (fun t=>t-d1)⊆K:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht',hn⟩:=mem_filter.mp ht
  exact dg t ht' d1 (Or.inl rfl) hn
 have iB:B.image (fun t=>t-d2)⊆K:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht',hn⟩:=mem_filter.mp ht
  exact dg t ht' d2 (Or.inr (Or.inl rfl)) hn
 have iC:Cc.image (fun t=>t-d3)⊆K:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht',hn⟩:=mem_filter.mp ht
  exact dg t ht' d3 (Or.inr (Or.inr rfl)) hn
 have ciA:=card_image_of_injective A (injS d1)
 have ciB:=card_image_of_injective B (injS d2)
 have ciC:=card_image_of_injective Cc (injS d3)
 have cA:A.card≤3:=by have:=card_le_card iA;omega
 have cB:B.card≤3:=by have:=card_le_card iB;omega
 have cC:Cc.card≤3:=by have:=card_le_card iC;omega
 have b1: ∀t∈T,t+d1∉P→t∈A:=fun t ht hn=>mem_filter.mpr ⟨ht,hn⟩
 have b2: ∀t∈T,t+d2∉P→t∈B:=fun t ht hn=>mem_filter.mpr ⟨ht,hn⟩
 have b3: ∀t∈T,t+d3∉P→t∈Cc:=fun t ht hn=>mem_filter.mpr ⟨ht,hn⟩
 have nA: ∀t∈A,t+d1∉P:=fun t ht=>(mem_filter.mp ht).2
 have nB: ∀t∈B,t+d2∉P:=fun t ht=>(mem_filter.mp ht).2
 have nC: ∀t∈Cc,t+d3∉P:=fun t ht=>(mem_filter.mp ht).2
 have dAB:Disjoint A B:=disjoint_left.mpr fun t ha hb=>by
  have:=hone t (sA ha) d1 d2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (nA t ha) (nB t hb);omega
 have dAC:Disjoint A Cc:=disjoint_left.mpr fun t ha hc=>by
  have:=hone t (sA ha) d1 d3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (nA t ha) (nC t hc);omega
 have dBC:Disjoint B Cc:=disjoint_left.mpr fun t hb hc=>by
  have:=hone t (sB hb) d2 d3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (nB t hb) (nC t hc)
  omega
 set X1:=(T\A).image (· +d1) with hX1
 set X2:=(T\Cc).image (· +d3) with hX2
 set X3:=(T\B).image (· +d2) with hX3
 have sX1:X1⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht',hn⟩:=mem_sdiff.mp ht
  by_contra hc;exact hn (b1 t ht' hc)
 have sX2:X2⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht',hn⟩:=mem_sdiff.mp ht
  by_contra hc;exact hn (b3 t ht' hc)
 have sX3:X3⊆P:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  obtain ⟨ht',hn⟩:=mem_sdiff.mp ht
  by_contra hc;exact hn (b2 t ht' hc)
 have cX1:X1.card+A.card=T.card:=by
  rw [hX1,card_image_of_injective _ (add_left_injective _),card_sdiff_add_card_eq_card sA]
 have cX2:X2.card+Cc.card=T.card:=by
  rw [hX2,card_image_of_injective _ (add_left_injective _),card_sdiff_add_card_eq_card sC]
 have cX3:X3.card+B.card=T.card:=by
  rw [hX3,card_image_of_injective _ (add_left_injective _),card_sdiff_add_card_eq_card sB]
 have hi1: ∀e,t1+d1<e→e∉X1:=by
  intro e he hm
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hm
  have:=lt1 t (mem_sdiff.mp ht).1;omega
 have hi2: ∀e,e<t0+d3→e∉X2:=by
  intro e he hm
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hm
  have:=lt0 t (mem_sdiff.mp ht).1;omega
 have r1:t1+d2∈P∨t1+d3∈P:=by
  by_contra hc
  push Not at hc
  have:=hone t1 mt1 d2 d3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hc.1 hc.2;omega
 have r0:t0+d1∈P∨t0+d2∈P:=by
  by_contra hc
  push Not at hc
  have:=hone t0 mt0 d1 d2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hc.1 hc.2;omega
 have nb1: ¬(t1+d2∈P∧t1+d3∈P):=by
  rintro ⟨h2,h3⟩
  have:=xq sX1 h2 h3 (hi1 _ (by omega)) (hi1 _ (by omega)) (by omega)
  omega
 have nb0: ¬(t0+d1∈P∧t0+d2∈P):=by
  rintro ⟨h1,h2⟩
  have:=xq sX2 h1 h2 (hi2 _ (by omega)) (hi2 _ (by omega)) (by omega)
  omega
 have eA:A.card=3:=by
  rcases r1 with h| h
  ·have:=zQ sX1 h (hi1 _ (by omega));omega
  ·have:=zQ sX1 h (hi1 _ (by omega));omega
 have eC:Cc.card=3:=by
  rcases r0 with h| h
  ·have:=zQ sX2 h (hi2 _ (by omega));omega
  ·have:=zQ sX2 h (hi2 _ (by omega));omega
 have kA:A.image (fun t=>t-d1)=K:=
  eq_of_subset_of_card_le iA (by omega)
 have kC:Cc.image (fun t=>t-d3)=K:=
  eq_of_subset_of_card_le iC (by omega)
 have g12:t1+d2∈P:=by
  by_contra hn
  have hk:=dg t1 mt1 d2 (Or.inr (Or.inl rfl)) hn
  rw [←kC] at hk
  obtain ⟨x,hx,hxe⟩:=mem_image.mp hk
  have:=lt1 x (sC hx);omega
 have g02:t0+d2∈P:=by
  by_contra hn
  have hk:=dg t0 mt0 d2 (Or.inr (Or.inl rfl)) hn
  rw [←kA] at hk
  obtain ⟨x,hx,hxe⟩:=mem_image.mp hk
  have:=lt0 x (sA hx);omega
 have g13:t1+d3∉P:=fun h=>nb1 ⟨g12,h⟩
 have g01:t0+d1∉P:=fun h=>nb0 ⟨h,g02⟩
 have t1C:t1∈Cc:=b3 t1 mt1 g13
 have t0A:t0∈A:=b1 t0 mt0 g01
 have hB2:2≤B.card:=by have:=card_le_card sX3;omega
 have hABC:A.card+B.card+Cc.card≤T.card:=by
  have h1:=card_union_of_disjoint dAB
  have h2:=card_union_of_disjoint (disjoint_union_left.mpr ⟨dAC,dBC⟩)
  have h3:=card_le_card (union_subset (union_subset sA sB) sC)
  omega
 have c1':=zQ sX1 g12 (hi1 _ (by omega))
 have c2':=zQ sX2 g02 (hi2 _ (by omega))
 have hT8:T.card=8:=by omega
 have hP6':P.card=6:=by omega
 have eP1:insert (t1+d2) X1=P:=
  eq_of_subset_of_card_le (insert_subset g12 sX1)
   (by rw [card_insert_of_notMem (hi1 _ (by omega))];omega)
 have eP2:insert (t0+d2) X2=P:=
  eq_of_subset_of_card_le (insert_subset g02 sX2)
   (by rw [card_insert_of_notMem (hi2 _ (by omega))];omega)
 have tAC: ∀a∈A,a+(d3-d1)∈Cc:=by
  intro a ha
  have hk:a-d1∈K:=by rw [←kA];exact mem_image_of_mem _ ha
  rw [←kC] at hk
  obtain ⟨x,hx,hxe⟩:=mem_image.mp hk
  have hxe':x-d3=a-d1:=hxe
  have:x=a+(d3-d1):=by omega
  rw [←this];exact hx
 have eAC:A.image (· +(d3-d1))=Cc:=
  eq_of_subset_of_card_le
   (fun x hx=>by obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;exact tAC a ha)
   (by rw [card_image_of_injective _ (add_left_injective _)];omega)
 have sAC: ∑x∈Cc,x= ∑x∈A,x+3*(d3-d1):=by
  rw [←eAC,x9,eA];push_cast;ring
 have sP1: ∑x∈P,x=t1+d2+(∑x∈T,x- ∑x∈A,x)+5*d1:=by
  rw [←eP1,sum_insert (hi1 _ (by omega)),hX1,x9]
  have h1:=sum_sdiff (f:=fun x:ℤ=>x) sA
  have h2:(T\A).card=5:=by have:=card_sdiff_add_card_eq_card sA;omega
  rw [h2];push_cast;linarith
 have sP2: ∑x∈P,x=t0+d2+(∑x∈T,x- ∑x∈Cc,x)+5*d3:=by
  rw [←eP2,sum_insert (hi2 _ (by omega)),hX2,x9]
  have h1:=sum_sdiff (f:=fun x:ℤ=>x) sC
  have h2:(T\Cc).card=5:=by have:=card_sdiff_add_card_eq_card sC;omega
  rw [h2];push_cast;linarith
 have key:t1=t0+2*(d3-d1):=by linarith
 have m1:t0+(d3-d1)∈Cc:=tAC t0 t0A
 have m2:t0+(d3-d1)∈A:=by
  rw [←eAC] at t1C
  obtain ⟨a,ha,hae⟩:=mem_image.mp t1C
  have hae':a+(d3-d1)=t1:=hae
  have:a=t0+(d3-d1):=by omega
  rw [←this];exact ha
 exact disjoint_left.mp dAC m2 m1
lemma wJ {D:Finset ℤ} (hD:3≤D.card):
  ∃d1 d2 d3:ℤ,d1∈D∧d2∈D∧d3∈D∧d1<d2∧d2<d3:=by
 obtain ⟨E,hE,hEc⟩:=exists_subset_card_eq hD
 obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩:=card_eq_three.mp hEc
 have mx:x∈D:=hE (by simp)
 have my:y∈D:=hE (by simp)
 have mz:z∈D:=hE (by simp)
 rcases lt_or_gt_of_ne hxy with h1| h1<;>rcases lt_or_gt_of_ne hyz with h2| h2<;>
  rcases lt_or_gt_of_ne hxz with h3| h3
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
 simp only [yV,mem_inter,mem_image]
 constructor
 ·rintro ⟨⟨e,he,rfl⟩,⟨f,hf,hfe⟩⟩
  refine ⟨by simpa using he, ?_⟩
  have:e-a+b=f:=by linarith
  rw [this];exact hf
 ·rintro ⟨h1,h2⟩
  exact ⟨⟨w+a,h1,by ring⟩,⟨w+b,h2,by ring⟩⟩
lemma yk {k1 k2 k3 a b:ℤ} (h12:k1<k2) (h23:k2<k3)
  (hna:k2-k1≠k3-k2) (hab:a≠b):(yV k1 k2 k3 a b).card≤1:=by
 rw [card_le_one]
 intro x hx y hy
 rw [xg,yh,yh] at hx hy
 omega
lemma qo {k1 g p p' w:ℤ} (hne:p≠p')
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
lemma qz {k1 k2 k3 o1 o2 o3:ℤ} (h12:k1<k2) (hap:k2-k1=k3-k2)
  (ho12:o1≠o2) (ho13:o1≠o3) (ho23:o2≠o3):
  (yV k1 k2 k3 o1 o2∪yV k1 k2 k3 o1 o3∪yV k1 k2 k3 o2 o3).card≤3:=by
 classical
 have cE: ∀c:ℤ,((zo k1 k2 k3).image (· -c)).card≤3:=fun c=>
  card_image_le.trans card_le_three
 by_cases e23:yV k1 k2 k3 o2 o3= ∅
 ·refine (card_le_card ?_).trans (cE o1)
  rw [e23,union_empty]
  exact union_subset inter_subset_left inter_subset_left
 by_cases e13:yV k1 k2 k3 o1 o3= ∅
 ·refine (card_le_card ?_).trans (cE o2)
  rw [e13,union_empty]
  exact union_subset inter_subset_right inter_subset_left
 by_cases e12:yV k1 k2 k3 o1 o2= ∅
 ·refine (card_le_card ?_).trans (cE o3)
  rw [e12,empty_union]
  exact union_subset inter_subset_right inter_subset_right
 obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr e12
 obtain ⟨y,hy⟩:=nonempty_iff_ne_empty.mpr e13
 obtain ⟨z,hz⟩:=nonempty_iff_ne_empty.mpr e23
 obtain ⟨g,hg,rfl⟩: ∃g,0<g∧k2=k1+g:=⟨k2-k1,by omega,by ring⟩
 obtain rfl:k3=k1+2*g:=by omega
 rw [xg] at hx hy hz
 have f12:=qo ho12 hx.1 hx.2
 have f13:=qo ho13 hy.1 hy.2
 have f23:=qo ho23 hz.1 hz.2
 clear hx hy hz
 have sub: ∀c:ℤ,(∀w,((w+o1∈zo k1 (k1+g) (k1+2*g)∧
   w+o2∈zo k1 (k1+g) (k1+2*g))∨
   (w+o1∈zo k1 (k1+g) (k1+2*g)∧w+o3∈zo k1 (k1+g) (k1+2*g))∨
   (w+o2∈zo k1 (k1+g) (k1+2*g)∧w+o3∈zo k1 (k1+g) (k1+2*g)))→
    w+c∈zo k1 (k1+g) (k1+2*g))→
   (yV k1 (k1+g) (k1+2*g) o1 o2∪yV k1 (k1+g) (k1+2*g) o1 o3∪
    yV k1 (k1+g) (k1+2*g) o2 o3).card≤3:=by
  intro c hc
  refine (card_le_card fun w hw=> ?_).trans (cE c)
  rw [mem_union,mem_union,xg,xg,xg] at hw
  exact mem_image.mpr ⟨w+c,hc w (or_assoc.mp hw),by ring⟩
 rcases f12 with h1| h1| h1| h1<;>rcases f13 with h2| h2| h2| h2
 all_goals first
  |(exfalso;rcases f23 with h3| h3| h3| h3<;>omega)
  |(have hm:2*o2=o1+o3:=by omega
    have hd:o3=o1+2*g∨o3=o1-2*g:=by omega
    exact sub o2 fun w hw=>by
     rcases hw with h| h| h
     ·exact h.2
     ·exact k7 hg hm hd h.1 h.2
     ·exact h.1)
  |(have hm:2*o1=o2+o3:=by omega
    have hd:o3=o2+2*g∨o3=o2-2*g:=by omega
    exact sub o1 fun w hw=>by
     rcases hw with h| h| h
     ·exact h.1
     ·exact h.1
     ·exact k7 hg hm hd h.1 h.2)
  |(have hm:2*o3=o1+o2:=by omega
    have hd:o2=o1+2*g∨o2=o1-2*g:=by omega
    exact sub o3 fun w hw=>by
     rcases hw with h| h| h
     ·exact k7 hg hm hd h.1 h.2
     ·exact h.2
     ·exact h.2)
lemma wW {S D:Finset ℤ} {k1 k2 k3 o1 o2 o3:ℤ} (h12:k1<k2) (h23:k2<k3)
  (ho12:o1≠o2) (ho13:o1≠o3) (ho23:o2≠o3) (hD:3≤D.card)
  (hpar: ∀s∈S,∀d∈D,(s+d)%2=0)
  (h: ∀s∈S,∃a b:ℤ,((a=o1∧b=o2)∨(a=o1∧b=o3)∨(a=o2∧b=o3))∧
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
    u∈zq k1 k2 k3∨(v+a∈zo k1 k2 k3∧v+b∈zo k1 k2 k3)):
  S.card≤7:=by
 classical
 obtain ⟨d1,d2,d3,m1,m2,m3,l12,l23⟩:=wJ hD
 choose a b hab hcell using h
 set P:=(zq k1 k2 k3).image (2* ·) with hP
 set X:=yV k1 k2 k3 o1 o2∪yV k1 k2 k3 o1 o3∪yV k1 k2 k3 o2 o3 with hX
 have inj2:Function.Injective (fun x:ℤ=>2*x):=fun x y h=>by simpa using h
 have bad: ∀s (hs:s∈S),∀d∈D,s+d∉P→
   s-d=2*((s-d)/2)∧(s-d)/2∈yV k1 k2 k3 (a s hs) (b s hs):=by
  intro s hs d hd hn
  have e1:s+d=2*((s+d)/2):=by have:=hpar s hs d hd;omega
  have e2:s-d=2*((s-d)/2):=by have:=hpar s hs d hd;omega
  refine ⟨e2, ?_⟩
  rcases hcell s hs d hd _ _ e1 e2 with hu| hv
  ·exact absurd (mem_image.mpr ⟨_,hu,e1.symm⟩) hn
  ·exact xg.mpr hv
 have subX: ∀s (hs:s∈S),yV k1 k2 k3 (a s hs) (b s hs)⊆X:=by
  intro s hs
  rcases hab s hs with ⟨ha,hb⟩| ⟨ha,hb⟩| ⟨ha,hb⟩<;>rw [ha,hb,hX]
  ·exact subset_union_left.trans subset_union_left
  ·exact subset_union_right.trans subset_union_left
  ·exact subset_union_right
 have dgX: ∀s∈S,∀d∈D,s+d∉P→s-d∈X.image (2* ·):=by
  intro s hs d hd hn
  obtain ⟨e2,hm⟩:=bad s hs d hd hn
  exact mem_image.mpr ⟨_,subX s hs hm,e2.symm⟩
 have hD3:(({d1,d2,d3}:Finset ℤ)).card=3:=by
  rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
   card_singleton]
 have mD: ∀d,(d=d1∨d=d2∨d=d3)→d∈D:=by
  rintro d (rfl| rfl| rfl)<;>assumption
 by_cases hap:k2-k1=k3-k2
 ·
  have cG:(zq k1 k2 k3).card≤5:=by
   have:zq k1 k2 k3⊆{-k1,-k2,-k3,k1-k2-k3,k3-k1-k2}:=by
    intro x hx
    simp only [zq,mem_insert,mem_singleton] at hx⊢
    omega
   exact (card_le_card this).trans card_le_five
  have cP:P.card≤5:=card_image_le.trans cG
  have cX:(X.image (2* ·)).card≤3:=
   card_image_le.trans (qz h12 hap ho12 ho13 ho23)
  have:=xG (T:=S) (D:={d1,d2,d3}) (P:=P) (S:=X.image (2* ·)) (δ:=0)
   (fun s hs d hd=>by
    have hd':d∈D:=mD d (by simpa using hd)
    by_cases hn:s+d∈P
    ·exact Or.inl hn
    ·right;rw [sub_zero];exact dgX s hs d hd' hn)
  rw [hD3] at this
  omega
 ·
  have cG:(zq k1 k2 k3).card≤6:=card_le_six
  have cP:P.card≤6:=card_image_le.trans cG
  have c1:=yk (a:=o1) (b:=o2) h12 h23 hap ho12
  have c2:=yk (a:=o1) (b:=o3) h12 h23 hap ho13
  have c3:=yk (a:=o2) (b:=o3) h12 h23 hap ho23
  have cX:(X.image (2* ·)).card≤3:=by
   refine card_image_le.trans ?_
   rw [hX]
   have:=card_union_le (yV k1 k2 k3 o1 o2∪yV k1 k2 k3 o1 o3) (yV k1 k2 k3 o2 o3)
   have:=card_union_le (yV k1 k2 k3 o1 o2) (yV k1 k2 k3 o1 o3)
   omega
  have:=kB (T:=S) (P:=P) (K:=X.image (2* ·)) l12 l23 cP cX
   (fun s hs d d' hd hd' hn hn'=>by
    obtain ⟨e,hm⟩:=bad s hs d (mD d hd) hn
    obtain ⟨e',hm'⟩:=bad s hs d' (mD d' hd') hn'
    have hne:a s hs≠b s hs:=by
     rcases hab s hs with ⟨ha,hb⟩| ⟨ha,hb⟩| ⟨ha,hb⟩<;>rw [ha,hb]<;>assumption
    have:=card_le_one.mp (yk h12 h23 hap hne) _ hm _ hm'
    omega)
   (fun s hs d hd hn=>dgX s hs d (mD d hd) hn)
  omega
lemma va {k1 k2 k3 w:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (h:I {k1,k2,k3} (-1) w):w∈zq k1 k2 k3:=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 simp only [zq,mem_insert,mem_singleton]
 omega
lemma xP {k1 k2 k3 w:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (h:I {k1,k2,k3} (-2) w):w∈zo k1 k2 k3:=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 simp only [zo,mem_insert,mem_singleton]
 omega
lemma xk {k1 k2 k3 o u c:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hu:u%2=c%2) (h:I (insert o {k1,k2,k3}) (-1) u):u∈zq k1 k2 k3:=by
 have no:o∉({k1,k2,k3}:Finset ℤ):=by
  simp only [mem_insert,mem_singleton];omega
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 rcases (z7 no).mp h with h1| h1| h1
 ·exact va h12 h13 h23 h1
 ·have:=z5 hK h1;omega
 ·have:=z5 hK h1;omega
lemma qA {k1 k2 k3 o v c:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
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
 ·exact xP h12 h13 h23 (by rw [show (-3:ℤ)+1= -2 by norm_num] at h1;exact h1)
lemma qc {k1 k2 k3 o u v c:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hu:u%2=c%2) (hv:v%2≠c%2)
  (h:I (insert o {k1,k2,k3}) (-1) u∨I (insert o {k1,k2,k3}) (-3) v):
  u∈zq k1 k2 k3∨v+o∈zo k1 k2 k3:=
 h.imp (xk h12 h13 h23 p1 p2 p3 po hu) (qA h12 h13 h23 p1 p2 p3 po hv)
lemma wx {T D Ge Go:Finset ℤ}
  (he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Ge)
  (ho: ∀t∈T,∀d∈D,(t+d)%2=1→t+d∈Go):
  ∃t0 t1 d0 d1:ℕ,T.card=t0+t1∧D.card=d0+d1∧
   (t0+d0≤Ge.card+1∨t0=0∨d0=0)∧(t1+d1≤Ge.card+1∨t1=0∨d1=0)∧
   (t0+d1≤Go.card+1∨t0=0∨d1=0)∧(t1+d0≤Go.card+1∨t1=0∨d0=0):=by
 classical
 set T0:=T.filter (fun t=>t%2=0)
 set T1:=T.filter (fun t=> ¬t%2=0)
 set D0:=D.filter (fun t=>t%2=0)
 set D1:=D.filter (fun t=> ¬t%2=0)
 have blk: ∀(T' D' G:Finset ℤ),(∀t∈T',∀d∈D',t+d∈G)→
   T'.card+D'.card≤G.card+1∨T'.card=0∨D'.card=0:=by
  intro T' D' G h
  rcases yz (T:=T') (D:=D') (P:=G) (S:= ∅) (δ:=0)
   (fun t ht d hd=>Or.inl (h t ht d hd)) with h1| h1| h1
  ·rw [card_empty] at h1;omega
  ·exact Or.inr (Or.inl h1)
  ·exact Or.inr (Or.inr h1)
 refine ⟨T0.card,T1.card,D0.card,D1.card,(card_filter_add_card_filter_not _).symm,
  (card_filter_add_card_filter_not _).symm, ?_, ?_, ?_, ?_⟩
 ·exact blk T0 D0 Ge (fun t ht d hd=>he t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
   (by have:=(mem_filter.mp ht).2;have:=(mem_filter.mp hd).2;omega))
 ·exact blk T1 D1 Ge (fun t ht d hd=>he t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
   (by have:=(mem_filter.mp ht).2;have:=(mem_filter.mp hd).2;omega))
 ·exact blk T0 D1 Go (fun t ht d hd=>ho t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
   (by have:=(mem_filter.mp ht).2;have:=(mem_filter.mp hd).2;omega))
 ·exact blk T1 D0 Go (fun t ht d hd=>ho t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
   (by have:=(mem_filter.mp ht).2;have:=(mem_filter.mp hd).2;omega))
lemma kj {a b c b1 b2 b3 s σ:ℤ} {D:Finset ℤ} (hab:a<b) (hbc:b<c)
  (h12:b1<b2) (h23:b2<b3) (hs:s%2=1)
  (hcell: ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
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
   (by omega) (by omega) (by omega) (hcell d hd u v e1 e2 hu j hj hσ)
 have two: ∀j j',(j=b1∨j=b2∨j=b3)→(j'=b1∨j'=b2∨j'=b3)→
   2*a+2*b+2*c+(2*j+1)≠σ→2*a+2*b+2*c+(2*j'+1)≠σ→
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
    u∈zq (2*a) (2*b) (2*c)∨(v+(2*j+1)∈zo (2*a) (2*b) (2*c)∧
     v+(2*j'+1)∈zo (2*a) (2*b) (2*c)):=by
  intro j j' hj hj' hσ hσ' d hd u v e1 e2 hu
  rcases one j hj hσ d hd u v e1 e2 hu with k| k
  ·exact Or.inl k
  rcases one j' hj' hσ' d hd u v e1 e2 hu with k'| k'
  ·exact Or.inl k'
  exact Or.inr ⟨k,k'⟩
 by_cases e1:2*a+2*b+2*c+(2*b1+1)=σ
 ·exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),
   two b2 b3 (by tauto) (by tauto) (by omega) (by omega)⟩
 by_cases e2:2*a+2*b+2*c+(2*b2+1)=σ
 ·exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),two b1 b3 (by tauto) (by tauto) e1 (by omega)⟩
 ·exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,two b1 b2 (by tauto) (by tauto) e1 e2⟩
lemma ki {a b c b1 b2 b3 s σ:ℤ} {D:Finset ℤ} (hab:a<b) (hbc:b<c)
  (h12:b1<b2) (h23:b2<b3) (hs:s%2=1)
  (hcell: ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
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
   (by omega) (by omega) (by omega) (hcell d hd u v e1 e2 hu i hi hσ)
 have two: ∀i i',(i=a∨i=b∨i=c)→(i'=a∨i'=b∨i'=c)→
   (2*b1+1)+(2*b2+1)+(2*b3+1)+2*i≠σ→
   (2*b1+1)+(2*b2+1)+(2*b3+1)+2*i'≠σ→
   ∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
    u∈zq (2*b1+1) (2*b2+1) (2*b3+1)∨
     (v+2*i∈zo (2*b1+1) (2*b2+1) (2*b3+1)∧
      v+2*i'∈zo (2*b1+1) (2*b2+1) (2*b3+1)):=by
  intro i i' hi hi' hσ hσ' d hd u v e1 e2 hu
  rcases one i hi hσ d hd u v e1 e2 hu with k| k
  ·exact Or.inl k
  rcases one i' hi' hσ' d hd u v e1 e2 hu with k'| k'
  ·exact Or.inl k'
  exact Or.inr ⟨k,k'⟩
 by_cases e1:(2*b1+1)+(2*b2+1)+(2*b3+1)+2*a=σ
 ·exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),two b c (by tauto) (by tauto) (by omega) (by omega)⟩
 by_cases e2:(2*b1+1)+(2*b2+1)+(2*b3+1)+2*b=σ
 ·exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),two a c (by tauto) (by tauto) e1 (by omega)⟩
 ·exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,two a b (by tauto) (by tauto) e1 e2⟩
lemma qE {S D:Finset ℤ} {a b c b1 b2 b3:ℤ} (hab:a<b) (hbc:b<c)
  (h12:b1<b2) (h23:b2<b3)
  (oS: ∀s∈S,s%2=1) (oD: ∀d∈D,d%2=1) (hD5:5≤D.card)
  (hrow: ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
   (∀j,(j=b1∨j=b2∨j=b3)→2*a+2*b+2*c+(2*j+1)≠σ→
    I (insert (2*j+1) {2*a,2*b,2*c}) (-1) u∨
     I (insert (2*j+1) {2*a,2*b,2*c}) (-3) v)∧
   (∀i,(i=a∨i=b∨i=c)→(2*b1+1)+(2*b2+1)+(2*b3+1)+2*i≠σ→
    I (insert (2*i) {2*b1+1,2*b2+1,2*b3+1}) (-1) u∨
     I (insert (2*i) {2*b1+1,2*b2+1,2*b3+1}) (-3) v)):
  S.card≤14:=by
 classical
 choose σ hσ using hrow
 set D1:=D.filter (fun d=>d%4=1) with hD1
 set D3:=D.filter (fun d=> ¬d%4=1) with hD3
 set S1:=S.filter (fun s=>s%4=1) with hS1
 set S3:=S.filter (fun s=> ¬s%4=1) with hS3
 have cD:D1.card+D3.card=D.card:=card_filter_add_card_filter_not _
 have cS:S1.card+S3.card=S.card:=card_filter_add_card_filter_not _
 have m4: ∀x:ℤ,x%2=1→ ¬x%4=1→x%4=3:=fun x h1 h2=>by omega
 have blockE: ∀(S' D':Finset ℤ),S'⊆S→D'⊆D→3≤D'.card→
   (∀s∈S',∀d∈D',(s+d)%4=0)→S'.card≤7:=by
  intro S' D' hS' hD' hc h4
  refine wW (k1:=2*a) (k2:=2*b) (k3:=2*c) (o1:=2*b1+1)
   (o2:=2*b2+1) (o3:=2*b3+1) (by omega) (by omega) (by omega) (by omega)
   (by omega) hc (fun s hs d hd=>by have:=h4 s hs d hd;omega) (fun s hs=> ?_)
  obtain ⟨x,y,hxy,hcell⟩:=kj (D:=D') (σ:=σ s (hS' hs)) hab hbc h12 h23
   (oS s (hS' hs)) (fun d hd u v e1 e2 _=>(hσ s (hS' hs) d (hD' hd) u v e1 e2).1)
  refine ⟨x,y,hxy,fun d hd u v e1 e2=>hcell d hd u v e1 e2 ?_⟩
  have:=h4 s hs d hd;omega
 have blockO: ∀(S' D':Finset ℤ),S'⊆S→D'⊆D→3≤D'.card→
   (∀s∈S',∀d∈D',(s+d)%4=2)→S'.card≤7:=by
  intro S' D' hS' hD' hc h4
  refine wW (k1:=2*b1+1) (k2:=2*b2+1) (k3:=2*b3+1) (o1:=2*a)
   (o2:=2*b) (o3:=2*c) (by omega) (by omega) (by omega) (by omega)
   (by omega) hc (fun s hs d hd=>by have:=h4 s hs d hd;omega) (fun s hs=> ?_)
  obtain ⟨x,y,hxy,hcell⟩:=ki (D:=D') (σ:=σ s (hS' hs)) hab hbc h12 h23
   (oS s (hS' hs)) (fun d hd u v e1 e2 _=>(hσ s (hS' hs) d (hD' hd) u v e1 e2).2)
  refine ⟨x,y,hxy,fun d hd u v e1 e2=>hcell d hd u v e1 e2 ?_⟩
  have:=h4 s hs d hd;omega
 have mS1: ∀s∈S1,s%4=1:=fun s hs=>(mem_filter.mp hs).2
 have mS3: ∀s∈S3,s%4=3:=fun s hs=>
  m4 s (oS s (mem_filter.mp hs).1) (mem_filter.mp hs).2
 have mD1: ∀d∈D1,d%4=1:=fun d hd=>(mem_filter.mp hd).2
 have mD3: ∀d∈D3,d%4=3:=fun d hd=>
  m4 d (oD d (mem_filter.mp hd).1) (mem_filter.mp hd).2
 rcases (show 3≤D3.card∨3≤D1.card by omega) with h3| h3
 ·have k1:=blockE S1 D3 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd=>by
   have:=mS1 s hs;have:=mD3 d hd;omega)
  have k3:=blockO S3 D3 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd=>by
   have:=mS3 s hs;have:=mD3 d hd;omega)
  omega
 ·have k3:=blockE S3 D1 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd=>by
   have:=mS3 s hs;have:=mD1 d hd;omega)
  have k1:=blockO S1 D1 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd=>by
   have:=mS1 s hs;have:=mD1 d hd;omega)
  omega
lemma x8 {W:Finset ℤ} {k1 k2 k3 o c:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (p1:k1%2=c%2) (p2:k2%2=c%2) (p3:k3%2=c%2) (po:o%2≠c%2)
  (hW:insert o {k1,k2,k3}⊆W):
  insert o {k1,k2,k3}⊆W∧(insert o {k1,k2,k3}:Finset ℤ).card=4∧
   L (insert o {k1,k2,k3})∧
   (insert o {k1,k2,k3}:Finset ℤ).sum id=k1+k2+k3+o:=by
 have hK: ∀x∈({k1,k2,k3}:Finset ℤ),x%2=c%2:=by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 obtain ⟨hno,haff⟩:=zc hK po (zA card_le_three)
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 refine ⟨hW,by rw [card_insert_of_notMem hno,card_insert_of_notMem n1,card_pair h23],haff,
  ?_⟩
 rw [sum_insert hno,sum_insert n1,sum_pair h23]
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
lemma vU {Y W Z X:Finset ℤ} {c0 r q' x0 z0:ℤ} (hq':q'≠0)
  (hYW:Y=W.image (zX r (2*q'))) (pr:r%2=c0%2)
  (hZ: ∀z∈Z,z%2≠c0%2) (hx0:x0∈X) (hz0:z0∈Z)
  (F1: ∀x∈X,∀z∈Z,2*q'∣x+z+r) (hco:2*q'∣2*z0-2*r)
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
  have:=dvd_sub (F1 x0 hx0 z hz) (F1 x0 hx0 z0 hz0)
  rwa [show x0+z+r-(x0+z0+r)=z-z0 by ring] at this
 have dX: ∀x∈X,2*q'∣2*x+4*r:=by
  intro x hx
  have:=dvd_sub (dvd_mul_of_dvd_right (F1 x hx z0 hz0) 2) hco
  rwa [show 2*(x+z0+r)-(2*z0-2*r)=2*x+4*r by ring] at this
 have dZ: ∀z∈Z,2*q'∣2*z-2*r:=by
  intro z hz
  have:=dvd_add (dvd_mul_of_dvd_right (zz z hz) 2) hco
  rwa [show 2*(z-z0)+(2*z0-2*r)=2*z-2*r by ring] at this
 have kX: ∀x∈X,2*q'*((2*x+4*r)/(2*q'))=2*x+4*r:=
  fun x hx=>Int.mul_ediv_cancel' (dX x hx)
 have kZ: ∀z∈Z,2*q'*((2*z-2*r)/(2*q'))=2*z-2*r:=
  fun z hz=>Int.mul_ediv_cancel' (dZ z hz)
 have oX: ∀x∈X,x%2=1:=by
  intro x hx
  obtain ⟨k,hk⟩:=F1 x hx z0 hz0
  have:=hZ z0 hz0
  have:2*q'*k=2*(q'*k):=by ring
  omega
 refine ⟨X.image (fun x=>(2*x+4*r)/(2*q')),
  Z.image (fun z=>(2*z-2*r)/(2*q')), ?_, ?_, ?_, ?_, ?_⟩
 ·refine card_image_of_injOn fun x hx y hy he=> ?_
  have h1:=kX x hx;have h2:=kX y hy
  have he':(2*x+4*r)/(2*q')=(2*y+4*r)/(2*q'):=he
  rw [he'] at h1;linarith
 ·refine card_image_of_injOn fun x hx y hy he=> ?_
  have h1:=kZ x hx;have h2:=kZ y hy
  have he':(2*x-2*r)/(2*q')=(2*y-2*r)/(2*q'):=he
  rw [he'] at h1;linarith
 ·intro s hs
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hs
  have h1:=kX x hx
  have h2:=oX x hx
  set m:=(2*x+4*r)/(2*q')
  have:2*q'*m=2*(q'*m):=by ring
  rcases Int.emod_two_eq_zero_or_one m with hm| hm
  ·obtain ⟨m',hm'⟩: ∃m',m=2*m':=⟨m/2,by omega⟩
   have:q'*m=2*(q'*m'):=by rw [hm'];ring
   omega
  ·exact hm
 ·intro s hs
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hs
  have h1:=kZ z hz
  have h2:=hZ z hz
  set m:=(2*z-2*r)/(2*q')
  rcases Int.emod_two_eq_zero_or_one m with hm| hm
  ·obtain ⟨m',hm'⟩: ∃m',m=2*m':=⟨m/2,by omega⟩
   have:2*q'*m=2*(2*(q'*m')):=by rw [hm'];ring
   omega
  ·exact hm
 ·intro s hs
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hs
  obtain ⟨σ,hσ⟩:=hX x hx
  refine ⟨(σ-4*r)/(2*q'),fun dd hdd u v hu hv H hH hHc hHa hne=> ?_⟩
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hdd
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
  have hsum:(H.image (zX r (2*q'))).sum id=4*r+2*q'*H.sum id:=by
   rw [zk hq,hHc];push_cast;ring
  have hexc:(H.image (zX r (2*q'))).sum id≠σ:=by
   rw [hsum]
   intro he
   apply hne
   rw [←he,show 4*r+2*q'*H.sum id-4*r=2*q'*H.sum id by ring]
   exact (Int.mul_ediv_cancel_left _ hq).symm
  exact vW hq qu qv (hσ _ (by rw [hYW];exact image_subset_image hH)
   (by rw [z4 hq,hHc]) ((zd hq).mpr hHa) hexc z hz)
lemma qk {Y W Z X:Finset ℤ} {r q' x0 z0:ℤ} (hq':q'≠0)
  (hYW:Y=W.image (zX r (2*q'))) (hx0:x0∈X) (hz0:z0∈Z)
  (F1: ∀x∈X,∀z∈Z,2*q'∣x+z+r) (hco: ¬2*q'∣2*z0-2*r)
  (hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)):
  ∃T D:Finset ℤ,T.card=X.card∧D.card=Z.card∧ ∀t∈T,∃σ:ℤ,∀d∈D,
   ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) (t+d):=by
 classical
 have hq:(2*q':ℤ)≠0:=by omega
 have zz: ∀z∈Z,2*q'∣z-z0:=by
  intro z hz
  have:=dvd_sub (F1 x0 hx0 z hz) (F1 x0 hx0 z0 hz0)
  rwa [show x0+z+r-(x0+z0+r)=z-z0 by ring] at this
 have kX: ∀x∈X,2*q'*((x+z0+r)/(2*q'))=x+z0+r:=
  fun x hx=>Int.mul_ediv_cancel' (F1 x hx z0 hz0)
 have kZ: ∀z∈Z,2*q'*((z-z0)/(2*q'))=z-z0:=
  fun z hz=>Int.mul_ediv_cancel' (zz z hz)
 refine ⟨X.image (fun x=>(x+z0+r)/(2*q')),Z.image (fun z=>(z-z0)/(2*q')),
  ?_, ?_, ?_⟩
 ·refine card_image_of_injOn fun x hx y hy he=> ?_
  have h1:=kX x hx;have h2:=kX y hy
  have he':(x+z0+r)/(2*q')=(y+z0+r)/(2*q'):=he
  rw [he'] at h1;linarith
 ·refine card_image_of_injOn fun x hx y hy he=> ?_
  have h1:=kZ x hx;have h2:=kZ y hy
  have he':(x-z0)/(2*q')=(y-z0)/(2*q'):=he
  rw [he'] at h1;linarith
 ·intro t ht
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
  obtain ⟨σ,hσ⟩:=hX x hx
  refine ⟨(σ-4*r)/(2*q'),fun dd hdd H hH hHc hHa hne=> ?_⟩
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hdd
  have hsum:(H.image (zX r (2*q'))).sum id=4*r+2*q'*H.sum id:=by
   rw [zk hq,hHc];push_cast;ring
  have hexc:(H.image (zX r (2*q'))).sum id≠σ:=by
   rw [hsum]
   intro he
   apply hne
   rw [←he,show 4*r+2*q'*H.sum id-4*r=2*q'*H.sum id by ring]
   exact (Int.mul_ediv_cancel_left _ hq).symm
  rcases hσ _ (by rw [hYW];exact image_subset_image hH) (by rw [z4 hq,hHc])
   ((zd hq).mpr hHa) hexc z hz with h| h
  ·obtain ⟨w,hw,hf⟩:=(z9 hq).mp h
   have:w=(x+z0+r)/(2*q')+(z-z0)/(2*q'):=by
    have k1:=kX x hx;have k2:=kZ z hz
    apply mul_left_cancel₀ hq
    rw [mul_add];linarith
   rw [this] at hf;exact hf
  ·exfalso
   obtain ⟨w,hw,-⟩:=(z9 hq).mp h
   apply hco
   have h1:=F1 x hx z hz
   have h2:=F1 x hx z0 hz0
   have:2*q'∣(x-z+3*r):=⟨w,by linarith⟩
   have h3:=dvd_sub (dvd_add h1 this) (dvd_mul_of_dvd_right h2 2)
   rw [show x+z+r+(x-z+3*r)-2*(x+z0+r)= -(2*z0-2*r) by ring] at h3
   exact (dvd_neg).mp h3
lemma xy {W H1 H2:Finset ℤ} {σ ξ:ℤ}
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) ξ)
  (s1:H1⊆W) (c1:H1.card=4) (a1:L H1) (s2:H2⊆W) (c2:H2.card=4)
  (a2:L H2) (hne:H1.sum id≠H2.sum id):I H1 (-1) ξ∨I H2 (-1) ξ:=by
 by_cases e:H1.sum id=σ
 ·exact Or.inr (h H2 s2 c2 a2 fun e'=>hne (e.trans e'.symm))
 ·exact Or.inl (h H1 s1 c1 a1 e)
lemma vE {W S D:Finset ℤ} {a b c b1 b2 b3:ℤ} (hab:a<b) (hbc:b<c)
  (h12:b1<b2) (h23:b2<b3) (hCW:({2*a,2*b,2*c}:Finset ℤ)⊆W)
  (hOW:({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ)⊆W)
  (oS: ∀s∈S,s%2=1) (oD: ∀d∈D,d%2=1) (hD5:5≤D.card)
  (hrow: ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
   ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  S.card≤14:=by
 refine qE hab hbc h12 h23 oS oD hD5 (fun s hs=> ?_)
 obtain ⟨σ,hσ⟩:=hrow s hs
 refine ⟨σ,fun d hd u v hu hv=>⟨fun j hj hne=> ?_,fun i hi hne=> ?_⟩⟩
 ·have hj':2*j+1∈({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ):=by
   rcases hj with rfl| rfl| rfl<;>simp
  obtain ⟨h1,h2,h3,h4⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (insert_subset (hOW hj') hCW)
  exact hσ d hd u v hu hv _ h1 h2 h3 (by rw [h4];exact hne)
 ·have hi':2*i∈({2*a,2*b,2*c}:Finset ℤ):=by
   rcases hi with rfl| rfl| rfl<;>simp
  obtain ⟨h1,h2,h3,h4⟩:=x8 (c:=1) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (insert_subset (hCW hi') hOW)
  exact hσ d hd u v hu hv _ h1 h2 h3 (by rw [h4];exact hne)
lemma ql {W T D:Finset ℤ} {a b c b1 b2 b3:ℤ} (hab:a<b) (hbc:b<c)
  (h12:b1<b2) (h23:b2<b3) (hCW:({2*a,2*b,2*c}:Finset ℤ)⊆W)
  (hOW:({2*b1+1,2*b2+1,2*b3+1}:Finset ℤ)⊆W) (hD5:5≤D.card)
  (hT: ∀t∈T,∃σ:ℤ,∀d∈D,∀H⊆W,H.card=4→L H→H.sum id≠σ→
   I H (-1) (t+d)):T.card≤8:=by
 obtain ⟨s1,c1,a1,e1⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (insert_subset (hOW (by simp)) hCW:
   insert (2*b1+1) {2*a,2*b,2*c}⊆W)
 obtain ⟨s2,c2,a2,e2⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (insert_subset (hOW (by simp)) hCW:
   insert (2*b2+1) {2*a,2*b,2*c}⊆W)
 obtain ⟨s3,c3,a3,e3⟩:=x8 (c:=1) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (insert_subset (hCW (by simp)) hOW:
   insert (2*a) {2*b1+1,2*b2+1,2*b3+1}⊆W)
 obtain ⟨s4,c4,a4,e4⟩:=x8 (c:=1) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (insert_subset (hCW (by simp)) hOW:
   insert (2*b) {2*b1+1,2*b2+1,2*b3+1}⊆W)
 obtain ⟨t0,t1,d0,d1,k1,k2,k3,k4,k5,k6⟩:=wx (T:=T) (D:=D)
  (Ge:=zq (2*a) (2*b) (2*c)) (Go:=zq (2*b1+1) (2*b2+1) (2*b3+1))
  (fun t ht d hd hpar=>by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) s1 c1 a1 s2 c2 a2 (by rw [e1,e2];omega) with h| h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
  (fun t ht d hd hpar=>by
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
 (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
lemma yL {k1 k2 k3 w:ℤ}:
  w∈zq k1 k2 k3↔w= -k1∨w= -k2∨w= -k3∨w=k1-k2-k3∨w=k2-k1-k3∨
   w=k3-k1-k2:=by
 simp only [zq,mem_insert,mem_singleton]
lemma vC {k1 k2 k3 w:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (h:I {k1,k2,k3} 0 w):w∈xz k1 k2 k3:=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 rw [xO]
 omega
lemma v9 {k1 k2 k3 w:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
  (h:I {k1,k2,k3} (-3) w):w= -(k1+k2+k3):=by
 have n1:k1∉({k2,k3}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have n2:k2∉({k3}:Finset ℤ):=by simp only [mem_singleton];omega
 simp only [z7 n1,z7 n2,y4] at h
 omega
lemma vn {k1 k2 k3 o u c:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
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
  exact xP h12 h13 h23 (by rw [show (-1:ℤ)-1= -2 by norm_num] at h1;exact h1)
 ·right
  exact vC h12 h13 h23 (by rw [show (-1:ℤ)+1=0 by norm_num] at h1;exact h1)
lemma qT {k1 k2 k3 o v c:ℤ} (h12:k1≠k2) (h13:k1≠k3) (h23:k2≠k3)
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
 ·exact v9 h12 h13 h23 h1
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
lemma qH {e1 e2 e3 e4 o σ u v:ℤ} (h12:e1<e2) (h23:e2<e3)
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
  fa.imp_right fun h=>h.resolve_left fun h'=>hn (kG hp h')
 have gb:e1+e3+e4+o=σ∨v= -(e1+e3+e4):=
  fb.imp_right fun h=>h.resolve_left fun h'=>hn (kF hp h')
 have gd:e1+e2+e3+o=σ∨v= -(e1+e2+e3):=
  fd.imp_right fun h=>h.resolve_left fun h'=>hn (kL h')
 clear fa fb fd hn
 omega
lemma za {a b c:Prop} (h:a∨b∨c) (hb: ¬b):a∨c:=
 h.imp_right fun h'=>h'.resolve_left hb
lemma kh {e1 e2 e3 e4 u:ℤ} (h12:e1<e2) (h23:e2<e3)
  (hp:e1+e4=e2+e3) (hna:e3-e1≠2*(e2-e1))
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
  refine Or.inl ⟨fun h=> ?_,fun h=> ?_,fun h=> ?_⟩
  ·rcases pb h with h'| h'<;>omega
  ·rcases pc h with h'| h'
   ·exact hna (by omega)
   ·omega
  ·rcases pd h with h'| h'<;>omega
 ·by_cases gb:u∈zq e1 e3 e4
  ·have hb:=pb gb
   refine Or.inr (Or.inl ⟨ga,fun h=> ?_,fun h=> ?_⟩)
   ·rcases hb with h1| h1<;>rcases pc h with h'| h'<;>omega
   ·rcases hb with h1| h1<;>rcases pd h with h'| h'
    ·omega
    ·omega
    ·omega
    ·exact hna (by omega)
  ·by_cases gc:u∈zq e1 e2 e4
   ·have hc:=pc gc
    refine Or.inr (Or.inr (Or.inl ⟨ga,gb,fun h=> ?_⟩))
    rcases hc with h1| h1<;>rcases pd h with h'| h'<;>omega
   ·exact Or.inr (Or.inr (Or.inr ⟨ga,gb,gc⟩))
lemma qR {e1 e2 e3 e4 o σ w:ℤ} (h12:e1<e2) (h23:e2<e3)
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
lemma vI {e1 e2 e3 e4 o σ w:ℤ} (h12:e1<e2) (h23:e2<e3)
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
lemma vH {e1 e2 e3 e4 o σ w:ℤ} (h12:e1<e2) (h23:e2<e3)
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
lemma qQ {e1 e2 e3 e4 o σ w:ℤ} (h12:e1<e2) (h23:e2<e3)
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
lemma qI {e1 e2 e3 e4 o1 o2 σ u v:ℤ} (h12:e1<e2) (h23:e2<e3)
  (hp:e1+e4=e2+e3) (hna:e3-e1≠2*(e2-e1)) (ho:o1<o2)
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
 by_contra hcon
 simp only [mem_insert,mem_singleton,not_or] at hcon
 obtain ⟨⟨n1,n2,n3,n4,n5⟩,hw1,hw2⟩:=hcon
 rcases kh h12 h23 hp hna n1 n2 n3 n4 n5 with
  ⟨nb,nc,nd⟩| ⟨na,nc,nd⟩| ⟨na,nb,nd⟩| ⟨na,nb,nc⟩
 ·rcases qR h12 h23 hp hw1 (za fb1 nb) (za fc1 nc)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases qR h12 h23 hp hw2 (za fb2 nb) (za fc2 nc)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases vI h12 h23 hp hw1 (za fa1 na) (za fc1 nc)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vI h12 h23 hp hw2 (za fa2 na) (za fc2 nc)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases vH h12 h23 hp hw1 (za fa1 na) (za fb1 nb)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vH h12 h23 hp hw2 (za fa2 na) (za fb2 nb)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases qQ h12 h23 hp hw1 (za fa1 na) (za fb1 nb)
    (za fc1 nc) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases qQ h12 h23 hp hw2 (za fa2 na) (za fb2 nb)
    (za fc2 nc) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
lemma vX {e1 e2 e3 e4 o1 o2 σ u v:ℤ} (h12:e1<e2) (h23:e2<e3)
  (hp:e1+e4=e2+e3) (hap:e3-e1=2*(e2-e1)) (ho:o1<o2)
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
 by_contra hcon
 simp only [mem_insert,mem_singleton,not_or] at hcon
 obtain ⟨⟨n1,n2,n3,n4,n5,n6⟩,hw1,hw2⟩:=hcon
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
  rcases vH h12 h23 hp hw1 (za fa1 na) (za fb1 nb)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vH h12 h23 hp hw2 (za fa2 na) (za fb2 nb)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
 ·rcases vI h12 h23 hp hw1 (za fa1 na) (za fc1 gc)
    (za fd1 nd) with ⟨x1,y1⟩| ⟨x1,y1⟩<;>
   rcases vI h12 h23 hp hw2 (za fa2 na) (za fc2 gc)
    (za fd2 nd) with ⟨x2,y2⟩| ⟨x2,y2⟩<;>
   omega
lemma qb {W:Finset ℤ} {k1 k2 k3 o σ u v:ℤ} (h12:k1<k2) (h23:k2<k3)
  (p1:k1%2=0) (p2:k2%2=0) (p3:k3%2=0) (po:o%2=1)
  (hW:insert o {k1,k2,k3}⊆W)
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  k1+k2+k3+o=σ∨
   I (insert o {k1,k2,k3}) (-1) u∨I (insert o {k1,k2,k3}) (-3) v:=by
 obtain ⟨hs,hc,ha,hsum⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) hW
 by_cases he:k1+k2+k3+o=σ
 ·exact Or.inl he
 ·exact Or.inr (h _ hs hc ha (by rw [hsum];exact he))
lemma w7 {W:Finset ℤ} {k1 k2 k3 o σ u v:ℤ} (h12:k1<k2) (h23:k2<k3)
  (p1:k1%2=0) (p2:k2%2=0) (p3:k3%2=0) (po:o%2=1)
  (pu:u%2=0) (pv:v%2=1) (hW:insert o {k1,k2,k3}⊆W)
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  k1+k2+k3+o=σ∨u∈zq k1 k2 k3∨v+o∈zo k1 k2 k3:=
 (qb h12 h23 p1 p2 p3 po hW h).imp_right (qc (c:=0) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
lemma wY {W:Finset ℤ} {k1 k2 k3 o σ u v:ℤ} (h12:k1<k2) (h23:k2<k3)
  (p1:k1%2=0) (p2:k2%2=0) (p3:k3%2=0) (po:o%2=1)
  (pu:u%2=1) (pv:v%2=0) (hW:insert o {k1,k2,k3}⊆W)
  (h: ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  k1+k2+k3+o=σ∨(u-o∈zo k1 k2 k3∨u+o∈xz k1 k2 k3)∨
   v= -(k1+k2+k3):=
 (qb h12 h23 p1 p2 p3 po hW h).imp_right fun h'=>h'.imp
  (vn (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega))
  (qT (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega))
lemma qF {W S D:Finset ℤ} {e1 e2 e3 e4 o1 o2:ℤ} (h12:e1<e2) (h23:e2<e3)
  (hp:e1+e4=e2+e3) (ho:o1<o2)
  (p1:e1%2=0) (p2:e2%2=0) (p3:e3%2=0) (p4:e4%2=0)
  (q1:o1%2=1) (q2:o2%2=1)
  (hCW:({e1,e2,e3,e4}:Finset ℤ)⊆W) (hOW:({o1,o2}:Finset ℤ)⊆W)
  (oS: ∀s∈S,s%2=1) (oD: ∀d∈D,d%2=1) (hD6:6≤D.card)
  (hrow: ∀s∈S,∃σ:ℤ,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→
   ∀H⊆W,H.card=4→L H→H.sum id≠σ→I H (-1) u∨I H (-3) v):
  S.card≤14:=by
 classical
 have h34:e3<e4:=by omega
 have tA:({e2,e3,e4}:Finset ℤ)⊆W:=(subset_insert _ _).trans hCW
 have tB:({e1,e3,e4}:Finset ℤ)⊆W:=
  (insert_subset_insert _ (subset_insert _ _)).trans hCW
 have tC:({e1,e2,e4}:Finset ℤ)⊆W:=
  (insert_subset_insert _ (insert_subset_insert _ (subset_insert _ _))).trans hCW
 have tD:({e1,e2,e3}:Finset ℤ)⊆W:=(insert_subset_insert _ (insert_subset_insert _
  (singleton_subset_iff.mpr (mem_insert_self _ _)))).trans hCW
 have m1:o1∈W:=hOW (mem_insert_self _ _)
 have m2:o2∈W:=hOW (mem_insert_of_mem (mem_singleton_self _))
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
  by_cases hap:e3-e1=2*(e2-e1)
  ·exact ⟨{-e1,-e2,-e3,-e4,e2-e3-e4,e4-e1-e3},card_le_six,
    fun σ u v fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2=>
     vX h12 h23 hp hap ho fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2⟩
  ·exact ⟨{-e1,-e2,-e3,-e4,e3-e2-e4},card_le_five.trans (by norm_num),
    fun σ u v fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2=>
     qI h12 h23 hp hap ho fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2⟩
 have even: ∀s∈S,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=0→
   u∈G∨v∈({-(e1+e4)-o1,-(e1+e4)-o2}:Finset ℤ):=by
  intro s hs d hd u v hu hv pu
  obtain ⟨σ,hσ⟩:=hrow s hs
  have h:=hσ d hd u v hu hv
  have pv:v%2=1:=by have:=oS s hs;have:=oD d hd;omega
  have h13:e1<e3:=h12.trans h23
  have h24:e2<e4:=h23.trans h34
  rcases hG σ u v
    (w7 h23 h34 p2 p3 p4 q1 pu pv (insert_subset m1 tA) h)
    (w7 h23 h34 p2 p3 p4 q2 pu pv (insert_subset m2 tA) h)
    (w7 h13 h34 p1 p3 p4 q1 pu pv (insert_subset m1 tB) h)
    (w7 h13 h34 p1 p3 p4 q2 pu pv (insert_subset m2 tB) h)
    (w7 h12 h24 p1 p2 p4 q1 pu pv (insert_subset m1 tC) h)
    (w7 h12 h24 p1 p2 p4 q2 pu pv (insert_subset m2 tC) h)
    (w7 h12 h23 p1 p2 p3 q1 pu pv (insert_subset m1 tD) h)
    (w7 h12 h23 p1 p2 p3 q2 pu pv (insert_subset m2 tD) h)
   with h'| h'| h'
  ·exact Or.inl h'
  ·right;rw [mem_insert];left;omega
  ·right;rw [mem_insert,mem_singleton];right;omega
 have odd: ∀s∈S,∀d∈D,∀u v:ℤ,s+d=2*u→s-d=2*v→u%2=1→
   u∈y5 e1 e2 e3 e4 o1:=by
  intro s hs d hd u v hu hv pu
  obtain ⟨σ,hσ⟩:=hrow s hs
  have h:=hσ d hd u v hu hv
  have pv:v%2=0:=by have:=oS s hs;have:=oD d hd;omega
  exact qH h12 h23 hp
   (wY h23 h34 p2 p3 p4 q1 pu pv (insert_subset m1 tA) h)
   (wY (h12.trans h23) h34 p1 p3 p4 q1 pu pv (insert_subset m1 tB) h)
   (wY h12 h23 p1 p2 p3 q1 pu pv (insert_subset m1 tD) h)
 have blockE: ∀S' D':Finset ℤ,S'⊆S→D'⊆D→(∀s∈S',∀d∈D',(s+d)%4=0)→
   S'.card+D'.card≤10∨S'.card=0∨D'.card=0:=by
  intro S' D' hS' hD' h4
  have:=xG (T:=S') (D:=D') (P:=G.image (2* ·))
   (S:=({-(e1+e4)-o1,-(e1+e4)-o2}:Finset ℤ).image (2* ·)) (δ:=0)
   (fun s hs d hd=>by
    have e1':s+d=2*((s+d)/2):=by have:=h4 s hs d hd;omega
    have e2':s-d=2*((s-d)/2):=by have:=h4 s hs d hd;omega
    rcases even s (hS' hs) d (hD' hd) _ _ e1' e2' (by have:=h4 s hs d hd;omega) with h| h
    ·exact Or.inl (mem_image.mpr ⟨_,h,e1'.symm⟩)
    ·exact Or.inr (mem_image.mpr ⟨_,h,by rw [sub_zero];exact e2'.symm⟩))
  have c1:(G.image (2* ·)).card≤6:=card_image_le.trans cG
  have c2:(({-(e1+e4)-o1,-(e1+e4)-o2}:Finset ℤ).image (2* ·)).card≤2:=
   card_image_le.trans card_le_two
  omega
 have blockO: ∀S' D':Finset ℤ,S'⊆S→D'⊆D→(∀s∈S',∀d∈D',(s+d)%4=2)→
   S'.card+D'.card≤15∨S'.card=0∨D'.card=0:=by
  intro S' D' hS' hD' h4
  have:=yz (T:=S') (D:=D') (P:=(y5 e1 e2 e3 e4 o1).image (2* ·)) (S:= ∅)
   (δ:=0) (fun s hs d hd=>by
    have e1':s+d=2*((s+d)/2):=by have:=h4 s hs d hd;omega
    have e2':s-d=2*((s-d)/2):=by have:=h4 s hs d hd;omega
    exact Or.inl (mem_image.mpr ⟨_,odd s (hS' hs) d (hD' hd) _ _ e1' e2'
     (by have:=h4 s hs d hd;omega),e1'.symm⟩))
  have c1:((y5 e1 e2 e3 e4 o1).image (2* ·)).card≤14:=
   card_image_le.trans (wE _ _ _ _ _)
  rw [card_empty] at this
  omega
 set D1:=D.filter (fun d=>d%4=1) with hD1
 set D3:=D.filter (fun d=> ¬d%4=1) with hD3
 set S1:=S.filter (fun s=>s%4=1) with hS1
 set S3:=S.filter (fun s=> ¬s%4=1) with hS3
 have cD:D1.card+D3.card=D.card:=card_filter_add_card_filter_not _
 have cS:S1.card+S3.card=S.card:=card_filter_add_card_filter_not _
 have mS1: ∀s∈S1,s%4=1:=fun s hs=>(mem_filter.mp hs).2
 have mS3: ∀s∈S3,s%4=3:=fun s hs=>by
  have:=oS s (mem_filter.mp hs).1;have:=(mem_filter.mp hs).2;omega
 have mD1: ∀d∈D1,d%4=1:=fun d hd=>(mem_filter.mp hd).2
 have mD3: ∀d∈D3,d%4=3:=fun d hd=>by
  have:=oD d (mem_filter.mp hd).1;have:=(mem_filter.mp hd).2;omega
 have k1:=blockE S1 D3 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd=>by
  have:=mS1 s hs;have:=mD3 d hd;omega)
 have k2:=blockE S3 D1 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd=>by
  have:=mS3 s hs;have:=mD1 d hd;omega)
 have k3:=blockO S1 D1 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd=>by
  have:=mS1 s hs;have:=mD1 d hd;omega)
 have k4:=blockO S3 D3 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd=>by
  have:=mS3 s hs;have:=mD3 d hd;omega)
 omega
lemma k8 {W T D:Finset ℤ} {e1 e2 e3 e4 o1 o2:ℤ} (h12:e1<e2) (h23:e2<e3)
  (hp:e1+e4=e2+e3) (ho:o1<o2)
  (p1:e1%2=0) (p2:e2%2=0) (p3:e3%2=0) (p4:e4%2=0)
  (q1:o1%2=1) (q2:o2%2=1)
  (hCW:({e1,e2,e3,e4}:Finset ℤ)⊆W) (hOW:({o1,o2}:Finset ℤ)⊆W)
  (hD6:6≤D.card)
  (hT: ∀t∈T,∃σ:ℤ,∀d∈D,∀H⊆W,H.card=4→L H→H.sum id≠σ→
   I H (-1) (t+d)):T.card≤10:=by
 have tA:({e2,e3,e4}:Finset ℤ)⊆W:=(subset_insert _ _).trans hCW
 have sA1:insert o1 {e2,e3,e4}⊆W:=insert_subset (hOW (mem_insert_self _ _)) tA
 have sA2:insert o2 {e2,e3,e4}⊆W:=
  insert_subset (hOW (mem_insert_of_mem (mem_singleton_self _))) tA
 have sB1:insert o1 {e1,e3,e4}⊆W:=insert_subset (hOW (mem_insert_self _ _))
  ((insert_subset_insert _ (subset_insert _ _)).trans hCW)
 obtain ⟨a1s,a1c,a1a,a1e⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) sA1
 obtain ⟨a2s,a2c,a2a,a2e⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) sA2
 obtain ⟨b1s,b1c,b1a,b1e⟩:=x8 (c:=0) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) sB1
 obtain ⟨t0,t1,d0,d1,k1,k2,k3,k4,k5,k6⟩:=wx (T:=T) (D:=D)
  (Ge:=zq e2 e3 e4) (Go:=y5 e1 e2 e3 e4 o1)
  (fun t ht d hd hpar=>by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) a1s a1c a1a a2s a2c a2a (by rw [a1e,a2e];omega) with h| h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h
   ·exact xk (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
  (fun t ht d hd hpar=>by
   obtain ⟨σ,hσ⟩:=hT t ht
   rcases xy (hσ d hd) a1s a1c a1a b1s b1c b1a (by rw [a1e,b1e];omega) with h| h
   ·exact kG hp (vn (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h)
   ·exact kF hp (vn (c:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) h))
 have g1:(zq e2 e3 e4).card≤6:=card_le_six
 have g2:=wE e1 e2 e3 e4 o1
 omega
theorem qJ {H S X:Finset ℤ} (hHc:H.card=4) (hS7:7≤S.card)
  (hX: ∀x∈X,∀s∈S,I H (-1) (x+s)∨I H (-3) (x-s)):X.card≤15:=by
 classical
 obtain ⟨h1,h2,h3,h4,l12,l23,l34,rfl⟩:=zx hHc
 have n1:h1∉({h2,h3,h4}:Finset ℤ):=by simp only [mem_insert,mem_singleton];omega
 have mP: ∀v,I (insert h1 {h2,h3,h4}) (-1) v→v∈zq h2 h3 h4∪
   (zo h2 h3 h4).image (· +h1)∪(xz h2 h3 h4).image (· -h1):=by
  intro v h
  rcases (z7 n1).mp h with h'| h'| h'
  ·exact mem_union_left _ (mem_union_left _ (va (by omega) (by omega) (by omega) h'))
  ·refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v-h1,xP (by omega)
    (by omega) (by omega) (by rwa [show (-1:ℤ)-1= -2 by norm_num] at h'),by ring⟩))
  ·exact mem_union_right _ (mem_image.mpr ⟨v+h1,vC (by omega) (by omega) (by omega)
    (by rwa [show (-1:ℤ)+1=0 by norm_num] at h'),by ring⟩)
 have mQ: ∀v,I (insert h1 {h2,h3,h4}) (-3) v→
   v∈insert (-(h2+h3+h4)) ((zo h2 h3 h4).image (· -h1)):=by
  intro v h
  rcases (z7 n1).mp h with h'| h'| h'
  ·exact mem_insert.mpr (Or.inl (v9 (by omega) (by omega) (by omega) h'))
  ·have:=zv h'
   have c3:({h2,h3,h4}:Finset ℤ).card≤3:=card_le_three
   norm_num at this;omega
  ·exact mem_insert_of_mem (mem_image.mpr ⟨v+h1,xP (by omega) (by omega) (by omega)
    (by rwa [show (-3:ℤ)+1= -2 by norm_num] at h'),by ring⟩)
 have cP:(zq h2 h3 h4∪(zo h2 h3 h4).image (· +h1)∪
   (xz h2 h3 h4).image (· -h1)).card≤16:=by
  have u1:=card_union_le (zq h2 h3 h4∪(zo h2 h3 h4).image (· +h1))
   ((xz h2 h3 h4).image (· -h1))
  have u2:=card_union_le (zq h2 h3 h4) ((zo h2 h3 h4).image (· +h1))
  have g:(zq h2 h3 h4).card≤6:=card_le_six
  have e:((zo h2 h3 h4).image (· +h1)).card≤3:=card_image_le.trans card_le_three
  have d:((xz h2 h3 h4).image (· -h1)).card≤7:=
   card_image_le.trans (vY _ _ _)
  omega
 have cQ:(insert (-(h2+h3+h4)) ((zo h2 h3 h4).image (· -h1))).card≤4:=by
  have e:((zo h2 h3 h4).image (· -h1)).card≤3:=card_image_le.trans card_le_three
  have:=card_insert_le (-(h2+h3+h4)) ((zo h2 h3 h4).image (· -h1))
  omega
 rcases xG (T:=X) (D:=S) (δ:=0) (fun x hx s hs=>by
  rcases hX x hx s hs with h| h
  ·exact Or.inl (mP _ h)
  ·right;rw [sub_zero];exact mQ _ h) with h| h| h
 ·omega
 ·omega
 ·omega
theorem qK {Y Z X:Finset ℤ} {c0:ℤ} (hY: ∀y∈Y,y%2=c0%2)
  (hZ: ∀z∈Z,z%2≠c0%2) (fY:Free 5 Y) (hY6:6≤Y.card) (hZ5:5≤Z.card)
  (hYZ:Y.card=6→6≤Z.card)
  (hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)):
  X.card≤14:=by
 classical
 rcases X.eq_empty_or_nonempty with hXe| ⟨x0,hx0⟩
 ·rw [hXe,card_empty];omega
 obtain ⟨z0,hz0⟩:Z.Nonempty:=card_pos.mp (by omega)
 have cY:=z8 fY
 obtain ⟨C,O,r,q,hq,eC,oO,hCne,hOne,hle,hcard,hYCO,hfree⟩:=
  zp (by omega:2≤Y.card)
 obtain ⟨fC,-⟩:=hfree 4 fY
 have cC:=zg fC
 have hq0:q≠0:=hq.ne'
 obtain ⟨pq,pr⟩:q%2=0∧r%2=c0%2:=by
  obtain ⟨e,he⟩:=hCne
  obtain ⟨o,ho⟩:=hOne
  have ye:=hY (zX r q e) (by rw [hYCO];exact mem_image_of_mem _ (mem_union_left _ he))
  have yo:=hY (zX r q o) (by rw [hYCO];exact mem_image_of_mem _ (mem_union_right _ ho))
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
  intro x hx z hz hn H hH hHc hHa
  by_cases hs:H.sum id=σf x hx
  ·exact Or.inr hs
  ·left
   rcases hσf x hx H hH hHc hHa hs z hz with h| h
   ·exfalso
    obtain ⟨H',-,rfl⟩:=zt (hYCO▸hH)
    obtain ⟨w',hw',-⟩:=(z9 hq0).mp h
    exact hn ⟨w',by linarith⟩
   ·have h':=yd h
    rwa [show-(x-z)=z-x by ring,neg_neg] at h'
 have bad2: ∀x∈X,(Z.filter (fun z=> ¬q∣x+z+r)).card≤2:=by
  intro x hx
  have h:=(ku (Q:=(Z.filter (fun z=> ¬q∣x+z+r)).image (fun z=>z-x)) fY hY6
   (fun w hw=>by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hw
    obtain ⟨hz1,hz2⟩:=mem_filter.mp hz
    exact ⟨σf x hx,k1 x hx z hz1 hz2⟩)).1
  rwa [card_image_of_injective _ (fun a b hab=>by simpa using hab)] at h
 have cong: ∀x∈X,q∣x-x0:=by
  intro x hx
  obtain ⟨z,hz,h1,h2⟩: ∃z∈Z,q∣x+z+r∧q∣x0+z+r:=by
   by_contra hn
   push Not at hn
   have hsub:Z.filter (fun z=> ¬ ¬q∣x+z+r)⊆
     Z.filter (fun z=> ¬q∣x0+z+r):=by
    intro z hz
    obtain ⟨hz1,hz2⟩:=mem_filter.mp hz
    exact mem_filter.mpr ⟨hz1,hn z hz1 (not_not.mp hz2)⟩
   have s1:=card_filter_add_card_filter_not (s:=Z) (fun z=> ¬q∣x+z+r)
   have:=card_le_card hsub
   have:=bad2 x hx
   have:=bad2 x0 hx0
   omega
  have:=dvd_sub h1 h2
  rwa [show x+z+r-(x0+z+r)=x-x0 by ring] at this
 by_cases hb: ∃z∈Z,¬q∣x0+z+r
 ·obtain ⟨zb,hzb,hnb⟩:=hb
  have nb: ∀x∈X,¬q∣x+zb+r:=by
   intro x hx hd
   apply hnb
   have:=dvd_sub hd (cong x hx)
   rwa [show x+zb+r-(x-x0)=x0+zb+r by ring] at this
  have h:=(ku (Q:=X.image (fun x=>zb-x)) fY hY6 (fun w hw=>by
   obtain ⟨x,hx,rfl⟩:=mem_image.mp hw
   exact ⟨σf x hx,k1 x hx zb hzb (nb x hx)⟩)).1
  rw [card_image_of_injective _ (fun a b hab=>by simpa using hab)] at h
  omega
 push Not at hb
 have F1: ∀x∈X,∀z∈Z,q∣x+z+r:=by
  intro x hx z hz
  have:=dvd_add (hb z hz) (cong x hx)
  rwa [show x0+z+r+(x-x0)=x+z+r by ring] at this
 obtain ⟨q',rfl⟩: ∃q',q=2*q':=⟨q/2,by omega⟩
 have hq':q'≠0:=by omega
 have hX: ∀x∈X,∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z):=fun x hx=>⟨σf x hx,hσf x hx⟩
 have hsh:(C.card=4∧O.card=3)∨(C.card=3∧O.card=3)∨
   (C.card=4∧O.card=2):=by omega
 by_cases hco:2*q'∣2*z0-2*r
 ·obtain ⟨S,D,cS,cD,oS,oD,hrow⟩:=vU hq' hYCO pr hZ hx0 hz0 F1 hco hX
  rw [←cS]
  rcases hsh with ⟨h4,h3⟩| ⟨h3,h3'⟩| ⟨h4,h2⟩
  ·obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,b3,h12,h23,rfl⟩:=ym oO h3
   exact vE hab hbc h12 h23 (fun x hx=>mem_union_left _ (by
    simp only [mem_insert,mem_singleton] at hx⊢;tauto)) subset_union_right oS oD
    (by omega) hrow
  ·obtain ⟨a,b,c,hab,hbc,rfl⟩:=zM eC h3
   obtain ⟨b1,b2,b3,h12,h23,rfl⟩:=ym oO h3'
   exact vE hab hbc h12 h23 subset_union_left subset_union_right oS oD (by omega) hrow
  ·obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,l12,m1,m2⟩: ∃b1 b2:ℤ,b1<b2∧2*b1+1∈O∧2*b2+1∈O:=by
    obtain ⟨a',b',hne,ma,mb⟩:=yC oO (by omega)
    rcases lt_or_gt_of_ne hne with h| h
    ·exact ⟨a',b',h,ma,mb⟩
    ·exact ⟨b',a',h,mb,ma⟩
   have hp:2*a+2*d=2*b+2*c:=by
    have h:=fC _ (subset_refl _) h4
    rw [zw (by omega) (by omega) (by omega)] at h
    omega
   exact qF (by omega) (by omega) hp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) subset_union_left
    (insert_subset (mem_union_right _ m1) (singleton_subset_iff.mpr (mem_union_right _ m2)))
    oS oD (by have:=hYZ (by omega);omega) hrow
 ·obtain ⟨T,D,cT,cD,hrow⟩:=qk hq' hYCO hx0 hz0 F1 hco hX
  rw [←cT]
  rcases hsh with ⟨h4,h3⟩| ⟨h3,h3'⟩| ⟨h4,h2⟩
  ·obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,b3,h12,h23,rfl⟩:=ym oO h3
   exact (ql hab hbc h12 h23 (fun x hx=>mem_union_left _ (by
    simp only [mem_insert,mem_singleton] at hx⊢;tauto)) subset_union_right
    (by omega) hrow).trans (by norm_num)
  ·obtain ⟨a,b,c,hab,hbc,rfl⟩:=zM eC h3
   obtain ⟨b1,b2,b3,h12,h23,rfl⟩:=ym oO h3'
   exact (ql hab hbc h12 h23 subset_union_left subset_union_right (by omega)
    hrow).trans (by norm_num)
  ·obtain ⟨a,b,c,d,hab,hbc,hcd,rfl⟩:=zI eC h4
   obtain ⟨b1,b2,l12,m1,m2⟩: ∃b1 b2:ℤ,b1<b2∧2*b1+1∈O∧2*b2+1∈O:=by
    obtain ⟨a',b',hne,ma,mb⟩:=yC oO (by omega)
    rcases lt_or_gt_of_ne hne with h| h
    ·exact ⟨a',b',h,ma,mb⟩
    ·exact ⟨b',a',h,mb,ma⟩
   have hp:2*a+2*d=2*b+2*c:=by
    have h:=fC _ (subset_refl _) h4
    rw [zw (by omega) (by omega) (by omega)] at h
    omega
   exact (k8 (by omega) (by omega) hp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) subset_union_left
    (insert_subset (mem_union_right _ m1) (singleton_subset_iff.mpr (mem_union_right _ m2)))
    (by have:=hYZ (by omega);omega) hrow).trans (by norm_num)
lemma xX {H:Finset ℤ} {z c x y:ℤ} (hH: ∀h∈H,h%2=c%2) (hz:z%2≠c%2)
  (hHc:H.card=4) (hx:x%2=0) (hy:y%2=1) (hn: ¬I H (-2) x)
  (h:I (insert z H) (-2) x∨I (insert z H) 4 y):I H 3 (y-z):=by
 have hzH:z∉H:=fun hm=>hz (hH z hm)
 rcases h with h| h
 ·rcases (z7 hzH).mp h with h1| h1| h1
  ·exact absurd h1 hn
  ·have:=z5 hH h1;omega
  ·have:=z5 hH h1;omega
 ·rcases (z7 hzH).mp h with h1| h1| h1
  ·have h4:((H.card:ℤ))=4:=by rw [hHc];norm_num
   have:=zZ (G:=H) (by rw [h4];exact h1)
   have:=yf hH hHc
   omega
  ·rwa [show (4:ℤ)-1=3 by norm_num] at h1
  ·have:=zv h1;rw [hHc] at this;norm_num at this
lemma qg {H:Finset ℤ} {z c x y:ℤ} (hH: ∀h∈H,h%2=c%2) (hz:z%2≠c%2)
  (hHc:H.card=4) (hx:x%2=1) (hy:y%2=0)
  (h:I (insert z H) (-2) x∨I (insert z H) 4 y):
  (I H (-1) (x+z)∨I H (-3) (x-z))∨y=H.sum id:=by
 have hzH:z∉H:=fun hm=>hz (hH z hm)
 rcases h with h| h
 ·rcases (z7 hzH).mp h with h1| h1| h1
  ·have:=z5 hH h1;omega
  ·left;right;rwa [show (-2:ℤ)-1= -3 by norm_num] at h1
  ·left;left;rwa [show (-2:ℤ)+1= -1 by norm_num] at h1
 ·rcases (z7 hzH).mp h with h1| h1| h1
  ·right
   have h4:((H.card:ℤ))=4:=by rw [hHc];norm_num
   exact zZ (G:=H) (by rw [h4];exact h1)
  ·have:=z5 hH h1;omega
  ·have:=zv h1;rw [hHc] at this;norm_num at this
lemma kp {A B:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (hA6:6≤A.card) {x y σ:ℤ} (hx:x%2=0) (hy:y%2=1)
  (h: ∀H⊆B,H.card=4→L H→ ∀a∈A,
   I (insert a H) (-2) x∨I (insert a H) 4 y∨(insert a H).sum id=σ):
  ∀H⊆B,H.card=4→L H→I H (-2) x:=by
 classical
 intro H hH hHc hHa
 by_contra hn
 have hpar: ∀h∈H,h%2=1%2:=fun h hh=>by have:=oB h (hH hh);omega
 have key: ∀a∈A,I H 3 (y-a)∨a=σ-H.sum id:=by
  intro a ha
  have haH:a∉H:=fun hm=>by have:=eA a ha;have:=oB a (hH hm);omega
  have hz:a%2≠1%2:=by have:=eA a ha;omega
  rcases h H hH hHc hHa a ha with h1| h1| h1
  ·exact Or.inl (xX hpar hz hHc hx hy hn (Or.inl h1))
  ·exact Or.inl (xX hpar hz hHc hx hy hn (Or.inr h1))
  ·right;rw [sum_insert haH,id_eq] at h1;linarith
 have h1:(A.filter (fun a=>I H 3 (y-a))).card≤4:=
  zF hHc (f:=fun a=>y-a) (fun a b hab=>by simpa using hab)
   (fun u hu=>(mem_filter.mp hu).2)
 have h2:A.filter (fun a=> ¬I H 3 (y-a))⊆{σ-H.sum id}:=by
  intro a ha
  obtain ⟨ha1,ha2⟩:=mem_filter.mp ha
  exact mem_singleton.mpr ((key a ha1).resolve_left ha2)
 have h3:=card_le_card h2
 rw [card_singleton] at h3
 have:=card_filter_add_card_filter_not (s:=A) (fun a=>I H 3 (y-a))
 omega
lemma qP {A B:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (hB5:5≤B.card) {x y:ℤ} (hx:x%2=0) (hy:y%2=1)
  (h: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   I (insert b H) (-2) x∨I (insert b H) 4 y):
  ∀H⊆A,H.card=4→L H→I H (-2) x:=by
 intro H hH hHc hHa
 by_contra hn
 have hpar: ∀h∈H,h%2=0%2:=fun h hh=>by have:=eA h (hH hh);omega
 have:=zF hHc (C:=B) (f:=fun b=>y-b)
  (fun a b hab=>by simpa using hab)
  (fun b hb=>xX hpar (by have:=oB b hb;omega) hHc hx hy hn (h H hH hHc hHa b hb))
 omega
lemma xI {H Z:Finset ℤ} {c x y:ℤ} (hH: ∀h∈H,h%2=c%2)
  (hZ: ∀z∈Z,z%2≠c%2) (hHc:H.card=4) (hx:x%2=1) (hy:y%2=0)
  (h: ∀z∈Z,I (insert z H) (-2) x∨I (insert z H) 4 y):
  (∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z))∨y=H.sum id:=by
 by_cases hyH:y=H.sum id
 ·exact Or.inr hyH
 ·left
  intro z hz
  rcases qg hH (hZ z hz) hHc hx hy (h z hz) with h1| h1
  ·exact h1
  ·exact absurd h1 hyH
lemma vL {H Z T D:Finset ℤ} {κ:ℤ} (hHc:H.card=4) (hZ7:7≤Z.card)
  (h: ∀t∈T,∀d∈D,(∀z∈Z,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨
   κ-t+d=H.sum id):
  T.card+D.card≤18∨T.card=0∨D.card=0:=by
 classical
 set P:=((T×ˢ D).image (fun q=>q.1+q.2)).filter
  (fun x=> ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)) with hP
 have hPc:P.card≤15:=qJ hHc hZ7 (fun x hx=>(mem_filter.mp hx).2)
 have:=yz (T:=T) (D:=D) (P:=P) (S:={0}) (δ:=κ-H.sum id)
  (fun t ht d hd=>by
   rcases h t ht d hd with h1| h1
   ·left
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩,h1⟩
   ·right;rw [mem_singleton];linarith)
 rw [card_singleton] at this
 omega
lemma yK {T D P:Finset ℤ} (h: ∀t∈T,∀d∈D,t+d∈P):
  T.card+D.card≤P.card+1∨T.card=0∨D.card=0:=by
 have:=yz (T:=T) (D:=D) (P:=P) (S:= ∅) (δ:=0)
  (fun t ht d hd=>Or.inl (h t ht d hd))
 rw [card_empty] at this
 omega
lemma xU {Y Z T D:Finset ℤ} {c κ:ℤ} (hY: ∀y∈Y,y%2=c%2)
  (hZ: ∀z∈Z,z%2≠c%2) (fY:Free 5 Y) (hY6:6≤Y.card) (hZ5:5≤Z.card)
  (hYZ:Y.card=6→6≤Z.card)
  (h: ∀t∈T,∀d∈D,∀H⊆Y,H.card=4→L H→
   (∀z∈Z,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨κ-t+d=H.sum id):
  T.card+D.card≤15∨T.card=0∨D.card=0:=by
 classical
 set P:=((T×ˢ D).image (fun q=>q.1+q.2)).filter
  (fun x=> ∃σ:ℤ,∀H⊆Y,H.card=4→L H→H.sum id≠σ→
   ∀z∈Z,I H (-1) (x+z)∨I H (-3) (x-z)) with hP
 have hPc:P.card≤14:=qK hY hZ fY hY6 hZ5 hYZ (fun x hx=>(mem_filter.mp hx).2)
 have:=yK (T:=T) (D:=D) (P:=P) (fun t ht d hd=>by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine ⟨κ-t+d,fun H hH hHc hHa hne z hz=> ?_⟩
  rcases h t ht d hd H hH hHc hHa with h1| h1
  ·exact h1 z hz
  ·exact absurd h1.symm hne)
 omega
lemma xZ {T D I0 I1:Finset ℤ} {e0:ℤ} {k0 k1 o0 o1:ℕ} (hI0:I0.card≤k0)
  (hI1:I1.card≤k1)
  (he0: ∀t∈T,(t-e0)%2=0→ ∀d∈D,(t+d)%2=0→t+d∈I0)
  (he1: ∀t∈T,(t-e0)%2=1→ ∀d∈D,(t+d)%2=0→t+d∈I1)
  (ho0: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=0)→T'.card+D.card≤o0∨T'.card=0)
  (ho1: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→T'.card+D.card≤o1∨T'.card=0)
  (hD:0<D.card) (hD8:D.card≤8):
  T.card+D.card≤k0+k1+2∨T.card+D.card≤k0+8∨T.card+D.card≤k1+8∨
   T.card+2*D.card≤o0+k1+1∨T.card+2*D.card≤o1+k0+1∨
   T.card+D.card≤o0∨T.card+D.card≤o1:=by
 set T0:=T.filter (fun t=>t%2=0) with hT0
 set T1:=T.filter (fun t=> ¬t%2=0) with hT1
 set D0:=D.filter (fun d=>d%2=0) with hD0
 set D1:=D.filter (fun d=> ¬d%2=0) with hD1
 have sT:T0.card+T1.card=T.card:=card_filter_add_card_filter_not _
 have sD:D0.card+D1.card=D.card:=card_filter_add_card_filter_not _
 have mT0: ∀t∈T0,t∈T∧t%2=0:=fun t ht=>mem_filter.mp ht
 have mT1: ∀t∈T1,t∈T∧t%2=1:=fun t ht=>by
  obtain ⟨h1,h2⟩:=mem_filter.mp ht;exact ⟨h1,by omega⟩
 have mD0: ∀d∈D0,d∈D∧d%2=0:=fun d hd=>mem_filter.mp hd
 have mD1: ∀d∈D1,d∈D∧d%2=1:=fun d hd=>by
  obtain ⟨h1,h2⟩:=mem_filter.mp hd;exact ⟨h1,by omega⟩
 have all0:D1.card=0→ ∀d∈D,d%2=0%2:=fun h0 d hd=>by
  by_contra hne
  have hm:d∈D1:=mem_filter.mpr ⟨hd,by omega⟩
  rw [card_eq_zero] at h0
  rw [h0] at hm
  simp at hm
 have all1:D0.card=0→ ∀d∈D,d%2=1%2:=fun h0 d hd=>by
  by_contra hne
  have hm:d∈D0:=mem_filter.mpr ⟨hd,by omega⟩
  rw [card_eq_zero] at h0
  rw [h0] at hm
  simp at hm
 rcases Int.emod_two_eq_zero_or_one e0 with he| he
 ·
  have g00:T0.card+D0.card≤I0.card+1∨T0.card=0∨D0.card=0:=
   yK (fun t ht d hd=>he0 t (mT0 t ht).1 (by have:=(mT0 t ht).2;omega) d
    (mD0 d hd).1 (by have:=(mT0 t ht).2;have:=(mD0 d hd).2;omega))
  have g11:T1.card+D1.card≤I1.card+1∨T1.card=0∨D1.card=0:=
   yK (fun t ht d hd=>he1 t (mT1 t ht).1 (by have:=(mT1 t ht).2;omega) d
    (mD1 d hd).1 (by have:=(mT1 t ht).2;have:=(mD1 d hd).2;omega))
  have q1:D1.card=0→T1.card+D.card≤o1∨T1.card=0:=fun h0=>
   ho1 0 (all0 h0) T1 (filter_subset _ _) (fun t ht=>by
    have:=(mT1 t ht).2;omega)
  have q0:D0.card=0→T0.card+D.card≤o0∨T0.card=0:=fun h0=>
   ho0 1 (all1 h0) T0 (filter_subset _ _) (fun t ht=>by
    have:=(mT0 t ht).2;omega)
  omega
 ·
  have g00:T0.card+D0.card≤I1.card+1∨T0.card=0∨D0.card=0:=
   yK (fun t ht d hd=>he1 t (mT0 t ht).1 (by have:=(mT0 t ht).2;omega) d
    (mD0 d hd).1 (by have:=(mT0 t ht).2;have:=(mD0 d hd).2;omega))
  have g11:T1.card+D1.card≤I0.card+1∨T1.card=0∨D1.card=0:=
   yK (fun t ht d hd=>he0 t (mT1 t ht).1 (by have:=(mT1 t ht).2;omega) d
    (mD1 d hd).1 (by have:=(mT1 t ht).2;have:=(mD1 d hd).2;omega))
  have q1:D1.card=0→T1.card+D.card≤o0∨T1.card=0:=fun h0=>
   ho0 0 (all0 h0) T1 (filter_subset _ _) (fun t ht=>by
    have:=(mT1 t ht).2;omega)
  have q0:D0.card=0→T0.card+D.card≤o1∨T0.card=0:=fun h0=>
   ho1 1 (all1 h0) T0 (filter_subset _ _) (fun t ht=>by
    have:=(mT0 t ht).2;omega)
  omega
theorem vf {A B T D:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fAB:Free 6 (A∪B)) (fA:Free 5 A) (fB:Free 5 B) (hle:B.card≤A.card)
  (h12:12≤A.card+B.card) (hD5:5≤D.card) (hD8:D.card≤8)
  (hD12:A.card+B.card=12→D.card=6∨D.card=8) {κ e0:ℤ} (hκ:κ%2=1)
  (hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d)∨G.sum id=t-e0):
  T.card+D.card+A.card+B.card≤32:=by
 classical
 have cA:=z8 fA
 have hAB:Disjoint A B:=disjoint_left.mpr fun x hx hx'=>by
  have:=eA x hx;have:=oB x hx';omega
 have c13:A.card+B.card≤13:=by
  have:=zu fAB;rwa [card_union_of_disjoint hAB] at this
 have hparA: ∀H⊆A,∀h∈H,h%2=0%2:=fun H hH h hh=>by
  have:=eA h (hH hh);omega
 have hparB: ∀H⊆B,∀h∈H,h%2=1%2:=fun H hH h hh=>by
  have:=oB h (hH hh);omega
 have treeA: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   insert b H⊆A∪B∧(insert b H).card=5∧L (insert b H)∧b∉H:=by
  intro H hH hHc hHa b hb
  obtain ⟨hbH,hGa⟩:=zc (a:=b) (hparA H hH) (by have:=oB b hb;omega) hHa
  exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
   by rw [card_insert_of_notMem hbH,hHc],hGa,hbH⟩
 have treeB: ∀H⊆B,H.card=4→L H→ ∀a∈A,
   insert a H⊆A∪B∧(insert a H).card=5∧L (insert a H)∧a∉H:=by
  intro H hH hHc hHa a ha
  obtain ⟨haH,hGa⟩:=zc (a:=a) (hparB H hH) (by have:=eA a ha;omega) hHa
  exact ⟨insert_subset (mem_union_left _ ha) (hH.trans subset_union_right),
   by rw [card_insert_of_notMem haH,hHc],hGa,haH⟩
 set I0:=((T×ˢ D).image (fun q=>q.1+q.2)).filter
  (fun z=> ∀H⊆A,H.card=4→L H→I H (-2) z) with hI0def
 have he0: ∀t∈T,(t-e0)%2=0→ ∀d∈D,(t+d)%2=0→t+d∈I0:=by
  intro t ht hq d hd hx
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine qP eA oB (by omega) hx (y:=κ-t+d) (by omega) (fun H hH hHc hHa b hb=> ?_)
  obtain ⟨hs,hc,haf,hbH⟩:=treeA H hH hHc hHa b hb
  rcases hT t ht d hd _ hs hc haf with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·exfalso
   rw [sum_insert hbH,id_eq] at h1
   have h1':b+H.sum id=t-e0:=h1
   have:=yf (hparA H hH) hHc
   have:=oB b hb
   omega
 have hI0c:=(vy fA (by omega) (Z:=I0) (fun z hz=>(mem_filter.mp hz).2)).2 (by omega)
 set I1:=((T×ˢ D).image (fun q=>q.1+q.2)).filter
  (fun z=> ∀H⊆B,H.card=4→L H→I H (-2) z) with hI1def
 have he1: ∀t∈T,(t-e0)%2=1→ ∀d∈D,(t+d)%2=0→t+d∈I1:=by
  intro t ht _ d hd hx
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine kp eA oB (by omega) hx (y:=κ-t+d) (by omega) (σ:=t-e0)
   (fun H hH hHc hHa a ha=> ?_)
  obtain ⟨hs,hc,haf,-⟩:=treeB H hH hHc hHa a ha
  exact hT t ht d hd _ hs hc haf
 have hI1c:=vy fB (by omega) (Z:=I1) (fun z hz=>(mem_filter.mp hz).2)
 have hxy: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀t∈T,(t+p)%2=1→ ∀d∈D,
   (t+d)%2=1∧(κ-t+d)%2=0:=fun p hp t _ htp d hd=>by
  have:=hp d hd;omega
 have ho0: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=0)→T'.card+D.card≤15∨T'.card=0:=by
  intro p hp T' hT' hT'p
  have factA: ∀t∈T',∀d∈D,∀H⊆A,H.card=4→L H→
    (∀z∈B,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨
     κ-t+d=H.sum id:=by
   intro t ht d hd H hH hHc hHa
   obtain ⟨x1,x2⟩:=hxy p hp t (hT' ht) (hT'p t ht).1 d hd
   refine xI (hparA H hH) (fun z hz=>by have:=oB z hz;omega) hHc x1 x2
    (fun b hb=> ?_)
   obtain ⟨hs,hc,haf,hbH⟩:=treeA H hH hHc hHa b hb
   rcases hT t (hT' ht) d hd _ hs hc haf with h1| h1| h1
   ·exact Or.inl h1
   ·exact Or.inr h1
   ·exfalso
    rw [sum_insert hbH,id_eq] at h1
    have h1':b+H.sum id=t-e0:=h1
    have:=yf (hparA H hH) hHc
    have:=oB b hb
    have:=(hT'p t ht).2
    omega
  rcases xU (c:=0) (fun y hy=>by have:=eA y hy;omega)
    (fun z hz=>by have:=oB z hz;omega) fA (by omega) (by omega) (fun _=>by omega)
    factA with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·omega
 have factB: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
   (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→ ∀t∈T',∀d∈D,∀H⊆B,
    H.card=4→L H→(∀z∈A,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨
     κ-t+d=H.sum id:=by
  intro p hp T' hT' hT'p t ht d hd H hH hHc hHa
  obtain ⟨x1,x2⟩:=hxy p hp t (hT' ht) (hT'p t ht).1 d hd
  refine xI (hparB H hH) (fun z hz=>by have:=eA z hz;omega) hHc x1 x2
   (fun a ha=> ?_)
  obtain ⟨hs,hc,haf,haH⟩:=treeB H hH hHc hHa a ha
  rcases hT t (hT' ht) d hd _ hs hc haf with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·exfalso
   rw [sum_insert haH,id_eq] at h1
   have h1':a+H.sum id=t-e0:=h1
   have:=yf (hparB H hH) hHc
   have:=eA a ha
   have:=(hT'p t ht).2
   omega
 have hD0:0<D.card:=by omega
 rcases (show 6≤B.card∨B.card=5 by omega) with hB6| hB5
 ·
  have ho1: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
    (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→
     T'.card+D.card≤15∨T'.card=0:=by
   intro p hp T' hT' hT'p
   rcases xU (c:=1) (fun y hy=>by have:=oB y hy;omega)
     (fun z hz=>by have:=eA z hz;omega) fB hB6 (by omega) (fun _=>by omega)
     (factB p hp T' hT' hT'p) with h1| h1| h1
   ·exact Or.inl h1
   ·exact Or.inr h1
   ·omega
  have:=xZ hI0c (hI1c.2 hB6) he0 he1 ho0 ho1 hD0 hD8
  rcases (show A.card+B.card=12∨A.card+B.card=13 by omega) with hX| hX
  ·have:=hD12 hX;omega
  ·omega
 ·
  obtain ⟨H,hH,hHc,hHa⟩:=zn (by omega:5≤B.card)
  have ho1: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,
    (∀t∈T',(t+p)%2=1∧(t-e0)%2=1)→
     T'.card+D.card≤18∨T'.card=0:=by
   intro p hp T' hT' hT'p
   rcases vL hHc (by omega)
     (fun t ht d hd=>factB p hp T' hT' hT'p t ht d hd H hH hHc hHa) with h1| h1| h1
   ·exact Or.inl h1
   ·exact Or.inr h1
   ·omega
  have:=xZ hI0c hI1c.1 he0 he1 ho0 ho1 hD0 hD8
  have:=hD12 (by omega)
  omega
theorem vg {A B T D:Finset ℤ} (eA: ∀x∈A,x%2=0) (oB: ∀x∈B,x%2=1)
  (fA:Free 5 A) (hle:B.card≤A.card)
  (h12:12≤A.card+B.card) (hD7:7≤D.card) (hD8:D.card≤8) {κ:ℤ} (hκ:κ%2=1)
  (hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d)):
  T.card+D.card≤17:=by
 classical
 have cA:=z8 fA
 have hparA: ∀H⊆A,∀h∈H,h%2=0%2:=fun H hH h hh=>by
  have:=eA h (hH hh);omega
 have treeA: ∀H⊆A,H.card=4→L H→ ∀b∈B,
   insert b H⊆A∪B∧(insert b H).card=5∧L (insert b H)∧b∉H:=by
  intro H hH hHc hHa b hb
  obtain ⟨hbH,hGa⟩:=zc (a:=b) (hparA H hH) (by have:=oB b hb;omega) hHa
  exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
   by rw [card_insert_of_notMem hbH,hHc],hGa,hbH⟩
 set Ie:=((T×ˢ D).image (fun q=>q.1+q.2)).filter
  (fun z=> ∀H⊆A,H.card=4→L H→I H (-2) z) with hIedef
 have he: ∀t∈T,∀d∈D,(t+d)%2=0→t+d∈Ie:=by
  intro t ht d hd hx
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(t,d),mem_product.mpr ⟨ht,hd⟩,rfl⟩, ?_⟩
  refine qP eA oB (by omega) hx (y:=κ-t+d) (by omega) (fun H hH hHc hHa b hb=> ?_)
  obtain ⟨hs,hc,haf,-⟩:=treeA H hH hHc hHa b hb
  exact hT t ht d hd _ hs hc haf
 have hIc:=(vy fA (by omega) (Z:=Ie) (fun z hz=>(mem_filter.mp hz).2)).2 (by omega)
 have ho: ∀p:ℤ,(∀d∈D,d%2=p%2)→ ∀T'⊆T,(∀t∈T',(t+p)%2=1)→
   T'.card+D.card≤15∨T'.card=0:=by
  intro p hp T' hT' hT'p
  have factAll: ∀t∈T',∀d∈D,∀H⊆A,H.card=4→L H→
    (∀z∈B,I H (-1) (t+d+z)∨I H (-3) (t+d-z))∨κ-t+d=H.sum id:=by
   intro t ht d hd H hH hHc hHa
   have hx:(t+d)%2=1:=by have:=hT'p t ht;have:=hp d hd;omega
   refine xI (hparA H hH) (fun z hz=>by have:=oB z hz;omega) hHc hx
    (by omega) (fun b hb=> ?_)
   obtain ⟨hs,hc,haf,-⟩:=treeA H hH hHc hHa b hb
   exact hT t (hT' ht) d hd _ hs hc haf
  rcases xU (c:=0) (fun y hy=>by have:=eA y hy;omega)
    (fun z hz=>by have:=oB z hz;omega) fA (by omega) (by omega) (fun _=>by omega)
    factAll with h1| h1| h1
  ·exact Or.inl h1
  ·exact Or.inr h1
  ·omega
 have:=xZ (e0:=0) hIc hIc (fun t ht _ d hd hx=>he t ht d hd hx)
  (fun t ht _ d hd hx=>he t ht d hd hx)
  (fun p hp T' hT' h=>ho p hp T' hT' fun t ht=>(h t ht).1)
  (fun p hp T' hT' h=>ho p hp T' hT' fun t ht=>(h t ht).1) (by omega) hD8
 omega
lemma wB {X U A B:Finset ℤ} {r s u0:ℤ} (hs:0<s)
  (hXAB:X=(A∪B).image (zX r s)) (eA: ∀z∈A,z%2=0) (oB: ∀z∈B,z%2=1)
  (hAne:A.Nonempty) (hBne:B.Nonempty) (hu0:u0∈U)
  (hcls: ∀s:ℤ,0<s→ ∀x∈X,∀y∈X,s∣y-x→((y-x)/s)%2=1→
   ∀u∈U,¬s∣u-x):
  ∃κ:ℤ,κ%2=1∧(s∣2*u0-2*r→s*κ=2*u0-2*r):=by
 obtain ⟨a0,ha0⟩:=hAne
 obtain ⟨b0,hb0⟩:=hBne
 have hx0:zX r s a0∈X:=by rw [hXAB];exact mem_image_of_mem _ (mem_union_left _ ha0)
 have hy0:zX r s b0∈X:=by rw [hXAB];exact mem_image_of_mem _ (mem_union_right _ hb0)
 have hq:zX r s b0-zX r s a0=s*(b0-a0):=by simp only [zX];ring
 have hnd: ¬s∣u0-zX r s a0:=by
  refine hcls s hs _ hx0 _ hy0 ⟨b0-a0,hq⟩ ?_ u0 hu0
  rw [hq,Int.mul_ediv_cancel_left _ hs.ne']
  have:=eA a0 ha0;have:=oB b0 hb0;omega
 by_cases hk:s∣2*u0-2*r
 ·obtain ⟨m,hm⟩:=hk
  refine ⟨m, ?_,fun _=>hm.symm⟩
  by_contra hev
  apply hnd
  refine ⟨m/2-a0, ?_⟩
  have hm2:m=2*(m/2):=by omega
  rw [hm2] at hm
  have h2:2*(u0-zX r s a0)=2*(s*(m/2-a0)):=by
   simp only [zX];linear_combination hm
  exact mul_left_cancel₀ (by norm_num:(2:ℤ)≠0) h2
 ·exact ⟨1,by norm_num,fun h=>absurd h hk⟩
theorem qy {X P U:Finset ℤ} (hX:Free 6 X) (h12:12≤X.card) (hU5:5≤U.card)
  (hU8:U.card≤8) (hU12:X.card=12→U.card=6∨U.card=8)
  (hcls: ∀s:ℤ,0<s→ ∀x∈X,∀y∈X,s∣y-x→((y-x)/s)%2=1→
   ∀u∈U,¬s∣u-x)
  (hP: ∀p∈P,∀u∈U,∀G⊆X,G.card=5→L G→
   I G 5 p∨I G 4 (u-p)∨I G (-2) (p+u)):
  P.card+U.card+X.card≤32:=by
 have c13:=zu hX
 rcases P.eq_empty_or_nonempty with hPe| ⟨p0,hp0⟩
 ·rw [hPe,card_empty];omega
 obtain ⟨A,B,r,s,hs,eA,oB,hAne,hBne,hle,hcard,hXAB,hfree⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,fB⟩:=hfree 5 hX
 have hs0:s≠0:=hs.ne'
 have opt3: ∀G⊆X,G.card=5→L G→ ∀v,I G (-2) v→s∣v+2*r:=by
  intro G hG hGc hGa v hv
  obtain ⟨G',-,rfl⟩:=zt (hXAB▸hG)
  obtain ⟨z,hz,-⟩:=(z9 hs0).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have hD3: ∀p∈P,∀u∈U,s∣p+u+2*r:=by
  intro p hp u hu
  by_contra hn
  refine qO hX h12 (v:=u-p) (σ:=p) (fun G hG hGc hGa=> ?_)
  rcases hP p hp u hu G hG hGc hGa with h| h| h
  ·right
   have h5:((G.card:ℤ))=5:=by rw [hGc];norm_num
   exact (zZ (G:=G) (by rw [h5];exact h)).symm
  ·exact Or.inl h
  ·exact absurd (opt3 G hG hGc hGa _ h) hn
 obtain ⟨u0,hu0⟩:U.Nonempty:=card_pos.mp (by omega)
 have hsh: ∀u∈U,s∣u-u0:=by
  intro u hu
  have:=dvd_sub (hD3 p0 hp0 u hu) (hD3 p0 hp0 u0 hu0)
  rwa [show p0+u+2*r-(p0+u0+2*r)=u-u0 by ring] at this
 have hdiv: ∀x:ℤ,s∣x→s*(x/s)=x:=fun x hx=>Int.mul_ediv_cancel' hx
 set T:=P.image (fun p=>(p+u0+2*r)/s) with hTdef
 set D:=U.image (fun u=>(u-u0)/s) with hDdef
 have hTc:T.card=P.card:=by
  refine card_image_of_injOn (fun p hp p' hp' he=> ?_)
  have h1:=hdiv _ (hD3 p hp u0 hu0)
  have h2:=hdiv _ (hD3 p' hp' u0 hu0)
  rw [he] at h1
  linarith
 have hDc:D.card=U.card:=by
  refine card_image_of_injOn (fun u hu u' hu' he=> ?_)
  have h1:=hdiv _ (hsh u hu)
  have h2:=hdiv _ (hsh u' hu')
  rw [he] at h1
  linarith
 obtain ⟨κ,hκ,hκk⟩:=wB hs hXAB eA oB hAne hBne hu0 hcls
 have hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d)∨G.sum id=t-(u0+7*r)/s:=by
  intro t ht d hd G' hG' hG'c hG'a
  obtain ⟨p,hp,rfl⟩:=mem_image.mp ht
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hd
  have hGX:G'.image (zX r s)⊆X:=by rw [hXAB];exact image_subset_image hG'
  have hGc:(G'.image (zX r s)).card=5:=by rw [z4 hs0,hG'c]
  have hGa:L (G'.image (zX r s)):=(zd hs0).mpr hG'a
  have ht':=hdiv _ (hD3 p hp u0 hu0)
  have hd':=hdiv _ (hsh u hu)
  rcases hP p hp u hu _ hGX hGc hGa with h| h| h
  ·
   have h5:(((G'.image (zX r s)).card:ℤ))=5:=by rw [hGc];norm_num
   have hp5:=zZ (G:=G'.image (zX r s)) (by rw [h5];exact h)
   rw [zk hs0,hG'c] at hp5
   push_cast at hp5
   have he:s∣u0+7*r:=
    ⟨(p+u0+2*r)/s-G'.sum id,by rw [mul_sub,ht'];linarith⟩
   have he':=hdiv _ he
   right;right
   apply mul_left_cancel₀ hs0
   rw [mul_sub,ht',he']
   linarith
  ·
   obtain ⟨y,hy,hf⟩:=(z9 hs0).mp h
   have hk:s∣2*u0-2*r:=
    ⟨y+(p+u0+2*r)/s-(u-u0)/s,by rw [mul_sub,mul_add,ht',hd'];linarith⟩
   have hk':=hκk hk
   right;left
   have:y=κ-(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ hs0 (by rw [mul_add,mul_sub,hk',ht',hd'];linarith)
   rwa [this] at hf
  ·
   obtain ⟨z,hz,hf⟩:=(z9 hs0).mp h
   left
   have:z=(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ hs0 (by rw [mul_add,ht',hd'];linarith)
   rwa [this] at hf
 have fAB:Free 6 (A∪B):=(yi hs0).mp (hXAB▸hX)
 have:=vf eA oB fAB fA fB hle (by omega) (by omega) (by omega)
  (fun h=>by rw [hDc];exact hU12 (by omega)) hκ hT
 omega
theorem q9 {X P U:Finset ℤ} (hX:Free 6 X) (h12:12≤X.card) (hU7:7≤U.card)
  (hU8:U.card≤8)
  (hcls: ∀s:ℤ,0<s→ ∀x∈X,∀y∈X,s∣y-x→((y-x)/s)%2=1→
   ∀u∈U,¬s∣u-x)
  (hP: ∀p∈P,∀u∈U,∀G⊆X,G.card=5→L G→
   I G 4 (u-p)∨I G (-2) (p+u)):P.card+U.card≤17:=by
 rcases P.eq_empty_or_nonempty with hPe| ⟨p0,hp0⟩
 ·rw [hPe,card_empty];omega
 obtain ⟨A,B,r,s,hs,eA,oB,hAne,hBne,hle,hcard,hXAB,hfree⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨fA,-⟩:=hfree 5 hX
 have hs0:s≠0:=hs.ne'
 have opt3: ∀G⊆X,G.card=5→L G→ ∀v,I G (-2) v→s∣v+2*r:=by
  intro G hG hGc hGa v hv
  obtain ⟨G',-,rfl⟩:=zt (hXAB▸hG)
  obtain ⟨z,hz,-⟩:=(z9 hs0).mp hv
  exact ⟨z,by rw [hz];ring⟩
 have hD3: ∀p∈P,∀u∈U,s∣p+u+2*r:=by
  intro p hp u hu
  by_contra hn
  refine qO hX h12 (v:=u-p) (σ:=0) (fun G hG hGc hGa=> ?_)
  rcases hP p hp u hu G hG hGc hGa with h| h
  ·exact Or.inl h
  ·exact absurd (opt3 G hG hGc hGa _ h) hn
 obtain ⟨u0,hu0⟩:U.Nonempty:=card_pos.mp (by omega)
 have hsh: ∀u∈U,s∣u-u0:=by
  intro u hu
  have:=dvd_sub (hD3 p0 hp0 u hu) (hD3 p0 hp0 u0 hu0)
  rwa [show p0+u+2*r-(p0+u0+2*r)=u-u0 by ring] at this
 have hdiv: ∀x:ℤ,s∣x→s*(x/s)=x:=fun x hx=>Int.mul_ediv_cancel' hx
 set T:=P.image (fun p=>(p+u0+2*r)/s) with hTdef
 set D:=U.image (fun u=>(u-u0)/s) with hDdef
 have hTc:T.card=P.card:=by
  refine card_image_of_injOn (fun p hp p' hp' he=> ?_)
  have h1:=hdiv _ (hD3 p hp u0 hu0)
  have h2:=hdiv _ (hD3 p' hp' u0 hu0)
  rw [he] at h1
  linarith
 have hDc:D.card=U.card:=by
  refine card_image_of_injOn (fun u hu u' hu' he=> ?_)
  have h1:=hdiv _ (hsh u hu)
  have h2:=hdiv _ (hsh u' hu')
  rw [he] at h1
  linarith
 obtain ⟨κ,hκ,hκk⟩:=wB hs hXAB eA oB hAne hBne hu0 hcls
 have hT: ∀t∈T,∀d∈D,∀G⊆A∪B,G.card=5→L G→
   I G (-2) (t+d)∨I G 4 (κ-t+d):=by
  intro t ht d hd G' hG' hG'c hG'a
  obtain ⟨p,hp,rfl⟩:=mem_image.mp ht
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hd
  have hGX:G'.image (zX r s)⊆X:=by rw [hXAB];exact image_subset_image hG'
  have hGc:(G'.image (zX r s)).card=5:=by rw [z4 hs0,hG'c]
  have hGa:L (G'.image (zX r s)):=(zd hs0).mpr hG'a
  have ht':=hdiv _ (hD3 p hp u0 hu0)
  have hd':=hdiv _ (hsh u hu)
  rcases hP p hp u hu _ hGX hGc hGa with h| h
  ·
   obtain ⟨y,hy,hf⟩:=(z9 hs0).mp h
   have hk:s∣2*u0-2*r:=
    ⟨y+(p+u0+2*r)/s-(u-u0)/s,by rw [mul_sub,mul_add,ht',hd'];linarith⟩
   have hk':=hκk hk
   right
   have:y=κ-(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ hs0 (by rw [mul_add,mul_sub,hk',ht',hd'];linarith)
   rwa [this] at hf
  ·
   obtain ⟨z,hz,hf⟩:=(z9 hs0).mp h
   left
   have:z=(p+u0+2*r)/s+(u-u0)/s:=
    mul_left_cancel₀ hs0 (by rw [mul_add,ht',hd'];linarith)
   rwa [this] at hf
 have:=vg eA oB fA hle (by omega) (by omega) (by omega) hκ hT
 omega
theorem kO {X P:Finset ℤ} (hX:Free 7 X) (h20:20≤X.card)
  (hP: ∀q∈P,∀D⊆X,D.card=6→L D→I D (-3) q):P.card+X.card≤32:=by
 obtain ⟨Y0,Y1,r,s,hs,e0,o1,hY0ne,hY1ne,hle,hcard,hXY,hfree⟩:=
  zp (by omega:2≤X.card)
 obtain ⟨f0,f1⟩:=hfree 6 hX
 have c0:=zu f0
 have c1:=zu f1
 have hs0:s≠0:=hs.ne'
 obtain ⟨D0,hD0,hD0c,hD0a⟩:=yU (by omega:14≤X.card)
 have hres: ∀q∈P,s∣q+3*r:=by
  intro q hq
  obtain ⟨D0',-,rfl⟩:=zt (hXY▸hD0)
  obtain ⟨w,hw,-⟩:=(z9 hs0).mp (hP q hq _ hD0 hD0c hD0a)
  exact ⟨w,by rw [hw];ring⟩
 have key: ∀q∈P,∀D⊆Y0∪Y1,D.card=6→L D→I D (-3) ((q+3*r)/s):=by
  intro q hq D hD hDc hDa
  have hDX:D.image (zX r s)⊆X:=by rw [hXY];exact image_subset_image hD
  obtain ⟨w,hw,hf⟩:=(z9 hs0).mp
   (hP q hq _ hDX (by rw [z4 hs0,hDc]) ((zd hs0).mpr hDa))
  have h1:=Int.mul_ediv_cancel' (hres q hq)
  have:w=(q+3*r)/s:=mul_left_cancel₀ hs0 (by linarith)
  rwa [←this]
 set W:=P.image (fun q=>(q+3*r)/s) with hWdef
 have hWc:W.card=P.card:=by
  refine card_image_of_injOn (fun q hq q' hq' he=> ?_)
  have h1:=Int.mul_ediv_cancel' (hres q hq)
  have h2:=Int.mul_ediv_cancel' (hres q' hq')
  rw [he] at h1
  linarith
 have hW: ∀w∈W,∀D⊆Y0∪Y1,D.card=6→L D→I D (-3) w:=by
  intro w hw
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hw
  exact key q hq
 have hpar0: ∀G⊆Y0,∀x∈G,x%2=0%2:=fun G hG x hx=>by
  have:=e0 x (hG hx);omega
 have hpar1: ∀G⊆Y1,∀x∈G,x%2=1%2:=fun G hG x hx=>by
  have:=o1 x (hG hx);omega
 have tree0: ∀w∈W,∀G⊆Y0,G.card=5→L G→ ∀y∈Y1,
   I G (-3) w∨I G (-4) (w-y)∨I G (-2) (w+y):=by
  intro w hw G hG hGc hGa y hy
  obtain ⟨hyG,hDa⟩:=zc (a:=y) (hpar0 G hG) (by have:=o1 y hy;omega) hGa
  rcases (z7 hyG).mp (hW w hw (insert y G)
   (insert_subset (mem_union_right _ hy) (hG.trans subset_union_left))
   (by rw [card_insert_of_notMem hyG,hGc]) hDa) with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have tree1: ∀w∈W,∀G⊆Y1,G.card=5→L G→ ∀y∈Y0,
   I G (-3) w∨I G (-4) (w-y)∨I G (-2) (w+y):=by
  intro w hw G hG hGc hGa y hy
  obtain ⟨hyG,hDa⟩:=zc (a:=y) (hpar1 G hG) (by have:=e0 y hy;omega) hGa
  rcases (z7 hyG).mp (hW w hw (insert y G)
   (insert_subset (mem_union_left _ hy) (hG.trans subset_union_right))
   (by rw [card_insert_of_notMem hyG,hGc]) hDa) with h| h| h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl (by rw [show (-4:ℤ)= -3-1 by norm_num];exact h))
  ·exact Or.inr (Or.inr (by rw [show (-2:ℤ)= -3+1 by norm_num];exact h))
 have hWe: ∀w∈W.filter (fun w=>w%2=0),∀G⊆Y0,G.card=5→L G→
   I G (-3) w:=by
  intro w hw G hG hGc hGa
  obtain ⟨hwW,hwe⟩:=mem_filter.mp hw
  obtain ⟨y,hy⟩:=hY1ne
  rcases tree0 w hwW G hG hGc hGa y hy with h| h| h
  ·exact h
  ·have:=z5 (hpar0 G hG) h;have:=o1 y hy;omega
  ·have:=z5 (hpar0 G hG) h;have:=o1 y hy;omega
 have hWo1: ∀w∈W.filter (fun w=> ¬w%2=0),∀G⊆Y1,G.card=5→L G→
   I G (-3) w:=by
  intro w hw G hG hGc hGa
  obtain ⟨hwW,hwo⟩:=mem_filter.mp hw
  obtain ⟨y,hy⟩:=hY0ne
  rcases tree1 w hwW G hG hGc hGa y hy with h| h| h
  ·exact h
  ·have:=z5 (hpar1 G hG) h;have:=e0 y hy;omega
  ·have:=z5 (hpar1 G hG) h;have:=e0 y hy;omega
 have hWo0: ∀w∈W.filter (fun w=> ¬w%2=0),∀y∈Y1,∀G⊆Y0,G.card=5→L G→
   I G 4 (y-w)∨I G (-2) (w+y):=by
  intro w hw y hy G hG hGc hGa
  obtain ⟨hwW,hwo⟩:=mem_filter.mp hw
  rcases tree0 w hwW G hG hGc hGa y hy with h| h| h
  ·have:=z5 (hpar0 G hG) h;omega
  ·left
   have h':=yd h
   rwa [show-(-4:ℤ)=4 by norm_num,show-(w-y)=y-w by ring] at h'
  ·right;exact h
 have hcls: ∀s':ℤ,0<s'→ ∀x∈Y0,∀y∈Y0,s'∣y-x→((y-x)/s')%2=1→
   ∀u∈Y1,¬s'∣u-x:=by
  intro s' hs' x hx y hy hxy hodd u hu hux
  obtain ⟨m,hm⟩:=hxy
  rw [hm,Int.mul_ediv_cancel_left _ hs'.ne'] at hodd
  have hev:(s'*m)%2=0:=by rw [←hm];have:=e0 x hx;have:=e0 y hy;omega
  have hs2:s'%2=0:=by rw [Int.mul_emod,hodd] at hev;omega
  obtain ⟨k,hk⟩:=hux
  have hk2:(s'*k)%2=0:=by rw [Int.mul_emod,hs2];simp
  rw [←hk] at hk2
  have:=e0 x hx;have:=o1 u hu;omega
 have hsplit:=card_filter_add_card_filter_not (s:=W) (fun w=>w%2=0)
 have te:=wl f0 (by omega:9≤Y0.card) hWe
 rw [←hWc]
 rcases (show 9≤Y1.card∨Y1.card≤8 by omega) with h9| h8
 ·have tw:=wl f1 h9 hWo1
  have:=te.1
  have:=tw.1
  omega
 ·have tb:=q9 f0 (by omega:12≤Y0.card) (by omega:7≤Y1.card) h8 hcls hWo0
  have:=te.2 (by omega)
  omega
lemma wQ {s m:ℤ} (hm:m%2=1) (h:16∣s*m):16∣s:=by
 have h1:s%16*(m%16)%16=0:=by rw [←Int.mul_emod];exact Int.emod_eq_zero_of_dvd h
 obtain ⟨a,ha⟩: ∃a,a=s%16:=⟨_,rfl⟩
 obtain ⟨b,hb⟩: ∃b,b=m%16:=⟨_,rfl⟩
 rw [←ha,←hb] at h1
 have ha0:0≤a:=by omega
 have ha1:a<16:=by omega
 have hb0:0≤b:=by omega
 have hb1:b<16:=by omega
 have hbo:b%2=1:=by omega
 have ha':a=0:=by
  interval_cases a<;>interval_cases b<;>omega
 exact Int.dvd_of_emod_eq_zero (by omega)
theorem yA {W:Finset ℤ}
  (hfree: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ))
  {a b c d:ℤ} (ha:a%2=1) (hb:b%16=(5*a)%16) (hc:c%16=(a+8)%16)
  (hd:d%16=(13*a)%16):
  (0<(W.filter (fun w=>w%16=c%16)).card→
    (W.filter (fun w=>w%16=a%16)).card≤13)∧
  (6≤(W.filter (fun w=>w%16=c%16)).card→
    9≤(W.filter (fun w=>w%16=a%16)).card→
    (W.filter (fun w=>w%16=d%16)).card+
     (W.filter (fun w=>w%16=a%16)).card≤16)∧
  (6≤(W.filter (fun w=>w%16=c%16)).card→
    11≤(W.filter (fun w=>w%16=a%16)).card→
    (W.filter (fun w=>w%16=d%16)).card+
     (W.filter (fun w=>w%16=a%16)).card≤15)∧
  (0<(W.filter (fun w=>w%16=c%16)).card→
    (W.filter (fun w=>w%16=c%16)).card≤5→
    10≤(W.filter (fun w=>w%16=a%16)).card→
    (W.filter (fun w=>w%16=d%16)).card+
     (W.filter (fun w=>w%16=a%16)).card+
     (W.filter (fun w=>w%16=c%16)).card≤24)∧
  (5≤(W.filter (fun w=>w%16=c%16)).card→
    (W.filter (fun w=>w%16=c%16)).card≤8→
    12≤(W.filter (fun w=>w%16=a%16)).card→
    ((W.filter (fun w=>w%16=a%16)).card=12→
     (W.filter (fun w=>w%16=c%16)).card=6∨
      (W.filter (fun w=>w%16=c%16)).card=8)→
    (W.filter (fun w=>w%16=a%16)).card+(W.filter (fun w=>w%16=b%16)).card+
     (W.filter (fun w=>w%16=c%16)).card≤32)∧
  (14≤(W.filter (fun w=>w%16=a%16)).card→
    (W.filter (fun w=>w%16=b%16)).card≤6)∧
  (16≤(W.filter (fun w=>w%16=a%16)).card→
    (W.filter (fun w=>w%16=b%16)).card=0)∧
  (20≤(W.filter (fun w=>w%16=a%16)).card→
    (W.filter (fun w=>w%16=d%16)).card+
     (W.filter (fun w=>w%16=a%16)).card≤32):=by
 set A:=W.filter (fun w=>w%16=a%16) with hAdef
 set B:=W.filter (fun w=>w%16=b%16) with hBdef
 set C:=W.filter (fun w=>w%16=c%16) with hCdef
 set D:=W.filter (fun w=>w%16=d%16) with hDdef
 have mA: ∀y∈A,y∈W∧y%16=a%16:=fun y hy=>mem_filter.mp hy
 have mB: ∀y∈B,y∈W∧y%16=b%16:=fun y hy=>mem_filter.mp hy
 have mC: ∀y∈C,y∈W∧y%16=c%16:=fun y hy=>mem_filter.mp hy
 have mD: ∀y∈D,y∈W∧y%16=d%16:=fun y hy=>mem_filter.mp hy
 have hA7:Free 7 A:=yT (r:=a) ha (filter_subset _ _)
  (fun y hy=>by have:=(mA y hy).2;omega) hfree
 have hA6:0<C.card→Free 6 A:=by
  intro hC
  obtain ⟨u,hu⟩:=card_pos.mp hC
  exact xW ha (filter_subset _ _) (fun y hy=>(mA y hy).2) (mC u hu).1
   (by have:=(mC u hu).2;omega) hfree
 have hOm: ∀u∈C,∀p∈D,kH A u p:=by
  intro u hu p hp G hG hGc hGa
  have hu':=mC u hu
  have hp':=mD p hp
  have hGr: ∀y∈G,y%16=a%16:=fun y hy=>(mA y (hG hy)).2
  have huG:u∉G:=fun h=>by have:=hGr u h;omega
  have hpG:p∉insert u G:=by
   intro h
   rcases mem_insert.mp h with h| h
   ·omega
   ·have:=hGr p h;omega
  refine cycle (c:=13*a) (by omega) (by omega) (fun y hy=>by have:=hGr y hy;omega)
   (by omega) hGc hGa ?_
  refine hfree _ ?_ (by rw [card_insert_of_notMem hpG,card_insert_of_notMem huG,hGc])
  intro y hy
  rcases mem_insert.mp hy with rfl| hy
  ·exact hp'.1
  rcases mem_insert.mp hy with rfl| hy
  ·exact hu'.1
  ·exact (mA y (hG hy)).1
 have hBe: ∀u∈C,∀p∈B,kw A u p:=by
  intro u hu p hp G hG hGc hGa
  have hu':=mC u hu
  have hp':=mB p hp
  have hGr: ∀y∈G,y%16=a%16:=fun y hy=>(mA y (hG hy)).2
  have huG:u∉G:=fun h=>by have:=hGr u h;omega
  have hpG:p∉insert u G:=by
   intro h
   rcases mem_insert.mp h with h| h
   ·omega
   ·have:=hGr p h;omega
  refine qs (x:=a) ha (by omega) hGr (by omega) hGc hGa ?_
  refine hfree _ ?_ (by rw [card_insert_of_notMem hpG,card_insert_of_notMem huG,hGc])
  intro y hy
  rcases mem_insert.mp hy with rfl| hy
  ·exact hp'.1
  rcases mem_insert.mp hy with rfl| hy
  ·exact hu'.1
  ·exact (mA y (hG hy)).1
 have hCl: ∀p∈W,∀E⊆A,E.card=6→L E→
   (p%16=(5*a)%16→I E 5 p)∧(p%16=(13*a)%16→I E (-3) p):=by
  intro p hp E hE hEc hEa
  have hEr: ∀y∈E,y%16=a%16:=fun y hy=>(mA y (hE hy)).2
  by_cases hpE:p∈E
  ·have:=hEr p hpE
   constructor<;>intro h<;>omega
  refine vV ha hEr hEc hEa (hfree _ ?_ (by rw [card_insert_of_notMem hpE,hEc]))
  intro y hy
  rcases mem_insert.mp hy with rfl| hy
  ·exact hp
  ·exact (mA y (hE hy)).1
 have hclsA: ∀s:ℤ,0<s→ ∀x∈A,∀y∈A,s∣y-x→((y-x)/s)%2=1→
   ∀u∈C,¬s∣u-x:=by
  intro s hs x hx y hy hxy hodd u hu hux
  obtain ⟨m,hm⟩:=hxy
  rw [hm,Int.mul_ediv_cancel_left _ hs.ne'] at hodd
  have h16:(16:ℤ)∣s*m:=by
   rw [←hm];have:=(mA x hx).2;have:=(mA y hy).2;omega
  obtain ⟨k,hk⟩:=wQ hodd h16
  obtain ⟨j,hj⟩:=hux
  have h0:(u-x)%16=0:=by rw [hj,hk,mul_assoc];exact Int.mul_emod_right _ _
  have:=(mA x hx).2;have:=(mC u hu).2
  omega
 refine ⟨fun hC=>zu (hA6 hC),fun hC h9=> ?_,fun hC h11=> ?_,
  fun hC hC5 h10=> ?_,fun hC5 hC8 h12 hU12=> ?_,fun h14=> ?_,fun h16=> ?_,
  fun h20=> ?_⟩
 ·have hC0:0<C.card:=by omega
  exact (wl (hA6 hC0) h9 (fun p hp=>wz hC (fun u hu=>hOm u hu p hp))).1
 ·have hC0:0<C.card:=by omega
  exact (wl (hA6 hC0) (by omega)
   (fun p hp=>wz hC (fun u hu=>hOm u hu p hp))).2 h11
 ·exact kd (hA6 hC) h10 (card_pos.mp hC) hC5 (fun p hp u hu=>hOm u hu p hp)
 ·have:=qy (hA6 (by omega)) h12 hC5 hC8 hU12 hclsA (fun p hp u hu=>hBe u hu p hp)
  omega
 ·obtain ⟨E,hE,hEc,hEa⟩:=yU h14
  exact xT hEc (fun p hp=>
   (hCl p (mB p hp).1 E hE hEc hEa).1 (by have:=(mB p hp).2;omega))
 ·by_contra hne
  obtain ⟨p,hp⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
  exact kN hA7 h16 p (fun E hE hEc hEa=>
   (hCl p (mB p hp).1 E hE hEc hEa).1 (by have:=(mB p hp).2;omega))
 ·exact kO hA7 h20 (fun q hq E hE hEc hEa=>
   (hCl q (mD q hq).1 E hE hEc hEa).2 (by have:=(mD q hq).2;omega))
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
 (List.range 14).all fun n0=>(List.range 14).all fun n1=>(List.range 14).all fun n2=>
  !decide (0<n0∧0<n1∧0<n2∧0<33-n0-n1-n2∧33-n0-n1-n2≤13∧
   n0+n1+n2≤33)|| !kD n0 n1 n2 (33-n0-n1-n2)
theorem vc:qr=true:=by decide+kernel
lemma yc {P Q:Prop} [Decidable P] [Decidable Q] (h:P→Q):
  (!decide P||decide Q)=true:=by
 by_cases hp:P<;>simp [hp,h]
theorem ka (n0 n1 n2 n3:ℕ) (hsum:n0+n1+n2+n3=33)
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
 have hpre:decide (0<n0∧0<n1∧0<n2∧0<n3∧n3≤13∧n0+n1+n2≤33)=true:=
  decide_eq_true ⟨p0,p1,p2,p3,c3,by omega⟩
 rw [hpre] at k
 have hok:kD n0 n1 n2 n3=true:=by
  simp only [kD,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨yc fun h=>t0 h.1 h.2,yc fun h=>t1 h.1 h.2⟩,
   yc fun h=>t2 h.1 h.2⟩,yc fun h=>t3 h.1 h.2⟩,
   yc fun h=>s0 h.1 h.2⟩,yc fun h=>s1 h.1 h.2⟩,
   yc fun h=>s2 h.1 h.2⟩,yc fun h=>s3 h.1 h.2⟩,
   yc fun h=>o0 h.1 h.2⟩,yc fun h=>o1 h.1 h.2⟩,
   yc fun h=>o2 h.1 h.2⟩,yc fun h=>o3 h.1 h.2⟩
 rw [hok] at k
 exact absurd k (by decide)
theorem we (n0 n1 n2:ℕ) (hsum:n0+n1+n2=33)
  (p0:0<n0) (p2:0<n2) (c0:n0≤13) (c2:n2≤13) (d1:n1≤26)
  (t2:6≤n0→9≤n2→n1+n2≤16)
  (b0:5≤n2→n2≤8→12≤n0→(n0=12→n2=6∨n2=8)→n0+n1+n2≤32)
  (f1:14≤n1→n2≤6) (g1:16≤n1→n2=0):False:=by
 omega
theorem wd (n0 n1:ℕ) (hsum:n0+n1=33) (d0:n0≤26) (d1:n1≤26)
  (f0:14≤n0→n1≤6) (h1:20≤n1→n0+n1≤32):False:=by
 omega
theorem qq (n0 n1 n2 n3:ℕ) (hsum:n0+n1+n2+n3=33)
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
 rcases Nat.eq_zero_or_pos n0 with z0| p0<;>rcases Nat.eq_zero_or_pos n1 with z1| p1<;>
  rcases Nat.eq_zero_or_pos n2 with z2| p2<;>rcases Nat.eq_zero_or_pos n3 with z3| p3
 all_goals first
  |exact ka n0 n1 n2 n3 hsum p0 p1 p2 p3 (c0 p2) (c1 p3) (c2 p0) (c3 p1) t0 t1 t2 t3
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
  (hfree: ∀D⊆W,D.card=7→ ¬AddDissociated (D:Set ℤ)):W.card≤32:=by
 by_contra hlt
 obtain ⟨W',hW',hW'c⟩:=exists_subset_card_eq (show 33≤W.card by omega)
 have hW1: ∀w∈W',w%4=1:=fun w hw=>hW w (hW' hw)
 have hfree': ∀D⊆W',D.card=7→ ¬AddDissociated (D:Set ℤ):=
  fun D hD=>hfree D (hD.trans hW')
 clear hfree hW hlt hW' W
 rename' W'=>W,hfree'=>hfree,hW1=>hW,hW'c=>hWc
 have r0:=yA hfree (a:=1) (b:=5) (c:=9) (d:=13) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 have r1:=yA hfree (a:=5) (b:=9) (c:=13) (d:=1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 have r2:=yA hfree (a:=9) (b:=13) (c:=1) (d:=5) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 have r3:=yA hfree (a:=13) (b:=1) (c:=5) (d:=9) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
 set V0:=W.filter (fun w=>w%16=1%16) with hV0
 set V1:=W.filter (fun w=>w%16=5%16) with hV1
 set V2:=W.filter (fun w=>w%16=9%16) with hV2
 set V3:=W.filter (fun w=>w%16=13%16) with hV3
 have d02:Disjoint V0 V2:=disjoint_filter.mpr (fun w _ h1 h2=>by omega)
 have d13:Disjoint V1 V3:=disjoint_filter.mpr (fun w _ h1 h2=>by omega)
 have e0:V0.card+V2.card≤26:=by
  rw [←card_union_of_disjoint d02]
  refine yP (yT (r:=1) (W:=W) (by norm_num)
   (union_subset (filter_subset _ _) (filter_subset _ _)) (fun y hy=> ?_) hfree)
  rcases mem_union.mp hy with h| h
  ·have:=(mem_filter.mp h).2;omega
  ·have:=(mem_filter.mp h).2;omega
 have e1:V1.card+V3.card≤26:=by
  rw [←card_union_of_disjoint d13]
  refine yP (yT (r:=5) (W:=W) (by norm_num)
   (union_subset (filter_subset _ _) (filter_subset _ _)) (fun y hy=> ?_) hfree)
  rcases mem_union.mp hy with h| h
  ·have:=(mem_filter.mp h).2;omega
  ·have:=(mem_filter.mp h).2;omega
 have hsplit:V0.card+V1.card+V2.card+V3.card=33:=by
  have hU:W=(V0∪V2)∪(V1∪V3):=by
   ext w
   simp only [hV0,hV1,hV2,hV3,mem_union,mem_filter]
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
   refine ⟨⟨?_, ?_⟩, ?_, ?_⟩<;>exact disjoint_filter.mpr (fun w _ h1 h2=>by omega)
  rw [←hWc,hU,card_union_of_disjoint hd,card_union_of_disjoint d02,
   card_union_of_disjoint d13]
  ring
 obtain ⟨c0,t0,s0,o0,b0,f0,g0,h0⟩:=r0
 obtain ⟨c1,t1,s1,o1,b1,f1,g1,h1⟩:=r1
 obtain ⟨c2,t2,s2,o2,b2,f2,g2,h2⟩:=r2
 obtain ⟨c3,t3,s3,o3,b3,f3,g3,h3⟩:=r3
 exact qq V0.card V1.card V2.card V3.card hsplit e0 e1 c0 c1 c2 c3 t0 t1 t2 t3
  s0 s1 s2 s3 o0 o1 o2 o3 b0 b1 b2 b3 f0 f1 f2 f3 g0 g1 g2 g3 h0 h1 h2 h3
end W33
theorem qX:OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.H1:=W33.kI
end
section
namespace Erdos963Le63
abbrev kc (a b c d:ℝ):Prop:=(d=a+b+c)∨(d=a+b)∨(c=a+b)∨(d=a+c)∨(d=b+c)∨(a+d=b+c)
theorem kq (s:Fin 7→ℝ) (h0:0<s 0) (hs:StrictMono s)
  (hdep: ∀i j k l:Fin 7,i<j→j<k→k<l→kc (s i) (s j) (s k) (s l)):
  False:=by
 have o0:s 0<s 1:=hs (by decide)
 have o1:s 1<s 2:=hs (by decide)
 have o2:s 2<s 3:=hs (by decide)
 have o3:s 3<s 4:=hs (by decide)
 have o4:s 4<s 5:=hs (by decide)
 have o5:s 5<s 6:=hs (by decide)
 rcases hdep 0 1 4 6 (by decide) (by decide) (by decide) with e0| e0| e0| e0| e0| e0
 ·rcases hdep 0 1 2 6 (by decide) (by decide) (by decide) with e1| e1| e1| e1| e1| e1
  ·linarith
  ·linarith
  ·rcases hdep 0 1 3 6 (by decide) (by decide) (by decide) with e2| e2| e2| e2| e2| e2
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
  ·linarith
  ·linarith
  ·linarith
 ·rcases hdep 0 1 2 3 (by decide) (by decide) (by decide) with e3| e3| e3| e3| e3| e3
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hdep 0 1 2 4 (by decide) (by decide) (by decide) with e4| e4| e4| e4| e4| e4
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases hdep 0 2 3 4 (by decide) (by decide) (by decide) with e5| e5| e5| e5| e5| e5
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hdep 1 2 3 4 (by decide) (by decide) (by decide) with e6| e6| e6| e6| e6| e6
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases hdep 1 4 5 6 (by decide) (by decide) (by decide) with e7| e7| e7| e7| e7| e7
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hdep 2 4 5 6 (by decide) (by decide) (by decide) with e8| e8| e8| e8| e8| e8
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases hdep 2 4 5 6 (by decide) (by decide) (by decide) with e9| e9| e9| e9| e9| e9
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hdep 3 4 5 6 (by decide) (by decide) (by decide) with e10| e10| e10| e10| e10| e10
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
 ·rcases hdep 1 4 5 6 (by decide) (by decide) (by decide) with e11| e11| e11| e11| e11| e11
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hdep 2 4 5 6 (by decide) (by decide) (by decide) with e12| e12| e12| e12| e12| e12
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
open Finset
lemma v5 {a b c d:ℝ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c)
  (hbd:b≠d) (hcd:c≠d) {t:Finset ℝ} (ht:t⊆{a,b,c,d}):
  ∑x∈t,x=(if a∈t then a else 0)+(if b∈t then b else 0)+
   (if c∈t then c else 0)+(if d∈t then d else 0):=by
 have h1: ∑x∈t,x= ∑x∈({a,b,c,d}:Finset ℝ),(if x∈t then x else 0):=by
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.2 ht]
 rw [h1,Finset.sum_insert (by simp [hab,hac,had]),Finset.sum_insert (by simp [hbc,hbd]),
  Finset.sum_insert (by simp [hcd]),Finset.sum_singleton]
 ring
lemma xi {a b c d:ℝ} {t:Finset ℝ} (ht:t⊆{a,b,c,d}) (ha:a∉t)
  (hb:b∉t) (hc:c∉t) (hd:d∉t):t= ∅ :=by
 refine Finset.eq_empty_of_forall_notMem fun x hx=> ?_
 have:=ht hx
 simp only [Finset.mem_insert,Finset.mem_singleton] at this
 rcases this with rfl| rfl| rfl| rfl<;>contradiction
lemma x5 {t s:Finset ℝ} (h:(t:Set ℝ)⊆(s:Set ℝ)):t⊆s:=by
 exact_mod_cast h
lemma vb {a b c d:ℝ} (h0:0<a) (h1:a<b) (h2:b<c) (h3:c<d)
  (h: ¬AddDissociated ((({a,b,c,d}:Finset ℝ)):Set ℝ)):kc a b c d:=by
 rw [not_addDissociated_iff_exists_disjoint] at h
 obtain ⟨t,u,ht,hu,htu,hne,hsum⟩:=h
 have ht':t⊆{a,b,c,d}:=x5 ht
 have hu':u⊆{a,b,c,d}:=x5 hu
 have hab:a≠b:=ne_of_lt h1
 have hac:a≠c:=ne_of_lt (h1.trans h2)
 have had:a≠d:=ne_of_lt (h1.trans (h2.trans h3))
 have hbc:b≠c:=ne_of_lt h2
 have hbd:b≠d:=ne_of_lt (h2.trans h3)
 have hcd:c≠d:=ne_of_lt h3
 rw [v5 hab hac had hbc hbd hcd ht',v5 hab hac had hbc hbd hcd hu'] at hsum
 unfold kc
 by_cases ha:a∈t<;>by_cases hb:b∈t<;>by_cases hc:c∈t<;>by_cases hd:d∈t<;>
 by_cases ha':a∈u<;>by_cases hb':b∈u<;>by_cases hc':c∈u<;>
 by_cases hd':d∈u<;>
 simp only [ha,hb,hc,hd,ha',hb',hc',hd',if_true,if_false] at hsum<;>
 first
  |exact absurd ha' (Finset.disjoint_left.1 htu ha)
  |exact absurd hb' (Finset.disjoint_left.1 htu hb)
  |exact absurd hc' (Finset.disjoint_left.1 htu hc)
  |exact absurd hd' (Finset.disjoint_left.1 htu hd)
  |exact absurd ((xi ht' ha hb hc hd).trans
    (xi hu' ha' hb' hc' hd').symm) hne
  |(exfalso;linarith)
  |(left;linarith)
  |(right;left;linarith)
  |(right;right;left;linarith)
  |(right;right;right;left;linarith)
  |(right;right;right;right;left;linarith)
  |(right;right;right;right;right;linarith)
lemma ks {a b c d:ℝ} (h1:a<b) (h2:b<c) (h3:c<d):
  ({a,b,c,d}:Finset ℝ).card=4:=by
 have hab:a≠b:=ne_of_lt h1
 have hac:a≠c:=ne_of_lt (h1.trans h2)
 have had:a≠d:=ne_of_lt (h1.trans (h2.trans h3))
 have hbc:b≠c:=ne_of_lt h2
 have hbd:b≠d:=ne_of_lt (h2.trans h3)
 have hcd:c≠d:=ne_of_lt h3
 rw [Finset.card_insert_of_notMem (by simp [hab,hac,had]),
  Finset.card_insert_of_notMem (by simp [hbc,hbd]),
  Finset.card_insert_of_notMem (by simp [hcd]),Finset.card_singleton]
lemma wP (P:Finset ℝ) (hP: ∀x∈P,0<x) (hc:7≤P.card):
  ∃B⊆P,B.card=4∧AddDissociated (B:Set ℝ):=by
 obtain ⟨Q,hQP,hQ⟩:=Finset.exists_subset_card_eq hc
 set s:=Q.orderEmbOfFin hQ with hsdef
 have hmem: ∀i,s i∈P:=fun i=>hQP (Q.orderEmbOfFin_mem hQ i)
 have hmono:StrictMono (fun i=>s i):=s.strictMono
 by_contra hno
 simp only [not_exists,not_and] at hno
 refine kq (fun i=>s i) (hP _ (hmem 0)) hmono ?_
 intro i j k l hij hjk hkl
 have h1:s i<s j:=s.strictMono hij
 have h2:s j<s k:=s.strictMono hjk
 have h3:s k<s l:=s.strictMono hkl
 refine vb (hP _ (hmem i)) h1 h2 h3 ?_
 refine hno _ ?_ (ks h1 h2 h3)
 intro x hx
 simp only [Finset.mem_insert,Finset.mem_singleton] at hx
 rcases hx with rfl| rfl| rfl| rfl<;>exact hmem _
lemma wZ {a b c d e:ℝ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hae:a≠e)
  (hbc:b≠c) (hbd:b≠d) (hbe:b≠e) (hcd:c≠d) (hce:c≠e) (hde:d≠e)
  {t:Finset ℝ} (ht:t⊆{a,b,c,d,e}):
  ∑x∈t,x=(if a∈t then a else 0)+(if b∈t then b else 0)+
   (if c∈t then c else 0)+(if d∈t then d else 0)+(if e∈t then e else 0):=by
 have h1: ∑x∈t,x= ∑x∈({a,b,c,d,e}:Finset ℝ),(if x∈t then x else 0):=by
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.2 ht]
 rw [h1,Finset.sum_insert (by simp [hab,hac,had,hae]),
  Finset.sum_insert (by simp [hbc,hbd,hbe]),Finset.sum_insert (by simp [hcd,hce]),
  Finset.sum_insert (by simp [hde]),Finset.sum_singleton]
 ring
lemma wD {a b c d e:ℝ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hae:a≠e)
  (hbc:b≠c) (hbd:b≠d) (hbe:b≠e) (hcd:c≠d) (hce:c≠e) (hde:d≠e)
  {t:Finset ℝ} (ht:t⊆{a,b,c,d,e}):
  t.card=(if a∈t then 1 else 0)+(if b∈t then 1 else 0)+(if c∈t then 1 else 0)+
   (if d∈t then 1 else 0)+(if e∈t then 1 else 0):=by
 have h1:t.card= ∑x∈({a,b,c,d,e}:Finset ℝ),(if x∈t then 1 else 0):=by
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.2 ht,Finset.card_eq_sum_ones]
 rw [h1,Finset.sum_insert (by simp [hab,hac,had,hae]),
  Finset.sum_insert (by simp [hbc,hbd,hbe]),Finset.sum_insert (by simp [hcd,hce]),
  Finset.sum_insert (by simp [hde]),Finset.sum_singleton]
 ring
lemma xh {a b c d e:ℝ} {t:Finset ℝ} (ht:t⊆{a,b,c,d,e}) (ha:a∉t)
  (hb:b∉t) (hc:c∉t) (hd:d∉t) (he:e∉t):t= ∅ :=by
 refine Finset.eq_empty_of_forall_notMem fun x hx=> ?_
 have:=ht hx
 simp only [Finset.mem_insert,Finset.mem_singleton] at this
 rcases this with rfl| rfl| rfl| rfl| rfl<;>contradiction
lemma kr {a b c d e:ℝ} (h1:a<b) (h2:b<c) (h3:c<d) (h4:d<e):
  ({a,b,c,d,e}:Finset ℝ).card=5:=by
 have hab:a≠b:=ne_of_lt h1
 have hac:a≠c:=ne_of_lt (h1.trans h2)
 have had:a≠d:=ne_of_lt (h1.trans (h2.trans h3))
 have hae:a≠e:=ne_of_lt (h1.trans (h2.trans (h3.trans h4)))
 have hbc:b≠c:=ne_of_lt h2
 have hbd:b≠d:=ne_of_lt (h2.trans h3)
 have hbe:b≠e:=ne_of_lt (h2.trans (h3.trans h4))
 have hcd:c≠d:=ne_of_lt h3
 have hce:c≠e:=ne_of_lt (h3.trans h4)
 have hde:d≠e:=ne_of_lt h4
 rw [Finset.card_insert_of_notMem (by simp [hab,hac,had,hae]),
  Finset.card_insert_of_notMem (by simp [hbc,hbd,hbe]),
  Finset.card_insert_of_notMem (by simp [hcd,hce]),
  Finset.card_insert_of_notMem (by simp [hde]),Finset.card_singleton]
def qN (a b c d e:ℝ):Prop:=
 (e=b+c+d)∨(b+e=c+d)∨(e=a+c+d)∨(a+e=c+d)∨(e=a+b+d)∨
  (a+e=b+d)∨(e=a+b+c)∨(a+e=b+c)∨(d=a+b+c)∨(a+d=b+c)
set_option maxHeartbeats 0 in
theorem kE (o:Fin 8→ℝ) (h0:0<o 0) (hs:StrictMono o)
  (hbad: ∀i j k l m:Fin 8,i<j→j<k→k<l→l< m→
   qN (o i) (o j) (o k) (o l) (o m))
  (hpar: ∀i j:Fin 8,o j≠2*o i):False:=by
 have o0:o 0<o 1:=hs (by decide)
 have o1:o 1<o 2:=hs (by decide)
 have o2:o 2<o 3:=hs (by decide)
 have o3:o 3<o 4:=hs (by decide)
 have o4:o 4<o 5:=hs (by decide)
 have o5:o 5<o 6:=hs (by decide)
 have o6:o 6<o 7:=hs (by decide)
 unfold qN at hbad
 rcases hbad 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e0| e0| e0| e0| e0| e0| e0| e0| e0| e0
 ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e1| e1| e1| e1| e1| e1| e1| e1| e1| e1
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e2| e2| e2| e2| e2| e2| e2| e2| e2| e2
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
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e3| e3| e3| e3| e3| e3| e3| e3| e3| e3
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
 ·rcases hbad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e4| e4| e4| e4| e4| e4| e4| e4| e4| e4
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e5| e5| e5| e5| e5| e5| e5| e5| e5| e5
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
  ·rcases hbad 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e6| e6| e6| e6| e6| e6| e6| e6| e6| e6
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e7| e7| e7| e7| e7| e7| e7| e7| e7| e7
    ·linarith
    ·rcases hbad 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide) with e8| e8| e8| e8| e8| e8| e8| e8| e8| e8
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases hbad 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide) with e9| e9| e9| e9| e9| e9| e9| e9| e9| e9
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
   ·rcases hbad 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e10| e10| e10| e10| e10| e10| e10| e10| e10| e10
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
   ·rcases hbad 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e11| e11| e11| e11| e11| e11| e11| e11| e11| e11
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e12| e12| e12| e12| e12| e12| e12| e12| e12| e12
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
    ·rcases hbad 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e13| e13| e13| e13| e13| e13| e13| e13| e13| e13
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases hbad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) with e14| e14| e14| e14| e14| e14| e14| e14| e14| e14
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·linarith
      ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e15| e15| e15| e15| e15| e15| e15| e15| e15| e15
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
      ·rcases hbad 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide) with e16| e16| e16| e16| e16| e16| e16| e16| e16| e16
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
  ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e17| e17| e17| e17| e17| e17| e17| e17| e17| e17
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e18| e18| e18| e18| e18| e18| e18| e18| e18| e18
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
   ·rcases hbad 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e19| e19| e19| e19| e19| e19| e19| e19| e19| e19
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
  ·rcases hbad 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e20| e20| e20| e20| e20| e20| e20| e20| e20| e20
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
  ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e21| e21| e21| e21| e21| e21| e21| e21| e21| e21
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide) with e22| e22| e22| e22| e22| e22| e22| e22| e22| e22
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
   ·rcases hbad 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e23| e23| e23| e23| e23| e23| e23| e23| e23| e23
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
  ·rcases hbad 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e24| e24| e24| e24| e24| e24| e24| e24| e24| e24
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e25| e25| e25| e25| e25| e25| e25| e25| e25| e25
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
   ·rcases hbad 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e26| e26| e26| e26| e26| e26| e26| e26| e26| e26
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e27| e27| e27| e27| e27| e27| e27| e27| e27| e27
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
    ·rcases hbad 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) with e28| e28| e28| e28| e28| e28| e28| e28| e28| e28
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases hbad 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e29| e29| e29| e29| e29| e29| e29| e29| e29| e29
      ·linarith
      ·rcases hbad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) with e30| e30| e30| e30| e30| e30| e30| e30| e30| e30
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·exact hpar 0 1 (by linarith)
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
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e31| e31| e31| e31| e31| e31| e31| e31| e31| e31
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
 ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e32| e32| e32| e32| e32| e32| e32| e32| e32| e32
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e33| e33| e33| e33| e33| e33| e33| e33| e33| e33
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
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e34| e34| e34| e34| e34| e34| e34| e34| e34| e34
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
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e35| e35| e35| e35| e35| e35| e35| e35| e35| e35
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
 ·rcases hbad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e36| e36| e36| e36| e36| e36| e36| e36| e36| e36
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e37| e37| e37| e37| e37| e37| e37| e37| e37| e37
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
  ·rcases hbad 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e38| e38| e38| e38| e38| e38| e38| e38| e38| e38
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e39| e39| e39| e39| e39| e39| e39| e39| e39| e39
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
  ·rcases hbad 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) with e40| e40| e40| e40| e40| e40| e40| e40| e40| e40
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e41| e41| e41| e41| e41| e41| e41| e41| e41| e41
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
  ·rcases hbad 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e42| e42| e42| e42| e42| e42| e42| e42| e42| e42
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e43| e43| e43| e43| e43| e43| e43| e43| e43| e43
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
   ·rcases hbad 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) with e44| e44| e44| e44| e44| e44| e44| e44| e44| e44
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
 ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e45| e45| e45| e45| e45| e45| e45| e45| e45| e45
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e46| e46| e46| e46| e46| e46| e46| e46| e46| e46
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
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e47| e47| e47| e47| e47| e47| e47| e47| e47| e47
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
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e48| e48| e48| e48| e48| e48| e48| e48| e48| e48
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
 ·rcases hbad 1 2 4 6 7 (by decide) (by decide) (by decide) (by decide) with e49| e49| e49| e49| e49| e49| e49| e49| e49| e49
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e50| e50| e50| e50| e50| e50| e50| e50| e50| e50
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
  ·rcases hbad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) with e51| e51| e51| e51| e51| e51| e51| e51| e51| e51
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 1 2 3 6 7 (by decide) (by decide) (by decide) (by decide) with e52| e52| e52| e52| e52| e52| e52| e52| e52| e52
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
  ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e53| e53| e53| e53| e53| e53| e53| e53| e53| e53
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e54| e54| e54| e54| e54| e54| e54| e54| e54| e54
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
   ·rcases hbad 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e55| e55| e55| e55| e55| e55| e55| e55| e55| e55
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
  ·rcases hbad 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e56| e56| e56| e56| e56| e56| e56| e56| e56| e56
   ·linarith
   ·rcases hbad 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide) with e57| e57| e57| e57| e57| e57| e57| e57| e57| e57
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
 ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e58| e58| e58| e58| e58| e58| e58| e58| e58| e58
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e59| e59| e59| e59| e59| e59| e59| e59| e59| e59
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
  ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e60| e60| e60| e60| e60| e60| e60| e60| e60| e60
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
  ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e61| e61| e61| e61| e61| e61| e61| e61| e61| e61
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
 ·rcases hbad 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide) with e62| e62| e62| e62| e62| e62| e62| e62| e62| e62
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e63| e63| e63| e63| e63| e63| e63| e63| e63| e63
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
  ·rcases hbad 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide) with e64| e64| e64| e64| e64| e64| e64| e64| e64| e64
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e65| e65| e65| e65| e65| e65| e65| e65| e65| e65
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e66| e66| e66| e66| e66| e66| e66| e66| e66| e66
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases hbad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e67| e67| e67| e67| e67| e67| e67| e67| e67| e67
      ·linarith
      ·rcases hbad 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e68| e68| e68| e68| e68| e68| e68| e68| e68| e68
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·exact hpar 0 1 (by linarith)
      ·linarith
      ·linarith
      ·linarith
      ·rcases hbad 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide) with e69| e69| e69| e69| e69| e69| e69| e69| e69| e69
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
      ·rcases hbad 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e70| e70| e70| e70| e70| e70| e70| e70| e70| e70
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·linarith
       ·exact hpar 0 1 (by linarith)
    ·linarith
  ·linarith
  ·rcases hbad 1 2 4 5 7 (by decide) (by decide) (by decide) (by decide) with e71| e71| e71| e71| e71| e71| e71| e71| e71| e71
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) with e72| e72| e72| e72| e72| e72| e72| e72| e72| e72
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
  ·rcases hbad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) with e73| e73| e73| e73| e73| e73| e73| e73| e73| e73
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide) with e74| e74| e74| e74| e74| e74| e74| e74| e74| e74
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
   ·rcases hbad 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) with e75| e75| e75| e75| e75| e75| e75| e75| e75| e75
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·linarith
    ·rcases hbad 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide) with e76| e76| e76| e76| e76| e76| e76| e76| e76| e76
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·linarith
     ·rcases hbad 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) with e77| e77| e77| e77| e77| e77| e77| e77| e77| e77
      ·linarith
      ·linarith
      ·rcases hbad 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) with e78| e78| e78| e78| e78| e78| e78| e78| e78| e78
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
      ·rcases hbad 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e79| e79| e79| e79| e79| e79| e79| e79| e79| e79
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
      ·rcases hbad 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) with e80| e80| e80| e80| e80| e80| e80| e80| e80| e80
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
 ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e81| e81| e81| e81| e81| e81| e81| e81| e81| e81
  ·rcases hbad 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e82| e82| e82| e82| e82| e82| e82| e82| e82| e82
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
  ·rcases hbad 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide) with e83| e83| e83| e83| e83| e83| e83| e83| e83| e83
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
  ·rcases hbad 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) with e84| e84| e84| e84| e84| e84| e84| e84| e84| e84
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
 ·rcases hbad 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) with e85| e85| e85| e85| e85| e85| e85| e85| e85| e85
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e86| e86| e86| e86| e86| e86| e86| e86| e86| e86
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
  ·rcases hbad 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide) with e87| e87| e87| e87| e87| e87| e87| e87| e87| e87
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) with e88| e88| e88| e88| e88| e88| e88| e88| e88| e88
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
  ·rcases hbad 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) with e89| e89| e89| e89| e89| e89| e89| e89| e89| e89
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e90| e90| e90| e90| e90| e90| e90| e90| e90| e90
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
  ·rcases hbad 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) with e91| e91| e91| e91| e91| e91| e91| e91| e91| e91
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·rcases hbad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide) with e92| e92| e92| e92| e92| e92| e92| e92| e92| e92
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
   ·rcases hbad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide) with e93| e93| e93| e93| e93| e93| e93| e93| e93| e93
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
  (hpar: ∀t u:Finset ℝ,t⊆{a,b,c,d,e}→u⊆{a,b,c,d,e}→
   ∑x∈t,x= ∑x∈u,x→t.card%2=u.card%2)
  (h: ¬AddDissociated ((({a,b,c,d,e}:Finset ℝ)):Set ℝ)):qN a b c d e:=by
 rw [not_addDissociated_iff_exists_disjoint] at h
 obtain ⟨t,u,ht,hu,htu,hne,hsum⟩:=h
 have ht':t⊆{a,b,c,d,e}:=x5 ht
 have hu':u⊆{a,b,c,d,e}:=x5 hu
 have hp:=hpar t u ht' hu' hsum
 have hab:a≠b:=ne_of_lt h1
 have hac:a≠c:=ne_of_lt (h1.trans h2)
 have had:a≠d:=ne_of_lt (h1.trans (h2.trans h3))
 have hae:a≠e:=ne_of_lt (h1.trans (h2.trans (h3.trans h4)))
 have hbc:b≠c:=ne_of_lt h2
 have hbd:b≠d:=ne_of_lt (h2.trans h3)
 have hbe:b≠e:=ne_of_lt (h2.trans (h3.trans h4))
 have hcd:c≠d:=ne_of_lt h3
 have hce:c≠e:=ne_of_lt (h3.trans h4)
 have hde:d≠e:=ne_of_lt h4
 rw [wZ hab hac had hae hbc hbd hbe hcd hce hde ht',
  wZ hab hac had hae hbc hbd hbe hcd hce hde hu'] at hsum
 rw [wD hab hac had hae hbc hbd hbe hcd hce hde ht',
  wD hab hac had hae hbc hbd hbe hcd hce hde hu'] at hp
 unfold qN
 by_cases ha:a∈t
 ·have ha':a∉u:=Finset.disjoint_left.1 htu ha
  by_cases hb:b∈t
  ·have hb':b∉u:=Finset.disjoint_left.1 htu hb
   by_cases hc:c∈t
   ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
    by_cases hd:d∈t
    ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
     by_cases he:e∈t
     ·have he':e∉u:=Finset.disjoint_left.1 htu he
      simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
      norm_num at hp
     ·by_cases he':e∈u
      ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       norm_num at hp
      ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       exfalso;linarith
    ·by_cases hd':d∈u
     ·by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       norm_num at hp
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
     ·by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       exfalso;linarith
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
   ·by_cases hc':c∈u
    ·by_cases hd:d∈t
     ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
      by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       norm_num at hp
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
     ·by_cases hd':d∈u
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
    ·by_cases hd:d∈t
     ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
      by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       exfalso;linarith
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
     ·by_cases hd':d∈u
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
  ·by_cases hb':b∈u
   ·by_cases hc:c∈t
    ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
     by_cases hd:d∈t
     ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
      by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       norm_num at hp
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
     ·by_cases hd':d∈u
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
    ·by_cases hc':c∈u
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))))))
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
   ·by_cases hc:c∈t
    ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
     by_cases hd:d∈t
     ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
      by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       exfalso;linarith
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exact (Or.inr (Or.inr (Or.inl (by linarith))))
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
     ·by_cases hd':d∈u
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
    ·by_cases hc':c∈u
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
 ·by_cases ha':a∈u
  ·by_cases hb:b∈t
   ·have hb':b∉u:=Finset.disjoint_left.1 htu hb
    by_cases hc:c∈t
    ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
     by_cases hd:d∈t
     ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
      by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       norm_num at hp
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
     ·by_cases hd':d∈u
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))))))
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
    ·by_cases hc':c∈u
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
   ·by_cases hb':b∈u
    ·by_cases hc:c∈t
     ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
      by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
     ·by_cases hc':c∈u
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
    ·by_cases hc:c∈t
     ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
      by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
     ·by_cases hc':c∈u
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exact (Or.inr (Or.inr (Or.inl (by linarith))))
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
  ·by_cases hb:b∈t
   ·have hb':b∉u:=Finset.disjoint_left.1 htu hb
    by_cases hc:c∈t
    ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
     by_cases hd:d∈t
     ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
      by_cases he:e∈t
      ·have he':e∉u:=Finset.disjoint_left.1 htu he
       simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
       exfalso;linarith
      ·by_cases he':e∈u
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exact (Or.inl (by linarith))
       ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
     ·by_cases hd':d∈u
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
    ·by_cases hc':c∈u
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inl (by linarith)))
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
     ·by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
   ·by_cases hb':b∈u
    ·by_cases hc:c∈t
     ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
      by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        exfalso;linarith
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exact (Or.inr (Or.inl (by linarith)))
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
     ·by_cases hc':c∈u
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exact (Or.inl (by linarith))
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
    ·by_cases hc:c∈t
     ·have hc':c∉u:=Finset.disjoint_left.1 htu hc
      by_cases hd:d∈t
      ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
       by_cases he:e∈t
       ·have he':e∉u:=Finset.disjoint_left.1 htu he
        simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
        norm_num at hp
       ·by_cases he':e∈u
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
      ·by_cases hd':d∈u
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
     ·by_cases hc':c∈u
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         norm_num at hp
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
      ·by_cases hd:d∈t
       ·have hd':d∉u:=Finset.disjoint_left.1 htu hd
        by_cases he:e∈t
        ·have he':e∉u:=Finset.disjoint_left.1 htu he
         simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
         exfalso;linarith
        ·by_cases he':e∈u
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
       ·by_cases hd':d∈u
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          exfalso;linarith
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           exfalso;linarith
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
        ·by_cases he:e∈t
         ·have he':e∉u:=Finset.disjoint_left.1 htu he
          simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
          norm_num at hp
         ·by_cases he':e∈u
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_true,if_false] at hsum hp
           norm_num at hp
          ·simp only [ha,ha',hb,hb',hc,hc',hd,hd',he,he',if_false] at hsum hp
           exact absurd ((xh ht' ha hb hc hd he).trans (xh hu' ha' hb' hc' hd' he').symm) hne
lemma vw (S:Finset ℝ) (s:ℝ) (hs:s∈S) (hs0:s≠0):
  ∃χ:Submodule.span ℤ (S:Set ℝ)→+ZMod 2,
   ∃s0∈S,∃h:s0∈Submodule.span ℤ (S:Set ℝ),χ ⟨s0,h⟩=1:=by
 set M:=Submodule.span ℤ (S:Set ℝ) with hM
 have:Module.Finite ℤ M:=Module.Finite.span_of_finite ℤ S.finite_toSet
 obtain ⟨n,bas⟩:=Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=M)
 have hn:0<n:=by
  rcases Nat.eq_zero_or_pos n with h| h
  ·subst h
   exfalso
   have hsM:s∈M:=Submodule.subset_span hs
   have:(⟨s,hsM⟩:M)=0:=by
    rw [←bas.sum_repr ⟨s,hsM⟩]
    simp
   exact hs0 (congrArg Subtype.val this)
  ·exact h
 let i0:Fin n:=⟨0,hn⟩
 let χ:M→+ZMod 2:=
  (Int.castAddHom (ZMod 2)).comp
   ((Finsupp.applyAddHom i0).comp bas.repr.toLinearMap.toAddMonoidHom)
 have hχ:χ (bas i0)=1:=by simp [χ]
 refine ⟨χ, ?_⟩
 by_contra hno
 push Not at hno
 have hgen: ∀x (hx:x∈(S:Set ℝ)),χ ⟨x,Submodule.subset_span hx⟩=0:=by
  intro x hx
  have h1:=hno x hx (Submodule.subset_span hx)
  generalize χ ⟨x,Submodule.subset_span hx⟩=z at h1⊢
  revert z
  decide
 have hzero: ∀y (hy:y∈M),χ ⟨y,hy⟩=0:=by
  intro y hy
  induction hy using Submodule.span_induction with
  |mem x hx=>exact hgen x hx
  |zero=>exact χ.map_zero
  |add x y hx hy ihx ihy=>
   have:(⟨x+y,Submodule.add_mem _ hx hy⟩:M)=⟨x,hx⟩+⟨y,hy⟩:=rfl
   rw [this,χ.map_add,ihx,ihy,add_zero]
  |smul a x hx ih=>
   have:(⟨a•x,Submodule.smul_mem _ a hx⟩:M)=a•(⟨x,hx⟩:M):=rfl
   rw [this,map_zsmul,ih,smul_zero]
 have:=hzero (bas i0).1 (bas i0).2
 rw [hχ] at this
 exact one_ne_zero this
lemma wq (S:Finset ℝ) (hS: ∀x∈S,0<x) (hne:S.Nonempty):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧
   (∀x∈S,g (2*x)=0)∧(∃s0∈S,g s0=1):=by
 classical
 obtain ⟨s,hs⟩:=hne
 obtain ⟨χ,s0,hs0,hs0M,hχ⟩:=vw S s hs (ne_of_gt (hS s hs))
 let g:ℝ→ZMod 2:=fun x=>
  if h:x∈Submodule.span ℤ (S:Set ℝ) then χ ⟨x,h⟩ else 0
 have gM: ∀x (h:x∈Submodule.span ℤ (S:Set ℝ)),g x=χ ⟨x,h⟩:=fun x h=>dif_pos h
 have gadd: ∀x y,x∈Submodule.span ℤ (S:Set ℝ)→y∈Submodule.span ℤ (S:Set ℝ)→
   g (x+y)=g x+g y:=by
  intro x y hx hy
  rw [gM x hx,gM y hy,gM (x+y) (Submodule.add_mem _ hx hy),←χ.map_add]
  rfl
 refine ⟨g, ?_, ?_,⟨s0,hs0,by rw [gM s0 hs0M];exact hχ⟩⟩
 ·intro t
  induction t using Finset.induction_on with
  |empty=>
   intro _
   rw [Finset.sum_empty,Finset.sum_empty,gM 0 (Submodule.zero_mem _)]
   exact χ.map_zero
  |insert a t ha ih=>
   intro ht
   have haS:a∈S:=ht (Finset.mem_insert_self a t)
   have htS:t⊆S:=(Finset.subset_insert a t).trans ht
   have htM: ∑x∈t,x∈Submodule.span ℤ (S:Set ℝ):=
    Submodule.sum_mem _ fun x hx=>Submodule.subset_span (htS hx)
   rw [Finset.sum_insert ha,Finset.sum_insert ha,
    gadd a _ (Submodule.subset_span haS) htM,ih htS]
 ·intro x hx
  have hxM:x∈Submodule.span ℤ (S:Set ℝ):=Submodule.subset_span hx
  rw [two_mul,gadd x x hxM hxM]
  generalize g x=z
  revert z
  decide
lemma yg {g:ℝ→ZMod 2} {S D:Finset ℝ} {o:ℝ}
  (gsum: ∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)
  (hDS:D⊆S) (hoS:o∈S) (hD0: ∀x∈D,g x=0) (ho:g o=1)
  (hD:AddDissociated (D:Set ℝ)):AddDissociated ((insert o D:Finset ℝ):Set ℝ):=by
 classical
 by_contra h
 rw [not_addDissociated_iff_exists_disjoint] at h
 obtain ⟨t,u,ht,hu,htu,hne,hsum⟩:=h
 have ht':t⊆insert o D:=by exact_mod_cast ht
 have hu':u⊆insert o D:=by exact_mod_cast hu
 have hIS:insert o D⊆S:=Finset.insert_subset hoS hDS
 have key: ∀w⊆insert o D,∑x∈w,g x=if o∈w then 1 else 0:=by
  intro w hw
  split_ifs with how
  ·rw [Finset.sum_eq_single_of_mem o how]
   ·exact ho
   ·intro b hb hbo
    rcases Finset.mem_insert.1 (hw hb) with h| h
    ·exact absurd h hbo
    ·exact hD0 b h
  ·apply Finset.sum_eq_zero
   intro b hb
   rcases Finset.mem_insert.1 (hw hb) with rfl| h
   ·exact absurd hb how
   ·exact hD0 b h
 have hg:=congrArg g hsum
 rw [gsum t (ht'.trans hIS),gsum u (hu'.trans hIS),key t ht',key u hu'] at hg
 have hot:o∉t:=by
  intro hot
  have hou:o∈u:=by
   by_contra hou
   rw [if_pos hot,if_neg hou] at hg
   exact one_ne_zero hg
  exact Finset.disjoint_left.1 htu hot hou
 have hou:o∉u:=by
  intro hou
  rw [if_neg hot,if_pos hou] at hg
  exact zero_ne_one hg
 have htD:t⊆D:=fun x hx=>by
  rcases Finset.mem_insert.1 (ht' hx) with rfl| h
  ·exact absurd hx hot
  ·exact h
 have huD:u⊆D:=fun x hx=>by
  rcases Finset.mem_insert.1 (hu' hx) with rfl| h
  ·exact absurd hx hou
  ·exact h
 exact hne (hD (Finset.coe_subset.2 htD) (Finset.coe_subset.2 huD) hsum)
lemma wN (S:Finset ℝ) (hS: ∀x∈S,0<x) (hne:S.Nonempty):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧(∀x∈S,g (2*x)=0)∧
   (∃s0∈S,g s0=1)∧
   (S.filter (fun x=>g x=0)).card+(S.filter (fun x=>g x=1)).card=S.card:=by
 classical
 obtain ⟨g,gsum,g2,hs0⟩:=wq S hS hne
 refine ⟨g,gsum,g2,hs0, ?_⟩
 have g01: ∀x,g x=0∨g x=1:=fun x=>by
  generalize g x=z
  revert z
  decide
 have h:=Finset.card_filter_add_card_filter_not (s:=S) (fun x=>g x=0)
 have hO':S.filter (fun x=> ¬g x=0)=S.filter (fun x=>g x=1):=by
  ext x
  simp only [Finset.mem_filter]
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
  (gsum: ∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x) (hs0:s0∈S) (gs0:g s0=1)
  (hDE:D⊆S.filter (fun x=>g x=0)) (hDd:AddDissociated (D:Set ℝ)):
  AddDissociated ((insert s0 D:Finset ℝ):Set ℝ)∧(insert s0 D).card=D.card+1∧
   insert s0 D⊆S:=by
 have hDS:D⊆S:=hDE.trans (Finset.filter_subset _ _)
 have hD0: ∀x∈D,g x=0:=fun x hx=>(Finset.mem_filter.1 (hDE hx)).2
 have hs0D:s0∉D:=fun h=>by
  have:=hD0 s0 h
  rw [gs0] at this
  exact one_ne_zero this
 exact ⟨yg gsum hDS hs0 hD0 gs0 hDd,Finset.card_insert_of_notMem hs0D,
  Finset.insert_subset hs0 hDS⟩
lemma yp {g:ℝ→ZMod 2} {S:Finset ℝ}
  (gsum: ∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x) (g2: ∀x∈S,g (2*x)=0)
  (hS: ∀x∈S,0<x) (O:Finset ℝ) (hOS:O⊆S) (hO1: ∀x∈O,g x=1)
  (h8:8≤O.card): ∃D⊆O,D.card=5∧AddDissociated (D:Set ℝ):=by
 by_contra hno
 simp only [not_exists,not_and] at hno
 obtain ⟨Q,hQO,hQ⟩:=Finset.exists_subset_card_eq h8
 set o:=Q.orderEmbOfFin hQ with hodef
 have hoO: ∀i,o i∈O:=fun i=>hQO (Q.orderEmbOfFin_mem hQ i)
 have hoS: ∀i,o i∈S:=fun i=>hOS (hoO i)
 have ho1: ∀i,g (o i)=1:=fun i=>hO1 _ (hoO i)
 refine kE (fun i=>o i) (hS _ (hoS 0)) o.strictMono ?_ ?_
 ·intro i j k l m hij hjk hkl hlm
  have h1:o i<o j:=o.strictMono hij
  have h2:o j<o k:=o.strictMono hjk
  have h3:o k<o l:=o.strictMono hkl
  have h4:o l<o m:=o.strictMono hlm
  have hsubO:({o i,o j,o k,o l,o m}:Finset ℝ)⊆O:=by
   intro x hx
   simp only [Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with rfl| rfl| rfl| rfl| rfl<;>exact hoO _
  have hsub:=hsubO.trans hOS
  refine vh (hS _ (hoS i)) h1 h2 h3 h4 ?_ (hno _ hsubO (kr h1 h2 h3 h4))
  intro t u ht hu hsum
  have hg:=congrArg g hsum
  rw [gsum t (ht.trans hsub),gsum u (hu.trans hsub)] at hg
  have hone: ∀w⊆({o i,o j,o k,o l,o m}:Finset ℝ),
    ∑x∈w,g x=(w.card:ZMod 2):=by
   intro w hw
   rw [Finset.sum_congr rfl (g:=fun _=>(1:ZMod 2)) (fun x hx=>hO1 x (hsubO (hw hx)))]
   simp
  rw [hone t ht,hone u hu] at hg
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hg
 ·intro i j h
  have:=g2 (o i) (hoS i)
  rw [←h,ho1 j] at this
  exact one_ne_zero this
lemma wO (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:14≤S.card):
  ∃D⊆S,D.card=5∧AddDissociated (D:Set ℝ):=by
 classical
 obtain ⟨g,gsum,g2,⟨s0,hs0,gs0⟩,hcard⟩:=
  wN S hS (Finset.card_pos.1 (by omega))
 by_cases h7:7≤(S.filter (fun x=>g x=0)).card
 ·obtain ⟨D,hDE,hDc,hDd⟩:=
   wP _ (fun x hx=>hS x (Finset.filter_subset _ _ hx)) h7
  obtain ⟨hd,hc',hsub⟩:=w8 gsum hs0 gs0 hDE hDd
  exact ⟨insert s0 D,hsub,by rw [hc',hDc],hd⟩
 ·obtain ⟨D,hDO,hDc,hDd⟩:=yp gsum g2 hS _ (Finset.filter_subset _ _)
   (fun x hx=>(Finset.mem_filter.1 hx).2) (by omega)
  exact ⟨D,hDO.trans (Finset.filter_subset _ _),hDc,hDd⟩
end Erdos963Le63
namespace Erdos963Le127
open Erdos963Le63
lemma yB (S:Finset ℝ) (χ:Submodule.span ℤ (S:Set ℝ)→+ZMod 2):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧(∀x∈S,g (2*x)=0)∧
   ∀x (hx:x∈S),g x=χ ⟨x,Submodule.subset_span hx⟩:=by
 classical
 let g:ℝ→ZMod 2:=fun x=>
  if h:x∈Submodule.span ℤ (S:Set ℝ) then χ ⟨x,h⟩ else 0
 have gM: ∀x (h:x∈Submodule.span ℤ (S:Set ℝ)),g x=χ ⟨x,h⟩:=fun x h=>dif_pos h
 have gadd: ∀x y,x∈Submodule.span ℤ (S:Set ℝ)→y∈Submodule.span ℤ (S:Set ℝ)→
   g (x+y)=g x+g y:=by
  intro x y hx hy
  rw [gM x hx,gM y hy,gM (x+y) (Submodule.add_mem _ hx hy),←χ.map_add]
  rfl
 refine ⟨g, ?_, ?_,fun x hx=>gM x _⟩
 ·intro t
  induction t using Finset.induction_on with
  |empty=>
   intro _
   rw [Finset.sum_empty,Finset.sum_empty,gM 0 (Submodule.zero_mem _)]
   exact χ.map_zero
  |insert a t ha ih=>
   intro ht
   have haS:a∈S:=ht (Finset.mem_insert_self a t)
   have htS:t⊆S:=(Finset.subset_insert a t).trans ht
   have htM: ∑x∈t,x∈Submodule.span ℤ (S:Set ℝ):=
    Submodule.sum_mem _ fun x hx=>Submodule.subset_span (htS hx)
   rw [Finset.sum_insert ha,Finset.sum_insert ha,
    gadd a _ (Submodule.subset_span haS) htM,ih htS]
 ·intro x hx
  have hxM:x∈Submodule.span ℤ (S:Set ℝ):=Submodule.subset_span hx
  rw [two_mul,gadd x x hxM hxM]
  generalize g x=z
  revert z
  decide
lemma x6 (S:Finset ℝ) (χ:Submodule.span ℤ (S:Set ℝ)→+ZMod 2)
  (m:Submodule.span ℤ (S:Set ℝ)) (hm:χ m=1):
  ∃x,∃hx:x∈S,χ ⟨x,Submodule.subset_span hx⟩=1:=by
 by_contra hno
 push Not at hno
 have hgen: ∀x (hx:x∈(S:Set ℝ)),χ ⟨x,Submodule.subset_span hx⟩=0:=by
  intro x hx
  have h1:=hno x hx
  generalize χ ⟨x,Submodule.subset_span hx⟩=z at h1⊢
  revert z
  decide
 have hzero: ∀y (hy:y∈Submodule.span ℤ (S:Set ℝ)),χ ⟨y,hy⟩=0:=by
  intro y hy
  induction hy using Submodule.span_induction with
  |mem x hx=>exact hgen x hx
  |zero=>exact χ.map_zero
  |add x y hx hy ihx ihy=>
   have:(⟨x+y,Submodule.add_mem _ hx hy⟩:Submodule.span ℤ (S:Set ℝ))=
     ⟨x,hx⟩+⟨y,hy⟩:=rfl
   rw [this,χ.map_add,ihx,ihy,add_zero]
  |smul a x hx ih=>
   have:(⟨a•x,Submodule.smul_mem _ a hx⟩:Submodule.span ℤ (S:Set ℝ))=
     a•(⟨x,hx⟩:Submodule.span ℤ (S:Set ℝ)):=rfl
   rw [this,map_zsmul,ih,smul_zero]
 have:=hzero m.1 m.2
 rw [hm] at this
 exact one_ne_zero this
lemma yx (z:ZMod 2):z=0∨z=1:=by
 revert z
 decide
lemma xo (S:Finset ℝ) (g:ℝ→ZMod 2):
  (S.filter (fun x=>g x=0)).card+(S.filter (fun x=>g x=1)).card=S.card:=by
 classical
 have h:=Finset.card_filter_add_card_filter_not (s:=S) (fun x=>g x=0)
 have hO':S.filter (fun x=> ¬g x=0)=S.filter (fun x=>g x=1):=by
  ext x
  simp only [Finset.mem_filter]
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
  (h14:14≤(S.filter (fun x=>mu x=0)).card) (o:ℝ) (ho:o∈S) (hmo:mu o=1):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=by
 obtain ⟨D,hDE,hDc,hDd⟩:=
  wO _ (fun x hx=>hS x (Finset.filter_subset _ _ hx)) h14
 obtain ⟨hd,hc',hsub⟩:=w8 msum ho hmo hDE hDd
 exact ⟨insert o D,hsub,by rw [hc',hDc],hd⟩
lemma wM {lam mu:ℝ→ZMod 2} {S:Finset ℝ}
  (lsum: ∀t⊆S,lam (∑x∈t,x)= ∑x∈t,lam x) (l2: ∀x∈S,lam (2*x)=0)
  (msum: ∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x) (hS: ∀x∈S,0<x)
  (O:Finset ℝ) (hOS:O⊆S) (hO: ∀x∈O,lam x=1) (h15:15≤O.card)
  (x0 y0:ℝ) (hx0:x0∈O) (hy0:y0∈O) (hxy:mu x0≠mu y0):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=by
 classical
 set P0:=O.filter (fun x=>mu x=0) with hP0
 set P1:=O.filter (fun x=>mu x=1) with hP1
 have hcard:P0.card+P1.card=O.card:=xo O mu
 have hne: ∃a∈O,mu a=0:=by
  rcases yx (mu x0) with h| h
  ·exact ⟨x0,hx0,h⟩
  ·rcases yx (mu y0) with h'| h'
   ·exact ⟨y0,hy0,h'⟩
   ·exact absurd (h.trans h'.symm) hxy
 have hne1: ∃a∈O,mu a=1:=by
  rcases yx (mu x0) with h| h
  ·rcases yx (mu y0) with h'| h'
   ·exact absurd (h.trans h'.symm) hxy
   ·exact ⟨y0,hy0,h'⟩
  ·exact ⟨x0,hx0,h⟩
 have lmsum: ∀t⊆S,(lam+mu) (∑x∈t,x)= ∑x∈t,(lam+mu) x:=by
  intro t ht
  simp only [Pi.add_apply,Finset.sum_add_distrib,lsum t ht,msum t ht]
 by_cases h8:8≤P0.card
 ·obtain ⟨D,hDP,hDc,hDd⟩:=yp lsum l2 hS P0
   ((Finset.filter_subset _ _).trans hOS) (fun x hx=>hO x (Finset.filter_subset _ _ hx)) h8
  obtain ⟨o,hoO,hmo⟩:=hne1
  have hD0: ∀x∈D,mu x=0:=fun x hx=>(Finset.mem_filter.1 (hDP hx)).2
  have hoD:o∉D:=fun h=>by
   have:=hD0 o h
   rw [hmo] at this
   exact one_ne_zero this
  refine ⟨insert o D,Finset.insert_subset (hOS hoO)
   (hDP.trans ((Finset.filter_subset _ _).trans hOS)), ?_, ?_⟩
  ·rw [Finset.card_insert_of_notMem hoD,hDc]
  ·exact yg msum (hDP.trans ((Finset.filter_subset _ _).trans hOS))
    (hOS hoO) hD0 hmo hDd
 ·have h8':8≤P1.card:=by omega
  obtain ⟨D,hDP,hDc,hDd⟩:=yp lsum l2 hS P1
   ((Finset.filter_subset _ _).trans hOS) (fun x hx=>hO x (Finset.filter_subset _ _ hx)) h8'
  obtain ⟨o,hoO,hmo⟩:=hne
  have hD0: ∀x∈D,(lam+mu) x=0:=by
   intro x hx
   have h1:=(Finset.mem_filter.1 (hDP hx)).2
   have h2:=hO x (Finset.filter_subset _ _ (hDP hx))
   simp only [Pi.add_apply,h1,h2]
   decide
  have ho1:(lam+mu) o=1:=by
   simp only [Pi.add_apply,hO o hoO,hmo,add_zero]
  have hoD:o∉D:=fun h=>by
   have:=hD0 o h
   rw [ho1] at this
   exact one_ne_zero this
  refine ⟨insert o D,Finset.insert_subset (hOS hoO)
   (hDP.trans ((Finset.filter_subset _ _).trans hOS)), ?_, ?_⟩
  ·rw [Finset.card_insert_of_notMem hoD,hDc]
  ·exact yg lmsum (hDP.trans ((Finset.filter_subset _ _).trans hOS))
    (hOS hoO) hD0 ho1 hDd
theorem vq (S:Finset ℝ) (hS: ∀x∈S,0<x) (hne:S.Nonempty):
  (∃u:ℝ,0<u∧(∀x∈S,∃k:ℤ,0<k∧x=k*u)∧
    ∃x∈S,∃k:ℤ,Odd k∧x=k*u)∨
   ∃lam:ℝ→ZMod 2,(∀t⊆S,lam (∑x∈t,x)= ∑x∈t,lam x)∧
    (∀x∈S,lam (2*x)=0)∧(∃o∈S,lam o=1)∧
    ∃mu:ℝ→ZMod 2,(∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x)∧
     ((∃x∈S,∃y∈S,lam x=1∧lam y=1∧mu x≠mu y)∨
      ((∀x∈S,lam x=1→mu x=0)∧ ∃o∈S,mu o=1)):=by
 classical
 set M:=Submodule.span ℤ (S:Set ℝ) with hM
 have:Module.Finite ℤ M:=Module.Finite.span_of_finite ℤ S.finite_toSet
 obtain ⟨n,bas⟩:=Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=M)
 obtain ⟨s,hs⟩:=hne
 have hsM:s∈M:=Submodule.subset_span hs
 let c:Fin n→(M→+ZMod 2):=fun i=>
  (Int.castAddHom (ZMod 2)).comp
   ((Finsupp.applyAddHom i).comp bas.repr.toLinearMap.toAddMonoidHom)
 have hcv: ∀i (m:M),c i m=((bas.repr m i:ℤ):ZMod 2):=fun i m=>rfl
 have hcb: ∀i j,c i (bas j)=if j=i then 1 else 0:=by
  intro i j
  rw [hcv,bas.repr_self,Finsupp.single_apply]
  split_ifs<;>simp
 rcases Nat.lt_or_ge n 2 with hn| hn
 ·
  left
  have hn1:n=1:=by
   rcases Nat.lt_or_ge n 1 with h0| h1
   ·exfalso
    have hn0:n=0:=by omega
    subst hn0
    have:(⟨s,hsM⟩:M)=0:=by
     rw [←bas.sum_repr ⟨s,hsM⟩]
     simp
    exact (ne_of_gt (hS s hs)) (congrArg Subtype.val this)
   ·omega
  subst hn1
  set u0:ℝ:=((bas 0:M):ℝ) with hu0
  have hrep: ∀x (hx:x∈M),x=((bas.repr ⟨x,hx⟩ 0:ℤ):ℝ)*u0:=by
   intro x hx
   have h:=bas.sum_repr ⟨x,hx⟩
   rw [Fin.sum_univ_one] at h
   have h':=congrArg Subtype.val h
   simp only [Submodule.coe_smul] at h'
   rw [zsmul_eq_mul] at h'
   exact h'.symm
  have hu0ne:u0≠0:=by
   intro h0
   have:=hrep s hsM
   rw [h0,mul_zero] at this
   exact (ne_of_gt (hS s hs)) this
  obtain ⟨x1,hx1,hx1c⟩:=x6 S (c 0) (bas 0) (by rw [hcb];simp)
  rw [hcv] at hx1c
  have hodd:Odd (bas.repr ⟨x1,Submodule.subset_span hx1⟩ 0):=
   (ZMod.intCast_eq_one_iff_odd).1 hx1c
  rcases lt_or_gt_of_ne hu0ne with hneg| hpos
  ·refine ⟨-u0,by linarith, ?_,⟨x1,hx1,-(bas.repr ⟨x1,Submodule.subset_span hx1⟩ 0),
    hodd.neg, ?_⟩⟩
   ·intro x hx
    refine ⟨-(bas.repr ⟨x,Submodule.subset_span hx⟩ 0), ?_, ?_⟩
    ·have h1:=hrep x (Submodule.subset_span hx)
     have h2:=hS x hx
     by_contra hk
     push Not at hk
     have hk0:(0:ℝ)≤((bas.repr ⟨x,Submodule.subset_span hx⟩ 0:ℤ):ℝ):=by
      exact_mod_cast (by omega:(0:ℤ)≤bas.repr ⟨x,Submodule.subset_span hx⟩ 0)
     have:=mul_nonpos_of_nonneg_of_nonpos hk0 hneg.le
     linarith
    ·have h1:=hrep x (Submodule.subset_span hx)
     push_cast
     linarith
   ·have h1:=hrep x1 (Submodule.subset_span hx1)
    push_cast
    linarith
  ·refine ⟨u0,hpos, ?_,⟨x1,hx1,bas.repr ⟨x1,Submodule.subset_span hx1⟩ 0,hodd,
    hrep x1 _⟩⟩
   intro x hx
   refine ⟨bas.repr ⟨x,Submodule.subset_span hx⟩ 0, ?_,hrep x _⟩
   have h1:=hrep x (Submodule.subset_span hx)
   have h2:=hS x hx
   by_contra hk
   push Not at hk
   have hk':((bas.repr ⟨x,Submodule.subset_span hx⟩ 0:ℤ):ℝ)≤0:=by exact_mod_cast hk
   have:=mul_nonpos_of_nonpos_of_nonneg hk' hpos.le
   linarith
 ·
  right
  let i0:Fin n:=⟨0,by omega⟩
  let i1:Fin n:=⟨1,by omega⟩
  have hi01:i1≠i0:=by simp [i0,i1,Fin.ext_iff]
  obtain ⟨lam,lsum,l2,lval⟩:=yB S (c i0)
  obtain ⟨xl,hxl,hxlc⟩:=x6 S (c i0) (bas i0) (by rw [hcb];simp)
  have hxl1:lam xl=1:=by rw [lval xl hxl];exact hxlc
  refine ⟨lam,lsum,l2,⟨xl,hxl,hxl1⟩, ?_⟩
  by_cases hsplit: ∃i:Fin n,∃x,∃hx:x∈S,∃y,∃hy:y∈S,lam x=1∧lam y=1∧
    c i ⟨x,Submodule.subset_span hx⟩≠c i ⟨y,Submodule.subset_span hy⟩
  ·obtain ⟨i,x,hx,y,hy,hlx,hly,hxy⟩:=hsplit
   obtain ⟨mu,msum,-,mval⟩:=yB S (c i)
   exact ⟨mu,msum,Or.inl ⟨x,hx,y,hy,hlx,hly,by rw [mval x hx,mval y hy];exact hxy⟩⟩
  ·push Not at hsplit
   rcases yx (c i1 ⟨xl,Submodule.subset_span hxl⟩) with h0| h1
   ·
    obtain ⟨mu,msum,-,mval⟩:=yB S (c i1)
    obtain ⟨o,ho,hoc⟩:=x6 S (c i1) (bas i1) (by rw [hcb];simp)
    refine ⟨mu,msum,Or.inr ⟨fun x hx hlx=> ?_,o,ho,by rw [mval o ho];exact hoc⟩⟩
    rw [mval x hx,hsplit i1 x hx xl hxl hlx hxl1,h0]
   ·
    obtain ⟨mu,msum,-,mval⟩:=yB S (c i0+c i1)
    obtain ⟨o,ho,hoc⟩:=x6 S (c i0+c i1) (bas i0)
     (by rw [AddMonoidHom.add_apply,hcb,hcb,if_pos rfl,if_neg (Ne.symm hi01)];simp)
    refine ⟨mu,msum,Or.inr ⟨fun x hx hlx=> ?_,o,ho,by rw [mval o ho];exact hoc⟩⟩
    rw [mval x hx,AddMonoidHom.add_apply,hsplit i1 x hx xl hxl hlx hxl1,h1]
    have hl:=hlx
    rw [lval x hx] at hl
    rw [hl]
    decide
theorem wg (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:32≤S.card):
  (∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ))∨
   ∃u:ℝ,0<u∧(∀x∈S,∃k:ℤ,0<k∧x=k*u)∧
    ∃x∈S,∃k:ℤ,Odd k∧x=k*u:=by
 rcases vq S hS (Finset.card_pos.1 (by omega)) with hcyc|
   ⟨lam,lsum,l2,⟨o,ho,hlo⟩,mu,msum,hmu⟩
 ·exact Or.inr hcyc
 left
 by_cases h14:14≤(S.filter (fun x=>lam x=0)).card
 ·exact xs lsum hS h14 o ho hlo
 have hOc:19≤(S.filter (fun x=>lam x=1)).card:=by
  have:=xo S lam
  omega
 rcases hmu with ⟨x,hx,y,hy,hlx,hly,hxy⟩| ⟨hmu0,o',ho',hmo'⟩
 ·exact wM lsum l2 msum hS _ (Finset.filter_subset _ _)
   (fun z hz=>(Finset.mem_filter.1 hz).2) (by omega) x y (Finset.mem_filter.2 ⟨hx,hlx⟩)
   (Finset.mem_filter.2 ⟨hy,hly⟩) hxy
 ·have hsub:S.filter (fun x=>lam x=1)⊆S.filter (fun x=>mu x=0):=fun z hz=>
   Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
    hmu0 z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2⟩
  exact xs msum hS ((by omega:14≤19).trans (hOc.trans
   (Finset.card_le_card hsub))) o' ho' hmo'
end Erdos963Le127
namespace Erdos963Le127
def qS (F:Finset ℤ) (e:ℤ→ℤ):Prop:=
 (∀x∈F,e x= -1∨e x=0∨e x=1)∧(∃x∈F,e x≠0)∧ ∑x∈F,e x*x=0
def Indep (F:Finset ℤ):Prop:= ∀e,¬qS F e
lemma Indep.mono {F G:Finset ℤ} (h:F⊆G) (hG:Indep G):Indep F:=by
 classical
 intro e he
 apply hG (fun x=>if x∈F then e x else 0)
 obtain ⟨h1,⟨x,hx,hx0⟩,h3⟩:=he
 refine ⟨fun y _=> ?_,⟨x,h hx,by simp [hx,hx0]⟩, ?_⟩
 ·by_cases hy:y∈F
  ·simp [hy,h1 y hy]
  ·simp [hy]
 ·have: ∑x∈G,(if x∈F then e x else 0)*x= ∑x∈F,e x*x:=by
   simp only [ite_mul,zero_mul]
   rw [Finset.sum_ite_mem,Finset.inter_eq_right.2 h]
  rw [this,h3]
lemma xr {F:Finset ℤ} {e:ℤ→ℤ} (h1: ∀x∈F,e x= -1∨e x=0∨e x=1):
  |∑x∈F,e x| ≤F.card:=by
 calc|∑x∈F,e x| ≤ ∑x∈F,|e x| :=Finset.abs_sum_le_sum_abs _ _
  _≤ ∑x∈F,(1:ℤ):=Finset.sum_le_sum fun x hx=>by
    rcases h1 x hx with h| h| h<;>simp [h]
  _=F.card:=by simp
lemma sum_mul_sub (F:Finset ℤ) (e:ℤ→ℤ) (c:ℤ):
  ∑x∈F,e x*(x-c)= ∑x∈F,e x*x-(∑x∈F,e x)*c:=by
 rw [Finset.sum_mul,←Finset.sum_sub_distrib]
 exact Finset.sum_congr rfl fun x _=>by ring
lemma yH {F:Finset ℤ} {e:ℤ→ℤ} {r:ℤ} (hr:r=1∨r=5)
  (hF: ∀x∈F,x%8=r) (hc:F.card≤7) (he:qS F e): ∑x∈F,e x=0:=by
 obtain ⟨h1,-,h3⟩:=he
 have hdvd:(8:ℤ)∣ ∑x∈F,e x*(x-r):=
  Finset.dvd_sum fun x hx=>Dvd.dvd.mul_left (by have:=hF x hx;omega) _
 rw [sum_mul_sub,h3] at hdvd
 have hc':(F.card:ℤ)≤7:=by exact_mod_cast hc
 have hb:=abs_le.1 ((xr h1).trans hc')
 rcases hr with rfl| rfl<;>omega
lemma yt (M:ℕ): ¬(2:ℤ)^(M+1)∣2^M:=by
 intro h
 have hpos:(0:ℤ)<2^M:=by positivity
 have:=Int.le_of_dvd hpos h
 rw [pow_succ] at this
 linarith
def Split (M:ℕ) (A B:Finset ℤ):Prop:=
 (∀x∈A,∀y∈A,(2:ℤ)^(M+1)∣x-y)∧(∀x∈B,∀y∈B,(2:ℤ)^(M+1)∣x-y)∧
  ∀x∈A,∀y∈B,(2:ℤ)^(M+1)∣y-x-2^M
lemma Split.symm {M:ℕ} {A B:Finset ℤ} (h:Split M A B):Split M B A:=by
 obtain ⟨h1,h2,h3⟩:=h
 refine ⟨h2,h1,fun x hx y hy=> ?_⟩
 have h:=h3 y hy x hx
 have e:y-x-2^M= -(x-y-2^M)-2^(M+1):=by ring
 rw [e]
 exact dvd_sub (dvd_neg.2 h) dvd_rfl
lemma zY {M:ℕ} {b:ℤ} (h: ¬(2:ℤ)^(M+1)∣2^M*b):Odd b:=by
 rcases Int.even_or_odd b with ⟨k,hk⟩| hb
 ·exfalso
  apply h
  rw [hk,pow_succ]
  exact ⟨k,by ring⟩
 ·exact hb
lemma yI {M:ℕ} {b:ℤ} (hb:Odd b):(2:ℤ)^(M+1)∣2^M*b-2^M:=by
 obtain ⟨k,rfl⟩:=hb
 rw [pow_succ]
 exact ⟨k,by ring⟩
lemma xR (C:Finset ℤ) (x0 y0:ℤ) (hx0:x0∈C) (hy0:y0∈C) (hne:x0≠y0):
  ∃M:ℕ,∃A B:Finset ℤ,A∪B=C∧Disjoint A B∧x0∈A∧B.Nonempty∧
   Split M A B:=by
 classical
 have hex: ∃M:ℕ,∃x∈C,¬(2:ℤ)^(M+1)∣x-x0:=by
  refine ⟨(y0-x0).natAbs,y0,hy0,fun h=> ?_⟩
  have hne':y0-x0≠0:=sub_ne_zero.2 (Ne.symm hne)
  have h1:=Int.le_of_dvd (abs_pos.2 hne') ((dvd_abs _ _).2 h)
  have h2:(y0-x0).natAbs+1<2^((y0-x0).natAbs+1):=Nat.lt_two_pow_self
  have h3:((y0-x0).natAbs:ℤ)+1<2^((y0-x0).natAbs+1):=by exact_mod_cast h2
  rw [Int.abs_eq_natAbs] at h1
  linarith
 let M:=Nat.find hex
 have hM: ∃x∈C,¬(2:ℤ)^(M+1)∣x-x0:=Nat.find_spec hex
 have hall: ∀x∈C,(2:ℤ)^M∣x-x0:=by
  intro x hx
  rcases Nat.eq_zero_or_pos M with h0| hpos
  ·rw [h0,pow_zero]
   exact one_dvd _
  ·have hlt:M-1<M:=Nat.sub_lt hpos one_pos
   have:=Nat.find_min hex hlt
   push Not at this
   have h':=this x hx
   rwa [Nat.sub_add_cancel hpos] at h'
 refine ⟨M,C.filter (fun x=>(2:ℤ)^(M+1)∣x-x0),
  C.filter (fun x=> ¬(2:ℤ)^(M+1)∣x-x0),Finset.filter_union_filter_not_eq _ _,
  Finset.disjoint_filter_filter_not _ _ _,Finset.mem_filter.2 ⟨hx0,by simp⟩, ?_, ?_⟩
 ·obtain ⟨x,hx,hxd⟩:=hM
  exact ⟨x,Finset.mem_filter.2 ⟨hx,hxd⟩⟩
 ·refine ⟨fun x hx y hy=> ?_,fun x hx y hy=> ?_,fun x hx y hy=> ?_⟩
  ·rw [Finset.mem_filter] at hx hy
   have:=dvd_sub hx.2 hy.2
   rwa [sub_sub_sub_cancel_right] at this
  ·rw [Finset.mem_filter] at hx hy
   obtain ⟨a,ha⟩:=hall x hx.1
   obtain ⟨b,hb⟩:=hall y hy.1
   have hao:Odd a:=zY (by rw [←ha];exact hx.2)
   have hbo:Odd b:=zY (by rw [←hb];exact hy.2)
   have e:x-y=(2^M*a-2^M)-(2^M*b-2^M):=by linarith
   rw [e]
   exact dvd_sub (yI hao) (yI hbo)
  ·rw [Finset.mem_filter] at hx hy
   obtain ⟨b,hb⟩:=hall y hy.1
   have hbo:Odd b:=zY (by rw [←hb];exact hy.2)
   have e:y-x-2^M=(2^M*b-2^M)-(x-x0):=by linarith
   rw [e]
   exact dvd_sub (yI hbo) hx.2
lemma yD {F:Finset ℤ} {a b:ℤ} {M:ℕ} {r:ℤ} (hr:r=1∨r=5)
  (hmod: ∀x∈insert b F,x%8=r) (hcard:(insert b F).card≤7)
  (hF: ∀x∈F,(2:ℤ)^(M+1)∣x-a) (hb:(2:ℤ)^(M+1)∣b-a-2^M)
  (hbF:b∉F) (hind:Indep F):Indep (insert b F):=by
 intro e he
 have hs:=yH hr hmod hcard he
 obtain ⟨h1,⟨x,hx,hx0⟩,h3⟩:=he
 have h4: ∑x∈insert b F,e x*(x-a)=0:=by
  rw [sum_mul_sub,h3,hs]
  ring
 rw [Finset.sum_insert hbF] at h4 h3
 have hdF:(2:ℤ)^(M+1)∣ ∑x∈F,e x*(x-a):=
  Finset.dvd_sum fun x hx=>Dvd.dvd.mul_left (hF x hx) _
 have hd:(2:ℤ)^(M+1)∣e b*(b-a):=by
  have:e b*(b-a)= - ∑x∈F,e x*(x-a):=by linarith
  rw [this]
  exact hdF.neg_right
 have hba: ¬(2:ℤ)^(M+1)∣b-a:=fun h=>by
  apply yt M
  have:=dvd_sub h hb
  rwa [show b-a-(b-a-2^M)=(2:ℤ)^M by ring] at this
 have heb:e b=0:=by
  rcases h1 b (Finset.mem_insert_self b F) with h| h| h
  ·exfalso
   rw [h,neg_one_mul] at hd
   exact hba (dvd_neg.1 hd)
  ·exact h
  ·exfalso
   rw [h,one_mul] at hd
   exact hba hd
 apply hind e
 refine ⟨fun y hy=>h1 y (Finset.mem_insert_of_mem hy), ?_, ?_⟩
 ·rcases Finset.mem_insert.1 hx with rfl| hx'
  ·exact absurd heb hx0
  ·exact ⟨x,hx',hx0⟩
 ·rw [heb,zero_mul,zero_add] at h3
  exact h3
lemma card_four {a b c d:ℤ} (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c)
  (hbd:b≠d) (hcd:c≠d):({a,b,c,d}:Finset ℤ).card=4:=by
 rw [Finset.card_insert_of_notMem (by simp [hab,hac,had]),
  Finset.card_insert_of_notMem (by simp [hbc,hbd]),Finset.card_pair hcd]
lemma yJ {a b c:ℤ} (hab:a≠b) (hac:a≠c) (hbc:b≠c):
  ({a,b,c}:Finset ℤ).card=3:=by
 rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
lemma v8 {a b c r:ℤ} (hr:r=1∨r=5) (ha:a%8=r) (hb:b%8=r)
  (hc:c%8=r) (hab:a≠b) (hac:a≠c) (hbc:b≠c):Indep {a,b,c}:=by
 intro e he
 have hmod: ∀x∈({a,b,c}:Finset ℤ),x%8=r:=by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl| rfl| rfl<;>assumption
 have hs:=yH hr hmod (by rw [yJ hab hac hbc];norm_num) he
 obtain ⟨h1,⟨x,hx,hx0⟩,h3⟩:=he
 have hnz:e a≠0∨e b≠0∨e c≠0:=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl| rfl| rfl
  ·exact Or.inl hx0
  ·exact Or.inr (Or.inl hx0)
  ·exact Or.inr (Or.inr hx0)
 rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),
  Finset.sum_singleton] at hs h3
 have ea:=h1 a (by simp)
 have eb:=h1 b (by simp)
 have ec:=h1 c (by simp)
 rcases ea with ea| ea| ea<;>rcases eb with eb| eb| eb<;>rcases ec with ec| ec| ec<;>
  simp only [ea,eb,ec] at hs h3 hnz<;>omega
lemma wh {w x y z r:ℤ} (hr:r=1∨r=5) (hw:w%8=r) (hx:x%8=r)
  (hy:y%8=r) (hz:z%8=r) (h1:w<x) (h2:x<y) (h3:y<z)
  (hq:w+z≠x+y):Indep {w,x,y,z}:=by
 intro e he
 have hmod: ∀v∈({w,x,y,z}:Finset ℤ),v%8=r:=by
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl| rfl| rfl| rfl<;>assumption
 have hs:=yH hr hmod
  (by rw [card_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];norm_num)
  he
 obtain ⟨hv1,⟨v,hv,hv0⟩,hv3⟩:=he
 have hnz:e w≠0∨e x≠0∨e y≠0∨e z≠0:=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl| rfl| rfl| rfl
  ·exact Or.inl hv0
  ·exact Or.inr (Or.inl hv0)
  ·exact Or.inr (Or.inr (Or.inl hv0))
  ·exact Or.inr (Or.inr (Or.inr hv0))
 rw [Finset.sum_insert (by simp;omega),Finset.sum_insert (by simp;omega),
  Finset.sum_insert (by simp;omega),Finset.sum_singleton] at hs hv3
 have ew:=hv1 w (by simp)
 have ex:=hv1 x (by simp)
 have ey:=hv1 y (by simp)
 have ez:=hv1 z (by simp)
 rcases ew with ew| ew| ew<;>rcases ex with ex| ex| ex<;>rcases ey with ey| ey| ey<;>
  rcases ez with ez| ez| ez<;>simp only [ew,ex,ey,ez] at hs hv3 hnz<;>omega
lemma yY {T:Finset ℤ} {r:ℤ} (hr:r=1∨r=5) (hT: ∀x∈T,x%8=r)
  (h5:5≤T.card): ∃G⊆T,G.card=4∧Indep G:=by
 obtain ⟨T5,hT5,hc5⟩:=Finset.exists_subset_card_eq h5
 set s:=T5.orderEmbOfFin hc5 with hs
 have hm: ∀i,s i∈T:=fun i=>hT5 (T5.orderEmbOfFin_mem hc5 i)
 have h01:s 0<s 1:=s.strictMono (by decide)
 have h12:s 1<s 2:=s.strictMono (by decide)
 have h23:s 2<s 3:=s.strictMono (by decide)
 have h34:s 3<s 4:=s.strictMono (by decide)
 by_cases hq:s 0+s 3=s 1+s 2
 ·refine ⟨{s 0,s 1,s 2,s 4}, ?_,card_four (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega),wh hr (hT _ (hm 0)) (hT _ (hm 1)) (hT _ (hm 2))
   (hT _ (hm 4)) h01 h12 (by omega) (by omega)⟩
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl| rfl| rfl| rfl<;>exact hm _
 ·refine ⟨{s 0,s 1,s 2,s 3}, ?_,card_four (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega),wh hr (hT _ (hm 0)) (hT _ (hm 1)) (hT _ (hm 2))
   (hT _ (hm 3)) h01 h12 h23 hq⟩
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl| rfl| rfl| rfl<;>exact hm _
lemma yw {D:Finset ℤ} {q r r':ℤ} (hrr:(r=1∧r'=5)∨(r=5∧r'=1))
  (hD: ∀x∈D,x%8=r) (hq:q%8=r') (hcard:D.card≤5) (hind:Indep D)
  (hdep: ¬Indep (insert q D)):
  ∃d:ℤ→ℤ,(∀x∈D,d x= -1∨d x=0∨d x=1)∧q= ∑x∈D,d x*x∧
   (∑x∈D,d x=5∨ ∑x∈D,d x= -3):=by
 have hqD:q∉D:=fun h=>by
  have:=hD q h
  omega
 unfold Indep at hdep
 push Not at hdep
 obtain ⟨e,h1,⟨x,hx,hx0⟩,h3⟩:=hdep
 rw [Finset.sum_insert hqD] at h3
 have heq:e q≠0:=by
  intro h0
  apply hind e
  refine ⟨fun y hy=>h1 y (Finset.mem_insert_of_mem hy), ?_, ?_⟩
  ·rcases Finset.mem_insert.1 hx with rfl| hx'
   ·exact absurd h0 hx0
   ·exact ⟨x,hx',hx0⟩
  ·rw [h0,zero_mul,zero_add] at h3
   exact h3
 have he1: ∀y∈D,e y= -1∨e y=0∨e y=1:=
  fun y hy=>h1 y (Finset.mem_insert_of_mem hy)
 have hdvd:(8:ℤ)∣ ∑y∈D,e y*(y-r):=
  Finset.dvd_sum fun y hy=>Dvd.dvd.mul_left (by have:=hD y hy;omega) _
 rw [sum_mul_sub] at hdvd
 have hc':(D.card:ℤ)≤5:=by exact_mod_cast hcard
 have hb:=abs_le.1 ((xr he1).trans hc')
 refine ⟨fun y=> -(e q)*e y,fun y hy=> ?_, ?_, ?_⟩
 ·rcases h1 q (Finset.mem_insert_self q D) with h| h| h
  ·rcases he1 y hy with h'| h'| h'<;>simp [h,h']
  ·exact absurd h heq
  ·rcases he1 y hy with h'| h'| h'<;>simp [h,h']
 ·have hsum: ∑y∈D,-(e q)*e y*y= -(e q)* ∑y∈D,e y*y:=by
   rw [Finset.mul_sum]
   exact Finset.sum_congr rfl fun y _=>by ring
  rw [hsum]
  rcases h1 q (Finset.mem_insert_self q D) with h| h| h
  ·rw [h] at h3⊢
   linarith
  ·exact absurd h heq
  ·rw [h] at h3⊢
   linarith
 ·have hsum: ∑y∈D,-(e q)*e y= -(e q)* ∑y∈D,e y:=by
   rw [Finset.mul_sum]
  rw [hsum]
  rcases h1 q (Finset.mem_insert_self q D) with h| h| h
  ·rw [h] at h3⊢
   rcases hrr with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩<;>omega
  ·exact absurd h heq
  ·rw [h] at h3⊢
   rcases hrr with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩<;>omega
lemma yq {F:Finset ℤ} {d:ℤ→ℤ} (hc:F.card=5)
  (h1: ∀x∈F,d x= -1∨d x=0∨d x=1) (hs: ∑x∈F,d x=5):
  ∑x∈F,d x*x= ∑x∈F,x:=by
 have hle: ∀x∈F,0≤1-d x:=fun x hx=>by rcases h1 x hx with h| h| h<;>omega
 have hz: ∑x∈F,(1-d x)=0:=by
  rw [Finset.sum_sub_distrib,hs]
  simp [hc]
 have hall:=(Finset.sum_eq_zero_iff_of_nonneg hle).1 hz
 exact Finset.sum_congr rfl fun x hx=>by
  have:=hall x hx
  rw [show d x=1 by omega,one_mul]
lemma zW {M:ℕ} {x:ℤ} (h:(2:ℤ)^(M+1)∣x):(2:ℤ)^M∣x:=
 (pow_dvd_pow 2 (Nat.le_succ M)).trans h
lemma xf {M:ℕ} {x:ℤ} (h:(2:ℤ)^(M+1)∣x-2^M):
  ¬(2:ℤ)^(M+1)∣x:=fun h'=>by
 apply yt M
 have:=dvd_sub h' h
 rwa [show x-(x-2^M)=(2:ℤ)^M by ring] at this
lemma w6 {A B:Finset ℤ} {M:ℕ} {r r' a q g1 g2 g3 g4 b1 b2:ℤ}
  (hrr:(r=1∧r'=5)∨(r=5∧r'=1))
  (hA8: ∀x∈A,x%8=r) (hB8: ∀x∈B,x%8=r) (hq8:q%8=r')
  (hsp:Split M A B) (hdisj:Disjoint A B) (ha:a∈A)
  (hGA:insert g4 ({g1,g2,g3}:Finset ℤ)⊆A)
  (h12:g1≠g2) (h13:g1≠g3) (h14:g1≠g4) (h23:g2≠g3) (h24:g2≠g4)
  (h34:g3≠g4) (hGi:Indep (insert g4 ({g1,g2,g3}:Finset ℤ)))
  (hb1:b1∈B) (hb2:b2∈B) (hb12:b1≠b2)
  (hdep: ∀b∈B,¬Indep (insert q (insert b (insert g4 ({g1,g2,g3}:Finset ℤ))))):
  (2:ℤ)^M∣q+3*a∧((2:ℤ)^(M+1)∣q+3*a→
   q+(g2+g3+g4)=0∨q+(g1+g3+g4)=0∨q+(g1+g2+g4)=0∨
    q+(g1+g2+g3)=0):=by
 set G:=insert g4 ({g1,g2,g3}:Finset ℤ) with hGdef
 have hr:r=1∨r=5:=by rcases hrr with ⟨h,-⟩| ⟨h,-⟩<;>simp [h]
 have hGc:G.card=4:=by
  rw [hGdef,Finset.card_insert_of_notMem (by simp [Ne.symm h14,Ne.symm h24,Ne.symm h34]),
   yJ h12 h13 h23]
 have hGsum: ∑x∈G,x=g4+(g1+(g2+g3)):=by
  rw [hGdef,Finset.sum_insert (by simp [Ne.symm h14,Ne.symm h24,Ne.symm h34]),
   Finset.sum_insert (by simp [h12,h13]),Finset.sum_pair h23]
 have key: ∀b∈B,∃d:ℤ→ℤ,(∀x∈insert b G,d x= -1∨d x=0∨d x=1)∧
   q= ∑x∈insert b G,d x*x∧
    (∑x∈insert b G,d x=5∨ ∑x∈insert b G,d x= -3):=by
  intro b hb
  have hbG:b∉G:=fun h=>Finset.disjoint_left.1 hdisj (hGA h) hb
  have hmod: ∀x∈insert b G,x%8=r:=by
   intro x hx
   rcases Finset.mem_insert.1 hx with rfl| hx'
   ·exact hB8 x hb
   ·exact hA8 x (hGA hx')
  have hind:Indep (insert b G):=
   yD hr hmod (by rw [Finset.card_insert_of_notMem hbG,hGc];norm_num)
    (fun x hx=>hsp.1 x (hGA hx) a ha) (hsp.2.2 a ha b hb) hbG hGi
  exact yw hrr hmod hq8 (by rw [Finset.card_insert_of_notMem hbG,hGc]) hind
   (hdep b hb)
 obtain ⟨b,hb,d,hd1,hdq,hds⟩: ∃b∈B,∃d:ℤ→ℤ,
   (∀x∈insert b G,d x= -1∨d x=0∨d x=1)∧q= ∑x∈insert b G,d x*x∧
    ∑x∈insert b G,d x= -3:=by
  obtain ⟨d1,h1a,h1b,h1c⟩:=key b1 hb1
  obtain ⟨d2,h2a,h2b,h2c⟩:=key b2 hb2
  rcases h1c with h5| h3
  ·rcases h2c with h5'| h3'
   ·exfalso
    have hb1G:b1∉G:=fun h=>Finset.disjoint_left.1 hdisj (hGA h) hb1
    have hb2G:b2∉G:=fun h=>Finset.disjoint_left.1 hdisj (hGA h) hb2
    have e1:=h1b.trans
     (yq (by rw [Finset.card_insert_of_notMem hb1G,hGc]) h1a h5)
    have e2:=h2b.trans
     (yq (by rw [Finset.card_insert_of_notMem hb2G,hGc]) h2a h5')
    rw [Finset.sum_insert hb1G] at e1
    rw [Finset.sum_insert hb2G] at e2
    exact hb12 (by linarith)
   ·exact ⟨b2,hb2,d2,h2a,h2b,h3'⟩
  ·exact ⟨b1,hb1,d1,h1a,h1b,h3⟩
 have hbG:b∉G:=fun h=>Finset.disjoint_left.1 hdisj (hGA h) hb
 have hqa:q+3*a= ∑x∈insert b G,d x*(x-a):=by
  rw [sum_mul_sub,hds,←hdq]
  ring
 have hGdvd:(2:ℤ)^(M+1)∣ ∑x∈G,d x*(x-a):=
  Finset.dvd_sum fun x hx=>Dvd.dvd.mul_left (hsp.1 x (hGA hx) a ha) _
 have hbsp:=hsp.2.2 a ha b hb
 refine ⟨?_,fun hdiv=> ?_⟩
 ·rw [hqa,Finset.sum_insert hbG]
  refine dvd_add (Dvd.dvd.mul_left ?_ _) (zW hGdvd)
  have:=dvd_add (zW hbsp) (dvd_refl ((2:ℤ)^M))
  rwa [sub_add_cancel] at this
 ·rw [hqa,Finset.sum_insert hbG] at hdiv
  have hdb:(2:ℤ)^(M+1)∣d b*(b-a):=by
   have:=dvd_sub hdiv hGdvd
   rwa [add_sub_cancel_right] at this
  have hnot:=xf hbsp
  have hb0:d b=0:=by
   rcases hd1 b (Finset.mem_insert_self b G) with h| h| h
   ·exfalso
    rw [h,neg_one_mul] at hdb
    exact hnot (dvd_neg.1 hdb)
   ·exact h
   ·exfalso
    rw [h,one_mul] at hdb
    exact hnot hdb
  rw [Finset.sum_insert hbG,hb0,zero_mul,zero_add] at hdq
  rw [Finset.sum_insert hbG,hb0,zero_add] at hds
  rw [hGdef,Finset.sum_insert (by simp [Ne.symm h14,Ne.symm h24,Ne.symm h34]),
   Finset.sum_insert (by simp [h12,h13]),Finset.sum_pair h23] at hdq hds
  have e1:=hd1 g1 (by simp [hGdef])
  have e2:=hd1 g2 (by simp [hGdef])
  have e3:=hd1 g3 (by simp [hGdef])
  have e4:=hd1 g4 (by simp [hGdef])
  rcases e1 with e1| e1| e1<;>rcases e2 with e2| e2| e2<;>
   rcases e3 with e3| e3| e3<;>rcases e4 with e4| e4| e4<;>
   simp only [e1,e2,e3,e4] at hdq hds<;>omega
lemma wH {c1 c2 c3 d1 d2 d3:ℤ} (h12:c1≠c2) (h13:c1≠c3) (h23:c2≠c3)
  (k12:d1≠d2) (k13:d1≠d3) (k23:d2≠d3)
  (n11:c1≠d1) (n12:c1≠d2) (n13:c1≠d3) (n21:c2≠d1) (n22:c2≠d2)
  (n23:c2≠d3) (n31:c3≠d1) (n32:c3≠d2) (n33:c3≠d3)
  (e1:c2+c3=d1+d2∨c2+c3=d1+d3∨c2+c3=d2+d3)
  (e2:c1+c3=d1+d2∨c1+c3=d1+d3∨c1+c3=d2+d3)
  (e3:c1+c2=d1+d2∨c1+c2=d1+d3∨c1+c2=d2+d3):False:=by
 omega
lemma yX {c1 c2 c3 c4 s:ℤ} (h23:c2≠c3) (h24:c2≠c4) (h34:c3≠c4)
  (e1:s=c1+c2∨s=c1+c3∨s=c2+c3)
  (e2:s=c1+c2∨s=c1+c4∨s=c2+c4)
  (e3:s=c1+c3∨s=c1+c4∨s=c3+c4)
  (e4:s=c2+c3∨s=c2+c4∨s=c3+c4):
  (c1+c2=s∧c3+c4=s)∨(c1+c3=s∧c2+c4=s)∨(c1+c4=s∧c2+c3=s):=by
 omega
lemma wm {c1 c2 c3 c4 s t:ℤ} (hst:s≠t)
  (hs:(c1+c2=s∧c3+c4=s)∨(c1+c3=s∧c2+c4=s)∨(c1+c4=s∧c2+c3=s))
  (ht:(c1+c2=t∧c3+c4=t)∨(c1+c3=t∧c2+c4=t)∨(c1+c4=t∧c2+c3=t)):
  False:=by
 omega
lemma wj {M:ℕ} {v a p p' x:ℤ} (hv:(2:ℤ)^(M+1)∣v-3*a)
  (hp:(2:ℤ)^(M+1)∣p-a) (hp':(2:ℤ)^(M+1)∣p'-a)
  (hx:(2:ℤ)^(M+1)∣x-a-2^M):v≠p+p'+x:=by
 intro h
 apply yt M
 have h1:=dvd_add (dvd_add hp hp') hx
 have h2:=dvd_sub hv h1
 rw [h,show p+p'+x-3*a-(p-a+(p'-a)+(x-a-2^M))=(2:ℤ)^M by ring]
  at h2
 exact h2
lemma vx {M:ℕ} {v a x1 x2 x3:ℤ} (hv:(2:ℤ)^(M+1)∣v-3*a)
  (h1:(2:ℤ)^(M+1)∣x1-a-2^M) (h2:(2:ℤ)^(M+1)∣x2-a-2^M)
  (h3:(2:ℤ)^(M+1)∣x3-a-2^M):v≠x1+x2+x3:=by
 intro h
 apply yt M
 have h4:=dvd_add (dvd_add h1 h2) h3
 have h5:=dvd_sub hv h4
 have h6:(2:ℤ)^(M+1)∣2*2^M:=⟨1,by rw [pow_succ];ring⟩
 have h7:=dvd_sub h5 h6
 rw [h,show x1+x2+x3-3*a-(x1-a-2^M+(x2-a-2^M)+(x3-a-2^M))-
  2*2^M=(2:ℤ)^M by ring] at h7
 exact h7
lemma zJ {s:Finset ℤ} (h:2≤ s.card):
  ∃a b,a∈s∧b∈s∧a≠b:=by
 obtain ⟨t,hts,htc⟩:=Finset.exists_subset_card_eq h
 set f:=t.orderEmbOfFin htc
 have hm: ∀i,f i∈s:=fun i=>hts (t.orderEmbOfFin_mem htc i)
 exact ⟨f 0,f 1,hm 0,hm 1,(f.strictMono (by decide:(0:Fin 2)<1)).ne⟩
lemma y9 {s:Finset ℤ} (h:3≤ s.card):
  ∃a b c,a∈s∧b∈s∧c∈s∧a≠b∧a≠c∧b≠c:=by
 obtain ⟨t,hts,htc⟩:=Finset.exists_subset_card_eq h
 set f:=t.orderEmbOfFin htc
 have hm: ∀i,f i∈s:=fun i=>hts (t.orderEmbOfFin_mem htc i)
 have h01:f 0<f 1:=f.strictMono (by decide)
 have h12:f 1<f 2:=f.strictMono (by decide)
 exact ⟨f 0,f 1,f 2,hm 0,hm 1,hm 2,h01.ne,(h01.trans h12).ne,h12.ne⟩
lemma yF {s:Finset ℤ} (h:4≤ s.card):
  ∃a b c d,a∈s∧b∈s∧c∈s∧d∈s∧a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧
   c≠d:=by
 obtain ⟨t,hts,htc⟩:=Finset.exists_subset_card_eq h
 set f:=t.orderEmbOfFin htc
 have hm: ∀i,f i∈s:=fun i=>hts (t.orderEmbOfFin_mem htc i)
 have h01:f 0<f 1:=f.strictMono (by decide)
 have h12:f 1<f 2:=f.strictMono (by decide)
 have h23:f 2<f 3:=f.strictMono (by decide)
 exact ⟨f 0,f 1,f 2,f 3,hm 0,hm 1,hm 2,hm 3,by omega,by omega,by omega,by omega,
  by omega,by omega⟩
def vk (X:Finset ℤ) (v:ℤ):Prop:=
 ∀g1 g2 g3 g4:ℤ,g1≠g2→ g1≠g3→ g1≠g4→ g2≠g3→ g2≠g4→ g3≠g4→
  insert g4 ({g1,g2,g3}:Finset ℤ)⊆X→Indep (insert g4 ({g1,g2,g3}:Finset ℤ))→
   v=g2+g3+g4∨v=g1+g3+g4∨v=g1+g2+g4∨v=g1+g2+g3
lemma zV {X:Finset ℤ} {g1 g2 g3 g4:ℤ} (h1:g1∈X) (h2:g2∈X)
  (h3:g3∈X) (h4:g4∈X):insert g4 ({g1,g2,g3}:Finset ℤ)⊆X:=by
 intro y hy
 simp only [Finset.mem_insert,Finset.mem_singleton] at hy
 rcases hy with rfl| rfl| rfl| rfl<;>assumption
lemma yn {X Y:Finset ℤ} {M:ℕ} {r a p1 p2 p3 x:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈X∪Y,y%8=r) (hsp:Split M X Y) (hdisj:Disjoint X Y) (ha:a∈X)
  (hp1:p1∈X) (hp2:p2∈X) (hp3:p3∈X) (hx:x∈Y) (h12:p1≠p2) (h13:p1≠p3)
  (h23:p2≠p3):Indep (insert x ({p1,p2,p3}:Finset ℤ)):=by
 have hxP:x∉({p1,p2,p3}:Finset ℤ):=by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl| rfl| rfl)<;>exact Finset.disjoint_left.1 hdisj ‹_› hx
 have hmod: ∀y∈insert x ({p1,p2,p3}:Finset ℤ),y%8=r:=fun y hy=>
  h8 y (Finset.mem_union.2 (by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hy
   rcases hy with rfl| rfl| rfl| rfl
   ·exact Or.inr hx
   ·exact Or.inl hp1
   ·exact Or.inl hp2
   ·exact Or.inl hp3))
 refine yD hr hmod ?_ ?_ (hsp.2.2 a ha x hx) hxP
  (v8 hr (h8 _ (Finset.mem_union_left _ hp1)) (h8 _ (Finset.mem_union_left _ hp2))
   (h8 _ (Finset.mem_union_left _ hp3)) h12 h13 h23)
 ·rw [Finset.card_insert_of_notMem hxP,yJ h12 h13 h23]
  norm_num
 ·intro y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl| rfl| rfl
  ·exact hsp.1 _ hp1 a ha
  ·exact hsp.1 _ hp2 a ha
  ·exact hsp.1 _ hp3 a ha
lemma qt {X Y:Finset ℤ} {M:ℕ} {r a v:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈X∪Y,y%8=r) (hsp:Split M X Y) (hdisj:Disjoint X Y) (ha:a∈X)
  (hXc:X.card≤4) (hYc:Y.card≤4) (hc:6≤X.card+Y.card) (hv:vk (X∪Y) v)
  (hE:(2:ℤ)^(M+1)∣v-3*a):False:=by
 have hX: ∀y∈X,(2:ℤ)^(M+1)∣y-a:=fun y hy=>hsp.1 y hy a ha
 have hY: ∀y∈Y,(2:ℤ)^(M+1)∣y-a-2^M:=fun y hy=>hsp.2.2 a ha y hy
 have hne: ∀x∈X,∀y∈Y,x≠y:=fun x hx y hy h=>by
  rw [h] at hx
  exact Finset.disjoint_left.1 hdisj hx hy
 have instX: ∀p1 p2 p3 x,p1∈X→p2∈X→p3∈X→x∈Y→p1≠p2→p1≠p3→
   p2≠p3→v=p1+p2+p3:=by
  intro p1 p2 p3 x h1 h2 h3 hx h12 h13 h23
  have hi:=yn hr h8 hsp hdisj ha h1 h2 h3 hx h12 h13 h23
  have:=hv p1 p2 p3 x h12 h13 (hne _ h1 _ hx) h23 (hne _ h2 _ hx) (hne _ h3 _ hx)
   (zV (Finset.mem_union_left _ h1) (Finset.mem_union_left _ h2)
    (Finset.mem_union_left _ h3) (Finset.mem_union_right _ hx)) hi
  have e1:=wj hE (hX _ h2) (hX _ h3) (hY _ hx)
  have e2:=wj hE (hX _ h1) (hX _ h3) (hY _ hx)
  have e3:=wj hE (hX _ h1) (hX _ h2) (hY _ hx)
  omega
 have hsp':=hsp.symm
 have h8': ∀y∈Y∪X,y%8=r:=fun y hy=>h8 y (by rwa [Finset.union_comm])
 have instY: ∀p1 p2 p3 x,p1∈Y→p2∈Y→p3∈Y→x∈X→p1≠p2→p1≠p3→
   p2≠p3→v-x=p2+p3∨v-x=p1+p3∨v-x=p1+p2:=by
  intro p1 p2 p3 x h1 h2 h3 hx h12 h13 h23
  have hi:=yn hr h8' hsp' hdisj.symm h1 h1 h2 h3 hx h12 h13 h23
  have:=hv p1 p2 p3 x h12 h13 (hne _ hx _ h1).symm h23 (hne _ hx _ h2).symm
   (hne _ hx _ h3).symm
   (zV (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)
    (Finset.mem_union_right _ h3) (Finset.mem_union_left _ hx)) hi
  have e:=vx hE (hY _ h1) (hY _ h2) (hY _ h3)
  omega
 by_cases h4:4≤X.card
 ·obtain ⟨c1,c2,c3,c4,h1,h2,h3,h4',h12,h13,h14,h23,h24,h34⟩:=yF h4
  obtain ⟨x,hx⟩:Y.Nonempty:=Finset.card_pos.1 (by omega)
  have e1:=instX c1 c2 c3 x h1 h2 h3 hx h12 h13 h23
  have e2:=instX c1 c2 c4 x h1 h2 h4' hx h12 h14 h24
  omega
 by_cases h3:3≤X.card
 ·obtain ⟨c1,c2,c3,h1,h2,h3',h12,h13,h23⟩:=y9 h3
  obtain ⟨d1,d2,d3,k1,k2,k3,k12,k13,k23⟩:=y9 (by omega:3≤Y.card)
  have ev:=instX c1 c2 c3 d1 h1 h2 h3' k1 h12 h13 h23
  have f1:=instY d1 d2 d3 c1 k1 k2 k3 h1 k12 k13 k23
  have f2:=instY d1 d2 d3 c2 k1 k2 k3 h2 k12 k13 k23
  have f3:=instY d1 d2 d3 c3 k1 k2 k3 h3' k12 k13 k23
  exact wH h12 h13 h23 k12 k13 k23 (hne _ h1 _ k1) (hne _ h1 _ k2) (hne _ h1 _ k3)
   (hne _ h2 _ k1) (hne _ h2 _ k2) (hne _ h2 _ k3) (hne _ h3' _ k1) (hne _ h3' _ k2)
   (hne _ h3' _ k3) (by omega) (by omega) (by omega)
 ·obtain ⟨y1,y2,j1,j2,j12⟩:=zJ (by omega:2≤X.card)
  obtain ⟨c1,c2,c3,c4,h1,h2,h3',h4',h12,h13,h14,h23,h24,h34⟩:=
   yF (by omega:4≤Y.card)
  have m1:=yX (c1:=c1) (s:=v-y1) h23 h24 h34
   (by have:=instY c1 c2 c3 y1 h1 h2 h3' j1 h12 h13 h23;omega)
   (by have:=instY c1 c2 c4 y1 h1 h2 h4' j1 h12 h14 h24;omega)
   (by have:=instY c1 c3 c4 y1 h1 h3' h4' j1 h13 h14 h34;omega)
   (by have:=instY c2 c3 c4 y1 h2 h3' h4' j1 h23 h24 h34;omega)
  have m2:=yX (c1:=c1) (s:=v-y2) h23 h24 h34
   (by have:=instY c1 c2 c3 y2 h1 h2 h3' j2 h12 h13 h23;omega)
   (by have:=instY c1 c2 c4 y2 h1 h2 h4' j2 h12 h14 h24;omega)
   (by have:=instY c1 c3 c4 y2 h1 h3' h4' j2 h13 h14 h34;omega)
   (by have:=instY c2 c3 c4 y2 h2 h3' h4' j2 h23 h24 h34;omega)
  exact wm (by omega) m1 m2
lemma qh {A A1 A2:Finset ℤ} {M:ℕ} {r v a1:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈A,y%8=r) (hU:A1∪A2=A) (hdisj:Disjoint A1 A2) (ha1:a1∈A1)
  (hsp:Split M A1 A2) (h1c:A1.card≤4) (h2c:A2.card≤4) (hc:6≤A.card)
  (hv:vk A v):False:=by
 have hcard:A1.card+A2.card=A.card:=by
  rw [←hU,Finset.card_union_of_disjoint hdisj]
 have h8': ∀y∈A1∪A2,y%8=r:=by rw [hU];exact h8
 have hv':vk (A1∪A2) v:=by rw [hU];exact hv
 have hall: ∀y∈A1∪A2,(2:ℤ)^M∣y-a1:=by
  intro y hy
  rcases Finset.mem_union.1 hy with hy| hy
  ·exact zW (hsp.1 y hy a1 ha1)
  ·have:=dvd_add (zW (hsp.2.2 a1 ha1 y hy)) (dvd_refl ((2:ℤ)^M))
   rwa [sub_add_cancel] at this
 have hvM:(2:ℤ)^M∣v-3*a1:=by
  have key: ∃p1 p2 p3 x,p1∈A1∪A2∧p2∈A1∪A2∧p3∈A1∪A2∧x∈A1∪A2∧
    p1≠p2∧p1≠p3∧p1≠x∧p2≠p3∧p2≠x∧p3≠x∧
    Indep (insert x ({p1,p2,p3}:Finset ℤ)):=by
   have hne: ∀y∈A1,∀z∈A2,y≠z:=fun y hy z hz h=>by
    rw [h] at hy
    exact Finset.disjoint_left.1 hdisj hy hz
   by_cases h3:3≤A1.card
   ·obtain ⟨p1,p2,p3,k1,k2,k3,k12,k13,k23⟩:=y9 h3
    obtain ⟨x,hx⟩:A2.Nonempty:=Finset.card_pos.1 (by omega)
    exact ⟨p1,p2,p3,x,Finset.mem_union_left _ k1,Finset.mem_union_left _ k2,
     Finset.mem_union_left _ k3,Finset.mem_union_right _ hx,k12,k13,hne _ k1 _ hx,k23,
     hne _ k2 _ hx,hne _ k3 _ hx,
     yn hr h8' hsp hdisj ha1 k1 k2 k3 hx k12 k13 k23⟩
   ·obtain ⟨p1,p2,p3,k1,k2,k3,k12,k13,k23⟩:=
     y9 (by omega:3≤A2.card)
    have h8'': ∀y∈A2∪A1,y%8=r:=fun y hy=>h8' y (by rwa [Finset.union_comm])
    exact ⟨p1,p2,p3,a1,Finset.mem_union_right _ k1,Finset.mem_union_right _ k2,
     Finset.mem_union_right _ k3,Finset.mem_union_left _ ha1,k12,k13,
     (hne _ ha1 _ k1).symm,k23,(hne _ ha1 _ k2).symm,(hne _ ha1 _ k3).symm,
     yn hr h8'' hsp.symm hdisj.symm k1 k1 k2 k3 ha1 k12 k13 k23⟩
  obtain ⟨p1,p2,p3,x,k1,k2,k3,kx,k12,k13,k1x,k23,k2x,k3x,hi⟩:=key
  have:=hv' p1 p2 p3 x k12 k13 k1x k23 k2x k3x (zV k1 k2 k3 kx) hi
  have d1:=hall _ k1
  have d2:=hall _ k2
  have d3:=hall _ k3
  have dx:=hall _ kx
  rcases this with h| h| h| h<;>rw [h]
  ·have:=dvd_add (dvd_add d2 d3) dx
   rwa [show p2-a1+(p3-a1)+(x-a1)=p2+p3+x-3*a1 by ring] at this
  ·have:=dvd_add (dvd_add d1 d3) dx
   rwa [show p1-a1+(p3-a1)+(x-a1)=p1+p3+x-3*a1 by ring] at this
  ·have:=dvd_add (dvd_add d1 d2) dx
   rwa [show p1-a1+(p2-a1)+(x-a1)=p1+p2+x-3*a1 by ring] at this
  ·have:=dvd_add (dvd_add d1 d2) d3
   rwa [show p1-a1+(p2-a1)+(p3-a1)=p1+p2+p3-3*a1 by ring] at this
 by_cases hE:(2:ℤ)^(M+1)∣v-3*a1
 ·exact qt hr h8' hsp hdisj ha1 h1c h2c (by omega) hv' hE
 ·obtain ⟨a2,ha2⟩:A2.Nonempty:=Finset.card_pos.1 (by omega)
  obtain ⟨o,ho⟩:=hvM
  have hoo:Odd o:=zY (by rw [←ho];exact hE)
  have h1:(2:ℤ)^(M+1)∣v-3*a1-2^M:=by rw [ho];exact yI hoo
  have h2:=hsp.2.2 a1 ha1 a2 ha2
  have h3:(2:ℤ)^(M+1)∣2*2^M:=⟨1,by rw [pow_succ];ring⟩
  have hE':(2:ℤ)^(M+1)∣v-3*a2:=by
   have:=dvd_sub (dvd_sub h1 (Dvd.dvd.mul_left h2 3)) h3
   rwa [show v-3*a1-2^M-3*(a2-a1-2^M)-2*2^M=v-3*a2 by ring]
    at this
  have h8'': ∀y∈A2∪A1,y%8=r:=fun y hy=>h8' y (by rwa [Finset.union_comm])
  have hv'':vk (A2∪A1) v:=by rw [Finset.union_comm];exact hv'
  exact qt hr h8'' hsp.symm hdisj.symm ha2 h2c h1c (by omega) hv'' hE'
lemma yv {T:Finset ℤ} {r:ℤ} (hr:r=1∨r=5) (hT: ∀x∈T,x%8=r)
  (h5:5≤T.card): ∃g1 g2 g3 g4:ℤ,g1≠g2∧g1≠g3∧g1≠g4∧g2≠g3∧g2≠g4∧
   g3≠g4∧insert g4 ({g1,g2,g3}:Finset ℤ)⊆T∧
    Indep (insert g4 ({g1,g2,g3}:Finset ℤ)):=by
 obtain ⟨G,hGT,hGc,hGi⟩:=yY hr hT h5
 obtain ⟨g1,g2,g3,g4,h1,h2,h3,h4,h12,h13,h14,h23,h24,h34⟩:=
  yF (by omega:4≤G.card)
 have hsub:insert g4 ({g1,g2,g3}:Finset ℤ)⊆G:=zV h1 h2 h3 h4
 have heq:insert g4 ({g1,g2,g3}:Finset ℤ)=G:=Finset.eq_of_subset_of_card_le hsub (by
  rw [hGc,Finset.card_insert_of_notMem (by simp [Ne.symm h14,Ne.symm h24,Ne.symm h34]),
   yJ h12 h13 h23])
 exact ⟨g1,g2,g3,g4,h12,h13,h14,h23,h24,h34,heq▸hGT,heq▸hGi⟩
lemma xD (a b c d:ℤ):({a,b,c,d}:Finset ℤ).card≤4:=
 (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_three)
lemma xv {W X Y:Finset ℤ} {M:ℕ} {r:ℤ} (hr:r=1∨r=5)
  (h8: ∀y∈X∪Y,y%8=r) (hsp:Split M X Y) (hdisj:Disjoint X Y) (hYne:Y.Nonempty)
  (hW:X∪Y⊆W) (hno: ∀F⊆W,F.card=6→ ¬Indep F)
  (hodd8: ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D):X.card≤7:=by
 by_contra h
 push Not at h
 obtain ⟨D,hDX,hDc,hDi⟩:=hodd8 X ((Finset.subset_union_left).trans hW) (by omega)
 obtain ⟨b,hb⟩:=hYne
 obtain ⟨a,ha⟩:D.Nonempty:=Finset.card_pos.1 (by omega)
 have hbD:b∉D:=fun h=>Finset.disjoint_left.1 hdisj (hDX h) hb
 have hmod: ∀x∈insert b D,x%8=r:=by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl| hx'
  ·exact h8 x (Finset.mem_union_right _ hb)
  ·exact h8 x (Finset.mem_union_left _ (hDX hx'))
 have hi:=yD hr hmod (by rw [Finset.card_insert_of_notMem hbD,hDc];norm_num)
  (fun x hx=>hsp.1 x (hDX hx) a (hDX ha)) (hsp.2.2 a (hDX ha) b hb) hbD hDi
 refine hno (insert b D) (Finset.insert_subset (hW (Finset.mem_union_right _ hb))
  ((hDX.trans Finset.subset_union_left).trans hW)) ?_ hi
 rw [Finset.card_insert_of_notMem hbD,hDc]
lemma wF {W P Q:Finset ℤ} {r r':ℤ} (hrr:(r=1∧r'=5)∨(r=5∧r'=1))
  (hP: ∀x∈P,x%8=r) (hQ: ∀x∈Q,x%8=r') (hPW:P⊆W) (hQW:Q⊆W)
  (hno: ∀F⊆W,F.card=6→ ¬Indep F)
  (hodd8: ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D)
  (hP10:10≤P.card):P.card+Q.card≤18:=by
 classical
 have hr:r=1∨r=5:=by rcases hrr with ⟨h,-⟩| ⟨h,-⟩<;>simp [h]
 have hrr':(r'=1∧r=5)∨(r'=5∧r=1):=by
  rcases hrr with ⟨h1,h2⟩| ⟨h1,h2⟩
  ·exact Or.inr ⟨h2,h1⟩
  ·exact Or.inl ⟨h2,h1⟩
 have hPQ: ∀x∈P,x∉Q:=fun x hx hxQ=>by
  have:=hP x hx
  have:=hQ x hxQ
  rcases hrr with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩<;>omega
 have hdep5: ∀F⊆P,F.card=5→ ∀q∈Q,¬Indep (insert q F):=by
  intro F hF hFc q hq
  have hqF:q∉F:=fun h=>hPQ q (hF h) hq
  exact hno _ (Finset.insert_subset (hQW hq) (hF.trans hPW))
   (by rw [Finset.card_insert_of_notMem hqF,hFc])
 have hdep5': ∀F⊆Q,F.card=5→ ∀p∈P,¬Indep (insert p F):=by
  intro F hF hFc p hp
  have hpF:p∉F:=fun h=>hPQ p hp (hF h)
  exact hno _ (Finset.insert_subset (hPW hp) (hF.trans hQW))
   (by rw [Finset.card_insert_of_notMem hpF,hFc])
 obtain ⟨x0,y0,hx0,hy0,hxy⟩:=zJ (by omega:2≤P.card)
 obtain ⟨M,C1,C2,hU,hdisjC,hx0C,hC2ne,hspC⟩:=xR P x0 y0 hx0 hy0 hxy
 obtain ⟨A,B,hAB,hdisj,hsp,hBA,hAne,hBne⟩: ∃A B:Finset ℤ,A∪B=P∧
   Disjoint A B∧Split M A B∧B.card≤A.card∧A.Nonempty∧B.Nonempty:=by
  by_cases hle:C2.card≤C1.card
  ·exact ⟨C1,C2,hU,hdisjC,hspC,hle,⟨x0,hx0C⟩,hC2ne⟩
  ·exact ⟨C2,C1,by rw [Finset.union_comm];exact hU,hdisjC.symm,hspC.symm,by omega,
    hC2ne,⟨x0,hx0C⟩⟩
 have hcard:A.card+B.card=P.card:=by rw [←hAB,Finset.card_union_of_disjoint hdisj]
 have hAP:A⊆P:=hAB▸Finset.subset_union_left
 have hBP:B⊆P:=hAB▸Finset.subset_union_right
 have hA8: ∀x∈A,x%8=r:=fun x hx=>hP x (hAP hx)
 have hB8: ∀x∈B,x%8=r:=fun x hx=>hP x (hBP hx)
 have h8AB: ∀y∈A∪B,y%8=r:=by rw [hAB];exact hP
 have h8BA: ∀y∈B∪A,y%8=r:=by rw [Finset.union_comm,hAB];exact hP
 have hA7:A.card≤7:=xv hr h8AB hsp hdisj hBne (hAB▸hPW) hno hodd8
 have hB7:B.card≤7:=
  xv hr h8BA hsp.symm hdisj.symm hAne (by rw [Finset.union_comm,hAB];exact hPW)
   hno hodd8
 have hA5:5≤A.card:=by omega
 have hB3:3≤B.card:=by omega
 obtain ⟨a,ha⟩:=hAne
 obtain ⟨b1,b2,hb1,hb2,hb12⟩:=zJ (by omega:2≤B.card)
 obtain ⟨a1',a2',ha1',ha2',ha12'⟩:=zJ (by omega:2≤A.card)
 have hforms: ∀q∈Q,∀g1 g2 g3 g4:ℤ,g1≠g2→ g1≠g3→ g1≠g4→ g2≠g3→
   g2≠g4→ g3≠g4→insert g4 ({g1,g2,g3}:Finset ℤ)⊆A→
   Indep (insert g4 ({g1,g2,g3}:Finset ℤ))→
   (2:ℤ)^M∣q+3*a∧((2:ℤ)^(M+1)∣q+3*a→
    q+(g2+g3+g4)=0∨q+(g1+g3+g4)=0∨q+(g1+g2+g4)=0∨
     q+(g1+g2+g3)=0):=by
  intro q hq g1 g2 g3 g4 h12 h13 h14 h23 h24 h34 hGA hGi
  refine w6 hrr hA8 hB8 (hQ q hq) hsp hdisj ha hGA h12 h13 h14 h23 h24 h34 hGi
   hb1 hb2 hb12 (fun b hb=>hdep5 _ ?_ ?_ q hq)
  ·exact Finset.insert_subset (hBP hb) (hGA.trans hAP)
  ·have hbG:b∉insert g4 ({g1,g2,g3}:Finset ℤ):=
    fun h=>Finset.disjoint_left.1 hdisj (hGA h) hb
   rw [Finset.card_insert_of_notMem hbG,Finset.card_insert_of_notMem
    (by simp [Ne.symm h14,Ne.symm h24,Ne.symm h34]),yJ h12 h13 h23]
 obtain ⟨g1,g2,g3,g4,h12,h13,h14,h23,h24,h34,hGA,hGi⟩:=
  yv hr hA8 hA5
 have hdivM: ∀q∈Q,(2:ℤ)^M∣q+3*a:=
  fun q hq=>(hforms q hq g1 g2 g3 g4 h12 h13 h14 h23 h24 h34 hGA hGi).1
 set QA:=Q.filter (fun q=>(2:ℤ)^(M+1)∣q+3*a) with hQA
 set QB:=Q.filter (fun q=> ¬(2:ℤ)^(M+1)∣q+3*a) with hQB
 have hQc:QA.card+QB.card=Q.card:=Finset.card_filter_add_card_filter_not _
 have hQA4:QA.card≤4:=by
  have hsub:QA.image (fun q=> -q)⊆
    ({g2+g3+g4,g1+g3+g4,g1+g2+g4,g1+g2+g3}:Finset ℤ):=by
   intro y hy
   obtain ⟨q,hq,rfl⟩:=Finset.mem_image.1 hy
   rw [Finset.mem_filter] at hq
   have:=(hforms q hq.1 g1 g2 g3 g4 h12 h13 h14 h23 h24 h34 hGA hGi).2 hq.2
   simp only [Finset.mem_insert,Finset.mem_singleton]
   omega
  have:=(Finset.card_le_card hsub).trans (xD _ _ _ _)
  rwa [Finset.card_image_of_injective _ neg_injective] at this
 have hQB4:(∃k1 k2 k3 k4:ℤ,k1≠k2∧k1≠k3∧k1≠k4∧k2≠k3∧k2≠k4∧k3≠k4∧
   insert k4 ({k1,k2,k3}:Finset ℤ)⊆B∧Indep (insert k4 ({k1,k2,k3}:Finset ℤ)))→
   QB.card≤4:=by
  rintro ⟨k1,k2,k3,k4,k12,k13,k14,k23,k24,k34,hKB,hKi⟩
  obtain ⟨b0,hb0⟩:B.Nonempty:=⟨b1,hb1⟩
  have hsub:QB.image (fun q=> -q)⊆
    ({k2+k3+k4,k1+k3+k4,k1+k2+k4,k1+k2+k3}:Finset ℤ):=by
   intro y hy
   obtain ⟨q,hq,rfl⟩:=Finset.mem_image.1 hy
   rw [Finset.mem_filter] at hq
   have hform:=w6 hrr hB8 hA8 (hQ q hq.1) hsp.symm hdisj.symm hb0 hKB k12 k13 k14
    k23 k24 k34 hKi ha1' ha2' ha12' (fun a' ha'=>hdep5 _ (Finset.insert_subset (hAP ha')
     (hKB.trans hBP)) (by
      have haK:a'∉insert k4 ({k1,k2,k3}:Finset ℤ):=
       fun h=>Finset.disjoint_left.1 hdisj ha' (hKB h)
      rw [Finset.card_insert_of_notMem haK,Finset.card_insert_of_notMem
       (by simp [Ne.symm k14,Ne.symm k24,Ne.symm k34]),yJ k12 k13 k23]) q hq.1)
   have hdiv:(2:ℤ)^(M+1)∣q+3*b0:=by
    obtain ⟨o,ho⟩:=hdivM q hq.1
    have hoo:Odd o:=zY (by rw [←ho];exact hq.2)
    have e1:(2:ℤ)^(M+1)∣q+3*a-2^M:=by rw [ho];exact yI hoo
    have e2:=hsp.2.2 a ha b0 hb0
    have e3:(2:ℤ)^(M+1)∣4*2^M:=⟨2,by rw [pow_succ];ring⟩
    have:=dvd_add (dvd_add e1 (Dvd.dvd.mul_left e2 3)) e3
    rwa [show q+3*a-2^M+3*(b0-a-2^M)+4*2^M=q+3*b0 by ring]
     at this
   have:=hform.2 hdiv
   simp only [Finset.mem_insert,Finset.mem_singleton]
   omega
  have:=(Finset.card_le_card hsub).trans (xD _ _ _ _)
  rwa [Finset.card_image_of_injective _ neg_injective] at this
 by_cases hA6:6≤A.card
 ·
  have hQA0:QA= ∅ :=by
   by_contra hne
   obtain ⟨q,hq⟩:=Finset.nonempty_iff_ne_empty.2 hne
   rw [Finset.mem_filter] at hq
   obtain ⟨u0,v0,hu0,hv0,huv⟩:=zJ (by omega:2≤A.card)
   obtain ⟨MA,A1,A2,hUA,hdA,hu0A,hA2ne,hspA⟩:=xR A u0 v0 hu0 hv0 huv
   have hA1A:A1⊆A:=hUA▸Finset.subset_union_left
   have hA2A:A2⊆A:=hUA▸Finset.subset_union_right
   have h8A12: ∀y∈A1∪A2,y%8=r:=by rw [hUA];exact hA8
   have h8A21: ∀y∈A2∪A1,y%8=r:=by rw [Finset.union_comm,hUA];exact hA8
   have hgc: ∀X Y:Finset ℤ,X⊆A→Y⊆A→Disjoint X Y→Y.Nonempty→
     (∀y∈X∪Y,y%8=r)→Split MA X Y→X.card≤4:=by
    intro X Y hXA hYA hXY hYne hXY8 hspXY
    by_contra hX
    push Not at hX
    have hX8: ∀x∈X,x%8=r:=fun x hx=>hXY8 x (Finset.mem_union_left _ hx)
    obtain ⟨G4,hG4X,hG4c,hG4i⟩:=yY hr hX8 (by omega)
    obtain ⟨x,hx⟩:=hYne
    obtain ⟨z0,hz0⟩:G4.Nonempty:=Finset.card_pos.1 (by omega)
    have hxG:x∉G4:=fun h=>Finset.disjoint_left.1 hXY (hG4X h) hx
    have hmod1: ∀y∈insert x G4,y%8=r:=by
     intro y hy
     rcases Finset.mem_insert.1 hy with rfl| hy'
     ·exact hXY8 y (Finset.mem_union_right _ hx)
     ·exact hX8 y (hG4X hy')
    have hi1:=yD hr hmod1 (by rw [Finset.card_insert_of_notMem hxG,hG4c];norm_num)
     (fun y hy=>hspXY.1 y (hG4X hy) z0 (hG4X hz0)) (hspXY.2.2 z0 (hG4X hz0) x hx) hxG hG4i
    have hIA:insert x G4⊆A:=Finset.insert_subset (hYA hx) (hG4X.trans hXA)
    have hb1I:b1∉insert x G4:=fun h=>Finset.disjoint_left.1 hdisj (hIA h) hb1
    have hmod2: ∀y∈insert b1 (insert x G4),y%8=r:=by
     intro y hy
     rcases Finset.mem_insert.1 hy with rfl| hy'
     ·exact hB8 y hb1
     ·exact hA8 y (hIA hy')
    have hi2:=yD hr hmod2
     (by rw [Finset.card_insert_of_notMem hb1I,Finset.card_insert_of_notMem hxG,hG4c]
         norm_num)
     (fun y hy=>hsp.1 y (hIA hy) a ha) (hsp.2.2 a ha b1 hb1) hb1I hi1
    refine hno _ (Finset.insert_subset (hPW (hBP hb1)) ((hIA.trans hAP).trans hPW)) ?_ hi2
    rw [Finset.card_insert_of_notMem hb1I,Finset.card_insert_of_notMem hxG,hG4c]
   have hA1c:=hgc A1 A2 hA1A hA2A hdA hA2ne h8A12 hspA
   have hA2c:=hgc A2 A1 hA2A hA1A hdA.symm ⟨u0,hu0A⟩ h8A21 hspA.symm
   have hv:vk A (-q):=by
    intro k1 k2 k3 k4 k12 k13 k14 k23 k24 k34 hKA hKi
    have:=(hforms q hq.1 k1 k2 k3 k4 k12 k13 k14 k23 k24 k34 hKA hKi).2 hq.2
    omega
   exact qh hr hA8 hUA hdA hu0A hspA hA1c hA2c hA6 hv
  have hQA0c:QA.card=0:=by rw [hQA0,Finset.card_empty]
  by_cases hBG: ∃k1 k2 k3 k4:ℤ,k1≠k2∧k1≠k3∧k1≠k4∧k2≠k3∧k2≠k4∧
    k3≠k4∧insert k4 ({k1,k2,k3}:Finset ℤ)⊆B∧
     Indep (insert k4 ({k1,k2,k3}:Finset ℤ))
  ·have:=hQB4 hBG
   omega
  ·
   have hB4:B.card≤4:=by
    by_contra h
    push Not at h
    exact hBG (yv hr hB8 (by omega))
   by_contra hbig
   push Not at hbig
   obtain ⟨D,hDQ,hDc,hDi⟩:=hodd8 Q hQW (by omega)
   have hQall: ∀q∈Q,(2:ℤ)^(M+1)∣q+3*a-2^M:=by
    intro q hq
    have hqB:q∈QB:=by
     rw [Finset.mem_filter]
     refine ⟨hq,fun hd=> ?_⟩
     have:q∈QA:=Finset.mem_filter.2 ⟨hq,hd⟩
     rw [hQA0] at this
     exact Finset.notMem_empty q this
    obtain ⟨o,ho⟩:=hdivM q hq
    have hoo:Odd o:=zY (by rw [←ho];exact (Finset.mem_filter.1 hqB).2)
    rw [ho]
    exact yI hoo
   obtain ⟨d0,hd0⟩:D.Nonempty:=Finset.card_pos.1 (by omega)
   have hD8: ∀x∈D,x%8=r':=fun x hx=>hQ x (hDQ hx)
   have hZ: ∀p∈P,p≠ ∑x∈D,x→(2:ℤ)^(M+1)∣p+3*d0:=by
    intro p hp hpne
    obtain ⟨d,hd1,hdp,hds⟩:=yw hrr' hD8 (hP p hp) (by omega) hDi
     (hdep5' D hDQ hDc p hp)
    rcases hds with h5| h3
    ·exact absurd (hdp.trans (yq hDc hd1 h5)) hpne
    ·have heq:p+3*d0= ∑x∈D,d x*(x-d0):=by
      rw [sum_mul_sub,h3,←hdp]
      ring
     rw [heq]
     refine Finset.dvd_sum fun x hx=>Dvd.dvd.mul_left ?_ _
     have:=dvd_sub (hQall x (hDQ hx)) (hQall d0 (hDQ hd0))
     rwa [show x+3*a-2^M-(d0+3*a-2^M)=x-d0 by ring] at this
   obtain ⟨p1,hp1,hp1ne⟩: ∃p∈A,p≠ ∑x∈D,x:=by
    obtain ⟨u,v,hu,hv,huv⟩:=zJ (by omega:2≤A.card)
    by_cases hu':u= ∑x∈D,x
    ·exact ⟨v,hv,fun h=>huv (hu'.trans h.symm)⟩
    ·exact ⟨u,hu,hu'⟩
   obtain ⟨p2,hp2,hp2ne⟩: ∃p∈B,p≠ ∑x∈D,x:=by
    by_cases hu':b1= ∑x∈D,x
    ·exact ⟨b2,hb2,fun h=>hb12 (hu'.trans h.symm)⟩
    ·exact ⟨b1,hb1,hu'⟩
   have z1:=hZ p1 (hAP hp1) hp1ne
   have z2:=hZ p2 (hBP hp2) hp2ne
   apply xf (hsp.2.2 p1 hp1 p2 hp2)
   have:=dvd_sub z2 z1
   rwa [show p2+3*d0-(p1+3*d0)=p2-p1 by ring] at this
 ·
  have hA5':A.card=5:=by omega
  have hB5:B.card=5:=by omega
  have:=hQB4 (yv hr hB8 (by omega))
  omega
theorem kJ (W:Finset ℤ) (hW: ∀w∈W,w%4=1)
  (hodd8: ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D) (hc:19≤W.card):
  ∃F⊆W,F.card=6∧Indep F:=by
 classical
 by_contra hno
 push Not at hno
 have hPQ:(W.filter (fun w=>w%8=1)).card+(W.filter (fun w=>w%8=5)).card=
   W.card:=by
  have h:=Finset.card_filter_add_card_filter_not (s:=W) (fun w=>w%8=1)
  have heq:W.filter (fun w=> ¬w%8=1)=W.filter (fun w=>w%8=5):=by
   ext w
   simp only [Finset.mem_filter]
   constructor
   ·rintro ⟨hw,h⟩
    exact ⟨hw,by have:=hW w hw;omega⟩
   ·rintro ⟨hw,h⟩
    exact ⟨hw,by omega⟩
  rw [heq] at h
  exact h
 have hP8: ∀x∈W.filter (fun w=>w%8=1),x%8=1:=
  fun x hx=>(Finset.mem_filter.1 hx).2
 have hQ8: ∀x∈W.filter (fun w=>w%8=5),x%8=5:=
  fun x hx=>(Finset.mem_filter.1 hx).2
 by_cases h10:10≤(W.filter (fun w=>w%8=1)).card
 ·have:=wF (Or.inl ⟨rfl,rfl⟩) hP8 hQ8 (Finset.filter_subset _ _)
   (Finset.filter_subset _ _) hno hodd8 h10
  omega
 ·have:=wF (Or.inr ⟨rfl,rfl⟩) hQ8 hP8 (Finset.filter_subset _ _)
   (Finset.filter_subset _ _) hno hodd8 (by omega)
  omega
lemma zU {F:Finset ℤ} {f:ℤ→ℝ} (hinj:Set.InjOn f F) {T:Finset ℝ}
  (hT:T⊆F.image f): ∑x∈T,x= ∑w∈F,(if f w∈T then f w else 0):=by
 classical
 rw [←Finset.sum_filter]
 have hTe:T=(F.filter (fun w=>f w∈T)).image f:=by
  ext x
  constructor
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 (hT hx)
   exact Finset.mem_image.2 ⟨w,Finset.mem_filter.2 ⟨hw,hx⟩,rfl⟩
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 hx
   exact (Finset.mem_filter.1 hw).2
 conv_lhs=>rw [hTe]
 rw [Finset.sum_image (fun w hw w' hw' h=>hinj (Finset.mem_filter.1 hw).1
  (Finset.mem_filter.1 hw').1 h)]
lemma yr {F:Finset ℤ} {f:ℤ→ℝ} {s:ℤ→ℤ} {c:ℝ} (hc:c≠0)
  (hs: ∀w∈F,s w=1∨s w= -1) (hf: ∀w∈F,f w=((s w*w:ℤ):ℝ)*c)
  (hinj:Set.InjOn f F):Indep F↔AddDissociated ((F.image f:Finset ℝ):Set ℝ):=by
 classical
 constructor
 ·intro hind
  by_contra hnd
  rw [not_addDissociated_iff_exists_disjoint] at hnd
  obtain ⟨t,u,ht,hu,htu,hne,hsum⟩:=hnd
  rw [Finset.coe_subset] at ht hu
  apply hind (fun w=>s w*((if f w∈t then 1 else 0)-(if f w∈u then 1 else 0)))
  refine ⟨fun w hw=> ?_, ?_, ?_⟩
  ·have hnot: ¬(f w∈t∧f w∈u):=fun h=>Finset.disjoint_left.1 htu h.1 h.2
   rcases hs w hw with h| h<;>by_cases h1:f w∈t<;>by_cases h2:f w∈u<;>
    simp_all
  ·by_contra hall
   push Not at hall
   apply hne
   have hsub: ∀x,x∈t↔x∈u:=by
    intro x
    constructor
    ·intro hx
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 (ht hx)
     have:=hall w hw
     by_contra hxu
     rcases hs w hw with h| h<;>simp [h,hx,hxu] at this
    ·intro hx
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 (hu hx)
     have:=hall w hw
     by_contra hxt
     rcases hs w hw with h| h<;>simp [h,hx,hxt] at this
   ext x
   exact hsub x
  ·have h1:=zU hinj ht
   have h2:=zU hinj hu
   have key:((∑w∈F,s w*((if f w∈t then 1 else 0)-(if f w∈u then 1 else 0))*w:
     ℤ):ℝ)*c= ∑x∈t,x- ∑x∈u,x:=by
    rw [h1,h2,←Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw=> ?_
    rw [hf w hw]
    push_cast
    split_ifs<;>ring
   rw [hsum,sub_self] at key
   have:=(mul_eq_zero.1 key).resolve_right hc
   exact_mod_cast this
 ·intro hd e he
  obtain ⟨h1,⟨w0,hw0,hw00⟩,h3⟩:=he
  have hes: ∀w∈F,e w*s w= -1∨e w*s w=0∨e w*s w=1:=by
   intro w hw
   rcases hs w hw with h| h<;>rcases h1 w hw with h'| h'| h'<;>simp [h,h']
  set t:=(F.filter (fun w=>e w*s w=1)).image f with htdef
  set u:=(F.filter (fun w=>e w*s w= -1)).image f with hudef
  have ht:t⊆F.image f:=Finset.image_subset_image (Finset.filter_subset _ _)
  have hu:u⊆F.image f:=Finset.image_subset_image (Finset.filter_subset _ _)
  have hmem: ∀w∈F,(f w∈t↔e w*s w=1)∧(f w∈u↔e w*s w= -1):=by
   intro w hw
   constructor
   ·constructor
    ·intro hx
     obtain ⟨w',hw',hww⟩:=Finset.mem_image.1 hx
     rw [Finset.mem_filter] at hw'
     rw [←hinj hw'.1 hw hww]
     exact hw'.2
    ·intro h
     exact Finset.mem_image.2 ⟨w,Finset.mem_filter.2 ⟨hw,h⟩,rfl⟩
   ·constructor
    ·intro hx
     obtain ⟨w',hw',hww⟩:=Finset.mem_image.1 hx
     rw [Finset.mem_filter] at hw'
     rw [←hinj hw'.1 hw hww]
     exact hw'.2
    ·intro h
     exact Finset.mem_image.2 ⟨w,Finset.mem_filter.2 ⟨hw,h⟩,rfl⟩
  apply (not_addDissociated_iff_exists_disjoint.2 ⟨t,u,by exact_mod_cast ht,
   by exact_mod_cast hu, ?_, ?_, ?_⟩) hd
  ·rw [Finset.disjoint_left]
   intro x hxt hxu
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 (ht hxt)
   have:=((hmem w hw).1.1 hxt).symm.trans ((hmem w hw).2.1 hxu)
   norm_num at this
  ·intro htu
   rcases hes w0 hw0 with h| h| h
   ·have hu0:f w0∈u:=(hmem w0 hw0).2.2 h
    rw [←htu] at hu0
    have:=((hmem w0 hw0).1.1 hu0).symm.trans h
    norm_num at this
   ·exfalso
    rcases hs w0 hw0 with h'| h'<;>rw [h'] at h<;>simp at h<;>exact hw00 h
   ·have ht0:f w0∈t:=(hmem w0 hw0).1.2 h
    rw [htu] at ht0
    have:=((hmem w0 hw0).2.1 ht0).symm.trans h
    norm_num at this
  ·rw [zU hinj ht,zU hinj hu]
   have key: ∑w∈F,(if f w∈t then f w else 0)- ∑w∈F,(if f w∈u then f w else 0)=
     ((∑w∈F,e w*w:ℤ):ℝ)*c:=by
    rw [←Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw=> ?_
    have hs2:s w*s w=1:=by rcases hs w hw with h| h<;>simp [h]
    rcases hes w hw with h| h| h
    ·rw [if_neg (fun hx=>by have:=(hmem w hw).1.1 hx;omega),
      if_pos ((hmem w hw).2.2 h),hf w hw]
     have:(e w:ℝ)= -(s w:ℝ):=by
      have:e w= -s w:=by
       rcases hs w hw with h'| h'<;>rw [h'] at h⊢ <;>linarith
      exact_mod_cast this
     rw [this]
     push_cast
     ring
    ·rw [if_neg (fun hx=>by have:=(hmem w hw).1.1 hx;omega),
      if_neg (fun hx=>by have:=(hmem w hw).2.1 hx;omega)]
     have:e w=0:=by
      rcases hs w hw with h'| h'<;>rw [h'] at h<;>simpa using h
     rw [this]
     push_cast
     ring
    ·rw [if_pos ((hmem w hw).1.2 h),
      if_neg (fun hx=>by have:=(hmem w hw).2.1 hx;omega),hf w hw]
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
 ·rw [abs_of_nonneg h]
  ring
 ·rw [abs_of_neg (by omega)]
  ring
lemma wf (w:ℤ):v6 w=1∨v6 w= -1:=by
 unfold v6
 split_ifs<;>simp
lemma yZ {w w':ℤ} (hw:w%4=1) (hw':w'%4=1) (h: |w| = |w'|):
  w=w':=by
 rcases abs_eq_abs.1 h with h| h
 ·exact h
 ·omega
lemma kk (W:Finset ℤ) (hW: ∀w∈W,w%4=1):
  ∀F⊆W,8≤F.card→ ∃D⊆F,D.card=5∧Indep D:=by
 classical
 intro F hFW hF8
 set f:ℤ→ℝ:=fun w=>((v6 w*w:ℤ):ℝ)*1 with hfdef
 have hinj:Set.InjOn f F:=by
  intro w hw w' hw' h
  simp only [hfdef,mul_one,Int.cast_inj,xN] at h
  exact yZ (hW w (hFW hw)) (hW w' (hFW hw')) h
 set R:=F.image f with hR
 have hRint: ∀x∈R,∃w∈F,x=((|w| :ℤ):ℝ):=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 hx
  exact ⟨w,hw,by simp [hfdef,xN]⟩
 have hfloor: ∀x∈R,((⌊x⌋:ℤ):ℝ)=x:=by
  intro x hx
  obtain ⟨w,-,rfl⟩:=hRint x hx
  rw [Int.floor_intCast]
 set g:ℝ→ZMod 2:=fun x=>((⌊x⌋:ℤ):ZMod 2) with hgdef
 have gsum: ∀t⊆R,g (∑x∈t,x)= ∑x∈t,g x:=by
  intro t ht
  have hst: ∑x∈t,x=((∑x∈t,⌊x⌋:ℤ):ℝ):=by
   push_cast
   exact Finset.sum_congr rfl fun x hx=>(hfloor x (ht hx)).symm
  simp only [hgdef]
  rw [hst,Int.floor_intCast]
  push_cast
  rfl
 have g2: ∀x∈R,g (2*x)=0:=by
  intro x hx
  simp only [hgdef]
  have:2*x=((2*⌊x⌋:ℤ):ℝ):=by
   push_cast
   rw [hfloor x hx]
  rw [this,Int.floor_intCast]
  push_cast
  rw [show (2:ZMod 2)=0 from rfl,zero_mul]
 have hRpos: ∀x∈R,0<x:=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=hRint x hx
  have:w≠0:=by
   have:=hW w (hFW hw)
   omega
  exact_mod_cast abs_pos.2 this
 have hg1: ∀x∈R,g x=1:=by
  intro x hx
  obtain ⟨w,hw,rfl⟩:=hRint x hx
  simp only [hgdef,Int.floor_intCast]
  rw [ZMod.intCast_eq_one_iff_odd,Int.odd_iff]
  have:=hW w (hFW hw)
  rcases abs_cases w with ⟨h,-⟩| ⟨h,-⟩<;>rw [h]<;>omega
 obtain ⟨DR,hDR,hDRc,hDRd⟩:=yp gsum g2 hRpos R (subset_refl _) hg1
  (by rw [hR,Finset.card_image_of_injOn hinj];exact hF8)
 set D:=F.filter (fun w=>f w∈DR) with hD
 have hDF:D⊆F:=Finset.filter_subset _ _
 have hDimg:D.image f=DR:=by
  ext x
  constructor
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 hx
   exact (Finset.mem_filter.1 hw).2
  ·intro hx
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 (hDR hx)
   exact Finset.mem_image.2 ⟨w,Finset.mem_filter.2 ⟨hw,hx⟩,rfl⟩
 have hinjD:Set.InjOn f D:=hinj.mono (Finset.coe_subset.2 hDF)
 refine ⟨D,hDF, ?_, ?_⟩
 ·rw [←hDRc,←hDimg,Finset.card_image_of_injOn hinjD]
 ·rw [yr one_ne_zero (fun w _=>wf w) (fun w _=>rfl) hinjD,
   hDimg]
  exact hDRd
lemma wo {m N:ℕ}
  (hWN: ∀W:Finset ℤ,(∀w∈W,w%4=1)→N≤W.card→ ∃F⊆W,F.card=m∧Indep F)
  (O:Finset ℝ) (u:ℝ) (hu:0<u)
  (hO: ∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u) (hc:N≤O.card):
  ∃D⊆O,D.card=m∧AddDissociated (D:Set ℝ):=by
 classical
 have hκ: ∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u∧⌊x/u⌋=k:=by
  intro x hx
  obtain ⟨k,hk,hk0,hxk⟩:=hO x hx
  refine ⟨k,hk,hk0,hxk, ?_⟩
  rw [hxk,mul_div_cancel_right₀ _ hu.ne',Int.floor_intCast]
 set φ:ℝ→ℤ:=fun x=>xC ⌊x/u⌋ with hφ
 have hφinj:Set.InjOn φ O:=by
  intro x hx y hy h
  obtain ⟨k,-,hk0,hxk,hkx⟩:=hκ x hx
  obtain ⟨l,-,hl0,hyl,hly⟩:=hκ y hy
  have h':xC k=xC l:=by
   have:φ x=φ y:=h
   simp only [hφ,hkx,hly] at this
   exact this
  have:=congrArg abs h'
  rw [w5,w5,abs_of_pos hk0,abs_of_pos hl0] at this
  rw [hxk,hyl,this]
 set W:=O.image φ with hW
 have hW4: ∀w∈W,w%4=1:=by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 hw
  obtain ⟨k,hk,-,-,hkx⟩:=hκ x hx
  show xC ⌊x/u⌋%4=1
  rw [hkx]
  exact vK hk
 have hWc:N≤W.card:=by
  rw [hW,Finset.card_image_of_injOn hφinj]
  exact hc
 obtain ⟨F,hFW,hFc,hFi⟩:=hWN W hW4 hWc
 set f:ℤ→ℝ:=fun w=>((v6 w*w:ℤ):ℝ)*u with hfdef
 have hinj:Set.InjOn f F:=by
  intro w hw w' hw' h
  have h1:((|w| :ℤ):ℝ)*u=((|w'| :ℤ):ℝ)*u:=by
   have:f w=f w':=h
   simp only [hfdef,xN] at this
   exact this
  have h2:((|w| :ℤ):ℝ)=((|w'| :ℤ):ℝ):=mul_right_cancel₀ hu.ne' h1
  exact yZ (hW4 w (hFW hw)) (hW4 w' (hFW hw')) (by exact_mod_cast h2)
 have hsub:F.image f⊆O:=by
  intro y hy
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.1 hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 (hFW hw)
  obtain ⟨k,-,hk0,hxk,hkx⟩:=hκ x hx
  have:f (φ x)=x:=by
   show ((v6 (xC ⌊x/u⌋)*xC ⌊x/u⌋:ℤ):ℝ)*u=x
   rw [xN,w5,hkx,abs_of_pos hk0,hxk]
  rw [this]
  exact hx
 refine ⟨F.image f,hsub,by rw [Finset.card_image_of_injOn hinj,hFc], ?_⟩
 exact (yr hu.ne' (fun w _=>wf w) (fun w _=>rfl) hinj).1 hFi
theorem vr (O:Finset ℝ) (u:ℝ) (hu:0<u)
  (hO: ∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u) (hc:19≤O.card):
  ∃D⊆O,D.card=6∧AddDissociated (D:Set ℝ):=
 wo (fun W hW hWc=>kJ W hW (kk W hW) hWc) O u hu hO hc
lemma wr {S:Finset ℝ} {u:ℝ} (hu:0<u)
  (hk: ∀x∈S,∃k:ℤ,0<k∧x=k*u):
  ∃g:ℝ→ZMod 2,(∀t⊆S,g (∑x∈t,x)= ∑x∈t,g x)∧
   ∀x∈S,∃k:ℤ,0<k∧x=k*u∧g x=(k:ZMod 2):=by
 classical
 have hfl: ∀x∈S,∃k:ℤ,0<k∧x=k*u∧⌊x/u⌋=k:=by
  intro x hx
  obtain ⟨k,hk0,hxk⟩:=hk x hx
  refine ⟨k,hk0,hxk, ?_⟩
  rw [hxk,mul_div_cancel_right₀ _ hu.ne',Int.floor_intCast]
 have hdiv: ∀x∈S,x/u=((⌊x/u⌋:ℤ):ℝ):=by
  intro x hx
  obtain ⟨k,-,hxk,hkx⟩:=hfl x hx
  rw [hkx,hxk,mul_div_cancel_right₀ _ hu.ne']
 refine ⟨fun x=>((⌊x/u⌋:ℤ):ZMod 2),fun t ht=> ?_,fun x hx=> ?_⟩
 ·have hst:(∑x∈t,x)/u=((∑x∈t,⌊x/u⌋:ℤ):ℝ):=by
   rw [Finset.sum_div]
   push_cast
   exact Finset.sum_congr rfl fun x hx=>hdiv x (ht hx)
  show ((⌊(∑x∈t,x)/u⌋:ℤ):ZMod 2)= ∑x∈t,((⌊x/u⌋:ℤ):ZMod 2)
  rw [hst,Int.floor_intCast]
  push_cast
  rfl
 ·obtain ⟨k,hk0,hxk,hkx⟩:=hfl x hx
  exact ⟨k,hk0,hxk,by show ((⌊x/u⌋:ℤ):ZMod 2)=(k:ZMod 2);rw [hkx]⟩
lemma vT {m NE NO:ℕ}
  (heven: ∀(mu:ℝ→ZMod 2) (S:Finset ℝ),(∀t⊆S,mu (∑x∈t,x)= ∑x∈t,mu x)→
   (∀x∈S,0<x)→NE≤(S.filter (fun x=>mu x=0)).card→ ∀o∈S,mu o=1→
    ∃D⊆S,D.card=m∧AddDissociated (D:Set ℝ))
  (hoddc: ∀(O:Finset ℝ) (u:ℝ),0<u→(∀x∈O,∃k:ℤ,Odd k∧0<k∧x=k*u)→
   NO≤O.card→ ∃D⊆O,D.card=m∧AddDissociated (D:Set ℝ))
  (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:NE+NO≤S.card+1) (u:ℝ) (hu:0<u)
  (hk: ∀x∈S,∃k:ℤ,0<k∧x=k*u) (hodd: ∃x∈S,∃k:ℤ,Odd k∧x=k*u):
  ∃D⊆S,D.card=m∧AddDissociated (D:Set ℝ):=by
 classical
 obtain ⟨g,gsum,hgk⟩:=wr hu hk
 obtain ⟨o,ho,ko,hko,hox⟩:=hodd
 have hgo:g o=1:=by
  obtain ⟨k,-,hxk,hgx⟩:=hgk o ho
  have:k=ko:=by
   have h:=hxk.symm.trans hox
   exact_mod_cast mul_right_cancel₀ hu.ne' h
  rw [hgx,this]
  exact (ZMod.intCast_eq_one_iff_odd).2 hko
 by_cases hE:NE≤(S.filter (fun x=>g x=0)).card
 ·exact heven g S gsum hS hE o ho hgo
 ·have hO:NO≤(S.filter (fun x=>g x=1)).card:=by
   have:=xo S g
   omega
  obtain ⟨D,hDO,hDc,hDd⟩:=hoddc (S.filter (fun x=>g x=1)) u hu (by
   intro x hx
   rw [Finset.mem_filter] at hx
   obtain ⟨k,hk0,hxk,hgx⟩:=hgk x hx.1
   have h1:=hx.2
   rw [hgx] at h1
   exact ⟨k,(ZMod.intCast_eq_one_iff_odd).1 h1,hk0,hxk⟩) hO
  exact ⟨D,hDO.trans (Finset.filter_subset _ _),hDc,hDd⟩
theorem qp (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:32≤S.card) (u:ℝ) (hu:0<u)
  (hk: ∀x∈S,∃k:ℤ,0<k∧x=k*u) (hodd: ∃x∈S,∃k:ℤ,Odd k∧x=k*u):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=
 vT (NE:=14) (NO:=19)
  (fun _ _ msum hS' h o ho hmo=>xs msum hS' h o ho hmo) vr
  S hS (by omega) u hu hk hodd
theorem wb (S:Finset ℝ) (hS: ∀x∈S,0<x) (hc:32≤S.card):
  ∃D⊆S,D.card=6∧AddDissociated (D:Set ℝ):=by
 rcases wg S hS hc with h| ⟨u,hu,hk,hodd⟩
 ·exact h
 ·exact qp S hS hc u hu hk hodd
end Erdos963Le127
namespace Erdos963Le127
theorem xB (P:Finset ℤ) (hP: ∀x∈P,0<x) (hc:32≤P.card):
  ∃D⊆P,D.card=6∧AddDissociated (D:Set ℤ):=by
 classical
 have hinj:Function.Injective (fun x:ℤ=>(x:ℝ)):=Int.cast_injective
 set S:Finset ℝ:=P.image (fun x:ℤ=>(x:ℝ)) with hS
 have hSpos: ∀y∈S,0<y:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 hy
  exact Int.cast_pos.2 (hP x hx)
 have hSc:32≤S.card:=by rw [hS,Finset.card_image_of_injective _ hinj];exact hc
 obtain ⟨E,hES,hEc,hEd⟩:=wb S hSpos hSc
 set D:Finset ℤ:=P.filter (fun x:ℤ=>(x:ℝ)∈E) with hD
 have hDimg:D.image (fun x:ℤ=>(x:ℝ))=E:=by
  ext y
  constructor
  ·intro hy
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 hy
   exact (Finset.mem_filter.1 hx).2
  ·intro hy
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 (hES hy)
   exact Finset.mem_image.2 ⟨x,Finset.mem_filter.2 ⟨hx,hy⟩,rfl⟩
 have himg: ∀w⊆D,((w.image (fun x:ℤ=>(x:ℝ)):Finset ℝ):Set ℝ)⊆(E:Set ℝ):=by
  intro w hw y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact Finset.mem_coe.2 (Finset.mem_filter.1 (hw hx)).2
 have hsum: ∀w:Finset ℤ,
   ∑y∈w.image (fun x:ℤ=>(x:ℝ)),y=((∑x∈w,x:ℤ):ℝ):=by
  intro w
  rw [Finset.sum_image (fun x _ y _ h=>hinj h),Int.cast_sum]
 refine ⟨D,Finset.filter_subset _ _, ?_, ?_⟩
 ·rw [←hEc,←hDimg,Finset.card_image_of_injective _ hinj]
 ·intro t ht u hu htu
  have ht':t⊆D:=Finset.coe_subset.1 ht
  have hu':u⊆D:=Finset.coe_subset.1 hu
  have htu': ∑x∈t,x= ∑x∈u,x:=htu
  have hreal': ∑y∈t.image (fun x:ℤ=>(x:ℝ)),y=
    ∑y∈u.image (fun x:ℤ=>(x:ℝ)),y:=by
   rw [hsum t,hsum u,htu']
  exact Finset.image_injective hinj (hEd (himg t ht') (himg u hu') hreal')
end Erdos963Le127
theorem qW:OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.H2:=by
 unfold OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.H2
 intro P hP hno
 by_contra hc
 have h32:32≤P.card:=by
  have h:=Nat.le_of_not_lt hc
  norm_num at h
  exact h
 obtain ⟨D,hDP,hDc,hDd⟩:=Erdos963Le127.xB P hP h32
 exact hno D hDP hDc hDd
end
theorem OMA.solution:OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1.H1:=
 OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H1_R1.main qX qW
