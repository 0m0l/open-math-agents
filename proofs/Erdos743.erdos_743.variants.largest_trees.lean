import FormalConjectures.ErdosProblems.«743»
import Mathlib
section
namespace OMA.cQ
open Filter SimpleGraph
open scoped Classical
def H1:Prop:=
 ∃L D:ℕ,2≤L∧0<D∧∀ᶠ n:ℕ in atTop,∀r:ℕ,D*r≤n→
   ∀P B:Finset ℕ,Disjoint P B→
   (∀k∈P∪B,2≤k∧k≤n∧n<k+r)→
   ∀T: (k:ℕ)→SimpleGraph (Fin k),
   (∀k∈P,(T k).IsTree∧
     (Finset.univ.filter (fun v=> (T k).degree v=1)).card≤n/L)→
   ∃ (F:ℕ→SimpleGraph (Fin n)) (C:ℕ→Fin n),
     (∀k∈P,∃f:Fin k↪Fin n,F k=(T k).map f)∧
     (P:Set ℕ).Pairwise (fun i j=>Disjoint (F i) (F j))∧
     Set.InjOn C (B:Set ℕ)∧
     let G:=(P.sup F)ᶜ
     (∀v,n/5≤ (G.neighborSet v).ncard)∧
     ∀i∈B,i-1≤ (Finset.univ.filter (fun v=>G.Adj (C i) v∧C i<v)).card
def H2:Prop:=
 ∀L:ℕ,2≤L→∃D:ℕ,0<D∧∀ᶠ n:ℕ in atTop,∀r k:ℕ,
   D*r≤n→2≤k→k≤n→n<k+r→∀T:SimpleGraph (Fin k),T.IsTree→
   n/L< (Finset.univ.filter (fun v=>T.degree v=1)).card→
   ∀ (G:SimpleGraph (Fin n)) (u:Fin n) (A W:Finset (Fin n)),
   Gᶜ.edgeSet.ncard≤r*n→A.card=k→u∈A→
   (∀v∈A,v≠u→G.Adj u v)→ (∀v∈A,n/8≤ (G.neighborSet v).ncard)→
   W.card≤r→u∉W→ (∀w∈W,n-r≤ (G.neighborSet w).ncard)→
   ∃f:Fin k↪Fin n,let U:=T.map f
     (∀x,f x∈A)∧U≤G∧
     (∀w∈W,∀x y,U.Adj w x→U.Adj w y→x=y)∧
     (∀v≠u,min ((G.neighborSet v).ncard-1) (n/5)≤ ((G\U).neighborSet v).ncard)∧
     (n/5≤ ((G\U).neighborSet u).ncard∨∀w∈W,∀x,U.Adj w x→x=u)
lemma mZ {V:Type*} [Fintype V] [DecidableEq V] (G U:SimpleGraph V)
   (u c:V) (F:Finset V) (q:ℕ) (hu:u∉F) (hF:∀x∈F,G.Adj c x)
   (ax:∀x∈F,U.Adj c x→G.Adj c u)
   (aq:∀x y,U.Adj c x→U.Adj c y→x=y)
   (aA:q≤ ((G\U).neighborSet u).ncard∨∀x,U.Adj c x→x=u):
   ∃F':Finset V,F'.card=F.card∧F'⊆insert u F∧
     (∀x∈F',(G\U).Adj c x)∧ (u∈F'→q≤ ((G\U).neighborSet u).ncard):=by
 classical
 by_cases h:∃z∈F,U.Adj c z
 · obtain ⟨z,hz,he⟩:=h
   have av:z≠u:=fun heq=>hu (heq▸hz)
   refine ⟨insert u (F.erase z), ?_,Finset.insert_subset_insert _ (Finset.erase_subset ..),
     ?_,fun _=>aA.resolve_right (fun aX=>av (aX z he))⟩
   · rw [Finset.card_insert_of_notMem (fun aY=>hu (Finset.mem_of_mem_erase aY)),
       Finset.card_erase_add_one hz]
   · intro x hx
     rcases Finset.mem_insert.mp hx with rfl | hx
     · exact ⟨ax z hz he,fun h'=>av (aq z _ he h')⟩
     · exact ⟨hF x (Finset.mem_of_mem_erase hx),fun h'=>
         (Finset.mem_erase.mp hx).1 (aq x z h' he)⟩
 · exact ⟨F,rfl,Finset.subset_insert ..,fun x hx=> ⟨hF x hx,fun he=>h ⟨x,hx,he⟩⟩,
     fun hx=> (hu hx).elim⟩
lemma lI {n:ℕ} (s:Finset ℕ) (F:ℕ→SimpleGraph (Fin n))
   (h:∀i∈s,(F i).edgeSet.ncard≤n):
   (s.sup F).edgeSet.ncard≤ s.card*n:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>
   rw [Finset.sup_insert,SimpleGraph.edgeSet_sup,Finset.card_insert_of_notMem hi,Nat.add_mul]
   have h₁:=h i (Finset.mem_insert_self ..)
   have h₂:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
   calc
     _≤_:=Set.ncard_union_le _ _
     _≤_:=by omega
lemma gF {k n:ℕ} {T:SimpleGraph (Fin k)} (ht:T.IsTree)
   (aq:k≤n) (f:Fin k↪Fin n): (T.map f).edgeSet.ncard≤n:=by
 classical
 rw [SimpleGraph.edgeSet_map]
 apply (Set.ncard_image_le (Set.toFinite _)).trans
 have he:=ht.card_edgeFinset
 rw [Fintype.card_fin] at he
 rw [Set.ncard_eq_toFinset_card']
 change T.edgeFinset.card≤n
 omega
lemma k7 {n:ℕ} (G U:SimpleGraph (Fin n)):
   (G\U)ᶜ.edgeSet.ncard≤Gᶜ.edgeSet.ncard+U.edgeSet.ncard:=by
 classical
 rw [sdiff_eq,compl_inf,compl_compl,SimpleGraph.edgeSet_sup]
 exact Set.ncard_union_le _ _
set_option maxHeartbeats 1800000 in
lemma kJ {n r:ℕ} (hr:100*r≤n) (B:Finset ℕ)
   (C:ℕ→Fin n) (hc:Set.InjOn C (B:Set ℕ))
   (T: (k:ℕ)→SimpleGraph (Fin k))
   (hT:∀i∈B,(T i).IsTree∧2≤ i∧i≤n∧n< i+r)
   (place:∀i∈B,∀ (G:SimpleGraph (Fin n)) (A W:Finset (Fin n)),
     Gᶜ.edgeSet.ncard≤r*n→A.card=i→C i∈A→
     (∀v∈A,v≠C i→G.Adj (C i) v)→ (∀v∈A,n/8≤ (G.neighborSet v).ncard)→
     W.card≤r→C i∉W→ (∀w∈W,n-r≤ (G.neighborSet w).ncard)→
     ∃f:Fin i↪Fin n,let U:=(T i).map f
       (∀x,f x∈A)∧U≤G∧
       (∀w∈W,∀x y,U.Adj w x→U.Adj w y→x=y)∧
       (∀v≠C i,min ((G.neighborSet v).ncard-1) (n/5)≤ ((G\U).neighborSet v).ncard)∧
       (n/5≤ ((G\U).neighborSet (C i)).ncard∨∀w∈W,∀x,U.Adj w x→x=C i))
   (s:Finset ℕ) (hs:s⊆B) (G:SimpleGraph (Fin n)) (t:ℕ)
   (ht:t+s.card≤r) (hd:Gᶜ.edgeSet.ncard+s.card*n≤r*n)
   (aZ:∀i∈s,∃A:Finset (Fin n),A.card=i-1∧
     (∀v∈A,G.Adj (C i) v)∧ (∀j∈s,C j≤C i→C j∉A)∧
     (∀v∈insert (C i) A,n/5≤ (G.neighborSet v).ncard+t)):
   ∃F:ℕ→SimpleGraph (Fin n),
     (∀k∈s,(∃f:Fin k↪Fin n,F k=(T k).map f)∧F k≤G)∧
     (s:Set ℕ).Pairwise (fun i j=>Disjoint (F i) (F j)):=by
 classical
 induction s using Finset.strongInductionOn generalizing G t with
 | _ s ih=>
   rcases s.eq_empty_or_nonempty with rfl | eb
   · exact ⟨fun _=> ⊥,by simp,by simp⟩
   obtain ⟨i,hi,dc⟩:=s.exists_min_image C eb
   let s':=s.erase i
   have ck:s'.card+1=s.card:=Finset.card_erase_add_one hi
   have aq:s'⊆s:=Finset.erase_subset ..
   have ax (j:ℕ) (hj:j∈s'):C j≠C i:=
     fun he=> (Finset.mem_erase.mp hj).1 (hc (hs (aq hj)) (hs hi) he)
   let W:=s'.image C
   obtain ⟨A,cx,ha,dj,cq⟩:=aZ i hi
   have dk:C i∉A:=dj i hi le_rfl
   have cb: (insert (C i) A).card=i:=by
     rw [Finset.card_insert_of_notMem dk,cx]
     have :=(hT i (hs hi)).2.1
     omega
   have hW:∀w∈W,n-r≤ (G.neighborSet w).ncard:=by
     intro w hw
     obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hw
     obtain ⟨A',ec,dT,_,_⟩:=aZ j (aq hj)
     have hh: (A':Set (Fin n))⊆G.neighborSet (C j):=fun x hx=>dT x hx
     have hbound:=Set.ncard_le_ncard hh
     rw [Set.ncard_coe_finset,ec] at hbound
     have :=(hT j (hs (aq hj))).2.2.2
     omega
   obtain ⟨f,hf,hle,cy,cR,bB⟩:=
     place i (hs hi) G (insert (C i) A) W (by omega) cb (Finset.mem_insert_self ..)
       (fun v hv ds=>ha v ((Finset.mem_insert.mp hv).resolve_left ds))
       (fun v hv=>by have :=cq v hv;omega)
       (Finset.card_image_le.trans (by omega)) (by
         intro hw
         obtain ⟨j,hj,heq⟩:=Finset.mem_image.mp hw
         exact ax j hj heq) hW
   let U:=(T i).map f
   have bz:∀j∈s',∃A':Finset (Fin n),A'.card=j-1∧
       (∀v∈A',(G\U).Adj (C j) v)∧ (∀k∈s',C k≤C j→C k∉A')∧
       (∀v∈insert (C j) A',n/5≤ ((G\U).neighborSet v).ncard+ (t+1)):=by
     intro j hj
     obtain ⟨P,hp,hP,ho,hg⟩:=aZ j (aq hj)
     have ef:=ho i hi (dc j (aq hj))
     have hw:C j∈W:=Finset.mem_image_of_mem C hj
     have link:∀x∈P,U.Adj (C j) x→G.Adj (C j) (C i):=by
       intro x _ hx
       obtain ⟨y,z,_,hy,_⟩:=(SimpleGraph.map_adj f _ ..).mp hx
       have aX:=hy▸hf y
       exact (ha _ ((Finset.mem_insert.mp aX).resolve_left (ax j hj))).symm
     obtain ⟨P',bK,bm,dH,cr⟩:=
       mZ G U (C i) (C j) P (n/5) ef hP link (cy _ hw)
         (bB.imp_right (fun H=>H _ hw))
     refine ⟨P',bK.trans hp,dH, ?_, ?_⟩
     · intro k hk ea aX
       exact (Finset.mem_insert.mp (bm aX)).elim (ax k hk) (ho k (aq hk) ea)
     · intro v hv
       by_cases he:v=C i
       · subst v
         have hh:=cr ((Finset.mem_insert.mp hv).resolve_left (Ne.symm (ax j hj)))
         omega
       · have cK:v∈insert (C j) P:=by
           rcases Finset.mem_insert.mp hv with h | h
           · exact Finset.mem_insert.mpr (.inl h)
           · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp (bm h)).resolve_left he)
         have h₁:=hg v cK
         have h₂:=cR v he
         change min ((G.neighborSet v).ncard-1) (n/5)≤ ((G\U).neighborSet v).ncard at h₂
         omega
   have edges:=k7 G U
   have cL:=gF (hT i (hs hi)).1 (hT i (hs hi)).2.2.1 f
   change U.edgeSet.ncard≤n at cL
   have e3: (G\U)ᶜ.edgeSet.ncard+s'.card*n≤r*n:=by
     rw [←ck,Nat.add_mul,one_mul] at hd
     omega
   obtain ⟨F,hF,cT⟩:=ih s' (Finset.erase_ssubset hi) (aq.trans hs)
     (G\U) (t+1) (by omega) e3 bz
   let F':=Function.update F i U
   have av:F' i=U:=Function.update_self ..
   have hold {j:ℕ} (hj:j≠i):F' j=F j:=Function.update_of_ne hj ..
   refine ⟨F', ?_, ?_⟩
   · intro k hk
     by_cases he:k=i
     · subst k
       exact ⟨⟨f,av⟩,av▸hle⟩
     · rw [hold he]
       have hh:=hF k (Finset.mem_erase.mpr ⟨he,hk⟩)
       exact ⟨hh.1,hh.2.trans sdiff_le⟩
   · intro j hj k hk aY
     by_cases aA:j=i
     · subst j
       rw [av,hold aY.symm]
       exact disjoint_sdiff_self_right.mono_right (hF k (Finset.mem_erase.mpr ⟨aY.symm,hk⟩)).2
     by_cases bs:k=i
     · subst k
       rw [av,hold aA]
       exact disjoint_sdiff_self_left.mono_left (hF j (Finset.mem_erase.mpr ⟨aA,hj⟩)).2
     rw [hold aA,hold bs]
     exact cT (Finset.mem_erase.mpr ⟨aA,hj⟩) (Finset.mem_erase.mpr ⟨bs,hk⟩) aY
lemma assemble {n:ℕ} {S:Set ℕ} {P B:Finset ℕ}
   (aq:∀i∈S,i∈P∨i∈B)
   (T: (k:ℕ)→SimpleGraph (Fin k)) (F H:ℕ→SimpleGraph (Fin n))
   (hF:∀i∈P,∃f:Fin i↪Fin n,F i=(T i).map f)
   (hp: (P:Set ℕ).Pairwise (fun i j=>Disjoint (F i) (F j)))
   (hH:∀i∈B,(∃f:Fin i↪Fin n,H i=(T i).map f)∧H i≤ (P.sup F)ᶜ)
   (hb: (B:Set ℕ).Pairwise (fun i j=>Disjoint (H i) (H j))):
   Erdos743.IsPacking n S T:=by
 classical
 let Q:=fun i=>if i∈P then F i else H i
 have ax (i:S):∃f:Fin i.val↪Fin n,Q i=(T i).map f:=by
   by_cases hi:i.val∈P
   · simpa [Q,hi] using hF i hi
   · simpa [Q,hi] using (hH i ((aq i i.property).resolve_left hi)).1
 choose f hf using ax
 refine ⟨fun i=>f i,fun i=> (f i).injective, ?_⟩
 intro i j hij
 rw [←hf i,←hf j,SimpleGraph.disjoint_edgeSet]
 have av {a b:ℕ} (ha:a∈P) (aA:b∈B):Disjoint (F a) (H b):=
   (disjoint_compl_right (a:=P.sup F)).mono (Finset.le_sup ha) (hH b aA).2
 by_cases hi:i.val∈P<;>by_cases hj:j.val∈P
 · simpa [Q,hi,hj] using hp hi hj hij.ne
 · simpa [Q,hi,hj] using av hi ((aq j j.property).resolve_left hj)
 · simpa [Q,hi,hj] using (av hj ((aq i i.property).resolve_left hi)).symm
 · simpa [Q,hi,hj] using
     hb ((aq i i.property).resolve_left hi) ((aq j j.property).resolve_left hj) hij.ne
lemma m7 {D n k:ℕ} (hD:0<D) (hn:2*D≤n) (hk:k≤n)
   (h: (n:ℝ)-1/ (2* (D:ℝ))*n<k):
   n<k+n/D:=by
 have aq:0<2* (D:ℝ):=by positivity
 have hs: ((n-k:ℕ):ℝ)< (n:ℝ)/ (2* (D:ℝ)):=by
   rw [Nat.cast_sub hk]
   rw [div_mul_eq_mul_div,one_mul] at h
   linarith
 have hm: (n-k)* (2*D)<n:=by exact_mod_cast (lt_div_iff₀ aq).mp hs
 rw [two_mul,Nat.mul_add] at hm
 have :n-k+1≤n/D:=(Nat.le_div_iff_mul_le hD).2 (by rw [Nat.add_mul,one_mul];omega)
 omega
set_option maxHeartbeats 1200000 in
theorem main:H1→H2→type_of%@Erdos743.erdos_743.variants.largest_trees:=by
 classical
 rintro ⟨L,D₁,hL,_,h₁⟩ h₂
 obtain ⟨D₂,_,h₂⟩:=h₂ L hL
 let D:=max 100 (max D₁ D₂)
 have cr:D₁≤D:=(le_max_left ..).trans (le_max_right ..)
 have cx:D₂≤D:=(le_max_right ..).trans (le_max_right ..)
 have cq:100≤D:=le_max_left ..
 have hD:0<D:=by omega
 refine ⟨1/ (2* (D:ℝ)),by positivity, ?_⟩
 filter_upwards [h₁,h₂,eventually_ge_atTop (2*D)] with n low high hn
 intro T hT
 let r:=n/D
 have aX:D*r≤n:=by simpa [r,Nat.mul_comm] using Nat.div_mul_le_self n D
 let S:Finset ℕ:=(Finset.Icc 2 n).filter (fun (k:ℕ)=> (n:ℝ)-1/ (2* (D:ℝ))*n<k)
 have hS {k:ℕ}:k∈S↔2≤k∧k≤n∧ (n:ℝ)-1/ (2* (D:ℝ))*n<k:=by
   simp [S,and_assoc]
 have aq (k:ℕ) (hk:k∈S):2≤k∧k≤n∧n<k+r:=
   ⟨(hS.mp hk).1,(hS.mp hk).2.1,m7 hD hn (hS.mp hk).2.1 (hS.mp hk).2.2⟩
 have aA (k:ℕ) (hk:k∈S): (T k).IsTree:=
   hT k (hS.mp hk).1 (hS.mp hk).2.1 (hS.mp hk).2.2
 let bs:=fun k=> (Finset.univ.filter (fun v=> (T k).degree v=1)).card≤n/L
 let P:=S.filter bs
 let B:=S.filter (fun k=>¬bs k)
 have aY:P∪B=S:=Finset.filter_union_filter_not_eq ..
 have bm:Disjoint P B:=Finset.disjoint_filter_filter_not ..
 have bB:P.card+B.card≤r:=by
   rw [←Finset.card_union_of_disjoint bm,aY]
   have cK:S⊆Finset.Ioc (n-r) n:=by
     intro k hk
     obtain ⟨_,cL,cR⟩:=aq k hk
     exact Finset.mem_Ioc.mpr ⟨by have :=(hS.mp hk).1;omega,cL⟩
   have av:=Finset.card_le_card cK
   rw [Nat.card_Ioc] at av
   exact av.trans tsub_tsub_le
 obtain ⟨F,C,hF,cb,hinj,cy,bK⟩:=
   low r ((Nat.mul_le_mul_right r cr).trans aX) P B bm
     (aY▸aq) T (fun k hk=> ⟨aA k (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩)
 let G:=(P.sup F)ᶜ
 have hB (i:ℕ) (hi:i∈B): (T i).IsTree∧2≤ i∧i≤n∧n< i+r:=
   ⟨aA i (Finset.mem_filter.mp hi).1,aq i (Finset.mem_filter.mp hi).1⟩
 have bz:Gᶜ.edgeSet.ncard+B.card*n≤r*n:=by
   have bound:=lI P F (fun i hi=>by
     obtain ⟨f,hf⟩:=hF i hi
     rw [hf]
     have ax:=(Finset.mem_filter.mp hi).1
     exact gF (aA i ax) (aq i ax).2.1 f)
   simpa only [G,compl_compl,Nat.add_mul] using
     (calc (P.sup F).edgeSet.ncard+B.card*n≤P.card*n+B.card*n:=by omega
           _≤r*n:=by simpa only [Nat.add_mul] using Nat.mul_le_mul_right n bB)
 obtain ⟨H,hH,ck⟩:=kJ ((Nat.mul_le_mul_right r cq).trans aX)
   B C hinj T hB (fun i hi G' A W=>high r i ((Nat.mul_le_mul_right r cx).trans aX)
     (hB i hi).2.1 (hB i hi).2.2.1 (hB i hi).2.2.2 (T i) (hB i hi).1
     (lt_of_not_ge (Finset.mem_filter.mp hi).2) G' (C i) A W)
   B Finset.Subset.rfl G 0 (by omega) bz (by
     intro i hi
     obtain ⟨A,hA,av⟩:=Finset.exists_subset_card_eq (bK i hi)
     refine ⟨A,av,fun v hv=> (Finset.mem_filter.mp (hA hv)).2.1,
       ?_,fun v _=>by simpa only [Nat.add_zero] using cy v⟩
     intro j _ hle ax
     exact (not_lt_of_ge hle) (Finset.mem_filter.mp (hA ax)).2.2)
 apply assemble (P:=P) (B:=B) _ T F H hF cb hH ck
 intro k hk
 apply Finset.mem_union.mp
 rw [aY]
 exact hS.mpr hk
end OMA.cQ
end
section
namespace Erdos743
theorem b2 {V:Type*} (G:SimpleGraph V) (v:V) [Fintype (G.neighborSet v)]:
   G.degree v=(G.neighborSet v).ncard:=(Set.ncard_eq_toFinset_card' _).symm
theorem br {V:Type*} (G:SimpleGraph V) [Fintype G.edgeSet]:
   G.edgeFinset.card=G.edgeSet.ncard:=(Set.ncard_eq_toFinset_card' _).symm
theorem cm {U V:Type*} {T:SimpleGraph U} {e:U↪V} {u v:V}
   (h: (T.map e).Adj u v):u∈Set.range e:=by
 obtain ⟨x,_,_,hx,_⟩:=(SimpleGraph.map_adj ..).mp h
 exact ⟨x,hx⟩
end Erdos743
namespace aV.aU
open scoped Classical
variable {n:ℕ}
noncomputable def bC (G:SimpleGraph (Fin n)) (v:Fin n):Finset (Fin n):=
 Finset.univ.filter fun w=>G.Adj v w∧v<w
noncomputable def a9 (G:SimpleGraph (Fin n)) (v:Fin n):ℕ:=
 (bC G v).card
@[simp] theorem bt {G:SimpleGraph (Fin n)} {v w:Fin n}:
   w∈bC G v↔G.Adj v w∧v<w:=by simp [bC]
end aV.aU
namespace Erdos743.b6
open scoped Classical
open SimpleGraph aV.aU
variable {n r:ℕ}
noncomputable def aQ (aq:Finset (Fin r)):
   Fin ( (Finset.univ\aq).card)↪o Fin r:=
 (Finset.univ\aq).orderEmbOfFin rfl
noncomputable def bj (aq:Finset (Fin r)):
   Fin aq.card↪o Fin r:=aq.orderEmbOfFin rfl
@[simp] theorem iL (aq:Finset (Fin r))
   (i:Fin ((Finset.univ\aq).card)):aQ aq i∈Finset.univ\aq:=by
 exact Finset.orderEmbOfFin_mem _ _ _
@[simp] theorem lR (aq:Finset (Fin r)) (i:Fin aq.card):
   bj aq i∈aq:=by
 exact Finset.orderEmbOfFin_mem _ _ _
theorem n9 (aq:Finset (Fin r)):
   Finset.univ.image (aQ aq)=Finset.univ\aq:=by
 exact Finset.image_orderEmbOfFin_univ _ rfl
theorem nc (aq:Finset (Fin r)):
   Finset.univ.image (bj aq)=aq:=by
 exact Finset.image_orderEmbOfFin_univ _ rfl
theorem dY {α:Type*} [LinearOrder α] (S:Finset α) (a:α):
   (S.filter (· <a)).card=
     (Finset.univ.filter fun i=>S.orderEmbOfFin rfl i<a).card:=by
 classical
 conv_lhs=>rw [←Finset.image_orderEmbOfFin_univ S rfl,Finset.filter_image]
 exact Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective
lemma dZ {α:Type*} [LinearOrder α] (S:Finset α) (i:Fin S.card):
   (S.filter fun v=>v<S.orderEmbOfFin rfl i).card=i.val:=by
 rw [dY]
 have interval:Finset.univ.filter (· < i)=Finset.Iio i:=by ext;simp
 simp only [OrderEmbedding.lt_iff_lt,interval,Fin.card_Iio]
theorem iX {α:Type*} [LinearOrder α] (S:Finset α) (i:Fin S.card) (a:α):
   S.orderEmbOfFin rfl i<a↔i.val< (S.filter (· <a)).card:=by
 classical
 rw [dY]
 let f:=S.orderEmbOfFin rfl
 let P:=Finset.univ.filter fun j=>f j<a
 change f i<a↔i.val<P.card
 by_cases h:f i<a
 · have inc:Finset.Iic i⊆P:=fun j hj=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(f.monotone (Finset.mem_Iic.mp hj)).trans_lt h⟩
   exact iff_of_true h (by have :=Finset.card_le_card inc;rw [Fin.card_Iic] at this;omega)
 · have inc:P⊆Finset.Iio i:=fun j hj=>Finset.mem_Iio.mpr (f.lt_iff_lt.mp (((Finset.mem_filter.mp hj).2).trans_le (not_lt.mp h)))
   exact iff_of_false h (by have :=Finset.card_le_card inc;rw [Fin.card_Iio] at this;omega)
theorem gd (aq:Finset (Fin r)) (s:Fin r):
   s.val=
     (aq.filter fun x=>x<s).card+
       ((Finset.univ\aq).filter fun x=>x<s).card:=by
 have av:Disjoint (aq.filter (· <s)) ((Finset.univ\aq).filter (· <s)):=
   Finset.disjoint_sdiff.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
 have partition:aq.filter (· <s)∪ (Finset.univ\aq).filter (· <s)=Finset.Iio s:=by
   ext x;by_cases hx:x∈aq<;>simp [hx]
 rw [←Finset.card_union_of_disjoint av,partition,Fin.card_Iio]
theorem jD (S:Finset (Fin r)) (i:Fin S.card):
   i.val+ ((Finset.univ:Finset (Fin (Finset.univ\S).card)).filter
     fun j=>aQ S j<bj S i).card=(bj S i).val:=by
 have split:=gd S (bj S i)
 change _=(S.filter (· <S.orderEmbOfFin rfl i)).card+_ at split
 rw [dZ,dY] at split
 exact split.symm
theorem jy (G:SimpleGraph (Fin n)) (v:Fin n)
   (m order:ℕ) (aq:v.val+m≤n-order) (av:order≤n)
   (ax:a9 G v≤ m):order-1≤a9 Gᶜ v:=by
 have he:bC Gᶜ v=Finset.Ioi v\bC G v:=by
   ext w
   simp only [bt,SimpleGraph.compl_adj,Finset.mem_sdiff,Finset.mem_Ioi]
   grind [ne_of_lt]
 unfold a9 at *
 rw [he,Finset.card_sdiff_of_subset (fun w hw=>Finset.mem_Ioi.mpr (bt.mp hw).2),Fin.card_Ioi]
 omega
end Erdos743.b6
namespace Erdos743.aE
open b6
open scoped Classical
variable {n m:ℕ}
def ar (n l h:ℕ):Finset (Fin n):=Finset.univ.filter fun x=>l≤x.val∧x.val<h
@[simp] lemma a4 {x:Fin n} {l h:ℕ}:x∈ar n l h↔l≤x.val∧x.val<h:=by simp [ar]
lemma bq (l h:ℕ) (hn:h≤n): (ar n l h).card=h-l:=by
 rw [←Nat.card_Ico l h]
 apply Finset.card_bij (fun v _=>v.val)
 · intro v hv;exact Finset.mem_Ico.mpr (a4.mp hv)
 · intro a _ b _ hab;exact Fin.ext hab
 · intro a ha;obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp ha
   exact ⟨⟨a,lt_of_lt_of_le hi hn⟩,a4.mpr ⟨lo,hi⟩,rfl⟩
lemma join {l h:ℕ} (lh:l≤h):ar n l h∪ar n h n=ar n l n:=by
 ext x;simp only [Finset.mem_union,a4];have :=x.isLt;omega
noncomputable def aa (S:Finset (Fin m)) (j:Fin (Finset.univ\S).card):ℕ:=
 (S.filter fun v=>v<aQ S j).card
lemma n0 (S:Finset (Fin m)) (j:Fin (Finset.univ\S).card):aa S j≤S.card:=
 Finset.card_filter_le ..
lemma rank_eq (S:Finset (Fin m)) (j:Fin (Finset.univ\S).card):
   (aQ S j).val=aa S j+j.val:=by
 exact (gd S (aQ S j)).trans
   (congrArg (aa S j+ ·) (dZ (Finset.univ\S) j))
private lemma lP {α:Type*} [LinearOrder α] (S:Finset α) {a b:α} (h:a≤b):
   S.filter (· <a)⊆S.filter (· <b):=by
 intro x hx;obtain ⟨hs,lt⟩:=Finset.mem_filter.mp hx
 exact Finset.mem_filter.mpr ⟨hs,lt_of_lt_of_le lt h⟩
lemma mQ (S:Finset (Fin m)):Monotone (aa S):=by
 intro i j hij;exact Finset.card_le_card (lP S ((aQ S).monotone hij))
lemma mz (S:Finset (Fin m)) (i:Fin (Finset.univ\S).card) (j:Fin S.card):
   aa S i≤j.val↔aQ S i<bj S j:=by
 have ne:aQ S i≠bj S j:=fun eq=> (Finset.mem_sdiff.mp (iL S i)).2 (eq▸lR S j)
 have h:=iX S j (aQ S i)
 change bj S j<aQ S i↔j.val<aa S i at h
 exact ⟨fun le=>lt_of_le_of_ne (not_lt.mp fun lt=> (h.mp lt).not_ge le) ne,
   fun lt=>not_lt.mp fun hj=>lt.asymm (h.mpr hj)⟩
def center (S:Finset (Fin m)) (hs:S.card≤n):Fin S.card↪Fin n:=Fin.castLEEmb hs
noncomputable def aN (n:ℕ) (S:Finset (Fin m)) (i:Fin (Finset.univ\S).card):=ar n (aa S i) S.card
def a2 (n:ℕ) (S:Finset (Fin m)):=ar n S.card n
lemma fh (S:Finset (Fin m)) (hm:m≤n) (i:Fin (Finset.univ\S).card):
   (aN n S i∪a2 n S).card=n- (aQ S i).val+i.val:=by
 rw [aN,a2,join (n0 S i),bq _ _ le_rfl]
 have :=rank_eq S i;have :=(aQ S i).isLt;omega
lemma dv (S:Finset (Fin m)):Antitone (aN n S):=by
 intro i j hij v hv;exact a4.mpr ⟨(mQ S hij).trans (a4.mp hv).1,(a4.mp hv).2⟩
def slots (n s:ℕ) (i:Fin s):=ar n (n-20*s+20*i.val) (n-20*s+20*i.val+20)
def aM (n s:ℕ):=ar n (n-20*s) n
lemma slots_card {s:ℕ} (aq:20*s≤n) (i:Fin s): (slots n s i).card=20:=by
 have :=i.isLt;rw [slots,bq _ _ (by omega)];omega
lemma d0 {s:ℕ} {i j:Fin s} (ne:i≠j):Disjoint (slots n s i) (slots n s j):=by
 apply Finset.disjoint_left.mpr;intro x hi hj
 obtain ⟨l,h⟩:=a4.mp hi;obtain ⟨l',h'⟩:=a4.mp hj;exact ne (Fin.ext (by omega))
lemma mc {s:ℕ} (aq:20*s≤n):Finset.univ.biUnion (slots n s)=aM n s:=by
 ext x;rw [Finset.mem_biUnion,aM,a4]
 constructor
 · rintro ⟨i,_,hi⟩;have :=(a4.mp hi).1;exact ⟨by omega,x.isLt⟩
 · rintro ⟨lo,hi⟩;let k:=(x.val-(n-20*s))/20
   have hk:k<s:=by dsimp [k];omega
   exact ⟨⟨k,hk⟩,Finset.mem_univ _,a4.mpr (by dsimp [k];omega)⟩
end Erdos743.aE
namespace Erdos743.bP
open Finset SimpleGraph
open b6 (aQ bj)
open scoped Classical
variable {n r:ℕ}
abbrev aw (S:Finset (Fin r)):=Fin (univ\S).card
noncomputable def d4 (S:Finset (Fin r)) (i:Fin S.card):ℕ:=
 (univ.filter fun j:aw S=>aQ S j<bj S i).card
end Erdos743.bP
namespace c0
open SimpleGraph
variable {U V:Type*} {T:SimpleGraph U}
theorem e5 (ht:T.IsTree) (r:U) {v w:U} (h:T.Adj v w):
   T.dist r w=T.dist r v+1∨T.dist r v=T.dist r w+1:=by
 classical
 obtain ⟨p,hp⟩:=ht.connected.exists_walk_length_eq_dist r v
 obtain ⟨q,hq⟩:=ht.connected.exists_walk_length_eq_dist r w
 have pp:=p.isPath_of_length_eq_dist hp
 have qq:=q.isPath_of_length_eq_dist hq
 by_cases hv:v∈q.support
 · left
   rw [←hp,←hq,ht.isAcyclic.path_concat pp qq h hv,Walk.length_concat]
 · right
   have hw:=ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pp qq h hv
   rw [←hp,←hq,ht.isAcyclic.path_concat qq pp h.symm hw,Walk.length_concat]
theorem dr (ht:T.IsTree) {r v:U} (hv:v≠r):
   ∃! w,T.Adj v w∧T.dist r w<T.dist r v:=by
 classical
 obtain ⟨p,hp⟩:=ht.connected.exists_walk_length_eq_dist r v
 have pp:=p.isPath_of_length_eq_dist hp
 have hn:¬p.Nil:=fun h=>hv h.eq.symm
 refine ⟨p.penultimate,⟨p.adj_penultimate hn |>.symm, ?_⟩, ?_⟩
 · have hh:T.dist r p.penultimate≤p.reverse.tail.length:=by
     simpa [SimpleGraph.dist_comm,Walk.snd_reverse] using (T.dist_le p.reverse.tail)
   have av:=p.reverse.length_tail_add_one (by simpa using hn)
   have aX:p.reverse.tail.length+1=T.dist r v:=by
     rw [Walk.length_reverse,hp] at av
     exact av
   omega
 · intro w ⟨aq,aY⟩
   obtain ⟨q,hq⟩:=ht.connected.exists_walk_length_eq_dist r w
   have qq:=q.isPath_of_length_eq_dist hq
   have aA:v∉q.support:=by
     intro ax
     have he:=congrArg Walk.length (ht.isAcyclic.path_concat pp qq aq ax)
     rw [Walk.length_concat,hp,hq] at he
     omega
   have hw:=ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pp qq aq aA
   exact ht.isAcyclic.eq_penultimate_of_adj_end pp aq hw
variable [Fintype U]
theorem jh (d:U→ℕ):∃e:U≃Fin (Fintype.card U),∀ {x y},d x<d y→e x<e y:=by
 classical
 let aq:=Fintype.equivFin U
 let key (x:U):ℕ×ₗ Fin (Fintype.card U):=toLex (d x,aq x)
 let _:LinearOrder U:=LinearOrder.lift' key fun x y eq=>
   aq.injective (congrArg (fun k:ℕ×ₗ Fin (Fintype.card U)=> (ofLex k).2) eq)
 let e:=(Fintype.orderIsoFinOfCardEq U rfl).symm
 exact ⟨e.toEquiv,fun h=>e.strictMono (show key _<key _ from Prod.Lex.toLex_lt_toLex.mpr (.inl h))⟩
theorem mW {T:SimpleGraph U} (ht:T.IsTree) (t:U):
   ∃e:U≃Fin (Fintype.card U),(e t).val=0∧
     ∀ {x y},T.Adj x y→ (e y<e x↔T.dist t y<T.dist t x):=by
 obtain ⟨e,mono⟩:=jh (T.dist t)
 obtain ⟨y,ey⟩:=e.surjective ⟨0,(e t).isLt.pos⟩
 refine ⟨e, ?_,fun {x y} a=> ⟨fun h=> ?_,fun h=>mono h⟩⟩
 · by_contra ne
   have ny:y≠t:=fun hy=>ne (hy▸congrArg Fin.val ey)
   have lt:T.dist t t<T.dist t y:=by
     rw [dist_self]
     exact Nat.pos_of_ne_zero (fun h=>ny (ht.connected.dist_eq_zero_iff.mp h).symm)
   have h:=mono lt
   rw [ey] at h
   exact (Nat.not_lt_zero _ h)
 · rcases e5 ht t a with step | step
   · exact (h.asymm (mono (by omega))).elim
   · omega
end c0
namespace Erdos743.c8
variable {V:Type*} (G:SimpleGraph V)
open SimpleGraph
theorem dK {K:Set V} (C:G.ComponentCompl K):
   (Subtype.val: (Kᶜ:Set V)→V) '' ConnectedComponent.supp C=(C:Set V):=by
 ext v
 exact ⟨fun ⟨a,h,e⟩=>e▸ ⟨a.property,h⟩,fun ⟨h,e⟩=> ⟨⟨v,h⟩,e,rfl⟩⟩
theorem cS {K:Set V} (L:Set K)
   (hL: ((G.induce K).induce L).Connected):
   (G.induce (Subtype.val '' L)).Connected:=by
 let f: (G.induce K).induce L→g G.induce (Subtype.val '' L):=
   ⟨fun x=> ⟨x.val.val,x.val,x.property,rfl⟩,fun h=>h⟩
 exact hL.map f (by rintro ⟨v,a,ha,rfl⟩;exact ⟨⟨a,ha⟩,rfl⟩)
private theorem jt (ht:G.IsAcyclic) {S U:Set V}
   (hS: (G.induce S).Preconnected) (hU: (G.induce U).Preconnected)
   (hd:Disjoint S U) {x x' y y':V} (hx:x∈S) (av:x'∈S)
   (hy:y∈U) (aA:y'∈U) (he:G.Adj x y) (ax:G.Adj x' y'):
   x'=x∧y'=y:=by
 let D:=G.deleteEdges {s(x,y)}
 have side {A:Set V} {a b:A} (h: (G.induce A).Reachable a b) (a2:x∉A∨y∉A):
     D.Reachable a.val b.val:=by
   let f:G.induce A→g D:=⟨Subtype.val,fun {u v} e=>deleteEdges_adj.mpr ⟨e,fun aq=>by
     rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp aq) with ⟨ex,ey⟩ | ⟨ey,ex⟩<;>
       exact a2.elim (fun hn=>hn (ex▸Subtype.property _)) (fun hn=>hn (ey▸Subtype.property _))⟩⟩
   exact h.map f
 by_contra n
 have e:D.Adj x' y':=deleteEdges_adj.mpr ⟨ax,fun aq=>
   (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp aq)).elim n fun h=>
     Set.disjoint_left.mp hd (h.1▸av) hy⟩
 exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht he)
   ((side (hS ⟨x,hx⟩ ⟨x',av⟩) (.inr fun h=>Set.disjoint_left.mp hd h hy)).trans
     (e.reachable.trans (side (hU ⟨y',aA⟩ ⟨y,hy⟩) (.inl (Set.disjoint_left.mp hd hx)))))
theorem dQ {K:Set V} (C:G.ComponentCompl K) (ht:G.IsAcyclic)
   (hK: (G.induce K).Preconnected) {a b x y:V} (ha:a∈K) (hb:b∈K)
   (hx:x∈C) (hy:y∈C) (aq:G.Adj a x) (av:G.Adj b y):b=a∧y=x:=by
 have hc:=cS G (ConnectedComponent.supp C) C.connected_toSimpleGraph
 rw [dK G C] at hc
 exact jt G ht hK hc.preconnected C.disjoint_right ha hb hx hy aq av
def bo (s:V) (S:Set (G.ComponentCompl {s})):Set V:=
 insert s {v | ∃C∈S,v∈C}
theorem c5 (s:V) (S:Set (G.ComponentCompl {s})) {v:V} (h:v∉ ({s}:Set V)):
   v∈bo G s S↔G.componentComplMk h∈S:=by
 refine ⟨?_,fun hv=>Or.inr ⟨_,hv,G.componentComplMk_mem h⟩⟩
 rintro (hs | ⟨C,hc,hv⟩)
 · exact (h hs).elim
 · rw [show G.componentComplMk h=C from hv.choose_spec]
   exact hc
theorem eM (s:V) (S:Set (G.ComponentCompl {s}))
   {u v:V} (hu:u∈bo G s S) (hn:u∉ ({s}:Set V))
   (hm:v∉ ({s}:Set V)) (adj:G.Adj u v):v∈bo G s S:=by
 obtain rfl | ⟨C,hC,h⟩:=hu
 · exact (hn (Set.mem_singleton _)).elim
 · exact Or.inr ⟨C,hC,ComponentCompl.mem_of_adj _ _ h hm adj⟩
theorem eE (hG:G.Connected) (s:V) (S:Set (G.ComponentCompl {s})):
   (G.induce (bo G s S)).Connected:=by
 apply G.induce_connected_of_patches s (Or.inl rfl)
 rintro v (hv | ⟨C,hC,hv⟩)
 · subst v
   exact ⟨{s},Set.singleton_subset_iff.mpr (Or.inl rfl),rfl,rfl,.refl _⟩
 obtain ⟨⟨x,y⟩,hx,hy,e⟩:=C.exists_adj_boundary_pair hG.preconnected (Set.singleton_nonempty s)
 have ys:y=s:=Set.mem_singleton_iff.mp hy
 subst y
 have hc:=cS G (ConnectedComponent.supp C) C.connected_toSimpleGraph
 rw [dK G C] at hc
 refine ⟨insert s (C:Set V),(fun _ h=>h.imp_right fun hv=> ⟨C,hC,hv⟩),Or.inl rfl,Or.inr hv, ?_⟩
 exact (connected_induce_union (s:={s}) .of_subsingleton hc.preconnected (Set.mem_singleton s) hx e.symm) _ _
theorem gQ {K A:Set V} (C:G.ComponentCompl K) {v:V} (hv:v∈C) (ha:v∈A)
   (closed:∀⦃x y⦄,x∉K→y∉K→x∈A→G.Adj x y→y∈A): (C:Set V)⊆A:=by
 let f:G.ComponentCompl K→Prop:=ComponentCompl.lift (fun {x} _=>x∈A)
   (fun {_ _} hx hy e=>propext ⟨fun h=>closed hx hy h e,fun h=>closed hy hx h e.symm⟩)
 rintro w ⟨_,ew⟩
 exact (congrArg f (ew.trans hv.choose_spec.symm)).mpr ha
theorem g1 [Fintype V] (hG:G.Connected)
   (A:Finset V) (hA: (G.induce (A:Set V)).Connected)
   (k:ℕ) (aX:A.card≤k) (hk:k≤Fintype.card V):
   ∃B:Finset V,A⊆B∧B.card=k∧
     (G.induce (B:Set V)).Connected:=by
 classical
 have aq (d:ℕ) (A:Finset V) (hd:A.card+d=k) (hc: (G.induce (A:Set V)).Connected):
     ∃B:Finset V,A⊆B∧B.card=k∧ (G.induce (B:Set V)).Connected:=by
   induction d generalizing A with
   | zero=>exact ⟨A,le_rfl,by omega,hc⟩
   | succ d ih=>
     obtain ⟨x,-,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card
       (show A.card<Fintype.card V by omega)
     obtain ⟨a⟩:=hc.nonempty
     let C:=G.componentComplMk (K:=(A:Set V)) hx
     obtain ⟨⟨z,y⟩,hz,hy,adj⟩:=C.exists_adj_boundary_pair hG.preconnected ⟨a.val,a.property⟩
     have hI: (G.induce ((insert z A:Finset V):Set V)).Connected:=by
       rw [Finset.coe_insert]
       exact connected_induce_union (s:={z}) (v:=z)
         .of_subsingleton hc.preconnected (Set.mem_singleton z) hy adj
     have hn:z∉A:=ComponentCompl.notMem_of_mem hz
     obtain ⟨B,av,aA,ax⟩:=ih (insert z A) (by rw [Finset.card_insert_of_notMem hn];omega) hI
     exact ⟨B,(Finset.subset_insert z A).trans av,aA,ax⟩
 exact aq (k-A.card) A (by omega) hA
theorem eJ [Finite V] (hG:G.IsTree) (t:V) (m:ℕ)
   (hm:1≤ m) (bz:m<Nat.card V):
   ∃ (s:V) (A B:Set V),t∈B∧
     m<A.ncard∧A.ncard≤2*m∧
     (G.induce A).Connected∧ (G.induce B).Connected∧
     A∪B=Set.univ∧A∩B={s}∧
     ∀⦃u v:V⦄,G.Adj u v→
       (u∈A∧v∈A)∨ (u∈B∧v∈B):=by
 classical
 let P (n:ℕ):=∃ (s:V) (S:Set (G.ComponentCompl {s})),
   t∉bo G s S\ {s}∧ (bo G s S).ncard=n∧m<n
 have aX:bo G t Set.univ=Set.univ:=by
   ext v
   by_cases h:v∈ ({t}:Set V)
   · exact iff_of_true (Or.inl h) trivial
   · simp [c5 G t Set.univ h]
 have hP:∃n,P n:=⟨Nat.card V,t,Set.univ,by simp,by simp [aX],bz⟩
 obtain ⟨s,S,ht,card,bm⟩:=Nat.find_spec hP
 let A:=bo G s S
 let B:=bo G s Sᶜ
 have aA:m<A.ncard:=card▸bm
 have min {x} {I} (bK:t∉bo G x I\ {x}) (aY:bo G x I⊂A):
     (bo G x I).ncard≤ m:=by
   by_contra! h
   exact (Nat.find_min' hP ⟨x,I,bK,rfl,h⟩).not_gt (card▸Set.ncard_lt_ncard aY)
 have small (C:G.ComponentCompl {s}) (hC:C∈S): (C:Set V).ncard≤ m:=by
   obtain ⟨⟨x,y⟩,hx,hy,e⟩:=C.exists_adj_boundary_pair hG.connected.preconnected (Set.singleton_nonempty s)
   have ys:y=s:=Set.mem_singleton_iff.mp hy
   subst y
   let I:Set (G.ComponentCompl {x}):={D | (D:Set V)⊆C}
   have eq:bo G x I=(C:Set V):=by
     ext v
     constructor
     · rintro (rfl | ⟨D,hD,hv⟩)
       · exact hx
       · exact hD hv
     · intro hv
       by_cases hn:v∈ ({x}:Set V)
       · exact Or.inl hn
       · refine Or.inr ⟨G.componentComplMk hn,gQ G _ (G.componentComplMk_mem hn) hv ?_,
           G.componentComplMk_mem hn⟩
         intro a b ha _ ax av
         by_contra nb
         have bs:b=s:=by
           by_contra ne
           exact nb (ComponentCompl.mem_of_adj a b ax ne av)
         subst b
         exact ha ((dQ G C hG.isAcyclic .of_subsingleton (Set.mem_singleton s)
           (Set.mem_singleton s) hx ax e.symm av.symm).2)
   have sub: (C:Set V)⊆A:=fun _ hv=>Or.inr ⟨C,hC,hv⟩
   rw [←eq]
   exact min (fun h=>ht ⟨sub (eq▸h.1),ComponentCompl.notMem_of_mem (eq▸h.1)⟩)
     (lt_of_le_not_ge (eq.symm▸sub) (fun h=>ComponentCompl.notMem_of_mem (eq▸h (Or.inl rfl)) (Set.mem_singleton s)))
 have upper:A.ncard≤2*m:=by
   have nz:∃v∈A,v∉ ({s}:Set V):=by
     by_contra! h
     have low:=Set.ncard_le_ncard h
     rw [Set.ncard_singleton] at low
     omega
   obtain ⟨v,hv,hn⟩:=nz
   let C:=G.componentComplMk hn
   have hC:C∈S:=(c5 G s S hn).mp hv
   let J:=S\ {C}
   have sub:bo G s J⊆A:=by
     rintro w (rfl | ⟨D,hD,h⟩)
     · exact Or.inl rfl
     · exact Or.inr ⟨D,hD.1,h⟩
   have low:=min (I:=J) (fun h=>ht ⟨sub h.1,h.2⟩)
     (lt_of_le_not_ge sub (fun h=> ((c5 G s J hn).mp (h hv)).2 rfl))
   have cover:A⊆ (C:Set V)∪bo G s J:=by
     rintro w (h | ⟨D,hD,hw⟩)
     · exact Or.inr (Or.inl h)
     by_cases eq:D=C
     · exact Or.inl (eq▸hw)
     · exact Or.inr (Or.inr ⟨D,⟨hD,eq⟩,hw⟩)
   have bound:=(Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
   have sz:=small C hC
   omega
 have aq (v:V):v∈A∨v∈B:=by
   by_cases h:v∈ ({s}:Set V)
   · exact Or.inl (Or.inl h)
   exact (em (G.componentComplMk h∈S)).imp
     (c5 G s S h).mpr (c5 G s Sᶜ h).mpr
 have bB:t∈B:=by
   by_cases h:t∈ ({s}:Set V)
   · exact Or.inl h
   · exact (aq t).resolve_left (fun ha=>ht ⟨ha,h⟩)
 have inter:A∩B={s}:=by
   ext v
   change (v∈bo G s S∧v∈bo G s Sᶜ)↔v∈ ({s}:Set V)
   by_cases hv:v∈ ({s}:Set V)
   · exact iff_of_true ⟨Or.inl hv,Or.inl hv⟩ hv
   · simp [c5 G s S hv,c5 G s Sᶜ hv,hv]
 refine ⟨s,A,B,bB,aA,upper,eE G hG.connected s S,
   eE G hG.connected s Sᶜ,Set.eq_univ_iff_forall.mpr aq,inter,?_⟩
 intro u v e
 by_cases hu:u∈ ({s}:Set V)
 · exact (aq v).imp (fun h=> ⟨Or.inl hu,h⟩) (fun h=> ⟨Or.inl hu,h⟩)
 by_cases hv:v∈ ({s}:Set V)
 · exact (aq u).imp (fun h=> ⟨h,Or.inl hv⟩) (fun h=> ⟨h,Or.inl hv⟩)
 exact (aq u).imp (fun h=> ⟨h,eM G s S h hu hv e⟩)
   (fun h=> ⟨h,eM G s Sᶜ h hu hv e⟩)
theorem g3 [Finite V] {S:Set V} (hS: (G.induce S).IsTree)
   (t:S) (m:ℕ) (hm:1≤ m) (aq:m<S.ncard):
   ∃ (s:V) (A B:Set V),t.val∈B∧A⊆S∧B⊆S∧
     m<A.ncard∧A.ncard≤2*m∧
     (G.induce A).Connected∧ (G.induce B).Connected∧
     A∪B=S∧A∩B={s}∧
     ∀⦃u v⦄,u∈S→v∈S→G.Adj u v→
       (u∈A∧v∈A)∨ (u∈B∧v∈B):=by
 obtain ⟨s,A,B,ht,hl,hr,hA,hB,hu,hi,he⟩:=
   eJ (G.induce S) hS t m hm aq
 have subset (Z:Set S):Subtype.val '' Z⊆S:=by rintro _ ⟨v,_,rfl⟩;exact v.property
 refine ⟨s.val,Subtype.val '' A,Subtype.val '' B,Set.mem_image_of_mem _ ht,subset A,subset B, ?_, ?_,
   cS G A hA,cS G B hB, ?_, ?_, ?_⟩
 · rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
 · rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
 · rw [←Set.image_union,hu,Set.image_univ,Subtype.range_coe]
 · rw [←Set.image_inter Subtype.val_injective,hi,Set.image_singleton]
 · intro u v hu hv adj
   have h (u:S) (v:S) (Z:Set S) (hz:u∈Z∧v∈Z):
       u.val∈Subtype.val '' Z∧v.val∈Subtype.val '' Z:=
     ⟨Set.mem_image_of_mem _ hz.1,Set.mem_image_of_mem _ hz.2⟩
   exact (he (show (G.induce S).Adj ⟨u,hu⟩ ⟨v,hv⟩ from adj)).imp (h ⟨u,hu⟩ ⟨v,hv⟩ A) (h ⟨u,hu⟩ ⟨v,hv⟩ B)
theorem l6 [Finite V] (hG:G.IsTree) (m₁ m₂:ℕ)
   (aY:1≤ m₁) (bm:1≤ m₂) (cR:2*m₁+m₂≤Nat.card V):
   ∃ (s₁ s₂:V) (A B R:Set V),
     m₁<A.ncard∧A.ncard≤2*m₁∧
     m₂<B.ncard∧B.ncard≤2*m₂∧
     (G.induce A).Connected∧ (G.induce B).Connected∧ (G.induce R).Connected∧
     A∪ (B∪R)=Set.univ∧
     A∩R={s₁}∧B∩R={s₂}∧A∩B⊆ ({s₁}:Set V)∩ {s₂}∧
     ∀⦃u v:V⦄,G.Adj u v→ (u∈A∧v∈A)∨ (u∈B∧v∈B)∨
       (u∈R∧v∈R):=by
 obtain ⟨t⟩:=hG.connected.nonempty
 obtain ⟨s,A,K,-,ha,cq,bB,cb,aq,hint,he⟩:=
   eJ G hG t m₁ aY (by omega)
 have av:s∈A∩K:=hint.symm▸Set.mem_singleton _
 have hsum:=Set.ncard_union_add_ncard_inter A K
 rw [aq,hint,Set.ncard_univ,Set.ncard_singleton] at hsum
 obtain ⟨r,B,R,ax,hB,hR,hb,cr,bK,ck,hu,hi,cx⟩:=
   g3 G ⟨cb,hG.isAcyclic.induce K⟩ ⟨s,av.2⟩ m₂ bm (by omega)
 have bz:A∩R={s}:=
   Set.Subset.antisymm (hint▸Set.inter_subset_inter_right A hR)
     (Set.singleton_subset_iff.mpr ⟨av.1,ax⟩)
 have bs:A∩B⊆ ({s}:Set V)∩ {r}:=by
   rintro v ⟨cK,aA⟩
   have aX:v=s:=Set.mem_singleton_iff.mp (hint▸And.intro cK (hB aA))
   exact ⟨aX,hi▸And.intro aA (aX▸ax)⟩
 refine ⟨s,r,A,B,R,ha,cq,hb,cr,bB,bK,ck,hu.symm▸aq,bz,hi,bs, ?_⟩
 intro u v adj
 rcases he adj with h | ⟨cy,cL⟩
 · exact .inl h
 · exact .inr (cx cy cL adj)
structure lV (K:Set V) where
 root:V→K
 on_core:∀x (hx:x∈K),root x=⟨x,hx⟩
 exterior_eq:∀⦃x y⦄,x∉K→G.Adj x y→ root x=root y
 connect:∀x,∃p:G.Walk x (root x).val,∀y∈p.support,root y=root x
noncomputable def iS (hG:G.IsTree) (K:Set V)
   (hK: (G.induce K).Connected):lV G K:=by
 classical
 have ax:=Set.nonempty_coe_sort.mp hK.nonempty
 let witness (C:G.ComponentCompl K):=C.exists_adj_boundary_pair hG.connected.preconnected ax
 let e (C:G.ComponentCompl K):=(witness C).choose
 have he (C:G.ComponentCompl K):=(witness C).choose_spec
 let a (C:G.ComponentCompl K):K:=⟨(e C).2,(he C).2.1⟩
 let f (v:V):K:=if h:v∈K then ⟨v,h⟩ else a (G.componentComplMk h)
 have fixed (x) (hx:x∈K):f x=⟨x,hx⟩:=dif_pos hx
 have off {x:V} {C:G.ComponentCompl K} (hx:x∈C):f x=a C:=by
   obtain ⟨hn,eq⟩:=hx
   exact (dif_neg hn).trans (congrArg a eq)
 refine ⟨f,fixed, ?_, ?_⟩
 · intro x y hx av
   let C:=G.componentComplMk hx
   have aq:x∈C:=G.componentComplMk_mem hx
   by_cases hy:y∈K
   · rw [off aq,fixed y hy]
     exact Subtype.ext (dQ G C hG.isAcyclic hK.preconnected
       (he C).2.1 hy (he C).1 aq (he C).2.2.symm av.symm).1.symm
   · exact (off aq).trans (off (ComponentCompl.mem_of_adj x y aq hy av)).symm
 · intro x
   by_cases hx:x∈K
   · rw [fixed x hx]
     exact ⟨.nil,fun y hy=> (Walk.mem_support_nil_iff.mp hy).symm▸fixed x hx⟩
   let C:=G.componentComplMk hx
   have aq:x∈C:=G.componentComplMk_mem hx
   have hc:=cS G (ConnectedComponent.supp C) C.connected_toSimpleGraph
   rw [dK G C] at hc
   obtain ⟨q⟩:=hc ⟨x,aq⟩ ⟨(e C).1,(he C).1⟩
   let incl: (G.induce (C:Set V))→g G:=⟨Subtype.val,fun h=>h⟩
   let r:G.Walk x (e C).1:=q.map incl
   let p:G.Walk x (e C).2:=r.concat (he C).2.2
   refine ⟨p.copy rfl (congrArg Subtype.val (off aq)).symm, ?_⟩
   intro y hy
   have sup:p.support=q.support.map Subtype.val++ [(e C).2]:=
     (r.support_concat (he C).2.2).trans (congrArg (· ++ [(e C).2]) (Walk.support_map incl q))
   rw [Walk.support_copy,sup,List.mem_append,List.mem_singleton] at hy
   rcases hy with hy | rfl
   · obtain ⟨z,_,rfl⟩:=List.mem_map.mp hy
     exact (off z.property).trans (off aq).symm
   · exact (fixed _ (he C).2.1).trans (off aq).symm
end Erdos743.c8
namespace Erdos743.ab
open SimpleGraph
open scoped BigOperators
variable {U H:Type*} [Fintype U] [DecidableEq U]
structure a8 (T:SimpleGraph U) where
 first:Finset U
 second:Finset U
 remainder:Finset U
 firstRoot:first
 secondRoot:second
 firstTree: (T.induce (first:Set U)).IsTree
 secondTree: (T.induce (second:Set U)).IsTree
 cN: (T.induce (remainder:Set U)).IsTree
 cover:first∪ (second∪remainder)=Finset.univ
 firstInter:first∩remainder={firstRoot.val}
 secondInter:second∩remainder={secondRoot.val}
 endsInter:first∩second⊆ {firstRoot.val}∩ {secondRoot.val}
 edgeCover:∀⦃x y⦄,T.Adj x y→
   (x∈first∧y∈first)∨ (x∈second∧y∈second)∨
     (x∈remainder∧y∈remainder)
structure a8.dG {T:SimpleGraph U} (D:a8 T) (a b:ℕ):Prop where
 first:a<D.first.card∧D.first.card≤2*a
 second:b<D.second.card∧D.second.card≤2*b
theorem i9 (T:SimpleGraph U) (hT:T.IsTree) (m₁ m₂:ℕ)
   (h₁:1≤ m₁) (h₂:1≤ m₂) (hn:2*m₁+m₂≤Fintype.card U):
   ∃D:a8 T,D.dG m₁ m₂:=by
 classical
 obtain ⟨a,b,A,B,R,hA,aq,hB,av,aX,aY,bm,ax,ha,hb,hab,he⟩:=
   c8.l6 T hT m₁ m₂ h₁ h₂ (by simpa only [Nat.card_eq_fintype_card] using hn)
 lift A to Finset U using A.toFinite
 lift B to Finset U using B.toFinite
 lift R to Finset U using R.toFinite
 simp only [Set.ncard_coe_finset] at hA aq hB av
 have aA:a∈ (A:Set U)∩R:=ha.symm▸Set.mem_singleton a
 have bB:b∈ (B:Set U)∩R:=hb.symm▸Set.mem_singleton b
 exact ⟨⟨A,B,R,⟨a,aA.1⟩,⟨b,bB.1⟩,
   ⟨aX,hT.isAcyclic.induce _⟩,⟨aY,hT.isAcyclic.induce _⟩,⟨bm,hT.isAcyclic.induce _⟩,
   by exact_mod_cast ax,by exact_mod_cast ha,by exact_mod_cast hb,
   Finset.coe_subset.mp (by simpa only [Finset.coe_inter,Finset.coe_singleton] using hab),he⟩,⟨hA,aq⟩,⟨hB,av⟩⟩
omit [DecidableEq U] in
theorem gr [LinearOrder H] (T:SimpleGraph U) (hT:T.IsTree)
   (r:U) (B:Finset H) (hB:B.card=Fintype.card U):
   ∃f:U≃B,(∀b:B,b≤f r)∧
     ∀⦃x y z⦄,T.Adj x y→f x<f y→T.Adj x z→f x<f z→y=z:=by
 obtain ⟨e,zero,edge⟩:=c0.mW hT r
 let o:=B.orderIsoOfFin hB
 let f:=(e.trans Fin.revPerm).trans o.toEquiv
 refine ⟨f, ?_, ?_⟩
 · intro b
   change b≤o (e r).rev
   apply o.symm.le_iff_le.mp
   rw [o.symm_apply_apply,Fin.le_rev_iff]
   change (e r).val≤_
   simp [zero]
 · have closer {x y} (h:T.Adj x y) (hl:f x<f y):T.dist r y<T.dist r x:=by
     change o (e x).rev<o (e y).rev at hl
     rw [o.lt_iff_lt,Fin.rev_lt_rev] at hl
     exact (edge h).mp hl
   intro x y z xy hy xz hz
   have ne:x≠r:=by intro eq;simpa [eq] using closer xy hy
   obtain ⟨_,_,unique⟩:=c0.dr hT ne
   exact (unique y ⟨xy,closer xy hy⟩).trans (unique z ⟨xz,closer xz hz⟩).symm
theorem jx [LinearOrder H] (G:SimpleGraph H)
   (aA:∀ {x y z},G.Adj x y→x<y→G.Adj x z→x<z→y=z):
   G.IsAcyclic:=by
 classical
 intro v p hp
 let S:=p.support.toFinset
 have hS:S.Nonempty:=⟨v,List.mem_toFinset.mpr p.start_mem_support⟩
 let x:=S.min' hS
 have hx:x∈p.support:=List.mem_toFinset.mp (Finset.min'_mem S hS)
 let q:=p.rotate x hx
 have hq:q.IsCycle:=hp.rotate hx
 have av:=q.adj_snd hq.not_nil
 have aq:=(q.adj_penultimate hq.not_nil).symm
 have aX {y} (hy:y∈q.support):y∈S:=
   List.mem_toFinset.mpr ((p.mem_support_rotate_iff x hx).mp hy)
 have ax {y} (hy:y∈q.support) (bs:x≠y):x<y:=
   lt_of_le_of_ne (Finset.min'_le S y (aX hy)) bs
 have bm:q.snd∈q.support:=q.getVert_mem_support 1
 have aY:q.penultimate∈q.support:=
   List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq.not_nil)
 exact hq.snd_ne_penultimate (aA av (ax bm av.ne) aq (ax aY aq.ne))
section Families
variable {n:ℕ} {I:Type*} [Fintype I]
variable {S:I→Type*} [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
structure cW (T:∀i,SimpleGraph (S i))
   (W A:I→Finset (Fin n)) (X aq:Finset (Fin n)) (m₂:I→ℕ) where
 split:∀i,a8 (T i)
 sizes:∀i,(split i).dG ((W i).card+1) (m₂ i)
 embed:∀i,(split i).first↪Fin n
 reserve_mem:∀i,embed i (split i).firstRoot∈A i
 covers:∀i,W i⊆Finset.univ.map (embed i)
 within:∀i,Finset.univ.map (embed i)⊆W i∪X
 only_reserve:∀i,Finset.univ.map (embed i)∩aq={embed i (split i).firstRoot}
 pair_disjoint:∀i j,i≠j→Disjoint (Finset.univ.map (embed i)) (Finset.univ.map (embed j))
 source_unique:∀i⦃x y z: (split i).first⦄,
   (T i).Adj x.val y.val→embed i x<embed i y→
   (T i).Adj x.val z.val→embed i x<embed i z→y=z
variable {T:∀i,SimpleGraph (S i)} {W A:I→Finset (Fin n)}
variable {X allA:Finset (Fin n)} {m₂:I→ℕ}
namespace cW
variable (p:cW T W A X allA m₂)
omit [Fintype I] in
abbrev image (i:I):Finset (Fin n):=Finset.univ.map (p.embed i)
omit [Fintype I] in
abbrev aZ (i:I):Fin n:=p.embed i (p.split i).firstRoot
def mapped (i:I):SimpleGraph (Fin n):=
 ((T i).induce ((p.split i).first:Set (S i))).map (p.embed i)
def aJ:SimpleGraph (Fin n):=⨆i,p.mapped i
def ca:Finset (Fin n):=Finset.univ.biUnion p.image
omit [Fintype I] in
theorem mem_image (i:I) (x: (p.split i).first):p.embed i x∈p.image i:=
 Finset.mem_map_of_mem _ (Finset.mem_univ _)
omit [Fintype I] in
theorem d6 {i:I} {v w:Fin n} (edge: (p.mapped i).Adj v w):v∈p.image i∧w∈p.image i:=by
 obtain ⟨x,y,_,rfl,rfl⟩:=(map_adj _ _ _ _).mp edge
 exact ⟨p.mem_image i x,p.mem_image i y⟩
omit [Fintype I] in
theorem fu {x y:Fin n} (h:p.aJ.Adj x y):
   ∃ (i:I) (a b: (p.split i).first),
     (T i).Adj a.val b.val∧p.embed i a=x∧p.embed i b=y:=by
 obtain ⟨i,hi⟩:=iSup_adj.mp h
 exact ⟨i,(map_adj _ _ _ _).mp hi⟩
omit [Fintype I] in
private theorem j7 (i:I) (a: (p.split i).first) {y:Fin n}
   (h:p.aJ.Adj (p.embed i a) y): (p.mapped i).Adj (p.embed i a) y:=by
 obtain ⟨j,hj⟩:=iSup_adj.mp h
 by_cases eq:i=j
 · subst j;exact hj
 · exact (Finset.disjoint_left.mp (p.pair_disjoint i j eq) (p.mem_image i a) (p.d6 hj).1).elim
omit [Fintype I] in
open scoped Classical in
theorem degree_le (d:ℕ) (hd:∀i x,(T i).degree x≤d) (v:Fin n):
   p.aJ.degree v≤d:=by
 classical
 by_cases hv:v∈p.aJ.support
 · obtain ⟨w,h⟩:=hv
   obtain ⟨i,a,_,_,rfl,_⟩:=p.fu h
   have sub:p.aJ.neighborSet (p.embed i a)⊆ (p.mapped i).neighborSet (p.embed i a):=
     fun _ hy=>p.j7 i a hy
   have bound:=Set.ncard_le_ncard sub
   rw [mapped,neighborSet_map,Set.ncard_image_of_injective _ (p.embed i).injective] at bound
   have h:=Fintype.card_le_of_embedding ((Embedding.induce (G:=T i) (p.split i).first).mapNeighborSet a)
   simp only [card_neighborSet_eq_degree] at h
   rw [Erdos743.b2]
   exact bound.trans (by simpa only [Erdos743.b2] using h.trans (hd i a.val))
 · rw [(degree_eq_zero_iff_notMem_support ..).2 hv]
   exact Nat.zero_le _
theorem eV {x y:Fin n} (h:p.aJ.Adj x y):x∈p.ca:=by
 obtain ⟨i,a,b,_,rfl,_⟩:=p.fu h
 exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,p.mem_image i a⟩
theorem lS:p.ca.card=∑i,(p.split i).first.card:=by
 unfold ca
 rw [Finset.card_biUnion (fun i _ j _ h=>p.pair_disjoint i j h)]
 apply Finset.sum_congr rfl
 intro i _
 simp only [Finset.card_map,Finset.card_univ,Fintype.card_coe]
theorem kR:p.ca.card≤2*∑i,((W i).card+1):=by
 rw [p.lS,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro i _
 exact (p.sizes i).first.2
omit [Fintype I] in
theorem right_unique {x y z:Fin n} (av:p.aJ.Adj x y) (hy:x<y)
   (ax:p.aJ.Adj x z) (hz:x<z):y=z:=by
 obtain ⟨i,a,b,hab,rfl,rfl⟩:=p.fu av
 obtain ⟨x,c,aq,eq,rfl⟩:=(map_adj ..).mp (p.j7 i a ax)
 have aA:=(p.embed i).injective eq
 subst x
 exact congrArg (p.embed i) (p.source_unique i hab hy aq hz)
omit [Fintype I] in
open scoped Classical in
theorem f5 (x:Fin n):
   ((Finset.univ:Finset (Fin n)).filter fun y=>p.aJ.Adj x y∧x<y).card≤1:=by
 apply Finset.card_le_one.mpr
 intro y hy z hz
 have aq:=(Finset.mem_filter.mp hy).2
 have av:=(Finset.mem_filter.mp hz).2
 exact p.right_unique aq.1 aq.2 av.1 av.2
omit [Fintype I] in
theorem isAcyclic:p.aJ.IsAcyclic:=
 jx _ p.right_unique
end cW
theorem js (T:∀i,SimpleGraph (S i))
   (ht:∀i,(T i).IsTree) (W A:I→Finset (Fin n)) (X aq:Finset (Fin n))
   (m₂:I→ℕ) (cb:∀i,1≤ m₂ i)
   (cr:∀i,2* ((W i).card+1)+m₂ i≤Fintype.card (S i))
   (hW:∀i j,i≠j→Disjoint (W i) (W j))
   (aX:∀i,Disjoint (W i) X)
   (hA:∀i j,i≠j→Disjoint (A i) (A j))
   (cR:∀i,(A i).Nonempty) (cL:∀i,A i⊆aq)
   (bs:aq⊆X) (cy:∀x∉aq,∀a∈aq,x<a)
   (cq:∑i,((W i).card+1)≤ (X\aq).card):
   Nonempty (cW T W A X aq m₂):=by
 classical
 choose split sizes using fun i=>i9 (T i) (ht i) ((W i).card+1) (m₂ i) (by omega) (cb i) (cr i)
 have aY (i:I):=(sizes i).first
 let av (i:I):=(split i).first.card- ((W i).card+1)
 have ck:∑i,av i≤ (X\aq).card:=by
   apply le_trans (Finset.sum_le_sum ?_) cq
   intro i _
   have hi:=(aY i).2
   dsimp only [av]
   omega
 obtain ⟨e⟩:Nonempty ((Σ i,Fin (av i))↪ (X\aq:Finset (Fin n))):=
   Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] using ck)
 let U (i:I):=Finset.univ.map ((Function.Embedding.sigmaMk i).trans
   (e.trans (Function.Embedding.subtype _)))
 have hU (i:I):U i⊆X\aq:=by
   intro v hv
   obtain ⟨x,_,rfl⟩:=Finset.mem_map.mp hv
   exact (e ⟨i,x⟩).property
 have cT {i j:I} (ne:i≠j):Disjoint (U i) (U j):=by
   apply Finset.disjoint_left.mpr
   intro v hi hj
   obtain ⟨x,_,hx⟩:=Finset.mem_map.mp hi
   obtain ⟨y,_,hy⟩:=Finset.mem_map.mp hj
   exact ne (congrArg Sigma.fst (e.injective (Subtype.ext (hx.trans hy.symm))))
 have aA (i:I):U i⊆X:=(hU i).trans Finset.sdiff_subset
 choose a ha using cR
 have ax (i:I):a i∈aq:=cL i (ha i)
 have cx (i:I):a i∈X:=bs (ax i)
 let B (i:I):=insert (a i) (W i∪U i)
 have sep (i:I):Disjoint (W i∪U i) aq:=Finset.disjoint_union_left.mpr
   ⟨(aX i).mono_right bs,Finset.disjoint_left.mpr fun _ hx=> (Finset.mem_sdiff.mp (hU i hx)).2⟩
 have ay (i j:I):a i∉W j∪U j:=fun hx=>Finset.disjoint_left.mp (sep j) hx (ax i)
 have bK (i:I):B i∩aq={a i}:=by
   simp [B,Finset.insert_inter_of_mem (ax i),Finset.disjoint_iff_inter_eq_empty.mp (sep i)]
 have bB (i:I): (B i).card=Fintype.card ((split i).first:Set (S i)):=by
   change (insert (a i) (W i∪U i)).card=_
   rw [Finset.card_insert_of_notMem (ay i i),Finset.card_union_of_disjoint ((aX i).mono_right (aA i)),
     Finset.card_map,Finset.card_univ,Fintype.card_fin,
     show Fintype.card ((split i).first:Set (S i))=(split i).first.card from Fintype.card_coe _]
   have hi:=(aY i).1
   dsimp only [av]
   omega
 have bz (i:I):
     ∃f: (split i).first↪Fin n,Finset.univ.map f=B i∧
       f (split i).firstRoot=a i∧
       ∀⦃x y z⦄,(T i).Adj x.val y.val→f x<f y→
         (T i).Adj x.val z.val→f x<f z→y=z:=by
   obtain ⟨f,top,one⟩:=gr _ (split i).firstTree
     (split i).firstRoot (B i) (bB i)
   refine ⟨f.asEmbedding, ?_, ?_,one⟩
   · apply Finset.coe_injective
     rw [Finset.coe_map,Finset.coe_univ,Set.image_univ]
     exact f.asEmbedding_range
   · have cK:=(f (split i).firstRoot).property
     have dc:=top ⟨a i,Finset.mem_insert_self _ _⟩
     rcases Finset.mem_insert.mp cK with he | hm
     · exact he
     · have hnot:=Finset.disjoint_left.mp (sep i) hm
       exact (not_lt_of_ge dc (cy _ hnot _ (ax i))).elim
 choose f hf bm ho using bz
 refine ⟨{
   split:=split
   sizes:=sizes
   embed:=f
   reserve_mem:=fun i=>by rw [bm];exact ha i
   covers:= ?_
   within:= ?_
   only_reserve:=fun i=>by rw [hf,bm];exact bK i
   pair_disjoint:= ?_
   source_unique:=ho}⟩
 · intro i
   rw [hf]
   exact fun _ hx=>Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
 · intro i
   rw [hf]
   intro x hx
   rcases Finset.mem_insert.mp hx with rfl | hx
   · exact Finset.mem_union_right _ (cx i)
   · exact (Finset.mem_union.mp hx).elim (Finset.mem_union_left _)
       (fun hu=>Finset.mem_union_right _ (aA i hu))
 · intro i j hij
   rw [hf,hf]
   have hn:a i≠a j:=fun eq=>Finset.disjoint_left.mp (hA i j hij) (ha i) (eq.symm▸ha j)
   have cross (i j:I):=(aX i).mono_right (aA j)
   change Disjoint (insert (a i) (W i∪U i)) (insert (a j) (W j∪U j))
   rw [Finset.disjoint_insert_left,Finset.disjoint_insert_right]
   refine ⟨fun h=> (Finset.mem_insert.mp h).elim hn (ay i j),ay j i, ?_⟩
   exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hW i j hij,cross i j⟩,
     Finset.disjoint_union_right.mpr ⟨(cross j i).symm,cT hij⟩⟩
end Families
end Erdos743.ab
namespace Erdos743.aH
open b6 aE SimpleGraph
open scoped Classical BigOperators
variable {m h:ℕ} {S:Finset (Fin m)}
abbrev even (hp: (Finset.univ\S).card=2*h+1) (i:Fin h):Fin (Finset.univ\S).card:=
 ⟨2*i.val+1,by have :=i.isLt;omega⟩
abbrev next (hp: (Finset.univ\S).card=2*h+1) (i:Fin h):Fin (Finset.univ\S).card:=
 ⟨2*i.val+2,by have :=i.isLt;omega⟩
noncomputable def kind (n:ℕ) (S:Finset (Fin m)) (i:Fin (Finset.univ\S).card):=n-(aQ S i).val
noncomputable def block (n:ℕ) (S:Finset (Fin m)) (hp: (Finset.univ\S).card=2*h+1)
   (i:Fin h):=aN n S (even hp i)\aN n S (next hp i)
lemma h8 (n:ℕ) (hp: (Finset.univ\S).card=2*h+1) {i j:Fin h} (ne:i≠j):
   Disjoint (block n S hp i) (block n S hp j):=by
 have aux {a b:Fin h} (lt:a<b):Disjoint (block n S hp a) (block n S hp b):=by
   have order:next hp a≤even hp b:=by change 2*a.val+2≤2*b.val+1;have :a.val<b.val:=lt;omega
   exact Finset.disjoint_left.mpr fun _ hx hy=> (Finset.mem_sdiff.mp hx).2 (dv S order (Finset.mem_sdiff.mp hy).1)
 exact (lt_or_gt_of_ne ne).elim aux (fun lt=> (aux lt).symm)
lemma dW (n:ℕ) (hp: (Finset.univ\S).card=2*h+1) (i:Fin h):
   block n S hp i⊆ar n 0 S.card:=by
 intro v hv;exact a4.mpr ⟨Nat.zero_le _,(a4.mp (Finset.mem_sdiff.mp hv).1).2⟩
lemma iC {n:ℕ} (hp: (Finset.univ\S).card=2*h+1) (hn:S.card≤n):
   ∑i:Fin h,(block n S hp i).card≤S.card:=by
 have ds: ((Finset.univ:Finset (Fin h)):Set (Fin h)).PairwiseDisjoint (block n S hp):=
   fun _ _ _ _ ne=>h8 n hp ne
 rw [←Finset.card_biUnion ds]
 have inside:Finset.univ.biUnion (block n S hp)⊆ar n 0 S.card:=by
   intro x hx;obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hx;exact dW n hp i hi
 exact (Finset.card_le_card inside).trans_eq (by rw [bq _ _ hn,Nat.sub_zero])
abbrev Seed (n:ℕ) (S:Finset (Fin m)) (hp: (Finset.univ\S).card=2*h+1)
   (T: (i:Fin (Finset.univ\S).card)→SimpleGraph (Fin (kind n S i))):=
 ab.cW (fun i:Fin h=>T (even hp i)) (block n S hp)
   (fun i=>slots n _ (even hp i)) (a2 n S) (aM n (Finset.univ\S).card)
   (fun _=>2*(Finset.univ\S).card)
lemma lC {n:ℕ} (S:Finset (Fin m)) (hp: (Finset.univ\S).card=2*h+1)
   (hs:S.card=2*h+1) (hm:m=2*(2*h+1)) (bm:200*(2*h+1)≤n)
   (T: (i:Fin (Finset.univ\S).card)→SimpleGraph (Fin (kind n S i)))
   (tree:∀i,(T i).IsTree):Nonempty (Seed n S hp T):=by
 let s:=(Finset.univ\S).card
 have ec:s=2*h+1:=hp
 have aq:20*s≤n:=by omega
 have sa:S.card≤n:=by omega
 have ax:aM n s⊆a2 n S:=by
   intro x hx;obtain ⟨lo,hi⟩:=a4.mp hx;exact a4.mpr ⟨by omega,hi⟩
 have av: (aM n s).card=20*s:=by rw [aM,bq _ _ le_rfl];omega
 apply ab.js (ht:=fun i=>tree (even hp i))
 · intro i;change 1≤2*s;omega
 · intro i
   have b:=(Finset.card_le_card (dW n hp i)).trans_eq (bq 0 S.card sa)
   have k:=(aQ S (even hp i)).isLt
   rw [Fintype.card_fin]
   change 2*((block n S hp i).card+1)+2*s≤kind n S (even hp i)
   dsimp [kind];omega
 · intro i j ne;exact h8 n hp ne
 · intro i;apply Finset.disjoint_left.mpr;intro x hi hx
   exact (not_lt_of_ge (a4.mp hx).1) (a4.mp (dW n hp i hi)).2
 · intro i j ne;apply d0;intro eq;apply ne;apply Fin.ext
   have aA:=congrArg Fin.val eq;change 2*i.val+1=2*j.val+1 at aA;omega
 · intro i;apply Finset.card_pos.mp;rw [slots_card aq];decide
 · intro i;rw [←mc aq];exact Finset.subset_biUnion_of_mem (slots n s) (Finset.mem_univ (even hp i))
 · exact ax
 · intro x hx a ha;have aX:=(a4.mp ha).1
   have aY:x.val<n-20*s:=by by_contra! lo;exact hx (a4.mpr ⟨lo,x.isLt⟩)
   exact (show x.val<a.val from lt_of_lt_of_le aY aX)
 · rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,
     Finset.card_sdiff_of_subset ax,av,a2,bq _ _ le_rfl]
   have total:=iC hp sa;omega
end Erdos743.aH
namespace aV.aU
open scoped Classical
variable {n:ℕ}
theorem eh {U V:Type*} {A B:Set U} (f:A↪V) (g:B↪V)
   (cross:∀a b,f a=g b↔a.val=b.val):
   ∃m: (A∪B:Set U)↪V,(∀a,m ⟨a.val,Or.inl a.property⟩=f a)∧
     ∀b,m ⟨b.val,Or.inr b.property⟩=g b:=by
 classical
 let m (x: (A∪B:Set U)):=if h:x.val∈A then f ⟨_,h⟩ else g ⟨_,x.property.resolve_left h⟩
 have left (a:A):m ⟨a.val,Or.inl a.property⟩=f a:=dif_pos a.property
 have right (b:B):m ⟨b.val,Or.inr b.property⟩=g b:=by
   by_cases h:b.val∈A
   · exact (left ⟨_,h⟩).trans ((cross _ _).mpr rfl)
   · exact dif_neg h
 refine ⟨⟨m, ?_⟩,left,right⟩
 intro x y eq
 apply Subtype.ext
 rcases x.property with h | h<;>rcases y.property with k | k
 · exact congrArg (fun a:A=>a.val) (f.injective ((left ⟨_,h⟩).symm.trans (eq.trans (left ⟨_,k⟩))))
 · exact (cross _ _).mp ((left ⟨_,h⟩).symm.trans (eq.trans (right ⟨_,k⟩)))
 · exact ((cross _ _).mp ((left ⟨_,k⟩).symm.trans (eq.symm.trans (right ⟨_,h⟩)))).symm
 · exact congrArg (fun b:B=>b.val) (g.injective ((right ⟨_,h⟩).symm.trans (eq.trans (right ⟨_,k⟩))))
theorem gl {V:Type*} [DecidableEq V]
   (A B:Finset V) (av:∀x:V,x∈A∨x∈B)
   (fA:A↪Fin n) (fB:B↪Fin n)
   (aq:∀a:A,∀b:B,(a:V)=b→fA a=fB b)
   (ax:∀a:A,∀b:B,fA a=fB b→ (a:V)=b):
   ∃f:V↪Fin n,
     (∀x,∀hx:x∈A,f x=fA ⟨x,hx⟩)∧
     (∀x,∀hx:x∈B,f x=fB ⟨x,hx⟩):=by
 obtain ⟨F,ha,hb⟩:=eh (A:=(A:Set V)) (B:=(B:Set V)) fA fB
   (fun a b=> ⟨ax a b,aq a b⟩)
 let j:V↪ (↑A∪↑B:Set V):=⟨fun x=> ⟨x,av x⟩,fun _ _ eq=>congrArg Subtype.val eq⟩
 exact ⟨j.trans F,fun x h=>ha ⟨x,h⟩,fun x h=>hb ⟨x,h⟩⟩
theorem c3 (G H:SimpleGraph (Fin n)) (v:Fin n):
   a9 (G⊔H) v≤a9 G v+a9 H v:=by
 have eq:bC (G⊔H) v=bC G v∪bC H v:=by
   ext;simp [SimpleGraph.sup_adj,or_and_right]
 exact (congrArg Finset.card eq).le.trans (Finset.card_union_le ..)
theorem gY (G H:SimpleGraph (Fin n)) (v:Fin n) (h:G≤H):
   a9 G v≤a9 H v:=by
 classical
 apply Finset.card_le_card
 intro w hw
 rw [bt] at hw⊢
 exact ⟨h hw.1,hw.2⟩
theorem cp {n:ℕ} {G:SimpleGraph (Fin n)} {v:Fin n}
   (h:∀w,¬G.Adj v w):a9 G v=0:=
 Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw=>h w (bt.mp hw).1)
structure cM (k:ℕ) (T:SimpleGraph (Fin k)) where
 image:Finset (Fin n)
 embed:Fin k↪Fin n
 mapped:SimpleGraph (Fin n)
 bF:mapped=T.map embed
 image_eq:image=Finset.univ.image embed
theorem ju (G:SimpleGraph (Fin n)) (S:Finset (Fin n)) (d:ℕ)
   (av:∀v∈S,(S∩bC G v).card≤d):
   ∃c:Fin n→Fin (d+1),∀v∈S,∀w∈S,G.Adj v w→c v≠c w:=by
 classical
 induction S using Finset.strongInductionOn with
 | _ S ih=>
   rcases S.eq_empty_or_nonempty with rfl | aA
   · exact ⟨fun _=>0,by simp⟩
   let v:=S.min' aA
   have hv:v∈S:=S.min'_mem aA
   let R:=S.erase v
   have aq:R⊆S:=Finset.erase_subset ..
   obtain ⟨c,hc⟩:=ih R (Finset.erase_ssubset hv) fun w hw=>
     (Finset.card_le_card fun x hx=>Finset.mem_inter.mpr
       ⟨aq (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩).trans
       (av w (aq hw))
   let used:=(S∩bC G v).image c
   have hu:used.card< (Finset.univ:Finset (Fin (d+1))).card:=by
     simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans (av v hv))
   obtain ⟨a,_,ha⟩:=Finset.exists_mem_notMem_of_card_lt_card hu
   have ax (w:Fin n) (hw:w∈R) (he:G.Adj v w):a≠c w:=by
     have aX:v<w:=lt_of_le_of_ne (S.min'_le w (aq hw))
       (Finset.mem_erase.mp hw).1.symm
     exact fun h=>ha (Finset.mem_image.mpr ⟨w,Finset.mem_inter.mpr
       ⟨aq hw,bt.mpr ⟨he,aX⟩⟩,h.symm⟩)
   refine ⟨Function.update c v a, ?_⟩
   intro x hx y hy he
   by_cases ex:x=v
   · subst x
     have ey:=he.ne.symm
     simpa [Function.update_of_ne ey] using ax y (Finset.mem_erase.mpr ⟨ey,hy⟩) he
   by_cases ey:y=v
   · subst y
     simpa [Function.update_of_ne ex] using
       (ax x (Finset.mem_erase.mpr ⟨ex,hx⟩) he.symm).symm
   simpa [Function.update_of_ne ex,Function.update_of_ne ey] using
     hc x (Finset.mem_erase.mpr ⟨ex,hx⟩) y (Finset.mem_erase.mpr ⟨ey,hy⟩) he
end aV.aU
namespace Erdos743.bl
open Finset SimpleGraph aV.aU
open scoped Classical
variable {n k:ℕ}
theorem jr (G:SimpleGraph (Fin n))
   (W:Finset (Fin n)) (i:ℕ)
   (aq:∀v∈W,a9 G v≤ i):
   ∃c:Fin n→Fin (i+1),
     ∀v∈W,∀w∈W,G.Adj v w→c v≠c w:=by
 apply ju G W i
 intro v hv
 exact (Finset.card_le_card Finset.inter_subset_right).trans (aq v hv)
noncomputable def ah (G:SimpleGraph (Fin n)) (X:Finset (Fin n))
   (v:Fin n):ℕ:=by
 letI:DecidableRel G.Adj:=Classical.decRel G.Adj
 exact (G.neighborFinset v∩X).card
theorem eK (K:SimpleGraph (Fin n)) (W X:Finset (Fin n))
   (aq:W∪X=Finset.univ) (v:Fin n):K.degree v≤ah K X v+W.card:=by
 classical
 rw [←card_neighborFinset_eq_degree]
 apply (Finset.card_le_card (t:=(K.neighborFinset v∩X)∪W) ?_).trans (Finset.card_union_le ..)
 intro y hy
 have h:=Finset.mem_union.mp (aq▸Finset.mem_univ y)
 simpa only [Finset.mem_union,Finset.mem_inter,hy,true_and,or_comm] using h
theorem ch (G:SimpleGraph (Fin n)) (X:Finset (Fin n))
   (v:Fin n):ah G X v≤G.degree v:=by
 classical
 unfold ah
 calc
   (G.neighborFinset v∩X).card≤ (G.neighborFinset v).card:=
     Finset.card_le_card Finset.inter_subset_left
   _=G.degree v:=SimpleGraph.card_neighborFinset_eq_degree G v
theorem dh (G H:SimpleGraph (Fin n)) (X:Finset (Fin n)) (v:Fin n):
   ah (G⊔H) X v≤ah G X v+ah H X v:=by
 classical
 unfold ah
 rw [neighborFinset_sup,Finset.union_inter_distrib_right]
 exact Finset.card_union_le _ _
theorem eU {G H:SimpleGraph (Fin n)} (h:G≤H)
   (X:Finset (Fin n)) (v:Fin n):ah G X v≤ah H X v:=by
 classical
 unfold ah
 exact card_le_card (Finset.inter_subset_inter (by simpa only [←coe_subset,coe_neighborFinset] using neighborSet_mono h v) (by rfl))
def ff {q:ℕ} (W:Finset (Fin n)) (c:Fin n→Fin q)
   (j:Fin q):Finset (Fin n):=
 W.filter fun v=>c v=j
theorem jG {q:ℕ} (H:SimpleGraph (Fin n))
   (W:Finset (Fin n)) (c:Fin n→Fin q)
   (aq:∀v∈W,∀w∈W,H.Adj v w→c v≠c w)
   (j:Fin q):
   ∀v∈ff W c j,∀w∈ff W c j,¬H.Adj v w:=by
 intro v hv w hw av
 have heq:c v=c w:=
   (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
 exact aq v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 av heq
end Erdos743.bl
namespace Erdos743.dt
open Finset SimpleGraph aE aH bP
open b6 (aQ bj)
open aV.aU (a9 bC bt)
open bl (ah)
open scoped Classical
variable {n r h:ℕ} {S:Finset (Fin r)}
theorem ly (i:Fin S.card) (j:aw S):
   j.val<d4 S i↔aQ S j<bj S i:=by
 have h:=b6.iX (univ\S) j (bj S i)
 rw [b6.dY] at h
 exact h.symm
theorem kz (hp: (univ\S).card=2*h+1)
   {T: (i:aw S)→SimpleGraph (Fin (kind n S i))}
   (p:Seed n S hp T) (G:SimpleGraph (Fin n)) (v:Fin n)
   (aq:∀w,G.Adj v w→p.aJ.Adj v w):
   a9 G v≤1:=by
 have av:bC G v⊆bC p.aJ v:=by
   intro w hw
   obtain ⟨he,hl⟩:=bt.mp hw
   exact bt.mpr ⟨aq w he,hl⟩
 exact (card_le_card av).trans (p.f5 v)
theorem g7 (G:SimpleGraph (Fin n)) (hn:S.card≤n) (v:Fin n):
   G.degree v≤ah G (a2 n S) v+S.card:=by
 have cover:ar n 0 S.card∪a2 n S=univ:=by ext x;simp [ar,a2];omega
 simpa only [bq _ _ hn,Nat.sub_zero] using bl.eK G _ _ cover v
end Erdos743.dt
namespace Erdos743.bu
open SimpleGraph
open scoped Classical
theorem h9 {U V:Type*} [Fintype U] [Fintype V]
   (T:SimpleGraph U) (e:U↪V) (u:U): (T.map e).degree (e u)=T.degree u:=by
 simp only [b2,neighborSet_map,Set.ncard_image_of_injective _ e.injective]
theorem dN {U V:Type*} [Fintype U] [Fintype V]
   (T:SimpleGraph U) (e:U↪V) (b:ℕ) (hb:∀u,T.degree u≤b) (x:V):
   (T.map e).degree x≤b:=by
 classical
 by_cases hx:x∈Set.range e
 · obtain ⟨u,rfl⟩:=hx
   simpa only [h9] using hb u
 · have hz: (T.map e).degree x=0:=(degree_eq_zero_iff_notMem_support ..).2 fun h=>by
     rw [support_map] at h
     exact hx (Set.image_subset_range _ _ h)
   omega
end Erdos743.bu
namespace Erdos743.iE
open Finset SimpleGraph aV.aU
open scoped Classical
variable {n k:ℕ}
private theorem iF {C:Type*} [DecidableEq C] (G:SimpleGraph C)
   (c:G.Coloring (Fin 2)) (P:Finset C):∃B⊆P,
   (∀x∈B,∀y∈B,¬G.Adj x y)∧ (∀x∈P\B,∀y∈P\B,¬G.Adj x y):=by
 let B:=P.filter fun x=>c x=0
 refine ⟨B,filter_subset _ _,?_,?_⟩
 · intro x hx y hy h
   exact c.valid h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
 · intro x hx y hy h
   have nz (z) (hz:z∈P\B):c z≠0:=fun eq=>
     (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,eq⟩)
   have hx:=nz x hx
   have hy:=nz y hy
   exact c.valid h (by omega)
private theorem k0 (H:SimpleGraph (Fin n)) (hH:H.IsAcyclic)
   (P S:Finset (Fin n)) (hs:∀⦃x y⦄,H.Adj x y→x∈S)
   (l r:ℕ) (hP:P.card=l+r) (hl:S.card≤l) (hr:S.card≤r):
   ∃L R:Finset (Fin n),L∪R=P∧Disjoint L R∧L.card=l∧R.card=r∧
     (∀x∈L,∀y∈L,¬H.Adj x y)∧ (∀x∈R,∀y∈R,¬H.Adj x y):=by
 classical
 obtain ⟨B,hB,ind,aA⟩:=iF H hH.coloringTwo (P∩S)
 let F:=(P∩S)\B
 have bm:=(card_le_card (hB.trans inter_subset_right)).trans hl
 have bs:F⊆P:=sdiff_subset.trans inter_subset_left
 have bB:F.card≤r:=(card_le_card (sdiff_subset.trans inter_subset_right:F⊆S)).trans hr
 have aX:l≤ (P\F).card:=by have :=card_sdiff_add_card_eq_card bs;omega
 obtain ⟨L,aY,aq,ax⟩:=exists_subsuperset_card_eq
   (fun x h=>mem_sdiff.mpr ⟨(hB.trans inter_subset_left) h,fun hx=> (mem_sdiff.mp hx).2 h⟩) bm aX
 refine ⟨L,P\L,union_sdiff_of_subset (aq.trans sdiff_subset),disjoint_sdiff,ax,?_,?_,?_⟩
 · rw [card_sdiff_of_subset (aq.trans sdiff_subset),hP,ax];omega
 · intro x hx y hy h
   have keep (z) (hz:z∈L) (av:z∈S):z∈B:=by
     by_contra hn
     obtain ⟨hp,bz⟩:=mem_sdiff.mp (aq hz)
     exact bz (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp,av⟩,hn⟩)
   exact ind x (keep x hx (hs h)) y (keep y hy (hs h.symm)) h
 · intro x hx y hy h
   have keep (z) (hz:z∈P\L) (av:z∈S):z∈F:=
     mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp hz).1,av⟩,fun e=> (mem_sdiff.mp hz).2 (aY e)⟩
   exact aA x (keep x hx (hs h)) y (keep y hy (hs h.symm)) h
private theorem ke {C:Type*} [DecidableEq C]
   (T:SimpleGraph C) (hT:T.IsAcyclic) (K:Finset C) (b:ℕ)
   (hb:2*b≤K.card):∃Z⊆K,Z.card=b∧∀x∈Z,∀y∈Z,¬T.Adj x y:=by
 obtain ⟨B,sub,ind,ind'⟩:=iF T hT.coloringTwo K
 have pick (P:Finset C) (hP:P⊆K) (hi:∀x∈P,∀y∈P,¬T.Adj x y) (aq:b≤P.card):
     ∃Z⊆K,Z.card=b∧∀x∈Z,∀y∈Z,¬T.Adj x y:=by
   obtain ⟨Z,sz,hz⟩:=exists_subset_card_eq aq
   exact ⟨Z,sz.trans hP,hz,fun x hx y hy=>hi x (sz hx) y (sz hy)⟩
 by_cases h:b≤B.card
 · exact pick B sub ind h
 · have :=card_sdiff_add_card_eq_card sub
   exact pick (K\B) sdiff_subset ind' (by omega)
private theorem kH {ι α:Type*} [Finite ι] (keep:α→Prop) (f g:ι↪α)
   (hf:∀i,¬keep (f i)) (hg:∀i,¬keep (g i)):
   ∃σ:Equiv.Perm α,(∀a,keep a→σ a=a)∧
     (∀a,keep (σ a)↔keep a)∧∀i,σ (f i)=g i:=by
 classical
 let p:Set α:={a | ¬keep a}
 let F:=f.codRestrict p hf
 let G:=g.codRestrict p hg
 obtain ⟨τ,aq⟩:=Equiv.Perm.exists_extending_pair F G F.injective G.injective
 refine ⟨Equiv.Perm.ofSubtype τ,fun a ha=>Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not_intro ha),
   fun a=>not_iff_not.mp (Equiv.Perm.ofSubtype_apply_mem_iff_mem τ a),fun i=> ?_⟩
 exact (Equiv.Perm.ofSubtype_apply_of_mem τ (hf i)).trans (congrArg Subtype.val (aq i))
private theorem l1 {C:Type*} [Fintype C] [DecidableEq C]
   {Q W A:Finset (Fin n)} {Z:Finset C} {t:C} (e:C≃Q) (b:Z≃ (Q∩A:Finset (Fin n)))
   (a:Q) (ht:t∉Z) (bs: (e t:Fin n)∉W)
   (hZ:∀z:Z,(e z:Fin n)∉W) (bm: (a:Fin n)∉W) (aY: (a:Fin n)∉A)
   (aX:Disjoint W A):
   ∃f:C≃Q,(f t:Fin n)=a∧
     (∀x,(e x:Fin n)∈W→f x=e x)∧
     (∀x,(f x:Fin n)∈W↔ (e x:Fin n)∈W)∧
     ∀x,(f x:Fin n)∈A↔x∈Z:=by
 let F₀:Z↪Q:=(Function.Embedding.subtype _).trans e.toEmbedding
 let ax:Z↪Q:=b.asEmbedding.codRestrict (Q:Set (Fin n)) fun z=> (mem_inter.mp (b z).property).1
 let F:=F₀.optionElim (e t) (fun ⟨z,h⟩=>ht (show t∈Z from e.injective h▸z.property))
 let G:=ax.optionElim a (fun ⟨z,h⟩=>aY (congrArg Subtype.val h▸ (mem_inter.mp (b z).property).2))
 obtain ⟨σ,aA,av,aq⟩:=kH (fun q:Q=>q.val∈W) F G
   (fun o=>o.casesOn bs hZ) (fun o=>o.casesOn bm fun z hw=>disjoint_left.mp aX hw (mem_inter.mp (b z).property).2)
 let f:=e.trans σ
 have fz (z:Z): (f z:Fin n)=b z:=congrArg Subtype.val (aq (some z))
 refine ⟨f,congrArg Subtype.val (aq none),fun x=>aA (e x),fun x=>av (e x),fun x=> ⟨?_, ?_⟩⟩
 · intro hx
   obtain ⟨z,hz⟩:=b.surjective ⟨f x,mem_inter.mpr ⟨(f x).property,hx⟩⟩
   exact f.injective (Subtype.ext ((fz z).trans (congrArg Subtype.val hz)))▸z.property
 · intro hx
   rw [fz ⟨x,hx⟩]
   exact (mem_inter.mp (b ⟨x,hx⟩).property).2
private abbrev RightUnique {C:Type*} (T:SimpleGraph C) (f:C→Fin n) (W:Finset (Fin n)):=
 ∀⦃x y z⦄,f x∈W→T.Adj x y→T.Adj x z→f x<f y→f x<f z→y=z
private theorem mM {C:Type*} [Fintype C] [DecidableEq C]
   (T:SimpleGraph C) (hT:T.IsTree) (t:C) (U W A:Finset (Fin n)) (a:Fin n)
   (bB:a∉U) (aY:a∉W) (bz:a∉A) (bs:Disjoint W A)
   (aA:∀x∈W,∀y∉W,x<y)
   (cb:U.card+1=Fintype.card C)
   (ck:2*W.card+2*A.card+1≤Fintype.card C):
   ∃f:C≃ (insert a U:Finset (Fin n)),(f t:Fin n)=a∧
     RightUnique T f.asEmbedding W∧
     (∀⦃x y:C⦄,(f x:Fin n)∈A→ (f y:Fin n)∈W∨ (f y:Fin n)∈A→¬T.Adj x y):=by
 classical
 let Q:=insert a U
 obtain ⟨e,top,single⟩:=ab.gr T hT t Q (by simpa [Q,card_insert_of_notMem bB])
 let Y:=univ.filter fun x=> (e x:Fin n)∈W
 have av (x:C):x∈Y↔ (e x:Fin n)∈W:=by simp [Y]
 have hY:Y.card≤W.card:=
   card_le_card_of_injOn e.asEmbedding (fun x hx=> (av x).mp hx) e.asEmbedding.injective.injOn
 let aq:Q:=⟨a,mem_insert_self _ _⟩
 have bK:t∉Y:=fun h=> (not_lt_of_ge (top aq)) (aA _ ((av t).mp h) a aY)
 have ax {x y:C} (hx:x∈Y) (hy:y∉Y):e x<e y:=
   aA _ ((av x).mp hx) _ (fun h=>hy ((av y).mpr h))
 let a2 (x:C):=T.neighborFinset x\Y
 let N:=Y.biUnion a2
 have hN:N.card≤Y.card:=by
   rw [←Nat.mul_one Y.card]
   apply card_biUnion_le_card_mul
   intro x hx
   apply card_le_one.mpr
   intro y hy z hz
   obtain ⟨hy,ny⟩:=mem_sdiff.mp hy
   obtain ⟨hz,nz⟩:=mem_sdiff.mp hz
   exact single ((mem_neighborFinset T x y).mp hy) (ax hx ny)
     ((mem_neighborFinset T x z).mp hz) (ax hx nz)
 let K:=univ\insert t (Y∪N)
 have cq: (Q∩A).card≤A.card:=card_le_card inter_subset_right
 have hK:2*(Q∩A).card≤K.card:=by
   have h:=card_sdiff_add_card_eq_card (subset_univ (insert t (Y∪N)))
   rw [card_univ] at h
   change K.card+_=_ at h
   have :=card_insert_le (a:=t) (s:=Y∪N)
   have :=card_union_le Y N
   omega
 obtain ⟨Z,sub,bm,ind⟩:=ke T hT.isAcyclic K _ hK
 have clean {x:C} (hx:x∈Z):x≠t∧x∉Y∧x∉N:=by
   simpa only [mem_insert,mem_union,not_or] using (mem_sdiff.mp (sub hx)).2
 obtain ⟨f,ft,fy,fw,fa⟩:=l1 e (Z:=Z) (W:=W) (A:=A)
   (Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using bm)) aq (fun h=> (clean h).1 rfl)
   (mt (av t).mpr bK) (fun z=>mt (av z).mpr (clean z.property).2.1) aY bz bs
 have fY (x:C): (f x:Fin n)∈W↔x∈Y:=(fw x).trans (av x).symm
 have aX {x y:C} (hx: (f x:Fin n)∈W) (h: (f x:Fin n)<f y):e x<e y:=by
   change (e x:Fin n)<e y
   by_cases hy:y∈Y
   · simpa only [fy x ((fw x).mp hx),fy y ((av y).mp hy)] using h
   · exact ax ((fY x).mp hx) hy
 refine ⟨f,ft,fun x y z h xy xz hy hz=>single xy (aX h hy) xz (aX h hz), ?_⟩
 intro x y hx hy adj
 have zx:=(fa x).mp hx
 rcases hy with hy | hy
 · exact (clean zx).2.2 (mem_biUnion.mpr ⟨y,(fY y).mp hy,
     mem_sdiff.mpr ⟨(mem_neighborFinset T y x).mpr adj.symm,(clean zx).2.1⟩⟩)
 · exact ind x zx y ((fa y).mp hy) adj
theorem jS (T:SimpleGraph (Fin k)) (hT:T.IsTree)
   (H:SimpleGraph (Fin n)) (hH:H.IsAcyclic)
   (S aq W A:Finset (Fin n)) (a:Fin n)
   (hS:∀⦃x y⦄,H.Adj x y→x∈S)
   (bz:aq.card=k) (ha:a∈aq) (cr:a∉W) (eu:a∉A)
   (cq:∀y,¬H.Adj a y) (et:Disjoint W A) (cy:∀x∈W,∀y∉W,x<y)
   (dH dT:ℕ) (cL:∀v,H.degree v≤dH) (cR:∀x,T.degree x≤dT)
   (cT:3*max (S.card+1) (2*W.card+2*A.card+1)≤k):
   ∃s:cM (n:=n) k T,s.image=aq∧Disjoint s.mapped H∧
     (∀v∈W,a9 s.mapped v≤1)∧
     (∀v,(H⊔s.mapped).degree v≤dH+dT)∧
     (∀x∈A,∀y,y∈W∨y∈A→¬s.mapped.Adj x y):=by
 classical
 let m:=max (S.card+1) (2*W.card+2*A.card+1)
 have ey:S.card+1≤ m:=le_max_left _ _
 have ew:2*W.card+2*A.card+1≤ m:=le_max_right _ _
 change 3*m≤k at cT
 obtain ⟨b⟩:=hT.connected.nonempty
 obtain ⟨t,L,R,_,ef,eg,dk,ds,cover,inter,aA⟩:=
   c8.eJ T hT b m (by omega) (by simpa using (show m<k by omega))
 lift L to Finset (Fin k) using L.toFinite
 lift R to Finset (Fin k) using R.toFinite
 simp only [Set.ncard_coe_finset] at ef eg
 have aY:L∪R=univ:=by exact_mod_cast cover
 have inter':L∩R={t}:=by exact_mod_cast inter
 have ht:=mem_inter.mp (inter'.symm▸mem_singleton_self t)
 have sum:=card_union_add_card_inter L R
 rw [aY,inter',card_univ,card_singleton,Fintype.card_fin] at sum
 have cK: (aq.erase a).card=(L.card-1)+ (R.card-1):=by
   rw [card_erase_of_mem ha,bz]
   omega
 obtain ⟨U,V,cb,e3,hU,hV,hu,hv⟩:=k0 H hH
   (aq.erase a) S hS (L.card-1) (R.card-1) cK (by omega) (by omega)
 have bK:U⊆aq.erase a:=cb▸subset_union_left
 have ck:V⊆aq.erase a:=cb▸subset_union_right
 have place (D:Finset (Fin k)) (P:Finset (Fin n)) (ht:t∈D)
     (conn: (T.induce (D:Set (Fin k))).Connected)
     (hP:P.card=D.card-1) (er:P⊆aq.erase a) (size:m≤D.card):=by
   have bs:Fintype.card (D:Set (Fin k))=D.card:=Fintype.card_coe D
   exact mM (T.induce (D:Set (Fin k))) ⟨conn,hT.isAcyclic.induce _⟩ ⟨t,ht⟩ P W A a
     (fun h=>notMem_erase a _ (er h)) cr eu et cy
     (by rw [bs];omega) (by rw [bs];omega)
 obtain ⟨eL,bB,ea,dc⟩:=place L U ht.1 dk hU bK (by omega)
 obtain ⟨eR,ec,eb,dj⟩:=place R V ht.2 ds hV ck (by omega)
 have covered (x:Fin k):x∈L∨x∈R:=mem_union.mp (aY.symm▸mem_univ x)
 have common {x:Fin k} (hx:x∈L) (hy:x∈R):x=t:=
   mem_singleton.mp (inter'▸mem_inter.mpr ⟨hx,hy⟩)
 have cx {D:Finset (Fin k)} {P:Finset (Fin n)} (e:D≃P) {r:D}
     (hr: (e r:Fin n)=a) (x:D): (e x:Fin n)=a↔x.val=r.val:=by
   rw [←hr,Subtype.coe_inj,e.injective.eq_iff,Subtype.coe_inj]
 have agree (x:L) (y:R): (eL x:Fin n)=eR y↔x.val=y.val:=by
   have el:=(eL x).property
   have es:=(eR y).property
   have px: (eL x:Fin n)=a↔x.val=t:=cx eL bB x
   have py: (eR y:Fin n)=a↔y.val=t:=cx eR ec y
   have hx:=x.property
   have hy:=y.property
   simp only [mem_insert] at el es
   have sep:=disjoint_left.mp e3
   grind only
 obtain ⟨f,ax,aX⟩:=gl L R covered eL.asEmbedding eR.asEmbedding
   (fun x y=> (agree x y).mpr) (fun x y=> (agree x y).mp)
 let s:cM (n:=n) k T:=⟨univ.image f,f,T.map f,rfl,rfl⟩
 have contains {P:Finset (Fin n)} (hp:P⊆aq.erase a):insert a P⊆aq:=
   insert_subset ha (hp.trans (erase_subset ..))
 have hI:s.image=aq:=eq_of_subset_of_card_le (by
   rintro y hy
   obtain ⟨x,_,rfl⟩:=mem_image.mp hy
   exact (covered x).elim
     (fun h=>contains bK (ax x h▸ (eL ⟨x,h⟩).property))
     (fun h=>contains ck (aX x h▸ (eR ⟨x,h⟩).property)))
   (by simp [s,card_image_of_injective _ f.injective,bz])
 have bm {p:Fin n→Fin n→Prop}
     (l:∀x y:L,T.Adj x.val y.val→p (eL x) (eL y))
     (r:∀x y:R,T.Adj x.val y.val→p (eR x) (eR y))
     {x y} (xy:T.Adj x y):p (f x) (f y):=by
   rcases aA xy with ⟨hx,hy⟩ | ⟨hx,hy⟩
   · exact ax x hx▸ax y hy▸l ⟨x,hx⟩ ⟨y,hy⟩ xy
   · exact aX x hx▸aX y hy▸r ⟨x,hx⟩ ⟨y,hy⟩ xy
 have avoid {P:Finset (Fin n)} (ind:∀x∈P,∀y∈P,¬H.Adj x y)
     {v w:Fin n} (hv:v∈insert a P) (hw:w∈insert a P):¬H.Adj v w:=by
   rcases mem_insert.mp hv with rfl | hv
   · exact cq _
   rcases mem_insert.mp hw with rfl | hw
   · exact fun e=>cq _ e.symm
   exact ind v hv w hw
 have one {x y z} (hx:f x∈W) (xy:T.Adj x y) (xz:T.Adj x z)
     (hy:f x<f y) (hz:f x<f z):y=z:=by
   have ft:=(ax t ht.1).trans bB
   have nt:x≠t:=fun eq=>cr (((congrArg f eq).trans ft)▸hx)
   have side {D:Finset (Fin k)} (g:D→Fin n) (he:∀u:D,f u.val=g u)
       (hu:RightUnique (T.induce (D:Set (Fin k))) g W)
       (xD:x∈D) (yD:y∈D) (zD:z∈D):y=z:=
     congrArg Subtype.val (hu (x:=⟨x,xD⟩) (y:=⟨y,yD⟩) (z:=⟨z,zD⟩)
       (he ⟨x,xD⟩▸hx) xy xz (he ⟨x,xD⟩▸he ⟨y,yD⟩▸hy) (he ⟨x,xD⟩▸he ⟨z,zD⟩▸hz))
   rcases covered x with hx | hx
   · have no:x∉R:=fun h=>nt (common hx h)
     exact side eL.asEmbedding (fun u=>ax u u.property) ea hx
       ((aA xy).resolve_right (no∘And.left)).2 ((aA xz).resolve_right (no∘And.left)).2
   · have no:x∉L:=fun h=>nt (common h hx)
     exact side eR.asEmbedding (fun u=>aX u u.property) eb hx
       ((aA xy).resolve_left (no∘And.left)).2 ((aA xz).resolve_left (no∘And.left)).2
 refine ⟨s,hI,SimpleGraph.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
 · intro v w he
   obtain ⟨x,y,xy,rfl,rfl⟩:=(map_adj ..).mp he
   exact bm (p:=fun v w=>¬H.Adj v w)
     (fun x y _=>avoid hu (eL x).property (eL y).property)
     (fun x y _=>avoid hv (eR x).property (eR y).property) xy
 · intro v hv
   apply card_le_one.mpr
   intro y hy z hz
   obtain ⟨x,b,xy,rfl,rfl⟩:=(map_adj ..).mp (bt.mp hy).1
   obtain ⟨u,c,xz,eq,rfl⟩:=(map_adj ..).mp (bt.mp hz).1
   obtain rfl:=f.injective eq
   exact congrArg f (one hv xy xz (bt.mp hy).2 (bt.mp hz).2)
 · intro v
   rw [←card_neighborFinset_eq_degree,neighborFinset_sup]
   exact (card_union_le _ _).trans (by
     rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
     exact Nat.add_le_add (cL v) (by
       simpa only [b2] using bu.dN T f dT cR v))
 · intro v av w ww he
   obtain ⟨x,y,xy,rfl,rfl⟩:=(map_adj ..).mp he
   exact bm (p:=fun v w=>v∈A→w∈W∨w∈A→False)
     (fun x y h av ww=>dc (x:=x) (y:=y) av ww h)
     (fun x y h av ww=>dj (x:=x) (y:=y) av ww h) xy av ww
end Erdos743.iE
namespace Erdos743.cO
open Finset SimpleGraph aE aH aV.aU
open scoped BigOperators Classical
variable {n m h:ℕ} {S:Finset (Fin m)}
def first (hp: (univ\S).card=2*h+1):Fin (univ\S).card:=⟨0,by omega⟩
noncomputable def allowed (n:ℕ) (S:Finset (Fin m)) (hp: (univ\S).card=2*h+1):=
 aN n S (first hp)∪a2 n S
def cu (n:ℕ) (S:Finset (Fin m)) (hp: (univ\S).card=2*h+1):=
 aM n (univ\S).card\slots n (univ\S).card (first hp)
theorem lH (hp: (univ\S).card=2*h+1) (hm:m≤n):
   (allowed n S hp).card=kind n S (first hp):=by
 simpa only [allowed,kind,first,Nat.add_zero] using fh S hm (first hp)
theorem gx (hp: (univ\S).card=2*h+1) (hn:S.card≤n)
   {T: (i:Fin (univ\S).card)→SimpleGraph (Fin (kind n S i))}
   (p:Seed n S hp T):p.ca.card≤2* (S.card+h):=by
 have aq:=p.kR
 change p.ca.card≤2*∑i:Fin h,((block n S hp i).card+1) at aq
 have hb:=iC (n:=n) hp hn
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   smul_eq_mul,Nat.mul_one] at aq
 omega
theorem lM (hp: (univ\S).card=2*h+1) (hs:S.card=2*h+1)
   (hm:m=2*(2*h+1)) (cy:200*(2*h+1)≤n)
   (T: (i:Fin (univ\S).card)→SimpleGraph (Fin (kind n S i)))
   (p:Seed n S hp T) (hT: (T (first hp)).IsTree)
   (d:ℕ) (_hd:d≤n/100) (aq:∀i v,(T i).degree v≤d):
   ∃f:cM (n:=n) (kind n S (first hp)) (T (first hp)),
     f.image=allowed n S hp∧Disjoint f.mapped p.aJ∧
     (∀v∈ar n 0 S.card,a9 f.mapped v≤1)∧
     (∀v,(p.aJ⊔f.mapped).degree v≤d+d)∧
     (∀x∈cu n S hp,∀y,
       y∈ar n 0 S.card∨y∈cu n S hp→¬f.mapped.Adj x y):=by
 have ck:m≤n:=by omega
 have ax:S.card≤n:=by omega
 have cr:=gx hp ax p
 let middle:=ar n S.card (n-20*(univ\S).card)
 have bm:p.ca.card< middle.card:=by
   rw [show middle.card=_ from bq _ _ (Nat.sub_le ..)]
   omega
 obtain ⟨a,ha,aY⟩:=exists_mem_notMem_of_card_lt_card bm
 obtain ⟨av,bs⟩:=a4.mp ha
 have aA:a∈allowed n S hp:=mem_union_right _ (a4.mpr ⟨av,a.isLt⟩)
 have cb:a∉ar n 0 S.card:=fun h=> (not_le_of_gt (a4.mp h).2) av
 have bB:a∉cu n S hp:=fun h=>
   (not_le_of_gt bs) (a4.mp (mem_sdiff.mp h).1).1
 have bK (y:Fin n):¬p.aJ.Adj a y:=fun h=>aY (p.eV h)
 have bz:Disjoint (ar n 0 S.card) (cu n S hp):=disjoint_left.mpr (by
   intro x hx hy
   have h1:=(a4.mp hx).2
   have h2:=(a4.mp (mem_sdiff.mp hy).1).1
   omega)
 have hW: (ar n 0 S.card).card=S.card:=by rw [bq _ _ ax,Nat.sub_zero]
 have hA: (cu n S hp).card≤20*(univ\S).card:=by
   calc
     _≤ (aM n (univ\S).card).card:=Finset.card_le_card sdiff_subset
     _=_:=by rw [aM,bq _ _ le_rfl];omega
 have cx:=(b6.aQ S (first hp)).isLt
 have aX:3*max (p.ca.card+1)
     (2*(ar n 0 S.card).card+2*(cu n S hp).card+1)≤kind n S (first hp):=by
   rw [hW,kind]
   omega
 exact iE.jS _ hT _ p.isAcyclic p.ca
   (allowed n S hp) (ar n 0 S.card) (cu n S hp) a (fun _ _ cq=>p.eV cq)
   (lH hp ck) aA cb bB bK bz
   (fun x hx y hy=> ((a4.mp hx).2).trans_le (Nat.le_of_not_gt fun h=>
     hy (a4.mpr ⟨Nat.zero_le _,h⟩))) _ _
   (p.degree_le _ fun i=>aq (even hp i)) (aq (first hp)) aX
end Erdos743.cO
namespace Erdos743.du
open SimpleGraph b6 aH
open scoped Classical
def bW (n s:ℕ) (Z:Finset ℕ):Finset (Fin (2*s)):=Finset.univ.filter fun j=>n-j.val∈Z
lemma dF {n s:ℕ} (av:2*s≤n) (Q Z:Finset ℕ) (sep:Disjoint Q Z)
   (union:Q∪Z=Finset.Ioc (n-2*s) n) (zc:Z.card=s):
   (bW n s Z).card=s∧ (Finset.univ\bW n s Z).card=s∧
   ∀i:Fin (Finset.univ\bW n s Z).card,kind n (bW n s Z) i∈Q:=by
 let S:=bW n s Z
 have seen (j:Fin (2*s)):n-j.val∈Q∪Z:=by
   rw [union];apply Finset.mem_Ioc.mpr;have :=j.isLt;omega
 have sc:S.card=Z.card:=by
   apply Finset.card_bij (fun j _=>n-j.val)
   · intro j hj;exact (Finset.mem_filter.mp hj).2
   · intro i _ j _ eq;apply Fin.ext;have :=i.isLt;have :=j.isLt;omega
   · intro k hk
     have h:=Finset.mem_Ioc.mp (union▸Finset.mem_union_right Q hk)
     let j:Fin (2*s):=⟨n-k,by omega⟩
     have eq:n-j.val=k:=by dsimp [j];omega
     exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm▸hk⟩,eq⟩
 have pc: (Finset.univ\S).card=s:=by
   rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,sc,zc];omega
 refine ⟨sc.trans zc,pc, ?_⟩
 intro i
 let j:=aQ S i
 have aq:=(Finset.mem_sdiff.mp (iL S i)).2
 exact (Finset.mem_union.mp (seen j)).resolve_right fun hz=>aq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
structure eo (n s h:ℕ) (S:Finset (Fin (2*s)))
   (hp: (Finset.univ\S).card=2*h+1) (U: (k:ℕ)→SimpleGraph (Fin k)) where
 seed:Seed n S hp (fun i=>U (kind n S i))
 oddEnds:∀b:Fin h,ab.a8 (U (kind n S (aH.next hp b)))
 oddSize:∀b,(oddEnds b).dG (2*s) (2*s)
lemma sources {n s h:ℕ} (oh:s=2*h+1) (ax:200*s≤n) {Q Z:Finset ℕ}
   (sep:Disjoint Q Z) (union:Q∪Z=Finset.Ioc (n-2*s) n) (zc:Z.card=s)
   (U: (k:ℕ)→SimpleGraph (Fin k)) (tree:∀k∈Q,(U k).IsTree):
   ∃hp: (Finset.univ\bW n s Z).card=2*h+1,Nonempty (eo n s h (bW n s Z) hp U):=by
 let S:=bW n s Z
 obtain ⟨sc,pc,av⟩:=dF (by omega :2*s≤n) Q Z sep union zc
 let hp: (Finset.univ\S).card=2*h+1:=pc.trans oh
 have trees (i:Fin (Finset.univ\S).card):=tree (kind n S i) (av i)
 obtain ⟨aq⟩:=lC S hp (sc.trans oh) (by omega) (by omega) (fun i=>U (kind n S i)) trees
 have a7 (b:Fin h):∃D:ab.a8 (U (kind n S (aH.next hp b))),D.dG (2*s) (2*s):=by
   apply ab.i9 _ (trees _)
   · omega
   · omega
   · rw [Fintype.card_fin];have :=(aQ S (aH.next hp b)).isLt
     dsimp [kind];omega
 choose D sizes using a7
 exact ⟨hp,⟨aq,D,sizes⟩⟩
end Erdos743.du
namespace Erdos743.bw
open Finset SimpleGraph aE aH bP
open aV.aU (cM a9 cp c3)
open bl (ah ch)
open scoped Classical
variable {n r h:ℕ} {S:Finset (Fin r)}
abbrev aR:=(k:ℕ)→SimpleGraph (Fin k)
abbrev Copy (n:ℕ) (S:Finset (Fin r)) (U:aR) (i:aw S):=
 cM (n:=n) (kind n S i) (U (kind n S i))
abbrev Initial (n:ℕ) (S:Finset (Fin r)) (hp: (univ\S).card=2*h+1) (U:aR):=
 Seed n S hp (fun i=>U (kind n S i))
def last (hp: (univ\S).card=2*h+1) (b:ℕ) (hb:b≤h):aw S:=
 ⟨2*b,by omega⟩
noncomputable def c1 (n:ℕ) (S:Finset (Fin r)) (hp: (univ\S).card=2*h+1)
   (b:ℕ) (hb:b≤h):Finset (Fin n):=aN n S (last hp b hb)
def aC (n:ℕ) (S:Finset (Fin r)) (b:ℕ):Finset (Fin n):=
 ar n (n-20*(univ\S).card+20*(2*b+1)) n
theorem lW (hp: (univ\S).card=2*h+1) {a b:ℕ} (ha:a≤h) (hb:b≤h)
   (hab:a≤b):c1 n S hp b hb⊆c1 n S hp a ha:=by
 apply dv
 change 2*a≤2*b
 omega
theorem iB {a b:ℕ} (hab:a≤b):aC n S b⊆aC n S a:=by
 intro x hx
 obtain ⟨hl,hu⟩:=a4.mp hx
 exact a4.mpr ⟨by omega,hu⟩
private theorem l7 (hp: (univ\S).card=2*h+1) (b:ℕ) (hb:b≤h):
   c1 n S hp b hb⊆ar n 0 S.card:=by
 intro x hx
 exact a4.mpr ⟨Nat.zero_le _,(a4.mp hx).2⟩
def b0 (S:Finset (Fin r)) (b:ℕ):Finset (aw S):=
 univ.filter fun i=>i.val<2*b+1
@[simp] theorem d5 {b:ℕ} {i:aw S}:i∈b0 S b↔i.val<2*b+1:=by
 simp [b0]
theorem me {b:ℕ} (hp: (univ\S).card=2*h+1) (hb:b≤h):
   (b0 S b).card=2*b+1:=by
 have e:b0 S b=Iic (last hp b hb):=by
   ext i
   rw [d5,mem_Iic]
   change i.val<2*b+1↔i.val≤2*b
   omega
 rw [e,Fin.card_Iic];rfl
structure dB (U:aR) (P:Finset (aw S)) (E:aw S→SimpleGraph (Fin n)):Prop where
 realized:∀i∈P,∃f:Fin (kind n S i)↪Fin n,E i=(U (kind n S i)).map f
 disjoint: (P:Set (aw S)).Pairwise fun i j=>Disjoint (E i) (E j)
private theorem dB.insert {U:aR} {P:Finset (aw S)} {E:aw S→SimpleGraph (Fin n)}
   (pack:dB U P E) {i:aw S} (hi:i∉P) (C:Copy n S U i)
   (hd:Disjoint C.mapped (P.sup E)):
   dB U (insert i P) (Function.update E i C.mapped)∧
     (insert i P).sup (Function.update E i C.mapped)=P.sup E⊔C.mapped:=by
 have keep (j) (hj:j∈P):Function.update E i C.mapped j=E j:=
   Function.update_of_ne (by intro eq;subst j;exact hi hj) _ _
 refine ⟨⟨?_,?_⟩,?_⟩
 · intro j hj
   rcases mem_insert.mp hj with rfl | hj
   · simpa only [Function.update_self] using ⟨C.embed,C.bF⟩
   · rw [keep j hj];exact pack.realized j hj
 · rw [coe_insert,Set.pairwise_insert_of_notMem hi]
   refine ⟨fun a ha b hb h=> ?_,fun j hj=> ?_⟩
   · simpa only [keep a ha,keep b hb] using pack.disjoint ha hb h
   · change Disjoint (Function.update E i C.mapped i) (Function.update E i C.mapped j)∧
       Disjoint (Function.update E i C.mapped j) (Function.update E i C.mapped i)
     rw [Function.update_self,keep j hj]
     have h:=hd.mono_right (le_sup (f:=E) hj)
     exact ⟨h,h.symm⟩
 · rw [sup_insert,Function.update_self,sup_comm]
   congr 1
   exact Finset.sup_congr rfl keep
structure aI (hp: (univ\S).card=2*h+1) (U:aR) (aq:Initial n S hp U)
   (b:ℕ) (hb:b≤h) where
 graphs:aw S→SimpleGraph (Fin n)
 packing:dB U (b0 S b) graphs
 futureDisjoint:∀i:Fin h,b≤ i.val→Disjoint ((b0 S b).sup graphs) (aq.mapped i)
 quota:∀v:Fin n,∀hv:v.val<S.card,
   a9 ((b0 S b).sup graphs) v≤ min (2*b+1) (d4 S ⟨v.val,hv⟩)
 globalF6:∀v,ah ((b0 S b).sup graphs⊔aq.aJ) (a2 n S) v≤n/100+2*(2*b+1)
 reserveF6:∀v∈aC n S b,
   ah ((b0 S b).sup graphs⊔aq.aJ) (a2 n S) v≤n/200+2*(2*b+1)
 safe:∀x∈aC n S b,∀y,y∈c1 n S hp b hb∨y∈aC n S b→
   ¬ ((b0 S b).sup graphs).Adj x y
namespace aI
variable {hp: (univ\S).card=2*h+1} {U:aR} {seed:Initial n S hp U} {b:ℕ} {hb:b≤h}
noncomputable abbrev bh (g:aI hp U seed b hb):=(b0 S b).sup g.graphs
noncomputable abbrev a0 (g:aI hp U seed b hb):=g.bh⊔seed.aJ
theorem mY (g:aI hp U seed b hb) {i:aw S} (hi:i∈b0 S b):
   g.graphs i≤g.bh:=le_sup hi
theorem gJ (g:aI hp U seed b hb) (v:Fin n) (hv:v∈c1 n S hp b hb):
   a9 g.a0 v≤2*b+2:=by
 change a9 g.a0 v≤ (2*b+1)+1
 exact (c3 g.bh seed.aJ v).trans
   (Nat.add_le_add ((g.quota v (a4.mp hv).2).trans (min_le_left ..)) (seed.f5 v))
end aI
structure fp {hp: (univ\S).card=2*h+1} {U:aR} {av:Initial n S hp U}
   {b:ℕ} {ax:b≤h} (aq:aI hp U av b ax) (hb:b<h) where
 evenCopy:Copy n S U (even hp ⟨b,hb⟩)
 oddCopy:Copy n S U (next hp ⟨b,hb⟩)
 evenAllowed:evenCopy.image⊆aN n S (even hp ⟨b,hb⟩)∪a2 n S
 oddAllowed:oddCopy.image⊆aN n S (next hp ⟨b,hb⟩)∪a2 n S
 evenOld:Disjoint evenCopy.mapped aq.bh
 oddOld:Disjoint oddCopy.mapped aq.bh
 futureDisjoint:∀i:Fin h,b< i.val→
   Disjoint (evenCopy.mapped⊔oddCopy.mapped) (av.mapped i)
 pairDisjoint:Disjoint evenCopy.mapped oddCopy.mapped
 terminal:∀v∈block n S hp ⟨b,hb⟩,∀w,evenCopy.mapped.Adj v w→av.aJ.Adj v w
 right :∀v∈c1 n S hp (b+1) (by omega),a9 (evenCopy.mapped⊔oddCopy.mapped) v≤2
 globalF6:∀v,ah (aq.a0⊔evenCopy.mapped⊔oddCopy.mapped) (a2 n S) v≤
   n/100+2*(2*(b+1)+1)
 reserveF6:∀v∈aC n S (b+1),
   ah (aq.a0⊔evenCopy.mapped⊔oddCopy.mapped) (a2 n S) v≤n/200+2*(2*(b+1)+1)
 safe:∀x∈aC n S (b+1),∀y,
   y∈c1 n S hp (b+1) (by omega)∨y∈aC n S (b+1)→
   ¬ (evenCopy.mapped⊔oddCopy.mapped).Adj x y
private theorem fv (j:aw S) (v:Fin n) (hv:v.val<S.card):
   v∈aN n S j↔j.val<d4 S ⟨v.val,hv⟩:=by
 exact (a4.trans (and_iff_left hv)).trans ((mz S j ⟨v.val,hv⟩).trans (dt.ly _ _).symm)
private theorem dD {U:aR} {j:aw S} (f:Copy n S U j)
   (allowed:f.image⊆aN n S j∪a2 n S) {v:Fin n} (hv:v.val<S.card)
   (out:v∉aN n S j):a9 f.mapped v=0:=by
 apply cp
 rw [f.bF]
 intro w adj
 obtain ⟨x,rfl⟩:=cm adj
 have inside:f.embed x∈f.image:=by rw [f.image_eq];exact mem_image_of_mem _ (mem_univ x)
 exact hv.not_ge (a4.mp ((mem_union.mp (allowed inside)).resolve_left out)).1
theorem base (hp: (univ\S).card=2*h+1) (hs:S.card=2*h+1)
   (hr:r=2*(2*h+1)) (aY:200*(2*h+1)≤n) (U:aR)
   (av:Initial n S hp U) (hT: (U (kind n S (cO.first hp))).IsTree)
   (d:ℕ) (hd:d+d≤n/200) (bm:∀i:aw S,∀v,(U (kind n S i)).degree v≤d):
   Nonempty (aI hp U av 0 (Nat.zero_le _)):=by
 classical
 obtain ⟨f,bB,bs,bK,bz,cb⟩:=cO.lM hp hs hr aY
   (fun i=>U (kind n S i)) av hT d (by omega) bm
 let i₀:=cO.first hp
 have eq {i:aw S} (hi:i∈b0 S 0):i=i₀:=
   Fin.ext (by have :=d5.mp hi;change i.val=0;omega)
 have pack:dB U (b0 S 0) (fun _=>f.mapped):=by
   refine ⟨?_,fun a ha b hb ne=> (ne ((eq ha).trans (eq hb).symm)).elim⟩
   intro i hi
   rw [eq hi]
   exact ⟨f.embed,f.bF⟩
 have aX:i₀∈b0 S 0:=d5.mpr (by change 0<1;decide)
 have aq: (b0 S 0).sup (fun _=>f.mapped)=f.mapped:=
   le_antisymm (Finset.sup_le fun _ _=>le_rfl) (le_sup (f:=fun _=>f.mapped) aX)
 have aA (v:Fin n):ah ((b0 S 0).sup (fun _=>f.mapped)⊔av.aJ) (a2 n S) v≤n/200:=by
   rw [aq,sup_comm]
   refine (ch ..).trans (le_trans ?_ hd)
   simpa only [b2] using bz v
 refine ⟨⟨fun _=>f.mapped,pack, ?_, ?_, ?_, ?_, ?_⟩⟩
 · intro i _
   rw [aq]
   exact bs.mono_right (le_iSup av.mapped i)
 · intro v hv
   rw [aq]
   have one:=bK v (a4.mpr ⟨Nat.zero_le _,hv⟩)
   by_cases h:v∈aN n S (cO.first hp)
   · have pos:0<d4 S ⟨v.val,hv⟩:=(fv _ v hv).mp h
     omega
   · rw [dD f bB.le hv h];exact Nat.zero_le _
 · intro v
   have hf:=aA v
   omega
 · intro v _
   exact (aA v).trans (Nat.le_add_right _ _)
 · intro x hx y hy
   rw [aq]
   have ax:aC n S 0⊆cO.cu n S hp:=by
     intro a ha
     obtain ⟨hl,hu⟩:=a4.mp ha
     apply mem_sdiff.mpr
     refine ⟨a4.mpr ⟨by omega,hu⟩,fun hh=> ?_⟩
     have ck:=(a4.mp hh).2
     change a.val<n-20*(univ\S).card+20*0+20 at ck
     omega
   exact cb x (ax hx) y (hy.imp (fun hy=>l7 hp 0 _ hy) (fun hy=>ax hy))
section Step
variable {hp: (univ\S).card=2*h+1} {U:aR} {seed:Initial n S hp U}
variable {b:ℕ} {hb₀:b≤h} {old:aI hp U seed b hb₀} {hb:b<h}
private theorem mf:b0 S (b+1)=
   insert (next hp ⟨b,hb⟩) (insert (even hp ⟨b,hb⟩) (b0 S b)):=by
 ext i
 simp only [d5,mem_insert,Fin.ext_iff]
 omega
noncomputable def advance (step:fp old hb):aI hp U seed (b+1) (by omega):=by
 let e:=even hp ⟨b,hb⟩
 let o:=next hp ⟨b,hb⟩
 have ne:e∉b0 S b:=by simp [e,even]
 have no:o∉insert e (b0 S b):=by
   simp only [mem_insert,d5,Fin.ext_iff]
   change ¬(2*b+2=2*b+1∨2*b+2<2*b+1)
   omega
 obtain ⟨p₁,ax⟩:=old.packing.insert ne step.evenCopy step.evenOld
 obtain ⟨p₂,aq⟩:=p₁.insert no step.oddCopy (by rw [ax,disjoint_sup_right];exact ⟨step.oddOld,step.pairDisjoint.symm⟩)
 rw [←mf] at p₂ aq
 rw [ax] at aq
 change _=old.bh⊔step.evenCopy.mapped⊔step.oddCopy.mapped at aq
 let E:=Function.update (Function.update old.graphs e step.evenCopy.mapped) o step.oddCopy.mapped
 have ha:c1 n S hp (b+1) (by omega)⊆c1 n S hp b hb₀:=lW hp _ _ (by omega)
 have hr:aC n S (b+1)⊆aC n S b:=iB (by omega)
 have av: (b0 S (b+1)).sup E⊔seed.aJ=
     old.a0⊔step.evenCopy.mapped⊔step.oddCopy.mapped:=by
   rw [aq]
   change _=old.bh⊔seed.aJ⊔step.evenCopy.mapped⊔step.oddCopy.mapped
   ac_rfl
 refine ⟨E,p₂, ?_, ?_, ?_, ?_, ?_⟩
 · intro i hi
   rw [aq,sup_assoc,disjoint_sup_left]
   exact ⟨old.futureDisjoint i (Nat.le_of_lt hi),step.futureDisjoint i hi⟩
 · intro v hv
   rw [aq,sup_assoc]
   let m:=d4 S ⟨v.val,hv⟩
   have pre:a9 old.bh v≤ min (2*b+1) m:=old.quota v hv
   have sum:=c3 old.bh (step.evenCopy.mapped⊔step.oddCopy.mapped) v
   have te:v∈aN n S e↔2*b+1< m:=fv e v hv
   have bm:v∈aN n S o↔2*b+2< m:=fv o v hv
   by_cases ho:v∈aN n S o
   · have T:=step.right v ho
     have :=bm.mp ho
     change _≤ min (2*(b+1)+1) m;omega
   · have zero:=dD step.oddCopy step.oddAllowed hv ho
     have pair:=c3 step.evenCopy.mapped step.oddCopy.mapped v
     by_cases he:v∈aN n S e
     · have T:=dt.kz hp seed _ v (step.terminal v (mem_sdiff.mpr ⟨he,ho⟩))
       have :=te.mp he
       change _≤ min (2*(b+1)+1) m;omega
     · have :=dD step.evenCopy step.evenAllowed hv he
       change _≤ min (2*(b+1)+1) m;omega
 · intro v
   rw [av]
   exact step.globalF6 v
 · intro v hv
   rw [av]
   exact step.reserveF6 v hv
 · intro x hx y hy
   rw [aq,sup_assoc,sup_adj]
   intro aX
   rcases aX with aA | aY
   · exact old.safe x (hr hx) y (hy.imp (fun e=>ha e) (fun e=>hr e)) aA
   · exact step.safe x hx y hy aY
end Step
theorem l2 {hp: (univ\S).card=2*h+1} {U:aR} (aq:Initial n S hp U)
   (start:Nonempty (aI hp U aq 0 (Nat.zero_le _)))
   (extend:∀b (hb:b<h) (g:aI hp U aq b hb.le),Nonempty (fp g hb)):
   Nonempty (aI hp U aq h le_rfl):=by
 suffices reach:∀b (hb:b≤h),Nonempty (aI hp U aq b hb) from reach h le_rfl
 intro b
 induction b with
 | zero=>intro _;exact start
 | succ b ih=>
   intro hb
   have av:b<h:=hb
   obtain ⟨g⟩:=ih av.le
   obtain ⟨step⟩:=extend b av g
   exact ⟨advance step⟩
end Erdos743.bw
namespace Erdos743.bE
open SimpleGraph
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (T:SimpleGraph V) [DecidableRel T.Adj]
def b3:Finset V:=Finset.univ.filter fun x=>T.degree x=1
def bT (x:V):Finset V:=insert x (T.neighborFinset x)
@[simp] theorem fi {x z:V}:z∈bT T x↔z=x∨T.Adj x z:=by
 simp [bT]
private def dE:Finset V:=Finset.univ.filter fun x=>T.degree x≠2
private def cZ:Finset V:=Finset.univ.filter fun x=>3≤T.degree x
private theorem kb [Nontrivial V] (ht:T.IsTree):
   (dE T).card+ (∑x∈cZ T,T.degree x)+8≤5* (b3 T).card:=by
 have aq (x:V): (if T.degree x≠2 then 1 else 0)+ (if 3≤T.degree x then T.degree x else 0)+8≤
     (if T.degree x=1 then 5 else 0)+4*T.degree x:=by
   have :=ht.preconnected.degree_pos_of_nontrivial x
   split_ifs <;>omega
 have h:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>aq x)
 simp only [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum,T.sum_degrees_eq_twice_card_edges,
   Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at h
 change (dE T).card+ (∑x∈cZ T,T.degree x)+_≤ (b3 T).card*5+_ at h
 have :=ht.card_edgeFinset
 omega
open Finset in
theorem jA (ht:T.IsTree) (hn:2≤Fintype.card V):
   ∃Y:Finset V,(∀y∈Y,T.degree y=2)∧
     (Y:Set V).PairwiseDisjoint (bT T)∧
     Fintype.card V+8≤5*Y.card+5* (b3 T).card:=by
 classical
 let :Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp hn
 let E:=dE T∪ (cZ T).biUnion (fun x=>T.neighborFinset x)
 let S:=Finset.univ\E
 have aq:∀x∈S,T.degree x=2∧∀z,T.Adj x z→T.degree z≤2:=by
   intro x hx
   have hE:x∉E:=(Finset.mem_sdiff.mp hx).2
   constructor
   · by_contra h
     exact hE (Finset.mem_union_left _ (by simp [dE,h]))
   · intro z bz
     by_contra h
     have hb:z∈cZ T:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
     exact hE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
       ⟨z,hb,(mem_neighborFinset T z x).mpr bz.symm⟩))
 have bB:E.card+8≤5* (b3 T).card:=by
   have aY:=Finset.card_union_le (dE T)
     ((cZ T).biUnion (fun x=>T.neighborFinset x))
   have hb:=Finset.card_biUnion_le (s:=cZ T) (t:=fun x=>T.neighborFinset x)
   simp only [card_neighborFinset_eq_degree] at hb
   have hB:=kb T ht
   change E.card≤_ at aY
   omega
 have bK:S.card+E.card=Fintype.card V:=by
   exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)).trans Finset.card_univ
 let ball (x:V):=insert x ((T.neighborFinset x).biUnion fun z=>
   insert z (T.neighborFinset z\ {x}))
 have aX (x:V) (hx:x∈S): (ball x).card≤5:=by
   have step:∀z∈T.neighborFinset x,(insert z (T.neighborFinset z\ {x})).card≤2:=by
     intro z hz
     have a:=(mem_neighborFinset T x z).mp hz
     have le:=(aq x hx).2 z a
     apply (card_insert_le ..).trans
     rw [card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset T z x).mpr a.symm)),
       card_singleton,card_neighborFinset_eq_degree]
     omega
   calc
     _≤ (∑z∈T.neighborFinset x,(insert z (T.neighborFinset z\ {x})).card)+1:=
       (card_insert_le ..).trans (Nat.add_le_add_right card_biUnion_le 1)
     _≤ (∑_z∈T.neighborFinset x,2)+1:=Nat.add_le_add_right (sum_le_sum step) 1
     _=5:=by simp [(aq x hx).1]
 have bm {x y:V} (h:¬Disjoint (bT T x) (bT T y)):x∈ball y:=by
   obtain ⟨z,hx,hy⟩:=not_disjoint_iff.mp h
   by_cases e:x=y
   · exact e.symm▸mem_insert_self ..
   apply mem_insert_of_mem
   apply mem_biUnion.mpr
   rcases (fi T).mp hy with rfl | hy
   · have a:=((fi T).mp hx).resolve_left (Ne.symm e)
     exact ⟨x,(mem_neighborFinset T _ x).mpr a.symm,mem_insert_self ..⟩
   · refine ⟨z,(mem_neighborFinset T y z).mpr hy, ?_⟩
     rcases (fi T).mp hx with rfl | hx
     · exact mem_insert_self ..
     · exact mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset T z x).mpr hx.symm,
         fun he=>e (mem_singleton.mp he)⟩)
 let av:=S.powerset.filter fun (P:Finset V)=> (P:Set V).PairwiseDisjoint (bT T)
 obtain ⟨Y,aA⟩:=av.exists_maximal ⟨∅,by simp [av]⟩
 obtain ⟨bs,hY⟩:=mem_filter.mp aA.prop
 have ax:=mem_powerset.mp bs
 have cover:S⊆Y.biUnion ball:=by
   intro x hx
   by_contra out
   have hd (y:V) (hy:y∈Y):Disjoint (bT T x) (bT T y):=by
     by_contra h
     exact out (mem_biUnion.mpr ⟨y,hy,bm h⟩)
   have hp:insert x Y∈av:=by
     refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx ax), ?_⟩
     rw [coe_insert]
     exact hY.insert fun y hy _=>hd y hy
   have eq:=aA.eq_of_le hp (subset_insert x Y)
   exact out (mem_biUnion.mpr ⟨x,eq.symm▸mem_insert_self x Y,mem_insert_self ..⟩)
 have cb:S.card≤5*Y.card:=(card_le_card cover).trans (card_biUnion_le.trans
   ((sum_le_sum fun x hx=>aX x (ax hx)).trans (by simp [Nat.mul_comm])))
 exact ⟨Y,fun x hx=> (aq x (ax hx)).1,hY,by omega⟩
theorem g4 {A:Type*} (Y:Finset A) (D:Finset V) (N:A→Finset V)
   (hY: (Y:Set A).PairwiseDisjoint N):
   Y.card≤ (Y.filter fun y=>Disjoint (N y) D).card+D.card:=by
 classical
 let aq:=Y.filter fun y=>¬Disjoint (N y) D
 have hp (y:aq):∃x:D,x.val∈N y.val:=by
   by_contra! h
   apply (Finset.mem_filter.mp y.property).2
   exact Finset.disjoint_left.mpr (fun _ hx hD=>h ⟨_,hD⟩ hx)
 let f:aq→D:=fun y=>Classical.choose (hp y)
 have hf:Function.Injective f:=by
   intro x y aX
   apply Subtype.ext
   by_contra aA
   have hd:=hY (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp y.property).1 aA
   have hx: (f x).val∈N x.val:=Classical.choose_spec (hp x)
   have hy: (f y).val∈N y.val:=Classical.choose_spec (hp y)
   exact (Finset.disjoint_left.mp hd) hx (by simpa only [aX] using hy)
 have ax:=Nat.card_le_card_of_injective f hf
 rw [Nat.card_eq_finsetCard,Nat.card_eq_finsetCard] at ax
 have av:=Finset.card_filter_add_card_filter_not (s:=Y) fun y=>Disjoint (N y) D
 change _+aq.card=_ at av
 omega
end Erdos743.bE
namespace Erdos743.bu
open Finset SimpleGraph Erdos743.bl
open aV.aU (a9 bC bt)
open Erdos743.bE (b3)
open scoped Classical
theorem eP {U:Type*} [Fintype U] [DecidableEq U] [Nontrivial U]
   (T:SimpleGraph U) [DecidableRel T.Adj] (hT:T.IsTree):
   (b3 T).card=2+∑v,(T.degree v-2):=by
 have split (v:U):T.degree v+ (if T.degree v=1 then 1 else 0)=2+ (T.degree v-2):=by
   have pos:=hT.preconnected.degree_pos_of_nontrivial v
   split<;>omega
 have h:=sum_congr rfl (fun v (_:v∈ (univ:Finset U))=>split v)
 rw [sum_add_distrib,sum_add_distrib,←sum_filter,T.sum_degrees_eq_twice_card_edges] at h
 change 2*T.edgeFinset.card+ (∑_∈b3 T,(1:ℕ))=_ at h
 simp only [br,sum_const,card_univ,smul_eq_mul,Nat.mul_one] at h
 have aq:=hT.card_edgeFinset
 simp only [br] at aq
 omega
theorem gb {U:Type*} [Fintype U] [Nontrivial U]
   (T:SimpleGraph U) (hT:T.IsTree) (u:U):T.degree u≤ (b3 T).card:=by
 classical
 have h:=Finset.single_le_sum (f:=fun v=>T.degree v-2) (fun _ _=>Nat.zero_le _) (mem_univ u)
 have hl:=eP T hT
 omega
theorem k4 {V:Type*} [Fintype V] (F:SimpleGraph V)
   (hF:F.IsAcyclic):F.edgeFinset.card≤Fintype.card V:=by
 classical
 by_cases hV:Nonempty V
 · let :Nonempty V:=hV
   obtain ⟨T,av,hT⟩:=exists_maximal_isAcyclic_of_le_isAcyclic
     (G:=(⊤ :SimpleGraph V)) le_top hF
   have aq:=(connected_top.maximal_le_isAcyclic_iff_isTree le_top).mp hT
   have ax:=aq.card_edgeFinset
   have hle:=Finset.card_le_card (edgeFinset_mono av)
   omega
 · let :IsEmpty V:=not_nonempty_iff.mp hV
   simp [SimpleGraph.edgeFinset]
theorem dd {U V:Type*} [Fintype U] [Fintype V]
   (T:SimpleGraph U) (hT:T.IsTree) (e:U↪V) (N:ℕ) (hN:Fintype.card U≤N):
   (T.map e).edgeFinset.card≤N:=by
 classical
 rw [SimpleGraph.card_edgeFinset_map]
 have h:=hT.card_edgeFinset
 omega
noncomputable def cP {n:ℕ} (K:SimpleGraph (Fin n)) (X:Finset (Fin n))
   (threshold:ℕ):Finset (Fin n):=X.filter (fun v=>threshold≤ah K X v)
theorem lb {V:Type*} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
   (A:Finset V) (t c:ℕ) (aq:∀v∈A,t≤c*G.degree v):
   A.card*t≤ (2*c)*G.edgeFinset.card:=calc
 _=∑_v∈A,t:=by simp
 _≤∑v∈A,c*G.degree v:=sum_le_sum aq
 _≤∑v,c*G.degree v:=sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
 _=_:=by rw [←Finset.mul_sum,G.sum_degrees_eq_twice_card_edges];ac_rfl
theorem gU {V:Type*} [Fintype V] {a:ℕ} (K:SimpleGraph V)
   [DecidableRel K.Adj] (H:Finset V) (hH:∀v∈H,Fintype.card V≤200*K.degree v)
   (hK:K.edgeFinset.card≤a*Fintype.card V):H.card≤400*a:=by
 by_cases hn:0<Fintype.card V
 · exact Nat.le_of_mul_le_mul_right ((lb K H _ 200 hH).trans
     (show 400*K.edgeFinset.card≤_ by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hK)) hn
 · have :=card_le_univ H
   omega
theorem kW {n a:ℕ} (K:SimpleGraph (Fin n)) (X:Finset (Fin n))
   (q:ℕ) (hq:n≤200*q) (hK:K.edgeFinset.card≤a*n):
   (cP K X q).card≤400*a:=by
 classical
 apply gU K _ ?_ (by simpa only [Fintype.card_fin,br] using hK)
 intro v hv
 have hh:=(Finset.mem_filter.mp hv).2
 have hd:=ch K X v
 simp only [Fintype.card_fin,b2] at hd⊢
 omega
theorem gM (n L:ℕ) (hL:400*L+200≤n):
   n≤200* (n/100-2*L):=by omega
theorem g5 {n:ℕ} (K:SimpleGraph (Fin n))
   (X A:Finset (Fin n)) (s L:ℕ) (hn:400*L+400*s+200≤n)
   (hA:∀x∈A,ah K X x≤n/200+2*s):
   Disjoint (cP K X (n/100-2*L)) A:=by
 apply Finset.disjoint_left.mpr
 intro x hx ha
 have aq:=(Finset.mem_filter.mp hx).2
 have av:=hA x ha
 omega
variable {n:ℕ}
theorem i7 (K:SimpleGraph (Fin n)) (X:Finset (Fin n)) (v:Fin n)
   (h:∀w∈X,v<w):ah K X v≤a9 K v:=by
 classical
 unfold ah a9
 apply Finset.card_le_card
 intro w hw
 have aq:=Finset.mem_inter.mp hw
 exact bt.mpr ⟨(mem_neighborFinset _ _ _).mp aq.1,h w aq.2⟩
end Erdos743.bu
namespace Erdos743.cJ
open SimpleGraph
open scoped Classical BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj]
def a5 (X assist slots:Finset V):Finset V:=X.filter fun v=>
 v∉assist∧ (Fintype.card V≤200*H.degree v∨v∈slots)
@[simp] lemma dz (X assist slots:Finset V) {v:V}:
   v∈a5 H X assist slots↔v∈X∧v∉assist∧ (Fintype.card V≤200*H.degree v∨v∈slots):=by simp [a5]
lemma kZ (X assist slots:Finset V):Disjoint (a5 H X assist slots) assist:=by
 exact Finset.disjoint_left.mpr fun _ h=> ((dz ..).mp h).2.1
lemma card_le (X assist slots:Finset V) {t:ℕ}
   (edges:H.edgeFinset.card≤t*Fintype.card V): (a5 H X assist slots).card≤400*t+slots.card:=by
 let aq:=X.filter fun v=>Fintype.card V≤200*H.degree v
 have hc:=bu.gU H aq (fun _ hv=> (Finset.mem_filter.mp hv).2) edges
 have inside:a5 H X assist slots⊆aq∪slots:=by
   intro v hv;obtain ⟨hx,_,hg | hs⟩:=(dz ..).mp hv
   · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hg⟩)
   · exact Finset.mem_union_right _ hs
 exact ((Finset.card_le_card inside).trans (Finset.card_union_le aq slots)).trans (Nat.add_le_add_right hc _)
end Erdos743.cJ
namespace Erdos743.cG
open SimpleGraph
open c8
variable {V:Type*} (G:SimpleGraph V)
def boundary (S:Set V):Set V:={v∈S | ∃w∉S,G.Adj v w}
def _root_.Erdos743.bG.markedBoundary (U S:Set V):Set V:=boundary G S∪ (S∩U)
open Erdos743.bG (markedBoundary)
private theorem dq (U S:Set V):markedBoundary G U S⊆S:=
 fun _ h=>h.elim And.left And.left
@[simp] theorem n6 (U:Set V):markedBoundary G U Set.univ=U:=by
 ext x
 simp [markedBoundary,boundary]
private theorem l3 (hG:G.IsTree) (a b c:V):
   ∃s:V,∀C:G.ComponentCompl {s},
     ¬ (a∈C∧b∈C)∧¬ (a∈C∧c∈C)∧¬ (b∈C∧c∈C):=by
 obtain ⟨p,hp⟩:=hG.connected.exists_isPath a b
 let K:Set V:={v | v∈p.support}
 let R:=iS G hG K p.connected_induce_support
 let s:=(R.root c).val
 have aq (C:G.ComponentCompl {s}) (hc:c∈C) {x:V} (hx:x∈K) (av:x∈C):False:=by
   have off {y:V} (h:y∉ ({s}:Set V)) (hy:R.root y=R.root c):y∉K:=
     fun hk=>h (congrArg Subtype.val ((R.on_core y hk).symm.trans hy))
   have eq:=gQ G (A:={y | R.root y=R.root c}) C hc rfl
     (fun {_ _} h _ he adj=> (R.exterior_eq (off h he) adj).symm.trans he) av
   exact off (ComponentCompl.notMem_of_mem av) eq hx
 refine ⟨s,fun C=> ⟨?_,fun h=>aq C h.2 p.start_mem_support h.1,
   fun h=>aq C h.2 p.end_mem_support h.1⟩⟩
 rintro ⟨ha,hb⟩
 obtain ⟨na,ha⟩:=ComponentCompl.mem_supp_iff.mp ha
 obtain ⟨nb,hb⟩:=ComponentCompl.mem_supp_iff.mp hb
 obtain ⟨q,hq⟩:=(ConnectedComponent.exact (ha.trans hb.symm)).exists_isPath
 let i:G.induce ({s}:Set V)ᶜ↪g G:=SimpleGraph.Embedding.induce _
 have eq:p=q.map i.toHom:=congrArg Subtype.val
   ((hG.isAcyclic.subsingleton_path a b).elim ⟨p,hp⟩ ⟨q.map i.toHom,hq.map i.injective⟩)
 have hs:s∈p.support:=(R.root c).property
 rw [(congrArg (fun w:G.Walk a b=>w.support) eq).trans (Walk.support_map i.toHom q)] at hs
 obtain ⟨y,_,e⟩:=List.mem_map.mp hs
 exact y.property (Set.mem_singleton_iff.mpr (show y.val=s from e))
private theorem mem_lift {S:Set V} {U:Set S} (v:S):
   v.val∈Subtype.val '' U↔v∈U:=by
 constructor
 · rintro ⟨w,hw,he⟩;exact Subtype.ext he▸hw
 · exact Set.mem_image_of_mem _
private theorem lq (U:Set V) {S:Set V} (P:Set S):
   markedBoundary G U (Subtype.val '' P)⊆Subtype.val ''
     ((P∩Subtype.val⁻¹' markedBoundary G U S)∪boundary (G.induce S) P):=by
 rintro _ (⟨⟨v,hv,rfl⟩,w,hw,av⟩ | ⟨⟨v,hv,rfl⟩,ax⟩)
 swap
 · exact ⟨v,Or.inl ⟨hv,Or.inr ⟨v.property,ax⟩⟩,rfl⟩
 refine ⟨v, ?_,rfl⟩
 by_cases aq:w∈S
 · exact Or.inr ⟨hv,⟨w,aq⟩,fun h=>hw ((mem_lift ⟨w,aq⟩).2 h),av⟩
 · exact Or.inl ⟨hv,Or.inl ⟨v.property,w,aq,av⟩⟩
private theorem gj (U:Set V) {S A B:Set V} {s:V}
   (hA:A⊆S) (hi:A∩B={s}) (he:∀⦃u v⦄,u∈S→v∈S→G.Adj u v→
     (u∈A∧v∈A)∨ (u∈B∧v∈B)):
   markedBoundary G U A⊆insert s (markedBoundary G U S∩A):=by
 rintro v (⟨hv,w,hw,aq⟩ | ⟨hv,hm⟩)
 swap
 · exact Or.inr ⟨Or.inr ⟨hA hv,hm⟩,hv⟩
 by_cases av:w∈S
 · have aA:v∈B:=((he (hA hv) av aq).resolve_left (fun h=>hw h.2)).1
   left
   have ax:v∈A∩B:=⟨hv,aA⟩
   exact Set.mem_singleton_iff.mp (hi▸ax)
 · exact Or.inr ⟨Or.inl ⟨hA hv,w,av,aq⟩,hv⟩
private theorem jQ [Finite V] (U:Set V) {S A:Set V} {s:V}
   (hS: (markedBoundary G U S).ncard≤2)
   (hA:markedBoundary G U A⊆insert s (markedBoundary G U S∩A)):
   (markedBoundary G U A).ncard≤3:=
 (Set.ncard_le_ncard hA).trans ((Set.ncard_insert_le _ _).trans
   (Nat.add_le_add_right ((Set.ncard_inter_le_ncard_left _ _).trans hS) _))
open Finset
open scoped Classical
structure dC {I:Type*} (U S:Set V) (P:I→Set V):Prop where
 subset:∀i,P i⊆S
 connected:∀i,(G.induce (P i)).Connected
 a5:∀i,(markedBoundary G U (P i)).ncard≤2
 nontrivial:∀i,(P i).Nontrivial
 separated:Pairwise fun i j=> (P i∩P j).Subsingleton
private structure bL (U S:Set V) (P:Finset (Set V)):Prop where
 good:∀A∈P,A⊆S∧ (G.induce A).Connected∧ (markedBoundary G U A).ncard≤2
 cover:∀⦃x⦄,x∈S→∃A∈P,x∈A
 separated: (P:Set (Set V)).Pairwise fun A B=> (A∩B).Subsingleton
private theorem bL.singleton {U S:Set V} (conn: (G.induce S).Connected)
   (marks: (markedBoundary G U S).ncard≤2):bL G U S {S}:=by
 refine ⟨?_,fun x hx=> ⟨S,mem_singleton_self _,hx⟩, ?_⟩
 · intro A h;obtain rfl:=mem_singleton.mp h;exact ⟨Set.Subset.rfl,conn,marks⟩
 · rw [coe_singleton];exact Set.pairwise_singleton _ _
private theorem bL.replace {U S u:Set V} {P Q:Finset (Set V)} (D:bL G U S P)
   (hu:u∈P) (E:bL G U u Q):bL G U S (P.erase u∪Q):=by
 refine ⟨?_,?_,?_⟩
 · intro A h
   rcases mem_union.mp h with h | h
   · exact D.good A (mem_of_mem_erase h)
   · obtain ⟨sub,con,marks⟩:=E.good A h
     exact ⟨sub.trans (D.good u hu).1,con,marks⟩
 · intro x hx
   obtain ⟨A,hA,hx⟩:=D.cover hx
   by_cases he:A=u
   · obtain ⟨B,hB,hx⟩:=E.cover (he▸hx)
     exact ⟨B,mem_union_right _ hB,hx⟩
   · exact ⟨A,mem_union_left _ (mem_erase.mpr ⟨he,hA⟩),hx⟩
 · rw [coe_union,Set.pairwise_union]
   refine ⟨fun A ha B hb ne=>D.separated (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne,
     E.separated,fun A hA B hB _=> ?_⟩
   obtain ⟨ne,hA⟩:=mem_erase.mp hA
   have h:=(D.separated hA hu ne).anti (Set.inter_subset_inter_right _ (E.good B hB).1)
   exact ⟨h,by rwa [Set.inter_comm]⟩
private theorem bL.capacity [Finite V] {U S:Set V} {P:Finset (Set V)} (D:bL G U S P):
   S.ncard≤∑A∈P,A.ncard:=
 (Set.ncard_le_ncard (show S⊆⋃A∈P,A from fun x hx=>by
   obtain ⟨A,hA,hx⟩:=D.cover hx
   exact Set.mem_iUnion₂.mpr ⟨A,hA,hx⟩)).trans (P.set_ncard_biUnion_le id)
private theorem jZ [Finite V] (U:Set V) {S:Set V}
   (ht: (G.induce S).IsTree) (hB: (markedBoundary G U S).ncard≤3):
   ∃Q:Finset (Set V),Q.card≤3∧bL G U S Q:=by
 classical
 let T:=G.induce S
 let M:Set S:=Subtype.val⁻¹' markedBoundary G U S
 let _:=Fintype.ofFinite M
 have aA:Subtype.val '' M=markedBoundary G U S:=by
   rw [Set.image_preimage_eq_inter_range,Subtype.range_coe]
   exact Set.inter_eq_left.mpr (dq G U S)
 obtain ⟨emb⟩:Nonempty (M↪Fin 3):=Function.Embedding.nonempty_of_card_le (by
   rw [Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
     ←Set.ncard_image_of_injective M Subtype.val_injective,aA]
   exact hB)
 obtain ⟨v⟩:=ht.connected.nonempty
 let aq:Fin 3→S:=Function.extend emb Subtype.val (fun _=>v)
 have av {x:S} (hx:x∈M):∃i,x=aq i:=
   ⟨emb ⟨x,hx⟩,(emb.injective.extend_apply Subtype.val _ ⟨x,hx⟩).symm⟩
 obtain ⟨s,hs⟩:=l3 T ht (aq 0) (aq 1) (aq 2)
 have merge (C:T.ComponentCompl {s}) (i j:Fin 3)
     (hi:aq i∈C) (hj:aq j∈C):i=j:=by
   have h:=hs C
   fin_cases i<;>fin_cases j<;>first | rfl | grind
 let tag (C:T.ComponentCompl {s}):Fin 3:=
   if h:∃i,aq i∈C then h.choose else 0
 have ax (C:T.ComponentCompl {s}) (i:Fin 3)
     (hi:aq i∈C):tag C=i:=by
   have h:∃j,aq j∈C:=⟨i,hi⟩
   exact (dif_pos h).trans (merge C h.choose i h.choose_spec hi)
 let P (i:Fin 3):=bo T s {C | tag C=i}
 let A (i:Fin 3):=Subtype.val '' P i
 have bound (i): ((P i∩M)∪boundary T (P i)).ncard≤2:=by
   have sub: (P i∩M)∪boundary T (P i)⊆ {s,aq i}:=by
     rintro x (⟨hx,hm⟩ | ⟨hx,y,hy,bm⟩)
     · rcases hx with h | ⟨C,hC,aX⟩
       · exact Or.inl h
       · obtain ⟨j,rfl⟩:=av hm
         exact Or.inr (congrArg aq ((ax C j aX).symm.trans hC))
     · left
       by_contra aY
       exact hy (eM T s _ hx aY (fun e=>hy (Or.inl e)) bm)
   exact (Set.ncard_le_ncard sub).trans (by simpa using Set.ncard_insert_le s ({aq i}:Set S))
 refine ⟨univ.image A,card_image_le.trans (by simp),⟨?_,?_,?_⟩⟩
 · intro X hX
   obtain ⟨i,_,rfl⟩:=mem_image.mp hX
   refine ⟨?_,cS G _ (eE T ht.connected s _),
     (Set.ncard_le_ncard (lq G U (P i))).trans ?_⟩
   · rintro _ ⟨x,_,rfl⟩;exact x.property
   · rw [Set.ncard_image_of_injective _ Subtype.val_injective];exact bound i
 · intro x hx
   let x':S:=⟨x,hx⟩
   by_cases h:x'=s
   · exact ⟨A 0,mem_image_of_mem _ (mem_univ _),⟨x',Or.inl h,rfl⟩⟩
   · let i:=tag (T.componentComplMk (show x'∉ ({s}:Set S) from h))
     exact ⟨A i,mem_image_of_mem _ (mem_univ _),⟨x',(c5 T s _ h).mpr rfl,rfl⟩⟩
 · intro X hX Y hY ne
   obtain ⟨i,_,rfl⟩:=mem_image.mp hX
   obtain ⟨j,_,rfl⟩:=mem_image.mp hY
   rw [show A i∩A j=Subtype.val '' (P i∩P j) from (Set.image_inter Subtype.val_injective).symm]
   apply Set.Subsingleton.image
   apply (Set.subsingleton_singleton (a:=s)).anti
   intro x hx
   by_contra h
   exact ne (congrArg A (((c5 T s _ h).mp hx.1).symm.trans ((c5 T s _ h).mp hx.2)))
private theorem jV [Finite V] (hG:G.IsTree) (U:Set V) {S:Set V}
   (hS: (G.induce S).Connected) (hB: (markedBoundary G U S).ncard≤2)
   (m:ℕ) (hm:2≤ m) (bz:m≤S.ncard):
   ∃ (P:Finset (Set V)) (A:Set V),A∈P∧P.card≤4∧bL G U S P∧
     m≤A.ncard∧A.ncard≤2*m:=by
 classical
 by_cases aq:S.ncard≤2*m
 · exact ⟨{S},S,mem_singleton_self _,by simp,bL.singleton G hS hB,bz,aq⟩
 let M:=markedBoundary G U S
 obtain ⟨t,hM⟩:∃t:S,(M\ {t.val}).ncard≤1:=by
   rcases M.eq_empty_or_nonempty with h | ⟨v,hv⟩
   · exact ⟨Classical.choice hS.nonempty,by simp [h]⟩
   · refine ⟨⟨v,dq G U S hv⟩, ?_⟩
     have hc:=Set.ncard_sdiff_singleton_add_one hv
     change M.ncard≤2 at hB
     change (M\ {v}).ncard≤1
     omega
 obtain ⟨s,A,B,bB,ha,hb,aX,aY,aA,bm,hu,hi,he⟩:=
   g3 G ⟨hS,hG.isAcyclic.induce S⟩ t m (by omega) (by omega)
 have av: (markedBoundary G U A).ncard≤2:=by
   refine (Set.ncard_le_ncard ?_).trans ((Set.ncard_insert_le s (M\ {t.val})).trans (by omega))
   intro v hv
   rcases gj G U ha hi he hv with h | ⟨cb,bK⟩
   · exact Or.inl h
   · by_cases h:v=t.val
     · subst v
       have hs:t.val∈ ({s}:Set V):=hi▸ (show t.val∈A∩B from ⟨bK,bB⟩)
       exact Or.inl (Set.mem_singleton_iff.mp hs)
     · exact Or.inr ⟨cb,h⟩
 have bs:=gj G U hb ((Set.inter_comm _ _).trans hi)
   (fun _ _ hu hv adj=> (he hu hv adj).symm)
 obtain ⟨Q,count,D⟩:=jZ G U ⟨bm,hG.isAcyclic.induce B⟩
   (jQ G U hB bs)
 have ax:A⊆S:=hu▸Set.subset_union_left
 refine ⟨insert A Q,A,mem_insert_self _ _,(card_insert_le _ _).trans (Nat.add_le_add_right count 1),
   ⟨?_,?_,?_⟩,aX.le,aY⟩
 · intro X hX
   rcases mem_insert.mp hX with rfl | hX
   · exact ⟨ax,aA,av⟩
   · obtain ⟨sub,con,marks⟩:=D.good X hX
     exact ⟨sub.trans (hu▸Set.subset_union_right),con,marks⟩
 · intro x hx
   rcases (hu.symm▸hx:x∈A∪B) with hx | hx
   · exact ⟨A,mem_insert_self _ _,hx⟩
   · obtain ⟨X,hX,hx⟩:=D.cover hx
     exact ⟨X,mem_insert_of_mem hX,hx⟩
 · rw [coe_insert,Set.pairwise_insert]
   refine ⟨D.separated,fun X hX _=> ?_⟩
   have h: (A∩X).Subsingleton:=
     (Set.subsingleton_singleton (a:=s)).anti (hi▸Set.inter_subset_inter_right _ (D.good X hX).1)
   exact ⟨h,by rwa [Set.inter_comm]⟩
theorem eS [Finite V] (hG:G.IsTree) (U:Set V)
   {I:Type*} [Fintype I] (m:I→ℕ) (hm:∀i,2≤ m i)
   {S:Set V} (hS: (G.induce S).Connected) (hB: (markedBoundary G U S).ncard≤2)
   (bK:4* (∑i,m i)≤S.ncard):
   ∃P:I→Set V,dC G U S P∧∀i,m i≤ (P i).ncard∧ (P i).ncard≤2*m i:=by
 classical
 have build (t:Finset I):∃ (P:Finset (Set V)) (f:I→Set V),
     P.card≤3*t.card+1∧bL G U S P∧Set.InjOn f ↑t∧
     ∀i∈t,f i∈P∧m i≤ (f i).ncard∧ (f i).ncard≤2*m i:=by
   induction t using Finset.strongInductionOn with
   | _ t ih=>
     rcases t.eq_empty_or_nonempty with rfl | ht
     · exact ⟨{S},fun _=>S,by simp,bL.singleton G hS hB,by simp,by simp⟩
     obtain ⟨a,ha,least⟩:=t.exists_min_image m ht
     let s:=t.erase a
     have ay:a∉s:=notMem_erase a t
     have add:insert a s=t:=insert_erase ha
     obtain ⟨P,f,count,D,inj,hf⟩:=ih s (erase_ssubset ha)
     let X:=s.image f
     have aq:X⊆P:=by
       intro A hA;obtain ⟨i,hi,rfl⟩:=mem_image.mp hA;exact (hf i hi).1
     have ax: (P\X).card≤2*s.card+1:=by
       have h:=card_sdiff_add_card_eq_card aq
       rw [card_image_of_injOn inj] at h
       omega
     have a0:∑A∈X,A.ncard≤2*∑i∈s,m i:=by
       rw [mul_sum,sum_image inj]
       exact sum_le_sum fun i hi=> (hf i hi).2.2
     have aX:∃u∈P\X,m a≤u.ncard:=by
       by_contra! small
       have rem:∑A∈P\X,A.ncard< (2*s.card+1)*m a:=calc
         _≤∑_∈P\X,(m a-1):=sum_le_sum fun A hA=>Nat.le_pred_of_lt (small A hA)
         _≤ (2*s.card+1)*(m a-1):=by simpa using Nat.mul_le_mul_right (m a-1) ax
         _<_:=Nat.mul_lt_mul_of_pos_left (by have :=hm a;omega) (by omega)
       have sum:=sum_sdiff aq (f:=Set.ncard)
       have mass:=D.capacity
       have order:=sum_le_sum (s:=s) (f:=fun _=>m a) (g:=m)
         (fun i hi=>least i (mem_of_mem_erase hi))
       simp only [sum_const,smul_eq_mul] at order
       have used:=sum_le_univ_sum_of_nonneg (s:=insert a s) (f:=m) (fun _=>Nat.zero_le _)
       rw [sum_insert ay] at used
       have bz:2*(∑i∈s,m i)+(2*s.card+1)*m a≤S.ncard:=by
         rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
         omega
       omega
     obtain ⟨u,hu,aY⟩:=aX
     obtain ⟨hu,aA⟩:=mem_sdiff.mp hu
     obtain ⟨Q,A,hA,bB,E,bs,bm⟩:=jV G hG U (D.good u hu).2.1 (D.good u hu).2.2 (m a) (hm a) aY
     have av {i} (hi:i∈s):f i∈P.erase u:=
       mem_erase.mpr ⟨(fun eq=>aA (mem_image.mpr ⟨i,hi,eq⟩)),(hf i hi).1⟩
     have away {i} (hi:i∈s):f i≠A:=by
       intro eq
       have h:=(D.separated (hf i hi).1 hu (mem_erase.mp (av hi)).1).anti
         (Set.inter_subset_inter_right (f i) (E.good A hA).1)
       rw [eq,Set.inter_self] at h
       have :=Set.ncard_le_one_iff_subsingleton.mpr h
       have :=hm a
       omega
     rw [←add]
     refine ⟨P.erase u∪Q,Function.update f a A,?_,bL.replace G D hu E,?_,?_⟩
     · have c:=(card_union_le (P.erase u) Q)
       have d:=card_erase_add_one hu
       rw [card_insert_of_notMem ay];omega
     · rw [coe_insert,Set.injOn_insert ay]
       have keep (i) (hi:i∈s):Function.update f a A i=f i:=
         Function.update_of_ne (by intro e;exact ay (e▸hi)) _ _
       refine ⟨fun i hi j hj e=>inj hi hj (by rwa [keep i hi,keep j hj] at e),?_⟩
       rintro ⟨i,hi,e⟩
       rw [keep i hi,Function.update_self] at e
       exact away hi e
     · intro i hi
       rcases mem_insert.mp hi with rfl | hi
       · simpa only [Function.update_self] using And.intro (mem_union_right (P.erase u) hA) ⟨bs,bm⟩
       · rw [Function.update_of_ne (by intro e;exact ay (e▸hi))]
         exact ⟨mem_union_left _ (av hi),(hf i hi).2⟩
 obtain ⟨P,f,_,D,inj,hf⟩:=build univ
 have mem (i:I):=(hf i (mem_univ i)).1
 exact ⟨f,⟨fun i=> (D.good _ (mem i)).1,fun i=> (D.good _ (mem i)).2.1,
   fun i=> (D.good _ (mem i)).2.2,
   fun i=>Set.one_lt_ncard_iff_nontrivial.mp ((hm i).trans (hf i (mem_univ i)).2.1),
   fun i j ne=>D.separated (mem i) (mem j)
     (fun e=>ne (inj (mem_univ i) (mem_univ j) e))⟩,fun i=> (hf i (mem_univ i)).2⟩
end Erdos743.cG
namespace Erdos743.bG
open SimpleGraph cG
variable {V:Type*} (T:SimpleGraph V)
def bg (U S:Set V):Set V:=
 {x | x∈S∧x∉markedBoundary T U S∧ ∃! y,T.Adj x y}
noncomputable abbrev aB (U S:Set V):ℕ:=(bg T U S).ncard
theorem bO (U S:Set V):markedBoundary T U S⊆S:=
 fun _ h=>h.elim (fun h=>h.1) (fun h=>h.1)
theorem cY (U S:Set V) {v:V} (hv:v∈S) (hu:v∈U):
   v∈markedBoundary T U S:=Or.inr ⟨hv,hu⟩
theorem jI {U A S:Set V} (aq:A⊆S):
   A∩markedBoundary T U S⊆markedBoundary T U A:=by
 rintro x ⟨hx,hb | hb⟩
 · obtain ⟨-,y,hy,av⟩:=hb
   exact Or.inl ⟨hx,y,fun h=>hy (aq h),av⟩
 · exact Or.inr ⟨hx,hb.2⟩
theorem db (U:Set V) {S:Set V}
   {J:Type*} {P:J→Set V} (D:dC T U S P) {i j:J}
   (hij:i≠j) {x:V} (av:x∈P i) (ax:x∈P j):
   x∈markedBoundary T U (P i):=by
 let :Nontrivial (P j):=(D.nontrivial j).coe_sort
 obtain ⟨y,aA⟩:=(D.connected j).preconnected.exists_adj_of_nontrivial ⟨x,ax⟩
 have aq:T.Adj x y.val:=aA
 exact Or.inl ⟨av,y.val,
   fun hy=>aq.ne (D.separated hij ⟨av,ax⟩ ⟨hy,y.property⟩),aq⟩
theorem cf {U S:Set V} {x y:V} (hx:x∈S)
   (hb:x∉markedBoundary T U S) (aq:T.Adj x y):y∈S:=by
 by_contra hy
 exact hb (Or.inl ⟨hx,y,hy,aq⟩)
theorem eC {U S:Set V} (x:S):
   x.val∈bg T U S↔
     x.val∉markedBoundary T U S∧ ∃! y,(T.induce S).Adj x y:=by
 constructor
 · rintro ⟨hx,hb,y,hy,aq⟩
   exact ⟨hb,⟨y,cf T hx hb hy⟩,hy,
     fun z hz=>Subtype.ext (aq z.val hz)⟩
 · rintro ⟨hb,y,hy,aq⟩
   refine ⟨x.property,hb,y.val,hy,fun z hz=> ?_⟩
   exact congrArg Subtype.val (aq ⟨z,cf T x.property hb hz⟩ hz)
theorem jJ {U A S:Set V} (aq:A⊆S):
   bg T U A⊆bg T U S:=by
 rintro x ⟨hx,hb,hu⟩
 refine ⟨aq hx, ?_,hu⟩
 rintro (⟨-,y,hy,ax⟩ | ⟨-,av⟩)
 · exact hy (aq (cf T hx hb ax))
 · exact hb (Or.inr ⟨hx,av⟩)
theorem gZ [Finite V] {U S:Set V} {I:Type*} [Fintype I]
   {P:I→Set V} (D:dC T U S P):
   (∑i,aB T U (P i))≤aB T U S:=by
 classical
 have aX:Pairwise (fun i j:I=>Disjoint (bg T U (P i))
     (bg T U (P j))):=by
   intro i j hij
   apply Set.disjoint_left.mpr
   rintro x ⟨ax,bm,y,aq,-⟩ ⟨aA,bs,-⟩
   exact aq.ne (D.separated hij ⟨ax,aA⟩
     ⟨cf T ax bm aq,cf T aA bs aq⟩)
 have aY: (⋃i,bg T U (P i))⊆bg T U S:=by
   intro x hx
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
   exact jJ T (D.subset i) hi
 have av:=Set.ncard_iUnion_of_finite
   (fun i=> (bg T U (P i)).toFinite) aX
 rw [finsum_eq_sum_of_fintype] at av
 rw [←av]
 exact Set.ncard_le_ncard aY
structure bn {I:Type*} [Fintype I] (U:Set V) (n:ℕ) (m:I→ℕ) where
 P:Fin 2→Set V
 pieces:dC T U Set.univ P
 size₁:n≤1000* (P 0).ncard∧100* (P 0).ncard≤n
 size₂:n≤1000* (P 1).ncard∧100* (P 1).ncard≤n
 leaf_order:aB T U (P 0)≤aB T U (P 1)
 Q:I→Set V
 gap_pieces:dC T U (P 0) Q
 gap_size:∀i,1000000* (m i+1)≤ (Q i).ncard
 gap_leaf_budget: (∑i,aB T U (Q i))≤aB T U (P 0)
namespace bn
variable {T} {I:Type*} [Fintype I] {U:Set V} {n:ℕ} {m:I→ℕ}
 (L:bn T U n m)
abbrev F₁:Set V:=L.P 0
abbrev F₂:Set V:=L.P 1
abbrev bR (i:I):Set V:=L.Q i
abbrev dX (i:I):Set V:=markedBoundary T U (L.bR i)
def iU (i:I):Set V:=L.bR i\L.dX i
def aF:Set V:=
 U∪markedBoundary T U L.F₂∪ (L.F₁\⋃i,L.iU i)
theorem iy (i:I):L.aF∩L.bR i=L.dX i:=by
 ext x
 constructor
 · rintro ⟨hx,aq⟩
   have ax:x∈L.F₁:=L.gap_pieces.subset i aq
   rcases hx with (hx | hx) | ⟨-,hx⟩
   · exact cY T U _ aq hx
   · have aA:x∈L.F₂:=bO T U _ hx
     have hf:=db T U L.pieces (by decide : (0:Fin 2)≠1) ax aA
     exact jI T (L.gap_pieces.subset i) ⟨aq,hf⟩
   · by_contra h
     exact hx (Set.mem_iUnion.mpr ⟨i,aq,h⟩)
 · intro hx
   have aq:x∈L.bR i:=bO T U _ hx
   refine ⟨Or.inr ⟨L.gap_pieces.subset i aq, ?_⟩,aq⟩
   intro h
   obtain ⟨j,aX,av⟩:=Set.mem_iUnion.mp h
   by_cases he:j=i
   · exact av (he.symm▸hx)
   · exact av (db T U L.gap_pieces he aX aq)
theorem lj:
   L.aF∪ (⋃i,L.bR i)=U∪markedBoundary T U L.F₂∪L.F₁:=by
 ext x
 constructor
 · rintro (((h | h) | ⟨h,-⟩) | h)
   · exact Or.inl (Or.inl h)
   · exact Or.inl (Or.inr h)
   · exact Or.inr h
   · obtain ⟨i,hi⟩:=Set.mem_iUnion.mp h
     exact Or.inr (L.gap_pieces.subset i hi)
 · rintro (h | h)
   · exact Or.inl (Or.inl h)
   · by_cases hx:x∈⋃i,L.iU i
     · obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
       exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi.1⟩)
     · exact Or.inl (Or.inr ⟨h,hx⟩)
theorem kD [Finite V] (hU:U.ncard≤2):
   L.aF.ncard≤L.F₁.ncard+4:=by
 have aq:L.aF⊆U∪markedBoundary T U L.F₂∪L.F₁:=by
   rintro x (hx | ⟨hx,-⟩)
   · exact Or.inl hx
   · exact Or.inr hx
 have hle:=(Set.ncard_le_ncard aq).trans (Set.ncard_union_le _ _)
 have av:=Set.ncard_union_le U (markedBoundary T U L.F₂)
 have h₂: (markedBoundary T U L.F₂).ncard≤2:=L.pieces.a5 1
 omega
end bn
theorem lF [Finite V] (hT:T.IsTree) {I:Type*} [Fintype I] (U:Set V)
   (n:ℕ) (hn:2000≤n) (bm:99*n≤100*Nat.card V) (hU:U.ncard≤2)
   (m:I→ℕ) (aY:150000000000* (∑i,(m i+1))≤n):
   Nonempty (bn T U n m):=by
 classical
 have hu: (markedBoundary T U Set.univ).ncard≤2:=by simpa using hU
 have ax: (T.induce (Set.univ:Set V)).Connected:=
   (SimpleGraph.induceUnivIso T).connected_iff.mpr hT.connected
 let M:=(n+999)/1000
 obtain ⟨F,DF,sizes⟩:=eS T hT U (fun _:Fin 2=>M)
   (fun _=>by dsimp [M];omega) ax hu (by rw [Set.ncard_univ,Fin.sum_univ_two];dsimp [M];omega)
 have av (i:Fin 2):n≤1000* (F i).ncard∧100* (F i).ncard≤n:=by
   obtain ⟨lo,hi⟩:=sizes i
   dsimp [M] at lo hi
   omega
 let e:Fin 2≃Fin 2:=
   if aB T U (F 0)≤aB T U (F 1) then Equiv.refl _
   else Equiv.swap 0 1
 have aA:aB T U (F (e 0))≤aB T U (F (e 1)):=by
   dsimp only [e]
   split_ifs with h
   · exact h
   · have h':aB T U (F 1)≤aB T U (F 0):=
       le_of_not_ge h
     simpa using h'
 let aq (i:I):=1000000* (m i+1)
 have aX:4* (∑i,aq i)≤ (F (e 0)).ncard:=by
   simp only [aq,←Finset.mul_sum,←Nat.mul_assoc]
   norm_num
   have h:=(av (e 0)).1
   omega
 obtain ⟨Q,DQ,hw⟩:=eS T hT U aq (fun i=>by dsimp [aq];omega)
   (DF.connected (e 0)) (DF.a5 (e 0)) aX
 exact ⟨⟨F∘e,⟨fun i=>DF.subset (e i),fun i=>DF.connected (e i),fun i=>DF.a5 (e i),
   fun i=>DF.nontrivial (e i),fun i j ne=>DF.separated (e.injective.ne ne)⟩,av (e 0),av (e 1),aA,
   Q,DQ,fun i=> (hw i).1,gZ T DQ⟩⟩
theorem jM [Finite V] (hT:T.IsTree) {I:Type*} [Fintype I]
   (U:Set V) (n r:ℕ) (hn:2000≤n) (aq:99*n≤100*Nat.card V)
   (hU:U.ncard≤2) (m:I→ℕ) (hm: (∑i,m i)≤r)
   (hI:Fintype.card I≤r) (hr:300000000000*r≤n):
   Nonempty (bn T U n m):=by
 apply lF T hT U n hn aq hU m
 simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_one]
 omega
end Erdos743.bG
namespace Erdos743.bu
open SimpleGraph Finset bE
open scoped Classical
theorem l4 {U:Type*} [Fintype U] [DecidableEq U] {T:SimpleGraph U} [DecidableRel T.Adj]
   (tree:T.IsTree) (P:Set U) [Fintype P] [DecidableRel (T.induce P).Adj] (aq: (T.induce P).IsTree):
   (b3 (T.induce P)).card≤ (b3 T).card:=by
 classical
 cases subsingleton_or_nontrivial P with
 | inl h=>
   simp [b3]
 | inr h=>
   let :Nontrivial U:=(show Function.Injective (Subtype.val:P→U) from Subtype.val_injective).nontrivial
   rw [eP _ aq,eP _ tree]
   apply Nat.add_le_add_left
   let j:P↪U:=Function.Embedding.subtype _
   calc
     _≤∑x:P,(T.degree x.val-2):=sum_le_sum fun x _=>Nat.sub_le_sub_right (by
       rw [b2,b2,←Set.ncard_image_of_injective _ (@Subtype.val_injective _ P)]
       exact Set.ncard_le_ncard (by rintro _ ⟨v,hv,rfl⟩;exact hv)) 2
     _=∑x∈univ.map j,(T.degree x-2):=(sum_map univ j (fun x=>T.degree x-2)).symm
     _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
end Erdos743.bu
namespace Erdos743.a3
open scoped Classical
abbrev L:ℕ:=100000000
abbrev D:ℕ:=1000000000000000
lemma lK {n s:ℕ} (aq:D*s≤n):300000000000*s≤n:=by dsimp [D] at aq;omega
lemma mD {n s k a b f:ℕ} (aq:D*s≤n)
   (hk:n≤k+2*s) (ha:a≤4*s+2) (hb:b≤4*s) (hF:k≤f+a+b) (hs:0<s):
   99*n≤100*f:=by dsimp [D] at aq;omega
theorem gD {n s i:ℕ} (hs:0<s) (aq:a3.D*s≤n) (hi:i≤ s):
   400* (n/a3.L)+400*i+200≤n:=by
 have div:=Nat.div_mul_le_self n a3.L
 dsimp [a3.D,a3.L] at *
 omega
end Erdos743.a3
namespace Erdos743.dV
open SimpleGraph
open scoped Classical
lemma fS (k:ℕ) (hk:2≤k):∃T:SimpleGraph (Fin k),T.IsTree∧
   (Finset.univ.filter (fun v=>T.degree v=1)).card≤2:=by
 let _:Nonempty (Fin k):=⟨⟨0,by omega⟩⟩
 have conn: (pathGraph k).Connected:=⟨pathGraph_preconnected _⟩
 obtain ⟨T,sub,tree⟩:=conn.exists_isTree_le
 refine ⟨T,tree, ?_⟩
 have two (v:Fin k):T.degree v≤2:=by
   rw [←card_neighborFinset_eq_degree]
   by_contra! h
   obtain ⟨a,b,c,ha,hb,hc,hab,aq,av⟩:=Finset.two_lt_card_iff.mp h
   have one {w:Fin k} (hw:w∈T.neighborFinset v):=pathGraph_adj.mp (sub ((mem_neighborFinset ..).mp hw))
   have ax:=one ha;have aA:=one hb;have hc':=one hc
   simp only [←Fin.val_ne_iff] at hab aq av
   omega
 have bound:∑v:Fin k,(T.degree v+if T.degree v=1 then 1 else 0)≤∑_v:Fin k,2:=by
   apply Finset.sum_le_sum;intro v _;have :=two v;split_ifs <;>omega
 rw [Finset.sum_add_distrib,Finset.sum_boole,T.sum_degrees_eq_twice_card_edges] at bound
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id] at bound
 have h:=tree.card_edgeFinset
 rw [Fintype.card_fin] at h
 omega
lemma balanced {n r s:ℕ} (rs:r≤ s) (sn:2*s≤n) (P B:Finset ℕ)
   (aY:Disjoint P B) (range:∀k∈P∪B,2≤k∧k≤n∧n<k+r):
   ∃Q Z:Finset ℕ,P⊆Q∧B⊆Z∧Disjoint Q Z∧Q∪Z=Finset.Ioc (n-2*s) n∧Q.card=s∧Z.card=s:=by
 let I:=Finset.Ioc (n-2*s) n
 let J:=Finset.Ioc (n-r) n
 have aA:P∪B⊆J:=by intro k hk;have h:=range k hk;exact Finset.mem_Ioc.mpr ⟨by omega,h.2.1⟩
 have ax:J⊆I:=by intro k hk;obtain ⟨lo,hi⟩:=Finset.mem_Ioc.mp hk;exact Finset.mem_Ioc.mpr ⟨by omega,hi⟩
 have jp:P⊆J:=Finset.union_subset_iff.mp aA |>.1
 have jb:B⊆J:=Finset.union_subset_iff.mp aA |>.2
 have pi:=jp.trans ax
 have ic:I.card=2*s:=by dsimp [I];rw [Nat.card_Ioc];omega
 have jc:J.card≤r:=by dsimp [J];rw [Nat.card_Ioc];omega
 have bm:s≤ (I\P).card:=by rw [Finset.card_sdiff_of_subset pi,ic];have :=Finset.card_le_card jp;omega
 have aX:B⊆I\P:=fun k hk=>Finset.mem_sdiff.mpr ⟨ax (jb hk),fun hp=>Finset.disjoint_left.mp aY hp hk⟩
 obtain ⟨Z,bz,aq,av⟩:=Finset.exists_subsuperset_card_eq aX ((Finset.card_le_card jb).trans (jc.trans rs)) bm
 have zi:=aq.trans Finset.sdiff_subset
 refine ⟨I\Z,Z, ?_,bz,Finset.sdiff_disjoint,Finset.sdiff_union_of_subset zi, ?_,av⟩
 · intro x hx;exact Finset.mem_sdiff.mpr ⟨pi hx,fun hz=> (Finset.mem_sdiff.mp (aq hz)).2 hx⟩
 · rw [Finset.card_sdiff_of_subset zi,ic,av];omega
end Erdos743.dV
namespace Erdos743.dV
open SimpleGraph Filter
open scoped Classical
def Balanced (L D N:ℕ):Prop:=
 ∀n≥N,∀s,Odd s→D*s≤n→∀Q Z:Finset ℕ,Disjoint Q Z→
   Q∪Z=Finset.Ioc (n-2*s) n→Q.card=s→Z.card=s→
   ∀U: (k:ℕ)→SimpleGraph (Fin k),
     (∀k∈Q,(U k).IsTree∧ (Finset.univ.filter (fun v=> (U k).degree v=1)).card≤n/L)→
     ∃ (F:ℕ→SimpleGraph (Fin n)) (C:ℕ→Fin n),
       (∀k∈Q,∃f:Fin k↪Fin n,F k=(U k).map f)∧
       (Q:Set ℕ).Pairwise (fun i j=>Disjoint (F i) (F j))∧Set.InjOn C (Z:Set ℕ)∧
       (∀v,n/5≤ ((Q.sup F)ᶜ.neighborSet v).ncard)∧
       ∀i∈Z,i-1≤ (Finset.univ.filter (fun v=> (Q.sup F)ᶜ.Adj (C i) v∧C i<v)).card
lemma k1 {L D N:ℕ} (hL:2≤L) (pack:Balanced L D N):
   OMA.cQ.H1:=by
 let K:=max D 4
 have hD:D≤K:=le_max_left ..
 have hK:4≤K:=le_max_right ..
 refine ⟨L,3*K,hL,by omega, ?_⟩
 filter_upwards [eventually_ge_atTop (max N (max K (2*L)))] with n hn
 have hN:N≤n:=(le_max_left ..).trans hn
 have nK:K≤n:=(le_max_left ..).trans ((le_max_right ..).trans hn)
 have nL:2*L≤n:=(le_max_right ..).trans ((le_max_right ..).trans hn)
 intro r hr P B aA range T aX
 let s:=2*r+1
 have small:K*s≤n:=by
   by_cases hz:r=0
   · simpa [s,hz] using nK
   · have le:s≤3*r:=by dsimp [s];omega
     exact (Nat.mul_le_mul_left K le).trans (by simpa [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hr)
 have four:=(Nat.mul_le_mul_right s hK).trans small
 obtain ⟨Q,Z,pq,bz,sep,aq,qs,zs⟩:=balanced (show r≤ s by dsimp [s];omega) (by omega :2*s≤n) P B aA range
 let U (k:ℕ):=if k∈P then T k else if h:2≤k then (fS k h).choose else ⊥
 have av (k) (hk:k∈P):U k=T k:=by simp only [U,if_pos hk]
 have ax (k) (hk:k∈Q): (U k).IsTree∧ (Finset.univ.filter (fun v=> (U k).degree v=1)).card≤n/L:=by
   by_cases hp:k∈P
   · rw [av k hp];exact aX k hp
   · have aY:k∈Finset.Ioc (n-2*s) n:=aq▸Finset.mem_union_left Z hk
     have l:=(Finset.mem_Ioc.mp aY).1
     have bm:0<s:=Nat.succ_pos _
     have h2:2≤k:=by omega
     have b:=(fS k h2).choose_spec
     rw [show U k=(fS k h2).choose by simp only [U,if_neg hp,dif_pos h2]]
     exact ⟨b.1,b.2.trans ((Nat.le_div_iff_mul_le (by omega :0<L)).mpr nL)⟩
 obtain ⟨F,C,full,pairs,inj,degree,right⟩:=pack n hN s ⟨r,rfl⟩ ((Nat.mul_le_mul_right s hD).trans small) Q Z sep aq qs zs U ax
 have residual: (Q.sup F)ᶜ≤ (P.sup F)ᶜ:=compl_le_compl (Finset.sup_mono pq)
 refine ⟨F,C,?_,fun _ hi _ hj ne=>pairs (pq hi) (pq hj) ne,inj.mono bz,?_,?_⟩
 · intro k hk;rw [←av k hk];exact full k (pq hk)
 · intro v;exact (degree v).trans (Set.ncard_le_ncard (fun _ hw=>residual hw))
 · intro i hi;apply (right i (bz hi)).trans;apply Finset.card_le_card
   intro v hv;obtain ⟨hm,adj,lt⟩:=Finset.mem_filter.mp hv
   exact Finset.mem_filter.mpr ⟨hm,residual adj,lt⟩
end Erdos743.dV
namespace Erdos743.ik
open Finset SimpleGraph aE aH bP bw du
open scoped Classical
private theorem transfer {U:aR} {a k n:ℕ} (e:a=k) (f:Fin a↪Fin n):
   ∃f':Fin k↪Fin n,(U a).map f=(U k).map f':=by
 subst k
 exact ⟨f,rfl⟩
theorem finish {n s h:ℕ} {Q Z:Finset ℕ} (sep:Disjoint Q Z)
   (av:Q∪Z=Ioc (n-2*s) n) (U:aR)
   (S:=bW n s Z) (ax:S=bW n s Z) {hp: (univ\S).card=2*h+1}
   {aA:Initial n S hp U} (g:aI hp U aA h le_rfl)
   (aY:20*(n/100+2*(2*h+1)+S.card)≤n):
   ∃ (F:ℕ→SimpleGraph (Fin n)) (C:ℕ→Fin n),
     (∀k∈Q,∃f:Fin k↪Fin n,F k=(U k).map f)∧
     (Q:Set ℕ).Pairwise (fun i j=>Disjoint (F i) (F j))∧Set.InjOn C (Z:Set ℕ)∧
     (∀v,n/5≤ ((Q.sup F)ᶜ.neighborSet v).ncard)∧
     ∀i∈Z,i-1≤ (univ.filter (fun v=> (Q.sup F)ᶜ.Adj (C i) v∧C i<v)).card:=by
 classical
 let rank (k:ℕ) (hk:k∈Q∪Z):Fin (2*s):=⟨n-k,by
   have :=mem_Ioc.mp (av▸hk);omega⟩
 have order (k) (hk:k∈Q∪Z):n- (rank k hk).val=k:=
   Nat.sub_sub_self (mem_Ioc.mp (av▸hk)).2
 have entry (B:Finset (Fin (2*s))) (k) (hk:k∈Q∪Z) (ha:rank k hk∈B):
     ∃j:Fin B.card,n-(B.orderEmbOfFin rfl j).val=k:=by
   let e:=B.orderIsoOfFin rfl
   exact ⟨e.symm ⟨_,ha⟩,(congrArg (fun a:B=>n-a.val.val) (e.apply_symm_apply ⟨_,ha⟩)).trans (order k hk)⟩
 have path (k) (hk:k∈Q):∃j:aw S,kind n S j=k:=by
   refine entry (univ\S) k (mem_union_left _ hk) (mem_sdiff.mpr ⟨mem_univ _, ?_⟩)
   rw [ax]
   intro hm
   exact disjoint_left.mp sep hk (order k (mem_union_left _ hk)▸ (mem_filter.mp hm).2)
 have star (k) (hk:k∈Z):∃j:Fin S.card,n- (b6.bj S j).val=k:=by
   refine entry S k (mem_union_right _ hk) ?_
   rw [ax]
   exact mem_filter.mpr ⟨mem_univ _,(order k (mem_union_right _ hk)).symm▸hk⟩
 have aq (j:aw S):j∈b0 S h:=d5.mpr (hp▸j.isLt)
 let F (k:ℕ):=if hk:k∈Q then g.graphs (path k hk).choose else ⊥
 let c:=center S (show S.card≤n by omega)
 let C (k:ℕ):Fin n:=if hk:k∈Z then c (star k hk).choose else ⟨0,by omega⟩
 have sub:Q.sup F≤g.bh:=Finset.sup_le fun k hk=>by
   rw [show F k=_ from dif_pos hk];exact g.mY (aq _)
 refine ⟨F,C, ?_, ?_, ?_, ?_, ?_⟩
 · intro k hk
   obtain ⟨e,eq⟩:=g.packing.realized _ (aq (path k hk).choose)
   rw [show F k=_ from dif_pos hk,eq]
   exact transfer (U:=U) (path k hk).choose_spec e
 · intro k hk l hl ne;rw [show F k=_ from dif_pos hk,show F l=_ from dif_pos hl]
   apply g.packing.disjoint (aq _) (aq _)
   exact fun eq=>ne ((path k hk).choose_spec.symm.trans ((congrArg (kind n S) eq).trans (path l hl).choose_spec))
 · intro k hk l hl eq
   rw [show C k=_ from dif_pos hk,show C l=_ from dif_pos hl] at eq
   exact (star k hk).choose_spec.symm.trans ((congrArg (fun j=>n-(b6.bj S j).val) (c.injective eq)).trans (star l hl).choose_spec)
 · intro v
   have hd:=(bl.eU (le_sup_left:g.bh≤g.a0) _ v).trans
     (g.globalF6 v)
   have ht:=dt.g7 g.bh (show S.card≤n by omega) v
   have hc:n/5≤g.bhᶜ.degree v:=by rw [degree_compl,Fintype.card_fin];omega
   exact (hc.trans_eq (Set.ncard_eq_toFinset_card' _).symm).trans
     (Set.ncard_le_ncard fun _ hw=> (compl_le_compl sub) hw)
 · intro k hk
   let i:=(star k hk).choose
   let m:=d4 S i
   have quota:aV.aU.a9 g.bh (c i)≤ m:=
     (g.quota (c i) i.isLt).trans (min_le_right ..)
   have split: (c i).val+m=(b6.bj S i).val:=b6.jD S i
   have value:n-(b6.bj S i).val=k:=(star k hk).choose_spec
   have bound:=(mem_Ioc.mp (av▸mem_union_right Q hk)).2
   have aX: (b6.bj S i).val≤n:=by
     have hc:=card_sdiff_add_card_eq_card (subset_univ S)
     rw [hp,card_univ,Fintype.card_fin] at hc
     have :=(b6.bj S i).isLt
     omega
   have free:=b6.jy _ _ m k (by omega) bound quota
   rw [show C k=c i from dif_pos hk]
   exact free.trans (Finset.card_le_card fun w hw=>by
     obtain ⟨adj,lt⟩:=aV.aU.bt.mp hw
     exact mem_filter.mpr ⟨mem_univ _,(compl_le_compl sub) adj,lt⟩)
end Erdos743.ik
namespace Erdos743.fO
open Finset SimpleGraph a3 du aH bw
open bP (aw)
open scoped Classical
def il (N:ℕ):Prop:=
 ∀ {n s h:ℕ},N≤n→2*L≤n→D*s≤n→s=2*h+1→
   ∀ (S:Finset (Fin (2*s))),S.card=s→∀ (hp: (univ\S).card=2*h+1)
   (U:aR) (src:eo n s h S hp U),
   (∀i:aw S,(U (kind n S i)).IsTree∧
     (bE.b3 (U (kind n S i))).card≤n/L)→
   ∀b (hb:b<h) (aq:aI hp U src.seed b hb.le),Nonempty (fp aq hb)
lemma kN {N:ℕ} (ext :il N):
   OMA.cQ.H1:=by
 apply dV.k1 (L:=L) (D:=D) (N:=max N (2*L)) (by decide)
 intro n hn s hs ax Q Z av hu _ hZ U trees
 obtain ⟨h,oh⟩:=hs
 have aY:=(le_max_left ..).trans hn
 have bm:=(le_max_right ..).trans hn
 have aA:200*s≤n:=(Nat.mul_le_mul_right s (by decide :200≤D)).trans ax
 let S:=bW n s Z
 obtain ⟨sc,_,bs⟩:=dF (by omega :2*s≤n) Q Z av hu hZ
 obtain ⟨hp,⟨src⟩⟩:=sources oh aA av hu hZ U (fun k hk=> (trees k hk).1)
 have aq (i:aw S): (U (kind n S i)).IsTree∧
     (bE.b3 (U (kind n S i))).card≤n/L:=trees _ (bs i)
 have deg (i:aw S) (v:Fin (kind n S i)): (U (kind n S i)).degree v≤n/L:=by
   have hj:=(b6.aQ S i).isLt
   have hh:1<kind n S i:=by dsimp [kind];omega
   let :Nontrivial (Fin (kind n S i)):=Fin.nontrivial_iff_two_le.mpr hh
   exact (bu.gb _ (aq i).1 v).trans (aq i).2
 have hd:n/L+n/L≤n/200:=by dsimp [L];omega
 obtain ⟨full⟩:=l2 src.seed
   (base hp (sc.trans oh) (by rw [←oh]) (oh▸aA) U src.seed (aq _).1 _ hd deg)
   (ext aY bm ax oh S sc hp U src aq)
 have aX:20*(n/100+2*(2*h+1)+S.card)≤n:=by
   change (bW n s Z).card=s at sc
   change 20*(n/100+2*(2*h+1)+(bW n s Z).card)≤n
   omega
 exact ik.finish av hu U S rfl full aX
end Erdos743.fO
namespace a6
open Finset SimpleGraph
open scoped Classical
theorem jK {V:Type*} [DecidableEq V] (G H:SimpleGraph V) (W:Finset V)
   (c: (H.induce (W:Set V)).Coloring (Fin 2))
   (complete:∀u v,u≠v→G.Adj u v∨H.Adj u v):
   ∃A B:Finset V,A∪B=W∧Disjoint A B∧
     (∀u∈A,∀v∈A,u≠v→G.Adj u v)∧
     (∀u∈B,∀v∈B,u≠v→G.Adj u v):=by
 classical
 let part (i:Fin 2):=(W.attach.filter fun z=>c z=i).image Subtype.val
 have mem (i:Fin 2) (z:V):z∈part i↔∃hz:z∈W,c ⟨z,hz⟩=i:=by
   constructor
   · intro h
     obtain ⟨a,ha,rfl⟩:=mem_image.mp h
     exact ⟨a.property,(mem_filter.mp ha).2⟩
   · rintro ⟨hz,h⟩
     exact mem_image.mpr ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩
 have aq (i:Fin 2) (u) (hu:u∈part i) (v) (hv:v∈part i) (av:u≠v):G.Adj u v:=by
   obtain ⟨hu,eu⟩:=(mem i u).mp hu
   obtain ⟨hv,ev⟩:=(mem i v).mp hv
   have hH (h:H.Adj u v): (H.induce (W:Set V)).Adj ⟨u,hu⟩ ⟨v,hv⟩:=h
   exact (complete u v av).resolve_right fun h=>c.valid (hH h) (eu.trans ev.symm)
 refine ⟨part 0,part 1,?_,disjoint_left.mpr ?_,aq 0,aq 1⟩
 · apply subset_antisymm (union_subset (fun z h=> ((mem 0 z).mp h).1) (fun z h=> ((mem 1 z).mp h).1))
   intro z hz
   have col:c ⟨z,hz⟩=0∨c ⟨z,hz⟩=1:=by generalize c ⟨z,hz⟩=i;fin_cases i<;>simp
   exact mem_union.mpr (col.imp (fun h=> (mem 0 z).mpr ⟨hz,h⟩) (fun h=> (mem 1 z).mpr ⟨hz,h⟩))
 · intro z ha hb
   exact (by decide : (0:Fin 2)≠1) (((mem 0 z).mp ha).2.symm.trans ((mem 1 z).mp hb).2)
end a6
namespace a6
open Finset SimpleGraph
open scoped Classical
variable {A B V:Type*}
def bf {U:Type*} [LT V] (T:SimpleGraph U) (f:U→V) (u:U):Set U:=
 {v | T.Adj u v∧f u<f v}
end a6
namespace a6
open Finset SimpleGraph
open scoped Classical
theorem g8 {V:Type*} [LinearOrder V] (S:Finset V)
   (q:ℕ) (hq:q≤S.card):∃R⊆S,R.card=q∧
     ∀y∈S\R,∀z∈R,y<z:=by
 classical
 by_cases hz:q=0
 · subst q
   exact ⟨∅,empty_subset _,by simp,by simp⟩
 let c:Fin S.card:=⟨S.card-q,by omega⟩
 let e:=S.orderEmbOfFin rfl
 let R:=(Ici c).map e.toEmbedding
 have aq:R⊆S:=by
   intro x hx
   obtain ⟨i,_,rfl⟩:=mem_map.mp hx
   exact (S.orderIsoOfFin rfl i).2
 refine ⟨R,aq, ?_, ?_⟩
 · change ((Ici c).map e.toEmbedding).card=q
   rw [card_map,Fin.card_Ici]
   change S.card- (S.card-q)=q
   omega
 · intro y hy z hz
   obtain ⟨i,hi⟩:=(S.orderIsoOfFin rfl).surjective ⟨y,(mem_sdiff.mp hy).1⟩
   obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
   have he:e i=y:=congrArg Subtype.val hi
   have av:i<c:=lt_of_not_ge fun h=>
     (mem_sdiff.mp hy).2 (mem_map.mpr ⟨i,mem_Ici.mpr h,he⟩)
   rw [←he]
   exact e.strictMono (av.trans_le (mem_Ici.mp hj))
end a6
namespace a6
open SimpleGraph Finset
open scoped Classical
variable {V:Type*} {T:SimpleGraph V}
def c9 (T:SimpleGraph V) (S:Set V)
   (i: (T.induce Sᶜ).ConnectedComponent):Set V:=Subtype.val '' i.supp
theorem k6 (S:Set V) (i: (T.induce Sᶜ).ConnectedComponent):
   Disjoint S (c9 T S i):=by
 apply Set.disjoint_left.mpr
 rintro v hv ⟨a,_,rfl⟩
 exact a.property hv
theorem jP (hT:T.IsTree) (S:Set V)
   (hS: (T.induce S).Connected) (i: (T.induce Sᶜ).ConnectedComponent):
   ∃! e:V×V,e.1∈S∧e.2∈c9 T S i∧T.Adj e.1 e.2:=by
 have hs:=Set.nonempty_coe_sort.mp hS.nonempty
 obtain ⟨⟨y,x⟩,hy,hx,he⟩:=ComponentCompl.exists_adj_boundary_pair hT.connected.preconnected hs i
 rw [c9,Erdos743.c8.dK T i]
 refine ⟨(x,y),⟨hx,hy,he.symm⟩, ?_⟩
 rintro ⟨a,b⟩ ⟨ha,hb,e⟩
 exact Prod.ext_iff.mpr (Erdos743.c8.dQ T i hT.isAcyclic hS.preconnected hx ha hy hb he.symm e)
end a6
namespace Erdos743.bx
open SimpleGraph
noncomputable def bZ {V:Type*} [Fintype V] [DecidableEq V]
   (H:SimpleGraph V) (v:V):Finset V:=by
 classical
 exact Finset.univ.filter fun w=>H.Adj v w
@[simp] theorem gg {V:Type*} [Fintype V] [DecidableEq V]
   {H:SimpleGraph V} {v w:V}:
   w∈bZ H v↔H.Adj v w:=by
 classical
 simp [bZ]
theorem eD {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (v:V):
   (bZ G v).card=G.degree v:=by
 rw [←SimpleGraph.card_neighborFinset_eq_degree]
 congr 1
 ext w
 simp
noncomputable def cI {α:Type*} [Fintype α] [DecidableEq α]
   (T:SimpleGraph α) (x:α):Finset α:=by
 classical
 exact Finset.univ.filter fun y=>T.Adj x y
@[simp] theorem gB {α:Type*} [Fintype α] [DecidableEq α]
   {T:SimpleGraph α} {x y:α}:
   y∈cI T x↔T.Adj x y:=by
 classical
 simp [cI]
theorem mx {A B:Type*} [DecidableEq A] [DecidableEq B] {s:Finset A} {f:A→B}
   {x:A} {v:B} (hx:x∉s) (ay:v∉s.image f) (inj:Set.InjOn f s):
   Set.InjOn (Function.update f x v) (insert x (s:Set A)):=by
 have aq (y:A) (hy:y∈s):=Function.update_of_ne (ne_of_mem_of_not_mem hy hx) v f
 apply (Set.injOn_insert hx).mpr
 refine ⟨fun a ha b hb h=>inj ha hb (by rwa [aq a ha,aq b hb] at h), ?_⟩
 rintro ⟨y,hy,eq⟩
 exact ay (Finset.mem_image.mpr ⟨y,hy,by simpa only [Function.update_self,aq y hy] using eq⟩)
theorem mw {A B:Type*} [DecidableEq A] {T:SimpleGraph A} {G:SimpleGraph B}
   {s:Finset A} {f:A→B} {x:A} {v:B} (hx:x∉s)
   (ax:∀⦃a b⦄,a∈s→b∈s→T.Adj a b→G.Adj (f a) (f b))
   (av:∀y∈s,T.Adj x y→G.Adj (f y) v):
   ∀⦃a b⦄,a∈insert x s→b∈insert x s→T.Adj a b→
     G.Adj (Function.update f x v a) (Function.update f x v b):=by
 have aq (y:A) (hy:y∈s):=Function.update_of_ne (ne_of_mem_of_not_mem hy hx) v f
 intro a b ha hb edge
 simp only [Finset.mem_insert] at ha hb
 rcases ha with rfl | ha<;>rcases hb with rfl | hb
 · exact (edge.ne rfl).elim
 · simpa only [Function.update_self,aq b hb] using (av b hb edge).symm
 · simpa only [Function.update_self,aq a ha] using av a ha edge.symm
 · simpa only [aq a ha,aq b hb] using ax ha hb edge
end Erdos743.bx
namespace gy
open SimpleGraph
variable {V:Type*} {T:SimpleGraph V}
theorem kM (hT:T.IsAcyclic) (A:Set V) {v:V} (hv:v∉A):
   Set.InjOn (T.induce A).connectedComponentMk {x:A | T.Adj v x.val}:=by
 intro x hx y hy ax
 obtain ⟨p,hp⟩:=(ConnectedComponent.exact ax).exists_isPath
 let incl:T.induce A↪g T:=Embedding.induce A
 let q:=p.map incl.toHom
 have hq:q.IsPath:=hp.map incl.injective
 have av:v∉q.support:=by
   intro hm
   change v∈ (p.map incl.toHom).support at hm
   rw [Walk.support_map] at hm
   obtain ⟨z,_,hz⟩:=List.mem_map.mp hm
   change z.val=v at hz
   exact hv (hz▸z.property)
 have aq: (Walk.cons hx q).IsPath:=hq.cons av
 have he:=hT.eq_snd_of_adj_start aq hy (Walk.end_mem_support _)
 exact Subtype.ext (he.trans (Walk.snd_cons q hx)).symm
theorem jv [DecidableRel T.Adj] (hT:T.IsAcyclic)
   (S:Finset V) {v:V} (hv:v∉S):
   (S.filter (T.Adj v)).card≤Nat.card (T.induce (S:Set V)).ConnectedComponent:=by
 let aq: (S.filter (T.Adj v))→ (S:Set V):=
   fun x=> ⟨x.val,(Finset.mem_filter.mp x.property).1⟩
 let comp:=(T.induce (S:Set V)).connectedComponentMk∘aq
 have hc:Function.Injective comp:=by
   intro x y av
   have he:=kM hT (S:Set V) hv
     (x₁:=aq x) (Finset.mem_filter.mp x.property).2
     (x₂:=aq y) (Finset.mem_filter.mp y.property).2 av
   exact Subtype.ext (congrArg (fun z: (S:Set V)=>z.val) he)
 rw [←Nat.card_eq_finsetCard]
 exact Nat.card_le_card_of_injective comp hc
end gy
namespace a6
open SimpleGraph
theorem f0 {U:Type*} [Finite U] (T:SimpleGraph U) (D:Set U):
   Nat.card (T.induce D).ConnectedComponent≤D.ncard:=by
 rw [←Nat.card_coe_set_eq]
 exact Nat.card_le_card_of_surjective _ (fun c=>c.exists_rep)
theorem df {U:Type*} [Fintype U] (T:SimpleGraph U)
   (D:Finset U):Nat.card (T.induce (D:Set U)).ConnectedComponent≤D.card:=by
 simpa only [Set.ncard_coe_finset] using f0 T (D:Set U)
end a6
namespace Erdos743.bx
open SimpleGraph
variable {V:Type*} {T:SimpleGraph V}
theorem jz [DecidableEq V] (S:Finset V)
   {x y:V} (hy:y∈S) (aq:T.Adj x y):
   Nat.card (T.induce ((insert x S:Finset V):Set V)).ConnectedComponent≤
     Nat.card (T.induce (S:Set V)).ConnectedComponent:=by
 let φ:T.induce (S:Set V)→g T.induce ((insert x S:Finset V):Set V):=
   (T.induceHomOfLE (fun _ hz=>Finset.mem_insert_of_mem hz)).toHom
 apply Nat.card_le_card_of_surjective (ConnectedComponent.map φ)
 change ∀c,∃c',ConnectedComponent.map φ c'=c
 rw [ConnectedComponent.forall]
 intro z
 by_cases hz:z.val∈S
 · exact ⟨(T.induce (S:Set V)).connectedComponentMk ⟨z.val,hz⟩,rfl⟩
 · refine ⟨(T.induce (S:Set V)).connectedComponentMk ⟨y,hy⟩, ?_⟩
   rw [ConnectedComponent.map_mk]
   apply ConnectedComponent.connectedComponentMk_eq_of_adj
   change T.Adj y z.val
   have av:=(Finset.mem_insert.mp z.property).resolve_right hz
   simpa only [av] using aq.symm
open Finset
variable [Fintype V] [DecidableEq V] {κ:ℕ}
inductive bV (T:SimpleGraph V) (κ:ℕ) (target:Finset V):Finset V→Prop
 | done:bV T κ target target
 | step {s:Finset V} {x:V} (ay:x∉s) (count: (cI T x∩s).card≤κ)
     (next:bV T κ target (insert x s)):bV T κ target s
variable {D E:Finset V}
theorem bV.subset (path:bV T κ E D):D⊆E:=by
 induction path with
 | done=>exact Subset.rfl
 | step _ _ _ ih=>exact (subset_insert ..).trans ih
theorem bV.inter (path:bV T κ E D) (A:Finset V):bV T κ (E∩A) (D∩A):=by
 induction path with
 | done=>exact .done
 | @step s x ay count _ ih=>
   by_cases hx:x∈A
   · rw [insert_inter_of_mem hx] at ih
     exact .step (fun hm=>ay (mem_inter.mp hm).1)
       ((card_le_card (inter_subset_inter Subset.rfl inter_subset_left)).trans count) ih
   · simpa only [insert_inter_of_notMem hx] using ih
theorem j3 (tree:T.IsTree) (hk:1≤κ) (s:Finset V)
   (hc:Nat.card (T.induce (s:Set V)).ConnectedComponent≤κ):bV T κ univ s:=by
 classical
 by_cases full:s=univ
 · subst s;exact .done
 obtain ⟨w,hw⟩:=not_forall.mp (fun h=>full (eq_univ_of_forall h))
 obtain ⟨x,hx,next⟩:∃x∉s,Nat.card (T.induce ((insert x s:Finset V):Set V)).ConnectedComponent≤κ:=by
   rcases s.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
   · exact ⟨w,hw,(a6.df T _).trans (by simpa using hk)⟩
   · let C:=T.componentComplMk (K:=(s:Set V)) hw
     obtain ⟨⟨x,y⟩,hx,hy,he⟩:=C.exists_adj_boundary_pair tree.preconnected ⟨u,hu⟩
     exact ⟨x,fun h=>Set.disjoint_left.mp C.disjoint_right h hx,(jz s hy he).trans hc⟩
 have small:=(gy.jv tree.isAcyclic s hx).trans hc
 have count:cI T x∩s=s.filter (T.Adj x):=by ext;simp [and_comm]
 exact .step hx (count▸small) (j3 tree hk _ next)
termination_by (univ\s).card
decreasing_by
 rw [sdiff_insert]
 exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
theorem jf (tree:T.IsTree) (hk:1≤κ) (sub:D⊆E)
   (hc:Nat.card (T.induce (D:Set V)).ConnectedComponent≤κ):bV T κ E D:=by
 simpa only [univ_inter,inter_eq_left.mpr sub] using (j3 tree hk D hc).inter E
end Erdos743.bx
namespace Erdos743.bA
open SimpleGraph Set
open cG
open scoped Classical
variable {U V:Type*}
structure Partial (T:SimpleGraph U) (G:SimpleGraph V) (S:Set U) where
 map:S↪V
 adj:∀⦃x y:S⦄,T.Adj x.val y.val→G.Adj (map x) (map y)
namespace Partial
variable {T:SimpleGraph U} {G:SimpleGraph V} {S P Q:Set U}
def a0 (e:Partial T G S) (P:Set U):Set V:=
 e.map '' {x:S | x.val∉P}
def b7 (e:Partial T G Q) (f:Partial T G S) (h:S⊆Q):Prop:=
 ∀x:S,e.map ⟨x.val,h x.property⟩=f.map x
theorem ib (f:Partial T G S) (g:Partial T G P)
   (aq:∀ {x y},x∈P→y∈S\P→T.Adj x y→x∈S)
   (av:∀ (x:S) (hp:x.val∈P),g.map ⟨x.val,hp⟩=f.map x)
   (ax:Disjoint (range g.map) (f.a0 P)):
   ∃e:Partial T G (S∪P),e.b7 f subset_union_left∧
     e.b7 g subset_union_right∧range e.map=range f.map∪range g.map:=by
 have cross (a:S) (b:P):f.map a=g.map b↔a.val=b.val:=by
   constructor
   · intro eq
     by_cases h:a.val∈P
     · exact congrArg Subtype.val (g.map.injective ((av a h).trans eq))
     · exact (Set.disjoint_left.mp ax ⟨b,eq.symm⟩ ⟨a,h,rfl⟩).elim
   · intro eq
     have h:a.val∈P:=eq▸b.property
     exact (av a h).symm.trans (congrArg g.map (Subtype.ext eq))
 obtain ⟨m,left,right⟩:=aV.aU.eh f.map g.map cross
 have side {x y: (S∪P:Set U)} (h:T.Adj x.val y.val):
     (x.val∈S∧y.val∈S)∨ (x.val∈P∧y.val∈P):=by
   have cx:=x.property
   have cy:=y.property
   by_cases xp:x.val∈P<;>by_cases yp:y.val∈P
   · exact Or.inr ⟨xp,yp⟩
   · exact Or.inl ⟨aq xp ⟨cy.resolve_right yp,yp⟩ h,cy.resolve_right yp⟩
   · exact Or.inl ⟨cx.resolve_right xp,aq yp ⟨cx.resolve_right xp,xp⟩ h.symm⟩
   · exact Or.inl ⟨cx.resolve_right xp,cy.resolve_right yp⟩
 let e:Partial T G (S∪P):=⟨m,by
   intro x y h
   rcases side h with ⟨hx,hy⟩ | ⟨hx,hy⟩
   · exact (left ⟨_,hx⟩).symm▸ (left ⟨_,hy⟩).symm▸f.adj (x:=⟨_,hx⟩) (y:=⟨_,hy⟩) h
   · exact (right ⟨_,hx⟩).symm▸ (right ⟨_,hy⟩).symm▸g.adj (x:=⟨_,hx⟩) (y:=⟨_,hy⟩) h⟩
 refine ⟨e,left,right,Set.Subset.antisymm ?_ (Set.union_subset (fun _ ⟨x,h⟩=> ⟨_,(left x).trans h⟩)
   (fun _ ⟨y,h⟩=> ⟨_,(right y).trans h⟩))⟩
 rintro _ ⟨x,rfl⟩
 exact x.property.imp (fun h=> ⟨⟨_,h⟩,(left ⟨_,h⟩).symm⟩) (fun h=> ⟨⟨_,h⟩,(right ⟨_,h⟩).symm⟩)
theorem glue (f:Partial T G S) (g:Partial T G P)
   (aq:boundary T P⊆S)
   (av:∀ (x:S) (hp:x.val∈P),g.map ⟨x.val,hp⟩=f.map x)
   (ax:Disjoint (range g.map) (f.a0 P)):
   ∃e:Partial T G (S∪P),e.b7 f subset_union_left∧
     e.b7 g subset_union_right∧range e.map=range f.map∪range g.map:=
 f.ib g (fun hx hy h=>aq ⟨hx,_,hy.2,h⟩) av ax
end Partial
end Erdos743.bA
namespace a6
open SimpleGraph Finset
open scoped Classical
structure b4 {U V:Type*} (T:SimpleGraph U) (G:SimpleGraph V)
   (D:Finset U) (f:U→V):Prop where
 inj:Set.InjOn f (D:Set U)
 adj:∀⦃x y⦄,x∈D→y∈D→T.Adj x y→G.Adj (f x) (f y)
section
open Erdos743.bx
variable {U V:Type*} [DecidableEq U] [DecidableEq V]
variable {T:SimpleGraph U} {G H:SimpleGraph V} {D E:Finset U} {f:U→V}
theorem b4.push {x:U} {v:V} (p:b4 T G D f) (hx:x∉D) (free:v∉D.image f)
   (edge:∀y∈D,T.Adj x y→G.Adj (f y) v):b4 T G (insert x D) (Function.update f x v):=
 ⟨by simpa only [coe_insert] using mx hx free p.inj,mw hx p.adj edge⟩
variable [Fintype U] [Fintype V]
theorem j8 {U V:Type*} [DecidableEq V] [Fintype V] (G H:SimpleGraph V) (d κ:ℕ)
   (complete:∀v w,v≠w→G.Adj v w∨H.Adj v w)
   (deg:∀v,(bZ H v).card≤d) (D Y:Finset U) (f:U→V)
   (sub:Y⊆D) (X:Finset V) (bound:Y.card≤κ):
   ∃Q:Finset V,X.card≤Q.card+D.card+κ*d∧
     ∀v∈Q,v∈X∧v∉D.image f∧∀y∈Y,G.Adj (f y) v:=by
 let av:=Y.biUnion (fun y=>bZ H (f y))
 let aq:=D.image f∪av
 have mass:av.card≤κ*d:=card_biUnion_le.trans ((sum_le_sum fun y _=>deg (f y)).trans
   (by simpa using Nat.mul_le_mul_right d bound))
 have size:=(card_union_le (D.image f) av).trans (Nat.add_le_add card_image_le mass)
 have ax:X.card≤ (X\aq).card+aq.card:=card_le_card_sdiff_add_card
 refine ⟨X\aq,by dsimp [aq] at ax⊢;omega,?_⟩
 intro v hv
 obtain ⟨yes,no⟩:=mem_sdiff.mp hv
 have ay:=fun h=>no (mem_union_left av h)
 refine ⟨yes,ay,fun y hy=> (complete _ _ (fun h=>ay (mem_image.mpr ⟨y,sub hy,h⟩))).resolve_right ?_⟩
 exact fun h=>no (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,gg.mpr h⟩))
private theorem lZ {κ d:ℕ} (path:bV T κ E D) (p:b4 T G D f)
   (complete:∀v w,v≠w→G.Adj v w∨H.Adj v w)
   (deg:∀v,(bZ H v).card≤d) (X:Finset V) (av:E.card+κ*d≤X.card):
   ∃g:U→V,b4 T G E g∧ (∀x∈D,g x=f x)∧∀x∈E\D,g x∈X:=by
 induction path generalizing f with
 | done=>exact ⟨f,p,fun _ _=>rfl,by simp⟩
 | @step s x hx count tail ih=>
   have h:=card_le_card tail.subset
   rw [card_insert_of_notMem hx] at h
   obtain ⟨Q,mass,spec⟩:=j8 G H d κ complete deg s (cI T x∩s) f inter_subset_right X count
   obtain ⟨v,aq⟩:=card_pos.mp (by omega :0<Q.card)
   obtain ⟨hv,free,edge⟩:=spec v aq
   obtain ⟨g,pg,eq,new⟩:=ih (p.push hx free fun y hy he=>edge y (mem_inter.mpr ⟨gB.mpr he,hy⟩))
   refine ⟨g,pg,fun y hy=> (eq y (mem_insert_of_mem hy)).trans (Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _),?_⟩
   intro y hy
   by_cases he:y=x
   · subst y
     simpa only [eq x (mem_insert_self x s),Function.update_self] using hv
   · exact new y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun hm=> (mem_insert.mp hm).elim he (mem_sdiff.mp hy).2⟩)
end
theorem b4.extend {U V:Type*} [Fintype U] [Fintype V] [DecidableEq U]
   {T:SimpleGraph U} (ht:T.IsTree) {G H:SimpleGraph V} {d κ:ℕ}
   (complete:∀a b,a≠b→G.Adj a b∨H.Adj a b)
   (av:∀a,(univ.filter fun b=>H.Adj a b).card≤d)
   {D E:Finset U} {f:U→V} (hf:b4 T G D f) (ax:D⊆E)
   (aA:1≤κ) (hcomp:Nat.card (T.induce (D:Set U)).ConnectedComponent≤κ)
   (X:Finset V) (aq:E.card+κ*d≤X.card):
   ∃g:U→V,b4 T G E g∧ (∀x∈D,g x=f x)∧
     ∀x∈E\D,g x∈X:=by
 exact lZ (Erdos743.bx.jf ht aA ax hcomp) hf complete av X aq
theorem b4.append {U V:Type*} [Fintype U] [DecidableEq U]
   {T:SimpleGraph U} {G:SimpleGraph V} {D P:Finset U} {f:U→V}
   (hf:b4 T G D f) (F: (P:Set U)↪V) (hF: (T.induce (P:Set U)).map F≤G)
   (av:∀x: (P:Set U),x.val∈D→F x=f x.val)
   (ax:∀x: (P:Set U),∀y∈D\P,F x≠f y)
   (aq:∀x∈P\D,∀y∈D\P,¬T.Adj x y):
   ∃g:U→V,b4 T G (D∪P) g∧
     (∀x∈D,g x=f x)∧ (∀x: (P:Set U),g x.val=F x):=by
 classical
 let aA:Erdos743.bA.Partial T G (↑D:Set U):=
   ⟨⟨fun x=>f x,fun x y he=>Subtype.ext (hf.inj x.property y.property he)⟩,
     fun {x y} h=>hf.adj x.property y.property h⟩
 let new:Erdos743.bA.Partial T G (↑P:Set U):=
   ⟨F,fun {_ _} h=>hF (map_adj_apply.mpr h)⟩
 obtain ⟨m,left,right,_⟩:=aA.ib new (fun hp hy adj=>Classical.byContradiction fun hd=>
   aq _ (mem_sdiff.mpr ⟨hp,hd⟩) _ (mem_sdiff.mpr hy) adj)
   (fun x hp=>av ⟨_,hp⟩ x.property) (Set.disjoint_left.mpr (by
     rintro z ⟨x,rfl⟩ ⟨y,hp,eq⟩
     exact ax x _ (mem_sdiff.mpr ⟨y.property,hp⟩) eq.symm))
 let g (x:U):=if h:x∈ (↑D∪↑P:Set U) then m.map ⟨x,h⟩ else f x
 have step {x:U} (h:x∈D∪P):g x=m.map ⟨x,mem_union.mp h⟩:=dif_pos _
 refine ⟨g,⟨?_,?_⟩,fun x hx=> (step (mem_union_left _ hx)).trans (left ⟨_,hx⟩),
   fun x=> (step (mem_union_right _ x.property)).trans (right x)⟩
 · intro x hx y hy eq
   exact congrArg Subtype.val (m.map.injective ((step hx).symm.trans (eq.trans (step hy))))
 · intro x y hx hy h;rw [step hx,step hy];exact m.adj h
theorem eI {U V:Type*} [Finite U] [LinearOrder V]
   {T:SimpleGraph U} {P:Set U} {f:U→V} (F:P→V)
   (hF:∀x:P,f x.val=F x) (x:P) (aq:∀y,T.Adj x.val y→y∈P):
   (bf T f x.val).ncard≤ (bf (T.induce P) F x).ncard:=by
 have av:bf T f x.val⊆Subtype.val '' bf (T.induce P) F x:=by
   intro y hy
   exact ⟨⟨y,aq y hy.1⟩,⟨hy.1,(hF x)▸ (hF ⟨y,aq y hy.1⟩)▸hy.2⟩,rfl⟩
 exact (Set.ncard_le_ncard av).trans (Set.ncard_image_le (Set.toFinite _))
end a6
namespace a6
open SimpleGraph
abbrev iZ {U:Type*} (T:SimpleGraph U) (p:U→Prop):=
 {u:U//p u∧ ∃! v,T.Adj u v}
end a6
namespace a6
open SimpleGraph Finset
open Erdos743.bG
open scoped Classical
noncomputable def c6 {U:Type*} [DecidableEq U] (T:SimpleGraph U)
   (M:Set U) (P:Finset U):Finset (P:Set U):=
 P.attach.filter fun x=>x.val∈markedBoundary T M (P:Set U)
@[simp] theorem cH {U:Type*} [DecidableEq U] (T:SimpleGraph U)
   (M:Set U) (P:Finset U) (x: (P:Set U)):
   x∈c6 T M P↔x.val∈markedBoundary T M (P:Set U):=by
 classical
 simp [c6]
theorem gw {U:Type*} [Finite U] [DecidableEq U] (T:SimpleGraph U)
   (M:Set U) (P:Finset U): (c6 T M P).card=
     (markedBoundary T M (P:Set U)).ncard:=by
 classical
 rw [←Set.ncard_coe_finset,←Set.ncard_image_of_injective _ Subtype.val_injective]
 congr 1
 ext x
 constructor
 · rintro ⟨a,ha,rfl⟩
   exact (cH T M P a).mp ha
 · intro hx
   exact ⟨⟨x,bO T M _ hx⟩,(cH T M P _).mpr hx,rfl⟩
theorem gN {U:Type*} [Finite U] [DecidableEq U] (T:SimpleGraph U)
   (M:Set U) (P:Finset U):
   Nat.card (iZ (T.induce (P:Set U)) fun x=>x∉c6 T M P)≤
     aB T M (P:Set U):=by
 classical
 rw [aB,←Nat.card_coe_set_eq]
 let f (x:iZ (T.induce (P:Set U)) (fun x=>x∉c6 T M P)):
     bg T M (P:Set U):=
   ⟨x.val.val,(eC T x.val).mpr
     ⟨fun h=>x.property.1 ((cH T M P x.val).mpr h),x.property.2⟩⟩
 exact Nat.card_le_card_of_injective f (fun _ _ h=>
   Subtype.ext (Subtype.ext (congrArg (Subtype.val:bg T M (P:Set U)→U) h)))
end a6
namespace a6
open SimpleGraph Finset
open scoped Classical
inductive en {U:Type*} [Fintype U] [DecidableEq U]
   (T:SimpleGraph U) (C:Finset U):Prop where
 | proper (P:Finset U) (ax:C⊆P) (hP: (T.induce (P:Set U)).Connected)
     (aq:100*P.card≤99*Fintype.card U):en T C
 | artificial (u v:U) (p:T.Walk u v) (hp:p.IsPath) (hC:C={u,v})
     (hlen:6≤p.length) (av:99*Fintype.card U≤100* (p.length+1)):en T C
theorem jq {U:Type*} [Fintype U] [DecidableEq U]
   (T:SimpleGraph U) (ht:T.IsTree) (C:Finset U) (hC:C.card≤2)
   (aY:8≤Fintype.card U):en T C:=by
 classical
 have small (u:U) (hu:C⊆ {u}):en T C:=by
   refine .proper {u} hu ?_ (by simp only [card_singleton];omega)
   rw [connected_iff_exists_forall_reachable]
   let root:↥((↑({u}:Finset U)):Set U):=⟨u,mem_singleton_self _⟩
   refine ⟨root,fun w=> ?_⟩
   have h:w=root:=Subtype.ext (mem_singleton.mp w.property)
   rw [h]
 by_cases hzero:C= ∅
 · obtain ⟨u⟩:=ht.connected.nonempty
   exact small u (hzero.symm▸empty_subset _)
 by_cases aA:C.card=1
 · obtain ⟨u,hu⟩:=card_eq_one.mp aA
   exact small u (hu.symm▸Subset.rfl)
 have bm:0<C.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hzero)
 obtain ⟨u,v,_huv,rfl⟩:=card_eq_two.mp (show C.card=2 by omega)
 obtain ⟨p,hp⟩:=ht.connected.exists_isPath u v
 by_cases ax:99*Fintype.card U≤100* (p.length+1)
 · exact .artificial u v p hp rfl (by omega) ax
 · let P:=p.support.toFinset
   have hP (x:U):x∈P↔x∈p.support:=List.mem_toFinset
   have aX: ({u,v}:Finset U)⊆P:=by
     intro x hx
     rcases mem_insert.mp hx with rfl | hx
     · exact (hP _).mpr p.start_mem_support
     · obtain rfl:=mem_singleton.mp hx
       exact (hP _).mpr p.end_mem_support
   have av: (T.induce (P:Set U)).Connected:=by
     have he: (P:Set U)={x | x∈p.support}:=Set.ext hP
     rw [he]
     exact p.connected_induce_support
   have aq:P.card=p.length+1:=
     (List.toFinset_card_of_nodup hp.support_nodup).trans p.length_support
   exact .proper P aX av (by rw [aq];omega)
end a6
namespace a6
open SimpleGraph Finset
open scoped Classical
theorem jE {U:Type*} [Finite U] (T:SimpleGraph U)
   (hT:T.IsTree) (S:Set U) (hS: (T.induce S).Connected)
   (i: (T.induce Sᶜ).ConnectedComponent):
   ∃z∈c9 T S i, ∃! y,T.Adj z y:=by
 classical
 let F:=(c9 T S i).toFinite.toFinset
 obtain ⟨u,hu⟩:=i.nonempty_supp
 have hF:F.Nonempty:=⟨u.val,(c9 T S i).toFinite.mem_toFinset.mpr ⟨u,hu,rfl⟩⟩
 obtain ⟨⟨r,b⟩,aY,aA⟩:=jP hT S hS i
 obtain ⟨z,hz,aX⟩:=exists_max_image F (T.dist r) hF
 have aq:z∈c9 T S i:=(c9 T S i).toFinite.mem_toFinset.mp hz
 have ax:z≠r:=fun he=>Set.disjoint_left.mp (k6 S i) aY.1 (he▸aq)
 obtain ⟨p,hp,hu⟩:=c0.dr hT ax
 refine ⟨z,aq,p,hp.1, ?_⟩
 intro y hy
 apply hu
 refine ⟨hy, ?_⟩
 by_cases av:y∈S
 · have h:=aA (y,z) ⟨av,aq,hy.symm⟩
   have bB:y=r:=congrArg Prod.fst h
   subst y
   have bz:T.dist r z≠0:=fun h=>ax ((hT.connected.dist_eq_zero_iff.mp h).symm)
   simp only [SimpleGraph.dist_self]
   omega
 · have bm:y∈c9 T S i:=by
     obtain ⟨a,ha,rfl⟩:=aq
     let y':↑(Sᶜ):=⟨y,av⟩
     have h: (T.induce Sᶜ).Adj a y':=hy
     exact ⟨y',(i.mem_supp_congr_adj h).mp ha,rfl⟩
   have hle:=aX y ((c9 T S i).toFinite.mem_toFinset.mpr bm)
   have bs:=c0.e5 hT r hy
   omega
theorem h7 {U:Type*} [Fintype U] {T:SimpleGraph U}
   (ht:T.IsTree) {K:Finset U} (conn: (T.induce (K:Set U)).Connected)
   (J:Finset U) (cross:∀x∈J,x∉K∧∃y∈K,T.Adj x y):
   J.card≤Nat.card {u:U//u∉K∧ ∃! v,T.Adj u v}:=by
 classical
 let i (x:J):T.ComponentCompl K:=T.componentComplMk (cross x x.property).1
 have mem (x:J):x.val∈i x:=T.componentComplMk_mem _
 choose leaf av degree using fun c:T.ComponentCompl K=>jE T ht K conn c
 have aq (c:T.ComponentCompl K):leaf c∈c:=by
   obtain ⟨v,hv,e⟩:=av c
   exact e▸ ⟨v.property,hv⟩
 let f (x:J): {u:U//u∉K∧ ∃! v,T.Adj u v}:=
   ⟨leaf (i x),ComponentCompl.notMem_of_mem (aq _),degree _⟩
 rw [←Nat.card_eq_finsetCard]
 apply Nat.card_le_card_of_injective f
 intro x y eq
 have e:leaf (i x)=leaf (i y):=congrArg Subtype.val eq
 have ax:i x=i y:=ComponentCompl.pairwise_disjoint.eq
   (Set.not_disjoint_iff.mpr ⟨_,aq (i x),e.symm▸aq (i y)⟩)
 obtain ⟨p,hp,aA⟩:=(cross x x.property).2
 obtain ⟨q,hq,aX⟩:=(cross y y.property).2
 exact Subtype.ext (Erdos743.c8.dQ T (i x) ht.isAcyclic conn.preconnected
   hp hq (mem x) (ax.symm▸mem y) aA.symm aX.symm).2.symm
theorem k3 {U:Type*} [Fintype U] (T:SimpleGraph U)
   (hT:T.IsTree) (P C:Finset U) (hP: (T.induce (P:Set U)).Connected)
   (hC:C⊆P):
   ∃B:Finset U,P⊆B∧ (T.induce (B:Set U)).Connected∧
     (∀v,v∈B↔v∈P∨∃u∈C,T.Adj u v)∧
     (∀u∈C,∀v,T.Adj u v→v∈B)∧
     B.card≤P.card+Nat.card {u:U//u∉P∧ ∃! v,T.Adj u v}:=by
 classical
 let N:=univ.filter fun v=>v∉P∧∃u∈C,T.Adj u v
 let B:=P∪N
 have aq:P⊆B:=subset_union_left
 have hN (v:N):v.val∉P∧∃u∈C,T.Adj u v.val:=(mem_filter.mp v.property).2
 have ax:N.card≤Nat.card {u:U//u∉P∧ ∃! v,T.Adj u v}:=by
   apply h7 hT hP
   intro x hx
   obtain ⟨hn,u,hu,e⟩:=hN ⟨x,hx⟩
   exact ⟨hn,u,hC hu,e.symm⟩
 have aA: (T.induce (B:Set U)).Connected:=by
   obtain ⟨r⟩:=hP.nonempty
   let j:T.induce (P:Set U)→g T.induce (B:Set U):=
     ⟨fun a=> ⟨a.val,aq a.property⟩,fun h=>h⟩
   rw [connected_iff_exists_forall_reachable]
   refine ⟨j r, ?_⟩
   intro v
   obtain hv | hv:=mem_union.mp v.property
   · exact (hP r ⟨v.val,hv⟩).map j
   · obtain ⟨u,hu,av⟩:=(hN ⟨v.val,hv⟩).2
     have h:=(hP r ⟨u,hC hu⟩).map j
     have aX: (T.induce (B:Set U)).Adj (j ⟨u,hC hu⟩) v:=av
     exact h.trans aX.reachable
 refine ⟨B,aq,aA, ?_, ?_,(card_union_le P N).trans (Nat.add_le_add_left ax _)⟩
 · intro v
   change v∈P∪N↔_
   simp only [mem_union,N,mem_filter,mem_univ,true_and]
   tauto
 · intro u hu v av
   by_cases hv:v∈P
   · exact aq hv
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv,u,hu,av⟩)
end a6
namespace a6
open Finset SimpleGraph
open scoped Classical
theorem i3 {I U V:Type*} {K:Finset U} {X:Finset V}
   (A:I→Finset U) (W:I→Finset V)
   (core:∀x,x∈K↔∀i,x∉A i)
   (own:∀ {x i j},x∈A i→x∈A j→i=j)
   (sep:Pairwise fun i j=>Disjoint (W i) (W j)) (aq:∀i,Disjoint (W i) X)
   (f:K↪V) (fm:∀x,f x∈X) (e:∀i,A i↪V) (em:∀i x,e i x∈W i):
   ∃F:U↪V,(∀x:K,F x=f x)∧ (∀i (x:A i),F x=e i x)∧
     (∀x,F x∈X∨∃i,F x∈W i)∧ (∀i x,F x∈W i↔x∈A i):=by
 classical
 let S:Option I→Set U:=fun i=>i.elim K (fun j=>A j)
 let B:Option I→Set V:=fun i=>i.elim X (fun j=>W j)
 have part (x:U): ∃! i,x∈S i:=by
   by_cases hx:x∈K
   · refine ⟨none,hx,?_⟩
     rintro (_ | j) hj
     · rfl
     · exact ((core x).mp hx j hj).elim
   · obtain ⟨i,hi⟩:∃i,x∈A i:=by simpa only [core,not_forall,not_not] using hx
     refine ⟨some i,hi,?_⟩
     rintro (_ | j) hj
     · exact (hx hj).elim
     · exact congrArg some (own hj hi)
 have aX:Pairwise fun i j=>Disjoint (B i) (B j):=by
   rintro (_ | i) (_ | j) h
   · exact (h rfl).elim
   · exact Finset.disjoint_coe.mpr (aq j).symm
   · exact Finset.disjoint_coe.mpr (aq i)
   · exact Finset.disjoint_coe.mpr (sep (fun eq=>h (congrArg some eq)))
 let E:=Set.sigmaEquiv S part
 let av:∀i,S i↪B i
   | none=>f.codRestrict _ fm
   | some i=> (e i).codRestrict _ (em i)
 let F:=E.symm.toEmbedding.trans
   ((Function.Embedding.sigmaMap (Function.Embedding.refl _) av).trans (Function.Embedding.sigmaSet aX))
 have eq (i) (x:S i):F x.val=(av i x).val:=by
   change F (E ⟨i,x⟩)=_
   simp [F];rfl
 have aA (x): (x∈K∧F x∈X)∨∃i,x∈A i∧F x∈W i:=by
   obtain ⟨⟨(_ | i),a⟩,rfl⟩:=E.surjective x
   · exact Or.inl ⟨a.property,(eq none a).symm▸fm a⟩
   · exact Or.inr ⟨i,a.property,(eq (some i) a).symm▸em i a⟩
 refine ⟨F,eq none,fun i=>eq (some i),fun x=> (aA x).imp And.right (fun ⟨i,_,h⟩=> ⟨i,h⟩),?_⟩
 intro i x
 refine ⟨fun h=> ?_,fun h=> (eq (some i) ⟨x,h⟩).symm▸em i ⟨x,h⟩⟩
 obtain ⟨_,hx⟩ | ⟨j,hx,hw⟩:=aA x
 · exact (Finset.disjoint_left.mp (aq i) h hx).elim
 by_cases ax:i=j
 · exact ax.symm▸hx
 · exact (Finset.disjoint_left.mp (sep ax) h hw).elim
theorem dO {U:Type*} {T:SimpleGraph U} {u v:U} (ht:T.IsTree) (p:T.Walk u v) (hp:p.IsPath):
   T.dist u v=p.length:=by
 obtain ⟨q,hq⟩:=ht.connected.exists_walk_length_eq_dist u v
 have eq:q=p:=congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim
   ⟨q,q.isPath_of_length_eq_dist hq⟩ ⟨p,hp⟩)
 exact hq.symm.trans (congrArg Walk.length eq)
theorem l0 {U:Type*} {T:SimpleGraph U} (ht:T.IsTree)
   {K:Set U} (conn: (T.induce K).Connected) {r x y:U}
   (hr:r∈K) (hx:x∉K) (hy:y∈K) (edge:T.Adj x y):
   T.dist r y<T.dist r x:=by
 obtain ⟨q,hq⟩:=(conn ⟨r,hr⟩ ⟨y,hy⟩).exists_isPath
 let i:T.induce K↪g T:=Embedding.induce _
 let p:T.Walk r y:=q.map i.toHom
 have hp:p.IsPath:=hq.map i.injective
 have hn:x∉p.support:=by
   change x∉ (q.map i.toHom).support
   rw [Walk.support_map]
   rintro h
   obtain ⟨a,_,e⟩:=List.mem_map.mp h
   exact hx (show x∈K from e▸a.property)
 rw [dO ht p hp,dO ht (p.concat edge.symm) (hp.concat hn edge.symm),Walk.length_concat]
 exact Nat.lt_succ_self _
theorem f7 {U V:Type*} [LinearOrder V] (A:Finset U) (Y:Finset V)
   (depth:U→ℕ) (size:A.card=Y.card):
   ∃f:A↪V,Set.range f=(Y:Set V)∧∀x y:A,depth y<depth x→f x<f y:=by
 classical
 obtain ⟨e,mono⟩:=c0.jh (fun x:A=>depth x)
 let o:=Y.orderIsoOfFin (size.symm.trans (Fintype.card_coe A).symm)
 let f:=(e.trans Fin.revPerm).trans o.toEquiv
 refine ⟨f.toEmbedding.trans (Function.Embedding.subtype _),?_,fun x y h=>
   o.strictMono (Fin.rev_lt_rev.mpr (mono h))⟩
 change Set.range (Subtype.val∘f)=(Y:Set V)
 rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_coe]
end a6
namespace a6.bb
open Finset SimpleGraph
open scoped Classical
variable {U:Type*} [Fintype U] [DecidableEq U]
abbrev a2 (K:Finset U):Finset U:=univ\K
noncomputable def roots (T:SimpleGraph U) (K:Finset U):Finset U:=
 (a2 K).filter fun x=>∃y∈K,T.Adj x y
private theorem j2 (T:SimpleGraph U) (K:Finset U) (x:roots T K):
   ∃y:K,T.Adj x.val y.val:=by
 obtain ⟨y,hy,e⟩:=(mem_filter.mp x.property).2
 exact ⟨⟨y,hy⟩,e⟩
noncomputable def parent (T:SimpleGraph U) (K:Finset U) (x:roots T K):K:=
 (j2 T K x).choose
theorem dA (T:SimpleGraph U) (K:Finset U) (x:roots T K):T.Adj x.val (parent T K x).val:=
 (j2 T K x).choose_spec
theorem fill {V:Type*} [LinearOrder V] (T:SimpleGraph U) (hT:T.IsTree)
   (K:Finset U) (kc: (T.induce (K:Set U)).Connected) (t:U) (kt:t∈K)
   (G:SimpleGraph V) (W X R:Finset V) (av:R⊆W)
   (last:∀a∈W\R,∀b∈R,a<b)
   (balance: (a2 K).card+R.card=W.card+ (roots T K).card)
   (bz:∀a∈W,∀b∈W,a≠b→G.Adj a b)
   (aX:∀a∈W,∀b∈X,a<b)
   (f:K↪V) (fm:∀x,f x∈X) (fe:∀ {a b:K},T.Adj a.val b.val→G.Adj (f a) (f b))
   (b:roots T K↪V) (bm:∀x,b x∈R) (be:∀x,G.Adj (f (parent T K x)) (b x)):
   ∃F:U↪V,(∀x:K,F x.val=f x)∧T.map F≤G∧
     (∀x∈K,F x∈X)∧ (∀x∉K,F x∈W)∧∀x∉K, ∃! y,T.Adj x y∧F x<F y:=by
 classical
 let O:=a2 K
 let J:=roots T K
 let L:=O\J
 let Y:=W\R
 have jo:J⊆O:=filter_subset _ _
 have ko {x:U} (hx:x∈O):x∉K:=(mem_sdiff.mp hx).2
 have om {x:U} (hx:x∉K):x∈O:=mem_sdiff.mpr ⟨mem_univ _,hx⟩
 have aq {x:U} (hk:x∉K) (hj:x∉J):x∈L:=mem_sdiff.mpr ⟨om hk,hj⟩
 have cy:L.card=Y.card:=by
   have h₁:=card_sdiff_add_card_eq_card jo
   have h₂:=card_sdiff_add_card_eq_card av
   change L.card+J.card=O.card at h₁
   change Y.card+R.card=W.card at h₂
   change O.card+R.card=W.card+J.card at balance
   omega
 obtain ⟨l,lr,ll⟩:=a6.f7 L Y (T.dist t) cy
 have lm (x:L):l x∈Y:=show l x∈ (Y:Set V) from lr▸Set.mem_range_self x
 let A:Bool→Finset U | false=>J | true=>L
 let B:Bool→Finset V | false=>R | true=>Y
 let label:∀i,A i↪V | false=>b | true=>l
 have aa {x} (hi:x∈J):x∉K:=ko (jo hi)
 have core (x):x∈K↔∀i,x∉A i:=by
   refine ⟨fun hk i=> ?_,fun h=>by_contradiction fun hk=> ?_⟩
   · cases i
     · exact fun hi=>aa hi hk
     · exact fun hi=>ko (mem_sdiff.mp hi).1 hk
   · by_cases hj:x∈J
     · exact h false hj
     · exact h true (aq hk hj)
 have own {x i j} (hi:x∈A i) (hj:x∈A j):i=j:=by
   cases i<;>cases j<;>first | rfl | exact ((mem_sdiff.mp hi).2 hj).elim | exact ((mem_sdiff.mp hj).2 hi).elim
 have sep:Pairwise fun i j=>Disjoint (B i) (B j):=by
   have dj:Disjoint R Y:=disjoint_left.mpr fun x hx hy=> (mem_sdiff.mp hy).2 hx
   intro i j h;cases i<;>cases j<;>first | exact (h rfl).elim | exact dj | exact dj.symm
 have wx:Disjoint W X:=disjoint_left.mpr fun z hw hx=> (aX z hw z hx).false
 have bB (i):Disjoint (B i) X:=by
   cases i
   · exact wx.mono_left av
   · exact wx.mono_left sdiff_subset
 obtain ⟨F,fk,aA,_,color⟩:=a6.i3 A B core own sep bB f fm label (by
   intro i;cases i;exact bm;exact lm)
 have fj (x:J):F x=b x:=aA false x
 have fl (x:L):F x=l x:=aA true x
 have fX {x:U} (hx:x∈K):F x∈X:=(fk ⟨x,hx⟩).symm▸fm ⟨x,hx⟩
 have fW {x:U} (hx:x∉K):F x∈W:=by
   by_cases hj:x∈J
   · exact av ((color false x).mpr hj)
   · exact (mem_sdiff.mp ((color true x).mpr (aq hx hj))).1
 have down {x y:U} (hx:x∉K) (hy:y∈K) (e:T.Adj x y):T.dist t y<T.dist t x:=
   a6.l0 hT kc kt hx hy e
 have aY {x} (hx:x∉K):x≠t:=fun eq=>hx (eq.symm▸kt)
 let p:=parent T K
 have hp:=dA T K
 have ax (x:J) (y:U) (e:T.Adj x.val y) (lt:T.dist t y<T.dist t x.val):
     y=(p x).val:=by
   obtain ⟨z,_,uniq⟩:=c0.dr hT (aY (aa x.property))
   exact (uniq y ⟨e,lt⟩).trans (uniq _ ⟨hp x,down (aa x.property) (p x).property (hp x)⟩).symm
 have cross {x y:U} (hx:x∉K) (hy:y∈K) (e:T.Adj x y):G.Adj (F y) (F x):=by
   let a:J:=⟨x,mem_filter.mpr ⟨om hx,y,hy,e⟩⟩
   have h:p a=⟨y,hy⟩:=Subtype.ext (ax a y e (down hx hy e)).symm
   rw [fk ⟨y,hy⟩,fj a,←h]
   exact be a
 have bs {x y:U} (hx:x∉K) (e:T.Adj x y) (dep:T.dist t y<T.dist t x):F x<F y:=by
   by_cases hy:y∈K
   · exact aX _ (fW hx) _ (fX hy)
   have nx:x∉J:=fun h=>hy ((ax ⟨x,h⟩ y e dep).symm▸ (p ⟨x,h⟩).property)
   let a:L:=⟨x,aq hx nx⟩
   rw [fl a]
   by_cases hj:y∈J
   · rw [fj ⟨y,hj⟩];exact last _ (lm a) _ (bm ⟨y,hj⟩)
   · rw [fl ⟨y,aq hy hj⟩];exact ll a ⟨y,aq hy hj⟩ dep
 refine ⟨F,fk,(map_le_iff_le_comap ..).mpr ?_,fun _=>fX,fun _=>fW,?_⟩
 · intro x y e
   change G.Adj (F x) (F y)
   by_cases hx:x∈K<;>by_cases hy:y∈K
   · rw [fk ⟨x,hx⟩,fk ⟨y,hy⟩];exact fe e
   · exact cross hy hx e.symm
   · exact (cross hx hy e).symm
   · exact bz _ (fW hx) _ (fW hy) (F.injective.ne e.ne)
 intro x hx
 obtain ⟨y,hy,uniq⟩:=c0.dr hT (aY hx)
 refine ⟨y,⟨hy.1,bs hx hy.1 hy.2⟩,?_⟩
 rintro z ⟨e,lt⟩
 apply uniq z
 refine ⟨e,?_⟩
 rcases c0.e5 hT t e with hh | hh
 · have nz:z∉K:=fun h=> (down hx h e).not_ge (by omega)
   exact ((bs nz e.symm (by omega)).not_gt lt).elim
 · omega
end a6.bb
namespace a6
open Finset SimpleGraph
open scoped Classical
private theorem m8 {V:Type*} [DecidableEq V]
   (G:SimpleGraph V) (X R:Finset V) (m g q:ℕ)
   (hR:R.card=m+g) (av:R.card≤101* (g+1))
   (aq:∀z∈R,(X.filter fun x=>¬G.Adj z x).card≤q):
   (X\X.filter (fun x=>m≤ (R.filter (G.Adj x)).card)).card≤101*q:=by
 classical
 let Q:=X\X.filter (fun x=>m≤ (R.filter (G.Adj x)).card)
 have hb (x:V) (hx:x∈Q):g+1≤ (R.filter fun z=>¬G.Adj x z).card:=by
   have hs:=card_filter_add_card_filter_not (s:=R) (G.Adj x)
   obtain ⟨hx,hn⟩:=mem_sdiff.mp hx
   have ht:¬m≤ (R.filter (G.Adj x)).card:=fun h=>hn (mem_filter.mpr ⟨hx,h⟩)
   omega
 have hbound:Q.card* (g+1)≤R.card*q:=by
   simpa only [nsmul_eq_mul,Nat.cast_id] using card_nsmul_le_card_nsmul (s:=Q) (t:=R)
     (fun x z=>¬G.Adj x z) hb (fun z hz=>
       (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by simpa only [G.adj_comm] using aq z hz))
 exact Nat.le_of_mul_le_mul_right
   (hbound.trans ((Nat.mul_le_mul_right q av).trans_eq (by ac_rfl))) (by omega)
private theorem kr {I V:Type*} [Fintype I] [DecidableEq V]
   (aG:I→Finset V) (aq:∀i,Fintype.card I≤ (aG i).card):
   ∃f:I↪V,∀i,f i∈aG i:=by
 classical
 obtain ⟨f,inj,mem⟩:=(all_card_le_biUnion_card_iff_exists_injective aG).mp (fun S=>by
   obtain rfl | ⟨i,hi⟩:=S.eq_empty_or_nonempty
   · simp
   exact (card_le_univ S).trans ((aq i).trans (card_le_card (subset_biUnion_of_mem aG hi))))
 exact ⟨⟨f,inj⟩,mem⟩
open Erdos743.bG
structure fq {U V:Type*} [DecidableEq U] [LinearOrder V] (T:SimpleGraph U) (G:SimpleGraph V)
   (M:Set U) (P:Finset U) (W X:Finset V) (q δ:ℕ) where
 aa:Finset U
 inside:aa⊆P
 unmarked:∀x∈aa,x∉markedBoundary T M (P:Set U)
 mass:W.card≤aa.card+δ
 good:Finset V
 bad: (X\good).card≤101*q
 fill (f:U→V) (valid:b4 T G (P\aa) f)
   (aq:∀x∈P\aa,f x∈X) (ay:∀x∈P\aa,x∉M→f x∈good):
   ∃e: (P:Set U)↪V,(∀x: (P:Set U),x.val∉aa→e x=f x.val)∧
     (∀x: (P:Set U),x.val∈aa→e x∈W)∧ (T.induce (P:Set U)).map e≤G∧
     ∀x: (P:Set U),x.val∈aa→ (bf (T.induce (P:Set U)) e x).ncard≤1
theorem mo {U V:Type*} [Finite U] [DecidableEq U] [LinearOrder V]
   (T:SimpleGraph U) (G:SimpleGraph V) (M:Set U) (P:Finset U)
   (W X:Finset V) (q:ℕ) (ht: (T.induce (P:Set U)).IsTree)
   (av:Finset (P:Set U)) (hC:c6 T M P⊆av)
   (hK: ((T.induce (P:Set U)).induce (av:Set (P:Set U))).Connected)
   (cb:100*av.card≤99*P.card) (cL:20000*W.card≤P.card)
   (bz:∀u∈W,∀v∈W,u≠v→G.Adj u v)
   (cR:∀u∈W,(X.filter fun v=>¬G.Adj u v).card≤q)
   (bB:∀u∈W,∀v∈X,u<v):
   Nonempty (fq T G M P W X q ((aB T M (P:Set U)-1)/100)):=by
 classical
 let S:=T.induce (P:Set U)
 let C:=c6 T M P
 let ℓ:=aB T M (P:Set U)
 let g:=min W.card ((ℓ-1)/100)
 have hg:g≤ (ℓ-1)/100:=min_le_right ..
 have dT:g≤W.card:=min_le_left ..
 have cy:Fintype.card (P:Set U)=P.card:=Fintype.card_coe P
 rw [←cy] at cb cL
 obtain ⟨B,dH,hB,_,dk,ea⟩:=k3 S ht av C hK hC
 have aX (A:Finset (P:Set U)) (ds:C⊆A):
     Nat.card {u: (P:Set U)//u∉A∧ ∃! v,S.Adj u v}≤ℓ:=
   (Nat.card_mono (Set.toFinite {u: (P:Set U) | u∉C∧ ∃! v,S.Adj u v})
     (fun _ h=> ⟨fun hu=>h.1 (ds hu),h.2⟩)).trans (gN T M P)
 have cx:B.card+ (W.card-g)≤Fintype.card (P:Set U):=by
   by_cases h:W.card≤ (ℓ-1)/100
   · simpa [g,min_eq_left h] using card_le_univ B
   · have upper:=aX av hC
     have low:=(Nat.div_lt_iff_lt_mul (by decide :0<100)).mp (Nat.lt_of_not_ge h)
     omega
 obtain ⟨K,bK,ck,kc⟩:=Erdos743.c8.g1 S ht.connected
   B hB (Fintype.card (P:Set U)- (W.card-g))
   (Nat.le_sub_of_add_le cx) (Nat.sub_le ..)
 have cK:C⊆K:=hC.trans (dH.trans bK)
 let J:=bb.roots S K
 have aY (x: (P:Set U)) (hx:x∈J):
     x∉K∧∃y∈K,S.Adj x y:=by
   simpa only [J,bb.roots,bb.a2,mem_filter,mem_sdiff,mem_univ,true_and] using hx
 have eb:J.card≤ℓ:=(h7 ht kc J aY).trans (aX K cK)
 have aA: (bb.a2 K).card=W.card-g:=by
   rw [bb.a2,card_sdiff_of_subset (subset_univ K),card_univ,ck]
   omega
 have bs:J.card+g≤W.card:=by
   have h:=card_le_card (filter_subset _ _:J⊆bb.a2 K)
   rw [aA] at h
   exact (Nat.le_sub_iff_add_le dT).mp h
 have bound:J.card+g≤101* (g+1):=by omega
 obtain ⟨R,bm,cr,last⟩:=g8 W (J.card+g) bs
 let good:=X.filter fun v=>J.card≤ (R.filter (G.Adj v)).card
 have dj: (X\good).card≤101*q:=
   m8 G X R J.card g q cr (cr▸bound) (fun z hz=>cR z (bm hz))
 let val: (P:Set U)↪U:=⟨Subtype.val,Subtype.val_injective⟩
 let aa:=(bb.a2 K).map val
 have ax (x: (P:Set U)):x.val∈aa↔x∉K:=by
   change val x∈ (bb.a2 K).map val↔_
   simp [bb.a2]
 refine ⟨⟨aa, ?_, ?_, ?_,good,dj, ?_⟩⟩
 · intro x hx
   obtain ⟨y,_,rfl⟩:=mem_map.mp hx
   exact y.property
 · intro x hx hm
   obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
   exact (mem_sdiff.mp hy).2 (cK ((cH T M P y).mpr hm))
 · change W.card≤ ((bb.a2 K).map val).card+ (ℓ-1)/100
   rw [card_map,aA]
   omega
 · intro f valid e3 ay
   have aq (x:K):x.val.val∈P\aa:=
     mem_sdiff.mpr ⟨x.val.property,fun h=> (ax x.val).mp h x.property⟩
   let φ:K↪V:=⟨fun x=>f x.val.val,fun a b e=>
     Subtype.ext (Subtype.ext (valid.inj (aq a) (aq b) e))⟩
   have dc (x:J):φ (bb.parent S K x)∈good:=by
     let y:=bb.parent S K x
     apply ay _ (aq y)
     intro hm
     have hc:y.val∈C:=(cH T M P y.val).mpr
       (cY T M _ y.val.property hm)
     exact (aY x x.property).1 (bK (dk y.val hc x (bb.dA S K x).symm))
   obtain ⟨b,hb⟩:=kr (fun x:J=>R.filter (G.Adj (φ (bb.parent S K x))))
     (fun x=>by rw [Fintype.card_coe];exact (mem_filter.mp (dc x)).2)
   obtain ⟨⟨t,kt⟩⟩:=kc.nonempty
   obtain ⟨F,hF,cT,_,hW,cq⟩:=bb.fill S ht K kc t kt G W X R bm last
     (by change (bb.a2 K).card+R.card=W.card+J.card;rw [aA,cr];omega)
     bz bB φ (fun x=>e3 _ (aq x))
     (fun {a b:K} e=>valid.adj (aq a) (aq b) e) b
     (fun x=> (mem_filter.mp (hb x)).1) (fun x=> (mem_filter.mp (hb x)).2)
   refine ⟨F, ?_,fun x hx=>hW x ((ax x).mp hx),cT, ?_⟩
   · intro x hx
     exact hF ⟨x,by by_contra h;exact hx ((ax x).mpr h)⟩
   · intro x hx
     obtain ⟨_,_,unique⟩:=cq x ((ax x).mp hx)
     exact (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb=>
       (unique a ha).trans (unique b hb).symm
end a6
namespace a6
open SimpleGraph Finset
open Erdos743.bG
open scoped Classical
structure fQ {V:Type*} [Fintype V] [LinearOrder V]
   (G H:SimpleGraph V) (W X:Finset V) (d q:ℕ):Prop where
 complete:∀a b,a≠b→G.Adj a b∨H.Adj a b
 degree:∀a,(univ.filter fun b=>H.Adj a b).card≤d
 later:∀a∈W,∀b∈X,a<b
 missing:∀a∈W,(X.filter fun b=>¬G.Adj a b).card≤q
end a6
namespace a6
open SimpleGraph Finset
open scoped Classical
structure d3 {U V:Type*} [DecidableEq U] [LinearOrder V]
   (T:SimpleGraph U) (G:SimpleGraph V) (D:Finset U) (f:U→V)
   (W X:Finset V) (r:V→ℕ) (g:ℕ):Prop where
 embedding:b4 T G D f
 range:∀u∈D,f u∈W∨f u∈X
 gap: (W.filter fun z=>z∉f '' (D:Set U)).card≤g
 right :∀f':U→V,(∀x∈D,f' x=f x)→∀u∈D,f u∈W→
   (bf T f' u).ncard≤r (f' u)
theorem d3.initial {U V:Type*} [DecidableEq U] [LinearOrder V]
   {T:SimpleGraph U} {G:SimpleGraph V} {D:Finset U} {f:U→V}
   (hf:b4 T G D f) (X:Finset V) (r:V→ℕ) (hX:∀u∈D,f u∈X):
   d3 T G D f ∅ X r 0:=
 ⟨hf,fun u hu=>Or.inr (hX u hu),by simp,fun _ _ _ _ hv=> (notMem_empty _ hv).elim⟩
theorem eT {U:Type*} [Finite U] (T:SimpleGraph U) (D A:Set U)
   (hA: (T.induce A).Preconnected):
   Nat.card (T.induce (D∪A)).ConnectedComponent≤Nat.card (T.induce D).ConnectedComponent+1:=by
 rcases A.eq_empty_or_nonempty with empty | ⟨v,hv⟩
 · rw [empty,Set.union_empty]
   exact Nat.le_succ _
 let a:A:=⟨v,hv⟩
 let i:=(T.induceHomOfLE (Set.subset_union_left (s:=D) (t:=A))).toHom
 let j:=(T.induceHomOfLE (Set.subset_union_right (s:=D) (t:=A))).toHom
 let cover:Option (T.induce D).ConnectedComponent→ (T.induce (D∪A)).ConnectedComponent
   | none=> (T.induce (D∪A)).connectedComponentMk (j a)
   | some c=>c.map i
 rw [←Finite.card_option]
 apply Nat.card_le_card_of_surjective cover
 intro c
 obtain ⟨x,rfl⟩:=c.exists_rep
 rcases x.property with h | h
 · exact ⟨some ((T.induce D).connectedComponentMk ⟨x.val,h⟩),rfl⟩
 · exact ⟨none,ConnectedComponent.sound ((hA a ⟨x.val,h⟩).map j)⟩
theorem d3.finish {U V:Type*} [Fintype U] [Fintype V] [DecidableEq U] [LinearOrder V]
   {T:SimpleGraph U} {G H:SimpleGraph V} {D:Finset U} {f:U→V} {W X:Finset V}
   {r:V→ℕ} {g d κ:ℕ} (h:d3 T G D f W X r g) (ht:T.IsTree)
   (complete:∀a b,a≠b→G.Adj a b∨H.Adj a b)
   (bm:∀a,(univ.filter fun b=>H.Adj a b).card≤d)
   (aA:∀a∈W,∀b∈X,a<b)
   (bs:1≤κ) (hcomp:Nat.card (T.induce (D:Set U)).ConnectedComponent≤κ)
   (ax:Fintype.card U+κ*d≤X.card):
   ∃F:U↪V,(∀x∈D,F x=f x)∧T.map F≤G∧
     Set.range F⊆ (↑W:Set V)∪↑X∧
     (W.filter fun z=>z∉Set.range F).card≤g∧
     ∀x,F x∈W→ (bf T F x).ncard≤r (F x):=by
 classical
 obtain ⟨f',hf',aX,hX⟩:=h.embedding.extend ht complete bm (E:=univ) (subset_univ D) bs hcomp X
   (by simpa only [card_univ] using ax)
 let F:U↪V:=⟨f',by simpa only [coe_univ,Set.injOn_univ] using hf'.inj⟩
 have av:∀x∉D,F x∈X:=fun x hx=>hX x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
 have aq (x:U) (hx:x∈D):F x=f x:=aX x hx
 refine ⟨F,aq, ?_, ?_, ?_, ?_⟩
 · rintro _ _ ⟨_,x,y,he,rfl,rfl⟩
   exact hf'.adj (mem_univ _) (mem_univ _) he
 · rintro _ ⟨x,rfl⟩
   by_cases hx:x∈D
   · rw [aq x hx];exact h.range x hx
   · exact Or.inr (av x hx)
 · apply (card_le_card ?_).trans h.gap
   intro z hz
   obtain ⟨hw,hnot⟩:=mem_filter.mp hz
   exact mem_filter.mpr ⟨hw,by
     rintro ⟨x,hx,rfl⟩
     exact hnot ⟨x,aq x hx⟩⟩
 · intro x hx
   have hD:x∈D:=by
     by_contra aY
     exact (lt_irrefl _) (aA _ hx _ (av x aY))
   exact h.right F aq x hD (aq x hD▸hx)
end a6
namespace a6.da
open SimpleGraph Erdos743.c8
open scoped Classical
variable {U:Type*} {T:SimpleGraph U} {u v:U}
structure e9 (p:T.Walk u v) where
 rank:U→Fin (p.length+1)
 at_spine:∀i:Fin (p.length+1),rank (p.getVert i)=i
 connect:∀x,∃q:T.Walk x (p.getVert (rank x)),∀y∈q.support,rank y=rank x
 cross:∀ {x y},T.Adj x y→ rank x<rank y→
   (rank x).val+1=(rank y).val∧x=p.getVert (rank x)∧y=p.getVert (rank y)
theorem ee (ht:T.IsTree) (p:T.Walk u v) (hp:p.IsPath) {i:ℕ}
   (hi:i≤p.length):T.dist u (p.getVert i)=i:=by
 rw [dO ht _ (hp.take i),Walk.take_length,min_eq_left hi]
theorem ja (ht:T.IsTree) (p:T.Walk u v) (hp:p.IsPath) (i:ℕ):
   T.dist v (p.getVert i)=p.length-i:=by
 rw [SimpleGraph.dist_comm,dO ht _ (hp.drop i),Walk.drop_length]
noncomputable def project (ht:T.IsTree) (p:T.Walk u v) (hp:p.IsPath):e9 p:=by
 let K:Set U:={x | x∈p.support}
 let R:=iS T ht K p.connected_induce_support
 let node (i:Fin (p.length+1)):K:=⟨p.getVert i,p.getVert_mem_support i⟩
 let e:=Equiv.ofBijective node ⟨fun i j h=>Fin.ext (hp.getVert_injOn
   (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) (congrArg Subtype.val h)),by
     rintro ⟨x,hx⟩
     obtain ⟨i,hi,hle⟩:=Walk.mem_support_iff_exists_getVert.mp hx
     exact ⟨⟨i,Nat.lt_succ_iff.mpr hle⟩,Subtype.ext hi⟩⟩
 let rank (x:U):=e.symm (R.root x)
 have aq (x:U):p.getVert (rank x)=(R.root x).val:=
   congrArg Subtype.val (e.apply_symm_apply (R.root x))
 refine ⟨rank,fun i=> (congrArg e.symm (R.on_core _ (node i).property)).trans
     (e.symm_apply_apply i), ?_, ?_⟩
 · intro x
   obtain ⟨q,hq⟩:=R.connect x
   rw [aq]
   exact ⟨q,fun y hy=>congrArg e.symm (hq y hy)⟩
 · intro x y h lt
   have hx:x∈K:=by by_contra nx;exact lt.ne (congrArg e.symm (R.exterior_eq nx h))
   have hy:y∈K:=by by_contra ny;exact lt.ne (congrArg e.symm (R.exterior_eq ny h.symm).symm)
   have av:p.getVert (rank x)=x:=(aq x).trans (congrArg Subtype.val (R.on_core x hx))
   have ax:p.getVert (rank y)=y:=(aq y).trans (congrArg Subtype.val (R.on_core y hy))
   have step:=ht.dist_eq_dist_add_one_of_adj u h
   rw [←av,←ax,ee ht p hp (Nat.lt_succ_iff.mp (rank x).isLt),
     ee ht p hp (Nat.lt_succ_iff.mp (rank y).isLt)] at step
   exact ⟨by change (rank x).val< (rank y).val at lt;omega,av.symm,ax.symm⟩
namespace e9
variable {p:T.Walk u v} (P:e9 p)
def interval (a b:ℕ):Set U:={x | a≤ (P.rank x).val∧ (P.rank x).val<b}
@[simp] theorem bQ {a b:ℕ} {x:U}:
   x∈P.interval a b↔a≤ (P.rank x).val∧ (P.rank x).val<b:=Iff.rfl
theorem e4 {i:ℕ} (hi:i≤p.length): (P.rank (p.getVert i)).val=i:=
 congrArg Fin.val (P.at_spine ⟨i,by omega⟩)
theorem di {a b i:ℕ} (hi:i≤p.length):
   p.getVert i∈P.interval a b↔a≤ i∧i<b:=by
 rw [bQ,P.e4 hi]
@[simp] theorem mq: (P.rank u).val=0:=by
 simpa only [Walk.getVert_zero] using P.e4 (Nat.zero_le _)
@[simp] theorem mU: (P.rank v).val=p.length:=by
 simpa only [Walk.getVert_length] using P.e4 (le_refl p.length)
theorem kS {x:U} (av:2≤ (P.rank x).val)
   (aq: (P.rank x).val+2≤p.length):
   x≠u∧x≠v∧¬T.Adj u x∧¬T.Adj v x:=by
 have hu:=P.mq
 have hv:=P.mU
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro h;rw [h,hu] at av;omega
 · intro h;rw [h,hv] at aq;omega
 · intro h
   have e:=(P.cross h (show (P.rank u).val< (P.rank x).val by omega)).1
   omega
 · intro h
   have e:=(P.cross h.symm (show (P.rank x).val< (P.rank v).val by omega)).1
   omega
theorem ln (ht:T.IsTree) {a b:ℕ} (hab:a<b) (ha:a≤p.length):
   (T.induce (P.interval a b)).IsTree:=by
 let I:=P.interval a b
 let z:I:=⟨p.getVert a,(P.di ha).mpr ⟨le_rfl,hab⟩⟩
 have hr (i:ℕ) (aq:a≤ i) (hi:i≤p.length) (av:i<b):
     (T.induce I).Reachable z ⟨p.getVert i,(P.di hi).mpr ⟨aq,av⟩⟩:=by
   induction i,aq using Nat.le_induction with
   | base=>exact .rfl
   | succ i h ih=>
     exact (ih (by omega) (by omega)).trans (Adj.reachable (p.adj_getVert_succ (by omega)))
 refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨z, ?_⟩,ht.isAcyclic.induce I⟩
 rintro ⟨x,hx⟩
 obtain ⟨q,hq⟩:=P.connect x
 exact (hr (P.rank x).val hx.1 (Nat.lt_succ_iff.mp (P.rank x).isLt) hx.2).trans
   ⟨(q.induce I (fun y hy=>P.bQ.mpr ((hq y hy).symm▸P.bQ.mp hx))).reverse⟩
theorem f4 {a b:ℕ} {x y:U} (hx:x∈P.interval a b)
   (hy:y∉P.interval a b) (e:T.Adj x y):
   (0<a∧x=p.getVert a∧y=p.getVert (a-1))∨
     (b≤p.length∧x=p.getVert (b-1)∧y=p.getVert b):=by
 have hr:=P.bQ.mp hx
 have hs:=mt P.bQ.mpr hy
 by_cases lo: (P.rank y).val<a
 · obtain ⟨step,ey,ex⟩:=P.cross e.symm (show P.rank y<P.rank x from by omega)
   exact Or.inl ⟨by omega,ex.trans (congrArg p.getVert (by omega)),
     ey.trans (congrArg p.getVert (by omega))⟩
 · obtain ⟨step,ex,ey⟩:=P.cross e (show P.rank x<P.rank y from by omega)
   exact Or.inr ⟨by have :=(P.rank y).isLt;omega,
     ex.trans (congrArg p.getVert (by omega)),ey.trans (congrArg p.getVert (by omega))⟩
theorem kK [Finite U] {i:ℕ} (hi:i≤p.length)
   (hS:P.interval i (i+1)={p.getVert i}): (T.neighborSet (p.getVert i)).ncard≤2:=by
 have hx:p.getVert i∈P.interval i (i+1):=(P.di hi).mpr ⟨le_rfl,by omega⟩
 refine (Set.ncard_le_ncard (t:={p.getVert (i-1),p.getVert (i+1)}) ?_).trans ?_
 · intro y e
   have hy:y∉P.interval i (i+1):=by simpa only [hS,Set.mem_singleton_iff] using e.ne.symm
   rcases P.f4 hx hy e with ⟨_,_,h⟩ | ⟨_,_,h⟩
   · exact Or.inl h
   · exact Or.inr h
 · simpa using Set.ncard_insert_le (p.getVert (i-1)) {p.getVert (i+1)}
noncomputable def aa (i:Fin (p.length+2)):ℕ:=(P.interval 0 i).ncard
theorem mC [Fintype U] (i:Fin (p.length+2)):P.aa i≤Fintype.card U:=by
 simpa [aa] using Set.ncard_le_ncard (Set.subset_univ (P.interval 0 i))
theorem f3 {a b c:ℕ} (hab:a≤b) (aq:b≤c):
   P.interval a b∪P.interval b c=P.interval a c:=by
 ext x
 simp only [Set.mem_union,bQ]
 omega
theorem ks {a b c d:ℕ} (aq:b≤c):
   Disjoint (P.interval a b) (P.interval c d):=Set.disjoint_left.mpr fun _ hl hr=>
 (P.bQ.mp hl).2.not_ge (aq.trans (P.bQ.mp hr).1)
theorem dU [Finite U] {a b:Fin (p.length+2)} (hab:a≤b):
   (P.interval a b).ncard=P.aa b-P.aa a:=by
 have hc:=Set.ncard_union_eq (P.ks (a:=0) (b:=a) (d:=b) le_rfl)
   (Set.toFinite _) (Set.toFinite _)
 rw [P.f3 (Nat.zero_le a) hab] at hc
 dsimp only [aa]
 omega
theorem mh [Finite U]:StrictMono P.aa:=by
 intro a b lt
 have ha:a.val≤p.length:=by have :=b.isLt;change a.val<b.val at lt;omega
 have pos:0< (P.interval a b).ncard:=(Set.ncard_pos (Set.toFinite _)).mpr
   ⟨p.getVert a,(P.di ha).mpr ⟨le_rfl,lt⟩⟩
 rw [P.dU lt.le] at pos
 omega
theorem ki [Finite U] {a b:Fin (p.length+2)}
   (hab:a<b) (aq:P.aa b-P.aa a=1):P.interval a b={p.getVert a}:=by
 have ha:a.val≤p.length:=by have :=b.isLt;change a.val<b.val at hab;omega
 obtain ⟨x,ex⟩:=Set.ncard_eq_one.mp ((P.dU hab.le).trans aq)
 have hx:p.getVert a∈ ({x}:Set U):=ex▸ (P.di ha).mpr ⟨le_rfl,hab⟩
 exact (Set.mem_singleton_iff.mp hx).symm▸ex
end e9
end a6.da
namespace Erdos743.jj
open Finset
theorem lT {n p:ℕ} (aa:Fin (p+1)→ℕ) (strict:StrictMono aa)
   (bound:∀i,aa i≤n) (dense:99*n≤100*p) (a b:ℕ)
   (bK:80000*(a+1+b)≤n):
   ∃l t u r:Fin (p+1),2≤l.val∧l≤t∧u.val=t.val+1∧
     u≤r∧r.val+2≤p∧aa t=aa l+a∧aa u=aa t+1∧aa r=aa u+b:=by
 classical
 let lo:Fin (p+1):=⟨2,by omega⟩
 let hi:Fin (p+1):=⟨p-2,by omega⟩
 let good:=(Icc lo hi).map ⟨aa,strict.injective⟩
 let av:=range (n+1)\good
 have aX:good⊆range (n+1):=by
   rintro x hx
   obtain ⟨i,_,rfl⟩:=mem_map.mp hx
   exact mem_range.mpr (Nat.lt_succ_of_le (bound i))
 have aY:av.card=n+1-(p-3):=by
   rw [card_sdiff_of_subset aX,card_range,card_map,Fin.card_Icc]
   dsimp [lo,hi]
   omega
 let aA:=range (n-(a+b))
 let k:Fin 4→ℕ:= ![0,a,a+1,a+1+b]
 let ax (i:Fin 4):=aA.filter fun s=>s+k i∈av
 have pop: (univ.biUnion ax).card≤4*av.card:=card_biUnion_le.trans
   ((sum_le_sum fun i _=>card_le_card_of_injOn (·+k i) (fun _ h=> (mem_filter.mp h).2)
     (fun _ _ _ _ e=>Nat.add_right_cancel e)).trans (by simp))
 have bs: (univ.biUnion ax).card<aA.card:=by
   rw [aY] at pop
   change _< (range _).card
   rw [card_range]
   omega
 obtain ⟨s,hs,clear⟩:=not_subset.mp (fun h=>bs.not_ge (card_le_card h))
 have aq (i:Fin 4):∃j∈Icc lo hi,aa j=s+k i:=by
   have lim:=mem_range.mp hs
   have hi:k i≤a+1+b:=by fin_cases i<;>simp [k,show a≤a+1+b by omega]
   have yes:s+k i∈range (n+1):=mem_range.mpr (by omega)
   have h:s+k i∈good:=by
     by_contra bm
     exact clear (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,mem_sdiff.mpr ⟨yes,bm⟩⟩⟩)
   exact mem_map.mp h
 obtain ⟨l,hl,el⟩:=aq 0
 obtain ⟨t,_,et⟩:=aq 1
 obtain ⟨u,_,eu⟩:=aq 2
 obtain ⟨r,hr,er⟩:=aq 3
 simp [k] at el et eu er
 have step:u.val=t.val+1:=by
   have lt:t<u:=strict.lt_iff_lt.mp (by omega)
   let j:Fin (p+1):=⟨t.val+1,by exact lt_of_le_of_lt (Nat.succ_le_of_lt lt) u.isLt⟩
   have bB:j≤u:=Nat.succ_le_of_lt lt
   have left :=strict (show t<j from Nat.lt_succ_self _)
   have right :=strict.monotone bB
   exact congrArg Fin.val (strict.injective (by omega :aa u=aa j))
 have bz:2≤l.val:=(mem_Icc.mp hl).1
 have cb:r.val≤p-2:=(mem_Icc.mp hr).2
 exact ⟨l,t,u,r,bz,strict.le_iff_le.mp (by omega),step,
   strict.le_iff_le.mp (by omega),by omega,by omega,by omega,by omega⟩
end Erdos743.jj
namespace a6
open Finset SimpleGraph
variable {U V:Type*} [DecidableEq U] [LinearOrder V]
variable {T:SimpleGraph U} {G:SimpleGraph V}
private theorem iI [Finite U] (tree:T.IsTree) {S:Finset U} {r t:U}
   {g:U→V} (aq:∀x∈S,g t≤g x)
   (ord:∀x∈S,∀y∈S,T.dist r y<T.dist r x→ g x<g y)
   (out:∀x∈S,∀y∉S,y≠t→T.Adj x y→T.dist r y<T.dist r x)
   {x:U} (hx:x∈S): (bf T g x).ncard≤1:=by
 apply (Set.ncard_le_one (s:=bf T g x)).mpr
 have closer (y:U) (hy:y∈bf T g x):T.dist r y<T.dist r x:=by
   by_cases yes:y∈S
   · rcases c0.e5 tree r hy.1 with ax | av
     · exact (lt_asymm hy.2 (ord y yes x hx (by omega))).elim
     · omega
   · exact out x hx y yes (fun e=> (not_lt_of_ge (aq x hx)) (e▸hy.2)) hy.1
 intro y hy z hz
 have ne:x≠r:=by
   intro e
   have d:=closer y hy
   rw [e,dist_self] at d
   omega
 obtain ⟨_,_,unique⟩:=c0.dr tree ne
 exact (unique y ⟨hy.1,closer y hy⟩).trans (unique z ⟨hz.1,closer z hz⟩).symm
theorem mL [Finite U] (tree:T.IsTree) (L R:Finset U) (A B:Finset V) (t u v:U) (w:V)
   (ck:Disjoint L R) (aA:t∉L) (aX:t∉R)
   (bz:∀x∈L,∀y∈R,¬T.Adj x y)
   (left :∀x∈L,∀y∉L,y≠t→T.Adj x y→T.dist u y<T.dist u x)
   (right :∀x∈R,∀y∉R,y≠t→T.Adj x y→T.dist v y<T.dist v x)
   (cr: (T.neighborSet t).ncard≤2)
   (hA:A.card=L.card) (hB:B.card=R.card) (cK:Disjoint A B)
   (cx:∀x∈A,∀y∈A,x≠y→G.Adj x y)
   (cy:∀x∈B,∀y∈B,x≠y→G.Adj x y)
   (low:∀v∈A∪B,w<v) (attach:∀v∈A∪B,G.Adj w v):
   ∃f:U→V,b4 T G (insert t (L∪R)) f∧f t=w∧
     (insert t (L∪R)).image f=insert w (A∪B)∧
     ∀g:U→V,(∀x∈insert t (L∪R),g x=f x)→
       ∀x∈insert t (L∪R),(bf T g x).ncard≤ if x=t then 2 else 1:=by
 classical
 obtain ⟨p,hp,cL⟩:=f7 L A (T.dist u) hA.symm
 obtain ⟨q,hq,cR⟩:=f7 R B (T.dist v) hB.symm
 let f (x:U):V:=if hx:x∈L then p ⟨x,hx⟩ else if hx:x∈R then q ⟨x,hx⟩ else w
 have fL (x) (hx:x∈L):f x=p ⟨x,hx⟩:=dif_pos hx
 have fR (x) (hx:x∈R):f x=q ⟨x,hx⟩:=
   (dif_neg (fun av=>Finset.disjoint_left.mp ck av hx)).trans (dif_pos hx)
 have ft:f t=w:=(dif_neg aA).trans (dif_neg aX)
 have bs {S:Finset U} {C:Finset V} {e:S↪V}
     (range:Set.range e=(C:Set V)) (agree:∀x:S,f x.val=e x):S.image f=C:=by
   ext v
   rw [Finset.mem_image]
   change (∃x∈S,f x=v)↔v∈ (C:Set V)
   rw [←range]
   exact ⟨fun ⟨x,hx,he⟩=> ⟨⟨x,hx⟩,(agree ⟨x,hx⟩).symm.trans he⟩,
     fun ⟨x,h⟩=> ⟨x.val,x.property,(agree x).trans h⟩⟩
 have bK:=bs hp (fun x=>fL _ x.property)
 have cb:=bs hq (fun x=>fR _ x.property)
 have bB: (insert t (L∪R)).image f=insert w (A∪B):=by
   rw [Finset.image_insert,Finset.image_union,bK,cb,ft]
 have memL x (hx:x∈L):f x∈A:=bK▸Finset.mem_image_of_mem f hx
 have memR x (hx:x∈R):f x∈B:=cb▸Finset.mem_image_of_mem f hx
 have aq {x} (hx:x∈insert t (L∪R)):x=t∨x∈L∨x∈R:=by
   simpa only [mem_insert,mem_union] using hx
 have ax {x} (hx:x∈insert t (L∪R)) (cT:T.Adj t x):G.Adj (f t) (f x):=by
   rw [ft]
   apply attach
   rcases aq hx with rfl | h | h
   · exact (cT.ne rfl).elim
   · exact mem_union_left _ (memL x h)
   · exact mem_union_right _ (memR x h)
 have inj:Set.InjOn f (↑(insert t (L∪R):Finset U):Set U):=by
   apply Finset.injOn_of_card_image_eq
   have hw:w∉A∪B:=fun hm=> (lt_irrefl w) (low w hm)
   have ht:t∉L∪R:=fun hm=> (mem_union.mp hm).elim aA aX
   rw [bB,card_insert_of_notMem hw,card_insert_of_notMem ht,
     card_union_of_disjoint cK,card_union_of_disjoint ck,hA,hB]
 refine ⟨f,⟨inj, ?_⟩,ft,bB, ?_⟩
 · intro x y hx hy adj
   rcases aq hx with dc | av | cq
   · subst x
     exact ax hy adj
   · rcases aq hy with dj | aY | bm
     · subst y
       exact (ax hx adj.symm).symm
     · exact cx _ (memL x av) _ (memL y aY) (fun eq=>adj.ne (inj hx hy eq))
     · exact (bz _ av _ bm adj).elim
   · rcases aq hy with dj | aY | bm
     · subst y
       exact (ax hx adj.symm).symm
     · exact (bz _ aY _ cq adj.symm).elim
     · exact cy _ (memR x cq) _ (memR y bm) (fun eq=>adj.ne (inj hx hy eq))
 · intro g agree x hx
   have gt:g t=w:=(agree t (mem_insert_self _ _)).trans ft
   have gL (u:L):g u.val=p u:=
     (agree u.val (mem_insert_of_mem (mem_union_left _ u.property))).trans (fL _ u.property)
   have gR (u:R):g u.val=q u:=
     (agree u.val (mem_insert_of_mem (mem_union_right _ u.property))).trans (fR _ u.property)
   rcases aq hx with dc | hx | hx
   · subst x
     rw [if_pos rfl]
     exact (Set.ncard_le_ncard (show bf T g t⊆T.neighborSet t from fun _ h=>h.1)).trans cr
   · rw [if_neg (show x≠t from fun eq=>aA (eq▸hx))]
     exact iI tree (fun a ha=>by
       rw [gt,gL ⟨a,ha⟩,←fL a ha]
       exact (low _ (mem_union_left _ (memL a ha))).le)
       (fun a ha b hb h=>by rw [gL ⟨a,ha⟩,gL ⟨b,hb⟩];exact cL _ _ h) left hx
   · rw [if_neg (show x≠t from fun eq=>aX (eq▸hx))]
     exact iI tree (fun a ha=>by
       rw [gt,gR ⟨a,ha⟩,←fR a ha]
       exact (low _ (mem_union_right _ (memR a ha))).le)
       (fun a ha b hb h=>by rw [gR ⟨a,ha⟩,gR ⟨b,hb⟩];exact cR _ _ h) right hx
end a6
namespace a6
open Finset SimpleGraph
open scoped Classical
theorem mV {U V:Type*} [Fintype U] [DecidableEq U] [LinearOrder V]
   {T:SimpleGraph U} (tree:T.IsTree) {x y:U} (p:T.Walk x y) (path:p.IsPath)
   (dense:99*Fintype.card U≤100*(p.length+1)) {G:SimpleGraph V}
   (A B:Finset V) (w:V) (bm:80000*(A.card+1+B.card)≤Fintype.card U)
   (sep:Disjoint A B) (bz:∀x∈A,∀y∈A,x≠y→G.Adj x y)
   (bB:∀x∈B,∀y∈B,x≠y→G.Adj x y)
   (low:∀v∈A∪B,w<v) (attach:∀v∈A∪B,G.Adj w v):
   ∃ (S:Finset U) (f:U→V) (t:U),b4 T G S f∧S.image f=insert w (A∪B)∧
     t∈S∧f t=w∧ (T.induce (S:Set U)).Preconnected∧
     (∀z∈S,z≠x∧z≠y∧¬T.Adj x z∧¬T.Adj y z)∧
     ∀g:U→V,(∀z∈S,g z=f z)→∀z∈S,
       (bf T g z).ncard≤ if z=t then 2 else 1:=by
 classical
 let P:=da.project tree p path
 obtain ⟨l,t,u,r,hl,aY,hu,aq,hr,cL,cT,cR⟩:=Erdos743.jj.lT P.aa
   P.mh P.mC dense A.card B.card bm
 have bK:l.val≤t.val:=aY
 have cb:u.val≤r.val:=aq
 have tu:t<u:=show t.val<u.val by omega
 have aA:t.val<p.length:=by omega
 let L:=(P.interval l t).toFinset
 let R:=(P.interval u r).toFinset
 let v:=p.getVert t
 let S:=insert v (L∪R)
 have bs:=P.ki tu (by omega :P.aa u-P.aa t=1)
 have aX: (S:Set U)=P.interval l r:=by
   rw [←P.f3 bK (tu.le.trans aq),←P.f3 tu.le aq,bs]
   ext z
   simp [S,L,R,v]
 have dF {z:U} (hz:z∈S):=P.bQ.mp ((Set.ext_iff.mp aX z).mp hz)
 have a2 {z:U} (hz:z∈S):=P.kS (x:=z)
   (hl.trans (dF hz).1) (by have :=(dF hz).2;omega)
 have hL {z:U}:z∈L↔z∈P.interval l t:=Set.mem_toFinset
 have hR {z:U}:z∈R↔z∈P.interval u r:=Set.mem_toFinset
 have rank:=P.e4 aA.le
 have av {z b:U} (hz:z∈L) (hb:b∈R):
     (P.rank z).val+1< (P.rank b).val:=by
   have lz:=(P.bQ.mp (hL.mp hz)).2
   have rb:=(P.bQ.mp (hR.mp hb)).1
   omega
 have left (z) (hz:z∈L) (b) (hb:b∉L) (ax:b≠v) (adj:T.Adj z b):
     T.dist x b<T.dist x z:=by
   obtain ⟨pos,rfl,rfl⟩:=(P.f4 (hL.mp hz) (mt hL.mpr hb) adj).resolve_right
     (fun h=>ax h.2.2)
   rw [da.ee tree p path (i:=l.val-1) (by omega),
     da.ee tree p path (i:=l.val) (by omega)]
   omega
 have right (z) (hz:z∈R) (b) (hb:b∉R) (ax:b≠v) (adj:T.Adj z b):
     T.dist y b<T.dist y z:=by
   obtain ⟨last,rfl,rfl⟩:=(P.f4 (hR.mp hz) (mt hR.mpr hb) adj).resolve_left
     (fun h=>ax (h.2.2.trans (congrArg p.getVert (by omega))))
   rw [da.ja tree p path,da.ja tree p path]
   omega
 obtain ⟨f,an,ft,image,cap⟩:=mL tree L R A B v x y w
   (Finset.disjoint_left.mpr fun _ ha hb=> (Nat.not_lt_of_ge (Nat.le_succ _)) (av ha hb))
   (fun h=> (P.bQ.mp (hL.mp h)).2.ne rank)
   (fun h=>by have m:=(P.bQ.mp (hR.mp h)).1;dsimp [v] at m;omega)
   (fun z hz b hb e=> (av hz hb).ne
     (P.cross e (show P.rank z<P.rank b from by have :=av hz hb;omega)).1)
   left right (P.kK aA.le (by rwa [←hu]))
   (by change A.card=(P.interval l t).toFinset.card
       rw [←Set.ncard_eq_toFinset_card',P.dU aY];omega)
   (by change B.card=(P.interval u r).toFinset.card
       rw [←Set.ncard_eq_toFinset_card',P.dU aq];omega)
   sep bz bB low attach
 refine ⟨S,f,v,an,image,mem_insert_self ..,ft, ?_,fun _ h=>a2 h,cap⟩
 rw [aX]
 exact (P.ln tree (show l.val<r.val by omega) (by omega)).connected.preconnected
end a6
namespace a6
open SimpleGraph Finset Erdos743.bG
open scoped Classical
theorem kl {U V:Type*} [Fintype U] [DecidableEq U] [Fintype V] [LinearOrder V]
   {T:SimpleGraph U} {G H:SimpleGraph V} {W X:Finset V} {d q:ℕ}
   (host:fQ G H W X d q) {C D P:Finset U} {f:U→V}
   (used:D⊆C) (fixed:b4 T G D f) (ax:∀a∈D,f a∈X)
   (bs: (T.induce (P:Set U)).IsTree) {u v: (P:Set U)} (p: (T.induce (P:Set U)).Walk u v)
   (path:p.IsPath) (pair:c6 T (C:Set U) P={u,v})
   (dense:99*Fintype.card (P:Set U)≤100*(p.length+1))
   (bK:80000*W.card≤Fintype.card (P:Set U))
   (A B:Finset V) (split:A∪B=W) (sep:Disjoint A B)
   (bz:∀x∈A,∀y∈A,x≠y→G.Adj x y) (bB:∀x∈B,∀y∈B,x≠y→G.Adj x y)
   (w:V) (hw:w∈W) (low:∀z∈W.erase w,w<z) (iso:∀z∈W,¬H.Adj w z):
   ∃ (S:Finset U) (g:U→V),d3 T G (D∪S) g W X (fun a=>if a=w then 2 else 1) 0∧
     (∀a∈D,g a=f a)∧ (T.induce (S:Set U)).Preconnected:=by
 classical
 let A':=A.erase w
 let B':=B.erase w
 have cover:A'∪B'=W.erase w:=by rw [←split];ext z;simp [A',B'];tauto
 have aX:Disjoint A' B':=sep.mono (erase_subset ..) (erase_subset ..)
 have count:=card_union_of_disjoint aX
 rw [cover] at count
 obtain ⟨aq,av,t,an,image,ht,et,conn,away,cap⟩:=mV bs p path dense A' B' w
   (by have :=card_erase_add_one hw;omega) aX
   (fun x hx y hy=>bz x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
   (fun x hx y hy=>bB x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
   (fun z hz=>low z (cover▸hz)) (fun z hz=>
     (host.complete w z (mem_erase.mp (cover▸hz)).1.symm).resolve_right (iso z (mem_of_mem_erase (cover▸hz))))
 rw [cover,insert_erase hw] at image
 let sub: (P:Set U)↪U:=Function.Embedding.subtype _
 let S:=aq.map sub
 let i:=equivMap sub aq
 let F:S↪V:=i.symm.toEmbedding.trans
   ⟨fun a=>av a.val,fun a b eq=>Subtype.ext (an.inj a.property b.property eq)⟩
 have eq (a:aq):F (i a)=av a.val:=by simp [F]
 have range:Set.range F=(W:Set V):=by
   rw [←image,coe_image]
   ext z
   exact ⟨fun ⟨a,h⟩=> ⟨i.symm a,(i.symm a).property,by simpa only [i.apply_symm_apply,h] using (eq (i.symm a)).symm⟩,
     fun ⟨a,ha,h⟩=> ⟨i ⟨a,ha⟩,(eq ⟨a,ha⟩).trans h⟩⟩
 have aY (a:S):F a∈W:=show F a∈ (W:Set V) from range▸Set.mem_range_self a
 let E: ((T.induce (P:Set U)).induce (aq:Set (P:Set U)))≃g (T.induce (S:Set U)):=
   ⟨i,by intro a b;rfl⟩
 have map: (T.induce (S:Set U)).map F≤G:=by
   rintro _ _ ⟨_,a,b,h,rfl,rfl⟩
   obtain ⟨a,rfl⟩:=i.surjective a
   obtain ⟨b,rfl⟩:=i.surjective b
   rw [eq,eq]
   exact an.adj a.property b.property h
 have a5 (a: (P:Set U)) (ha:a.val∈markedBoundary T (C:Set U) (P:Set U)):a=u∨a=v:=by
   have h:=(cH T (C:Set U) P a).mpr ha
   rwa [pair,mem_insert,mem_singleton] at h
 have clear (a:aq):a.val.val∉markedBoundary T (C:Set U) (P:Set U):=
   fun h=> (a5 a h).elim (away a a.property).1 (away a a.property).2.1
 have closed (a:aq) {y:U} (h:T.Adj a.val.val y):y∈P:=
   cf T a.val.property (clear a) h
 have aA:Disjoint W X:=disjoint_left.mpr fun a ha hx=> (host.later a ha a hx).false
 obtain ⟨g,joined,keep,new⟩:=fixed.append F map (by
   intro a hd
   obtain ⟨a,rfl⟩:=i.surjective a
   exact (clear a (cY T _ _ a.val.property (used hd))).elim)
   (fun a y hy he=>disjoint_left.mp aA (he▸aY a) (ax y (mem_sdiff.mp hy).1)) (by
   intro a ha y hy adj
   obtain ⟨b,he⟩:=i.surjective (⟨a,(mem_sdiff.mp ha).1⟩:S)
   have e:b.val.val=a:=congrArg Subtype.val he
   rw [←e] at adj
   have yp:=closed b adj
   have h:=a5 ⟨y,yp⟩ (cY T _ _ yp (used (mem_sdiff.mp hy).1))
   exact h.elim (fun eu=> (away b b.property).2.2.1 (eu▸adj.symm))
     (fun ev=> (away b b.property).2.2.2 (ev▸adj.symm)))
 refine ⟨S,g,⟨joined,?_,?_,?_⟩,keep,E.preconnected_iff.mp conn⟩
 · intro z hz
   exact (mem_union.mp hz).elim (fun h=>Or.inr (keep z h▸ax z h))
     (fun h=>Or.inl ((new ⟨z,h⟩).symm▸aY ⟨z,h⟩))
 · rw [filter_eq_empty_iff.mpr ?_,card_empty]
   intro w hw hn
   obtain ⟨a,ha⟩:=show w∈Set.range F from range.symm▸hw
   exact hn ⟨a.val,mem_union_right _ a.property,(new a).trans ha⟩
 · intro j save z hz hw
   have hs:=(mem_union.mp hz).resolve_left (fun h=>disjoint_left.mp aA hw (keep z h▸ax z h))
   obtain ⟨a,e⟩:=i.surjective (⟨z,hs⟩:S)
   have value:a.val.val=z:=congrArg Subtype.val e
   subst z
   have saved (b: (P:Set U)) (hb:b∈aq):j b.val=av b:=
     (save _ (mem_union_right _ (i ⟨b,hb⟩).property)).trans ((new (i ⟨b,hb⟩)).trans (eq ⟨b,hb⟩))
   have bm:j a.val.val=w↔a.val=t:=by
     rw [saved a a.property]
     exact ⟨fun h=>an.inj a.property ht (h.trans et.symm),fun h=>h▸et⟩
   exact (eI (fun b: (P:Set U)=>j b.val) (fun _=>rfl) a.val (fun _=>closed a)).trans
     (by simpa only [bm] using cap (fun b: (P:Set U)=>j b.val) saved a.val a.property)
end a6
namespace a6
open SimpleGraph Finset
open Erdos743.bG
open scoped Classical
theorem mG {U V:Type*} [Fintype U] [DecidableEq U] [Fintype V] [LinearOrder V]
   {T:SimpleGraph U} {G H:SimpleGraph V} {C D:Finset U} {f:U→V} {X:Finset V}
   {P:Fin 2→Finset U} {W:Fin 2→Finset V} {δ:Fin 2→ℕ} {d q:ℕ}
   (aL:∀i,fq T G (C:Set U) (P i) (W i) X q (δ i))
   (av:∀i j,i≠j→∀x∈P i,x∈P j→x∈markedBoundary T (C:Set U) (P i:Set U))
   (bs:Pairwise fun i j=>Disjoint (W i) (W j)) (bz:∀i,Disjoint (W i) X)
   (ht:T.IsTree) (complete:∀x y,x≠y→G.Adj x y∨H.Adj x y)
   (degree:∀x,(univ.filter (H.Adj x)).card≤d) (cq:Fintype.card U+2*d+202*q≤X.card)
   (hD:D.card≤2) (dc:D⊆C) (fixed:b4 T G D f) (ck:∀x∈D,f x∈X):
   ∃F:U↪V,(∀x∈D,F x=f x)∧T.map F≤G∧
     Set.range F⊆ (↑(W 0∪W 1:Finset V):Set V)∪↑X∧
     ((W 0∪W 1).filter (· ∉Set.range F)).card≤δ 0+δ 1∧
     ∀x,F x∈W 0∪W 1→ (bf T F x).ncard≤1:=by
 classical
 let O:=fun i=> (aL i).aa
 let K:=univ.filter fun x=>∀i,x∉O i
 have core {x}:x∈K↔∀i,x∉O i:=by simp [K]
 have a2 {i x} (hx:x∈O i):x∉C:=fun hc=> (aL i).unmarked x hx
   (cY T _ _ ((aL i).inside hx) hc)
 have side {i x} (hp:x∈P i) (ho:x∉O i):x∈K:=by
   apply core.mpr;intro j hj
   by_cases aY:j=i
   · exact ho (aY▸hj)
   · exact (aL j).unmarked x hj (av j i aY x ((aL j).inside hj) hp)
 let bad:=univ.biUnion fun i=>X\ (aL i).good
 have cb:bad.card≤202*q:=calc
   _≤∑i,(X\ (aL i).good).card:=card_biUnion_le
   _≤∑_i:Fin 2,101*q:=sum_le_sum fun i _=> (aL i).bad
   _=202*q:=by simp;omega
 have dk:D⊆K:=fun _ hx=>core.mpr fun _ ho=>a2 ho (dc hx)
 obtain ⟨g,valid,save,new⟩:=fixed.extend ht complete degree dk (by decide :1≤2)
   ((df T D).trans hD) (X\bad)
   (by have :=card_le_univ K;have :=le_card_sdiff bad X;omega)
 have aG (x) (hx:x∈K):g x∈X:=by
   by_cases h:x∈D
   · exact save x h▸ck x h
   · exact (mem_sdiff.mp (new x (mem_sdiff.mpr ⟨hx,h⟩))).1
 have extend (i):=(aL i).fill g
   (by
     have sub:P i\O i⊆K:=fun _ h=>side (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
     exact ⟨valid.inj.mono sub,fun {_ _} hx hy=>valid.adj (sub hx) (sub hy)⟩)
   (fun x hx=>aG x (side (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)) (by
     intro x hx hc;obtain ⟨bK,hn⟩:=mem_sdiff.mp hx
     have hg:=mem_sdiff.mp (new x (mem_sdiff.mpr ⟨side bK hn,fun hd=>hc (dc hd)⟩))
     by_contra no;exact hg.2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hg.1,no⟩⟩))
 choose e agree image edge cap using extend
 have bm {x i j} (hi:x∈O i) (hj:x∈O j):i=j:=by
   by_contra ne
   exact (aL i).unmarked x hi (av i j ne x ((aL i).inside hi) ((aL j).inside hj))
 let inc (i):O i↪ (P i:Set U):=⟨fun x=> ⟨x,(aL i).inside x.property⟩,
   fun _ _ h=>Subtype.ext (congrArg (fun z: (P i:Set U)=>z.val) h)⟩
 obtain ⟨F,aq,fill,range,color⟩:=i3 O W (fun _=>core) bm bs bz
   ⟨fun x:K=>g x,fun x y h=>Subtype.ext (valid.inj x.property y.property h)⟩
   (fun x=>aG x x.property) (fun i=> (inc i).trans (e i)) (fun i x=>image i (inc i x) x.property)
 have loc (i) (x: (P i:Set U)):F x.val=e i x:=by
   by_cases h:x.val∈O i
   · exact fill i ⟨x.val,h⟩
   · exact (aq ⟨x.val,side x.property h⟩).trans (agree i x h).symm
 have closed {i x} (hx:x∈O i) {y} (adj:T.Adj x y):y∈P i:=
   cf T ((aL i).inside hx) ((aL i).unmarked _ hx) adj
 have ax {i x y} (hx:x∈O i) (adj:T.Adj x y):G.Adj (F x) (F y):=by
   rw [loc i ⟨x,(aL i).inside hx⟩,loc i ⟨y,closed hx adj⟩]
   exact edge i (map_adj_apply.mpr adj)
 have aX (i): ((W i).filter (· ∉Set.range F)).card≤δ i:=by
   have sub: (O i).map F⊆ (W i).filter (· ∈Set.range F):=by
     rintro _ hz;obtain ⟨x,hx,rfl⟩:=mem_map.mp hz
     exact mem_filter.mpr ⟨(color i x).mpr hx,Set.mem_range_self x⟩
   have bB:=card_le_card sub;rw [card_map] at bB
   have :=card_filter_add_card_filter_not (s:=W i) (· ∈Set.range F)
   have : (W i).card≤ (O i).card+δ i:=(aL i).mass
   omega
 refine ⟨F,fun x hx=> (aq ⟨x,dk hx⟩).trans (save x hx),(map_le_iff_le_comap ..).mpr ?_,?_,?_,?_⟩
 · intro x y adj
   by_cases hx:∃i,x∈O i
   · obtain ⟨i,h⟩:=hx;exact ax h adj
   by_cases hy:∃i,y∈O i
   · obtain ⟨i,h⟩:=hy;exact (ax h adj.symm).symm
   have kx:=(core (x:=x)).mpr fun i h=>hx ⟨i,h⟩
   have ky:=(core (x:=y)).mpr fun i h=>hy ⟨i,h⟩
   change G.Adj (F x) (F y)
   rw [aq ⟨x,kx⟩,aq ⟨y,ky⟩];exact valid.adj kx ky adj
 · rintro _ ⟨x,rfl⟩
   obtain hx | ⟨i,hi⟩:=range x
   · exact Or.inr hx
   refine Or.inl (mem_union.mpr ?_)
   simpa only [Fin.exists_fin_two] using (show ∃i,F x∈W i from ⟨i,hi⟩)
 · rw [filter_union];exact (card_union_le _ _).trans (Nat.add_le_add (aX 0) (aX 1))
 · intro x hx
   have aA (i) (hc:x∈O i):=(eI (e i) (loc i)
     ⟨x,(aL i).inside hc⟩ (fun _=>closed hc)).trans (cap i _ hc)
   exact (mem_union.mp hx).elim (fun h=>aA 0 ((color 0 x).mp h)) (fun h=>aA 1 ((color 1 x).mp h))
theorem mP {U V:Type*} [Fintype U] [DecidableEq U] [Fintype V] [LinearOrder V]
   (T:SimpleGraph U) (ht:T.IsTree) (C:Finset U) (hC:C.card≤2)
   (ℓ:ℕ) (hℓ:Nat.card {u:U//u∉C∧ ∃! v,T.Adj u v}≤ℓ)
   (G H:SimpleGraph V) (W X:Finset V) (w:V) (d q:ℕ)
   (host:fQ G H W X d q)
   (c: (H.induce (W:Set V)).Coloring (Fin 2))
   (hw:W.Nonempty→w∈W) (cb:∀a∈W.erase w,w<a)
   (hi:∀a∈W,¬H.Adj w a)
   (cK:720000*W.card≤Fintype.card U)
   (cy:Fintype.card U+3*d+202*q≤X.card)
   (used:Finset U) (aA:used⊆C) (f:U→V)
   (hf:b4 T G used f) (aX:∀a∈used,f a∈X):
   ∃F:U↪V,(∀a∈used,F a=f a)∧T.map F≤G∧
     Set.range F⊆ (↑W:Set V)∪↑X∧
     (W.filter fun z=>z∉Set.range F).card≤ℓ/100∧
     ∀a,F a∈W→ (bf T F a).ncard≤ if F a=w then 2 else 1:=by
 classical
 let r (z:V):=if z=w then 2 else 1
 have bm:=(card_le_card aA).trans hC
 by_cases empty:W= ∅
 · subst W
   obtain ⟨F,keep,mapped,range,aq,cap⟩:=(d3.initial hf X r aX).finish ht host.complete host.degree
     host.later (by decide :1≤2) ((df T used).trans bm) (by omega)
   exact ⟨F,keep,mapped,range,aq.trans (Nat.zero_le _),cap⟩
 have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
 let m:=80000*W.card
 have a5:markedBoundary T (C:Set U) Set.univ=C:=by simp [markedBoundary,Erdos743.cG.boundary]
 obtain ⟨Q,av,mass⟩:=Erdos743.cG.eS T ht (C:Set U)
   (fun _:Fin 2=>m) (fun _=>by dsimp [m];omega) (S:=Set.univ)
   ((induceUnivIso T).connected_iff.mpr ht.connected) (by rwa [a5,Set.ncard_coe_finset])
   (by rw [Fin.sum_univ_two,Set.ncard_univ,Nat.card_eq_fintype_card];dsimp [m];omega)
 let P (i:Fin 2):=(Q i).toFinset
 have size (i):m≤ (P i).card:=by simpa only [P,←Set.ncard_eq_toFinset_card'] using (mass i).1
 have pt (i): (T.induce (P i:Set U)).IsTree:=⟨by rw [show (↑(P i):Set U)=Q i from Set.coe_toFinset _];exact av.connected _,ht.isAcyclic.induce _⟩
 have bz (i j:Fin 2) (ne:i≠j) (x:U) (hi:x∈P i) (hj:x∈P j):
     x∈markedBoundary T (C:Set U) (P i:Set U):=by
   simpa only [P,Set.coe_toFinset] using db T (C:Set U) av
     ne
     (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
 obtain ⟨A,B,union,ax,cq,cr⟩:=jK G H W c host.complete
 let group:Fin 2→Finset V:= ![A,B]
 have sub (i):group i⊆W:=by rw [←union];fin_cases i
                            · exact subset_union_left
                            · exact subset_union_right
 have bK (i):∀a∈group i,∀b∈group i,a≠b→G.Adj a b:=by fin_cases i<;>assumption
 let δ (i:Fin 2):=(aB T (C:Set U) (P i:Set U)-1)/100
 by_contra aY
 have bB (i:Fin 2):Nonempty (fq T G (C:Set U) (P i) (group i) X q (δ i)):=by
   have cx: (c6 T (C:Set U) (P i)).card≤2:=by
     rw [gw];simpa only [P,Set.coe_toFinset] using av.a5 i
   have sz:m≤Fintype.card (P i:Set U):=(size i).trans_eq (Fintype.card_coe _).symm
   cases jq _ (pt i) _ cx ((show 8≤ m by dsimp [m];omega).trans sz) with
   | proper K incl conn short=>
     have bs:20000*(group i).card≤ (P i).card:=(Nat.mul_le_mul_left 20000 (card_le_card (sub i))).trans
       ((Nat.mul_le_mul_right W.card (by decide :20000≤80000)).trans (size i))
     exact mo T G (C:Set U) (P i) (group i) X q (pt i) K incl conn
       (short.trans_eq (congrArg (99* ·) (Fintype.card_coe (P i)))) bs (bK i)
       (fun z hz=>host.missing z (sub i hz)) (fun z hz=>host.later z (sub i hz))
   | artificial u v p path pair _ dense=>
     obtain ⟨S,g,cover,agree,conn⟩:=kl host aA hf aX (pt i) p path pair dense
       sz A B union ax cq cr w (hw (nonempty_iff_ne_empty.mpr empty)) cb hi
     have aa:=eT T (used:Set U) (S:Set U) conn
     have comp:Nat.card (T.induce ((used∪S:Finset U):Set U)).ConnectedComponent≤3:=by
       rw [Finset.coe_union];have :=df T used;omega
     obtain ⟨F,keep,mapped,range,aq,cap⟩:=cover.finish ht host.complete host.degree host.later (by decide :1≤3) comp (by omega)
     exact (aY ⟨F,fun x hx=> (keep x (mem_union_left _ hx)).trans (agree x hx),mapped,range,aq.trans (Nat.zero_le _),cap⟩).elim
 have sep:Pairwise fun i j=>Disjoint (group i) (group j):=by
   intro i j ne;fin_cases i<;>fin_cases j<;>first | exact (ne rfl).elim | exact ax | exact ax.symm
 have ck (i):Disjoint (group i) X:=disjoint_left.mpr fun z hz hx=> (host.later z (sub i hz) z hx).false
 obtain ⟨F,keep,mapped,range,aq,cap⟩:=mG (fun i=> (bB i).some) bz sep ck ht host.complete
   host.degree (by omega) bm aA hf aX
 change Set.range F⊆ (↑(A∪B:Finset V):Set V)∪↑X at range
 change ((A∪B).filter (· ∉Set.range F)).card≤_ at aq
 change ∀x,F x∈A∪B→_ at cap
 rw [union] at range aq cap
 have total:=gZ T (U:=(C:Set U)) av
 rw [Fin.sum_univ_two] at total
 have leaf:aB T (C:Set U) Set.univ=Nat.card {u:U//u∉C∧ ∃! v,T.Adj u v}:=by
   have eq:bg T (C:Set U) Set.univ={x | x∉C∧ ∃! v,T.Adj x v}:=by
     ext x;simp [bg,a5]
   rw [aB,eq,←Nat.card_coe_set_eq]
   rfl
 rw [leaf] at total
 apply aY
 refine ⟨F,keep,mapped,range,aq.trans ?_,fun x h=> (cap x h).trans (by split<;>decide)⟩
 dsimp [δ,P];simp only [Set.coe_toFinset];omega
end a6
namespace Erdos743.iP
open Finset SimpleGraph
variable {V:Type*}
theorem pick (G:SimpleGraph V) [DecidableRel G.Adj] (C R:Finset V) (m:ℕ)
   (nonempty:C.Nonempty) (ax:2*m≤R.card)
   (aA:∀w∈R,C.card≤2*(C.filter (G.Adj w)).card):
   ∃v∈C,∃Z⊆R,Z.card=m∧∀w∈Z,G.Adj v w:=by
 obtain ⟨v,hv,aq⟩:∃v∈C,m≤ (R.filter (G.Adj v)).card:=by
   by_contra! short
   let h:=(C.card+1)/2
   have lo (w) (hw:w∈R):h≤ (C.bipartiteAbove G.Adj w).card:=by
     have :=aA w hw
     change h≤ (C.filter (G.Adj w)).card
     dsimp [h];omega
   have hi (v) (hv:v∈C): (R.bipartiteBelow G.Adj v).card< m:=by
     simpa only [bipartiteBelow,G.adj_comm _ v] using short v hv
   have strict:=card_nsmul_lt_card_nsmul_of_le_of_lt G.Adj nonempty lo hi
   have av:C.card≤2*h:=by dsimp [h];omega
   simp only [nsmul_eq_mul] at strict
   nlinarith [Nat.mul_le_mul ax av]
 obtain ⟨Z,sub,size⟩:=exists_subset_card_eq aq
 exact ⟨v,hv,Z,sub.trans (filter_subset ..),size,fun _ hw=> (mem_filter.mp (sub hw)).2⟩
end Erdos743.iP
namespace Erdos743.e8
open Finset SimpleGraph bx
open scoped Classical
private def Match {L V:Type*} (P:L→V→Prop) (s:Finset L) (R:Finset V):Prop:=
 ∃g:s↪V,(∀l,g l∈R)∧∀l,P l.val (g l)
private theorem Match.of_card {L V:Type*} {P:L→V→Prop} {s:Finset L} {R:Finset V}
   (h:s.card=R.card) (all:∀l∈s,∀v∈R,P l v):Match P s R:=by
 let e:s≃R:=Finset.equivOfCardEq h
 exact ⟨⟨fun l=> (e l).val,fun _ _ h=>e.injective (Subtype.ext h)⟩,
   fun l=> (e l).property,fun l=>all l.val l.property (e l).val (e l).property⟩
private theorem Match.union {L V:Type*} [DecidableEq L] [DecidableEq V]
   {P:L→V→Prop} {s t:Finset L} {Z R:Finset V} (dst:Disjoint s t) (hZ:Z⊆R)
   (left :Match P s Z) (right :Match P t (R\Z)):Match P (s∪t) R:=by
 obtain ⟨a,ha,aq⟩:=left
 obtain ⟨b,hb,av⟩:=right
 obtain ⟨f,fa,fb⟩:=aV.aU.eh a b (fun x y=>
   iff_of_false (fun h=> (mem_sdiff.mp (hb y)).2 (h▸ha x))
     (fun h=>disjoint_left.mp dst (h▸x.property) y.property))
 let i: (s∪t:Finset L)↪ (↑s∪↑t:Set L):=
   ⟨fun x=> ⟨x.val,mem_union.mp x.property⟩,fun _ _ h=>
     Subtype.ext (congrArg (fun z: (↑s∪↑t:Set L)=>z.val) h)⟩
 refine ⟨i.trans f, ?_, ?_⟩
 · intro l
   rcases mem_union.mp l.property with hl | hl
   · exact (fa ⟨_,hl⟩).symm▸hZ (ha ⟨_,hl⟩)
   · exact (fb ⟨_,hl⟩).symm▸ (mem_sdiff.mp (hb ⟨_,hl⟩)).1
 · intro l
   rcases mem_union.mp l.property with hl | hl
   · exact (fa ⟨_,hl⟩).symm▸aq ⟨_,hl⟩
   · exact (fb ⟨_,hl⟩).symm▸av ⟨_,hl⟩
variable {C L V:Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq V]
variable (T:SimpleGraph C) (G:SimpleGraph V) [DecidableRel G.Adj]
def eA (κ:ℕ) (X W:Finset V):Prop:=
 ∀ (used:Finset C) (f:C→V) (x:C),x∉used→
   (cI T x∩used).card≤κ→
   ∃Q:Finset V,Q.Nonempty∧
     (∀v∈Q,v∈X∧v∉used.image f∧∀y∈cI T x∩used,G.Adj (f y) v)∧
     ∀w∈W,Q.card≤2* (Q.filter (G.Adj w)).card
noncomputable def fibre (p:L→C) (x:C):Finset L:=univ.filter fun l=>p l=x
private noncomputable def pending (p:L→C) (fixed used:Finset C):Finset L:=
 univ.filter fun l=>p l∉used∨p l∈fixed
private theorem n3 {κ:ℕ} {X W:Finset V} (row:eA T G κ X W)
   (parent:L→C) (fixed:Finset C) (root:C) (aY:root∈fixed)
   (maximal:∀x,(fibre parent x).card≤ (fibre parent root).card)
   {target used:Finset C} (order:bV T κ target used) (full:target=univ)
   (f:C→V) (R:Finset V) (valid:a6.b4 T G used f)
   (aX:∀x∈used,f x∈X) (hf:fixed⊆used)
   (aT:∀x∈fixed,∀w∈W,G.Adj (f x) w)
   (sub:R⊆W) (size:R.card=(pending parent fixed used).card):
   ∃F:C↪V,(∀x∈used,F x=f x)∧ (∀x,F x∈X)∧
     (∀⦃x y⦄,T.Adj x y→G.Adj (F x) (F y))∧
     Match (fun l w=>G.Adj (F (parent l)) w) (pending parent fixed used) R:=by
 induction order generalizing f R with
 | done=>
   have hm (x:C):x∈target:=full▸mem_univ x
   let F:C↪V:=⟨f,fun a b h=>valid.inj (hm a) (hm b) h⟩
   refine ⟨F,fun _ _=>rfl,fun x=>aX x (hm x),
     fun {x y} h=>valid.adj (hm x) (hm y) h,Match.of_card size.symm ?_⟩
   intro l hl v hv
   exact aT _ (by simpa [pending,full] using hl) v (sub hv)
 | @step used x hx hcount tail ih=>
     have aA:x∉fixed:=fun h=>hx (hf h)
     obtain ⟨Q,cy,bz,bs⟩:=row used f x hx hcount
     let next:=pending parent fixed (insert x used)
     have split:pending parent fixed used=fibre parent x∪next:=by
       ext l
       by_cases hl:parent l=x<;>simp [pending,fibre,next,hl,hx,aA]
     have av:Disjoint (fibre parent x) next:=by
       apply Finset.disjoint_left.mpr
       intro l hl hp
       have cq:parent l=x:=(mem_filter.mp hl).2
       simp [next,pending,cq,aA] at hp
     rw [split,card_union_of_disjoint av] at size
     have aZ: (fibre parent root).card≤next.card:=by
       apply card_le_card
       intro l hl
       exact mem_filter.mpr ⟨mem_univ _,Or.inr ((mem_filter.mp hl).2▸aY)⟩
     obtain ⟨v,hv,Z,ax,hZ,ck⟩:=iP.pick G Q R (fibre parent x).card cy
       (by have :=maximal x;omega) (fun w hw=>bs w (sub hw))
     obtain ⟨cr,ay,edge⟩:=bz v hv
     have aq (y) (hy:y∈used):Function.update f x v y=f y:=
       Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _
     have step:a6.b4 T G (insert x used) (Function.update f x v):=
       valid.push hx ay (fun y hy e=>edge y (mem_inter.mpr ⟨gB.mpr e,hy⟩))
     have bK (y) (hy:y∈insert x used):Function.update f x v y∈X:=by
       rcases mem_insert.mp hy with rfl | hy
       · simpa using cr
       · exact (aq y hy).symm▸aX y hy
     have bm (y) (hy:y∈fixed) (w) (hw:w∈W):
         G.Adj (Function.update f x v y) w:=by rw [aq y (hf hy)];exact aT y hy w hw
     have bB: (R\Z).card=next.card:=by have :=card_sdiff_add_card_eq_card ax;omega
     obtain ⟨F,eq,mem,adj,cb⟩:=ih (Function.update f x v) (R\Z) step bK
       (hf.trans (subset_insert _ _)) bm (sdiff_subset.trans sub) bB
     have cx:F x=v:=by simpa only [Function.update_self] using eq x (mem_insert_self _ _)
     have now:Match (fun l w=>G.Adj (F (parent l)) w) (fibre parent x) Z:=by
       refine Match.of_card hZ.symm fun l hl w hw=> ?_
       rw [show parent l=x from (mem_filter.mp hl).2,cx]
       exact ck w hw
     refine ⟨F,fun y hy=> (eq y (mem_insert_of_mem hy)).trans (aq y hy),mem,adj, ?_⟩
     rw [split]
     exact Match.union av ax now cb
theorem place {κ:ℕ} {X W:Finset V} (row:eA T G κ X W)
   (parent:L→C) (fixed:Finset C) (root:C) (av:root∈fixed)
   (maximal:∀x,(fibre parent x).card≤ (fibre parent root).card)
   (order:bV T κ univ fixed)
   (aq:C→V) (inj:Set.InjOn aq (fixed:Set C))
   (edge:∀⦃x y⦄,x∈fixed→y∈fixed→T.Adj x y→G.Adj (aq x) (aq y))
   (mem:∀x∈fixed,aq x∈X) (aT:∀x∈fixed,∀w∈W,G.Adj (aq x) w)
   (size:W.card=Fintype.card L):
   ∃F:C↪V,(∀x∈fixed,F x=aq x)∧ (∀x,F x∈X)∧
     (∀⦃x y⦄,T.Adj x y→G.Adj (F x) (F y))∧
     ∃g:L↪V,(∀l,g l∈W)∧∀l,G.Adj (F (parent l)) (g l):=by
 have all (l:L):l∈pending parent fixed fixed:=by
   simp only [pending,mem_filter,mem_univ,true_and,em']
 have start:W.card=(pending parent fixed fixed).card:=by
   rw [eq_univ_of_forall all,card_univ,size]
 obtain ⟨F,eq,fm,fa,g,gm,ga⟩:=n3 T G row parent fixed root av maximal
   order rfl aq W ⟨inj,edge⟩ mem Subset.rfl aT Subset.rfl start
 let i:L↪pending parent fixed fixed:=⟨fun l=> ⟨l,all l⟩,fun _ _ h=>congrArg Subtype.val h⟩
 exact ⟨F,eq,fm,fa,i.trans g,fun l=>gm (i l),fun l=>ga (i l)⟩
theorem ek {C L V I:Type*} [Fintype C] [Fintype L] [Fintype V] [Fintype I]
   [DecidableEq C] [DecidableEq V] (T:SimpleGraph C) (tree:T.IsTree) (G:SimpleGraph V) [DecidableRel G.Adj]
   (X W A:Finset V) (κ:ℕ) (bm:eA T G κ X W) (parent:L→C) (mass:W.card=Fintype.card L)
   (j:I↪C) (a:I↪V) (ax:∀i,a i∈A) (aT:Fintype.card I+1≤κ) (aY:κ≤A.card)
   (sub:A⊆X) (aA:∀u∈A,∀v∈A,u≠v→G.Adj u v) (bs:∀u∈A,∀w∈W,G.Adj u w):
   ∃f:C↪V,(∀i,f (j i)=a i)∧ (∀x,f x∈X)∧ (∀⦃x y⦄,T.Adj x y→G.Adj (f x) (f y))∧
     ∃b:L↪V,(∀l,b l∈W)∧∀l,G.Adj (f (parent l)) (b l):=by
 classical
 let _:=tree.connected.nonempty
 obtain ⟨r,_,max⟩:=exists_max_image (univ:Finset C) (fun x=> (fibre parent x).card) univ_nonempty
 let K:=insert r (univ.map j)
 have size:K.card≤κ:=(card_insert_le ..).trans (by simpa using aT)
 let av:=j.codRestrict (↑K:Set C) (fun i=>mem_insert_of_mem (mem_map_of_mem j (mem_univ i)))
 let dest:=a.codRestrict (↑A:Set V) ax
 obtain ⟨e⟩:Nonempty (K↪A):=Function.Embedding.nonempty_of_card_le (by simpa using size.trans aY)
 obtain ⟨σ,keep⟩:=Equiv.Perm.exists_extending_pair (av.trans e) dest (av.trans e).injective dest.injective
 let f (x:C):=(σ (e (if hx:x∈K then ⟨x,hx⟩ else ⟨r,mem_insert_self ..⟩))).val
 have val (x:K):f x.val=(σ (e x)).val:=by simp only [f,dif_pos x.property]
 have aq (x:C):f x∈A:=Subtype.property _
 have inj:Set.InjOn f (K:Set C):=by
   intro x hx y hy eq
   rw [val ⟨x,hx⟩,val ⟨y,hy⟩] at eq
   exact congrArg Subtype.val (e.injective (σ.injective (Subtype.ext eq)))
 have order:=bx.jf tree (by omega :1≤κ) (subset_univ K) ((a6.df T K).trans size)
 obtain ⟨F,eq,mem,edge,aX⟩:=place T G bm parent K r (mem_insert_self ..) (fun x=>max x (mem_univ _))
   order f inj (fun {x y} hx hy adj=>aA _ (aq _) _ (aq _) (fun h=>adj.ne (inj hx hy h)))
   (fun x _=>sub (aq x)) (fun x _=>bs _ (aq x)) mass
 exact ⟨F,fun i=> (eq _ (av i).property).trans ((val (av i)).trans (congrArg Subtype.val (keep i))),mem,edge,aX⟩
end Erdos743.e8
namespace Erdos743.bx
open Finset SimpleGraph
open scoped Classical
theorem i4 {C V:Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
   (T:SimpleGraph C) (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
   (X W:Finset V) (κ d:ℕ)
   (complete:∀u v,u≠v→G.Adj u v∨H.Adj u v)
   (deg:∀v,H.degree v≤d) (sep:Disjoint X W)
   (base:Fintype.card C+κ*d≤X.card)
   (extra:W.Nonempty→Fintype.card C+κ*d+2*d≤X.card):e8.eA T G κ X W:=by
 classical
 have aq (v:V): (bZ H v).card≤d:=(eD H v).le.trans (deg v)
 intro used f x hx count
 obtain ⟨Q,aA,spec⟩:=a6.j8 G H d κ complete aq used _ f inter_subset_right X count
 have u:=card_lt_univ_of_notMem hx
 refine ⟨Q,card_pos.mp (by omega),spec,fun w hw=> ?_⟩
 have missing: (Q.filter fun v=>¬G.Adj w v).card≤d:=(card_le_card (t:=bZ H w) (by
   intro v hv;obtain ⟨ax,av⟩:=mem_filter.mp hv
   exact gg.mpr ((complete w v (fun eq=>disjoint_left.mp sep (spec v ax).1 (eq▸hw))).resolve_left av))).trans (aq w)
 have :=extra ⟨w,hw⟩
 have :=card_filter_add_card_filter_not (s:=Q) (G.Adj w)
 omega
end Erdos743.bx
namespace Erdos743.c4
open Finset SimpleGraph
abbrev Core {U:Type*} (L:Finset U):={x:U//x∉L}
theorem join {U V:Type*} (T:SimpleGraph U) (G:SimpleGraph V) (L:Finset U)
   (f:Core L↪V) (g:L↪V)
   (free:∀l,g l∉Set.range f)
   (core:∀⦃a b:Core L⦄,T.Adj a.val b.val→G.Adj (f a) (f b))
   (cross:∀ (a:L) (b:Core L),T.Adj a.val b.val→G.Adj (g a) (f b))
   (indep:∀a b:L,¬T.Adj a.val b.val):
   ∃F:U↪V,(∀a:Core L,F a.val=f a)∧ (∀a:L,F a.val=g a)∧
     ∀⦃a b⦄,T.Adj a b→G.Adj (F a) (F b):=by
 classical
 let F (a:U):=if h:a∈L then g ⟨a,h⟩ else f ⟨a,h⟩
 have hF (a:Core L):F a.val=f a:=dif_neg a.property
 have hL (a:L):F a.val=g a:=dif_pos a.property
 refine ⟨⟨F, ?_⟩,hF,hL, ?_⟩
 · intro a b e
   by_cases ha:a∈L<;>by_cases hb:b∈L
   · exact congrArg Subtype.val (g.injective ((hL ⟨a,ha⟩).symm.trans (e.trans (hL ⟨b,hb⟩))))
   · exact (free ⟨a,ha⟩ ⟨⟨b,hb⟩,(hF ⟨b,hb⟩).symm.trans (e.symm.trans (hL ⟨a,ha⟩))⟩).elim
   · exact (free ⟨b,hb⟩ ⟨⟨a,ha⟩,(hF ⟨a,ha⟩).symm.trans (e.trans (hL ⟨b,hb⟩))⟩).elim
   · exact congrArg Subtype.val (f.injective ((hF ⟨a,ha⟩).symm.trans (e.trans (hF ⟨b,hb⟩))))
 · intro a b e
   change G.Adj (F a) (F b)
   by_cases ha:a∈L<;>by_cases hb:b∈L
   · exact (indep ⟨a,ha⟩ ⟨b,hb⟩ e).elim
   · rw [hL ⟨a,ha⟩,hF ⟨b,hb⟩]
     exact cross _ _ e
   · rw [hF ⟨a,ha⟩,hL ⟨b,hb⟩]
     exact (cross _ _ e.symm).symm
   · rw [hF ⟨a,ha⟩,hF ⟨b,hb⟩]
     exact core e
theorem covers {A V:Type*} [Fintype A] (g:A↪V) (W:Finset V)
   (card:W.card=Fintype.card A) (mem:∀a,g a∈W):
   ∀w∈W,w∈Set.range g:=by
 let h (a:A):W:=⟨g a,mem a⟩
 have hc:Fintype.card A=Fintype.card W:=by simpa using card.symm
 have aq:=(Fintype.bijective_iff_injective_and_card h).mpr
   ⟨fun a b e=>g.injective (congrArg Subtype.val e),hc⟩
 intro w hw
 obtain ⟨a,ha⟩:=aq.2 ⟨w,hw⟩
 exact ⟨a,congrArg Subtype.val ha⟩
end Erdos743.c4
namespace Erdos743.gz
open Finset SimpleGraph Erdos743.bE Erdos743.bx
open scoped Classical
variable {C V:Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
omit [Fintype V] in
private theorem jU {A:Type*} [Fintype A]
   (B:Finset V) (N:A→Finset V) (q d:ℕ)
   (aq:Fintype.card A≤B.card) (aX:q+d≤B.card)
   (ax:∀a,B.card≤ (N a).card+q)
   (av:∀b∈B,(univ.filter fun a=>b∉N a).card≤d):
   ∃g:A↪V,∀a,g a∈N a:=by
 classical
 obtain ⟨g,hg,hN⟩:=(all_card_le_biUnion_card_iff_exists_injective N).mp (by
   intro S
   obtain rfl | ⟨a,ha⟩:=S.eq_empty_or_nonempty
   · simp
   by_cases hs:S.card≤d
   · have le:=card_le_card (subset_biUnion_of_mem N ha)
     have row:=ax a
     omega
   refine (card_le_univ S).trans (aq.trans (card_le_card ?_))
   intro b hb
   by_contra aA
   have sub:S⊆univ.filter (fun a=>b∉N a):=fun a ha=>
     mem_filter.mpr ⟨mem_univ _,fun e=>aA (mem_biUnion.mpr ⟨a,ha,e⟩)⟩
   exact hs ((card_le_card sub).trans (av b hb)))
 exact ⟨⟨g,hg⟩,hN⟩
private theorem jm (T:SimpleGraph C) [DecidableRel T.Adj] (hT:T.IsTree)
   (G:SimpleGraph V) [DecidableRel G.Adj] (d:ℕ) (aA:∀v,Gᶜ.degree v≤d)
   (Y D:Finset C) (X a5:Finset V)
   (bs:∀y∈Y,T.degree y=2)
   (bz: (Y:Set C).PairwiseDisjoint (bT T))
   (cR:∀y∈Y,Disjoint (bT T y) D)
   (ck:Nat.card (T.induce (D:Set C)).ConnectedComponent≤4)
   (hX:X.card=Fintype.card C)
   (dc:Fintype.card C-Y.card+4*d≤ (X\a5).card)
   (dj:3*d≤Y.card)
   (f:C→V) (hf:Set.InjOn f (D:Set C))
   (cT:∀c∈D,f c∈X\a5)
   (cq:∀⦃a b⦄,a∈D→b∈D→T.Adj a b→G.Adj (f a) (f b)):
   ∃F:C↪V,(∀c,F c∈X)∧ (∀c∈D,F c=f c)∧
     (∀⦃a b⦄,T.Adj a b→G.Adj (F a) (F b))∧
     (∀a,F a∈a5→T.degree a=2∧a∉D)∧
     (∀⦃a b⦄,F a∈a5→F b∈a5→¬T.Adj a b):=by
 classical
 let K:=univ\Y
 have hK:K.card=Fintype.card C-Y.card:=by
   rw [card_sdiff_of_subset (subset_univ Y),card_univ]
 have cb (y:Y):y.val∉D:=fun h=> (disjoint_left.mp (cR y y.property)) (by simp) h
 have bK:D⊆K:=fun x hx=>mem_sdiff.mpr ⟨mem_univ _,fun hy=>cb ⟨x,hy⟩ hx⟩
 have bB (a b:V) (aY:a≠b):G.Adj a b∨Gᶜ.Adj a b:=
   if h:G.Adj a b then Or.inl h else Or.inr ((compl_adj _ _ _).mpr ⟨aY,h⟩)
 obtain ⟨g,⟨hg,cr⟩,bm,cx⟩:=
   (show a6.b4 T G D f from ⟨hf,cq⟩).extend hT bB
     (fun a=> (eD Gᶜ a).trans_le (aA a)) bK
     (by decide :1≤4) ck (X\a5) (by rwa [hK])
 have aX (a:C) (ha:a∈K):g a∈X\a5:=by
   by_cases hd:a∈D
   · exact bm a hd▸cT a hd
   · exact cx a (mem_sdiff.mpr ⟨ha,hd⟩)
 let B:=X\K.image g
 have hB:B.card=Y.card:=by
   rw [card_sdiff_of_subset (image_subset_iff.mpr fun a ha=> (mem_sdiff.mp (aX a ha)).1),
     card_image_of_injOn hg,hX,hK]
   exact Nat.sub_sub_self (card_le_univ Y)
 have indep (a b:Y) (e:T.Adj a.val b.val):False:=
   disjoint_left.mp (bz a.property b.property e.ne) (show b.val∈bT T a by simp [e]) (by simp)
 have nk (y:Y) {x:C} (e:T.Adj y.val x):x∈K:=
   mem_sdiff.mpr ⟨mem_univ _,fun h=>indep y ⟨x,h⟩ e⟩
 let N (y:Y):=B\ (T.neighborFinset y).biUnion (fun x=>Gᶜ.neighborFinset (g x))
 have row (y:Y):B.card≤ (N y).card+2*d:=
   card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_biUnion_le.trans (calc
     _≤∑_x∈T.neighborFinset y,d:=sum_le_sum fun x _=>by simpa using aA (g x)
     _=2*d:=by simp [bs y y.property,Nat.mul_comm])) _)
 have col (b:V) (hb:b∈B): (univ.filter fun y=>b∉N y).card≤d:=by
   let aq:=K.filter fun x=>Gᶜ.Adj (g x) b
   have cap:aq.card≤d:=(card_le_card_of_injOn g
     (fun x hx=> (mem_neighborFinset _ _ _).mpr (mem_filter.mp hx).2.symm)
     (hg.mono (filter_subset _ _))).trans (by simpa using aA b)
   have eq (y:Y):b∈N y↔Disjoint (T.neighborFinset y) aq:=by
     simp only [N,mem_sdiff,hb,true_and,mem_biUnion,Finset.disjoint_left,aq,mem_filter,mem_neighborFinset]
     exact ⟨fun h x hx hl=>h ⟨x,hx,hl.2⟩,fun h ⟨x,hx,hl⟩=>h hx ⟨nk y hx,hl⟩⟩
   have pack:=g4 (univ:Finset Y) aq (fun y=>T.neighborFinset y)
     (fun a _ b _ ne=> (bz a.property b.property (fun h=>ne (Subtype.ext h))).mono
       (subset_insert _ _) (subset_insert _ _))
   simp_rw [←eq] at pack
   have split:=card_filter_add_card_filter_not (s:=(univ:Finset Y)) (fun y=>b∈N y)
   omega
 obtain ⟨m,hm⟩:=jU B N (2*d) d (by simp [hB]) (by rw [hB];omega) row col
 have kc (x:c4.Core Y):x.val∈K:=by simp [K,x.property]
 let gK:c4.Core Y↪V:=
   ⟨fun x=>g x.val,fun x y e=>Subtype.ext (hg (kc x) (kc y) e)⟩
 obtain ⟨F,cK,cL,edge⟩:=c4.join T G Y gK m
   (fun y ⟨x,he⟩=> (mem_sdiff.mp (mem_sdiff.mp (hm y)).1).2 (mem_image.mpr ⟨x,kc x,he⟩))
   (fun {x y} e=>cr (kc x) (kc y) e) (fun y x e=>by
     have aY:g x.val≠m y:=fun h=> (mem_sdiff.mp (mem_sdiff.mp (hm y)).1).2
       (mem_image.mpr ⟨_,kc x,h⟩)
     exact ((bB _ _ aY).resolve_right fun cy=> (mem_sdiff.mp (hm y)).2
       (mem_biUnion.mpr ⟨_,by simpa using e,by simpa using cy⟩)).symm) indep
 have ax (a:C) (ha:a∉Y):F a=g a:=cK ⟨a,ha⟩
 have av (a:C) (ha:F a∈a5):a∈Y:=by
   by_contra h
   rw [ax a h] at ha
   exact (mem_sdiff.mp (aX a (kc ⟨a,h⟩))).2 ha
 refine ⟨F, ?_,fun a ha=> (ax a (mem_sdiff.mp (bK ha)).2).trans (bm a ha),
   edge,fun a h=> ⟨bs a (av a h),cb ⟨a,av a h⟩⟩,
   fun {a b} ha hb=>indep ⟨a,av a ha⟩ ⟨b,av b hb⟩⟩
 intro a
 by_cases h:a∈Y
 · rw [cL ⟨a,h⟩]
   exact (mem_sdiff.mp (mem_sdiff.mp (hm ⟨a,h⟩)).1).1
 · rw [ax a h]
   exact (mem_sdiff.mp (aX a (kc ⟨a,h⟩))).1
theorem jB (T:SimpleGraph C) (hT:T.IsTree) (G:SimpleGraph V)
   [DecidableRel T.Adj] [DecidableRel G.Adj]
   (D:Finset C) (X a5:Finset V) (d:ℕ)
   (hn:2000≤Fintype.card V) (cr:99*Fintype.card V≤100*Fintype.card C)
   (bK:770* (b3 T).card≤Fintype.card V)
   (cR:50*d≤Fintype.card V) (bs:∀v,Gᶜ.degree v≤d)
   (aX:Nat.card (T.induce (D:Set C)).ConnectedComponent≤4)
   (ck:20*D.card≤Fintype.card V)
   (hX:X.card=Fintype.card C) (ax:a5⊆X)
   (cb:100*a5.card≤2*Fintype.card V)
   (f:C→V) (hf:Set.InjOn f (D:Set C))
   (bz:∀c∈D,f c∈X\a5)
   (bm:∀⦃a b⦄,a∈D→b∈D→T.Adj a b→G.Adj (f a) (f b)):
   ∃F:C↪V,(∀c,F c∈X)∧ (∀c∈D,F c=f c)∧
     (∀⦃a b⦄,T.Adj a b→G.Adj (F a) (F b))∧
     (∀a,F a∈a5→T.degree a=2∧a∉D)∧
     (∀⦃a b⦄,F a∈a5→F b∈a5→¬T.Adj a b):=by
 classical
 obtain ⟨P,aY,av,cq⟩:=jA T hT (by omega)
 let Y:=P.filter fun x=>Disjoint (bT T x) D
 have aq:Y⊆P:=filter_subset _ _
 have cx:Fintype.card V≤10*Y.card:=by
   have cy:P.card≤Y.card+D.card:=g4 P D (bT T) av
   omega
 have aA:Fintype.card C-Y.card+4*d≤ (X\a5).card:=by
   have cL:=card_sdiff_add_card_eq_card ax
   have cK:=card_le_univ Y
   omega
 exact jm T hT G d bs Y D X a5
   (fun y hy=>aY y (aq hy)) (fun _ hx _ hy bB=>av (aq hx) (aq hy) bB)
   (fun _ hy=> (mem_filter.mp hy).2) aX hX aA (by omega) f hf bz bm
end Erdos743.gz
namespace Erdos743.bA
open SimpleGraph Set
open cG bG
open scoped Classical
variable {U V:Type*}
namespace Partial
variable {T:SimpleGraph U} {G:SimpleGraph V} {S P Q:Set U}
def restrict (e:Partial T G S) (h:P⊆S):Partial T G P where
 map:=⟨fun x=>e.map ⟨x.val,h x.property⟩,
   fun _ _ he=>Subtype.ext (congrArg (fun z:S=>z.val) (e.map.injective he))⟩
 adj:=fun {x y} hadj=>e.adj (x:=⟨x.val,h x.property⟩)
   (y:=⟨y.val,h y.property⟩) hadj
private theorem b7.comp {R:Set U} {e:Partial T G Q} {f:Partial T G S}
   {p:Partial T G R} {h:S⊆Q} {hp:R⊆S}
   (he:e.b7 f h) (hf:f.b7 p hp):e.b7 p (hp.trans h):=
 fun x=> (he ⟨x.val,hp x.property⟩).trans (hf x)
def cd [LT V] (e:Partial T G S) (W:Set V) (cap:V→ℕ):Prop:=
 ∀ (F:U→V),(∀x:S,F x.val=e.map x)→∀a∈S,F a∈W→
   (∀⦃y⦄,T.Adj a y→y∈S)∧ (a6.bf T F a).ncard≤cap (F a)
def aG (f:Partial T G S) (P:Set U) (X aq:Set V):Set V:=
 X\ (f.a0 P∪aq)
theorem eH (f:Partial T G S) (P:Set U):
   f.a0 P⊆range f.map:=by
 rintro _ ⟨x,_,rfl⟩
 exact ⟨x,rfl⟩
private theorem jW (f:Partial T G S) (P:Set U) (x:S) (hp:x.val∈P):
   f.map x∉f.a0 P:=by
 rintro ⟨y,hy,he⟩
 exact hy ((f.map.injective he).symm▸hp)
theorem gX (f:Partial T G S) (P:Set U) (X aq:Set V)
   (x:S) (hp:x.val∈P) (hx:f.map x∈X) (hb:f.map x∉aq):
   f.map x∈f.aG P X aq:=
 ⟨hx,fun h=>h.elim (f.jW P x hp) hb⟩
theorem ld (f:Partial T G S) (P:Set U) (X aq:Set V):
   Disjoint (f.aG P X aq) (f.a0 P):=
 Set.disjoint_left.mpr fun _ hx hy=>hx.2 (Or.inl hy)
private theorem lg {f:Partial T G S} {g:Partial T G P}
   {W X aq:Set V} (hg:range g.map⊆W∪f.aG P X aq)
   (hW:Disjoint W (range f.map)):Disjoint (range g.map) (f.a0 P):=
 Set.disjoint_left.mpr fun _ hz hu=> (hg hz).elim
   (fun hw=>Set.disjoint_left.mp hW hw (f.eH P hu))
   (fun hp=>Set.disjoint_left.mp (f.ld P X aq) hp hu)
theorem m3 (f:Partial T G S): (range f.map).ncard=S.ncard:=by
 rw [Set.ncard_range_of_injective f.map.injective,Nat.card_coe_set_eq]
theorem ku [Finite V] (f:Partial T G S) (P:Set U) (X aq:Set V):
   X.ncard≤ (f.aG P X aq).ncard+S.ncard+aq.ncard:=by
 have h:=Set.ncard_le_ncard_sdiff_add_ncard X (f.a0 P∪aq)
 have ho:=Set.ncard_le_ncard (f.eH P)
 rw [f.m3] at ho
 have av:=Set.ncard_union_le (f.a0 P) aq
 change X.ncard≤ (f.aG P X aq).ncard+ (f.a0 P∪aq).ncard at h
 omega
theorem gT [Finite V] (f:Partial T G S) (P:Set U) (X aq:Set V)
   (n:ℕ) (hX:100*X.ncard≥98*n)
   (hS:100*S.ncard≤3*n) (av:100*aq.ncard≤2*n):
   5*n≤6* (f.aG P X aq).ncard:=by
 have h:=f.ku P X aq
 omega
end Partial
open Partial
variable {T:SimpleGraph U} {G:SimpleGraph V} {S:Set U}
private theorem j1 [LT V] (f:Partial T G S) {P:Set U} (g:Partial T G P)
   {B C X aq:Set V} {cap:V→ℕ}
   (boundary:cG.boundary T P⊆S)
   (agree:∀ (x:S) (hx:x.val∈P),g.map ⟨x.val,hx⟩=f.map x)
   (ax:range f.map⊆B∪ (X\aq)) (new:range g.map⊆C∪f.aG P X aq)
   (ay:Disjoint C (range f.map)) (sep:Disjoint (B∪C) X)
   (hf:f.cd B cap) (hg:g.cd C cap):
   ∃e:Partial T G (S∪P),e.b7 f subset_union_left∧
     range e.map=range f.map∪range g.map∧range e.map⊆ (B∪C)∪ (X\aq)∧
     e.cd (B∪C) cap:=by
 obtain ⟨e,left,right,hr⟩:=f.glue g boundary agree (Partial.lg new ay)
 refine ⟨e,left,hr, ?_, ?_⟩
 · rw [hr]
   exact union_subset (ax.trans (union_subset_union subset_union_left subset_rfl))
     (new.trans (union_subset_union subset_union_right (sdiff_subset_sdiff_right subset_union_right)))
 · intro F hF a ha hw
   have hf' (x:S):F x.val=f.map x:=(hF ⟨_,Or.inl x.property⟩).trans (left x)
   have hg' (x:P):F x.val=g.map x:=(hF ⟨_,Or.inr x.property⟩).trans (right x)
   have av:F a∉X:=Set.disjoint_left.mp sep hw
   rcases ha with ha | ha
   · obtain ⟨hc,hb⟩:=hf F hf' a ha ((ax ⟨⟨a,ha⟩,(hf' ⟨a,ha⟩).symm⟩).resolve_right (av ·.1))
     exact ⟨fun {_} h=>Or.inl (hc h),hb⟩
   · obtain ⟨hc,hb⟩:=hg F hg' a ha ((new ⟨⟨a,ha⟩,(hg' ⟨a,ha⟩).symm⟩).resolve_right (av ·.1))
     exact ⟨fun {_} h=>Or.inr (hc h),hb⟩
private theorem lB [Finite U] [LT V] {A P:Set U} (g:Partial T G P)
   {W:Set V} {cap:V→ℕ}
   (av:∀x:P,g.map x∈W→x.val∈bg T A P)
   (one:∀v∈W,1≤cap v):g.cd W cap:=by
 intro F hF a ha hw
 obtain ⟨_,aq,y,_,unique⟩:=av ⟨a,ha⟩ (hF ⟨a,ha⟩▸hw)
 refine ⟨fun {_} h=>cf T ha aq h, ?_⟩
 have sub:a6.bf T F a⊆ {y}:=fun _ h=>unique _ h.1
 exact (by simpa using Set.ncard_le_ncard sub:_≤1).trans (one _ hw)
structure j4 [LT V] (T:SimpleGraph U) (G:SimpleGraph V)
   (W X a5 aZ:Set V) (cap:V→ℕ) [Fintype U] where
 map:U↪V
 adj:∀⦃a b⦄,T.Adj a b→G.Adj (map a) (map b)
 range_eq:range map=W∪X
 right :∀a,map a∈W→ (a6.bf T map a).ncard≤cap (map a)
 marked_degree:∀a,map a∈a5→ (T.neighborSet a).ncard=2
 reserve_no_W:∀⦃a b⦄,map a∈aZ→map b∈W→¬T.Adj a b
 reserve_independent:∀⦃a b⦄,map a∈aZ→map b∈aZ→¬T.Adj a b
theorem fK {I:Type*} (f:Partial T G S) (j:I↪U)
   (D:Finset I) (hD:∀x,x∈D↔j x∈S) (aq:V):
   ∃m:I→V,(∀x (hx:j x∈S),m x=f.map ⟨j x,hx⟩)∧
     a6.b4 (T.comap j) G D m:=by
 classical
 let m (x:I):=if h:j x∈S then f.map ⟨j x,h⟩ else aq
 have hm (x:I) (hx:j x∈S):m x=f.map ⟨j x,hx⟩:=dif_pos hx
 refine ⟨m,hm,⟨?_, ?_⟩⟩
 · intro x hx y hy he
   rw [hm x ((hD x).1 hx),hm y ((hD y).1 hy)] at he
   exact j.injective (congrArg Subtype.val (f.map.injective he))
 · intro x y hx hy av
   rw [hm x ((hD x).1 hx),hm y ((hD y).1 hy)]
   exact f.adj (x:=⟨j x,(hD x).1 hx⟩) (y:=⟨j y,(hD y).1 hy⟩) av
theorem lk [Fintype U] [Fintype V]
   (hT:T.IsTree) (f:Partial T G S) {R:Set U} (ax:S⊆R)
   (aq:Set V) (d κ:ℕ) (bm:1≤κ)
   (aA:Nat.card (T.induce S).ConnectedComponent≤κ)
   {H:SimpleGraph V} (complete:∀u v,u≠v→G.Adj u v∨H.Adj u v)
   (aX:∀v:V,(bx.bZ H v).card≤d)
   (av:R.ncard+κ*d≤aq.ncard) (aY:V):
   ∃g:Partial T G R,g.b7 f ax∧
     ∀x:R,x.val∉S→ g.map x∈aq:=by
 classical
 lift S to Finset U using S.toFinite
 lift R to Finset U using R.toFinite
 lift aq to Finset V using aq.toFinite
 simp only [Set.ncard_coe_finset] at av
 obtain ⟨m,hm,part⟩:=fK f (Function.Embedding.refl U) S (fun _=>Iff.rfl) aY
 obtain ⟨g,⟨hi,ha⟩,eq,mem⟩:=part.extend hT complete aX (show S⊆R from ax) bm aA aq av
 exact ⟨⟨⟨fun x=>g x.val,fun x y e=>Subtype.ext (hi x.property y.property e)⟩,
   fun {x y} e=>ha x.property y.property e⟩,fun x=> (eq x x.property).trans (hm x x.property),
   fun x hx=>mem _ (Finset.mem_sdiff.mpr ⟨x.property,hx⟩)⟩
noncomputable def bU [LinearOrder V] {k:ℕ} (W:Fin k→Set V) (v:V):ℕ:=
 open Classical in
 if ∃i,v∈W i∧∀w∈W i,v≤w then 2 else 1
theorem iA [LinearOrder V] {k:ℕ} (W:Fin k→Set V) (v:V):
   1≤bU W v:=by
 classical
 unfold bU
 split<;>omega
def ei [LinearOrder V] {k n:ℕ} {A:Set U}
   (W:Fin k→Set V) (L:bn T A n (fun i=> (W i).ncard))
   (G:SimpleGraph V) (X:Set V):Prop:=
 ∀ (i:Fin k) (Y:Set V),Y⊆X→5*n≤6*Y.ncard→
   ∀c:Partial T G (L.dX i),range c.map⊆Y→
     ∃g:Partial T G (L.bR i),
       g.b7 c (bO T A _)∧range g.map⊆W i∪Y∧
       g.cd (W i) (bU W)∧
       100* (W i\range g.map).ncard≤aB T A (L.bR i)
private def family {ι α:Type*} (s:Finset ι) (F:ι→Set α):Set α:=⋃i∈s,F i
private lemma ix {ι α:Type*} [DecidableEq ι] (s:Finset ι) (i:ι) (F:ι→Set α):
   family (insert i s) F=family s F∪F i:=by
 rw [family,family,Finset.set_biUnion_insert,union_comm]
private theorem j0 [Finite U] {k n:ℕ} {A:Set U} {m:Fin k→ℕ}
   (L:bn T A n m) (hn:2000≤n) (hA:A.ncard≤2):
   100* (A∪markedBoundary T A L.F₂∪L.F₁).ncard≤3*n:=by
 let C:=markedBoundary T A L.F₂
 have hu:=Set.ncard_union_le A C
 have hl:=Set.ncard_union_le (A∪C) L.F₁
 have hc:C.ncard≤2:=L.pieces.a5 1
 have hs:100*L.F₁.ncard≤n:=L.size₁.2
 change 100* (A∪C∪L.F₁).ncard≤3*n
 omega
theorem kQ [Finite U] [Finite V] [LinearOrder V] {k n:ℕ}
   {A:Set U} (W:Fin k→Set V) (L:bn T A n (fun i=> (W i).ncard))
   (X aq:Set V) (p:Partial T G L.aF) (hp:range p.map⊆X\aq)
   (hn:2000≤n) (hA:A.ncard≤2) (hX:98*n≤100*X.ncard)
   (cL:100*aq.ncard≤2*n)
   (bm:∀i,Disjoint (W i) X) (hW:Pairwise fun i j=>Disjoint (W i) (W j))
   (place:ei W L G X):
   let R:=A∪markedBoundary T A L.F₂∪L.F₁
   let aX:=⋃i,W i
   ∃f:Partial T G R,(∃h:L.aF⊆R,f.b7 p h)∧
     range f.map⊆aX∪ (X\aq)∧f.cd aX (bU W)∧
     100* (aX\range f.map).ncard≤aB T A L.F₁:=by
 classical
 let P:=L.bR
 let bz (i:Fin k):=aB T A (P i)
 let R:=A∪markedBoundary T A L.F₂∪L.F₁
 have bs:L.aF∪ (⋃i,P i)=R:=L.lj
 have cK:100*R.ncard≤3*n:=j0 L hn hA
 let bB (S:Set U) (B:Set V) (ck:ℕ):=
   ∃f:Partial T G S,(∃h,f.b7 p h)∧
     range f.map⊆B∪ (X\aq)∧f.cd B (bU W)∧
     100* (B\range f.map).ncard≤ck
 have run (s:Finset (Fin k)):
     bB (L.aF∪family s P) (family s W) (∑i∈s,bz i):=by
   induction s using Finset.induction_on with
   | empty=>
     simp only [family,Finset.notMem_empty,Set.iUnion_of_empty,
       Set.iUnion_empty,Set.union_empty,Finset.sum_empty]
     unfold bB
     simp only [Set.empty_union,Set.empty_sdiff,Set.ncard_empty,Nat.mul_zero]
     exact ⟨p,⟨subset_rfl,fun _=>rfl⟩,hp,fun _ _ _ _ h=>h.elim,le_rfl⟩
   | @insert i s hi ih=>
     rw [ix,ix,←Set.union_assoc,Finset.sum_insert hi]
     let S:=L.aF∪family s P
     let H:=family s W
     obtain ⟨f,⟨hs,he⟩,hr,aA,cR⟩:=ih
     have av:L.dX i⊆L.aF:=fun _ h=> ((L.iy i).symm▸h:_∈L.aF∩P i).1
     have sub:S⊆R:=by
       rw [←bs];refine Set.union_subset_union_right _ ?_
       exact Set.iUnion₂_subset fun j _=>Set.subset_iUnion P j
     have hY:=f.gT (P i) X aq n hX ((Nat.mul_le_mul_left _ (Set.ncard_le_ncard sub)).trans cK) cL
     let c:=f.restrict (av.trans hs)
     have cq:range c.map⊆f.aG (P i) X aq:=by
       rintro _ ⟨x,rfl⟩
       have hx:c.map x=p.map ⟨x.val,av x.property⟩:=he ⟨_,av x.property⟩
       have hz:=hp ⟨⟨x.val,av x.property⟩,rfl⟩
       exact f.gX _ X aq _ (bO T A _ x.property) (hx.symm▸hz.1) (hx.symm▸hz.2)
     obtain ⟨g,hg,cr,gs,dD⟩:=place i _ (fun _ h=>h.1) hY c cq
     have bK:Disjoint (W i) H:=by
       simp only [H,family,Set.disjoint_iUnion_right]
       exact fun j hj=>hW (fun e=>hi (e.symm▸hj))
     have cy:Disjoint H X:=by
       simp only [H,family,Set.disjoint_iUnion_left];exact fun j _=>bm j
     have ay:Disjoint (W i) (range f.map):=Set.disjoint_left.mpr fun _ hw h=>
       (hr h).elim (fun t=>Set.disjoint_left.mp bK hw t) (fun t=>Set.disjoint_left.mp (bm i) hw t.1)
     have agree (x:S) (hx:x.val∈P i):g.map ⟨x.val,hx⟩=f.map x:=by
       apply hg ⟨x.val, ?_⟩
       rcases x.property with ax | ax
       · exact L.iy i▸ (show x.val∈L.aF∩P i from ⟨ax,hx⟩)
       · simp only [family,Set.mem_iUnion] at ax
         obtain ⟨j,hj,cT⟩:=ax
         have ne:i≠j:=fun h=>hi (h.symm▸hj)
         exact db T A L.gap_pieces ne hx cT
     obtain ⟨e,left,dc,cx,cb⟩:=j1 f g
       (fun _ h=>Or.inl (av (Or.inl h))) agree hr cr ay
       (Set.disjoint_union_left.mpr ⟨cy,bm i⟩) aA gs
     refine ⟨e,⟨_,left.comp he⟩,cx,cb, ?_⟩
     rw [dc]
     have sub: (H∪W i)\ (range f.map∪range g.map)⊆
         (H\range f.map)∪ (W i\range g.map):=
       fun _ h=>h.1.imp (fun h'=> ⟨h',fun aY=>h.2 (Or.inl aY)⟩)
         (fun h'=> ⟨h',fun aY=>h.2 (Or.inr aY)⟩)
     have h:=(Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
     change 100* (H\range f.map).ncard≤_ at cR
     change 100* (W i\range g.map).ncard≤bz i at dD
     change 100* ((H∪W i)\ (range f.map∪range g.map)).ncard≤_
     omega
 have full:=run Finset.univ
 simp only [family,Finset.mem_univ,Set.iUnion_true,bs] at full
 obtain ⟨f,he,hr,aA,hg⟩:=full
 exact ⟨f,he,hr,aA,hg.trans L.gap_leaf_budget⟩
def fN {k n:ℕ} {A:Set U}
   (W:Fin k→Set V) (L:bn T A n (fun i=> (W i).ncard))
   (G:SimpleGraph V) (X assist aZ:Set V):Prop:=
 ∀ (C:Partial T G (markedBoundary T A L.F₂)) (aq Y:Set V),
   aq⊆ (⋃i,W i)→aq.ncard≤aB T A L.F₂→
   Y⊆X→5*n≤6*Y.ncard→
   range C.map⊆Y∩assist→aZ⊆Y∩assist→
   ∃g:Partial T G L.F₂,g.b7 C (bO T A _)∧
     range g.map⊆aq∪Y∧aq⊆range g.map∧
     ∀x,g.map x∈aq→x.val∈bg T A L.F₂
theorem m0 [Finite U] [Finite V] [LinearOrder V] {k n:ℕ}
   {A:Set U} (W:Fin k→Set V) (L:bn T A n (fun i=> (W i).ncard))
   (X av assist aZ:Set V)
   (p:Partial T G L.aF)
   (f:Partial T G (A∪markedBoundary T A L.F₂∪L.F₁))
   (hp:∃h:L.aF⊆A∪markedBoundary T A L.F₂∪L.F₁,f.b7 p h)
   (hP:∀x:L.aF,x.val∈markedBoundary T A L.F₂→p.map x∈assist)
   (ck:range p.map⊆X\ (av∪aZ))
   (aA:range f.map⊆ (⋃i,W i)∪ (X\ (av∪aZ)))
   (cx:f.cd (⋃i,W i) (bU W))
   (dj:100* ((⋃i,W i)\range f.map).ncard≤aB T A L.F₁)
   (hn:2000≤n) (hA:A.ncard≤2)
   (hX:98*n≤100*X.ncard) (cT:100*av.ncard≤2*n)
   (dH:Disjoint (⋃i,W i) X) (bK:aZ⊆ (X\av)∩assist)
   (place:fN W L G X assist aZ):
   ∃e:Partial T G (A∪L.F₁∪L.F₂),
     (∃h:L.aF⊆A∪L.F₁∪L.F₂,e.b7 p h)∧
     range e.map⊆ (⋃i,W i)∪ (X\av)∧ (⋃i,W i)⊆range e.map∧
     e.cd (⋃i,W i) (bU W):=by
 classical
 let S:=A∪markedBoundary T A L.F₂∪L.F₁
 let aq:=⋃i,W i
 let C:=markedBoundary T A L.F₂
 obtain ⟨eb,hf⟩:=hp
 have bs:C⊆S:=fun _ hx=>Or.inl (Or.inr hx)
 have dk:C⊆L.aF:=fun _ hx=>Or.inl (Or.inr hx)
 have bB:S∩L.F₂⊆C:=by
   rintro x ⟨(hx | hx) | hx,bm⟩
   · exact cY T A _ bm hx
   · exact hx
   · exact db T A L.pieces (by decide : (1:Fin 2)≠0) bm hx
 have cL:100*S.ncard≤3*n:=j0 L hn hA
 let Y:=f.aG L.F₂ X av
 have hY:5*n≤6*Y.ncard:=f.gT _ X av n hX cL cT
 have cb: (aq\range f.map).ncard≤aB T A L.F₂:=by
   have h:=L.leaf_order
   change aB T A L.F₁≤aB T A L.F₂ at h
   change 100* (aq\range f.map).ncard≤aB T A L.F₁ at dj
   omega
 let c:=f.restrict bs
 have hc:range c.map⊆Y∩assist:=by
   rintro _ ⟨x,rfl⟩
   let a:L.aF:=⟨x.val,dk x.property⟩
   have he:c.map x=p.map a:=hf a
   have hx:=ck ⟨a,rfl⟩
   exact ⟨f.gX _ X av _ (bO T A _ x.property)
     (he.symm▸hx.1) (he.symm▸fun hb=>hx.2 (Or.inl hb)),he.symm▸hP a x.property⟩
 have cR:aZ⊆Y∩assist:=by
   intro v hv
   have hs:=bK hv
   refine ⟨⟨hs.1.1, ?_⟩,hs.2⟩
   rintro (ho | hb)
   · have h:=aA (f.eH L.F₂ ho)
     exact h.elim (fun hw=>Set.disjoint_left.mp dH hw hs.1.1)
       (fun hx=>hx.2 (Or.inr hv))
   · exact hs.1.2 hb
 obtain ⟨g,hg,e3,dT,cy⟩:=
   place c (aq\range f.map) Y (fun _ hv=>hv.1) cb (fun _ hv=>hv.1) hY hc cR
 have cq (x:S) (hx:x.val∈L.F₂):g.map ⟨x.val,hx⟩=f.map x:=
   hg ⟨x.val,bB ⟨x.property,hx⟩⟩
 have cK:range f.map⊆aq∪ (X\av):=by
   intro v hv
   exact (aA hv).imp id (fun h=> ⟨h.1,fun hb=>h.2 (Or.inl hb)⟩)
 have aY:aq\range f.map⊆aq:=Set.sdiff_subset
 have sep:Disjoint (aq∪ (aq\range f.map)) X:=by
   rwa [Set.union_eq_left.mpr aY]
 have cr:Disjoint (aq\range f.map) (range f.map):=Set.disjoint_sdiff_left
 obtain ⟨e,he,ea,aX,ax⟩:=j1 f g
   (fun _ hx=>bs (Or.inl hx)) cq cK e3 cr sep cx
   (lB g cy (fun v _=>iA W v))
 rw [Set.union_eq_left.mpr aY] at aX ax
 have cover:aq⊆range e.map:=by
   rw [ea]
   intro v hv
   by_cases bz:v∈range f.map
   · exact Or.inl bz
   · exact Or.inr (dT ⟨hv,bz⟩)
 have dc:S∪L.F₂=A∪L.F₁∪L.F₂:=by
   calc
     (A∪C∪L.F₁)∪L.F₂=(A∪L.F₁)∪ (C∪L.F₂):=by ac_rfl
     _=_:=by rw [Set.union_eq_right.mpr (bO T A L.F₂)]
 have ds:∃h:L.aF⊆S∪L.F₂,e.b7 p h:=
   ⟨_,he.comp hf⟩
 exact dc▸ (show ∃e:Partial T G (S∪L.F₂),_ from
   ⟨e,ds,aX,cover,ax⟩)
abbrev je {k n:ℕ} {A:Set U} {m:Fin k→ℕ}
   (L:bn T A n m):Set U:=A∪L.F₁∪L.F₂
theorem k5 [Finite U] {k n:ℕ} {A:Set U} {m:Fin k→ℕ}
   (L:bn T A n m) (hA:A.ncard≤2):
   Nat.card (T.induce (je L)).ConnectedComponent≤4:=by
 change Nat.card (T.induce (A∪L.F₁∪L.F₂)).ConnectedComponent≤4
 have a:=a6.eT T A L.F₁ (L.pieces.connected 0).preconnected
 have b:=a6.eT T (A∪L.F₁) L.F₂ (L.pieces.connected 1).preconnected
 have c:=a6.f0 T A
 omega
theorem mr [Fintype U] [Fintype V] [DecidableEq V] [LinearOrder V] [DecidableRel G.Adj] [DecidableRel T.Adj]
   {k:ℕ} {A:Set U} (W:Fin k→Set V)
   (L:bn T A (Fintype.card V) (fun i=> (W i).ncard))
   (hT:T.IsTree) (X:Set V) (a5:Finset V) (slots assist aq:Set V)
   (p:Partial T G L.aF)
   (aA:range p.map⊆X\ ((a5:Set V)∪aq))
   (cb:∀x:L.aF,x.val∈markedBoundary T A L.F₂→p.map x∈assist)
   (hn:2000≤Fintype.card V) (hA:A.ncard≤2)
   (hX:98*Fintype.card V≤100*X.ncard)
   (bB:∀i,Disjoint (W i) X) (hW:Pairwise fun i j=>Disjoint (W i) (W j))
   (bs: ((⋃i,W i)∪X).ncard=Nat.card U)
   (ax: (a5:Set V)⊆X) (av:slots⊆a5)
   (cr:aq⊆ (X\ (a5:Set V))∩assist)
   (bm:100* ((a5:Set V)∪aq).ncard≤2*Fintype.card V)
   (a7:ei W L G X) (cL:fN W L G X assist aq)
   (d:ℕ) (cR:50*d≤Fintype.card V)
   (hd:∀v:V,Gᶜ.degree v≤d)
   (cx:99*Fintype.card V≤100*Fintype.card U)
   (ck:770* (bE.b3 T).card≤Fintype.card V):
   ∃F:j4 T G (⋃i,W i) X a5 slots (bU W),
     ∀x:L.aF,F.map x.val=p.map x:=by
 classical
 have aX:100*a5.card≤2*Fintype.card V:=by
   rw [←Set.ncard_coe_finset]
   exact (Nat.mul_le_mul_left 100 (Set.ncard_le_ncard Set.subset_union_left)).trans bm
 have aY:Disjoint (⋃i,W i) X:=by
   rw [Set.disjoint_iUnion_left]
   exact bB
 obtain ⟨f,hf,ds,dj,dk⟩:=
   kQ W L X ((a5:Set V)∪aq) p aA hn hA hX bm bB hW a7
 obtain ⟨e,he,cT,dc,bK⟩:=
   m0 W L X a5 assist aq p f hf cb aA ds dj dk hn hA
     hX (by simpa using aX) aY cr cL
 let S:=je L
 let Z:=(⋃i,W i)∪X
 let D:=S.toFinset
 have hD (x:U):x∈D↔x∈S:=Set.mem_toFinset
 have hZ (v:V):v∈Z.toFinset↔v∈Z:=Set.mem_toFinset
 have cq:20*D.card≤Fintype.card V:=by
   have hu:=Set.ncard_union_le (A∪L.F₁) L.F₂
   have ha:=Set.ncard_union_le A L.F₁
   have h₁:100*L.F₁.ncard≤Fintype.card V:=L.size₁.2
   have h₂:100*L.F₂.ncard≤Fintype.card V:=L.size₂.2
   rw [←Set.ncard_eq_toFinset_card' S]
   change 20* (A∪L.F₁∪L.F₂).ncard≤_
   omega
 have hcomp:Nat.card (T.induce (D:Set U)).ConnectedComponent≤4:=by
   rw [show (D:Set U)=S from Set.ext hD]
   exact k5 L hA
 have cy:Z.toFinset.card=Fintype.card U:=
   (Set.ncard_eq_toFinset_card' Z).symm.trans (bs.trans Nat.card_eq_fintype_card)
 let cK:=Classical.choice (Fintype.card_pos_iff.mp (by omega :0<Fintype.card V))
 obtain ⟨m,hm,part⟩:=fK e (Function.Embedding.refl U) D hD cK
 have dH (x:U) (hx:x∈D):m x∈Z.toFinset\a5:=by
   rw [hm x ((hD x).1 hx)]
   obtain hw | hy:=cT (show e.map ⟨x,(hD x).1 hx⟩∈range e.map from ⟨_,rfl⟩)
   · exact Finset.mem_sdiff.mpr ⟨(hZ _).2 (Or.inl hw),fun h=>Set.disjoint_left.mp aY hw (ax h)⟩
   · exact Finset.mem_sdiff.mpr ⟨(hZ _).2 (Or.inr hy.1),hy.2⟩
 obtain ⟨F,mem,agree,adj,bz,indep⟩:=gz.jB
   T hT G D Z.toFinset a5 d hn cx ck cR hd hcomp cq cy
   (fun v hv=> (hZ v).2 (Or.inr (ax hv))) aX m part.inj dH part.adj
 have keep (x:S):F x.val=e.map x:=(agree x ((hD x).2 x.property)).trans (hm x x.property)
 have an (a:U) (ha:F a∈⋃i,W i):∃x:S,x.val=a:=by
   obtain ⟨x,hx⟩:=dc ha
   exact ⟨x,F.injective ((keep x).trans hx)⟩
 obtain ⟨sub,ext⟩:=he
 refine ⟨⟨F,adj,Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun a=> (hZ _).1 (mem a))
   (by rw [Set.ncard_range_of_injective F.injective,bs]), ?_, ?_, ?_, ?_⟩,
   fun x=> (keep ⟨x.val,sub x.property⟩).trans (ext x)⟩
 · intro a ha
   obtain ⟨x,rfl⟩:=an a ha
   exact (bK F keep x.val x.property ha).2
 · exact fun a ha=> (Erdos743.b2 T a).symm.trans (bz a ha).1
 · intro a b ha hb edge
   obtain ⟨x,rfl⟩:=an b hb
   exact (bz a (av ha)).2 ((hD a).2 ((bK F keep x.val x.property hb).1 edge.symm))
 · exact fun {_ _} ha hb=>indep (av ha) (av hb)
end Erdos743.bA
namespace Erdos743.j5
open SimpleGraph Finset
open bG bA
open scoped Classical
variable {U V:Type*} [Fintype U] [Fintype V] [LinearOrder V]
variable {T:SimpleGraph U} {G H:SimpleGraph V}
theorem m5 {A P:Set U} {W Y:Set V} {cap:V→ℕ} {d q:ℕ}
   (hT: (T.induce P).IsTree)
   (hmarks: (markedBoundary T A P).ncard≤2)
   (complete:∀x y,x≠y→G.Adj x y∨H.Adj x y)
   (bs:∀x,(H.neighborSet x).ncard≤d)
   (aX:∀x∈W,(H.neighborSet x).ncard≤q)
   (av:∀x∈W,∀y∈Y,x<y)
   (color: (H.induce W).Coloring (Fin 2))
   (iso:∀x∈W,(∀y∈W,x≤y)→∀y∈W,¬H.Adj x y)
   (ax:∀x∈W,1≤cap x)
   (aA:∀x∈W,(∀y∈W,x≤y)→2≤cap x)
   (bm:720000*W.ncard≤P.ncard)
   (aY:P.ncard+3*d+202*q+1≤Y.ncard)
   (c:Partial T G (markedBoundary T A P)) (hc:Set.range c.map⊆Y):
   ∃g:Partial T G P,g.b7 c (bO T A P)∧
     Set.range g.map⊆W∪Y∧g.cd W cap∧
     100* (W\Set.range g.map).ncard≤aB T A P:=by
 classical
 lift P to Finset U using P.toFinite
 lift W to Finset V using W.toFinite
 lift Y to Finset V using Y.toFinite
 simp only [Set.ncard_coe_finset] at aY bm
 obtain ⟨v,_⟩:=card_pos.mp (by omega :0<Y.card)
 let w:=if h:W.Nonempty then W.min' h else v
 have first (h:W.Nonempty):w∈W∧∀z∈W,w≤z:=by
   simp only [w,dif_pos h]
   exact ⟨W.min'_mem h,W.min'_le⟩
 let C:=a6.c6 T A P
 let j:=Function.Embedding.subtype (· ∈ (P:Set U))
 have mem (x: (P:Set U)):x∈C↔j x∈markedBoundary T A (P:Set U):=a6.cH T A P x
 obtain ⟨f,eq,hf⟩:=fK c j C mem v
 have deg (a:V): (univ.filter (H.Adj a)).card≤d:=by
   exact (Set.ncard_coe_finset _▸Set.ncard_le_ncard (t:=H.neighborSet a)
     (fun _ hx=> (mem_filter.mp hx).2)).trans (bs a)
 have bz (a:V) (ha:a∈W): (Y.filter fun b=>¬G.Adj a b).card≤q:=by
   rw [←Set.ncard_coe_finset]
   exact (Set.ncard_le_ncard (t:=H.neighborSet a) fun b hb=>
     (complete a b (ne_of_lt (av a ha b (mem_filter.mp hb).1))).resolve_left (mem_filter.mp hb).2).trans (aX a ha)
 have host:a6.fQ G H W Y d q:=⟨complete,deg,av,bz⟩
 have card:Fintype.card (↑P:Set U)=P.card:=Nat.card_eq_fintype_card.symm.trans (Nat.card_eq_finsetCard P)
 obtain ⟨F,agree,map,range,bB,right⟩:=a6.mP (T.induce (P:Set U)) hT C
   ((a6.gw T A P).trans_le hmarks) _ (a6.gN T A P)
   G H W Y w d q host color (fun h=> (first h).1)
   (fun a h=>let hz:=mem_erase.mp h;lt_of_le_of_ne ((first ⟨_,hz.2⟩).2 _ hz.2) hz.1.symm)
   (fun a h=>iso w (first ⟨_,h⟩).1 (first ⟨_,h⟩).2 a h)
   (by rwa [card]) (by rw [card];omega)
   C Subset.rfl f hf (fun x hx=> (eq x ((mem x).mp hx)).symm▸hc (Set.mem_range_self _))
 let g:Partial T G (↑P:Set U):=⟨F,fun {_ _} h=>map (map_adj_apply.mpr h)⟩
 have ext :g.b7 c (bO T A _):=fun x=>
   let a: (P:Set U):=⟨x.val,bO T A _ x.property⟩
   (agree a ((mem a).mpr x.property)).trans (eq a x.property)
 refine ⟨g,ext,range, ?_, ?_⟩
 · intro out hOut a ha hw
   let x: (P:Set U):=⟨a,ha⟩
   have aq:g.map x∈W:=hOut x▸hw
   have closed (y) (edge:T.Adj a y):y∈P:=by
     refine cf T ha (U:=A) (fun hx=> ?_) edge
     exact (lt_irrefl _) (av _ aq _ ((ext ⟨a,hx⟩).symm▸hc (Set.mem_range_self _)))
   refine ⟨fun {_} e=>closed _ e,
     (a6.eI g.map hOut x closed).trans ((right x aq).trans ?_)⟩
   rw [show out a=g.map x from hOut x]
   split
   next e=>exact e▸aA w (first ⟨_,aq⟩).1 (first ⟨_,aq⟩).2
   next=>exact ax _ aq
 · have id: (↑(W.filter (· ∉Set.range F)):Set V)=(↑W:Set V)\Set.range F:=by ext;simp
   change 100* ((↑W:Set V)\Set.range F).ncard≤_
   rw [←id,Set.ncard_coe_finset]
   omega
theorem mv {n p y d q:ℕ} (hn:2000≤n)
   (hP:100*p≤n) (hY:5*n≤6*y) (hd:50*d≤n) (hq:400*q≤n):
   p+3*d+202*q+1≤y:=by omega
theorem mJ {k n:ℕ} {A:Set U} {X:Set V}
   (W:Fin k→Set V) (L:bn T A n (fun i=> (W i).ncard))
   (hT:T.IsTree) (hn:2000≤n) {d q:ℕ} (hd:50*d≤n) (hq:400*q≤n)
   (complete:∀x y,x≠y→G.Adj x y∨H.Adj x y)
   (aX:∀x,(H.neighborSet x).ncard≤d)
   (av:∀i,∀x∈W i,(H.neighborSet x).ncard≤q)
   (bs:∀i,∀x∈W i,∀y∈X,x<y)
   (color:∀i,(H.induce (W i)).Coloring (Fin 2))
   (iso:∀i,∀x∈W i,(∀y∈W i,x≤y)→∀y∈W i,¬H.Adj x y):
   ei W L G X:=by
 classical
 intro i Y bz hY c hc
 have bm: (T.induce (L.bR i)).IsTree:=
   ⟨L.gap_pieces.connected i,hT.isAcyclic.induce _⟩
 have bB:1000000* ((W i).ncard+1)≤ (L.bR i).ncard:=L.gap_size i
 have aA:720000* (W i).ncard≤ (L.bR i).ncard:=by omega
 have hP:100* (L.bR i).ncard≤n:=by
   have h:=Set.ncard_le_ncard (L.gap_pieces.subset i)
   have h₁:100*L.F₁.ncard≤n:=L.size₁.2
   change (L.bR i).ncard≤L.F₁.ncard at h
   omega
 have ax:=mv hn hP hY hd hq
 have aq (x:V) (hx:x∈W i) (aY:∀y∈W i,x≤y):2≤bU W x:=by
   unfold bU
   rw [if_pos ⟨i,hx,aY⟩]
 exact m5 (cap:=bU W)
   bm (L.gap_pieces.a5 i) complete aX (av i)
   (fun x hx y hy=>bs i x hx y (bz hy)) (color i) (iso i)
   (fun x _=>iA W x) aq aA ax c hc
end Erdos743.j5
namespace Erdos743.fo
open SimpleGraph bG bA
open scoped Classical
variable {C V I:Type*} [Fintype C] [Fintype V] [Fintype I]
variable {T:SimpleGraph C} {U:Set C} {n:ℕ} {m:I→ℕ}
omit [Fintype C] in
theorem iW (L:bn T U n m):U⊆L.aF:=
 fun _ hx=>Or.inl (Or.inl hx)
omit [Fintype V] in
private theorem mn {G:SimpleGraph V} {P:Set C} (aq:U⊆P)
   (hP:P.ncard≤4) (A:Finset V) (hA:A.card=16)
   (av:∀x∈A,∀y∈A,x≠y→G.Adj x y)
   (e:Partial T G U) (he:Set.range e.map⊆ (A:Set V)):
   ∃ (p:Partial T G P) (R:Finset V),p.b7 e aq∧R⊆A∧R.card=3∧
     Set.range p.map⊆ (A:Set V)∧Disjoint (Set.range p.map) (R:Set V):=by
 classical
 let i:=Set.embeddingOfSubset U P aq
 let a:U↪A:=e.map.codRestrict _ (fun x=>he (Set.mem_range_self x))
 have card:Fintype.card P=P.ncard:=Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)
 obtain ⟨j⟩:Nonempty (P↪A):=Function.Embedding.nonempty_of_card_le (by rw [card,Fintype.card_coe];omega)
 obtain ⟨σ,eq⟩:=Equiv.Perm.exists_extending_pair (i.trans j) a (i.trans j).injective a.injective
 let g:=((j.trans σ.toEmbedding).trans (Function.Embedding.subtype _))
 have mem (x:P):g x∈A:=(σ (j x)).property
 let p:Partial T G P:=⟨g,fun {x y} h=>av _ (mem x) _ (mem y)
   (g.injective.ne fun eq=>h.ne (congrArg Subtype.val eq))⟩
 let F:=Finset.univ.map g
 have sub:F⊆A:=fun _ h=> (Finset.mem_map.mp h).elim fun x ⟨_,eq⟩=>eq▸mem x
 have ax:3≤ (A\F).card:=by rw [Finset.card_sdiff_of_subset sub];simp [F,card,hA];omega
 obtain ⟨R,hR,size⟩:=Finset.exists_subset_card_eq ax
 refine ⟨p,R,fun x=>congrArg Subtype.val (eq x),hR.trans Finset.sdiff_subset,size,
   fun _ ⟨x,h⟩=>h▸mem x,Set.disjoint_left.mpr ?_⟩
 rintro _ ⟨x,rfl⟩ hx
 exact (Finset.mem_sdiff.mp (hR hx)).2 (Finset.mem_map_of_mem g (Finset.mem_univ x))
theorem lN (L:bn T U n m) (hT:T.IsTree) (hU:U.ncard≤2)
   (G H:SimpleGraph V) (d:ℕ)
   (bm:∀u v:V,u≠v→G.Adj u v∨H.Adj u v)
   [DecidableEq V]
   (cx:∀v,(bx.bZ H v).card≤d)
   (aq av ax:Finset V) (bz:aq.card=16)
   (cy:aq⊆av) (bB:Disjoint aq ax)
   (bs:∀x∈aq,∀y∈aq,x≠y→G.Adj x y)
   (cR:L.F₁.ncard+7+4*d≤ (av\ax).card)
   (e:Partial T G U) (he:Set.range e.map⊆ (aq:Set V)):
   ∃ (p:Partial T G L.aF) (R:Finset V),
     p.b7 e (iW L)∧R⊆aq∧R.card=3∧
     Set.range p.map⊆ ((av\ (ax∪R):Finset V):Set V)∧
     ∀x:L.aF,x.val∈markedBoundary T U L.F₂→p.map x∈aq:=by
 classical
 let P:=U∪markedBoundary T U L.F₂
 have aY:U⊆P:=Set.subset_union_left
 have cq:P⊆L.aF:=Set.subset_union_left
 have hP:P.ncard≤4:=by
   have h₁:=Set.ncard_union_le U (markedBoundary T U L.F₂)
   have h₂:=L.pieces.a5 1
   change P.ncard≤_ at h₁
   change (markedBoundary T U L.F₂).ncard≤_ at h₂
   omega
 obtain ⟨aT,R,hext,cK,bK,aX,cb⟩:=
   mn aY hP aq bz bs e he
 let X:=av\ (ax∪R)
 have ck (x:P):aT.map x∈X:=by
   have ha:=aX (Set.mem_range_self x)
   exact Finset.mem_sdiff.mpr ⟨cy ha,fun hx=> (Finset.mem_union.mp hx).elim
     (fun h=>Finset.disjoint_left.mp bB ha h)
     (Set.disjoint_left.mp cb (Set.mem_range_self x))⟩
 have hX:L.aF.ncard+4*d≤X.card:=by
   have cT:=L.kD hU
   have cr:X=(av\ax)\R:=by ext x;simp [X,and_assoc]
   rw [cr]
   have hc:=Finset.card_sdiff_add_card_inter (av\ax) R
   have hi:=Finset.card_le_card (Finset.inter_subset_right (s₁:=av\ax) (s₂:=R))
   omega
 obtain ⟨a,_⟩:=Finset.card_pos.mp (by omega :0<R.card)
 have count:=(a6.f0 T P).trans hP
 obtain ⟨p,eq,ay⟩:=lk hT aT cq (↑X:Set V) d 4 (by decide) count bm cx
   (by simpa only [Set.ncard_coe_finset] using hX) a
 have aA (x:L.aF) (h:x.val∈P):p.map x=aT.map ⟨x.val,h⟩:=eq ⟨_,h⟩
 have cL (x:L.aF):p.map x∈X:=by
   by_cases h:x.val∈P
   · exact (aA x h).symm▸ck ⟨_,h⟩
   · exact ay x h
 refine ⟨p,R, ?_,cK,bK, ?_, ?_⟩
 · intro x
   exact (aA _ (aY x.property)).trans (hext x)
 · rintro _ ⟨x,rfl⟩
   exact cL x
 · intro x hx
   rw [aA x (Or.inr hx)]
   exact aX (Set.mem_range_self _)
end Erdos743.fo
namespace Erdos743.b9
open SimpleGraph Set bA bG
open scoped Classical BigOperators
variable {U:Type*} [Fintype U] {T:SimpleGraph U}
variable {n s k:ℕ} {H:SimpleGraph (Fin n)} [DecidableRel H.Adj]
structure Host (H:SimpleGraph (Fin n)) [DecidableRel H.Adj] (s k:ℕ) where
 W:Fin k→Finset (Fin n)
 X:Finset (Fin n)
 Xall:Finset (Fin n)
 assist:Finset (Fin n)
 slots:Finset (Fin n)
 nlarge:2*a3.L≤n
 scale:a3.D*s≤n
 classes:k≤ s
 class_mass: (∑i,(W i).card)≤ s
 disjoint_classes:Pairwise fun i j=>Disjoint (W i) (W j)
 X_subset:X⊆Xall
 assist_subset:assist⊆X
 assist_card:assist.card=16
 slots_subset:slots⊆Xall
 slots_card:slots.card≤20*s
 order:∀i,∀v∈W i,∀x∈Xall,v<x
 degree:∀v,H.degree v≤n/50
 edges:H.edgeFinset.card≤ s*n
 assist_cross:∀i,∀w∈W i,∀a∈assist,¬H.Adj w a
 assist_independent:∀a∈assist,∀b∈assist,¬H.Adj a b
 coloring:∀i,(H.induce (W i:Set (Fin n))).Coloring (Fin 2)
 least_isolated:∀i,∀v∈W i,(∀w∈W i,v≤w)→∀w∈W i,¬H.Adj v w
 early_degree:∀i,∀v∈W i,H.degree v≤2*s
namespace Host
abbrev blocks (h:Host H s k) (i:Fin k):Set (Fin n):=h.W i
abbrev an (h:Host H s k):Set (Fin n):=⋃i,h.blocks i
abbrev aN (h:Host H s k):Finset (Fin n):=h.slots\h.assist
abbrev a5 (h:Host H s k):Finset (Fin n):=cJ.a5 H h.X h.assist h.slots
abbrev dS (h:Host H s k):Set (Fin n):=h.aN∩ (h.X:Set (Fin n))
lemma i8 (h:Host H s k):Disjoint h.an (h.Xall:Set (Fin n)):=by
 apply Set.disjoint_left.mpr
 intro v hv hx
 obtain ⟨i,aq⟩:=Set.mem_iUnion.mp hv
 exact (lt_irrefl v) (h.order i v aq v hx)
lemma lY (h:Host H s k):h.an.ncard≤ s:=by
 let A:=Finset.univ.biUnion h.W
 have he: (A:Set (Fin n))=h.an:=by
   ext v
   simp [A,Host.an,Host.blocks]
 rw [←he,Set.ncard_coe_finset]
 exact Finset.card_biUnion_le.trans h.class_mass
lemma dq (h:Host H s k): (h.a5:Set (Fin n))⊆h.X:=
 fun _ hv=> ((cJ.dz ..).mp hv).1
lemma mb (h:Host H s k):h.dS⊆h.a5:=by
 intro v hv
 obtain ⟨hs,ha⟩:=Finset.mem_sdiff.mp hv.1
 exact (cJ.dz ..).mpr ⟨hv.2,ha,Or.inr hs⟩
end Host
structure Output (h:Host H s k) (T:SimpleGraph U) {A:Set U}
   (e:Partial T Hᶜ A) extends j4 T Hᶜ h.an h.X h.a5 h.dS (bU h.blocks) where
 extends_seed:∀x:A,map x.val=e.map x
def iD (h:Host H s k) (T:SimpleGraph U) (A:Set U):Prop:=
 ∀ (L:bn T A (Fintype.card (Fin n)) (fun i=> (h.blocks i).ncard))
   (aq:Finset (Fin n)),
   aq⊆h.assist→aq.card=3→fN h.blocks L Hᶜ h.X h.assist aq
theorem kU (h:Host H s k) (T:SimpleGraph U) (hT:T.IsTree)
   {A:Set U} (hA:A.ncard≤2) (e:Partial T Hᶜ A)
   (he:range e.map⊆ (h.assist:Set (Fin n)))
   (bs:99*n≤100*Nat.card U)
   (bz: (h.an∪ (h.X:Set (Fin n))).ncard=Nat.card U)
   (cK:∀ [DecidableRel T.Adj],(bE.b3 T).card≤n/a3.L+2)
   (cR:iD h T A):Nonempty (Output h T e):=by
 classical
 let G:=Hᶜ
 let d:=n/50
 let q:=2*s
 have hn:2000≤n:=by have h':=h.nlarge;norm_num [a3.L] at h';omega
 have aq:Fintype.card (Fin n)=n:=Fintype.card_fin n
 have bB:50*d≤n:=by dsimp [d];omega
 have dk:400*q≤n:=by have hs:=h.scale;dsimp [a3.D] at hs;dsimp [q];omega
 have hd (v:Fin n):H.degree v≤d:=h.degree v
 have bK (v:Fin n): (bx.bZ H v).card≤d:=by
   exact (bx.eD H v).trans_le (hd v)
 have bm (v w:Fin n) (aA:v≠w):G.Adj v w∨H.Adj v w:=by
   by_cases ha:H.Adj v w
   · exact Or.inr ha
   · exact Or.inl ⟨aA,ha⟩
 have dc (i:Fin k):Disjoint (h.blocks i) (h.X:Set (Fin n)):=by
   apply Set.disjoint_left.mpr
   intro v hv hx
   exact Set.disjoint_left.mp h.i8 (Set.mem_iUnion.mpr ⟨i,hv⟩) (h.X_subset hx)
 have cT:Pairwise fun i j=>Disjoint (h.blocks i) (h.blocks j):=
   fun i j hij=>Finset.disjoint_coe.mpr (h.disjoint_classes hij)
 have hX:98*n≤100*h.X.card:=by
   have hu:=Set.ncard_union_le h.an (h.X:Set (Fin n))
   have hw:=h.lY
   have hs:=h.scale
   rw [bz,Set.ncard_coe_finset] at hu
   dsimp [a3.D] at hs
   omega
 have cr (v:Fin n) (hv:v∈h.assist) (w:Fin n) (hw:w∈h.assist) (aA:v≠w):
     G.Adj v w:=⟨aA,h.assist_independent v hv w hw⟩
 have ds:100*h.a5.card≤n:=by
   have hb:h.a5.card≤400*s+h.slots.card:=cJ.card_le H _ _ _ (by simpa only [aq] using h.edges)
   have :=h.slots_card
   have hs:=h.scale
   dsimp [a3.D] at hs
   omega
 have aX:Disjoint h.assist h.a5:=(cJ.kZ ..).symm
 obtain ⟨L⟩:=jM T hT A (Fintype.card (Fin n)) s
   (by simpa only [aq] using hn) (by simpa only [aq] using bs) hA
   (fun i=> (h.blocks i).ncard)
   (by simpa only [Host.blocks,Set.ncard_coe_finset] using h.class_mass)
   (by simpa using h.classes) (by simpa only [aq] using a3.lK h.scale)
 have cb:L.F₁.ncard+7+4*d≤ (h.X\h.a5).card:=by
   have hF:100*L.F₁.ncard≤n:=L.size₁.2.trans_eq aq
   have hb:=Finset.card_sdiff_add_card_eq_card (show h.a5⊆h.X from h.dq)
   omega
 obtain ⟨p,av,hp,ax,aY,cq,ck⟩:=
   fo.lN L hT hA G H d bm bK h.assist h.X h.a5
     h.assist_card h.assist_subset aX cr cb e he
 have cx:range p.map⊆ (h.X:Set (Fin n))\ ((h.a5:Set (Fin n))∪ (av:Set (Fin n))):=by
   simpa only [Finset.coe_sdiff,Finset.coe_union] using cq
 have cy: (av:Set (Fin n))⊆ ((h.X:Set (Fin n))\ (h.a5:Set (Fin n)))∩h.assist:=by
   intro v hv
   exact ⟨⟨h.assist_subset (ax hv),fun hm=>Finset.disjoint_left.mp aX (ax hv) hm⟩,
     ax hv⟩
 have cL:100* ((h.a5:Set (Fin n))∪ (av:Set (Fin n))).ncard≤2*n:=by
   have hb:=Set.ncard_union_le (h.a5:Set (Fin n)) (av:Set (Fin n))
   rw [Set.ncard_coe_finset,Set.ncard_coe_finset,aY] at hb
   omega
 have a7:ei h.blocks L G h.X:=
   j5.mJ h.blocks L hT (by simpa only [aq] using hn)
     (by simpa only [aq] using bB) (by simpa only [aq] using dk) bm
     (fun v=>Erdos743.b2 H v▸hd v)
     (fun i v hv=>Erdos743.b2 H v▸h.early_degree i v hv)
     (fun i v hv x hx=>h.order i v hv x (h.X_subset hx)) h.coloring h.least_isolated
 have leaf:770* (bE.b3 T).card≤n:=by
   have hl: (bE.b3 T).card≤n/a3.L+2:=cK
   have dj:=h.nlarge
   dsimp [a3.L] at hl dj
   omega
 obtain ⟨F,hF⟩:=mr (T:=T) (G:=G) h.blocks L hT h.X h.a5 h.dS h.assist av
   p cx ck (by simpa only [aq] using hn) hA
   (by simpa only [aq,Set.ncard_coe_finset] using hX) dc cT bz h.dq
   h.mb cy (by simpa only [aq] using cL) a7 (cR L av ax aY)
   d (by simpa only [aq] using bB) (by simpa only [Erdos743.b2,G,compl_compl] using hd)
   (by simpa only [aq,Nat.card_eq_fintype_card] using bs) (by simpa only [aq] using leaf)
 exact ⟨⟨F,fun x=> (hF ⟨x.val,fo.iW L x.property⟩).trans (hp x)⟩⟩
end Erdos743.b9
section H1Bundle_PairRemainder
namespace Erdos743.aO
open Finset SimpleGraph
open scoped Classical
variable {U V:Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
variable {T:SimpleGraph U}
abbrev a7 (D:ab.a8 T):Finset U:=D.first∪D.second
def cA (D:ab.a8 T):a7 D:=
 ⟨D.firstRoot,mem_union_left _ D.firstRoot.property⟩
def cz (D:ab.a8 T):a7 D:=
 ⟨D.secondRoot,mem_union_right _ D.secondRoot.property⟩
def aT (D:ab.a8 T):Finset (a7 D):={cA D,cz D}
def a0 (D:ab.a8 T) (f:a7 D↪V):Finset V:=univ.map f
def aP (D:ab.a8 T) (f:a7 D↪V):Finset V:=
 (aT D).map f
omit [DecidableEq V] in
theorem d2 (D:ab.a8 T) (f:a7 D↪V) {v:V}:
   v∈a0 D f↔v∈Set.range f:=by simp [a0,Set.mem_range]
omit [DecidableEq V] in
theorem kn (D:ab.a8 T) (f:a7 D↪V):
   aP D f⊆a0 D f:=map_subset_map.mpr (subset_univ _)
omit [DecidableEq V] in
theorem k8 (D:ab.a8 T) (f:a7 D↪V):
   (aP D f).card≤2:=by
 rw [aP,card_map,aT]
 exact (card_insert_le _ _).trans_eq (by simp)
theorem dJ (D:ab.a8 T):
   a7 D∩D.remainder=(aT D).image Subtype.val:=by
 ext x
 simp only [a7,mem_inter,mem_union,aT,mem_image,mem_insert,mem_singleton]
 have aq:x∈D.first∧x∈D.remainder↔x=D.firstRoot.val:=by
   rw [←mem_inter,D.firstInter,mem_singleton]
 have av:x∈D.second∧x∈D.remainder↔x=D.secondRoot.val:=by
   rw [←mem_inter,D.secondInter,mem_singleton]
 constructor
 · rintro ⟨h₁ | h₂,hr⟩
   · exact ⟨cA D,Or.inl rfl,(aq.mp ⟨h₁,hr⟩).symm⟩
   · exact ⟨cz D,Or.inr rfl,(av.mp ⟨h₂,hr⟩).symm⟩
 · rintro ⟨y,rfl | rfl,rfl⟩
   · exact ⟨Or.inl (aq.mpr rfl).1,(aq.mpr rfl).2⟩
   · exact ⟨Or.inr (av.mpr rfl).1,(av.mpr rfl).2⟩
omit [DecidableEq V] in
theorem gE (D:ab.a8 T) (f:a7 D↪V):
   D.remainder.card+ (a0 D f).card=Fintype.card U+ (aP D f).card:=by
 have h:=card_union_add_card_inter (a7 D) D.remainder
 have hu:a7 D∪D.remainder=univ:=by
   rw [a7,union_assoc,D.cover]
 rw [hu,card_univ,dJ D,
   card_image_of_injective _ Subtype.val_injective] at h
 simpa [a0,aP,Nat.add_comm] using h.symm
section Trim
variable (W X E D B K:Finset V) (k:ℕ)
structure cD where
 Xminus:Finset V
 Aminus:Finset V
 bulk_subset:Xminus⊆X
 exact_size: ((W\ (E∪D))∪Xminus).card=k
 no_other_overlap: ((W\ (E∪D))∪Xminus)∩E=K
 reserve_card:Aminus.card=16
 reserve_subset:Aminus⊆B
 reserve_available:Aminus⊆Xminus
 pins_kept:K⊆Aminus
theorem trim (s l:ℕ) (cq: (W∪X).card=s+l)
   (cT:k+E.card=s+K.card) (bs:Disjoint W X)
   (hE:E⊆W∪X) (hD:D⊆W) (cK:Disjoint D E) (dj:D.card≤l)
   (hK:K⊆E) (bm:K⊆B) (bB:K.card≤16)
   (hB:B⊆X) (bz:16≤ (B\E).card) (dk:E.card+16+l≤X.card):
   Nonempty (cD W X E D B K k):=by
 classical
 obtain ⟨A,aA,ax,cx⟩:=exists_subsuperset_card_eq (subset_union_right (s₁:=B\E) (s₂:=K))
   bB (bz.trans (card_le_card subset_union_left))
 let W':=W\ (E∪D)
 let X₀:=(X\E)∪K
 have aq:X₀⊆X:=union_subset sdiff_subset (bm.trans hB)
 have cL:Disjoint D X:=bs.mono_left hD
 have bK:W'∪X₀=((W∪X)\ (E∪D))∪K:=by
   ext v
   have hd:v∈D→v∉X:=fun h=>disjoint_left.mp cL h
   simp only [W',X₀,mem_union,mem_sdiff];tauto
 have ck:Disjoint ((W∪X)\ (E∪D)) K:=by
   refine disjoint_left.mpr fun v hv hk=> ?_
   exact (mem_sdiff.mp hv).2 (mem_union_left _ (hK hk))
 have cR:E∪D⊆W∪X:=union_subset hE (hD.trans subset_union_left)
 have cr:=card_sdiff_add_card_eq_card cR
 have cb: (W'∪X₀).card=k+ (l-D.card):=by
   rw [bK,card_union_of_disjoint ck]
   rw [card_union_of_disjoint cK.symm,cq] at cr
   omega
 have av:Disjoint W' X₀:=bs.mono sdiff_subset aq
 rw [card_union_of_disjoint av] at cb
 have aX:A⊆X₀:=ax.trans (union_subset_union (sdiff_subset_sdiff_left E hB) Subset.rfl)
 have dc:=card_le_card_sdiff_add_card (s:=X) (t:=E)
 have free: (X\E).card≤X₀.card:=card_le_card subset_union_left
 obtain ⟨Y,aY,yX,cy⟩:=exists_subsuperset_card_eq aX (n:=k-W'.card) (by omega) (by omega)
 refine ⟨⟨Y,A,yX.trans aq,?_,?_,cx,ax.trans (union_subset sdiff_subset bm),aY,aA⟩⟩
 · rw [card_union_of_disjoint (av.mono_right yX),cy];omega
 · ext v
   have lo:v∈K→v∈Y:=fun h=>aY (aA h)
   have hi:v∈Y→v∈X\E∪K:=fun h=>yX h
   have incl:v∈K→v∈E:=fun h=>hK h
   simp only [W',mem_inter,mem_union,mem_sdiff] at hi⊢;tauto
end Trim
section fP
variable {n q:ℕ}
private def rank (C:Finset (Fin n)) (v:Fin n):=(C.filter (· <v)).card
private theorem fC (C:Finset (Fin n)) (v:C):
   rank C v=((C.orderIsoOfFin rfl).symm v).val:=by
 obtain ⟨i,rfl⟩:=(C.orderIsoOfFin rfl).surjective v
 rw [OrderIso.symm_apply_apply]
 exact b6.dZ C i
private theorem m6 {C:Finset (Fin n)} {v w:Fin n} (hv:v∈C) (hw:w∈C)
   (h:rank C v=rank C w):v=w:=by
 rw [fC C ⟨v,hv⟩,fC C ⟨w,hw⟩] at h
 exact congrArg Subtype.val ((C.orderIsoOfFin rfl).symm.injective (Fin.ext h))
def a5 (C:Finset (Fin n)) (k:ℕ):=C.filter fun v=>rank C v=k
abbrev fJ (q:ℕ):Fin (q+3):=⟨q,by omega⟩
abbrev fD (q:ℕ):Fin (q+3):=⟨q+1,by omega⟩
abbrev fI (q:ℕ):Fin (q+3):=⟨q+2,by omega⟩
abbrev cls (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):=
 bl.ff W c
theorem bk {W:Finset (Fin n)} {c:Fin n→Fin (q+3)} {j v}:
   v∈cls W c j↔v∈W∧c v=j:=mem_filter
noncomputable def ct (W a1:Finset (Fin n)) (c:Fin n→Fin (q+3)):=
 (W\a1)∪ (cls a1 c (fI q)\a5 (cls a1 c (fI q)) 0)
noncomputable def cv (a1:Finset (Fin n)) (c:Fin n→Fin (q+3)):=
 (cls a1 c (fJ q)\a5 (cls a1 c (fJ q)) 0)∪
   (cls a1 c (fD q)\a5 (cls a1 c (fD q)) 0)
private def aL (odd:Bool) (q j:ℕ):Prop:=
 if odd then q≤j∧j<q+2 else j=q+2
private def aa (odd:Bool) (q j:ℕ):ℕ:=if odd=false∧j<q then 1 else 0
private noncomputable def ai (odd:Bool) (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):=
 W.filter fun v=> ((c v).val<q∨aL odd q (c v).val)∧
   rank (cls W c (c v)) v=aa odd q (c v).val
private noncomputable def cE (odd:Bool) (W:Finset (Fin n)) (c:Fin n→Fin (q+3)) (j:Fin (q+3)):=
 (cls W c j).filter fun v=>¬aL odd q j.val∧
   (j.val<q→ rank (cls W c j) v≠aa odd q j.val)
noncomputable abbrev c7:=ai (n:=n) (q:=q) false
noncomputable abbrev cw:=ai (n:=n) (q:=q) true
noncomputable abbrev mE:=cE (n:=n) (q:=q) false
noncomputable abbrev mR:=cE (n:=n) (q:=q) true
private theorem iV (odd:Bool) (W:Finset (Fin n)) (c:Fin n→Fin (q+3)) (j):
   cE odd W c j⊆cls W c j:=filter_subset ..
abbrev dM:=iV (n:=n) (q:=q) false
abbrev i1:=iV (n:=n) (q:=q) true
theorem eN (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):
   c7 W c⊆W:=filter_subset ..
theorem eQ (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):
   cw W c⊆W:=filter_subset ..
private theorem iH (odd:Bool) (W:Finset (Fin n)) (c:Fin n→Fin (q+3))
   (J:Finset ℕ) (hJ:∀j,j<q∨aL odd q j→j∈J): (ai odd W c).card≤J.card:=by
 refine card_le_card_of_injOn (fun v=> (c v).val) (fun v hv=>hJ _ (mem_filter.mp hv).2.1) ?_
 intro v hv w hw h
 obtain hc:c w=c v:=Fin.ext h.symm
 obtain ⟨ax,_,av⟩:=mem_filter.mp (show v∈ai odd W c from hv)
 obtain ⟨aA,_,aq⟩:=mem_filter.mp (show w∈ai odd W c from hw)
 rw [hc] at aq
 exact m6 (bk.mpr ⟨ax,rfl⟩) (bk.mpr ⟨aA,hc⟩) (av.trans aq.symm)
theorem kC (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):
   (c7 W c).card≤q+1:=
 (iH false W c (range q∪ {q+2}) (by simp [aL,or_comm])).trans
   ((card_union_le ..).trans_eq (by simp))
theorem kO (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):
   (cw W c).card≤q+2:=by
 simpa using iH true W c (range (q+2)) (by simp [aL];omega)
private theorem mN {W:Finset (Fin n)} {c:Fin n→Fin (q+3)} {j v}:
   v∈cls W c j\a5 (cls W c j) 0↔
     v∈W∧ (c v).val=j.val∧rank (cls W c (c v)) v≠0:=by
 simp only [a5,mem_sdiff,mem_filter,bk]
 grind [Fin.ext_iff]
private theorem iG (odd:Bool) (W a1:Finset (Fin n)) (c:Fin n→Fin (q+3)) (v:Fin n):
   v∈ (if odd then cv a1 c else ct W a1 c)↔
     (odd=false∧v∈W∧v∉a1)∨
       (v∈a1∧aL odd q (c v).val∧v∉ai odd a1 c):=by
 cases odd<;>simp only [Bool.false_eq_true,if_false,if_true,false_and,false_or,true_and,
   ct,cv,mem_union,mN,ai,mem_filter,aL,aa,
   fJ,fD,fI,Bool.true_eq_false]
 all_goals (try simp only [mem_sdiff])<;> (try split_ifs)<;>grind only
private theorem gS (odd:Bool) (W a1:Finset (Fin n)) (c:Fin n→Fin (q+3)):
   Disjoint (ai odd a1 c) (if odd then cv a1 c else ct W a1 c):=by
 refine disjoint_left.mpr fun v hd hc=> ?_
 rcases (iG odd W a1 c v).mp hc with h | h
 · exact h.2.2 ((mem_filter.mp hd).1)
 · exact h.2.2 hd
abbrev jR:=gS (n:=n) (q:=q) false
abbrev gC (W:Finset (Fin n)) (c:Fin n→Fin (q+3)):=
 gS true W W c
private theorem mI (odd:Bool) (W:Finset (Fin n)) (c:Fin n→Fin (q+3)) (v:Fin n):
   v∈univ.biUnion (cE odd W c)↔v∈W∧¬aL odd q (c v).val∧v∉ai odd W c:=by
 simp only [cE,ai,mem_biUnion,mem_univ,true_and,mem_filter,bk]
 grind only
private theorem ip (odd:Bool) (W a1 E:Finset (Fin n)) (c:Fin n→Fin (q+3))
   (hs:a1⊆W)
   (he:E∩ (if odd then a1 else W)=(if odd then cv a1 c else ct W a1 c)):
   univ.biUnion (cE odd a1 c)=(if odd then a1 else W)\ (E∪ai odd a1 c):=by
 ext v
 have h:=(iG odd W a1 c v).symm.trans ((Finset.ext_iff.mp he v).symm)
 have hw:=@hs v
 rw [mI]
 cases odd<;>simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
   mem_inter,mem_sdiff,mem_union] at h⊢<;>grind only
abbrev kp:=ip (n:=n) (q:=q) false
abbrev kG (W E:Finset (Fin n)) (c:Fin n→Fin (q+3)):=
 ip true W W E c Subset.rfl
theorem gA {W a1:Finset (Fin n)} {c:Fin n→Fin (q+3)}
   (aq:a1⊆W):ct W a1 c⊆W\c7 a1 c:=
 subset_sdiff.mpr ⟨union_subset sdiff_subset
   (sdiff_subset.trans fun _ hv=>aq (bk.mp hv).1),
   (jR W a1 c).symm⟩
theorem gH {a1:Finset (Fin n)} {c:Fin n→Fin (q+3)}:
   cv a1 c⊆a1\cw a1 c:=
 subset_sdiff.mpr ⟨union_subset (sdiff_subset.trans fun _ hv=> (bk.mp hv).1)
   (sdiff_subset.trans fun _ hv=> (bk.mp hv).1),(gC a1 c).symm⟩
theorem ep {s:ℕ} (bs:20*s≤n) (i:Fin s)
   (D:ab.a8 T) (f:a7 D↪Fin n)
   {W X covered ai:Finset (Fin n)} (l:ℕ)
   (aA:Disjoint W X) (bm: (W∪X).card=Fintype.card U+l)
   (aq:a0 D f⊆covered∪X) (aX:covered⊆a0 D f)
   (allowed:covered⊆W\ai) (ax:ai⊆W) (bz:ai.card≤l)
   (hA:aE.slots n s i⊆X) (hK:aP D f⊆aE.slots n s i)
   (used: (aE.slots n s i∩a0 D f).card≤4)
   (aY: (a0 D f).card+16+l≤X.card):
   Nonempty (cD W X (a0 D f) ai (aE.slots n s i) (aP D f) D.remainder.card)∧
   a0 D f∩W=covered:=by
 have av:=allowed.trans sdiff_subset
 have hE:a0 D f∩W=covered:=by
   apply Subset.antisymm
   · intro v hv
     obtain ⟨he,hw⟩:=mem_inter.mp hv
     exact (mem_union.mp (aq he)).resolve_right (disjoint_left.mp aA hw)
   · intro v hv
     exact mem_inter.mpr ⟨aX hv,av hv⟩
 have hd:Disjoint ai (a0 D f):=
   disjoint_left.mpr fun v hv he=> (mem_sdiff.mp (allowed (hE▸mem_inter.mpr ⟨he,ax hv⟩))).2 hv
 have count:=card_sdiff_add_card_inter (aE.slots n s i) (a0 D f)
 rw [aE.slots_card bs] at count
 exact ⟨trim _ _ _ _ _ _ _ _ l bm (gE D f) aA
   (aq.trans (union_subset_union av Subset.rfl)) ax hd bz
   (kn D f) hK ((k8 D f).trans (by decide)) hA (by omega) aY,hE⟩
end fP
section fT
def b5 (D:ab.a8 T):D.first↪a7 D:=
 ⟨fun x=> ⟨x.val,mem_union_left _ x.property⟩,
   fun _ _ h=>Subtype.ext (congrArg (fun x:a7 D=>x.val) h)⟩
def ba (D:ab.a8 T):D.second↪a7 D:=
 ⟨fun x=> ⟨x.val,mem_union_right _ x.property⟩,
   fun _ _ h=>Subtype.ext (congrArg (fun x:a7 D=>x.val) h)⟩
def al (D:ab.a8 T) (f:a7 D↪V):SimpleGraph V:=
 (T.induce (D.first:Set U)).map ((b5 D).trans f)⊔
   (T.induce (D.second:Set U)).map ((ba D).trans f)
omit [DecidableEq V] in
theorem cj (D:ab.a8 T) (f:a7 D↪V)
   {x y:V} (h: (al D f).Adj x y):x∈a0 D f∧y∈a0 D f:=by
 rcases (sup_adj _ _ _ _).mp h with h₁ | h₂
 · obtain ⟨u,v,_,rfl,rfl⟩:=(map_adj _ _ _ _).mp h₁
   exact ⟨(d2 D f).mpr ⟨b5 D u,rfl⟩,
     (d2 D f).mpr ⟨b5 D v,rfl⟩⟩
 · obtain ⟨u,v,_,rfl,rfl⟩:=(map_adj _ _ _ _).mp h₂
   exact ⟨(d2 D f).mpr ⟨ba D u,rfl⟩,
     (d2 D f).mpr ⟨ba D v,rfl⟩⟩
omit [DecidableEq V] in
theorem jw (D:ab.a8 T) (f:a7 D↪V)
   {x y:V} (hx:x∈aP D f) (hy:y∈aP D f):
   ¬ (al D f).Adj x y:=by
 have aq {u:a7 D} (hu:f u∈aP D f):u.val∈D.remainder:=by
   have hm:u∈aT D:=(mem_map' f).mp hu
   have hi:u.val∈a7 D∩D.remainder:=
     dJ D▸mem_image_of_mem Subtype.val hm
   exact (mem_inter.mp hi).2
 intro h
 rcases (sup_adj _ _ _ _).mp h with h₁ | h₂
 · obtain ⟨u,v,av,rfl,rfl⟩:=(map_adj _ _ _ _).mp h₁
   have hu:u.val∈D.first∩D.remainder:=mem_inter.mpr ⟨u.property,aq hx⟩
   have hv:v.val∈D.first∩D.remainder:=mem_inter.mpr ⟨v.property,aq hy⟩
   rw [D.firstInter] at hu hv
   exact av.ne (Subtype.ext ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
 · obtain ⟨u,v,av,rfl,rfl⟩:=(map_adj _ _ _ _).mp h₂
   have hu:u.val∈D.second∩D.remainder:=mem_inter.mpr ⟨u.property,aq hx⟩
   have hv:v.val∈D.second∩D.remainder:=mem_inter.mpr ⟨v.property,aq hy⟩
   rw [D.secondInter] at hu hv
   exact av.ne (Subtype.ext ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
def bc (H:SimpleGraph V) (W A:Finset V):Prop:=
 ∀a∈A,∀x,x∈W∨x∈A→¬H.Adj a x
omit [DecidableEq V] in
theorem bc.mono {H:SimpleGraph V} {W A W' A':Finset V}
   (h:bc H W A) (hw:W'⊆W) (ha:A'⊆A):bc H W' A':=
 fun _ aq x hx=>h _ (ha aq) x (hx.imp (fun av=>hw av) (fun aq=>ha aq))
omit [DecidableEq V] in
theorem bc.sup {G H:SimpleGraph V} {W A:Finset V}
   (hG:bc G W A) (hH:bc H W A):bc (G⊔H) W A:=
 fun a ha x hx h=> ((sup_adj _ _ _ _).mp h).elim (hG a ha x hx) (hH a ha x hx)
theorem lx (D:ab.a8 T) (f:a7 D↪V)
   {W X ai B:Finset V}
   (p:cD W X (a0 D f) ai B (aP D f) D.remainder.card):
   bc (al D f) (W\ (a0 D f∪ai)) p.Aminus:=by
 intro a ha x hx e
 have aq:=cj D f e
 have av {x:V} (ax:x∈p.Aminus) (aA:x∈a0 D f):x∈aP D f:=by
   rw [←p.no_other_overlap]
   exact mem_inter.mpr ⟨mem_union_right _ (p.reserve_available ax),aA⟩
 rcases hx with hx | hx
 · exact (mem_sdiff.mp hx).2 (mem_union_left _ aq.2)
 · exact jw D f (av ha aq.1) (av hx aq.2) e
theorem iN (D:ab.a8 T) (f:a7 D↪V)
   {W X ai B R:Finset V} (p:cD W X (a0 D f) ai B (aP D f) D.remainder.card)
   {H other:SimpleGraph V} (assist:p.Aminus⊆R)
   (aq:bc H (W\ (a0 D f∪ai)) R)
   (extra:bc other (W\ (a0 D f∪ai)) R):
   bc ((H⊔al D f)⊔other) (W\ (a0 D f∪ai)) p.Aminus:=
 ((aq.mono Subset.rfl assist).sup (lx D f p)).sup (extra.mono Subset.rfl assist)
omit [DecidableEq V] in
theorem hQ (D:ab.a8 T) (f:a7 D↪V):
   al D f≤ (T.induce (a7 D:Set U)).map f:=by
 intro u v h
 rcases (sup_adj _ _ _ _).mp h with h | h
 · obtain ⟨x,y,e,rfl,rfl⟩:=(map_adj _ _ _ _).mp h
   exact (map_adj _ _ _ _).mpr ⟨b5 D x,b5 D y,e,rfl,rfl⟩
 · obtain ⟨x,y,e,rfl,rfl⟩:=(map_adj _ _ _ _).mp h
   exact (map_adj _ _ _ _).mpr ⟨ba D x,ba D y,e,rfl,rfl⟩
omit [DecidableEq V] in
theorem k9 (D:ab.a8 T) (f:a7 D↪V)
   (hT:T.IsTree): (al D f).Colorable 2:=by
 have hc: (T.induce (a7 D:Set U)).Colorable 2:=
   hT.colorable_two.of_hom ⟨Subtype.val,fun h=>h⟩
 exact (hc.map f).of_hom (Hom.ofLE (hQ D f))
section ClassEdges
variable {n q:ℕ}
private theorem lL {C:Finset (Fin n)} {v:Fin n} {k:ℕ}
   (hv:v∈C) (hk:k≤rank C v):∃w∈C,w≤v∧rank C w=k:=by
 let i:=(C.orderIsoOfFin rfl).symm ⟨v,hv⟩
 have hi:k≤ i.val:=hk.trans_eq (fC C ⟨v,hv⟩)
 let a:Fin C.card:=⟨k,hi.trans_lt i.isLt⟩
 have ha:C.orderEmbOfFin rfl i=v:=congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨v,hv⟩)
 exact ⟨_,orderEmbOfFin_mem ..,ha▸ (C.orderEmbOfFin rfl).monotone (show a≤ i from hi),
   b6.dZ C a⟩
private theorem iT (odd:Bool) (W:Finset (Fin n)) (c:Fin n→Fin (q+3))
   (j:Fin (q+3)) {v:Fin n} (hv:v∈cE odd W c j)
   (aA:∀w∈cE odd W c j,v≤w):v∈ai (!odd) W c:=by
 obtain ⟨hC,aq,ax⟩:=mem_filter.mp hv
 have hj:=j.isLt
 let a:=aa (!odd) q j.val
 have aX:a≤rank (cls W c j) v:=by
   cases odd<;>simp [a,aa] at ax⊢
   split_ifs <;>omega
 obtain ⟨w,av,hw,hr⟩:=lL hC aX
 have keep:j.val<q→ rank (cls W c j) w≠aa odd q j.val:=by
   rw [hr]
   cases odd<;>simp [a,aa]
 obtain rfl:=le_antisymm (aA w (mem_filter.mpr ⟨av,aq,keep⟩)) hw
 obtain ⟨hW,hc⟩:=bk.mp av
 refine mem_filter.mpr ⟨hW, ?_⟩
 rw [hc]
 exact ⟨by cases odd<;>simp [aL] at aq⊢<;>omega,hr⟩
abbrev gf:=iT (n:=n) (q:=q) false
abbrev gh:=iT (n:=n) (q:=q) true
structure iY (G:SimpleGraph (Fin n)) (C:Finset (Fin n)):Prop where
 colorable: (G.induce (C:Set (Fin n))).Colorable 2
 first_isolated:∀v∈C,(∀w∈C,v≤w)→∀w∈C,¬G.Adj v w
private theorem kL {G H:SimpleGraph (Fin n)} {C:Finset (Fin n)}
   (hc:H.Colorable 2) (aq:∀v∈C,∀w∈C,G.Adj v w→H.Adj v w):
   (G.induce (C:Set (Fin n))).Colorable 2:=by
 obtain ⟨g⟩:=hc
 exact ⟨⟨fun v=>g v.val,fun {v w} h=>g.valid (aq _ v.property _ w.property h)⟩⟩
theorem iq (D:ab.a8 T) (f:a7 D↪Fin n)
   (H B:SimpleGraph (Fin n)) {a1 part ai av used:Finset (Fin n)}
   (c:Fin n→Fin (q+3)) {C:Fin (q+3)→Finset (Fin n)}
   (aX:∀v∈a1,∀w∈a1,H.Adj v w→c v≠c w)
   (ax:∀j,C j⊆cls a1 c j)
   (aG:univ.biUnion C=part\ (a0 D f∪ai))
   (aA:B.Colorable 2) (support:∀⦃v w⦄,B.Adj v w→v∈used)
   (avoid:Disjoint av used)
   (first:∀j v,v∈C j→ (∀w∈C j,v≤w)→v∈av):
   ∀j,iY ((H⊔al D f)⊔B) (C j):=by
 intro j
 have aq {v w:Fin n} (hv:v∈C j) (hw:w∈C j)
     (h: ((H⊔al D f)⊔B).Adj v w):B.Adj v w:=by
   rw [sup_adj,sup_adj] at h
   rcases h with (h | h) | h
   · exact (bl.jG H a1 c aX j v (ax j hv) w (ax j hw) h).elim
   · have hm:=mem_sdiff.mp (aG▸mem_biUnion.mpr ⟨j,mem_univ _,hv⟩)
     exact (hm.2 (mem_union_left _ (cj D f h).1)).elim
   · exact h
 refine ⟨kL aA (fun _ hv _ hw=>aq hv hw), ?_⟩
 intro v hv aY w hw h
 exact Finset.disjoint_left.mp avoid (first j v hv aY) (support (aq hv hw h))
end ClassEdges
end fT
section cB
open aE
variable {n r q:ℕ}
end cB
end Erdos743.aO
end H1Bundle_PairRemainder
namespace Erdos743.bI
open SimpleGraph ab aV.aU
open scoped Classical
variable {k n:ℕ} {T:SimpleGraph (Fin k)}
def f2 (D:a8 T):D.remainder:=
 ⟨D.firstRoot.val,(Finset.mem_inter.mp (D.firstInter▸Finset.mem_singleton_self _)).2⟩
def eX (D:a8 T):D.remainder:=
 ⟨D.secondRoot.val,(Finset.mem_inter.mp (D.secondInter▸Finset.mem_singleton_self _)).2⟩
structure ak (D:a8 T) where
 embed:Fin k↪Fin n
variable {D:a8 T} (p:ak (n:=n) D)
def ak.first:=(Function.Embedding.subtype (· ∈D.first)).trans p.embed
def ak.second:=(Function.Embedding.subtype (· ∈D.second)).trans p.embed
def ak.remainder:=(Function.Embedding.subtype (· ∈D.remainder)).trans p.embed
theorem ak.mB (a:D.first) (b:D.second) (he:p.first a=p.second b):a.val=b.val:=p.embed.injective he
theorem ak.mg (a:D.first) (r:D.remainder) (he:p.first a=p.remainder r):a.val=r.val:=p.embed.injective he
open aO in
theorem join (f:a7 D↪Fin n) (r:D.remainder↪Fin n)
   (h₁:f (cA D)=r (f2 D)) (h₂:f (cz D)=r (eX D))
   (av:Set.range f∩Set.range r⊆ {f (cA D),f (cz D)}):
   ∃p:ak (n:=n) D,p.remainder=r∧p.first=(b5 D).trans f∧p.second=(ba D).trans f:=by
 have cover (x:Fin k):x∈a7 D∨x∈D.remainder:=by
   apply Finset.mem_union.mp
   rw [a7,Finset.union_assoc,D.cover];exact Finset.mem_univ _
 apply Exists.elim (gl (a7 D) D.remainder cover f r ?_ ?_)
 · rintro g ⟨hg,hr⟩
   refine ⟨⟨g⟩,DFunLike.ext _ _ (fun x=>hr x.val x.property), ?_, ?_⟩
   · exact DFunLike.ext _ _ fun x=>hg x.val (b5 D x).property
   · exact DFunLike.ext _ _ fun x=>hg x.val (ba D x).property
 · intro a b eq
   have hi:a.val∈ (aT D).image Subtype.val:=by
     rw [←dJ];exact Finset.mem_inter.mpr ⟨a.property,eq▸b.property⟩
   obtain ⟨aq,hp,he⟩:=Finset.mem_image.mp hi
   have eq':aq=a:=Subtype.ext he
   subst a
   rcases (show aq=cA D∨aq=cz D by simpa [aT] using hp) with rfl | rfl
   · exact h₁.trans (congrArg r (Subtype.ext eq))
   · exact h₂.trans (congrArg r (Subtype.ext eq))
 · intro a b eq
   rcases (Set.mem_insert_iff.mp (av ⟨⟨a,rfl⟩,⟨b,eq.symm⟩⟩)) with h | h
   · exact (congrArg Subtype.val (f.injective h)).trans (congrArg Subtype.val (r.injective (h₁.symm.trans (h.symm.trans eq))))
   · exact (congrArg Subtype.val (f.injective h)).trans (congrArg Subtype.val (r.injective (h₂.symm.trans (h.symm.trans eq))))
noncomputable def ak.glued:cM (n:=n) k T:=
 ⟨Finset.univ.image p.embed,p.embed,T.map p.embed,rfl,rfl⟩
@[simp] theorem ak.nf (a:D.first):p.glued.embed a.val=p.first a:=rfl
@[simp] theorem ak.nd (b:D.second):p.glued.embed b.val=p.second b:=rfl
@[simp] theorem ak.n8 (r:D.remainder):p.glued.embed r.val=p.remainder r:=rfl
def ak.bd:SimpleGraph (Fin n):=(T.induce (D.first:Set _)).map p.first
def ak.bX:SimpleGraph (Fin n):=(T.induce (D.second:Set _)).map p.second
def ak.bH:SimpleGraph (Fin n):=(T.induce (D.remainder:Set _)).map p.remainder
theorem ak.bF:p.glued.mapped=p.bd⊔p.bX⊔p.bH:=by
 rw [p.glued.bF]
 ext u v
 simp only [ak.bd,ak.bX,ak.bH,sup_adj,map_adj]
 constructor
 · rintro ⟨a,b,e,rfl,rfl⟩
   rcases D.edgeCover e with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
   · exact Or.inl (Or.inl ⟨⟨a,ha⟩,⟨b,hb⟩,e,rfl,rfl⟩)
   · exact Or.inl (Or.inr ⟨⟨a,ha⟩,⟨b,hb⟩,e,rfl,rfl⟩)
   · exact Or.inr ⟨⟨a,ha⟩,⟨b,hb⟩,e,rfl,rfl⟩
 · rintro ((⟨a,b,e,rfl,rfl⟩ | ⟨a,b,e,rfl,rfl⟩) | ⟨a,b,e,rfl,rfl⟩)<;>
     exact ⟨a.val,b.val,e,rfl,rfl⟩
theorem ak.dR (f:aO.a7 D↪Fin n)
   (h₁:p.first=(aO.b5 D).trans f)
   (h₂:p.second=(aO.ba D).trans f):
   p.glued.mapped=aO.al D f⊔p.bH:=by
 simp only [p.bF,aO.al,ak.bd,ak.bX,h₁,h₂]
theorem ak.image_eq: (p.glued.image:Set (Fin n))=
   Set.range p.first∪Set.range p.second∪Set.range p.remainder:=by
 have part (S:Finset (Fin k)):
     Set.range ((Function.Embedding.subtype (· ∈S)).trans p.embed)=p.embed '' (S:Set _):=by
   rw [Function.Embedding.coe_trans,Set.range_comp]
   change p.embed '' Set.range (Subtype.val:S→Fin k)=_
   apply congrArg (Set.image p.embed)
   ext x
   exact ⟨fun ⟨u,h⟩=>h▸u.property,fun hx=> ⟨⟨x,hx⟩,rfl⟩⟩
 simp only [ak.first,ak.second,ak.remainder,part,←Set.image_union,
   ←Finset.coe_union,Finset.union_assoc,D.cover,Finset.coe_univ,Set.image_univ]
 ext x
 simp [ak.glued,Set.mem_range]
end Erdos743.bI
namespace Erdos743.b8
open Finset SimpleGraph bl bu aO
open aV.aU (a9 c3 gY cp)
open scoped Classical BigOperators
variable {n s q d:ℕ}
structure fU (H:SimpleGraph (Fin n)) (X a1:Finset (Fin n)) (q s:ℕ):Prop where
 cross:∀v,ah H X v≤n/100+2*(q+1)
 edges:H.edgeFinset.card≤ (q+1)*n+4*s
 right :∀v∈a1,a9 H v≤q+2
structure ji (H:SimpleGraph (Fin n)) (s:ℕ) (aq:Finset (Fin n)):Prop where
 degree:∀v,H.degree v≤n/50
 edges:H.edgeFinset.card≤ s*n
 an:∀v∈aq,H.degree v≤2*s
private theorem kT (H:SimpleGraph (Fin n)) (W X:Finset (Fin n))
   (ax:W∪X=univ) (hW:W.card≤ s) (av:a3.D*s≤n)
   (hn:2*a3.L≤n) (hd:d≤n/a3.L+2)
   (aq:∀v,ah H X v≤n/100+2*s+3*d):
   ∀v,H.degree v≤n/50:=by
 intro v
 have hb:=eK H W X ax v
 have hC:=aq v
 have hdiv: (n/a3.L)*a3.L≤n:=Nat.div_mul_le_self _ _
 dsimp [a3.D] at av
 dsimp [a3.L] at hn hd hdiv
 omega
private theorem kB (H:SimpleGraph (Fin n)) (W X aq:Finset (Fin n))
   (aX:W∪X=univ) (hW:W.card≤ s) (hw:aq⊆W)
   (ax:∀w∈W,∀x∈X,w<x)
   (aA:∀w∈aq,a9 H w≤ s):
   ∀w∈aq,H.degree w≤2*s:=by
 intro w av
 have hc:=eK H W X aX w
 have hR:=(i7 H X w (ax w (hw av))).trans (aA w av)
 omega
private theorem cX {V:Type*} [Finite V] (G H:SimpleGraph V):
   (G⊔H).edgeSet.ncard≤G.edgeSet.ncard+H.edgeSet.ncard:=by
 rw [edgeSet_sup]
 exact Set.ncard_union_le _ _
theorem jH {I V:Type*} [Fintype V]
   (P:Finset I) (F:I→SimpleGraph V) (m:ℕ)
   (hF:∀i∈P,(F i).edgeFinset.card≤ m):
   (P.sup F).edgeFinset.card≤P.card*m:=by
 classical
 simp only [br] at hF⊢
 induction P using Finset.induction_on with
 | empty=>simp
 | insert i P hi ih=>
   rw [sup_insert,card_insert_of_notMem hi,Nat.add_mul]
   have h₁:=hF i (mem_insert_self _ _)
   have h₂:=ih (fun j hj=>hF j (mem_insert_of_mem hj))
   exact (cX (F i) (P.sup F)).trans (by omega)
theorem jC {V:Type*} [Fintype V] (G:SimpleGraph V)
   (hG:G.IsAcyclic) (B:Finset V) (hB:G.support⊆ (B:Set V)):
   G.edgeFinset.card≤B.card:=by
 classical
 let i:Fintype (↥(B:Set V)):=inferInstanceAs (Fintype (↥B))
 have h:=@k4 (↥(B:Set V)) i (G.induce (B:Set V)) (hG.induce _)
 have hs:=card_edgeFinset_induce_of_support_subset hB
 simp only [br] at h hs⊢
 rw [←hs]
 exact h.trans (Fintype.card_coe B).le
section Source
variable {U:Type*} [Fintype U] [DecidableEq U]
variable {T:SimpleGraph U}
theorem iv (D:ab.a8 T) (f:a7 D↪Fin n):
   (al D f).edgeFinset.card≤D.first.card+D.second.card:=by
 have h₁:=dd _ D.firstTree ((b5 D).trans f) _
   (Fintype.card_coe D.first).le
 have h₂:=dd _ D.secondTree ((ba D).trans f) _
   (Fintype.card_coe D.second).le
 simp only [br] at h₁ h₂⊢
 exact (cX _ _).trans (Nat.add_le_add h₁ h₂)
omit [DecidableEq U] in
private theorem kF (C:Finset U) (u:C):
   (T.induce (C:Set U)).degree u≤T.degree u.val:=by
 let e:C↪U:=Function.Embedding.subtype _
 have h:=h9 (T.induce (C:Set U)) e u
 simp only [b2] at h⊢
 rw [←h]
 exact Set.ncard_le_ncard (neighborSet_mono (T.spanningCoe_induce_le (C:Set U)) u.val)
theorem iu (D:ab.a8 T) (f:a7 D↪Fin n)
   (aq:∀u,T.degree u≤d):∀v,(al D f).degree v≤d:=by
 have av:=hQ D f
 intro v
 have h:=dN (T.induce (a7 D:Set U)) f d
   (fun u=> (kF (T:=T) (a7 D) u).trans (aq u.val)) v
 simp only [b2] at h⊢
 exact (Set.ncard_le_ncard (neighborSet_mono av v)).trans h
theorem kI [DecidableRel T.Adj] (D:ab.a8 T)
   (f:a7 D↪Fin n) (hT:T.IsTree) (hL: (bE.b3 T).card≤d)
   (hs:0<s) (ax:a3.D*s≤n) (hn:2*a3.L≤n)
   (aX:n≤Fintype.card U+2*s) (aA:Fintype.card U≤n)
   (h₁:D.first.card≤4*s+2) (h₂:D.second.card≤4*s):
   99*n≤100*Nat.card D.remainder∧Nat.card D.remainder≤n∧
   ∀ [DecidableRel (T.induce (D.remainder:Set U)).Adj],
     (bE.b3 (T.induce (D.remainder:Set U))).card≤d:=by
 have aY: (a0 D f).card≤D.first.card+D.second.card:=by
   simpa [a0] using (card_union_le D.first D.second)
 have bm:=gE D f
 have aq:=a3.mD ax aX h₁ h₂
   (show Fintype.card U≤D.remainder.card+D.first.card+D.second.card by omega) hs
 have av:D.remainder.card≤Fintype.card U:=by simpa using card_le_card (subset_univ D.remainder)
 simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
 refine ⟨aq,av.trans aA, ?_⟩
 intro inst
 exact (bu.l4 hT (D.remainder:Set U) D.cN).trans hL
theorem iz {D:ab.a8 T} (size:D.dG (2*s) (2*s)):
   D.first.card≤4*s∧D.second.card≤4*s:=by
 have :=size.first.2
 have :=size.second.2
 omega
theorem lE {U:Type*} [Fintype U] (G:SimpleGraph U)
   (hT:G.IsTree) (aq:1<Fintype.card U)
   (hL: (bE.b3 G).card≤d):∀u,G.degree u≤d:=by
 let :Nontrivial U:=Fintype.one_lt_card_iff_nontrivial.mp aq
 exact fun u=> (gb G hT u).trans hL
end Source
theorem kh {r:ℕ} (S:Finset (Fin r)) (hr:r=2*s)
   (i:Fin (univ\S).card):
   n≤aH.kind n S i+2*s∧aH.kind n S i≤n:=by
 have h:=(b6.aQ S i).isLt
 dsimp [aH.kind]
 omega
theorem kd {r:ℕ} (S:Finset (Fin r)) (i:Fin (univ\S).card):
   aE.aN n S i⊆aE.ar n 0 S.card:=by
 intro v hv
 exact aE.a4.mpr ⟨Nat.zero_le _,(aE.a4.mp hv).2⟩
private theorem m9 (A B C:SimpleGraph (Fin n)) (v:Fin n):
   a9 ((A⊔B)⊔C) v≤a9 A v+a9 B v+a9 C v:=
 (c3 _ _ _).trans (Nat.add_le_add_right (c3 _ _ _) _)
private theorem lX (A B C:SimpleGraph (Fin n)) (X:Finset (Fin n)) (v:Fin n):
   ah ((A⊔B)⊔C) X v≤ah A X v+B.degree v+C.degree v:=
 (dh _ _ _ _).trans
   (Nat.add_le_add ((dh _ _ _ _).trans
     (Nat.add_le_add_left (ch _ _ _) _)) (ch _ _ _))
section Pair
variable {U V:Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {T:SimpleGraph U} {T':SimpleGraph V}
set_option maxHeartbeats 1000000 in
theorem gI (D:ab.a8 T) (f:a7 D↪Fin n)
   (W X covered:Finset (Fin n)) (ax:Disjoint W X)
   (aq:a0 D f⊆covered∪X)
   (av:∀v∈covered,a9 (al D f) v≤1):
   ∀v∈W,a9 (al D f) v≤1:=by
 intro v hv
 by_cases he:v∈a0 D f
 · have aA:v∉X:=(Finset.disjoint_left.mp ax) hv
   exact av v ((mem_union.mp (aq he)).resolve_right aA)
 · have h0:a9 (al D f) v=0:=
     cp (G:=al D f) fun _ h=>he (cj D f h).1
   omega
theorem iw (D:ab.a8 T) (f:a7 D↪Fin n)
   {v:Fin n} (hv:v∉a0 D f):a9 (al D f) v=0:=
 cp fun _ h=>hv (cj D f h).1
theorem lD (H:SimpleGraph (Fin n)) (D:ab.a8 T)
   (f:a7 D↪Fin n)
   (aq: (T.induce (D.first:Set U)).map ((b5 D).trans f)≤H):
   (H⊔al D f).edgeSet.ncard≤H.edgeSet.ncard+D.second.card:=by
 let B:=(T.induce (D.second:Set U)).map ((ba D).trans f)
 change (H⊔ (_⊔B)).edgeSet.ncard≤_
 rw [←sup_assoc,sup_eq_left.mpr aq]
 have hB:=dd _ D.secondTree ((ba D).trans f) _
   (Fintype.card_coe D.second).le
 simp only [br] at hB
 exact (cX H B).trans (Nat.add_le_add_left hB _)
theorem mi (H:SimpleGraph (Fin n)) (D:ab.a8 T)
   (f:a7 D↪Fin n):
   (H⊔al D f).edgeSet.ncard≤H.edgeSet.ncard+ (D.first.card+D.second.card):=
 (cX _ _).trans
   (Nat.add_le_add_left (br (al D f)▸iv D f) _)
theorem i2 (H B:SimpleGraph (Fin n)) {W X a1 Q part ai:Finset (Fin n)}
   (D:ab.a8 T) (f:a7 D↪Fin n)
   (full:W∪X=univ) (mass:W.card≤ s) (next:a1⊆W)
   (before:∀w∈W,∀x∈X,w<x)
   (bm:a3.D*s≤n) (hn:2*a3.L≤n) (hd:d≤n/a3.L+2)
   (aY:q+3≤ s) (av:fU H X a1 q s)
   (aG:Q=part\ (a0 D f∪ai)) (aq:Q⊆a1)
   (hD:∀u,T.degree u≤d) (hB:∀v,B.degree v≤d)
   (aX:∀v∈a1\ai,a9 B v≤1)
   {ax aA:ℕ}
   (bs: (H⊔al D f).edgeSet.ncard≤H.edgeSet.ncard+ax)
   (bz:B.edgeSet.ncard≤aA) (bB:4*s+ax+aA≤2*n):
   ji ((H⊔al D f)⊔B) s Q:=by
 refine ⟨kT _ W X full mass bm hn hd ?_, ?_,
   kB _ W X Q full mass (aq.trans next) before ?_⟩
 · intro v
   have h:=lX H (al D f) B X v
   have ha:=iu D f hD v
   have hb:=hB v
   have hh:=av.cross v
   omega
 · have h:=cX (H⊔al D f) B
   have hh:=av.edges
   simp only [br] at hh⊢
   calc
     _≤ (q+1)*n+2*n:=by omega
     _=(q+3)*n:=by ring
     _≤ s*n:=Nat.mul_le_mul_right _ aY
 · intro v hv
   have hm:=(mem_sdiff.mp (aG▸hv)).2
   have ha:=iw D f (fun he=>hm (mem_union_left _ he))
   have hb:=aX v (mem_sdiff.mpr ⟨aq hv,fun hd=>hm (mem_union_right _ hd)⟩)
   have hh:=av.right v (aq hv)
   have h:=m9 H (al D f) B v
   omega
end Pair
section Prefix
open bw aE aH
theorem gn {r h:ℕ} {S:Finset (Fin r)}
   {hp: (univ\S).card=2*h+1} {U:aR}
   (aq:Initial n S hp U) (hs:S.card=(univ\S).card) (hn:S.card≤n)
   (i:Fin h):
   (aq.split i).first.card≤2*S.card+2∧ (aq.split i).second.card≤4*S.card:=by
 have hc: (block n S hp i).card≤S.card:=by
   refine (card_le_card (dW n hp i)).trans_eq ?_
   rw [bq _ _ hn,Nat.sub_zero]
 have ha: (aq.split i).first.card≤2*((block n S hp i).card+1):=(aq.sizes i).first.2
 have hb: (aq.split i).second.card≤2*(2*(univ\S).card):=(aq.sizes i).second.2
 omega
theorem iM {r h b:ℕ} {S:Finset (Fin r)}
   {hp: (univ\S).card=2*h+1} {U:aR} {aq:Initial n S hp U}
   (hb:b<h) (g:aI hp U aq b hb.le)
   (hs:S.card=2*h+1) (hn:S.card≤n)
   (hT:∀i:Fin (univ\S).card,(U (kind n S i)).IsTree):
   fU g.a0 (a2 n S) (aN n S (aH.next hp ⟨b,hb⟩)) (2*b) S.card:=by
 refine ⟨g.globalF6, ?_, ?_⟩
 · have hsum:=jH (b0 S b) g.graphs n (fun i hi=>by
     obtain ⟨e,av⟩:=g.packing.realized i hi
     rw [av]
     simpa only [br] using
       dd _ (hT i) e n (by rw [Fintype.card_fin];exact Nat.sub_le ..))
   have hf:=jC aq.aJ aq.isAcyclic aq.ca
     (fun _ ⟨_,adj⟩=>aq.eV adj)
   have ht:=cO.gx hp hn aq
   have ax:=cX g.bh aq.aJ
   simp only [br,me hp hb.le] at hsum hf⊢
   change g.bh.edgeSet.ncard≤_ at hsum
   change (g.bh⊔aq.aJ).edgeSet.ncard≤_
   omega
 · intro v hv
   apply g.gJ v
   apply (dv S (show last hp b hb.le≤aH.next hp ⟨b,hb⟩ by
     change 2*b≤2*b+2
     omega)) hv
end Prefix
end Erdos743.b8
namespace Erdos743.bD
open Finset SimpleGraph ab bl aO
open aV.aU
open scoped Classical
variable {U V:Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [LinearOrder V]
variable {T:SimpleGraph U}
def image {S:Type*} [Fintype S] (f:S↪V):Finset V:=univ.map f
omit [Fintype V] [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_image_iff {S:Type*} [Fintype S] (f:S↪V) (v:V):
   v∈image f↔v∈Set.range f:=by simp [image,Set.mem_range]
omit [Fintype V] [DecidableEq V] [LinearOrder V] in
@[simp] theorem ng {S:Type*} [Fintype S] (f:S↪V):
   (image f).card=Fintype.card S:=by simp [image]
omit [Fintype V] [DecidableEq V] [LinearOrder V] in
private theorem fx {S:Type*} [Fintype S] (f:S↪V) (x:S):f x∈image f:=
 (mem_image_iff _ _).mpr (Set.mem_range_self x)
structure Joined (D:a8 T) where
 combined:a7 D↪V
namespace Joined
variable {D:a8 T} (J:Joined (V:=V) D)
abbrev first:=(b5 D).trans J.combined
abbrev second:=(ba D).trans J.combined
abbrev bd:SimpleGraph V:=(T.induce (D.first:Set U)).map J.first
abbrev bX:SimpleGraph V:=(T.induce (D.second:Set U)).map J.second
omit [Fintype V] [LinearOrder V] in
protected theorem e6:a0 D J.combined=image J.first∪image J.second:=by
 ext x
 simp only [d2,mem_union,mem_image_iff,Set.mem_range]
 constructor
 · rintro ⟨u,rfl⟩
   exact (mem_union.mp u.property).imp (fun h=> ⟨⟨u.val,h⟩,rfl⟩) (fun h=> ⟨⟨u.val,h⟩,rfl⟩)
 · rintro (⟨u,rfl⟩ | ⟨u,rfl⟩)
   · exact ⟨b5 D u,rfl⟩
   · exact ⟨ba D u,rfl⟩
omit [Fintype V] [LinearOrder V] in
protected theorem d9:aP D J.combined={J.first D.firstRoot,J.second D.secondRoot}:=by
 change Finset.map J.combined {b5 D D.firstRoot,ba D D.secondRoot}=_
 rw [map_insert,map_singleton]
 rfl
end Joined
private theorem jd {n:ℕ} (D:a8 T)
   (f:D.first↪Fin n) (g:D.second↪Fin n)
   (aq:f D.firstRoot=g D.secondRoot↔D.firstRoot.val=D.secondRoot.val)
   (ax:image f∩image g⊆ {f D.firstRoot}∩ {g D.secondRoot}):
   ∃J:Joined (V:=Fin n) D,J.first=f∧J.second=g:=by
 have cross (a:D.first) (b:D.second):f a=g b↔a.val=b.val:=by
   constructor
   · intro eq
     obtain ⟨ea,eb⟩:=mem_inter.mp (ax (mem_inter.mpr ⟨fx _ _,eq.symm▸fx g b⟩))
     have ha:=f.injective (mem_singleton.mp ea)
     have hb:=g.injective (eq.symm.trans (mem_singleton.mp eb))
     subst a;subst b;exact aq.mp eq
   · intro eq
     have av:=mem_inter.mp (D.endsInter (mem_inter.mpr ⟨a.property,eq▸b.property⟩))
     have ea:a=D.firstRoot:=Subtype.ext (mem_singleton.mp av.1)
     have eb:b=D.secondRoot:=Subtype.ext (eq.symm.trans (mem_singleton.mp av.2))
     subst a;subst b;exact aq.mpr eq
 obtain ⟨m,l,r⟩:=aV.aU.eh (A:=(↑D.first:Set U)) (B:=(↑D.second:Set U)) f g cross
 let j:a7 D↪ (↑D.first∪↑D.second:Set U):=
   ⟨fun x=> ⟨x.val,mem_union.mp x.property⟩,fun _ _ he=>
     Subtype.ext (congrArg (fun x: (↑D.first∪↑D.second:Set U)=>x.val) he)⟩
 exact ⟨⟨j.trans m⟩,Function.Embedding.ext l,Function.Embedding.ext r⟩
structure iQ (S:Finset V) (aq:Prop) where
 first:Finset V
 second:Finset V
 a:V
 b:V
 first_size:first.card=2
 second_size:second.card=2
 first_sub:first⊆S
 second_sub:second⊆S
 a_mem:a∈first
 b_mem:b∈second
 d9:a=b↔aq
 inter_sub:first∩second⊆ {a}∩ {b}
omit [Fintype V] [LinearOrder V] in
private theorem ig (S:Finset V) (aq:Prop) (a:V) (ha:a∈S) (size:4≤S.card):
   ∃O:iQ S aq,O.a=a:=by
 classical
 obtain ⟨j⟩:Nonempty (Fin 4↪S):=Function.Embedding.nonempty_of_card_le (by simpa using size)
 let f:=(j.trans (Equiv.swap (j 0) (⟨a,ha⟩:S)).toEmbedding).trans (Function.Embedding.subtype _)
 have mem (i:Fin 4):f i∈S:=((Equiv.swap (j 0) (⟨a,ha⟩:S)) (j i)).property
 let b:Fin 4:=if aq then 0 else 2
 have diff:b≠3∧b≠1:=by by_cases h:aq<;>simp [b,h]
 refine ⟨⟨{f 0,f 1},{f b,f 3},f 0,f b,?_,?_,insert_subset (mem _) (singleton_subset_iff.mpr (mem _)),
   insert_subset (mem _) (singleton_subset_iff.mpr (mem _)),by simp,by simp,?_,?_⟩,?_⟩
 · exact card_eq_two.mpr ⟨_,_,f.injective.ne (by decide),rfl⟩
 · exact card_eq_two.mpr ⟨_,_,f.injective.ne diff.1,rfl⟩
 · by_cases h:aq<;>simp [b,h]
 · intro v hv
   rcases mem_inter.mp hv with ⟨hl,hr⟩
   simp only [mem_insert,mem_singleton,mem_inter] at hl hr⊢
   rcases hl with rfl | rfl<;>rcases hr with h | h
   · exact ⟨rfl,h⟩
   · exact (f.injective.ne (by decide : (0:Fin 4)≠3) h).elim
   · exact (diff.2 (f.injective h.symm)).elim
   · exact (f.injective.ne (by decide : (1:Fin 4)≠3) h).elim
 · exact congrArg Subtype.val (Equiv.swap_apply_left (j 0) (⟨a,ha⟩:S))
omit [Fintype V] [LinearOrder V] in
private theorem m4 (S:Finset V) (aq:Prop) (size:4≤S.card):Nonempty (iQ S aq):=by
 obtain ⟨a,ha⟩:=card_pos.mp (by omega :0<S.card)
 obtain ⟨O,_⟩:=ig S aq a ha size
 exact ⟨O⟩
omit [Fintype V] [LinearOrder V] in
private theorem km (S:Finset V) (a:V) (ha:a∈S) (aq:Prop) (size:4≤S.card):
   ∃ (R:Finset V) (b:V),R.card=2∧R⊆S∧b∈R∧
     (a=b↔aq)∧ ({a}∩R⊆ {a}∩ {b}):=by
 obtain ⟨O,rfl⟩:=ig S aq a ha size
 exact ⟨_,_,O.second_size,O.second_sub,O.b_mem,O.d9,
   (inter_subset_inter (singleton_subset_iff.mpr O.a_mem) Subset.rfl).trans O.inter_sub⟩
section Ranked
variable {n q k l:ℕ}
noncomputable abbrev target (W:Finset (Fin n)) (c:Fin n→Fin (q+3)) (j:Fin (q+3)):=
 cls W c j\a5 (cls W c j) 0
private theorem fE (W:Finset (Fin n)) (c:Fin n→Fin (q+3)) (j:Fin (q+3)):
   target W c j⊆W:=fun _ h=> (bk.mp (mem_sdiff.mp h).1).1
private theorem kj (W:Finset (Fin n)) (c:Fin n→Fin (q+3))
   {i j:Fin (q+3)} (h:i≠j):Disjoint (target W c i) (target W c j):=by
 apply Finset.disjoint_left.mpr
 intro x hi hj
 exact h (((bk.mp (mem_sdiff.mp hi).1).2).symm.trans
   ((bk.mp (mem_sdiff.mp hj).1).2))
theorem gp {U:Type*} (A:SimpleGraph U) (f:U↪Fin n) (u:U):
   a9 (A.map f) (f u)=(a6.bf A f u).ncard:=by
 unfold a9
 rw [←Set.ncard_coe_finset]
 have he: (bC (A.map f) (f u):Set (Fin n))=f '' a6.bf A f u:=by
   ext y
   rw [Finset.mem_coe,bt]
   constructor
   · rintro ⟨hy,aq⟩
     obtain ⟨a,b,hab,ha,rfl⟩:=(SimpleGraph.map_adj _ _ _ _).mp hy
     obtain rfl:=f.injective ha
     exact ⟨b,⟨hab,aq⟩,rfl⟩
   · rintro ⟨b,⟨hab,aq⟩,rfl⟩
     exact ⟨(SimpleGraph.map_adj _ _ _ _).mpr ⟨u,b,hab,rfl,rfl⟩,aq⟩
 rw [he,Set.ncard_image_of_injective _ f.injective]
private theorem iJ {D:a8 T} (J:Joined (V:=Fin n) D)
   (B C X:Finset (Fin n)) (aA:Disjoint B X) (aX:Disjoint C X) (aq:Disjoint B C)
   (h₁:image J.first⊆B∪X) (h₂:image J.second⊆C∪X)
   (av:∀w∈B,a9 J.bd w≤1)
   (ax:∀w∈C,a9 J.bX w≤1):
   ∀w∈B∪C,a9 (al D J.combined) w≤1:=by
 intro v hv
 have le:=c3 J.bd J.bX v
 rcases mem_union.mp hv with h | h
 · have hz:a9 J.bX v=0:=cp fun _ e=>
     disjoint_left.mp (disjoint_union_right.mpr ⟨aq,aA⟩) h (h₂ ((mem_image_iff ..).mpr (cm e)))
   rw [hz,Nat.add_zero] at le
   exact le.trans (av v h)
 · have hz:a9 J.bd v=0:=cp fun w e=>
     disjoint_left.mp (disjoint_union_right.mpr ⟨aq.symm,aX⟩) h (h₁ ((mem_image_iff ..).mpr (cm e)))
   rw [hz,Nat.zero_add] at le
   exact le.trans (ax v h)
structure dy {Te:SimpleGraph (Fin k)} {To:SimpleGraph (Fin l)}
   (H:SimpleGraph (Fin n))
   (W a1 X A aD aq aS:Finset (Fin n)) (c:Fin n→Fin (q+3))
   (De:a8 Te) (Do:a8 To) (av:De.first↪Fin n) where
 even:Joined (V:=Fin n) De
 odd:Joined (V:=Fin n) Do
 even_first:even.first=av
 evenImage:a0 De even.combined⊆ct W a1 c∪X
 oddImage:a0 Do odd.combined⊆cv a1 c∪X
 evenCovers:ct W a1 c⊆a0 De even.combined
 oddCovers:cv a1 c⊆a0 Do odd.combined
 evenPins:aP De even.combined⊆aD
 oddPins:aP Do odd.combined⊆aq
 evenUsed: (aD∩a0 De even.combined).card≤4
 oddUsed: (aq∩a0 Do odd.combined).card≤4
 evenSlot:a0 De even.combined∩A⊆aD
 oddSlot:a0 Do odd.combined∩A⊆aq
 evenNew:even.bX≤Hᶜ
 oddNew:al Do odd.combined≤Hᶜ
 edgeDisjoint:Disjoint (al De even.combined) (al Do odd.combined)
 evenRight:∀w∈ct W a1 c,a9 (al De even.combined) w≤1
 oddRight:∀w∈cv a1 c,a9 (al Do odd.combined) w≤1
 evenNewHigh:Disjoint (image even.second) aS
 oddHigh:Disjoint (a0 Do odd.combined) aS
private theorem lA (X F:Finset (Fin n)) (s d:ℕ)
   (hX:X.card+s=n) (hs:432*s+8*s≤n/100) (hd:d≤n/50) (hF:F.card≤424*s):
   ∃P:Fin 3→Finset (Fin n),(∀i,(P i).card=4*s+4*d)∧ (∀i,P i⊆X\F)∧
     Pairwise (fun i j=>Disjoint (P i) (P j)):=by
 let C:=X\F
 let p:=4*s+4*d
 have aq:Fintype.card (Fin 3×Fin p)≤Fintype.card C:=by
   simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
   have h:=card_le_card_sdiff_add_card (s:=X) (t:=F)
   dsimp [C,p];omega
 obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le aq
 let row (i:Fin 3):Fin p↪Fin n:=
   ⟨fun j=> (f (i,j)).val,fun _ _ e=>congrArg Prod.snd (f.injective (Subtype.ext e))⟩
 refine ⟨fun i=>image (row i),fun i=>by simp [p], ?_, ?_⟩
 · intro i x hx
   obtain ⟨j,rfl⟩:=(mem_image_iff _ _).mp hx
   exact (f (i,j)).property
 · intro i j ne
   refine disjoint_left.mpr fun x hi hj=>ne ?_
   obtain ⟨a,ha⟩:=(mem_image_iff _ _).mp hi
   obtain ⟨b,hb⟩:=(mem_image_iff _ _).mp hj
   exact congrArg Prod.fst (f.injective (Subtype.ext (ha.trans hb.symm)))
private theorem lv {P Q R S:Finset (Fin n)} (pq:Disjoint P Q)
   (ps:Disjoint P S) (rq:Disjoint R Q): (P∪R)∩ (Q∪S)⊆R∩S:=by
 intro x hx
 obtain ⟨p | r,q | s⟩:=(mem_inter.mp hx).imp mem_union.mp mem_union.mp
 · exact (disjoint_left.mp pq p q).elim
 · exact (disjoint_left.mp ps p s).elim
 · exact (disjoint_left.mp rq r q).elim
 · exact mem_inter.mpr ⟨r,s⟩
private theorem mT {S:Type*} [Fintype S] [DecidableEq S]
   (T:SimpleGraph S) (hT:T.IsTree) (t:S)
   (H:SimpleGraph (Fin n)) (B Y R:Finset (Fin n)) (a:Fin n) (d:ℕ)
   (aY:∀v,H.degree v≤d) (bB:B.card<Fintype.card S)
   (bz:Fintype.card S+4*d≤Y.card)
   (aq:∀w∈B,∀x∈Y,w<x) (aX:∀w∈B,∀z∈B,¬H.Adj w z)
   (hR:R⊆Y) (aA:R.card=2) (ha:a∈R) (av:bc H B R):
   ∃f:S↪Fin n,f t=a∧T.map f≤Hᶜ∧image f⊆B∪Y∧B⊆image f∧
     ∀w∈B,a9 (T.map f) w≤1:=by
 classical
 have conn: (T.induce (({t}:Finset S):Set S)).Connected:=by
   rw [show (({t}:Finset S):Set S)={t} by ext;simp]
   exact Connected.of_subsingleton
 obtain ⟨K,sub,ck,kc⟩:=c8.g1 T hT.connected {t} conn
   (Fintype.card S-B.card) (by simp;omega) (by omega)
 have kt:=sub (mem_singleton_self t)
 let O:=a6.bb.a2 K
 let J:=a6.bb.roots T K
 have co:O.card=B.card:=by
   change (univ\K).card=_;rw [card_sdiff_of_subset (subset_univ K),card_univ,ck];omega
 obtain ⟨Q,qB,cq,last⟩:=a6.g8 B J.card ((card_le_card (filter_subset ..)).trans_eq co)
 have sep:Disjoint Y Q:=disjoint_left.mpr fun v hy hq=> (aq v (qB hq) v hy).false
 have size:Fintype.card (K:Set S)=Fintype.card S-B.card:=(Fintype.card_of_finset' K (fun _=>Iff.rfl)).trans ck
 let C:=T.induce (K:Set S)
 have bs:=bx.i4 C Hᶜ H Y Q 2 d (fun u v ne=> (em (H.Adj u v)).symm.imp_left fun nh=> ⟨ne,nh⟩)
   aY sep (by rw [size];omega) (fun _=>by rw [size];omega)
 obtain ⟨f,ft,fm,fe,b,bm,be⟩:=e8.ek (I:=Unit) C ⟨kc,hT.isAcyclic.induce _⟩ Hᶜ Y Q R 2 bs
   (a6.bb.parent T K) (cq.trans (Fintype.card_coe J).symm)
   (Function.Embedding.punit (⟨t,kt⟩: (K:Set S))) (Function.Embedding.punit a) (fun _=>ha) (by decide) aA.ge hR
   (fun u hu v hv ne=> ⟨ne,av u hu v (.inr hv)⟩)
   (fun u hu v hv=> ⟨(aq v (qB hv) u (hR hu)).ne.symm,av u hu v (.inl (qB hv))⟩)
 obtain ⟨F,fk,fg,fy,fw,right⟩:=a6.bb.fill T hT K kc t kt Hᶜ B Y Q qB last
   (congrArg₂ (· + ·) co cq) (fun u hu v hv ne=> ⟨ne,aX u hu v hv⟩) aq f fm
   (fun {u v} e=>fe (x:=u) (y:=v) e) b bm be
 let g:=(Function.Embedding.subtype (· ∈O)).trans F
 have ax:=c4.covers g B (by simpa only [Fintype.card_coe] using co.symm)
   (fun x=>fw _ (mem_sdiff.mp x.property).2)
 refine ⟨F,(fk ⟨t,kt⟩).trans (ft PUnit.unit),fg,?_,?_,?_⟩
 · rintro v hv;obtain ⟨x,rfl⟩:=(mem_image_iff ..).mp hv
   by_cases h:x∈K
   · exact mem_union_right _ (fy x h)
   · exact mem_union_left _ (fw x h)
 · intro v hv;obtain ⟨x,rfl⟩:=ax v hv;exact fx F x.val
 · intro v hv;obtain ⟨x,rfl⟩:=ax v hv
   change a9 (T.map F) (F x.val)≤1
   rw [gp]
   exact Set.ncard_le_one_iff_subsingleton.mpr fun _ hu _ hv=> (right x.val (mem_sdiff.mp x.property).2).unique hu hv
theorem place {Te:SimpleGraph (Fin k)} {To:SimpleGraph (Fin l)}
   (H:SimpleGraph (Fin n))
   (W a1 X A aD av aS:Finset (Fin n)) (c:Fin n→Fin (q+3))
   (De:a8 Te) (Do:a8 To) (aq:De.first↪Fin n)
   (s d:ℕ) (gm:a1⊆W) (fA:W.card≤ s)
   (fB:X.card+s=n) (eb:∀w∈W,∀x∈X,w<x)
   (fL:∀v∈a1,∀w∈a1,H.Adj v w→c v≠c w)
   (hA:A⊆X) (hH:A.card≤20*s) (dj:aD⊆A) (ck:av⊆A)
   (hK:aD.card=20) (hM:av.card=20) (fW:Disjoint aD av)
   (gs:bc H a1 (aD∪av))
   (ga:aS⊆X) (hF:aS.card≤400*s)
   (ey:Disjoint aS (aD∪av))
   (hs:432*s+8*s≤n/100) (hd:d≤n/50) (h4:∀v,H.degree v≤d)
   (hr:De.first.card≤4*s) (hu:s<De.second.card∧De.second.card≤4*s)
   (hB:s<Do.first.card∧Do.first.card≤4*s)
   (hC:s<Do.second.card∧Do.second.card≤4*s)
   (fR:∀w∈W\a1,
     a9 ((Te.induce (De.first:Set (Fin k))).map aq) w≤1)
   (ds:image aq⊆ (W\a1)∪X)
   (fj:W\a1⊆image aq)
   (dk:image aq∩A={aq De.firstRoot})
   (cr:aq De.firstRoot∈aD):
   Nonempty (dy H W a1 X A aD av aS c De Do aq):=by
 classical
 let bs:=W\a1
 let label (i:Fin 3):Fin (q+3):=⟨q+i.val,by omega⟩
 have hh:Function.Injective label:=fun i j he=>Fin.ext (by
   have e:=congrArg Fin.val he
   change q+i.val=q+j.val at e
   omega)
 let B (i:Fin 3):=target a1 c (label i)
 have dc (i):B i⊆W:=(fE _ _ _).trans gm
 have es:Disjoint W X:=disjoint_left.mpr fun v hw hx=> (lt_irrefl v) (eb v hw v hx)
 have aA (i):Disjoint (B i) X:=es.mono_left (dc i)
 have fY:Disjoint bs X:=es.mono_left sdiff_subset
 have dT (i):Disjoint bs (B i):=
   disjoint_left.mpr fun _ hx hy=> (mem_sdiff.mp hx).2 (fE a1 c _ hy)
 have er {i j} (ne:i≠j):Disjoint (B i) (B j):=
   kj _ _ (hh.ne ne)
 let bz:=(aS∪A)∪image aq
 have gL:bz.card≤424*s:=by
   have a:=card_union_le aS A
   have b:=card_union_le (aS∪A) (image aq)
   have u: (image aq).card≤4*s:=by simpa using hr
   dsimp [bz];omega
 obtain ⟨P,gK,dH,pp⟩:=lA X bz s d fB hs hd gL
 have pX (i):P i⊆X:=(dH i).trans sdiff_subset
 let space (i:Fin 3):=B i∪P i
 have cq (i):Disjoint (space i) bz:=by
   refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
   · exact (aA i).mono_right (union_subset ga hA)
   · exact (disjoint_union_right.mpr ⟨(dT i).symm,aA i⟩).mono_right ds
   · exact disjoint_left.mpr fun _ hp hd=> (mem_sdiff.mp (dH i hp)).2 hd
 have eL {i j:Fin 3} (ne:i≠j):Disjoint (space i) (space j):=by
   simp only [space,disjoint_union_left,disjoint_union_right]
   exact ⟨⟨er ne,((aA j).mono_right (pX i)).symm⟩,(aA i).mono_right (pX j),pp ne⟩
 have ax {i:Fin 3} {I R Z:Finset (Fin n)} (hI:I⊆space i∪R) (hZ:Z⊆bz):
     Z∩I⊆R:=fun _ hx=> (mem_union.mp (hI (mem_inter.mp hx).2)).resolve_left
       (fun h=>disjoint_left.mp (cq i) h (hZ (mem_inter.mp hx).1))
 have cx {i:Fin 3} {I R:Finset (Fin n)} (hI:I⊆space i∪R) (hR:R⊆A):
     I⊆B i∪X:=by
   apply hI.trans
   change (B i∪P i)∪R⊆B i∪X
   rw [union_assoc]
   exact union_subset_union Subset.rfl (union_subset (pX i) (hR.trans hA))
 have cy {i:Fin 3} {I R:Finset (Fin n)} (hI:I⊆space i∪R) (hR:R⊆aD∪av):
     Disjoint I aS:=disjoint_left.mpr fun v hi hx=>disjoint_left.mp ey hx
       (hR (ax hI (subset_union_left.trans subset_union_left) (mem_inter.mpr ⟨hx,hi⟩)))
 have cT {S:Type} [Fintype S] [DecidableEq S]
     (T:SimpleGraph S) (hT:T.IsTree) (t:S) (i:Fin 3) (R:Finset (Fin n)) (a:Fin n)
     (hR:R⊆aD∪av) (rc:R.card=2) (ha:a∈R)
     (size:s<Fintype.card S∧Fintype.card S≤4*s):
     ∃f:S↪Fin n,f t=a∧T.map f≤Hᶜ∧image f⊆space i∪R∧B i⊆image f∧
       ∀w∈B i,a9 (T.map f) w≤1:=by
   have hl:Fintype.card S+4*d≤ (P i∪R).card:=
     (Nat.add_le_add_right size.2 _).trans ((gK i).symm▸card_le_card subset_union_left)
   have hn:=hR.trans ((union_subset dj ck).trans hA)
   have ind (w) (hw:w∈B i) (z) (hz:z∈B i) (e:H.Adj w z):False:=by
     have eu:=bk.mp (mem_sdiff.mp hw).1
     have ew:=bk.mp (mem_sdiff.mp hz).1
     exact fL w eu.1 z ew.1 e (eu.2.trans ew.2.symm)
   simpa only [space,union_assoc] using mT T hT t H (B i) (P i∪R) R a d h4
     (((card_le_card (dc i)).trans fA).trans_lt size.1) hl
     (fun w hw x hx=>eb w (dc i hw) x ((union_subset (pX i) hn) hx)) ind
     subset_union_right rc ha (gs.mono (fE _ _ _) hR)
 obtain ⟨O⟩:=m4 av (Do.firstRoot.val=Do.secondRoot.val) (by omega)
 let a:=aq De.firstRoot
 obtain ⟨R,b,rc,bK,et,hab,fX⟩:=
   km aD a cr (De.firstRoot.val=De.secondRoot.val) (by omega)
 have ec:O.first⊆aD∪av:=O.first_sub.trans subset_union_right
 have eg:O.second⊆aD∪av:=O.second_sub.trans subset_union_right
 have el:R⊆aD∪av:=bK.trans subset_union_left
 have a₁:O.first⊆A:=O.first_sub.trans ck
 have a₂:O.second⊆A:=O.second_sub.trans ck
 have a₃:R⊆A:=bK.trans dj
 obtain ⟨f₁,cK,gR,aX,eR,fl⟩:=
   cT _ Do.firstTree Do.firstRoot 0 O.first O.a ec O.first_size O.a_mem (by simpa using hB)
 obtain ⟨f₂,cL,h0,aY,fa,fm⟩:=
   cT _ Do.secondTree Do.secondRoot 1 O.second O.b eg O.second_size O.b_mem (by simpa using hC)
 obtain ⟨f₃,cR,h3,bm,fb,ft⟩:=
   cT _ De.secondTree De.secondRoot 2 R b el rc et (by simpa using hu)
 have overlaps {i j:Fin 3} (ne:i≠j) {I J R S:Finset (Fin n)}
     (hI:I⊆space i∪R) (hJ:J⊆space j∪S) (hR:R⊆A) (hS:S⊆A):
     I∩J⊆R∩S:=(inter_subset_inter hI hJ).trans
       (lv (eL ne) ((cq i).mono_right (hS.trans (subset_union_right.trans subset_union_left)))
         ((cq j).symm.mono_left (hR.trans (subset_union_right.trans subset_union_left))))
 obtain ⟨Jo,rfl,rfl⟩:=jd Do f₁ f₂ (by simpa only [cK,cL] using O.d9) (by
   rw [cK,cL]
   exact (overlaps (by decide) aX aY a₁ a₂).trans O.inter_sub)
 obtain ⟨Je,ef,rfl⟩:=jd De aq f₃ (by rwa [cR]) (by
   rw [cR]
   intro x hx
   have r:=ax bm subset_union_right hx
   exact fX (mem_inter.mpr ⟨dk▸mem_inter.mpr ⟨(mem_inter.mp hx).1,a₃ r⟩,r⟩))
 let Io:=a0 Do Jo.combined
 let Ie:=a0 De Je.combined
 have bB:Io=image Jo.first∪image Jo.second:=Jo.e6
 have cb:Ie=image aq∪image Je.second:=by dsimp [Ie];rw [Je.e6,ef]
 have fy:aP Do Jo.combined={O.a,O.b}:=by rw [Jo.d9,cK,cL]
 have fw:aP De Je.combined={a,b}:=by rw [Je.d9,ef,cR]
 have h₁:=cx aX a₁
 have h₂:=cx aY a₂
 have h₃:=cx bm a₃
 have ea:A∩Io⊆O.first∪O.second:=by
   rw [bB,inter_union_distrib_left]
   exact union_subset_union (ax aX (subset_union_right.trans subset_union_left))
     (ax aY (subset_union_right.trans subset_union_left))
 have e3:A∩Ie⊆ {a}∪R:=by
   rw [cb,inter_union_distrib_left,inter_comm A (image aq),dk]
   exact union_subset_union Subset.rfl (ax bm (subset_union_right.trans subset_union_left))
 have fk:al Do Jo.combined≤Hᶜ:=sup_le gR h0
 have evenSlot:Ie∩A⊆aD:=
   inter_comm A Ie▸e3.trans (union_subset (singleton_subset_iff.mpr cr) bK)
 have oddSlot:Io∩A⊆av:=inter_comm A Io▸ea.trans (union_subset O.first_sub O.second_sub)
 have fe:Disjoint (al De Je.combined) (al Do Jo.combined):=by
   have hv:Ie∩Io⊆A:=by
     rw [cb,bB,union_inter_distrib_right]
     simp only [inter_union_distrib_left]
     exact union_subset
       (union_subset ((ax aX subset_union_right).trans a₁) ((ax aY subset_union_right).trans a₂))
       (union_subset ((overlaps (by decide) bm aX a₃ a₁).trans (inter_subset_right.trans a₁))
         ((overlaps (by decide) bm aY a₃ a₂).trans (inter_subset_right.trans a₂)))
   apply SimpleGraph.disjoint_left.mpr
   intro x y he ho
   have hE:=(cj _ _ he).1
   have hO:=(cj _ _ ho).1
   have ha:=hv (mem_inter.mpr ⟨hE,hO⟩)
   exact Finset.disjoint_left.mp fW (evenSlot (mem_inter.mpr ⟨hE,ha⟩)) (oddSlot (mem_inter.mpr ⟨hO,ha⟩))
 refine ⟨{
   even:=Je,odd:=Jo,even_first:=ef,
   evenImage:= ?_,oddImage:= ?_,evenCovers:= ?_,oddCovers:= ?_,
   evenPins:= ?_,oddPins:= ?_,evenUsed:= ?_,oddUsed:= ?_,evenSlot:= ?_,oddSlot:= ?_,
   evenNew:= ?_,oddNew:=fk,edgeDisjoint:=fe,
   evenRight:= ?_,oddRight:= ?_,evenNewHigh:= ?_,oddHigh:= ?_}⟩
 · change Ie⊆ (bs∪B 2)∪X
   rw [cb,union_union_distrib_right];exact union_subset_union ds h₃
 · change Io⊆ (B 0∪B 1)∪X
   rw [bB,union_union_distrib_right];exact union_subset_union h₁ h₂
 · change bs∪B 2⊆Ie
   rw [cb];exact union_subset_union fj fb
 · change B 0∪B 1⊆Io
   rw [bB];exact union_subset_union eR fa
 · rw [fw];exact insert_subset cr (singleton_subset_iff.mpr (bK et))
 · rw [fy];exact insert_subset (O.first_sub O.a_mem) (singleton_subset_iff.mpr (O.second_sub O.b_mem))
 · exact (card_le_card ((inter_subset_inter_right dj).trans e3)).trans
     ((card_union_le {a} R).trans (by rw [card_singleton,rc];decide))
 · exact (card_le_card ((inter_subset_inter_right ck).trans ea)).trans
     ((card_union_le ..).trans (by rw [O.first_size,O.second_size]))
 · exact evenSlot
 · exact oddSlot
 · exact h3
 · exact iJ Je bs (B 2) X fY (aA _) (dT _) (by rwa [ef]) h₃
     (by simpa only [Joined.bd,ef] using fR) ft
 · exact iJ Jo (B 0) (B 1) X (aA _) (aA _) (er (by decide)) h₁ h₂ fl fm
 · exact cy bm el
 · change Disjoint Io aS
   rw [bB];exact disjoint_union_left.mpr ⟨cy aX ec,cy aY eg⟩
end Ranked
end Erdos743.bD
namespace Erdos743.d1
open Finset SimpleGraph aE aH bw bl bu
open scoped Classical
variable {n r h b:ℕ} {S:Finset (Fin r)} {hp: (univ\S).card=2*h+1}
variable {U:aR} {seed:Initial n S hp U} {hb:b<h}
noncomputable abbrev b1 (n:ℕ) (S:Finset (Fin r)) (hp: (univ\S).card=2*h+1) (hb:b<h):=
 aN n S (even hp ⟨b,hb⟩)
noncomputable abbrev a1 (n:ℕ) (S:Finset (Fin r)) (hp: (univ\S).card=2*h+1) (hb:b<h):=
 aN n S (next hp ⟨b,hb⟩)
abbrev aD (n:ℕ) (S:Finset (Fin r)) (hp: (univ\S).card=2*h+1) (hb:b<h):=
 slots n (univ\S).card (even hp ⟨b,hb⟩)
abbrev c2 (n:ℕ) (S:Finset (Fin r)) (hp: (univ\S).card=2*h+1) (hb:b<h):=
 slots n (univ\S).card (next hp ⟨b,hb⟩)
theorem dn (hb:b<h):a1 n S hp hb⊆b1 n S hp hb:=by
 apply dv
 change 2*b+1≤2*b+2
 omega
theorem gG (hb:b<h):b1 n S hp hb⊆c1 n S hp b hb.le:=by
 apply dv
 change 2*b≤2*b+1
 omega
theorem gk (hb:b<h):Disjoint (b1 n S hp hb) (a2 n S):=by
 exact Finset.disjoint_left.mpr fun _ hx hy=> (not_le_of_gt (a4.mp hx).2) (a4.mp hy).1
theorem eG (hb:b<h):Disjoint (a1 n S hp hb) (a2 n S):=
 (gk hb).mono_left (dn hb)
theorem mF (hb:b<h) (hr:r≤n):
   (b1 n S hp hb∪a2 n S).card=kind n S (even hp ⟨b,hb⟩)+ (2*b+1):=
 fh S hr (even hp ⟨b,hb⟩)
theorem mK (hb:b<h) (hr:r≤n):
   (a1 n S hp hb∪a2 n S).card=kind n S (next hp ⟨b,hb⟩)+ (2*b+2):=
 fh S hr (next hp ⟨b,hb⟩)
theorem jF (hs:S.card=(univ\S).card)
   (aq:21*(univ\S).card≤n):aM n (univ\S).card⊆a2 n S:=by
 intro x hx
 exact a4.mpr ⟨by have :=(a4.mp hx).1;omega,x.isLt⟩
theorem cF (i:bP.aw S):
   slots n (univ\S).card i⊆aM n (univ\S).card:=by
 intro x hx
 exact a4.mpr ⟨by have :=(a4.mp hx).1;omega,x.isLt⟩
theorem de (b:ℕ):aC n S b⊆aM n (univ\S).card:=by
 intro x hx
 exact a4.mpr ⟨by have :=(a4.mp hx).1;omega,x.isLt⟩
theorem gV {i:bP.aw S} {x:Fin n} (hx:x∈slots n (univ\S).card i):
   x∈aC n S b↔2*b+1≤ i.val:=by
 obtain ⟨av,aq⟩:=a4.mp hx
 rw [aC,a4]
 exact ⟨fun h=>by omega,fun h=> ⟨by omega,x.isLt⟩⟩
theorem cU (hb:b<h):aD n S hp hb⊆aC n S b:=
 fun _ hx=> (gV hx).mpr (by rfl)
theorem cV (hb:b<h):c2 n S hp hb⊆aC n S b:=
 fun _ hx=> (gV hx).mpr (by change 2*b+1≤2*b+2;omega)
theorem ka (hb:b<h):Disjoint (aD n S hp hb) (c2 n S hp hb):=by
 apply d0
 intro he
 have hv:=congrArg Fin.val he
 change 2*b+1=2*b+2 at hv
 omega
section Occupied
variable (old:aI hp U seed b hb.le)
theorem lJ:∃c:Fin n→Fin (2*b+3),
   ∀v∈a1 n S hp hb,∀w∈a1 n S hp hb,old.a0.Adj v w→c v≠c w:=by
 apply jr _ _ (2*b+2)
 intro v hv
 exact old.gJ v (gG hb (dn hb hv))
private theorem eY {i:Fin h} {v:Fin n} (hi:v∈seed.image i)
   (hA:v∈aM n (univ\S).card):v=seed.aZ i:=by
 have h:=mem_inter.mpr ⟨hi,hA⟩
 rwa [seed.only_reserve,mem_singleton] at h
theorem eB (x:Fin n) (hx:x∈aC n S b)
   (y:Fin n) (hy:y∈aC n S b):¬old.a0.Adj x y:=by
 intro aA
 rcases (sup_adj _ _ _ _).mp aA with aq | av
 · exact old.safe x hx y (Or.inr hy) aq
 · obtain ⟨i,hi⟩:=iSup_adj.mp av
   obtain ⟨ax,aX⟩:=seed.d6 hi
   exact hi.ne ((eY ax (de b hx)).trans
     (eY aX (de b hy)).symm)
theorem g6 (a:Fin n) (ha:a∈aC n S b)
   (w:Fin n) (hw:w∈b1 n S hp hb) (ax:old.a0.Adj a w):
   ∃i:Fin h,a=seed.aZ i∧ (seed.mapped i).Adj a w:=by
 rcases (sup_adj _ _ _ _).mp ax with aq | av
 · exact (old.safe a ha w (Or.inl (gG hb hw)) aq).elim
 · obtain ⟨i,h⟩:=iSup_adj.mp av
   exact ⟨i,eY (seed.d6 h).1 (de b ha),h⟩
theorem kV:aO.bc old.a0 (a1 n S hp hb) (aD n S hp hb):=by
 intro a ha w hw aq
 rcases hw with hw | hw
 · obtain ⟨i,ax,av⟩:=g6 old a (cU hb ha) w
     (dn hb hw) aq
   have hi:i=(⟨b,hb⟩:Fin h):=by
     by_contra he
     have hd:=d0 (n:=n) (show even hp ⟨b,hb⟩≠even hp i from fun e=>by
       have hv:=congrArg Fin.val e
       change 2*b+1=2*i.val+1 at hv
       exact he (Fin.ext (by change i.val=b;omega)))
     exact (Finset.disjoint_left.mp hd ha (ax.symm▸seed.reserve_mem i))
   subst i
   rcases mem_union.mp (seed.within _ (seed.d6 av).2) with hW | hX
   · exact (mem_sdiff.mp hW).2 hw
   · exact (Finset.disjoint_left.mp (eG hb)) hw hX
 · exact eB (hb:=hb) old a (cU hb ha) w (cU hb hw) aq
theorem kY:aO.bc old.a0 (b1 n S hp hb) (c2 n S hp hb):=by
 intro a ha w hw h
 rcases hw with hw | hw
 · obtain ⟨i,aq,_⟩:=g6 old a (cV hb ha) w hw h
   have he:next hp ⟨b,hb⟩≠even hp i:=by
     intro e
     have hv:=congrArg Fin.val e
     change 2*b+2=2*i.val+1 at hv
     omega
   exact (Finset.disjoint_left.mp (d0 he)) ha (aq.symm▸seed.reserve_mem i)
 · exact eB (hb:=hb) old a (cV hb ha) w (cV hb hw) h
theorem kq (hs:S.card=2*h+1) (aq:a3.D*S.card≤n)
   (hT:∀i:bP.aw S,(U (kind n S i)).IsTree):
   let q:=n/100-2*(n/a3.L)
   (cP old.a0 (a2 n S) q).card≤400*(2*b+2)∧
     Disjoint (cP old.a0 (a2 n S) q) (aC n S b):=by
 intro q
 have av:=a3.gD (by omega :0<S.card) aq (show 2*b+1≤S.card by omega)
 have sc:4*S.card≤n:=by dsimp [a3.D] at aq;omega
 have he:=(b8.iM hb old hs (by omega) hT).edges
 have bound:old.a0.edgeFinset.card≤ (2*b+2)*n:=by
   simp only [br] at he⊢
   rw [show 2*b+2=(2*b+1)+1 by omega,Nat.add_mul]
   omega
 exact ⟨kW _ _ _ (gM _ _ (by omega))
     (by simpa only [br] using bound),
   g5 _ _ _ _ _ av old.reserveF6⟩
noncomputable abbrev aS:=cP old.a0 (a2 n S) (n/100-2*(n/a3.L))
structure fF where
 color:Fin n→Fin (2*b+3)
 proper:∀v∈a1 n S hp hb,∀w∈a1 n S hp hb,old.a0.Adj v w→color v≠color w
 nextSubset:a1 n S hp hb⊆b1 n S hp hb
 nextOutside:Disjoint (a1 n S hp hb) (a2 n S)
 before:∀w∈b1 n S hp hb,∀x∈a2 n S,w<x
 outsideCard:S.card+ (a2 n S).card=n
 allSlotsOutside:aM n (univ\S).card⊆a2 n S
 allSlotsCard: (aM n (univ\S).card).card=20*S.card
 evenSlotCard: (aD n S hp hb).card=20
 nextSlotCard: (c2 n S hp hb).card=20
 currentSafe:aO.bc old.a0 (a1 n S hp hb) (aD n S hp hb∪c2 n S hp hb)
 highCard: (aS (hb:=hb) old).card≤400*S.card
 highDisjoint:Disjoint (aS (hb:=hb) old) (aD n S hp hb∪c2 n S hp hb)
 degree:∀v,old.a0.degree v≤n/50
theorem ready (hs:S.card=2*h+1) (aq:a3.D*S.card≤n)
   (hT:∀i:bP.aw S,(U (kind n S i)).IsTree):Nonempty (fF (hb:=hb) old):=by
 have hn:S.card≤n:=by dsimp [a3.D] at aq;omega
 have ax:21*(univ\S).card≤n:=by rw [hp,←hs];dsimp [a3.D] at aq;omega
 have av:20*(univ\S).card≤n:=by omega
 have aY:=jF (hs.trans hp.symm) ax
 obtain ⟨c,hc⟩:=lJ (hb:=hb) old
 have hx:S.card+ (a2 n S).card=n:=by
   rw [a2,bq _ _ le_rfl]
   omega
 have ha: (aM n (univ\S).card).card=20*S.card:=by
   rw [aM,bq _ _ le_rfl]
   omega
 have aX:aO.bc old.a0 (a1 n S hp hb) (aD n S hp hb∪c2 n S hp hb):=by
   intro a ha w hw he
   rcases hw with hw | hw
   · rcases mem_union.mp ha with ha | ha
     · exact kV (hb:=hb) old a ha w (Or.inl hw) he
     · exact kY (hb:=hb) old a ha w (Or.inl (dn hb hw)) he
   · exact eB (hb:=hb) old a
       ((union_subset (cU hb) (cV hb)) ha) w
       ((union_subset (cU hb) (cV hb)) hw) he
 obtain ⟨hh,aA⟩:=kq (hb:=hb) old hs aq hT
 refine ⟨⟨c,hc,dn hb,
   eG hb, ?_,hx,aY,ha,slots_card av _,
   slots_card av _,aX,hh.trans (by omega),
   aA.mono_right (union_subset (cU hb) (cV hb)),
   ?_⟩⟩
 · intro w hw x hx
   exact (a4.mp hw).2.trans_le (a4.mp hx).1
 · intro v
   have h:=dt.g7 old.a0 hn v
   simp only [b2] at h⊢
   have hf:ah old.a0 (a2 n S) v≤n/100+2*(2*b+1):=old.globalF6 v
   dsimp [a3.D] at aq
   omega
end Occupied
end Erdos743.d1
namespace Erdos743.gP
open Finset SimpleGraph aE aH bw d1
open aV.aU
open scoped Classical
private theorem f9 {m t:ℕ} (h:2*m<t∧t≤2*(2*m)):m<t∧t≤4*m:=by omega
theorem place {n s h b:ℕ} {S:Finset (Fin (2*s))}
   {hp: (univ\S).card=2*h+1} {U:aR}
   (src:du.eo n s h S hp U)
   (aq:S.card=s) (bz:s=2*h+1) (aA:a3.D*s≤n) (hb:b<h)
   (av:aI hp U src.seed b hb.le) (hr:fF (hb:=hb) av):
   Nonempty (bD.dy av.a0 (b1 n S hp hb) (a1 n S hp hb)
     (a2 n S) (aM n (univ\S).card) (aD n S hp hb) (c2 n S hp hb)
     (aS (hb:=hb) av) hr.color (src.seed.split ⟨b,hb⟩)
     (src.oddEnds ⟨b,hb⟩) (src.seed.embed ⟨b,hb⟩)):=by
 classical
 let i:Fin h:=⟨b,hb⟩
 have hn:S.card≤n:=by rw [aq];dsimp [a3.D] at aA;omega
 have bK: (univ\S).card=s:=hp.trans bz.symm
 have ax: (b1 n S hp hb).card≤ s:=by
   calc
     _≤ (ar n 0 S.card).card:=card_le_card (by
       intro v hv
       exact a4.mpr ⟨Nat.zero_le _,(a4.mp hv).2⟩)
     _=s:=by rw [bq _ _ hn,Nat.sub_zero,aq]
 have bB: (block n S hp i).card≤ s:=(card_le_card sdiff_subset).trans ax
 have bm: (src.seed.split i).first.card≤4*s:=by
   have h:=(src.seed.sizes i).first.2
   change (src.seed.split i).first.card≤2*((block n S hp i).card+1) at h
   omega
 have aY:s< (src.seed.split i).second.card∧ (src.seed.split i).second.card≤4*s:=by
   have h:=f9 (m:=(univ\S).card) (src.seed.sizes i).second
   omega
 have aX:432*s+8*s≤n/100:=by dsimp [a3.D] at aA;omega
 have bs (v:Fin n):a9 (src.seed.mapped i) v≤1:=
   (gY (src.seed.mapped i) src.seed.aJ v (le_iSup src.seed.mapped i)).trans
     (src.seed.f5 v)
 refine bD.place av.a0 (b1 n S hp hb) (a1 n S hp hb)
   (a2 n S) (aM n (univ\S).card) (aD n S hp hb) (c2 n S hp hb)
   (aS (hb:=hb) av) hr.color (src.seed.split i) (src.oddEnds i) (src.seed.embed i)
   s (n/50) hr.nextSubset ax ?_ hr.before hr.proper hr.allSlotsOutside ?_
   (cF _) (cF _) hr.evenSlotCard hr.nextSlotCard
   (ka hb) hr.currentSafe (filter_subset _ _) ?_ hr.highDisjoint aX le_rfl ?_
   bm aY (f9 (src.oddSize i).first) (f9 (src.oddSize i).second)
   ?_ ?_ ?_ ?_ ?_
 · simpa only [aq,add_comm] using hr.outsideCard
 · exact hr.allSlotsCard.trans_le (by rw [aq])
 · exact hr.highCard.trans (by rw [aq])
 · intro v
   simpa only [b2] using hr.degree v
 · intro v _
   change a9 (src.seed.mapped i) v≤1
   exact bs v
 · exact src.seed.within i
 · exact src.seed.covers i
 · exact src.seed.only_reserve i
 · exact src.seed.reserve_mem i
end Erdos743.gP
namespace Erdos743.dx
open Finset SimpleGraph aO aE
open scoped Classical BigOperators
variable {n s r q m:ℕ} {H:SimpleGraph (Fin n)}
structure fP (W:Fin (q+3)→Finset (Fin n)) (X:Finset (Fin n)) (s:ℕ):Prop where
 mass: (∑i,(W i).card)≤ s
 disjoint:Pairwise fun i j=>Disjoint (W i) (W j)
 order:∀i,∀v∈W i,∀x∈X,v<x
private theorem classes {S:Finset (Fin r)} (hs:S.card=s) (aX:s≤n)
   (a1:Finset (Fin n)) (aq:a1⊆ar n 0 s) (c:Fin n→Fin (q+3))
   (W:Fin (q+3)→Finset (Fin n)) (hW:∀j,W j⊆cls a1 c j):
   fP W (a2 n S) s:=by
 have av:Pairwise fun i j=>Disjoint (W i) (W j):=by
   intro i j hij
   exact Finset.disjoint_left.mpr fun v hi hj=>
     hij ((bk.mp (hW i hi)).2.symm.trans (bk.mp (hW j hj)).2)
 have aA:univ.biUnion W⊆ar n 0 s:=by
   intro v hv
   obtain ⟨j,_,hj⟩:=mem_biUnion.mp hv
   exact aq (bk.mp (hW j hj)).1
 refine ⟨?_,av, ?_⟩
 · rw [←card_biUnion (fun i _ j _ ne=>av ne)]
   exact (card_le_card aA).trans_eq (by rw [bq 0 s aX,Nat.sub_zero])
 · intro i v hv x hx
   have aY:=(a4.mp (aq (bk.mp (hW i hv)).1)).2
   have ax:=(a4.mp hx).1
   rw [hs] at ax
   exact aY.trans_le ax
theorem iK {S:Finset (Fin r)} (hs:S.card=s) (aq:21*s≤n):
   aM n s⊆a2 n S∧ (aM n s).card≤20*s:=by
 refine ⟨?_, ?_⟩
 · intro v hv
   have h:=(a4.mp hv).1
   exact a4.mpr ⟨by omega,v.isLt⟩
 · rw [aM,bq _ _ le_rfl]
   omega
open b9 in
noncomputable def jk [DecidableRel H.Adj]
   (S:Finset (Fin r)) (hs:S.card=s) (av:a3.D*s≤n)
   (hn:2*a3.L≤n) (bs:q+3≤ s)
   {W E ai B K a1:Finset (Fin n)}
   (p:cD W (a2 n S) E ai B K m)
   {c:Fin n→Fin (q+3)} (bz:a1⊆ar n 0 s)
   (aq:Fin (q+3)→Finset (Fin n)) (bm:∀j,aq j⊆cls a1 c j)
   (aY:univ.biUnion aq=W\ (E∪ai))
   (aA:bc H (W\ (E∪ai)) p.Aminus)
   (aX:∀j,iY H (aq j)) (ax:b8.ji H s (univ.biUnion aq)):
   Host H s (q+3):=
 let hc:=classes hs (by dsimp [a3.D] at av;omega) a1 bz c aq bm
 {
 W:=aq
 X:=p.Xminus
 Xall:=a2 n S
 assist:=p.Aminus
 slots:=aM n s
 nlarge:=hn
 scale:=av
 classes:=bs
 class_mass:=hc.mass
 disjoint_classes:=hc.disjoint
 X_subset:=p.bulk_subset
 assist_subset:=p.reserve_available
 assist_card:=p.reserve_card
 slots_subset:=(iK hs (by dsimp [a3.D] at av;omega)).1
 slots_card:=(iK hs (by dsimp [a3.D] at av;omega)).2
 order:=hc.order
 degree:=by simpa only [b2] using ax.degree
 edges:=by simpa only [br] using ax.edges
 assist_cross:=by
   intro j w hw a ha he
   exact aA a ha w (Or.inl (aY▸mem_biUnion.mpr ⟨j,mem_univ j,hw⟩)) he.symm
 assist_independent:=fun a ha b hb=>aA a ha b (Or.inr hb)
 coloring:=fun j=>Classical.choice (aX j).colorable
 least_isolated:=fun j=> (aX j).first_isolated
 early_degree:=by
   intro j v hv
   simpa only [b2] using ax.an v (mem_biUnion.mpr ⟨j,mem_univ j,hv⟩)
 }
theorem gW {k:ℕ} {T:SimpleGraph (Fin k)}
   (D:ab.a8 T) (f:a7 D↪Fin n)
   (h₁:D.first.card≤4*s) (h₂:D.second.card≤4*s):
   (a0 D f).card≤8*s:=by
 have hb: (a0 D f).card≤D.first.card+D.second.card:=by
   simpa [a0] using card_union_le D.first D.second
 omega
end Erdos743.dx
namespace Erdos743.iR
open Finset SimpleGraph bw d1 aE aO du aH
open scoped Classical
variable {n s h b:ℕ} {S:Finset (Fin (2*s))} {hp: (univ\S).card=2*h+1}
variable {U:aR} {hb:b<h} (src:eo n s h S hp U)
variable (old:aI hp U src.seed b hb.le) (hr:fF (hb:=hb) old)
variable (P:bD.dy old.a0 (b1 n S hp hb) (a1 n S hp hb) (a2 n S)
 (aM n (univ\S).card) (aD n S hp hb) (c2 n S hp hb) (aS (hb:=hb) old) hr.color
 (src.seed.split ⟨b,hb⟩) (src.oddEnds ⟨b,hb⟩) (src.seed.embed ⟨b,hb⟩))
structure Data where
 even:cD (b1 n S hp hb) (a2 n S) (a0 _ P.even.combined) (c7 (a1 n S hp hb) hr.color) (aD n S hp hb)
   (aP _ P.even.combined) (src.seed.split ⟨b,hb⟩).remainder.card
 odd:cD (a1 n S hp hb) (a2 n S) (a0 _ P.odd.combined) (cw (a1 n S hp hb) hr.color) (c2 n S hp hb)
   (aP _ P.odd.combined) (src.oddEnds ⟨b,hb⟩).remainder.card
 evenCover:univ.biUnion (mE (a1 n S hp hb) hr.color)=b1 n S hp hb\ (a0 _ P.even.combined∪c7 (a1 n S hp hb) hr.color)
 oddCover:univ.biUnion (mR (a1 n S hp hb) hr.color)=a1 n S hp hb\ (a0 _ P.odd.combined∪cw (a1 n S hp hb) hr.color)
lemma ep (hc:S.card=s) (oh:s=2*h+1) (aq:a3.D*s≤n):Nonempty (Data src old hr P):=by
 let i:Fin h:=⟨b,hb⟩
 have pc: (univ\S).card=s:=hp.trans oh.symm
 have eqn:=hc.trans pc.symm
 have ax:2*s≤n:=by dsimp [a3.D] at aq;omega
 have av:20*(univ\S).card≤n:=by dsimp [a3.D] at aq;omega
 obtain ⟨a₁,a₂⟩:=b8.gn src.seed eqn (by omega) i
 obtain ⟨bz,b₂⟩:=b8.iz (src.oddSize i)
 have aX:=dx.gW (src.seed.split i) P.even.combined
   (s:=S.card) (by dsimp [i] at a₁⊢;omega) a₂
 have aY:=dx.gW (src.oddEnds i) P.odd.combined (s:=S.card)
   (by rwa [hc]) (by rwa [hc])
 have aA (E:Finset (Fin n)) (hE:E.card≤8*S.card) (l:ℕ) (hl:l≤S.card):
     E.card+16+l≤ (a2 n S).card:=by
   rw [a2,bq _ _ le_rfl];dsimp [a3.D] at aq;omega
 have bm:=eN (a1 n S hp hb) hr.color
 have bs:=eQ (a1 n S hp hb) hr.color
 obtain ⟨⟨e⟩,ce⟩:=aO.ep av (aH.even hp i) (src.seed.split i) P.even.combined (2*b+1)
   (gk hb) (by simpa only [Fintype.card_fin] using mF (n:=n) (S:=S) (hp:=hp) hb ax)
   P.evenImage P.evenCovers (gA hr.nextSubset)
   (bm.trans hr.nextSubset) (kC _ _)
   ((cF _).trans hr.allSlotsOutside) P.evenPins P.evenUsed (aA _ aX _ (by omega))
 obtain ⟨⟨o⟩,co⟩:=aO.ep av (aH.next hp i) (src.oddEnds i) P.odd.combined (2*b+2)
   (eG hb) (by simpa only [Fintype.card_fin] using mK (n:=n) (S:=S) (hp:=hp) hb ax)
   P.oddImage P.oddCovers gH bs (kO _ _)
   ((cF _).trans hr.allSlotsOutside)
   P.oddPins P.oddUsed (aA _ aY _ (by omega))
 exact ⟨⟨e,o,kp _ _ _ _ hr.nextSubset ce,kG _ _ _ co⟩⟩
end Erdos743.iR
namespace Erdos743.fM
open SimpleGraph
open scoped BigOperators Classical
variable {V:Type*} [Fintype V] (T:SimpleGraph V)
lemma fH (ht:T.IsTree) (S:Set V) (hs:S.Nonempty)
   (aq:∀v∉S,T.degree v=1): (T.induce S).IsTree:=by
 let _:Nonempty S:=hs.to_subtype
 refine { preconnected:=ht.preconnected.induce_of_degree_eq_one ?_,isAcyclic:=ht.isAcyclic.induce S}
 intro v hv x hx y hy
 exact (degree_eq_one_iff_existsUnique_adj.mp (aq v hv)).unique hx hy
theorem kg (ht:T.IsTree) (hn:3≤Fintype.card V) {v w:V} (e:T.Adj v w)
   (hv:T.degree v=1) (hw:T.degree w=1):False:=by
 classical
 have all: (Finset.univ:Finset V)⊆ {v,w}:=by
   intro x _
   change x∈ ({v,w}:Finset V)
   simp only [Finset.mem_insert,Finset.mem_singleton]
   have path:=(reachable_iff_reflTransGen ..).mp (ht.preconnected v x)
   induction path with
   | refl=>exact Or.inl rfl
   | tail _ h ih=>
     rcases ih (Finset.mem_univ _) with rfl | rfl
     · exact Or.inr ((degree_eq_one_iff_existsUnique_adj.mp hv).unique h e)
     · exact Or.inl ((degree_eq_one_iff_existsUnique_adj.mp hw).unique h e.symm)
 have h:=(Finset.card_le_card all).trans (Finset.card_insert_le ..)
 simp only [Finset.card_univ,Finset.card_singleton] at h;omega
end Erdos743.fM
namespace Erdos743.fc
open SimpleGraph Set bG bA
open scoped Classical BigOperators
variable {U V:Type*} {T:SimpleGraph U} {G:SimpleGraph V} {A S:Set U}
structure cB (T:SimpleGraph U) (A S:Set U) (aq:ℕ) where
 leaves:Finset S
 card_leaves:leaves.card=aq
 nonconnector:∀l:leaves,l.val.val∈bg T A S
 parent:leaves→c4.Core leaves
 dA:∀l:leaves,T.Adj l.val.val (parent l).val.val
namespace cB
variable {ell:ℕ} (D:cB T A S ell)
abbrev Core:=c4.Core D.leaves
abbrev ej:SimpleGraph D.Core:=(T.induce S).induce {x | x∉D.leaves}
@[simp] lemma i5:Fintype.card D.leaves=ell:=by
 rw [Fintype.card_coe,D.card_leaves]
lemma md {x:D.Core} {l:D.leaves} (h:T.Adj x.val.val l.val.val):
   x=D.parent l:=by
 obtain ⟨p,hp,hu⟩:=(D.nonconnector l).2.2
 exact Subtype.ext (Subtype.ext ((hu _ h.symm).trans (hu _ (D.dA l)).symm))
lemma kX [Fintype S] (l:D.leaves): (T.induce S).degree l.val=1:=
 SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
   (((eC T l.val).mp (D.nonconnector l)).2)
lemma fH [Fintype S] (hT: (T.induce S).IsTree):D.ej.IsTree:=by
 obtain ⟨v⟩:=hT.connected.nonempty
 have core: {x:S | x∉D.leaves}.Nonempty:=by
   by_cases hv:v∈D.leaves
   · exact ⟨_,(D.parent ⟨v,hv⟩).property⟩
   · exact ⟨v,hv⟩
 apply fM.fH (T.induce S) hT _ core
 intro x hx
 exact D.kX ⟨x,Classical.not_not.mp hx⟩
lemma mA [Fintype S]:Fintype.card D.Core≤Fintype.card S:=
 Fintype.card_le_of_injective (Subtype.val:D.Core→S) Subtype.val_injective
def fG:markedBoundary T A S↪D.Core where
 toFun x:=⟨⟨x.val,bO T A S x.property⟩,fun h=> (D.nonconnector ⟨_,h⟩).2.1 x.property⟩
 inj' _ _ eq:=Subtype.ext (congrArg (fun z:D.Core=>z.val.val) eq)
end cB
theorem choose [Fintype S] (hT: (T.induce S).IsTree) (hS:3≤Fintype.card S)
   {av:ℕ} (aX:av≤aB T A S):Nonempty (cB T A S av):=by
 classical
 let B:Set S:=(Subtype.val:S→U)⁻¹' bg T A S
 have hB:B.ncard=aB T A S:=by
   exact Set.ncard_preimage_of_injective_subset_range Subtype.val_injective (fun v hv=> ⟨⟨v,hv.1⟩,rfl⟩)
 obtain ⟨L,aA,hL⟩:=Finset.exists_subset_card_eq
   (show av≤B.toFinset.card by rwa [←Set.ncard_eq_toFinset_card' B,hB])
 have ax (l:L):l.val.val∈bg T A S:=
   (show l.val∈B from Set.mem_toFinset.mp (aA l.property))
 have aq (l:L): (T.induce S).degree l.val=1:=
   SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
     (((eC T l.val).mp (ax l)).2)
 choose p hp using fun l:L=> (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (aq l)).exists
 let parent (l:L):c4.Core L:=⟨p l,fun h=>
   fM.kg (T.induce S) hT hS (hp l) (aq l) (aq ⟨p l,h⟩)⟩
 exact ⟨⟨L,hL,ax,parent,hp⟩⟩
theorem lf [Fintype V] {aq:ℕ} (D:cB T A S aq)
   (c:Partial T G (markedBoundary T A S)) (W Y:Set V)
   (hW:W.ncard=aq) (av:Disjoint W Y)
   (f:D.Core↪V) (hf:range f⊆Y)
   (ax:∀⦃a b⦄,D.ej.Adj a b→G.Adj (f a) (f b))
   (aX:∀x:markedBoundary T A S,f (D.fG x)=c.map x)
   (g:D.leaves↪V) (hg:∀l,g l∈W)
   (aA:∀l,G.Adj (f (D.parent l)) (g l)):
   ∃F:Partial T G S,F.b7 c (bO T A S)∧
     range F.map⊆W∪Y∧W⊆range F.map∧
     ∀x,F.map x∈W→x.val∈bg T A S:=by
 classical
 have cross (l:D.leaves) (x:D.Core) (e: (T.induce S).Adj l.val x.val):
     G.Adj (g l) (f x):=by
   rw [D.md e.symm]
   exact (aA l).symm
 have indep (l r:D.leaves) (e: (T.induce S).Adj l.val r.val):False:=by
   have u:=(D.nonconnector l).2.2
   have eq:=u.unique (D.dA l) e
   exact (D.parent l).property (Subtype.ext eq▸r.property)
 obtain ⟨F,hF,hL,edge⟩:=c4.join (T.induce S) G D.leaves f g
   (fun l h=>Set.disjoint_left.mp av (hg l) (hf h)) ax cross indep
 refine ⟨⟨F,edge⟩,fun x=> (hF (D.fG x)).trans (aX x), ?_, ?_, ?_⟩
 · rintro _ ⟨x,rfl⟩
   by_cases hx:x∈D.leaves
   · exact Or.inl (hL ⟨x,hx⟩▸hg ⟨x,hx⟩)
   · exact Or.inr (hF ⟨x,hx⟩▸hf (mem_range_self (⟨x,hx⟩:D.Core)))
 · intro w hw
   have hc:W.toFinset.card=Fintype.card D.leaves:=by
     rw [←Set.ncard_eq_toFinset_card' W,hW,D.i5]
   obtain ⟨l,hl⟩:=c4.covers g W.toFinset hc
     (fun l=>Set.mem_toFinset.mpr (hg l)) w (Set.mem_toFinset.mpr hw)
   exact ⟨l.val,(hL l).trans hl⟩
 · intro x hx
   by_cases h:x∈D.leaves
   · exact D.nonconnector ⟨x,h⟩
   · exact (Set.disjoint_left.mp av hx
       (hF ⟨x,h⟩▸hf (mem_range_self (⟨x,h⟩:D.Core)))).elim
theorem lQ [Finite U] {I:Type*} [Fintype I] {m:I→ℕ} {n:ℕ}
   (L:bn T A n m) [Fintype L.F₂] (hT:T.IsTree) (hn:3000≤n)
   {aq:ℕ} (av:aq≤aB T A L.F₂):
   (T.induce L.F₂).IsTree∧
     4*Fintype.card L.F₂≤n∧ (markedBoundary T A L.F₂).ncard≤2∧
     Nonempty (cB T A L.F₂ aq):=by
 have hc:Fintype.card L.F₂=L.F₂.ncard:=
   Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)
 have h₁:=L.size₂.1
 have h₂:=L.size₂.2
 change n≤1000*L.F₂.ncard at h₁
 change 100*L.F₂.ncard≤n at h₂
 have ht: (T.induce L.F₂).IsTree:=
   ⟨L.pieces.connected 1,hT.isAcyclic.induce _⟩
 have hs:3≤Fintype.card L.F₂:=by omega
 exact ⟨ht,by omega,L.pieces.a5 1,choose ht hs av⟩
end Erdos743.fc
namespace Erdos743.iO
open SimpleGraph
variable {U:Type*} {T:SimpleGraph U} {A:Set U}
theorem lO [Finite U] {n s k:ℕ} {H:SimpleGraph (Fin n)}
   [DecidableRel H.Adj] (h:b9.Host H s k) (hT:T.IsTree):
   b9.iD h T A:=by
 classical
 intro L bs _ av c W Y aq hW hY aY hc aX
 have hn:3000≤Fintype.card (Fin n):=by
   have hl:=h.nlarge
   norm_num [a3.L] at hl
   rw [Fintype.card_fin]
   omega
 let :Fintype L.F₂:=Fintype.ofFinite _
 obtain ⟨ht,size,marks,⟨D⟩⟩:=fc.lQ L hT hn hW
 let B:=(Y∩ (h.assist:Set (Fin n))).toFinset
 have three:3≤B.card:=av▸Finset.card_le_card (show bs⊆B from fun _ hv=>Set.mem_toFinset.mpr (aX hv))
 have aA:∀u∈B,∀v∈B,u≠v→Hᶜ.Adj u v:=fun u hu v hv ne=>
   ⟨ne,h.assist_independent u (Set.mem_toFinset.mp hu).2 v (Set.mem_toFinset.mp hv).2⟩
 have sep:Disjoint W Y:=Set.disjoint_left.mpr fun _ hw hy=>Set.disjoint_left.mp h.i8 (aq hw) (h.X_subset (hY hy))
 have aT (x) (hx:x∈B) (w) (hw:w∈W.toFinset):Hᶜ.Adj x w:=by
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (aq (Set.mem_toFinset.mp hw))
   have hb:=Set.mem_toFinset.mp hx
   exact ⟨(h.order i w hi _ (h.X_subset (hY hb.1))).ne.symm,fun adj=>h.assist_cross i w hi _ hb.2 adj.symm⟩
 have ax:Fintype.card D.Core+3*(n/50)+2*(n/50)≤Y.toFinset.card:=by
   rw [←Set.ncard_eq_toFinset_card'];have :=D.mA
   have cb:=size.trans_eq (Fintype.card_fin n)
   have ck:5*n≤6*Y.ncard:=by simpa only [Fintype.card_fin] using aY
   omega
 have bz:=bx.i4 D.ej Hᶜ H Y.toFinset W.toFinset 3 (n/50)
   (fun x y ne=> (em (H.Adj x y)).symm.imp_left fun nh=> ⟨ne,nh⟩) h.degree
   (Finset.disjoint_left.mpr fun v hy hw=>Set.disjoint_left.mp sep (Set.mem_toFinset.mp hw) (Set.mem_toFinset.mp hy))
   (by omega) (fun _=>ax)
 let C:=bG.markedBoundary T A L.F₂
 let _:Fintype C:=Fintype.ofFinite _
 have bm:Fintype.card C+1≤3:=by
   rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq];change C.ncard≤2 at marks;omega
 obtain ⟨f,keep,bK,fe,g,bB,ge⟩:=e8.ek D.ej (D.fH ht) Hᶜ Y.toFinset W.toFinset B 3 bz
   D.parent ((Set.ncard_eq_toFinset_card' W).symm.trans D.i5.symm)
   D.fG c.map (fun i=>Set.mem_toFinset.mpr (hc (Set.mem_range_self i))) bm three
   (fun _ hx=>Set.mem_toFinset.mpr (Set.mem_toFinset.mp hx).1) aA aT
 exact fc.lf D c W Y rfl sep f (fun _ ⟨x,eq⟩=>eq▸Set.mem_toFinset.mp (bK x)) fe
   keep g (fun l=>Set.mem_toFinset.mp (bB l)) ge
end Erdos743.iO
namespace Erdos743.dP
open Finset SimpleGraph bw aE aO aH bI
open scoped Classical
variable {n s k t j:ℕ} {T:SimpleGraph (Fin k)}
variable {H:SimpleGraph (Fin n)} [DecidableRel H.Adj]
abbrev cN (D:ab.a8 T):=T.induce (D.remainder:Set (Fin k))
def cC (D:ab.a8 T):Set D.remainder:=
 {x | x.val∈a7 D}
private def d8 (D:ab.a8 T):cC D↪a7 D:=
 ⟨fun x=> ⟨x.val.val,x.property⟩,
   fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun z:a7 D=>z.val) h))⟩
private theorem e7 (D:ab.a8 T) (x:cC D):
   d8 D x∈aT D:=by
 have h:=mem_inter.mpr ⟨x.property,x.val.property⟩
 rw [dJ D] at h
 obtain ⟨y,hy,he⟩:=mem_image.mp h
 exact (show y=d8 D x from Subtype.ext he)▸hy
private theorem mS (D:ab.a8 T): (cC D).ncard≤2:=by
 let e:cC D↪aT D:=⟨fun x=> ⟨d8 D x,e7 D x⟩,
   fun _ _ h=> (d8 D).injective (congrArg Subtype.val h)⟩
 rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
 have hc:=Fintype.card_le_of_injective e e.injective
 rw [Fintype.card_coe] at hc
 exact hc.trans ((card_insert_le _ _).trans_eq (by simp))
private def ek (D:ab.a8 T) (f:a7 D↪Fin n)
   (H:SimpleGraph (Fin n))
   (aq:∀u∈aP D f,∀v∈aP D f,¬H.Adj u v):
   bA.Partial (cN D) Hᶜ (cC D) where
 map:=(d8 D).trans f
 adj:=fun {x y} h=> ⟨fun he=>h.ne (((d8 D).trans f).injective he |>congrArg Subtype.val),
   aq _ (mem_map.mpr ⟨_,e7 D x,rfl⟩) _ (mem_map.mpr ⟨_,e7 D y,rfl⟩)⟩
structure Result (D:ab.a8 T) (f:a7 D↪Fin n) (host:b9.Host H t j) where
 aT:bA.Partial (cN D) Hᶜ (cC D)
 output:b9.Output host (cN D) aT
 pieces:ak (n:=n) D
 rem:pieces.remainder=output.map
 fst:pieces.first=(b5 D).trans f
 snd:pieces.second=(ba D).trans f
lemma Result.jg {D:ab.a8 T} {f:a7 D↪Fin n} {host:b9.Host H t j}
   (r:Result D f host):r.pieces.bH≤Hᶜ:=by
 rw [ak.bH,r.rem]
 rintro _ _ ⟨_,_x,_y,h,rfl,rfl⟩
 exact r.output.adj h
lemma place (S:Finset (Fin (2*s))) (i:bP.aw S) (U:aR)
   (D:ab.a8 (U (kind n S i))) (f:a7 D↪Fin n)
   (host:b9.Host H t j) {W E X B:Finset (Fin n)}
   (aG:cD W X (a0 D f) E B (aP D f) D.remainder.card)
   (classes:univ.biUnion host.W=W\ (a0 D f∪E))
   (hx:host.X=aG.Xminus) (ha:host.assist=aG.Aminus)
   (aq:t=s) (hs:0<s) (ax: (U (kind n S i)).IsTree∧
     (bE.b3 (U (kind n S i))).card≤n/a3.L)
   (h₁:D.first.card≤4*s+2) (h₂:D.second.card≤4*s):Nonempty (Result D f host):=by
 obtain ⟨lo,hi⟩:=b8.kh (n:=n) S (s:=s) rfl i
 obtain ⟨span,-,aX⟩:=b8.kI D f ax.1
   (ax.2.trans (Nat.le_add_right _ 2)) (aq▸hs) host.scale host.nlarge
   (by simpa only [Fintype.card_fin,aq] using lo) (by simpa using hi)
   (by rwa [aq]) (by rwa [aq])
 have av:aP D f⊆host.assist:=ha.symm▸aG.pins_kept
 let e:=ek D f H (fun u hu v hv=>host.assist_independent u (av hu) v (av hv))
 have he:Set.range e.map⊆ (host.assist:Set (Fin n)):=by
   rintro _ ⟨x,rfl⟩
   exact av (mem_map.mpr ⟨_,e7 D x,rfl⟩)
 have an:host.an=(↑(W\ (a0 D f∪E)):Set (Fin n)):=by
   rw [←classes]
   ext x
   simp [b9.Host.an,b9.Host.blocks]
 obtain ⟨o⟩:=b9.kU host _ D.cN (mS D) e he span
   (by rw [an,←Finset.coe_union,Set.ncard_coe_finset,hx,aG.exact_size]
       exact (Fintype.card_coe _).symm.trans Nat.card_eq_fintype_card.symm)
   aX (iO.lO host D.cN)
 let x₁:cC D:=⟨bI.f2 D,(cA D).property⟩
 let x₂:cC D:=⟨bI.eX D,(cz D).property⟩
 have h₁:f (cA D)=o.map (bI.f2 D):=(o.extends_seed x₁).symm
 have h₂:f (cz D)=o.map (bI.eX D):=(o.extends_seed x₂).symm
 have aY:Set.range f∩Set.range o.map⊆ {f (cA D),f (cz D)}:=by
   intro v hv
   have aA:=hv.2
   rw [o.range_eq,an,hx,←Finset.coe_union] at aA
   have hm:=mem_inter.mpr ⟨aA,(d2 _ _).mpr hv.1⟩
   rw [aG.no_other_overlap] at hm
   simpa [aP,aT] using hm
 obtain ⟨p,hr,hf,hg⟩:=bI.join f o.map h₁ h₂ aY
 exact ⟨⟨e,o,p,hr,hf,hg⟩⟩
end Erdos743.dP
namespace Erdos743.ez
open SimpleGraph Finset bw aH aE bl bu
open aV.aU (cM a9)
open scoped Classical
variable {n r h b:ℕ} {S:Finset (Fin r)} {hp: (univ\S).card=2*h+1}
variable {U:aR} {seed:Initial n S hp U} {hb:b≤h}
abbrev threshold (n:ℕ):=n/100-2*(n/a3.L)
noncomputable abbrev cn (g:aI hp U seed b hb):=
 cP g.a0 (a2 n S) (threshold n)∪aC n S (b+1)
lemma lG (hn:2*a3.L≤n):n≤200*threshold n:=by
 apply gM
 dsimp [a3.L] at hn⊢;omega
lemma mH (g:aI hp U seed b hb) {s:ℕ} (hs:s=2*h+1)
   (aq:a3.D*s≤n):
   Disjoint (cP g.a0 (a2 n S) (threshold n)) (aC n S b):=by
 exact g5 _ _ _ (2*b+1) _
   (a3.gD (by omega :0<s) aq (show 2*b+1≤ s by omega)) g.reserveF6
lemma kP (hp: (univ\S).card=2*h+1)
   (hs:S.card=2*h+1) (aq:21*(2*h+1)≤n):
   aC n S b⊆a2 n S:=by
 intro v hv
 have bound:=(a4.mp hv).1
 change n-20*(univ\S).card+20*(2*b+1)≤v.val at bound
 exact a4.mpr ⟨by omega,v.isLt⟩
lemma ir (i:Fin (univ\S).card) (lo:2*b+1≤ i.val) (hi:i.val<2*b+3):
   slots n (univ\S).card i⊆aC n S b∧Disjoint (aC n S (b+1)) (slots n (univ\S).card i):=by
 refine ⟨?_,disjoint_left.mpr ?_⟩
 · intro v hv
   have w:=(a4.mp hv).1
   change n-20*(univ\S).card+20*i.val≤v.val at w
   apply a4.mpr;exact ⟨by omega,v.isLt⟩
 · intro v hv hs
   have l:=(a4.mp hv).1;have u:=(a4.mp hs).2
   change n-20*(univ\S).card+20*(2*(b+1)+1)≤v.val at l
   change v.val<n-20*(univ\S).card+20*i.val+20 at u
   omega
lemma my (g:aI hp U seed b hb) {s:ℕ} (hs:s=2*h+1)
   (av:a3.D*s≤n)
   (i:Fin (univ\S).card) (lo:2*b+1≤ i.val) (hi:i.val<2*b+3):
   Disjoint (cn g) (slots n (univ\S).card i):=by
 obtain ⟨now,aq⟩:=ir (n:=n) i lo hi
 exact Finset.disjoint_union_left.mpr ⟨(mH g hs av).mono_right now,aq⟩
lemma mX (g:aI hp U seed b hb) (A B:SimpleGraph (Fin n))
   (ax:∀v,ah A (a2 n S) v+ah B (a2 n S) v≤2*(n/a3.L)+4)
   (right :∀w∈ar n 0 S.card,a9 (A⊔B) w≤2)
   (aq:∀v∈cn g,ah (A\g.a0) (a2 n S) v≤2)
   (av:∀v∈cn g,ah (B\g.a0) (a2 n S) v≤2):
   (∀v,ah (g.a0⊔A⊔B) (a2 n S) v≤n/100+2*(2*(b+1)+1))∧
   (∀v∈aC n S (b+1),ah (g.a0⊔A⊔B) (a2 n S) v≤n/200+2*(2*(b+1)+1)):=by
 let F:=(A⊔B)\g.a0
 let X:=a2 n S
 have step (v):ah (g.a0⊔A⊔B) X v≤ah g.a0 X v+ah F X v:=by
   rw [show g.a0⊔A⊔B=g.a0⊔F by rw [sup_assoc,sup_sdiff_self]]
   exact dh ..
 have small (v) (hv:v∈cn g):ah F X v≤4:=by
   dsimp only [F];rw [sup_sdiff]
   exact (dh ..).trans (Nat.add_le_add (aq v hv) (av v hv))
 refine ⟨fun v=> (step v).trans ?_,fun v hv=> (step v).trans ?_⟩
 · have prev:=g.globalF6 v
   change ah g.a0 X v≤_ at prev
   have bound:ah F X v≤ah (A⊔B) X v:=eU sdiff_le X v
   by_cases an:v.val<S.card
   · have r:=(i7 (A⊔B) X v (fun w hw=>an.trans_le (a4.mp hw).1)).trans
       (right v (a4.mpr ⟨Nat.zero_le _,an⟩))
     omega
   · by_cases hi:threshold n≤ah g.a0 X v
     · have z:=small v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a4.mpr ⟨by omega,v.isLt⟩,hi⟩))
       omega
     · have z:=bound.trans ((dh ..).trans (ax v))
       dsimp only [threshold,a3.L] at hi z
       omega
 · have prev:=g.reserveF6 v (iB (by omega :b≤b+1) hv)
   have z:=small v (Finset.mem_union_right _ hv)
   change ah g.a0 X v≤_ at prev
   omega
end Erdos743.ez
namespace Erdos743.j6
open ab bw aE ez SimpleGraph bl bu
open scoped Classical
variable {n r h b k t m:ℕ} {S:Finset (Fin r)} {hp: (Finset.univ\S).card=2*h+1}
variable {U:aR} {seed:Initial n S hp U} {hb:b≤h}
variable {T:SimpleGraph (Fin k)} {D:a8 T}
lemma ay (g:aI hp U seed b hb) (hn:2*a3.L≤n)
   (sc:S.card=2*h+1) (ax:21*(2*h+1)≤n)
   {H:SimpleGraph (Fin n)} [DecidableRel H.Adj] (sub:g.a0≤H)
   (host:b9.Host H t m) {A:Set D.remainder}
   {e:bA.Partial (T.induce (D.remainder:Set _)) Hᶜ A}
   (out:b9.Output host _ e) (p:bI.ak (n:=n) D) (aA:p.remainder=out.map)
   (an:host.an⊆ (ar n 0 S.card:Set (Fin n)))
   (slots:aC n S (b+1)⊆host.slots) (assist:Disjoint (cn g) host.assist)
   (second:Disjoint (Set.range p.second) (cn g:Set (Fin n)))
   (first:p.bd≤g.a0∨Disjoint (Set.range p.first) (cn g:Set (Fin n))):
   ∀v∈cn g,ah (p.glued.mapped\g.a0) (a2 n S) v≤2:=by
 intro v hv
 have rem: (p.glued.mapped\g.a0).neighborSet v⊆p.bH.neighborSet v:=by
   intro y hy
   obtain ⟨edge,unused⟩:=(sdiff_adj ..).mp hy
   rw [p.bF] at edge
   rcases edge with (hf | hs) | hr
   · exact (first.elim (fun aY=>unused (aY hf)) (fun aX=>Set.disjoint_left.mp aX (cm hf) hv)).elim
   · exact (Set.disjoint_left.mp second (cm hs) hv).elim
   · exact hr
 apply (ch ..).trans
 rw [b2]
 apply (Set.ncard_le_ncard rem).trans
 rw [bI.ak.bH,aA]
 by_cases aq:v∈Set.range out.map
 · obtain ⟨x,rfl⟩:=aq
   rw [neighborSet_map,Set.ncard_image_of_injective _ out.map.injective]
   apply (out.marked_degree x ?_).le
   have av:out.map x∈a2 n S:=(Finset.mem_union.mp hv).elim
     (fun h=> (Finset.mem_filter.mp h).1) (fun h=>kP hp sc ax h)
   have loc:=out.range_eq▸Set.mem_range_self (f:=out.map) x
   have hx:=loc.resolve_left (fun h=> (a4.mp (an h)).2.not_ge (a4.mp av).1)
   simp only [Finset.mem_coe,b9.Host.a5,cJ.dz,Fintype.card_fin,b2]
   refine ⟨hx,fun ha=>Finset.disjoint_left.mp assist hv ha, ?_⟩
   rcases Finset.mem_union.mp hv with hi | hl
   · left
     have hd:=ch H (a2 n S) (out.map x)
     rw [b2] at hd
     exact (lG hn).trans (Nat.mul_le_mul_left 200
       (((Finset.mem_filter.mp hi).2.trans (eU sub _ _)).trans hd))
   · exact Or.inr (slots hl)
 · rw [show ((T.induce (D.remainder:Set _)).map out.map).neighborSet v= ∅ from
     Set.eq_empty_iff_forall_notMem.mpr fun _ edge=>aq (cm edge),Set.ncard_empty]
   decide
end Erdos743.j6
namespace Erdos743.bY
open SimpleGraph Finset ab bI aO bA
open aV.aU
open scoped Classical
variable {k n q:ℕ} {T:SimpleGraph (Fin k)} {D:a8 T}
theorem gq {U:Type*} (A:SimpleGraph U) (f:U↪Fin n)
   (v:Fin n) (hv:v∉Set.range f):a9 (A.map f) v=0:=
 cp fun _ h=>hv (cm h)
variable (p:ak (n:=n) D)
def d7:Finset (Fin n):=univ.image p.first∪univ.image p.second
theorem f6 {v:Fin n}:v∈d7 p↔v∈Set.range p.first∨v∈Set.range p.second:=by
 simp [d7,Set.mem_range]
theorem gu (f:a7 D↪Fin n)
   (h₁:p.first=(b5 D).trans f) (h₂:p.second=(ba D).trans f):
   d7 p=a0 D f:=by
 rw [d7,h₁,h₂,(⟨f⟩:bD.Joined D).e6]
 simp only [bD.image,map_eq_image]
private theorem jN {v:Fin n} (h:v∈Set.range p.first)
   (hc:v≠p.first D.firstRoot):v∉Set.range p.second∧v∉Set.range p.remainder:=by
 obtain ⟨a,rfl⟩:=h
 constructor
 · rintro ⟨b,hb⟩
   have he:=p.mB a b hb.symm
   have ha:a.val∈D.second:=by rw [he];exact b.property
   have hi:=(Finset.mem_inter.mp (D.endsInter (Finset.mem_inter.mpr ⟨a.property,ha⟩))).1
   exact hc (congrArg p.first (Subtype.ext (Finset.mem_singleton.mp hi)))
 · rintro ⟨r,hr⟩
   have he:=p.mg a r hr.symm
   have ha:a.val∈D.remainder:=by rw [he];exact r.property
   have hi:=Finset.mem_inter.mpr ⟨a.property,ha⟩
   rw [D.firstInter] at hi
   exact hc (congrArg p.first (Subtype.ext (Finset.mem_singleton.mp hi)))
theorem l5 (aq a1:Finset (Fin n))
   (av: (↑(aq\a1):Set (Fin n))⊆Set.range p.first)
   (hc:p.first D.firstRoot∉aq):
   ∀v∈aq\a1,∀w,p.glued.mapped.Adj v w↔p.bd.Adj v w:=by
 intro v hv w
 have ho:=jN p (av hv) (fun h=>hc (h▸ (mem_sdiff.mp hv).1))
 rw [p.bF,SimpleGraph.sup_adj,SimpleGraph.sup_adj]
 constructor
 · rintro ((h | h) | h)
   · exact h
   · exact (ho.1 (cm h)).elim
   · exact (ho.2 (cm h)).elim
 · intro h
   exact Or.inl (Or.inl h)
structure ed (A:SimpleGraph (Fin n)) (W part ai aq:Finset (Fin n)):Prop where
 cap:∀v∈part,a9 A v≤ if v∈aq then 2 else 1
 omitted:∀v∈ai,a9 A v=0
 a2:∀v∈W,v∉part→a9 A v=0
theorem i6 (p:ak (n:=n) D) (f:a7 D↪Fin n)
   {W part ai ax covered X:Finset (Fin n)}
   {s t:ℕ} {H:SimpleGraph (Fin n)} [DecidableRel H.Adj]
   (h:b9.Host H s t) {A:Set D.remainder}
   {e:Partial (T.induce (D.remainder:Set _)) Hᶜ A}
   (o:b9.Output h (T.induce (D.remainder:Set _)) e)
   (aq:p.remainder=o.map)
   (h₁:p.first=(b5 D).trans f) (h₂:p.second=(ba D).trans f)
   (aG:univ.biUnion h.W=part\ (a0 D f∪ai))
   (aX:part⊆W) (bB:ai⊆W) (av:Disjoint W X) (hX:h.X⊆X)
   (aA:a0 D f⊆covered∪X) (aY:covered⊆part\ai)
   (bm:∀v∈covered,a9 (al D f) v≤1)
   (bK:∀j v,v∈h.W j→ (∀w∈h.W j,v≤w)→v∈ax):
   ed p.glued.mapped W part ai ax∧p.glued.image⊆ (part\ai)∪X:=by
 have an {v:Fin n} (hv:v∈h.an):v∈part\ (a0 D f∪ai):=by
   rw [←aG]
   simpa using hv
 have rem {v:Fin n} (hv:v∈Set.range p.remainder):v∈h.an∨v∈h.X:=by
   rwa [aq,o.range_eq] at hv
 have ck:=gu p f h₁ h₂
 have glued:=p.dR f h₁ h₂
 have inside:p.glued.image⊆ (part\ai)∪X:=by
   intro v hv
   change v∈ (p.glued.image:Set (Fin n)) at hv
   rw [p.image_eq] at hv
   rcases hv with he | hr
   · exact union_subset_union aY Subset.rfl (aA (ck▸ (f6 p).mpr he))
   · exact (rem hr).elim (fun h=>mem_union_left _ (mem_sdiff.mpr
       ⟨(mem_sdiff.mp (an h)).1,fun hd=> (mem_sdiff.mp (an h)).2 (mem_union_right _ hd)⟩))
       (fun h=>mem_union_right _ (hX h))
 have zero (v:Fin n) (hv:v∈W) (ha:v∉part\ai):
     a9 p.glued.mapped v=0:=by
   rw [p.glued.bF]
   apply gq
   rintro ⟨u,rfl⟩
   have hi:p.glued.embed u∈p.glued.image:=by
     rw [p.glued.image_eq];exact mem_image_of_mem _ (mem_univ _)
   exact (mem_union.mp (inside hi)).elim ha (Finset.disjoint_left.mp av hv)
 refine ⟨⟨?_,fun v hv=>zero v (bB hv) (fun h=> (mem_sdiff.mp h).2 hv),
   fun v hv hn=>zero v hv (fun h=>hn (mem_sdiff.mp h).1)⟩,inside⟩
 intro v hv
 have cb:v∉X:=Finset.disjoint_left.mp av (aX hv)
 have sum:=c3 (al D f) p.bH v
 rw [←glued] at sum
 refine sum.trans ?_
 by_cases hr:v∈Set.range p.remainder
 · have hC:=(rem hr).resolve_right fun hh=>cb (hX hh)
   have bz:v∉a0 D f:=fun he=> (mem_sdiff.mp (an hC)).2 (mem_union_left _ he)
   rw [b8.iw D f bz,Nat.zero_add]
   obtain ⟨u,rfl⟩:v∈Set.range o.map:=aq▸hr
   rw [ak.bH,aq,bD.gp]
   refine (o.right u hC).trans ?_
   unfold bU
   split
   · rename_i hl
     obtain ⟨j,hj,bs⟩:=hl
     simp [bK j _ hj bs]
   · split<;>decide
 · rw [ak.bH,gq _ p.remainder v hr,Nat.add_zero]
   exact (b8.gI D f W X covered av aA bm v (aX hv)).trans
     (by split<;>decide)
theorem jO (A B:SimpleGraph (Fin n)) (W aq a1:Finset (Fin n))
   (c:Fin n→Fin (q+3))
   (he:ed A W aq (c7 a1 c) (cw a1 c))
   (ho:ed B W a1 (cw a1 c) (c7 a1 c)):
   ∀v∈W,a9 (A⊔B) v≤2:=by
 intro v hv
 have bound {G:SimpleGraph (Fin n)} {P D S:Finset (Fin n)} (side:ed G W P D S):
     a9 G v≤ if v∈S then 2 else 1:=by
   by_cases hp:v∈P
   · exact side.cap v hp
   · rw [side.a2 v hv hp];exact Nat.zero_le _
 have ha:=bound he
 have hb:=bound ho
 have sum:=c3 A B v
 by_cases E:v∈c7 a1 c
 · simp only [if_pos E] at hb;have :=he.omitted v E;omega
 · by_cases O:v∈cw a1 c<;>simp_all [he.omitted,ho.omitted]<;>omega
theorem gO (f:a7 D↪Fin n) (W F R:Finset (Fin n))
   {s t:ℕ} {H:SimpleGraph (Fin n)} [DecidableRel H.Adj]
   (h:b9.Host H s t) {A:Set D.remainder}
   {e:Partial (T.induce (D.remainder:Set _)) Hᶜ A}
   (o:b9.Output h (T.induce (D.remainder:Set _)) e)
   (rem:p.remainder=o.map) (fst:p.first=(b5 D).trans f)
   (snd:p.second=(ba D).trans f)
   (aq:F⊆h.slots) (sep:Disjoint F R) (assist:h.assist⊆R)
   (used:a0 D f∩h.slots⊆R)
   (ax:Disjoint W h.Xall) (an:h.an⊆ (W:Set (Fin n))):
   aO.bc p.glued.mapped W F:=by
 have aN {v:Fin n} (hv:v∈F):v∈h.aN:=
   mem_sdiff.mpr ⟨aq hv,fun hh=>Finset.disjoint_left.mp sep hv (assist hh)⟩
 have av {v:Fin n} (hv:v∈F) (hm:v∈Set.range o.map):v∈h.dS:=by
   rw [o.range_eq] at hm
   exact ⟨aN hv,hm.resolve_left fun hh=>Finset.disjoint_left.mp ax (an hh) (h.slots_subset (aq hv))⟩
 intro v hv w hw edge
 rw [p.dR f fst snd,sup_adj] at edge
 rcases edge with edge | edge
 · exact Finset.disjoint_left.mp sep hv (used (mem_inter.mpr ⟨(cj _ _ edge).1,aq hv⟩))
 rw [ak.bH,rem] at edge
 obtain ⟨a,b,hab,rfl,rfl⟩:=(map_adj _ _ _ _).mp edge
 have ha:=av hv (Set.mem_range_self a)
 rcases hw with hw | hw
 · have hb:o.map b∈Set.range o.map:=Set.mem_range_self b
   rw [o.range_eq] at hb
   exact o.reserve_no_W ha (hb.resolve_right fun hh=>Finset.disjoint_left.mp ax hw (h.X_subset hh)) hab
 · exact o.reserve_independent ha (av hw (Set.mem_range_self b)) hab
end Erdos743.bY
namespace Erdos743.eZ
open Finset SimpleGraph ab aE aH bw aO
open ez bI bD d1
open aV.aU (a9)
open scoped Classical
variable {n r h b:ℕ} {S:Finset (Fin r)} {hp: (univ\S).card=2*h+1}
variable {U:aR} {seed:Initial n S hp U} {hb:b<h}
variable {k:ℕ} {T:SimpleGraph (Fin k)} {D:a8 T}
private theorem mj {H:SimpleGraph (Fin n)} [DecidableRel H.Adj]
   (host:b9.Host H t m) (Xall:host.Xall=a2 n S)
   (hs:S.card<n):host.an⊆ (ar n 0 S.card:Set (Fin n)):=by
 let z:Fin n:=⟨S.card,hs⟩
 have hz:z∈host.Xall:=Xall▸a4.mpr ⟨le_rfl,hs⟩
 intro x hx
 obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
 exact a4.mpr ⟨Nat.zero_le _,host.order i x hi z hz⟩
structure n4 (aq:aI hp U seed b hb.le) (p:ak (n:=n) D):Prop where
 ay:∀v∈cn aq,bl.ah (p.glued.mapped\aq.a0) (a2 n S) v≤2
 aZ:aO.bc p.glued.mapped (ar n 0 S.card) (aC n S (b+1))
lemma side (aq:aI hp U seed b hb.le) (sc:S.card=2*h+1)
   (hn:2*a3.L≤n) (aX:a3.D*S.card≤n)
   (i:Fin (univ\S).card) (lo:2*b+1≤ i.val) (hi:i.val<2*b+3)
   {H:SimpleGraph (Fin n)} [DecidableRel H.Adj] (sub:aq.a0≤H)
   {t m:ℕ} (host:b9.Host H t m) (Xall:host.Xall=a2 n S)
   (slots:host.slots=aM n (univ\S).card) (assist:host.assist⊆aE.slots n (univ\S).card i)
   {A:Set D.remainder} {e:bA.Partial (T.induce (D.remainder:Set _)) Hᶜ A}
   (o:b9.Output host _ e) (p:ak (n:=n) D) (J:Joined (V:=Fin n) D)
   (rem:p.remainder=o.map) (fst:p.first=(b5 D).trans J.combined)
   (snd:p.second=(ba D).trans J.combined)
   (av:a0 D J.combined∩aM n (univ\S).card⊆aE.slots n (univ\S).card i)
   (cb:Disjoint (bD.image J.second) (aS (hb:=hb) aq))
   (bB:J.bd≤aq.a0∨Disjoint (a0 D J.combined) (aS (hb:=hb) aq)):
   n4 (hb:=hb) aq p:=by
 have cx:21*(2*h+1)≤n:=sc▸ (Nat.mul_le_mul_right S.card (by decide :21≤a3.D)).trans aX
 have ck:S.card<n:=by omega
 have cq:p.first=J.first:=fst
 have cr:p.second=J.second:=snd
 have bm:=mj host Xall ck
 have aA:=(ir (n:=n) i lo hi).2
 have bz:=(my aq sc aX i lo hi).mono_right assist
 have ax:aC n S (b+1)⊆host.slots:=slots.symm▸de _
 have a7:=bY.gu p J.combined fst snd
 have bK:Disjoint (aC n S (b+1)) (bY.d7 p):=
   Finset.disjoint_left.mpr fun x hx hy=>Finset.disjoint_left.mp aA hx
     (av (mem_inter.mpr ⟨a7▸hy,de _ hx⟩))
 have bs (x:Fin n) (hx:x∈bY.d7 p):x∉aC n S (b+1):=
   fun h=>Finset.disjoint_left.mp bK h hx
 refine ⟨j6.ay aq hn sc cx sub host o p rem bm ax bz ?_ ?_,
   bY.gO p J.combined _ _ _ host o rem fst snd ax aA assist (slots.symm▸av) ?_ bm⟩
 · apply Set.disjoint_left.mpr;intro x hx hw
   rcases mem_union.mp hw with hh | hl
   · exact Finset.disjoint_left.mp cb ((bD.mem_image_iff ..).mpr (cr▸hx)) hh
   · exact bs x ((bY.f6 p).mpr (Or.inr hx)) hl
 · rcases bB with aq | none
   · exact Or.inl (by simpa only [ak.bd,cq] using aq)
   · right;apply Set.disjoint_left.mpr;intro x hx hw
     have aY:=(bY.f6 p).mpr (Or.inl hx)
     exact (mem_union.mp hw).elim (fun hh=>Finset.disjoint_left.mp none (a7▸aY) hh) (bs x aY)
 · rw [Xall]
   exact Finset.disjoint_left.mpr fun x hw hx=>Nat.not_lt_of_ge (a4.mp hx).1 (a4.mp hw).2
end Erdos743.eZ
namespace Erdos743.h5
open SimpleGraph Finset ab bI aO bY bD
open aV.aU bA
open scoped Classical
variable {n q k l:ℕ} {Te:SimpleGraph (Fin k)} {To:SimpleGraph (Fin l)}
variable {De:a8 Te} {Do:a8 To}
variable {H:SimpleGraph (Fin n)} {W₀ b1 a1 X A Ae Ao aS:Finset (Fin n)}
variable {c:Fin n→Fin (q+3)} {seed:De.first↪Fin n}
private theorem l8 (h:∀w∈W₀,∀x∈X,w<x):Disjoint W₀ X:=
 Finset.disjoint_left.mpr fun v hw hx=> (lt_irrefl v) (h v hw v hx)
variable (P:dy H b1 a1 X A Ae Ao aS c De Do seed)
theorem terminal (p:ak (n:=n) De)
   (ax:p.first=(b5 De).trans P.even.combined)
   (aq:b1\a1⊆image seed) (bs:Ae⊆A) (hA:A⊆X)
   (aX:b1⊆W₀) (aA:∀v∈W₀,∀x∈X,v<x):
   ∀v∈b1\a1,∀w,p.glued.mapped.Adj v w→p.bd.Adj v w:=by
 have hs:p.first=seed:=ax.trans P.even_first
 have av:Ae⊆X:=bs.trans hA
 have bm: (↑(b1\a1):Set (Fin n))⊆Set.range p.first:=by
   rw [hs]
   exact fun v hv=> (mem_image_iff seed v).mp (aq hv)
 have ha:p.first De.firstRoot∈Ae:=by
   apply P.evenPins
   rw [P.even.d9,hs,P.even_first]
   exact mem_insert_self _ _
 have hc:p.first De.firstRoot∉b1:=fun hv=>
   (Finset.disjoint_left.mp (l8 aA)) (aX hv) (av ha)
 intro v hv w aY
 exact (l5 p b1 a1 bm hc v hv w).mp aY
end Erdos743.h5
namespace Erdos743.h6
open Finset SimpleGraph bw aO bD
open ab aH cW aV.aU
open scoped Classical
variable {n m h:ℕ} {S:Finset (Fin m)}
variable {hp: (univ\S).card=2*h+1} {U:bw.aR}
variable {src:bw.Initial n S hp U}
variable {b:ℕ} {hb₀:b≤h} {hb:b<h}
variable (old:bw.aI hp U src b hb₀)
private theorem jY {i j:Fin h} (hij:i≠j):
   Disjoint (src.mapped i) (src.mapped j):=by
 rw [SimpleGraph.disjoint_left]
 intro x y aq av
 exact Finset.disjoint_left.mp (src.pair_disjoint i j hij) (src.d6 aq).1 (src.d6 av).1
structure fT (A:Copy n S U (even hp ⟨b,hb⟩)) (B:Copy n S U (next hp ⟨b,hb⟩)):Prop where
 evenOld:Disjoint A.mapped old.bh
 oddOld:Disjoint B.mapped old.bh
 futureDisjoint:∀i:Fin h,b< i.val→Disjoint (A.mapped⊔B.mapped) (src.mapped i)
 pairDisjoint:Disjoint A.mapped B.mapped
open bI in
theorem lu {t:ℕ} {W a1 X A Ae Ao aS:Finset (Fin n)} {c:Fin n→Fin (t+3)}
   (Do:a8 (U (kind n S (next hp ⟨b,hb⟩))))
   (P:dy old.a0 W a1 X A Ae Ao aS c (src.split ⟨b,hb⟩) Do (src.embed ⟨b,hb⟩))
   (p:ak (n:=n) (src.split ⟨b,hb⟩)) (q:ak (n:=n) Do)
   (f₁:p.first=(b5 _).trans P.even.combined) (g₁:p.second=(ba _).trans P.even.combined)
   (f₂:q.first=(b5 _).trans P.odd.combined) (g₂:q.second=(ba _).trans P.odd.combined)
   (er:p.bH≤ (old.a0⊔al Do P.odd.combined)ᶜ)
   (aX:q.bH≤ (old.a0⊔p.glued.mapped)ᶜ):
   fT (hb:=hb) old p.glued q.glued:=by
 let i:Fin h:=⟨b,hb⟩
 have ax:p.bd=src.mapped i:=by
   rw [ak.bd,f₁.trans P.even_first];rfl
 have eg:p.bX=P.even.bX:=by rw [ak.bX,g₁]
 have og:=q.dR _ f₂ g₂
 have aA (j:Fin h):src.mapped j≤old.a0:=(le_iSup src.mapped j).trans le_sup_right
 have eNew:p.bX⊔p.bH≤old.a0ᶜ:=
   sup_le (eg▸P.evenNew) (er.trans (compl_le_compl le_sup_left))
 have aq {G:SimpleGraph (Fin n)} (hG:G≤old.a0) (aY:Disjoint p.bd G):
     Disjoint p.glued.mapped G:=by
   rw [p.bF,sup_assoc,disjoint_sup_left]
   exact ⟨aY,(le_compl_iff_disjoint_right.mp eNew).mono_right hG⟩
 have av:Disjoint q.glued.mapped old.a0:=by
   rw [og,disjoint_sup_left]
   exact ⟨le_compl_iff_disjoint_right.mp P.oddNew,
     le_compl_iff_disjoint_right.mp (aX.trans (compl_le_compl le_sup_left))⟩
 refine ⟨aq le_sup_left (ax▸ (old.futureDisjoint i le_rfl).symm),
   av.mono_right le_sup_left, ?_, ?_⟩
 · intro j hj
   rw [disjoint_sup_left]
   exact ⟨aq (aA j) (ax▸jY (by
     intro eq;exact (lt_irrefl b) (hj.trans_eq (congrArg Fin.val eq.symm)))),av.mono_right (aA j)⟩
 · rw [og,disjoint_sup_right]
   refine ⟨?_,(le_compl_iff_disjoint_right.mp (aX.trans (compl_le_compl le_sup_right))).symm⟩
   rw [p.dR _ f₁ g₁,disjoint_sup_left]
   exact ⟨P.edgeDisjoint,le_compl_iff_disjoint_right.mp (er.trans (compl_le_compl le_sup_right))⟩
end Erdos743.h6
namespace Erdos743.j9
open Finset SimpleGraph d1 bw aE aH aO dP
open bI bD
open scoped Classical
section
variable {n s:ℕ} {S:Finset (Fin (2*s))} {U:aR}
private theorem degree (aY:a3.D*s≤n)
   (ax:2*a3.L≤n)
   (aq:∀i:bP.aw S,
     (U (kind n S i)).IsTree∧
       (bE.b3 (U (kind n S i))).card≤n/a3.L)
   (i:bP.aw S) (u:Fin (kind n S i)):
   (U (kind n S i)).degree u≤n/a3.L+2:=by
 have aX:=(aq i).1
 have av:=(aq i).2
 have aA:1<Fintype.card (Fin (kind n S i)):=by
   simp only [Fintype.card_fin]
   dsimp [kind]
   have hr:=(b6.aQ S i).isLt
   dsimp [a3.D,a3.L] at aY ax
   omega
 exact b8.lE (U (kind n S i)) aX aA
   (av.trans (Nat.le_add_right _ _)) u
end
set_option maxHeartbeats 1600000 in
theorem extension:fO.il 0:=by
 intro n s h _ hn ax oh S hc hp U src aA b hb aq
 let i:Fin h:=⟨b,hb⟩
 let ie:=aH.even hp i
 let io:=aH.next hp i
 have pc: (univ\S).card=s:=hp.trans oh.symm
 have hs:0<s:=by omega
 have trees (j:bP.aw S):=(aA j).1
 have scale:a3.D*S.card≤n:=by rwa [hc]
 have aY:S.card=(univ\S).card:=hc.trans pc.symm
 obtain ⟨hr⟩:=d1.ready (hb:=hb) aq (hc.trans oh) scale trees
 obtain ⟨P⟩:=gP.place src hc oh ax hb aq hr
 obtain ⟨d⟩:=iR.ep src aq hr P hc oh ax
 have cx:src.seed.mapped i≤aq.a0:=(le_iSup src.seed.mapped i).trans le_sup_right
 have cK: (b5 (src.seed.split i)).trans P.even.combined=src.seed.embed i:=
   P.even_first
 have ef: ((U (kind n S ie)).induce ((src.seed.split i).first:Set _)).map
     ((b5 (src.seed.split i)).trans P.even.combined)≤aq.a0:=by rw [cK];exact cx
 have ij:ie≠io:=by
   intro eq;have z:=congrArg Fin.val eq;change 2*b+1=2*b+2 at z;omega
 have ck:b1 n S hp hb\ (a0 _ P.even.combined∪c7 (a1 n S hp hb) hr.color)
     ⊆a1 n S hp hb:=by
   rw [←d.evenCover]
   intro v hv
   obtain ⟨j,_,hj⟩:=mem_biUnion.mp hv
   exact (bk.mp (dM _ _ j hj)).1
 have bs:=d.even.reserve_subset
 have cr:=d.odd.reserve_subset
 have e1:=iN (src.seed.split i) P.even.combined d.even bs
   (hr.currentSafe.mono ck subset_union_left) (by
     intro v hv w _ edge
     exact disjoint_left.mp (d0 ij) hv
       (P.oddSlot (mem_inter.mpr ⟨(cj _ _ edge).1,cF ie hv⟩)))
 have e2:=iq (src.seed.split i) P.even.combined aq.a0 (al _ P.odd.combined)
   hr.color hr.proper (dM _ _) d.evenCover (k9 _ _ (trees io))
   (fun {_ _} h=>P.oddImage (cj _ _ h).1)
   (disjoint_union_right.mpr ⟨gC _ _,hr.nextOutside.mono_left (eQ _ _)⟩)
   (fun j _=>gf _ _ j)
 let W:=ar n 0 S.card
 have bB:S.card≤n:=by dsimp [a3.D] at scale;omega
 have full:W∪a2 n S=univ:=by ext x;simp [W,ar,a2];omega
 have mass:W.card≤ s:=by rw [bq _ _ bB,Nat.sub_zero,hc]
 have part:=b8.kd (n:=n) S ie
 have av:=hr.nextSubset.trans part
 have before (w:Fin n) (hw:w∈W) (x:Fin n) (hx:x∈a2 n S):w<x:=
   (a4.mp hw).2.trans_le (a4.mp hx).1
 have aX:Disjoint W (a2 n S):=Finset.disjoint_left.mpr fun v hv hx=>lt_irrefl v (before v hv v hx)
 have cb:b8.fU aq.a0 (a2 n S) (a1 n S hp hb) (2*b) s:=by
   simpa only [hc] using b8.iM hb aq (hc.trans oh) bB trees
 have cT:=b8.gn src.seed aY bB i
 have dc:=b8.iz (src.oddSize i)
 have et:16*s≤n:=by dsimp [a3.D] at ax;omega
 have bz:2*b+3≤ s:=by omega
 have es:=degree ax hn aA ie
 have os:=degree ax hn aA io
 have eb:=Erdos743.br (al (src.oddEnds i) P.odd.combined)▸
   b8.iv (src.oddEnds i) P.odd.combined
 have e3:=b8.i2 aq.a0 (al _ P.odd.combined) (src.seed.split i) P.even.combined
   full mass av before ax hn le_rfl bz cb d.evenCover (d.evenCover.symm▸ck)
   es (b8.iu _ _ os)
   (fun v hv=>b8.gI _ _ _ _ _ (aX.mono_left av) P.oddImage P.oddRight v
     (mem_sdiff.mp hv).1) (b8.lD _ _ _ ef) eb (by omega)
 have cq:a3.D*(univ\S).card≤n:=pc.symm▸ax
 have classes:2*b+3≤ (univ\S).card:=pc.symm▸bz
 have next':a1 n S hp hb⊆ar n 0 (univ\S).card:=aY▸av
 let E:=dx.jk S aY cq hn classes d.even next' _ (dM _ _) d.evenCover
   e1 e2 (by simpa only [pc] using e3)
 obtain ⟨e⟩:=dP.place S ie U (src.seed.split i) P.even.combined E d.even d.evenCover
   rfl rfl pc hs (aA ie) (by have :=cT.1;omega) (by have :=cT.2;omega)
 obtain ⟨cR,dj⟩:=bY.i6 e.pieces P.even.combined E e.output e.rem e.fst e.snd
   d.evenCover part ((eN _ _).trans av) aX E.X_subset
   P.evenImage (gA hr.nextSubset) P.evenRight (fun j _=>gf _ _ j)
 have ea:=bY.gO e.pieces P.even.combined (a1 n S hp hb) _ _ E
   e.output e.rem e.fst e.snd (cF io) (d0 ij.symm) bs P.evenSlot
   (aX.mono_left av) (by
     intro v hv
     obtain ⟨j,hv⟩:=Set.mem_iUnion.mp hv
     exact (bk.mp (dM _ _ j hv)).1)
 have dT:Disjoint e.pieces.glued.image (c7 (a1 n S hp hb) hr.color):=
   disjoint_left.mpr fun v hv hd=> (mem_union.mp (dj hv)).elim
     (fun h=> (mem_sdiff.mp h).2 hd) (disjoint_left.mp aX (av (eN _ _ hd)))
 have o1:=iN (src.oddEnds i) P.odd.combined d.odd cr
   (hr.currentSafe.mono sdiff_subset subset_union_right) (ea.mono sdiff_subset Subset.rfl)
 have o2:=iq (src.oddEnds i) P.odd.combined aq.a0 e.pieces.glued.mapped
   hr.color hr.proper (i1 _ _) d.oddCover
   (e.pieces.glued.bF▸ (trees ie).colorable_two.map e.pieces.glued.embed)
   (by
     intro v w h
     rw [e.pieces.glued.bF] at h
     obtain ⟨a,_,_,rfl,_⟩:=(map_adj _ _ _ _).mp h
     exact e.pieces.glued.image_eq▸mem_image_of_mem _ (mem_univ a))
   dT.symm (fun j _=>gh _ _ j)
 have ds:e.pieces.glued.mapped.edgeSet.ncard≤n:=by
   simpa only [Erdos743.br,e.pieces.glued.bF] using
     bu.dd _ (trees ie) e.pieces.glued.embed n
       (by rw [Fintype.card_fin];dsimp [kind];omega)
 have bK (v:Fin n):e.pieces.glued.mapped.degree v≤n/a3.L+2:=by
   simpa only [Erdos743.b2,e.pieces.glued.bF] using
     bu.dN _ e.pieces.glued.embed _ es v
 have o3:=b8.i2 aq.a0 e.pieces.glued.mapped (src.oddEnds i) P.odd.combined
   full mass av before ax hn le_rfl bz cb d.oddCover (d.oddCover.symm▸sdiff_subset)
   os bK (fun v hv=>by simpa [(mem_sdiff.mp hv).2] using cR.cap v (hr.nextSubset (mem_sdiff.mp hv).1))
   (b8.mi _ _ _) ds (by omega)
 let O:=dx.jk S aY cq hn classes d.odd next' _ (i1 _ _) d.oddCover
   o1 o2 (by simpa only [pc] using o3)
 obtain ⟨o⟩:=dP.place S io U (src.oddEnds i) P.odd.combined O d.odd d.oddCover
   rfl rfl pc hs (aA io) (dc.1.trans (Nat.le_add_right _ 2)) dc.2
 obtain ⟨el,er⟩:=bY.i6 o.pieces P.odd.combined O o.output o.rem o.fst o.snd
   d.oddCover av ((eQ _ _).trans av) aX O.X_subset
   P.oddImage gH P.oddRight (fun j _=>gh _ _ j)
 have dH:P.even.bd≤aq.a0:=by rw [Joined.bd,P.even_first];exact cx
 have cy:=eZ.side aq (hc.trans oh) hn scale ie (by rfl) (by change 2*b+1<2*b+3;omega)
   (le_sup_left.trans le_sup_left) E rfl rfl bs
   e.output e.pieces P.even e.rem e.fst e.snd P.evenSlot P.evenNewHigh (Or.inl dH)
 have ec:Disjoint (bD.image P.odd.second) (aS (hb:=hb) aq):=by
   apply P.oddHigh.mono_left;rw [P.odd.e6];exact subset_union_right
 have cL:=eZ.side aq (hc.trans oh) hn scale io (by change 2*b+1≤2*b+2;omega)
   (by change 2*b+2<2*b+3;omega) (le_sup_left.trans le_sup_left) O rfl rfl
   cr o.output o.pieces P.odd
   o.rem o.fst o.snd P.oddSlot ec (Or.inr P.oddHigh)
 have dk:e.pieces.bd≤ src.seed.aJ:=by
   rw [ak.bd,e.fst,cK];exact le_iSup src.seed.mapped i
 have cover:b1 n S hp hb\a1 n S hp hb⊆bD.image (src.seed.embed i):=src.seed.covers i
 have terminal:=h5.terminal P e.pieces e.fst cover (cF _) hr.allSlotsOutside part before
 have right :=bY.jO _ _ _ _ _ hr.color cR el
 have eg (v:Fin n):bl.ah e.pieces.glued.mapped (a2 n S) v+
     bl.ah o.pieces.glued.mapped (a2 n S) v≤2*(n/a3.L)+4:=by
   have ev:=bK v
   have od:=bu.dN _ o.pieces.glued.embed _ os v
   have he:=bl.ch e.pieces.glued.mapped (a2 n S) v
   have ho:=bl.ch o.pieces.glued.mapped (a2 n S) v
   simp only [o.pieces.glued.bF,b2] at ev od he ho⊢
   omega
 have ⟨global,aZ⟩:=ez.mX aq _ _ eg right cy.ay cL.ay
 have bm:c1 n S hp (b+1) (by omega)⊆W:=fun x hx=>a4.mpr ⟨Nat.zero_le _,(a4.mp hx).2⟩
 have edges:=h6.lu (hb:=hb) aq (src.oddEnds i) P e.pieces o.pieces e.fst e.snd o.fst o.snd
   (e.jg.trans (compl_le_compl (sup_le_sup_right le_sup_left _)))
   (o.jg.trans (compl_le_compl (sup_le_sup_right le_sup_left _)))
 refine ⟨⟨e.pieces.glued,o.pieces.glued,dj.trans (union_subset_union sdiff_subset Subset.rfl),
   er.trans (union_subset_union sdiff_subset Subset.rfl),edges.evenOld,edges.oddOld,edges.futureDisjoint,
   edges.pairDisjoint,fun x hx y he=>dk (terminal x hx y he),
   fun v hv=>right v (bm hv),global,aZ,?_⟩⟩
 intro x hx y hy edge
 exact edge.elim (cy.aZ x hx y (hy.imp_left fun h=>bm h))
   (cL.aZ x hx y (hy.imp_left fun h=>bm h))
end Erdos743.j9
theorem n1:
   OMA.cQ.H1:=
 Erdos743.fO.kN Erdos743.j9.extension
end
section
open Filter SimpleGraph Finset
open scoped Classical
namespace dw
lemma kk {k:ℕ} {T:SimpleGraph (Fin k)} (hT:T.IsTree)
   {a b:Fin k} (hab:a≠b):
   T.degree a+T.degree b≤k:=by
 let Ea:Finset (Sym2 (Fin k)):=(T.neighborFinset a).image (fun z=>s(a,z))
 let Eb:Finset (Sym2 (Fin k)):=(T.neighborFinset b).image (fun w=>s(b,w))
 have ax:Ea⊆T.edgeFinset:=by
   intro e he
   rcases mem_image.mp he with ⟨z,hz,rfl⟩
   exact mem_edgeFinset.mpr ((mem_neighborFinset T a z).mp hz)
 have aA:Eb⊆T.edgeFinset:=by
   intro e he
   rcases mem_image.mp he with ⟨w,hw,rfl⟩
   exact mem_edgeFinset.mpr ((mem_neighborFinset T b w).mp hw)
 have bK:Ea.card=T.degree a:=by
   rw [←card_neighborFinset_eq_degree]
   refine card_image_of_injOn (fun av bm cx _ h=> ?_)
   have aq:av≠a:=((mem_neighborFinset T a av).mp bm).ne.symm
   rcases Sym2.eq_iff.mp h with ⟨_,h2⟩ | ⟨_,h2⟩
   · exact h2
   · exact absurd h2 aq
 have cb:Eb.card=T.degree b:=by
   rw [←card_neighborFinset_eq_degree]
   refine card_image_of_injOn (fun w₁ aY w₂ _ h=> ?_)
   have aq:w₁≠b:=((mem_neighborFinset T b w₁).mp aY).ne.symm
   rcases Sym2.eq_iff.mp h with ⟨_,h2⟩ | ⟨_,h2⟩
   · exact h2
   · exact absurd h2 aq
 have aX:Ea∩Eb⊆ {s(a,b)}:=by
   intro e he
   rcases mem_inter.mp he with ⟨bs,bz⟩
   rcases mem_image.mp bs with ⟨z,_,rfl⟩
   rcases mem_image.mp bz with ⟨w,_,hw⟩
   rw [mem_singleton]
   rcases Sym2.eq_iff.mp hw with ⟨h1,_⟩ | ⟨h1,h2⟩
   · exact absurd h1 hab.symm
   · rw [h1,←h2]
 have cq:T.edgeFinset.card+1=k:=by
   simpa using hT.card_edgeFinset
 have ck: (Ea∪Eb).card≤T.edgeFinset.card:=
   card_le_card (union_subset ax aA)
 have bB: (Ea∩Eb).card≤1:=
   (card_le_card aX).trans (by simp)
 have cr:=card_union_add_card_inter Ea Eb
 omega
lemma g0 {k:ℕ} {T:SimpleGraph (Fin k)} (hT:T.IsTree)
   (x:Fin k):
   2*T.degree x≤k-1+ ((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj x)).card:=by
 let aX:Finset (Fin k):=Finset.univ.filter (fun v=>T.degree v=1)
 let av:Finset (Fin k):=aX.filter (T.Adj x)
 let aq:Finset (Fin k):=(T.neighborFinset x).filter (fun y=>T.degree y≠1)
 have cL:T.degree x=av.card+aq.card:=by
   rw [←card_neighborFinset_eq_degree]
   have h_eq:av=(T.neighborFinset x).filter (fun y=>T.degree y=1):=by
     ext y
     simp [av,aX,mem_neighborFinset,and_comm]
   rw [h_eq]
   exact (Finset.card_filter_add_card_filter_not (s:=T.neighborFinset x)
     (p:=fun y=>T.degree y=1)).symm
 have cq:∀y∈aq,∃z:Fin k,z≠x∧T.Adj y z:=by
   intro y hy
   rcases mem_filter.mp hy with ⟨cT,el⟩
   have ax:T.Adj x y:=(mem_neighborFinset T x y).mp cT
   have ec:0<T.degree y:=by
     rw [←card_neighborFinset_eq_degree]
     exact Finset.card_pos.mpr ⟨x,(mem_neighborFinset T y x).mpr ax.symm⟩
   have eb:2≤T.degree y:=by omega
   have cK: ((T.neighborFinset y).erase x).Nonempty:=by
     rw [←Finset.card_pos]
     have dj:=card_erase_of_mem ((mem_neighborFinset T y x).mpr ax.symm)
     rw [card_neighborFinset_eq_degree] at dj
     omega
   rcases cK with ⟨z,hz⟩
   exact ⟨z,(mem_erase.mp hz).1,(mem_neighborFinset T y z).mp (mem_erase.mp hz).2⟩
 choose z ds cb using cq
 let Ex:Finset (Sym2 (Fin k)):=(T.neighborFinset x).image (fun w=>s(x,w))
 let aA:Finset (Sym2 (Fin k)):=aq.attach.image (fun y=>s(y.1,z y.1 y.2))
 have bB:Ex⊆T.edgeFinset:=by
   intro e he
   rcases mem_image.mp he with ⟨w,hw,rfl⟩
   exact mem_edgeFinset.mpr ((mem_neighborFinset T x w).mp hw)
 have bm:Ex.card=T.degree x:=by
   rw [←card_neighborFinset_eq_degree]
   refine card_image_of_injOn (fun w₁ dk w₂ _ h=> ?_)
   have aY:w₁≠x:=((mem_neighborFinset T x w₁).mp dk).ne.symm
   rcases Sym2.eq_iff.mp h with ⟨_,h2⟩ | ⟨_,h2⟩
   · exact h2
   · exact absurd h2 aY
 have cy:aA⊆T.edgeFinset\Ex:=by
   intro e he
   rcases mem_image.mp he with ⟨⟨y,hy⟩,_,rfl⟩
   refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr (cb y hy), ?_⟩
   intro dT
   rcases mem_image.mp dT with ⟨w,_,h_eq⟩
   have ax:T.Adj x y:=(mem_neighborFinset T x y).mp (mem_filter.mp hy).1
   rcases Sym2.eq_iff.mp h_eq with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact ax.ne h1
   · exact (ds y hy) h1.symm
 have cx:aA.card=aq.card:=by
   rw [←Finset.card_attach (s:=aq)]
   refine card_image_of_injOn (fun ⟨y₁,hy₁⟩ _ ⟨y₂,hy₂⟩ _ h_eq=> ?_)
   by_contra aY
   have ck:y₁≠y₂:=fun h=>aY (Subtype.ext h)
   have bs:T.Adj x y₁:=(mem_neighborFinset T x y₁).mp (mem_filter.mp hy₁).1
   have bz:T.Adj x y₂:=(mem_neighborFinset T x y₂).mp (mem_filter.mp hy₂).1
   have bK:T.Adj y₁ y₂:=by
     rcases Sym2.eq_iff.mp h_eq with ⟨h1,_⟩ | ⟨h1,_⟩
     · exact absurd h1 ck
     · have dH:y₁=z y₂ hy₂:=h1
       rw [dH]
       exact (cb y₂ hy₂).symm
   let p1:T.Walk y₁ y₂:=Walk.cons bK .nil
   let p2:T.Walk y₁ y₂:=Walk.cons bs.symm (Walk.cons bz .nil)
   have e3:p1.IsPath:=by simp [p1,bK.ne]
   have ea:p2.IsPath:=by simp [p2,bs.ne.symm,bz.ne,ck]
   have cR:=hT.isAcyclic.subsingleton_path y₁ y₂ |>.elim ⟨p1,e3⟩ ⟨p2,ea⟩
   have dc:=congrArg (fun p:T.Path y₁ y₂=>p.1.length) cR
   simp [p1,p2] at dc
 have eg:T.edgeFinset.card+1=k:=by
   simpa using hT.card_edgeFinset
 have er:aA.card+Ex.card≤k-1:=by
   have h1:=card_le_card cy
   rw [card_sdiff_of_subset bB] at h1
   have ef:Ex.card≤T.edgeFinset.card:=card_le_card bB
   omega
 have cr:Ex.card=av.card+aA.card:=by
   rw [bm,cx,cL]
 dsimp only [av,aX] at cr
 rw [←bm]
 omega
lemma jn {k:ℕ} {T:SimpleGraph (Fin k)} (hT:T.IsTree)
   (aq:Fin k)
   (av:∀x:Fin k,((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj x)).card≤
     ((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj aq)).card)
   {x:Fin k} (hx:x≠aq):
   3*T.degree x≤2*k-1:=by
 have h1:=g0 hT x
 have h2:=av x
 have h3: ((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj aq)).card≤T.degree aq:=by
   rw [←card_neighborFinset_eq_degree]
   refine card_le_card (fun v hv=> ?_)
   exact (mem_neighborFinset T aq v).mpr (mem_filter.mp hv).2
 have h4:=kk hT hx.symm
 omega
lemma fZ {k:ℕ} {T:SimpleGraph (Fin k)} (hT:T.IsTree)
   (ax:Fin k) (aA:Finset (Fin k))
   (fm:∀ℓ∈aA,T.degree ℓ=1) (dk:ax∉aA):
   ∃ (m:ℕ) (_hm:m=k-aA.card) (aX:0< m)
     (aq:Fin m↪Fin k)
     (par:∀i:Fin m,0< i.1→Fin m),
     (Set.range aq=((aAᶜ:Finset (Fin k)):Set (Fin k)))∧
     aq ⟨0,aX⟩=ax∧
     (∀i (hi:0< i.1),(par i hi).1< i.1∧T.Adj (aq (par i hi)) (aq i))∧
     (∀i (hi:0< i.1) (j:Fin m),j.1< i.1→T.Adj (aq j) (aq i)→j=par i hi):=by
 classical
 let V':Finset (Fin k):=aAᶜ
 have cy:ax∈V':=mem_compl.mpr dk
 have dc:V'.card=k-aA.card:=by
   rw [card_compl,Fintype.card_fin]
 have aX:0<k-aA.card:=by
   rw [←dc]
   exact Finset.card_pos.mpr ⟨ax,cy⟩
 let av:∀v:Fin k,{p:T.Walk ax v//p.IsPath}:=fun v=>
   ⟨(hT.existsUnique_path ax v).choose,(hT.existsUnique_path ax v).choose_spec.1⟩
 let dist:Fin k→ℕ:=fun v=> (av v).1.length
 let key:Fin k↪ℕ×ₗ Fin k:=
   ⟨fun v=>toLex (dist v,v),fun a b h=>by
     have h': (dist a,a)=(dist b,b):=ofLex_inj.mp h
     exact (Prod.ext_iff.mp h').2⟩
 let K':Finset (ℕ×ₗ Fin k):=V'.image key
 have eu:K'.card=k-aA.card:=by
   rw [card_image_of_injective _ key.injective,dc]
 let iso:Fin (k-aA.card)≃o K':=K'.orderIsoOfFin eu
 let aq:Fin (k-aA.card)↪Fin k:=
   ⟨fun i=> (ofLex (iso i).1).2,fun i j h=>by
     dsimp only at h
     have fw:=(iso i).2
     have fy:=(iso j).2
     rcases mem_image.mp fw with ⟨vi,_,ea⟩
     rcases mem_image.mp fy with ⟨vj,_,eb⟩
     have fR: (ofLex (iso i).1).2=vi:=by rw [←ea];rfl
     have fW: (ofLex (iso j).1).2=vj:=by rw [←eb];rfl
     have aY:vi=vj:=by rw [←fR,←fW,h]
     apply iso.injective
     exact Subtype.ext (by rw [←ea,←eb,aY])⟩
 have cK:∀i:Fin (k-aA.card),key (aq i)=(iso i).1:=by
   intro i
   rcases mem_image.mp (iso i).2 with ⟨v,_,hv⟩
   have aY:aq i=v:=by change (ofLex (iso i).1).2=v;rw [←hv];rfl
   rw [aY,hv]
 have eL:∀i:Fin (k-aA.card),aq i∈V':=by
   intro i
   rcases mem_image.mp (iso i).2 with ⟨v,gm,hv⟩
   have aY:aq i=v:=by change (ofLex (iso i).1).2=v;rw [←hv];rfl
   rwa [aY]
 have bK:Set.range aq=(V':Set (Fin k)):=by
   ext v
   constructor
   · rintro ⟨i,rfl⟩
     exact eL i
   · intro hv
     have cR:key v∈K':=mem_image_of_mem key hv
     refine ⟨iso.symm ⟨key v,cR⟩, ?_⟩
     change (ofLex (iso (iso.symm ⟨key v,cR⟩)).1).2=v
     rw [OrderIso.apply_symm_apply]
     rfl
 have ef:dist ax=0:=by
   have bs: (av ax).1=Walk.nil:=
     (hT.existsUnique_path ax ax).unique (av ax).2 Walk.IsPath.nil
   simp [dist,bs]
 have eg:∀v,v≠ax→0<dist v:=by
   intro v hv
   exact Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hv.symm)
 have cb:∀ {i j:Fin (k-aA.card)},i<j→
     dist (aq i)<dist (aq j)∨ (dist (aq i)=dist (aq j)∧aq i<aq j):=by
   intro i j hij
   have dH: (iso i).1< (iso j).1:=iso.strictMono hij
   rw [←cK i,←cK j] at dH
   exact Prod.Lex.lt_iff.mp dH
 have dT:aq ⟨0,aX⟩=ax:=by
   by_contra bz
   have gs:0<dist (aq ⟨0,aX⟩):=eg _ bz
   have es:ax∈Set.range aq:=bK▸cy
   rcases es with ⟨j,hj⟩
   have cr:j≠ ⟨0,aX⟩:=by
     intro heq;exact bz (heq▸hj)
   have ft:0<j.1:=Nat.pos_of_ne_zero (fun h=>cr (Fin.ext h))
   have hr:=cb (show ⟨0,aX⟩<j from ft)
   rw [hj,ef] at hr
   omega
 have eR:∀i:Fin (k-aA.card),0< i.1→
     ∃j:Fin (k-aA.card),j.1< i.1∧T.Adj (aq j) (aq i)∧
     aq j=(av (aq i)).1.penultimate:=by
   intro i hi
   have bz:aq i≠ax:=by
     intro heq
     rw [←dT] at heq
     have h_eq:=aq.injective heq
     have :i.1=0:=congrArg Fin.val h_eq
     omega
   have bs:¬(av (aq i)).1.Nil:=Walk.not_nil_of_ne bz.symm
   let w:=(av (aq i)).1.penultimate
   have bm:T.Adj w (aq i):=(av (aq i)).1.adj_penultimate bs
   have cx:w∈ (av (aq i)).1.support:=
     List.dropLast_subset _ ((av (aq i)).1.penultimate_mem_dropLast_support bs)
   have fL:w∈V':=by
     rw [mem_compl]
     intro ec
     have e3:=fm w ec
     rw [degree_eq_one_iff_existsUnique_adj] at e3
     rcases e3 with ⟨gL,gK,ds⟩
     have fX:w≠ax:=fun h=>dk (h▸ec)
     have cT:¬(av w).1.Nil:=Walk.not_nil_of_ne fX.symm
     let w':=(av w).1.penultimate
     have fk:T.Adj w w':=((av w).1.adj_penultimate cT).symm
     have fB:=ds w' fk
     have fA:=ds (aq i) bm
     have et:w'=aq i:=fB.trans fA.symm
     have el:aq i∈ (av w).1.support:=by
       rw [←et]
       exact List.dropLast_subset _ ((av w).1.penultimate_mem_dropLast_support cT)
     have er:=hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
       (av (aq i)).2 (av w).2 bm.symm cx
     exact er el
   have fe:w∈Set.range aq:=bK▸fL
   rcases fe with ⟨j,hj⟩
   have cL:dist w+1=dist (aq i):=by
     have bB: (av (aq i)).1=(av w).1.concat bm:=
       hT.isAcyclic.path_concat (av w).2 (av (aq i)).2 bm cx
     have hlen:=congrArg Walk.length bB
     simpa [dist] using hlen.symm
   have cq:j.1< i.1:=by
     by_contra fY
     rcases eq_or_lt_of_le (not_lt.mp fY) with heq | ga
     · have hij:i=j:=Fin.ext heq
       rw [hij,hj] at cL
       omega
     · have hr:=cb (show i<j from ga)
       rw [hj] at hr
       omega
   exact ⟨j,cq,hj▸bm,hj⟩
 choose par fl fa fb using eR
 refine ⟨k-aA.card,rfl,aX,aq,par,bK,dT,
   fun i hi=> ⟨fl i hi,fa i hi⟩, ?_⟩
 intro i hi j cq ck
 by_contra cr
 have cL:dist (aq j)≤dist (aq i):=by
   have hr:=cb (show j< i from cq)
   omega
 by_cases dj:aq j∈ (av (aq i)).1.support
 · have ey:aq j=(av (aq i)).1.penultimate:=
     hT.isAcyclic.eq_penultimate_of_adj_end (av (aq i)).2 ck.symm dj
   have ew:=ey.trans (fb i hi).symm
   exact cr (aq.injective ew)
 · have bB:=(av (aq i)).2.concat dj ck.symm
   have fj: (av (aq j)).1=(av (aq i)).1.concat ck.symm:=
     (hT.existsUnique_path ax (aq j)).unique (av (aq j)).2 bB
   have hlen:dist (aq j)=dist (aq i)+1:=by
     simpa [dist] using congrArg Walk.length fj
   omega
lemma jl {n k r:ℕ} {G:SimpleGraph (Fin n)}
   {A:Finset (Fin n)} (hA:A.card=k) (bm:k≤n) (bz:n<k+r)
   {v:Fin n} (aY:n/8≤ (G.neighborSet v).ncard):
   n/8-r≤ (A.filter (G.Adj v)).card:=by
 have ax:G.neighborFinset v⊆A.filter (G.Adj v)∪Aᶜ:=by
   intro w hw
   have av:G.Adj v w:=(mem_neighborFinset G v w).mp hw
   by_cases aq:w∈A
   · exact mem_union_left _ (mem_filter.mpr ⟨aq,av⟩)
   · exact mem_union_right _ (mem_compl.mpr aq)
 have aA: (G.neighborFinset v).card≤ (A.filter (G.Adj v)).card+Aᶜ.card:=
   (card_le_card ax).trans (card_union_le _ _)
 have aX: (G.neighborFinset v).card=(G.neighborSet v).ncard:=by
   rw [neighborFinset_def,Set.ncard_eq_toFinset_card']
 have bs:Aᶜ.card=n-k:=by
   rw [card_compl,Fintype.card_fin,hA]
 omega
lemma lU {n k r:ℕ} {μ:ℝ} (e3:0<μ) (eg:0<k)
   (el: (20:ℝ)≤μ*k)
   {G:SimpleGraph (Fin n)} (cR:Gᶜ.edgeSet.ncard≤r*n)
   {u:Fin n} {A W:Finset (Fin n)} (hA:A.card=k) (hW:W.card≤r):
   let aq:=(A.erase u).filter (fun v=> ((A.filter (G.Adj v)).card:ℝ)< (1-μ/10)*k)
   let aA:=aq∪ (W∩A)
   (aA.card:ℝ)≤ (40*n/ (μ*k)+1)*r:=by
 intro aq aA
 let S:Finset (Fin n×Fin n):=(aq×ˢ A).filter (fun p=>p.1≠p.2∧¬G.Adj p.1 p.2)
 have bB: (aq.card:ℝ)* (μ*k/20)≤S.card:=by
   have cq:∀v∈aq,(μ*k/20:ℝ)≤
       ((A.filter (fun w=>w≠v∧¬G.Adj v w)).card:ℝ):=by
     intro v hv
     have bm:=mem_filter.mp hv
     have dc:v∈A:=mem_of_mem_erase bm.1
     have er: ((A.filter (G.Adj v)).card:ℝ)< (1-μ/10)*k:=bm.2
     have aY:A.card=1+ (A.filter (G.Adj v)).card+
         (A.filter (fun w=>w≠v∧¬G.Adj v w)).card:=by
       have h1:A\ {v}=A.filter (fun w=>w≠v):=by
         ext w;simp [and_comm]
       have h2: (A.filter (fun w=>w≠v)).card=
           (A.filter (G.Adj v)).card+ (A.filter (fun w=>w≠v∧¬G.Adj v w)).card:=by
         have cx: (A.filter (fun w=>w≠v)).filter (G.Adj v)=A.filter (G.Adj v):=by
           ext w;simp only [mem_filter]
           exact ⟨fun ⟨⟨hwA,_⟩,hadj⟩=> ⟨hwA,hadj⟩,
             fun ⟨hwA,hadj⟩=> ⟨⟨hwA,hadj.ne.symm⟩,hadj⟩⟩
         have cy: (A.filter (fun w=>w≠v)).filter (fun w=>¬G.Adj v w)=
             A.filter (fun w=>w≠v∧¬G.Adj v w):=by
           ext w;simp [and_assoc]
         rw [←cx,←cy]
         exact (Finset.card_filter_add_card_filter_not (s:=A.filter (fun w=>w≠v))
           (p:=G.Adj v)).symm
       have h3:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr dc)
       rw [card_singleton,h1,h2] at h3
       omega
     rw [hA] at aY
     have dH: (k:ℝ)=1+ (A.filter (G.Adj v)).card+
         (A.filter (fun w=>w≠v∧¬G.Adj v w)).card:=by exact_mod_cast aY
     linarith
   have dT: (aq.card:ℝ)* (μ*k/20)≤
       ∑v∈aq,((A.filter (fun w=>w≠v∧¬G.Adj v w)).card:ℝ):=by
     rw [←nsmul_eq_mul,←Finset.sum_const]
     exact Finset.sum_le_sum cq
   have cr:S.card=∑v∈aq,(A.filter (fun w=>w≠v∧¬G.Adj v w)).card:=by
     have h_eq:S=aq.biUnion (fun v=>
         (A.filter (fun w=>w≠v∧¬G.Adj v w)).image (fun w=> (v,w))):=by
       ext ⟨v,w⟩
       simp only [S,mem_filter,mem_product,mem_biUnion,mem_image,Prod.mk.injEq]
       constructor
       · rintro ⟨⟨hv,hw⟩,av,ax⟩
         exact ⟨v,hv,w,⟨hw,av.symm,ax⟩,rfl,rfl⟩
       · rintro ⟨v',cT,w',⟨dj,av,ax⟩,rfl,rfl⟩
         exact ⟨⟨cT,dj⟩,av.symm,ax⟩
     rw [h_eq,card_biUnion]
     · refine Finset.sum_congr rfl (fun v _=> ?_)
       refine card_image_of_injOn (fun w₁ _ w₂ _ h=> (Prod.mk.inj h).2)
     · intro es _ et _ av
       rw [Function.onFun,Finset.disjoint_left]
       intro ⟨a,b⟩ ha hb
       rcases mem_image.mp ha with ⟨_,_,h1⟩
       rcases mem_image.mp hb with ⟨_,_,h2⟩
       exact av ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
   have ea: (S.card:ℝ)=
       ∑v∈aq,((A.filter (fun w=>w≠v∧¬G.Adj v w)).card:ℝ):=by
     exact_mod_cast cr
   linarith
 have bK:S.card≤2*r*n:=by
   let S1:=S.filter (fun p=>p.1<p.2)
   let S2:=S.filter (fun p=>p.2<p.1)
   have ck:S⊆S1∪S2:=by
     intro p hp
     have av:p.1≠p.2:=(mem_filter.mp hp).2.1
     rcases lt_or_gt_of_ne av with h | h
     · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
     · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
   have ec:S1.card≤Gᶜ.edgeFinset.card:=by
     refine card_le_card_of_injOn (fun p=>s(p.1,p.2)) ?_ ?_
     · intro p hp
       rcases mem_filter.mp hp with ⟨aX,_⟩
       rcases mem_filter.mp aX with ⟨_,av,ax⟩
       exact mem_edgeFinset.mpr ⟨av,ax⟩
     · intro p₁ hp₁ p₂ hp₂ heq
       have h1:p₁.1<p₁.2:=(mem_filter.mp hp₁).2
       have h2:p₂.1<p₂.2:=(mem_filter.mp hp₂).2
       rcases Sym2.eq_iff.mp heq with ⟨ha,hb⟩ | ⟨ha,hb⟩
       · exact Prod.ext ha hb
       · omega
   have ef:S2.card≤Gᶜ.edgeFinset.card:=by
     refine card_le_card_of_injOn (fun p=>s(p.1,p.2)) ?_ ?_
     · intro p hp
       rcases mem_filter.mp hp with ⟨aX,_⟩
       rcases mem_filter.mp aX with ⟨_,av,ax⟩
       exact mem_edgeFinset.mpr ⟨av,ax⟩
     · intro p₁ hp₁ p₂ hp₂ heq
       have h1:p₁.2<p₁.1:=(mem_filter.mp hp₁).2
       have h2:p₂.2<p₂.1:=(mem_filter.mp hp₂).2
       rcases Sym2.eq_iff.mp heq with ⟨ha,hb⟩ | ⟨ha,hb⟩
       · exact Prod.ext ha hb
       · omega
   have cb:Gᶜ.edgeFinset.card=Gᶜ.edgeSet.ncard:=by
     rw [edgeFinset_card,Set.ncard_eq_toFinset_card',←Set.toFinset_card]
   have h1:=(card_le_card ck).trans (card_union_le S1 S2)
   have cL:S1.card+S2.card≤2*Gᶜ.edgeFinset.card:=by omega
   have cK:2*Gᶜ.edgeFinset.card≤2* (r*n):=
     Nat.mul_le_mul_left 2 (cb▸cR)
   calc S.card≤S1.card+S2.card:=h1
     _≤2*Gᶜ.edgeFinset.card:=cL
     _≤2* (r*n):=cK
     _=2*r*n:=by ring
 have bs:0<μ*k/20:=by positivity
 have dk: (aq.card:ℝ)≤ (40*n/ (μ*k))*r:=by
   have bz: (S.card:ℝ)≤2*r*n:=by exact_mod_cast bK
   have h1: (aq.card:ℝ)* (μ*k/20)≤2*r*n:=bB.trans bz
   have h2: (aq.card:ℝ)≤ (2*r*n)/ (μ*k/20):=(le_div_iff₀ bs).mpr h1
   linarith [show (2* (r:ℝ)*n)/ (μ*k/20)=(40*n/ (μ*k))*r by ring]
 have eb: ((W∩A).card:ℝ)≤r:=by
   have h1: (W∩A).card≤W.card:=card_le_card inter_subset_left
   exact_mod_cast h1.trans hW
 have ds: (aA.card:ℝ)≤aq.card+ (W∩A).card:=by
   exact_mod_cast card_union_le aq (W∩A)
 linarith
lemma l9 {n k:ℕ} {μ:ℝ} (nn:0<μ) (nt:μ<1/100)
   (nr:0<k) (nB:99* (n:ℝ)≤100*k)
   {T:SimpleGraph (Fin k)} (hT:T.IsTree)
   (av:Fin k)
   (hV:∀x:Fin k,((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj x)).card≤
     ((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj av)).card)
   (nv:μ*k≤ (((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj av)).card:ℝ))
   {G:SimpleGraph (Fin n)} {u:Fin n} {A W:Finset (Fin n)}
   (hA:A.card=k) (ll:u∈A) (fm:∀v∈A,v≠u→G.Adj u v)
   (_huW:u∉W)
   {aq:Finset (Fin n)} (_hU_sub:aq⊆A) (gm:u∉aq)
   (gR:W∩A⊆aq)
   (fk:∀v∈A\aq,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (ni: (aq.card:ℝ)≤μ*k/10):
   ∃f:Fin k↪Fin n,let U:=T.map f
     (∀x,f x∈A)∧U≤G∧
     (∀w∈W,∀x y,U.Adj w x→U.Adj w y→x=y)∧
     (∀v≠u,min ((G.neighborSet v).ncard-1) (n/5)≤ ((G\U).neighborSet v).ncard)∧
     (n/5≤ ((G\U).neighborSet u).ncard∨∀w∈W,∀x,U.Adj w x→x=u):=by
 classical
 let hB:Finset (Fin k):=Finset.univ.filter (fun v=>T.degree v=1)
 let L₀:Finset (Fin k):=hB.filter (T.Adj av)
 have cb:∀ℓ∈L₀,T.degree ℓ=1:=fun ℓ hℓ=>
   (mem_filter.mp (mem_filter.mp hℓ).1).2
 have ec:av∉L₀:=fun h=> (T.ne_of_adj (mem_filter.mp h).2) rfl
 obtain ⟨m,nx,dj,cL,par,hl,ic,e3,eL⟩:=
   fZ hT av L₀ cb ec
 let State (r:ℕ):={ g:∀i:Fin m,i.1<r→Fin n//
   (∀i hi,g i hi∈A\aq)∧
   (∀i₁ bB i₂ cK,g i₁ bB=g i₂ cK→i₁=i₂)∧
   (∀ (eu:0<r),g ⟨0,dj⟩ eu=u)∧
   (∀i hi (aA:0< i.1),G.Adj (g (par i aA) ((e3 i aA).1.trans hi)) (g i hi))}
 have hh:∀r:ℕ,r≤ m→Nonempty (State r):=by
   intro r hr
   induction r with
   | zero=>
     refine ⟨⟨fun i hi=>absurd hi (Nat.not_lt_zero _),
       fun i hi=>absurd hi (Nat.not_lt_zero _),
       fun i₁ bB=>absurd bB (Nat.not_lt_zero _),
       fun h=>absurd h (Nat.not_lt_zero _),
       fun i hi=>absurd hi (Nat.not_lt_zero _)⟩⟩
   | succ r ih=>
     obtain ⟨⟨g,dc,er,et,cT⟩⟩:=ih (Nat.le_of_succ_le hr)
     by_cases fA:r=0
     · subst fA
       refine ⟨⟨fun i _=>u,fun i _=>mem_sdiff.mpr ⟨ll,gm⟩,
         fun i₁ bB i₂ cK _=>Fin.ext (by omega),
         fun _=>rfl,
         fun i hi aA=>by omega⟩⟩
     · have cy:0<r:=Nat.pos_of_ne_zero fA
       let i₀:Fin m:=⟨r,hr⟩
       let p₀:Fin m:=par i₀ cy
       have fa:p₀.1<r:=(e3 i₀ cy).1
       let vp:=g p₀ fa
       have ho:vp∈A\aq:=dc p₀ fa
       let ax:Finset (Fin n):=(Finset.univ.filter (fun i:Fin m=>i.1<r)).image
         (fun i=>if hi:i.1<r then g i hi else u)
       have fW:ax.card≤r:=by
         refine (Finset.card_image_le).trans ?_
         have hN: (Finset.univ.filter (fun i:Fin m=>i.1<r)).card≤ (Finset.univ:Finset (Fin r)).card:=by
           refine card_le_card_of_injOn (fun i:Fin m=> (⟨i.1%r,Nat.mod_lt _ cy⟩:Fin r)) ?_ ?_
           · intro i _;exact mem_univ _
           · intro i₁ bB i₂ cK h
             have h1:i₁.1<r:=(mem_filter.mp bB).2
             have h2:i₂.1<r:=(mem_filter.mp cK).2
             have hv:i₁.1%r=i₂.1%r:=congrArg Fin.val h
             rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hv
             exact Fin.ext hv
         exact hN.trans (by rw [card_fin])
       let ds:=(A.filter (G.Adj vp))\ (aq∪ax)
       have ew:ds.Nonempty:=by
         rw [←Finset.card_pos]
         have h1:=fk vp ho
         have nh: (A.filter (G.Adj vp)).card- (aq.card+ax.card)≤ds.card:=by
           have h2: (A.filter (G.Adj vp)).card≤ds.card+ (aq∪ax).card:=
             card_le_card_sdiff_add_card
           have h3:=card_union_le aq ax
           omega
         have fX:L₀.card≤k:=by
           have :=card_le_univ L₀
           rwa [Fintype.card_fin] at this
         have hE:r≤k-L₀.card-1:=by omega
         have nj: (ax.card:ℝ)≤ (k:ℝ)-L₀.card-1:=by
           have fw: (ax.card:ℝ)≤ ((k-L₀.card-1:ℕ):ℝ):=by
             exact_mod_cast fW.trans hE
           have fY:L₀.card+1≤k:=by omega
           have fy: ((k-L₀.card-1:ℕ):ℝ)=(k:ℝ)-L₀.card-1:=by
             have hU: (k-L₀.card-1:ℕ)=k- (L₀.card+1):=by omega
             rw [hU,Nat.cast_sub fY,Nat.cast_add,Nat.cast_one]
             ring
           linarith
         have nq: (0:ℝ)< ((A.filter (G.Adj vp)).card:ℝ)- (aq.card+ax.card):=by
           linarith
         have np:0< (A.filter (G.Adj vp)).card- (aq.card+ax.card):=by
           by_contra h0
           have : (A.filter (G.Adj vp)).card≤aq.card+ax.card:=by omega
           have : ((A.filter (G.Adj vp)).card:ℝ)≤aq.card+ax.card:=by exact_mod_cast this
           linarith
         omega
       let cq:=ew.choose
       have dk:cq∈ds:=ew.choose_spec
       have hJ:G.Adj vp cq:=(mem_filter.mp (mem_sdiff.mp dk).1).2
       have jb:cq∈A:=(mem_filter.mp (mem_sdiff.mp dk).1).1
       have ef:cq∉aq:=fun h=> (mem_sdiff.mp dk).2 (mem_union_left _ h)
       have eR:cq∉ax:=fun h=> (mem_sdiff.mp dk).2 (mem_union_right _ h)
       let g':∀i:Fin m,i.1<r+1→Fin n:=fun i hi=>
         if bz:i.1<r then g i bz else cq
       refine ⟨⟨g', ?_, ?_, ?_, ?_⟩⟩
       · intro i hi
         dsimp only [g']
         split_ifs with bz
         · exact dc i bz
         · exact mem_sdiff.mpr ⟨jb,ef⟩
       · intro i₁ bB i₂ cK heq
         dsimp only [g'] at heq
         by_cases h1:i₁.1<r<;>by_cases h2:i₂.1<r
         · rw [dif_pos h1,dif_pos h2] at heq
           exact er i₁ h1 i₂ h2 heq
         · exfalso
           rw [dif_pos h1,dif_neg h2] at heq
           apply eR
           rw [←heq]
           exact mem_image.mpr ⟨i₁,mem_filter.mpr ⟨mem_univ _,h1⟩,dif_pos h1⟩
         · exfalso
           rw [dif_neg h1,dif_pos h2] at heq
           apply eR
           rw [heq]
           exact mem_image.mpr ⟨i₂,mem_filter.mpr ⟨mem_univ _,h2⟩,dif_pos h2⟩
         · exact Fin.ext (by omega)
       · intro _
         dsimp only [g']
         rw [dif_pos cy]
         exact et cy
       · intro i hi aA
         dsimp only [g']
         by_cases bz:i.1<r
         · have el: (par i aA).1<r:=(e3 i aA).1.trans bz
           rw [dif_pos bz,dif_pos el]
           exact cT i bz aA
         · have hH:i.1=r:=by omega
           have hS:i=i₀:=Fin.ext hH
           subst hS
           have el: (par i₀ aA).1<r:=(e3 i₀ aA).1
           rw [dif_neg bz,dif_pos el]
           exact hJ
 obtain ⟨⟨g,dc,er,et,cT⟩⟩:=hh m le_rfl
 let ψ:Fin m↪Fin n:=
   ⟨fun i=>g i i.2,fun i₁ i₂ h=>er i₁ i₁.2 i₂ i₂.2 h⟩
 have jo:ψ ⟨0,dj⟩=u:=et dj
 have cR:∀i,ψ i∈A\aq:=fun i=>dc i i.2
 have hu:∀i j:Fin m,T.Adj (cL i) (cL j)→G.Adj (ψ i) (ψ j):=by
   intro i j aX
   rcases lt_trichotomy i.1 j.1 with hij | hij | hij
   · have fl:0<j.1:=by omega
     have h_eq:=eL j fl i hij aX
     subst h_eq
     exact cT j j.2 fl
   · have ie:i=j:=Fin.ext hij
     subst ie
     exact absurd aX (fun h=>T.ne_of_adj h rfl)
   · have aA:0< i.1:=by omega
     have h_eq:=eL i aA j hij aX.symm
     subst h_eq
     exact (cT i i.2 aA).symm
 let dH:Finset (Fin n):=Finset.univ.image ψ
 let B:Finset (Fin n):=A\dH
 have fB:dH⊆A:=by
   intro v hv
   rcases mem_image.mp hv with ⟨i,_,rfl⟩
   exact (mem_sdiff.mp (cR i)).1
 have nb:dH.card=m:=by
   rw [card_image_of_injective _ ψ.injective,card_fin]
 have gL:B.card=L₀.card:=by
   have h1:B.card=A.card-dH.card:=card_sdiff_of_subset fB
   have fX:L₀.card≤k:=by
     have :=card_le_univ L₀
     rwa [Fintype.card_fin] at this
   omega
 let bij:L₀≃B:=(L₀.equivFin).trans ((Fin.castOrderIso gL.symm).toEquiv.trans B.equivFin.symm)
 have cr:∀x:Fin k,x∉L₀→∃i:Fin m,cL i=x:=by
   intro x hx
   have ft:x∈ ((L₀ᶜ:Finset (Fin k)):Set (Fin k)):=mem_compl.mpr hx
   rw [←hl] at ft
   exact ft
 let es:Fin k→Fin n:=fun x=>
   if hx:x∈L₀ then (bij ⟨x,hx⟩).1
   else ψ (cr x hx).choose
 have hF:Function.Injective es:=by
   intro x₁ x₂ heq
   dsimp only [es] at heq
   by_cases h1:x₁∈L₀<;>by_cases h2:x₂∈L₀
   · rw [dif_pos h1,dif_pos h2] at heq
     have ij: (⟨x₁,h1⟩:L₀)=⟨x₂,h2⟩:=bij.injective (Subtype.ext heq)
     exact congrArg Subtype.val ij
   · exfalso
     rw [dif_pos h1,dif_neg h2] at heq
     have cx:=(bij ⟨x₁,h1⟩).2
     rw [heq] at cx
     exact (mem_sdiff.mp cx).2 (mem_image_of_mem ψ (mem_univ _))
   · exfalso
     rw [dif_neg h1,dif_pos h2] at heq
     have cx:=(bij ⟨x₂,h2⟩).2
     rw [←heq] at cx
     exact (mem_sdiff.mp cx).2 (mem_image_of_mem ψ (mem_univ _))
   · rw [dif_neg h1,dif_neg h2] at heq
     have hi:=ψ.injective heq
     have fw:=(cr x₁ h1).choose_spec
     have fy:=(cr x₂ h2).choose_spec
     rw [←fw,←fy,hi]
 let f:Fin k↪Fin n:=⟨es,hF⟩
 have hn:∀x (hx:x∈L₀),f x=(bij ⟨x,hx⟩).1:=fun x hx=>dif_pos hx
 have bK:∀x (hx:x∉L₀),∃i:Fin m,f x=ψ i∧cL i=x:=by
   intro x hx
   refine ⟨(cr x hx).choose,dif_neg hx,(cr x hx).choose_spec⟩
 have ck:f av=u:=by
   obtain ⟨i,bs,eb⟩:=bK av ec
   have eu:i=⟨0,dj⟩:=cL.injective (eb.trans ic.symm)
   rw [bs,eu,jo]
 have dT:∀x,f x∈A:=by
   intro x
   by_cases hx:x∈L₀
   · rw [hn x hx]
     exact (mem_sdiff.mp (bij ⟨x,hx⟩).2).1
   · obtain ⟨i,bs,_⟩:=bK x hx
     rw [bs]
     exact (mem_sdiff.mp (cR i)).1
 have fe:T.map f≤G:=by
   intro a b hab
   rcases (map_adj f T a b).mp hab with ⟨x,y,aX,rfl,rfl⟩
   by_cases hx:x∈L₀<;>by_cases hy:y∈L₀
   · exfalso
     have bm:=cb x hx
     rw [degree_eq_one_iff_existsUnique_adj] at bm
     rcases bm with ⟨w,_,aY⟩
     have h1:w=av:=(aY av (mem_filter.mp hx).2.symm).symm
     have h2:w=y:=(aY y aX).symm
     exact ec (h1▸h2▸hy)
   · have bm:=cb x hx
     rw [degree_eq_one_iff_existsUnique_adj] at bm
     rcases bm with ⟨_,_,aY⟩
     have hY:y=av:=(aY y aX).trans (aY av (mem_filter.mp hx).2.symm).symm
     subst hY
     rw [ck]
     exact (fm (f x) (dT x) (ck▸f.injective.ne (T.ne_of_adj aX))).symm
   · have bm:=cb y hy
     rw [degree_eq_one_iff_existsUnique_adj] at bm
     rcases bm with ⟨_,_,aY⟩
     have hX:x=av:=(aY x aX.symm).trans (aY av (mem_filter.mp hy).2.symm).symm
     subst hX
     rw [ck]
     exact fm (f y) (dT y) (ck▸f.injective.ne (T.ne_of_adj aX.symm))
   · obtain ⟨i,bs,eb⟩:=bK x hx
     obtain ⟨j,ky,lh⟩:=bK y hy
     rw [bs,ky]
     exact hu i j (eb▸lh▸aX)
 have eg:∀w∈W,∀y,(T.map f).Adj w y→y=u:=by
   intro w hw y aX
   rcases (map_adj f T w y).mp aX with ⟨x,x',kc,ea,rfl⟩
   have fj:x∈L₀:=by
     by_contra hM
     obtain ⟨i,bs,_⟩:=bK x hM
     have gs:w∉aq:=by
       rw [←ea,bs]
       exact (mem_sdiff.mp (cR i)).2
     have jc:w∈A:=ea▸dT x
     exact gs (gR (mem_inter.mpr ⟨hw,jc⟩))
   have bm:=cb x fj
   rw [degree_eq_one_iff_existsUnique_adj] at bm
   rcases bm with ⟨_,_,aY⟩
   have hK:x'=av:=(aY x' kc).trans (aY av (mem_filter.mp fj).2.symm).symm
   rw [hK,ck]
 refine ⟨f,dT,fe, ?_, ?_,Or.inr eg⟩
 · intro w hw x y lz na
   exact (eg w hw x lz).trans (eg w hw y na).symm
 · intro v lr
   have ey: ((G\T.map f).neighborSet v).ncard=
       (G.neighborSet v).ncard- ((T.map f).neighborSet v).ncard:=by
     have hO: (T.map f).neighborFinset v⊆G.neighborFinset v:=by
       intro z hz
       exact (mem_neighborFinset G v z).mpr (fe ((mem_neighborFinset (T.map f) v z).mp hz))
     have h_eq: (G\T.map f).neighborFinset v=G.neighborFinset v\ (T.map f).neighborFinset v:=by
       ext z;simp [mem_neighborFinset]
     have ko: ((G\T.map f).neighborSet v).ncard=((G\T.map f).neighborFinset v).card:=by
       rw [←Set.ncard_coe_finset ((G\T.map f).neighborFinset v),coe_neighborFinset]
     have kt: (G.neighborSet v).ncard=(G.neighborFinset v).card:=by
       rw [←Set.ncard_coe_finset (G.neighborFinset v),coe_neighborFinset]
     have kx: ((T.map f).neighborSet v).ncard=((T.map f).neighborFinset v).card:=by
       rw [←Set.ncard_coe_finset ((T.map f).neighborFinset v),coe_neighborFinset]
     rw [ko,kt,kx,h_eq,card_sdiff_of_subset hO]
   by_cases fb:v∈Set.range f
   · rcases fb with ⟨x,rfl⟩
     have fL: ((T.map f).neighborSet (f x)).ncard=T.degree x:=by
       have hc: (T.neighborSet x).ncard=(T.neighborFinset x).card:=by
         rw [←Set.ncard_coe_finset (T.neighborFinset x),coe_neighborFinset]
       rw [neighborSet_map,Set.ncard_image_of_injective _ f.injective,hc]
       convert card_neighborFinset_eq_degree (G:=T) (v:=x)
     rw [ey,fL]
     by_cases hx:x∈L₀
     · have hR:T.degree x=1:=cb x hx
       rw [hR]
       exact min_le_left _ _
     · obtain ⟨i,bs,eb⟩:=bK x hx
       have gK:x≠av:=fun h=>lr (by rw [h,ck])
       have nm:3*T.degree x≤2*k-1:=jn hT av hV gK
       have ef:f x∈A\aq:=by rw [bs];exact cR i
       have hC: ((A.filter (G.Adj (f x))).card:ℝ)≥ (1-μ/10)*k:=fk (f x) ef
       have fR: (A.filter (G.Adj (f x))).card≤ (G.neighborSet (f x)).ncard:=by
         have hc: (G.neighborSet (f x)).ncard=(G.neighborFinset (f x)).card:=by
           rw [←Set.ncard_coe_finset (G.neighborFinset (f x)),coe_neighborFinset]
         rw [hc]
         exact card_le_card (fun z hz=> (mem_neighborFinset G (f x) z).mpr (mem_filter.mp hz).2)
       have hZ:n/5≤ (G.neighborSet (f x)).ncard-T.degree x:=by
         have ny: ((1-μ/10)*k:ℝ)≤ (G.neighborSet (f x)).ncard:=
           hC.trans (by exact_mod_cast fR)
         have nA: (T.degree x:ℝ)≤ (2*k:ℝ)/3:=by
           have : (3*T.degree x:ℝ)≤2*k:=by exact_mod_cast (by omega :3*T.degree x≤2*k)
           linarith
         have nw: (0.99:ℝ)*n≤k:=by linarith
         have nC: ((n/5:ℕ):ℝ)≤ (n:ℝ)/5:=by
           have : ((n/5:ℕ):ℝ)*5≤n:=by exact_mod_cast Nat.div_mul_le_self n 5
           linarith
         have h4: ((n/5+T.degree x:ℕ):ℝ)≤ ((G.neighborSet (f x)).ncard:ℝ):=by
           rw [Nat.cast_add]
           nlinarith
         have nk:n/5+T.degree x≤ (G.neighborSet (f x)).ncard:=by
           exact_mod_cast h4
         omega
       exact le_trans (min_le_right _ _) hZ
   · have ga: (T.map f).neighborSet v= ∅ :=by
       ext z
       simp only [mem_neighborSet,map_adj,Set.mem_empty_iff_false,iff_false,not_exists,not_and]
       intro x _ _ ea _
       exact fb ⟨x,ea⟩
     rw [ey,ga,Set.ncard_empty,Nat.sub_zero]
     exact le_trans (min_le_left _ _) (Nat.sub_le _ _)
lemma dI {x:ℝ} (hx: |x| ≤1):
   Real.exp x≤1+x+x^2:=by
 have h:=(abs_sub_le_iff.mp (Real.abs_exp_sub_one_sub_id_le hx)).1
 linarith
lemma g2 {x:ℝ} (hx:0<x) {p:ℕ} (_hp:0<p):
   Real.exp (-x)≤ (p.factorial:ℝ)/x^p:=by
 have ax:=Real.sum_le_exp_of_nonneg hx.le (p+1)
 have av:x^p/ (p.factorial:ℝ)≤∑i∈Finset.range (p+1),x^i/ (i.factorial:ℝ):=by
   refine Finset.single_le_sum (fun i _=>div_nonneg (pow_nonneg hx.le i) (Nat.cast_nonneg _)) ?_
   exact Finset.mem_range.mpr (Nat.lt_succ_self p)
 have aA:x^p/ (p.factorial:ℝ)≤Real.exp x:=av.trans ax
 have aq:0<x^p:=pow_pos hx p
 rw [Real.exp_neg,le_div_iff₀ aq]
 calc (Real.exp x)⁻¹*x^p
     =(Real.exp x)⁻¹* (x^p/ (p.factorial:ℝ))* (p.factorial:ℝ):=by field_simp
   _≤ (Real.exp x)⁻¹*Real.exp x* (p.factorial:ℝ):=by
       gcongr
   _=(p.factorial:ℝ):=by rw [inv_mul_cancel₀ (Real.exp_pos x).ne',one_mul]
section RandomGreedy
variable {n m:ℕ}
noncomputable def aW (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (par:∀i:Fin m,0< i.1→Fin m)
   (ψ:Fin m→Fin n) (i:Fin m) (hi:0< i.1):Finset (Fin n):=
 (A.filter (G.Adj (ψ (par i hi))))\ (aq∪ (Finset.univ.filter (fun j:Fin m=>j.1< i.1)).image ψ)
lemma n5 {A aq:Finset (Fin n)} {G:SimpleGraph (Fin n)}
   {par:∀i:Fin m,0< i.1→Fin m} (aX:∀i hi,(par i hi).1< i.1)
   {ψ:Fin m→Fin n} {i₀:Fin m} {v:Fin n}
   {i:Fin m} (hi:0< i.1) (aY:i.1≤ i₀.1):
   aW A aq G par (Function.update ψ i₀ v) i hi=aW A aq G par ψ i hi:=by
 have aA:par i hi≠i₀:=by
   intro heq
   have h1:=aX i hi
   rw [heq] at h1
   omega
 simp only [aW,Function.update_of_ne aA]
 congr 2
 refine Finset.image_congr (fun j hj=> ?_)
 have av:j.1< i.1:=(mem_filter.mp hj).2
 have ax:j≠i₀:=fun heq=>by rw [heq] at av;omega
 exact Function.update_of_ne ax v ψ
noncomputable def aj (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (par:∀i:Fin m,0< i.1→Fin m):
   ℕ→ ((Fin m→Fin n)→ℝ)→ (Fin m→Fin n)→ℝ
 | 0,f,ψ=>f ψ
 | t+1,f,ψ=>
   let r:=m- (t+1)
   if hr:r< m then
     if av:0<r then
       let i:Fin m:=⟨r,hr⟩
       let C:=aW A aq G par ψ i av
       if C.Nonempty then
         (∑v∈C,aj A aq G par t f (Function.update ψ i v))/ (C.card:ℝ)
       else 0
     else 0
   else 0
lemma ia (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (par:∀i:Fin m,0< i.1→Fin m):
   ∀t (f g: (Fin m→Fin n)→ℝ) (ψ:Fin m→Fin n),
     aj A aq G par t (fun x=>f x+g x) ψ=
       aj A aq G par t f ψ+aj A aq G par t g ψ:=by
 intro t
 induction t with
 | zero=>intro f g ψ;rfl
 | succ t ih=>
   intro f g ψ
   dsimp only [aj]
   split_ifs with hr ax av
   · simp_rw [ih,Finset.sum_add_distrib,add_div]
   · simp
   · simp
   · simp
lemma i0 (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (par:∀i:Fin m,0< i.1→Fin m):
   ∀t (c:ℝ) (f: (Fin m→Fin n)→ℝ) (ψ:Fin m→Fin n),
     aj A aq G par t (fun x=>c*f x) ψ=
       c*aj A aq G par t f ψ:=by
 intro t
 induction t with
 | zero=>intro c f ψ;rfl
 | succ t ih=>
   intro c f ψ
   dsimp only [aj]
   split_ifs with hr ax av
   · simp_rw [ih,←Finset.mul_sum,mul_div_assoc]
   · simp
   · simp
   · simp
lemma f1 {ι:Type*} (S:Finset ι)
   (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (par:∀i:Fin m,0< i.1→Fin m):
   ∀t (f:ι→ (Fin m→Fin n)→ℝ) (ψ:Fin m→Fin n),
     aj A aq G par t (fun x=>∑s∈S,f s x) ψ=
       ∑s∈S,aj A aq G par t (f s) ψ:=by
 intro t f ψ
 induction S using Finset.induction_on with
 | empty=>
   simp only [Finset.sum_empty]
   clear f
   induction t generalizing ψ with
   | zero=>rfl
   | succ t ih=>
     dsimp only [aj]
     split_ifs with hr ax av
     · simp_rw [ih,Finset.sum_const_zero,zero_div]
     · rfl
     · rfl
     · rfl
 | insert a S ha ihS=>
   simp only [Finset.sum_insert ha]
   rw [ia,ihS]
def au (A aA:Finset (Fin n)) (G:SimpleGraph (Fin n)) (u:Fin n)
   (ax:0< m) (par:∀i:Fin m,0< i.1→Fin m)
   (r:ℕ) (ψ:Fin m→Fin n):Prop:=
 ψ ⟨0,ax⟩=u∧
 (∀j:Fin m,j.1<r→ψ j∈A\aA)∧
 (∀aq av:Fin m,aq.1<r→av.1<r→ψ aq=ψ av→aq=av)∧
 (∀j:Fin m,j.1<r→ (hj:0<j.1)→G.Adj (ψ (par j hj)) (ψ j))
lemma eO {A aA:Finset (Fin n)} {G:SimpleGraph (Fin n)} {u:Fin n}
   {bm:0< m} {par:∀i:Fin m,0< i.1→Fin m}
   (ck:∀i hi,(par i hi).1< i.1)
   {r:ℕ} (hr:r< m) (cx:0<r) {ψ:Fin m→Fin n}
   (dH:au A aA G u bm par r ψ)
   {v:Fin n} (hv:v∈aW A aA G par ψ ⟨r,hr⟩ cx):
   au A aA G u bm par (r+1) (Function.update ψ ⟨r,hr⟩ v):=by
 rcases dH with ⟨h0,dk,hinj,dj⟩
 have ds: (⟨0,bm⟩:Fin m)≠ ⟨r,hr⟩:=by
   intro h;have :=congrArg Fin.val h;dsimp at this;omega
 have dc:v∈A\aA:=by
   refine Finset.mem_sdiff.mpr ⟨(mem_filter.mp (Finset.mem_sdiff.mp hv).1).1, ?_⟩
   intro hu
   exact (Finset.mem_sdiff.mp hv).2 (mem_union_left _ hu)
 have cT:G.Adj (ψ (par ⟨r,hr⟩ cx)) v:=(mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
 have cb:∀j:Fin m,j.1<r→ψ j≠v:=by
   intro j hj heq
   apply (Finset.mem_sdiff.mp hv).2
   refine mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,heq⟩)
 refine ⟨?_, ?_, ?_, ?_⟩
 · rwa [Function.update_of_ne ds]
 · intro j hj
   by_cases aX:j.1<r
   · have dT:j≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     rw [Function.update_of_ne dT]
     exact dk j aX
   · have aY:j.1=r:=by omega
     have bs:j=⟨r,hr⟩:=Fin.ext aY
     rw [bs,Function.update_self]
     exact dc
 · intro aq av h1 h2 heq
   by_cases cq:aq.1<r<;>by_cases cr:av.1<r
   · have bz:aq≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     have bB:av≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     rw [Function.update_of_ne bz,Function.update_of_ne bB] at heq
     exact hinj aq av cq cr heq
   · exfalso
     have bz:aq≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     have cK:av.1=r:=by omega
     have cR:av=⟨r,hr⟩:=Fin.ext cK
     rw [Function.update_of_ne bz,cR,Function.update_self] at heq
     exact cb aq cq heq
   · exfalso
     have bB:av≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     have cy:aq.1=r:=by omega
     have cL:aq=⟨r,hr⟩:=Fin.ext cy
     rw [cL,Function.update_self,Function.update_of_ne bB] at heq
     exact cb av cr heq.symm
   · exact Fin.ext (by omega)
 · intro j hj ax
   by_cases aX:j.1<r
   · have hn:j≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     have e3: (par j ax).1<r:=(ck j ax).trans aX
     have bK:par j ax≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     rw [Function.update_of_ne bK,Function.update_of_ne hn]
     exact dj j aX ax
   · have aY:j.1=r:=by omega
     have bs:j=⟨r,hr⟩:=Fin.ext aY
     subst bs
     have e3: (par ⟨r,hr⟩ ax).1<r:=ck ⟨r,hr⟩ ax
     have bK:par ⟨r,hr⟩ ax≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     rw [Function.update_of_ne bK,Function.update_self]
     exact cT
lemma eW (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n)) (u:Fin n)
   (av:0< m) (par:∀i:Fin m,0< i.1→Fin m)
   (bm:∀i hi,(par i hi).1< i.1)
   (f g: (Fin m→Fin n)→ℝ)
   (bs:∀ψ,au A aq G u av par m ψ→f ψ≤g ψ):
   ∀t r (_hr:r+t=m) (_hr1:1≤r) (ψ:Fin m→Fin n),
     au A aq G u av par r ψ→
     aj A aq G par t f ψ≤aj A aq G par t g ψ:=by
 intro t
 induction t with
 | zero=>
   intro r hr _ ψ aA
   have bz:r=m:=by omega
   subst bz
   exact bs ψ aA
 | succ t ih=>
   intro r hr bK ψ aA
   dsimp only [aj]
   have ax:m- (t+1)< m:=by omega
   have aX:0< m- (t+1):=by omega
   have h_eq:m- (t+1)=r:=by omega
   rw [dif_pos ax,dif_pos aX]
   split_ifs with bB
   · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
     refine Finset.sum_le_sum (fun v hv=> ?_)
     have aY:au A aq G u av par (m- (t+1)+1)
         (Function.update ψ ⟨m- (t+1),ax⟩ v):=
       eO bm ax aX (h_eq▸aA) hv
     exact ih (m- (t+1)+1) (by omega) (by omega) _ aY
   · exact le_rfl
lemma jT (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n)) (u:Fin n)
   (aA:0< m) (par:∀i:Fin m,0< i.1→Fin m)
   (cR:∀i hi,(par i hi).1< i.1)
   (cL:∀r (hr:r< m) (ax:0<r) ψ,
     au A aq G u aA par r ψ→
     (aW A aq G par ψ ⟨r,hr⟩ ax).Nonempty)
   (f: (Fin m→Fin n)→ℝ):
   ∀t r (_hr:r+t=m) (_hr1:1≤r) (ψ:Fin m→Fin n),
     au A aq G u aA par r ψ→
     ∃aX,au A aq G u aA par m aX∧f aX≤aj A aq G par t f ψ:=by
 intro t
 induction t with
 | zero=>
   intro r hr _ ψ aY
   have cT:r=m:=by omega
   subst cT
   exact ⟨ψ,aY,le_rfl⟩
 | succ t ih=>
   intro r hr dc ψ aY
   have av:m- (t+1)< m:=by omega
   have ax:0< m- (t+1):=by omega
   have h_eq:m- (t+1)=r:=by omega
   have bz:au A aq G u aA par (m- (t+1)) ψ:=h_eq▸aY
   have bm:=cL (m- (t+1)) av ax ψ bz
   let C:=aW A aq G par ψ ⟨m- (t+1),av⟩ ax
   have cb:aj A aq G par (t+1) f ψ=
       (∑v∈C,aj A aq G par t f (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ):=by
     dsimp only [aj]
     rw [dif_pos av,dif_pos ax,if_pos bm]
   obtain ⟨bK,cK,ck⟩:∃bK∈C,
       aj A aq G par t f (Function.update ψ ⟨m- (t+1),av⟩ bK)≤
       (∑v∈C,aj A aq G par t f (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ):=by
     by_contra bB
     push Not at bB
     have cx: (0:ℝ)<C.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr bm)
     have bs: (∑v∈C,(∑w∈C,aj A aq G par t f
         (Function.update ψ ⟨m- (t+1),av⟩ w))/ (C.card:ℝ))<
         ∑v∈C,aj A aq G par t f (Function.update ψ ⟨m- (t+1),av⟩ v):=
       Finset.sum_lt_sum_of_nonempty bm (fun v hv=>bB v hv)
     rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ cx.ne'] at bs
     exact lt_irrefl _ bs
   have cy:=eO cR av ax bz cK
   obtain ⟨aX,cq,cr⟩:=ih (m- (t+1)+1) (by omega) (by omega) _ cy
   exact ⟨aX,cq,cr.trans (ck.trans_eq cb.symm)⟩
lemma g9 (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n)) (u:Fin n)
   (aA:0< m) (par:∀i:Fin m,0< i.1→Fin m)
   (dj:∀i hi,(par i hi).1< i.1)
   (dc:∀r (hr:r< m) (ax:0<r) ψ,
     au A aq G u aA par r ψ→
     (aW A aq G par ψ ⟨r,hr⟩ ax).Nonempty)
   (M:ℕ→ (Fin m→Fin n)→ℝ) (factor:ℕ→ℝ)
   (ck:∀r,0≤factor r)
   (aX:ℕ) (bm:1≤aX)
   (cK:∀r (hr:r< m) (ax:aX≤r) ψ,
     au A aq G u aA par r ψ→
     (∑v∈aW A aq G par ψ ⟨r,hr⟩ (Nat.lt_of_lt_of_le bm ax),
       M (r+1) (Function.update ψ ⟨r,hr⟩ v))/
       ((aW A aq G par ψ ⟨r,hr⟩ (Nat.lt_of_lt_of_le bm ax)).card:ℝ)≤M r ψ*factor r):
   ∀t r (_hr:r+t=m) (_hr_ge:aX≤r) (ψ:Fin m→Fin n),
     au A aq G u aA par r ψ→
     aj A aq G par t (M m) ψ≤M r ψ*∏j∈Finset.Ico r m,factor j:=by
 intro t
 induction t with
 | zero=>
   intro r hr _ ψ _
   have ds:r=m:=by omega
   subst ds
   simp [aj]
 | succ t ih=>
   intro r hr cL ψ bs
   have av:m- (t+1)< m:=by omega
   have ax:0< m- (t+1):=by omega
   have h_eq:m- (t+1)=r:=by omega
   have aY:au A aq G u aA par (m- (t+1)) ψ:=h_eq▸bs
   have dk:=dc (m- (t+1)) av ax ψ aY
   let C:=aW A aq G par ψ ⟨m- (t+1),av⟩ ax
   have cq:aj A aq G par (t+1) (M m) ψ=
       (∑v∈C,aj A aq G par t (M m) (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ):=by
     dsimp only [aj]
     rw [dif_pos av,dif_pos ax,if_pos dk]
   rw [cq]
   have bz:0≤∏j∈Finset.Ico (r+1) m,factor j:=
     Finset.prod_nonneg (fun j _=>ck j)
   have cx: (∑v∈C,aj A aq G par t (M m) (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ)≤
       (∑v∈C,M (r+1) (Function.update ψ ⟨m- (t+1),av⟩ v)*∏j∈Finset.Ico (r+1) m,factor j)/ (C.card:ℝ):=by
     refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
     refine Finset.sum_le_sum (fun v hv=> ?_)
     have cR:au A aq G u aA par (m- (t+1)+1)
         (Function.update ψ ⟨m- (t+1),av⟩ v):=
       eO dj av ax aY hv
     have cT:=ih (m- (t+1)+1) (by omega) (by omega) _ cR
     simpa [h_eq] using cT
   have bB: (∑v∈C,M (r+1) (Function.update ψ ⟨m- (t+1),av⟩ v)*
       ∏j∈Finset.Ico (r+1) m,factor j)/ (C.card:ℝ)=
       ((∑v∈C,M (r+1) (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ))*
       ∏j∈Finset.Ico (r+1) m,factor j:=by
     rw [←Finset.sum_mul,div_mul_eq_mul_div]
   have cr:=cK r (by omega) cL ψ bs
   have cy: (⟨m- (t+1),av⟩:Fin m)=⟨r,by omega⟩:=Fin.ext h_eq
   have cb: (∑v∈C,M (r+1) (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ)≤M r ψ*factor r:=by
     dsimp only [C]
     simpa only [cy] using cr
   have bK:factor r*∏j∈Finset.Ico (r+1) m,factor j=∏j∈Finset.Ico r m,factor j:=by
     exact (Finset.prod_eq_prod_Ico_succ_bot (by omega :r< m) factor).symm
   calc (∑v∈C,aj A aq G par t (M m) (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ)
       ≤ ((∑v∈C,M (r+1) (Function.update ψ ⟨m- (t+1),av⟩ v))/ (C.card:ℝ))*
         ∏j∈Finset.Ico (r+1) m,factor j:=cx.trans_eq bB
     _≤ (M r ψ*factor r)*∏j∈Finset.Ico (r+1) m,factor j:=
         mul_le_mul_of_nonneg_right cb bz
     _=M r ψ* (factor r*∏j∈Finset.Ico (r+1) m,factor j):=mul_assoc _ _ _
     _=M r ψ*∏j∈Finset.Ico r m,factor j:=by rw [bK]
end RandomGreedy
section BranchBHelpers
noncomputable def ag {n m:ℕ} (r:ℕ) (ψ:Fin m→Fin n):Finset (Fin n):=
 (Finset.univ.filter (fun j:Fin m=>j.1<r)).image ψ
lemma eF {n m:ℕ} {r:ℕ} {ψ:Fin m→Fin n} {i₀:Fin m} {v:Fin n}
   (ax:r≤ i₀.1):
   ag r (Function.update ψ i₀ v)=ag r ψ:=by
 refine Finset.image_congr (fun j hj=> ?_)
 have aq:j.1<r:=(mem_filter.mp hj).2
 have av:j≠i₀:=fun heq=>by rw [heq] at aq;omega
 exact Function.update_of_ne av v ψ
lemma gv {n m:ℕ} {r:ℕ} (hr:r< m) (ψ:Fin m→Fin n) (v:Fin n):
   ag (r+1) (Function.update ψ ⟨r,hr⟩ v)=insert v (ag r ψ):=by
 ext w
 simp only [ag,mem_image,mem_filter,mem_univ,true_and,mem_insert]
 constructor
 · rintro ⟨j,hj,rfl⟩
   by_cases aA:j.1<r
   · have aq:j≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     rw [Function.update_of_ne aq]
     exact Or.inr ⟨j,aA,rfl⟩
   · have av:j.1=r:=by omega
     have ax:j=⟨r,hr⟩:=Fin.ext av
     rw [ax,Function.update_self]
     exact Or.inl rfl
 · rintro (rfl | ⟨j,hj,rfl⟩)
   · exact ⟨⟨r,hr⟩,Nat.lt_succ_self r,Function.update_self _ _ _⟩
   · have aq:j≠ ⟨r,hr⟩:=fun h=>by have :=congrArg Fin.val h;dsimp at this;omega
     exact ⟨j,by omega,Function.update_of_ne aq _ _⟩
lemma n7 {n m:ℕ} (r:ℕ) (ψ:Fin m→Fin n):
   (ag r ψ).card≤r:=by
 refine Finset.card_image_le.trans ?_
 by_cases ax:r=0
 · subst ax;simp
 · have aA:0<r:=Nat.pos_of_ne_zero ax
   have aX: (Finset.univ.filter (fun j:Fin m=>j.1<r)).card≤ (Finset.univ:Finset (Fin r)).card:=by
     refine card_le_card_of_injOn (fun j:Fin m=> (⟨j.1%r,Nat.mod_lt _ aA⟩:Fin r)) ?_ ?_
     · intro j _;exact mem_univ _
     · intro aq aY av bm h
       have h1:aq.1<r:=(mem_filter.mp aY).2
       have h2:av.1<r:=(mem_filter.mp bm).2
       have hv:aq.1%r=av.1%r:=congrArg Fin.val h
       rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hv
       exact Fin.ext hv
   exact aX.trans (by rw [card_fin])
lemma kE {n m:ℕ} {A aA:Finset (Fin n)} {G:SimpleGraph (Fin n)} {u:Fin n}
   {ax:0< m} {par:∀i:Fin m,0< i.1→Fin m}
   {r:ℕ} (hr:r≤ m) {ψ:Fin m→Fin n}
   (bz:au A aA G u ax par r ψ):
   (ag r ψ).card=r∧ag r ψ⊆A:=by
 rcases bz with ⟨_,bs,hinj,_⟩
 refine ⟨?_, ?_⟩
 · rw [ag,Finset.card_image_of_injOn (fun aq aY av bm heq=>
     hinj aq av (mem_filter.mp aY).2 (mem_filter.mp bm).2 heq)]
   have aX: (Finset.univ.filter (fun j:Fin m=>j.1<r)).card=(Finset.univ:Finset (Fin r)).card:=by
     refine Finset.card_bij (fun j hj=> (⟨j.1,(mem_filter.mp hj).2⟩:Fin r)) ?_ ?_ ?_
     · intro _ _;exact mem_univ _
     · intro aq _ av _ h;exact Fin.ext (congrArg (Fin.val:Fin r→ℕ) h)
     · intro b _;exact ⟨⟨b.1,lt_of_lt_of_le b.2 hr⟩,mem_filter.mpr ⟨mem_univ _,b.2⟩,Fin.ext rfl⟩
   rw [aX,card_fin]
 · intro w hw
   rcases mem_image.mp hw with ⟨j,hj,rfl⟩
   exact (Finset.mem_sdiff.mp (bs j (mem_filter.mp hj).2)).1
noncomputable def af {n m:ℕ} (Y:ℕ→ (Fin m→Fin n)→ℝ) (aq:ℝ) (i₀:ℕ):
   ℕ→ (Fin m→Fin n)→ℝ
 | 0,ψ=>Y i₀ ψ
 | t+1,ψ=>if af Y aq i₀ t ψ≤aq then Y (i₀+t+1) ψ else af Y aq i₀ t ψ
lemma ma {n m:ℕ} (Y:ℕ→ (Fin m→Fin n)→ℝ) (aq:ℝ) (i₀:ℕ):
   ∀t ψ,af Y aq i₀ t ψ≤aq→
     af Y aq i₀ t ψ=Y (i₀+t) ψ∧∀s≤t,Y (i₀+s) ψ≤aq:=by
 intro t
 induction t with
 | zero=>
   intro ψ h
   exact ⟨rfl,fun s hs=>by
     have :s=0:=by omega
     subst this
     exact h⟩
 | succ t ih=>
   intro ψ h
   dsimp only [af] at h⊢
   by_cases av:af Y aq i₀ t ψ≤aq
   · rw [if_pos av] at h⊢
     obtain ⟨_,ax⟩:=ih ψ av
     refine ⟨by ring_nf,fun s hs=> ?_⟩
     by_cases aX:s≤t
     · exact ax s aX
     · have aA:s=t+1:=by omega
       subst aA
       simpa [add_assoc] using h
   · rw [if_neg av] at h
     exact absurd h av
lemma kv {n m:ℕ} (Y:ℕ→ (Fin m→Fin n)→ℝ) (aq:ℝ) (i₀:ℕ):
   ∀t ψ,(∀s≤t,Y (i₀+s) ψ≤aq)→af Y aq i₀ t ψ=Y (i₀+t) ψ:=by
 intro t
 induction t with
 | zero=>intro ψ _;rfl
 | succ t ih=>
   intro ψ av
   dsimp only [af]
   have aA:af Y aq i₀ t ψ=Y (i₀+t) ψ:=ih ψ (fun s hs=>av s (by omega))
   have ax:af Y aq i₀ t ψ≤aq:=aA▸av t (Nat.le_succ t)
   rw [if_pos ax,add_assoc]
lemma dL {n m:ℕ} (Y:ℕ→ (Fin m→Fin n)→ℝ) (aq:ℝ) (i₀:ℕ):
   ∀t (ψ:Fin m→Fin n) (i:Fin m) (v:Fin n),
     (∀r≤ i₀+t,Y r (Function.update ψ i v)=Y r ψ)→
     af Y aq i₀ t (Function.update ψ i v)=af Y aq i₀ t ψ:=by
 intro t
 induction t with
 | zero=>intro ψ i v hY;exact hY i₀ (by omega)
 | succ t ih=>
   intro ψ i v hY
   dsimp only [af]
   have av:=ih ψ i v (fun r hr=>hY r (by omega))
   rw [av,hY (i₀+t+1) (by omega)]
end BranchBHelpers
lemma f8 {L n k r:ℕ} (hL:2≤L)
   (dT:10^105*L^18≤n)
   (aA:10^28*L^4*r≤n)
   (_hk_le:k≤n) (dj:n<k+r):
   let μ:ℝ:=1/ (10^12* (L:ℝ)^2)
   let s:ℕ:=k/ (2*L)
   n≤2*k∧
   10^104*L^18≤k∧
   0<k∧
   99* (n:ℝ)≤100*k∧
   (r:ℝ)≤n/ (10^28* (L:ℝ)^4)∧
   (k:ℝ)/ (3*L)≤ s∧
   (s:ℝ)≤k/ (2*L)∧
   0<s∧
   (10^90:ℝ)≤μ*k∧
   μ*k≤ (s:ℝ)/100:=by
 intro μ s
 have aX:0<L:=by omega
 have cq:1≤L^4:=Nat.one_le_pow 4 L aX
 have bz:1≤L^18:=Nat.one_le_pow 18 L aX
 have dk:10^28*r≤n:=by
   have h1:10^28*r≤10^28*L^4*r:=by nlinarith
   exact h1.trans aA
 have bK:n≤2*k:=by omega
 have aq:10^104*L^18≤k:=by omega
 have cy:0<k:=by
   have cT:0<10^104*L^18:=Nat.mul_pos (by positivity) bz
   exact lt_of_lt_of_le cT aq
 have eb: (2:ℝ)≤L:=by exact_mod_cast hL
 have ea: (1:ℝ)≤ (L:ℝ)^4:=by exact_mod_cast cq
 have cb: (r:ℝ)≤ (n:ℝ)/ (10^28* (L:ℝ)^4):=by
   have h1: (10^28* (L:ℝ)^4)*r≤n:=by exact_mod_cast aA
   rw [le_div_iff₀ (by positivity)]
   linarith
 have cx:99* (n:ℝ)≤100*k:=by
   have h1: (n:ℝ)<k+r:=by exact_mod_cast dj
   have h2: (r:ℝ)≤n/100:=by
     have h3:100* (r:ℝ)≤10^28* (L:ℝ)^4*r:=by nlinarith
     have h4: (10^28* (L:ℝ)^4*r:ℝ)≤n:=by exact_mod_cast aA
     linarith
   linarith
 have dc: (10^104* (L:ℝ)^18)≤k:=by exact_mod_cast aq
 have bs:2*L≤k:=by
   have h1:2*L≤10^104*L^18:=by
     have :L≤L^18:=Nat.le_self_pow (by omega :18≠0) L
     nlinarith
   exact h1.trans aq
 have av: (k:ℝ)/ (3*L)≤ s:=by
   have ax:k-2*L≤ (k/ (2*L))* (2*L):=by
     have ec:=Nat.div_add_mod k (2*L)
     have ef:=Nat.mod_lt k (by omega :0<2*L)
     have ds:2*L* (k/ (2*L))=(k/ (2*L))* (2*L):=mul_comm _ _
     omega
   have aY: (k:ℝ)-2*L≤ (s:ℝ)* (2*L):=by
     have h1: ((k-2*L:ℕ):ℝ)≤ ((k/ (2*L)* (2*L):ℕ):ℝ):=by
       exact_mod_cast ax
     rw [Nat.cast_sub bs,Nat.cast_mul,Nat.cast_mul] at h1
     simpa [s] using h1
   have dH: (6:ℝ)*L≤k:=by
     have :L≤ (L:ℝ)^18:=by exact_mod_cast Nat.le_self_pow (by omega :18≠0) L
     nlinarith
   have cR: (k:ℝ)/ (3*L)* (2*L)≤ (s:ℝ)* (2*L):=by
     have h_eq: (k:ℝ)/ (3*L)* (2*L)=2*k/3:=by field_simp
     rw [h_eq]
     linarith
   exact le_of_mul_le_mul_right cR (by positivity)
 have ck: (s:ℝ)≤k/ (2*L):=by
   have ax: (k/ (2*L))* (2*L)≤k:=Nat.div_mul_le_self k (2*L)
   have aY: (s:ℝ)* (2*L)≤k:=by exact_mod_cast ax
   rw [le_div_iff₀ (by positivity)]
   exact aY
 have cK:0<s:=by
   have : (0:ℝ)<s:=lt_of_lt_of_le (by positivity) av
   exact_mod_cast this
 have bB: (10^90:ℝ)≤μ*k:=by
   have h1: (10^104* (L:ℝ)^18)/ (10^12* (L:ℝ)^2)≤k/ (10^12* (L:ℝ)^2):=
     div_le_div_of_nonneg_right dc (by positivity)
   have h2: (10^92:ℝ)* (L:ℝ)^16=(10^104* (L:ℝ)^18)/ (10^12* (L:ℝ)^2):=by
     field_simp
   have e3: (1:ℝ)≤ (L:ℝ)^16:=one_le_pow₀ (by linarith)
   have h_eq:μ*k=k/ (10^12* (L:ℝ)^2):=by dsimp only [μ];ring
   rw [h_eq]
   nlinarith
 have bm:μ*k≤ (s:ℝ)/100:=by
   have cr: (k:ℝ)/ (300*L)≤ (s:ℝ)/100:=by
     have h_eq: (k:ℝ)/ (300*L)=((k:ℝ)/ (3*L))/100:=by ring
     rw [h_eq]
     exact div_le_div_of_nonneg_right av (by norm_num)
   have cL:μ*k≤k/ (300*L):=by
     have h_eq:μ*k=k/ (10^12* (L:ℝ)^2):=by dsimp only [μ];ring
     rw [h_eq]
     apply div_le_div_of_nonneg_left (by positivity) (by positivity)
     nlinarith
   exact cL.trans cr
 exact ⟨bK,aq,cy,cx,cb,av,ck,cK,bB,bm⟩
lemma dg {n k m s:ℕ} {μ:ℝ} (cy:0<s) (dc:μ*k≤ (s:ℝ)/100)
   (ds:m=k-s) {G:SimpleGraph (Fin n)} {u:Fin n}
   {A aq:Finset (Fin n)} (hA:A.card=k)
   (cq:∀v∈A\aq,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (dk: (aq.card:ℝ)≤μ*k/10)
   (cr:0< m) (par:∀i:Fin m,0< i.1→Fin m) (cL:∀i hi,(par i hi).1< i.1)
   {r':ℕ} (av:r'< m) (ax:0<r') {ψ:Fin m→Fin n}
   (aX:au A aq G u cr par r' ψ):
   let C:=aW A aq G par ψ ⟨r',av⟩ ax
   ((k-r':ℝ)-μ*k/5≤C.card)∧ (C.card≤k-r')∧C.Nonempty:=by
 intro C
 obtain ⟨aA,bK⟩:=kE av.le aX
 have ck:C⊆A\ag r' ψ:=by
   intro w hw
   have aY:=Finset.mem_sdiff.mp hw
   refine Finset.mem_sdiff.mpr ⟨(mem_filter.mp aY.1).1, ?_⟩
   intro cR
   exact aY.2 (mem_union_right _ cR)
 have bz:C.card≤k-r':=by
   have h1:=card_le_card ck
   rw [card_sdiff_of_subset bK,hA,aA] at h1
   exact h1
 have cx:ψ (par ⟨r',av⟩ ax)∈A\aq:=aX.2.1 _ (cL ⟨r',av⟩ ax)
 have cT: (1-μ/10)*k≤ ((A.filter (G.Adj (ψ (par ⟨r',av⟩ ax)))).card:ℝ):=
   cq _ cx
 have bm: (A.filter (G.Adj (ψ (par ⟨r',av⟩ ax)))).card≤
     C.card+aq.card+ (ag r' ψ).card:=by
   have h1: (A.filter (G.Adj (ψ (par ⟨r',av⟩ ax)))).card≤
       C.card+ (aq∪ag r' ψ).card:=card_le_card_sdiff_add_card
   have h2:=card_union_le aq (ag r' ψ)
   omega
 have bs: (k-r':ℝ)-μ*k/5≤C.card:=by
   have bB: ((A.filter (G.Adj (ψ (par ⟨r',av⟩ ax)))).card:ℝ)≤
       C.card+aq.card+ (ag r' ψ).card:=by exact_mod_cast bm
   rw [aA] at bB
   linarith
 have dj: (s:ℝ)≤k-r':=by
   have :r'+s≤k:=by omega
   have : (r':ℝ)+s≤k:=by exact_mod_cast this
   linarith
 have dH: (0:ℝ)<s:=Nat.cast_pos.mpr cy
 have cb: (0:ℝ)<C.card:=by linarith
 have cK:C.Nonempty:=Finset.card_pos.mp (by exact_mod_cast cb)
 exact ⟨bs,bz,cK⟩
noncomputable def aK {n m:ℕ} (A av:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (aq:Fin n) (k:ℕ) (ax:Fin m→ℕ) (i:Fin m) (ψ:Fin m→Fin n):ℝ:=
 if G.Adj aq (ψ i)∨
   (((A.filter (G.Adj aq))\ (av∪ag i.1 ψ)).card:ℝ)≤ (k-i.1:ℝ)/25
 then (ax i:ℝ) else 0
noncomputable def MX {n m:ℕ} (A av:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (ax:Fin n) (k:ℕ) (aq:Fin m→ℕ) (aA:ℝ) (r':ℕ) (ψ:Fin m→Fin n):ℝ:=
 Real.exp (-aA*∑i∈Finset.univ.filter (fun i:Fin m=>i.1<r'),
   (aK A av G ax k aq i ψ- (aq i:ℝ)/50))
noncomputable def bS {m:ℕ} (aq:Fin m→ℕ) (av:ℝ) (r':ℕ):ℝ:=
 if ax:r'< m then Real.exp ((av*aq ⟨r',ax⟩)^2) else 1
lemma kA {n m:ℕ} (A aq:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (ax:Fin n) (k:ℕ) (av:Fin m→ℕ)
   (j i:Fin m) (ψ:Fin m→Fin n) (v:Fin n) (aA:j.1< i.1):
   aK A aq G ax k av j (Function.update ψ i v)=aK A aq G ax k av j ψ:=by
 have aX:j≠i:=fun h=>by rw [h] at aA;omega
 simp only [aK,Function.update_of_ne aX,eF aA.le]
lemma mm {k m s d:ℕ} {μ:ℝ} (_hμ_pos:0<μ)
   (ew:0<s) (eR:m=k-s) (cr:0< m)
   (eu:1≤d) (dk:μ*k≤ (s:ℝ)/100)
   {n:ℕ} {G:SimpleGraph (Fin n)} {u:Fin n} {A av:Finset (Fin n)}
   (hA:A.card=k) (cq:∀v∈A\av,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (eg: (av.card:ℝ)≤μ*k/10)
   (par:∀i:Fin m,0< i.1→Fin m) (cK:∀i hi,(par i hi).1< i.1)
   (aq:Fin m→ℕ) (eL:∀i,aq i≤d) (ax:Fin n):
   let aA:ℝ:=1/ (400*d:ℝ)
   ∀r' (bm:r'< m) (bs:1≤r') ψ,
     au A av G u cr par r' ψ→
     (∑v∈aW A av G par ψ ⟨r',bm⟩ (Nat.lt_of_lt_of_le (by norm_num) bs),
       MX A av G ax k aq aA (r'+1) (Function.update ψ ⟨r',bm⟩ v))/
       ((aW A av G par ψ ⟨r',bm⟩ (Nat.lt_of_lt_of_le (by norm_num) bs)).card:ℝ)≤
     MX A av G ax k aq aA r' ψ*bS aq aA r':=by
 intro aA r' bm bs ψ cL
 have fA:0<aA:=by positivity
 set C:=aW A av G par ψ ⟨r',bm⟩ (Nat.lt_of_lt_of_le (by norm_num) bs)
 have cx:=dg ew dk eR hA cq eg cr par cK
   bm (Nat.lt_of_lt_of_le (by norm_num) bs) cL
 have bz: (0:ℝ)<C.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr cx.2.2)
 let i₀:Fin m:=⟨r',bm⟩
 have cT:Finset.univ.filter (fun i:Fin m=>i.1<r'+1)=
     insert i₀ (Finset.univ.filter (fun i:Fin m=>i.1<r')):=by
   ext i;simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff];dsimp [i₀];omega
 have dc:i₀∉Finset.univ.filter (fun i:Fin m=>i.1<r'):=by
   intro h;have :=(mem_filter.mp h).2;dsimp [i₀] at this;omega
 have dH:∀v:Fin n,
     MX A av G ax k aq aA (r'+1) (Function.update ψ i₀ v)=
     MX A av G ax k aq aA r' ψ*
       Real.exp (-aA* (aK A av G ax k aq i₀ (Function.update ψ i₀ v)- (aq i₀:ℝ)/50)):=by
   intro v
   dsimp only [MX]
   rw [cT,Finset.sum_insert dc]
   have eb:∑i∈Finset.univ.filter (fun i:Fin m=>i.1<r'),
       (aK A av G ax k aq i (Function.update ψ i₀ v)- (aq i:ℝ)/50)=
       ∑i∈Finset.univ.filter (fun i:Fin m=>i.1<r'),
         (aK A av G ax k aq i ψ- (aq i:ℝ)/50):=
     Finset.sum_congr rfl (fun j hj=>by rw [kA _ _ _ _ _ _ j i₀ ψ v (mem_filter.mp hj).2])
   rw [eb,mul_add,Real.exp_add,mul_comm (Real.exp _)]
 change (∑v∈C,MX A av G ax k aq aA (r'+1) (Function.update ψ i₀ v))/ (C.card:ℝ)≤
   MX A av G ax k aq aA r' ψ*bS aq aA r'
 simp_rw [dH]
 rw [←Finset.mul_sum,mul_div_assoc]
 refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
 rw [show bS aq aA r'=Real.exp ((aA*aq i₀)^2) from dif_pos bm]
 let z:ℝ:=aA*aq i₀
 have fl:0≤z:=by positivity
 have fW:z≤1/400:=by
   have fX: (aq i₀:ℝ)≤d:=by exact_mod_cast eL i₀
   have fY: (0:ℝ)<d:=by exact_mod_cast eu
   dsimp only [z,aA]
   rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)]
   linarith
 have ck:∀v:Fin n,ag r' (Function.update ψ i₀ v)=ag r' ψ:=fun v=>
   eF (i₀:=i₀) (by dsimp [i₀];exact le_refl r')
 by_cases bB: (((A.filter (G.Adj ax))\ (av∪ag r' ψ)).card:ℝ)≤ (k-r':ℝ)/25
 · have e3:∀v∈C,aK A av G ax k aq i₀ (Function.update ψ i₀ v)=(aq i₀:ℝ):=by
     intro v _
     dsimp only [aK]
     rw [if_pos (Or.inr (by dsimp [i₀];rw [ck v];exact bB))]
   have el: (∑v∈C,Real.exp (-aA* (aK A av G ax k aq i₀ (Function.update ψ i₀ v)- (aq i₀:ℝ)/50)))/C.card=
       Real.exp (-49/50*z):=by
     have h_eq:∀v∈C,Real.exp (-aA* (aK A av G ax k aq i₀ (Function.update ψ i₀ v)- (aq i₀:ℝ)/50))=
         Real.exp (-49/50*z):=fun v hv=>by rw [e3 v hv];congr 1;dsimp only [z];ring
     rw [Finset.sum_congr rfl h_eq,Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ bz.ne']
   rw [el]
   exact Real.exp_le_exp.mpr (by nlinarith)
 · push Not at bB
   let aX:=C.filter (G.Adj ax)
   let aY:=C.filter (fun v=>¬G.Adj ax v)
   have ds:C.card=aX.card+aY.card:=(Finset.card_filter_add_card_filter_not (s:=C) (p:=G.Adj ax)).symm
   have ef:∀v∈aX,Real.exp (-aA* (aK A av G ax k aq i₀ (Function.update ψ i₀ v)- (aq i₀:ℝ)/50))=
       Real.exp (-49/50*z):=by
     intro v hv
     have fk:G.Adj ax v:=(mem_filter.mp hv).2
     have bK:aK A av G ax k aq i₀ (Function.update ψ i₀ v)=aq i₀:=by
       dsimp only [aK];rw [if_pos (Or.inl (by simp [Function.update_self,fk]))]
     rw [bK];congr 1;dsimp only [z];ring
   have ec:∀v∈aY,Real.exp (-aA* (aK A av G ax k aq i₀ (Function.update ψ i₀ v)- (aq i₀:ℝ)/50))=
       Real.exp (1/50*z):=by
     intro v hv
     have fa:¬G.Adj ax v:=(mem_filter.mp hv).2
     have bK:aK A av G ax k aq i₀ (Function.update ψ i₀ v)=0:=by
       dsimp only [aK]
       rw [if_neg (by push Not;exact ⟨by simp [Function.update_self,fa],
         by dsimp [i₀];rw [ck v];exact bB⟩)]
     rw [bK];congr 1;dsimp only [z];ring
   have dj:∑v∈C,Real.exp (-aA* (aK A av G ax k aq i₀ (Function.update ψ i₀ v)- (aq i₀:ℝ)/50))=
       (aX.card:ℝ)*Real.exp (-49/50*z)+ (aY.card:ℝ)*Real.exp (1/50*z):=by
     rw [←Finset.sum_filter_add_sum_filter_not (s:=C) (p:=G.Adj ax),
       Finset.sum_congr rfl ef,Finset.sum_congr rfl ec,
       Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
   have fb: (1:ℝ)/50≤ (aX.card:ℝ)/C.card:=by
     let vp:=ψ (par i₀ (Nat.lt_of_lt_of_le (by norm_num) bs))
     have er:vp∈A\av:=cL.2.1 _ (cK i₀ (Nat.lt_of_lt_of_le (by norm_num) bs))
     have fm: ((A.filter (fun w=>¬G.Adj vp w)).card:ℝ)≤μ*k/10:=by
       have h1: ((A.filter (G.Adj vp)).card:ℝ)≥ (1-μ/10)*k:=cq vp er
       have h2: ((A.filter (G.Adj vp)).card:ℝ)+ ((A.filter (fun w=>¬G.Adj vp w)).card:ℝ)=k:=by
         have :=Finset.card_filter_add_card_filter_not (s:=A) (p:=G.Adj vp)
         rw [hA] at this;exact_mod_cast this
       linarith
     have ea: ((A.filter (G.Adj ax))\ (av∪ag r' ψ))⊆
         aX∪ (A.filter (fun w=>¬G.Adj vp w)):=by
       intro w hw
       have cb:=Finset.mem_sdiff.mp hw
       have cR:w∈A:=(mem_filter.mp cb.1).1
       have fe:G.Adj ax w:=(mem_filter.mp cb.1).2
       by_cases cy:G.Adj vp w
       · exact mem_union_left _ (mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨cR,cy⟩,cb.2⟩,fe⟩)
       · exact mem_union_right _ (mem_filter.mpr ⟨cR,cy⟩)
     have fy: (k-r':ℝ)/25-μ*k/10≤aX.card:=by
       have h1: (((A.filter (G.Adj ax))\ (av∪ag r' ψ)).card:ℝ)≤
           aX.card+ (A.filter (fun w=>¬G.Adj vp w)).card:=by
         exact_mod_cast (card_le_card ea).trans (card_union_le _ _)
       linarith
     have fw: (s:ℝ)≤k-r':=by
       have :r'+s≤k:=by omega
       have : (r':ℝ)+s≤k:=by exact_mod_cast this
       linarith
     have fj:r'≤k:=by omega
     have fB: (C.card:ℝ)≤k-r':=by
       have h1: (C.card:ℝ)≤ ((k-r':ℕ):ℝ):=by exact_mod_cast cx.2.1
       rw [Nat.cast_sub fj] at h1
       exact h1
     rw [le_div_iff₀ bz]
     linarith
   have fL:Real.exp (-49/50*z)≤1-49/50*z+z^2:=by
     have h1:=dI (x:=-49/50*z) (by rw [abs_le];constructor <;>linarith)
     nlinarith
   have fR:Real.exp (1/50*z)≤1+1/50*z+z^2:=by
     have h1:=dI (x:=1/50*z) (by rw [abs_le];constructor <;>linarith)
     nlinarith
   have es: (aY.card:ℝ)=C.card-aX.card:=by
     have : (C.card:ℝ)=aX.card+aY.card:=by exact_mod_cast ds
     linarith
   rw [dj,div_le_iff₀ bz]
   have ga: (C.card:ℝ)≤50*aX.card:=by rw [le_div_iff₀ bz] at fb;linarith
   have et: (aX.card:ℝ)*Real.exp (-49/50*z)+ (aY.card:ℝ)*Real.exp (1/50*z)≤
       (aX.card:ℝ)* (1-49/50*z+z^2)+ (aY.card:ℝ)* (1+1/50*z+z^2):=by
     gcongr
   have ey: (aX.card:ℝ)* (1-49/50*z+z^2)+ (aY.card:ℝ)* (1+1/50*z+z^2)=
       C.card* (1+z^2)+ (C.card/50-aX.card)*z:=by
     rw [es];ring
   have ft: (C.card/50-aX.card)*z≤0:=
     mul_nonpos_of_nonpos_of_nonneg (by linarith) fl
   have dT:1+z^2≤Real.exp (z^2):=by linarith [Real.add_one_le_exp (z^2)]
   calc (aX.card:ℝ)*Real.exp (-49/50*z)+ (aY.card:ℝ)*Real.exp (1/50*z)
       ≤C.card* (1+z^2)+ (C.card/50-aX.card)*z:=et.trans_eq ey
     _≤C.card* (1+z^2):=by linarith
     _≤C.card*Real.exp (z^2):=mul_le_mul_of_nonneg_left dT bz.le
     _=Real.exp (z^2)*C.card:=mul_comm _ _
lemma m2 {L k m s d:ℕ} (hL:2≤L)
   {μ:ℝ} (cr:μ=1/ (10^12* (L:ℝ)^2))
   (h4:0<k) (bs:0<s) (er: (k:ℝ)/ (3*L)≤ s)
   (cL:m=k-s) (aX:0< m)
   (bm:1≤d) (fm: (d:ℝ)<μ*k)
   (cb:μ*k≤ (s:ℝ)/100)
   {n:ℕ} {G:SimpleGraph (Fin n)} {u:Fin n} {A ax:Finset (Fin n)}
   (hA:A.card=k) (fY:u∈A) (es:u∉ax)
   (cx:∀v∈A\ax,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (cq: (ax.card:ℝ)≤μ*k/10)
   (par:∀i:Fin m,0< i.1→Fin m) (aY:∀i hi,(par i hi).1< i.1)
   (av:Fin m→ℕ) (cy:∑i:Fin m,av i=s)
   (cR:av ⟨0,aX⟩=d) (cK:∀i,av i≤d)
   (aA:Fin n) (dT:G.Adj aA u):
   aj A ax G par (m-1)
     (fun ψ=>if (∑i:Fin m,aK A ax G aA k av i ψ)≤ (s:ℝ)/100 then 1 else 0) (fun _=>u)≤
     (d:ℝ)/ (4*k):=by
 have ew:0<μ:=by rw [cr];positivity
 have h0: (0:ℝ)<L:=by positivity
 have fw:∀r' (bK:r'< m) (bB:0<r') ψ,
     au A ax G u aX par r' ψ→
     (aW A ax G par ψ ⟨r',bK⟩ bB).Nonempty:=
   fun r' bK bB ψ fB=>
     (dg bs cb cL hA cx cq aX par aY bK bB fB).2.2
 have ck:au A ax G u aX par 1 (fun _=>u):=
   ⟨rfl,fun _ _=>Finset.mem_sdiff.mpr ⟨fY,es⟩,
     fun dc dj h1 h2 _=>Fin.ext (by omega),fun j hj ho=>by omega⟩
 let aq:ℝ:=1/ (400*d:ℝ)
 have gR:0<aq:=by positivity
 have eb:=mm ew bs cL aX bm cb (u:=u) hA cx cq par aY av cK aA
 have fk:=g9 A ax G u aX par aY fw
   (MX A ax G aA k av aq) (bS av aq)
   (fun r'=>by dsimp only [bS];split_ifs <;>positivity)
   1 le_rfl eb (m-1) 1 (by omega) le_rfl (fun _=>u) ck
 have et:MX A ax G aA k av aq 1 (fun _=>u)≤1:=by
   have ft:Finset.univ.filter (fun i:Fin m=>i.1<1)={⟨0,aX⟩}:=by
     ext i;simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff];omega
   have fX:aK A ax G aA k av ⟨0,aX⟩ (fun _=>u)=d:=by
     dsimp only [aK];rw [if_pos (Or.inl dT),cR]
   dsimp only [MX]
   rw [ft,Finset.sum_singleton,fX,cR]
   exact Real.exp_le_one_iff.mpr (by have : (0:ℝ)≤d:=Nat.cast_nonneg _;nlinarith)
 have e3:∏j∈Finset.Ico 1 m,bS av aq j≤Real.exp (aq^2*d*s):=by
   have ef:∏j∈Finset.Ico 1 m,bS av aq j=
       Real.exp (∑j∈ (Finset.Ico 1 m).attach,(aq*av ⟨j.1,(mem_Ico.mp j.2).2⟩)^2):=by
     rw [Real.exp_sum]
     symm
     refine Finset.prod_bij (fun j _=>j.1) (fun j _=>j.2) (fun dc _ dj _ h=>Subtype.ext h)
       (fun b hb=> ⟨⟨b,hb⟩,mem_attach _ _,rfl⟩)
       (fun j _=>by dsimp only [bS];rw [dif_pos (mem_Ico.mp j.2).2])
   rw [ef]
   apply Real.exp_le_exp.mpr
   have gm:∑j∈ (Finset.Ico 1 m).attach,(aq*av ⟨j.1,(mem_Ico.mp j.2).2⟩)^2≤
       ∑j∈ (Finset.Ico 1 m).attach,aq^2* (d* (av ⟨j.1,(mem_Ico.mp j.2).2⟩:ℝ)):=by
     refine Finset.sum_le_sum (fun j _=> ?_)
     have fA: (av ⟨j.1,(mem_Ico.mp j.2).2⟩:ℝ)≤d:=by exact_mod_cast cK _
     have fl: (0:ℝ)≤av ⟨j.1,(mem_Ico.mp j.2).2⟩:=Nat.cast_nonneg _
     rw [mul_pow]
     exact mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_mul_of_nonneg_right fA fl) (sq_nonneg aq)
   let dk:=(Finset.Ico 1 m).attach.image (fun j=> (⟨j.1,(mem_Ico.mp j.2).2⟩:Fin m))
   have gK:∑j∈ (Finset.Ico 1 m).attach,aq^2* (d* (av ⟨j.1,(mem_Ico.mp j.2).2⟩:ℝ))=
       ∑i∈dk,aq^2* (d* (av i:ℝ)):=by
     symm;refine Finset.sum_image (fun dc _ dj _ h=>Subtype.ext (congrArg Fin.val h))
   have gs:∑i∈dk,aq^2* (d* (av i:ℝ))≤
       ∑i:Fin m,aq^2* (d* (av i:ℝ)):=
     Finset.sum_le_univ_sum_of_nonneg (fun i=>by positivity)
   have hh:∑i:Fin m,aq^2* (d* (av i:ℝ))=aq^2*d*s:=by
     rw [←Finset.mul_sum,←Finset.mul_sum]
     have bz:∑i:Fin m,(av i:ℝ)=s:=by exact_mod_cast cy
     rw [bz];ring
   linarith
 have fy:∀ψ,au A ax G u aX par m ψ→
     (if (∑i:Fin m,aK A ax G aA k av i ψ)≤ (s:ℝ)/100 then (1:ℝ) else 0)≤
     Real.exp (-aq*s/100)*MX A ax G aA k av aq m ψ:=by
   intro ψ _
   by_cases hsum: (∑i:Fin m,aK A ax G aA k av i ψ)≤ (s:ℝ)/100
   · rw [if_pos hsum]
     have fb:Finset.univ.filter (fun i:Fin m=>i.1< m)=Finset.univ:=by ext i;simp
     have ga:∑i:Fin m,(aK A ax G aA k av i ψ- (av i:ℝ)/50)≤-(s:ℝ)/100:=by
       rw [Finset.sum_sub_distrib,←Finset.sum_div]
       have bz:∑i:Fin m,(av i:ℝ)=s:=by exact_mod_cast cy
       rw [bz];linarith
     have ec:Real.exp (aq*s/100)≤MX A ax G aA k av aq m ψ:=by
       dsimp only [MX];rw [fb];apply Real.exp_le_exp.mpr;nlinarith
     have fa:Real.exp (-aq*s/100)*Real.exp (aq*s/100)=1:=by
       rw [←Real.exp_add,show -aq*s/100+aq*s/100=0 by ring,Real.exp_zero]
     calc (1:ℝ)=Real.exp (-aq*s/100)*Real.exp (aq*s/100):=fa.symm
       _≤Real.exp (-aq*s/100)*MX A ax G aA k av aq m ψ:=
         mul_le_mul_of_nonneg_left ec (Real.exp_pos _).le
   · rw [if_neg hsum];exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
 have eg:aj A ax G par (m-1)
     (fun ψ=>if (∑i:Fin m,aK A ax G aA k av i ψ)≤ (s:ℝ)/100 then 1 else 0) (fun _=>u)≤
     Real.exp (-aq*s/100)*aj A ax G par (m-1) (MX A ax G aA k av aq m) (fun _=>u):=
   (eW A ax G u aX par aY _ _ fy (m-1) 1 (by omega) le_rfl (fun _=>u) ck).trans_eq
     (i0 A ax G par (m-1) (Real.exp (-aq*s/100)) (MX A ax G aA k av aq m) (fun _=>u))
 have eR:Real.exp (-aq*s/100)*
     (MX A ax G aA k av aq 1 (fun _=>u)*∏j∈Finset.Ico 1 m,bS av aq j)≤
     (d:ℝ)/ (4*k):=by
   have ds:0≤∏j∈Finset.Ico 1 m,bS av aq j:=
     Finset.prod_nonneg (fun _ _=>by dsimp only [bS];split_ifs <;>positivity)
   have h1:MX A ax G aA k av aq 1 (fun _=>u)*∏j∈Finset.Ico 1 m,bS av aq j≤
       Real.exp (aq^2*d*s):=
     (mul_le_mul_of_nonneg_right et ds).trans (by simpa only [one_mul] using e3)
   have h2:Real.exp (-aq*s/100)*Real.exp (aq^2*d*s)=
       Real.exp (aq^2*d*s-aq*s/100):=by rw [←Real.exp_add];congr 1;ring
   have h3:aq^2*d*s-aq*s/100≤-((s:ℝ)/ (80000*d)):=by
     have cT: (0:ℝ)<d:=by exact_mod_cast bm
     dsimp only [aq]
     have h_eq: (1/ (400* (d:ℝ)))^2*d*s- (1/ (400*d))*s/100=
         -3* (s:ℝ)/ (160000*d):=by field_simp;ring
     rw [h_eq]
     have : (0:ℝ)≤ s:=Nat.cast_nonneg _
     have fj:-3* (s:ℝ)/ (160000*d)=-(3* (s:ℝ)/ (160000*d)):=by ring
     rw [fj,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith
   have ey:Real.exp (-aq*s/100)*
       (MX A ax G aA k av aq 1 (fun _=>u)*∏j∈Finset.Ico 1 m,bS av aq j)≤
       Real.exp (-((s:ℝ)/ (80000*d))):=
     (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (h2▸Real.exp_le_exp.mpr h3)
   have eu:=g2 (x:=(s:ℝ)/ (80000*d)) (by positivity) (p:=2) (by norm_num)
   have dH: (Nat.factorial 2:ℝ)/ ((s:ℝ)/ (80000*d))^2≤ (d:ℝ)/ (4*k):=by
     have cT: (0:ℝ)<d:=by exact_mod_cast bm
     have hl: (0:ℝ)<s:=by exact_mod_cast bs
     have fe: (Nat.factorial 2:ℝ)/ ((s:ℝ)/ (80000*d))^2=
         12800000000* (d:ℝ)^2/ (s:ℝ)^2:=by norm_num [Nat.factorial];field_simp;ring
     rw [fe,div_le_div_iff₀ (by positivity) (by positivity)]
     have ea: (d:ℝ)≤μ*k:=fm.le
     have eL: (k:ℝ)^2/ (9* (L:ℝ)^2)≤ (s:ℝ)^2:=by
       have fL: ((k:ℝ)/ (3*L))^2≤ (s:ℝ)^2:=pow_le_pow_left₀ (by positivity) er 2
       linarith [show ((k:ℝ)/ (3*L))^2=(k:ℝ)^2/ (9* (L:ℝ)^2) by ring]
     have el:51200000000* (d:ℝ)*k≤ (k:ℝ)^2/ (9* (L:ℝ)^2):=by
       have hn:51200000000* (d:ℝ)*k≤51200000000* (μ*k)*k:=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ea (by norm_num)) (by positivity)
       have fL:51200000000* (μ* (k:ℝ))*k=(51200000000/10^12)* ((k:ℝ)^2/ (L:ℝ)^2):=by
         rw [cr];ring
       have fR: (51200000000/10^12:ℝ)≤1/9:=by norm_num
       have fW: (0:ℝ)≤ (k:ℝ)^2/ (L:ℝ)^2:=by positivity
       linarith [show (k:ℝ)^2/ (9* (L:ℝ)^2)=(1/9:ℝ)* ((k:ℝ)^2/ (L:ℝ)^2) by ring,
         mul_le_mul_of_nonneg_right fR fW]
     have gL:51200000000* (d:ℝ)^2*k≤ (d:ℝ)* (s:ℝ)^2:=by
       have :51200000000* (d:ℝ)^2*k=(d:ℝ)* (51200000000*d*k):=by ring
       rw [this];exact mul_le_mul_of_nonneg_left (el.trans eL) cT.le
     nlinarith
   exact ey.trans (eu.trans dH)
 exact eg.trans ((mul_le_mul_of_nonneg_left fk (Real.exp_pos _).le).trans eR)
noncomputable def ao {n m:ℕ} (A:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (aq:Fin n) (k r':ℕ) (ψ:Fin m→Fin n):ℝ:=
 (((A.filter (G.Adj aq))\ag r' ψ).card:ℝ)- (k-r':ℝ)/10
noncomputable def MR {n m:ℕ} (A:Finset (Fin n)) (G:SimpleGraph (Fin n))
   (aq:Fin n) (k:ℕ) (μ ax:ℝ) (i₀ av r':ℕ) (ψ:Fin m→Fin n):ℝ:=
 if r'≤ i₀ then 1
 else Real.exp (-ax* (af (ao A G aq k) (-μ*k) i₀ (min r' av-i₀) ψ-
   af (ao A G aq k) (-μ*k) i₀ 0 ψ))
noncomputable def bJ (av:ℝ) (i₀ aq r':ℕ):ℝ:=
 if i₀≤r'∧r'<aq then Real.exp (av^2) else 1
lemma dm {n m:ℕ} (A:Finset (Fin n)) (G:SimpleGraph (Fin n)) (aq:Fin n) (k:ℕ)
   (r':ℕ) (ψ:Fin m→Fin n) (i:Fin m) (v:Fin n) (av:r'≤ i.1):
   ao A G aq k r' (Function.update ψ i v)=ao A G aq k r' ψ:=by
 simp only [ao,eF av]
lemma mO {n m:ℕ} (A bB:Finset (Fin n)) (G:SimpleGraph (Fin n)) (aq:Fin n) (k:ℕ)
   (par:∀i:Fin m,0< i.1→Fin m)
   (r':ℕ) (ax:r'< m) (cb:0<r') (ψ:Fin m→Fin n)
   (v:Fin n) (hv:v∈aW A bB G par ψ ⟨r',ax⟩ cb):
   ao A G aq k (r'+1) (Function.update ψ ⟨r',ax⟩ v)-ao A G aq k r' ψ=
     if G.Adj aq v then -9/10 else 1/10:=by
 have bm:=gv ax ψ v
 have ck:v∈A:=(mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
 have bs:v∉ag r' ψ:=fun h=> (Finset.mem_sdiff.mp hv).2 (mem_union_right _ h)
 have aX: (A.filter (G.Adj aq))\insert v (ag r' ψ)=
     ((A.filter (G.Adj aq))\ag r' ψ).erase v:=by
   ext w;simp [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert];tauto
 have aY: (((A.filter (G.Adj aq))\ag (r'+1) (Function.update ψ ⟨r',ax⟩ v)).card:ℝ)=
     (((A.filter (G.Adj aq))\ag r' ψ).card:ℝ)- (if G.Adj aq v then 1 else 0):=by
   rw [bm,aX]
   by_cases av:G.Adj aq v
   · rw [if_pos av]
     have aA:v∈ (A.filter (G.Adj aq))\ag r' ψ:=
       Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨ck,av⟩,bs⟩
     have hc:=card_erase_of_mem aA
     have bK:1≤ ((A.filter (G.Adj aq))\ag r' ψ).card:=Finset.card_pos.mpr ⟨v,aA⟩
     rw [hc,Nat.cast_sub bK,Nat.cast_one]
   · rw [if_neg av]
     have bz:v∉ (A.filter (G.Adj aq))\ag r' ψ:=fun h=>
       av (mem_filter.mp (Finset.mem_sdiff.mp h).1).2
     rw [erase_eq_of_notMem bz];ring
 dsimp only [ao]
 rw [aY,Nat.cast_add,Nat.cast_one]
 split_ifs <;>ring
lemma ml {k m s:ℕ} {μ:ℝ} (ft:0<s) (fw:m=k-s) (ds:0< m)
   (eb:μ*k≤ (s:ℝ)/100)
   {n:ℕ} {G:SimpleGraph (Fin n)} {u:Fin n} {A aY:Finset (Fin n)}
   (hA:A.card=k) (fa:∀v∈A\aY,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (et: (aY.card:ℝ)≤μ*k/10)
   (par:∀i:Fin m,0< i.1→Fin m) (fB:∀i hi,(par i hi).1< i.1)
   (av:Fin n) {i₀ ax:ℕ} (hij:i₀<ax) (aq:ℝ) (gs:0<aq) (gL:aq≤1):
   ∀r' (aA:r'< m) (bB:1≤r') ψ,
     au A aY G u ds par r' ψ→
     (∑v∈aW A aY G par ψ ⟨r',aA⟩ (Nat.lt_of_lt_of_le (by norm_num) bB),
       MR A G av k μ aq i₀ ax (r'+1) (Function.update ψ ⟨r',aA⟩ v))/
       ((aW A aY G par ψ ⟨r',aA⟩ (Nat.lt_of_lt_of_le (by norm_num) bB)).card:ℝ)≤
     MR A G av k μ aq i₀ ax r' ψ*bJ aq i₀ ax r':=by
 intro r' aA bB ψ fL
 set C:=aW A aY G par ψ ⟨r',aA⟩ (Nat.lt_of_lt_of_le (by norm_num) bB)
 have dH:=dg ft eb fw hA fa et ds par fB
   aA (Nat.lt_of_lt_of_le (by norm_num) bB) fL
 have bK: (0:ℝ)<C.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr dH.2.2)
 by_cases dc:r'< i₀
 · have fA:r'+1≤ i₀:=dc
   have fy:r'≤ i₀:=dc.le
   have bz:bJ aq i₀ ax r'=1:=if_neg (by omega)
   have eL: (∑v∈C,MR A G av k μ aq i₀ ax (r'+1) (Function.update ψ ⟨r',aA⟩ v))/ (C.card:ℝ)=1:=by
     have h_eq:∀v∈C,MR A G av k μ aq i₀ ax (r'+1) (Function.update ψ ⟨r',aA⟩ v)=1:=
       fun v _=>if_pos fA
     rw [Finset.sum_congr rfl h_eq,Finset.sum_const,nsmul_eq_mul,mul_one,div_self bK.ne']
   rw [eL];dsimp only [MR];rw [if_pos fy,bz,mul_one]
 · by_cases eu:ax≤r'
   · have ck:¬ (r'+1≤ i₀):=by omega
     have er:¬ (r'≤ i₀):=by omega
     have bz:bJ aq i₀ ax r'=1:=if_neg (by omega)
     have cq:min (r'+1) ax=ax:=min_eq_right (by omega)
     have cx:min r' ax=ax:=min_eq_right eu
     have cr:∀v∈C,MR A G av k μ aq i₀ ax (r'+1) (Function.update ψ ⟨r',aA⟩ v)=
         MR A G av k μ aq i₀ ax r' ψ:=by
       intro v _
       dsimp only [MR]
       rw [if_neg ck,if_neg er,cq,cx]
       have ey:=dL (ao A G av k) (-μ*k) i₀ (ax-i₀) ψ ⟨r',aA⟩ v
         (fun bs cy=>dm A G av k bs ψ ⟨r',aA⟩ v (by dsimp;omega))
       have ew:=dL (ao A G av k) (-μ*k) i₀ 0 ψ ⟨r',aA⟩ v
         (fun bs cy=>dm A G av k bs ψ ⟨r',aA⟩ v (by dsimp;omega))
       rw [ey,ew]
     rw [Finset.sum_congr rfl cr,Finset.sum_const,nsmul_eq_mul,
       mul_div_cancel_left₀ _ bK.ne',bz,mul_one]
   · have fl:i₀≤r':=by omega
     have fm:r'<ax:=by omega
     have bz:bJ aq i₀ ax r'=Real.exp (aq^2):=if_pos ⟨fl,fm⟩
     have ck:¬ (r'+1≤ i₀):=by omega
     have cq:min (r'+1) ax=r'+1:=min_eq_left (by omega)
     have cx:min r' ax=r':=min_eq_left (by omega)
     have cT:MR A G av k μ aq i₀ ax r' ψ=
         Real.exp (-aq* (af (ao A G av k) (-μ*k) i₀ (r'-i₀) ψ-af (ao A G av k) (-μ*k) i₀ 0 ψ)):=by
       dsimp only [MR]
       by_cases h_eq:r'=i₀
       · subst h_eq;rw [if_pos le_rfl];simp
       · rw [if_neg (by omega),cx]
     have gK:∀v,af (ao A G av k) (-μ*k) i₀ 0 (Function.update ψ ⟨r',aA⟩ v)=
         af (ao A G av k) (-μ*k) i₀ 0 ψ:=
       fun v=>dL (ao A G av k) (-μ*k) i₀ 0 ψ ⟨r',aA⟩ v
         (fun bs cy=>dm A G av k bs ψ ⟨r',aA⟩ v (by dsimp;omega))
     have dj:∀v,ao A G av k i₀ (Function.update ψ ⟨r',aA⟩ v)=ao A G av k i₀ ψ:=
       fun v=>dm A G av k i₀ ψ ⟨r',aA⟩ v (by dsimp;omega)
     have cR:∀v,af (ao A G av k) (-μ*k) i₀ (r'-i₀) (Function.update ψ ⟨r',aA⟩ v)=
         af (ao A G av k) (-μ*k) i₀ (r'-i₀) ψ:=
       fun v=>dL (ao A G av k) (-μ*k) i₀ (r'-i₀) ψ ⟨r',aA⟩ v
         (fun bs cy=>dm A G av k bs ψ ⟨r',aA⟩ v (by dsimp;omega))
     have dk:r'+1-i₀=(r'-i₀)+1:=by omega
     have cK:0≤MR A G av k μ aq i₀ ax r' ψ:=by dsimp only [MR];split_ifs <;>positivity
     by_cases cb:af (ao A G av k) (-μ*k) i₀ (r'-i₀) ψ≤-μ*k
     · obtain ⟨cL,_⟩:=ma (ao A G av k) (-μ*k) i₀ (r'-i₀) ψ cb
       have dT:i₀+ (r'-i₀)=r':=by omega
       have fb:ao A G av k r' ψ≤-μ*k:=by rw [←dT,←cL];exact cb
       have ef:∀v∈C,MR A G av k μ aq i₀ ax (r'+1) (Function.update ψ ⟨r',aA⟩ v)=
           MR A G av k μ aq i₀ ax r' ψ*Real.exp (-aq* (if G.Adj av v then -9/10 else 1/10)):=by
         intro v hv
         rw [cT]
         dsimp only [MR]
         rw [if_neg ck,cq,dk]
         dsimp only [af]
         rw [cR v,if_pos cb,dj v]
         have fe:i₀+ (r'-i₀)+1=r'+1:=by omega
         rw [fe]
         have fY:=mO A aY G av k par r' aA (Nat.lt_of_lt_of_le (by norm_num) bB) ψ v hv
         have fj:af (ao A G av k) (-μ*k) i₀ (r'-i₀) ψ=ao A G av k r' ψ:=
           cL.trans (by rw [dT])
         rw [fj,←Real.exp_add]
         congr 1;rw [←mul_add];congr 1;linarith
       rw [Finset.sum_congr rfl ef,←Finset.mul_sum,mul_div_assoc,bz]
       refine mul_le_mul_of_nonneg_left ?_ cK
       let aX:=C.filter (G.Adj av)
       let bm:=C.filter (fun v=>¬G.Adj av v)
       have ec:C.card=aX.card+bm.card:=(Finset.card_filter_add_card_filter_not (s:=C) (p:=G.Adj av)).symm
       have ea:∑v∈C,Real.exp (-aq* (if G.Adj av v then -9/10 else 1/10))=
           (aX.card:ℝ)*Real.exp (9/10*aq)+ (bm.card:ℝ)*Real.exp (-1/10*aq):=by
         rw [←Finset.sum_filter_add_sum_filter_not (s:=C) (p:=G.Adj av)]
         have h1:∀v∈aX,Real.exp (-aq* (if G.Adj av v then -9/10 else 1/10))=Real.exp (9/10*aq):=by
           intro v hv;rw [if_pos (mem_filter.mp hv).2];congr 1;ring
         have h0:∀v∈bm,Real.exp (-aq* (if G.Adj av v then -9/10 else 1/10))=Real.exp (-1/10*aq):=by
           intro v hv;rw [if_neg (mem_filter.mp hv).2];congr 1;ring
         rw [Finset.sum_congr rfl h1,Finset.sum_congr rfl h0,
           Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
       have gR: (aX.card:ℝ)≤ (C.card:ℝ)/10:=by
         have es:aX⊆ (A.filter (G.Adj av))\ag r' ψ:=by
           intro w hw
           have e3:=Finset.mem_sdiff.mp (mem_filter.mp hw).1
           exact Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp e3.1).1,(mem_filter.mp hw).2⟩,
             fun fR=>e3.2 (mem_union_right _ fR)⟩
         have gm: (aX.card:ℝ)≤ (k-r':ℝ)/10-μ*k:=by
           have h1: (aX.card:ℝ)≤ ((A.filter (G.Adj av))\ag r' ψ).card:=
             by exact_mod_cast card_le_card es
           dsimp only [ao] at fb;linarith
         linarith [dH.1]
       have eR: (bm.card:ℝ)=C.card-aX.card:=by
         have : (C.card:ℝ)=aX.card+bm.card:=by exact_mod_cast ec
         linarith
       have ga:Real.exp (-1/10*aq)≤Real.exp (9/10*aq):=Real.exp_le_exp.mpr (by linarith)
       have fX:Real.exp (9/10*aq)≤1+9/10*aq+81/100*aq^2:=by
         have h1:=dI (x:=9/10*aq) (by rw [abs_le];constructor <;>linarith)
         linarith [show (9/10*aq)^2=81/100*aq^2 by ring]
       have fW:Real.exp (-1/10*aq)≤1-1/10*aq+1/100*aq^2:=by
         have h1:=dI (x:=-1/10*aq) (by rw [abs_le];constructor <;>linarith)
         linarith [show (-1/10*aq)^2=1/100*aq^2 by ring]
       rw [ea,div_le_iff₀ bK]
       have el: (aX.card:ℝ)*Real.exp (9/10*aq)+ (bm.card:ℝ)*Real.exp (-1/10*aq)≤
           (C.card/10)*Real.exp (9/10*aq)+ (9*C.card/10)*Real.exp (-1/10*aq):=by
         have h1: (aX.card:ℝ)*Real.exp (9/10*aq)+ (C.card-aX.card)*Real.exp (-1/10*aq)=
             C.card*Real.exp (-1/10*aq)+aX.card* (Real.exp (9/10*aq)-Real.exp (-1/10*aq)):=by ring
         have h2: (C.card/10)*Real.exp (9/10*aq)+ (9*C.card/10)*Real.exp (-1/10*aq)=
             C.card*Real.exp (-1/10*aq)+ (C.card/10)* (Real.exp (9/10*aq)-Real.exp (-1/10*aq)):=by ring
         rw [eR,h1,h2];gcongr
       have fk: (C.card/10)*Real.exp (9/10*aq)+ (9*C.card/10)*Real.exp (-1/10*aq)≤
           C.card* (1+aq^2):=by
         have h1: (C.card/10)* (1+9/10*aq+81/100*aq^2)+
             (9*C.card/10)* (1-1/10*aq+1/100*aq^2)=
             C.card* (1+9/100*aq^2):=by ring
         have h2:C.card* (1+9/100*aq^2)≤C.card* (1+aq^2):=by gcongr;nlinarith
         calc (C.card/10)*Real.exp (9/10*aq)+ (9*C.card/10)*Real.exp (-1/10*aq)
             ≤ (C.card/10)* (1+9/10*aq+81/100*aq^2)+
               (9*C.card/10)* (1-1/10*aq+1/100*aq^2):=by gcongr
           _=C.card* (1+9/100*aq^2):=h1
           _≤C.card* (1+aq^2):=h2
       have eg:1+aq^2≤Real.exp (aq^2):=by linarith [Real.add_one_le_exp (aq^2)]
       calc (aX.card:ℝ)*Real.exp (9/10*aq)+ (bm.card:ℝ)*Real.exp (-1/10*aq)
           ≤ (C.card/10)*Real.exp (9/10*aq)+ (9*C.card/10)*Real.exp (-1/10*aq):=el
         _≤C.card* (1+aq^2):=fk
         _≤C.card*Real.exp (aq^2):=mul_le_mul_of_nonneg_left eg bK.le
         _=Real.exp (aq^2)*C.card:=mul_comm _ _
     · have cr:∀v∈C,MR A G av k μ aq i₀ ax (r'+1) (Function.update ψ ⟨r',aA⟩ v)=
           MR A G av k μ aq i₀ ax r' ψ:=by
         intro v _
         rw [cT]
         dsimp only [MR]
         rw [if_neg ck,cq,dk]
         dsimp only [af]
         rw [cR v,if_neg cb,dj v]
       rw [Finset.sum_congr rfl cr,Finset.sum_const,nsmul_eq_mul,
         mul_div_cancel_left₀ _ bK.ne',bz]
       exact le_mul_of_one_le_right cK (Real.one_le_exp (sq_nonneg aq))
lemma m1 {L k m s:ℕ} (hL:2≤L)
   {μ:ℝ} (bm:μ=1/ (10^12* (L:ℝ)^2))
   (cR:10^104*L^18≤k) (fm:0<k)
   (cx:0<s) (dH: (s:ℝ)≤k/ (2*L))
   (bs:m=k-s) (aX:0< m)
   (bK:μ*k≤ (s:ℝ)/100)
   {n:ℕ} {G:SimpleGraph (Fin n)} {u:Fin n} {A aA:Finset (Fin n)}
   (hA:A.card=k) (fb:u∈A) (dT:u∉aA)
   (cr:∀v∈A\aA,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (cq: (aA.card:ℝ)≤μ*k/10)
   (par:∀i:Fin m,0< i.1→Fin m) (aY:∀i hi,(par i hi).1< i.1)
   (ax:Fin n) {i₀ av:ℕ} (dk:1≤ i₀) (hij:i₀<av) (ds:av< m):
   aj A aA G par (m-1)
     (fun ψ=>if af (ao A G ax k) (-μ*k) i₀ (av-i₀) ψ-af (ao A G ax k) (-μ*k) i₀ 0 ψ≤-μ*k/2 then 1 else 0)
     (fun _=>u)≤
     1/ (4* (k:ℝ)^3):=by
 have fk:0<μ:=by rw [bm];positivity
 have fl: (0:ℝ)<L:=by positivity
 have fA: (2:ℝ)≤L:=by exact_mod_cast hL
 have fB: (10^104* (L:ℝ)^18)≤k:=by exact_mod_cast cR
 have ck: (3* (k:ℝ)/4≤ m)∧ ((m:ℝ)≤k):=by
   have fe: (s:ℝ)≤k/4:=
     dH.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
   have ec:s≤k:=by
     have : (s:ℝ)≤k:=by linarith [show (0:ℝ)≤k from Nat.cast_nonneg _]
     exact_mod_cast this
   have fL: (m:ℝ)=k-s:=by rw [bs,Nat.cast_sub ec]
   exact ⟨by linarith,by linarith [show (0:ℝ)≤ s from Nat.cast_nonneg _]⟩
 have eL:∀r' (bB:r'< m) (bz:0<r') ψ,
     au A aA G u aX par r' ψ→
     (aW A aA G par ψ ⟨r',bB⟩ bz).Nonempty:=
   fun r' bB bz ψ fa=>
     (dg cx bK bs hA cr cq aX par aY bB bz fa).2.2
 have cb:au A aA G u aX par 1 (fun _=>u):=
   ⟨rfl,fun _ _=>Finset.mem_sdiff.mpr ⟨fb,dT⟩,
     fun fR fW h1 h2 _=>Fin.ext (by omega),fun j hj fY=>by omega⟩
 let aq:ℝ:=μ*k/ (4*m)
 have fj: (0:ℝ)< m:=Nat.cast_pos.mpr aX
 have ef:0<aq:=by positivity
 have er:aq≤1:=by
   dsimp only [aq]
   rw [div_le_one (by positivity)]
   have h1:μ*k≤1/ (4*10^12)*k:=by
     rw [bm]
     have :1/ (10^12* (L:ℝ)^2)≤1/ (4*10^12):=
       div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
     exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
   linarith [ck.1]
 have cT:=ml cx bs aX bK (u:=u) hA cr cq par aY ax hij aq ef er
 have ew:=g9 A aA G u aX par aY eL
   (MR A G ax k μ aq i₀ av) (bJ aq i₀ av)
   (fun r'=>by dsimp only [bJ];split_ifs <;>positivity)
   1 le_rfl cT (m-1) 1 (by omega) le_rfl (fun _=>u) cb
 have ey:MR A G ax k μ aq i₀ av 1 (fun _:Fin m=>u)=1:=by
   dsimp only [MR];exact if_pos dk
 have cL:∏j∈Finset.Ico 1 m,bJ aq i₀ av j≤Real.exp (m*aq^2):=by
   have dc:∀j∈Finset.Ico 1 m,bJ aq i₀ av j≤Real.exp (aq^2):=fun j _=>by
     dsimp only [bJ];split_ifs;exact le_rfl;exact Real.one_le_exp (sq_nonneg aq)
   calc ∏j∈Finset.Ico 1 m,bJ aq i₀ av j
       ≤∏_j∈Finset.Ico 1 m,Real.exp (aq^2):=
           Finset.prod_le_prod (fun j _=>by dsimp only [bJ];split_ifs <;>positivity) dc
     _=Real.exp ((Finset.Ico 1 m).card*aq^2):=by rw [Finset.prod_const,←Real.exp_nat_mul]
     _≤Real.exp (m*aq^2):=by
         apply Real.exp_le_exp.mpr
         have eb: (Finset.Ico 1 m).card≤ m:=
           (Finset.card_le_card (fun x hx=>Finset.mem_range.mpr (mem_Ico.mp hx).2)).trans_eq (Finset.card_range m)
         have fw: ((Finset.Ico 1 m).card:ℝ)≤ m:=by exact_mod_cast eb
         gcongr
 have eR:∀ψ,au A aA G u aX par m ψ→
     (if af (ao A G ax k) (-μ*k) i₀ (av-i₀) ψ-af (ao A G ax k) (-μ*k) i₀ 0 ψ≤-μ*k/2 then (1:ℝ) else 0)≤
     Real.exp (-aq* (μ*k/2))*MR A G ax k μ aq i₀ av m ψ:=by
   intro ψ _
   by_cases cy:af (ao A G ax k) (-μ*k) i₀ (av-i₀) ψ-af (ao A G ax k) (-μ*k) i₀ 0 ψ≤-μ*k/2
   · rw [if_pos cy]
     have eg:Real.exp (aq* (μ*k/2))≤MR A G ax k μ aq i₀ av m ψ:=by
       dsimp only [MR]
       rw [if_neg (by omega),min_eq_right ds.le]
       apply Real.exp_le_exp.mpr;nlinarith
     have et:Real.exp (-aq* (μ*k/2))*Real.exp (aq* (μ*k/2))=1:=by
       rw [←Real.exp_add,show -aq* (μ*k/2)+aq* (μ*k/2)=0 by ring,Real.exp_zero]
     calc (1:ℝ)=Real.exp (-aq* (μ*k/2))*Real.exp (aq* (μ*k/2)):=et.symm
       _≤Real.exp (-aq* (μ*k/2))*MR A G ax k μ aq i₀ av m ψ:=
         mul_le_mul_of_nonneg_left eg (Real.exp_pos _).le
   · rw [if_neg cy]
     exact mul_nonneg (Real.exp_pos _).le (by dsimp only [MR];split_ifs <;>positivity)
 have dj:aj A aA G par (m-1)
     (fun ψ=>if af (ao A G ax k) (-μ*k) i₀ (av-i₀) ψ-af (ao A G ax k) (-μ*k) i₀ 0 ψ≤-μ*k/2 then 1 else 0)
     (fun _=>u)≤
     Real.exp (-aq* (μ*k/2))*aj A aA G par (m-1) (MR A G ax k μ aq i₀ av m) (fun _=>u):=
   (eW A aA G u aX par aY _ _ eR (m-1) 1 (by omega) le_rfl (fun _=>u) cb).trans_eq
     (i0 A aA G par (m-1) (Real.exp (-aq* (μ*k/2))) (MR A G ax k μ aq i₀ av m) (fun _=>u))
 have es:Real.exp (-aq* (μ*k/2))*
     (MR A G ax k μ aq i₀ av 1 (fun _:Fin m=>u)*∏j∈Finset.Ico 1 m,bJ aq i₀ av j)≤
     1/ (4* (k:ℝ)^3):=by
   have h1:MR A G ax k μ aq i₀ av 1 (fun _:Fin m=>u)*∏j∈Finset.Ico 1 m,bJ aq i₀ av j≤
       Real.exp (m*aq^2):=by
     rw [ey,one_mul];exact cL
   have h2:Real.exp (-aq* (μ*k/2))*Real.exp (m*aq^2)=
       Real.exp (m*aq^2-aq* (μ*k/2)):=by rw [←Real.exp_add];congr 1;ring
   have h3:m*aq^2-aq* (μ*k/2)≤-(μ^2*k/16):=by
     have h_eq:m*aq^2-aq* (μ*k/2)=-(μ^2* (k:ℝ)^2/ (16*m)):=by
       dsimp only [aq];field_simp;ring
     rw [h_eq,neg_le_neg_iff,div_le_div_iff₀ (by norm_num) (by positivity)]
     have : (m:ℝ)≤k:=ck.2
     nlinarith [sq_nonneg (μ*k)]
   have el:Real.exp (-aq* (μ*k/2))*
       (MR A G ax k μ aq i₀ av 1 (fun _:Fin m=>u)*∏j∈Finset.Ico 1 m,bJ aq i₀ av j)≤
       Real.exp (-(μ^2*k/16)):=
     (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (h2▸Real.exp_le_exp.mpr h3)
   have e3:=g2 (x:=μ^2*k/16) (by positivity) (p:=4) (by norm_num)
   have cK: (Nat.factorial 4:ℝ)/ (μ^2*k/16)^4≤1/ (4* (k:ℝ)^3):=by
     have eu: (Nat.factorial 4:ℝ)/ (μ^2*k/16)^4=
         (24*65536:ℝ)/ (μ^8* (k:ℝ)^4):=by norm_num [Nat.factorial];field_simp;ring
     rw [eu,div_le_div_iff₀ (by positivity) (by positivity)]
     have ea: (4*24*65536:ℝ)/μ^8≤k:=by
       have h_eq: (4*24*65536:ℝ)/μ^8=(6291456:ℝ)*10^96* (L:ℝ)^16:=by
         rw [bm];simp only [one_div,inv_pow,div_inv_eq_mul];ring
       rw [h_eq]
       have fy: (L:ℝ)^16≤ (L:ℝ)^18:=pow_le_pow_right₀ (by linarith) (by norm_num)
       nlinarith
     have ft: (4*24*65536:ℝ)* (k:ℝ)^3≤μ^8* (k:ℝ)^4:=by
       have fX: (4*24*65536:ℝ)≤ (k:ℝ)*μ^8:=(div_le_iff₀ (by positivity)).mp ea
       have : (0:ℝ)≤ (k:ℝ)^3:=by positivity
       nlinarith
     linarith
   exact el.trans (e3.trans cK)
 exact dj.trans ((mul_le_mul_of_nonneg_left ew (Real.exp_pos _).le).trans es)
lemma jX {L n k r m s d:ℕ} (hL:2≤L)
   {μ:ℝ} (dH:μ=1/ (10^12* (L:ℝ)^2))
   (nj:10^28*L^4*r≤n) (cK:k≤n) (np:n<k+r)
   (dc:10^104*L^18≤k) (dT:0<k)
   (fa:0<s) (hF: (k:ℝ)/ (3*L)≤ s) (hH: (s:ℝ)≤k/ (2*L))
   (fl:m=k-s) (bm:0< m)
   (eR:1≤d) (kt: (d:ℝ)<μ*k)
   (nC: (10^90:ℝ)≤μ*k) (el:μ*k≤ (s:ℝ)/100)
   (_hr_le_nD: (r:ℝ)≤n/ (10^28* (L:ℝ)^4))
   {G:SimpleGraph (Fin n)} {u:Fin n} {A ax:Finset (Fin n)}
   (hA:A.card=k) (ec:u∈A) (ie:∀v∈A,n/8≤ (G.neighborSet v).ncard)
   (dk:u∉ax)
   (eL:∀v∈A\ax,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (ew: (ax.card:ℝ)≤μ*k/10)
   (par:∀i:Fin m,0< i.1→Fin m) (e3:∀i hi,(par i hi).1< i.1)
   (bs:Fin m→ℕ) (hZ:∑i:Fin m,bs i=s)
   (nb:bs ⟨0,bm⟩=d) (ko:∀i,bs i≤d)
   (aq:Fin n) (hT:aq∈A) (cT:G.Adj aq u):
   aj A ax G par (m-1)
     (fun ψ=>if (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum bs:ℕ):ℝ)< (s:ℝ)/100 then 1 else 0)
     (fun _=>u)≤
     (d:ℝ)/ (2*k):=by
 classical
 have nF:0<μ:=by rw [dH];positivity
 have nL: (2:ℝ)≤L:=by exact_mod_cast hL
 have hJ:1≤L^4:=Nat.one_le_pow 4 L (by omega)
 let bB:Fin m→ (Fin m→Fin n)→ℝ:=aK A ax G aq k bs
 let av:ℕ→ (Fin m→Fin n)→ℝ:=ao A G aq k
 let ck: (Fin m→Fin n)→ℝ:=fun ψ=>
   (if (∑i:Fin m,bB i ψ)≤ (s:ℝ)/100 then 1 else 0)+
   ∑i₀∈Finset.Ico 1 m,∑aA∈Finset.Ico (i₀+1) m,
     (if af av (-μ*k) i₀ (aA-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then 1 else 0)
 have h0:au A ax G u bm par 1 (fun _=>u):=
   ⟨rfl,fun _ _=>Finset.mem_sdiff.mpr ⟨ec,dk⟩,
     fun cL cR h1 h2 _=>Fin.ext (by omega),fun j hj fy=>by omega⟩
 have ga:∀ψ,au A ax G u bm par 1 ψ→0≤av 1 ψ:=by
   intro ψ aY
   have jo:ag 1 ψ={u}:=by
     ext w;simp only [ag,mem_image,mem_filter,mem_univ,true_and,mem_singleton]
     constructor
     · rintro ⟨j,hj,rfl⟩;have fy:j=⟨0,bm⟩:=Fin.ext (Nat.lt_one_iff.mp hj);rw [fy,aY.1]
     · rintro rfl;exact ⟨⟨0,bm⟩,zero_lt_one,aY.1⟩
   have nw:=jl hA cK np (ie aq hT)
   have eg: (A.filter (G.Adj aq)).card-1≤ ((A.filter (G.Adj aq))\ag 1 ψ).card:=by
     rw [jo]
     have h1: (A.filter (G.Adj aq)).card≤ ((A.filter (G.Adj aq))\ {u}).card+ ({u}:Finset (Fin n)).card:=
       card_le_card_sdiff_add_card
     rw [card_singleton] at h1;omega
   have nK: (1:ℝ)≤ (L:ℝ)^4:=by exact_mod_cast hJ
   have nI: (r:ℝ)≤n/100:=by
     have h1:100* (r:ℝ)≤10^28* (L:ℝ)^4*r:=by nlinarith
     have h2: (10^28* (L:ℝ)^4*r:ℝ)≤n:=by exact_mod_cast nj
     linarith
   have nN: (n/8:ℝ)-1≤ (n/8:ℕ):=by
     have nQ:=Nat.div_add_mod n 8
     have nR:=Nat.mod_lt n (by omega :0<8)
     have nr:8≤n:=by
       have :10^104*L^18≤n:=dc.trans cK
       have :1≤L^18:=Nat.one_le_pow 18 L (by omega)
       nlinarith
     have h1:n-8≤ (n/8)*8:=by omega
     have h2: ((n-8:ℕ):ℝ)≤ ((n/8*8:ℕ):ℝ):=by exact_mod_cast h1
     rw [Nat.cast_sub nr,Nat.cast_mul] at h2
     linarith
   have nJ: (n:ℝ)/8-r-2≤ (((A.filter (G.Adj aq))\ag 1 ψ).card:ℝ):=by
     by_cases h1:r+1≤n/8
     · have kc:n/8- (r+1)≤ ((A.filter (G.Adj aq))\ag 1 ψ).card:=by omega
       have hY: ((n/8- (r+1):ℕ):ℝ)≤ ((A.filter (G.Adj aq))\ag 1 ψ).card:=by
         exact_mod_cast kc
       rw [Nat.cast_sub h1,Nat.cast_add,Nat.cast_one] at hY
       linarith
     · have na: (n/8:ℕ)<r+1:=Nat.lt_of_not_ge h1
       have nH: ((n/8:ℕ):ℝ)<r+1:=by exact_mod_cast na
       have eu: (0:ℝ)≤ ((A.filter (G.Adj aq))\ag 1 ψ).card:=Nat.cast_nonneg _
       linarith
   have nv: (1000:ℝ)≤n:=by
     have :1≤L^18:=Nat.one_le_pow 18 L (by omega)
     have h1:10^104≤n:=by nlinarith [dc.trans cK]
     exact_mod_cast (by omega :1000≤n)
   dsimp only [av,ao]
   have nG: (k:ℝ)≤n:=by exact_mod_cast cK
   linarith
 have hK:∀r' (cx:r'< m) (fw:0<r') ψ,
     au A ax G u bm par r' ψ→
     ∀v∈aW A ax G par ψ ⟨r',cx⟩ fw,
     av (r'+1) (Function.update ψ ⟨r',cx⟩ v)-av r' ψ=
       if G.Adj aq v then -9/10 else 1/10:=by
   intro r' cx fw ψ aY v hv
   have hl:=gv cx ψ v
   have ni:v∈A:=(mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
   have hB:v∉ag r' ψ:=fun h=> (Finset.mem_sdiff.mp hv).2 (mem_union_right _ h)
   have fW: (A.filter (G.Adj aq))\insert v (ag r' ψ)=
       ((A.filter (G.Adj aq))\ag r' ψ).erase v:=by
     ext w;simp [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert];tauto
   have fX: (((A.filter (G.Adj aq))\ag (r'+1) (Function.update ψ ⟨r',cx⟩ v)).card:ℝ)=
       (((A.filter (G.Adj aq))\ag r' ψ).card:ℝ)- (if G.Adj aq v then 1 else 0):=by
     rw [hl,fW]
     by_cases cb:G.Adj aq v
     · rw [if_pos cb]
       have fm:v∈ (A.filter (G.Adj aq))\ag r' ψ:=
         Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨ni,cb⟩,hB⟩
       have hc:=card_erase_of_mem fm
       have nh:1≤ ((A.filter (G.Adj aq))\ag r' ψ).card:=Finset.card_pos.mpr ⟨v,fm⟩
       rw [hc,Nat.cast_sub nh,Nat.cast_one]
     · rw [if_neg cb]
       have ih:v∉ (A.filter (G.Adj aq))\ag r' ψ:=fun h=>
         cb (mem_filter.mp (Finset.mem_sdiff.mp h).1).2
       rw [erase_eq_of_notMem ih];ring
   dsimp only [av,ao]
   rw [fX,Nat.cast_add,Nat.cast_one]
   split_ifs <;>ring
 have fY:∀ψ,au A ax G u bm par m ψ→
     (if (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum bs:ℕ):ℝ)< (s:ℝ)/100 then (1:ℝ) else 0)≤
     ck ψ:=by
   intro ψ aY
   by_cases fe: (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum bs:ℕ):ℝ)< (s:ℝ)/100
   · rw [if_pos fe]
     by_cases ds:∀r'∈Finset.Ico 1 m,-2*μ*k<av r' ψ
     · have jb:∀i:Fin m,bB i ψ=if G.Adj aq (ψ i) then (bs i:ℝ) else 0:=by
         intro i
         by_cases nn:i.1=0
         · have kx:i=⟨0,bm⟩:=Fin.ext nn
           rw [kx];dsimp only [bB,aK]
           rw [if_pos (Or.inl (aY.1▸cT)),if_pos (aY.1▸cT)]
         · have ic:i.1∈Finset.Ico 1 m:=mem_Ico.mpr ⟨by omega,i.2⟩
           have lr:=ds i.1 ic
           have h3: (k-i.1:ℝ)/25< (((A.filter (G.Adj aq))\ (ax∪ag i.1 ψ)).card:ℝ):=by
             have eg: ((A.filter (G.Adj aq))\ag i.1 ψ).card≤
                 ((A.filter (G.Adj aq))\ (ax∪ag i.1 ψ)).card+ax.card:=by
               have h1: ((A.filter (G.Adj aq))\ag i.1 ψ)⊆
                   ((A.filter (G.Adj aq))\ (ax∪ag i.1 ψ))∪ax:=by
                 intro w hw
                 have fA:=Finset.mem_sdiff.mp hw
                 by_cases fB:w∈ax
                 · exact mem_union_right _ fB
                 · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨fA.1,fun h=>by
                     rcases mem_union.mp h with hU | ea;exact fB hU;exact fA.2 ea⟩)
               exact (card_le_card h1).trans (card_union_le _ _)
             have ny: (((A.filter (G.Adj aq))\ag i.1 ψ).card:ℝ)≤
                 (((A.filter (G.Adj aq))\ (ax∪ag i.1 ψ)).card:ℝ)+ax.card:=by
               exact_mod_cast eg
             have nx: (s:ℝ)≤k-i.1:=by
               have nM:i.1< m:=i.2
               have :i.1+s≤k:=by omega
               have : (i.1:ℝ)+s≤k:=by exact_mod_cast this
               linarith
             dsimp only [av,ao] at lr
             linarith
           dsimp only [bB,aK]
           by_cases cb:G.Adj aq (ψ i)
           · rw [if_pos (Or.inl cb),if_pos cb]
           · rw [if_neg (by push Not;exact ⟨cb,h3⟩),if_neg cb]
       have gK: (∑i:Fin m,bB i ψ)≤ (s:ℝ)/100:=by
         have h1:∑i:Fin m,bB i ψ=
             (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum bs:ℕ):ℝ):=by
           simp_rw [jb]
           rw [←Finset.sum_filter,Nat.cast_sum]
         linarith
       dsimp only [ck]
       rw [if_pos gK]
       have eu:0≤∑i₀∈Finset.Ico 1 m,∑aA∈Finset.Ico (i₀+1) m,
           (if af av (-μ*k) i₀ (aA-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then (1:ℝ) else 0):=
         Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>by split_ifs <;>norm_num))
       linarith
     · push Not at ds
       obtain ⟨aA,et,nD⟩:=ds
       have hr:1≤aA:=(mem_Ico.mp et).1
       have dj:aA< m:=(mem_Ico.mp et).2
       have ll:au A ax G u bm par 1 ψ:=
         ⟨aY.1,fun j hj=>aY.2.1 j (by omega),fun cL cR h1 h2=>aY.2.2.1 cL cR (by omega) (by omega),
           fun j hj=>aY.2.2.2 j (by omega)⟩
       have nP:=ga ψ ll
       let S:=(Finset.Icc 1 aA).filter (fun r'=>-μ*k<av r' ψ)
       have fb:S.Nonempty:=⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,by linarith⟩⟩
       let aX:=S.max' fb
       have cr:aX∈S:=S.max'_mem fb
       have er:aX<aA:=by
         have h1:aX≤aA:=(mem_Icc.mp (mem_filter.mp cr).1).2
         have hz:aA∉S:=fun h=>by linarith [(mem_filter.mp h).2]
         rcases eq_or_lt_of_le h1 with heq | nq
         · exact absurd (heq▸cr) hz
         · exact nq
       let i₀:=aX+1
       have hn:1≤ i₀:=by omega
       have fL:i₀≤aA:=er
       have fR:av i₀ ψ≥av aX ψ-1:=by
         have ij:au A ax G u bm par aX ψ:=
           ⟨aY.1,fun j hj=>aY.2.1 j (by omega),fun cL cR h1 h2=>aY.2.2.1 cL cR (by omega) (by omega),
             fun j hj=>aY.2.2.2 j (by omega)⟩
         have bz:aX< m:=lt_of_lt_of_le er dj.le
         have cy:0<aX:=(mem_Icc.mp (mem_filter.mp cr).1).1
         have hV:ψ ⟨aX,bz⟩∈aW A ax G par ψ ⟨aX,bz⟩ cy:=by
           have ey:ψ ⟨aX,bz⟩∈A\ax:=aY.2.1 _ (by dsimp;omega)
           have hM:G.Adj (ψ (par ⟨aX,bz⟩ cy)) (ψ ⟨aX,bz⟩):=
             aY.2.2.2 _ (by dsimp;omega) cy
           refine Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨(Finset.mem_sdiff.mp ey).1,hM⟩, ?_⟩
           intro hu
           rcases mem_union.mp hu with hU | ea
           · exact (Finset.mem_sdiff.mp ey).2 hU
           · rcases mem_image.mp ea with ⟨j,hj,heq⟩
             have fj:j.1<aX:=(mem_filter.mp hj).2
             have h_eq:=aY.2.2.1 j ⟨aX,bz⟩ (by omega) (by dsimp;omega) heq
             rw [h_eq] at fj;dsimp at fj;omega
         have hE:Function.update ψ ⟨aX,bz⟩ (ψ ⟨aX,bz⟩)=ψ:=
           Function.update_eq_self _ _
         have es:=hK aX bz cy ψ ij _ hV
         rw [hE] at es
         split_ifs at es<;>linarith
       have ef:i₀<aA:=by
         by_contra lz
         have h_eq:i₀=aA:=le_antisymm fL (not_lt.mp lz)
         have lh:=(mem_filter.mp cr).2
         linarith [h_eq▸fR]
       have hC:∀t≤aA-i₀,av (i₀+t) ψ≤-μ*k:=by
         intro t ht
         by_contra ft
         push Not at ft
         have hX:i₀+t∈S:=mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ft⟩
         have nA:=S.le_max' (i₀+t) hX
         omega
       have gs:=kv av (-μ*k) i₀ (aA-i₀) ψ hC
       have hh:i₀+ (aA-i₀)=aA:=by omega
       rw [hh] at gs
       have gm:af av (-μ*k) i₀ (aA-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2:=by
         have lh:=(mem_filter.mp cr).2
         have nt:af av (-μ*k) i₀ 0 ψ=av i₀ ψ:=rfl
         linarith
       have nB: (1:ℝ)≤∑bK∈Finset.Ico 1 m,∑cq∈Finset.Ico (bK+1) m,
           (if af av (-μ*k) bK (cq-bK) ψ-af av (-μ*k) bK 0 ψ≤-μ*k/2 then 1 else 0):=by
         have ho:i₀∈Finset.Ico 1 m:=mem_Ico.mpr ⟨hn,lt_trans ef dj⟩
         have gR:aA∈Finset.Ico (i₀+1) m:=mem_Ico.mpr ⟨ef,dj⟩
         have hO: (1:ℝ)≤∑cq∈Finset.Ico (i₀+1) m,
             (if af av (-μ*k) i₀ (cq-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then 1 else 0):=by
           have nk:=Finset.single_le_sum (f:=fun cq=>
             if af av (-μ*k) i₀ (cq-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then (1:ℝ) else 0)
             (fun _ _=>by split_ifs <;>norm_num) gR
           rwa [if_pos gm] at nk
         have hR:=Finset.single_le_sum (f:=fun bK=>∑cq∈Finset.Ico (bK+1) m,
           if af av (-μ*k) bK (cq-bK) ψ-af av (-μ*k) bK 0 ψ≤-μ*k/2 then (1:ℝ) else 0)
           (fun _ _=>Finset.sum_nonneg (fun _ _=>by split_ifs <;>norm_num)) ho
         exact hO.trans hR
       dsimp only [ck]
       have gL: (0:ℝ)≤ if (∑i:Fin m,bB i ψ)≤ (s:ℝ)/100 then 1 else 0:=by
         split_ifs <;>norm_num
       linarith
   · rw [if_neg fe]
     dsimp only [ck]
     have gL: (0:ℝ)≤ if (∑i:Fin m,bB i ψ)≤ (s:ℝ)/100 then 1 else 0:=by
       split_ifs <;>norm_num
     have eu:0≤∑i₀∈Finset.Ico 1 m,∑aA∈Finset.Ico (i₀+1) m,
         (if af av (-μ*k) i₀ (aA-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then (1:ℝ) else 0):=
       Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>by split_ifs <;>norm_num))
     linarith
 have jc:=m2 hL dH dT fa hF fl bm eR kt el
   hA ec dk eL ew par e3 bs hZ nb ko aq cT
 have hN:aj A ax G par (m-1) ck (fun _=>u)≤ (d:ℝ)/ (2*k):=by
   have hS:∑i₀∈Finset.Ico 1 m,∑aA∈Finset.Ico (i₀+1) m,
       aj A ax G par (m-1)
         (fun ψ=>if af av (-μ*k) i₀ (aA-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then 1 else 0)
         (fun _=>u)≤
       ∑_i₀∈Finset.Ico 1 m,∑_j₀∈Finset.Ico (_i₀+1) m,(1/ (4* (k:ℝ)^3)):=by
     refine Finset.sum_le_sum (fun i₀ ky=>Finset.sum_le_sum (fun aA fk=> ?_))
     exact m1 hL dH dc dT fa hH fl bm el
       hA ec dk eL ew par e3 aq (mem_Ico.mp ky).1 (mem_Ico.mp fk).1 (mem_Ico.mp fk).2
   have h4: (∑_i₀∈Finset.Ico 1 m,∑_j₀∈Finset.Ico (_i₀+1) m,(1/ (4* (k:ℝ)^3)))≤
       (d:ℝ)/ (4*k):=by
     have h1:∀i₀∈Finset.Ico 1 m,∑_j₀∈Finset.Ico (i₀+1) m,(1/ (4* (k:ℝ)^3))≤
         (m:ℝ)* (1/ (4* (k:ℝ)^3)):=by
       intro i₀ _
       rw [Finset.sum_const,nsmul_eq_mul]
       have eb: (Finset.Ico (i₀+1) m).card≤ m:=
         (Finset.card_le_card (fun x hx=>Finset.mem_range.mpr (mem_Ico.mp hx).2)).trans_eq (Finset.card_range m)
       have hc: ((Finset.Ico (i₀+1) m).card:ℝ)≤ m:=by exact_mod_cast eb
       gcongr
     calc ∑i₀∈Finset.Ico 1 m,∑_j₀∈Finset.Ico (i₀+1) m,(1/ (4* (k:ℝ)^3))
         ≤∑_i₀∈Finset.Ico 1 m,(m:ℝ)* (1/ (4* (k:ℝ)^3)):=Finset.sum_le_sum h1
       _=((Finset.Ico 1 m).card:ℝ)* ((m:ℝ)* (1/ (4* (k:ℝ)^3))):=by
           rw [Finset.sum_const,nsmul_eq_mul]
       _≤ (m:ℝ)* ((m:ℝ)* (1/ (4* (k:ℝ)^3))):=by
           have eb: (Finset.Ico 1 m).card≤ m:=
             (Finset.card_le_card (fun x hx=>Finset.mem_range.mpr (mem_Ico.mp hx).2)).trans_eq (Finset.card_range m)
           have hc: ((Finset.Ico 1 m).card:ℝ)≤ m:=by exact_mod_cast eb
           gcongr
       _=(m:ℝ)^2* (1/ (4* (k:ℝ)^3)):=by ring
       _≤ (d:ℝ)/ (4*k):=by
         have nE: (m:ℝ)≤k:=by
           have :m≤k:=by omega
           exact_mod_cast this
         have nm: (1:ℝ)≤d:=by exact_mod_cast eR
         have nO: (0:ℝ)<k:=by exact_mod_cast dT
         calc (m:ℝ)^2* (1/ (4* (k:ℝ)^3))
             ≤ (k:ℝ)^2* (1/ (4* (k:ℝ)^3)):=by gcongr
           _=1/ (4* (k:ℝ)):=by field_simp
           _≤ (d:ℝ)/ (4*k):=div_le_div_of_nonneg_right nm (by positivity)
   calc aj A ax G par (m-1) ck (fun _=>u)
       =aj A ax G par (m-1) (fun ψ=>if (∑i:Fin m,bB i ψ)≤ (s:ℝ)/100 then 1 else 0) (fun _=>u)+
         ∑i₀∈Finset.Ico 1 m,∑aA∈Finset.Ico (i₀+1) m,
           aj A ax G par (m-1)
             (fun ψ=>if af av (-μ*k) i₀ (aA-i₀) ψ-af av (-μ*k) i₀ 0 ψ≤-μ*k/2 then 1 else 0)
             (fun _=>u):=by
           dsimp only [ck];rw [ia,f1];simp_rw [f1]
     _≤ (d:ℝ)/ (4*k)+ (d:ℝ)/ (4*k):=add_le_add jc (hS.trans h4)
     _=(d:ℝ)/ (2*k):=by ring
 exact (eW A ax G u bm par e3 _ _ fY (m-1) 1 (by omega) le_rfl (fun _=>u) h0).trans hN
lemma jL {L n k r m s d:ℕ} (hL:2≤L)
   {μ:ℝ} (cK:μ=1/ (10^12* (L:ℝ)^2))
   (ew:10^105*L^18≤n)
   (dc:10^28*L^4*r≤n)
   (cR:k≤n) (dj:n<k+r)
   (ey:s=k/ (2*L)) (cT:m=k-s) (aA:0< m)
   (ef:1≤d) (eu: (d:ℝ)<μ*k)
   {G:SimpleGraph (Fin n)} {u:Fin n} {A av:Finset (Fin n)}
   (hA:A.card=k) (dk:u∈A) (er:∀v∈A,v≠u→G.Adj u v)
   (es:∀v∈A,n/8≤ (G.neighborSet v).ncard)
   (cx:u∉av)
   (cL:∀v∈A\av,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (cy: (av.card:ℝ)≤μ*k/10)
   (par:∀i:Fin m,0< i.1→Fin m) (bB:∀i hi,(par i hi).1< i.1)
   (ax:Fin m→ℕ) (eg:∑i:Fin m,ax i=s)
   (eR:ax ⟨0,aA⟩=d) (et:∀i,ax i≤d):
   ∃ψ:Fin m→Fin n,
     au A av G u aA par m ψ∧
     ((A.erase u).filter (fun aq=>
       (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum ax:ℕ):ℝ)< (s:ℝ)/100)).card≤d:=by
 classical
 obtain ⟨_,e3,el,_,ea,cq,cr,bs,ck,bm⟩:=
   f8 hL ew dc cR dj
 rw [←cK] at ck bm
 rw [←ey] at cq cr bs bm
 have eL:∀r' (cb:r'< m) (bK:0<r') ψ,
     au A av G u aA par r' ψ→
     (aW A av G par ψ ⟨r',cb⟩ bK).Nonempty:=
   fun r' cb bK ψ fa=>
     (dg bs bm cT hA cL cy aA par bB cb bK fa).2.2
 let aX:Fin n→ (Fin m→Fin n)→ℝ:=fun aq ψ=>
   if (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum ax:ℕ):ℝ)< (s:ℝ)/100 then 1 else 0
 let aY:Fin m→Fin n:=fun _=>u
 have dT:au A av G u aA par 1 aY:=
   ⟨rfl,fun _ _=>Finset.mem_sdiff.mpr ⟨dk,cx⟩,
     fun fk fl h1 h2 _=>Fin.ext (by omega),fun j hj fm=>by omega⟩
 have ds:∀aq∈A.erase u,aj A av G par (m-1) (aX aq) aY≤ (d:ℝ)/ (2*k):=by
   intro aq bz
   exact jX hL cK dc cR dj e3 el bs cq cr
     cT aA ef eu ck bm ea hA dk es cx cL cy
     par bB ax eg eR et aq (mem_of_mem_erase bz)
     (er aq (mem_of_mem_erase bz) (mem_erase.mp bz).1).symm
 have fb:aj A av G par (m-1) (fun ψ=>∑aq∈A.erase u,aX aq ψ) aY≤ (d:ℝ)/2:=by
   rw [f1]
   calc ∑aq∈A.erase u,aj A av G par (m-1) (aX aq) aY
       ≤∑_v₀∈A.erase u,((d:ℝ)/ (2*k)):=Finset.sum_le_sum ds
     _=((A.erase u).card:ℝ)* ((d:ℝ)/ (2*k)):=by rw [Finset.sum_const,nsmul_eq_mul]
     _≤ (k:ℝ)* ((d:ℝ)/ (2*k)):=by
         gcongr
         have h1: (A.erase u).card≤A.card:=card_erase_le
         rw [hA] at h1;exact_mod_cast h1
     _=(d:ℝ)/2:=by field_simp
 obtain ⟨ψ,eb,fj⟩:=jT A av G u aA par bB eL
   (fun ψ=>∑aq∈A.erase u,aX aq ψ) (m-1) 1 (by omega) le_rfl aY dT
 have dH: ((A.erase u).filter (fun aq=>
     (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum ax:ℕ):ℝ)< (s:ℝ)/100)).card≤d:=by
   have fe: (((A.erase u).filter (fun aq=>
       (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum ax:ℕ):ℝ)< (s:ℝ)/100)).card:ℝ)=
       ∑aq∈A.erase u,aX aq ψ:=by
     dsimp only [aX]
     rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
   have ec: (((A.erase u).filter (fun aq=>
       (((Finset.univ.filter (fun i:Fin m=>G.Adj aq (ψ i))).sum ax:ℕ):ℝ)< (s:ℝ)/100)).card:ℝ)≤d:=by
     have : (d:ℝ)/2≤d:=by linarith [show (0:ℝ)≤d from Nat.cast_nonneg _]
     linarith
   exact_mod_cast ec
 exact ⟨ψ,eb,dH⟩
lemma k2 {n k m s d:ℕ} {μ:ℝ}
   (kx:m=k-s) (bz:0< m) (nM:s≤k)
   (nE:μ*k≤ (s:ℝ)/100)
   {T:SimpleGraph (Fin k)} {G:SimpleGraph (Fin n)} {u:Fin n} {A W ck:Finset (Fin n)}
   (hA:A.card=k) (ij:∀v∈A,v≠u→G.Adj u v) (ho:W∩A⊆ck)
   (hO:∀v∈A\ck,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   {cL:Fin k} {aA:Finset (Fin k)}
   (nB:aA.card=s) (el:∀ℓ∈aA,T.degree ℓ=1)
   (fB:cL∉aA)
   {aY:Fin m↪Fin k} {par:∀i:Fin m,0< i.1→Fin m}
   (eu:Set.range aY=((aAᶜ:Finset (Fin k)):Set (Fin k)))
   (lh:aY ⟨0,bz⟩=cL)
   (es:∀i (hi:0< i.1) (j:Fin m),j.1< i.1→T.Adj (aY j) (aY i)→j=par i hi)
   (bB:∀ℓ∈aA, ∃! i:Fin m,T.Adj (aY i) ℓ)
   {aq:Fin m→ℕ} (fX:∀i,aq i=(aA.filter (T.Adj (aY i))).card)
   (dT:∑i:Fin m,aq i=s) (lz:aq ⟨0,bz⟩=d)
   {ψ:Fin m→Fin n} (bs:au A ck G u bz par m ψ)
   (hM: ((A.erase u).filter (fun ax=>
     (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)< (s:ℝ)/100)).card≤d):
   ∃f:Fin k↪Fin n,
     (∀x,f x∈A)∧T.map f≤G∧f cL=u∧
     (∀x,x∉aA→f x∈A\ck)∧
     (∀w∈W,∀x y,(T.map f).Adj w x→ (T.map f).Adj w y→x=y):=by
 classical
 let e3:Finset (Fin n):=Finset.univ.image ψ
 let B:Finset (Fin n):=A\e3
 have ga:e3⊆A:=by
   intro v hv
   rcases mem_image.mp hv with ⟨i,_,rfl⟩
   exact (Finset.mem_sdiff.mp (bs.2.1 i i.2)).1
 have ey:Function.Injective ψ:=fun i₁ i₂ h=>bs.2.2.1 i₁ i₂ i₁.2 i₂.2 h
 have fL:e3.card=m:=by rw [card_image_of_injective _ ey,card_fin]
 have dk:B.card=s:=by
   have h1:=card_sdiff_of_subset ga
   rw [h1,hA,fL,kx]
   omega
 let α:=Σ i:Fin m,{ ℓ:Fin k//ℓ∈aA∧T.Adj (aY i) ℓ}
 let aX:α→Finset B:=fun a=>B.attach.filter (fun b=>G.Adj (ψ a.1) b.1)
 have hT:∀S:Finset α,S.card≤ (S.biUnion aX).card:=by
   intro S
   let I:Finset (Fin m):=S.image Sigma.fst
   have ds:S.card≤∑i∈I,aq i:=by
     have hV:S=I.biUnion (fun i=>S.filter (fun a=>a.1=i)):=by
       ext ⟨i,⟨ℓ,hℓ⟩⟩
       simp only [mem_biUnion,mem_filter]
       exact ⟨fun h=> ⟨i,mem_image_of_mem _ h,h,rfl⟩,fun ⟨_,_,h,_⟩=>h⟩
     have hR: (I:Set (Fin m)).PairwiseDisjoint (fun i=>S.filter (fun a=>a.1=i)):=by
       intro i₁ _ i₂ _ nw
       rw [Function.onFun,Finset.disjoint_left]
       intro a h1 h2
       exact nw ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
     conv_lhs=>rw [hV,card_biUnion hR]
     refine Finset.sum_le_sum (fun i _=> ?_)
     rw [fX]
     refine card_le_card_of_injOn (fun a=>a.2.1)
       (fun a ha=>mem_filter.mpr ⟨a.2.2.1,(mem_filter.mp ha).2▸a.2.2.2⟩)
       (fun a₁ ko a₂ kt h=>by
         have h1:a₁.1=i:=(mem_filter.mp ko).2
         have h2:a₂.1=i:=(mem_filter.mp kt).2
         rcases a₁ with ⟨i₁,⟨ℓ₁,hℓ₁⟩⟩
         rcases a₂ with ⟨i₂,⟨ℓ₂,hℓ₂⟩⟩
         dsimp at h1 h2 h
         subst h1 h2 h
         rfl)
   by_cases et:I= ∅
   · have nk:S= ∅ :=by
       ext a;simp only [Finset.notMem_empty,iff_false];intro ha
       have :=mem_image_of_mem Sigma.fst ha
       change a.1∈I at this
       rw [et] at this
       exact Finset.notMem_empty _ this
     rw [nk];simp
   have jc:I.Nonempty:=Finset.nonempty_iff_ne_empty.mpr et
   by_cases hz: (∑i∈I,aq i:ℝ)≤99* (s:ℝ)/100
   · obtain ⟨j,hj⟩:=jc
     obtain ⟨av,dH,_⟩:=mem_image.mp hj
     have hE:aX av⊆S.biUnion aX:=subset_biUnion_of_mem aX dH
     have nH: (99* (s:ℝ)/100)≤ (aX av).card:=by
       have gL:ψ av.1∈A\ck:=bs.2.1 av.1 av.1.2
       have nL: (1-μ/10)*k≤ ((A.filter (G.Adj (ψ av.1))).card:ℝ):=hO _ gL
       have nI: ((B.filter (fun b=>¬G.Adj (ψ av.1) b)).card:ℝ)≤μ*k/10:=by
         have nb:B.filter (fun b=>¬G.Adj (ψ av.1) b)⊆A.filter (fun b=>¬G.Adj (ψ av.1) b):=by
           intro b hb;exact mem_filter.mpr ⟨(Finset.mem_sdiff.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩
         have h1: (A.filter (fun b=>¬G.Adj (ψ av.1) b)).card+ (A.filter (G.Adj (ψ av.1))).card=k:=by
           rw [add_comm,Finset.card_filter_add_card_filter_not,hA]
         have h2: ((B.filter (fun b=>¬G.Adj (ψ av.1) b)).card:ℝ)≤
             (A.filter (fun b=>¬G.Adj (ψ av.1) b)).card:=by exact_mod_cast card_le_card nb
         have h3: ((A.filter (fun b=>¬G.Adj (ψ av.1) b)).card:ℝ)+ ((A.filter (G.Adj (ψ av.1))).card:ℝ)=k:=by
           exact_mod_cast h1
         linarith
       have gK: (aX av).card+ (B.filter (fun b=>¬G.Adj (ψ av.1) b)).card=s:=by
         have jo: (aX av).card=(B.filter (G.Adj (ψ av.1))).card:=by
           dsimp only [aX]
           refine Finset.card_bij (fun b _=>b.1) (fun b hb=>mem_filter.mpr ⟨b.2,(mem_filter.mp hb).2⟩)
             (fun _ _ _ _ h=>Subtype.ext h)
             (fun w hw=> ⟨⟨w,(mem_filter.mp hw).1⟩,mem_filter.mpr ⟨mem_attach _ _,(mem_filter.mp hw).2⟩,rfl⟩)
         rw [jo,Finset.card_filter_add_card_filter_not,dk]
       have nD: ((aX av).card:ℝ)+ ((B.filter (fun b=>¬G.Adj (ψ av.1) b)).card:ℝ)=s:=by
         exact_mod_cast gK
       have nK:μ*k/10≤ (s:ℝ)/100:=by linarith
       linarith
     have hU: (S.card:ℝ)≤ (S.biUnion aX).card:=by
       have nO: (S.card:ℝ)≤∑i∈I,(aq i:ℝ):=by exact_mod_cast ds
       have nN: ((aX av).card:ℝ)≤ (S.biUnion aX).card:=by exact_mod_cast card_le_card hE
       linarith
     exact_mod_cast hU
   · push Not at hz
     by_cases hB:∑i∈I,aq i≤ s-d
     · let cy:=B.filter (fun ax=>
         (s:ℝ)/100≤ (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ))
       have fm:s-d≤cy.card:=by
         have gm:B.filter (fun ax=>
             (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)< (s:ℝ)/100)⊆
             (A.erase u).filter (fun ax=>
               (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)< (s:ℝ)/100):=by
           intro ax dj
           have fj:=mem_filter.mp dj
           have dc:=Finset.mem_sdiff.mp fj.1
           have fY:ax≠u:=fun h=>dc.2 (h▸mem_image.mpr ⟨⟨0,bz⟩,mem_univ _,bs.1⟩)
           exact mem_filter.mpr ⟨mem_erase.mpr ⟨fY,dc.1⟩,fj.2⟩
         have nG: (B.filter (fun ax=>
             (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)< (s:ℝ)/100)).card≤d:=
           (card_le_card gm).trans hM
         have hC:=Finset.card_filter_add_card_filter_not (s:=B)
           (p:=fun ax=> (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)< (s:ℝ)/100)
         have hS:cy=B.filter (fun ax=>
             ¬ (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)< (s:ℝ)/100):=by
           ext ax;simp [cy]
         rw [←hS,dk] at hC
         omega
       have ft:cy⊆ (S.biUnion aX).image Subtype.val:=by
         intro ax dj
         have dc:ax∈B:=(mem_filter.mp dj).1
         have nF: (s:ℝ)/100≤ (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ):=
           (mem_filter.mp dj).2
         by_contra h0
         have h4:∀i∈I,¬G.Adj ax (ψ i):=by
           intro i hi bm
           obtain ⟨a,np,hX⟩:=mem_image.mp hi
           apply h0
           refine mem_image.mpr ⟨⟨ax,dc⟩,mem_biUnion.mpr ⟨a,np, ?_⟩,rfl⟩
           exact mem_filter.mpr ⟨mem_attach _ _,hX▸bm.symm⟩
         have fy:Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))⊆Finset.univ\I:=by
           intro i hi
           exact Finset.mem_sdiff.mpr ⟨mem_univ _,fun nv=>h4 i nv (mem_filter.mp hi).2⟩
         have fA: (Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq≤
             (Finset.univ\I).sum aq:=
           Finset.sum_le_sum_of_subset_of_nonneg fy (fun _ _ _=>Nat.zero_le _)
         have nA: (((Finset.univ\I).sum aq:ℕ):ℝ)+∑i∈I,(aq i:ℝ)=s:=by
           rw [←Nat.cast_sum]
           exact_mod_cast (by rw [←dT];exact Finset.sum_sdiff (subset_univ I) (f:=aq))
         have nC: (((Finset.univ.filter (fun i:Fin m=>G.Adj ax (ψ i))).sum aq:ℕ):ℝ)≤
             (((Finset.univ\I).sum aq:ℕ):ℝ):=by exact_mod_cast fA
         linarith
       have fR:cy.card≤ (S.biUnion aX).card:=
         (card_le_card ft).trans Finset.card_image_le
       exact ds.trans (hB.trans (fm.trans fR))
     · have hl: ⟨0,bz⟩∈I:=by
         by_contra hN
         have kc:I⊆Finset.univ.erase ⟨0,bz⟩:=
           fun i hi=>mem_erase.mpr ⟨fun h=>hN (h▸hi),mem_univ _⟩
         have nJ:∑i∈I,aq i≤∑i∈Finset.univ.erase ⟨0,bz⟩,aq i:=
           Finset.sum_le_sum_of_subset_of_nonneg kc (fun _ _ _=>Nat.zero_le _)
         have fw:=Finset.add_sum_erase Finset.univ aq (mem_univ ⟨0,bz⟩)
         rw [dT,lz] at fw
         omega
       obtain ⟨av,dH,gR⟩:=mem_image.mp hl
       have hu:B.card≤ (S.biUnion aX).card:=by
         have gs:aX av=Finset.univ:=by
           ext b
           simp only [aX,mem_filter,mem_attach,true_and,mem_univ,iff_true]
           rw [gR,bs.1]
           have lr:b.1∈A:=(Finset.mem_sdiff.mp b.2).1
           have hH:b.1≠u:=fun h=> (Finset.mem_sdiff.mp b.2).2 (h▸mem_image.mpr ⟨⟨0,bz⟩,mem_univ _,bs.1⟩)
           exact ij b.1 lr hH
         have h1: (Finset.univ:Finset B).card≤ (S.biUnion aX).card:=
           gs▸card_le_card (subset_biUnion_of_mem aX dH)
         simpa using h1
       have fW:∑i∈I,aq i≤ s:=by
         rw [←dT]
         exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
       exact ds.trans (fW.trans (dk▸hu))
 obtain ⟨g,ic,ie⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' aX).mp hT
 have fa:∀a:α,G.Adj (ψ a.1) (g a).1:=fun a=> (mem_filter.mp (ie a)).2
 have cr:∀x:Fin k,x∉aA→∃i:Fin m,aY i=x:=by
   intro x hx
   have fk:x∈ ((aAᶜ:Finset (Fin k)):Set (Fin k)):=mem_compl.mpr hx
   rw [←eu] at fk
   exact fk
 let ea:Fin k→Fin n:=fun x=>
   if hx:x∈aA then
     let i:=(bB x hx).choose
     (g ⟨i,x,hx,(bB x hx).choose_spec.1⟩).1
   else ψ (cr x hx).choose
 have hZ:Function.Injective ea:=by
   intro x₁ x₂ heq
   dsimp only [ea] at heq
   by_cases h1:x₁∈aA<;>by_cases h2:x₂∈aA
   · rw [dif_pos h1,dif_pos h2] at heq
     exact congrArg (fun a:α=>a.2.1) (ic (Subtype.ext heq))
   · exfalso
     rw [dif_pos h1,dif_neg h2] at heq
     have cx:=(g ⟨_,x₁,h1,(bB x₁ h1).choose_spec.1⟩).2
     rw [heq] at cx
     exact (Finset.mem_sdiff.mp cx).2 (mem_image_of_mem ψ (mem_univ _))
   · exfalso
     rw [dif_neg h1,dif_pos h2] at heq
     have cx:=(g ⟨_,x₂,h2,(bB x₂ h2).choose_spec.1⟩).2
     rw [←heq] at cx
     exact (Finset.mem_sdiff.mp cx).2 (mem_image_of_mem ψ (mem_univ _))
   · rw [dif_neg h1,dif_neg h2] at heq
     have hi:=ey heq
     have ni:=(cr x₁ h1).choose_spec
     have nj:=(cr x₂ h2).choose_spec
     rw [←ni,←nj,hi]
 let f:Fin k↪Fin n:=⟨ea,hZ⟩
 have eb:∀x (hx:x∈aA),∃ (i:Fin m) (bm:T.Adj (aY i) x),
     f x=(g ⟨i,x,hx,bm⟩).1:=fun x hx=>
   ⟨(bB x hx).choose,(bB x hx).choose_spec.1,dif_pos hx⟩
 have cb:∀x (hx:x∉aA),∃i:Fin m,f x=ψ i∧aY i=x:=fun x hx=>
   ⟨(cr x hx).choose,dif_neg hx,(cr x hx).choose_spec⟩
 have hJ:f cL=u:=by
   obtain ⟨i,cq,cT⟩:=cb cL fB
   have nt:i=⟨0,bz⟩:=aY.injective (cT.trans lh.symm)
   rw [cq,nt,bs.1]
 have fl:∀x,f x∈A:=by
   intro x
   by_cases hx:x∈aA
   · obtain ⟨i,bm,cR⟩:=eb x hx
     rw [cR]
     exact (Finset.mem_sdiff.mp (g ⟨i,x,hx,bm⟩).2).1
   · obtain ⟨i,cq,_⟩:=cb x hx
     rw [cq]
     exact (Finset.mem_sdiff.mp (bs.2.1 i i.2)).1
 have hK:∀i j:Fin m,T.Adj (aY i) (aY j)→G.Adj (ψ i) (ψ j):=by
   intro i j bm
   rcases lt_trichotomy i.1 j.1 with hij | hij | hij
   · have fe:0<j.1:=by omega
     have h_eq:=es j fe i hij bm
     subst h_eq
     exact bs.2.2.2 j j.2 fe
   · have na:i=j:=Fin.ext hij
     subst na
     exact absurd bm (fun h=>T.ne_of_adj h rfl)
   · have fb:0< i.1:=by omega
     have h_eq:=es i fb j hij bm.symm
     subst h_eq
     exact (bs.2.2.2 i i.2 fb).symm
 have hn:T.map f≤G:=by
   intro a b hab
   rcases (map_adj f T a b).mp hab with ⟨x,y,bm,rfl,rfl⟩
   by_cases hx:x∈aA<;>by_cases hy:y∈aA
   · exfalso
     obtain ⟨i,ih,_⟩:=bB x hx
     have cK:=el x hx
     rw [degree_eq_one_iff_existsUnique_adj] at cK
     rcases cK with ⟨w,_,ew⟩
     have ky:y=aY i:=(ew y bm).trans (ew (aY i) ih.symm).symm
     have jb:y∉aA:=by
       have :aY i∈ ((aAᶜ:Finset (Fin k)):Set (Fin k)):=eu▸Set.mem_range_self i
       exact ky▸mem_compl.mp this
     exact jb hy
   · obtain ⟨i,eL,cR⟩:=eb x hx
     obtain ⟨j,ef,eg⟩:=cb y hy
     have hij:j=i:=by
       obtain ⟨_,_,bK⟩:=bB x hx
       exact (bK j (show T.Adj (aY j) x by rw [eg];exact bm.symm)).trans
         (bK i eL).symm
     rw [cR,ef,hij]
     exact (fa ⟨i,x,hx,eL⟩).symm
   · obtain ⟨i,cR,cT⟩:=cb x hx
     obtain ⟨j,eR,ef⟩:=eb y hy
     have hij:i=j:=by
       obtain ⟨_,_,bK⟩:=bB y hy
       exact (bK i (show T.Adj (aY i) y by rw [cT];exact bm)).trans
         (bK j eR).symm
     rw [cR,ef,hij]
     exact fa ⟨j,y,hy,eR⟩
   · obtain ⟨i,cq,cT⟩:=cb x hx
     obtain ⟨j,nr,eg⟩:=cb y hy
     rw [cq,nr]
     exact hK i j (cT▸eg▸bm)
 have er:∀x,x∉aA→f x∈A\ck:=by
   intro x hx
   obtain ⟨i,cq,_⟩:=cb x hx
   rw [cq]
   exact bs.2.1 i i.2
 have hr:∀w∈W,∀x y,(T.map f).Adj w x→ (T.map f).Adj w y→x=y:=by
   intro w hw x y nx ny
   rcases (map_adj f T w x).mp nx with ⟨a,a',nm,ec,rfl⟩
   rcases (map_adj f T w y).mp ny with ⟨b,b',nn,nq,rfl⟩
   have hF:a=b:=f.injective (ec.trans nq.symm)
   subst hF
   have ll:a∈aA:=by
     by_contra hY
     have hh:w∉ck:=(Finset.mem_sdiff.mp (ec▸er a hY)).2
     have nh:w∈A:=ec▸fl a
     exact hh (ho (mem_inter.mpr ⟨hw,nh⟩))
   have cK:=el a ll
   rw [degree_eq_one_iff_existsUnique_adj] at cK
   rcases cK with ⟨_,_,bK⟩
   rw [(bK a' nm).trans (bK b' nn).symm]
 exact ⟨f,fl,hn,hJ,er,hr⟩
lemma la {L n k r:ℕ} (hL:2≤L)
   {μ:ℝ} (aY:μ=1/ (10^12* (L:ℝ)^2))
   (ey:10^105*L^18≤n)
   (fb:10^28*L^4*r≤n)
   (cT:k≤n) (fj:n<k+r)
   {T:SimpleGraph (Fin k)} (hT:T.IsTree)
   (fA:n/L< (Finset.univ.filter (fun v=>T.degree v=1)).card)
   (aq:Fin k)
   (dj:∀x:Fin k,((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj x)).card≤
     ((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj aq)).card)
   (cR: (((Finset.univ.filter (fun v=>T.degree v=1)).filter (T.Adj aq)).card:ℝ)<μ*k)
   {G:SimpleGraph (Fin n)} {u:Fin n} {A W:Finset (Fin n)}
   (hA:A.card=k) (fk:u∈A) (cL:∀v∈A,v≠u→G.Adj u v)
   (hH:∀v∈A,n/8≤ (G.neighborSet v).ncard)
   (_huW:u∉W)
   {bz:Finset (Fin n)} (_hU_sub:bz⊆A) (gm:u∉bz)
   (gL:W∩A⊆bz)
   (cy:∀v∈A\bz,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k)
   (gK: (bz.card:ℝ)≤μ*k/10):
   ∃f:Fin k↪Fin n,let U:=T.map f
     (∀x,f x∈A)∧U≤G∧
     (∀w∈W,∀x y,U.Adj w x→U.Adj w y→x=y)∧
     (∀v≠u,min ((G.neighborSet v).ncard-1) (n/5)≤ ((G\U).neighborSet v).ncard)∧
     (n/5≤ ((G\U).neighborSet u).ncard∨∀w∈W,∀x,U.Adj w x→x=u):=by
 classical
 obtain ⟨ko,fR,nh,nb,kt,ga,kx,nj,_,ea⟩:=
   f8 hL ey fb cT fj
 rw [←aY] at ea
 have lr:0<μ:=by rw [aY];positivity
 let av:Finset (Fin k):=Finset.univ.filter (fun v=>T.degree v=1)
 let L₀:Finset (Fin k):=av.filter (T.Adj aq)
 let d:ℕ:=L₀.card
 have hh:2≤k:=by
   have :1≤L^18:=Nat.one_le_pow 18 L (by omega)
   nlinarith
 have hF:1≤d:=by
   have :Nontrivial (Fin k):=Fin.nontrivial_iff_two_le.mpr hh
   obtain ⟨ℓ,hℓ⟩:=hT.exists_vert_degree_one_of_nontrivial
   have hℓ_mem:ℓ∈av:=mem_filter.mpr ⟨mem_univ _,hℓ⟩
   have hK: (T.neighborFinset ℓ).Nonempty:=by
     rw [←Finset.card_pos,card_neighborFinset_eq_degree,hℓ];exact zero_lt_one
   rcases hK with ⟨t,ht⟩
   have bs:T.Adj t ℓ:=((mem_neighborFinset T ℓ t).mp ht).symm
   have hR:1≤ (av.filter (T.Adj t)).card:=
     Finset.card_pos.mpr ⟨ℓ,mem_filter.mpr ⟨hℓ_mem,bs⟩⟩
   exact hR.trans (dj t)
 let s:ℕ:=k/ (2*L)
 have lh:d<s:=by
   have h1: (d:ℝ)<μ*k:=cR
   have h2:μ*k< (k:ℝ)/ (3*L):=by
     rw [aY]
     have hX: (2:ℝ)≤L:=by exact_mod_cast hL
     have :3* (L:ℝ)<10^12* (L:ℝ)^2:=by nlinarith
     rw [mul_comm,←div_eq_mul_one_div]
     exact div_lt_div_of_pos_left (by positivity) (by positivity) this
   exact_mod_cast (h1.trans h2).trans_le ga
 have jc:s≤ (av.erase aq).card:=by
   have h4:k/L≤n/L:=Nat.div_le_div_right cT
   have lz:k/L+1≤av.card:=Nat.lt_of_le_of_lt h4 fA
   have h3:k/L≤ (av.erase aq).card:=by
     by_cases eL:aq∈av
     · have h2:=card_erase_of_mem eL;omega
     · rw [erase_eq_of_notMem eL];omega
   have hE:s≤k/L:=Nat.div_le_div_left (by omega :L≤2*L) (by omega)
   exact hE.trans h3
 have dk:L₀⊆av.erase aq:=by
   intro ℓ hℓ
   have hℓ':=mem_filter.mp hℓ
   exact mem_erase.mpr ⟨(T.ne_of_adj hℓ'.2).symm,hℓ'.1⟩
 obtain ⟨hJ,dH,ft⟩:=
   Finset.exists_subset_card_eq (show s-d≤ ((av.erase aq)\L₀).card by
     rw [card_sdiff_of_subset dk];omega)
 let ax:Finset (Fin k):=L₀∪hJ
 have dT:ax⊆av.erase aq:=union_subset dk (dH.trans sdiff_subset)
 have cq:ax.card=s:=by
   rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun ℓ h1 h2=>
     (Finset.mem_sdiff.mp (dH h2)).2 h1),ft]
   omega
 have aX:∀ℓ∈ax,T.degree ℓ=1:=fun ℓ hℓ=>
   (mem_filter.mp (mem_of_mem_erase (dT hℓ))).2
 have ds:aq∉ax:=fun h=> (mem_erase.mp (dT h)).1 rfl
 obtain ⟨m,dc,cK,aA,par,el,eR,hS,fW⟩:=
   fZ hT aq ax aX ds
 rw [cq] at dc
 have ck:∀ℓ∈ax, ∃! i:Fin m,T.Adj (aA i) ℓ:=by
   intro ℓ hℓ
   have cb:=aX ℓ hℓ
   rw [degree_eq_one_iff_existsUnique_adj] at cb
   rcases cb with ⟨x,fe,bK⟩
   have gs:x∉ax:=by
     intro jb
     have eu:=aX x jb
     rw [degree_eq_one_iff_existsUnique_adj] at eu
     rcases eu with ⟨_,_,es⟩
     have ll:3≤k:=by
       have :1≤L^18:=Nat.one_le_pow 18 L (by omega)
       nlinarith
     have fB:∃z:Fin k,z≠ℓ∧z≠x:=by
       have fL: (Finset.univ\ ({ℓ,x}:Finset (Fin k))).Nonempty:=by
         rw [←Finset.card_pos,card_sdiff_of_subset (subset_univ _),card_fin]
         have na: ({ℓ,x}:Finset (Fin k)).card≤2:=(card_insert_le _ _).trans (by simp)
         omega
       obtain ⟨z,hz⟩:=fL
       have fm:=Finset.mem_sdiff.mp hz
       exact ⟨z,fun h=>fm.2 (by simp [h]),fun h=>fm.2 (by simp [h])⟩
     rcases fB with ⟨z,hU,hV⟩
     obtain ⟨p,hp⟩:=(hT.existsUnique_path ℓ z).exists
     have eg:=hp.support_nodup
     cases p with
     | nil=>exact absurd rfl hU.symm
     | cons h1 q=>
       have fl:=bK _ h1
       cases q with
       | nil=>exact hV fl
       | cons h2 r=>
         have ij:=(es _ (fl▸h2)).trans (es ℓ fe.symm).symm
         rw [Walk.support_cons,List.nodup_cons] at eg
         exact eg.1 (by rw [Walk.support_cons,List.mem_cons];exact Or.inr (ij▸r.start_mem_support))
   have ew:x∈ ((axᶜ:Finset (Fin k)):Set (Fin k)):=mem_compl.mpr gs
   rw [←el] at ew
   rcases ew with ⟨i,rfl⟩
   refine ⟨i,fe.symm,fun j hj=>aA.injective (bK (aA j) hj.symm)⟩
 let bm:Fin m→ℕ:=fun i=> (ax.filter (T.Adj (aA i))).card
 have et:∑i:Fin m,bm i=s:=by
   have hC:ax=Finset.univ.biUnion (fun i:Fin m=>ax.filter (T.Adj (aA i))):=by
     ext ℓ
     simp only [mem_biUnion,mem_univ,true_and,mem_filter]
     constructor
     · intro hℓ
       obtain ⟨i,hi,_⟩:=ck ℓ hℓ
       exact ⟨i,hℓ,hi⟩
     · rintro ⟨i,hℓ,_⟩;exact hℓ
   have hB: ((Finset.univ:Finset (Fin m)):Set (Fin m)).PairwiseDisjoint
       (fun i=>ax.filter (T.Adj (aA i))):=by
     intro i₁ _ i₂ _ ih
     rw [Function.onFun,Finset.disjoint_left]
     intro ℓ h1 h2
     obtain ⟨_,_,bK⟩:=ck ℓ (mem_filter.mp h1).1
     exact ih ((bK i₁ (mem_filter.mp h1).2).trans (bK i₂ (mem_filter.mp h2).2).symm)
   rw [←cq]
   change (∑i:Fin m,(ax.filter (T.Adj (aA i))).card)=ax.card
   rw [←Finset.card_biUnion hB,←hC]
 have fa:bm ⟨0,cK⟩=d:=by
   dsimp only [bm,d]
   rw [eR]
   congr 1
   ext ℓ
   simp only [mem_filter,L₀,av,mem_univ,true_and]
   exact ⟨fun ⟨hℓ,bs⟩=> ⟨aX ℓ hℓ,bs⟩,
          fun ⟨cb,bs⟩=> ⟨mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cb⟩,bs⟩),bs⟩⟩
 have hM:∀i:Fin m,bm i≤d:=by
   intro i
   dsimp only [bm,d]
   have bB:ax.filter (T.Adj (aA i))⊆av.filter (T.Adj (aA i)):=by
     intro ℓ hℓ
     have hℓ':=mem_filter.mp hℓ
     exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ ℓ,aX ℓ hℓ'.1⟩,hℓ'.2⟩
   exact (card_le_card bB).trans (dj (aA i))
 obtain ⟨ψ,ho,hn⟩:=jL hL aY ey fb cT fj
   rfl dc cK hF cR hA fk cL hH gm cy gK par
   (fun i hi=> (hS i hi).1) bm et fa hM
 have hl:s≤k:=Nat.div_le_self k (2*L)
 obtain ⟨f,hO,ef,er,fw,gR⟩:=k2
   dc cK hl ea hA cL gL cy cq aX ds
   el eR fW ck (fun _=>rfl) et fa ho hn
 have e3:∀x:Fin k,(T.degree x:ℝ)<3* (k:ℝ)/5:=by
   intro x
   have h1:=g0 hT x
   change 2*T.degree x≤k-1+ (av.filter (T.Adj x)).card at h1
   have h2: ((av.filter (T.Adj x)).card:ℝ)<μ*k:=
     (by exact_mod_cast dj x: (((av.filter (T.Adj x)).card:ℝ)≤L₀.card)).trans_lt cR
   have nn:2* (T.degree x:ℝ)≤k+ ((av.filter (T.Adj x)).card:ℝ):=by
     exact_mod_cast (by omega :2*T.degree x≤k+ (av.filter (T.Adj x)).card)
   have kc:μ*k≤k/10:=by
     rw [aY]
     have :1/ (10^12* (L:ℝ)^2)≤1/10:=
       div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
         have : (2:ℝ)≤L:=by exact_mod_cast hL
         nlinarith)
     exact (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg k)).trans_eq (by ring)
   linarith
 have cr:∀v:Fin n,((G\T.map f).neighborSet v).ncard=
     (G.neighborSet v).ncard- ((T.map f).neighborSet v).ncard:=by
   intro v
   have bB: (T.map f).neighborFinset v⊆G.neighborFinset v:=fun z hz=>
     (mem_neighborFinset G v z).mpr (ef ((mem_neighborFinset (T.map f) v z).mp hz))
   have h_eq: (G\T.map f).neighborFinset v=G.neighborFinset v\ (T.map f).neighborFinset v:=by
     ext z;simp [mem_neighborFinset]
   have hY: ((G\T.map f).neighborSet v).ncard=((G\T.map f).neighborFinset v).card:=by
     rw [←Set.ncard_coe_finset ((G\T.map f).neighborFinset v),coe_neighborFinset]
   have hZ: (G.neighborSet v).ncard=(G.neighborFinset v).card:=by
     rw [←Set.ncard_coe_finset (G.neighborFinset v),coe_neighborFinset]
   have ic: ((T.map f).neighborSet v).ncard=((T.map f).neighborFinset v).card:=by
     rw [←Set.ncard_coe_finset ((T.map f).neighborFinset v),coe_neighborFinset]
   rw [hY,hZ,ic,h_eq,card_sdiff_of_subset bB]
 have eb:∀x:Fin k,((T.map f).neighborSet (f x)).ncard=T.degree x:=by
   intro x
   have hc: (T.neighborSet x).ncard=(T.neighborFinset x).card:=by
     rw [←Set.ncard_coe_finset (T.neighborFinset x),coe_neighborFinset]
   rw [neighborSet_map,Set.ncard_image_of_injective _ f.injective,hc]
   convert card_neighborFinset_eq_degree (G:=T) (v:=x)
 have ky:μ*k≤k/100:=by
   rw [aY]
   have hX: (2:ℝ)≤L:=by exact_mod_cast hL
   have h1:1/ (10^12* (L:ℝ)^2)≤1/100:=
     div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
   exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)).trans_eq (by ring)
 have ni: ((n/5:ℕ):ℝ)≤ (n:ℝ)/5:=by
   have : ((n/5:ℕ):ℝ)*5≤n:=by exact_mod_cast Nat.div_mul_le_self n 5
   linarith
 refine ⟨f,hO,ef,gR, ?_,Or.inl ?_⟩
 · intro v _
   by_cases ec:v∈Set.range f
   · rcases ec with ⟨x,rfl⟩
     rw [cr,eb]
     by_cases hx:x∈ax
     · rw [aX x hx];exact min_le_left _ _
     · have hr: ((A.filter (G.Adj (f x))).card:ℝ)≥k-μ*k/10:=by
         have :=cy (f x) (fw x hx)
         linarith
       have fX: (A.filter (G.Adj (f x))).card≤ (G.neighborSet (f x)).ncard:=by
         have hc: (G.neighborSet (f x)).ncard=(G.neighborFinset (f x)).card:=by
           rw [←Set.ncard_coe_finset (G.neighborFinset (f x)),coe_neighborFinset]
         rw [hc]
         exact card_le_card (fun z hz=> (mem_neighborFinset G (f x) z).mpr (mem_filter.mp hz).2)
       have nm: (k:ℝ)-μ*k/10≤ (G.neighborSet (f x)).ncard:=
         hr.trans (by exact_mod_cast fX)
       have hN:=e3 x
       have cx: ((n/5+T.degree x:ℕ):ℝ)≤ ((G.neighborSet (f x)).ncard:ℝ):=by
         rw [Nat.cast_add];linarith
       have h0:n/5+T.degree x≤ (G.neighborSet (f x)).ncard:=by exact_mod_cast cx
       exact le_trans (min_le_right _ _) (by omega)
   · have fY: (T.map f).neighborSet v= ∅ :=by
       ext z
       simp only [mem_neighborSet,map_adj,Set.mem_empty_iff_false,iff_false,not_exists,not_and]
       intro x _ _ ie _
       exact ec ⟨x,ie⟩
     rw [cr,fY,Set.ncard_empty,Nat.sub_zero]
     exact le_trans (min_le_left _ _) (Nat.sub_le _ _)
 · rw [←er,cr,eb]
   have hu:k-1≤ (G.neighborSet (f aq)).ncard:=by
     have hc: (G.neighborSet (f aq)).ncard=(G.neighborFinset (f aq)).card:=by
       rw [←Set.ncard_coe_finset (G.neighborFinset (f aq)),coe_neighborFinset]
     rw [hc]
     have bB:A.erase u⊆G.neighborFinset (f aq):=by
       intro v hv
       rw [er]
       exact (mem_neighborFinset G u v).mpr (cL v (mem_of_mem_erase hv) (mem_erase.mp hv).1)
     have h1:=card_le_card bB
     rw [card_erase_of_mem fk,hA] at h1
     exact h1
   have hN:=e3 aq
   have nk: (k:ℝ)-1≤ (G.neighborSet (f aq)).ncard:=by
     have h1: ((k-1:ℕ):ℝ)≤ (G.neighborSet (f aq)).ncard:=by exact_mod_cast hu
     rw [Nat.cast_sub (by omega :1≤k),Nat.cast_one] at h1
     exact h1
   have fy:100≤k:=by
     have h1:1≤L^18:=Nat.one_le_pow 18 L (by omega)
     have h2:100≤10^104*L^18:=Nat.le_trans (by norm_num) (Nat.le_mul_of_pos_right (10^104) h1)
     exact le_trans h2 fR
   have jo: (100:ℝ)≤k:=by exact_mod_cast fy
   have cx: ((n/5+T.degree aq:ℕ):ℝ)≤ ((G.neighborSet (f aq)).ncard:ℝ):=by
     rw [Nat.cast_add];linarith
   have h0:n/5+T.degree aq≤ (G.neighborSet (f aq)).ncard:=by exact_mod_cast cx
   omega
end dw
theorem n2:OMA.cQ.H2:=by
 classical
 intro L hL
 refine ⟨10^28*L^4,by positivity, ?_⟩
 rw [Filter.eventually_atTop]
 refine ⟨10^105*L^18,fun n cy r k cL _ cx cR T hT dj G u A W eR hA bz bm el hW bB _=> ?_⟩
 let μ:ℝ:=1/ (10^12* (L:ℝ)^2)
 have aX:μ=1/ (10^12* (L:ℝ)^2):=rfl
 have av:0<μ:=by positivity
 have es:μ<1/100:=by
   have fa: (2:ℝ)≤L:=by exact_mod_cast hL
   rw [aX,div_lt_div_iff₀ (by positivity) (by norm_num)]
   nlinarith
 obtain ⟨e3,_,aY,ef,eb,_,_,_,dH,_⟩:=
   dw.f8 hL cy cL cx cR
 rw [←aX] at dH
 have dT: (20:ℝ)≤μ*k:=by linarith
 let et:=(A.erase u).filter (fun v=> ((A.filter (G.Adj v)).card:ℝ)< (1-μ/10)*k)
 let aq:=et∪ (W∩A)
 have cr:aq⊆A:=union_subset ((filter_subset _ _).trans (erase_subset _ _)) inter_subset_right
 have bK:u∉aq:=by
   intro hu
   rcases mem_union.mp hu with h1 | h2
   · exact (mem_erase.mp (mem_filter.mp h1).1).1 rfl
   · exact bB (mem_inter.mp h2).1
 have ck:W∩A⊆aq:=subset_union_right
 have cq:∀v∈A\aq,((A.filter (G.Adj v)).card:ℝ)≥ (1-μ/10)*k:=by
   intro v hv
   have fb:v∈A:=(Finset.mem_sdiff.mp hv).1
   have er:v∉aq:=(Finset.mem_sdiff.mp hv).2
   by_cases dc:v=u
   · rw [dc]
     have ey:A.erase u⊆A.filter (G.Adj u):=fun w hw=>
       mem_filter.mpr ⟨mem_of_mem_erase hw,bm w (mem_of_mem_erase hw) (mem_erase.mp hw).1⟩
     have h1:k-1≤ (A.filter (G.Adj u)).card:=by
       have h2:=card_le_card ey
       rw [card_erase_of_mem bz,hA] at h2
       exact h2
     have fk: (k:ℝ)-1≤ (A.filter (G.Adj u)).card:=by
       have h2: ((k-1:ℕ):ℝ)≤ (A.filter (G.Adj u)).card:=by exact_mod_cast h1
       rw [Nat.cast_sub (by omega :1≤k),Nat.cast_one] at h2
       exact h2
     linarith
   · by_contra cT
     push Not at cT
     exact er (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨dc,fb⟩,cT⟩))
 have cb: (aq.card:ℝ)≤μ*k/10:=by
   have h1:=dw.lU av aY dT eR (u:=u) hA hW
   have ea: (n:ℝ)≤2*k:=by exact_mod_cast e3
   have eL:40* (n:ℝ)/ (μ*k)+1≤81/μ:=by
     have fj:40* (n:ℝ)/ (μ*k)≤80/μ:=by
       rw [div_le_div_iff₀ (by positivity) av]
       nlinarith
     have fe: (1:ℝ)≤1/μ:=by rw [le_div_iff₀ av];linarith
     linarith [show (80:ℝ)/μ+1/μ=81/μ by ring]
   have dk: (0:ℝ)≤r:=Nat.cast_nonneg _
   have eg: (40* (n:ℝ)/ (μ*k)+1)*r≤ (81/μ)* ((2*k)/ (10^28* (L:ℝ)^4)):=
     mul_le_mul eL (eb.trans (div_le_div_of_nonneg_right ea (by positivity))) dk (by positivity)
   have ec: (81/μ)* ((2*k)/ (10^28* (L:ℝ)^4))≤μ*k/10:=by
     have eu: (81/μ)* ((2*k)/ (10^28* (L:ℝ)^4))=
         (162*10^12* (L:ℝ)^2/ (10^28* (L:ℝ)^4))*k:=by
       dsimp only [μ];field_simp;ring
     have ew:μ*k/10=(1/ (10^13* (L:ℝ)^2))*k:=by
       dsimp only [μ];field_simp
     rw [eu,ew]
     refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have fa: (2:ℝ)≤L:=by exact_mod_cast hL
     have : (1:ℝ)≤ (L:ℝ)^4:=one_le_pow₀ (by linarith)
     nlinarith [show (0:ℝ)≤ (L:ℝ)^2 from sq_nonneg _]
   exact h1.trans (eg.trans ec)
 let ax:Finset (Fin k):=Finset.univ.filter (fun v=>T.degree v=1)
 have :Nonempty (Fin k):=Fin.pos_iff_nonempty.mp aY
 obtain ⟨aA,_,ds⟩:=Finset.exists_max_image Finset.univ
   (fun x:Fin k=> (ax.filter (T.Adj x)).card) Finset.univ_nonempty
 have cK:∀x:Fin k,(ax.filter (T.Adj x)).card≤ (ax.filter (T.Adj aA)).card:=
   fun x=>ds x (mem_univ x)
 by_cases bs:μ*k≤ (((ax.filter (T.Adj aA)).card:ℝ))
 · exact dw.l9 av es aY ef hT aA cK bs
     hA bz bm bB cr bK ck cq cb
 · push Not at bs
   exact dw.la hL aX cy cL cx cR hT dj aA cK bs
     hA bz bm el bB cr bK ck cq cb
end
theorem OMA.solution:type_of%@Erdos743.erdos_743.variants.largest_trees:=
 OMA.cQ.main n1 n2
