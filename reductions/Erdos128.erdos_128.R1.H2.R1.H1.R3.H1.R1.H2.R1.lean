import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1
import Mathlib
/-
# Shortest odd cycles, spectral saturation, and the sparse-half edit radius
For every odd g≥5, arbitrary graphs mapping to C_g have a floor-half spanning at most
n²/(2g²). No balanced-fibre or even-order hypothesis is imposed. The cyclic gap proof
uses an average-product bound on successive independent frames and genuine integer rounding.
The resulting one-sided edit radius around such a graph is (1/50−1/(2g²))n².
H1 asks for a retraction of a triangle-free graph onto any shortest odd cycle accounting
for every negative adjacency eigenvalue, without a bound on the cycle length or inertia.
H2 is the parent exterior case with all spectrally saturated near-models excluded.
This is a genuine necessary condition for a counterexample, not a proof of unrestricted #128.
Bedenknecht–Mota–Reiher–Schacht (J. Graph Theory, arXiv:1609.05712) prove related and
more general Andrásfai-model sparse-set bounds. Duan (Discrete Mathematics 347:113997)
classifies related extremal inertia cases for ordinary girth, not odd girth. No priority claim.
The induced-edge comparison uses the merged @damred #344721 and the @iskamag/@ashnewmanjones
ancestors; the exterior target is from merged @damred #346638.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1
open SimpleGraph Finset
theorem minProduct{n:ℕ}[NeZero n](a b:Fin n→ℝ)(pa:∀i,0≤ a i)(pb:∀i,0≤ b i):
 ∃i,(n:ℝ)^2*a i*b i≤(∑j,a j)*(∑j,b j):=by
 let m:=fun i=>Real.sqrt (a i)*Real.sqrt (b i)
 obtain ⟨i,_,lo⟩:=exists_min_image (univ:Finset (Fin n)) m univ_nonempty
 have h:(n:ℝ)*m i≤∑j,m j:=by simpa using sum_le_sum (s:=univ) (fun j hj=>lo j hj)
 have t:=h.trans (Real.sum_sqrt_mul_sqrt_le univ pa pb)
 have z:0≤(n:ℝ)*m i:=mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
 have k:=pow_le_pow_left₀ z t 2
 dsimp[m]at k
 simp only[mul_pow,Real.sq_sqrt (pa i),Real.sq_sqrt (pb i),Real.sq_sqrt (sum_nonneg fun j _=>pa j),Real.sq_sqrt (sum_nonneg fun j _=>pb j)]at k
 exact ⟨i,by simpa only[mul_assoc] using k⟩
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩


theorem crossEdges {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](T X Y:Finset V)
 (cover:∀u∈T,∀v∈T,G.Adj u v→ (u∈X ∧ v∈Y) ∨ (u∈Y ∧ v∈X)):
 (G.induce (T:Set V)).edgeSet.ncard≤ X.card*Y.card:=by
 have deg(u:V)(hu:u∈T):(T.filter (G.Adj u)).card≤(if u∈X then Y.card else 0)+(if u∈Y then X.card else 0):=by
   let C:=if u∈X then Y else ∅
   let D:=if u∈Y then X else ∅
   have sub:T.filter (G.Adj u)⊆C∪D:=by
    intro v hv;obtain ⟨ht,ed⟩:=mem_filter.mp hv
    rcases cover _ hu _ ht ed with ⟨ux,vy⟩|⟨uy,vx⟩
    · exact mem_union_left _ (by simpa only[C,if_pos ux] using vy)
    · exact mem_union_right _ (by simpa only[D,if_pos uy] using vx)
   have b:=(card_le_card sub).trans (card_union_le C D)
   simpa only[C,D,apply_ite Finset.card,card_empty] using b
 have sumCut(S:Finset V)(z:ℕ):(∑u∈T,if u∈S then z else 0)≤ S.card*z:=by
   calc
    _≤∑u:V,if u∈S then z else 0:=sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
    _=S.card*z:=by rw[sum_ite_mem];simp
 have z:=sum_le_sum deg
 rw[←two_mul_induce_edgeSet_ncard,sum_add_distrib]at z
 have a:=sumCut X Y.card;have b:=sumCut Y X.card;rw[Nat.mul_comm Y.card X.card]at b
 omega
theorem gapHalf {V:Type}[Fintype V][DecidableEq V]{n:ℕ}[NeZero n](J:SimpleGraph (Fin n))
 (nx nb:Fin n≃Fin n)(I:Fin n→ Fin n→ Bool)
 (pair:∀i j,(if I i j then (1:ℕ) else 0)+(if I (nx i) j then 1 else 0)+(if j=nx i then 1 else 0)=1)
 (ind:∀i j k,I i j=true→ I i k=true→¬J.Adj j k)(out:∀i,I i (nx i)=false)
 (attach:∀i j,I i j=true→ J.Adj (nx i) j→ j=nb i)(G:SimpleGraph V)[DecidableRel G.Adj](f:G→g J):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 2*n^2*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 let N:=Fintype.card V
 let B:=fun i:Fin n=>(univ:Finset V).filter fun v=>I i (f v)
 let C:=fun i:Fin n=>(univ:Finset V).filter fun v=>f v=i
 have tot:(∑i,(C i).card)=Fintype.card V:=by
   simpa [C] using sum_card_fiberwise_eq_card_filter (univ:Finset V) (univ:Finset (Fin n)) f
 have three(i:Fin n):(B i).card+(B (nx i)).card+(C (nx i)).card=Fintype.card V:=by
   have hh:=sum_congr (s₁:=univ) rfl (fun v _=>pair i (f v))
   simpa only[sum_add_distrib,sum_boole,Nat.cast_id,sum_const,card_univ,nsmul_eq_mul,mul_one,B,C] using hh
 have fb(t)(v:V)(inb:v∈B t):I t (f v)=true:=(mem_filter.mp inb).2
 have fc(t)(v:V)(inc:v∈C t):f v=t:=(mem_filter.mp inc).2
 have indep(i)(u v:V)(hu:u∈B i)(hv:v∈B i):¬G.Adj u v:=fun ev=>ind i _ _ (fb _ _ hu) (fb _ _ hv) (f.map_rel ev)
 by_cases big:∃i,N/2≤(B i).card
 · obtain ⟨i,hi⟩:=big;obtain ⟨T,st,sz⟩:=exists_subset_card_eq hi
   have b:=crossEdges G T ∅ ∅ (fun u hu v hv e=>(indep i u v (st hu) (st hv) e).elim)
   have zero:(G.induce (T:Set V)).edgeSet.ncard=0:=by simpa using b
   exact ⟨T,sz,by rw[zero,Nat.mul_zero];exact Nat.zero_le _⟩
 have sm(i):(B i).card<N/2:=lt_of_not_ge (fun z=>big ⟨i,z⟩)
 let z:=fun i=>(N:ℝ)/2-(B i).card
 have zpos(i):0≤ z i:=by
  have smi:=sm i;have n0:2*(B i).card≤ N:=by omega
  have r:(2:ℝ)*(B i).card≤ N:=by exact_mod_cast n0
  dsimp[z];linarith
 have eq(i):z i+z (nx i)=((C (nx i)).card:ℝ):=by
   have w:(B i).card+(B (nx i)).card+(C (nx i)).card=N:=three i
   have wr:((B i).card:ℝ)+((B (nx i)).card:ℝ)+((C (nx i)).card:ℝ)=(N:ℝ):=by exact_mod_cast w
   dsimp[z];linarith
 have csum:(∑i,((C i).card:ℝ))=N:=by exact_mod_cast tot
 have sumZ:(∑i,z i)=(N:ℝ)/2:=by
   have w:=sum_congr (s₁:=univ) rfl (fun i _=>eq i)
   rw[sum_add_distrib,nx.sum_comp z,nx.sum_comp (fun j=>((C j).card:ℝ)),csum]at w;linarith
 let b:=fun i=>((C (nb i)).card:ℝ)
 have bpos(i):0≤ b i:=Nat.cast_nonneg _
 obtain ⟨i,cheap⟩:=minProduct z b zpos bpos
 have bsum:(∑j,b j)=N:=(nb.sum_comp (fun j=>((C j).card:ℝ))).trans csum
 rw[sumZ,bsum]at cheap
 let d:=N/2-(B i).card
 have dz:(d:ℝ)≤ z i:=by
   have n0:2*(N/2)≤ N:=by omega
   have r:(2:ℝ)*(N/2:ℕ)≤ N:=by exact_mod_cast n0
   dsimp[d,z];rw[Nat.cast_sub (sm i).le];linarith
 have avail:d≤(C (nx i)).card:=by
   have v:=eq i;have u:=zpos (nx i)
   exact_mod_cast (show (d:ℝ)≤((C (nx i)).card:ℝ) by linarith)
 obtain ⟨D,sb,ns⟩:=exists_subset_card_eq avail
 have Dcol(v)(hd:v∈D):f v=nx i:=fc _ _ (sb hd)
 have same(t:Fin n):¬J.Adj t t:=J.irrefl
 have dis:Disjoint (B i) D:=by
  apply Finset.disjoint_left.mpr;intro u hh dd
  have k:=fb _ _ hh;rw[Dcol _ dd,out]at k;contradiction
 let T:=B i∪D
 have size:T.card=N/2:=by dsimp[T];rw[card_union_of_disjoint dis,ns];have si:=sm i;dsimp[d];omega
 have inp(u v)(hu:u∈B i)(hv:v∈D)(ed:G.Adj u v):u∈C (nb i):=by
   apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
   apply attach i (f u) (fb _ _ hu)
   have m:=f.map_rel ed.symm;simpa only[Dcol v hv] using m
 have bound:=crossEdges G T D (C (nb i)) (by
   intro u hu v hv ed
   rcases mem_union.mp hu with ub|ud <;> rcases mem_union.mp hv with vb|vd
   · exact (indep i u v ub vb ed).elim
   · exact Or.inr ⟨inp u v ub vd ed,vd⟩
   · exact Or.inl ⟨ud,inp v u vb ud ed.symm⟩
   · have cc:=f.map_rel ed;rw[Dcol _ ud,Dcol _ vd]at cc;exact (same _ cc).elim)
 rw[ns]at bound
 have r:((G.induce (T:Set V)).edgeSet.ncard:ℝ)≤(d:ℝ)*b i:=by dsimp only[b];exact_mod_cast bound
 have p:=mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_right dz (bpos i))) (sq_nonneg (n:ℝ))
 refine ⟨T,size,?_⟩
 exact_mod_cast (show (2:ℝ)*(n:ℝ)^2*((G.induce (T:Set V)).edgeSet.ncard:ℝ)≤(N:ℝ)^2 by nlinarith only[p,cheap])
theorem allOddHalf {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](r:ℕ)(hr:1≤ r)
 (f:G →g cycleGraph (2*r+1)):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 2*(2*r+1)^2*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 let Step(n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
 let CycleAdj(n i j:ℕ):Prop:=Step n i j ∨ Step n j i
 let S{n:ℕ}(hn:0<n)(i:Fin n):Fin n:=if h:i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩
 let P{n:ℕ}(hn:0<n)(i:Fin n):Fin n:=if h:i.val=0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by have :=i.isLt;omega⟩
 have sv{n:ℕ}(hn:0<n)(i:Fin n):(S hn i).val=if i.val+1<n then i.val+1 else 0:=by
  unfold S;split <;> simp_all
 have pv{n:ℕ}(hn:0<n)(i:Fin n):(P hn i).val=if i.val=0 then n-1 else i.val-1:=by
  unfold P;split <;> simp_all
 let turn{n:ℕ}(hn:0<n):Fin n≃Fin n:=⟨S hn,P hn,by
  intro i;apply Fin.ext;simp only[pv,sv]
  by_cases h:i.val+1<n
  · simp[h]
  · have eq:i.val+1=n:=by have :=i.isLt;omega
    simp[←eq],by
  intro i;apply Fin.ext;simp only[sv,pv]
  by_cases h:i.val=0
  · simp[h];omega
  · have sm:i.val-1+1<n:=by have :=i.isLt;omega
    simp[h,sm];omega⟩
 let dist(n i j:ℕ):ℕ:=if i≤ j then j-i else n+j-i
 let alt(n i j:ℕ):Bool:=decide (0<dist n i j ∧ dist n i j%2=0)
 have pairNat{m i j t:ℕ}(hi:i<2*m+1)(hj:j<2*m+1)(ht:t=(if i+1<2*m+1 then i+1 else 0)):
  (if alt (2*m+1) i j then (1:ℕ) else 0)+(if alt (2*m+1) t j then 1 else 0)+(if j=t then 1 else 0)=1:=by
  subst t;unfold alt dist;simp only[decide_eq_true_eq];split_ifs at * <;> omega
 have nonedge{m i j k:ℕ}(hi:i<2*m+1)(_hj:j<2*m+1)(_hk:k<2*m+1)
  (a:alt (2*m+1) i j=true)(b:alt (2*m+1) i k=true):¬CycleAdj (2*m+1) j k:=by
  have aa:0<dist (2*m+1) i j ∧ (dist (2*m+1) i j)%2=0:=of_decide_eq_true a
  have bb:0<dist (2*m+1) i k ∧ (dist (2*m+1) i k)%2=0:=of_decide_eq_true b
  clear a b;unfold dist at aa bb;intro hc;unfold CycleAdj Step at hc;split_ifs at * <;> omega
 have outside{m i:ℕ}(_hm:1≤ m)(hi:i<2*m+1):alt (2*m+1) i (if i+1<2*m+1 then i+1 else 0)=false:=by
  unfold alt dist;split_ifs <;> simp_all;omega
 have follows{m i j t:ℕ}(_hm:1≤ m)(hi:i<2*m+1)(hj:j<2*m+1)(ht:t=if i+1<2*m+1 then i+1 else 0)
  (a:alt (2*m+1) i j=true)(e:CycleAdj (2*m+1) t j):j=if t+1<2*m+1 then t+1 else 0:=by
  have ne:j≠i:=by rintro rfl;simp[alt,dist]at a
  have tt:t<2*m+1:=by rw[ht];split_ifs <;> omega
  rcases e with e|e
  · rcases e with f|⟨f,z⟩ <;> split_ifs <;> omega
  · exfalso;apply ne
    rcases e with f|⟨f,z⟩
    · rw[ht]at f;split_ifs at f;omega
    · rw[ht]at z;split_ifs at z;omega
 have stdlabels{n:ℕ}(hn:2≤ n)(i j:Fin n):CycleAdj n i.val j.val ↔ (cycleGraph n).Adj i j:=by
  rw[cycleGraph_adj'];unfold CycleAdj Step;have hi:=i.isLt;have hj:=j.isLt
  by_cases a:i≤ j
  · rw[Fin.sub_val_of_le a]
    by_cases b:j≤ i
    · rw[Fin.sub_val_of_le b];change i.val≤ j.val at a;change j.val≤ i.val at b;omega
    · rw[Fin.coe_sub_iff_lt.mpr (lt_of_not_ge b)];change i.val≤ j.val at a;change ¬j.val≤ i.val at b;omega
  · have b:j≤ i:=le_of_not_ge a
    rw[Fin.sub_val_of_le b,Fin.coe_sub_iff_lt.mpr (lt_of_not_ge a)]
    change ¬i.val≤ j.val at a;omega
 let nx:Fin (2*r+1)≃Fin (2*r+1):=turn (by omega)
 let nb:=nx.trans nx
 let I(i j:Fin (2*r+1)):=alt (2*r+1) i.val j.val
 apply gapHalf (cycleGraph (2*r+1)) nx nb I _ _ _ _ G f
 · intro i j
   change (if alt _ i.val j.val then (1:ℕ) else 0)+(if alt _ (S _ i).val j.val then 1 else 0)+(if j=S _ i then 1 else 0)=1
   simpa only[Fin.ext_iff] using pairNat i.isLt j.isLt (sv (by omega) i)
 · intro i j k a b edge
   exact nonedge i.isLt j.isLt k.isLt a b ((stdlabels (by omega) j k).mpr edge)
 · intro i;change alt _ i.val (S _ i).val=false;rw[sv];exact outside hr i.isLt
 · intro i j a edge;apply Fin.ext
   change j.val=(S _ (S _ i)).val
   rw[sv];exact follows hr i.isLt j.isLt (sv _ i) a ((stdlabels (by omega) (nx i) j).mpr edge)
def H1 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj](m:ℕ),2≤ m → H.CliqueFree 3 →
 ∀e:SimpleGraph.cycleGraph (2*m+1) ↪g H,(∀v:V,∀w:H.Walk v v,Odd w.length → 2*m+1≤ w.length) →
 {i|(H.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ≤
 {i|((SimpleGraph.cycleGraph (2*m+1)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard →
 ∃f:H →g SimpleGraph.cycleGraph (2*m+1),∀i,f (e i)=i

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃(m:ℕ)(H:SimpleGraph V)(d:DecidableRel H.Adj),2≤ m ∧ H.CliqueFree 3 ∧ Nonempty (SimpleGraph.cycleGraph (2*m+1) ↪g H) ∧
 (∀v:V,∀w:H.Walk v v,Odd w.length → 2*m+1≤ w.length) ∧
 {i|(@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i<0}.ncard ≤ {i|((SimpleGraph.cycleGraph (2*m+1)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∧
 50*(2*(2*m+1)^2)*(G.edgeSet\H.edgeSet).ncard+50*(Fintype.card V)^2 ≤ (2*(2*m+1)^2)*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2
theorem priceBound{D N x y b:ℕ}(pd:0<D)(xy:x≤ y+b)(bd:D*y≤ N)(cost:50*D*b+50*N≤ D*N):50*x≤ N:=by
 apply Nat.le_of_mul_le_mul_left (c:=D) _ pd
 calc
  D*(50*x)=50*D*x:=by ring
  _≤(50*D)*(y+b):=Nat.mul_le_mul_left _ xy
  _=50*(D*y)+(50*D)*b:=by ring
  _≤50*N+(50*D)*b:=Nat.add_le_add_right (Nat.mul_le_mul_left 50 bd) _
  _≤ D*N:=by simpa only[Nat.add_comm] using cost

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.H2 :=by
 intro classify hard V _ G tri lo hi localCost pentFar density oldFar
 classical
 by_contra absent
 apply absent;apply hard V G tri lo hi localCost pentFar density oldFar
 rintro ⟨m,H,dec,hm,ht,⟨emb⟩,minimal,cap,cost⟩
 letI : DecidableRel H.Adj:=dec
 obtain ⟨f,_⟩:=classify V H m hm ht emb minimal cap
 obtain ⟨T,sz,bd⟩:=allOddHalf H m (by omega) f
 have add:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.induced_diff G H T
 have count:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.both_le (G\H) T
 rw[SimpleGraph.edgeSet_sdiff]at count
 have diff:(G.induce (T:Set V)).edgeSet.ncard≤(H.induce (T:Set V)).edgeSet.ncard+(G.edgeSet\H.edgeSet).ncard:=by omega
 let D:=2*(2*m+1)^2
 have hd:0<D:=by dsimp only[D];positivity
 have small:D*(H.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=bd
 have price:50*D*(G.edgeSet\H.edgeSet).ncard+50*(Fintype.card V)^2≤ D*(Fintype.card V)^2:=cost
 exact absent ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,priceBound hd diff small price⟩
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1
