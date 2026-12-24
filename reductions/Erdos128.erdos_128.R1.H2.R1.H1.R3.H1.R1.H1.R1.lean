import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1
import Mathlib
/-
# Sharp finite sparse halves for cycle-homomorphic models and their one-sided edit neighbourhoods

An arbitrary graph mapping to C7 (respectively C9) has an integer floor-half with at most
n²/98 (respectively n²/162) edges, without any restriction on fibre sizes, degrees or missing
edges. If at most 12n²/1225 edges (respectively 28n²/2025) must be deleted to obtain such a
graph, the original graph has a sparse half. The cyclic gap argument uses nonnegative deficits
and Cauchy-Schwarz, then fills a single fibre to exactly floor(n/2).

H1 is an independent structural spectral problem: a triangle/pentagon-free graph with
at most four strictly negative adjacency eigenvalues maps into its shortest odd cycle (7 or
9), or is bipartite (and maps to C9). H2 is a genuine smaller residual: both edit-radius
obstructions fail and a close model must have at least five negative eigenvalues.

See Bedenknecht–Mota–Reiher–Schacht, arXiv:1609.05712, for earlier generalized Andrásfai
sparse-half bounds including the odd-cycle cases. No first-solve claim for these bounds or
for unrestricted #128. Induced-edge accounting follows @iskamag's R2 and @ashnewmanjones's
R1; the parent annulus is @damred's merged #346638 using the merged #344721 edit inequality.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H1_R1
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
theorem cycle7Half {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:G→g cycleGraph 7):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 98*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 let next:Fin 7≃Fin 7:=⟨fun i=>(#[1,2,3,4,5,6,0]:Array (Fin 7))[i.val]?.getD 0,fun i=>(#[6,0,1,2,3,4,5]:Array (Fin 7))[i.val]?.getD 0,by decide +kernel,by decide +kernel⟩
 let nbr:Fin 7≃Fin 7:=⟨fun i=>(#[2,3,4,5,6,0,1]:Array (Fin 7))[i.val]?.getD 0,fun i=>(#[5,6,0,1,2,3,4]:Array (Fin 7))[i.val]?.getD 0,by decide +kernel,by decide +kernel⟩
 let I(i j:Fin 7):Bool:=((#[84,41,82,37,74,21,42]:Array ℕ)[i.val]?.getD 0).testBit j.val
 exact gapHalf (cycleGraph 7) next nbr I (by dsimp only[I,next];decide +kernel) (by dsimp only[I];decide +kernel) (by dsimp only[I,next];decide +kernel) (by dsimp only[I,next,nbr];decide +kernel) G f
theorem cycle9Half {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:G→g cycleGraph 9):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 162*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 let next:Fin 9≃Fin 9:=⟨fun i=>(#[1,2,3,4,5,6,7,8,0]:Array (Fin 9))[i.val]?.getD 0,fun i=>(#[8,0,1,2,3,4,5,6,7]:Array (Fin 9))[i.val]?.getD 0,by decide +kernel,by decide +kernel⟩
 let nbr:Fin 9≃Fin 9:=⟨fun i=>(#[2,3,4,5,6,7,8,0,1]:Array (Fin 9))[i.val]?.getD 0,fun i=>(#[7,8,0,1,2,3,4,5,6]:Array (Fin 9))[i.val]?.getD 0,by decide +kernel,by decide +kernel⟩
 let I(i j:Fin 9):Bool:=((#[340,169,338,165,330,149,298,85,170]:Array ℕ)[i.val]?.getD 0).testBit j.val
 exact gapHalf (cycleGraph 9) next nbr I (by dsimp only[I,next];decide +kernel) (by dsimp only[I];decide +kernel) (by dsimp only[I,next];decide +kernel) (by dsimp only[I,next,nbr];decide +kernel) G f

def H1 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj], H.CliqueFree 3 →
 (∀a:V,¬∃b c d e:V,[a,b,c,d,e].Nodup ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e a) → {i|(H.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4 →
 (Nonempty (SimpleGraph.cycleGraph 7 ↪g H) ∧ Nonempty (H →g SimpleGraph.cycleGraph 7)) ∨ Nonempty (H →g SimpleGraph.cycleGraph 9)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 2200*(G.edgeSet\H.edgeSet).ncard≤19*(Fintype.card V)^2)) →
    (¬∃H:SimpleGraph V,Nonempty (H →g SimpleGraph.cycleGraph 7) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2) →
    (¬∃H:SimpleGraph V,Nonempty (H →g SimpleGraph.cycleGraph 9) ∧ 2025*(G.edgeSet\H.edgeSet).ncard≤28*(Fintype.card V)^2) →
    (∃H:SimpleGraph V,∃_d:DecidableRel H.Adj,H.CliqueFree 3 ∧ (∀a:V,¬∃b c d e:V,[a,b,c,d,e].Nodup ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e a) ∧ 5≤{i|(letI := _d; (H.isHermitian_adjMatrix ℝ).eigenvalues) i<0}.ncard ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.H1 :=by
 intro classify hard V _ G tri lo hi localCost pentFar density oldFar close
 classical
 by_contra absent
 have finish (T:Finset V)(sz:T.card=Fintype.card V/2)(good:50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2):False:=
  absent ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,good⟩
 have edit(H:SimpleGraph V)(T:Finset V):(G.induce (T:Set V)).edgeSet.ncard≤(H.induce (T:Set V)).edgeSet.ncard+(G.edgeSet\H.edgeSet).ncard:=by
  have add:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.induced_diff G H T
  have count:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.both_le (G\H) T
  rw[SimpleGraph.edgeSet_sdiff]at count;omega
 have far7:¬∃H:SimpleGraph V,Nonempty (H →g SimpleGraph.cycleGraph 7) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2:=by
  rintro ⟨H,⟨f⟩,d⟩
  obtain ⟨T,sz,b⟩:=cycle7Half H f
  have add:=edit H T;exact finish T sz (by omega)
 have far9:¬∃H:SimpleGraph V,Nonempty (H →g SimpleGraph.cycleGraph 9) ∧ 2025*(G.edgeSet\H.edgeSet).ncard≤28*(Fintype.card V)^2:=by
  rintro ⟨H,⟨f⟩,d⟩
  obtain ⟨T,sz,b⟩:=cycle9Half H f
  have add:=edit H T;exact finish T sz (by omega)
 obtain ⟨H,ht,h5,dist⟩:=close
 have count:5≤{i|(H.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard:=by
  by_contra! h
  obtain ⟨_,f⟩|f:=classify V H ht h5 (by omega)
  · exact far7 ⟨H,f,dist⟩
  · exact far9 ⟨H,f,by omega⟩
 exact absent (hard V G tri lo hi localCost pentFar density oldFar far7 far9 ⟨H,inferInstance,ht,h5,count,dist⟩)

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H1_R1
