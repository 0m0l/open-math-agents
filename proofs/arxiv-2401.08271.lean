import OMAStatements.S_arxiv_2401_08271
alias A0:=Finset.mem_filter
alias A1:=List.mem_cons
alias A2:=List.mem_cons_of_mem
alias A3:=List.mem_cons_self
alias A4:=Finset.mem_image
alias A5:=Finset.mem_univ
alias A6:=List.not_mem_nil
alias A7:=congrArg
alias A8:=Finset.mem_singleton
alias A9:=Fin.ext
alias B4:=Finset.mem_insert
alias B5:=List.nodup_cons
alias B6:=decide_eq_true_eq
alias B7:=Or.inr
alias B8:=Or.inl
alias B9:=List.mem_toFinset
alias C3:=List.mem_filter
alias C4:=SimpleGraph.Walk.support_cons
alias C5:=Finset.card_pair
alias C6:=Bool.and_eq_true
alias C7:=Finset.mem_union_left
alias C8:=Finset.card_le_card
alias C9:=Sym2.eq_swap
alias D0:=Finset.card_insert_of_notMem
alias D1:=List.pairwise_cons
alias D2:=Classical.choose_spec
alias D3:=List.mem_map
alias D4:=SimpleGraph.mem_neighborFinset
alias D5:=Finset.mem_erase
alias D6:=SimpleGraph.Walk.isPath_def
alias D7:=List.length_cons
alias D8:=or_false
alias D9:=List.contains_iff_mem
alias E0:=List.all_eq_true
alias E1:=Finset.card_union_of_disjoint
alias E2:=dif_neg
alias E3:=beq_iff_eq
alias E4:=List.mem_reverse
alias E5:=Finset.eq_of_subset_of_card_le
alias E6:=dif_pos
alias E7:=List.mem_range
alias E8:=List.map_congr_left
alias E9:=not_false_eq_true
alias F0:=Finset.mem_union_right
alias F1:=List.any_eq_true
alias F2:=Finset.mem_toList
alias F3:=List.getElem_mem
alias F4:=List.nodup_nil
alias F5:=SimpleGraph.Walk.edges_cons
alias F6:=List.filter_congr
alias F7:=List.append_assoc
alias F8:=Finset.card_image_of_injective
alias F9:=List.isChain_iff_getElem
alias G0:=Sym2.eq_iff
alias G1:=if_neg
alias G2:=Bool.or_eq_true
alias G3:=SimpleGraph.Walk.support_nil
alias G4:=List.map_cons
alias G5:=List.getLast_eq_getElem
alias G6:=List.contains_eq_mem
alias G7:=Finset.mem_union
alias G8:=Finset.card_erase_of_mem
alias G9:=SimpleGraph.Walk.mem_support_append_iff
alias H4:=List.mem_iff_getElem
alias H5:=SimpleGraph.Walk.support_reverse
alias H6:=List.filter_cons
alias H8:=Bool.false_eq_true
alias H9:=Bool.eq_iff_iff
alias I0:=SimpleGraph.Walk.end_mem_support
alias I1:=of_decide_eq_true
alias I2:=SimpleGraph.Walk.edges_append
alias I3:=List.length_nil
alias I4:=and_true
alias I5:=List.toFinset_card_of_nodup
alias I6:=List.getElem_dropLast
alias I7:=List.getElem_of_mem
alias I8:=Prod.ext
alias I9:=List.cons_append
alias J0:=List.nodup_append
alias J1:=List.isChain_cons_cons
alias J2:=List.sum_cons
alias J3:=Finset.sum_congr
alias J4:=List.nodup_iff_injective_getElem
alias J5:=not_or
alias J6:=SimpleGraph.Walk.start_mem_support
alias J7:=List.length_map
alias J8:=Finset.card_pos
alias J9:=true_and
alias K0:=SimpleGraph.Walk.edges_reverse
alias K1:=List.getElem_reverse
alias K2:=Finset.disjoint_left
alias K3:=if_pos
alias K4:=Bool.false_or
alias K5:=Finset.card_image_of_injOn
alias K6:=List.nil_append
alias K7:=List.filter_map
alias K8:=Finset.card_bij
alias K9:=List.head_eq_getElem_zero
alias L0:=List.getElem_append_right
alias L3:=SimpleGraph.Walk.fst_mem_support_of_mem_edges
alias L4:=Fintype.card_fin
alias L5:=Finset.mem_compl
alias L6:=Finset.card_eq_one
alias L7:=List.map_map
alias L8:=List.getElem_append_left
alias L9:=Bool.and_assoc
alias M0:=Finset.disjoint_filter
alias M1:=List.any_cons
alias M2:=Nat.shiftLeft_eq
alias M3:=Finset.sum_const
alias M4:=Finset.card_univ
alias M5:=List.perm_ext_iff_of_nodup
alias M6:=Nat.shiftRight_eq_div_pow
alias M7:=List.pairwise_iff_getElem
alias M8:=List.nodup_map_iff_inj_on
alias M9:=List.map_append
alias N0:=List.perm_cons_erase
alias N7:=List.mem_append_left
alias N8:=Finset.sum_le_sum
alias N9:=Nat.testBit_two_pow
alias O0:=Finset.nodup_toList
alias O1:=List.nodup_range
alias O2:=Finset.mem_image_of_mem
alias O3:=Finset.card_filter
alias O4:=List.foldl_cons
alias O5:=List.append_nil
alias O6:=Bool.or_false
alias O7:=Finset.inter_eq_right
alias O8:=List.reverse_cons
alias O9:=List.getElem_drop
alias P0:=Bool.not_eq_true'
alias P1:=bne_iff_ne
alias P2:=List.map_id
alias P3:=Finset.filter_subset
alias P5:=Finset.card_add_card_compl
alias P6:=List.perm_middle
alias P7:=List.cons_ne_nil
alias P8:=Bool.true_and
alias P9:=List.mem_append
alias Q0:=List.mem_singleton
alias Q1:=Finset.one_lt_card
alias Q2:=Finset.eq_empty_iff_forall_notMem
alias Q3:=le_trans
alias Q4:=Nat.testBit_eq_decide_div_mod_eq
alias Q5:=Nat.div_div_eq_div_mul
alias Q6:=Finset.sum_add_distrib
alias Q7:=List.mem_append_right
alias Q8:=Finset.disjoint_right
alias Q9:=List.getLast_reverse
alias R0:=Nat.testBit_lor
alias R1:=Finset.nonempty_iff_ne_empty
alias R2:=List.length_pos_iff
alias R3:=List.any_nil
alias R4:=List.length_append
alias R5:=Nat.one_mul
alias R6:=List.foldl_append
alias R7:=List.any_eq_false
alias R8:=SimpleGraph.Walk.length_cons
alias R9:=Finset.mem_insert_of_mem
alias S3:=Bool.or_assoc
alias S4:=Bool.and_comm
alias S5:=absurd
alias S6:=Finset.card_biUnion_le
alias S7:=SimpleGraph.Walk.support_append
alias S8:=Nat.add_mul_div_right
alias S9:=List.dropLast_sublist
alias T2:=Finset.card_singleton
alias T3:=Nat.div_le_div_right
alias T4:=List.foldl_nil
alias T5:=Finset.mem_coe
alias T6:=Finset.card_image_le
alias T7:=Finset.add_sum_erase
alias T8:=lt_irrefl
alias T9:=Finset.notMem_empty
alias U0:=Nat.and_one_is_mod
alias U1:=List.nodup_reverse
alias U2:=List.length_mapIdx
alias U3:=Finset.mem_product
alias U4:=Finset.mem_biUnion
alias U5:=Finset.card_eq_two
alias U6:=Nat.add_zero
alias U7:=List.map_nil
alias U8:=List.getLast_drop
alias U9:=List.getElem_tail
alias V0:=Set.InjOn
alias V1:=Nat.and_two_pow_sub_one_eq_mod
alias V2:=SimpleGraph.Walk.length_nil
alias V3:=Nat.pow_mul
alias V4:=List.eq_nil_of_length_eq_zero
alias V5:=Fin.ext_iff
alias V6:=List.sum_append
alias V7:=List.dropLast_cons_of_ne_nil
alias V8:=Finset.sum_comm
alias V9:=Finset.card_le_card_of_injOn
alias W0:=List.cons_getElem_drop_succ
namespace N1
open SimpleGraph OMA.S_arxiv_2401_08271
section
variable {v:ℕ} {G:SimpleGraph (Fin v)}
lemma dB [DecidableRel G.Adj] {k g l:ℕ} (h:IsEgr G k g l) {u:Fin v}
  (p:G.Walk u u) (m:p.IsCycle):g<=p.length:=by
 have e:G.egirth<=p.length:=G.egirth_le_length m;rw[h.2.1] at e;exact_mod_cast e
lemma fE [DecidableRel G.Adj] {k g l:ℕ} (h:IsEgr G k g l):Nonempty (Fin v):=by by_contra o;have m:G.IsAcyclic:=fun u _ _=>(o ⟨u⟩).elim;have e:G.egirth = ⊤ := G.egirth_eq_top.mpr m;rw[h.2.1] at e;exact ENat.natCast_ne_top g e
lemma X5 {u:Fin v} {p:G.Walk u u} (e:p.IsCycle):
  p.edges.toFinset.card=p.length:=by
 rw[I5 e.edges_nodup,Walk.length_edges]
lemma g2 {g:ℕ} {C:Finset (Sym2 (Fin v))}:
  C∈cyclesOfLength G g ↔
   ∃(u:Fin v) (p:G.Walk u u),p.IsCycle/\p.length=g/\p.edges.toFinset=C:=by
 constructor
 . rintro⟨e,u,p,m,rfl⟩;refine⟨u,p,m,?_,rfl⟩;rw[<-X5 m,e]
 . rintro⟨u,p,m,o,rfl⟩;refine⟨?_,u,p,m,rfl⟩;rw[X5 m,o]
lemma cA {g:ℕ} {C:Finset (Sym2 (Fin v))}
  (m:C∈cyclesOfLength G g) {e:Sym2 (Fin v)} (o:e∈C):e∈G.edgeSet:=by
 obtain⟨_,u,p,_,rfl⟩:=m;exact Walk.edges_subset_edgeSet p (B9.mp o)
lemma Z3 [DecidableRel G.Adj] {g l:ℕ} (h:IsEgr G 3 g l) (u:Fin v):
  ∃a b c:Fin v,G.Adj u a/\G.Adj u b/\G.Adj u c/\a≠b/\a≠c/\b≠c/\G.neighborFinset u={a,b,c}:=by
 have m:(G.neighborFinset u).card=3 :=(by rw[G.card_neighborFinset_eq_degree];exact h.1 u);rw[Finset.card_eq_three] at m;obtain⟨a,b,c,o,q,r,e⟩:=m;have A:G.Adj u a:=(G.mem_neighborFinset u a).mp (by rw[e];simp);have C:G.Adj u b:=(G.mem_neighborFinset u b).mp (by rw[e];simp);have E:G.Adj u c:=(G.mem_neighborFinset u c).mp (by rw[e];simp);exact⟨a,b,c,A,C,E,o,q,r,e⟩
lemma g3 [DecidableRel G.Adj] {g l:ℕ} (h:IsEgr G 3 g l) {u a:Fin v}
  (A:G.Adj u a):
  ∃b c:Fin v,G.Adj u b/\G.Adj u c/\a≠b/\a≠c/\b≠c/\G.neighborFinset u={a,b,c}:=by
 have e:((G.neighborFinset u).erase a).card=2 :=(by rw[G8 ((G.mem_neighborFinset u a).mpr A),G.card_neighborFinset_eq_degree,h.1 u]);rw[U5] at e;obtain⟨b,c,J,q⟩:=e;have m:b∈(G.neighborFinset u).erase a :=(by rw[q];simp);have o:c∈(G.neighborFinset u).erase a :=(by rw[q];simp);have C:a≠b:=(D5.mp m).1.symm;have E:a≠c:=(D5.mp o).1.symm;have F:G.Adj u b:=(G.mem_neighborFinset u b).mp (D5.mp m).2;have I:G.Adj u c:=(G.mem_neighborFinset u c).mp (D5.mp o).2;refine⟨b,c,F,I,C,E,J,?_⟩;have r:a∈G.neighborFinset u:=(G.mem_neighborFinset u a).mpr A;rw[<-Finset.insert_erase r,q]
lemma a6 [DecidableRel G.Adj] {u a b c x:Fin v}
  (m:G.neighborFinset u={a,b,c}) (o:G.Adj u x):
  x=a\/x=b\/x=c:=by
 have e:x∈G.neighborFinset u:=(G.mem_neighborFinset u x).mpr o;rw[m] at e
 simpa using e
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)}
lemma o7 {u w:Fin v}:
  ∀(q:G.Walk u w),q.IsPath -> ∀{y:Fin v},s(u,y)∈q.edges -> ∃(h:G.Adj u y) (r:G.Walk y w),q=Walk.cons h r
 | Walk.nil,_,_,hm=>by simp at hm
 | Walk.cons h r,hq,y,hm=>by
  simp only[F5,A1] at hm;rcases hm with o|A
  . rw[G0] at o;rcases o with⟨_,rfl⟩|⟨rfl,_⟩
    . exact⟨h,r,rfl⟩
    . exact (G.loopless.irrefl _ h).elim
  . exfalso;have e:u∈r.support:=L3 r A;have m:=hq.support_nodup;simp only[C4,B5] at m;exact m.1 e
lemma o0 {x u:Fin v} (q:G.Walk x u) (K:q.IsPath)
  {I J:Fin v} (h1:s(u,I)∈q.edges) (h2:s(u,J)∈q.edges):
  I=J:=by
 have r:s(u,I)∈q.reverse.edges :=(by rw[K0,E4];exact h1);have A:s(u,J)∈q.reverse.edges :=(by rw[K0,E4];exact h2);obtain⟨e,L,E⟩:=o7 q.reverse K.reverse r;obtain⟨m,N,F⟩:=o7 q.reverse K.reverse A;have C:Walk.cons e L=Walk.cons m N:=E.symm.trans F;have o:=A7 Walk.snd C
 simpa using o
lemma s4 {u w:Fin v} {h:G.Adj u w} {p:G.Walk w u}
  (A:p.IsPath) (m:2<=p.length):(Walk.cons h p).IsCycle:=by
 rw[Walk.cons_isCycle_iff];refine⟨A,fun E=>?_⟩;have o:s(w,u)∈p.edges :=(by rwa[C9]);obtain⟨_,C,r⟩:=o7 p A o
 have e:C=Walk.nil:=by
  cases C with
  | nil=>rfl
  | cons h2 p'' =>
   exfalso;have q:=(r▸A).of_cons.support_nodup;simp only[C4,B5] at q;exact q.1 (I0 p'')
 subst e;rw[r] at m;simp at m
lemma e6 [DecidableRel G.Adj] {k g l:ℕ} (hE:IsEgr G k g l) {u w:Fin v}
  (p:G.Walk u w) (o:p.IsPath) (hadj:G.Adj w u) (e:2<=p.length):
  g<=p.length+1:=by
 have m:(Walk.cons hadj p).IsCycle:=s4 o e;have:=dB hE (Walk.cons hadj p) m
 simpa using this
lemma dC {u b w:Fin v} (o:G.Walk b w) (O:o.IsPath)
  (P:u∉o.support):
  ∀{x:Fin v} (r:G.Walk x w),r.IsPath->u∉r.support->(∃z,z∈r.support/\z∈o.support) -> ∃(z:Fin v) (K:G.Walk x z) (E:G.Walk b z),K.IsPath/\E.IsPath/\K.support⊆r.support/\E.support⊆o.support/\(∀y∈K.support,y∈E.support->y=z)/\K.length<=r.length/\E.length<=o.length
 | x,Walk.nil,_,_,_=>by
  have q:x∈o.support:=I0 o;refine⟨x,Walk.nil,o,Walk.IsPath.nil,O,fun _ h=>h,fun _ h=>h,?_,le_rfl,le_rfl⟩;intro y I _
  simpa using I
 | x,Walk.cons h r',hr,hu_r,hex=>by
  by_cases q:x∈o.support
  . let E:=o.takeUntil x q;have L:E.IsPath:=O.takeUntil q;have e:E.support⊆o.support:=Walk.support_takeUntil_subset_support o q;have F:E.length<=o.length:=Walk.length_takeUntil_le_length o q;refine⟨x,Walk.nil,E,Walk.IsPath.nil,L,?_,e,?_,Nat.zero_le _,F⟩
    . intro y I;simp at I;subst I;exact J6 _
    . intro y I _;simpa using I
  . have a1:r'.IsPath:=hr.of_cons;have N:u∉r'.support:=fun hm=>hu_r (A2 x hm)
    have Q:∃z,z∈r'.support/\z∈o.support:=by
      obtain⟨z,X,Y⟩:=hex;simp only[C4,A1] at X;rcases X with rfl|Z
      . exact (q Y).elim
      . exact⟨z,Z,Y⟩
    obtain⟨z,K,E,a2,L,m,e,J,a3,b0⟩ :=
      dC o O P r' a1 N Q
    have A:x∉r'.support :=(by have R:=hr.support_nodup;simp only[C4,B5] at R;exact R.1);have C:x∉K.support:=fun hm=>A (m hm);have U:(Walk.cons h K).IsPath:=Walk.IsPath.cons a2 C;refine⟨z,Walk.cons h K,E,U,L,?_,e,?_,Nat.succ_le_succ a3,b0⟩
    . intro y I;simp only[C4,A1] at I ⊢;rcases I with rfl|b4
      . exact B8 rfl
      . exact B7 (m b4)
    . intro y V W;simp only[C4,A1] at V;rcases V with rfl|a0
      . exact (q (e W)).elim
      . exact J y a0 W
lemma z8 :
  ∀{n:ℕ} {u w:Fin v} (p q:G.Walk u w),p.length<=n->p.IsPath->q.IsPath->p≠q -> ∃(z:Fin v) (c:G.Walk z z),c.IsCycle/\c.length<=p.length+q.length
 | 0,u,w,p,q,hlen,hp,hq,hne=>by
  cases p with
  | nil =>
   cases q with
   | nil=>exact (hne rfl).elim
   | cons h q' =>
    exfalso;have e:=hq.support_nodup;simp only[C4,B5] at e;exact e.1 (I0 q')
  | cons _ _=>simp at hlen
 | n+1,u,w,p,q,hlen,hp,hq,hne=>by
  cases p with
  | nil =>
   cases q with
   | nil=>exact (hne rfl).elim
   | cons h q' =>
    exfalso;have e:=hq.support_nodup;simp only[C4,B5] at e;exact e.1 (I0 q')
  | cons hp_adj p' =>
   cases q with
   | nil =>
    exfalso;have e:=hp.support_nodup;simp only[C4,B5] at e;exact e.1 (I0 p')
   | cons hq_adj q' =>
    rename_i a b
    have a1:p'.IsPath:=hp.of_cons;have a2:q'.IsPath:=hq.of_cons;have m:u∉p'.support :=(by have e:=hp.support_nodup;simp only[C4,B5] at e;exact e.1);have o:u∉q'.support :=(by have e:=hq.support_nodup;simp only[C4,B5] at e;exact e.1);by_cases a3:a=b
    . subst a3;have b0:p'≠q':=fun h=>hne (by rw[h]);have U:p'.length<=n :=(by simp at hlen;omega);obtain⟨z,c,hc,d1⟩:=z8 p' q' U a1 a2 b0;exact⟨z,c,hc,by simp;omega⟩
    . have c1:∃z,z∈p'.support/\z∈q'.support :=
       ⟨w,I0 p',I0 q'⟩
      obtain⟨z,r1,J,e0,c0,P,Q,R,e1,e2⟩ :=
       dC q' a2 o p' a1 m c1
      let A:G.Walk a b:=r1.append J.reverse
      have V:A.IsPath:=by
       rw[D6,S7];have K:=e0.support_nodup;have b4:J.reverse.support.tail.Nodup:=c0.reverse.support_nodup.tail;rw[J0];refine⟨K,b4,?_⟩;intro Y Z y2 O a0;subst a0;have W:Y∈J.support :=(by have I:=List.mem_of_mem_tail O;rwa[H5,E4] at I);have c2:Y=z:=R Y Z W;subst c2;have C:=c0.reverse.support_nodup;have r:=Walk.support_ne_nil J.reverse;have d0:J.reverse.support.head r=Y:=Walk.head_support J.reverse
       have L:J.reverse.support=Y::J.reverse.support.tail:=by
        calc J.reverse.support=J.reverse.support.head r::J.reverse.support.tail :=
          (List.cons_head_tail r).symm
         _=Y::J.reverse.support.tail:=by rw[d0]
       rw[L,B5] at C;exact C.1 O
      have F:u∉A.support:=by
       intro I;rw[G9] at I;rcases I with h1|h2
       . exact m (P h1)
       . rw[H5,E4] at h2;exact o (Q h2)
      let E:G.Walk a u:=A.append (Walk.cons hq_adj.symm Walk.nil);have X:E.IsPath :=(by rw[D6,S7];have K:=V.support_nodup;simp only[C4,G3,List.tail_cons];rw[J0];refine⟨K,List.nodup_singleton u,?_⟩;intro Y Z y2 O a0;subst a0;simp only[Q0] at O;subst O;exact F Z)
      have b5:1<=A.length:=by
       cases h_eq:A with
       | nil=>exact (a3 rfl).elim
       | cons _ _=>simp
      have N:2<=E.length :=(by simp only[E,Walk.length_append,R8,V2];omega);refine⟨u,Walk.cons hp_adj E,s4 X N,?_⟩;simp only[E,A,R8,Walk.length_append,Walk.length_reverse,V2];omega
lemma f0 [DecidableRel G.Adj] {k g l:ℕ} (hE:IsEgr G k g l)
  {u w:Fin v} (p q:G.Walk u w) (r:p.IsPath) (A:q.IsPath) (m:p≠q):
  g<=p.length+q.length:=by
 obtain⟨z,c,o,e⟩:=z8 p q le_rfl r A m;exact Q3 (dB hE c o) e
lemma y8 {u a b:Fin v} {p:G.Walk u u} (Z:p.IsCycle)
  (Y:s(a,b)∈p.edges):
  ∃(K:G.Adj a b) (r:G.Walk b a),r.IsPath/\(Walk.cons K r).IsCycle/\(Walk.cons K r).length=p.length/\(Walk.cons K r).edges.toFinset=p.edges.toFinset:=by
 have V:a∈p.support:=L3 p Y;let q:G.Walk a a:=p.rotate a V;have X:q.IsCycle:=(Walk.isCycle_rotate V).mpr Z;have L:q.length=p.length:=Walk.length_rotate p a V;have m:q.edges ~r p.edges:=Walk.rotate_edges p a V;have o:q.edges.toFinset=p.edges.toFinset :=(by ext e;simp[B9,m.perm.mem_iff]);have F:s(a,b)∈q.edges:=m.perm.mem_iff.mpr Y
 cases hq_eq:q with
 | nil=>exact (X.ne_nil hq_eq).elim
 | cons h1 r1 =>
  have N:(Walk.cons h1 r1).IsCycle:=hq_eq▸X
  have E:r1.IsPath:=by
    have:=N.isPath_tail
    simpa using this
  rw[hq_eq,F5,A1] at F;rcases F with R|U
  . rw[G0] at R;rcases R with⟨_,rfl⟩|⟨rfl,_⟩
    . refine⟨h1,r1,E,N,?_,?_⟩
      . rw[<-hq_eq,L]
      . rw[<-hq_eq,o]
    . exact (G.loopless.irrefl _ h1).elim
  . have O:s(a,b)∈r1.reverse.edges:=by
      rw[K0,E4];exact U
    obtain⟨K,W,Q⟩:=o7 r1.reverse E.reverse O;let I:G.Walk a a:=q.reverse;have J:I.IsCycle:=X.reverse;have A:I=Walk.cons K (W.append (Walk.cons h1.symm Walk.nil)):=(by simp only[I,hq_eq,Walk.reverse_cons,Q];rfl)
    have C:(Walk.cons K (W.append (Walk.cons h1.symm Walk.nil))).IsCycle :=
      A▸J
    have P:(W.append (Walk.cons h1.symm Walk.nil)).IsPath:=by
      have:=C.isPath_tail
      simpa using this
    refine⟨K,W.append (Walk.cons h1.symm Walk.nil),P,C,?_,?_⟩
    . rw[<-A];simp[I,L]
    . rw[<-A,<- o]
      ext e;simp[I,K0]
lemma eP {u:Fin v} (c:G.Walk u u) (R:c.IsCycle)
  (x I J K:Fin v)
  (h1:s(x,I)∈c.edges.toFinset) (h2:s(x,J)∈c.edges.toFinset)
  (h3:s(x,K)∈c.edges.toFinset):
  I=J\/I=K\/J=K:=by
 have O:x∈c.support:=L3 c (B9.mp h1);let q:=c.rotate x O;have Q:q.IsCycle:=(Walk.isCycle_rotate O).mpr R;have E:q.edges ~r c.edges:=Walk.rotate_edges c x O
 have m:∀y,s(x,y)∈c.edges.toFinset->s(x,y)∈q.edges :=
  fun y N=>E.perm.mem_iff.mpr (B9.mp N)
 cases hqeq:q with
 | nil=>exact (Q.ne_nil hqeq).elim
 | cons hxd r =>
  rename_i d
  have o:r.IsPath:=by have:=(hqeq▸Q).isPath_tail;simpa using this
  have e:∀y,s(x,y)∈(Walk.cons hxd r).edges->y=d\/s(x,y)∈r.edges:=by
    intro y N;rw[F5,A1] at N;rcases N with F|P
    . rw[G0] at F;rcases F with⟨_,rfl⟩|⟨rfl,_⟩
      . exact B8 rfl
      . exact (G.loopless.irrefl _ hxd).elim
    . exact B7 P
  have L:=e I (hqeq▸m I h1);have A:=e J (hqeq▸m J h2);have C:=e K (hqeq▸m K h3);rcases L with rfl|L
  . rcases A with rfl|A
    . exact B8 rfl
    . rcases C with rfl|C
      . exact B7 (B8 rfl)
      . exact B7 (B7 (o0 r o A C))
  . rcases A with rfl|A
    . rcases C with rfl|C
      . exact B7 (B7 rfl)
      . exact B7 (B8 (o0 r o L C))
    . exact B8 (o0 r o L A)
lemma e8 [DecidableRel G.Adj] {g l:ℕ} (_hE:IsEgr G 3 g l)
  {a b c d:Fin v} (_hab:G.Adj a b)
  (N:G.neighborFinset b={a,c,d}) (V:a≠c) (W:a≠d) (O:c≠d)
  {C:Finset (Sym2 (Fin v))} (hC:C∈cyclesOfLength G g) (he:s(a,b)∈C):
  (s(b,c)∈C/\s(b,d)∉C)\/(s(b,d)∈C/\s(b,c)∉C):=by
 obtain⟨u,p,hp,_,rfl⟩:=g2.mp hC;have Q:s(b,a)∈p.edges :=(by rw[C9];exact B9.mp he);obtain⟨I,r,A,F,_,K⟩:=y8 hp Q;rw[<-K];have P:2<=r.length :=(by have h3:=F.three_le_length;rw[R8] at h3;omega)
 cases hrrev:r.reverse with
 | nil =>
  have Y:=A7 Walk.length hrrev;rw[Walk.length_reverse,V2] at Y;omega
 | cons hby r2 =>
  rename_i y
  have e:s(b,y)∈r.edges :=(by have Z:s(b,y)∈r.reverse.edges :=(by rw[hrrev];simp);rwa[K0,E4] at Z);have o:y≠a :=(by intro R;subst R;have J:=F.edges_nodup;rw[F5,B5] at J;exact J.1 e);have m:s(b,y)∈(Walk.cons I r).edges.toFinset :=(by rw[B9,F5];exact A2 _ e)
  have q:∀z,s(b,z)∈(Walk.cons I r).edges.toFinset->z=a\/z=y:=by
    intro z X;rw[B9,F5,A1] at X;rcases X with L|U
    . rw[G0] at L;rcases L with⟨_,rfl⟩|⟨rfl,_⟩
      . exact B8 rfl
      . exact (G.loopless.irrefl _ I).elim
    . exact B7 (o0 r A U e)
  rcases a6 N hby with rfl|rfl|rfl
  . exact (o rfl).elim
  . left;refine⟨m,fun hd=>?_⟩;rcases q d hd with h1|h2
    . exact W h1.symm
    . exact O h2.symm
  . right;refine⟨m,fun E=>?_⟩;rcases q c E with h1|h2
    . exact V h1.symm
    . exact O h2
lemma x4 {a:Fin v} {C:Finset (Sym2 (Fin v))}
  (Z:∀x y1 y2 y3,s(x,y1)∈C->s(x,y2)∈C->s(x,y3)∈C->y1=y2\/y1=y3\/y2=y3):
  ∀{x w m:Fin v} (U:G.Walk x w) (r:G.Walk x a),U.IsPath->r.IsPath->a∉U.support->s(m,x)∈C->m∉U.support->s(m,x)∉r.edges->(∀e∈U.edges,e∈C)->(∀e∈r.edges,e∈C) -> ∃q:G.Walk w a,q.IsPath/\r=U.append q
 | x,_,m,Walk.nil,r,_,hr,_,_,_,_,_,_ =>
  ⟨r,hr,rfl⟩
 | x,w,m,Walk.cons h1 p'',r,hp',hr,ha_not,hpx,hprev_not,hpx_not_r,hsubp,hsubr=>by
  rename_i y
  cases r with
  | nil =>
   exfalso;exact ha_not (J6 _)
  | cons h2 r' =>
   rename_i y2
   have P:s(x,y)∈C:=hsubp _ (by simp);have V:s(x,y2)∈C:=hsubr _ (by simp);have Q:s(x,m)∈C :=(by rwa[C9]);have A:y≠m :=(by intro h;subst h;apply hprev_not;exact A2 x (J6 p''));have o:y2≠m :=(by intro h;subst h;apply hpx_not_r;simp[C9])
   have R:y=y2:=by
    rcases Z x m y y2 Q P V with h|h|h
    . exact (A h.symm).elim
    . exact (o h.symm).elim
    . exact h
   subst R;have E:x∉p''.support :=(by have I:=hp'.support_nodup;rw[C4,B5] at I;exact I.1);have J:a∉p''.support:=fun W=>ha_not (A2 x W);have F:s(x,y)∉r'.edges :=(by intro W;have K:=L3 r' W;have I:=hr.support_nodup;rw[C4,B5] at I;exact I.1 K);have L:∀e∈p''.edges,e∈C:=fun e Y=>hsubp e (A2 _ Y);have N:∀e∈r'.edges,e∈C:=fun e Y=>hsubr e (A2 _ Y)
   obtain⟨q,X,O⟩ :=
    x4 Z p'' r' hp'.of_cons hr.of_cons J P E
     F L N
   refine⟨q,X,?_⟩;rw[O];rfl
lemma o5 {g:ℕ} {u w:Fin v} (p:G.Walk u w) (hp:p.IsPath)
  (W:1<=p.length) {C:Finset (Sym2 (Fin v))} (hC:C∈cyclesOfLength G g)
  (P:∀e∈p.edges,e∈C):
  ∃q:G.Walk w u,q.IsPath/\(p.append q).IsCycle/\p.length+q.length=g/\(p.append q).edges.toFinset=C:=by
 cases p with
 | nil=>simp at W
 | cons h1 p' =>
  rename_i a
  obtain⟨z,c,hc,Y,rfl⟩:=g2.mp hC;have N:s(u,a)∈c.edges:=B9.mp (P _ (by simp));obtain⟨J,r,K,L,U,A⟩:=y8 hc N;have Q:=eP (Walk.cons J r) L;have m:u∉p'.support :=(by have F:=hp.support_nodup;rw[C4,B5] at F;exact F.1);have E:s(u,a)∉r.edges :=(by have F:=L.edges_nodup;rw[F5,B5] at F;exact F.1);have I:s(u,a)∈(Walk.cons J r).edges.toFinset :=(by rw[B9,F5];simp);have O:∀e∈p'.edges,e∈(Walk.cons J r).edges.toFinset :=(by intro e X;rw[A];exact P e (A2 _ X));have R:∀e∈r.edges,e∈(Walk.cons J r).edges.toFinset :=(by intro e X;rw[B9,F5];exact A2 _ X)
  obtain⟨q,Z,V⟩ :=
   x4 Q p' r hp.of_cons K m I m
    E O R
  have o:(Walk.cons h1 p').append q=Walk.cons J r :=(by rw[V];rfl);refine⟨q,Z,o▸L,?_,?_⟩
  . have hl:=A7 Walk.length o;rw[Walk.length_append] at hl;omega
  . rw[o,A]
lemma bN {u w c d:Fin v}:
  ∀(p:G.Walk u w),p.IsPath->s(c,d)∈p.edges->(∃(r:G.Walk u c) (F:G.Adj c d) (A:G.Walk d w),r.IsPath/\A.IsPath/\p=r.append (Walk.cons F A)/\r.length+1+A.length=p.length/\(∀x∈r.support,x∉A.support))\/(∃(r:G.Walk u d) (N:G.Adj d c) (A:G.Walk c w),r.IsPath/\A.IsPath/\p=r.append (Walk.cons N A)/\r.length+1+A.length=p.length/\(∀x∈r.support,x∉A.support))
 | Walk.nil,_,hm=>by simp at hm
 | Walk.cons h p',hp,hm=>by
  rename_i x
  have q:=hp.support_nodup;rw[C4,B5] at q;simp only[F5,A1] at hm;rcases hm with O|Q
  . rw[G0] at O;rcases O with⟨rfl,rfl⟩|⟨rfl,rfl⟩
    . left;refine⟨Walk.nil,h,p',Walk.IsPath.nil,hp.of_cons,rfl,by simp;omega,?_⟩;intro z E;simp at E;subst E;exact q.1
    . right;refine⟨Walk.nil,h,p',Walk.IsPath.nil,hp.of_cons,rfl,by simp;omega,?_⟩;intro z E;simp at E;subst E;exact q.1
  . rcases bN p' hp.of_cons Q with
      ⟨r,F,A,I,J,o,P,C⟩ |
      ⟨r,N,A,I,J,o,P,C⟩
    . left
      have e:u∉r.support:=fun L =>
       q.1 (by rw[o,G9];exact B8 L)
      have m:u∉A.support:=fun L =>
       q.1 (by rw[o,G9];exact B7 (A2 _ L))
      refine⟨Walk.cons h r,F,A,Walk.IsPath.cons I e,J,
       by rw[o];rfl,by simp;omega,?_⟩
      intro z E;simp only[C4,A1] at E;rcases E with rfl|K
      . exact m
      . exact C z K
    . right
      have e:u∉r.support:=fun L =>
       q.1 (by rw[o,G9];exact B8 L)
      have m:u∉A.support:=fun L =>
       q.1 (by rw[o,G9];exact B7 (A2 _ L))
      refine⟨Walk.cons h r,N,A,Walk.IsPath.cons I e,J,
       by rw[o];rfl,by simp;omega,?_⟩
      intro z E;simp only[C4,A1] at E;rcases E with rfl|K
      . exact m
      . exact C z K
end
section
lemma fF {e:Type*} {G:SimpleGraph e}
  {a b c r A:e} (h:G.Adj a b) (p:G.Walk b c) (m:a=r) (o:c=A)
  {C:e} (q:b=C):
  (Walk.cons h p).copy m o=Walk.cons (m▸q▸h) (p.copy q o):=by
 subst m;subst q;subst o;rfl
lemma s5 {v k g l:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
  (hE:IsEgr G k g l) (hl:0 < l):
  ∃(N:ℕ) (G':SimpleGraph (Fin N)) (_:DecidableRel G'.Adj),G'.Connected/\IsEgr G' k g l/\0<N:=by
 classical
 obtain⟨v0⟩:=fE hE;let comp:SimpleGraph.ConnectedComponent G:=G.connectedComponentMk v0;let S:={u:Fin v // G.connectedComponentMk u=comp};let N:=Fintype.card S;have e3:0<N:=Fintype.card_pos_iff.mpr ⟨⟨v0,rfl⟩⟩;have b5:Nonempty (Fin N):=⟨⟨0,e3⟩⟩;let r:S ≃ Fin N:=Fintype.equivFin S
 let f:Fin N ↪ Fin v :=
  ⟨fun i=>(r.symm i).1,fun i j k0=>r.symm.injective (Subtype.ext k0)⟩
 let G':SimpleGraph (Fin N):=G.comap f;let W:DecidableRel G'.Adj:=Classical.decRel G'.Adj;let X:G' →g G:=⟨f,fun h=>h⟩;have A:∀x:Fin N,G.connectedComponentMk (f x)=comp:=fun x=>(r.symm x).2;have F:∀(u:Fin v) (hu:G.connectedComponentMk u=comp),f (r ⟨u,hu⟩)=u :=(by intro u hu;change (r.symm (r ⟨u,hu⟩)).1=u;rw[Equiv.symm_apply_apply])
 have Y:∀{u1 u2:Fin v} (p:G.Walk u1 u2)
    (a b:Fin N) (ha:f a=u1) (hb:f b=u2),
    ∃q:G'.Walk a b,(q.map X).copy ha hb=p:=by
  intro u1 u2 p
  induction p with
  | nil =>
    intro a b ha hb;have i3:a=b:=f.injective (ha.trans hb.symm);subst i3;refine⟨Walk.nil,?_⟩;subst ha;rfl
  | cons hadj p' ih =>
    rename_i u1 u2 u3
    intro a b ha hb;have h5:G.connectedComponentMk u2=comp :=(by have:=ConnectedComponent.sound (Adj.reachable hadj);rw[<-this,<- ha];exact A a);let a2:Fin N:=r ⟨u2,h5⟩;have f1:f a2=u2:=F u2 h5;obtain⟨q',j3⟩:=ih a2 b f1 hb;have f2:G'.Adj a a2 :=(by change G.Adj (f a) (f a2);rw[ha,f1];exact hadj);refine⟨Walk.cons f2 q',?_⟩;rw[Walk.map_cons,fF _ _ ha hb f1,j3]
 have hconn:G'.Connected:=by
  refine @SimpleGraph.Connected.mk _ G' (fun x y=>?_) b5
  have c0:G.Reachable (f x) (f y):=
    ConnectedComponent.exact ((A x).trans (A y).symm)
  obtain⟨w⟩:=c0;obtain⟨q,_⟩:=Y w x y rfl rfl;exact⟨q⟩
 have hdeg:G'.IsRegularOfDegree k:=by
  intro x
  have h6:(G'.neighborFinset x).card=(G.neighborFinset (f x)).card:=by
    refine K8 (fun y _=>f y) ?_ ?_ ?_
    . intro y hy;rw[mem_neighborFinset] at hy ⊢;exact hy
    . intro y1 _ y2 _ e1;exact f.injective e1
    . intro z hz;rw[mem_neighborFinset] at hz;have c1:G.connectedComponentMk z=comp :=(by have:=ConnectedComponent.sound (Adj.reachable hz);rw[<-this];exact A x);refine⟨r ⟨z,c1⟩,?_,F z c1⟩;rw[mem_neighborFinset];change G.Adj (f x) (f (r ⟨z,c1⟩));rw[F z c1];exact hz
  rw[<-card_neighborFinset_eq_degree,h6,card_neighborFinset_eq_degree];exact hE.1 (f x)
 let E:Finset (Sym2 (Fin N))->Finset (Sym2 (Fin v)):=
  fun C=>C.image (Sym2.map f)
 have O:Function.Injective E:=by
  intro C1 C2 e1;have o:Function.Injective (Sym2.map f):=Sym2.map.injective f.injective
  ext e
  constructor
  . intro h1;have hm:Sym2.map f e∈E C2:=e1▸O2 _ h1;rcases A4.mp hm with⟨e',b4,V⟩;rwa[o V] at b4
  . intro h2;have hm:Sym2.map f e∈E C1:=e1.symm▸O2 _ h2;rcases A4.mp hm with⟨e',b4,V⟩;rwa[o V] at b4
 have m:∀{x y:Fin N} (q:G'.Walk x y),(q.map X).edges.toFinset=E q.edges.toFinset:=by
  intro x y q
  ext e
  simp only[E,A4,B9,Walk.edges_map,D3];rfl
 have I:∀e∈G'.edgeSet,Nat.card {C // C∈cyclesOfLength G' g/\e∈C}=l:=by
  intro e he
  have h7:Sym2.map f e∈G.edgeSet:=by
    induction e using Sym2.ind with
    | _ x y=>exact he
  have Z:Nat.card {C // C∈cyclesOfLength G g/\Sym2.map f e∈C}=l :=
    hE.2.2 (Sym2.map f e) h7
  rw[<-Z];refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (fun C=>⟨E C.1,?_,O2 _ C.2.2⟩) ?_
  . obtain⟨x,q,hq,L,i1⟩:=g2.mp C.2.1;rw[<-i1,g2];refine⟨f x,q.map X,hq.map f.injective,by simp[L],?_⟩;exact m q
  . constructor
    . intro C1 C2 h;exact Subtype.ext (O (A7 Subtype.val h))
    . rintro⟨C,hC,V⟩;obtain⟨u,p,hp,L,rfl⟩:=g2.mp hC
      induction e using Sym2.ind with
      | _ x y =>
       have J:f x∈p.support :=
        L3 p (B9.mp V)
       let p':=p.rotate (f x) J;have j0:p'.IsCycle:=(Walk.isCycle_rotate J).mpr hp;have a0:p'.length=g :=(by simp[p',L]);have P:p'.edges.toFinset=p.edges.toFinset :=(by ext z;simp[p',B9,(Walk.rotate_edges p (f x) J).perm.mem_iff]);obtain⟨q,h4⟩:=Y p' x x rfl rfl;have K:q.map X=p' :=(by simpa [Walk.copy] using h4);have c2:q.IsCycle:=Walk.IsCycle.of_map (K▸j0)
       have d0:q.length=g:=by
        have:=A7 Walk.length K
        simpa [a0] using this
       have R:E q.edges.toFinset=p.edges.toFinset :=(by rw[<-m,K,P]);have a1:s(x,y)∈q.edges.toFinset :=(by have o:Function.Injective (Sym2.map f):=Sym2.map.injective f.injective;have hm:Sym2.map f s(x,y)∈E q.edges.toFinset:=R.symm▸V;rcases A4.mp hm with⟨e',b4,i2⟩;rwa[o i2] at b4);refine⟨⟨q.edges.toFinset,?_,a1⟩,Subtype.ext R⟩;exact g2.mpr ⟨x,q,c2,d0,rfl⟩
 have d1:G'.egirth=g:=by
  apply le_antisymm
  . have U:∃e,e∈G'.edgeSet:=by
      by_contra j1;have i0:∀e,e∉G'.edgeSet:=fun e he=>j1 ⟨e,he⟩;have j2:k=0 :=(by have x0:Fin N:=⟨0,e3⟩;have hd:=hdeg x0;have h0:G'.degree x0=0 :=(by rw[<-card_neighborFinset_eq_degree,Finset.card_eq_zero,Q2];intro y hy;rw[mem_neighborFinset] at hy;exact i0 s(x0,y) hy);omega)
      have a3:G.IsAcyclic:=by
       intro u p hp
       cases p with
       | nil=>exact hp.ne_nil rfl
       | cons hadj _ =>
        have hd:=hE.1 u;rw[j2] at hd;have k1:0<G.degree u :=(by rw[<-card_neighborFinset_eq_degree,J8];exact⟨_,(G.mem_neighborFinset u _).mpr hadj⟩);omega
      have e2:=G.egirth_eq_top.mpr a3;rw[hE.2.1] at e2;exact ENat.natCast_ne_top g e2
    obtain⟨e,he⟩:=U;have Q:0<Nat.card {C // C∈cyclesOfLength G' g/\e∈C}:=(by rw[I e he];exact hl)
    have b0:Nonempty {C // C∈cyclesOfLength G' g/\e∈C}:=
      (Nat.card_pos_iff.mp Q).1
    obtain⟨⟨C,hC,_⟩⟩:=b0;obtain⟨x,q,hq,L,_⟩:=g2.mp hC;have e0:=G'.egirth_le_length hq;rwa[L] at e0
  . rw[SimpleGraph.le_egirth];intro x q hq;have e0:G.egirth<=(q.map X).length:=G.egirth_le_length (hq.map f.injective);rw[hE.2.1,Walk.length_map] at e0;exact e0
 exact⟨N,G',W,hconn,⟨hdeg,d1,I⟩,e3⟩
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)}
noncomputable def b9 (G:SimpleGraph (Fin v)) (g:ℕ):
  Finset (Finset (Sym2 (Fin v))):=
 letI:=Classical.decPred (fun C=>C∈cyclesOfLength G g)
 Finset.univ.filter (fun C=>C∈cyclesOfLength G g)
lemma c4 {g:ℕ} {C:Finset (Sym2 (Fin v))}:
  C∈b9 G g↔C∈cyclesOfLength G g:=by
 simp[b9]
lemma t8 {g:ℕ} (P:Finset (Sym2 (Fin v))->Prop) [DecidablePred P]:
  Nat.card {C // C∈cyclesOfLength G g/\P C} =
   ((b9 G g).filter P).card:=by
 classical
 rw[Nat.card_eq_fintype_card]
 have h:=Fintype.card_of_subtype ((b9 G g).filter P)
  (p:=fun C=>C∈cyclesOfLength G g/\P C)
  (fun C=>by simp[c4])
 exact h
lemma eD [DecidableRel G.Adj] {g l:ℕ} (hE:IsEgr G 3 g l):
  2*g ∣ 3*v*l:=by
 classical
 let m:=b9 G g
 have q :
   ∑ e∈G.edgeFinset,(m.filter (fun C=>e∈C)).card =
   ∑ C∈m,(G.edgeFinset.filter (fun e=>e∈C)).card:=by
  simp only[O3];rw[V8]
 have E : ∑ e∈G.edgeFinset,(m.filter (fun C=>e∈C)).card =
   G.edgeFinset.card*l:=by
  rw[<-smul_eq_mul,<- M3];refine J3 rfl fun e K=>?_;have r:e∈G.edgeSet:=G.mem_edgeFinset.mp K;rw[<-t8 (fun C=>e∈C)];exact hE.2.2 e r
 have F : ∑ C∈m,(G.edgeFinset.filter (fun e=>e∈C)).card=m.card*g:=by
  rw[<-smul_eq_mul,<- M3];refine J3 rfl fun C L=>?_;have o:C∈cyclesOfLength G g:=c4.mp L
  have I:G.edgeFinset.filter (fun e=>e∈C)=C:=by
   ext e
   simp only[A0,mem_edgeFinset];exact⟨fun h=>h.2,fun h=>⟨cA o h,h⟩⟩
  rw[I];exact o.1
 have A:2*G.edgeFinset.card=3*v :=(by have N:=G.sum_degrees_eq_twice_card_edges;have J : ∑ u:Fin v,G.degree u=3*v :=(by have:∀u:Fin v,G.degree u=3:=hE.1;simp only[this,M3,M4,L4,smul_eq_mul];ring);omega);refine⟨m.card,?_⟩;have h1:G.edgeFinset.card*l=m.card*g :=(by rw[<-E,q,F])
 calc 3*v*l=(2*G.edgeFinset.card)*l:=by rw[A]
  _=2*(G.edgeFinset.card*l):=by ring
  _=2*(m.card*g):=by rw[h1]
  _=2*g*m.card:=by ring
lemma z9 [DecidableRel G.Adj] (hE:IsEgr G 3 7 6):7 ∣ v:=by obtain⟨m,e⟩:=eD hE;refine⟨m/9,?_⟩;omega
lemma aR [DecidableRel G.Adj] (hE:IsEgr G 3 8 12):4 ∣ v:=by obtain⟨m,e⟩:=eD hE;refine⟨m/9,?_⟩;omega
lemma u7 [DecidableRel G.Adj] {g t:ℕ} (hE:IsEgr G 3 g (2*t))
  {a b c:Fin v} (a2:G.Adj a b) (a3:G.Adj b c) (P:a≠c):
  ((b9 G g).filter (fun C=>s(a,b)∈C/\s(b,c)∈C)).card=t:=by
 classical
 obtain⟨c',d,Q,O,R,q,A,e⟩:=g3 hE a2.symm;have m:=a6 e a3
 have U:∃d:Fin v,G.Adj b d/\a≠d/\c≠d/\G.neighborFinset b={a,c,d}:=by
  rcases m with rfl|rfl|rfl
  . exact (P rfl).elim
  . exact⟨d,O,q,A,e⟩
  . refine⟨c',Q,R,A.symm,?_⟩;rw[e];ext x;simp;tauto
 clear c' d Q O R q A e m;obtain⟨d,O,q,X,e⟩:=U;let S:=b9 G g
 have o:∀(x y z:Fin v),G.Adj x b->G.neighborFinset b={x,y,z}->x≠y->x≠z->y≠z->(S.filter (fun C=>s(x,b)∈C/\s(b,y)∈C)).card+(S.filter (fun C=>s(x,b)∈C/\s(b,z)∈C)).card=2*t:=by
  intro x y z W Y Z a0 a1
  have V:Disjoint (S.filter (fun C=>s(x,b)∈C/\s(b,y)∈C))
     (S.filter (fun C=>s(x,b)∈C/\s(b,z)∈C)):=by
   rw[M0];intro C r ⟨h1,h2⟩ ⟨_,h3⟩;have hC:C∈cyclesOfLength G g:=c4.mp r;rcases e8 hE W Y Z a0 a1 hC h1 with⟨_,b5⟩|⟨_,c0⟩
   . exact b5 h3
   . exact c0 h2
  have E:S.filter (fun C=>s(x,b)∈C/\s(b,y)∈C) ∪
     S.filter (fun C=>s(x,b)∈C/\s(b,z)∈C) =
     S.filter (fun C=>s(x,b)∈C):=by
   ext C
   simp only[G7,A0];constructor
   . rintro (⟨h1,h2,_⟩|⟨h1,h2,_⟩) <;> exact⟨h1,h2⟩
   . rintro⟨r,h1⟩;have hC:C∈cyclesOfLength G g:=c4.mp r;rcases e8 hE W Y Z a0 a1 hC h1 with⟨hy,_⟩|⟨hz,_⟩
     . exact B8 ⟨r,h1,hy⟩
     . exact B7 ⟨r,h1,hz⟩
  rw[<-E1 V,E];rw[<-t8 (fun C=>s(x,b)∈C)];exact hE.2.2 s(x,b) W
 have h1:=o a c d a2 e P q X;have F:G.neighborFinset b={c,a,d}:=(by rw[e];ext x;simp;tauto);have b0:=o c a d a3.symm F P.symm X q
 have I:S.filter (fun C=>s(c,b)∈C/\s(b,a)∈C) =
   S.filter (fun C=>s(a,b)∈C/\s(b,c)∈C):=by
  ext C;simp[C9,and_comm]
 have J:S.filter (fun C=>s(c,b)∈C/\s(b,d)∈C) =
   S.filter (fun C=>s(b,c)∈C/\s(b,d)∈C):=by
  ext C;simp[C9]
 rw[I,J] at b0;have K:G.neighborFinset b={d,a,c}:=(by rw[e];ext x;simp;tauto);have b4:=o d a c O.symm K q.symm X.symm P
 have L:S.filter (fun C=>s(d,b)∈C/\s(b,a)∈C) =
   S.filter (fun C=>s(a,b)∈C/\s(b,d)∈C):=by
  ext C;simp[C9,and_comm]
 have N:S.filter (fun C=>s(d,b)∈C/\s(b,c)∈C) =
   S.filter (fun C=>s(b,c)∈C/\s(b,d)∈C):=by
  ext C;simp[C9,and_comm]
 rw[L,N] at b4;change (S.filter (fun C=>s(a,b)∈C/\s(b,c)∈C)).card=t;omega
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
lemma W1 {k g l:ℕ} (hE:IsEgr G k g l)
  {u w:Fin v} (p:G.Walk u w) (Q:p.IsPath) (m:1<=p.length)
  (N:g<2*p.length):
  ((b9 G g).filter (fun C=>∀e∈p.edges,e∈C)).card<=1:=by
 classical
 rw[Finset.card_le_one];intro C1 o C2 q;rw[A0,c4] at o q;obtain⟨O,K,_,F,r⟩:=o5 p Q m o.1 o.2;obtain⟨P,L,_,I,A⟩:=o5 p Q m q.1 q.2;have E:O=P :=(by by_contra J;have R:=f0 hE O P K L J;omega);rw[<-r,<- A,E]
lemma f9 {u w z:Fin v} (p:G.Walk u w) (r:p.IsPath)
  (m:G.Adj w z) (A:z∉p.support):
  (p.append (Walk.cons m Walk.nil)).IsPath:=by
 rw[D6,S7];simp only[C4,G3,List.tail_cons];rw[J0];refine⟨r.support_nodup,List.nodup_singleton z,?_⟩;intro x q y o e;subst e;simp only[Q0] at o;subst o;exact A q
lemma s6 {g l M:ℕ} (hE:IsEgr G 3 g l)
  {u w:Fin v} (p:G.Walk u w) (hp:p.IsPath) (c2:1<=p.length)
  (d0:p.length+1<g)
  (V:∀(z:Fin v) (J:G.Adj w z) (hz:z∉p.support),((b9 G g).filter (fun C=>∀e∈(p.append (Walk.cons J Walk.nil)).edges,e∈C)).card<=M):
  ((b9 G g).filter (fun C=>∀e∈p.edges,e∈C)).card<=2*M:=by
 classical
 cases hr:p.reverse with
 | nil =>
  have h0:=A7 Walk.length hr;rw[Walk.length_reverse,V2] at h0;omega
 | cons hwprev r' =>
  rename_i prev
  obtain⟨z1,z2,a0,a1,a2,a3,e0,b0⟩:=g3 hE hwprev;let S0:=(b9 G g).filter (fun C=>∀e∈p.edges,e∈C);let S1:=S0.filter (fun C=>s(w,z1)∈C);let S2:=S0.filter (fun C=>s(w,z2)∈C);have m:s(prev,w)∈p.edges :=(by have P:s(w,prev)∈p.reverse.edges :=(by rw[hr];simp);rw[K0,E4,C9] at P;exact P)
  have L:S0⊆S1∪S2:=by
   intro C I;have Q:=I;simp only[S0,A0,c4] at Q;have o:s(prev,w)∈C:=Q.2 _ m
   rcases e8 hE hwprev.symm b0 a2 a3 e0 Q.1 o with
     ⟨e1,_⟩|⟨e2,_⟩
   . exact C7 _ (A0.mpr ⟨I,e1⟩)
   . exact F0 _ (A0.mpr ⟨I,e2⟩)
  have E:∀(z:Fin v) (J:G.Adj w z),z≠prev->(S0.filter (fun C=>s(w,z)∈C)).card<=M:=by
   intro z J N;by_cases W:z∈p.support
   .
     have X:S0.filter (fun C=>s(w,z)∈C) = ∅ := by
      rw[Q2];intro C I;simp only[S0,A0,c4] at I;obtain⟨q,hq,b4,K,b5⟩:=o5 p hp c2 I.1.1 I.1.2;have r:s(w,z)∉p.edges :=(by intro P;have R:=o0 p hp P (by rwa[C9]);exact N R);have U:s(w,z)∈q.edges :=(by have P:s(w,z)∈(p.append q).edges :=(by rw[<-B9,b5];exact I.2);rw[I2,P9] at P;exact P.resolve_left r);obtain⟨c0,q',O⟩:=o7 q hq U
      cases q' with
      | nil =>
       rw[O] at K;simp at K;omega
      | cons h2 q'' =>
       have A:=b4.nodup_dropLast_support;rw[O] at A
       have Y:(p.append (Walk.cons c0 (Walk.cons h2 q''))).support =
         p.support++z::(Walk.cons h2 q'').support.tail:=by
        rw[S7];rfl
       have F:(Walk.cons h2 q'').support.tail≠[]:=by simp
       have d1:(p.support++z::(Walk.cons h2 q'').support.tail).dropLast =
         p.support++z::(Walk.cons h2 q'').support.tail.dropLast:=by
        rw[List.dropLast_append_of_ne_nil (by simp)]
        congr 1
        rw[V7 F]
       rw[Y,d1,J0] at A;exact A.2.2 z W z (by simp) rfl
     rw[X];simp
   . have Z:S0.filter (fun C=>s(w,z)∈C) ⊆
       (b9 G g).filter
        (fun C=>∀e∈(p.append (Walk.cons J Walk.nil)).edges,e∈C):=by
      intro C I;simp only[S0,A0] at I ⊢;refine⟨I.1.1,fun e he=>?_⟩;rw[I2,P9] at he;rcases he with e3|c1
      . exact I.1.2 e e3
      . simp at c1;subst c1;exact I.2
     exact Q3 (C8 Z) (V z J W)
  have h1:S1.card<=M:=E z1 a0 a2.symm;have h2:S2.card<=M:=E z2 a1 a3.symm;have hu:=Finset.card_union_le S1 S2;have f1:=C8 L;change S0.card<=2*M;omega
lemma s7 {l:ℕ} (hE:IsEgr G 3 7 l)
  {u w:Fin v} (p:G.Walk u w) (o:p.IsPath) (m:p.length=4):
  ((b9 G 7).filter (fun C=>∀e∈p.edges,e∈C)).card<=1 :=
 W1 hE p o (by omega) (by omega)
lemma bE {l:ℕ} (hE:IsEgr G 3 7 l)
  {u w:Fin v} (p:G.Walk u w) (q:p.IsPath) (o:p.length=3):
  ((b9 G 7).filter (fun C=>∀e∈p.edges,e∈C)).card<=2:=by
 have:=s6 hE p q (by omega) (by omega) (M:=1) (fun z m r=>s7 hE (p.append (Walk.cons m Walk.nil)) (f9 p q m r) (by simp[o]))
 simpa using this
lemma bF {l:ℕ} (hE:IsEgr G 3 8 l)
  {u w:Fin v} (p:G.Walk u w) (o:p.IsPath) (m:p.length=5):
  ((b9 G 8).filter (fun C=>∀e∈p.edges,e∈C)).card<=1 :=
 W1 hE p o (by omega) (by omega)
lemma y9 {l:ℕ} (hE:IsEgr G 3 8 l)
  {u w:Fin v} (p:G.Walk u w) (q:p.IsPath) (o:p.length=4):
  ((b9 G 8).filter (fun C=>∀e∈p.edges,e∈C)).card<=2:=by
 have:=s6 hE p q (by omega) (by omega) (M:=1) (fun z m r=>bF hE (p.append (Walk.cons m Walk.nil)) (f9 p q m r) (by simp[o]))
 simpa using this
lemma aU {l:ℕ} (hE:IsEgr G 3 8 l)
  {u w:Fin v} (p:G.Walk u w) (q:p.IsPath) (o:p.length=3):
  ((b9 G 8).filter (fun C=>∀e∈p.edges,e∈C)).card<=4:=by
 have:=s6 hE p q (by omega) (by omega) (M:=2) (fun z m r=>y9 hE (p.append (Walk.cons m Walk.nil)) (f9 p q m r) (by simp[o]))
 simpa using this
lemma x5 {g:ℕ} {a b c d:Fin v}
   (b4:G.Adj a b) (b5:G.Adj c d)
   (c0:a≠c) (c2:a≠d) (c1:b≠c) (d0:b≠d)
   {C:Finset (Sym2 (Fin v))} (hC:C∈cyclesOfLength G g)
   (he:s(a,b)∈C) (hf:s(c,d)∈C):
   (∃(A:G.Walk b c) (E:G.Walk d a),A.IsPath/\E.IsPath/\1<=A.length/\1<=E.length/\A.length+E.length+2=g/\a∉A.support/\d∉A.support/\b∉E.support/\c∉E.support/\(∀e∈A.edges,e∈C)/\(∀e∈E.edges,e∈C)/\C=(Walk.cons b4 (A.append (Walk.cons b5 E))).edges.toFinset) \/
   (∃(A:G.Walk b d) (E:G.Walk c a),A.IsPath/\E.IsPath/\1<=A.length/\1<=E.length/\A.length+E.length+2=g/\a∉A.support/\c∉A.support/\b∉E.support/\d∉E.support/\(∀e∈A.edges,e∈C)/\(∀e∈E.edges,e∈C)/\C=(Walk.cons b4 (A.append (Walk.cons b5.symm E))).edges.toFinset):=by
 obtain⟨u,p,hp,Y,rfl⟩:=g2.mp hC;obtain⟨b0,r,U,d1,V,J⟩:=y8 hp (B9.mp he)
 have a1:s(c,d)∈r.edges:=by
   have L:s(c,d)∈(Walk.cons b0 r).edges :=(by rw[<-B9,J];exact hf);rw[F5,A1] at L;refine L.resolve_left ?_;intro a3;rw[G0] at a3;rcases a3 with⟨h1,_⟩|⟨h1,_⟩
   . exact c0 h1.symm
   . exact c1 h1.symm
 have a2:r.length+1=g :=(by rw[<-Y,<- V,R8])
 rcases bN r U a1 with
   ⟨A,e0,E,Z,a0,K,N,m⟩ |
   ⟨A,hdc',E,Z,a0,K,N,m⟩
 . left
   have F:1<=A.length:=by
    cases A with
    | nil=>exact (c1 rfl).elim
    | cons _ _=>simp
   have I:1<=E.length:=by
    cases E with
    | nil=>exact (c2 rfl).elim
    | cons _ _=>simp
   have o:a∉A.support:=fun L=>m a L (I0 E);have O:d∉A.support:=fun L=>m d L (J6 E);have q:b∉E.support:=fun L=>m b (J6 A) L;have P:c∉E.support:=fun L=>m c (I0 A) L;refine⟨A,E,Z,a0,F,I,by omega,o,O,q,P,?_,?_,?_⟩
   . intro e W;rw[<-J,B9,F5,K,I2];exact A2 _ (N7 _ W)
   . intro e X;rw[<-J,B9,F5,K,I2,F5];exact A2 _ (Q7 _ (A2 _ X))
   . rw[<-J,K]
 . right
   have F:1<=A.length:=by
    cases A with
    | nil=>exact (d0 rfl).elim
    | cons _ _=>simp
   have I:1<=E.length:=by
    cases E with
    | nil=>exact (c0 rfl).elim
    | cons _ _=>simp
   have o:a∉A.support:=fun L=>m a L (I0 E);have Q:c∉A.support:=fun L=>m c L (J6 E);have q:b∉E.support:=fun L=>m b (J6 A) L;have R:d∉E.support:=fun L=>m d (I0 A) L;refine⟨A,E,Z,a0,F,I,by omega,o,Q,q,R,?_,?_,?_⟩
   . intro e W;rw[<-J,B9,F5,K,I2];exact A2 _ (N7 _ W)
   . intro e X;rw[<-J,B9,F5,K,I2,F5];exact A2 _ (Q7 _ (A2 _ X))
   . rw[<-J,K]
lemma bA {g l:ℕ} (hE:IsEgr G 3 g l)
  {a b c d:Fin v} (W:G.Adj a b) (X:G.Adj c d)
  (d0:a≠c) (d1:a≠d) (e0:b≠c) (e1:b≠d)
  {x1 E x2 J:Fin v}
  (O:x1=a\/x1=b) (P:E=c\/E=d)
  (a1:x2=a\/x2=b) (a2:J=c\/J=d)
  (Q:G.Walk x1 E) (e2:Q.IsPath)
  (e3:x1≠a->a∉Q.support) (f1:x1≠b->b∉Q.support)
  (f2:E≠c->c∉Q.support) (h0:E≠d->d∉Q.support)
  (A:G.Walk x2 J) (Y:A.IsPath)
  (b4:x2≠a->a∉A.support) (b5:x2≠b->b∉A.support)
  (c0:J≠c->c∉A.support) (c1:J≠d->d∉A.support)
  (h4:Q.length+A.length+2<g):
  ∀e∈Q.edges,e∈A.edges:=by
 have R:∃p2:G.Walk x1 E,p2.IsPath/\p2.length<=A.length+2/\(x1≠x2->x2∈p2.support)/\(E≠J->J∈p2.support)/\(x1=x2->E=J -> ∀e∈p2.edges,e∈A.edges):=by
  by_cases K:x1=x2 <;> by_cases L:E=J
  . subst K;subst L;exact⟨A,Y,by omega,fun h=>(h rfl).elim,fun h=>(h rfl).elim,fun _ _ _ h=>h⟩
  . subst K
    have m:G.Adj J E:=by
     rcases P with rfl|rfl <;> rcases a2 with rfl|rfl
     . exact (L rfl).elim
     . exact X.symm
     . exact X
     . exact (L rfl).elim
    have q:E∉A.support:=by
     rcases P with rfl|rfl
     . exact c0 (Ne.symm L)
     . exact c1 (Ne.symm L)
    refine⟨A.append (Walk.cons m Walk.nil),
     f9 A Y m q,by simp,
     fun h=>(h rfl).elim,
     fun _=>by rw[G9];exact B8 (I0 A),
     fun _ h=>(L h).elim⟩
  . subst L
    have o:G.Adj x1 x2:=by
     rcases O with rfl|rfl <;> rcases a1 with rfl|rfl
     . exact (K rfl).elim
     . exact W
     . exact W.symm
     . exact (K rfl).elim
    have r:x1∉A.support:=by
     rcases O with rfl|rfl
     . exact b4 (Ne.symm K)
     . exact b5 (Ne.symm K)
    refine⟨Walk.cons o A,Walk.IsPath.cons Y r,by simp,fun _=>A2 _ (J6 A),fun h=>(h rfl).elim,fun h _=>(K h).elim⟩
  . have o:G.Adj x1 x2:=by
     rcases O with rfl|rfl <;> rcases a1 with rfl|rfl
     . exact (K rfl).elim
     . exact W
     . exact W.symm
     . exact (K rfl).elim
    have m:G.Adj J E:=by
     rcases P with rfl|rfl <;> rcases a2 with rfl|rfl
     . exact (L rfl).elim
     . exact X.symm
     . exact X
     . exact (L rfl).elim
    have r:x1∉A.support:=by
     rcases O with rfl|rfl
     . exact b4 (Ne.symm K)
     . exact b5 (Ne.symm K)
    have q:E∉A.support:=by
     rcases P with rfl|rfl
     . exact c0 (Ne.symm L)
     . exact c1 (Ne.symm L)
    have F:E≠x1:=by
     rcases O with rfl|rfl <;> rcases P with rfl|rfl
     . exact d0.symm
     . exact d1.symm
     . exact e0.symm
     . exact e1.symm
    have I:E∉(Walk.cons o A).support :=(by simp only[C4,A1,J5];exact⟨F,q⟩)
    refine⟨(Walk.cons o A).append (Walk.cons m Walk.nil),f9 _ (Walk.IsPath.cons Y r) m I,
     by simp,
     fun _=>by rw[G9];exact B8 (A2 _ (J6 A)),
     fun _=>by rw[G9];exact B8 (A2 _ (I0 A)),
     fun h _=>(K h).elim⟩
 obtain⟨p2,c2,a3,U,V,b0⟩:=R;have N:Q=p2 :=(by by_contra C;have h5:=f0 hE Q p2 e2 c2 C;omega)
 have Z:x1=x2:=by
  by_contra C;have hm:x2∈Q.support:=N▸U C;rcases a1 with rfl|rfl
  . exact e3 C hm
  . exact f1 C hm
 have a0:E=J:=by
  by_contra C;have hm:J∈Q.support:=N▸V C;rcases a2 with rfl|rfl
  . exact f2 C hm
  . exact h0 C hm
 intro e he;exact b0 Z a0 e (N▸he)
lemma bB {a b c d x y:Fin v}
   (m:G.Adj a b) (o:G.Adj c d)
   (R:a≠c) (U:a≠d) (V:b≠c) (W:b≠d)
   (N:x=a\/x=b) (O:y=c\/y=d)
   (q:G.Walk x y) (Y:q.IsPath)
   (Z:x≠a->a∉q.support) (hb:x≠b->b∉q.support)
   (hc:y≠c->c∉q.support) (hd:y≠d->d∉q.support):
   ∃(u w:Fin v) (P:G.Walk u w),P.IsPath/\P.length=q.length+2 /\ ∀e∈P.edges,e=s(a,b)\/e=s(c,d)\/e∈q.edges:=by
 let E:Fin v:=if x=a then b else a
 let C:Fin v:=if y=c then d else c
 have J:G.Adj E x:=by
   rcases N with rfl|rfl
   . simp only[E,↓reduceIte];exact m.symm
   . simp only[E,G.ne_of_adj m.symm,↓reduceIte];exact m
 have K:G.Adj y C:=by
   rcases O with rfl|rfl
   . simp only[C,↓reduceIte];exact o
   . simp only[C,G.ne_of_adj o.symm,↓reduceIte];exact o.symm
 have F:E∉q.support:=by
   rcases N with rfl|rfl
   . simp only[E,↓reduceIte];exact hb (G.ne_of_adj m)
   . simp only[E,G.ne_of_adj m.symm,↓reduceIte];exact Z (G.ne_of_adj m.symm)
 have I:C∉q.support:=by
   rcases O with rfl|rfl
   . simp only[C,↓reduceIte];exact hd (G.ne_of_adj o)
   . simp only[C,G.ne_of_adj o.symm,↓reduceIte];exact hc (G.ne_of_adj o.symm)
 have r:C≠E:=by
   rcases N with rfl|rfl <;> rcases O with rfl|rfl <;> simp only[E,C,↓reduceIte,
    G.ne_of_adj m.symm,G.ne_of_adj o.symm]
   . exact W.symm
   . exact V.symm
   . exact U.symm
   . exact R.symm
 have A:C∉(Walk.cons J q).support :=(by simp only[C4,A1,J5];exact⟨r,I⟩)
 refine⟨E,C,(Walk.cons J q).append (Walk.cons K Walk.nil),f9 _ (Walk.IsPath.cons Y F) K A,
   by simp,?_⟩
 intro e X;rw[I2,P9,F5,A1] at X;rcases X with (rfl|Q)|L
 . left;rcases N with rfl|rfl
   . simp[E,C9]
   . simp[E,G.ne_of_adj m.symm]
 . exact B7 (B7 Q)
 . right;left;simp only[F5,Walk.edges_nil,Q0] at L;subst L;rcases O with rfl|rfl
   . simp[C]
   . simp[C,G.ne_of_adj o.symm,C9]
lemma bV {l:ℕ} (hE:IsEgr G 3 7 l)
  {a b c d:Fin v} (a0:G.Adj a b) (a1:G.Adj c d)
  (a2:a≠c) (a3:a≠d) (b0:b≠c) (b4:b≠d):
  ((b9 G 7).filter (fun C=>s(a,b)∈C/\s(c,d)∈C)).card<=2:=by
 classical
 let S:=(b9 G 7).filter (fun C=>s(a,b)∈C/\s(c,d)∈C);by_cases L:S = ∅
 . change S.card<=2;rw[L];simp
 obtain⟨C0,c2⟩:=R1.mpr L;have b5:=c2;simp only[S,A0,c4] at b5
 have o:∀C∈S,∃(x y:Fin v) (q:G.Walk x y),(x=a\/x=b)/\(y=c\/y=d)/\q.IsPath/\1<=q.length/\q.length<=2/\(x≠a->a∉q.support)/\(x≠b->b∉q.support)/\(y≠c->c∉q.support)/\(y≠d->d∉q.support)/\(∀e∈q.edges,e∈C):=by
  intro C K;simp only[S,A0,c4] at K
  rcases x5 a0 a1 a2 a3 b0 b4 K.1 K.2.1 K.2.2 with
    ⟨R,q2,A,V,W,X,f2,E,U,Y,i3,F,Z,_⟩ |
    ⟨R,q2,A,V,W,X,f2,E,hc1,Y,hd2,F,Z,_⟩
  . by_cases N:R.length<=2
    . exact⟨b,c,R,B7 rfl,B8 rfl,A,W,N,
      fun _=>E,fun h=>(h rfl).elim,fun h=>(h rfl).elim,fun _=>U,F⟩
    . refine⟨a,d,q2.reverse,B8 rfl,B7 rfl,V.reverse,
      by simp[X],by simp;omega,
      fun h=>(h rfl).elim,fun _ hm=>Y (by rwa[H5,E4] at hm),
      fun _ hm=>i3 (by rwa[H5,E4] at hm),fun h=>(h rfl).elim,
      fun e Q=>Z e (by rwa[K0,E4] at Q)⟩
  . by_cases N:R.length<=2
    . exact⟨b,d,R,B7 rfl,B7 rfl,A,W,N,
      fun _=>E,fun h=>(h rfl).elim,fun _=>hc1,fun h=>(h rfl).elim,F⟩
    . refine⟨a,c,q2.reverse,B8 rfl,B8 rfl,V.reverse,
      by simp[X],by simp;omega,
      fun h=>(h rfl).elim,fun _ hm=>Y (by rwa[H5,E4] at hm),
      fun h=>(h rfl).elim,fun _ hm=>hd2 (by rwa[H5,E4] at hm),
      fun e Q=>Z e (by rwa[K0,E4] at Q)⟩
 obtain⟨x0,y0,q0,d0,d1,e0,h0,h5,e1,e2,e3,f1,_⟩:=o C0 c2
 have r:∀C∈S,∀e∈q0.edges,e∈C:=by
  intro C K e Q;obtain⟨x1,y1,R,h7,i0,A,_,h6,E,i1,hc1,U,F⟩:=o C K
  have O:=bA hE a0 a1 a2 a3 b0 b4 d0 d1 h7 i0
    q0 e0 e1 e2 e3 f1 R A E i1 hc1 U (by omega) e Q
  exact F e O
 obtain⟨u,w,P,hP,i2,I⟩ :=
  bB a0 a1 a2 a3 b0 b4 d0 d1 q0 e0 e1 e2 e3 f1
 have c0:S⊆(b9 G 7).filter (fun C=>∀e∈P.edges,e∈C):=by
  intro C K;have J:=K;simp only[S,A0] at J;refine A0.mpr ⟨J.1,fun e Q=>?_⟩;rcases I e Q with rfl|rfl|j0
  . exact J.2.1
  . exact J.2.2
  . exact r C K e j0
 have c1:=C8 c0;have m:P.length=3\/P.length=4 :=(by omega);rcases m with h3|h4
 . exact Q3 c1 (bE hE P hP h3)
 . exact Q3 c1 (Q3 (s7 hE P hP h4) (by decide))
lemma bW {l:ℕ} (hE:IsEgr G 3 8 l)
   {a b c d:Fin v} (a2:G.Adj a b) (E:G.Adj c d)
   (f1:a≠c) (f2:a≠d) (h0:b≠c) (h5:b≠d):
   ((b9 G 8).filter (fun C=>s(a,b)∈C/\s(c,d)∈C)).card<=4:=by
 classical
 let S:=(b9 G 8).filter (fun C=>s(a,b)∈C/\s(c,d)∈C)
 have a1:∀C∈S,∃(x y:Fin v) (q:G.Walk x y),(x=a\/x=b)/\(y=c\/y=d)/\q.IsPath/\1<=q.length/\q.length<=3/\(x≠a->a∉q.support)/\(x≠b->b∉q.support)/\(y≠c->c∉q.support)/\(y≠d->d∉q.support)/\(∀e∈q.edges,e∈C):=by
   intro C U;simp only[S,A0,c4] at U
   rcases x5 a2 E f1 f2 h0 h5 U.1 U.2.1 U.2.2 with
     ⟨o,K,A,L,W,X,c2,J,V,Y,d0,c0,i0,_⟩ |
     ⟨o,K,A,L,W,X,c2,J,hc1,Y,hd2,c0,i0,_⟩
   . by_cases h6:o.length<=3
     . exact⟨b,c,o,B7 rfl,B8 rfl,A,W,h6,
         fun _=>J,fun h=>(h rfl).elim,fun h=>(h rfl).elim,fun _=>V,c0⟩
     . refine⟨a,d,K.reverse,B8 rfl,B7 rfl,L.reverse,
         by simp[X],by simp;omega,
         fun h=>(h rfl).elim,fun _ hm=>Y (by rwa[H5,E4] at hm),
         fun _ hm=>d0 (by rwa[H5,E4] at hm),fun h=>(h rfl).elim,
         fun e he=>i0 e (by rwa[K0,E4] at he)⟩
   . by_cases h6:o.length<=3
     . exact⟨b,d,o,B7 rfl,B7 rfl,A,W,h6,
         fun _=>J,fun h=>(h rfl).elim,fun _=>hc1,fun h=>(h rfl).elim,c0⟩
     . refine⟨a,c,K.reverse,B8 rfl,B8 rfl,L.reverse,
         by simp[X],by simp;omega,
         fun h=>(h rfl).elim,fun _ hm=>Y (by rwa[H5,E4] at hm),
         fun h=>(h rfl).elim,fun _ hm=>hd2 (by rwa[H5,E4] at hm),
         fun e he=>i0 e (by rwa[K0,E4] at he)⟩
 by_cases m:∃C0∈S,∃(x0 y0:Fin v) (q0:G.Walk x0 y0),(x0=a\/x0=b)/\(y0=c\/y0=d)/\q0.IsPath/\1<=q0.length/\q0.length<=2/\(x0≠a->a∉q0.support)/\(x0≠b->b∉q0.support)/\(y0≠c->c∉q0.support)/\(y0≠d->d∉q0.support)
 . obtain⟨_,_,x0,y0,q0,k1,k2,k3,q4,q5,m1,m2,m3,n2⟩:=m
   have a3:∀C∈S,∀e∈q0.edges,e∈C:=by
     intro C U e he;obtain⟨x1,y1,o,s1,s2,A,_,q6,J,s3,hc1,V,c0⟩:=a1 C U
     have h7:=bA hE a2 E f1 f2 h0 h5 k1 k2 s1 s2
       q0 k3 m1 m2 m3 n2 o A J s3 hc1 V (by omega) e he
     exact c0 e h7
   obtain⟨u,w,P,hP,t0,c1⟩ :=
     bB a2 E f1 f2 h0 h5 k1 k2 q0 k3 m1 m2 m3 n2
   have i3:S⊆(b9 G 8).filter (fun C=>∀e∈P.edges,e∈C):=by
     intro C U;have F:=U;simp only[S,A0] at F;refine A0.mpr ⟨F.1,fun e he=>?_⟩;rcases c1 e he with rfl|rfl|u0
     . exact F.2.1
     . exact F.2.2
     . exact a3 C U e u0
   have j0:=C8 i3;have I:P.length=3\/P.length=4 :=(by omega);rcases I with h3|h4
   . exact Q3 j0 (aU hE P hP h3)
   . exact Q3 j0 (Q3 (y9 hE P hP h4) (by decide))
 .
   have j1:S.card<=1:=by
     rw[Finset.card_le_one];intro C1 q7 C2 s0
     have j2:∀C∈S,(∃(o:G.Walk b c) (K:G.Walk d a),o.IsPath/\K.IsPath/\o.length=3/\K.length=3/\d∉o.support/\C=(Walk.cons a2 (o.append (Walk.cons E K))).edges.toFinset)\/(∃(o:G.Walk b d) (K:G.Walk c a),o.IsPath/\K.IsPath/\o.length=3/\K.length=3/\c∉o.support/\C=(Walk.cons a2 (o.append (Walk.cons E.symm K))).edges.toFinset):=by
       intro C U;have F:=U;simp only[S,A0,c4] at F
       rcases x5 a2 E f1 f2 h0 h5 F.1 F.2.1 F.2.2 with
         ⟨o,K,A,L,W,X,c2,J,V,Y,d0,_,_,d1⟩ |
         ⟨o,K,A,L,W,X,c2,J,hc1,Y,hd2,_,_,d1⟩
       . have e2:2<o.length:=by
          by_contra b0;apply m;exact⟨C,U,b,c,o,B7 rfl,B8 rfl,A,W,by omega,fun _=>J,fun h=>(h rfl).elim,fun h=>(h rfl).elim,fun _=>V⟩
         have e3:2<K.length:=by
          by_contra b0;apply m
          exact⟨C,U,a,d,K.reverse,B8 rfl,B7 rfl,L.reverse,
           by simp[X],by simp;omega,
           fun h=>(h rfl).elim,fun _ hm=>Y (by rwa[H5,E4] at hm),
           fun _ hm=>d0 (by rwa[H5,E4] at hm),fun h=>(h rfl).elim⟩
         left;exact⟨o,K,A,L,by omega,by omega,V,d1⟩
       . have e2:2<o.length:=by
          by_contra b0;apply m;exact⟨C,U,b,d,o,B7 rfl,B7 rfl,A,W,by omega,fun _=>J,fun h=>(h rfl).elim,fun _=>hc1,fun h=>(h rfl).elim⟩
         have e3:2<K.length:=by
          by_contra b0;apply m
          exact⟨C,U,a,c,K.reverse,B8 rfl,B8 rfl,L.reverse,
           by simp[X],by simp;omega,
           fun h=>(h rfl).elim,fun _ hm=>Y (by rwa[H5,E4] at hm),
           fun h=>(h rfl).elim,fun _ hm=>hd2 (by rwa[H5,E4] at hm)⟩
         right;exact⟨o,K,A,L,by omega,by omega,hc1,d1⟩
     rcases j2 C1 q7 with⟨p1,r1,e0,i1,N,p0,V,Z⟩ |
            ⟨p1,r1,e0,i1,N,p0,hc1,Z⟩ <;>
     rcases j2 C2 s0 with⟨p2,r2,e1,i2,O,q3,hd2,a0⟩ |
            ⟨p2,r2,e1,i2,O,q3,d0,a0⟩
     . have Q:p1=p2:=by
         by_contra r;have:=f0 hE p1 p2 e0 e1 r;omega
       have R:r1=r2 :=(by by_contra r;have:=f0 hE r1 r2 i1 i2 r;omega);rw[Z,a0,Q,R]
     . exfalso;let b4:G.Walk b c:=p2.append (Walk.cons E.symm Walk.nil);have j3:b4.IsPath:=f9 p2 e1 E.symm d0;have r:p1≠b4 :=(by intro h;have:=A7 Walk.length h;simp[b4,N,O] at this);have:=f0 hE p1 b4 e0 j3 r;simp[b4,N,O] at this
     . exfalso;let b5:G.Walk b c:=p1.append (Walk.cons E.symm Walk.nil);have k0:b5.IsPath:=f9 p1 e0 E.symm hc1;have r:p2≠b5 :=(by intro h;have:=A7 Walk.length h;simp[b5,N,O] at this);have:=f0 hE p2 b5 e1 k0 r;simp[b5,N,O] at this
     . have Q:p1=p2:=by
         by_contra r;have:=f0 hE p1 p2 e0 e1 r;omega
       have R:r1=r2 :=(by by_contra r;have:=f0 hE r1 r2 i1 i2 r;omega);rw[Z,a0,Q,R]
   exact Q3 j1 (by decide)
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
def c8 (G:SimpleGraph (Fin v)) [DecidableRel G.Adj] (S:Finset (Fin v)):
  Finset (Sym2 (Fin v)):=
 G.edgeFinset.filter (fun e=>∃x∈S,∃y,y∉S/\e=s(x,y))
lemma d5 {S:Finset (Fin v)} {e:Sym2 (Fin v)}:
  e∈c8 G S↔e∈G.edgeSet /\ ∃x∈S,∃y,y∉S/\e=s(x,y):=by
 simp[c8,mem_edgeFinset]
lemma aG {S:Finset (Fin v)}:
  ∀{y x:Fin v} (r:G.Walk y x),y∉S->x∈S -> ∃e∈r.edges,e∈c8 G S
 | y,_,Walk.nil,hy,hx=>(hy hx).elim
 | y,x,Walk.cons h r',hy,hx=>by
  rename_i z
  by_cases o:z∈S
  . refine⟨s(y,z),by simp,?_⟩;rw[d5];exact⟨h,z,o,y,hy,C9⟩
  . obtain⟨e,q,m⟩:=aG r' o hx;exact⟨e,A2 _ q,m⟩
lemma Z0 {g:ℕ} {S:Finset (Fin v)} {e:Sym2 (Fin v)}
  (m:e∈c8 G S) {C:Finset (Sym2 (Fin v))}
  (R:C∈cyclesOfLength G g) (O:e∈C):
  ∃f∈c8 G S,f≠e/\f∈C:=by
 obtain⟨_,x,L,y,N,rfl⟩:=d5.mp m;obtain⟨u,p,P,_,rfl⟩:=g2.mp R;obtain⟨Q,r,_,E,_,F⟩:=y8 P (B9.mp O);obtain⟨f,I,q⟩:=aG r N L;have o:f≠s(x,y):=(by intro K;subst K;have A:=E.edges_nodup;rw[F5,B5] at A;exact A.1 I);have J:f∈p.edges.toFinset :=(by rw[<-F,B9,F5];exact A2 _ I);exact⟨f,q,o,J⟩
lemma p6 (hconn:G.Connected) {S:Finset (Fin v)}
  (C:S.Nonempty) (q:Sᶜ.Nonempty):
  (c8 G S).Nonempty:=by
 obtain⟨x,r⟩:=C;obtain⟨y,A⟩:=q;have o:y∉S:=L5.mp A;obtain⟨w⟩:=hconn y x;obtain⟨e,_,m⟩:=aG w o r;exact⟨e,m⟩
lemma aV {g l:ℕ} (hE:IsEgr G 3 g l) (K:0 < l)
  {S:Finset (Fin v)}: (c8 G S).card≠1:=by
 intro o;rw[L6] at o;obtain⟨e,E⟩:=o;have m:e∈c8 G S :=(by rw[E];simp);have r:e∈G.edgeSet:=(d5.mp m).1;have A:0<Nat.card {C // C∈cyclesOfLength G g/\e∈C}:=(by rw[hE.2.2 e r];exact K);obtain⟨⟨C,J,I⟩⟩:=(Nat.card_pos_iff.mp A).1;obtain⟨f,q,F,_⟩:=Z0 m J I;rw[E,A8] at q;exact F q
lemma cJ {g l M:ℕ} (hE:IsEgr G 3 g l)
  {S:Finset (Fin v)} (A:∀e1 e2:Sym2 (Fin v),e1∈c8 G S->e2∈c8 G S->e1≠e2->((b9 G g).filter (fun C=>e1∈C/\e2∈C)).card<=M)
  (I:(c8 G S).Nonempty)
  (Q:((c8 G S).card-1)*M < l):False:=by
 classical
 obtain⟨e1,r⟩:=I;have E:e1∈G.edgeSet:=(d5.mp r).1;let F:=(c8 G S).erase e1;let C1:=(b9 G g).filter (fun C=>e1∈C);have J:C1.card=l :=(by rw[<-t8 (fun C=>e1∈C)];exact hE.2.2 e1 E);have o:C1⊆F.biUnion (fun f=>(b9 G g).filter (fun C=>e1∈C/\f∈C)):=(by intro C L;simp only[C1,A0,c4] at L;obtain⟨f,e,m,N⟩:=Z0 r L.1 L.2;rw[U4];exact⟨f,D5.mpr ⟨m,e⟩,A0.mpr ⟨c4.mpr L.1,L.2,N⟩⟩);have O:=C8 o
 have P:=S6 (s:=F)
  (t:=fun f=>(b9 G g).filter (fun C=>e1∈C/\f∈C))
 have K : ∑ f∈F,((b9 G g).filter (fun C=>e1∈C/\f∈C)).card <=
   F.card*M:=by
  rw[<-smul_eq_mul,<- M3];refine N8 fun f R=>?_;obtain⟨m,e⟩:=D5.mp R;exact A e1 f r e m.symm
 have q:F.card=(c8 G S).card-1:=G8 r;rw[q] at K;omega
lemma u8 {g l:ℕ} (hE:IsEgr G 3 g l)
   {S:Finset (Fin v)} {u:Fin v} (hu:u∉S)
   {x1 x2:Fin v} (V:x1∈S) (O:x2∈S) (a1:x1≠x2)
   (a2:G.Adj u x1) (a3:G.Adj u x2):
   ∃x3:Fin v,G.Adj u x3/\x3≠x1/\x3≠x2/\(x3∈S->c8 G (insert u S)=(((c8 G S).erase s(x1,u)).erase s(x2,u)).erase s(x3,u))/\(x3∉S->(c8 G (insert u S)).card+1=(c8 G S).card):=by
 classical
 obtain⟨y,z,b4,b5,c0,c1,a0,L⟩:=g3 hE a2
 have W:∃x3:Fin v,G.Adj u x3/\x3≠x1/\x3≠x2/\G.neighborFinset u={x1,x2,x3}:=by
   rcases a6 L a3 with rfl|rfl|rfl
   . exact (a1 rfl).elim
   . exact⟨z,b5,c1.symm,a0.symm,L⟩
   . refine⟨y,b4,c0.symm,a0,?_⟩;rw[L];ext w;simp;tauto
 obtain⟨x3,U,c2,d0,N⟩:=W;refine⟨x3,U,c2,d0,?_,?_⟩
 . intro Z
   ext e
   simp only[D5,d5,B4];constructor
   . rintro⟨r,a,ha,b,hb,rfl⟩;have C:b≠u:=fun h=>hb (B8 h);have m:b∉S:=fun h=>hb (B7 h)
     have X:a≠u:=by
       intro h;subst h;rcases a6 N r with rfl|rfl|rfl
       . exact m V
       . exact m O
       . exact m Z
     have q:a∈S:=ha.resolve_left X
     have o:∀w,s(a,b)≠s(w,u):=fun w A=>by
       rw[G0] at A;rcases A with⟨_,h2⟩|⟨h1,_⟩
       . exact C h2
       . exact X h1
     exact⟨o x3,o x2,o x1,r,a,q,b,m,rfl⟩
   . rintro⟨b0,Q,R,r,a,q,b,m,rfl⟩
     have C:b≠u:=by
       intro h;subst h;rcases a6 N r.symm with rfl|rfl|rfl
       . exact R rfl
       . exact Q rfl
       . exact b0 rfl
     refine⟨r,a,B7 q,b,?_,rfl⟩;rintro (rfl|h);exact C rfl;exact m h
 . intro F;have J:s(x1,u)∈c8 G S:=d5.mpr ⟨a2.symm,x1,V,u,hu,rfl⟩
   have E:s(x2,u)∈(c8 G S).erase s(x1,u):=by
     refine D5.mpr ⟨?_,d5.mpr ⟨a3.symm,x2,O,u,hu,rfl⟩⟩;intro A;rw[G0] at A;rcases A with⟨h,_⟩|⟨h,_⟩
     . exact a1 h.symm
     . exact hu (h▸O)
   have I:s(u,x3)∉((c8 G S).erase s(x1,u)).erase s(x2,u):=by
     intro hm;have hc:=(D5.mp (D5.mp hm).2).2;obtain⟨_,a,q,b,m,A⟩:=d5.mp hc;rw[G0] at A;rcases A with⟨rfl,rfl⟩|⟨rfl,rfl⟩
     . exact hu q
     . exact F q
   have K:c8 G (insert u S) =
       insert s(u,x3) (((c8 G S).erase s(x1,u)).erase s(x2,u)):=by
     ext e
     simp only[B4,D5,d5];constructor
     . rintro⟨r,a,ha,b,hb,rfl⟩;have C:b≠u:=fun h=>hb (B8 h);have m:b∉S:=fun h=>hb (B7 h);rcases ha with rfl|q
       . rcases a6 N r with rfl|rfl|rfl
         . exact (m V).elim
         . exact (m O).elim
         . exact B8 rfl
       . right
         have o:∀w,s(a,b)≠s(w,u):=fun w A=>by
          rw[G0] at A;rcases A with⟨_,h2⟩|⟨h1,_⟩
          . exact C h2
          . exact hu (h1▸q)
         exact⟨o x2,o x1,r,a,q,b,m,rfl⟩
     . rintro (rfl|⟨Q,R,r,a,q,b,m,rfl⟩)
       . exact⟨U,u,B8 rfl,x3,fun h=>h.elim (G.ne_of_adj U.symm) F,rfl⟩
       . have C:b≠u:=by
          intro h;subst h;rcases a6 N r.symm with rfl|rfl|rfl
          . exact R rfl
          . exact Q rfl
          . exact F q
         exact⟨r,a,B7 q,b,fun h=>h.elim C m,rfl⟩
   rw[K,D0 I,G8 E,G8 J]
   have d1:2<=(c8 G S).card:=by
     have Y:({s(x1,u),s(x2,u)}: Finset (Sym2 (Fin v)))⊆c8 G S:=by
       intro e he;simp at he;rcases he with rfl|rfl
       . exact J
       . exact (D5.mp E).2
     have P:s(x1,u)≠s(x2,u):=(D5.mp E).1.symm;have:=C8 Y;rwa[C5 P] at this
   omega
lemma Y5 {g l:ℕ} (hE:IsEgr G 3 g l)
  (E:g=7\/g=8) {a b c d:Fin v}
  (e:G.Adj a b) (m:G.Adj c d)
  (o:a≠c) (q:a≠d) (r:b≠c) (A:b≠d):
  ((b9 G g).filter (fun C=>s(a,b)∈C/\s(c,d)∈C)).card <=
   (if g=7 then 2 else 4):=by
 rcases E with rfl|rfl
 . simpa using bV hE e m o q r A
 . simpa using bW hE e m o q r A
lemma cB {g l:ℕ} (hconn:G.Connected) (hE:IsEgr G 3 g l)
   (a0:(g=7/\2 < l)\/(g=8/\4 < l))
   {S:Finset (Fin v)} (hS:S.Nonempty) (h0:Sᶜ.Nonempty):
   3<=(c8 G S).card:=by
 have K:0 < l:=by rcases a0 with⟨_,h⟩|⟨_,h⟩ <;> omega
 have a3:=p6 hconn hS h0;have h4:=aV hE K (S:=S);by_contra h6;have L:(c8 G S).card=2 :=(by have h5:0<(c8 G S).card:=J8.mpr a3;omega);rw[U5] at L;obtain⟨e1,e2,F,m⟩:=L;have e0:e1∈c8 G S :=(by rw[m];simp);have e3:e2∈c8 G S :=(by rw[m];simp);obtain⟨X,x1,J,Y,E,rfl⟩:=d5.mp e0;obtain⟨Z,x2,V,y2,W,rfl⟩:=d5.mp e3;by_cases hy:Y=y2
 . subst hy;have b0:x1≠x2:=fun h=>F (by rw[h])
   obtain⟨x3,_,_,_,a2,o⟩ :=
     u8 hE E J V b0 X.symm Z.symm
   by_cases N:x3∈S
   .
     have r:s(x3,Y)∈c8 G S:=d5.mpr ⟨‹G.Adj Y x3›.symm,x3,N,Y,E,rfl⟩;rw[m,B4,A8] at r
     rcases r with h|h <;> rw[G0] at h
     . rcases h with⟨h,_⟩|⟨h,_⟩
       . exact ‹x3≠x1› h
       . exact E (h▸N)
     . rcases h with⟨h,_⟩|⟨h,_⟩
       . exact ‹x3≠x2› h
       . exact E (h▸N)
   . have h1:=o N;have b4:(c8 G S).card=2 :=(by rw[m,C5 F]);exact aV hE K (S:=insert Y S) (by omega)
 by_cases hx:x1=x2
 . subst hx
   have q:c8 G Sᶜ=c8 G S:=by
     ext e;simp only[d5,L5]
     constructor
     . rintro⟨hG,a,ha,b,hb,rfl⟩;exact⟨hG,b,not_not.mp hb,a,ha,C9⟩
     . rintro⟨hG,a,ha,b,hb,rfl⟩;exact⟨hG,b,hb,a,not_not.mpr ha,C9⟩
   have I:x1∉Sᶜ :=(by simp[J]);have Q:Y∈Sᶜ:=L5.mpr E;have R:y2∈Sᶜ:=L5.mpr W
   obtain⟨y3,P,d0,d1,_,o⟩ :=
     u8 hE I Q R hy X Z
   by_cases O:y3∈Sᶜ
   . have r:s(y3,x1)∈c8 G Sᶜ :=
       d5.mpr ⟨P.symm,y3,O,x1,I,rfl⟩
     rw[q,m,B4,A8] at r
     rcases r with h|h <;> rw[G0] at h
     . rcases h with⟨h1,_⟩|⟨h1,_⟩
       . exact (L5.mp O) (h1▸J)
       . exact d0 h1
     . rcases h with⟨h1,_⟩|⟨h1,_⟩
       . exact (L5.mp O) (h1▸J)
       . exact d1 h1
   . have h1:=o O;have a1:(c8 G Sᶜ).card=2 :=(by rw[q,m,C5 F]);exact aV hE K (S:=insert x1 Sᶜ) (by omega)
 have b5:g=7\/g=8:=by rcases a0 with⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
 have c0:((c8 G S).card-1)*(if g=7 then 2 else 4) < l:=by
   rw[m,C5 F]
   rcases a0 with⟨rfl,hl⟩|⟨rfl,hl⟩ <;> simp <;> omega
 refine cJ hE (M:=if g=7 then 2 else 4) ?_ a3 c0;intro f1 f2 c1 c2 U;rw[m,B4,A8] at c1 c2
 have A:((b9 G g).filter (fun C=>s(x1,Y)∈C/\s(x2,y2)∈C)).card <=
     (if g=7 then 2 else 4):=by
   refine Y5 hE b5 X Z hx ?_ ?_ hy
   . intro h;exact W (h▸J)
   . intro h;exact E (h▸V)
 rcases c1 with rfl|rfl <;> rcases c2 with rfl|rfl
 . exact (U rfl).elim
 . exact A
 . convert A using 2;ext C;simp[and_comm]
 . exact (U rfl).elim
lemma W2 {g l:ℕ} (hconn:G.Connected) (hE:IsEgr G 3 g l)
   (O:(g=7/\2 < l)\/(g=8/\4 < l))
   {S:Finset (Fin v)} {a b c F P:Fin v}
   (L:a∈S) (Q:b∈S) (a2:c∈S) (m:F∉S) (r:P∉S)
   (R:a≠b) (X:a≠c) (Y:b≠c)
   (Z:G.Adj a F) (a0:G.Adj b F) (a3:G.Adj c P)
   (K:c8 G S={s(a,F),s(b,F),s(c,P)}):
   F=P:=by
 by_contra A
 obtain⟨w,J,V,W,_,o⟩ :=
   u8 hE m L Q R Z.symm a0.symm
 by_cases C:w∈S
 . have q:s(w,F)∈c8 G S :=
     d5.mpr ⟨J.symm,w,C,F,m,rfl⟩
   rw[K,B4,B4,A8] at q
   rcases q with h|h|h <;> rw[G0] at h
   . rcases h with⟨h,_⟩|⟨h,_⟩
     . exact V h
     . exact m (h▸C)
   . rcases h with⟨h,_⟩|⟨h,_⟩
     . exact W h
     . exact m (h▸C)
   . rcases h with⟨_,h⟩|⟨h,_⟩
     . exact A h
     . exact r (h▸C)
 . have U:=o C
   have N:(c8 G S).card=3:=by
     rw[K,D0,C5]
     . intro e;rw[G0] at e;rcases e with⟨h,_⟩|⟨h,_⟩
       . exact Y h
       . exact r (h▸Q)
     . simp only[B4,A8,J5];constructor
       . intro e;rw[G0] at e;rcases e with⟨h,_⟩|⟨h,_⟩
         . exact R h
         . exact m (h▸L)
       . intro e;rw[G0] at e;rcases e with⟨h,_⟩|⟨h,_⟩
         . exact X h
         . exact r (h▸L)
   have I:(insert F S).Nonempty:=⟨F,by simp⟩;have E:(insert F S)ᶜ.Nonempty:=⟨P,by simp[Ne.symm A,r]⟩;have a1:=cB hconn hE O I E;omega
lemma aH {g l:ℕ} (hconn:G.Connected) (hE:IsEgr G 3 g l)
   (i0:(g=7/\4 < l)\/(g=8/\8 < l))
   {S:Finset (Fin v)} (_hS:S.Nonempty) (_hSc:Sᶜ.Nonempty)
   (W:(c8 G S).card=3)
   (I:∀x1 x2 y1 y2:Fin v,x1∈S->x2∈S->y1∉S->y2∉S->s(x1,y1)∈c8 G S->s(x2,y2)∈c8 G S->s(x1,y1)≠s(x2,y2)->x1≠x2):
   ∃u:Fin v,u∉S/\Sᶜ={u} /\ ∀e∈c8 G S,u∈e:=by
 have a0:(g=7/\2 < l)\/(g=8/\4 < l):=by
   rcases i0 with⟨rfl,hl⟩|⟨rfl,hl⟩
   . left;exact⟨rfl,by omega⟩
   . right;exact⟨rfl,by omega⟩
 have a1:g=7\/g=8:=by rcases i0 with⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
 rw[Finset.card_eq_three] at W;obtain⟨e1,e2,e3,b4,b5,c0,m⟩:=W;have c1:e1∈c8 G S :=(by rw[m];simp);have h5:e2∈c8 G S :=(by rw[m];simp);have h6:e3∈c8 G S :=(by rw[m];simp);obtain⟨Q,x1,q,y1,o,rfl⟩:=d5.mp c1;obtain⟨R,x2,r,y2,F,rfl⟩:=d5.mp h5;obtain⟨Y,x3,A,y3,N,rfl⟩:=d5.mp h6;have E:x1≠x2:=I x1 x2 y1 y2 q r o F c1 h5 b4;have J:x1≠x3:=I x1 x3 y1 y3 q A o N c1 h6 b5;have K:x2≠x3:=I x2 x3 y2 y3 r A F N h5 h6 c0;by_cases U:y1=y2
 . subst U
   have V:y1=y3 :=
    W2 hconn hE a0 q r A o N E J K Q R Y m
   subst V
   obtain⟨w,d0,j2,j3,Z,_⟩ :=
    u8 hE o q r E Q.symm R.symm
   have i1:w=x3:=by
    have k0:G.neighborFinset y1={x1,x2,w}:=by
     have i2:({x1,x2,w}: Finset (Fin v))⊆G.neighborFinset y1:=by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl
      . exact (G.mem_neighborFinset _ _).mpr Q.symm
      . exact (G.mem_neighborFinset _ _).mpr R.symm
      . exact (G.mem_neighborFinset _ _).mpr d0
     have O:({x1,x2,w}: Finset (Fin v)).card=3:=by
      rw[D0,C5]
      . exact j3.symm
      . simp[E,j2.symm]
     exact (E5 i2 (by rw[G.card_neighborFinset_eq_degree,hE.1 y1,O])).symm
    rcases a6 k0 Y.symm with h|h|h
    . exact (J h.symm).elim
    . exact (K h.symm).elim
    . exact h.symm
   subst i1
   have X:c8 G (insert y1 S) = ∅ := by
    rw[Z A,m]
    ext e
    simp only[D5,B4,A8,T9,iff_false]
    tauto
   have c2:Sᶜ={y1}:=by
    ext z
    simp only[L5,A8];constructor
    . intro k2;by_contra k1;have h7:(insert y1 S)ᶜ.Nonempty:=⟨z,by simp[k1,k2]⟩;have L:=p6 hconn ⟨y1,by simp⟩ h7;rw[X] at L;exact Finset.not_nonempty_empty L
    . rintro rfl;exact o
   refine⟨y1,o,c2,fun e he=>?_⟩;rw[m,B4,B4,A8] at he
   rcases he with rfl|rfl|rfl <;> simp
 by_cases V:y1=y3
 . subst V;have a2:c8 G S={s(x1,y1),s(x3,y1),s(x2,y2)}:=(by rw[m,Finset.pair_comm s(x2,y2) s(x3,y1)]);exact (U (W2 hconn hE a0 q A r o F J E K.symm Q Y R a2)).elim
 by_cases d1:y2=y3
 . subst d1
   have a2:c8 G S={s(x2,y2),s(x3,y2),s(x1,y1)}:=by
    rw[m]
    ext e
    simp only[B4,A8]
    exact⟨fun h=>by rcases h with rfl|rfl|rfl <;> simp,
       fun h=>by rcases h with rfl|rfl|rfl <;> simp⟩
   exact (U (W2 hconn hE a0 r A q F o K E.symm J.symm R Y Q a2).symm).elim
 exfalso;have a3:(c8 G S).card=3 :=(by rw[m,D0,C5 c0];simp[b4,b5])
 have i3:((c8 G S).card-1)*(if g=7 then 2 else 4) < l:=by
   rw[a3]
   rcases i0 with⟨rfl,hl⟩|⟨rfl,hl⟩ <;> simp <;> omega
 refine cJ hE (M:=if g=7 then 2 else 4) ?_ ⟨s(x1,y1),c1⟩ i3;intro f1 f2 j0 j1 b0;rw[m,B4,B4,A8] at j0 j1
 have e0:=Y5 hE a1 (a:=x1) (b:=y1) (c:=x2) (d:=y2) Q R E
   (fun h=>F (h▸q)) (fun h=>o (h▸r)) U
 have h0:=Y5 hE a1 (a:=x1) (b:=y1) (c:=x3) (d:=y3) Q Y J
   (fun h=>N (h▸q)) (fun h=>o (h▸A)) V
 have h4:=Y5 hE a1 (a:=x2) (b:=y2) (c:=x3) (d:=y3) R Y K
   (fun h=>N (h▸r)) (fun h=>F (h▸A)) d1
 have P:∀(a b:Sym2 (Fin v)),((b9 G g).filter (fun C=>a∈C/\b∈C)).card =
    ((b9 G g).filter (fun C=>b∈C/\a∈C)).card:=by
   intro a b;congr 1;ext C;simp[and_comm]
 rcases j0 with rfl|rfl|rfl <;> rcases j1 with rfl|rfl|rfl
 . exact (b0 rfl).elim
 . exact e0
 . exact h0
 . rw[P];exact e0
 . exact (b0 rfl).elim
 . exact h4
 . rw[P];exact h0
 . rw[P];exact h4
 . exact (b0 rfl).elim
end
end N1
namespace N2
open SimpleGraph OMA.S_arxiv_2401_08271 N1
inductive nJ:Type
 | root:nJ
 | l1:Fin 3->nJ
 | l2:Fin 3->Fin 2->nJ
 | l3:Fin 3->Fin 2->Fin 2->nJ
 deriving DecidableEq
def eE :
  nJ ≃ Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2 × Fin 2) where
 toFun
  | .root=>Sum.inl ()
  | .l1 i=>Sum.inr (Sum.inl i)
  | .l2 i j=>Sum.inr (Sum.inr (Sum.inl (i,j)))
  | .l3 i j k=>Sum.inr (Sum.inr (Sum.inr (i,j,k)))
 invFun
  | Sum.inl ()=>.root
  | Sum.inr (Sum.inl i)=>.l1 i
  | Sum.inr (Sum.inr (Sum.inl (i,j)))=>.l2 i j
  | Sum.inr (Sum.inr (Sum.inr (i,j,k)))=>.l3 i j k
 left_inv t:=by cases t <;> rfl
 right_inv x:=by rcases x with⟨⟩|i|⟨i,j⟩|⟨i,j,k⟩ <;> rfl
instance:Fintype nJ:=Fintype.ofEquiv _ eE.symm
lemma fS:Fintype.card nJ=22:=by rw[Fintype.card_congr eE];decide
abbrev l4:Type:=Fin 3 × Fin 2 × Fin 2
abbrev c9:Type:=Fin 3 × Fin 2
lemma n0 (j:Fin 2):j+1≠j:=by fin_cases j <;> decide
lemma r0 (j:Fin 2):j+1+1=j:=by fin_cases j <;> decide
lemma f5 (j x:Fin 2):x=j\/x=j+1:=by
 fin_cases j <;> fin_cases x <;> decide
lemma X8 {i j k:Fin 3} (e:i≠j) (m:i≠k) (o:j≠k)
  {x:Fin 3} (q:x≠j) (r:x≠k):x=i:=by
 fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all
section
variable {v:ℕ} {G:SimpleGraph (Fin v)}
lemma gS {u w:Fin v} (q:G.Walk u w) (e:q.length=3):
  ∃(m o:Fin v) (h1:G.Adj u m) (h2:G.Adj m o) (h3:G.Adj o w),q=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)):=by
 cases q with
 | nil=>simp at e
 | cons h1 q1 =>
  cases q1 with
  | nil=>simp at e
  | cons h2 q2 =>
   cases q2 with
   | nil=>simp at e
   | cons h3 q3 =>
    cases q3 with
    | nil=>exact⟨_,_,h1,h2,h3,rfl⟩
    | cons _ _=>simp at e
lemma fG {u w:Fin v} (q:G.Walk u w) (e:q.length=4):
  ∃(o r A:Fin v) (h1:G.Adj u o) (h2:G.Adj o r) (h3:G.Adj r A) (m:G.Adj A w),q=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons m Walk.nil))):=by
 cases q with
 | nil=>simp at e
 | cons h1 q1 =>
  cases q1 with
  | nil=>simp at e
  | cons h2 q2 =>
   cases q2 with
   | nil=>simp at e
   | cons h3 q3 =>
    cases q3 with
    | nil=>simp at e
    | cons m q4 =>
     cases q4 with
     | nil=>exact⟨_,_,_,h1,h2,h3,m,rfl⟩
     | cons _ _=>simp at e
end
structure nK {v:ℕ} (G:SimpleGraph (Fin v)) [DecidableRel G.Adj] where
 v0:Fin v
 a:Fin 3->Fin v
 b:Fin 3->Fin 2->Fin v
 c:Fin 3->Fin 2->Fin 2->Fin v
 ha_adj:∀i,G.Adj v0 (a i)
 ha_inj:Function.Injective a
 hv0_nb:G.neighborFinset v0={a 0,a 1,a 2}
 hb_adj:∀i j,G.Adj (a i) (b i j)
 hb_ne_v0:∀i j,b i j≠v0
 hb_inj:∀i,Function.Injective (b i)
 ha_nb:∀i,G.neighborFinset (a i)={v0,b i 0,b i 1}
 hc_adj:∀i j k,G.Adj (b i j) (c i j k)
 hc_ne_a:∀i j k,c i j k≠a i
 hc_inj:∀i j,Function.Injective (c i j)
 hb_nb:∀i j,G.neighborFinset (b i j)={a i,c i j 0,c i j 1}
section
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
lemma fT (hE:IsEgr G 3 7 6) (Y:0<v):Nonempty (nK G):=by
 classical
 let v0:Fin v:=⟨0,Y⟩;obtain⟨P,Q,R,L,N,O,I,J,K,hv0_nb⟩:=Z3 hE v0
 let a:Fin 3->Fin v:=fun i =>
  if i=0 then P else if i=1 then Q else R
 have C:a 0=P:=rfl;have E:a 1=Q:=rfl;have F:a 2=R:=rfl
 have ha_adj:∀i,G.Adj v0 (a i):=by
  intro i;fin_cases i
  . exact L
  . exact N
  . exact O
 have ha_inj:Function.Injective a:=by
  intro i j r
  fin_cases i <;> fin_cases j <;> simp only[C,E,F] at r
  . rfl
  . exact (I r).elim
  . exact (J r).elim
  . exact (I r.symm).elim
  . rfl
  . exact (K r).elim
  . exact (J r.symm).elim
  . exact (K r.symm).elim
  . rfl
 have A:G.neighborFinset v0={a 0,a 1,a 2}:=hv0_nb
 have o:∀i:Fin 3,∃b0 b1:Fin v,G.Adj (a i) b0/\G.Adj (a i) b1/\v0≠b0/\v0≠b1/\b0≠b1/\G.neighborFinset (a i)={v0,b0,b1}:=
  fun i=>g3 hE (ha_adj i).symm
 let b:Fin 3->Fin 2->Fin v:=fun i j =>
  if j=0 then (o i).choose else (o i).choose_spec.choose
 have e:∀i,G.Adj (a i) (b i 0)/\G.Adj (a i) (b i 1)/\v0≠b i 0/\v0≠b i 1/\b i 0≠b i 1/\G.neighborFinset (a i)={v0,b i 0,b i 1}:=
  fun i=>(o i).choose_spec.choose_spec
 have hb_adj:∀i j,G.Adj (a i) (b i j):=by
  intro i j;fin_cases j
  . exact (e i).1
  . exact (e i).2.1
 have hb_ne_v0:∀i j,b i j≠v0:=by
  intro i j;fin_cases j
  . exact (e i).2.2.1.symm
  . exact (e i).2.2.2.1.symm
 have hb_inj:∀i,Function.Injective (b i):=by
  intro i U V h
  fin_cases U <;> fin_cases V
  . rfl
  . exact ((e i).2.2.2.2.1 h).elim
  . exact ((e i).2.2.2.2.1 h.symm).elim
  . rfl
 have ha_nb:∀i,G.neighborFinset (a i)={v0,b i 0,b i 1}:=
  fun i=>(e i).2.2.2.2.2
 have q:∀i j,∃c0 c1:Fin v,G.Adj (b i j) c0/\G.Adj (b i j) c1/\a i≠c0/\a i≠c1/\c0≠c1/\G.neighborFinset (b i j)={a i,c0,c1}:=
  fun i j=>g3 hE (hb_adj i j).symm
 let c:Fin 3->Fin 2->Fin 2->Fin v:=fun i j k =>
  if k=0 then (q i j).choose else (q i j).choose_spec.choose
 have m:∀i j,G.Adj (b i j) (c i j 0)/\G.Adj (b i j) (c i j 1)/\a i≠c i j 0/\a i≠c i j 1/\c i j 0≠c i j 1/\G.neighborFinset (b i j)={a i,c i j 0,c i j 1}:=
  fun i j=>(q i j).choose_spec.choose_spec
 have hc_adj:∀i j k,G.Adj (b i j) (c i j k):=by
  intro i j k;fin_cases k
  . exact (m i j).1
  . exact (m i j).2.1
 have hc_ne_a:∀i j k,c i j k≠a i:=by
  intro i j k;fin_cases k
  . exact (m i j).2.2.1.symm
  . exact (m i j).2.2.2.1.symm
 have hc_inj:∀i j,Function.Injective (c i j):=by
  intro i j W X h
  fin_cases W <;> fin_cases X
  . rfl
  . exact ((m i j).2.2.2.2.1 h).elim
  . exact ((m i j).2.2.2.2.1 h.symm).elim
  . rfl
 have hb_nb:∀i j,G.neighborFinset (b i j)={a i,c i j 0,c i j 1}:=
  fun i j=>(m i j).2.2.2.2.2
 exact⟨⟨v0,a,b,c,ha_adj,ha_inj,A,hb_adj,hb_ne_v0,hb_inj,ha_nb,hc_adj,hc_ne_a,hc_inj,hb_nb⟩⟩
namespace nK
def val (T:nK G):nJ->Fin v
 | .root=>T.v0
 | .l1 i=>T.a i
 | .l2 i j=>T.b i j
 | .l3 i j k=>T.c i j k
def bVal (T:nK G) (p:l4):Fin v:=T.c p.1 p.2.1 p.2.2
def D (T:nK G):Finset (Fin v):=Finset.univ.image T.val
def B (T:nK G):Finset (Fin v):=Finset.univ.image T.bVal
def kH (T:nK G):(t:nJ)->G.Walk T.v0 (T.val t)
 | .root=>Walk.nil
 | .l1 i=>Walk.cons (T.ha_adj i) Walk.nil
 | .l2 i j=>Walk.cons (T.ha_adj i) (Walk.cons (T.hb_adj i j) Walk.nil)
 | .l3 i j k=>Walk.cons (T.ha_adj i) (Walk.cons (T.hb_adj i j) (Walk.cons (T.hc_adj i j k) Walk.nil))
lemma lJ (T:nK G):∀t:nJ,(T.kH t).length<=3
 | .root=>Nat.zero_le 3
 | .l1 _=>by show 1<=3;omega
 | .l2 _ _=>by show 2<=3;omega
 | .l3 _ _ _=>le_rfl
lemma nC (T:nK G) (hE:IsEgr G 3 7 6) (i:Fin 3) (j k:Fin 2):
  T.c i j k≠T.v0:=by
 intro o;let p:G.Walk T.v0 (T.b i j):=Walk.cons (T.ha_adj i) (Walk.cons (T.hb_adj i j) Walk.nil);have e:p.support=[T.v0,T.a i,T.b i j]:=rfl;have q:p.IsPath :=(by rw[D6,e];simp[G.ne_of_adj (T.ha_adj i),(T.hb_ne_v0 i j).symm,G.ne_of_adj (T.hb_adj i j)]);have hadj:G.Adj (T.b i j) T.v0:=o▸T.hc_adj i j k;have m:=e6 hE p q hadj (by simp[p]);simp[p] at m
lemma lH (T:nK G) (hE:IsEgr G 3 7 6) (t:nJ):
  (T.kH t).IsPath:=by
 cases t with
 | root=>exact Walk.IsPath.nil
 | l1 i =>
  have e:(T.kH (.l1 i)).support=[T.v0,T.a i]:=rfl;rw[D6,e];simp[G.ne_of_adj (T.ha_adj i)]
 | l2 i j =>
  have e:(T.kH (.l2 i j)).support=[T.v0,T.a i,T.b i j]:=rfl;rw[D6,e];simp[G.ne_of_adj (T.ha_adj i),(T.hb_ne_v0 i j).symm,G.ne_of_adj (T.hb_adj i j)]
 | l3 i j k =>
  have e:(T.kH (.l3 i j k)).support=[T.v0,T.a i,T.b i j,T.c i j k]:=rfl;rw[D6,e];simp[G.ne_of_adj (T.ha_adj i),(T.hb_ne_v0 i j).symm,(T.nC hE i j k).symm,G.ne_of_adj (T.hb_adj i j),(T.hc_ne_a i j k).symm,G.ne_of_adj (T.hc_adj i j k)]
lemma lR (T:nK G):∀t:nJ,
  (T.kH t).support=match t with
   | .root=>[T.v0]
   | .l1 i=>[T.v0,T.a i]
   | .l2 i j=>[T.v0,T.a i,T.b i j]
   | .l3 i j k=>[T.v0,T.a i,T.b i j,T.c i j k]
 | .root=>rfl
 | .l1 _=>rfl
 | .l2 _ _=>rfl
 | .l3 _ _ _=>rfl
lemma val_injective (T:nK G) (hE:IsEgr G 3 7 6):Function.Injective T.val:=by
 intro t1 t2 I;let q:=T.kH t1;let m:=(T.kH t2).copy rfl I.symm;have A:q.IsPath:=T.lH hE t1;have C:m.IsPath :=(by simpa [m] using T.lH hE t2);have r:q=m :=(by by_contra E;have J:=f0 hE q m A C E;have K:q.length<=3:=T.lJ t1;have L:m.length<=3 :=(by simpa [m] using T.lJ t2);omega)
 have e:(T.kH t1).support=(T.kH t2).support:=by
   have:=A7 Walk.support r
   simpa [q,m] using this
 rw[T.lR t1,T.lR t2] at e
 cases t1 <;> cases t2 <;> simp only[List.cons.injEq,J9,I4,and_false,false_and,reduceCtorEq] at e
 . rfl
 . exact A7 nJ.l1 (T.ha_inj e)
 . rcases e with⟨hi,hj⟩
   have o:=T.ha_inj hi;subst o;exact A7 (nJ.l2 _) (T.hb_inj _ hj)
 . rcases e with⟨hi,hj,N⟩
   have o:=T.ha_inj hi;subst o;have F:=T.hb_inj _ hj;subst F;exact A7 (nJ.l3 _ _) (T.hc_inj _ _ N)
lemma bVal_injective (T:nK G) (hE:IsEgr G 3 7 6):Function.Injective T.bVal:=by
 intro e m h;have h1:=T.val_injective hE (a₁:=.l3 e.1 e.2.1 e.2.2) (a₂:=.l3 m.1 m.2.1 m.2.2) h;rcases e with⟨o,q,r⟩;rcases m with⟨A,C,E⟩;cases h1
 rfl
lemma card_D (T:nK G) (hE:IsEgr G 3 7 6):T.D.card=22:=by rw[D,F8 _ (T.val_injective hE),M4,fS]
lemma B_subset_D (T:nK G):T.B⊆T.D:=by intro x e;rcases A4.mp e with⟨p,_,rfl⟩;exact A4.mpr ⟨.l3 p.1 p.2.1 p.2.2,A5 _,rfl⟩
lemma val_ne (T:nK G) (hE:IsEgr G 3 7 6) {t1 t2:nJ} (h:t1≠t2):
  T.val t1≠T.val t2 :=
 fun e=>h (T.val_injective hE e)
lemma no_edge_same_branch (T:nK G) (hE:IsEgr G 3 7 6)
   {i:Fin 3} {e o r q:Fin 2} (hadj:G.Adj (T.c i e o) (T.c i r q)):False:=by
 by_cases hj:e=r
 . subst hj;have E:o≠q:=fun h=>G.loopless.irrefl _ (h▸hadj)
   let p:G.Walk (T.c i e o) (T.c i e q):=
    Walk.cons (T.hc_adj i e o).symm (Walk.cons (T.hc_adj i e q) Walk.nil)
   have m:p.support=([.l3 i e o,.l2 i e,.l3 i e q]:List nJ).map T.val:=rfl
   have C:p.IsPath:=by
    rw[D6,m]
    exact (by simp[E]:([.l3 i e o,.l2 i e,.l3 i e q]:List nJ).Nodup).map
     (T.val_injective hE)
   have A:=e6 hE p C hadj.symm (by simp[p]);simp[p] at A
 . let p:G.Walk (T.c i e o) (T.c i r q):=
    Walk.cons (T.hc_adj i e o).symm
     (Walk.cons (T.hb_adj i e).symm (Walk.cons (T.hb_adj i r) (Walk.cons (T.hc_adj i r q) Walk.nil)))
   have m:p.support =
     ([.l3 i e o,.l2 i e,.l1 i,.l2 i r,.l3 i r q]:List nJ).map T.val:=rfl
   have C:p.IsPath:=by
    rw[D6,m]
    exact (by simp[hj]:([.l3 i e o,.l2 i e,.l1 i,.l2 i r,.l3 i r q]:List nJ).Nodup).map
     (T.val_injective hE)
   have A:=e6 hE p C hadj.symm (by simp[p]);simp[p] at A
lemma no_common_neighbor_same_branch (T:nK G) (hE:IsEgr G 3 7 6)
   {i:Fin 3} {e m o q:Fin 2} {x:Fin v}
   (h1:G.Adj (T.c i e m) x) (h2:G.Adj (T.c i o q) x)
   (R:(e,m)≠(o,q)):
   e=o/\x=T.b i e:=by
 by_cases hj:e=o
 . subst hj;refine⟨rfl,?_⟩;by_contra K;have U:m≠q:=fun h=>R (by simp[h])
   let p:G.Walk (T.c i e m) x :=
    Walk.cons (T.hc_adj i e m).symm
     (Walk.cons (T.hc_adj i e q) (Walk.cons h2 Walk.nil))
   have C:p.support=[T.c i e m,T.b i e,T.c i e q,x]:=rfl
   have L:p.IsPath:=by
    rw[D6,C];have N:T.c i e m≠T.b i e:=T.val_ne hE (t1:=.l3 i e m) (t2:=.l2 i e) (by simp)
    have O:T.c i e m≠T.c i e q :=
     T.val_ne hE (t1:=.l3 i e m) (t2:=.l3 i e q) (by simp[U])
    have P:T.b i e≠T.c i e q:=T.val_ne hE (t1:=.l2 i e) (t2:=.l3 i e q) (by simp);simp[N,O,P,G.ne_of_adj h1,Ne.symm K,G.ne_of_adj h2]
   have F:=e6 hE p L h1.symm (by simp[p]);simp[p] at F
 . exfalso
   have r:x≠T.b i e:=by
    intro J;subst J;rcases a6 (T.hb_nb i e) h2.symm with h|h|h
    . exact T.val_ne hE (t1:=.l3 i o q) (t2:=.l1 i) (by simp) h
    . exact T.val_ne hE (t1:=.l3 i o q) (t2:=.l3 i e 0) (by simp[Ne.symm hj]) h
    . exact T.val_ne hE (t1:=.l3 i o q) (t2:=.l3 i e 1) (by simp[Ne.symm hj]) h
   have A:x≠T.b i o:=by
    intro J;subst J;rcases a6 (T.hb_nb i o) h1.symm with h|h|h
    . exact T.val_ne hE (t1:=.l3 i e m) (t2:=.l1 i) (by simp) h
    . exact T.val_ne hE (t1:=.l3 i e m) (t2:=.l3 i o 0) (by simp[hj]) h
    . exact T.val_ne hE (t1:=.l3 i e m) (t2:=.l3 i o 1) (by simp[hj]) h
   have E:x≠T.a i:=by
    intro J;subst J;rcases a6 (T.ha_nb i) h1.symm with h|h|h
    . exact T.val_ne hE (t1:=.l3 i e m) (t2:=.root) (by simp) h
    . exact T.val_ne hE (t1:=.l3 i e m) (t2:=.l2 i 0) (by simp) h
    . exact T.val_ne hE (t1:=.l3 i e m) (t2:=.l2 i 1) (by simp) h
   let p:G.Walk (T.c i e m) x :=
    Walk.cons (T.hc_adj i e m).symm
     (Walk.cons (T.hb_adj i e).symm (Walk.cons (T.hb_adj i o) (Walk.cons (T.hc_adj i o q) (Walk.cons h2 Walk.nil))))
   have C:p.support=[T.c i e m,T.b i e,T.a i,T.b i o,T.c i o q,x]:=rfl
   have L:p.IsPath:=by
    rw[D6,C]
    have I:([T.c i e m,T.b i e,T.a i,T.b i o,T.c i o q]:List (Fin v)).Nodup:=by
     change ([.l3 i e m,.l2 i e,.l1 i,.l2 i o,.l3 i o q]:List nJ).map T.val
      |>.Nodup
     exact (by simp[hj]:([.l3 i e m,.l2 i e,.l1 i,.l2 i o,.l3 i o q]:List nJ).Nodup).map
      (T.val_injective hE)
    have Q:=I.concat (a:=x) (by
     simp[G.ne_of_adj h1.symm,r,E,A,G.ne_of_adj h2.symm])
    simpa using Q
   have F:=e6 hE p L h1.symm (by simp[p]);simp[p] at F
lemma at_most_one_edge_between_subbranches (T:nK G) (hE:IsEgr G 3 7 6)
   {e q:Fin 3} {o A F I m r:Fin 2}
   (h1:G.Adj (T.c e o F) (T.c q A I))
   (h2:G.Adj (T.c e o m) (T.c q A r)):
   F=m/\I=r:=by
 have hi:e≠q:=fun h=>T.no_edge_same_branch hE (h▸h1);by_cases E:F=m
 . subst E;refine⟨rfl,?_⟩;by_contra C;have ⟨_,hxb⟩:=T.no_common_neighbor_same_branch hE h1.symm h2.symm (by simp[C]);exact T.val_ne hE (t1:=.l3 e o F) (t2:=.l2 q A) (by simp) hxb
 . by_cases C:I=r
   . subst C;have ⟨_,hxb⟩:=T.no_common_neighbor_same_branch hE h1 h2 (by simp[E]);exact (T.val_ne hE (t1:=.l3 q A I) (t2:=.l2 e o) (by simp) hxb).elim
   . exfalso
     let p:G.Walk (T.b e o) (T.c e o m):=
      Walk.cons (T.hc_adj e o F)
       (Walk.cons h1 (Walk.cons (T.hc_adj q A I).symm (Walk.cons (T.hc_adj q A r) (Walk.cons h2.symm Walk.nil))))
     have J:p.support =
       ([.l2 e o,.l3 e o F,.l3 q A I,.l2 q A,.l3 q A r,.l3 e o m]:List nJ).map T.val:=rfl
     have L:p.IsPath :=(by rw[D6,J];exact (by simp[hi,Ne.symm hi,E,C]:([.l2 e o,.l3 e o F,.l3 q A I,.l2 q A,.l3 q A r,.l3 e o m]:List nJ).Nodup).map (T.val_injective hE));have K:=e6 hE p L (T.hc_adj e o m).symm (by simp[p]);simp[p] at K
lemma no_3step_same_subbranch (T:nK G) (hE:IsEgr G 3 7 6)
   {e E C r:l4}
   (J:G.Adj (T.bVal e) (T.bVal E))
   (K:G.Adj (T.bVal E) (T.bVal C))
   (L:G.Adj (T.bVal C) (T.bVal r))
   (Q:e≠C) (V:E≠r)
   (R:(e.1,e.2.1)=(r.1,r.2.1)):False:=by
 have o:e≠E:=fun h=>G.loopless.irrefl _ (h▸J);have q:E≠C:=fun h=>G.loopless.irrefl _ (h▸K);have F:C≠r:=fun h=>G.loopless.irrefl _ (h▸L);by_cases N:e=r
 . subst N;let p:G.Walk (T.bVal e) (T.bVal C):=Walk.cons J (Walk.cons K Walk.nil);have A:p.support=[e,E,C].map T.bVal:=rfl;have U:p.IsPath :=(by rw[D6,A];exact (by simp[o,Q,q]:[e,E,C].Nodup).map (T.bVal_injective hE));have I:=e6 hE p U L (by simp[p]);simp[p] at I
 . rcases Prod.mk.inj R with⟨hi,hj⟩
   have O:G.Adj (T.b e.1 e.2.1) (T.bVal e):=T.hc_adj e.1 e.2.1 e.2.2;have P:G.Adj (T.bVal r) (T.b e.1 e.2.1):=(by rw[hi,hj];exact (T.hc_adj r.1 r.2.1 r.2.2).symm)
   let p:G.Walk (T.b e.1 e.2.1) (T.bVal r):=
    Walk.cons O (Walk.cons J (Walk.cons K (Walk.cons L Walk.nil)))
   have A:p.support=[T.b e.1 e.2.1,T.bVal e,T.bVal E,T.bVal C,T.bVal r]:=rfl
   have m:∀u:l4,T.b e.1 e.2.1≠T.bVal u:=fun u =>
    T.val_ne hE (t1:=.l2 e.1 e.2.1) (t2:=.l3 u.1 u.2.1 u.2.2) (by simp)
   have U:p.IsPath:=by
    rw[D6,A]
    have W:([e,E,C,r].map T.bVal).Nodup :=
     (by simp[o,Q,N,q,V,F]:[e,E,C,r].Nodup).map
      (T.bVal_injective hE)
    rw[B5];exact⟨by simp[m],W⟩
   have I:=e6 hE p U P (by simp[p]);simp[p] at I
lemma card_cycles_v0_a_b_c (T:nK G) (hE:IsEgr G 3 7 6)
   (i:Fin 3) (j k:Fin 2):
   ((b9 G 7).filter (fun C=>s(T.v0,T.a i)∈C/\s(T.a i,T.b i j)∈C/\s(T.b i j,T.c i j k)∈C)).card =
   (Finset.univ.filter (fun p:l4=>G.Adj (T.c i j k) (T.bVal p))).card:=by
 classical
 symm
 let r:∀(p:l4),G.Adj (T.c i j k) (T.bVal p)->G.Walk T.v0 T.v0 :=
   fun p hadj =>
     Walk.cons (T.ha_adj i)
      (Walk.cons (T.hb_adj i j) (Walk.cons (T.hc_adj i j k) (Walk.cons hadj (Walk.cons (T.hc_adj p.1 p.2.1 p.2.2).symm (Walk.cons (T.hb_adj p.1 p.2.1).symm (Walk.cons (T.ha_adj p.1).symm Walk.nil))))))
 have m:∀(p:l4) (hadj:G.Adj (T.c i j k) (T.bVal p)),(r p hadj).edges =
      [s(T.v0,T.a i),s(T.a i,T.b i j),s(T.b i j,T.c i j k),s(T.c i j k,T.bVal p),s(T.bVal p,T.b p.1 p.2.1),s(T.b p.1 p.2.1,T.a p.1),s(T.a p.1,T.v0)]:=
   fun _ _=>rfl
 have O:∀(p:l4) (hadj:G.Adj (T.c i j k) (T.bVal p)),(r p hadj).IsCycle:=by
   intro p hadj;have hi:i≠p.1:=fun h=>T.no_edge_same_branch hE (h▸hadj);apply s4 _ (by simp)
   have a1:(Walk.cons (T.hb_adj i j) (Walk.cons (T.hc_adj i j k) (Walk.cons hadj (Walk.cons (T.hc_adj p.1 p.2.1 p.2.2).symm (Walk.cons (T.hb_adj p.1 p.2.1).symm (Walk.cons (T.ha_adj p.1).symm Walk.nil)))))).support =
      ([.l1 i,.l2 i j,.l3 i j k,.l3 p.1 p.2.1 p.2.2,.l2 p.1 p.2.1,.l1 p.1,.root]:List nJ).map T.val:=rfl
   rw[D6,a1];exact (by simp[hi]:([.l1 i,.l2 i j,.l3 i j k,.l3 p.1 p.2.1 p.2.2,.l2 p.1 p.2.1,.l1 p.1,.root]:List nJ).Nodup).map (T.val_injective hE)
 refine K8 (fun p hp=>(r p (A0.mp hp).2).edges.toFinset)
   ?_ ?_ ?_
 . intro p hp;have hadj:G.Adj (T.c i j k) (T.bVal p):=(A0.mp hp).2;refine A0.mpr ⟨c4.mpr ?_,?_,?_,?_⟩
   . exact g2.mpr ⟨T.v0,r p hadj,O p hadj,by rfl,rfl⟩
   . rw[B9,m];simp
   . rw[B9,m];simp
   . rw[B9,m];simp
 . intro p1 b0 K b4 b5;have h1:=(A0.mp b0).2;have h2:=(A0.mp b4).2;have P:s(T.c i j k,T.bVal p1)∈(r K h2).edges.toFinset :=(by rw[<-b5,B9,m];simp);rw[B9,m] at P;simp only[A1,A6,D8] at P;have a2:i≠K.1:=fun h=>T.no_edge_same_branch hE (h▸h2)
   have o:∀(t1 t2:nJ),t1≠.l3 i j k->t2≠.l3 i j k->s(T.c i j k,T.bVal p1)≠s(T.val t1,T.val t2):=by
     intro t1 t2 c0 c1 h;rw[G0] at h;rcases h with⟨h,_⟩|⟨h,_⟩
     . exact c0 (T.val_injective hE h.symm)
     . exact c1 (T.val_injective hE h.symm)
   rcases P with h|h|h|h|h|h|h
   . exact (o .root (.l1 i) (by simp) (by simp) h).elim
   . exact (o (.l1 i) (.l2 i j) (by simp) (by simp) h).elim
   . rw[G0] at h;rcases h with⟨h,_⟩|⟨_,h⟩
     . exact (T.val_ne hE (t1:=.l3 i j k) (t2:=.l2 i j) (by simp) h).elim
     . exact (T.val_ne hE (t1:=.l3 p1.1 p1.2.1 p1.2.2) (t2:=.l2 i j) (by simp) h).elim
   . rw[G0] at h;rcases h with⟨_,h⟩|⟨h,_⟩
     . exact T.bVal_injective hE h
     . exact (T.val_ne hE (t1:=.l3 i j k) (t2:=.l3 K.1 K.2.1 K.2.2) (by simp[a2]) h).elim
   . exact (o (.l3 K.1 K.2.1 K.2.2) (.l2 K.1 K.2.1) (by simp[Ne.symm a2])
       (by simp) h).elim
   . exact (o (.l2 K.1 K.2.1) (.l1 K.1) (by simp) (by simp) h).elim
   . exact (o (.l1 K.1) .root (by simp) (by simp) h).elim
 . intro C hC;simp only[A0,c4] at hC;have Q:(T.kH (.l3 i j k)).IsPath:=T.lH hE (.l3 i j k)
   have L:(T.kH (.l3 i j k)).edges =
      [s(T.v0,T.a i),s(T.a i,T.b i j),s(T.b i j,T.c i j k)]:=rfl
   have U:∀e∈(T.kH (.l3 i j k)).edges,e∈C:=by
     intro e he;rw[L] at he;simp only[A1,A6,D8] at he;rcases he with rfl|rfl|rfl
     . exact hC.2.1
     . exact hC.2.2.1
     . exact hC.2.2.2
   have V:(T.kH (.l3 i j k)).length=3:=rfl
   obtain⟨q,R,_,c2,a3⟩ :=
     o5 (T.kH (.l3 i j k)) Q (by rw[V];decide) hC.1 U
   have W:q.length=4 :=(by omega);obtain⟨z1,z2,z3,h1,h2,h3,h4,rfl⟩:=fG q W;have A:z3∈G.neighborFinset T.v0:=(G.mem_neighborFinset _ _).mpr h4.symm;rw[T.hv0_nb] at A
   have X:∃i':Fin 3,z3=T.a i':=by
     simp only[B4,A8] at A;rcases A with rfl|rfl|rfl
     . exact⟨0,rfl⟩
     . exact⟨1,rfl⟩
     . exact⟨2,rfl⟩
   obtain⟨i',rfl⟩:=X
   have Y:(Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).support =
      [T.c i j k,z1,z2,T.a i',T.v0]:=rfl
   have E:=R.support_nodup;rw[Y] at E;have J:z2≠T.v0 :=(by simp at E;exact E.2.2.1.2);have N:z1≠T.a i' :=(by simp at E;exact E.2.1.2.1);have F:z2∈G.neighborFinset (T.a i'):=(G.mem_neighborFinset _ _).mpr h3.symm;rw[T.ha_nb i'] at F
   have Z:∃j':Fin 2,z2=T.b i' j':=by
     simp only[B4,A8] at F;rcases F with h|rfl|rfl
     . exact (J h).elim
     . exact⟨0,rfl⟩
     . exact⟨1,rfl⟩
   obtain⟨j',rfl⟩:=Z;have I:z1∈G.neighborFinset (T.b i' j'):=(G.mem_neighborFinset _ _).mpr h2.symm;rw[T.hb_nb i' j'] at I
   have a0:∃k':Fin 2,z1=T.c i' j' k':=by
     simp only[B4,A8] at I;rcases I with h|rfl|rfl
     . exact (N h).elim
     . exact⟨0,rfl⟩
     . exact⟨1,rfl⟩
   obtain⟨k',rfl⟩:=a0;refine⟨(i',j',k'),A0.mpr ⟨A5 _,h1⟩,?_⟩;rw[<-a3];rfl
def degB (T:nK G) (i:Fin 3) (j k:Fin 2):ℕ :=
 (Finset.univ.filter (fun p:l4=>G.Adj (T.c i j k) (T.bVal p))).card
lemma mR (T:nK G) (hE:IsEgr G 3 7 6) (i:Fin 3) (j k:Fin 2):
  T.degB i j k<=2:=by
 let S:=Finset.univ.filter (fun p:l4=>G.Adj (T.c i j k) (T.bVal p));have e:V0 T.bVal (S:Set l4):=fun _ _ _ _ h=>T.bVal_injective hE h;have q:S.card=(S.image T.bVal).card:=(K5 e).symm;have m:S.image T.bVal⊆(G.neighborFinset (T.c i j k)).erase (T.b i j):=(by intro x C;rcases A4.mp C with⟨p,E,rfl⟩;refine D5.mpr ⟨?_,(G.mem_neighborFinset _ _).mpr (A0.mp E).2⟩;exact T.val_ne hE (t1:=.l3 p.1 p.2.1 p.2.2) (t2:=.l2 i j) (by simp))
 have o:T.b i j∈G.neighborFinset (T.c i j k):=
  (G.mem_neighborFinset _ _).mpr (T.hc_adj i j k).symm
 have r:((G.neighborFinset (T.c i j k)).erase (T.b i j)).card=2 :=(by rw[G8 o,G.card_neighborFinset_eq_degree,hE.1]);have A:=C8 m;change S.card<=2;omega
lemma lemma13 (T:nK G) (hE:IsEgr G 3 7 6) (i:Fin 3) (j:Fin 2):
  (T.degB i j 0=2/\T.degB i j 1=1)\/(T.degB i j 0=1/\T.degB i j 1=2):=by
 classical
 have r:((b9 G 7).filter (fun C=>s(T.v0,T.a i)∈C/\s(T.a i,T.b i j)∈C)).card=3 :=
  u7 (t:=3) hE (T.ha_adj i) (T.hb_adj i j) (T.hb_ne_v0 i j).symm
 let S:=(b9 G 7).filter (fun C=>s(T.v0,T.a i)∈C/\s(T.a i,T.b i j)∈C);let S0:=S.filter (fun C=>s(T.b i j,T.c i j 0)∈C);let S1:=S.filter (fun C=>s(T.b i j,T.c i j 1)∈C)
 have o:Disjoint S0 S1:=by
  rw[M0];intro C e I h1;have A:=c4.mp (A0.mp e).1;have q:=(A0.mp e).2.2;rcases e8 hE (T.hb_adj i j) (T.hb_nb i j)
     (T.hc_ne_a i j 0).symm (T.hc_ne_a i j 1).symm
     (fun h=>by have:=T.hc_inj i j h;contradiction) A q with
    ⟨_,hn1⟩|⟨_,hn0⟩
  . exact hn1 h1
  . exact hn0 I
 have m:S0∪S1=S:=by
  ext C
  simp only[S0,S1,G7,A0];constructor
  . rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  . intro e;have A:=c4.mp (A0.mp e).1;have q:=(A0.mp e).2.2;rcases e8 hE (T.hb_adj i j) (T.hb_nb i j)
      (T.hc_ne_a i j 0).symm (T.hc_ne_a i j 1).symm
      (fun h=>by have:=T.hc_inj i j h;contradiction) A q with
     ⟨I,_⟩|⟨h1,_⟩
    . exact B8 ⟨e,I⟩
    . exact B7 ⟨e,h1⟩
 have J:S0.card+S1.card=3 :=(by rw[<-E1 o,m];exact r)
 have E:S0.card=T.degB i j 0:=by
  have:S0=(b9 G 7).filter
     (fun C=>s(T.v0,T.a i)∈C/\s(T.a i,T.b i j)∈C/\s(T.b i j,T.c i j 0)∈C):=by
    ext C;simp[S0,S,and_assoc]
  rw[this];exact T.card_cycles_v0_a_b_c hE i j 0
 have F:S1.card=T.degB i j 1:=by
  have:S1=(b9 G 7).filter
     (fun C=>s(T.v0,T.a i)∈C/\s(T.a i,T.b i j)∈C/\s(T.b i j,T.c i j 1)∈C):=by
    ext C;simp[S1,S,and_assoc]
  rw[this];exact T.card_cycles_v0_a_b_c hE i j 1
 have K:=T.mR hE i j 0;have L:=T.mR hE i j 1;omega
def jU (T:nK G):nK G where
 v0:=T.v0
 a:=T.a
 b:=T.b
 c i j k:=if T.degB i j 0=2 then T.c i j k else T.c i j (k+1)
 ha_adj:=T.ha_adj
 ha_inj:=T.ha_inj
 hv0_nb:=T.hv0_nb
 hb_adj:=T.hb_adj
 hb_ne_v0:=T.hb_ne_v0
 hb_inj:=T.hb_inj
 ha_nb:=T.ha_nb
 hc_adj i j k:=by split_ifs <;> exact T.hc_adj i j _
 hc_ne_a i j k:=by split_ifs <;> exact T.hc_ne_a i j _
 hc_inj i j k1 k2 h:=by
  split_ifs at h
  . exact T.hc_inj i j h
  . have:=T.hc_inj i j h
    fin_cases k1 <;> fin_cases k2 <;> simp_all
 hb_nb i j:=by
  split_ifs
  . exact T.hb_nb i j
  . rw[T.hb_nb i j];ext x;simp;tauto
lemma mG (T:nK G):T.jU.B=T.B:=by
 ext x
 simp only[B,bVal,A4,A5,J9];constructor
 . rintro⟨⟨i,j,k⟩,rfl⟩;dsimp[jU];split_ifs
   . exact⟨(i,j,k),rfl⟩
   . exact⟨(i,j,k+1),rfl⟩
 . rintro⟨⟨i,j,k⟩,rfl⟩;by_cases h:T.degB i j 0=2
   . exact⟨(i,j,k),by simp[jU,h]⟩
   . exact⟨(i,j,k+1),by simp[jU,h,r0]⟩
lemma kW (T:nK G) (hE:IsEgr G 3 7 6) (i:Fin 3) (j:Fin 2):
   T.jU.degB i j 0=2:=by
 let T':=T.jU
 have m:∀u,(Finset.univ.filter (fun p:l4=>G.Adj u (T'.bVal p))).card =
    (Finset.univ.filter (fun p:l4=>G.Adj u (T.bVal p))).card:=by
   intro u
   have h1:(Finset.univ.filter (fun p:l4=>G.Adj u (T'.bVal p))).card =
     (T'.B.filter (G.Adj u)).card:=by
    have e:(Finset.univ.filter (fun p:l4=>G.Adj u (T'.bVal p))).image T'.bVal =
      T'.B.filter (G.Adj u):=by
     ext x
     simp only[A4,A0,A5,J9,B];exact⟨fun ⟨p,hp,hx⟩=>⟨⟨p,hx⟩,hx▸hp⟩,fun ⟨⟨p,hx⟩,hp⟩=>⟨p,hx.symm▸hp,hx⟩⟩
    rw[<-e,F8 _ (T'.bVal_injective hE)]
   have h2:(Finset.univ.filter (fun p:l4=>G.Adj u (T.bVal p))).card =
     (T.B.filter (G.Adj u)).card:=by
    have e:(Finset.univ.filter (fun p:l4=>G.Adj u (T.bVal p))).image T.bVal =
      T.B.filter (G.Adj u):=by
     ext x
     simp only[A4,A0,A5,J9,B];exact⟨fun ⟨p,hp,hx⟩=>⟨⟨p,hx⟩,hx▸hp⟩,fun ⟨⟨p,hx⟩,hp⟩=>⟨p,hx.symm▸hp,hx⟩⟩
    rw[<-e,F8 _ (T.bVal_injective hE)]
   rw[h1,h2,T.mG]
 change (Finset.univ.filter (fun p:l4=>G.Adj (T'.c i j 0) (T'.bVal p))).card=2;rw[m];dsimp[T',jU];split_ifs with h
 . exact h
 . rcases T.lemma13 hE i j with⟨o,_⟩|⟨_,h1⟩
   . exact (h o).elim
   . exact h1
lemma lS (T:nK G) (hE:IsEgr G 3 7 6) (i:Fin 3) (j:Fin 2):
  T.jU.degB i j 1=1:=by
 rcases T.jU.lemma13 hE i j with⟨_,h1⟩|⟨e,_⟩
 . exact h1
 . have:=T.kW hE i j;omega
end nK
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
structure nH (G:SimpleGraph (Fin v)) [DecidableRel G.Adj] where
 T:nK G
 hconn:G.Connected
 hE:IsEgr G 3 7 6
 hEven:∀i j,T.degB i j 0=2
 hOdd:∀i j,T.degB i j 1=1
lemma fU (hconn:G.Connected) (hE:IsEgr G 3 7 6) (e:0<v):Nonempty (nH G):=by obtain⟨T⟩:=fT hE e;exact⟨⟨T.jU,hconn,hE,fun i j=>T.kW hE i j,fun i j=>T.lS hE i j⟩⟩
namespace nH
def ev (C:nH G) (s:c9):Fin v:=C.T.c s.1 s.2 0
def od (C:nH G) (s:c9):Fin v:=C.T.c s.1 s.2 1
def jK (C:nH G) (u w:l4):Prop:=G.Adj (C.T.bVal u) (C.T.bVal w)
instance (C:nH G):DecidableRel C.jK:=fun u w=>inferInstanceAs (Decidable (G.Adj _ _))
def kJ (C:nH G) (u:l4):Finset l4:=Finset.univ.filter (fun w=>C.jK u w)
lemma nD (C:nH G) {u w:l4} (h:C.jK u w):u≠w :=
 fun e=>G.loopless.irrefl _ (e▸h)
lemma kI (C:nH G) {u w:l4} (h:C.jK u w):u.1≠w.1:=by
 rcases u with⟨e,m,o⟩
 rcases w with⟨q,r,A⟩
 intro hi;dsimp only at hi;subst hi;exact C.T.no_edge_same_branch C.hE h
lemma kN (C:nH G) {e o m:l4}
  (r:C.jK e o) (A:C.jK o m) (E:e≠m):e.1≠m.1:=by
 intro hi
 have q:(e.2.1,e.2.2)≠(m.2.1,m.2.2):=by
  intro F;apply E;rcases e with⟨J,K,L⟩;rcases m with⟨N,O,P⟩;simp only at hi F;rcases Prod.mk.inj F with⟨hj,I⟩;subst hi;subst hj;subst I;rfl
 have ⟨_,hxb⟩:=C.T.no_common_neighbor_same_branch C.hE r (hi▸A.symm) q;exact C.T.val_ne C.hE (t1:=.l3 o.1 o.2.1 o.2.2) (t2:=.l2 e.1 e.2.1) (by simp) hxb
lemma kO (C:nH G) (s:c9):(C.kJ (s.1,s.2,0)).card=2 :=
 C.hEven s.1 s.2
lemma lK (C:nH G) (s:c9):(C.kJ (s.1,s.2,1)).card=1 :=
 C.hOdd s.1 s.2
lemma kF (C:nH G):Function.Injective C.od:=by
 intro e m h;have h1:=C.T.bVal_injective C.hE (a₁:=(e.1,e.2,1)) (a₂:=(m.1,m.2,1)) h;rcases e with⟨o,q⟩;rcases m with⟨r,A⟩;cases h1
 rfl
lemma lW (C:nH G) (s:c9):
  ∃w:l4,C.jK (s.1,s.2,1) w /\ ∀w',C.jK (s.1,s.2,1) w'->w'=w:=by
 have e:(C.kJ (s.1,s.2,1)).card=1:=C.lK s;rw[L6] at e;obtain⟨w,q⟩:=e;refine⟨w,?_,?_⟩
 . have m:w∈C.kJ (s.1,s.2,1):=(by rw[q];simp);exact (A0.mp m).2
 . intro w' o;have m:w'∈C.kJ (s.1,s.2,1):=A0.mpr ⟨A5 _,o⟩;rw[q,A8] at m;exact m
noncomputable def jV (C:nH G) (s:c9):l4:=(C.lW s).choose
lemma lD (C:nH G) (s:c9):C.jK (s.1,s.2,1) (C.jV s):=
 (C.lW s).choose_spec.1
lemma mM (C:nH G) (s:c9) {w:l4} (e:C.jK (s.1,s.2,1) w):
  w=C.jV s :=
 (C.lW s).choose_spec.2 w e
lemma kZ (C:nH G) (s:c9) {x:Fin v} (I:G.Adj (C.ev s) x):
  x=C.T.b s.1 s.2 \/ ∃w:l4,x=C.T.bVal w/\C.jK (s.1,s.2,0) w:=by
 let S:=insert (C.T.b s.1 s.2) ((C.kJ (s.1,s.2,0)).image C.T.bVal);have e:C.T.b s.1 s.2∉(C.kJ (s.1,s.2,0)).image C.T.bVal :=(by intro F;rcases A4.mp F with⟨w,_,r⟩;exact C.T.val_ne C.hE (t1:=.l3 w.1 w.2.1 w.2.2) (t2:=.l2 s.1 s.2) (by simp) r);have m:S.card=3 :=(by rw[D0 e,F8 _ (C.T.bVal_injective C.hE),C.kO s])
 have o:S⊆G.neighborFinset (C.ev s):=by
  intro y E;simp only[S,B4,A4] at E;rw[G.mem_neighborFinset];rcases E with rfl|⟨w,r,rfl⟩
  . exact (C.T.hc_adj s.1 s.2 0).symm
  . exact (A0.mp r).2
 have A:S=G.neighborFinset (C.ev s):=
  E5 o (by rw[G.card_neighborFinset_eq_degree,C.hE.1,m])
 have q:x∈S:=A.symm▸(G.mem_neighborFinset _ _).mpr I;simp only[S,B4,A4] at q;rcases q with rfl|⟨w,r,rfl⟩
 . exact B8 rfl
 . exact B7 ⟨w,rfl,(A0.mp r).2⟩
lemma lX (C:nH G) (s:c9):
  ∃x:Fin v,G.Adj (C.od s) x/\x∉C.T.D/\G.neighborFinset (C.od s)={C.T.b s.1 s.2,C.T.bVal (C.jV s),x}:=by
 obtain⟨P,Q,h1,h2,K,L,E,r⟩ :=
  g3 C.hE (C.T.hc_adj s.1 s.2 1).symm
 have o:G.Adj (C.od s) (C.T.bVal (C.jV s)):=C.lD s
 have m:C.T.bVal (C.jV s)≠C.T.b s.1 s.2 :=
  C.T.val_ne C.hE (t1:=.l3 (C.jV s).1 (C.jV s).2.1 (C.jV s).2.2)
    (t2:=.l2 s.1 s.2) (by simp)
 have F:∃x:Fin v,G.Adj (C.od s) x/\x≠C.T.b s.1 s.2/\x≠C.T.bVal (C.jV s)/\G.neighborFinset (C.od s)={C.T.b s.1 s.2,C.T.bVal (C.jV s),x}:=by
  rcases a6 r o with h|h|h
  . exact (m h).elim
  . exact⟨Q,h2,L.symm,h▸E.symm,h▸r⟩
  . refine⟨P,h1,K.symm,h▸E,?_⟩;change G.neighborFinset (C.T.c s.1 s.2 1)=_;rw[r,<- h]
    ext z
    simp only[B4,A8]
    tauto
 obtain⟨x,e,N,O,A⟩:=F;refine⟨x,e,?_,A⟩;intro J;rcases A4.mp J with⟨t,_,rfl⟩
 cases t with
 | root =>
  rcases a6 C.T.hv0_nb e.symm with h|h|h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l1 0) (by simp) h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l1 1) (by simp) h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l1 2) (by simp) h
 | l1 i =>
  rcases a6 (C.T.ha_nb i) e.symm with h|h|h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.root) (by simp) h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l2 i 0) (by simp) h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l2 i 1) (by simp) h
 | l2 i j =>
  rcases a6 (C.T.hb_nb i j) e.symm with h|h|h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l1 i) (by simp) h
  . exact C.T.val_ne C.hE (t1:=.l3 s.1 s.2 1) (t2:=.l3 i j 0) (by simp) h
  . have I:=C.T.val_injective C.hE (a₁:=.l3 s.1 s.2 1) (a₂:=.l3 i j 1) h;cases I;exact N rfl
 | l3 i j k =>
  have q:(i,j,k)=C.jV s:=C.mM s e;exact O (A7 C.T.bVal q)
noncomputable def lY (C:nH G) (s:c9):Fin v:=(C.lX s).choose
lemma lP (C:nH G) (s:c9):G.Adj (C.od s) (C.lY s):=
 (C.lX s).choose_spec.1
lemma kA (C:nH G) (s:c9):C.lY s∉C.T.D :=
 (C.lX s).choose_spec.2.1
lemma nE (C:nH G) (s:c9):
  G.neighborFinset (C.od s)={C.T.b s.1 s.2,C.T.bVal (C.jV s),C.lY s}:=
 (C.lX s).choose_spec.2.2
lemma jW (C:nH G) {u x:Fin v} (o:u∈C.T.D) (e:x∉C.T.D)
  (m:G.Adj u x):∃s:c9,u=C.od s/\x=C.lY s:=by
 rcases A4.mp o with⟨t,_,rfl⟩
 cases t with
 | root =>
  exfalso;rcases a6 C.T.hv0_nb m with rfl|rfl|rfl
  . exact e (A4.mpr ⟨.l1 0,A5 _,rfl⟩)
  . exact e (A4.mpr ⟨.l1 1,A5 _,rfl⟩)
  . exact e (A4.mpr ⟨.l1 2,A5 _,rfl⟩)
 | l1 i =>
  exfalso;rcases a6 (C.T.ha_nb i) m with rfl|rfl|rfl
  . exact e (A4.mpr ⟨.root,A5 _,rfl⟩)
  . exact e (A4.mpr ⟨.l2 i 0,A5 _,rfl⟩)
  . exact e (A4.mpr ⟨.l2 i 1,A5 _,rfl⟩)
 | l2 i j =>
  exfalso;rcases a6 (C.T.hb_nb i j) m with rfl|rfl|rfl
  . exact e (A4.mpr ⟨.l1 i,A5 _,rfl⟩)
  . exact e (A4.mpr ⟨.l3 i j 0,A5 _,rfl⟩)
  . exact e (A4.mpr ⟨.l3 i j 1,A5 _,rfl⟩)
 | l3 i j k =>
  fin_cases k
  . exfalso;rcases C.kZ (i,j) m with rfl|⟨w,rfl,_⟩
    . exact e (A4.mpr ⟨.l2 i j,A5 _,rfl⟩)
    . exact e (C.T.B_subset_D (A4.mpr ⟨w,A5 _,rfl⟩))
  . refine⟨(i,j),rfl,?_⟩;rcases a6 (C.nE (i,j)) m with rfl|rfl|rfl
    . exact (e (A4.mpr ⟨.l2 i j,A5 _,rfl⟩)).elim
    . exact (e (C.T.B_subset_D (A4.mpr ⟨C.jV (i,j),A5 _,rfl⟩))).elim
    . rfl
lemma mH (C:nH G) {A U V:c9}
  (e3:A≠U) (f1:A≠V) (f2:U≠V)
  (W:C.lY A=C.lY U) (X:C.lY A=C.lY V):False:=by
 let x:=C.lY A;have E:x∉C.T.D:=C.kA A;have F:G.Adj x (C.od A):=(C.lP A).symm;have I:G.Adj x (C.od U):=(W▸C.lP U).symm;have J:G.Adj x (C.od V):=(X▸C.lP V).symm
 have q:G.neighborFinset x={C.od A,C.od U,C.od V}:=by
  have K:({C.od A,C.od U,C.od V}: Finset (Fin v))⊆G.neighborFinset x:=by
    intro y hy;simp only[B4,A8] at hy;rw[G.mem_neighborFinset];rcases hy with rfl|rfl|rfl
    . exact F
    . exact I
    . exact J
  have a2:({C.od A,C.od U,C.od V}: Finset (Fin v)).card=3:=by
    rw[D0,C5]
    . exact C.kF.ne f2
    . simp[C.kF.ne e3,C.kF.ne f1]
  exact (E5 K (by rw[G.card_neighborFinset_eq_degree,C.hE.1,a2])).symm
 let S:Finset (Fin v):=insert x C.T.D;have L:S.card=23 :=(by rw[D0 E,C.T.card_D C.hE]);let R:Finset c9:=(Finset.univ:Finset c9) \ {A,U,V};have N:R.card=3 :=(by have K:({A,U,V}: Finset c9)⊆Finset.univ:=Finset.subset_univ _;have h3:({A,U,V}: Finset c9).card=3 :=(by rw[D0,C5 f2];simp[e3,f1]);rw[Finset.card_sdiff_of_subset K,M4];have h6:Fintype.card c9=6 :=(by decide);omega)
 have O:c8 G S=R.image (fun s=>s(C.od s,C.lY s)):=by
  ext e
  simp only[S,R,d5,A4,Finset.mem_sdiff,A5,J9,B4,A8];constructor
  . rintro⟨c2,u,h0,y,d0,rfl⟩;have o:y∉C.T.D:=fun h=>d0 (B7 h);have m:y≠x:=fun h=>d0 (B8 h)
    have Y:u∈C.T.D:=by
      rcases h0 with rfl|j0
      . exfalso
        rcases a6 q c2 with rfl|rfl|rfl <;>
         exact o (A4.mpr ⟨.l3 _ _ 1,A5 _,rfl⟩)
      . exact j0
    obtain⟨s,rfl,rfl⟩:=C.jW Y o c2;refine⟨s,?_,rfl⟩;rintro (rfl|rfl|rfl)
    . exact m rfl
    . exact m W.symm
    . exact m X.symm
  . rintro⟨s,b4,rfl⟩;refine⟨C.lP s,C.od s,B7 (A4.mpr ⟨.l3 s.1 s.2 1,A5 _,rfl⟩),C.lY s,?_,rfl⟩;rintro (h4|h5)
    . have P:C.od s∈G.neighborFinset x :=
        (G.mem_neighborFinset _ _).mpr (h4▸(C.lP s).symm)
      rw[q] at P;simp only[B4,A8] at P;rcases P with h|h|h
      . exact b4 (B8 (C.kF h))
      . exact b4 (B7 (B8 (C.kF h)))
      . exact b4 (B7 (B7 (C.kF h)))
    . exact C.kA s h5
 have b5:V0 (fun s=>s(C.od s,C.lY s)) (R:Set c9):=by
  intro q1 _ q2 _ a1;rw[G0] at a1;rcases a1 with⟨h,_⟩|⟨h,_⟩
  . exact C.kF h
  . exact (C.kA q2 (h▸A4.mpr ⟨.l3 q1.1 q1.2 1,A5 _,rfl⟩)).elim
 have r:(c8 G S).card=3 :=(by rw[O,K5 b5,N]);have a3:S.Nonempty:=⟨x,by simp[S]⟩;have Z:Sᶜ.Nonempty :=(by obtain⟨e,he⟩:=J8.mp (by omega:0<(c8 G S).card);obtain⟨_,_,_,y,hy,_⟩:=d5.mp he;exact⟨y,L5.mpr hy⟩)
 have a0:∀u1 u2 y1 y2:Fin v,u1∈S->u2∈S->y1∉S->y2∉S->s(u1,y1)∈c8 G S->s(u2,y2)∈c8 G S->s(u1,y1)≠s(u2,y2)->u1≠u2:=by
  intro u1 u2 y1 y2 h7 j1 d1 i0 e0 i1 i2 a1;subst a1
  have Q:u1∈C.T.D:=by
    rcases B4.mp h7 with rfl|hD
    . exfalso;have hG:=(d5.mp e0).1
      rcases a6 q hG with rfl|rfl|rfl <;>
        exact d1 (R9 (A4.mpr ⟨.l3 _ _ 1,A5 _,rfl⟩))
    . exact hD
  obtain⟨q1,e1,rfl⟩:=C.jW Q (fun h=>d1 (R9 h))
    (d5.mp e0).1
  obtain⟨q2,e2,rfl⟩:=C.jW Q (fun h=>i0 (R9 h))
    (d5.mp i1).1
  have hq:q1=q2:=C.kF (e1.symm.trans e2);subst hq;exact i2 rfl
 obtain⟨u,_,i3,_⟩ :=
  aH C.hconn C.hE (B8 ⟨rfl,by decide⟩) a3 Z r a0
 have b0:v=24 :=(by have c0:=P5 S;rw[L4,L,i3,T2] at c0;omega);have c1:=z9 C.hE;rw[b0] at c1;omega
lemma mN (C:nH G) (F:c9->c9)
   (b0:∀s,F s≠s) (q3:∀s,F (F s)=s) (b4:∀s,C.lY (F s)=C.lY s):
   False:=by
 let X:Finset (Fin v):=Finset.univ.image C.lY
 have b5:∀x∈X,(Finset.univ.filter (fun s:c9=>C.lY s=x)).card=2:=by
   intro x hx;rcases A4.mp hx with⟨m,_,rfl⟩
   have J:Finset.univ.filter (fun s:c9=>C.lY s=C.lY m)={m,F m}:=by
    ext s
    simp only[A0,A5,J9,B4,A8];constructor
    . intro hs;by_contra V
      push Not at V
      exact C.mH (b0 m).symm V.1.symm V.2.symm
       (b4 m).symm hs.symm
    . rintro (rfl|rfl)
      . rfl
      . exact b4 m
   rw[J,C5 (b0 m).symm]
 have A:X.card=3:=by
   have Q:(Finset.univ:Finset c9).card =
      ∑ x∈X,(Finset.univ.filter (fun s:c9=>C.lY s=x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun s _=>O2 C.lY (A5 s))
   have h6:(Finset.univ:Finset c9).card=6:=by decide
   have p2 : ∑ x∈X,(Finset.univ.filter (fun s:c9=>C.lY s=x)).card=2*X.card:=by
    calc ∑ x∈X,(Finset.univ.filter (fun s:c9=>C.lY s=x)).card
       = ∑ _x∈X,2:=J3 rfl (fun x hx=>b5 x hx)
      _=X.card*2:=by simp
      _=2*X.card:=by ring
   omega
 have f2:Disjoint C.T.D X :=(by rw[Q8];intro x hx;rcases A4.mp hx with⟨s,_,rfl⟩;exact C.kA s);let S:Finset (Fin v):=C.T.D∪X;have E:S.card=25 :=(by rw[E1 f2,C.T.card_D C.hE,A])
 have K:∀u∈C.T.D,∀y,G.Adj u y->y∈S:=by
   intro u hu y h5;by_cases j0:y∈C.T.D
   . exact C7 X j0
   . obtain⟨s,_,rfl⟩:=C.jW hu j0 h5;exact F0 C.T.D (O2 C.lY (A5 s))
 have o:∀x∈X,∀y1 y2,y1∉S->y2∉S->G.Adj x y1->G.Adj x y2->y1=y2:=by
   intro x hx y1 y2 P U h1 h2;rcases A4.mp hx with⟨m,_,rfl⟩;have k1:G.Adj (C.lY m) (C.od m):=(C.lP m).symm;have k2:G.Adj (C.lY m) (C.od (F m)):=(b4 m▸C.lP (F m)).symm;have h0:C.od m≠C.od (F m):=C.kF.ne (b0 m).symm;obtain⟨w1,w2,q4,q5,q0,q1,q2,i1⟩:=g3 C.hE k1
   have h4:∃z:Fin v,G.neighborFinset (C.lY m)={C.od m,C.od (F m),z}:=by
    rcases a6 i1 k2 with h|h|h
    . exact (h0 h.symm).elim
    . exact⟨w2,h▸i1⟩
    . refine⟨w1,?_⟩;rw[i1,<- h];exact A7 (insert (C.od m)) (Finset.pair_comm w1 (C.od (F m)))
   obtain⟨z,a3⟩:=h4
   have c0:y1=z:=by
    rcases a6 a3 h1 with rfl|rfl|rfl
    . exact (P (C7 X (A4.mpr ⟨.l3 m.1 m.2 1,A5 _,rfl⟩))).elim
    . exact (P (C7 X (A4.mpr ⟨.l3 (F m).1 (F m).2 1,A5 _,rfl⟩))).elim
    . rfl
   have c1:y2=z:=by
    rcases a6 a3 h2 with rfl|rfl|rfl
    . exact (U (C7 X (A4.mpr ⟨.l3 m.1 m.2 1,A5 _,rfl⟩))).elim
    . exact (U (C7 X (A4.mpr ⟨.l3 (F m).1 (F m).2 1,A5 _,rfl⟩))).elim
    . rfl
   exact c0.trans c1.symm
 have q:∀u y,u∈S->y∉S->G.Adj u y->u∈X:=by
   intro u y hu hy h5;rcases G7.mp hu with p0|p1
   . exact (hy (K u p0 y h5)).elim
   . exact p1
 have W:(c8 G S).card<=3:=by
   have r:∀e:Sym2 (Fin v),e∈c8 G S -> ∃u∈X,∃y,y∉S/\G.Adj u y/\e=s(u,y):=(by intro e he;obtain⟨j3,u,m3,y,k0,rfl⟩:=d5.mp he;exact⟨u,q u y m3 k0 j3,y,k0,j3,rfl⟩)
   let f:Sym2 (Fin v)->Fin v:=fun e =>
    if h:e∈c8 G S then (r e h).choose else C.T.v0
   have Y:Set.MapsTo f (c8 G S:Set (Sym2 (Fin v))) (X:Set (Fin v)):=(by intro e he;have j1:e∈c8 G S:=he;simp only[f,E6 j1];exact (r e j1).choose_spec.1);have c2:V0 f (c8 G S:Set (Sym2 (Fin v))):=(by intro e1 h7 e2 i0 J;have e3:e1∈c8 G S:=h7;have f1:e2∈c8 G S:=i0;simp only[f,E6 e3,E6 f1] at J;obtain⟨a2,y1,P,i2,d1⟩:=(r e1 e3).choose_spec;obtain⟨_,y2,U,i3,e0⟩:=(r e2 f1).choose_spec;have L:y1=y2:=o _ a2 y1 y2 P U i2 (J▸i3);rw[d1,e0,J,L]);rw[<-A];exact V9 f Y c2
 have Z:S.Nonempty:=⟨C.T.v0,C7 X (A4.mpr ⟨.root,A5 _,rfl⟩)⟩;by_cases I:Sᶜ = ∅
 . have N:v=25:=by
    have Q:=P5 S;rw[L4,E,I,Finset.card_empty] at Q;omega
   have a0:=z9 C.hE;rw[N] at a0;omega
 . have R:Sᶜ.Nonempty:=R1.mpr I
   have a1:3<=(c8 G S).card :=
    cB C.hconn C.hE (B8 ⟨rfl,by decide⟩) Z R
   have O:(c8 G S).card=3:=le_antisymm W a1;have d0:∀u1 u2 y1 y2:Fin v,u1∈S->u2∈S->y1∉S->y2∉S->s(u1,y1)∈c8 G S->s(u2,y2)∈c8 G S->s(u1,y1)≠s(u2,y2)->u1≠u2 :=(by intro u1 u2 y1 y2 m1 _ P U h7 i0 m2 J;subst J;have j2:=(d5.mp h7).1;have k3:=(d5.mp i0).1;have a2:=q u1 y1 m1 P j2;have L:=o u1 a2 y1 y2 P U j2 k3;exact m2 (by rw[L]))
   obtain⟨u,_,n2,_⟩ :=
    aH C.hconn C.hE (B8 ⟨rfl,by decide⟩) Z R O d0
   have N:v=26 :=(by have Q:=P5 S;rw[L4,E,n2,T2] at Q;omega);have a0:=z9 C.hE;rw[N] at a0;omega
lemma mT (C:nH G) (i:Fin 3) (j:Fin 2):
   (∃(p1 p2:l4) (E:Fin 2),C.jK (i,j,0) p1/\C.jK p1 p2/\C.jK p2 (i,j+1,E)/\([(i,j,0),p1,p2,(i,j+1,E)]:List l4).Nodup) \/
   (∃s':c9,C.jK (i,j,0) (s'.1,s'.2,1)/\C.lY s'=C.lY (i,j+1)):=by
 classical
 let w:=C.ev (i,j);let x:=C.T.b i j;let y:=C.T.a i;let z:=C.T.b i (j+1)
 have e3:((b9 G 7).filter (fun o=>s(w,x)∈o/\s(x,y)∈o)).card=3 :=
   u7 (t:=3) C.hE (C.T.hc_adj i j 0).symm (C.T.hb_adj i j).symm (C.T.hc_ne_a i j 0)
 let S:=(b9 G 7).filter (fun o=>s(w,x)∈o/\s(x,y)∈o);let Sv0:=S.filter (fun o=>s(y,C.T.v0)∈o);let Sz:=S.filter (fun o=>s(y,z)∈o)
 have L:G.neighborFinset y={x,C.T.v0,z}:=by
   rw[C.T.ha_nb i]
   ext u
   fin_cases j <;> simp <;> tauto
 have b0:Disjoint Sv0 Sz:=by
   rw[M0];intro o m h1 h2;have hC:=c4.mp (A0.mp m).1;have b4:=(A0.mp m).2.2;rcases e8 C.hE (C.T.hb_adj i j).symm L
      (C.T.hb_ne_v0 i j) (C.T.hb_inj i |>.ne (n0 j).symm)
      (C.T.hb_ne_v0 i (j+1)).symm hC b4 with⟨_,hnz⟩|⟨_,hnv⟩
   . exact hnz h2
   . exact hnv h1
 have X:Sv0∪Sz=S:=by
   ext o
   simp only[Sv0,Sz,G7,A0];constructor
   . rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
   . intro m;have hC:=c4.mp (A0.mp m).1;have b4:=(A0.mp m).2.2;rcases e8 C.hE (C.T.hb_adj i j).symm L
       (C.T.hb_ne_v0 i j) (C.T.hb_inj i |>.ne (n0 j).symm)
       (C.T.hb_ne_v0 i (j+1)).symm hC b4 with⟨hv0,_⟩|⟨hz,_⟩
     . exact B8 ⟨m,hv0⟩
     . exact B7 ⟨m,hz⟩
 have b5:Sv0.card=2:=by
   have f1:Sv0=(b9 G 7).filter
      (fun o=>s(C.T.v0,C.T.a i)∈o/\s(C.T.a i,C.T.b i j)∈o/\s(C.T.b i j,C.T.c i j 0)∈o):=by
     ext o
     simp only[Sv0,S,w,x,y,ev,A0];constructor
     . rintro⟨⟨h1,h2,h3⟩,h4⟩;exact⟨h1,by rwa[C9],by rwa[C9],by rwa[C9]⟩
     . rintro⟨h1,h2,h3,h4⟩;exact⟨⟨h1,by rwa[C9],by rwa[C9]⟩,by rwa[C9]⟩
   rw[f1,C.T.card_cycles_v0_a_b_c C.hE i j 0];exact C.hEven i j
 have d1:Sz.card=1 :=(by have i2:Sv0.card+Sz.card=3 :=(by rw[<-E1 b0,X];exact e3);omega);obtain⟨o,m⟩:=J8.mp (by omega:0<Sz.card);simp only[Sz,S,A0,c4] at m
 let P4:G.Walk w z :=
   Walk.cons (C.T.hc_adj i j 0).symm
     (Walk.cons (C.T.hb_adj i j).symm (Walk.cons (C.T.hb_adj i (j+1)) Walk.nil))
 have Q:P4.support =
     ([.l3 i j 0,.l2 i j,.l1 i,.l2 i (j+1)]:List nJ).map C.T.val:=rfl
 have N:P4.IsPath:=by
   rw[D6,Q]
   exact (by simp[n0 j,(n0 j).symm]:([.l3 i j 0,.l2 i j,.l1 i,.l2 i (j+1)]:List nJ).Nodup).map
     (C.T.val_injective C.hE)
 have A:P4.edges=[s(w,x),s(x,y),s(y,z)]:=rfl
 have R:∀e∈P4.edges,e∈o:=by
   intro e he;rw[A] at he;simp only[A1,A6,D8] at he;rcases he with rfl|rfl|rfl
   . exact m.1.2.1
   . exact m.1.2.2
   . exact m.2
 have U:P4.length=3:=rfl
 obtain⟨r,W,a3,i3,_⟩ :=
   o5 P4 N (by rw[U];decide) m.1.1 R
 have Y:r.length=4 :=(by omega);obtain⟨u,q,w',h1,h2,h3,h4,rfl⟩:=fG r Y;have F:=a3.edges_nodup;have O:u≠y :=(by intro h0;subst h0;rw[I2,J0] at F;exact F.2.2 s(y,z) (by rw[A];simp) s(z,y) (by simp) C9);have P:w'≠x :=(by intro h5;subst h5;rw[I2,J0] at F;exact F.2.2 s(w,x) (by rw[A];simp) s(x,w) (by simp) C9)
 have c0:∃E:Fin 2,u=C.T.c i (j+1) E:=by
   rcases a6 (C.T.hb_nb i (j+1)) h1 with h|h|h
   . exact (O h).elim
   . exact⟨0,h⟩
   . exact⟨1,h⟩
 obtain⟨E,rfl⟩:=c0
 have Z:∃p':l4,w'=C.T.bVal p'/\C.jK (i,j,0) p':=by
   rcases C.kZ (i,j) h4.symm with h|h
   . exact (P h).elim
   . exact h
 obtain⟨p',rfl,K⟩:=Z
 have a0:(Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).support =
     [z,C.T.c i (j+1) E,q,C.T.bVal p',w]:=rfl
 have I:=W.support_nodup;rw[a0] at I;have J:q≠z :=(by simp only[B5,A1,A6,D8,J5] at I;exact fun h=>I.1.2.1 h.symm);by_cases c1:q∈C.T.D
 . left;rcases A4.mp c1 with⟨t,_,rfl⟩
   cases t with
   | root =>
     exfalso;rcases a6 C.T.hv0_nb h2.symm with h|h|h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.l1 0) (by simp) h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.l1 1) (by simp) h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.l1 2) (by simp) h
   | l1 i1 =>
     exfalso;rcases a6 (C.T.ha_nb i1) h2.symm with h|h|h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.root) (by simp) h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.l2 i1 0) (by simp) h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.l2 i1 1) (by simp) h
   | l2 i1 j1 =>
     exfalso;rcases a6 (C.T.hb_nb i1 j1) h2.symm with h|h|h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) E) (t2:=.l1 i1) (by simp) h
     . have c2:=C.T.val_injective C.hE (a₁:=.l3 i (j+1) E) (a₂:=.l3 i1 j1 0) h;cases c2;exact J rfl
     . have c2:=C.T.val_injective C.hE (a₁:=.l3 i (j+1) E) (a₂:=.l3 i1 j1 1) h;cases c2;exact J rfl
   | l3 i1 j1 k1 =>
     refine⟨p',(i1,j1,k1),E,K,h3.symm,h2.symm,?_⟩
     have d0:([C.T.c i (j+1) E,C.T.c i1 j1 k1,C.T.bVal p',w]:List (Fin v)).Nodup :=
      (B5.mp I).2
     have e0:([w,C.T.bVal p',C.T.c i1 j1 k1,C.T.c i (j+1) E]:List (Fin v)).Nodup :=(by simpa using U1.mpr d0)
     have e1:([(i,j,0),p',(i1,j1,k1),(i,j+1,E)]:List l4).map C.T.bVal =
       [w,C.T.bVal p',C.T.c i1 j1 k1,C.T.c i (j+1) E]:=rfl
     exact List.Nodup.of_map C.T.bVal (e1▸e0)
 . right
   have f2:C.T.c i (j+1) E∈C.T.D :=
     A4.mpr ⟨.l3 i (j+1) E,A5 _,rfl⟩
   have e2:C.T.bVal p'∈C.T.D :=
     A4.mpr ⟨.l3 p'.1 p'.2.1 p'.2.2,A5 _,rfl⟩
   obtain⟨su,h6,h7⟩:=C.jW f2 c1 h2;obtain⟨sw,hsw,i0⟩:=C.jW e2 c1 h3.symm;have a1:(i,j+1,E)=(su.1,su.2,1):=C.T.bVal_injective C.hE h6;have a2:p'=(sw.1,sw.2,1):=C.T.bVal_injective C.hE hsw
   have V:su=(i,j+1):=by
     rcases su with⟨iu,ju⟩
     cases a1
     rfl
   refine⟨sw,a2▸K,?_⟩;rw[<-i0,h7,V]
lemma lZ (C:nH G) (s:c9) {e e2:l4}
   (he:e=C.jV s) (O:e.2.2=0)
   (R:C.jK e e2) (h7:e2≠(s.1,s.2,1)):e2.2.2=0:=by
 classical
 rcases s with⟨i,j⟩
 let o:=C.od (i,j);let x:=C.T.b i j;let y:=C.T.a i;let z:=C.T.b i (j+1)
 have m1:((b9 G 7).filter (fun A=>s(o,x)∈A/\s(x,y)∈A)).card=3 :=
   u7 (t:=3) C.hE (C.T.hc_adj i j 1).symm (C.T.hb_adj i j).symm (C.T.hc_ne_a i j 1)
 let S:=(b9 G 7).filter (fun A=>s(o,x)∈A/\s(x,y)∈A);let Sv0:=S.filter (fun A=>s(y,C.T.v0)∈A);let Sz:=S.filter (fun A=>s(y,z)∈A)
 have X:G.neighborFinset y={x,C.T.v0,z}:=by
   rw[C.T.ha_nb i];ext u;fin_cases j <;> simp <;> tauto
 have e3:Disjoint Sv0 Sz:=by
   rw[M0];intro A m h1 h2;have hC:=c4.mp (A0.mp m).1;have i0:=(A0.mp m).2.2;rcases e8 C.hE (C.T.hb_adj i j).symm X
       (C.T.hb_ne_v0 i j) (C.T.hb_inj i |>.ne (n0 j).symm)
       (C.T.hb_ne_v0 i (j+1)).symm hC i0 with⟨_,hnz⟩|⟨_,hnv⟩
   . exact hnz h2
   . exact hnv h1
 have c0:Sv0∪Sz=S:=by
   ext A
   simp only[Sv0,Sz,G7,A0];constructor
   . rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
   . intro m;have hC:=c4.mp (A0.mp m).1;have i0:=(A0.mp m).2.2;rcases e8 C.hE (C.T.hb_adj i j).symm X
        (C.T.hb_ne_v0 i j) (C.T.hb_inj i |>.ne (n0 j).symm)
        (C.T.hb_ne_v0 i (j+1)).symm hC i0 with⟨hv0,_⟩|⟨hz,_⟩
     . exact B8 ⟨m,hv0⟩
     . exact B7 ⟨m,hz⟩
 have i1:Sv0.card=1:=by
   have m2:Sv0=(b9 G 7).filter
       (fun A=>s(C.T.v0,C.T.a i)∈A/\s(C.T.a i,C.T.b i j)∈A/\s(C.T.b i j,C.T.c i j 1)∈A):=by
     ext A
     simp only[Sv0,S,o,x,y,od,A0];constructor
     . rintro⟨⟨h1,h2,h3⟩,h4⟩;exact⟨h1,by rwa[C9],by rwa[C9],by rwa[C9]⟩
     . rintro⟨h1,h2,h3,h4⟩;exact⟨⟨h1,by rwa[C9],by rwa[C9]⟩,by rwa[C9]⟩
   rw[m2,C.T.card_cycles_v0_a_b_c C.hE i j 1];exact C.hOdd i j
 have Z:Sz.card=2 :=(by have k0:Sv0.card+Sz.card=3 :=(by rw[<-E1 e3,c0];exact m1);omega);have J:G.Adj o (C.T.bVal e):=he▸C.lD (i,j);have Y:G.neighborFinset o={x,C.T.bVal e,C.lY (i,j)}:=(by rw[he];exact C.nE (i,j))
 have P:x≠C.T.bVal e :=
   C.T.val_ne C.hE (t1:=.l2 i j) (t2:=.l3 e.1 e.2.1 e.2.2) (by simp)
 have I:x≠C.lY (i,j):=fun h =>
   C.kA (i,j) (h▸A4.mpr ⟨.l2 i j,A5 _,rfl⟩)
 have K:C.T.bVal e≠C.lY (i,j):=fun h =>
   C.kA (i,j) (h▸A4.mpr ⟨.l3 e.1 e.2.1 e.2.2,A5 _,rfl⟩)
 let Sze:=Sz.filter (fun A=>s(o,C.T.bVal e)∈A);let Szp:=Sz.filter (fun A=>s(o,C.lY (i,j))∈A)
 have f1:Disjoint Sze Szp:=by
   rw[M0];intro A m h1 h2;have hC:=c4.mp (A0.mp (A0.mp m).1).1;have i3:s(x,o)∈A :=(by rw[C9];exact (A0.mp (A0.mp m).1).2.1);rcases e8 C.hE (C.T.hc_adj i j 1) Y
       P I K hC i3 with⟨_,hnp⟩|⟨_,hne⟩
   . exact hnp h2
   . exact hne h1
 have c1:Sze∪Szp=Sz:=by
   ext A
   simp only[Sze,Szp,G7,A0];constructor
   . rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
   . intro m;have hC:=c4.mp (A0.mp (A0.mp m).1).1;have i3:s(x,o)∈A :=(by rw[C9];exact (A0.mp (A0.mp m).1).2.1);rcases e8 C.hE (C.T.hc_adj i j 1) Y
        P I K hC i3 with⟨he_m,_⟩|⟨hp_m,_⟩
     . exact B8 ⟨m,he_m⟩
     . exact B7 ⟨m,hp_m⟩
 let P5e:G.Walk (C.T.bVal e) z :=
   Walk.cons J.symm
     (Walk.cons (C.T.hc_adj i j 1).symm (Walk.cons (C.T.hb_adj i j).symm (Walk.cons (C.T.hb_adj i (j+1)) Walk.nil)))
 have F:e.1≠i:=(C.kI (u:=(i,j,1)) (w:=e) J).symm
 have a0:P5e.support =
     ([.l3 e.1 e.2.1 e.2.2,.l3 i j 1,.l2 i j,.l1 i,.l2 i (j+1)]:List nJ).map
       C.T.val:=rfl
 have U:P5e.IsPath:=by
   rw[D6,a0]
   exact (by simp[F,n0 j,(n0 j).symm]:([.l3 e.1 e.2.1 e.2.2,.l3 i j 1,.l2 i j,.l1 i,.l2 i (j+1)]:List nJ).Nodup).map
     (C.T.val_injective C.hE)
 have E:P5e.edges=[s(C.T.bVal e,o),s(o,x),s(x,y),s(y,z)]:=rfl;have a1:P5e.length=4:=rfl
 let P5p:G.Walk (C.lY (i,j)) z :=
   Walk.cons (C.lP (i,j)).symm
     (Walk.cons (C.T.hc_adj i j 1).symm (Walk.cons (C.T.hb_adj i j).symm (Walk.cons (C.T.hb_adj i (j+1)) Walk.nil)))
 have a2:P5p.support=[C.lY (i,j),o,x,y,z]:=rfl
 have V:P5p.IsPath:=by
   rw[D6,a2,B5];refine⟨?_,?_⟩
   . simp only[A1,A6,D8,J5];refine⟨?_,I.symm,?_,?_⟩
     . exact fun h=>C.kA (i,j)
        (h▸A4.mpr ⟨.l3 i j 1,A5 _,rfl⟩)
     . exact fun h=>C.kA (i,j)
        (h▸A4.mpr ⟨.l1 i,A5 _,rfl⟩)
     . exact fun h=>C.kA (i,j)
        (h▸A4.mpr ⟨.l2 i (j+1),A5 _,rfl⟩)
   . change ([.l3 i j 1,.l2 i j,.l1 i,.l2 i (j+1)]:List nJ).map C.T.val |>.Nodup
     exact (by simp[n0 j,(n0 j).symm]:([.l3 i j 1,.l2 i j,.l1 i,.l2 i (j+1)]:List nJ).Nodup).map
       (C.T.val_injective C.hE)
 have Q:P5p.edges=[s(C.lY (i,j),o),s(o,x),s(x,y),s(y,z)]:=rfl;have a3:P5p.length=4:=rfl
 have k1:Szp.card<=1:=by
   have c2:Szp⊆(b9 G 7).filter (fun A=>∀f∈P5p.edges,f∈A):=by
     intro A m;simp only[Szp,Sz,S,A0] at m ⊢;refine⟨m.1.1.1,fun f hf=>?_⟩;rw[Q] at hf;simp only[A1,A6,D8] at hf;rcases hf with rfl|rfl|rfl|rfl
     . rw[C9];exact m.2
     . exact m.1.1.2.1
     . exact m.1.1.2.2
     . exact m.1.2
   exact Q3 (C8 c2) (s7 C.hE P5p V a3)
 have b0:0<Sze.card :=(by have k0:Sze.card+Szp.card=2 :=(by rw[<-E1 f1,c1];exact Z);omega);obtain⟨A,m⟩:=J8.mp b0;simp only[Sze,Sz,S,A0,c4] at m
 have b4:∀f∈P5e.edges,f∈A:=by
   intro f hf;rw[E] at hf;simp only[A1,A6,D8] at hf;rcases hf with rfl|rfl|rfl|rfl
   . rw[C9];exact m.2
   . exact m.1.1.2.1
   . exact m.1.1.2.2
   . exact m.1.2
 obtain⟨r,_,h6,q1,_⟩ :=
   o5 P5e U (by rw[a1];decide) m.1.1.1 b4
 have f2:r.length=3 :=(by omega);obtain⟨u,q,h1,h2,h3,rfl⟩:=gS r f2;have N:=h6.edges_nodup;have d0:u≠y :=(by intro m3;subst m3;rw[I2,J0] at N;exact N.2.2 s(y,z) (by rw[E];simp) s(z,y) (by simp) C9);have d1:q≠o :=(by intro n2;subst n2;rw[I2,J0] at N;exact N.2.2 s(C.T.bVal e,o) (by rw[E];simp) s(o,C.T.bVal e) (by simp) C9)
 have j0:∃ku:Fin 2,u=C.T.c i (j+1) ku:=by
   rcases a6 (C.T.hb_nb i (j+1)) h1 with h|h|h
   . exact (d0 h).elim
   . exact⟨0,h⟩
   . exact⟨1,h⟩
 obtain⟨ku,rfl⟩:=j0
 have L:C.T.bVal e=C.ev (e.1,e.2.1):=by
   rcases e with⟨ie,je,ke⟩
   simp only at O;subst O;rfl
 have j1:∃pq:l4,q=C.T.bVal pq/\C.jK e pq:=by
   rcases C.kZ (e.1,e.2.1) (L▸h3.symm) with p0|⟨pq,p1,p2⟩
   . exfalso;rw[p0] at h2;rcases a6 (C.T.hb_nb e.1 e.2.1) h2.symm with h|h|h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) ku) (t2:=.l1 e.1) (by simp) h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) ku) (t2:=.l3 e.1 e.2.1 0)
        (by simp[F.symm]) h
     . exact C.T.val_ne C.hE (t1:=.l3 i (j+1) ku) (t2:=.l3 e.1 e.2.1 1)
        (by simp[F.symm]) h
   . refine⟨pq,p1,?_⟩;change G.Adj (C.T.bVal e) (C.T.bVal pq);rw[L];exact p2
 obtain⟨pq,rfl,e1⟩:=j1
 have b5:C.kJ e={(i,j,1),e2}:=by
   have c2:({(i,j,1),e2}: Finset l4)⊆C.kJ e:=by
     intro w hw;simp only[B4,A8] at hw;refine A0.mpr ⟨A5 _,?_⟩;rcases hw with rfl|rfl
     . exact J.symm
     . exact R
   have e0:(C.kJ e).card=2:=by
     rcases e with⟨ie,je,ke⟩
     simp only at O;subst O;exact C.kO (ie,je)
   exact (E5 c2 (by rw[e0,C5 h7.symm])).symm
 have W:pq=e2:=by
   have hm:pq∈C.kJ e:=A0.mpr ⟨A5 _,e1⟩;rw[b5,B4,A8] at hm;rcases hm with rfl|rfl
   . exact (d1 rfl).elim
   . rfl
 rw[W] at h2;have h5:e≠(i,j+1,ku):=fun h=>F (A7 Prod.fst h)
 have j3:({e,(i,j+1,ku)}: Finset l4)⊆C.kJ e2:=by
   intro w hw;simp only[B4,A8] at hw;refine A0.mpr ⟨A5 _,?_⟩;rcases hw with rfl|rfl
   . exact R.symm
   . exact h2.symm
 have q0:2<=(C.kJ e2).card :=(by have:=C8 j3;rwa[C5 h5] at this);rcases f5 0 e2.2.2 with h0|h1
 . exact h0
 . exfalso
   have k3:(C.kJ e2).card=1:=by
     rcases e2 with⟨i2,j2,k2⟩
     simp only at h1;subst h1;exact C.lK (i2,j2)
   omega
end nH
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
namespace nH
lemma mJ (C:nH G) {u:l4} (e:u.2.2=0):
  (C.kJ u).card=2:=by
 rcases u with⟨i,j,k⟩
 simp only at e;subst e;exact C.kO (i,j)
lemma mO (C:nH G) {u:l4} (e:u.2.2=1):
  (C.kJ u).card=1:=by
 rcases u with⟨i,j,k⟩
 simp only at e;subst e;exact C.lK (i,j)
lemma kP (C:nH G) {u m o:l4} (E:u.2.2=1)
  (h1:C.jK u m) (h2:C.jK u o):m=o:=by
 have e:(C.kJ u).card=1:=C.mO E;rw[L6] at e;obtain⟨z,A⟩:=e;have q:m∈C.kJ u:=A0.mpr ⟨A5 _,h1⟩;have r:o∈C.kJ u:=A0.mpr ⟨A5 _,h2⟩;rw[A,A8] at q r;exact q.trans r.symm
lemma kX (C:nH G) {e cur:l4}
   (I:cur.2.2=0) (hadj:C.jK e cur):
   ∃nxt:l4,C.jK cur nxt/\nxt≠e /\ ∀w,C.jK cur w->w=e\/w=nxt:=by
 have A:e∈C.kJ cur:=A0.mpr ⟨A5 _,hadj.symm⟩;have E:((C.kJ cur).erase e).card=1 :=(by rw[G8 A,C.mJ I]);rw[L6] at E;obtain⟨nxt,r⟩:=E;have m:nxt∈(C.kJ cur).erase e :=(by rw[r];simp);obtain⟨o,q⟩:=D5.mp m;refine⟨nxt,(A0.mp q).2,o,?_⟩;intro w K;by_cases F:w=e
 . exact B8 F
 . right
   have J:w∈(C.kJ cur).erase e :=
    D5.mpr ⟨F,A0.mpr ⟨A5 _,K⟩⟩
   rw[r,A8] at J;exact J
noncomputable def jX (C:nH G) (e cur:l4):l4 :=
 if h:cur.2.2=0/\C.jK e cur then (C.kX h.1 h.2).choose else cur
lemma mP (C:nH G) {e cur:l4}
  (m:cur.2.2=0) (hadj:C.jK e cur):
  C.jK cur (C.jX e cur):=by
 have h:cur.2.2=0/\C.jK e cur:=⟨m,hadj⟩;simp only[jX,E6 h];exact (C.kX m hadj).choose_spec.1
lemma mU (C:nH G) {e cur:l4}
  (m:cur.2.2=0) (hadj:C.jK e cur):
  C.jX e cur≠e:=by
 have h:cur.2.2=0/\C.jK e cur:=⟨m,hadj⟩;simp only[jX,E6 h];exact (C.kX m hadj).choose_spec.2.1
lemma kE (C:nH G) {e cur w:l4}
  (m:cur.2.2=0) (hadj:C.jK e cur) (o:C.jK cur w):
  w=e\/w=C.jX e cur:=by
 have h:cur.2.2=0/\C.jK e cur:=⟨m,hadj⟩;simp only[jX,E6 h];exact (C.kX m hadj).choose_spec.2.2 w o
lemma jI (C:nH G) {e cur w:l4}
  (m:cur.2.2=0) (hadj:C.jK e cur) (q:C.jK cur w) (o:w≠e):
  w=C.jX e cur :=
 (C.kE m hadj q).resolve_left o
def lA (C:nH G):∀(u:l4) (l:List l4),(u::l).IsChain C.jK->G.Walk (C.T.bVal u) (C.T.bVal ((u::l).getLast (P7 u l)))
 | _,[],_=>Walk.nil
 | u,w::rest,hc =>
  Walk.cons (J1.mp hc).1
   (C.lA w rest (J1.mp hc).2)
lemma lL (C:nH G):∀(u:l4) (l:List l4) (hc:(u::l).IsChain C.jK),(C.lA u l hc).support=(u::l).map C.T.bVal
 | _,[],_=>rfl
 | u,w::rest,hc=>by simp only[lA,C4,G4];exact A7 (C.T.bVal u :: ·) (C.lL w rest (J1.mp hc).2)
lemma lB (C:nH G):∀(u:l4) (l:List l4) (hc:(u::l).IsChain C.jK),(C.lA u l hc).length=l.length
 | _,[],_=>rfl
 | u,w::rest,hc=>by simp only[lA,R8,D7];exact A7 Nat.succ (C.lB w rest (J1.mp hc).2)
lemma kQ (l:List l4) (A:l.Nodup) (C:∀x∈l,x.2.2=0):
  l.length<=6:=by
 have m:l.toFinset⊆(Finset.univ:Finset c9).image (fun s=>(s.1,s.2,(0:Fin 2))):=(by intro x F;have r:x∈l:=B9.mp F;have o:x.2.2=0:=C x r;refine A4.mpr ⟨(x.1,x.2.1),A5 _,?_⟩;rcases x with⟨i,j,k⟩;simp only at o;subst o;rfl);have e:((Finset.univ:Finset c9).image (fun s=>(s.1,s.2,(0:Fin 2)))).card<=6 :=(by have I:(Finset.univ:Finset c9).card=6 :=(by decide);exact Q3 T6 (by omega));have q:l.toFinset.card=l.length:=I5 A;have E:=C8 m;omega
lemma jD {o:Type*} {l:List o} (e:l.Nodup) {a b:ℕ}
  (q:a < l.length) (r:b < l.length) (m:l[a]=l[b]):a=b :=
 A7 Fin.val ((J4.mp e) (a₁:=⟨a,q⟩) (a₂:=⟨b,r⟩) m)
lemma kG (C:nH G) (M:List l4)
  (e1:M.IsChain C.jK)
  (e2:∀i (hi:i+2<M.length),M[i]≠M[i+2])
  (b5:∀i (hi:i<M.length),0< i->i+1<M.length->M[i].2.2=0):
  M.Nodup:=by
 classical
 have r:∀i (hi:i+1<M.length),C.jK M[i] M[i+1]:=
  F9.mp e1
 by_contra F
 have m:∃d:ℕ,0<d /\ ∃i:ℕ,∃(h1:i<M.length) (h2:i+d<M.length),M[i]=M[i+d]:=by
  rw[J4] at F;unfold Function.Injective at F
  push Not at F
  obtain⟨i,j,b4,N⟩:=F;have o:i.1≠j.1:=fun h=>N (A9 h);rcases lt_or_gt_of_ne o with a1|e0
  . refine⟨j.1-i.1,by omega,i.1,i.2,by omega,?_⟩
    convert b4 using 2;omega
  . refine⟨i.1-j.1,by omega,j.1,j.2,by omega,?_⟩
    convert b4.symm using 2;omega
 set d:=Nat.find m with hd_def;have L:=Nat.find_spec m;have A:∀d'<d,¬(0<d' /\ ∃i:ℕ,∃(_:i<M.length) (_:i+d'<M.length),M[i]=M[i+d']):=fun d' a1=>Nat.find_min m a1;obtain⟨W,i,hi,d1,K⟩:=L;change 0<d at W;change i+d<M.length at d1;change M[i]=M[i+d] at K;have c0:d≠1 :=(by intro h1;have hadj:=r i (by omega);exact C.nD hadj (by convert K using 2;omega));have c1:d≠2 :=(by intro h2;have N:=e2 i (by omega);exact N (by convert K using 2;omega));have c2:3<=d :=(by omega);let S:List l4:=(M.drop i).take d;have I:S.length=d :=(by simp[S];omega);have e:∀k (hk:k<d),S[k]'(by omega)=M[i+k]'(by omega):=(by intro k hk;simp[S])
 have O:S.Nodup:=by
  rw[J4];intro a b b0;by_contra N;have o:a.1≠b.1:=fun h=>N (A9 h);rcases lt_or_gt_of_ne o with a1|e0
  . apply A (b.1-a.1) (by omega);refine⟨by omega,i+a.1,by omega,by omega,?_⟩;have h1:=e a.1 (by omega);have h2:=e b.1 (by omega);have Y:M[i+a.1+(b.1-a.1)]'(by omega)=M[i+b.1]'(by omega):=(by congr 1;omega);rw[Y,<- h1,<- h2];exact b0
  . apply A (a.1-b.1) (by omega);refine⟨by omega,i+b.1,by omega,by omega,?_⟩;have h1:=e b.1 (by omega);have h2:=e a.1 (by omega);have Y:M[i+b.1+(a.1-b.1)]'(by omega)=M[i+a.1]'(by omega):=(by congr 1;omega);rw[Y,<- h1,<- h2];exact b0.symm
 have P:S.IsChain C.jK:=by
  rw[F9];intro k hk;have h1:=e k (by omega);have h2:=e (k+1) (by omega);rw[h1,h2]
  convert r (i+k) (by omega) using 2
  omega
 cases hSeq:S with
 | nil =>
  have:=A7 List.length hSeq;simp[I] at this;omega
 | cons u l =>
  have U:l.length=d-1 :=(by have:=A7 List.length hSeq;simp[I] at this;omega)
  have Q:u=M[i]'hi:=by
    have:=e 0 (by omega)
    simpa [hSeq] using this
  have q:(u::l).getLast (P7 u l)=M[i+d-1]'(by omega):=by
    rw[G5];have:=e (d-1) (by omega);simp only[hSeq] at this ⊢;have a3:(u::l).length=d :=(by simp[U];omega)
    convert this using 2 <;> omega
  have J:C.jK ((u::l).getLast (P7 u l)) u:=by
    rw[q,Q,K]
    convert r (i+d-1) (by omega) using 2;omega
  have R:(C.lA u l (hSeq▸P)).IsPath :=(by rw[D6,C.lL];exact (hSeq▸O).map (C.T.bVal_injective C.hE))
  have e3:7<=d:=by
    have hg:=e6 C.hE (C.lA u l (hSeq▸P)) R J
     (by rw[C.lB];omega)
    rw[C.lB] at hg;omega
  rcases f5 0 (M[i]'hi).2.2 with a2|X
  .
    have Z:∀x∈S,x.2.2=0:=by
     intro x hx;rw[H4] at hx;obtain⟨k,hk,rfl⟩:=hx;rw[e k (by omega)];by_cases d0:k=0
     . subst d0;simpa using a2
     . exact b5 (i+k) (by omega) (by omega) (by omega)
    have f1:=kQ S O Z;omega
  .
    have V:C.jK M[i] M[i+1]:=r i (by omega);have E:C.jK M[i] (M[i+d-1]'(by omega)):=(by rw[<-Q,<- q];exact J.symm)
    have a0:M[i+1]'(by omega)=M[i+d-1]'(by omega):=
     C.kP X V E
    apply A (d-2) (by omega);refine⟨by omega,i+1,by omega,by omega,?_⟩
    convert a0 using 2;omega
noncomputable def iY (C:nH G):l4->l4->ℕ->List l4
 | _,cur,0=>[cur]
 | prev,cur,n+1 =>
  if cur.2.2=1 then [cur]
  else cur::C.iY cur (C.jX prev cur) n
lemma jG (C:nH G) (e cur:l4) (n:ℕ):
  C.iY e cur n≠[]:=by
 cases n with
 | zero=>simp[iY]
 | succ n =>
  unfold iY
  split_ifs <;> simp
lemma lE (C:nH G) (e cur:l4) (n:ℕ):
  (C.iY e cur n).head (C.jG e cur n)=cur:=by
 cases n with
 | zero=>rfl
 | succ n =>
  unfold iY
  split_ifs <;> rfl
lemma kR (C:nH G):∀(n:ℕ) (e cur:l4),C.jK e cur->(e::C.iY e cur n).IsChain C.jK
 | 0,e,cur,hadj=>by simp[iY,hadj]
 | n+1,e,cur,hadj=>by
  unfold iY;split_ifs with h1
  . simp[hadj]
  . have o:cur.2.2=0:=(f5 0 cur.2.2).resolve_right h1;have m:C.jK cur (C.jX e cur):=C.mP o hadj;exact J1.mpr ⟨hadj,C.kR n cur (C.jX e cur) m⟩
lemma jM (C:nH G):∀(n:ℕ) (e cur:l4),C.jK e cur -> ∀k (m:k+2<(e::C.iY e cur n).length),(e::C.iY e cur n)[k]≠(e::C.iY e cur n)[k+2]
 | 0,_,_,_,k,m=>by simp[iY] at m
 | n+1,e,cur,hadj,k,m=>by
  unfold iY at m ⊢;split_ifs at m ⊢ with h1
  . simp at m
  . have q:cur.2.2=0:=(f5 0 cur.2.2).resolve_right h1;have o:C.jK cur (C.jX e cur):=C.mP q hadj
    cases k with
    | zero =>
     change e≠(C.iY cur (C.jX e cur) n)[0]'(by simp at m;omega);rw[<-K9 (C.jG cur (C.jX e cur) n),C.lE];exact (C.mU q hadj).symm
    | succ k' =>
     exact C.jM n cur (C.jX e cur) o k' (by simpa using m)
lemma jR (C:nH G):∀(n:ℕ) (e cur:l4)
  (x:l4),x∈(C.iY e cur n).dropLast->x.2.2=0
 | 0,_,_,_,hx=>by simp[iY] at hx
 | n+1,e,cur,x,hx=>by
  unfold iY at hx;split_ifs at hx with h1
  . simp at hx
  . have o:cur.2.2=0:=(f5 0 cur.2.2).resolve_right h1;rw[V7 (C.jG cur (C.jX e cur) n),A1] at hx;rcases hx with rfl|m
    . exact o
    . exact C.jR n cur (C.jX e cur) x m
lemma kS (C:nH G):∀(n:ℕ) (prev cur:l4),(C.iY prev cur n).length<=n->((C.iY prev cur n).getLast (C.jG prev cur n)).2.2=1
 | 0,_,_,hlen=>by simp[iY] at hlen
 | n+1,prev,cur,hlen=>by
  unfold iY at hlen ⊢;split_ifs at hlen ⊢ with h1
  . simpa using h1
  . rw[List.getLast_cons (C.jG cur (C.jX prev cur) n)];exact C.kS n cur (C.jX prev cur) (by simpa using hlen)
lemma jP (C:nH G) (e cur:l4) (hadj:C.jK e cur):
  (e::C.iY e cur 7).Nodup /\
  (C.iY e cur 7).length<=7 /\
  ((C.iY e cur 7).getLast (C.jG e cur 7)).2.2=1:=by
 let M:=e::C.iY e cur 7;have F:M.IsChain C.jK:=C.kR 7 e cur hadj;have I:=C.jM 7 e cur hadj
 have r:∀k (hk:k<M.length),0<k->k+1<M.length->M[k].2.2=0:=by
  intro k hk K J
  cases k with
  | zero=>omega
  | succ k' =>
   have A:(C.iY e cur 7)[k']'(by simpa [M] using hk) ∈
     (C.iY e cur 7).dropLast:=by
    rw[H4];refine⟨k',by simp[M] at J ⊢;omega,?_⟩;rw[I6]
   simpa [M] using C.jR 7 e cur _ A
 have E:M.Nodup:=C.kG M F I r
 have m:(C.iY e cur 7).length<=7:=by
  have o:(C.iY e cur 7).dropLast.Nodup :=
   (B5.mp E).2.sublist (S9 _)
  have q:=kQ _ o (C.jR 7 e cur);rw[List.length_dropLast] at q;omega
 exact⟨E,m,C.kS 7 e cur m⟩
lemma kY (C:nH G):∀(n:ℕ) (e cur:l4) (l:List l4),(e::l).IsChain C.jK->(∀k (I:k+2<(e::l).length),(e::l)[k]≠(e::l)[k+2])->(∀x∈l.dropLast,x.2.2=0)->(E:l≠[])->l.head E=cur->(l.getLast E).2.2=1->l.length<=n+1->l=C.iY e cur n
 | 0,e,cur,l,_,_,_,E,hhead,_,hlen=>by
  cases l with
  | nil=>exact (E rfl).elim
  | cons a rest =>
   cases rest with
   | nil =>
     have:a=cur :=(by simpa using hhead);subst this;rfl
   | cons _ _=>simp at hlen
 | n+1,e,cur,l,hch,hnb,hdl,E,hhead,hlast,hlen=>by
  cases l with
  | nil=>exact (E rfl).elim
  | cons a rest =>
   have K:a=cur :=(by simpa using hhead);subst a;unfold iY;split_ifs with h1
   . cases rest with
     | nil=>rfl
     | cons b rest' =>
      exfalso;have F:cur.2.2=0:=hdl cur (by simp);rw[F] at h1;exact (by decide:(0:Fin 2)≠1) h1
   . have F:cur.2.2=0:=(f5 0 cur.2.2).resolve_right h1
     cases rest with
     | nil =>
      exfalso;have:cur.2.2=1 :=(by simpa using hlast);exact h1 this
     | cons b rest' =>
      have o:C.jK e cur:=(J1.mp hch).1;have m:(cur::b::rest').IsChain C.jK:=(J1.mp hch).2;have q:C.jK cur b:=(J1.mp m).1;have r:b≠e:=(hnb 0 (by simp)).symm;have A:b=C.jX e cur:=C.jI F o q r
      congr 1
      refine C.kY n cur (C.jX e cur) (b::rest') m
       (fun k I=>hnb (k+1) (by simpa using I))
       (fun x J=>hdl x (by simp[J]))
       (P7 b rest')
       (by simpa using A)
       (by simpa using hlast)
       (by simpa using hlen)
noncomputable def iX (C:nH G) (s:c9):List l4 :=
 (s.1,s.2,1)::C.iY (s.1,s.2,1) (C.jV s) 7
lemma kL (C:nH G) (s:c9):C.iX s≠[]:=
 P7 _ _
lemma kB (C:nH G) (s:c9):(C.iX s).Nodup :=
 (C.jP (s.1,s.2,1) (C.jV s) (C.lD s)).1
lemma kC (C:nH G) (s:c9):(C.iX s).IsChain C.jK :=
 C.kR 7 (s.1,s.2,1) (C.jV s) (C.lD s)
lemma jN (C:nH G) (s:c9):2<=(C.iX s).length:=by
 have e:=C.jG (s.1,s.2,1) (C.jV s) 7
 cases h:C.iY (s.1,s.2,1) (C.jV s) 7 with
 | nil=>exact (e h).elim
 | cons _ _=>simp[iX,h]
lemma lF (C:nH G) (s:c9):(C.iX s).length<=8:=by have e:=(C.jP (s.1,s.2,1) (C.jV s) (C.lD s)).2.1;simp only[iX,D7];omega
lemma mV (C:nH G) (s:c9):
 (C.iX s).head (C.kL s)=(s.1,s.2,1):=rfl
lemma jZ (C:nH G) (s:c9):
  ((C.iX s).getLast (C.kL s)).2.2=1:=by
 simp only[iX,List.getLast_cons (C.jG (s.1,s.2,1) (C.jV s) 7)];exact (C.jP (s.1,s.2,1) (C.jV s) (C.lD s)).2.2
lemma jO (C:nH G) (s:c9):
 (C.iX s)[0]'(by have:=C.jN s;omega)=(s.1,s.2,1):=rfl
lemma lT (C:nH G) (s:c9):
  (C.iX s)[1]'(by have:=C.jN s;omega)=C.jV s:=by
 have m:=C.lE (s.1,s.2,1) (C.jV s) 7;have e:=C.jG (s.1,s.2,1) (C.jV s) 7
 cases h:C.iY (s.1,s.2,1) (C.jV s) 7 with
 | nil=>exact (e h).elim
 | cons a rest =>
  have o:a=C.jV s :=(by simpa [h] using m);simp[iX,h,o]
lemma iZ (C:nH G) (s:c9) {k:ℕ} (o:k<(C.iX s).length)
  (q:0<k) (m:k+1<(C.iX s).length):
  ((C.iX s)[k]'o).2.2=0:=by
 cases k with
 | zero=>omega
 | succ k' =>
  have e:(C.iY (s.1,s.2,1) (C.jV s) 7)[k']'(by simpa [iX] using o) ∈
    (C.iY (s.1,s.2,1) (C.jV s) 7).dropLast:=by
   rw[H4];refine⟨k',by simp[iX] at m ⊢;omega,?_⟩;rw[I6]
  simpa [iX] using C.jR 7 (s.1,s.2,1) (C.jV s) _ e
noncomputable def jE (C:nH G) (s:c9):c9 :=
 let u:=(C.iX s).getLast (C.kL s)
 (u.1,u.2.1)
lemma jH (C:nH G) (s:c9):
  (C.iX s).getLast (C.kL s)=((C.jE s).1,(C.jE s).2,1):=by
 have e:=C.jZ s;dsimp only[jE]
 generalize (C.iX s).getLast (C.kL s)=u at e ⊢
 rcases u with⟨i,j,k⟩
 simp only at e;subst e;rfl
lemma lU (C:nH G) (s:c9):C.jE s≠s:=by intro e;have m:=C.jN s;have o:(C.iX s)[0]'(by omega)=(s.1,s.2,1):=rfl;have q:(C.iX s)[(C.iX s).length-1]'(by omega)=(s.1,s.2,1):=(by rw[<-G5 (C.kL s),C.jH s,e]);have:=jD (C.kB s) (by omega) (by omega) (o.trans q.symm);omega
noncomputable def lI (C:nH G) (s:c9):ℕ:=(C.iX s).length-1
lemma mK (C:nH G) (s:c9):1<=C.lI s:=by have:=C.jN s;simp[lI];omega
lemma mQ (C:nH G) (s:c9):C.lI s<=7:=by have:=C.lF s;simp[lI];omega
lemma lM (C:nH G) (s:c9) (M:List l4)
  (E:M.IsChain C.jK) (L:M.Nodup) (e:2<=M.length) (o:M.length<=8)
  (q:M.head (by intro h;simp[h] at e)=(s.1,s.2,1))
  (r:(M.getLast (by intro h;simp[h] at e)).2.2=1)
  (F:∀k (A:k<M.length),0<k->k+1<M.length->M[k].2.2=0):
  M=C.iX s:=by
 cases M with
 | nil=>simp at e
 | cons a rest =>
  have O:a=(s.1,s.2,1):=(by simpa using q);subst O;have m:rest≠[]:=(by intro h;subst h;simp at e)
  cases rest with
  | nil=>exact (m rfl).elim
  | cons b rest' =>
   have hadj:C.jK (s.1,s.2,1) b:=(J1.mp E).1;have P:b=C.jV s:=C.mM s hadj;have I:∀k (A:k+2<((s.1,s.2,1)::b::rest').length),((s.1,s.2,1)::b::rest')[k]≠((s.1,s.2,1)::b::rest')[k+2]:=(by intro k A K;have:=jD L (by omega) A K;omega);have J:∀x∈(b::rest').dropLast,x.2.2=0 :=(by intro x N;rw[H4] at N;obtain⟨k,A,rfl⟩:=N;rw[I6];exact F (k+1) (by simp at A ⊢;omega) (by omega) (by simp at A ⊢;omega));change (s.1,s.2,1)::b::rest'=(s.1,s.2,1)::C.iY (s.1,s.2,1) (C.jV s) 7
   congr 1
   exact C.kY 7 (s.1,s.2,1) (C.jV s) (b::rest') E I J
    (P7 b rest') (by simpa using P) (by simpa using r)
    (by simp at o ⊢;omega)
lemma lC (C:nH G) (s:c9):
   (C.iX s).reverse=C.iX (C.jE s):=by
 have o:(C.iX s).reverse≠[]:=(by simp[C.kL s]);refine C.lM (C.jE s) (C.iX s).reverse ?_ ?_ ?_ ?_ ?_ ?_ ?_
 . exact (List.isChain_reverse.mpr ((C.kC s).imp (fun _ _ h=>h.symm)))
 . exact U1.mpr (C.kB s)
 . simp[C.jN s]
 . simp[C.lF s]
 . rw[List.head_reverse];exact C.jH s
 . rw[Q9];simp[iX]
 . intro k m q e;rw[K1]
   exact C.iZ s (by simp at m ⊢;omega) (by simp at e ⊢;omega)
    (by simp at m ⊢;omega)
lemma kV (C:nH G) (s:c9):C.jE (C.jE s)=s:=by have h1:=C.jH (C.jE s);simp only[<-C.lC s,Q9,C.mV s] at h1;exact I8 (A7 (fun z:l4=>z.1) h1.symm) (A7 (fun z:l4=>z.2.1) h1.symm)
lemma mE (C:nH G) (s:c9):C.lI (C.jE s)=C.lI s:=by simp only[lI,<- C.lC s,List.length_reverse]
lemma mA (C:nH G) (w:c9):
  ∃s:c9,(w.1,w.2,0)∈C.iX s:=by
 have e1:(C.kJ (w.1,w.2,0)).card=2:=C.kO w;obtain⟨q,h5⟩:=J8.mp (by omega:0<(C.kJ (w.1,w.2,0)).card);have m:C.jK (w.1,w.2,0) q:=(A0.mp h5).2;let L1:=C.iY q (w.1,w.2,0) 7;let L2:=C.iY (w.1,w.2,0) q 7;have e2:=C.jP q (w.1,w.2,0) m.symm;have e3:=C.jP (w.1,w.2,0) q m;have e:L1≠[]:=C.jG q (w.1,w.2,0) 7;have o:L2≠[]:=C.jG (w.1,w.2,0) q 7;have A:L1.head e=(w.1,w.2,0):=C.lE q (w.1,w.2,0) 7;have F:L2.head o=q:=C.lE (w.1,w.2,0) q 7;let M:=L1.reverse++L2;have J:M≠[]:=(by simp[M,e]);have Y:L1.IsChain C.jK:=(List.isChain_cons.mp (C.kR 7 q (w.1,w.2,0) m.symm)).2;have Z:L2.IsChain C.jK:=(List.isChain_cons.mp (C.kR 7 (w.1,w.2,0) q m)).2
 have K:L1.reverse.IsChain C.jK :=
  List.isChain_reverse.mpr (Y.imp (fun _ _ h=>h.symm))
 have L:M.IsChain C.jK :=(by rw[List.isChain_append];refine⟨K,Z,?_⟩;intro x hx y hy;have a1:x=(w.1,w.2,0):=(by rw[Option.mem_def,List.getLast?_reverse,List.head?_eq_some_head e,Option.some.injEq] at hx;exact hx.symm.trans A);have a2:y=q :=(by rw[Option.mem_def,List.head?_eq_some_head o,Option.some.injEq] at hy;exact hy.symm.trans F);rw[a1,a2];exact m)
 have a3:∀k (hk:k+2<M.length),M[k]≠M[k+2]:=by
  intro k hk;have N:0<L1.length:=R2.mpr e;have O:0<L2.length:=R2.mpr o;have e0:M.length=L1.length+L2.length :=(by simp[M]);by_cases h1:k+2<L1.length
  . have P:M[k]=L1[L1.length-1-k]'(by omega):=by
      simp only[M,L8 (by simp;omega:k<L1.reverse.length),K1]
    have hb:M[k+2]=L1[L1.length-1-(k+2)]'(by omega):=(by simp only[M,L8 (by simp;omega:k+2<L1.reverse.length),K1]);rw[P,hb]
    have I:=C.jM 7 q (w.1,w.2,0) m.symm
      (L1.length-1-(k+2)+1) (by change L1.length-1-(k+2)+1+2<(q::L1).length;simp;omega)
    have b0:(q::L1)[L1.length-1-(k+2)+1]'(by simp;omega) =
        L1[L1.length-1-(k+2)]'(by omega):=by simp
    have b4:(q::L1)[L1.length-1-(k+2)+1+2]'(by simp;omega) =
        L1[L1.length-1-k]'(by omega):=by
      have f1:L1.length-1-(k+2)+1+2=(L1.length-1-k)+1 :=(by omega);simp[f1]
    rw[b0,b4] at I;exact I.symm
  . by_cases h2:k+1<L1.length
    . have b5:k=L1.length-2:=by omega
      have P:M[k]=L1[1]'(by omega):=by
        simp only[M,L8 (by simp;omega:k<L1.reverse.length),K1]
        congr 1;omega
      have hb:M[k+2]=q:=by
        have f2:M[k+2]=L2[0]'O:=by
         simp only[M,L0 (by simp;omega:L1.reverse.length<=k+2)]
         congr 1;simp;omega
        rw[f2,<- K9 o];exact F
      rw[P,hb]
      have I:=C.jM 7 q (w.1,w.2,0) m.symm 0
        (by change 0+2<(q::L1).length;simp;omega)
      exact (by simpa [L1] using I:q≠L1[1]'(by omega)).symm
    . by_cases h3:k<L1.length
      . have b5:k=L1.length-1:=by omega
        have P:M[k]=(w.1,w.2,0):=by
         have h0:M[k]=L1[0]'N:=by
          simp only[M,L8 (by simp;omega:k<L1.reverse.length),K1]
          congr 1;omega
         rw[h0,<- K9 e];exact A
        have hb:M[k+2]=L2[1]'(by omega):=by
         simp only[M,L0 (by simp;omega:L1.reverse.length<=k+2)]
         congr 1;simp;omega
        rw[P,hb]
        have Q:=C.jM 7 (w.1,w.2,0) q m 0
         (by change 0+2<((w.1,w.2,0)::L2).length;simp;omega)
        simpa [L2] using Q
      . have P:M[k]=L2[k-L1.length]'(by omega):=by
         simp only[M,L0 (by simp;omega:L1.reverse.length<=k)]
         congr 1;simp
        have hb:M[k+2]=L2[k-L1.length+2]'(by omega):=by
         simp only[M,L0 (by simp;omega:L1.reverse.length<=k+2)]
         congr 1;simp;omega
        rw[P,hb]
        have Q:=C.jM 7 (w.1,w.2,0) q m
         (k-L1.length+1)
         (by change k-L1.length+1+2<((w.1,w.2,0)::L2).length;simp;omega)
        simpa [L2] using Q
 have E:∀k (hk:k<M.length),0<k->k+1<M.length->M[k].2.2=0:=by
  intro k hk h6 h4;by_cases h1:k<L1.length
  . have P:M[k]=L1[L1.length-1-k]'(by omega):=by
      simp[M,L8 (by simp;omega:k<L1.reverse.length),K1]
    rw[P];have R:L1[L1.length-1-k]'(by omega)∈L1.dropLast :=(by rw[H4];refine⟨L1.length-1-k,by simp;omega,?_⟩;rw[I6]);exact C.jR 7 q (w.1,w.2,0) _ R
  . have P:M[k]=L2[k-L1.length]'(by simp[M] at hk;omega):=by
      simp[M,L0 (by simp;omega:L1.reverse.length<=k)]
    rw[P];have R:L2[k-L1.length]'(by simp[M] at hk;omega)∈L2.dropLast :=(by rw[H4];refine⟨k-L1.length,by simp[M] at h4 ⊢;omega,?_⟩;rw[I6]);exact C.jR 7 (w.1,w.2,0) q _ R
 have U:M.Nodup:=C.kG M L a3 E;have c0:2<=M.length :=(by have h1:1<=L1.length:=R2.mpr e;have h2:1<=L2.length:=R2.mpr o;simp[M];omega)
 have c1:M.length<=8:=by
  have V:M.tail.dropLast.Nodup :=
    (U.sublist (List.tail_sublist _)).sublist (S9 _)
  have W:∀x∈M.tail.dropLast,x.2.2=0 :=(by intro x hx;rw[H4] at hx;obtain⟨k,hk,rfl⟩:=hx;rw[I6,U9];exact E (k+1) (by simp at hk ⊢;omega) (by omega) (by simp at hk ⊢;omega));have d1:=kQ _ V W;simp at d1;omega
 let u0:=L1.getLast e;have r:u0.2.2=1:=e2.2.2;let s0:c9:=(u0.1,u0.2.1)
 have a0:u0=(s0.1,s0.2,1):=by
  dsimp only[s0]
  generalize u0=u at r ⊢
  rcases u with⟨i,j,k⟩
  simp only at r;subst r;rfl
 have c2:M.head J=(s0.1,s0.2,1):=(by rw[List.head_append_of_ne_nil (by simp[e]),List.head_reverse];exact a0);have X:(M.getLast J).2.2=1 :=(by rw[List.getLast_append_of_ne_nil _ o];exact e3.2.2)
 have d0:M=C.iX s0 :=
  C.lM s0 M L U c0 c1 c2 X E
 refine⟨s0,?_⟩;rw[<-d0];refine N7 L2 (E4.mpr ?_);rw[<-A];exact List.head_mem e
lemma lQ (C:nH G) (s:c9) (w:c9)
  (a0:(w.1,w.2,0)∈C.iX s):
  ∃p1 p2:l4,C.kJ (w.1,w.2,0)={p1,p2}/\p1≠p2/\((C.iY p1 (w.1,w.2,0) 7).getLast (C.jG p1 (w.1,w.2,0) 7)=((C.jE s).1,(C.jE s).2,1))/\((C.iY p2 (w.1,w.2,0) 7).getLast (C.jG p2 (w.1,w.2,0) 7)=(s.1,s.2,1)):=by
 set P:=C.iX s with hP_def;rw[H4] at a0;obtain⟨k,hk,L⟩:=a0;have e0:0<k :=(by by_contra h0;have N:k=0 :=(by omega);subst N;have:(s.1,s.2,(1:Fin 2))=(w.1,w.2,0):=(C.jO s).symm.trans L;exact (by decide:(1:Fin 2)≠0) (A7 (fun x=>x.2.2) this))
 have a1:k+1<P.length:=by
  by_contra h1;have N:k=P.length-1 :=(by omega)
  have a2:P[k]'hk=((C.jE s).1,(C.jE s).2,1):=by
    have hl:=C.jH s;rw[G5] at hl
    convert hl using 2
  have:((C.jE s).1,(C.jE s).2,(1:Fin 2))=(w.1,w.2,0):=a2.symm.trans L;exact (by decide:(1:Fin 2)≠0) (A7 (fun x=>x.2.2) this)
 let p1:=P[k-1]'(by omega);let p2:=P[k+1]'a1
 have I:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
  F9.mp (C.kC s)
 have O:P.Nodup:=C.kB s;have a3:C.jK p1 (w.1,w.2,0):=(by rw[<-L];convert I (k-1) (by omega) using 2;omega);have b0:C.jK (w.1,w.2,0) p2 :=(by rw[<-L];exact I k a1);have Z:p1≠p2 :=(by intro W;have:=jD O (by omega) a1 W;omega)
 have X:C.kJ (w.1,w.2,0)={p1,p2}:=by
  have c1:({p1,p2}: Finset l4)⊆C.kJ (w.1,w.2,0):=by
    intro x hx;simp only[B4,A8] at hx;refine A0.mpr ⟨A5 _,?_⟩;rcases hx with rfl|rfl
    . exact a3.symm
    . exact b0
  exact (E5 c1 (by rw[C.kO w,C5 Z])).symm
 have Q:P.drop k=C.iY p1 (w.1,w.2,0) 7:=by
  have m:p1::P.drop k=P.drop (k-1):=(by have c2:k-1+1=k :=(by omega);have hc:=W0 (l:=P) (n:=k-1) (h:=by omega);rw[c2] at hc;exact hc);have o:(p1::P.drop k).Nodup:=m▸O.sublist (List.drop_sublist _ _);have q:(p1::P.drop k).IsChain C.jK :=(by rw[m,F9];intro j hj;simp only[O9];exact I (k-1+j) (by simp at hj;omega));have r:∀j (hj:j+2<(p1::P.drop k).length),(p1::P.drop k)[j]≠(p1::P.drop k)[j+2]:=(by intro j hj W;have:=jD o (by omega) hj W;omega);have A:∀x∈(P.drop k).dropLast,x.2.2=0 :=(by intro x hx;rw[H4] at hx;obtain⟨j,hj,rfl⟩:=hx;rw[I6,O9];have b4:P.length=(C.iX s).length:=rfl;exact C.iZ s (by simp at hj;omega) (by omega) (by simp at hj;omega));have e:P.drop k≠[]:=(by simp;omega);have b5:P.length<=8:=C.lF s
  refine C.kY 7 p1 (w.1,w.2,0) (P.drop k) q r A e
    ?_ ?_ (by simp;omega)
  . rw[K9 e,O9];simpa using L
  . rw[U8 e];exact C.jZ s
 have R:(P.take (k+1)).reverse=C.iY p2 (w.1,w.2,0) 7:=by
  have E:P.reverse=C.iX (C.jE s):=C.lC s;set F:=P.length-1-k;have d0:1<=F :=(by omega);have d1:F<P.reverse.length :=(by simp;omega)
  have K:(P.take (k+1)).reverse=P.reverse.drop F:=by
    rw[List.reverse_take]
    congr 1;omega
  have m:p2::P.reverse.drop F=P.reverse.drop (F-1):=by
    have Y:P.reverse[F-1]'(by simp;omega)=p2:=by
     rw[K1]
     congr 1;omega
    have c0:F-1+1=F :=(by omega);have hc:=W0 (l:=P.reverse) (n:=F-1) (h:=by simp;omega);rw[Y,c0] at hc;exact hc
  rw[K];have U:P.reverse.IsChain C.jK :=(by rw[E];exact C.kC (C.jE s));have V:P.reverse.Nodup:=U1.mpr O;have J:=F9.mp U
  have o:(p2::P.reverse.drop F).Nodup :=
    m▸V.sublist (List.drop_sublist _ _)
  have q:(p2::P.reverse.drop F).IsChain C.jK :=(by rw[m,F9];intro j hj;simp only[O9];exact J (F-1+j) (by simp at hj ⊢;omega));have r:∀j (hj:j+2<(p2::P.reverse.drop F).length),(p2::P.reverse.drop F)[j]≠(p2::P.reverse.drop F)[j+2]:=(by intro j hj W;have:=jD o (by omega) hj W;omega)
  have A:∀x∈(P.reverse.drop F).dropLast,x.2.2=0:=by
    intro x hx;rw[H4] at hx;obtain⟨j,hj,rfl⟩:=hx;rw[I6,O9];simp only[E]
    exact C.iZ (C.jE s) (by simp[<-E] at hj ⊢;omega)
     (by omega) (by simp[<-E] at hj ⊢;omega)
  have e:P.reverse.drop F≠[]:=(by simp;omega);have b5:P.length<=8:=C.lF s
  refine C.kY 7 p2 (w.1,w.2,0) (P.reverse.drop F) q r A
    e ?_ ?_ (by simp;omega)
  . rw[K9 e,O9,K1]
    convert L using 2;omega
  . rw[U8 e,Q9];simp[P,iX]
 refine⟨p1,p2,X,Z,?_,?_⟩
 . simp only[<-Q,U8];exact C.jH s
 . simp only[<-R,Q9];rw[K9,List.getElem_take];exact C.jO s
lemma lO (C:nH G) {I r:c9} {x:l4}
   (h1:x∈C.iX I) (h2:x∈C.iX r):
   r=I\/r=C.jE I:=by
 rcases f5 0 x.2.2 with K|O
 . let w:c9:=(x.1,x.2.1)
   have V:x=(w.1,w.2,0):=by
     dsimp only[w]
     generalize x=y at K ⊢
     rcases y with⟨i,j,k⟩
     simp only at K;subst K;rfl
   rw[V] at h1 h2;obtain⟨p1,p2,L,_,J,F⟩:=C.lQ I w h1;obtain⟨q1,q2,N,_,A,_⟩:=C.lQ r w h2;have q:q1∈C.kJ (w.1,w.2,0):=(by rw[N];simp);rw[L,B4,A8] at q;rcases q with rfl|rfl
   . left;have E:=A.symm.trans J;simp only[Prod.mk.injEq] at E;have o:C.jE r=C.jE I:=I8 E.1 E.2.1;rw[<-C.kV r,o,C.kV I]
   . right;have E:=A.symm.trans F
     have o:C.jE r=I :=
       I8 (A7 (fun z:l4=>z.1) E) (A7 (fun z:l4=>z.2.1) E)
     rw[<-C.kV r,o]
 .
   have e:∀s,x∈C.iX s->x=(s.1,s.2,1)\/x=((C.jE s).1,(C.jE s).2,1):=by
     intro s Y;rw[H4] at Y;obtain⟨k,hk,rfl⟩:=Y;by_cases W:k=0
     . subst W;exact B8 (C.jO s)
     . by_cases X:k+1<(C.iX s).length
       . exfalso;have Z:=C.iZ s hk (by omega) X;rw[Z] at O;exact (by decide:(0:Fin 2)≠1) O
       . right;rw[<-C.jH s,G5]
         congr 1;omega
   have m:∀a b:c9,(a.1,a.2,(1:Fin 2))=(b.1,b.2,1)->a=b :=
     fun _ _ h=>I8 (A7 (fun z:l4=>z.1) h) (A7 (fun z:l4=>z.2.1) h)
   rcases e I h1 with P|Q <;> rcases e r h2 with R|U
   . exact B8 (m r I (R.symm.trans P))
   . right;have o:=m (C.jE r) I (U.symm.trans P);rw[<-C.kV r,o]
   . exact B7 (m r (C.jE I) (R.symm.trans Q))
   . left;have o:=m (C.jE r) (C.jE I) (U.symm.trans Q);rw[<-C.kV r,o,C.kV I]
lemma mI (C:nH G): ∑ s:c9,C.lI s=18:=by
 have J:∀s:c9,(Finset.univ.filter (fun w:c9=>(w.1,w.2,0)∈C.iX s)).card=C.lI s-1:=by
  intro s;let I:=(C.iX s).tail.dropLast;have o:I.length=C.lI s-1 :=(by simp[I,lI])
  have q:I.Nodup :=
   ((C.kB s).sublist (List.tail_sublist _)).sublist (S9 _)
  have K:(Finset.univ.filter (fun w:c9=>(w.1,w.2,0)∈C.iX s)).image
     (fun w:c9=>(w.1,w.2,(0:Fin 2)))=I.toFinset:=by
   ext x
   simp only[A4,A0,A5,J9,B9];constructor
   . rintro⟨w,W,rfl⟩;rw[H4] at W;obtain⟨k,Q,E⟩:=W;have Y:0<k :=(by by_contra h0;have r:k=0 :=(by omega);subst r;have:(s.1,s.2,(1:Fin 2))=(w.1,w.2,0):=(C.jO s).symm.trans E;exact (by decide:(1:Fin 2)≠0) (A7 (fun z=>z.2.2) this));have Z:k+1<(C.iX s).length :=(by by_contra h1;have A:(C.iX s)[k]'Q=((C.jE s).1,(C.jE s).2,1):=(by rw[<-C.jH s,G5];congr 1;omega);have:((C.jE s).1,(C.jE s).2,(1:Fin 2))=(w.1,w.2,0):=A.symm.trans E;exact (by decide:(1:Fin 2)≠0) (A7 (fun z=>z.2.2) this));rw[H4];refine⟨k-1,by simp[I];omega,?_⟩;simp only[I,I6,U9]
     convert E using 2;omega
   . intro X;rw[H4] at X;obtain⟨k,Q,rfl⟩:=X;simp only[I,I6,U9]
     have U:=C.iZ s (k:=k+1) (by simp[I] at Q;omega) (by omega)
      (by simp[I] at Q;omega)
     let u:=(C.iX s)[k+1]'(by simp[I] at Q;omega);have e:(u.1,u.2.1,(0:Fin 2))=u:=I8 rfl (I8 rfl U.symm);refine⟨(u.1,u.2.1),?_,e⟩;rw[e];exact F3 _
  have L:Function.Injective (fun w:c9=>(w.1,w.2,(0:Fin 2))):=
   fun _ _ h=>I8 (A7 (fun z:l4=>z.1) h) (A7 (fun z:l4=>z.2.1) h)
  have h1:=A7 Finset.card K;rw[F8 _ L,I5 q,o] at h1;exact h1
 have N:∀w:c9,(Finset.univ.filter (fun s:c9=>(w.1,w.2,0)∈C.iX s)).card=2:=by
  intro w;obtain⟨R,F⟩:=C.mA w
  have O:Finset.univ.filter (fun s:c9=>(w.1,w.2,0)∈C.iX s) =
     {R,C.jE R}:=by
   ext s
   simp only[A0,A5,J9,B4,A8];constructor
   . intro hs;exact C.lO F hs
   . rintro (rfl|rfl)
     . exact F
     . rw[<-C.lC R];exact E4.mpr F
  rw[O,C5 (C.lU R).symm]
 have m :
   ∑ s:c9,(Finset.univ.filter (fun w:c9=>(w.1,w.2,0)∈C.iX s)).card =
   ∑ w:c9,(Finset.univ.filter (fun s:c9=>(w.1,w.2,0)∈C.iX s)).card:=by
  simp only[O3];exact V8
 have V : ∑ s:c9,(C.lI s-1)=12:=by
  have h1 : ∑ s:c9,(C.lI s-1) =
     ∑ w:c9,(Finset.univ.filter (fun s:c9=>(w.1,w.2,0)∈C.iX s)).card:=by
   rw[<-m];exact J3 rfl (fun s _=>(J s).symm)
  rw[h1]
  calc ∑ w:c9,(Finset.univ.filter (fun s:c9=>(w.1,w.2,0)∈C.iX s)).card
     = ∑ _w:c9,2:=J3 rfl (fun w _=>N w)
   _=12:=by decide
 have P : ∑ s:c9,(C.lI s-1+1) = ∑ s:c9,C.lI s :=
  J3 rfl (fun s _=>Nat.sub_add_cancel (C.mK s))
 rw[Q6] at P;have h6 : ∑ _s:c9,(1:ℕ)=6 :=(by decide);omega
lemma jJ (C:nH G) (s:c9) {k:ℕ} (r:k+3<(C.iX s).length):
   ((C.iX s)[k+3]'r).1=((C.iX s)[k]'(by omega)).1 /\
   ((C.iX s)[k+3]'r).2.1=((C.iX s)[k]'(by omega)).2.1+1:=by
 set P:=C.iX s
 have e:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
   F9.mp (C.kC s)
 have J:P.Nodup:=C.kB s;have A:=e k (by omega);have q:=e (k+1) (by omega);have E:=e (k+2) (by omega)
 have m:P[k]'(by omega)≠P[k+2]'(by omega):=fun h=>by
   have:=jD J (by omega) (by omega) h;omega
 have o:P[k+1]'(by omega)≠P[k+3]'r:=fun h=>by
   have:=jD J (by omega) r h;omega
 have K:(P[k]'(by omega)).1≠(P[k+1]'(by omega)).1:=C.kI A;have L:(P[k+1]'(by omega)).1≠(P[k+2]'(by omega)).1:=C.kI q;have N:(P[k]'(by omega)).1≠(P[k+2]'(by omega)).1:=C.kN A q m;have O:(P[k+2]'(by omega)).1≠(P[k+3]'r).1:=C.kI E;have Q:(P[k+1]'(by omega)).1≠(P[k+3]'r).1:=C.kN q E o
 have R:(P[k+3]'r).1=(P[k]'(by omega)).1 :=
   X8 K N L Q.symm O.symm
 refine⟨R,?_⟩;rcases f5 (P[k]'(by omega)).2.1 (P[k+3]'r).2.1 with F|I
 . exfalso
   exact C.T.no_3step_same_subbranch C.hE A q E m o
    (I8 R.symm F.symm)
 . exact I
lemma mW (C:nH G) (s:c9):C.lI s≠7:=by
 intro V;set P:=C.iX s;have I:P.length=8 :=(by have:=C.jN s;simp[lI] at V;omega);have Q:(C.iX s).length=8:=I
 have e:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
  F9.mp (C.kC s)
 have R:=e 0 (by omega);have U:=e 6 (by omega);have J:=C.jJ s (k:=0) (by omega);have K:=C.jJ s (k:=3) (by omega);have L:=C.jJ s (k:=1) (by omega);have N:=C.jJ s (k:=4) (by omega);have A:(P[6]'(by omega)).1=(P[0]'(by omega)).1:=K.1.trans J.1;have o:(P[6]'(by omega)).2.1=(P[0]'(by omega)).2.1 :=(by rw[K.2,J.2,r0]);have E:(P[7]'(by omega)).1=(P[1]'(by omega)).1:=N.1.trans L.1;have q:(P[7]'(by omega)).2.1=(P[1]'(by omega)).2.1 :=(by rw[N.2,L.2,r0])
 have O:G.Adj (C.T.c (P[0]'(by omega)).1 (P[0]'(by omega)).2.1 (P[6]'(by omega)).2.2)
   (C.T.c (P[1]'(by omega)).1 (P[1]'(by omega)).2.1 (P[7]'(by omega)).2.2):=by
  rw[<-A,<- o,<- E,<- q];exact U
 have m:=(C.T.at_most_one_edge_between_subbranches C.hE R O).1;have r:(P[0]'(by omega)).2.2=1 :=(by simp[P,iX]);have F:(P[6]'(by omega)).2.2=0:=C.iZ s (by omega) (by omega) (by omega);rw[r,F] at m;exact (by decide:(1:Fin 2)≠0) m
lemma mX (C:nH G) (s:c9):C.lI s≠6:=by intro L;set P:=C.iX s;have A:P.length=7 :=(by have:=C.jN s;simp[lI] at L;omega);have J:(C.iX s).length=7:=A;have E:=C.jJ s (k:=0) (by omega);have F:=C.jJ s (k:=3) (by omega);have r:(P[6]'(by omega)).1=(P[0]'(by omega)).1:=F.1.trans E.1;have m:(P[6]'(by omega)).2.1=(P[0]'(by omega)).2.1 :=(by rw[F.2,E.2,r0]);have o:(P[0]'(by omega)).2.2=1 :=(by simp[P,iX]);have q:(P[6]'(by omega)).2.2=1 :=(by have e:=C.jZ s;rw[G5] at e;have I:P[6]'(by omega)=P[P.length-1]'(by omega):=(by congr 1;omega);rw[I];exact e);have K:P[6]'(by omega)=P[0]'(by omega):=(by apply I8 r;apply I8 m;rw[q,o]);have:=jD (C.kB s) (by omega) (by omega) K;omega
lemma mZ (C:nH G) (s:c9):C.lI s≠2:=by
 intro h2;set P:=C.iX s;have F:P.length=3 :=(by have:=C.jN s;simp[lI] at h2;omega);have J:(C.iX s).length=3:=F
 have q:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
  F9.mp (C.kC s)
 have r:P[1]'(by omega)=C.jV s:=C.lT s;have A:(P[1]'(by omega)).2.2=0:=C.iZ s (by omega) (by omega) (by omega);have K:C.jK (P[1]'(by omega)) (P[2]'(by omega)):=q 1 (by omega)
 have m:P[2]'(by omega)≠(s.1,s.2,1):=by
  intro L
  have:=jD (C.kB s) (by omega) (by omega)
   (L.trans (C.jO s).symm)
  omega
 have E:=C.lZ s r A K m;have e:(P[2]'(by omega)).2.2=1 :=(by have o:=C.jZ s;rw[G5] at o;have I:P[2]'(by omega)=P[P.length-1]'(by omega):=(by congr 1;omega);rw[I];exact o);rw[E] at e;exact (by decide:(0:Fin 2)≠1) e
lemma mY (C:nH G) (s:c9):C.lI s≠4:=by
 intro h4;set P:=C.iX s;have X:P.length=5 :=(by have:=C.jN s;simp[lI] at h4;omega);have b4:(C.iX s).length=5:=X
 have r:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
   F9.mp (C.kC s)
 have b5:P.Nodup:=C.kB s;let u0:=P[0]'(by omega);let Y:=P[1]'(by omega);let J:=P[2]'(by omega);let Z:=P[3]'(by omega);let u4:=P[4]'(by omega);have Q:u0.2.2=1 :=(by simp[u0,P,iX]);have A:Y.2.2=0:=C.iZ s (by omega) (by omega) (by omega);have m:J.2.2=0:=C.iZ s (by omega) (by omega) (by omega);have E:Z.2.2=0:=C.iZ s (by omega) (by omega) (by omega);have R:u4.2.2=1 :=(by have L:=C.jZ s;rw[G5] at L;have a0:u4=P[P.length-1]'(by omega):=(by dsimp[u4];congr 1;omega);rw[a0];exact L);have W:C.jK u0 Y:=r 0 (by omega);have N:C.jK Y J:=r 1 (by omega);have U:C.jK J Z:=r 2 (by omega);have a1:C.jK Z u4:=r 3 (by omega)
 have V:∀a b:ℕ,(ha:a<5)->(hb:b<5)->a≠b->P[a]'(by omega)≠P[b]'(by omega):=
   fun a b _ _ c0 c1=>c0 (jD b5 (by omega) (by omega) c1)
 have K:J=(J.1,J.2.1,0):=I8 rfl (I8 rfl m);rcases C.mT J.1 J.2.1 with⟨p1,p2,ku,a2,a3,b0,q⟩|⟨s',O,_⟩
 . rw[<-K] at a2 q;have F:p1=Y\/p1=Z :=(by have o:=C.jI m N U (V 3 1 (by omega) (by omega) (by decide));rw[o];exact C.kE m N a2);simp only[B5,A1,A6,D8,J5] at q;rcases F with rfl|rfl
   . have e:p2=u0\/p2=J:=by
      have o:=C.jI A W N (V 2 0 (by omega) (by omega) (by decide));rw[o];exact C.kE A W a3
     rcases e with rfl|rfl
     . have I:(J.1,J.2.1+1,ku)=Y:=C.kP Q b0 W;exact q.2.1.2 I.symm
     . exact q.1.2.1 rfl
   . have e:p2=J\/p2=u4:=by
      have o:=C.jI E U a1 (V 4 2 (by omega) (by omega) (by decide));rw[o];exact C.kE E U a3
     rcases e with rfl|rfl
     . exact q.1.2.1 rfl
     . have I:(J.1,J.2.1+1,ku)=Z:=C.kP R b0 a1.symm;exact q.2.1.2 I.symm
 . rw[<-K] at O;have o:=C.jI m N U (V 3 1 (by omega) (by omega) (by decide));have hc:=C.kE m N O;rw[<-o] at hc;rcases hc with h|h
   . have:(1:Fin 2)=0:=(A7 (fun z=>z.2.2) h).trans A;exact (by decide:(1:Fin 2)≠0) this
   . have:(1:Fin 2)=0:=(A7 (fun z=>z.2.2) h).trans E;exact (by decide:(1:Fin 2)≠0) this
lemma nA (C:nH G) (s:c9):C.lI s≠5:=by
 intro h5;have N:∀q:c9,C.lI q=1\/C.lI q=3\/C.lI q=5 :=(by intro q;have u4:=C.mK q;have q5:=C.mQ q;have h2:=C.mZ q;have h4:=C.mY q;have h6:=C.mX q;have h7:=C.mW q;omega);set R:Finset c9:=((Finset.univ:Finset c9).erase s).erase (C.jE s)
 have s3 : ∑ q∈R,C.lI q=8:=by
  have v1:=C.mI;have j1:s∈(Finset.univ:Finset c9):=A5 s
  have O:C.jE s∈(Finset.univ:Finset c9).erase s :=
    D5.mpr ⟨C.lU s,A5 _⟩
  have h1:=T7 (Finset.univ:Finset c9) C.lI j1;have h2:=T7 ((Finset.univ:Finset c9).erase s) C.lI O;change C.lI (C.jE s) + ∑ q∈R,C.lI q=_ at h2;have v2:C.lI (C.jE s)=5 :=(by rw[C.mE s];exact h5);omega
 have W:R.card=4:=by
  have h6:(Finset.univ:Finset c9).card=6:=by decide
  have O:C.jE s∈(Finset.univ:Finset c9).erase s :=
    D5.mpr ⟨C.lU s,A5 _⟩
  rw[G8 O,G8 (A5 s),h6]
 have m:∀q∈R,C.jE q∈R:=by
  intro q hq;simp only[R,D5,A5,I4] at hq ⊢;refine⟨?_,?_⟩
  . intro h;apply hq.2;rw[<-C.kV q,h,C.kV s]
  . intro h;apply hq.1;rw[<-C.kV q,h]
 have b4:∀q∈R,C.lI q≠5:=by
  intro q hq u3;have v3:=m q hq
  have q6:({q,C.jE q}: Finset c9)⊆R:=by
    intro x hx;simp at hx;rcases hx with rfl|rfl <;> assumption
  have q5:=Finset.sum_le_sum_of_subset (f:=C.lI) q6;rw[Finset.sum_pair (C.lU q).symm,C.mE q,u3] at q5;omega
 have q7:∃q3∈R,C.lI q3=3:=by
  by_contra U
  push Not at U
  have r1 : ∑ q∈R,C.lI q <= ∑ _q∈R,1:=by
    refine N8 fun q hq=>?_;rcases N q with h1|h3|q4
    . omega
    . exact (U q hq h3).elim
    . exact (b4 q hq q4).elim
  simp[W] at r1;omega
 have r2:∃q1∈R,C.lI q1=1:=by
  by_contra U
  push Not at U
  have n2 : ∑ _q∈R,3 <= ∑ q∈R,C.lI q:=by
    refine N8 fun q hq=>?_;rcases N q with h1|h3|q4
    . exact (U q hq h1).elim
    . omega
    . exact (b4 q hq q4).elim
  simp[W] at n2;omega
 obtain⟨q3,c0,K⟩:=q7;obtain⟨q1,m3,L⟩:=r2;set P:=C.iX s;have p0:P.length=6 :=(by have:=C.jN s;simp[lI] at h5;omega);have t0:(C.iX s).length=6:=p0
 have o:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
  F9.mp (C.kC s)
 have s0:P.Nodup:=C.kB s;have j3:=C.jJ s (k:=0) (by omega);have k0:=C.jJ s (k:=2) (by omega);let i0:=(P[0]'(by omega)).1;let j0:=(P[0]'(by omega)).2.1;let i1:=(P[1]'(by omega)).1;let i2:=(P[2]'(by omega)).1;let j2:=(P[2]'(by omega)).2.1;have k1:i0≠i1:=C.kI (o 0 (by omega));have k2:i1≠i2:=C.kI (o 1 (by omega))
 have k3:i0≠i2:=C.kN (o 0 (by omega)) (o 1 (by omega))
  (fun h=>by have:=jD s0 (by omega) (by omega) h;omega)
 have Y:s=(i0,j0):=(by have h0:=C.jO s;exact I8 (A7 Prod.fst h0).symm (A7 (fun z=>z.2.1) h0).symm)
 have r:C.jE s=(i2,j2+1):=by
  have e:=C.jH s;rw[G5] at e;have m1:P[5]'(by omega)=((C.jE s).1,(C.jE s).2,1):=(by have E:P[5]'(by omega)=P[P.length-1]'(by omega):=(by congr 1;omega);rw[E];exact e)
  exact I8 ((A7 Prod.fst m1).symm.trans k0.1)
    ((A7 (fun z=>z.2.1) m1).symm.trans k0.2)
 set Q:=C.iX q3;have u0:Q.length=4 :=(by have:=C.jN q3;simp[lI] at K;omega);have m2:=C.jJ q3 (k:=0) (by change 0+3<Q.length;omega)
 have V:(C.jE q3).1=q3.1:=by
  have h0:=C.jO q3;have e:=C.jH q3;rw[G5] at e;have e1:Q[3]'(by omega)=((C.jE q3).1,(C.jE q3).2,1):=(by have E:Q[3]'(by omega)=Q[Q.length-1]'(by omega):=(by congr 1;omega);rw[E];exact e)
  calc (C.jE q3).1=(Q[3]'(by omega)).1:=(A7 Prod.fst e1).symm
    _=(Q[0]'(by omega)).1:=m2.1
    _=q3.1:=A7 Prod.fst h0
 have F:(C.jE q3).2=q3.2+1:=by
  have h0:=C.jO q3;have e:=C.jH q3;rw[G5] at e;have e1:Q[3]'(by omega)=((C.jE q3).1,(C.jE q3).2,1):=(by have E:Q[3]'(by omega)=Q[Q.length-1]'(by omega):=(by congr 1;omega);rw[E];exact e)
  calc (C.jE q3).2=(Q[3]'(by omega)).2.1:=(A7 (fun z=>z.2.1) e1).symm
    _=(Q[0]'(by omega)).2.1+1:=m2.2
    _=q3.2+1:=A7 (fun z=>z.2.1+1) h0
 have Z:q3.1≠i0:=by
  intro h;have c1:q3≠s:=(D5.mp (D5.mp c0).2).1;have a0:C.jE q3≠s:=(D5.mp (D5.mp (m q3 c0)).2).1;rcases f5 q3.2 j0 with hj|hj
  . exact c1 (by rw[Y];exact I8 h hj.symm)
  . exact a0 (by rw[Y];exact I8 (V.trans h) (F.trans hj.symm))
 have a1:q3.1≠i2:=by
  intro h;have c2:q3≠C.jE s:=(D5.mp c0).1;have a2:C.jE q3≠C.jE s:=(D5.mp (m q3 c0)).1;rcases f5 q3.2 (j2+1) with hj|hj
  . exact c2 (by rw[r];exact I8 h hj.symm)
  . exact a2 (by rw[r];exact I8 (V.trans h) (F.trans hj.symm))
 have I:q3.1=i1:=X8 k1.symm k2 k3 Z a1
 have J:∀u∈({q1,C.jE q1}: Finset c9),u=(i0,j0+1)\/u=(i2,j2):=by
  intro u hu
  have s1:u∈R:=by
    simp only[B4,A8] at hu;rcases hu with rfl|rfl
    . exact m3
    . exact m q1 m3
  have b5:C.lI u=1:=by
    simp only[B4,A8] at hu;rcases hu with rfl|rfl
    . exact L
    . rw[C.mE];exact L
  have d0:u≠q3:=fun h=>by rw[h,K] at b5;omega
  have a3:u≠C.jE q3:=fun h=>by rw[h,C.mE,K] at b5;omega
  have e2:u≠s:=(D5.mp (D5.mp s1).2).1;have d1:u≠C.jE s:=(D5.mp s1).1
  have e0:u.1≠i1:=by
    intro h;rcases f5 q3.2 u.2 with hj|hj
    . exact d0 (I8 (h.trans I.symm) hj)
    . exact a3 (I8 (h.trans (V.trans I).symm) (hj.trans F.symm))
  have p1:u.1=i0\/u.1=i2:=by
    by_contra U
    push Not at U
    exact e0 (X8 k1.symm k2 k3 U.1 U.2)
  rcases p1 with h0|h2
  . left;rcases f5 j0 u.2 with hj|hj
    . exact (e2 (by rw[Y];exact I8 h0 hj)).elim
    . exact I8 h0 hj
  . right;rcases f5 (j2+1) u.2 with hj|hj
    . exact (d1 (by rw[r];exact I8 h2 hj)).elim
    . rw[r0] at hj;exact I8 h2 hj
 have A:C.jK (q1.1,q1.2,1) ((C.jE q1).1,(C.jE q1).2,1):=by
  have u1:(C.iX q1).length=2 :=(by have:=C.jN q1;simp[lI] at L;omega);have u2:=(F9.mp (C.kC q1)) 0 (by omega);have h0:=C.jO q1;have h1:(C.iX q1)[1]'(by omega)=((C.jE q1).1,(C.jE q1).2,1):=(by have e:=C.jH q1;rw[G5] at e;have E:(C.iX q1)[1]'(by omega)=(C.iX q1)[(C.iX q1).length-1]'(by omega):=(by congr 1;omega);rw[E];exact e);rwa[h0,h1] at u2
 have X:G.Adj (C.T.c i2 j2 1) (C.T.c i0 (j0+1) 1):=by
  rcases J q1 (by simp) with e3|f1 <;>
  rcases J (C.jE q1) (by simp) with f2|i3
  . exact (C.lU q1 (f2.trans e3.symm)).elim
  . rw[i3,e3] at A;exact A.symm
  . rw[f2,f1] at A;exact A
  . exact (C.lU q1 (i3.trans f1.symm)).elim
 have p2:(P[2]'(by omega)).2.2=0:=C.iZ s (by omega) (by omega) (by omega);have q0:(P[3]'(by omega)).2.2=0:=C.iZ s (by omega) (by omega) (by omega)
 have b0:G.Adj (C.T.c i2 j2 0) (C.T.c i0 (j0+1) 0):=by
  have s2:=o 2 (by omega)
  change G.Adj (C.T.c (P[2]'(by omega)).1 (P[2]'(by omega)).2.1 (P[2]'(by omega)).2.2)
    (C.T.c (P[3]'(by omega)).1 (P[3]'(by omega)).2.1 (P[3]'(by omega)).2.2) at s2
  rwa[p2,q0,j3.1,j3.2] at s2
 have q2:=(C.T.at_most_one_edge_between_subbranches C.hE b0 X).1;exact (by decide:(0:Fin 2)≠1) q2
lemma nB (C:nH G):False:=by
 have O:∀s:c9,C.lI s<=3 :=(by intro s;have j0:=C.mK s;have j1:=C.mQ s;have h4:=C.mY s;have h5:=C.nA s;have h6:=C.mX s;have h7:=C.mW s;omega);have Q:∀s:c9,C.lI s=3 :=(by have Z : ∑ s:c9,C.lI s = ∑ _s:c9,3 :=(by rw[C.mI];decide);have c2:=(Finset.sum_eq_sum_iff_of_le (s:=(Finset.univ:Finset c9)) (f:=C.lI) (g:=fun _=>3) (fun s _=>O s)).mp Z;exact fun s=>c2 s (A5 s))
 have R:∀s:c9,(C.jV s).2.2=0/\C.lY s=C.lY ((C.jV s).1,(C.jV s).2.1+1):=by
   intro s;set P:=C.iX s;have d0:P.length=4 :=(by have:=C.jN s;have h3:=Q s;simp[lI] at h3;omega);have f2:(C.iX s).length=4:=d0
   have E:∀j (hj:j+1<P.length),C.jK P[j] P[j+1]:=
     F9.mp (C.kC s)
   have h0:P.Nodup:=C.kB s;let u0:=P[0]'(by omega);let U:=P[1]'(by omega);let e2:=P[2]'(by omega);let u3:=P[3]'(by omega);have L:u0=(s.1,s.2,1):=C.jO s;have N:U=C.jV s:=C.lT s;have a0:u0.2.2=1 :=(by simp[L]);have e:U.2.2=0:=C.iZ s (by omega) (by omega) (by omega);have I:e2.2.2=0:=C.iZ s (by omega) (by omega) (by omega);have a1:u3.2.2=1 :=(by have V:=C.jZ s;rw[G5] at V;have d1:u3=P[P.length-1]'(by omega):=(by dsimp[u3];congr 1;omega);rw[d1];exact V);have W:C.jK u0 U:=E 0 (by omega);have a2:C.jK U e2:=E 1 (by omega);have e0:C.jK e2 u3:=E 2 (by omega)
   have b4:∀a b:ℕ,(ha:a<4)->(hb:b<4)->a≠b->P[a]'(by omega)≠P[b]'(by omega):=
     fun a b _ _ i3 c0=>i3 (jD h0 (by omega) (by omega) c0)
   have o:U=(U.1,U.2.1,0):=I8 rfl (I8 rfl e);refine⟨N▸e,?_⟩;rcases C.mT U.1 U.2.1 with⟨p1,p2,ku,e3,f1,i2,A⟩|⟨s',Y,c1⟩
   . exfalso;rw[<-o] at e3 A;simp only[B5,A1,A6,D8,J5] at A;have J:p1=u0\/p1=e2 :=(by have r:=C.jI e W a2 (b4 2 0 (by omega) (by omega) (by decide));rw[r];exact C.kE e W e3);rcases J with rfl|rfl
     . have a3:p2=U:=C.kP a0 f1 W;exact A.1.2.1 a3.symm
     . have K:p2=U\/p2=u3:=by
        have r:=C.jI I a2 e0 (b4 3 1 (by omega) (by omega) (by decide));rw[r];exact C.kE I a2 f1
       rcases K with rfl|rfl
       . exact A.1.2.1 rfl
       . have b5:(U.1,U.2.1+1,ku)=e2:=C.kP a1 i2 e0.symm;exact A.2.1.2 b5.symm
   . rw[<-o] at Y;have r:=C.jI e W a2 (b4 2 0 (by omega) (by omega) (by decide));have hc:=C.kE e W Y;rw[<-r] at hc;rcases hc with h|h
     . have b0:s'=s:=by
        rw[L] at h;exact I8 (A7 (fun z:l4=>z.1) h) (A7 (fun z:l4=>z.2.1) h)
       rw[<-N,<- b0];exact c1
     . exfalso;have:(1:Fin 2)=0:=(A7 (fun z=>z.2.2) h).trans I;exact (by decide:(1:Fin 2)≠0) this
 let F:c9->c9:=fun s=>((C.jV s).1,(C.jV s).2.1+1);have q:∀s,F s≠s :=(by intro s c0;have i0:(C.jV s).1=s.1:=A7 Prod.fst c0;exact C.kI (C.lD s) i0.symm);have m:∀s,C.lY (F s)=C.lY s:=fun s=>(R s).2.symm;by_cases X:∀s,F (F s)=s
 . exact C.mN F q X m
 . push Not at X
   obtain⟨s0,i1⟩:=X
   exact C.mH (q s0).symm i1.symm (q (F s0)).symm
     (m s0).symm ((m (F s0)).trans (m s0)).symm
end nH
end
lemma no_egr_7_6 :
  ∀(v:ℕ) (G:SimpleGraph (Fin v)) [DecidableRel G.Adj],¬OMA.S_arxiv_2401_08271.IsEgr G 3 7 6:=by
 intro v G _ hE;obtain⟨q,G',e,hconn,m,o⟩:=s5 hE (by decide);let _:=e;obtain⟨C⟩:=fU hconn m o;exact C.nB
end N2
namespace N3
open SimpleGraph OMA.S_arxiv_2401_08271 N1
section
variable {v:ℕ} {G:SimpleGraph (Fin v)}
structure nF (G:SimpleGraph (Fin v)) (v0:Fin v) where
 b1:Fin 3->Fin v
 b2:Fin 6->Fin v
 b3:Fin 12->Fin v
 adj01:∀i:Fin 3,G.Adj v0 (b1 i)
 adj12:∀s:Fin 6,G.Adj (b1 ⟨s.val/2,by omega⟩) (b2 s)
 adj23:∀x:Fin 12,G.Adj (b2 ⟨x.val/2,by omega⟩) (b3 x)
 vert_inj:Function.Injective (fun i:Fin 22 =>
  if h1:i.val=0 then v0
  else if h2:i.val<4 then b1 ⟨i.val-1,by omega⟩
  else if h3:i.val<10 then b2 ⟨i.val-4,by omega⟩
  else b3 ⟨i.val-10,by omega⟩)
def nF.vert {v0:Fin v} (T:nF G v0) (i:Fin 22):Fin v :=
 if h1:i.val=0 then v0
 else if h2:i.val<4 then T.b1 ⟨i.val-1,by omega⟩
 else if h3:i.val<10 then T.b2 ⟨i.val-4,by omega⟩
 else T.b3 ⟨i.val-10,by omega⟩
lemma nF.kT {v0:Fin v} (T:nF G v0):Function.Injective T.vert :=
 T.vert_inj
lemma nF.lV {v0:Fin v} (T:nF G v0):T.vert ⟨0,by omega⟩=v0:=rfl
lemma nF.mB {v0:Fin v} (T:nF G v0) (i:Fin 3):
  T.vert ⟨1+i.val,by omega⟩=T.b1 i:=by
 unfold nF.vert;have h1:(⟨1+i.val,by omega⟩:Fin 22).val≠0 :=(by dsimp;omega);have h2:(⟨1+i.val,by omega⟩:Fin 22).val<4 :=(by dsimp;omega);simp only[h1,h2,↓reduceDIte]
 congr 1;apply A9;dsimp;omega
lemma nF.mC {v0:Fin v} (T:nF G v0) (s:Fin 6):
  T.vert ⟨4+s.val,by omega⟩=T.b2 s:=by
 unfold nF.vert;have h1:(⟨4+s.val,by omega⟩:Fin 22).val≠0 :=(by dsimp;omega);have h2:¬((⟨4+s.val,by omega⟩:Fin 22).val<4):=(by dsimp;omega);have h3:(⟨4+s.val,by omega⟩:Fin 22).val<10 :=(by dsimp;omega);simp only[h1,h2,h3,↓reduceDIte]
 congr 1;apply A9;dsimp;omega
lemma nF.mD {v0:Fin v} (T:nF G v0) (x:Fin 12):
  T.vert ⟨10+x.val,by omega⟩=T.b3 x:=by
 unfold nF.vert;have h1:(⟨10+x.val,by omega⟩:Fin 22).val≠0 :=(by dsimp;omega);have h2:¬((⟨10+x.val,by omega⟩:Fin 22).val<4):=(by dsimp;omega);have h3:¬((⟨10+x.val,by omega⟩:Fin 22).val<10):=(by dsimp;omega);simp only[h1,h2,h3,↓reduceDIte]
 congr 1;apply A9;dsimp;omega
lemma nF.mF {v0:Fin v} (T:nF G v0) {i j:Fin 22} (h:i.val≠j.val):
  T.vert i≠T.vert j :=
 T.kT.ne (fun e=>h (A7 Fin.val e))
lemma nF.kU {v0:Fin v} (T:nF G v0):Function.Injective T.b1:=by intro i j h;have e:T.vert ⟨1+i.val,by omega⟩=T.vert ⟨1+j.val,by omega⟩ :=(by rw[T.mB,T.mB];exact h);have:=A7 Fin.val (T.kT e);apply A9;dsimp at this;omega
lemma nF.mL {v0:Fin v} (T:nF G v0):Function.Injective T.b2:=by intro i j h;have e:T.vert ⟨4+i.val,by omega⟩=T.vert ⟨4+j.val,by omega⟩ :=(by rw[T.mC,T.mC];exact h);have:=A7 Fin.val (T.kT e);apply A9;dsimp at this;omega
lemma nF.jS {v0:Fin v} (T:nF G v0):Function.Injective T.b3:=by intro i j h;have e:T.vert ⟨10+i.val,by omega⟩=T.vert ⟨10+j.val,by omega⟩ :=(by rw[T.mD,T.mD];exact h);have:=A7 Fin.val (T.kT e);apply A9;dsimp at this;omega
lemma nF.lG {v0:Fin v} (T:nF G v0) (i:Fin 3):v0≠T.b1 i:=by
 intro h
 exact T.mF (i:=⟨0,by omega⟩) (j:=⟨1+i.val,by omega⟩) (by dsimp;omega)
  (by rw[T.lV,T.mB];exact h)
lemma nF.jY {v0:Fin v} (T:nF G v0) (s:Fin 6):v0≠T.b2 s:=by
 intro h
 exact T.mF (i:=⟨0,by omega⟩) (j:=⟨4+s.val,by omega⟩) (by dsimp;omega)
  (by rw[T.lV,T.mC];exact h)
lemma nF.lN {v0:Fin v} (T:nF G v0) (x:Fin 12):v0≠T.b3 x:=by
 intro h
 exact T.mF (i:=⟨0,by omega⟩) (j:=⟨10+x.val,by omega⟩) (by dsimp;omega)
  (by rw[T.lV,T.mD];exact h)
lemma nF.kK {v0:Fin v} (T:nF G v0) (i:Fin 3) (s:Fin 6):T.b1 i≠T.b2 s:=by rw[<-T.mB i,<- T.mC s];exact T.mF (by dsimp;omega)
lemma nF.jF {v0:Fin v} (T:nF G v0) (i:Fin 3) (x:Fin 12):T.b1 i≠T.b3 x:=by rw[<-T.mB i,<- T.mD x];exact T.mF (by dsimp;omega)
lemma nF.jL {v0:Fin v} (T:nF G v0) (s:Fin 6) (x:Fin 12):T.b2 s≠T.b3 x:=by rw[<-T.mC s,<- T.mD x];exact T.mF (by dsimp;omega)
def g9 {v0:Fin v} (T:nF G v0):Finset (Fin v):=
 Finset.univ.image T.vert
lemma bO {v0:Fin v} (T:nF G v0):(g9 T).card=22:=by rw[g9,F8 _ T.kT];simp
lemma nF.kD {v0:Fin v} (T:nF G v0):v0∈g9 T :=
 A4.mpr ⟨⟨0,by omega⟩,A5 _,T.lV⟩
lemma nF.jC {v0:Fin v} (T:nF G v0) (i:Fin 3):T.b1 i∈g9 T :=
 A4.mpr ⟨⟨1+i.val,by omega⟩,A5 _,T.mB i⟩
lemma nF.iW {v0:Fin v} (T:nF G v0) (s:Fin 6):T.b2 s∈g9 T :=
 A4.mpr ⟨⟨4+s.val,by omega⟩,A5 _,T.mC s⟩
lemma nF.iV {v0:Fin v} (T:nF G v0) (x:Fin 12):T.b3 x∈g9 T :=
 A4.mpr ⟨⟨10+x.val,by omega⟩,A5 _,T.mD x⟩
lemma nF.kM {v0:Fin v} (T:nF G v0) (x y:Fin 12):
   ∃p:G.Walk (T.b3 x) (T.b3 y),p.IsPath/\(∀z∈p.support,z∈g9 T)/\(x=y->p.length=0)/\(x≠y->x.val/2=y.val/2->p.length=2)/\(x.val/2≠y.val/2->x.val/4=y.val/4->p.length=4)/\(x.val/4≠y.val/4->p.length=6/\s(T.b1 ⟨x.val/4,by omega⟩,v0)∈p.edges/\s(v0,T.b1 ⟨y.val/4,by omega⟩)∈p.edges/\s(T.b1 ⟨x.val/4,by omega⟩,T.b2 ⟨x.val/2,by omega⟩)∈p.edges):=by
 let m:Fin 6:=⟨x.val/2,by omega⟩;let q:Fin 6:=⟨y.val/2,by omega⟩;let o:Fin 3:=⟨m.val/2,by omega⟩;let e:Fin 3:=⟨q.val/2,by omega⟩;by_cases r:x=y
 . subst r;refine⟨Walk.nil,Walk.IsPath.nil,?_,fun _=>rfl,fun h=>(h rfl).elim,fun h=>(h rfl).elim,fun h=>(h rfl).elim⟩;intro z F;simp at F;subst F;exact T.iV x
 by_cases J:x.val/2=y.val/2
 . have K:m=q:=A9 J;have h2:G.Adj (T.b2 m) (T.b3 y):=K▸T.adj23 y;let p:G.Walk (T.b3 x) (T.b3 y):=Walk.cons (T.adj23 x).symm (Walk.cons h2 Walk.nil);have L:p.IsPath :=(by rw[D6];simp only[p,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨(T.jL m x).symm,T.jS.ne r⟩,T.jL m y⟩);refine⟨p,L,?_,fun h=>(r h).elim,fun _ _=>rfl,fun h=>(h J).elim,fun h=>(h (by omega)).elim⟩;intro z F;simp only[p,C4,G3,A1,A6,D8] at F;rcases F with rfl|rfl|rfl
   . exact T.iV x
   . exact T.iW m
   . exact T.iV y
 by_cases P:x.val/4=y.val/4
 . have N:o=e:=A9 (by simp[o,e,m,q];omega);have O:G.Adj (T.b1 o) (T.b2 q):=N▸T.adj12 q
   let p:G.Walk (T.b3 x) (T.b3 y):=
     Walk.cons (T.adj23 x).symm
      (Walk.cons (T.adj12 m).symm (Walk.cons O (Walk.cons (T.adj23 y) Walk.nil)))
   have L:p.IsPath :=(by rw[D6];simp only[p,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨(T.jL m x).symm,(T.jF o x).symm,(T.jL q x).symm,T.jS.ne r⟩,⟨(T.kK o m).symm,T.mL.ne (fun h=>J (A7 Fin.val h)),T.jL m y⟩,⟨T.kK o q,T.jF o y⟩,T.jL q y⟩);refine⟨p,L,?_,fun h=>(r h).elim,fun _ h=>(J h).elim,fun _ _=>rfl,fun h=>(h P).elim⟩;intro z F;simp only[p,C4,G3,A1,A6,D8] at F;rcases F with rfl|rfl|rfl|rfl|rfl
   . exact T.iV x
   . exact T.iW m
   . exact T.jC o
   . exact T.iW q
   . exact T.iV y
 . let p:G.Walk (T.b3 x) (T.b3 y):=
     Walk.cons (T.adj23 x).symm
      (Walk.cons (T.adj12 m).symm (Walk.cons (T.adj01 o).symm (Walk.cons (T.adj01 e) (Walk.cons (T.adj12 q) (Walk.cons (T.adj23 y) Walk.nil)))))
   have L:p.IsPath :=(by rw[D6];simp only[p,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];have A:o≠e:=fun h=>P (by have:=A7 Fin.val h;simp[o,e,m,q] at this;omega);have C:m≠q:=fun h=>J (A7 Fin.val h);exact⟨⟨(T.jL m x).symm,(T.jF o x).symm,(T.lN x).symm,(T.jF e x).symm,(T.jL q x).symm,T.jS.ne r⟩,⟨(T.kK o m).symm,(T.jY m).symm,(T.kK e m).symm,T.mL.ne C,T.jL m y⟩,⟨(T.lG o).symm,T.kU.ne A,T.kK o q,T.jF o y⟩,⟨T.lG e,T.jY q,T.lN y⟩,⟨T.kK e q,T.jF e y⟩,T.jL q y⟩);have E:o=⟨x.val/4,by omega⟩:=A9 (by dsimp[o,m];omega);have I:e=⟨y.val/4,by omega⟩:=A9 (by dsimp[e,q];omega);refine⟨p,L,?_,fun h=>(r h).elim,fun _ h=>(J h).elim,fun _ h=>(P h).elim,fun _=>⟨rfl,?_,?_,?_⟩⟩
   . intro z F;simp only[p,C4,G3,A1,A6,D8] at F;rcases F with rfl|rfl|rfl|rfl|rfl|rfl|rfl
     . exact T.iV x
     . exact T.iW m
     . exact T.jC o
     . exact T.kD
     . exact T.jC e
     . exact T.iW q
     . exact T.iV y
   . rw[<-E];simp[p,o]
   . rw[<-I];simp[p]
   . rw[<-E];simp[p,o,m,C9]
lemma s9 [DecidableRel G.Adj] {g l:ℕ} (hE:IsEgr G 3 g l) (hg:7<=g) (v0:Fin v):
  Nonempty (nF G v0):=by
 classical
 obtain⟨u0,u1,u2,q5,q6,q7,k2,k3,m1,_⟩:=Z3 hE v0
 let b1:Fin 3->Fin v:=fun i=>match i.val with|0=>u0|1=>u1|_=>u2
 have m:∀i:Fin 3,G.Adj v0 (b1 i):=fun i=>by fin_cases i <;> assumption
 have I:Function.Injective b1:=by
  intro i j L;fin_cases i <;> fin_cases j <;> simp[b1] at L ⊢
  . exact (k2 L).elim
  . exact (k3 L).elim
  . exact (k2 L.symm).elim
  . exact (m1 L).elim
  . exact (k3 L.symm).elim
  . exact (m1 L.symm).elim
 have i1:∀i:Fin 3,∃c0 c1:Fin v,G.Adj (b1 i) c0/\G.Adj (b1 i) c1/\v0≠c0/\v0≠c1/\c0≠c1 :=(by intro i;obtain⟨c0,c1,h4,h5,V,W,K,_⟩:=g3 hE (m i).symm;exact⟨c0,c1,h4,h5,V,W,K⟩)
 choose c0 c1 h4 h5 V W K using i1
 let b2:Fin 6->Fin v:=fun s =>
  if s.val%2=0 then c0 ⟨s.val/2,by omega⟩ else c1 ⟨s.val/2,by omega⟩
 have o:∀s:Fin 6,G.Adj (b1 ⟨s.val/2,by omega⟩) (b2 s):=fun s=>by
  unfold b2;split_ifs;exact h4 _;exact h5 _
 have i2:∀s:Fin 6,∃d0 d1:Fin v,G.Adj (b2 s) d0/\G.Adj (b2 s) d1/\b1 ⟨s.val/2,by omega⟩≠d0/\b1 ⟨s.val/2,by omega⟩≠d1/\d0≠d1 :=(by intro s;obtain⟨d0,d1,h6,h7,p1,p2,X,_⟩:=g3 hE (o s).symm;exact⟨d0,d1,h6,h7,p1,p2,X⟩)
 choose d0 d1 h6 h7 hbd0 hbd1 X using i2
 let b3:Fin 12->Fin v:=fun x =>
  if x.val%2=0 then d0 ⟨x.val/2,by omega⟩ else d1 ⟨x.val/2,by omega⟩
 have F:∀x:Fin 12,G.Adj (b2 ⟨x.val/2,by omega⟩) (b3 x):=fun x=>by
  unfold b3;split_ifs;exact h6 _;exact h7 _
 let vert:Fin 22->Fin v:=fun i =>
  if hi0:i.val=0 then v0
  else if hi1:i.val<4 then b1 ⟨i.val-1,by omega⟩
  else if hi2:i.val<10 then b2 ⟨i.val-4,by omega⟩
  else b3 ⟨i.val-10,by omega⟩
 have a0:∀i:Fin 22,∃p:G.Walk v0 (vert i),p.IsPath/\p.length<=3/\(i.val=0->p.length=0)/\((h1:0< i.val)->(h2:i.val<4)->p.length=1/\p.getVert 1=b1 ⟨i.val-1,by omega⟩)/\((h1:4<=i.val)->(h2:i.val<10)->p.length=2/\p.getVert 1=b1 ⟨(i.val-4)/2,by omega⟩/\p.getVert 2=b2 ⟨i.val-4,by omega⟩)/\((h1:10<=i.val)->p.length=3/\p.getVert 1=b1 ⟨(i.val-10)/4,by omega⟩/\p.getVert 2=b2 ⟨(i.val-10)/2,by omega⟩/\p.getVert 3=b3 ⟨i.val-10,by omega⟩):=by
  intro i;by_cases hi0:i.val=0
  . have E:v0=vert i:=by dsimp only[vert];rw[E6 hi0]
    refine⟨Walk.nil.copy rfl E,by simp,by simp,fun _=>by simp,
     fun h _=>by omega,fun h _=>by omega,fun h=>by omega⟩
  by_cases hi1:i.val<4
  . let N:Fin 3:=⟨i.val-1,by omega⟩;have E:b1 N=vert i :=(by dsimp only[vert];rw[E2 hi0,E6 hi1]);let p:G.Walk v0 (vert i):=(Walk.cons (m N) Walk.nil).copy rfl E
    have a1:(Walk.cons (m N) Walk.nil).IsPath :=
     Walk.IsPath.cons Walk.IsPath.nil (by simp[G.ne_of_adj (m N)])
    refine⟨p,by simpa [p] using a1,by simp[p],fun h=>by omega,fun _ _=>⟨by simp[p],by simp[p,N]⟩,
     fun h _=>by omega,fun h=>by omega⟩
  by_cases hi2:i.val<10
  . let s:Fin 6:=⟨i.val-4,by omega⟩;let N:Fin 3:=⟨s.val/2,by omega⟩;have A:v0≠b2 s :=(by unfold b2;split_ifs;exact V _;exact W _);have a1:(Walk.cons (m N) (Walk.cons (o s) Walk.nil)).IsPath :=(by rw[D6];simp only[C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨G.ne_of_adj (m N),A⟩,G.ne_of_adj (o s)⟩);have E:b2 s=vert i :=(by dsimp only[vert];rw[E2 hi0,E2 hi1,E6 hi2])
    let p:G.Walk v0 (vert i):=
     (Walk.cons (m N) (Walk.cons (o s) Walk.nil)).copy rfl E
    refine⟨p,by simpa [p] using a1,by simp[p],fun h=>by omega,
     fun _ h=>by omega,
     fun _ _=>⟨by simp[p],by simp[p,N,s],by simp[p,s]⟩,
     fun h=>by omega⟩
  . let x:Fin 12:=⟨i.val-10,by omega⟩;let s:Fin 6:=⟨x.val/2,by omega⟩;let N:Fin 3:=⟨s.val/2,by omega⟩;have A:v0≠b2 s :=(by unfold b2;split_ifs;exact V _;exact W _);have Y:b1 N≠b3 x :=(by unfold b3;split_ifs;exact hbd0 _;exact hbd1 _);have Z:v0≠b3 x :=(by intro p0;have m2:(Walk.cons (m N) (Walk.cons (o s) Walk.nil)).IsPath :=(by rw[D6];simp only[C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨G.ne_of_adj (m N),A⟩,G.ne_of_adj (o s)⟩);have O:G.Adj (b2 s) v0:=p0▸F x;have i3:=e6 hE _ m2 O (by simp);simp at i3;omega);have a1:(Walk.cons (m N) (Walk.cons (o s) (Walk.cons (F x) Walk.nil))).IsPath :=(by rw[D6];simp only[C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨G.ne_of_adj (m N),A,Z⟩,⟨G.ne_of_adj (o s),Y⟩,G.ne_of_adj (F x)⟩);have E:b3 x=vert i :=(by dsimp only[vert];rw[E2 hi0,E2 hi1,E2 hi2])
    let p:G.Walk v0 (vert i):=
     (Walk.cons (m N) (Walk.cons (o s) (Walk.cons (F x) Walk.nil))).copy rfl E
    refine⟨p,by simpa [p] using a1,by simp[p],fun h=>by omega,
     fun _ h=>by omega,fun _ h=>by omega,
     fun _=>⟨by simp[p],by
       simp only[p,Walk.getVert_copy,Walk.getVert_cons_succ,Walk.getVert_zero]
       congr 1;apply A9;dsimp[N,s,x];omega,
       by simp[p,s,x],by simp[p,x]⟩⟩
 have h0:Function.Injective vert:=by
  intro i j L;obtain⟨pi,q0,r1,hi0,hi1,hi2,q1⟩:=a0 i;obtain⟨pj,q2,r2,i0,e1,e2,e3⟩:=a0 j;let P:G.Walk v0 (vert i):=pj.copy rfl L.symm;have j0:P.IsPath :=(by simpa [P] using q2);have f1:pi=P :=(by by_contra b5;have i3:=f0 hE pi P q0 j0 b5;have q3:P.length=pj.length :=(by simp[P]);omega);have j1:pi.length=pj.length :=(by rw[f1];simp[P])
  have C:∀k,pi.getVert k=pj.getVert k:=fun k=>by rw[f1];simp[P]
  by_cases j2:i.val=0
  . have q4:=hi0 j2
    have Q:j.val=0:=by
     by_contra h;by_cases R:j.val<4
     . have:=(e1 (by omega) R).1;omega
     by_cases a2:j.val<10
     . have:=(e2 (by omega) a2).1;omega
     . have:=(e3 (by omega)).1;omega
    exact A9 (by omega)
  by_cases j3:i.val<4
  . have ⟨hl1,hs1⟩:=hi1 (by omega) j3
    have Q:j.val≠0:=fun h=>by have:=i0 h;omega
    have R:j.val<4:=by
     by_contra h;by_cases a2:j.val<10
     . have:=(e2 (by omega) a2).1;omega
     . have:=(e3 (by omega)).1;omega
    have ⟨_,hs1j⟩:=e1 (by omega) R
    have c2:(⟨i.val-1,by omega⟩:Fin 3)=⟨j.val-1,by omega⟩ :=
     I (hs1.symm.trans ((C 1).trans hs1j))
    exact A9 (by have:=A7 Fin.val c2;simp at this;omega)
  by_cases k0:i.val<10
  . have ⟨hl2,hg1i,hg2i⟩:=hi2 (by omega) k0
    have e0:4<=j.val:=by
     by_contra h;by_cases Q:j.val=0
     . have:=i0 Q;omega
     . have:=(e1 (by omega) (by omega)).1;omega
    have a3:j.val<10 :=(by by_contra h;have:=(e3 (by omega)).1;omega);have ⟨_,hg1j,hg2j⟩:=e2 e0 a3
    have U:(⟨(i.val-4)/2,by omega⟩:Fin 3)=⟨(j.val-4)/2,by omega⟩ :=
     I (hg1i.symm.trans ((C 1).trans hg1j))
    have f2:(i.val-4)/2=(j.val-4)/2:=A7 Fin.val U
    have e:b2 ⟨i.val-4,by omega⟩=b2 ⟨j.val-4,by omega⟩ :=
     hg2i.symm.trans ((C 2).trans hg2j)
    have k1:(i.val-4)%2=(j.val-4)%2:=by
     by_contra b5;unfold b2 at e;by_cases hm:(i.val-4)%2=0
     . have J:(j.val-4)%2≠0 :=(by omega);simp only[hm,J,↓reduceIte] at e;have r:(⟨(i.val-4)/2,by omega⟩:Fin 3)=⟨(j.val-4)/2,by omega⟩:=A9 f2;rw[r] at e;exact K _ e
     . have J:(j.val-4)%2=0 :=(by omega);simp only[hm,J,↓reduceIte] at e;have r:(⟨(i.val-4)/2,by omega⟩:Fin 3)=⟨(j.val-4)/2,by omega⟩:=A9 f2;rw[r] at e;exact K _ e.symm
    exact A9 (by omega)
  . have ⟨hl3,hg1i,hg2i,hg3i⟩:=q1 (by omega)
    have b0:10<=j.val:=by
     by_contra h;by_cases Q:j.val=0
     . have:=i0 Q;omega
     by_cases R:j.val<4
     . have:=(e1 (by omega) R).1;omega
     . have:=(e2 (by omega) (by omega)).1;omega
    have ⟨_,hg1j,hg2j,hg3j⟩:=e3 b0
    have U:(⟨(i.val-10)/4,by omega⟩:Fin 3)=⟨(j.val-10)/4,by omega⟩ :=
     I (hg1i.symm.trans ((C 1).trans hg1j))
    have m3:(i.val-10)/4=(j.val-10)/4:=A7 Fin.val U
    have e:b2 ⟨(i.val-10)/2,by omega⟩=b2 ⟨(j.val-10)/2,by omega⟩ :=
     hg2i.symm.trans ((C 2).trans hg2j)
    have b4:(i.val-10)/2=(j.val-10)/2:=by
     have n2:((i.val-10)/2)%2=((j.val-10)/2)%2:=by
       by_contra b5;unfold b2 at e;by_cases hm:((i.val-10)/2)%2=0
       . have J:((j.val-10)/2)%2≠0 :=(by omega);simp only[hm,J,↓reduceIte] at e
         have r:(⟨(i.val-10)/2/2,by omega⟩:Fin 3)=⟨(j.val-10)/2/2,by omega⟩ :=
          A9 (by dsimp;omega)
         rw[r] at e;exact K _ e
       . have J:((j.val-10)/2)%2=0 :=(by omega);simp only[hm,J,↓reduceIte] at e
         have r:(⟨(i.val-10)/2/2,by omega⟩:Fin 3)=⟨(j.val-10)/2/2,by omega⟩ :=
          A9 (by dsimp;omega)
         rw[r] at e;exact K _ e.symm
     omega
    have q:b3 ⟨i.val-10,by omega⟩=b3 ⟨j.val-10,by omega⟩ :=
     hg3i.symm.trans ((C 3).trans hg3j)
    have k1:(i.val-10)%2=(j.val-10)%2:=by
     by_contra b5;unfold b3 at q;by_cases hm:(i.val-10)%2=0
     . have J:(j.val-10)%2≠0 :=(by omega);simp only[hm,J,↓reduceIte] at q
       have r:(⟨(i.val-10)/2,by omega⟩:Fin 6)=⟨(j.val-10)/2,by omega⟩ :=
         A9 b4
       rw[r] at q;exact X _ q
     . have J:(j.val-10)%2=0 :=(by omega);simp only[hm,J,↓reduceIte] at q
       have r:(⟨(i.val-10)/2,by omega⟩:Fin 6)=⟨(j.val-10)/2,by omega⟩ :=
         A9 b4
       rw[r] at q;exact X _ q.symm
    exact A9 (by omega)
 exact⟨⟨b1,b2,b3,m,o,F,h0⟩⟩
lemma nF.jT [DecidableRel G.Adj] {g l:ℕ} (hE:IsEgr G 3 g l)
  {v0:Fin v} (T:nF G v0):
  G.neighborFinset v0={T.b1 0,T.b1 1,T.b1 2}:=by
 have m:({T.b1 0,T.b1 1,T.b1 2}: Finset (Fin v))⊆G.neighborFinset v0:=by
  intro z o;simp at o;rcases o with rfl|rfl|rfl <;>
   exact (G.mem_neighborFinset _ _).mpr (T.adj01 _)
 have e:({T.b1 0,T.b1 1,T.b1 2}: Finset (Fin v)).card=3:=by
  rw[D0,C5]
  . exact T.kU.ne (by decide)
  . simp[T.kU.ne (by decide:(0:Fin 3)≠1),T.kU.ne (by decide:(0:Fin 3)≠2)]
 exact (E5 m (by rw[G.card_neighborFinset_eq_degree,hE.1 v0,e])).symm
lemma nF.jB [DecidableRel G.Adj] {g l:ℕ} (hE:IsEgr G 3 g l)
  {v0:Fin v} (T:nF G v0) (i:Fin 3):
  G.neighborFinset (T.b1 i)={v0,T.b2 ⟨2*i.val,by omega⟩,T.b2 ⟨2*i.val+1,by omega⟩}:=by
 have r:G.Adj (T.b1 i) v0:=(T.adj01 i).symm;have A:G.Adj (T.b1 i) (T.b2 ⟨2*i.val,by omega⟩):=(by have:=T.adj12 ⟨2*i.val,by omega⟩;have hi:(⟨(2*i.val)/2,by omega⟩:Fin 3)=i:=A9 (by dsimp;omega);rwa[hi] at this);have C:G.Adj (T.b1 i) (T.b2 ⟨2*i.val+1,by omega⟩):=(by have:=T.adj12 ⟨2*i.val+1,by omega⟩;have hi:(⟨(2*i.val+1)/2,by omega⟩:Fin 3)=i:=A9 (by dsimp;omega);rwa[hi] at this)
 have m:({v0,T.b2 ⟨2*i.val,by omega⟩,T.b2 ⟨2*i.val+1,by omega⟩}: Finset (Fin v)) ⊆
   G.neighborFinset (T.b1 i):=by
  intro z q;simp at q;rcases q with rfl|rfl|rfl <;>
   exact (G.mem_neighborFinset _ _).mpr ‹_›
 have o:T.b2 ⟨2*i.val,by omega⟩≠T.b2 ⟨2*i.val+1,by omega⟩ :=
  T.mL.ne (by intro h;have:=A7 Fin.val h;dsimp at this;omega)
 have e:({v0,T.b2 ⟨2*i.val,by omega⟩,T.b2 ⟨2*i.val+1,by omega⟩}: Finset (Fin v)).card=3 :=(by rw[D0,C5 o];simp[T.jY]);exact (E5 m (by rw[G.card_neighborFinset_eq_degree,hE.1 (T.b1 i),e])).symm
lemma nF.jA [DecidableRel G.Adj] {g l:ℕ} (hE:IsEgr G 3 g l)
  {v0:Fin v} (T:nF G v0) (s:Fin 6):
  G.neighborFinset (T.b2 s) =
   {T.b1 ⟨s.val/2,by omega⟩,T.b3 ⟨2*s.val,by omega⟩,T.b3 ⟨2*s.val+1,by omega⟩}:=by
 have A:G.Adj (T.b2 s) (T.b1 ⟨s.val/2,by omega⟩):=(T.adj12 s).symm;have C:G.Adj (T.b2 s) (T.b3 ⟨2*s.val,by omega⟩):=(by have:=T.adj23 ⟨2*s.val,by omega⟩;have q:(⟨(2*s.val)/2,by omega⟩:Fin 6)=s:=A9 (by dsimp;omega);rwa[q] at this);have E:G.Adj (T.b2 s) (T.b3 ⟨2*s.val+1,by omega⟩):=(by have:=T.adj23 ⟨2*s.val+1,by omega⟩;have q:(⟨(2*s.val+1)/2,by omega⟩:Fin 6)=s:=A9 (by dsimp;omega);rwa[q] at this)
 have m:({T.b1 ⟨s.val/2,by omega⟩,T.b3 ⟨2*s.val,by omega⟩,T.b3 ⟨2*s.val+1,by omega⟩}: Finset (Fin v)) ⊆
   G.neighborFinset (T.b2 s):=by
  intro z r;simp at r;rcases r with rfl|rfl|rfl <;>
   exact (G.mem_neighborFinset _ _).mpr ‹_›
 have o:T.b3 ⟨2*s.val,by omega⟩≠T.b3 ⟨2*s.val+1,by omega⟩ :=
  T.jS.ne (by intro h;have:=A7 Fin.val h;dsimp at this;omega)
 have e:({T.b1 ⟨s.val/2,by omega⟩,T.b3 ⟨2*s.val,by omega⟩,T.b3 ⟨2*s.val+1,by omega⟩}: Finset (Fin v)).card=3 :=(by rw[D0,C5 o];simp[T.jF]);exact (E5 m (by rw[G.card_neighborFinset_eq_degree,hE.1 (T.b2 s),e])).symm
lemma nF.mS [DecidableRel G.Adj] {l:ℕ} (hE:IsEgr G 3 8 l)
  {v0:Fin v} (T:nF G v0) (x y:Fin 12):¬G.Adj (T.b3 x) (T.b3 y):=by
 intro hadj;have r:x≠y:=fun h=>G.loopless.irrefl _ (h▸hadj);obtain⟨p,F,_,_,e,m,o⟩:=T.kM x y
 have q:2<=p.length/\p.length<=6:=by
  by_cases A:x.val/2=y.val/2
  . have:=e r A;omega
  by_cases C:x.val/4=y.val/4
  . have:=m A C;omega
  . have:=(o C).1;omega
 have E:=e6 hE p F hadj.symm q.1;omega
lemma nF.jQ [DecidableRel G.Adj] {l:ℕ} (hE:IsEgr G 3 8 l)
   {v0:Fin v} (T:nF G v0) (x:Fin 12) {z:Fin v}
   (hadj:G.Adj (T.b3 x) z) (A:z∈g9 T):
   z=T.b2 ⟨x.val/2,by omega⟩:=by
 obtain⟨i,_,rfl⟩:=A4.mp A;by_cases m:i.val=0
 . exfalso;have e:T.vert i=v0 :=(by dsimp only[nF.vert];rw[E6 m]);rw[e] at hadj
   rcases a6 (T.jT hE) hadj.symm with h|h|h <;>
     exact (T.jF _ x).symm h
 by_cases o:i.val<4
 . exfalso;let b:Fin 3:=⟨i.val-1,by omega⟩;have e:T.vert i=T.b1 b :=(by dsimp only[nF.vert];rw[E2 m,E6 o]);rw[e] at hadj;rcases a6 (T.jB hE b) hadj.symm with h|h|h
   . exact (T.lN x).symm h
   . exact (T.jL _ x).symm h
   . exact (T.jL _ x).symm h
 by_cases q:i.val<10
 . let s:Fin 6:=⟨i.val-4,by omega⟩;have e:T.vert i=T.b2 s :=(by dsimp only[nF.vert];rw[E2 m,E2 o,E6 q]);rw[e] at hadj ⊢;rcases a6 (T.jA hE s) hadj.symm with h|h|h
   . exact ((T.jF _ x).symm h).elim
   . have r:=A7 Fin.val (T.jS h);dsimp at r
     congr 1;apply A9;dsimp;omega
   . have r:=A7 Fin.val (T.jS h);dsimp at r
     congr 1;apply A9;dsimp;omega
 . exfalso;let y:Fin 12:=⟨i.val-10,by omega⟩;have e:T.vert i=T.b3 y :=(by dsimp only[nF.vert];rw[E2 m,E2 o,E2 q]);rw[e] at hadj;exact T.mS hE x y hadj
end
section
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
def d6 {v0:Fin v} (T:nF G v0):Finset (Fin v):=
 Finset.univ.filter (fun w=>w∉g9 T /\ ∃x:Fin 12,G.Adj (T.b3 x) w)
def a8 {v0:Fin v} (T:nF G v0) (w:Fin v):Finset (Fin 12):=
 Finset.univ.filter (fun x:Fin 12=>G.Adj (T.b3 x) w)
def l8 {v0:Fin v} (T:nF G v0) (x:Fin 12):Finset (Fin v):=
 (d6 T).filter (fun w=>G.Adj (T.b3 x) w)
lemma a7 {v0:Fin v} {T:nF G v0} {w:Fin v}:
  w∈d6 T↔w∉g9 T /\ ∃x:Fin 12,G.Adj (T.b3 x) w:=by
 simp[d6]
lemma a5 {v0:Fin v} {T:nF G v0} {w:Fin v} {x:Fin 12}:
  x∈a8 T w↔G.Adj (T.b3 x) w:=by
 simp[a8]
lemma r8 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0) (x:Fin 12):
  (l8 T x).card=2:=by
 have m:l8 T x=(G.neighborFinset (T.b3 x)).erase (T.b2 ⟨x.val/2,by omega⟩):=by
  ext w
  simp only[l8,A0,a7,D5,mem_neighborFinset];constructor
  . rintro⟨⟨e,_⟩,hadj⟩;exact⟨fun h=>e (h▸T.iW _),hadj⟩
  . rintro⟨o,hadj⟩;refine⟨⟨fun e=>o (T.jQ hE x hadj e),⟨x,hadj⟩⟩,hadj⟩
 rw[m,G8 ((G.mem_neighborFinset _ _).mpr (T.adj23 x).symm),G.card_neighborFinset_eq_degree,hE.1 (T.b3 x)]
lemma g4 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
   {w:Fin v} (A:w∈d6 T):
   1<=(a8 T w).card/\(a8 T w).card<=3:=by
 obtain⟨_,x0,o⟩:=a7.mp A;constructor
 . exact J8.mpr ⟨x0,a5.mpr o⟩
 . have e:(a8 T w).card<=(G.neighborFinset w).card:=by
    have m:((a8 T w).image T.b3).card=(a8 T w).card :=
     F8 _ T.jS
    rw[<-m];refine C8 ?_;intro z q;obtain⟨x,r,rfl⟩:=A4.mp q;exact (G.mem_neighborFinset _ _).mpr (a5.mp r).symm
   rw[G.card_neighborFinset_eq_degree,hE.1 w] at e;exact e
lemma f3 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {w:Fin v} (P:w∈d6 T) {x y:Fin 12}
  (Q:x∈a8 T w) (K:y∈a8 T w) (I:x≠y):
  x.val/4≠y.val/4:=by
 intro L;have A:w∉g9 T:=(a7.mp P).1;obtain⟨p,N,q,_,m,o,_⟩:=T.kM x y;have e:w∉p.support:=fun O=>A (q w O);let r:G.Walk (T.b3 x) w:=p.append (Walk.cons (a5.mp K) Walk.nil);have C:r.IsPath:=f9 p N (a5.mp K) e
 have E:p.length=2\/p.length=4:=by
  by_cases J:x.val/2=y.val/2
  . exact B8 (m I J)
  . exact B7 (o J L)
 have F:=e6 hE r C (a5.mp Q).symm (by simp[r];omega);simp[r] at F;omega
lemma X9 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
   {N I:Fin v} (Q:N∈d6 T) (b0:I∈d6 T) (J:N≠I)
   {x F y:Fin 12}
   (R:x∈a8 T N) (U:y∈a8 T N)
   (b4:F∈a8 T I) (b5:y∈a8 T I)
   (V:x.val/2=F.val/2):x=y:=by
 by_contra K;have e:N∉g9 T:=(a7.mp Q).1;have m:I∉g9 T:=(a7.mp b0).1;have X:x.val/4≠y.val/4:=f3 hE T Q R U K;have P:F≠y:=fun h=>X (by rw[<-h];omega);have o:G.Adj (T.b3 x) N:=a5.mp R;have r:G.Adj (T.b3 y) N:=a5.mp U;have A:G.Adj (T.b3 F) I:=a5.mp b4;have C:G.Adj (T.b3 y) I:=a5.mp b5;obtain⟨p1,a0,a1,a2,a3,_,_⟩:=T.kM x F
 have W:p1.length<=2:=by
   by_cases E:x=F
   . rw[a2 E];omega
   . rw[a3 E V]
 by_cases E:x=F
 . subst E
   let q:G.Walk (T.b3 x) I :=
    Walk.cons o (Walk.cons r.symm (Walk.cons C Walk.nil))
   have hq:q.IsPath :=(by rw[D6];simp only[q,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨fun h=>e (h▸T.iV x),T.jS.ne K,fun h=>m (h▸T.iV x)⟩,⟨fun h=>e (h.symm▸T.iV y),J⟩,fun h=>m (h▸T.iV y)⟩);have L:=e6 hE q hq A.symm (by simp[q]);simp[q] at L
 .
   let O:G.Walk (T.b3 x) (T.b3 F):=
    Walk.cons o (Walk.cons r.symm (Walk.cons C (Walk.cons A.symm Walk.nil)))
   have Y:O.IsPath :=(by rw[D6];simp only[O,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨fun h=>e (h▸T.iV x),T.jS.ne K,fun h=>m (h▸T.iV x),T.jS.ne E⟩,⟨fun h=>e (h.symm▸T.iV y),J,fun h=>e (h.symm▸T.iV F)⟩,⟨fun h=>m (h▸T.iV y),T.jS.ne P.symm⟩,fun h=>m (h.symm▸T.iV F)⟩);have Z:p1≠O :=(by intro h;have:=A7 Walk.length h;simp[O] at this;omega);have L:=f0 hE p1 O a0 Y Z;simp[O] at L;omega
lemma hF {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {r A q:Fin v} (E:r∈d6 T) (F:A∈d6 T) (I:q∈d6 T)
  (J:r≠A) (K:r≠q) (L:A≠q)
  {a b c:Fin 12} (N:a≠b) (O:a≠c) (P:b≠c)
  (Q:a∈a8 T r) (R:b∈a8 T r)
  (U:b∈a8 T A) (V:c∈a8 T A)
  (W:c∈a8 T q) (X:a∈a8 T q):False:=by
 have e:r∉g9 T:=(a7.mp E).1;have m:A∉g9 T:=(a7.mp F).1;have o:q∉g9 T:=(a7.mp I).1
 let p:G.Walk (T.b3 a) q :=
  Walk.cons (a5.mp Q)
   (Walk.cons (a5.mp R).symm (Walk.cons (a5.mp U) (Walk.cons (a5.mp V).symm (Walk.cons (a5.mp W) Walk.nil))))
 have Y:p.IsPath :=(by rw[D6];simp only[p,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨fun h=>e (h▸T.iV a),T.jS.ne N,fun h=>m (h▸T.iV a),T.jS.ne O,fun h=>o (h▸T.iV a)⟩,⟨fun h=>e (h.symm▸T.iV b),J,fun h=>e (h.symm▸T.iV c),K⟩,⟨fun h=>m (h▸T.iV b),T.jS.ne P,fun h=>o (h▸T.iV b)⟩,⟨fun h=>m (h.symm▸T.iV c),L⟩,fun h=>o (h▸T.iV c)⟩);have C:=e6 hE p Y (a5.mp X).symm (by simp[p]);simp[p] at C
lemma Y1 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {q C:Fin v} (X:q∈d6 T) (Y:C∈d6 T) (hadj:G.Adj q C)
  {x y:Fin 12} (hx:x∈a8 T q) (hy:y∈a8 T C):
  x.val/4≠y.val/4:=by
 intro hb;have r:q∉g9 T:=(a7.mp X).1;have F:C∉g9 T:=(a7.mp Y).1;have I:q≠C:=G.ne_of_adj hadj;obtain⟨p,hp,A,R,U,V,_⟩:=T.kM x y;have m:q∉p.support:=fun W=>r (A q W);have o:C∉p.support:=fun W=>F (A C W)
 have N:p.length<=4:=by
  by_cases J:x=y
  . rw[R J];omega
  by_cases Z:x.val/2=y.val/2
  . rw[U J Z];omega
  . rw[V Z hb]
 let E:G.Walk (T.b3 x) C:=p.append (Walk.cons (a5.mp hy) Walk.nil);have O:E.IsPath:=f9 p hp (a5.mp hy) o;have e:q∉E.support :=(by have K:q≠T.b3 y:=fun h=>r (h▸T.iV y);rw[G9];simp[m,I,K]);let L:G.Walk (T.b3 x) q:=E.append (Walk.cons hadj.symm Walk.nil);have P:L.IsPath:=f9 E O hadj.symm e;have Q:=e6 hE L P (a5.mp hx).symm (by simp[L,E]);simp[L,E] at Q;omega
lemma Z4 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  (C:∀w∈d6 T,2<=(a8 T w).card)
  {E F:Fin v} (o:E∈d6 T) (q:F∈d6 T):
  ¬G.Adj E F:=by
 intro hadj;let B1:Finset (Fin 3):=(a8 T E).image (fun x=>⟨x.val/4,by omega⟩);let B2:Finset (Fin 3):=(a8 T F).image (fun x=>⟨x.val/4,by omega⟩);have O:B1.card=(a8 T E).card :=(by refine K5 fun x r y A h=>?_;by_contra e;exact f3 hE T o r A e (A7 Fin.val h));have P:B2.card=(a8 T F).card :=(by refine K5 fun x r y A h=>?_;by_contra e;exact f3 hE T q r A e (A7 Fin.val h))
 have m:Disjoint B1 B2:=by
  rw[K2];intro b I J;obtain⟨x,r,K⟩:=A4.mp I;obtain⟨y,A,L⟩:=A4.mp J
  exact Y1 hE T o q hadj r A
   (A7 Fin.val (K.trans L.symm))
 have Q:=E1 m;have N:(B1∪B2).card<=3 :=(by have:=Finset.card_le_univ (B1∪B2);simpa using this);have h1:=C E o;have h2:=C F q;omega
end
section
open scoped Classical
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
def c6 {v0:Fin v} (T:nF G v0) (w:Fin v) (i:Fin 3):Prop :=
 ∃x∈a8 T w,x.val/4=i.val
def d9 {v0:Fin v} (T:nF G v0) (w:Fin v) (s:Fin 6):Prop :=
 ∃x∈a8 T w,x.val/2=s.val
noncomputable def d2 {v0:Fin v} (T:nF G v0):Finset (Fin v):=
 (d6 T).filter (fun w=>2<=(a8 T w).card)
noncomputable def j6 {v0:Fin v} (T:nF G v0):Finset (Fin v):=
 (d6 T).filter (fun w=>(a8 T w).card=3)
noncomputable def Y8 {v0:Fin v} (T:nF G v0):Finset (Fin v):=
 (d6 T).filter (fun w=>(a8 T w).card=1)
noncomputable def k9 {v0:Fin v} (T:nF G v0) (i j:Fin 3):Finset (Fin v):=
 (d6 T).filter (fun w=>c6 T w i/\c6 T w j)
noncomputable def g1 {v0:Fin v} (T:nF G v0) (i j:Fin 3):Finset (Fin v):=
 (d6 T).filter (fun w=>(a8 T w).card=2/\c6 T w i/\c6 T w j)
def i9 {v0:Fin v} (T:nF G v0) (w:Fin v) (x y:Fin 12):
  Finset (Sym2 (Fin v)):=
 let m:Fin 6:=⟨x.val/2,by omega⟩;let o:Fin 6:=⟨y.val/2,by omega⟩;let q:Fin 3:=⟨x.val/4,by omega⟩;let e:Fin 3:=⟨y.val/4,by omega⟩
 {s(v0,T.b1 q),s(T.b1 q,T.b2 m),s(T.b2 m,T.b3 x),s(T.b3 x,w),s(w,T.b3 y),s(T.b3 y,T.b2 o),s(T.b2 o,T.b1 e),s(T.b1 e,v0)}
lemma w5 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {w:Fin v} (P:w∈d6 T) {x y:Fin 12}
  (Q:x∈a8 T w) (R:y∈a8 T w) (J:x.val/4≠y.val/4):
  i9 T w x y∈b9 G 8:=by
 rw[c4,g2];have o:w∉g9 T:=(a7.mp P).1;let A:Fin 6:=⟨x.val/2,by omega⟩;let C:Fin 6:=⟨y.val/2,by omega⟩;let E:Fin 3:=⟨x.val/4,by omega⟩;let m:Fin 3:=⟨y.val/4,by omega⟩;have q:E≠m:=fun h=>J (A7 Fin.val h);have r:A≠C:=fun h=>J (by have:=A7 Fin.val h;dsimp[A,C] at this;omega);have F:x≠y:=fun h=>J (by rw[h]);have K:G.Adj (T.b1 E) (T.b2 A):=(by have:=T.adj12 A;have I:(⟨A.val/2,by omega⟩:Fin 3)=E:=A9 (by dsimp[A,E];omega);rwa[I] at this);have L:G.Adj (T.b1 m) (T.b2 C):=(by have:=T.adj12 C;have I:(⟨C.val/2,by omega⟩:Fin 3)=m:=A9 (by dsimp[C,m];omega);rwa[I] at this)
 let p:G.Walk (T.b1 E) v0 :=
  Walk.cons K
   (Walk.cons (T.adj23 x) (Walk.cons (a5.mp Q) (Walk.cons (a5.mp R).symm (Walk.cons (T.adj23 y).symm (Walk.cons L.symm (Walk.cons (T.adj01 m).symm Walk.nil))))))
 have N:p.IsPath :=(by rw[D6];simp only[p,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨T.kK E A,T.jF E x,fun h=>o (h▸T.jC E),T.jF E y,T.kK E C,T.kU.ne q,(T.lG E).symm⟩,⟨T.jL A x,fun h=>o (h▸T.iW A),T.jL A y,T.mL.ne r,(T.kK m A).symm,(T.jY A).symm⟩,⟨fun h=>o (h▸T.iV x),T.jS.ne F,(T.jL C x).symm,(T.jF m x).symm,(T.lN x).symm⟩,⟨fun h=>o (h.symm▸T.iV y),fun h=>o (h.symm▸T.iW C),fun h=>o (h.symm▸T.jC m),fun h=>o (h.symm▸T.kD)⟩,⟨(T.jL C y).symm,(T.jF m y).symm,(T.lN y).symm⟩,⟨(T.kK m C).symm,(T.jY C).symm⟩,(T.lG m).symm⟩);let c:G.Walk v0 v0:=Walk.cons (T.adj01 E) p;have O:c.IsCycle:=s4 N (by simp[p]);refine⟨v0,c,O,by simp[c,p],?_⟩
 ext e
 simp only[c,p,i9,F5,Walk.edges_nil,List.toFinset_cons,List.toFinset_nil,B4,A8,T9,D8];rfl
omit [DecidableRel G.Adj] in
lemma eightCycleSet_mem_b1 {v0:Fin v} (T:nF G v0) (w:Fin v) (x y:Fin 12):
  s(v0,T.b1 ⟨x.val/4,by omega⟩)∈i9 T w x y /\
  s(v0,T.b1 ⟨y.val/4,by omega⟩)∈i9 T w x y:=by
 simp[i9,C9]
lemma k8 {v0:Fin v} (T:nF G v0) {a b c d:Fin v}
   (m:a∈g9 T) (o:b∈g9 T) (e:c∉g9 T):s(a,b)≠s(c,d)/\s(a,b)≠s(d,c):=by
 constructor
 . intro h;rw[G0] at h;rcases h with⟨rfl,_⟩|⟨_,rfl⟩
   . exact e m
   . exact e o
 . intro h;rw[G0] at h;rcases h with⟨_,rfl⟩|⟨rfl,_⟩
   . exact e o
   . exact e m
lemma Y2 {v0:Fin v} (T:nF G v0) {w:Fin v} (I:w∈d6 T)
   {x y:Fin 12} (C:x.val/4≠y.val/4) (s:Fin 6):
   s(T.b1 ⟨x.val/4,by omega⟩,T.b2 s)∈i9 T w x y↔s.val=x.val/2:=by
 have o:w∉g9 T:=(a7.mp I).1;let m:Fin 3:=⟨x.val/4,by omega⟩;let A:Fin 3:=⟨y.val/4,by omega⟩;let r:Fin 6:=⟨x.val/2,by omega⟩;let E:Fin 6:=⟨y.val/2,by omega⟩;have e:m≠A:=fun h=>C (A7 Fin.val h);constructor
 . intro F;simp only[i9,B4,A8] at F;rcases F with h|h|h|h|h|h|h|h
   . rw[G0] at h;rcases h with⟨h1,_⟩|⟨_,h2⟩
     . exact ((T.lG m).symm h1).elim
     . exact ((T.jY s).symm h2).elim
   . rw[G0] at h;rcases h with⟨_,h2⟩|⟨h1,_⟩
     . exact A7 Fin.val (T.mL h2)
     . exact (T.kK m r h1).elim
   . rw[G0] at h;rcases h with⟨h1,_⟩|⟨h1,_⟩
     . exact (T.kK m r h1).elim
     . exact (T.jF m x h1).elim
   . exact ((k8 T (T.jC m) (T.iW s) o).2 h).elim
   . exact ((k8 T (T.jC m) (T.iW s) o).1 h).elim
   . rw[G0] at h;rcases h with⟨h1,_⟩|⟨h1,_⟩
     . exact (T.jF m y h1).elim
     . exact (T.kK m E h1).elim
   . rw[G0] at h;rcases h with⟨h1,_⟩|⟨h1,_⟩
     . exact (T.kK m E h1).elim
     . exact (T.kU.ne e h1).elim
   . rw[G0] at h;rcases h with⟨h1,_⟩|⟨h1,_⟩
     . exact (T.kU.ne e h1).elim
     . exact ((T.lG m).symm h1).elim
 . intro h;have q:s=r:=A9 h;rw[q];simp[i9,r]
lemma bC {v0:Fin v} (T:nF G v0)
   {m o:Fin v} (r:m∈d6 T)
   {x1 F x2 A:Fin 12} (C:i9 T m x1 F=i9 T o x2 A):
   m=o:=by
 have e:m∉g9 T:=(a7.mp r).1;have E:s(T.b3 x1,m)∈i9 T o x2 A :=(by rw[<-C];simp[i9]);simp only[i9,B4,A8] at E;rcases E with h|h|h|h|h|h|h|h
 . exact ((k8 T T.kD (T.jC _) e).2 h.symm).elim
 . exact ((k8 T (T.jC _) (T.iW _) e).2 h.symm).elim
 . exact ((k8 T (T.iW _) (T.iV _) e).2 h.symm).elim
 . rw[G0] at h;rcases h with⟨_,h⟩|⟨_,h⟩
   . exact h
   . exact (e (h▸T.iV x2)).elim
 . rw[G0] at h;rcases h with⟨_,h⟩|⟨_,h⟩
   . exact (e (h▸T.iV A)).elim
   . exact h
 . exact ((k8 T (T.iV _) (T.iW _) e).2 h.symm).elim
 . exact ((k8 T (T.iW _) (T.jC _) e).2 h.symm).elim
 . exact ((k8 T (T.jC _) T.kD e).2 h.symm).elim
omit [DecidableRel G.Adj] in
lemma walk_len6_cases {a b:Fin v} (q:G.Walk a b) (hlen:q.length=6):
   ∃(u1 u2 w v2 v1:Fin v) (h1:G.Adj a u1) (h2:G.Adj u1 u2) (h3:G.Adj u2 w)
    (h4:G.Adj w v2) (h5:G.Adj v2 v1) (h6:G.Adj v1 b),
    q=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 (Walk.cons h6 Walk.nil))))):=by
 cases q with
 | nil=>simp at hlen
 | cons h1 q1 =>
   cases q1 with
   | nil=>simp at hlen
   | cons h2 q2 =>
    cases q2 with
    | nil=>simp at hlen
    | cons h3 q3 =>
     cases q3 with
     | nil=>simp at hlen
     | cons h4 q4 =>
      cases q4 with
      | nil=>simp at hlen
      | cons h5 q5 =>
       cases q5 with
       | nil=>simp at hlen
       | cons h6 q6 =>
        cases q6 with
        | nil=>exact⟨_,_,_,_,_,h1,h2,h3,h4,h5,h6,rfl⟩
        | cons _ _=>simp at hlen
lemma x8 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
   {i j:Fin 3} (d0:i≠j) {C:Finset (Sym2 (Fin v))}
   (hC:C∈b9 G 8) (hi:s(v0,T.b1 i)∈C) (hj:s(v0,T.b1 j)∈C):
   ∃w∈d6 T,∃x∈a8 T w,∃y∈a8 T w,x.val/4=i.val/\y.val/4=j.val/\C=i9 T w x y:=by
 let N:G.Walk (T.b1 i) (T.b1 j):=Walk.cons (T.adj01 i).symm (Walk.cons (T.adj01 j) Walk.nil);have c0:N.IsPath :=(by rw[D6];simp only[N,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4];exact⟨⟨(T.lG i).symm,T.kU.ne d0⟩,T.lG j⟩)
 have a1:∀e∈N.edges,e∈C:=by
   intro e he;simp only[N,F5,Walk.edges_nil,A1,A6,D8] at he;rcases he with rfl|rfl
   . rwa[C9]
   . exact hj
 obtain⟨q,_,b0,b4,b5⟩ :=
   o5 N c0 (by simp[N]) (c4.mp hC) a1
 have Z:q.length=6 :=(by simp[N] at b4;omega);obtain⟨u1,u2,w,v2,v1,h1,h2,h3,h4,h5,h6,rfl⟩:=walk_len6_cases q Z
 have F:[v0,T.b1 j,u1,u2,w,v2,v1,T.b1 i].Nodup:=by
   have:=b0.support_nodup
   simpa [N] using this
 simp only[B5,A1,A6,D8,J5,F4,E9,I4] at F;have m:u1≠v0:=fun h=>F.1.2.1 h.symm
 have c1:∃sy:Fin 6,sy.val/2=j.val/\u1=T.b2 sy:=by
   rcases a6 (T.jB hE j) h1 with h|h|h
   . exact (m h).elim
   . exact⟨⟨2*j.val,by omega⟩,by dsimp;omega,h⟩
   . exact⟨⟨2*j.val+1,by omega⟩,by dsimp;omega,h⟩
 obtain⟨sy,W,rfl⟩:=c1;have o:u2≠T.b1 j:=fun h=>F.2.1.2.1 h.symm
 have hy:∃y:Fin 12,y.val/2=sy.val/\u2=T.b3 y:=by
   rcases a6 (T.jA hE sy) h2 with h|h|h
   . have hb:(⟨sy.val/2,by omega⟩:Fin 3)=j:=A9 W;rw[hb] at h;exact (o h).elim
   . exact⟨⟨2*sy.val,by omega⟩,by dsimp;omega,h⟩
   . exact⟨⟨2*sy.val+1,by omega⟩,by dsimp;omega,h⟩
 obtain⟨y,E,rfl⟩:=hy;have r:v1≠v0:=fun h=>F.1.2.2.2.2.2.1 h.symm
 have c2:∃sx:Fin 6,sx.val/2=i.val/\v1=T.b2 sx:=by
   rcases a6 (T.jB hE i) h6.symm with h|h|h
   . exact (r h).elim
   . exact⟨⟨2*i.val,by omega⟩,by dsimp;omega,h⟩
   . exact⟨⟨2*i.val+1,by omega⟩,by dsimp;omega,h⟩
 obtain⟨sx,X,rfl⟩:=c2;have A:v2≠T.b1 i:=fun h=>F.2.2.2.2.2.1.2 h
 have hx:∃x:Fin 12,x.val/2=sx.val/\v2=T.b3 x:=by
   rcases a6 (T.jA hE sx) h5.symm with h|h|h
   . have hb:(⟨sx.val/2,by omega⟩:Fin 3)=i:=A9 X;rw[hb] at h;exact (A h).elim
   . exact⟨⟨2*sx.val,by omega⟩,by dsimp;omega,h⟩
   . exact⟨⟨2*sx.val+1,by omega⟩,by dsimp;omega,h⟩
 obtain⟨x,Y,rfl⟩:=hx;have I:w≠T.b2 sy:=fun h=>F.2.2.1.2.1 h.symm;have J:w∉g9 T :=(by intro hm;have a2:=T.jQ hE y h3 hm;have a0:(⟨y.val/2,by omega⟩:Fin 6)=sy:=A9 E;rw[a0] at a2;exact I a2);have a3:w∈d6 T:=a7.mpr ⟨J,y,h3⟩;have O:x∈a8 T w:=a5.mpr h4.symm;have P:y∈a8 T w:=a5.mpr h3;have K:x.val/4=i.val :=(by omega);have L:y.val/4=j.val :=(by omega);refine⟨w,a3,x,O,y,P,K,L,?_⟩;rw[<-b5];have Q:(⟨x.val/2,by omega⟩:Fin 6)=sx:=A9 Y;have R:(⟨y.val/2,by omega⟩:Fin 6)=sy:=A9 E;have U:(⟨x.val/4,by omega⟩:Fin 3)=i:=A9 K;have V:(⟨y.val/4,by omega⟩:Fin 3)=j:=A9 L
 ext e
 rw[I2,List.toFinset_append,G7];simp only[N,i9,Q,R,U,V,F5,Walk.edges_nil,List.toFinset_cons,List.toFinset_nil,B4,A8,T9,D8];constructor
 . rintro ((rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl))
   . exact B8 (C9)
   . exact B7 (B7 (B7 (B7 (B7 (B7 (B7 C9))))))
   . exact B7 (B7 (B7 (B7 (B7 (B7 (B8 C9))))))
   . exact B7 (B7 (B7 (B7 (B7 (B8 C9)))))
   . exact B7 (B7 (B7 (B7 (B8 C9))))
   . exact B7 (B7 (B7 (B8 C9)))
   . exact B7 (B7 (B8 C9))
   . exact B7 (B8 C9)
 . rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
   . exact B8 (B8 C9)
   . exact B7 (B7 (B7 (B7 (B7 (B7 C9)))))
   . exact B7 (B7 (B7 (B7 (B7 (B8 C9)))))
   . exact B7 (B7 (B7 (B7 (B8 C9))))
   . exact B7 (B7 (B7 (B8 C9)))
   . exact B7 (B7 (B8 C9))
   . exact B7 (B8 C9)
   . exact B8 (B7 C9)
lemma n6 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {w:Fin v} (q:w∈d6 T) {i:Fin 3} {x1 x2:Fin 12}
  (m:x1∈a8 T w) (o:x2∈a8 T w)
  (h1:x1.val/4=i.val) (h2:x2.val/4=i.val):x1=x2:=by
 by_contra e;exact f3 hE T q m o e (h1.trans h2.symm)
lemma dD {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
   {i j:Fin 3} (A:i≠j):
   (k9 T i j).card=t:=by
 have Q:=u7 hE (T.adj01 i).symm (T.adj01 j) (T.kU.ne A)
 have I:((b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(v0,T.b1 j)∈C)).card=t:=by
   convert Q using 2;ext C;simp[C9]
 rw[<-I]
 let f:∀w∈k9 T i j,Finset (Sym2 (Fin v)):=fun w O =>
   let e:=(A0.mp O).2
   i9 T w (Classical.choose e.1) (Classical.choose e.2)
 refine K8 f ?_ ?_ ?_
 . intro w O;have m:w∈d6 T:=(A0.mp O).1;have e:=(A0.mp O).2;have E:=D2 e.1;have F:=D2 e.2;have R:(Classical.choose e.1).val/4≠(Classical.choose e.2).val/4 :=(by rw[E.2,F.2];exact fun h=>A (A9 h));rw[A0];refine⟨w5 hE T m E.1 F.1 R,?_⟩;have Y:=eightCycleSet_mem_b1 T w (Classical.choose e.1) (Classical.choose e.2);have U:(⟨(Classical.choose e.1).val/4,by omega⟩:Fin 3)=i:=A9 E.2;have V:(⟨(Classical.choose e.2).val/4,by omega⟩:Fin 3)=j:=A9 F.2;rw[U,V] at Y;exact Y
 . intro w1 W w2 Z X;exact bC T (A0.mp W).1 X
 . intro C P;rw[A0] at P
   obtain⟨w,m,x,E,y,F,q,r,rfl⟩ :=
    x8 hE T A P.1 P.2.1 P.2.2
   have o:w∈k9 T i j :=(by rw[k9,A0];exact⟨m,⟨x,E,q⟩,⟨y,F,r⟩⟩);refine⟨w,o,?_⟩;dsimp only[f];have e:=(A0.mp o).2;have J:=D2 e.1;have K:=D2 e.2
   have L:Classical.choose e.1=x :=
    n6 hE T m J.1 E J.2 q
   have N:Classical.choose e.2=y :=
    n6 hE T m K.1 F K.2 r
   rw[L,N]
lemma f4 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {w:Fin v} (E:w∈j6 T) (i:Fin 3):c6 T w i:=by
 have q:w∈d6 T:=(A0.mp E).1;have o:(a8 T w).card=3:=(A0.mp E).2;let B:Finset (Fin 3):=(a8 T w).image (fun x=>⟨x.val/4,by omega⟩);have e:B.card=3 :=(by rw[K5,o];intro x A y F h;by_contra r;exact f3 hE T q A F r (A7 Fin.val h));have m:B=Finset.univ:=Finset.eq_univ_of_card B (by simpa using e);have hi:i∈B:=m▸A5 i;obtain⟨x,A,C⟩:=A4.mp hi;exact⟨x,A,A7 Fin.val C⟩
lemma e9 {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
  {i j:Fin 3} (C:i≠j):
  (j6 T).card+(g1 T i j).card=t:=by
 have r:Disjoint (j6 T) (g1 T i j):=(by rw[K2];intro w h3 h2;have c3:=(A0.mp h3).2;have N:=(A0.mp h2).2.1;omega)
 have e:j6 T∪g1 T i j=k9 T i j:=by
  ext w
  simp only[G7,j6,g1,k9,A0];constructor
  . rintro (⟨m,h3⟩|⟨m,_,hi,hj⟩)
    . exact⟨m,f4 hE T (A0.mpr ⟨m,h3⟩) i,
       f4 hE T (A0.mpr ⟨m,h3⟩) j⟩
    . exact⟨m,hi,hj⟩
  . rintro⟨m,⟨x,K,o⟩,⟨y,L,q⟩⟩;have E:x≠y:=fun h=>C (A9 (o.symm.trans ((A7 (fun z:Fin 12=>z.val/4) h).trans q)))
    have F:2<=(a8 T w).card:=by
      have A:({x,y}: Finset (Fin 12))⊆a8 T w:=by
       intro z J;simp at J;rcases J with rfl|rfl <;> assumption
      have h2:({x,y}: Finset (Fin 12)).card=2:=C5 E;exact h2▸C8 A
    have I:(a8 T w).card<=3:=(g4 hE T m).2;by_cases h3:(a8 T w).card=3
    . exact B8 ⟨m,h3⟩
    . exact B7 ⟨m,by omega,⟨x,K,o⟩,⟨y,L,q⟩⟩
 rw[<-E1 r,e,dD hE T C]
lemma dE {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
   (s:Fin 6):
   ∑ w∈d2 T,(if d9 T w s then (a8 T w).card-1 else 0)=t:=by
 let i:Fin 3:=⟨s.val/2,by omega⟩;have m3:G.Adj (T.b1 i) (T.b2 s):=T.adj12 s;have n2:=u7 hE (T.adj01 i) m3 (T.jY s);let r:Fin 3:=⟨(i.val+1)%3,by omega⟩;let A:Fin 3:=⟨(i.val+2)%3,by omega⟩;have I:i≠r :=(by intro h;have:=A7 Fin.val h;dsimp[r] at this;omega);have J:i≠A :=(by intro h;have:=A7 Fin.val h;dsimp[A] at this;omega);have R:r≠A :=(by intro h;have:=A7 Fin.val h;dsimp[r,A] at this;omega)
 have o:∀j:Fin 3,i≠j->((k9 T i j).filter (fun w=>d9 T w s)).card =
     ((b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(T.b1 i,T.b2 s)∈C/\s(v0,T.b1 j)∈C)).card:=by
   intro j h5
   let f:∀w∈(k9 T i j).filter (fun w=>d9 T w s),Finset (Sym2 (Fin v)):=
     fun w hw =>
       let m:=(A0.mp (A0.mp hw).1).2
       i9 T w (Classical.choose m.1) (Classical.choose m.2)
   refine K8 f ?_ ?_ ?_
   . intro w hw;have K:=(A0.mp hw).1;have q:=(A0.mp hw).2;have e:=(A0.mp K).1;have m:=(A0.mp K).2;have E:=D2 m.1;have U:=D2 m.2;have c1:(Classical.choose m.1).val/4≠(Classical.choose m.2).val/4 :=(by rw[E.2,U.2];exact fun h=>h5 (A9 h));obtain⟨xs,F,b5⟩:=q
     have a1:Classical.choose m.1=xs :=
       n6 hE T e E.1 F E.2 (by dsimp[i];omega)
     rw[A0];refine⟨w5 hE T e E.1 U.1 c1,?_,?_,?_⟩
     . have hm:=(eightCycleSet_mem_b1 T w (Classical.choose m.1) (Classical.choose m.2)).1;have a2:(⟨(Classical.choose m.1).val/4,by omega⟩:Fin 3)=i:=A9 E.2;rwa[a2] at hm
     . have a2:(⟨(Classical.choose m.1).val/4,by omega⟩:Fin 3)=i:=A9 E.2
       have V:=(Y2 T e c1 s).mpr
        (by rw[a1,b5])
       rwa[a2] at V
     . have hm:=(eightCycleSet_mem_b1 T w (Classical.choose m.1) (Classical.choose m.2)).2;have p0:(⟨(Classical.choose m.2).val/4,by omega⟩:Fin 3)=j:=A9 U.2;rwa[p0] at hm
   . intro w1 q1 w2 q5 q2;exact bC T (A0.mp (A0.mp q1).1).1 q2
   . intro C X;rw[A0] at X
     obtain⟨w,e,x,E,y,U,Y,c0,rfl⟩ :=
       x8 hE T h5 X.1 X.2.1 X.2.2.2
     have c1:x.val/4≠y.val/4 :=(by rw[Y,c0];exact fun h=>h5 (A9 h));have e2:s.val=x.val/2 :=(by have V:=X.2.2.1;have a2:i=⟨x.val/4,by omega⟩:=A9 Y.symm;rw[a2] at V;exact (Y2 T e c1 s).mp V)
     have K:w∈k9 T i j :=
       A0.mpr ⟨e,⟨x,E,Y⟩,⟨y,U,c0⟩⟩
     have e3:w∈(k9 T i j).filter (fun w=>d9 T w s):=
       A0.mpr ⟨K,⟨x,E,e2.symm⟩⟩
     refine⟨w,e3,?_⟩;dsimp only[f];have m:=(A0.mp K).2;have h6:=D2 m.1;have h7:=D2 m.2
     have a1:Classical.choose m.1=x :=
       n6 hE T e h6.1 E h6.2 Y
     have i0:Classical.choose m.2=y :=
       n6 hE T e h7.1 U h7.2 c0
     rw[a1,i0]
 have e1:G.neighborFinset v0={T.b1 i,T.b1 r,T.b1 A}:=by
   rw[T.jT hE]
   ext z;simp only[B4,A8]
   have Z:i.val=0\/i.val=1\/i.val=2 :=(by omega);rcases Z with h|h|h
   . have p1:i=0:=A9 h;have L:r=1:=A9 (by dsimp[r];omega);have N:A=2:=A9 (by dsimp[A];omega);rw[p1,L,N]
   . have p2:i=1:=A9 h;have L:r=2:=A9 (by dsimp[r];omega);have N:A=0:=A9 (by dsimp[A];omega);rw[p2,L,N];tauto
   . have q0:i=2:=A9 h;have L:r=0:=A9 (by dsimp[r];omega);have N:A=1:=A9 (by dsimp[A];omega);rw[q0,L,N];tauto
 have c2:Disjoint
     ((b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(T.b1 i,T.b2 s)∈C/\s(v0,T.b1 r)∈C))
     ((b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(T.b1 i,T.b2 s)∈C/\s(v0,T.b1 A)∈C)):=by
   rw[M0];intro C X ⟨h1,_,P⟩ ⟨_,_,Q⟩;rcases e8 hE (T.adj01 i).symm e1 (T.kU.ne I) (T.kU.ne J)
     (T.kU.ne R) (c4.mp X) (by rwa[C9]) with⟨_,hno⟩|⟨_,hno⟩
   . exact hno Q
   . exact hno P
 have a3 :
     (b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(T.b1 i,T.b2 s)∈C/\s(v0,T.b1 r)∈C) ∪
     (b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(T.b1 i,T.b2 s)∈C/\s(v0,T.b1 A)∈C) =
     (b9 G 8).filter (fun C=>s(v0,T.b1 i)∈C/\s(T.b1 i,T.b2 s)∈C):=by
   ext C
   simp only[G7,A0];constructor
   . rintro (⟨X,h1,h2,_⟩|⟨X,h1,h2,_⟩) <;> exact⟨X,h1,h2⟩
   . rintro⟨X,h1,h2⟩;rcases e8 hE (T.adj01 i).symm e1 (T.kU.ne I) (T.kU.ne J)
       (T.kU.ne R) (c4.mp X) (by rwa[C9]) with⟨P,_⟩|⟨Q,_⟩
     . exact B8 ⟨X,h1,h2,P⟩
     . exact B7 ⟨X,h1,h2,Q⟩
 have d0:((k9 T i r).filter (fun w=>d9 T w s)).card+((k9 T i A).filter (fun w=>d9 T w s)).card=t :=(by rw[o r I,o A J,<- E1 c2,a3,n2]);rw[<-d0]
 have d1:((k9 T i r).filter (fun w=>d9 T w s)).card =
     ∑ w∈d2 T,(if d9 T w s/\c6 T w r then 1 else 0):=by
   rw[<-O3]
   congr 1;ext w
   simp only[A0,k9,d2];constructor
   . rintro⟨⟨e,_,P⟩,q⟩;obtain⟨x,E,F⟩:=q;obtain⟨y,U,k1⟩:=P;have f1:x≠y:=fun h=>I (A9 (by dsimp[i];omega))
     have W:2<=(a8 T w).card:=by
       have b0:({x,y}: Finset (Fin 12))⊆a8 T w:=by
        intro z O;simp at O;rcases O with rfl|rfl <;> assumption
       exact (C5 f1)▸C8 b0
     exact⟨⟨e,W⟩,⟨x,E,F⟩,⟨y,U,k1⟩⟩
   . rintro⟨⟨e,_⟩,⟨x,E,F⟩,P⟩;exact⟨⟨e,⟨x,E,by dsimp[i];omega⟩,P⟩,⟨x,E,F⟩⟩
 have e0:((k9 T i A).filter (fun w=>d9 T w s)).card =
     ∑ w∈d2 T,(if d9 T w s/\c6 T w A then 1 else 0):=by
   rw[<-O3]
   congr 1;ext w
   simp only[A0,k9,d2];constructor
   . rintro⟨⟨e,_,Q⟩,q⟩;obtain⟨x,E,F⟩:=q;obtain⟨y,U,k2⟩:=Q;have f1:x≠y:=fun h=>J (A9 (by dsimp[i];omega))
     have W:2<=(a8 T w).card:=by
       have b0:({x,y}: Finset (Fin 12))⊆a8 T w:=by
        intro z O;simp at O;rcases O with rfl|rfl <;> assumption
       exact (C5 f1)▸C8 b0
     exact⟨⟨e,W⟩,⟨x,E,F⟩,⟨y,U,k2⟩⟩
   . rintro⟨⟨e,_⟩,⟨x,E,F⟩,Q⟩;exact⟨⟨e,⟨x,E,by dsimp[i];omega⟩,Q⟩,⟨x,E,F⟩⟩
 rw[d1,e0,<- Q6];refine J3 rfl fun w hw=>?_;have e:w∈d6 T:=(A0.mp hw).1;have W:2<=(a8 T w).card:=(A0.mp hw).2;have q4:(a8 T w).card<=3:=(g4 hE T e).2;by_cases q:d9 T w s
 . have a0:=q;obtain⟨x,E,F⟩:=a0;have f2:x.val/4=i.val :=(by dsimp[i];omega);by_cases h3:(a8 T w).card=3
   . have i1:w∈j6 T:=A0.mpr ⟨e,h3⟩;have h1:=f4 hE T i1 r;have h2:=f4 hE T i1 A;simp[q,h1,h2,h3]
   . have h0:(a8 T w).card=2:=by omega
     have h4:∃y∈a8 T w,y≠x:=by
       have h1:1<(a8 T w).card :=(by omega);obtain⟨a,ha,b,hb,q3⟩:=Q1.mp h1;by_cases i2:a=x
       . exact⟨b,hb,fun h=>q3 (i2.trans h.symm)⟩
       . exact⟨a,ha,i2⟩
     obtain⟨y,U,k3⟩:=h4
     have b4:a8 T w={x,y}:=by
       refine (E5 ?_ ?_).symm
       . intro z O;simp at O;rcases O with rfl|rfl <;> assumption
       . rw[C5 k3.symm,h0]
     have i3:y.val/4≠i.val:=fun h =>
       f3 hE T e U E k3 (h.trans f2.symm)
     have j0:y.val/4=r.val\/y.val/4=A.val :=(by dsimp[r,A];omega);rcases j0 with m1|m2
     . have h1:c6 T w r:=⟨y,U,m1⟩
       have h2:¬c6 T w A:=by
        rintro⟨z,O,j3⟩;rw[b4] at O;simp at O;rcases O with rfl|rfl
        . exact J (A9 (f2.symm.trans j3))
        . exact R (A9 (m1.symm.trans j3))
       simp[q,h1,h2,h0]
     . have h2:c6 T w A:=⟨y,U,m2⟩
       have h1:¬c6 T w r:=by
        rintro⟨z,O,k0⟩;rw[b4] at O;simp at O;rcases O with rfl|rfl
        . exact I (A9 (f2.symm.trans k0))
        . exact R (A9 (k0.symm.trans m2))
       simp[q,h1,h2,h0]
 . simp[q]
lemma bP {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0):
  6*t+(Y8 T).card=24+3*(j6 T).card:=by
 have a1 : ∑ w∈d6 T,(a8 T w).card=24:=by
  have h1 : ∑ w∈d6 T,(a8 T w).card =
    ∑ w∈d6 T,∑ x:Fin 12,if G.Adj (T.b3 x) w then 1 else 0:=by
   refine J3 rfl fun w _=>?_;rw[a8,O3]
  rw[h1,V8]
  have h2 : ∑ x:Fin 12,∑ w∈d6 T,(if G.Adj (T.b3 x) w then 1 else 0) =
    ∑ x:Fin 12,(l8 T x).card:=by
   refine J3 rfl fun x _=>?_;rw[<-O3];rfl
  rw[h2];have q:∀x:Fin 12,(l8 T x).card=2:=r8 hE T;simp[q]
 have A:∀w∈d6 T,(a8 T w).card =
    (if w∈Y8 T then 1 else 0) +
    (if w∈j6 T then 3 else 0) +
    (if w∈g1 T 0 1 then 2 else 0) +
    (if w∈g1 T 0 2 then 2 else 0) +
    (if w∈g1 T 1 2 then 2 else 0):=by
  intro w o;have hb:=g4 hE T o;have h1:(a8 T w).card=1\/(a8 T w).card=2\/(a8 T w).card=3 :=(by omega);rcases h1 with m|m|m
  . simp[Y8,j6,g1,o,m]
  .
   obtain⟨x,K,y,L,U⟩:=Q1.mp (by omega:1<(a8 T w).card)
   have C:a8 T w={x,y}:=by
    refine (E5 ?_ ?_).symm
    . intro z N;simp at N;rcases N with rfl|rfl <;> assumption
    . rw[C5 U,m]
   have a2:=f3 hE T o K L U;have a3:x.val/4=0\/x.val/4=1\/x.val/4=2 :=(by omega);have b0:y.val/4=0\/y.val/4=1\/y.val/4=2 :=(by omega)
   have e:∀b:Fin 3,x.val/4≠b.val->y.val/4≠b.val->¬c6 T w b:=by
    rintro b c0 c1 ⟨z,N,R⟩;rw[C] at N;simp at N;rcases N with rfl|rfl
    . exact c0 R
    . exact c1 R
   rcases a3 with V|W|X <;> rcases b0 with Y|Z|a0 <;> try omega
   . have E:c6 T w 0:=⟨x,K,V⟩;have t1:c6 T w 1:=⟨y,L,Z⟩;have F:¬c6 T w 2:=e 2 (by omega) (by omega);simp[Y8,j6,g1,o,m,E,t1,F]
   . have E:c6 T w 0:=⟨x,K,V⟩;have t2:c6 T w 2:=⟨y,L,a0⟩;have I:¬c6 T w 1:=e 1 (by omega) (by omega);simp[Y8,j6,g1,o,m,E,t2,I]
   . have t1:c6 T w 1:=⟨x,K,W⟩;have E:c6 T w 0:=⟨y,L,Y⟩;have F:¬c6 T w 2:=e 2 (by omega) (by omega);simp[Y8,j6,g1,o,m,E,t1,F]
   . have t1:c6 T w 1:=⟨x,K,W⟩;have t2:c6 T w 2:=⟨y,L,a0⟩;have J:¬c6 T w 0:=e 0 (by omega) (by omega);simp[Y8,j6,g1,o,m,t1,t2,J]
   . have t2:c6 T w 2:=⟨x,K,X⟩;have E:c6 T w 0:=⟨y,L,Y⟩;have I:¬c6 T w 1:=e 1 (by omega) (by omega);simp[Y8,j6,g1,o,m,E,t2,I]
   . have t2:c6 T w 2:=⟨x,K,X⟩;have t1:c6 T w 1:=⟨y,L,Z⟩;have J:¬c6 T w 0:=e 0 (by omega) (by omega);simp[Y8,j6,g1,o,m,t1,t2,J]
  . simp[Y8,j6,g1,o,m]
 have r : ∑ w∈d6 T,(a8 T w).card =
   (Y8 T).card+3*(j6 T).card +
   2*(g1 T 0 1).card+2*(g1 T 0 2).card+2*(g1 T 1 2).card:=by
  rw[J3 rfl A];simp only[Q6,Finset.sum_ite_mem,M3,smul_eq_mul];have b4:d6 T∩Y8 T=Y8 T:=O7.mpr (P3 _ _);have b5:d6 T∩j6 T=j6 T:=O7.mpr (P3 _ _);have O:d6 T∩g1 T 0 1=g1 T 0 1:=O7.mpr (P3 _ _);have P:d6 T∩g1 T 0 2=g1 T 0 2:=O7.mpr (P3 _ _);have Q:d6 T∩g1 T 1 2=g1 T 1 2:=O7.mpr (P3 _ _);rw[b4,b5,O,P,Q];ring
 have c2:=e9 hE T (by decide:(0:Fin 3)≠1);have d0:=e9 hE T (by decide:(0:Fin 3)≠2);have d1:=e9 hE T (by decide:(1:Fin 3)≠2);omega
lemma dN {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0):
  2*t<=8+(j6 T).card/\(j6 T).card<=t:=by
 have e:=bP hE T;have m:=e9 hE T (by decide:(0:Fin 3)≠1);omega
lemma dF {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
  (X:t%2=1):(j6 T).card≠t:=by
 intro a2;have Y:=e9 hE T (by decide:(0:Fin 3)≠1);have Z:=e9 hE T (by decide:(0:Fin 3)≠2);have a0:=e9 hE T (by decide:(1:Fin 3)≠2);have q:=dE hE T 0
 have r:∀w∈d2 T,(a8 T w).card=3:=by
  intro w O;have m:=(A0.mp O).1;have U:=(A0.mp O).2;have V:=(g4 hE T m).2;by_contra W;have o:(a8 T w).card=2 :=(by omega);obtain⟨x,C,y,E,R⟩:=Q1.mp (by omega:1<(a8 T w).card);have a1:=f3 hE T m C E R;have P:x.val/4=0\/x.val/4=1\/x.val/4=2 :=(by omega);have Q:y.val/4=0\/y.val/4=1\/y.val/4=2 :=(by omega);have e:∀i j:Fin 3,(g1 T i j).card=0->w∉g1 T i j :=(by intro i j h0 hm;have:=J8.mpr ⟨w,hm⟩;omega)
  rcases P with F|I|J <;> rcases Q with K|L|N <;> try omega
  . exact e 0 1 (by omega) (A0.mpr ⟨m,o,⟨x,C,F⟩,⟨y,E,L⟩⟩)
  . exact e 0 2 (by omega) (A0.mpr ⟨m,o,⟨x,C,F⟩,⟨y,E,N⟩⟩)
  . exact e 0 1 (by omega) (A0.mpr ⟨m,o,⟨y,E,K⟩,⟨x,C,I⟩⟩)
  . exact e 1 2 (by omega) (A0.mpr ⟨m,o,⟨x,C,I⟩,⟨y,E,N⟩⟩)
  . exact e 0 2 (by omega) (A0.mpr ⟨m,o,⟨y,E,K⟩,⟨x,C,J⟩⟩)
  . exact e 1 2 (by omega) (A0.mpr ⟨m,o,⟨y,E,L⟩,⟨x,C,J⟩⟩)
 have A:2 ∣ ∑ w∈d2 T,(if d9 T w 0 then (a8 T w).card-1 else 0):=by
  refine Finset.dvd_sum fun w O=>?_;rw[r w O]
  split_ifs <;> decide
 rw[q] at A;omega
lemma Z5 {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
  (E:2*t=8+(j6 T).card):
  ∀w∈d6 T,2<=(a8 T w).card:=by
 have r:=bP hE T;have A:(Y8 T).card=0 :=(by omega);intro w q;have m:=(g4 hE T q).1;by_contra C;have e:(a8 T w).card=1 :=(by omega);have o:0<(Y8 T).card:=J8.mpr ⟨w,A0.mpr ⟨q,e⟩⟩;omega
end
section
open scoped Classical
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
def h9 {v0:Fin v} (T:nF G v0) (y:Fin 12) (s:Fin 6):Prop :=
 ∃w∈d2 T,y∈a8 T w/\d9 T w s
noncomputable def eQ {v0:Fin v} (T:nF G v0) (br:Fin 3):ℕ :=
 (Finset.univ.filter (fun y:Fin 12=>y.val/4≠br.val/\h9 T y ⟨2*br.val,by omega⟩/\h9 T y ⟨2*br.val+1,by omega⟩)).card
noncomputable def fV {v0:Fin v} (T:nF G v0) (br:Fin 3):ℕ :=
 (Finset.univ.filter (fun y:Fin 12=>y.val/4≠br.val/\h9 T y ⟨2*br.val,by omega⟩/\¬h9 T y ⟨2*br.val+1,by omega⟩)).card
noncomputable def fW {v0:Fin v} (T:nF G v0) (br:Fin 3):ℕ :=
 (Finset.univ.filter (fun y:Fin 12=>y.val/4≠br.val/\¬h9 T y ⟨2*br.val,by omega⟩/\h9 T y ⟨2*br.val+1,by omega⟩)).card
lemma Y6 {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
  (br:Fin 3) (T':nF G (T.b1 br)):
  (j6 T').card=eQ T br /\
  eQ T br+fV T br=t /\
  eQ T br+fW T br=t:=by
 let U:Fin 6:=⟨2*br.val,by omega⟩;let V:Fin 6:=⟨2*br.val+1,by omega⟩;have q1:G.Adj (T.b1 br) (T.b2 U):=(by have:=T.adj12 U;have m:(⟨U.val/2,by omega⟩:Fin 3)=br:=A9 (by dsimp[U];omega);rwa[m] at this);have q2:G.Adj (T.b1 br) (T.b2 V):=(by have:=T.adj12 V;have m:(⟨V.val/2,by omega⟩:Fin 3)=br:=A9 (by dsimp[V];omega);rwa[m] at this)
 have j3:∀z:Fin v,G.Adj (T.b1 br) z -> ∃k:Fin 3,T'.b1 k=z:=by
  intro z hz;rcases a6 (T'.jT hE) hz with h|h|h
  . exact⟨0,h.symm⟩
  . exact⟨1,h.symm⟩
  . exact⟨2,h.symm⟩
 obtain⟨N,m2⟩:=j3 v0 (T.adj01 br).symm;obtain⟨R,m3⟩:=j3 (T.b2 U) q1;obtain⟨W,n2⟩:=j3 (T.b2 V) q2;have X:N≠R:=fun h=>T.jY U (m2.symm.trans ((A7 T'.b1 h).trans m3));have Y:N≠W:=fun h=>T.jY V (m2.symm.trans ((A7 T'.b1 h).trans n2))
 have c2:R≠W:=fun h=>by
  have h2:=T.mL (m3.symm.trans ((A7 T'.b1 h).trans n2));have:=A7 Fin.val h2;dsimp[U,V] at this;omega
 have d0:∀k:Fin 3,k=N\/k=R\/k=W:=by
  intro k;have h1:N.val≠R.val:=fun h=>X (A9 h);have h2:N.val≠W.val:=fun h=>Y (A9 h);have h3:R.val≠W.val:=fun h=>c2 (A9 h)
  by_cases e0:k=N;· exact B8 e0
  by_cases e1:k=R;· exact B7 (B8 e1)
  exact B7 (B7 (A9 (by
    have:k.val≠N.val:=fun h=>e0 (A9 h);have:k.val≠R.val:=fun h=>e1 (A9 h)
    omega)))
 have i0:∀s':Fin 6,s'.val/2=N.val -> ∃j:Fin 3,j≠br/\T'.b2 s'=T.b1 j:=by
  intro s' q3;have hadj:G.Adj v0 (T'.b2 s'):=(by have:=T'.adj12 s';have m:(⟨s'.val/2,by omega⟩:Fin 3)=N:=A9 q3;rw[m,m2] at this;exact this);have d1:T'.b2 s'≠T.b1 br:=(T'.jY s').symm;rcases a6 (T.jT hE) hadj with h|h|h
  . exact⟨0,fun he=>d1 (h.trans (A7 T.b1 he)),h⟩
  . exact⟨1,fun he=>d1 (h.trans (A7 T.b1 he)),h⟩
  . exact⟨2,fun he=>d1 (h.trans (A7 T.b1 he)),h⟩
 have E:∀j:Fin 3,j≠br -> ∃s':Fin 6,s'.val/2=N.val/\T'.b2 s'=T.b1 j:=by
  intro j hj;have hadj:G.Adj (T'.b1 N) (T.b1 j):=m2.symm▸T.adj01 j;rcases a6 (T'.jB hE N) hadj with h|h|h
  . exact (T.kU.ne hj h).elim
  . exact⟨⟨2*N.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*N.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have i1:∀s':Fin 6,s'.val/2=R.val -> ∃u:Fin 12,u.val/2=U.val/\T'.b2 s'=T.b3 u:=by
  intro s' q3;have hadj:G.Adj (T.b2 U) (T'.b2 s'):=(by have:=T'.adj12 s';have m:(⟨s'.val/2,by omega⟩:Fin 3)=R:=A9 q3;rw[m,m3] at this;exact this);have d1:T'.b2 s'≠T.b1 br:=(T'.jY s').symm;rcases a6 (T.jA hE U) hadj with h|h|h
  . have q5:(⟨U.val/2,by omega⟩:Fin 3)=br:=A9 (by dsimp[U];omega);rw[q5] at h;exact (d1 h).elim
  . exact⟨⟨2*U.val,by omega⟩,by dsimp;omega,h⟩
  . exact⟨⟨2*U.val+1,by omega⟩,by dsimp;omega,h⟩
 have e2:∀u:Fin 12,u.val/2=U.val -> ∃s':Fin 6,s'.val/2=R.val/\T'.b2 s'=T.b3 u:=by
  intro u hu;have hadj:G.Adj (T'.b1 R) (T.b3 u):=(by rw[m3];have:=T.adj23 u;have m:(⟨u.val/2,by omega⟩:Fin 6)=U:=A9 hu;rwa[m] at this);rcases a6 (T'.jB hE R) hadj with h|h|h
  . exact ((T.jF br u).symm h).elim
  . exact⟨⟨2*R.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*R.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have i2:∀s':Fin 6,s'.val/2=W.val -> ∃u:Fin 12,u.val/2=V.val/\T'.b2 s'=T.b3 u:=by
  intro s' q3;have hadj:G.Adj (T.b2 V) (T'.b2 s'):=(by have:=T'.adj12 s';have m:(⟨s'.val/2,by omega⟩:Fin 3)=W:=A9 q3;rw[m,n2] at this;exact this);have d1:T'.b2 s'≠T.b1 br:=(T'.jY s').symm;rcases a6 (T.jA hE V) hadj with h|h|h
  . have q5:(⟨V.val/2,by omega⟩:Fin 3)=br:=A9 (by dsimp[V];omega);rw[q5] at h;exact (d1 h).elim
  . exact⟨⟨2*V.val,by omega⟩,by dsimp;omega,h⟩
  . exact⟨⟨2*V.val+1,by omega⟩,by dsimp;omega,h⟩
 have e3:∀u:Fin 12,u.val/2=V.val -> ∃s':Fin 6,s'.val/2=W.val/\T'.b2 s'=T.b3 u:=by
  intro u hu;have hadj:G.Adj (T'.b1 W) (T.b3 u):=(by rw[n2];have:=T.adj23 u;have m:(⟨u.val/2,by omega⟩:Fin 6)=V:=A9 hu;rwa[m] at this);rcases a6 (T'.jB hE W) hadj with h|h|h
  . exact ((T.jF br u).symm h).elim
  . exact⟨⟨2*W.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*W.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have i3:∀x':Fin 12,x'.val/4=N.val -> ∃s:Fin 6,s.val/2≠br.val/\T'.b3 x'=T.b2 s:=by
  intro x' j2;let s':Fin 6:=⟨x'.val/2,by omega⟩;obtain⟨j,hj,o⟩:=i0 s' (by dsimp[s'];omega);have hadj:G.Adj (T.b1 j) (T'.b3 x'):=o▸T'.adj23 x';have d1:T'.b3 x'≠v0:=fun h=>T'.jF N x' (m2.trans h.symm);rcases a6 (T.jB hE j) hadj with h|h|h
  . exact (d1 h).elim
  . exact⟨⟨2*j.val,by omega⟩,fun he=>hj (A9 (by dsimp at he;omega)),h⟩
  . exact⟨⟨2*j.val+1,by omega⟩,fun he=>hj (A9 (by dsimp at he;omega)),h⟩
 have f1:∀s:Fin 6,s.val/2≠br.val -> ∃x':Fin 12,x'.val/4=N.val/\T'.b3 x'=T.b2 s:=by
  intro s hs;let j:Fin 3:=⟨s.val/2,by omega⟩;have hj:j≠br:=fun h=>hs (A7 Fin.val h);obtain⟨s',b5,o⟩:=E j hj;have hadj:G.Adj (T'.b2 s') (T.b2 s):=o.symm▸T.adj12 s;rcases a6 (T'.jA hE s') hadj with h|h|h
  . have u0:(⟨s'.val/2,by omega⟩:Fin 3)=N:=A9 b5;rw[u0,m2] at h;exact ((T.jY s).symm h).elim
  . exact⟨⟨2*s'.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*s'.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have j0:∀x':Fin 12,x'.val/4=R.val->T'.b3 x'∈d6 T/\d9 T (T'.b3 x') U :=(by intro x' j2;let s':Fin 6:=⟨x'.val/2,by omega⟩;obtain⟨u,hu,o⟩:=i1 s' (by dsimp[s'];omega);have hadj:G.Adj (T.b3 u) (T'.b3 x'):=o▸T'.adj23 x';have k3:T'.b3 x'∉g9 T :=(by intro hm;have m:=T.jQ hE u hadj hm;have q6:(⟨u.val/2,by omega⟩:Fin 6)=U:=A9 hu;rw[q6,<- m3] at m;exact (T'.jF R x').symm m);exact⟨a7.mpr ⟨k3,u,hadj⟩,u,a5.mpr hadj,hu⟩)
 have f2:∀w∈d6 T,d9 T w U -> ∃x':Fin 12,x'.val/4=R.val/\T'.b3 x'=w:=by
  intro w hw ⟨u,hu,p1⟩;obtain⟨s',b5,o⟩:=e2 u p1;have hadj:G.Adj (T'.b2 s') w:=o.symm▸a5.mp hu;rcases a6 (T'.jA hE s') hadj with h|h|h
  . have u1:(⟨s'.val/2,by omega⟩:Fin 3)=R:=A9 b5;rw[u1,m3] at h;exact ((a7.mp hw).1 (h▸T.iW U)).elim
  . exact⟨⟨2*s'.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*s'.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have j1:∀x':Fin 12,x'.val/4=W.val->T'.b3 x'∈d6 T/\d9 T (T'.b3 x') V :=(by intro x' j2;let s':Fin 6:=⟨x'.val/2,by omega⟩;obtain⟨u,hu,o⟩:=i2 s' (by dsimp[s'];omega);have hadj:G.Adj (T.b3 u) (T'.b3 x'):=o▸T'.adj23 x';have k3:T'.b3 x'∉g9 T :=(by intro hm;have m:=T.jQ hE u hadj hm;have q6:(⟨u.val/2,by omega⟩:Fin 6)=V:=A9 hu;rw[q6,<- n2] at m;exact (T'.jF W x').symm m);exact⟨a7.mpr ⟨k3,u,hadj⟩,u,a5.mpr hadj,hu⟩)
 have h4:∀w∈d6 T,d9 T w V -> ∃x':Fin 12,x'.val/4=W.val/\T'.b3 x'=w:=by
  intro w hw ⟨u,hu,p2⟩;obtain⟨s',b5,o⟩:=e3 u p2;have hadj:G.Adj (T'.b2 s') w:=o.symm▸a5.mp hu;rcases a6 (T'.jA hE s') hadj with h|h|h
  . have u2:(⟨s'.val/2,by omega⟩:Fin 3)=W:=A9 b5;rw[u2,n2] at h;exact ((a7.mp hw).1 (h▸T.iW V)).elim
  . exact⟨⟨2*s'.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*s'.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have h5:∀y:Fin 12,y.val/4≠br.val->T.b3 y∉g9 T':=by
  intro y J hm;obtain⟨c1,_,e⟩:=A4.mp hm;by_cases h0:c1.val=0
  . have h1:T'.vert c1=T.b1 br :=(by dsimp only[nF.vert];rw[E6 h0]);rw[h1] at e;exact T.jF br y e
  by_cases h1:c1.val<4
  . let k:Fin 3:=⟨c1.val-1,by omega⟩;have hv:T'.vert c1=T'.b1 k :=(by dsimp only[nF.vert];rw[E2 h0,E6 h1]);rw[hv] at e;rcases d0 k with I|I|I
    . rw[I,m2] at e;exact T.lN y e
    . rw[I,m3] at e;exact T.jL U y e
    . rw[I,n2] at e;exact T.jL V y e
  by_cases h2:c1.val<10
  . let s':Fin 6:=⟨c1.val-4,by omega⟩;have hv:T'.vert c1=T'.b2 s' :=(by dsimp only[nF.vert];rw[E2 h0,E2 h1,E6 h2]);rw[hv] at e;rcases d0 ⟨s'.val/2,by omega⟩ with I|I|I
    . obtain⟨j,_,m⟩:=i0 s' (A7 Fin.val I);rw[m] at e;exact T.jF j y e
    . obtain⟨u,hu,m⟩:=i1 s' (A7 Fin.val I);rw[m] at e;have q7:=T.jS e;have:u.val/4=br.val :=(by dsimp[U] at hu;omega);exact J (by rw[<-q7];exact this)
    . obtain⟨u,hu,m⟩:=i2 s' (A7 Fin.val I);rw[m] at e;have q7:=T.jS e;have:u.val/4=br.val :=(by dsimp[V] at hu;omega);exact J (by rw[<-q7];exact this)
  . let x':Fin 12:=⟨c1.val-10,by omega⟩;have hv:T'.vert c1=T'.b3 x' :=(by dsimp only[nF.vert];rw[E2 h0,E2 h1,E2 h2]);rw[hv] at e;rcases d0 ⟨x'.val/4,by omega⟩ with I|I|I
    . obtain⟨s,_,m⟩:=i3 x' (A7 Fin.val I);rw[m] at e;exact T.jL s y e
    . have r1:=(j0 x' (A7 Fin.val I)).1;exact (a7.mp r1).1 (e▸T.iV y)
    . have r1:=(j1 x' (A7 Fin.val I)).1;exact (a7.mp r1).1 (e▸T.iV y)
 have Z:∀y:Fin 12,y.val/4≠br.val->T.b3 y∈d6 T'/\c6 T' (T.b3 y) N :=(by intro y J;obtain⟨x',q,c0⟩:=f1 ⟨y.val/2,by omega⟩ (by dsimp;omega);have hadj:G.Adj (T'.b3 x') (T.b3 y):=c0.symm▸T.adj23 y;exact⟨a7.mpr ⟨h5 y J,x',hadj⟩,x',a5.mpr hadj,q⟩)
 have r:∀z∈d6 T',c6 T' z N -> ∃y:Fin 12,y.val/4≠br.val/\z=T.b3 y:=by
  intro z hz ⟨x',j2,q⟩;obtain⟨s,v3,t0⟩:=i3 x' q;have hadj:G.Adj (T.b2 s) z:=t0▸a5.mp j2;rcases a6 (T.jA hE s) hadj with h|h|h
  .
    obtain⟨s',_,o⟩:=E ⟨s.val/2,by omega⟩ (fun he=>v3 (A7 Fin.val he));exact ((a7.mp hz).1 (h▸o▸T'.iW s')).elim
  . exact⟨⟨2*s.val,by omega⟩,by dsimp;omega,h⟩
  . exact⟨⟨2*s.val+1,by omega⟩,by dsimp;omega,h⟩
 have O:∀y:Fin 12,y.val/4≠br.val->(c6 T' (T.b3 y) R↔h9 T y U):=by
  intro y J;constructor
  . rintro⟨x',j2,q⟩;obtain⟨b0,u,hu,p1⟩:=j0 x' q;have a3:G.Adj (T.b3 y) (T'.b3 x'):=(a5.mp j2).symm;have h6:y∈a8 T (T'.b3 x'):=a5.mpr a3;have r2:y≠u:=fun h=>J (by rw[h];dsimp[U] at p1;omega)
    have p0:2<=(a8 T (T'.b3 x')).card:=by
     have F:({y,u}: Finset (Fin 12))⊆a8 T (T'.b3 x'):=by
      intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption
     exact (C5 r2)▸C8 F
    exact⟨T'.b3 x',A0.mpr ⟨b0,p0⟩,h6,u,hu,p1⟩
  . rintro⟨w,m1,s3,u4⟩;have b0:w∈d6 T:=(A0.mp m1).1;obtain⟨x',q,c0⟩:=f2 w b0 u4;exact⟨x',a5.mpr (c0.symm▸(a5.mp s3).symm),q⟩
 have P:∀y:Fin 12,y.val/4≠br.val->(c6 T' (T.b3 y) W↔h9 T y V):=by
  intro y J;constructor
  . rintro⟨x',j2,q⟩;obtain⟨b0,u,hu,p2⟩:=j1 x' q;have a3:G.Adj (T.b3 y) (T'.b3 x'):=(a5.mp j2).symm;have h6:y∈a8 T (T'.b3 x'):=a5.mpr a3;have r2:y≠u:=fun h=>J (by rw[h];dsimp[V] at p2;omega)
    have p0:2<=(a8 T (T'.b3 x')).card:=by
     have F:({y,u}: Finset (Fin 12))⊆a8 T (T'.b3 x'):=by
      intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption
     exact (C5 r2)▸C8 F
    exact⟨T'.b3 x',A0.mpr ⟨b0,p0⟩,h6,u,hu,p2⟩
  . rintro⟨w,m1,s3,v1⟩;have b0:w∈d6 T:=(A0.mp m1).1;obtain⟨x',q,c0⟩:=h4 w b0 v1;exact⟨x',a5.mpr (c0.symm▸(a5.mp s3).symm),q⟩
 have b4:∀z∈d6 T',(a8 T' z).card=3 ↔
    c6 T' z N/\c6 T' z R/\c6 T' z W:=by
  intro z hz;constructor
  . intro z2;have s2:z∈j6 T':=A0.mpr ⟨hz,z2⟩;exact⟨f4 hE T' s2 N,f4 hE T' s2 R,f4 hE T' s2 W⟩
  . rintro⟨⟨a0,ha0,h0⟩,⟨a1,ha1,h1⟩,⟨a2,ha2,h2⟩⟩;have x3:a0≠a1:=fun h=>X (A9 (h0.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans h1)));have y0:a0≠a2:=fun h=>Y (A9 (h0.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans h2)));have y3:a1≠a2:=fun h=>c2 (A9 (h1.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans h2)))
    have F:({a0,a1,a2}: Finset (Fin 12))⊆a8 T' z:=by
     intro a ha;simp at ha;rcases ha with rfl|rfl|rfl <;> assumption
    have h7:({a0,a1,a2}: Finset (Fin 12)).card=3 :=(by rw[D0,C5 y3];simp[x3,y0]);have hge3:3<=(a8 T' z).card:=h7▸C8 F;have u3:(a8 T' z).card<=3:=(g4 hE T' hz).2;omega
 have A:∀z∈d6 T',∀a b c:Fin 3,a≠b->a≠c->b≠c->(((a8 T' z).card=2/\c6 T' z a/\c6 T' z b)↔(c6 T' z a/\c6 T' z b/\¬c6 T' z c)):=by
  intro z hz a b c v2 z3 hbc;constructor
  . rintro⟨hc2,ha,hb⟩;refine⟨ha,hb,fun hc=>?_⟩;obtain⟨xa,w0,K⟩:=ha;obtain⟨xb,w1,L⟩:=hb;obtain⟨xc,hxc,q0⟩:=hc;have h1:xa≠xb:=fun h=>v2 (A9 (K.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans L)));have h2:xa≠xc:=fun h=>z3 (A9 (K.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans q0)));have h3:xb≠xc:=fun h=>hbc (A9 (L.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans q0)))
    have F:({xa,xb,xc}: Finset (Fin 12))⊆a8 T' z:=by
     intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> assumption
    have h7:({xa,xb,xc}: Finset (Fin 12)).card=3 :=(by rw[D0,C5 h3];simp[h1,h2]);have:=h7▸C8 F;omega
  . rintro⟨ha,hb,hnc⟩;obtain⟨xa,w0,K⟩:=ha;obtain⟨xb,w1,L⟩:=hb;have h1:xa≠xb:=fun h=>v2 (A9 (K.symm.trans ((A7 (fun x:Fin 12=>x.val/4) h).trans L)))
    have p0:2<=(a8 T' z).card:=by
     have F:({xa,xb}: Finset (Fin 12))⊆a8 T' z:=by
      intro x hx;simp at hx;rcases hx with rfl|rfl <;> assumption
     exact (C5 h1)▸C8 F
    have u3:(a8 T' z).card<=3:=(g4 hE T' hz).2
    have hne3:(a8 T' z).card≠3:=fun h3 =>
     hnc (f4 hE T' (A0.mpr ⟨hz,h3⟩) c)
    exact⟨by omega,⟨xa,w0,K⟩,⟨xb,w1,L⟩⟩
 have q4:(j6 T').card=eQ T br:=by
  symm;refine K8 (fun y _=>T.b3 y) ?_ ?_ ?_
  . intro y J;simp only[A0,A5,J9] at J;have I:=Z y J.1;refine A0.mpr ⟨I.1,(b4 _ I.1).mpr ⟨I.2,(O y J.1).mpr J.2.1,(P y J.1).mpr J.2.2⟩⟩
  . intro y1 _ y2 _ h;exact T.jS h
  . intro z hz;have Q:=(A0.mp hz).1;have h3:=(b4 z Q).mp (A0.mp hz).2;obtain⟨y,C,rfl⟩:=r z Q h3.1;exact⟨y,A0.mpr ⟨A5 _,C,(O y C).mp h3.2.1,(P y C).mp h3.2.2⟩,rfl⟩
 have w2:(g1 T' N R).card=fV T br:=by
  symm;refine K8 (fun y _=>T.b3 y) ?_ ?_ ?_
  . intro y J;simp only[A0,A5,J9] at J;have I:=Z y J.1;refine A0.mpr ⟨I.1,(A _ I.1 N R W X Y c2).mpr ⟨I.2,(O y J.1).mpr J.2.1,fun h=>J.2.2 ((P y J.1).mp h)⟩⟩
  . intro y1 _ y2 _ h;exact T.jS h
  . intro z hz;have Q:=(A0.mp hz).1;have hp:=(A z Q N R W X Y c2).mp (A0.mp hz).2;obtain⟨y,C,rfl⟩:=r z Q hp.1;exact⟨y,A0.mpr ⟨A5 _,C,(O y C).mp hp.2.1,fun h=>hp.2.2 ((P y C).mpr h)⟩,rfl⟩
 have w3:(g1 T' N W).card=fW T br:=by
  symm;refine K8 (fun y _=>T.b3 y) ?_ ?_ ?_
  . intro y J;simp only[A0,A5,J9] at J;have I:=Z y J.1;refine A0.mpr ⟨I.1,(A _ I.1 N W R Y X c2.symm).mpr ⟨I.2,(P y J.1).mpr J.2.2,fun h=>J.2.1 ((O y J.1).mp h)⟩⟩
  . intro y1 _ y2 _ h;exact T.jS h
  . intro z hz;have Q:=(A0.mp hz).1;have hp:=(A z Q N W R Y X c2.symm).mp (A0.mp hz).2;obtain⟨y,C,rfl⟩:=r z Q hp.1;exact⟨y,A0.mpr ⟨A5 _,C,fun h=>hp.2.2 ((O y C).mpr h),(P y C).mp hp.2.1⟩,rfl⟩
 have z0:=e9 hE T' X;have z1:=e9 hE T' Y;exact⟨q4,by omega,by omega⟩
end
section
open scoped Classical
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
noncomputable def cR (G:SimpleGraph (Fin v)) (a b:Fin v):Finset (Fin v):=
 Finset.univ.filter (fun x=>∃u1 u2:Fin v,G.Adj a u1/\u1≠b/\G.Adj u1 u2/\u2≠a/\G.Adj u2 x/\x≠u1)
omit [DecidableRel G.Adj] in
lemma walk_len7_cases {b a:Fin v} (q:G.Walk b a) (hlen:q.length=7):
  ∃(v1 v2 v3 u3 u2 u1:Fin v)
   (h1:G.Adj b v1) (h2:G.Adj v1 v2) (h3:G.Adj v2 v3) (h4:G.Adj v3 u3)
   (h5:G.Adj u3 u2) (h6:G.Adj u2 u1) (h7:G.Adj u1 a),
   q=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 (Walk.cons h6 (Walk.cons h7 Walk.nil)))))):=by
 cases q with
 | nil=>simp at hlen
 | cons h1 q1 =>
  cases q1 with
  | nil=>simp at hlen
  | cons h2 q2 =>
   cases q2 with
   | nil=>simp at hlen
   | cons h3 q3 =>
    cases q3 with
    | nil=>simp at hlen
    | cons h4 q4 =>
     cases q4 with
     | nil=>simp at hlen
     | cons h5 q5 =>
      cases q5 with
      | nil=>simp at hlen
      | cons h6 q6 =>
       cases q6 with
       | nil=>simp at hlen
       | cons h7 q7 =>
        cases q7 with
        | nil=>exact⟨_,_,_,_,_,_,h1,h2,h3,h4,h5,h6,h7,rfl⟩
        | cons _ _=>simp at hlen
lemma bG {l:ℕ} (hE:IsEgr G 3 8 l)
   {a b:Fin v} (b5:G.Adj a b):
   l<=((cR G a b ×ˢ cR G b a).filter (fun p=>G.Adj p.1 p.2)).card:=by
 have a0:l=((b9 G 8).filter (fun C=>s(a,b)∈C)).card :=(by rw[<-t8 (fun C=>s(a,b)∈C)];exact (hE.2.2 s(a,b) b5).symm);rw[a0];let I:G.Walk a b:=Walk.cons b5 Walk.nil;have e2:I.IsPath:=Walk.IsPath.cons Walk.IsPath.nil (by simp[G.ne_of_adj b5])
 have o:∀C∈(b9 G 8).filter (fun C=>s(a,b)∈C),∃q:G.Walk b a,q.IsPath/\(I.append q).IsCycle/\q.length=7/\(I.append q).edges.toFinset=C:=by
   intro C hC;rw[A0] at hC
   obtain⟨q,i2,d1,e0,e1⟩ :=
    o5 I e2 (by simp[I]) (c4.mp hC.1)
     (fun e he=>by simp[I] at he;subst he;exact hC.2)
   exact⟨q,i2,d1,by simp[I] at e0;omega,e1⟩
 let a1:Finset (Sym2 (Fin v))->Fin v × Fin v:=fun C =>
   if hC:C∈(b9 G 8).filter (fun C=>s(a,b)∈C) then
    let q:=Classical.choose (o C hC)
    (q.getVert 4,q.getVert 3)
   else (a,b)
 refine V9 a1 ?_ ?_
 . intro C hC;have a2:C∈(b9 G 8).filter (fun C=>s(a,b)∈C):=T5.mp hC;dsimp only[a1];rw[E6 a2];set q:=Classical.choose (o C a2)
   have hq:q.IsPath/\(I.append q).IsCycle/\q.length=7/\(I.append q).edges.toFinset=C :=
    D2 (o C a2)
   obtain⟨v1,v2,v3,u3,u2,u1,h1,h2,h3,h4,h5,h6,h7,Q⟩:=walk_len7_cases q hq.2.2.1;have m:[b,v1,v2,v3,u3,u2,u1,a].Nodup :=(by have:=hq.1.support_nodup;rwa[Q] at this);simp only[B5,A1,A6,D8,J5,F4,E9,I4] at m;have e3:q.getVert 3=v3 :=(by rw[Q];rfl);have f1:q.getVert 4=u3 :=(by rw[Q];rfl);rw[e3,f1];simp only[T5,A0,U3,cR,A5,J9];refine⟨⟨⟨u1,u2,h7.symm,fun h=>m.1.2.2.2.2.2.1 h.symm,h6.symm,fun h=>m.2.2.2.2.2.1.2 h,h5.symm,fun h=>m.2.2.2.2.1.2.1 h⟩,⟨v1,v2,h1,m.2.1.2.2.2.2.2,h2,fun h=>m.1.2.1 h.symm,h3,fun h=>m.2.1.2.1 h.symm⟩⟩,h4.symm⟩
 . intro C1 i0 C2 i1 Z;have O:C1∈(b9 G 8).filter (fun C=>s(a,b)∈C):=T5.mp i0;have P:C2∈(b9 G 8).filter (fun C=>s(a,b)∈C):=T5.mp i1;dsimp only[a1] at Z;rw[E6 O,E6 P] at Z;set R:=Classical.choose (o C1 O);set U:=Classical.choose (o C2 P)
   have V:R.IsPath/\(I.append R).IsCycle/\R.length=7/\(I.append R).edges.toFinset=C1 :=
    D2 (o C1 O)
   have W:U.IsPath/\(I.append U).IsCycle/\U.length=7/\(I.append U).edges.toFinset=C2 :=
    D2 (o C2 P)
   obtain⟨v1,v2,v3,u3,u2,u1,h1,h2,h3,h4,h5,h6,h7,r⟩:=walk_len7_cases R V.2.2.1;obtain⟨m1,m2,i3,j0,m3,n2,j1,j2,j3,k0,k1,k2,k3,A⟩:=walk_len7_cases U W.2.2.1;have f2:u3=j0 :=(by have:=A7 Prod.fst Z;rw[r,A] at this;exact this);have h0:v3=i3 :=(by have:=A7 Prod.snd Z;rw[r,A] at this;exact this);subst f2;subst h0;let J:G.Walk b v3:=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil));let K:G.Walk b v3:=Walk.cons j1 (Walk.cons j2 (Walk.cons j3 Walk.nil));have c0:J.IsPath :=(by have m:R.support.Nodup:=V.1.support_nodup;rw[r] at m;rw[D6];simp only[J,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4] at m ⊢;exact⟨⟨m.1.1,m.1.2.1,m.1.2.2.1⟩,⟨m.2.1.1,m.2.1.2.1⟩,m.2.2.1.1⟩);have c1:K.IsPath :=(by have m:U.support.Nodup:=W.1.support_nodup;rw[A] at m;rw[D6];simp only[K,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4] at m ⊢;exact⟨⟨m.1.1,m.1.2.1,m.1.2.2.1⟩,⟨m.2.1.1,m.2.1.2.1⟩,m.2.2.1.1⟩);have X:J=K :=(by by_contra a3;have b0:=f0 hE J K c0 c1 a3;simp[J,K] at b0);let L:G.Walk u3 a:=Walk.cons h5 (Walk.cons h6 (Walk.cons h7 Walk.nil));let N:G.Walk u3 a:=Walk.cons k1 (Walk.cons k2 (Walk.cons k3 Walk.nil));have c2:L.IsPath :=(by have m:R.support.Nodup:=V.1.support_nodup;rw[r] at m;rw[D6];simp only[L,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4] at m ⊢;exact⟨⟨m.2.2.2.2.1.1,m.2.2.2.2.1.2.1,m.2.2.2.2.1.2.2⟩,⟨m.2.2.2.2.2.1.1,m.2.2.2.2.2.1.2⟩,m.2.2.2.2.2.2⟩);have d0:N.IsPath :=(by have m:U.support.Nodup:=W.1.support_nodup;rw[A] at m;rw[D6];simp only[N,C4,G3,B5,A1,A6,D8,J5,F4,E9,I4] at m ⊢;exact⟨⟨m.2.2.2.2.1.1,m.2.2.2.2.1.2.1,m.2.2.2.2.1.2.2⟩,⟨m.2.2.2.2.2.1.1,m.2.2.2.2.2.1.2⟩,m.2.2.2.2.2.2⟩);have Y:L=N :=(by by_contra a3;have b0:=f0 hE L N c2 d0 a3;simp[L,N] at b0);have E:R=J.append (Walk.cons h4 L):=(by rw[r];rfl);have F:U=K.append (Walk.cons k0 N):=(by rw[A];rfl);have b4:R=U :=(by rw[E,F,X,Y])
   calc C1=(I.append R).edges.toFinset:=V.2.2.2.symm
    _=(I.append U).edges.toFinset:=by rw[b4]
    _=C2:=W.2.2.2
end
end N3
namespace N4
structure nG where
 bperm:Fin 6
 sb:Fin 8
 lf:Fin 64
 deriving DecidableEq
def b6 (e:Fin 6) (b:Nat):Nat :=
 match e.val with
 | 0=>b
 | 1=>if b==0 then 0 else if b==1 then 2 else 1
 | 2=>if b==0 then 1 else if b==1 then 0 else 2
 | 3=>if b==0 then 1 else if b==1 then 2 else 0
 | 4=>if b==0 then 2 else if b==1 then 0 else 1
 | _=>if b==0 then 2 else if b==1 then 1 else 0
def x9 (e:Fin 6):Fin 6 :=
 match e.val with
 | 0=>⟨0,by decide⟩
 | 1=>⟨1,by decide⟩
 | 2=>⟨2,by decide⟩
 | 3=>⟨4,by decide⟩
 | 4=>⟨3,by decide⟩
 | _=>⟨5,by decide⟩
def eR (o q:Fin 6):Fin 6 :=
 let m:=b6 o (b6 q 0);let e:=b6 o (b6 q 1)
 if m==0 then
  if e==1 then ⟨0,by decide⟩ else ⟨1,by decide⟩
 else if m==1 then
  if e==0 then ⟨2,by decide⟩ else ⟨3,by decide⟩
 else
  if e==0 then ⟨4,by decide⟩ else ⟨5,by decide⟩
def h8 (m k:Nat):Bool :=
 Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1
def eF (f:Nat->Bool):Fin 8 :=
 ⟨(if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0),by
  cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩
def dO (f:Nat->Bool):Fin 64 :=
 ⟨(if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0) +
  (if f 3 then 8 else 0)+(if f 4 then 16 else 0)+(if f 5 then 32 else 0),by
   cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> decide⟩
lemma eG:∀(e b1 b2:Bool) (k:Fin 3),h8 ((if e then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)) k.val =
 (match k.val with|0=>e|1=>b1|_=>b2):=by decide
lemma cC (f:Nat->Bool) (k:Nat) (m:k<3):
  h8 (eF f).val k=f k:=by
 have h:=eG (f 0) (f 1) (f 2) ⟨k,m⟩;unfold eF;dsimp only at h ⊢;rw[h];have e:k=0\/k=1\/k=2 :=(by omega)
 rcases e with rfl|rfl|rfl <;> rfl
lemma eH:∀(e b1 b2 b3 m o:Bool) (k:Fin 6),h8 ((if e then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)+(if b3 then 8 else 0)+(if m then 16 else 0)+(if o then 32 else 0)) k.val =
 (match k.val with|0=>e|1=>b1|2=>b2|3=>b3|4=>m|_=>o):=by decide
lemma aP (f:Nat->Bool) (k:Nat) (m:k<6):
  h8 (dO f).val k=f k:=by
 have h:=eH (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) ⟨k,m⟩;unfold dO;dsimp only at h ⊢;rw[h];have e:k=0\/k=1\/k=2\/k=3\/k=4\/k=5 :=(by omega)
 rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
def b7 (e:nG) (x:Nat):Nat :=
 let b:=x/4;let s:=(x/2)%2;let l:=x%2;let m:=b6 e.bperm b
 let o:=if h8 e.sb.val b then 1-s else s
 let q:=if h8 e.lf.val (2*b+s) then 1-l else l
 4*m+2*o+q
def fR (n:Nat):nG :=
 ⟨⟨(n/512)%6,Nat.mod_lt _ (by decide)⟩,⟨(n/64)%8,Nat.mod_lt _ (by decide)⟩,⟨n%64,Nat.mod_lt _ (by decide)⟩⟩
def bQ:nG:=⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
def f8 (o e:nG):nG :=
 ⟨eR o.bperm e.bperm,eF (fun b=>xor (h8 e.sb.val b) (h8 o.sb.val (b6 e.bperm b))),dO (fun m =>
  let b:=m/2;let s:=m%2;let b1:=b6 e.bperm b
  let q:=if h8 e.sb.val b then 1-s else s
  xor (h8 e.lf.val m) (h8 o.lf.val (2*b1+q)))⟩
def m6 (m:nG):nG :=
 let o:=x9 m.bperm
 ⟨o,eF (fun q=>h8 m.sb.val (b6 o q)),dO (fun e =>
  let q:=e/2;let r:=e%2;let b:=b6 o q
  let s:=if h8 m.sb.val b then 1-r else r
  h8 m.lf.val (2*b+s))⟩
lemma dR:∀(e:Fin 6) (b:Fin 3),b6 e b.val<3:=by decide
lemma k4 (e:Fin 6) (b:Nat) (m:b<3):b6 e b<3 :=
 dR e ⟨b,m⟩
lemma cK:∀(e:Fin 6) (b:Fin 3),
 b6 (x9 e) (b6 e b.val)=b.val:=by decide
lemma w4 (e:Fin 6) (b:Nat) (m:b<3):
  b6 (x9 e) (b6 e b)=b :=
 cK e ⟨b,m⟩
lemma cD:∀(e:Fin 6) (b:Fin 3),
 b6 e (b6 (x9 e) b.val)=b.val:=by decide
lemma l7 (e:Fin 6) (b:Nat) (m:b<3):
  b6 e (b6 (x9 e) b)=b :=
 cD e ⟨b,m⟩
lemma dS:∀(e m:Fin 6) (b:Fin 3),
 b6 (eR e m) b.val=b6 e (b6 m b.val):=by decide
lemma fB (e m:Fin 6) (b:Nat) (o:b<3):
  b6 (eR e m) b=b6 e (b6 m b):=
 dS e m ⟨b,o⟩
lemma t6 (e:Fin 6) {b1 b2:Nat} (h1:b1<3) (h2:b2<3)
  (m:b6 e b1=b6 e b2):b1=b2:=by
 have:=A7 (b6 (x9 e)) m;rw[w4 e b1 h1,w4 e b2 h2] at this;exact this
lemma e4 (e:nG) (x:Nat) (o:x<12):b7 e x<12:=by
 unfold b7;dsimp only;have m:b6 e.bperm (x/4)<3:=k4 e.bperm (x/4) (by omega)
 split_ifs <;> omega
lemma l0 (e:nG) (x:Nat):
  b7 e x/4=b6 e.bperm (x/4):=by
 unfold b7;dsimp only
 split_ifs <;> omega
lemma x6 (e:nG) (x:Nat):
  b7 e x/2 =
   2*b6 e.bperm (x/4)+(if h8 e.sb.val (x/4) then 1-(x/2)%2 else (x/2)%2):=by
 unfold b7;dsimp only
 split_ifs <;> omega
lemma dZ (e:nG) {x y:Nat} (m:x<12) (o:y<12):
  b7 e x/4=b7 e y/4↔x/4=y/4:=by
 rw[l0 e x,l0 e y];exact⟨t6 e.bperm (by omega) (by omega),fun h=>by rw[h]⟩
lemma n8 (m:nG) {x y:Nat} (r:x<12) (A:y<12):
   b7 m x/2=b7 m y/2↔x/2=y/2:=by
 rw[x6 m x,x6 m y];constructor
 . intro h
   have o:b6 m.bperm (x/4)=b6 m.bperm (y/4):=by
    split_ifs at h <;> omega
   have e:x/4=y/4:=t6 m.bperm (by omega) (by omega) o;rw[e] at h
   split_ifs at h <;> omega
 . intro h;have e:x/4=y/4 :=(by omega);have q:(x/2)%2=(y/2)%2 :=(by omega);rw[e,q]
lemma eY (x:Nat) (e:x<12):b7 bQ x=x:=by
 unfold b7 bQ b6 h8
 have h1:x=0\/x=1\/x=2\/x=3\/x=4\/x=5 \/
  x=6\/x=7\/x=8\/x=9\/x=10\/x=11:=by omega
 rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
lemma fH (b s l:Nat) (e:s<2) (m:l<2):
  (4*b+2*s+l)/4=b /\
  ((4*b+2*s+l)/2)%2=s /\
  (4*b+2*s+l)%2=l:=by
 omega
lemma W8 (c:Bool) (u:Nat) (e:u<2):
  (if c then 1-u else u)<2:=by
 cases c
 . simp[e]
 . simp
lemma eZ (e m:Bool) (u:Nat) (o:u<2):
  (if xor e m then 1-u else u) =
   if m then 1-(if e then 1-u else u) else (if e then 1-u else u):=by
 cases e <;> cases m <;> simp
 omega
lemma aQ (c:Bool) (u:Nat) (e:u<2):
  (if c then 1-(if c then 1-u else u) else (if c then 1-u else u))=u:=by
 cases c <;> simp
 omega
lemma cL (o e:nG) (x:Nat) (F:x<12):
  b7 (f8 o e) x=b7 o (b7 e x):=by
 have A:x/4<3 :=(by omega);have C:(x/2)%2<2 :=(by omega);have E:x%2<2 :=(by omega)
 have q:(if h8 e.sb.val (x/4) then 1-(x/2)%2 else (x/2)%2)<2 :=
  W8 _ _ C
 have r:(if h8 e.lf.val (2*(x/4)+(x/2)%2) then 1-x%2 else x%2)<2 :=
  W8 _ _ E
 have m:=fH (b6 e.bperm (x/4)) _ _ q r;unfold b7 f8;dsimp only
 rw[m.1,m.2.1,m.2.2,fB o.bperm e.bperm (x/4) A,cC _ (x/4) A,aP _ (2*(x/4)+(x/2)%2) (by omega),
     show (2*(x/4)+(x/2)%2)/2=x/4 by omega,
     show (2*(x/4)+(x/2)%2)%2=(x/2)%2 by omega,
     eZ _ _ ((x/2)%2) C,
     eZ _ _ (x%2) E]
lemma r3 (e:nG) (x:Nat) (F:x<12):
  b7 (m6 e) (b7 e x)=x:=by
 have o:x/4<3 :=(by omega);have q:b6 e.bperm (x/4)<3:=k4 e.bperm (x/4) o;have C:(x/2)%2<2 :=(by omega);have E:x%2<2 :=(by omega)
 have r:(if h8 e.sb.val (x/4) then 1-(x/2)%2 else (x/2)%2)<2 :=
  W8 _ _ C
 have A:(if h8 e.lf.val (2*(x/4)+(x/2)%2) then 1-x%2 else x%2)<2 :=
  W8 _ _ E
 have m:=fH (b6 e.bperm (x/4)) _ _ r A;unfold b7 m6;dsimp only
 rw[m.1,m.2.1,m.2.2,w4 e.bperm (x/4) o,cC _ (b6 e.bperm (x/4)) q,aP _ _ (by omega),show (2*b6 e.bperm (x/4)+(if h8 e.sb.val (x/4) then 1-(x/2)%2 else (x/2)%2))/2 =
           b6 e.bperm (x/4) by omega,
     show (2*b6 e.bperm (x/4)+(if h8 e.sb.val (x/4) then 1-(x/2)%2 else (x/2)%2))%2 =
           (if h8 e.sb.val (x/4) then 1-(x/2)%2 else (x/2)%2) by omega,
     w4 e.bperm (x/4) o,
     aQ _ ((x/2)%2) C,
     aQ _ (x%2) E]
 omega
lemma t9 (m:nG) (y:Nat) (E:y<12):
  b7 m (b7 (m6 m) y)=y:=by
 have r:y/4<3 :=(by omega);have o:(y/2)%2<2 :=(by omega);have q:y%2<2 :=(by omega);let b:=b6 (x9 m.bperm) (y/4)
 have A:(if h8 m.sb.val b then 1-(y/2)%2 else (y/2)%2)<2 :=
  W8 _ _ o
 have C:(if h8 m.lf.val (2*b+(if h8 m.sb.val b then 1-(y/2)%2 else (y/2)%2))
   then 1-y%2 else y%2)<2:=W8 _ _ q
 have e:=fH b _ _ A C;unfold b7 m6;dsimp only
 rw[cC _ (y/4) r,aP _ (2*(y/4)+(y/2)%2) (by omega),
     show (2*(y/4)+(y/2)%2)/2=y/4 by omega,
     show (2*(y/4)+(y/2)%2)%2=(y/2)%2 by omega]
 rw[e.1,e.2.1,e.2.2,l7 m.bperm (y/4) r,aQ _ ((y/2)%2) o,aQ _ (y%2) q];omega
lemma s8 (e:nG) {x y:Nat} (m:x<12) (o:y<12)
  (h:b7 e x=b7 e y):x=y:=by
 have:=A7 (b7 (m6 e)) h;rw[r3 e x m,r3 e y o] at this;exact this
lemma dW (e:nG) (y:Nat) (m:y<12):
  ∃x<12,b7 e x=y :=
 ⟨b7 (m6 e) y,e4 (m6 e) y m,t9 e y m⟩
def aI (x:Nat):List Nat->List Nat
 | []=>[x]
 | y::ys=>if x<=y then x::y::ys else y::aI x ys
def bX:List Nat->List Nat
 | []=>[]
 | x::xs=>aI x (bX xs)
def k6:List Nat->List Nat->Bool
 | [],_=>true
 | _::_,[]=>false
 | x::xs,y::ys =>
  if x<y then true else if y<x then false else k6 xs ys
def cS (w:List Nat):List (List Nat)->List (List Nat)
 | []=>[w]
 | u::us=>if k6 w u then w::u::us else u::cS w us
def Y3:List (List Nat)->List (List Nat)
 | []=>[]
 | w::ws=>cS w (Y3 ws)
def a4 (e:nG) (w:List Nat):List Nat :=
 bX (w.map (b7 e))
def e5 (e:nG) (H:List (List Nat)):List (List Nat):=
 Y3 (H.map (a4 e))
lemma dG (x:Nat) (l:List Nat):(aI x l).Perm (x::l):=by
 induction l with
 | nil=>exact List.Perm.refl _
 | cons y ys ih =>
  unfold aI;split_ifs
  . exact List.Perm.refl _
  . exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
lemma o3 (l:List Nat):(bX l).Perm l:=by
 induction l with
 | nil=>exact List.Perm.refl _
 | cons x xs ih=>exact (dG x _).trans (List.Perm.cons x ih)
lemma eA (x:Nat) {l:List Nat} (q:l.Pairwise (· <= ·)):
  (aI x l).Pairwise (· <= ·):=by
 induction q with
 | nil=>simp[aI]
 | cons hxy htail ih =>
  rename_i y ys
  unfold aI;split_ifs with hle
  . refine D1.mpr ⟨?_,D1.mpr ⟨hxy,htail⟩⟩;intro z m;rcases A1.mp m with rfl|e
    . exact hle
    . exact Nat.le_trans hle (hxy z e)
  . refine D1.mpr ⟨?_,ih⟩;intro z m;have e:=(dG x ys).mem_iff.mp m;rcases A1.mp e with rfl|o
    . omega
    . exact hxy z o
lemma n4 (l:List Nat):(bX l).Pairwise (· <= ·):=by
 induction l with
 | nil=>simp[bX]
 | cons x xs ih=>exact eA x ih
lemma l9 {l1 l2:List Nat} (r:l1.Perm l2)
  (h1:l1.Pairwise (· <= ·)) (h2:l2.Pairwise (· <= ·)):l1=l2:=by
 induction l1 generalizing l2 with
 | nil=>exact List.Perm.nil_eq r
 | cons x xs ih =>
  cases l2 with
  | nil=>exact S5 r.symm (List.not_perm_nil_cons _ _)
  | cons y ys =>
   have o:=D1.mp h1;have q:=D1.mp h2;have e:x∈y::ys:=r.subset A3;have m:y∈x::xs:=r.symm.subset A3
   have A:x=y:=by
    rcases A1.mp e with rfl|C
    . rfl
    . rcases A1.mp m with rfl|E
      . rfl
      . exact Nat.le_antisymm (o.1 y E) (q.1 x C)
   subst A
   congr 1
   exact ih (r.cons_inv) o.2 q.2
lemma eB {l1 l2:List Nat} (e:l1.Perm l2):bX l1=bX l2 :=
 l9 ((o3 l1).trans (e.trans (o3 l2).symm))
  (n4 l1) (n4 l2)
lemma fI {a b:List Nat} (h1:k6 a b=true) (h2:k6 b a=true):a=b:=by
 induction a generalizing b with
 | nil=>cases b with|nil=>rfl|cons _ _=>simp[k6] at h2
 | cons x xs ih =>
  cases b with
  | nil=>simp[k6] at h1
  | cons y ys =>
   unfold k6 at h1 h2;by_cases e:x<y
   . simp[e,show ¬y<x by omega] at h2
   . by_cases m:y<x
     . simp[e,m] at h1
     . have o:x=y :=(by omega);subst o;simp at h1 h2;exact A7 (List.cons x) (ih h1 h2)
lemma gK {a b c:List Nat} (h1:k6 a b=true) (h2:k6 b c=true):
  k6 a c=true:=by
 induction a generalizing b c with
 | nil=>rfl
 | cons x xs ih =>
  cases b with
  | nil=>simp[k6] at h1
  | cons y ys =>
   cases c with
   | nil=>simp[k6] at h2
   | cons z zs =>
    unfold k6 at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first|rfl|omega|exact ih h1 h2
lemma gL (a b:List Nat):k6 a b=true\/k6 b a=true:=by
 induction a generalizing b with
 | nil=>left;rfl
 | cons x xs ih =>
  cases b with
  | nil=>right;rfl
  | cons y ys =>
   unfold k6;by_cases h1:x<y
   . left;simp[h1]
   . by_cases h2:y<x
     . right;simp[h2]
     . have e:x=y :=(by omega);subst e;simp[ih ys]
lemma eI (w:List Nat) (H:List (List Nat)):(cS w H).Perm (w::H):=by
 induction H with
 | nil=>exact List.Perm.refl _
 | cons u us ih =>
  unfold cS;split_ifs
  . exact List.Perm.refl _
  . exact (List.Perm.cons u ih).trans (List.Perm.swap w u us)
lemma d7 (H:List (List Nat)):(Y3 H).Perm H:=by
 induction H with
 | nil=>exact List.Perm.refl _
 | cons w ws ih=>exact (eI w _).trans (List.Perm.cons w ih)
lemma eS (w:List Nat) {H:List (List Nat)}
  (q:H.Pairwise (fun a b=>k6 a b=true)):
  (cS w H).Pairwise (fun a b=>k6 a b=true):=by
 induction q with
 | nil=>simp[cS]
 | cons hu htail ih =>
  rename_i u us
  unfold cS;split_ifs with hle
  . refine D1.mpr ⟨?_,D1.mpr ⟨hu,htail⟩⟩;intro z m;rcases A1.mp m with rfl|e
    . exact hle
    . exact gK hle (hu z e)
  . refine D1.mpr ⟨?_,ih⟩;intro z m;have e:=(eI w us).mem_iff.mp m;rcases A1.mp e with rfl|o
    . cases gL z u with
      | inl h=>exact S5 h hle
      | inr h=>exact h
    . exact hu z o
lemma o1 (H:List (List Nat)):
  (Y3 H).Pairwise (fun a b=>k6 a b=true):=by
 induction H with
 | nil=>simp[Y3]
 | cons w ws ih=>exact eS w ih
lemma cM {H1 H2:List (List Nat)} (r:H1.Perm H2)
  (h1:H1.Pairwise (fun a b=>k6 a b=true))
  (h2:H2.Pairwise (fun a b=>k6 a b=true)):H1=H2:=by
 induction H1 generalizing H2 with
 | nil=>exact List.Perm.nil_eq r
 | cons x xs ih =>
  cases H2 with
  | nil=>exact S5 r.symm (List.not_perm_nil_cons _ _)
  | cons y ys =>
   have o:=D1.mp h1;have q:=D1.mp h2;have e:x∈y::ys:=r.subset A3;have m:y∈x::xs:=r.symm.subset A3
   have A:x=y:=by
    rcases A1.mp e with rfl|C
    . rfl
    . rcases A1.mp m with rfl|E
      . rfl
      . exact fI (o.1 y E) (q.1 x C)
   subst A
   congr 1
   exact ih r.cons_inv o.2 q.2
lemma w6 {H1 H2:List (List Nat)} (e:H1.Perm H2):Y3 H1=Y3 H2 :=
 cM ((d7 H1).trans (e.trans (d7 H2).symm))
  (o1 H1) (o1 H2)
lemma i7 (e m:nG) (w:List Nat) (A:∀x∈w,x<12):
  a4 e (a4 m w)=a4 (f8 e m) w:=by
 unfold a4;apply eB
 have o:((bX (w.map (b7 m))).map (b7 e)).Perm
   ((w.map (b7 m)).map (b7 e)):=
  (o3 _).map _
 refine o.trans ?_;rw[L7];have q:w.map (b7 e ∘ b7 m)=w.map (b7 (f8 e m)):=(by apply E8;intro x r;exact (cL e m x (A x r)).symm);rw[q]
lemma dH (e:nG) {H1 H2:List (List Nat)} (m:H1.Perm H2):
  e5 e H1=e5 e H2 :=
 w6 (m.map _)
lemma W3 (e m:nG) (H:List (List Nat))
  (A:∀w∈H,∀x∈w,x<12):
  e5 e (e5 m H)=e5 (f8 e m) H:=by
 unfold e5;apply w6
 have o:((Y3 (H.map (a4 m))).map (a4 e)).Perm
   ((H.map (a4 m)).map (a4 e)):=
  (d7 _).map _
 refine o.trans ?_;rw[L7];have q:H.map (a4 e ∘ a4 m)=H.map (a4 (f8 e m)):=(by apply E8;intro w r;exact i7 e m w (A w r));rw[q]
lemma j4 (e:nG) {H:List (List Nat)} {w:List Nat} (m:w∈H):
  a4 e w∈e5 e H :=
 (d7 _).symm.subset (D3.mpr ⟨w,m,rfl⟩)
def i8 (w:List Nat):Bool :=
 match w with
 | [x0,x1,x2]=>x0<4&&4<=x1&&x1<8&&8<=x2&&x2<12
 | _=>false
def g0 (w:List Nat):Bool :=
 match w with
 | [x0,x1]=>x0<4&&4<=x1&&x1<8
 | _=>false
def j7 (w:List Nat):Bool :=
 match w with
 | [x0,x1]=>x0<4&&8<=x1&&x1<12
 | _=>false
def j8 (w:List Nat):Bool :=
 match w with
 | [x0,x1]=>4<=x0&&x0<8&&8<=x1&&x1<12
 | _=>false
def c7 (w:List Nat):Bool :=
 i8 w||g0 w||j7 w||j8 w
def m5 (H:List (List Nat)) (x:Nat):Nat :=
 (H.filter (fun w=>w.contains x)).length
def X6 (H:List (List Nat)) (s:Nat):Nat :=
 (H.map (fun w=>if w.any (fun x=>x/2==s) then w.length-1 else 0)).sum
def iT (H:List (List Nat)):Prop :=
 ∀(i j:Nat) (hi:i<H.length) (hj:j<H.length),i≠j -> ∀x∈H[i],∀y∈H[i],x≠y -> ∀x'∈H[j],∀y'∈H[j],x/2=x'/2->y≠y'
def iU (H:List (List Nat)):Prop :=
 ∀(i j k:Nat) (hi:i<H.length) (hj:j<H.length) (hk:k<H.length),i≠j->j≠k->i≠k -> ∀a b c:Nat,a≠b->b≠c->a≠c->a∈H[i]->b∈H[i]->b∈H[j]->c∈H[j]->c∈H[k]->a∉H[k]
def f7 (H:List (List Nat)) (y s:Nat):Bool :=
 H.any (fun w=>w.contains y&&w.any (fun u=>u/2==s))
def c3 (H:List (List Nat)) (br:Nat):Nat :=
 ((List.range 12).filter (fun y=>y/4 !=br&&f7 H y (2*br)&&f7 H y (2*br+1))).length
def ca (H:List (List Nat)) (br:Nat):Nat :=
 ((List.range 12).filter (fun y=>y/4 !=br&&f7 H y (2*br)&&!f7 H y (2*br+1))).length
def cb (H:List (List Nat)) (br:Nat):Nat :=
 ((List.range 12).filter (fun y=>y/4 !=br&&!f7 H y (2*br)&&f7 H y (2*br+1))).length
structure nI (t n3:Nat) (H:List (List Nat)):Prop where
 hn3_le:n3<=t
 validW:∀w∈H,c7 w=true
 cnt3:(H.filter i8).length=n3
 cnt01:(H.filter g0).length=t-n3
 cnt02:(H.filter j7).length=t-n3
 cnt12:(H.filter j8).length=t-n3
 deg_le:∀x<12,m5 H x<=2
 sub_eq:∀s<6,X6 H s=t
 noC4:iT H
 noC6:iU H
 nbr_eq:∀br<3,c3 H br+ca H br=t/\c3 H br+cb H br=t
def j5 (t n3:Nat) (e:List Nat) (H:List (List Nat)):Prop :=
 nI t n3 H /\ ∀br<3,c3 H br∈e
lemma d8 {w:List Nat} (m:c7 w=true):
   (∀x∈w,x<12)/\w.Pairwise (fun a b=>a/4<b/4) /\
   (w.length=2\/w.length=3):=by
 unfold c7 i8 g0 j7 j8 at m;rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨q,r⟩⟩⟩⟩
 . simp at m
 . simp at m
 . simp only[K4,G2,C6,
        B6] at m
   rcases m with (⟨⟨o,h1⟩,h2⟩|⟨⟨o,h1⟩,h2⟩)|⟨⟨⟨o,h1⟩,h2⟩,h3⟩
   . refine⟨?_,?_,B8 rfl⟩
     . intro x e;simp only[A1,A6,D8] at e
       rcases e with rfl|rfl <;> omega
     . simp;omega
   . refine⟨?_,?_,B8 rfl⟩
     . intro x e;simp only[A1,A6,D8] at e
       rcases e with rfl|rfl <;> omega
     . simp;omega
   . refine⟨?_,?_,B8 rfl⟩
     . intro x e;simp only[A1,A6,D8] at e
       rcases e with rfl|rfl <;> omega
     . simp;omega
 . simp only[O6,C6,B6] at m;rcases m with⟨⟨⟨⟨o,h1⟩,h2⟩,h3⟩,A⟩;refine⟨?_,?_,B7 rfl⟩
   . intro x e;simp only[A1,A6,D8] at e
     rcases e with rfl|rfl|rfl <;> omega
   . simp;omega
 . simp at m
lemma aW {w:List Nat} (m:c7 w=true):w.Pairwise (· <= ·):=by have e:=(d8 m).2.1;exact e.imp (by intro a b h;omega)
lemma fJ {w:List Nat} (m:c7 w=true):w.Nodup:=by have e:=(d8 m).2.1;exact e.imp (by intro a b h;omega)
lemma b8 {w:List Nat} (e:c7 w=true) {x:Nat} (m:x∈w):x<12 :=
 (d8 e).1 x m
lemma cY {w:List Nat} (m:c7 w=true):
  ∃x∈w,∃y∈w,x≠y:=by
 have o:=(d8 m).2.1;have e:=(d8 m).2.2;rcases w with _|⟨a,_|⟨b,r⟩⟩
 . simp at e
 . simp at e
 . have q:a/4<b/4:=(D1.mp o).1 b A3;exact⟨a,A3,b,A2 _ A3,by omega⟩
lemma nI.nodup {t n3:Nat} {H:List (List Nat)} (F:nI t n3 H):H.Nodup:=by rw[J4];intro i j e;by_contra o;have m:i.val≠j.val:=fun h=>o (A9 h);have I:=F.validW H[i.val] (F3 i.isLt);rcases cY I with⟨x,C,y,E,A⟩;have q:x∈H[j.val]:=(by dsimp only at e;rw[<-e];exact C);have r:y∈H[j.val]:=(by dsimp only at e;rw[<-e];exact E);exact F.noC4 i.val j.val i.isLt j.isLt m x C y E A x q y r rfl rfl
lemma t3 {H:List (List Nat)} (K:H.Nodup):
  iT H ↔
  (∀w1∈H,∀w2∈H,w1≠w2 -> ∀x∈w1,∀y∈w1,x≠y -> ∀x'∈w2,∀y'∈w2,x/2=x'/2->y≠y'):=by
 constructor
 . intro h w1 C w2 E m x F y I o x' q y' r J;rcases I7 C with⟨i,hi,rfl⟩;rcases I7 E with⟨j,hj,rfl⟩;have e:i≠j:=fun A=>m (by subst A;rfl);exact h i j hi hj e x F y I o x' q y' r J
 . intro h i j hi hj e x F y I o x' q y' r J;have m:H[i]≠H[j]:=(by intro A;exact e (V5.mp ((J4.mp K) (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) A)));exact h H[i] (F3 hi) H[j] (F3 hj) m x F y I o x' q y' r J
lemma y4 {H:List (List Nat)} (W:H.Nodup):
   iU H ↔
   (∀w1∈H,∀w2∈H,∀w3∈H,w1≠w2->w2≠w3->w1≠w3 -> ∀a b c:Nat,a≠b->b≠c->a≠c->a∈w1->b∈w1->b∈w2->c∈w2->c∈w3->a∉w3):=by
 constructor
 . intro h w1 O w2 P w3 Q o q r a b c A C E F I J K L;rcases I7 O with⟨i,hi,rfl⟩;rcases I7 P with⟨j,hj,rfl⟩;rcases I7 Q with⟨k,N,rfl⟩
   exact h i j k hi hj N (fun m=>o (by subst m;rfl))
    (fun m=>q (by subst m;rfl)) (fun m=>r (by subst m;rfl))
    a b c A C E F I J K L
 . intro h i j k hi hj N R U V a b c A C E F I J K L;have e:=J4.mp W;have o:H[i]≠H[j]:=fun m=>R (V5.mp (e (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) m));have q:H[j]≠H[k]:=fun m=>U (V5.mp (e (a₁:=⟨j,hj⟩) (a₂:=⟨k,N⟩) m));have r:H[i]≠H[k]:=fun m=>V (V5.mp (e (a₁:=⟨i,hi⟩) (a₂:=⟨k,N⟩) m))
   exact h H[i] (F3 hi) H[j] (F3 hj) H[k] (F3 N)
    o q r a b c A C E F I J K L
lemma n1 {H1 H2:List (List Nat)} (e:H1.Perm H2) (y s:Nat):
  f7 H1 y s=f7 H2 y s:=by
 unfold f7;apply H9.mpr;simp only[F1];exact⟨fun ⟨w,hw,h⟩=>⟨w,e.subset hw,h⟩,fun ⟨w,hw,h⟩=>⟨w,e.symm.subset hw,h⟩⟩
lemma eJ {H1 H2:List (List Nat)} (e:H1.Perm H2) (br:Nat):c3 H1 br=c3 H2 br:=by
 unfold c3
 congr 1
 apply F6;intro y _;rw[n1 e y (2*br),n1 e y (2*br+1)]
lemma fX {H1 H2:List (List Nat)} (e:H1.Perm H2) (br:Nat):ca H1 br=ca H2 br:=by
 unfold ca
 congr 1
 apply F6;intro y _;rw[n1 e y (2*br),n1 e y (2*br+1)]
lemma fY {H1 H2:List (List Nat)} (e:H1.Perm H2) (br:Nat):cb H1 br=cb H2 br:=by
 unfold cb
 congr 1
 apply F6;intro y _;rw[n1 e y (2*br),n1 e y (2*br+1)]
lemma nI.perm {t n3:Nat} {H1 H2:List (List Nat)} (e:H1.Perm H2)
   (m:nI t n3 H1):nI t n3 H2:=by
 have o:=m.nodup;have q:H2.Nodup:=e.nodup_iff.mp o;refine⟨m.hn3_le,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . intro w O;exact m.validW w (e.symm.subset O)
 . rw[<-(e.filter i8).length_eq];exact m.cnt3
 . rw[<-(e.filter g0).length_eq];exact m.cnt01
 . rw[<-(e.filter j7).length_eq];exact m.cnt02
 . rw[<-(e.filter j8).length_eq];exact m.cnt12
 . intro x P;unfold m5;rw[<-(e.filter _).length_eq];exact m.deg_le x P
 . intro s Q;unfold X6;rw[<-(e.map _).sum_eq];exact m.sub_eq s Q
 . rw[t3 q];intro C r E A F;exact (t3 o).mp m.noC4 C (e.symm.subset r) E (e.symm.subset A) F
 . rw[y4 q];intro C r E A R I J K L
   exact (y4 o).mp m.noC6 C (e.symm.subset r) E (e.symm.subset A)
    R (e.symm.subset I) J K L
 . intro br N;rw[<-eJ e br,<- fX e br,<- fY e br];exact m.nbr_eq br N
lemma j5.perm {t n3:Nat} {e:List Nat} {H1 H2:List (List Nat)}
  (o:H1.Perm H2) (q:j5 t n3 e H1):j5 t n3 e H2 :=
 ⟨q.1.perm o,fun br m=>by rw[<-eJ o br];exact q.2 br m⟩
lemma e7 (e:nG) {w:List Nat} {y:Nat}:
  y∈a4 e w↔∃x∈w,b7 e x=y:=by
 unfold a4;rw[(o3 _).mem_iff,D3]
lemma t4 (e:nG) (w:List Nat):(a4 e w).length=w.length:=by unfold a4;rw[(o3 _).length_eq,J7]
lemma w7 (e:nG) {w:List Nat} (X:c7 w=true):
   i8 (a4 e w)=i8 w:=by
 have E:=d8 X;rcases E.2.2 with h2|h3
 . have r:=t4 e w
   have h1:i8 (a4 e w)=false:=by
    cases hw':a4 e w with
    | nil=>rfl
    | cons a l=>cases l with|nil=>rfl|cons b l2=>cases l2 with|nil=>rfl|cons c l3=>simp[hw'] at r;omega
   have O:i8 w=false:=by
    cases w with
    | nil=>rfl
    | cons a l=>cases l with|nil=>rfl|cons b l2=>cases l2 with|nil=>rfl|cons c l3=>simp at h2
   rw[h1,O]
 . rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,xs⟩⟩⟩⟩ <;> try simp at h3
   have J:i8 [x0,x1,x2]=true :=(by unfold c7 g0 j7 j8 at X;simpa using X);have Y:x0<4/\4<=x1/\x1<8/\8<=x2/\x2<12 :=(by unfold i8 at J;simp only[C6,B6] at J;omega);have Z:=e4 e x0 (by omega);have a0:=e4 e x1 (by omega);have a1:=e4 e x2 (by omega);have P:b7 e x0/4=b6 e.bperm 0 :=(by rw[l0];congr 1;omega);have Q:b7 e x1/4=b6 e.bperm 1 :=(by rw[l0];congr 1;omega);have R:b7 e x2/4=b6 e.bperm 2 :=(by rw[l0];congr 1;omega);have r:(a4 e [x0,x1,x2]).length=3:=t4 e _
   rcases hp:a4 e [x0,x1,x2] with _|⟨K,_|⟨L,_|⟨N,_|⟨y3,ys⟩⟩⟩⟩ <;> try simp[hp] at r
   have A:[K,L,N].Pairwise (· <= ·):=hp▸n4 _
   have m:[K,L,N].Perm [b7 e x0,b7 e x1,b7 e x2]:=
    hp▸o3 _
   have o:([K,L,N].map (· / 4)).Perm [b6 e.bperm 0,b6 e.bperm 1,b6 e.bperm 2]:=(by rw[<-P,<- Q,<- R];exact m.map _)
   have C:[b6 e.bperm 0,b6 e.bperm 1,b6 e.bperm 2].Perm [0,1,2]:=by
    generalize e.bperm=bp
    fin_cases bp <;> decide
   have q:[K/4,L/4,N/4].Pairwise (· <= ·):=(by simp only[D1,A1,A6,D8,forall_eq_or_imp,forall_eq,List.Pairwise.nil,I4] at A ⊢;rcases A with⟨⟨U,V⟩,W⟩;exact⟨⟨T3 U,T3 V⟩,⟨T3 W.1,fun _ hf=>False.elim hf⟩⟩)
   have F:[K/4,L/4,N/4]=[0,1,2]:=
    l9 (o.trans C) q (by decide)
   simp only[List.cons.injEq,I4] at F
   have a2:K<12:=by
    have I:=m.subset (A3);simp only[A1,A6,D8] at I
    rcases I with rfl|rfl|rfl <;> omega
   have a3:L<12:=by
    have I:=m.subset (A2 _ A3);simp only[A1,A6,D8] at I
    rcases I with rfl|rfl|rfl <;> omega
   have b0:N<12:=by
    have I:=m.subset (A2 _ (A2 _ A3));simp only[A1,A6,D8] at I
    rcases I with rfl|rfl|rfl <;> omega
   rw[J];unfold i8;simp only[C6,B6];omega
lemma g5 (o:nG) {w:List Nat} (K:c7 w=true):
   c7 (a4 o w)=true:=by
 have e:=d8 K;rcases e.2.2 with h2|h3
 . rcases w with _|⟨x0,_|⟨x1,_|⟨x2,Z⟩⟩⟩ <;> try simp at h2
   have C:x0<12:=e.1 x0 A3;have E:x1<12:=e.1 x1 (A2 _ A3);have L:x0/4<x1/4:=(D1.mp e.2.1).1 x1 A3;have F:(a4 o [x0,x1]).length=2:=t4 o _
   rcases hp:a4 o [x0,x1] with _|⟨A,_|⟨q,_|⟨y2,ys⟩⟩⟩ <;> try simp[hp] at F
   have r:[A,q].Pairwise (· <= ·):=hp▸n4 _;have m:[A,q].Perm [b7 o x0,b7 o x1]:=hp▸o3 _;have U:A<=q:=(D1.mp r).1 q A3;have V:=e4 o x0 C;have W:=e4 o x1 E;have N:b7 o x0/4≠b7 o x1/4 :=(by intro Q;have:=(dZ o C E).mp Q;omega)
   have O:(A=b7 o x0/\q=b7 o x1)\/(A=b7 o x1/\q=b7 o x0):=by
    have I:=m.subset A3;simp only[A1,A6,D8] at I;rcases I with J|J
    . left;refine⟨J,?_⟩;rw[J] at m;have h1:=List.Perm.cons_inv m
      simpa using h1.subset A3
    . right;refine⟨J,?_⟩;rw[J] at m;have h1:=(m.trans (List.Perm.swap _ _ [])).cons_inv
      simpa using h1.subset A3
   have X:A<12:=by rcases O with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
   have Y:q<12:=by rcases O with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
   have R:A/4<q/4:=by
    rcases O with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
   unfold c7 i8 g0 j7 j8;simp only[K4,G2,C6,B6];omega
 . have P:i8 w=true:=by
    unfold c7 g0 j7 j8 at K
    rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩⟩ <;> simp at h3 K ⊢
    exact K
   unfold c7;rw[w7 o K,P];simp
lemma cE (e:nG) {o q:List Nat}
  (r:c7 o=true) (A:c7 q=true)
  (E:a4 e o=a4 e q):o=q:=by
 have h1:=i7 (m6 e) e o (d8 r).1;have h2:=i7 (m6 e) e q (d8 A).1
 have m:∀w,c7 w=true->a4 (f8 (m6 e) e) w=w:=by
  intro w C;unfold a4
  have I:w.map (b7 (f8 (m6 e) e))=w:=by
   conv_rhs=>rw[<-P2 w]
   apply E8;intro x F;rw[cL (m6 e) e x (b8 C F),r3 e x (b8 C F)];rfl
  rw[I];exact l9 (o3 w) (n4 w) (aW C)
 rw[<-m o r,<- m q A,<- h1,<- h2,E]
lemma u9 (e:nG) (r b1:Nat) (C:r<3) (E:b1<3)
  {w:List Nat} (J:c7 w=true):
  (w.length==2&&w.any (fun x=>x/4==r)&&w.any (fun x=>x/4==b1)) =
  ((a4 e w).length==2&&(a4 e w).any (fun x=>x/4==b6 e.bperm r)&&(a4 e w).any (fun x=>x/4==b6 e.bperm b1)):=by
 have m:∀b<3,w.any (fun x=>x/4==b)=(a4 e w).any (fun x=>x/4==b6 e.bperm b):=by
  intro b F;apply H9.mpr;simp only[F1,E3];constructor
  . rintro⟨x,q,A⟩;refine⟨b7 e x,(e7 e).mpr ⟨x,q,rfl⟩,?_⟩;rw[l0,A]
  . rintro⟨y,I,o⟩;rcases (e7 e).mp I with⟨x,q,rfl⟩;rw[l0] at o;exact⟨x,q,t6 e.bperm (by have:=b8 J q;omega) F o⟩
 rw[t4,m r C,m b1 E]
lemma q8 {w:List Nat} (r:c7 w=true):
   g0 w=(w.length==2&&w.any (fun x=>x/4==0)&&w.any (fun x=>x/4==1)):=by
 have e:=d8 r;rcases w with _|⟨x0,_|⟨x1,_|⟨x2,A⟩⟩⟩
 . simp at e
 . simp at e
 . unfold g0;simp only[D7,I3,beq_self_eq_true,P8,
    M1,R3,O6]
   have m:=e.1 x0 A3;have o:=e.1 x1 (A2 _ A3);have q:x0/4<x1/4:=(D1.mp e.2.1).1 x1 A3;apply H9.mpr;simp only[C6,G2,B6,E3];omega
 . simp[g0]
lemma v7 {w:List Nat} (r:c7 w=true):
   j7 w=(w.length==2&&w.any (fun x=>x/4==0)&&w.any (fun x=>x/4==2)):=by
 have e:=d8 r;rcases w with _|⟨x0,_|⟨x1,_|⟨x2,A⟩⟩⟩
 . simp at e
 . simp at e
 . unfold j7;simp only[D7,I3,beq_self_eq_true,P8,
    M1,R3,O6]
   have m:=e.1 x0 A3;have o:=e.1 x1 (A2 _ A3);have q:x0/4<x1/4:=(D1.mp e.2.1).1 x1 A3;apply H9.mpr;simp only[C6,G2,B6,E3];omega
 . simp[j7]
lemma v8 {w:List Nat} (r:c7 w=true):
   j8 w=(w.length==2&&w.any (fun x=>x/4==1)&&w.any (fun x=>x/4==2)):=by
 have e:=d8 r;rcases w with _|⟨x0,_|⟨x1,_|⟨x2,A⟩⟩⟩
 . simp at e
 . simp at e
 . unfold j8;simp only[D7,I3,beq_self_eq_true,P8,
    M1,R3,O6]
   have m:=e.1 x0 A3;have o:=e.1 x1 (A2 _ A3);have q:x0/4<x1/4:=(D1.mp e.2.1).1 x1 A3;apply H9.mpr;simp only[C6,G2,B6,E3];omega
 . simp[j8]
lemma aE (o:nG):
   ((List.range 12).map (b7 o)).Perm (List.range 12):=by
 refine (M5 ?_ O1).mpr ?_
 . rw[M8 O1];intro x e y m h;rw[E7] at e m;exact s8 o e m h
 . intro y;rw[D3,E7];constructor
   . rintro⟨x,e,rfl⟩;exact e4 o x (E7.mp e)
   . intro m;rcases dW o y m with⟨x,e,q⟩;exact⟨x,E7.mpr e,q⟩
lemma v4 (o:nG) {H:List (List Nat)}
   (N:∀w∈H,c7 w=true) (y:Nat) (R:y<12) (br s:Nat)
   (O:br<3) (W:s<2):
   f7 (e5 o H) (b7 o y)
    (2*b6 o.bperm br+(if h8 o.sb.val br then 1-s else s)) =
   f7 H y (2*br+s):=by
 unfold e5;rw[n1 (d7 _)];unfold f7;apply H9.mpr;simp only[F1,D3,C6,G6,B6,E3];constructor
 . rintro⟨U,⟨w,E,rfl⟩,A,⟨V,L,m⟩⟩;rcases (e7 o).mp A with⟨Q,K,C⟩;rcases (e7 o).mp L with⟨u,J,rfl⟩;have r:Q=y:=s8 o (b8 (N w E) K) R C;subst r;refine⟨w,E,K,u,J,?_⟩;have F:=b8 (N w E) J;rw[x6] at m
   have q:b6 o.bperm (u/4)=b6 o.bperm br:=by
    split_ifs at m <;> omega
   have e:u/4=br:=t6 o.bperm (by omega) O q;rw[e] at m
   split_ifs at m <;> omega
 . rintro⟨w,E,A,u,J,P⟩;refine⟨a4 o w,⟨w,E,rfl⟩,(e7 o).mpr ⟨y,A,rfl⟩,b7 o u,(e7 o).mpr ⟨u,J,rfl⟩,?_⟩;have F:=b8 (N w E) J;rw[x6];have e:u/4=br :=(by omega);have I:(u/2)%2=s :=(by omega);rw[e,I]
lemma cT (m:nG) {H:List (List Nat)} (A:∀w∈H,c7 w=true)
  (br:Nat) (o:br<3):
  c3 (e5 m H) (b6 m.bperm br)=c3 H br:=by
 unfold c3;have C:=aE m;rw[<-(C.filter _).length_eq,K7,J7]
 congr 1
 apply F6;intro y q;rw[E7] at q;simp only[Function.comp_apply];have h1:=v4 m A y q br 0 o (by omega);have h2:=v4 m A y q br 1 o (by omega);have e:(b7 m y/4 !=b6 m.bperm br)=(y/4 !=br):=(by rw[l0];apply H9.mpr;simp only[P1];exact⟨fun h r=>h (by rw[r]),fun h r=>h (t6 m.bperm (by omega) o r)⟩);rw[e]
 cases hsb:h8 m.sb.val br <;> simp only[hsb,H8,↓reduceIte,Nat.sub_zero,Nat.sub_self,U6] at h1 h2
 . rw[h1,h2]
 . rw[h1,h2,L9,S4 (f7 H y (2*br+1)),<- L9]
lemma dI (e:nG) {H:List (List Nat)} (F:∀w∈H,c7 w=true)
   (br:Nat) (q:br<3):
   (ca (e5 e H) (b6 e.bperm br) =
     if h8 e.sb.val br then cb H br else ca H br) /\
   (cb (e5 e H) (b6 e.bperm br) =
     if h8 e.sb.val br then ca H br else cb H br):=by
 have o:∀(want0 want1:Bool),((List.range 12).filter (fun y=>y/4 !=b6 e.bperm br&&(f7 (e5 e H) y (2*b6 e.bperm br)==want0)&&(f7 (e5 e H) y (2*b6 e.bperm br+1)==want1))).length =
     ((List.range 12).filter (fun y=>y/4 !=br&&(f7 H y (2*br)==if h8 e.sb.val br then want1 else want0)&&(f7 H y (2*br+1)==if h8 e.sb.val br then want0 else want1))).length:=by
   intro want0 want1;have I:=aE e;rw[<-(I.filter _).length_eq,K7,J7]
   congr 1
   apply F6;intro y C;rw[E7] at C;simp only[Function.comp_apply];have h1:=v4 e F y C br 0 q (by omega);have h2:=v4 e F y C br 1 q (by omega);have m:(b7 e y/4 !=b6 e.bperm br)=(y/4 !=br):=(by rw[l0];apply H9.mpr;simp only[P1];exact⟨fun h E=>h (by rw[E]),fun h E=>h (t6 e.bperm (by omega) q E)⟩);rw[m]
   cases hsb:h8 e.sb.val br <;> simp only[hsb,H8,↓reduceIte,Nat.sub_zero,Nat.sub_self,U6] at h1 h2 ⊢
   . rw[h1,h2]
   . rw[h1,h2,L9,S4 (f7 H y (2*br+1)==want0),
      ← L9]
 have r:∀b:Bool,(b==true)=b :=(by decide);have A:∀b:Bool,(b==false)=!b :=(by decide);constructor
 . have h:=o true false;unfold ca cb
   cases hsb:h8 e.sb.val br <;> simp only[hsb,H8,↓reduceIte,r,A] at h ⊢ <;> exact h
 . have h:=o false true;unfold ca cb
   cases hsb:h8 e.sb.val br <;> simp only[hsb,H8,↓reduceIte,r,A] at h ⊢ <;> exact h
lemma l5 {t n3:Nat} {H:List (List Nat)} (e:nG)
   (m:nI t n3 H):nI t n3 (e5 e H):=by
 have q:(e5 e H).Perm (H.map (a4 e)):=d7 _
 suffices hM:nI t n3 (H.map (a4 e)) from hM.perm q.symm
 have Q:=m.nodup;have b5:(H.map (a4 e)).Nodup :=(by rw[M8 Q];intro O C P E L;exact cE e (m.validW O C) (m.validW P E) L);have r:∀w∈H.map (a4 e),c7 w=true :=(by intro w A;rcases D3.mp A with⟨u,hu,rfl⟩;exact g5 e (m.validW u hu))
 have o:∀b0 b1,b0<3->b1<3->b0<b1->((H.map (a4 e)).filter (fun w=>w.length==2&&w.any (fun x=>x/4==b0)&&w.any (fun x=>x/4==b1))).length =
     t-n3:=by
   intro b0 b1 I N u2;let J:=b6 (x9 e.bperm) b0;let K:=b6 (x9 e.bperm) b1;have q0:J<3:=k4 _ b0 I;have Z:K<3:=k4 _ b1 N
   have u1:J≠K:=fun Y=>by
     have:=A7 (b6 e.bperm) Y;rw[l7 _ b0 I,l7 _ b1 N] at this;omega
   rw[K7,J7]
   have c0:H.filter ((fun w=>w.length==2&&w.any (fun x=>x/4==b0)&&w.any (fun x=>x/4==b1)) ∘ a4 e) =
     H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J)&&w.any (fun x=>x/4==K)):=by
     apply F6;intro w A;simp only[Function.comp_apply];have h:=u9 e J K q0 Z (m.validW w A);rw[l7 _ b0 I,l7 _ b1 N] at h;exact h.symm
   rw[c0]
   have a2:(J=0/\K=1)\/(J=1/\K=0)\/(J=0/\K=2)\/(J=2/\K=0) \/
         (J=1/\K=2)\/(J=2/\K=1):=by omega
   rcases a2 with⟨X,h1⟩|⟨X,h1⟩|⟨X,h1⟩|⟨X,h1⟩|⟨X,h1⟩|⟨X,h1⟩
   . rw[show H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J) &&
        w.any (fun x=>x/4==K))=H.filter g0 from
       F6 (fun w A=>by rw[X,h1,q8 (m.validW w A)])]
     exact m.cnt01
   . rw[show H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J) &&
        w.any (fun x=>x/4==K))=H.filter g0 from
       F6 (fun w A=>by
        rw[X,h1,q8 (m.validW w A),L9,S4 (w.any (fun x=>x/4==1)),<- L9])]
     exact m.cnt01
   . rw[show H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J) &&
        w.any (fun x=>x/4==K))=H.filter j7 from
       F6 (fun w A=>by rw[X,h1,v7 (m.validW w A)])]
     exact m.cnt02
   . rw[show H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J) &&
        w.any (fun x=>x/4==K))=H.filter j7 from
       F6 (fun w A=>by
        rw[X,h1,v7 (m.validW w A),L9,S4 (w.any (fun x=>x/4==2)),<- L9])]
     exact m.cnt02
   . rw[show H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J) &&
        w.any (fun x=>x/4==K))=H.filter j8 from
       F6 (fun w A=>by rw[X,h1,v8 (m.validW w A)])]
     exact m.cnt12
   . rw[show H.filter (fun w=>w.length==2&&w.any (fun x=>x/4==J) &&
        w.any (fun x=>x/4==K))=H.filter j8 from
       F6 (fun w A=>by
        rw[X,h1,v8 (m.validW w A),L9,S4 (w.any (fun x=>x/4==2)),<- L9])]
     exact m.cnt12
 refine⟨m.hn3_le,r,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . rw[K7,J7];rw[show H.filter (i8 ∘ a4 e)=H.filter i8 from F6 (fun w A=>w7 e (m.validW w A))];exact m.cnt3
 . rw[show (H.map (a4 e)).filter g0=(H.map (a4 e)).filter (fun w=>w.length==2&&w.any (fun x=>x/4==0)&&w.any (fun x=>x/4==1)) from
      F6 (fun w A=>q8 (r w A))]
   exact o 0 1 (by omega) (by omega) (by omega)
 . rw[show (H.map (a4 e)).filter j7=(H.map (a4 e)).filter (fun w=>w.length==2&&w.any (fun x=>x/4==0)&&w.any (fun x=>x/4==2)) from
      F6 (fun w A=>v7 (r w A))]
   exact o 0 2 (by omega) (by omega) (by omega)
 . rw[show (H.map (a4 e)).filter j8=(H.map (a4 e)).filter (fun w=>w.length==2&&w.any (fun x=>x/4==1)&&w.any (fun x=>x/4==2)) from
      F6 (fun w A=>v8 (r w A))]
   exact o 1 2 (by omega) (by omega) (by omega)
 . intro y hy;unfold m5;rw[K7,J7];rcases dW e y hy with⟨x,U,rfl⟩
   rw[show H.filter ((fun w=>w.contains (b7 e x)) ∘ a4 e) =
      H.filter (fun w=>w.contains x) from by
     apply F6;intro w A;simp only[Function.comp_apply];apply H9.mpr;simp only[G6,B6,e7]
     exact⟨fun ⟨x',hx',L⟩=>(s8 e (b8 (m.validW w A) hx') U L)▸hx',fun h=>⟨x,h,rfl⟩⟩]
   exact m.deg_le x U
 . intro s hs;unfold X6;rw[L7];let x0:=b7 (m6 e) (2*s);have h5:x0<12:=e4 (m6 e) (2*s) (by omega);let s0:=x0/2;have q1:s0<6 :=(by omega)
   have h6:H.map ((fun w=>if w.any (fun x=>x/2==s) then w.length-1 else 0) ∘ a4 e) =
      H.map (fun w=>if w.any (fun x=>x/2==s0) then w.length-1 else 0):=by
     apply E8;intro w A;simp only[Function.comp_apply,t4]
     have h7:(a4 e w).any (fun x=>x/2==s)=w.any (fun x=>x/2==s0):=by
      apply H9.mpr;simp only[F1,E3,e7];constructor
      . rintro⟨y,⟨x,U,rfl⟩,u3⟩;refine⟨x,U,?_⟩;have F:=b8 (m.validW w A) U;have L:b7 e x/2=b7 e x0/2 :=(by rw[t9 e (2*s) (by omega)];omega);exact (n8 e F h5).mp L
      . rintro⟨x,U,q3⟩;have F:=b8 (m.validW w A) U;refine⟨b7 e x,⟨x,U,rfl⟩,?_⟩;have L:=(n8 e F h5).mpr q3;rw[t9 e (2*s) (by omega)] at L;omega
     rw[h7]
   rw[h6];exact m.sub_eq s0 q1
 . rw[t3 b5];intro q4 V q5 W q6 x' hx' y' q7 k1 u' r1 v' r2 s1;rcases D3.mp V with⟨O,C,rfl⟩;rcases D3.mp W with⟨P,E,rfl⟩;have R:O≠P:=fun Y=>q6 (by rw[Y]);rcases (e7 e).mp hx' with⟨x,U,rfl⟩;rcases (e7 e).mp q7 with⟨y,hy,rfl⟩;rcases (e7 e).mp r1 with⟨u,hu,rfl⟩
   rcases (e7 e).mp r2 with⟨v,hv,rfl⟩
   have F:=b8 (m.validW O C) U;have i0:=b8 (m.validW O C) hy;have i1:=b8 (m.validW P E) hu;have i2:=b8 (m.validW P E) hv;have hs:x/2=u/2:=(n8 e F i1).mp s1;have q2:x≠y:=fun Y=>k1 (by rw[Y]);intro s2;have c1:y=v:=s8 e i0 i2 s2;exact (t3 Q).mp m.noC4 O C P E R x U y hy q2 u hu v hv hs c1
 . rw[y4 b5]
   intro q4 V q5 W u4 k2 s3 t0 u0 a' b' c' k3 m1 m2
     ha1' hb1' hb2' hc2' hc3' ha3'
   rcases D3.mp V with⟨O,C,rfl⟩
   rcases D3.mp W with⟨P,E,rfl⟩
   rcases D3.mp k2 with⟨w3,e3,rfl⟩
   have R:O≠P:=fun Y=>s3 (by rw[Y]);have i3:P≠w3:=fun Y=>t0 (by rw[Y]);have j0:O≠w3:=fun Y=>u0 (by rw[Y]);rcases (e7 e).mp ha1' with⟨a,Z,rfl⟩;rcases (e7 e).mp hb1' with⟨b,N,rfl⟩;rcases (e7 e).mp hb2' with⟨b2,f1,n2⟩
   rcases (e7 e).mp hc2' with⟨c,p0,rfl⟩
   rcases (e7 e).mp hc3' with⟨c3,f2,p1⟩
   rcases (e7 e).mp ha3' with⟨a3,h4,p2⟩
   have j1:=b8 (m.validW O C) Z;have j2:=b8 (m.validW O C) N;have c2:=b8 (m.validW P E) f1;have j3:=b8 (m.validW P E) p0;have d0:=b8 (m.validW w3 e3) f2;have d1:=b8 (m.validW w3 e3) h4;have e0:b2=b:=s8 e c2 j2 n2;have e1:c3=c:=s8 e d0 j3 p1;have e2:a3=a:=s8 e d1 j1 p2;rw[e0] at f1;rw[e1] at f2;rw[e2] at h4
   exact (y4 Q).mp m.noC6 O C P E w3 e3 R i3 j0 a b c
     (fun h=>k3 (by rw[h])) (fun h=>m1 (by rw[h])) (fun h=>m2 (by rw[h]))
     Z N f1 p0 f2 h4
 . intro br m3;let b0:=b6 (x9 e.bperm) br;have I:b0<3:=k4 _ br m3;have b4:b6 e.bperm b0=br:=l7 _ br m3;rw[eJ q.symm,fX q.symm,fY q.symm,<- b4,cT e m.validW b0 I,(dI e m.validW b0 I).1,(dI e m.validW b0 I).2];have k0:=m.nbr_eq b0 I
   cases h8 e.sb.val b0 <;> simp[k0]
lemma p5 {t n3:Nat} {e:List Nat} {H:List (List Nat)}
  (q:nG) (A:j5 t n3 e H):
  j5 t n3 e (e5 q H):=by
 refine⟨l5 q A.1,?_⟩;intro br o;let r:=b6 (x9 q.bperm) br;have m:r<3:=k4 _ br o;rw[<-l7 q.bperm br o,cT q A.1.validW r m];exact A.2 r m
lemma m7 (m k:Nat):h8 m k=m.testBit k:=by
 unfold h8;rw[Q4];change ((m>>>k)&&&1).beq 1=_;rw[M6,U0];have e:(m/2 ^ k)%2=0\/(m/2 ^ k)%2=1 :=(by omega);rcases e with h|h
 . simp[h];rfl
 . simp[h]
lemma gY (a b k:Nat):h8 (Nat.lor a b) k=(h8 a k||h8 b k):=by simp[m7,Nat.lor]
lemma dT (j k:Nat):h8 (Nat.shiftLeft 1 j) k=(k==j):=by
 rw[m7];change (1<<<j).testBit k=(k==j);rw[M2,R5,N9];by_cases h:j=k
 . subst h;simp
 . have e:k≠j:=fun m=>h m.symm;simp[h,e]
lemma fK (k:Nat):h8 0 k=false:=by simp[m7]
def i6 (u:Nat) (w:List Nat):Nat :=
 w.foldl (fun e x=>if x%4==2 then Nat.lor e (Nat.shiftLeft 1 (x/4)) else e) u
def gT (u:Nat) (w:List Nat):Prop :=
 ∀x∈w,x%4=3->h8 u (x/4)=true
def W9:Nat->List (List Nat)->Prop
 | _,[]=>True
 | u,w::ws=>gT u w/\W9 (i6 u w) ws
lemma X0 (u:Nat) (w:List Nat) (b:Nat):
  h8 (i6 u w) b=(h8 u b||w.any (fun x=>x%4==2&&x/4==b)):=by
 unfold i6
 induction w generalizing u with
 | nil=>simp
 | cons x xs ih =>
  simp only[O4,M1];rw[ih];by_cases o:x%4=2
  . simp only[o,beq_self_eq_true,↓reduceIte,P8,gY,dT]
    have e:(b==x/4)=(x/4==b):=by
     by_cases h:b=x/4 <;> simp[h,eq_comm]
    rw[e,S3]
  . have m:(x%4==2)=false:=beq_false_of_ne o;simp[m]
def d3 (b:Nat):nG :=
 ⟨⟨0,by decide⟩,⟨0,by decide⟩,dO (fun s=>s==2*b+1)⟩
lemma i4 (b x:Nat) (r:x<12):
   b7 (d3 b) x =
    if x=4*b+2 then 4*b+3
    else if x=4*b+3 then 4*b+2
    else x:=by
 unfold b7 d3 b6;dsimp only;rw[fK,aP _ (2*(x/4)+(x/2)%2) (by omega)];simp only[H8,↓reduceIte];by_cases q:2*(x/4)+(x/2)%2=2*b+1
 . simp only[q,beq_self_eq_true,↓reduceIte];have e:x=4*b+2\/x=4*b+3 :=(by omega)
   rcases e with rfl|rfl <;> (simp;omega)
 . have m:x≠4*b+2 :=(by omega);have o:x≠4*b+3 :=(by omega);simp only[E3,q,↓reduceIte,m,o];omega
lemma y6 (b:Nat) {w:List Nat} (A:c7 w=true):
  a4 (d3 b) w=w.map (b7 (d3 b)):=by
 unfold a4;apply l9 (o3 _) (n4 _);have q:=M7.mp (d8 A).2.1;have e:=(d8 A).1;rw[List.pairwise_map,M7];intro i j hi hj r;have m:=e w[i] (F3 hi);have o:=e w[j] (F3 hj);have C:=q i j hi hj r;rw[i4 b w[i] m,i4 b w[j] o]
 split_ifs <;> omega
def aJ (x0 x1 x2:Nat):nG :=
 ⟨⟨0,by decide⟩,eF (fun b=>if b==0 then x0/2%2==1 else if b==1 then x1/2%2==1 else x2/2%2==1),dO (fun e =>
  let b:=e/2
  if b==0 then x0%2==1 else if b==1 then x1%2==1 else x2%2==1)⟩
lemma cF:∀(a b c:Fin 4),a4 (aJ a.val (4+b.val) (8+c.val)) [a.val,4+b.val,8+c.val]=[0,4,8]:=by decide
lemma r4 {x0 x1 x2:Nat} (e:i8 [x0,x1,x2]=true):
  a4 (aJ x0 x1 x2) [x0,x1,x2]=[0,4,8]:=by
 unfold i8 at e;simp only[C6,B6] at e;have h:=cF ⟨x0,by omega⟩ ⟨x1-4,by omega⟩ ⟨x2-8,by omega⟩;have h1:4+(x1-4)=x1 :=(by omega);have h2:8+(x2-8)=x2 :=(by omega)
 simpa [h1,h2] using h
def gM:nG:=⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
def X1:nG:=⟨⟨0,by decide⟩,⟨7,by decide⟩,⟨0,by decide⟩⟩
lemma v9 {t n3:Nat} {H:List (List Nat)} (J:nI t n3 H):
  H.Perm (H.filter i8++H.filter g0++H.filter j7++H.filter j8):=by
 have q:∀w∈H,(i8 w=true/\g0 w=false/\j7 w=false/\j8 w=false)\/(i8 w=false/\g0 w=true/\j7 w=false/\j8 w=false)\/(i8 w=false/\g0 w=false/\j7 w=true/\j8 w=false)\/(i8 w=false/\g0 w=false/\j7 w=false/\j8 w=true):=by
  intro w K;have E:=J.validW w K;unfold c7 at E;unfold i8 g0 j7 j8 at E ⊢;rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨N,O⟩⟩⟩⟩
  . simp at E
  . simp at E
  . simp only[K4,G2,C6,B6] at E ⊢;rcases E with (⟨⟨I,h1⟩,h2⟩|⟨⟨I,h1⟩,h2⟩)|⟨⟨⟨I,h1⟩,h2⟩,h3⟩
    . right;left;simp;omega
    . right;right;left;simp;omega
    . right;right;right;simp;omega
  . simp only[O6,C6,B6] at E ⊢;left;simp;omega
  . simp at E
 clear J
 induction H with
 | nil=>simp
 | cons w ws ih =>
  have F:=fun u L=>q u (A2 _ L);have C:=ih F
  rcases q w A3 with
    ⟨h3,e,m,o⟩|⟨h3,e,m,o⟩|⟨h3,e,m,o⟩|⟨h3,e,m,o⟩
  . simp only[H6,h3,e,m,o,↓reduceIte,I9];exact List.Perm.cons w C
  . simp only[H6,h3,e,m,o,↓reduceIte]
    have r:(ws.filter i8++w::ws.filter g0).Perm (w::(ws.filter i8++ws.filter g0)):=
     P6
    have A:=(r.append_right (ws.filter j7)).append_right (ws.filter j8);simp only[I9] at A;exact (List.Perm.cons w C).trans A.symm
  . simp only[H6,h3,e,m,o,↓reduceIte]
    have r:(ws.filter i8++ws.filter g0++w::ws.filter j7).Perm
      (w::(ws.filter i8++ws.filter g0++ws.filter j7)):=P6
    have A:=r.append_right (ws.filter j8);simp only[I9] at A;exact (List.Perm.cons w C).trans A.symm
  . simp only[H6,h3,e,m,o,↓reduceIte]
    have r:(ws.filter i8++ws.filter g0++ws.filter j7++w::ws.filter j8).Perm
      (w::(ws.filter i8++ws.filter g0++ws.filter j7++ws.filter j8)):=
     P6
    exact (List.Perm.cons w C).trans r.symm
def bH (t n3:Nat) (e:Bool) (m:List Nat) (H:List (List Nat)):Prop :=
 ∃b3 b01 b02 b12:List (List Nat),H=[0,4,8]::m::(b3++b01++b02++b12)/\b3.length=n3-2/\(∀w∈b3,i8 w=true)/\b3.Pairwise (fun a b=>k6 a b=true)/\b01.length=t-n3/\(∀w∈b01,g0 w=true)/\b01.Pairwise (fun a b=>k6 a b=true)/\b02.length=t-n3/\(∀w∈b02,j7 w=true)/\b02.Pairwise (fun a b=>k6 a b=true)/\b12.length=t-n3/\(∀w∈b12,j8 w=true)/\b12.Pairwise (fun a b=>k6 a b=true)/\W9 (i6 0 m) (b3++b01++b02++b12)/\(e=true -> ∀i<2,∀w,b01[i]? = some w -> ∀x,w[0]? = some x->x<2)
def o2 (b:Nat):List (List Nat)->Option Nat
 | []=>none
 | w::ws =>
  if w.contains (4*b+2) then some (4*b+2)
  else if w.contains (4*b+3) then some (4*b+3)
  else o2 b ws
lemma aD {b:Nat} (_hb:b<3) {B:List (List Nat)}
   (r:(∀w∈B,i8 w=true)\/(∀w∈B,g0 w=true)\/(∀w∈B,j7 w=true)\/(∀w∈B,j8 w=true))
   (Z:B.Pairwise (fun u v=>k6 u v=true))
   (K:∀u∈B,∀v∈B,u≠v -> ∀x∈u,∀y∈u,x≠y -> ∀x'∈v,∀y'∈v,x/2=x'/2->y≠y')
   (f2:B.Nodup)
   (A:o2 b B=some (4*b+3)):
   (B.map (a4 (d3 b))).Pairwise (fun u v=>k6 u v=true):=by
 have C:∀w∈B,∀x0,w[0]? = some x0->x0≠4*b+2:=by
   intro w hw x0 F V;subst V
   have a3:∀u∈B,∀y0,u[0]? = some y0->y0/4=b:=by
     intro u L y0 a2;rcases r with h3|W|X|Y
     . have h4:=h3 w hw;have h5:=h3 u L
       rcases w with _|⟨a,_|⟨c,_|⟨d,_|_⟩⟩⟩ <;> try simp[i8] at h4
       rcases u with _|⟨e,_|⟨f,_|⟨g,_|_⟩⟩⟩ <;> try simp[i8] at h5
       simp only[List.getElem?_cons_zero,Option.some.injEq] at F a2;omega
     . have c2:=W w hw;have d0:=W u L
       rcases w with _|⟨a,_|⟨c,_|_⟩⟩ <;> try simp[g0] at c2
       rcases u with _|⟨e,_|⟨f,_|_⟩⟩ <;> try simp[g0] at d0
       simp only[List.getElem?_cons_zero,Option.some.injEq] at F a2;omega
     . have d1:=X w hw;have e0:=X u L
       rcases w with _|⟨a,_|⟨c,_|_⟩⟩ <;> try simp[j7] at d1
       rcases u with _|⟨e,_|⟨f,_|_⟩⟩ <;> try simp[j7] at e0
       simp only[List.getElem?_cons_zero,Option.some.injEq] at F a2;omega
     . have e1:=Y w hw;have e2:=Y u L
       rcases w with _|⟨a,_|⟨c,_|_⟩⟩ <;> try simp[j8] at e1
       rcases u with _|⟨e,_|⟨f,_|_⟩⟩ <;> try simp[j8] at e2
       simp only[List.getElem?_cons_zero,Option.some.injEq] at F a2;omega
   clear K f2
   induction B with
   | nil=>cases hw
   | cons u us ih =>
     unfold o2 at A;have O:=D1.mp Z;split_ifs at A with h2 h3
     . simp at A
     . simp only[G6,B6] at h2 h3;rcases A1.mp hw with V|c1
       . subst V;rcases w with _|⟨a,as⟩
         . simp at F
         . simp at F;subst F;exact h2 A3
       . have q:=O.1 w c1
         have P:c7 u=true:=by
           rcases r with h|h|h|h <;> simp[c7,h u A3]
         rcases u with _|⟨o,k1⟩
         . cases h3
         . have k3:o/4=b:=a3 (o::k1) A3 o rfl
           have a0:o=4*b+3:=by
            rcases A1.mp h3 with rfl|k2
            . rfl
            . have hp:=(d8 P).2.1;have h6:=(D1.mp hp).1 (4*b+3) k2;omega
           rcases w with _|⟨w0,m2⟩
           . simp at F
           . simp at F;subst F;unfold k6 at q;rw[a0] at q;have:¬(4*b+3<4*b+2):=(by omega);have:4*b+2<4*b+3 :=(by omega);simp_all
     . rcases A1.mp hw with V|c1
       . subst V;simp only[G6,B6] at h2;rcases w with _|⟨a,as⟩
         . simp at F
         . simp at F;subst F;exact h2 A3
       . exact ih (by rcases r with h|h|h|h
                      . exact B8 (fun z hz=>h z (A2 _ hz))
                      . exact B7 (B8 (fun z hz=>h z (A2 _ hz)))
                      . exact B7 (B7 (B8 (fun z hz=>h z (A2 _ hz))))
                      . exact B7 (B7 (B7 (fun z hz=>h z (A2 _ hz)))))
           O.2 A c1 (fun z hz=>a3 z (A2 _ hz))
 rw[List.pairwise_map]
 have N:B.Pairwise (fun u v=>u∈B/\v∈B/\u≠v/\k6 u v=true):=by
   clear C A K r
   have h1:B.Pairwise (fun u v=>u∈B/\v∈B):=
     M7.mpr (fun i j hi hj _=>⟨F3 hi,F3 hj⟩)
   exact (List.Pairwise.and h1 (List.Pairwise.and f2 Z)).imp (fun ⟨⟨L,hv⟩,hne,q⟩=>⟨L,hv,hne,q⟩)
 refine N.imp ?_;intro u v ⟨L,hv,hne,q⟩
 have h7:c7 u=true:=by
   rcases r with h|h|h|h <;> simp[c7,h u L]
 have i0:c7 v=true:=by
   rcases r with h|h|h|h <;> simp[c7,h v hv]
 rw[y6 b h7,y6 b i0]
 have m:∀(u v:Nat),u<12->v<12->u<v->(u/2≠v/2\/u≠4*b+2)->b7 (d3 b) u<b7 (d3 b) v:=by
   intro a c ha hc h6 i3;rw[i4 b a ha,i4 b c hc]
   split_ifs <;> omega
 have J:∀(o u1 v0 v1:Nat),u=[o,u1]->v=[v0,v1]->o<12->u1<12->v0<12->v1<12->o≠u1->k6 ([o,u1].map (b7 (d3 b))) ([v0,v1].map (b7 (d3 b)))=true:=by
   intro o u1 v0 v1 b5 c0 j0 j1 j2 j3 k0;subst b5 c0;simp only[G4,U7];have I:o≠4*b+2:=C [o,u1] L o rfl;have a1:=K [o,u1] L [v0,v1] hv hne;unfold k6 at q ⊢;by_cases h0:o<v0
   . have b0:=m o v0 j0 j2 h0 (B7 I);simp[b0]
   . have Q:o=v0:=by split_ifs at q <;> first|contradiction|omega
     subst Q;simp only[T8,↓reduceIte] at q ⊢
     have E:u1/2≠v1/2:=fun hs =>
       a1 u1 (by simp) o (by simp) (by omega) v1 (by simp) o (by simp) hs rfl
     have e3:u1<v1:=by
       have m1:u1≠v1:=fun h=>hne (by rw[h])
       unfold k6 at q;split_ifs at q <;> first|contradiction|omega
     have b4:=m u1 v1 j1 j3 e3 (B8 E);unfold k6;simp[b4]
 rcases r with h3|W|X|Y
 . have i1:=h3 u L;have i2:=h3 v hv
   rcases u with _|⟨o,_|⟨u1,_|⟨u2,_|_⟩⟩⟩ <;> try simp[i8] at i1
   rcases v with _|⟨v0,_|⟨v1,_|⟨v2,_|_⟩⟩⟩ <;> try simp[i8] at i2
   simp only[G4,U7];have I:o≠4*b+2:=C [o,u1,u2] L o rfl;have a1:=K [o,u1,u2] L [v0,v1,v2] hv hne;unfold k6 at q ⊢;by_cases h0:o<v0
   . have b0:=m o v0 (by omega) (by omega) h0 (B7 I);simp[b0]
   . have Q:o=v0:=by split_ifs at q <;> first|contradiction|omega
     subst Q;simp only[T8,↓reduceIte] at q ⊢;by_cases h1:u1<v1
     . have E:u1/2≠v1/2:=fun hs =>
         a1 u1 (by simp) o (by simp) (by omega) v1 (by simp) o (by simp) hs rfl
       have b4:=m u1 v1 (by omega) (by omega) h1 (B8 E);unfold k6;simp[b4]
     . have f1:u1=v1:=by unfold k6 at q;split_ifs at q <;> first|contradiction|omega
       subst f1;exact S5 rfl (a1 o (by simp) u1 (by simp) (by omega) o (by simp) u1 (by simp) rfl)
 . have R:=W u L;have U:=W v hv
   rcases u with _|⟨o,_|⟨u1,_|_⟩⟩ <;> try simp[g0] at R
   rcases v with _|⟨v0,_|⟨v1,_|_⟩⟩ <;> try simp[g0] at U
   exact J o u1 v0 v1 rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
 . have R:=X u L;have U:=X v hv
   rcases u with _|⟨o,_|⟨u1,_|_⟩⟩ <;> try simp[j7] at R
   rcases v with _|⟨v0,_|⟨v1,_|_⟩⟩ <;> try simp[j7] at U
   exact J o u1 v0 v1 rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
 . have R:=Y u L;have U:=Y v hv
   rcases u with _|⟨o,_|⟨u1,_|_⟩⟩ <;> try simp[j8] at R
   rcases v with _|⟨v0,_|⟨v1,_|_⟩⟩ <;> try simp[j8] at U
   exact J o u1 v0 v1 rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
def g7 (b:Nat):Bool->List (List Nat)->Prop
 | _,[]=>True
 | seen,w::ws =>
  ((4*b+3)∈w->seen=true) /\
  g7 b (seen||w.contains (4*b+2)) ws
lemma aK (u:Nat) (L:List (List Nat)) (N:∀w∈L,∀x∈w,x<12):
  W9 u L ↔
    g7 0 (h8 u 0) L/\g7 1 (h8 u 1) L/\g7 2 (h8 u 2) L:=by
 induction L generalizing u with
 | nil=>simp[W9,g7]
 | cons w ws ih =>
  have O:=N w A3;have r:=fun v P=>N v (A2 _ P);simp only[W9,g7];rw[ih (i6 u w) r]
  have e:∀b<3,h8 (i6 u w) b=(h8 u b||w.contains (4*b+2)):=by
    intro b o;rw[X0]
    congr 1
    apply H9.mpr;simp only[F1,C6,E3,G6,B6];exact⟨fun ⟨x,hx,h1,h2⟩=>(show x=4*b+2 by omega)▸hx,fun h=>⟨4*b+2,h,by omega,by omega⟩⟩
  rw[e 0 (by omega),e 1 (by omega),e 2 (by omega)];constructor
  . rintro⟨m,C,h1,h2⟩;refine⟨⟨fun q=>m (4*0+3) q (by omega),C⟩,⟨fun q=>m (4*1+3) q (by omega),h1⟩,⟨fun q=>m (4*2+3) q (by omega),h2⟩⟩
  . rintro⟨⟨E,C⟩,⟨F,h1⟩,⟨I,h2⟩⟩;refine⟨?_,C,h1,h2⟩;intro x hx K;have J:=O x hx;have A:x/4=0\/x/4=1\/x/4=2 :=(by omega);rcases A with o|o|o
    . rw[o];exact E ((show x=4*0+3 by omega)▸hx)
    . rw[o];exact F ((show x=4*1+3 by omega)▸hx)
    . rw[o];exact I ((show x=4*2+3 by omega)▸hx)
lemma w8 (b:Nat) (L:List (List Nat)):g7 b true L:=by
 induction L with
 | nil=>trivial
 | cons w ws ih=>simp[g7,ih]
lemma t7 (b:Nat) (e:Bool) (L1 L2:List (List Nat)):
  g7 b e (L1++L2) ↔
   g7 b e L1 /\
   g7 b (e||L1.any (fun w=>w.contains (4*b+2))) L2:=by
 induction L1 generalizing e with
 | nil=>simp[g7]
 | cons w ws ih =>
  simp only[I9,g7,M1,ih,S3,and_assoc]
lemma cZ (b:Nat) {w:List Nat} (C:c7 w=true)
  (h2:(4*b+2)∈w) (h3:(4*b+3)∈w):False:=by
 have q:=(d8 C).2.1;rcases I7 h2 with⟨i,hi,e⟩;rcases I7 h3 with⟨j,hj,m⟩;have o:=M7.mp q;rcases lt_trichotomy i j with r|rfl|A
 . have:=o i j hi hj r;rw[e,m] at this;omega
 . rw[e] at m;omega
 . have:=o j i hj hi A;rw[e,m] at this;omega
lemma z4 (b:Nat) (B:List (List Nat))
  (m:∀w∈B,c7 w=true)
  (h:o2 b B≠some (4*b+3)):g7 b false B:=by
 induction B with
 | nil=>trivial
 | cons w ws ih =>
  unfold o2 at h;unfold g7;split_ifs at h with h2 h3
  . simp only[K4,h2]
    exact⟨fun e=>by
     simp only[G6,B6] at h2
     exact False.elim (cZ b (m w A3) h2 e),
     w8 b ws⟩
  . exact S5 rfl h
  . simp only[K4,h2];refine⟨fun e=>?_,ih (fun u o=>m u (A2 _ o)) h⟩;simp only[G6,B6] at h3;exact S5 e h3
lemma cG {b:Nat} {w:List Nat} (r:c7 w=true)
  (h2:(4*b+2)∉w) (h3:(4*b+3)∉w):
  a4 (d3 b) w=w:=by
 rw[y6 b r]
 conv_rhs=>rw[<-P2 w]
 apply E8;intro x o;rw[i4 b x (b8 r o)];have e:x≠4*b+2:=fun q=>h2 (q▸o);have m:x≠4*b+3:=fun q=>h3 (q▸o);simp[e,m]
lemma u5 {b m:Nat} (A:b≠m)
   {w:List Nat} (r:c7 w=true) (k:Nat) (C:k<4):
   (a4 (d3 b) w).contains (4*m+k)=w.contains (4*m+k):=by
 apply H9.mpr;simp only[G6,B6,e7];constructor
 . rintro⟨x,o,e⟩;rw[i4 b x (b8 r o)] at e;split_ifs at e
   . omega
   . omega
   . exact e▸o
 . intro q;refine⟨4*m+k,q,?_⟩;rw[i4 b (4*m+k) (b8 r q)];have h1:4*m+k≠4*b+2 :=(by omega);have h2:4*m+k≠4*b+3 :=(by omega);simp[h1,h2]
lemma Z2 {b:Nat} (r:b<3)
   {w:List Nat} (q:c7 w=true):
   ((a4 (d3 b) w).contains (4*b+2)=w.contains (4*b+3)) /\
   ((a4 (d3 b) w).contains (4*b+3)=w.contains (4*b+2)):=by
 constructor <;> apply H9.mpr <;>
   simp only[G6,B6,e7]
 . constructor
   . rintro⟨x,m,e⟩;rw[i4 b x (b8 q m)] at e;split_ifs at e with h1 h2
     . omega
     . exact h2▸m
     . exact S5 e h1
   . intro o;refine⟨4*b+3,o,?_⟩;rw[i4 b (4*b+3) (by omega)];simp
 . constructor
   . rintro⟨x,m,e⟩;rw[i4 b x (b8 q m)] at e;split_ifs at e with h1 h2
     . exact h1▸m
     . omega
     . exact S5 e h2
   . intro o;refine⟨4*b+2,o,?_⟩;rw[i4 b (4*b+2) (by omega)];simp
lemma aL {b o:Nat} (q:b≠o)
  (e:Bool) (L:List (List Nat)) (C:∀w∈L,c7 w=true):
  g7 o e (L.map (a4 (d3 b)))↔g7 o e L:=by
 induction L generalizing e with
 | nil=>simp[g7]
 | cons w ws ih =>
  have A:=C w A3;have r:=fun u E=>C u (A2 _ E);simp only[G4,g7];have h2:=u5 q A 2 (by omega);have h3:=u5 q A 3 (by omega);simp only[G6] at h3;rw[h2,ih _ r]
  have m:(4*o+3∈a4 (d3 b) w)↔(4*o+3∈w):=by
   have:=A7 (· = true) h3
   simpa [B6] using this
  rw[m]
lemma bI {b:Nat} (r:b<3) (B:List (List Nat))
  (m:∀w∈B,c7 w=true) (h:o2 b B=some (4*b+3)):
  o2 b (B.map (a4 (d3 b)))=some (4*b+2):=by
 induction B with
 | nil=>simp[o2] at h
 | cons w ws ih =>
  have o:=m w A3;have e:=fun u q=>m u (A2 _ q);unfold o2 at h ⊢;simp only[G4];have ⟨hc2,hc3⟩:=Z2 r o;split_ifs at h with h2 h3
  . simp at h
  . simp only[hc2,h3,↓reduceIte]
  . simp only[hc2,hc3,h2,h3,H8,↓reduceIte,ih e h]
lemma z5 (b:Nat) (L:List (List Nat))
  (q:g7 b false L)
  (m:L.any (fun w=>w.contains (4*b+2))=false):
  ∀w∈L,(4*b+2)∉w/\(4*b+3)∉w:=by
 induction L with
 | nil=>intro _ C;cases C
 | cons w ws ih =>
  simp only[M1,Bool.or_eq_false_iff] at m;rcases m with⟨e,o⟩;have r:(4*b+2)∉w :=(by simpa [G6] using e);unfold g7 at q;rw[e,K4] at q;intro u E;rcases A1.mp E with rfl|A
  . exact⟨r,fun h3=>by have:=q.1 h3;contradiction⟩
  . exact ih q.2 o u A
lemma bR {b:Nat} {w:List Nat} (r:c7 w=true):
  i8 (a4 (d3 b) w)=i8 w /\
  g0 (a4 (d3 b) w)=g0 w /\
  j7 (a4 (d3 b) w)=j7 w /\
  j8 (a4 (d3 b) w)=j8 w:=by
 have h1:=w7 (d3 b) r;have A:=g5 (d3 b) r;have e:∀x<3,b6 (d3 b).bperm x=x :=(by intro x _;rfl);have m:=u9 (d3 b) 0 1 (by omega) (by omega) r;have o:=u9 (d3 b) 0 2 (by omega) (by omega) r;have q:=u9 (d3 b) 1 2 (by omega) (by omega) r;rw[e 0 (by omega),e 1 (by omega)] at m;rw[e 0 (by omega),e 2 (by omega)] at o;rw[e 1 (by omega),e 2 (by omega)] at q;rw[q8 r,q8 A,v7 r,v7 A,v8 r,v8 A];exact⟨h1,m.symm,o.symm,q.symm⟩
lemma Y7 {t n3:Nat}
   (K:List Nat) (c2:∀b'<3,(4*b'+3)∉K)
   (m B tail:List (List Nat))
   (hV:nI t n3 ([0,4,8]::K::(m++B++tail)))
   (d0:(∀w∈B,i8 w=true)\/(∀w∈B,g0 w=true)\/(∀w∈B,j7 w=true)\/(∀w∈B,j8 w=true))
   (h7:B.Pairwise (fun u v=>k6 u v=true))
   (i0:W9 (i6 0 K) m):
   ∃π:nG,π.bperm=⟨0,by decide⟩/\π.sb=⟨0,by decide⟩/\(∀w∈[0,4,8]::K::m,a4 π w=w)/\(∀w∈B,(i8 (a4 π w)=i8 w)/\(g0 (a4 π w)=g0 w)/\(j7 (a4 π w)=j7 w)/\(j8 (a4 π w)=j8 w))/\(B.map (a4 π)).Pairwise (fun u v=>k6 u v=true)/\W9 (i6 0 K) (m++B.map (a4 π)):=by
 have W:∀(b:Nat) (hb:b<3) (B0 tail0:List (List Nat)),nI t n3 ([0,4,8]::K::(m++B0++tail0))->((∀w∈B0,i8 w=true)\/(∀w∈B0,g0 w=true)\/(∀w∈B0,j7 w=true)\/(∀w∈B0,j8 w=true))->B0.Pairwise (fun u v=>k6 u v=true) -> ∃π:nG,π.bperm=⟨0,by decide⟩/\π.sb=⟨0,by decide⟩/\(∀w∈[0,4,8]::K::m,a4 π w=w)/\(∀w∈B0,(i8 (a4 π w)=i8 w)/\(g0 (a4 π w)=g0 w)/\(j7 (a4 π w)=j7 w)/\(j8 (a4 π w)=j8 w))/\(B0.map (a4 π)).Pairwise (fun u v=>k6 u v=true)/\g7 b (h8 (i6 0 K) b) (m++B0.map (a4 π))/\(∀b'<3,b'≠b->(g7 b' (h8 (i6 0 K) b') (m++B0.map (a4 π))↔g7 b' (h8 (i6 0 K) b') (m++B0))):=by
   intro b hb B0 tail0 b0 e3 P;have q:∀w∈[0,4,8]::K::(m++B0++tail0),c7 w=true:=b0.validW;have C:∀w∈m,c7 w=true:=fun w o=>q w (by simp[o]);have A:∀w∈B0,c7 w=true:=fun w o=>q w (by simp[o]);have E:=(aK (i6 0 K) m (fun w o x hx=>b8 (C w o) hx)).mp i0
   have r:g7 b (h8 (i6 0 K) b) m:=by
     have q0:b=0\/b=1\/b=2 :=(by omega);rcases q0 with rfl|rfl|rfl
     . exact E.1
     . exact E.2.1
     . exact E.2.2
   have R:∀w,c7 w=true->a4 bQ w=w:=by
     intro w o;unfold a4
     have hm:w.map (b7 bQ)=w:=by
       conv_rhs=>rw[<-P2 w]
       apply E8;intro x hx;exact eY x (b8 o hx)
     rw[hm];exact l9 (o3 w) (n4 w) (aW o)
   have L:B0.map (a4 bQ)=B0:=by
     conv_rhs=>rw[<-P2 B0]
     exact E8 (fun w o=>R w (A w o))
   by_cases a2:(h8 (i6 0 K) b||m.any (fun w=>w.contains (4*b+2)))=true
   . refine⟨bQ,rfl,rfl,fun w o=>R w (by
       rcases A1.mp o with rfl|h1
       . exact q _ A3
       . rcases A1.mp h1 with rfl|h2
         . exact q _ (by simp)
         . exact C w h2),
       fun w o=>by rw[R w (A w o)];simp,
       by rw[L];exact P,
       by rw[L,t7,a2];exact⟨r,w8 b B0⟩,
       fun b' _ _=>by rw[L]⟩
   . have e:h8 (i6 0 K) b=false /\
         m.any (fun w=>w.contains (4*b+2))=false:=by
       simpa [G2] using a2
     by_cases k0:o2 b B0=some (4*b+3)
     . refine⟨d3 b,rfl,rfl,?_,fun w o=>bR (A w o),?_,?_,?_⟩
       . intro w o
         have q1:c7 w=true:=by
           rcases A1.mp o with rfl|h1
           . exact q _ A3
           . rcases A1.mp h1 with rfl|h2
             . exact q _ (by simp)
             . exact C w h2
         apply cG q1
         . rcases A1.mp o with rfl|h1
           . intro hm;simp only[A1,A6,D8] at hm;omega
           . rcases A1.mp h1 with b4|h2
             . subst b4;intro hm;have i1:=X0 0 w b;rw[fK,K4] at i1;have k3:w.any (fun x=>x%4==2&&x/4==b)=true :=(by simp only[F1,C6,E3];exact⟨4*b+2,hm,by omega,by omega⟩);rw[k3,e.1] at i1;contradiction
             . exact (z5 b m (e.1▸r) e.2 w h2).1
         . rcases A1.mp o with rfl|h1
           . intro hm;simp only[A1,A6,D8] at hm;omega
           . rcases A1.mp h1 with b4|h2
             . subst b4;exact c2 b hb
             . exact (z5 b m (e.1▸r) e.2 w h2).2
       . have Z:=b0.nodup;have m1:B0.Nodup :=(by have:=(B5.mp (B5.mp Z).2).2;exact (J0.mp (J0.mp this).1).2.1);have d1:∀u∈B0,∀v∈B0,u≠v -> ∀x∈u,∀y∈u,x≠y -> ∀x'∈v,∀y'∈v,x/2=x'/2->y≠y' :=(by intro u V v hv;exact (t3 Z).mp b0.noC4 u (by simp[V]) v (by simp[hv]));exact aD hb e3 P d1 m1 k0
       . rw[t7,e.1,e.2,K4];refine⟨e.1▸r,z4 b _ (fun w o=>by rcases D3.mp o with⟨u,V,rfl⟩;exact g5 _ (A u V)) ?_⟩;rw[bI hb B0 A k0];intro b4;simp at b4
       . intro b' _ q3;rw[t7,t7];rw[aL q3.symm _ B0 A]
     . refine⟨bQ,rfl,rfl,fun w o=>R w (by
         rcases A1.mp o with rfl|h1
         . exact q _ A3
         . rcases A1.mp h1 with rfl|h2
           . exact q _ (by simp)
           . exact C w h2),
         fun w o=>by rw[R w (A w o)];simp,
         by rw[L];exact P,
         by rw[L,t7,e.1,e.2,K4]
            exact⟨e.1▸r,z4 b B0 A k0⟩,
         fun b' _ _=>by rw[L]⟩
 have F:∀(π:nG) (B0 tail0:List (List Nat)),nI t n3 ([0,4,8]::K::(m++B0++tail0))->(∀w∈[0,4,8]::K::m,a4 π w=w)->nI t n3 ([0,4,8]::K::(m++B0.map (a4 π)++tail0.map (a4 π))):=by
   intro π B0 tail0 b0 b5;have e0:=l5 π b0
   have q2:(e5 π ([0,4,8]::K::(m++B0++tail0))).Perm
       (([0,4,8]::K::(m++B0++tail0)).map (a4 π)):=d7 _
   have e1:=e0.perm q2
   have X:m.map (a4 π)=m:=by
     conv_rhs=>rw[<-P2 m]
     exact E8 (fun w o=>b5 w (by simp[o]))
   simp only[G4,M9,b5 [0,4,8] A3,b5 K (by simp),X] at e1;exact e1
 have N:∀(π:nG) (B0:List (List Nat)),((∀w∈B0,i8 w=true)\/(∀w∈B0,g0 w=true)\/(∀w∈B0,j7 w=true)\/(∀w∈B0,j8 w=true))->(∀w∈B0,(i8 (a4 π w)=i8 w)/\(g0 (a4 π w)=g0 w)/\(j7 (a4 π w)=j7 w)/\(j8 (a4 π w)=j8 w))->((∀w∈B0.map (a4 π),i8 w=true)\/(∀w∈B0.map (a4 π),g0 w=true)\/(∀w∈B0.map (a4 π),j7 w=true)\/(∀w∈B0.map (a4 π),j8 w=true)):=by
   intro π B0 hS hT;rcases hS with h|h|h|h
   . left;intro w o;rcases D3.mp o with⟨u,V,rfl⟩;rw[(hT u V).1,h u V]
   . right;left;intro w o;rcases D3.mp o with⟨u,V,rfl⟩;rw[(hT u V).2.1,h u V]
   . right;right;left;intro w o;rcases D3.mp o with⟨u,V,rfl⟩;rw[(hT u V).2.2.1,h u V]
   . right;right;right;intro w o;rcases D3.mp o with⟨u,V,rfl⟩;rw[(hT u V).2.2.2,h u V]
 rcases W 0 (by omega) B tail hV d0 h7 with
   ⟨J,j0,m3,c0,j1,f1,q4,_⟩
 let B1:=B.map (a4 J);let Y:=tail.map (a4 J);have e0:=F J B tail hV c0;have a0:=N J B d0 j1
 rcases W 1 (by omega) B1 Y e0 a0 f1 with
   ⟨Q,j2,n2,c1,j3,f2,q5,h4⟩
 let B2:=B1.map (a4 Q);let k1:=Y.map (a4 Q);have e1:=F Q B1 Y e0 c1;have e2:=N Q B1 a0 j3
 rcases W 2 (by omega) B2 k1 e1 e2 f2 with
   ⟨h5,p0,p1,k2,p2,h6,q6,a1⟩
 let π:=f8 h5 (f8 Q J);have I:∀w∈B,c7 w=true:=fun w o=>hV.validW w (by simp[o])
 have U:∀w∈[0,4,8]::K::m,c7 w=true:=fun w o=>by
   rcases A1.mp o with rfl|h1
   . exact hV.validW _ A3
   . rcases A1.mp h1 with rfl|h2
     . exact hV.validW _ (by simp)
     . exact hV.validW w (by simp[h2])
 have O:∀w,c7 w=true->a4 π w=a4 h5 (a4 Q (a4 J w)):=(by intro w o;have i2:=(d8 o).1;have r2:=(d8 (g5 J o)).1;rw[<-i7 h5 (f8 Q J) w i2,<- i7 Q J w i2]);have a3:B.map (a4 π)=B2.map (a4 h5):=(by dsimp only[B2,B1];rw[L7,L7];apply E8;intro w o;exact O w (I w o));refine⟨π,?_,?_,?_,?_,?_,?_⟩
 . dsimp only[π,f8];rw[j0,j2,p0];decide
 . dsimp only[π,f8];apply A9;dsimp only;rw[j0,j2,m3,n2,p1];decide
 . intro w o;rw[O w (U w o),c0 w o,c1 w o,k2 w o]
 . intro w o;rw[O w (I w o)];have i3:a4 J w∈B1:=D3.mpr ⟨w,o,rfl⟩;have m2:a4 Q (a4 J w)∈B2:=D3.mpr ⟨_,i3,rfl⟩;have h0:=j1 w o;have h1:=j3 _ i3;have h2:=p2 _ m2;exact⟨h2.1.trans (h1.1.trans h0.1),h2.2.1.trans (h1.2.1.trans h0.2.1),h2.2.2.1.trans (h1.2.2.1.trans h0.2.2.1),h2.2.2.2.trans (h1.2.2.2.trans h0.2.2.2)⟩
 . rw[a3];exact h6
 . rw[a3];rw[aK]
   . refine⟨(a1 0 (by omega) (by omega)).mpr ((h4 0 (by omega) (by omega)).mpr q4),
             (a1 1 (by omega) (by omega)).mpr q5,q6⟩
   . intro w o x hx;rcases P9.mp o with q7|r1
     . exact b8 (hV.validW w (by simp[q7])) hx
     . rcases D3.mp r1 with⟨u,V,rfl⟩
       rcases D3.mp V with⟨v,hv,rfl⟩
       rcases D3.mp hv with⟨z,hz,rfl⟩
       exact b8 (g5 _ (g5 _ (g5 _ (I z hz)))) hx
lemma fC {t n3:Nat} (w2:2<=n3)
  (W:List Nat) (v1:i8 W=true) (Y:∀b<3,(4*b+3)∉W)
  (H:List (List Nat)) (hV:nI t n3 H)
  (k0:[0,4,8]∈H) (k1:W∈H) (k2:[0,4,8]≠W):
  ∃π:nG,∃H',H'.Perm (e5 π H)/\nI t n3 H'/\bH t n3 false W H':=by
 have n2:=v9 hV;have p0:i8 [0,4,8]=true :=(by decide);have i1:[0,4,8]∈H.filter i8:=C3.mpr ⟨k0,p0⟩;have i2:W∈H.filter i8:=C3.mpr ⟨k1,v1⟩;have v2:(H.filter i8).Nodup:=hV.nodup.filter _;rcases N0 i1 with u0
 have f2:W∈(H.filter i8).erase [0,4,8]:=by
  have q0:=u0.mem_iff.mp i2;rcases A1.mp q0 with he|hm
  . exact S5 he.symm k2
  . exact hm
 rcases N0 f2 with h6
 let Z:=((H.filter i8).erase [0,4,8]).erase W
 have a1:(H.filter i8).Perm ([0,4,8]::W::Z):=
  u0.trans (List.Perm.cons [0,4,8] h6)
 let K:=Y3 Z;let q:=Y3 (H.filter g0);let C:=Y3 (H.filter j7);let E:=Y3 (H.filter j8)
 have b4:H.Perm ([0,4,8]::W::(K++q++C++E)):=by
  refine n2.trans ?_
  have q1:(H.filter i8).Perm ([0,4,8]::W::K):=
   a1.trans (List.Perm.cons _ (List.Perm.cons _ (d7 _).symm))
  have q2:(H.filter g0).Perm q:=(d7 _).symm;have q3:(H.filter j7).Perm C:=(d7 _).symm;have q4:(H.filter j8).Perm E:=(d7 _).symm;have i3:=((q1.append q2).append q3).append q4
  simpa [I9,F7] using i3
 have q5:nI t n3 ([0,4,8]::W::(K++q++C++E)):=
  hV.perm b4
 have h0:K.length=n3-2 :=(by have h1:=a1.length_eq;rw[hV.cnt3] at h1;have h2:K.length=Z.length:=(d7 _).length_eq;simp at h1;omega);have e1:q.length=t-n3 :=(by rw[(d7 _).length_eq,hV.cnt01]);have e2:C.length=t-n3 :=(by rw[(d7 _).length_eq,hV.cnt02]);have e3:E.length=t-n3 :=(by rw[(d7 _).length_eq,hV.cnt12])
 have b5:∀w∈K,i8 w=true:=fun w A=>by
  have hm:=a1.symm.subset (A2 _ (A2 _ ((d7 _).subset A)));exact (C3.mp hm).2
 have c1:∀w∈q,g0 w=true:=fun w A =>
  (C3.mp ((d7 _).subset A)).2
 have c2:∀w∈C,j7 w=true:=fun w A =>
  (C3.mp ((d7 _).subset A)).2
 have d0:∀w∈E,j8 w=true:=fun w A =>
  (C3.mp ((d7 _).subset A)).2
 have I:∀(π:nG) (p B tl:List (List Nat)),nI t n3 ([0,4,8]::W::(p++B++tl))->(∀w∈[0,4,8]::W::p,a4 π w=w)->nI t n3 ([0,4,8]::W::(p++B.map (a4 π)++tl.map (a4 π))):=by
  intro π p B tl u3 i0;have q6:=(l5 π u3).perm (d7 _)
  have u1:p.map (a4 π)=p:=by
   conv_rhs=>rw[<-P2 p]
   exact E8 (fun w A=>i0 w (by simp[A]))
  simp only[G4,M9,i0 [0,4,8] A3,i0 W (by simp),u1] at q6;exact q6
 have k3:nI t n3 ([0,4,8]::W::([]++K++(q++C++E))):=(by simpa [F7] using q5);rcases Y7 W Y [] K (q++C++E) k3
   (B8 b5) (o1 _) trivial with
  ⟨π1,hbp1,_,hfix1,hty1,hsort1,hu1⟩
 let o:=K.map (a4 π1);have q7:=I π1 [] K (q++C++E) k3 hfix1;let N:=Y3 (q.map (a4 π1));let J:=C.map (a4 π1);let O:=E.map (a4 π1);have r1:nI t n3 ([0,4,8]::W::(o++N++(J++O))):=(by refine q7.perm ?_;simp only[K6,M9,F7];exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left o (List.Perm.append_right (J++O) (d7 _).symm))));have e:∀(π:nG),π.bperm=⟨0,by decide⟩ -> ∀w,c7 w=true->i8 (a4 π w)=i8 w/\g0 (a4 π w)=g0 w/\j7 (a4 π w)=j7 w/\j8 (a4 π w)=j8 w :=(by intro π u4 w A;have h1:=w7 π A;have hv:=g5 π A;have f1:∀x<3,b6 π.bperm x=x :=(by intro x hx;rw[u4];rfl);have m1:=u9 π 0 1 (by omega) (by omega) A;have m2:=u9 π 0 2 (by omega) (by omega) A;have m3:=u9 π 1 2 (by omega) (by omega) A;rw[f1 0 (by omega),f1 1 (by omega)] at m1;rw[f1 0 (by omega),f1 2 (by omega)] at m2;rw[f1 1 (by omega),f1 2 (by omega)] at m3;rw[q8 A,q8 hv,v7 A,v7 hv,v8 A,v8 hv];exact⟨h1,m1.symm,m2.symm,m3.symm⟩)
 have P:∀w∈N,g0 w=true:=fun w A=>by
  rcases D3.mp ((d7 _).subset A) with⟨u,X,rfl⟩
  rw[(e π1 hbp1 u (by simp[c7,c1 u X])).2.1,c1 u X]
 have a2:∀w∈J,j7 w=true:=fun w A=>by
  rcases D3.mp A with⟨u,X,rfl⟩
  rw[(e π1 hbp1 u (by simp[c7,c2 u X])).2.2.1,c2 u X]
 have a3:∀w∈O,j8 w=true:=fun w A=>by
  rcases D3.mp A with⟨u,X,rfl⟩
  rw[(e π1 hbp1 u (by simp[c7,d0 u X])).2.2.2,d0 u X]
 rcases Y7 W Y o N (J++O) r1
   (B7 (B8 P)) (o1 _) (by simpa using hu1) with
  ⟨π2,hbp2,_,hfix2,_,hsort2,hu2⟩
 let m:=N.map (a4 π2);have r2:=I π2 o N (J++O) r1 hfix2;let Q:=Y3 (J.map (a4 π2));let R:=O.map (a4 π2);have s0:nI t n3 ([0,4,8]::W::((o++m)++Q++R)):=(by refine r2.perm ?_;simp only[M9,F7];exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left o (List.Perm.append_left m (List.Perm.append_right R (d7 _).symm)))))
 have U:∀w∈Q,j7 w=true:=fun w A=>by
  rcases D3.mp ((d7 _).subset A) with⟨u,X,rfl⟩
  rw[(e π2 hbp2 u (by simp[c7,a2 u X])).2.2.1,a2 u X]
 have b0:∀w∈R,j8 w=true:=fun w A=>by
  rcases D3.mp A with⟨u,X,rfl⟩
  rw[(e π2 hbp2 u (by simp[c7,a3 u X])).2.2.2,a3 u X]
 rcases Y7 W Y (o++m) Q R s0
   (B7 (B7 (B8 U))) (o1 _) hu2 with
  ⟨π3,hbp3,_,hfix3,_,hsort3,hu3⟩
 let r:=Q.map (a4 π3);have s1:=I π3 (o++m) Q R s0 hfix3;let a0:=Y3 (R.map (a4 π3));have s2:nI t n3 ([0,4,8]::W::((o++m++r)++a0++[])):=(by refine s1.perm ?_;simp only[O5,F7];exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left o (List.Perm.append_left m (List.Perm.append_left r (d7 _).symm)))))
 have V:∀w∈a0,j8 w=true:=fun w A=>by
  rcases D3.mp ((d7 _).subset A) with⟨u,X,rfl⟩
  rw[(e π3 hbp3 u (by simp[c7,b0 u X])).2.2.2,b0 u X]
 rcases Y7 W Y (o++m++r) a0 [] s2
   (B7 (B7 (B7 V))) (o1 _) hu3 with
  ⟨π4,hbp4,_,hfix4,_,hsort4,hu4⟩
 let c0:=a0.map (a4 π4);have s3:=I π4 (o++m++r) a0 [] s2 hfix4;simp only[U7,O5] at s3;let π:=f8 π4 (f8 π3 (f8 π2 π1));let H':=[0,4,8]::W::(o++m++r++c0)
 have h4:H'.Perm (e5 π H):=by
  have j0:(e5 π H).Perm (([0,4,8]::W::(K++q++C++E)).map (a4 π)):=(by rw[dH π b4];exact d7 _);refine (?_:H'.Perm (([0,4,8]::W::(K++q++C++E)).map (a4 π))).trans j0.symm;have e0:∀(L:List (List Nat)),(∀w∈L,c7 w=true)->L.map (a4 π)=(((L.map (a4 π1)).map (a4 π2)).map (a4 π3)).map (a4 π4):=(by intro L hL;rw[L7,L7,L7];apply E8;intro w A;have h5:=(d8 (hL w A)).1;have v3:=(d8 (g5 π1 (hL w A))).1;have w0:=(d8 (g5 π2 (g5 π1 (hL w A)))).1;dsimp only[π,Function.comp_apply];rw[<-i7 π4 (f8 π3 (f8 π2 π1)) w h5,<- i7 π3 (f8 π2 π1) w h5,<- i7 π2 π1 w h5])
  have F:∀(π':nG) (L:List (List Nat)),(∀w∈L,a4 π' w=w)->L.map (a4 π')=L:=by
   intro π' L h
   conv_rhs=>rw[<-P2 L]
   exact E8 h
  rw[e0 _ q5.validW];simp only[G4,M9];rw[hfix1 [0,4,8] A3,hfix1 W (by simp),hfix2 [0,4,8] A3,hfix2 W (by simp),hfix3 [0,4,8] A3,hfix3 W (by simp),hfix4 [0,4,8] A3,hfix4 W (by simp)];have d1:((o.map (a4 π2)).map (a4 π3)).map (a4 π4)=o :=(by rw[F π2 o (fun w A=>hfix2 w (by simp[A])),F π3 o (fun w A=>hfix3 w (by simp[A])),F π4 o (fun w A=>hfix4 w (by simp[A]))]);have j1:m.Perm (((q.map (a4 π1)).map (a4 π2)).map (a4 π3) |>.map (a4 π4)):=(by have h6:N.Perm (q.map (a4 π1)):=d7 _;have p1:m.Perm ((q.map (a4 π1)).map (a4 π2)):=h6.map _;have u2:m.map (a4 π3)=m:=F π3 m (fun w A=>hfix3 w (by simp[A]));have p2:m.map (a4 π4)=m:=F π4 m (fun w A=>hfix4 w (by simp[A]));have h7:(m.map (a4 π3)).Perm (((q.map (a4 π1)).map (a4 π2)).map (a4 π3)):=p1.map _;rw[u2] at h7;have t0:(m.map (a4 π4)).Perm _:=h7.map (a4 π4);rw[p2] at t0;exact t0);have j2:r.Perm ((((C.map (a4 π1)).map (a4 π2)).map (a4 π3)).map (a4 π4)):=(by have h6:Q.Perm (J.map (a4 π2)):=d7 _;have p1:r.Perm ((J.map (a4 π2)).map (a4 π3)):=h6.map _;have p2:r.map (a4 π4)=r:=F π4 r (fun w A=>hfix4 w (by simp[A]));have h7:(r.map (a4 π4)).Perm _:=p1.map (a4 π4);rw[p2] at h7;exact h7)
  have j3:c0.Perm ((((E.map (a4 π1)).map (a4 π2)).map (a4 π3)).map (a4 π4)):=
   (d7 _).map _
  refine List.Perm.cons _ (List.Perm.cons _ ?_);dsimp only[o] at d1 ⊢;rw[d1];exact (((List.Perm.refl _).append j1).append j2).append j3
 refine⟨π,H',h4,s3,o,m,r,c0,rfl,?_,?_,hsort1,?_,?_,hsort2,?_,?_,hsort3,?_,?_,hsort4,hu4,by simp⟩
 . simp[o,h0]
 . intro w A;rcases D3.mp A with⟨u,X,rfl⟩;rw[(e π1 hbp1 u (by simp[c7,b5 u X])).1,b5 u X]
 . simp[m,N,(d7 _).length_eq,e1]
 . intro w A;rcases D3.mp A with⟨u,X,rfl⟩;rw[(e π2 hbp2 u (by simp[c7,P u X])).2.1,P u X]
 . simp[r,Q,J,(d7 _).length_eq,e2]
 . intro w A;rcases D3.mp A with⟨u,X,rfl⟩;rw[(e π3 hbp3 u (by simp[c7,U u X])).2.2.1,U u X]
 . simp[c0,a0,R,O,(d7 _).length_eq,e3]
 . intro w A;rcases D3.mp A with⟨u,X,rfl⟩;rw[(e π4 hbp4 u (by simp[c7,V u X])).2.2.2,V u X]
lemma n9 (t n3:Nat) (q2:3<=n3) (H:List (List Nat))
   (hV:nI t n3 H):
   ∃π:nG,∃w1∈[[0,6,10],[1,5,9],[1,5,10],[1,6,10]],∃H',H'.Perm (e5 π H)/\nI t n3 H'/\bH t n3 false w1 H':=by
 have K:3<=(H.filter i8).length :=(by rw[hV.cnt3];exact q2);rcases hW3:H.filter i8 with _|⟨wa,_|⟨wb,_|⟨P,wr⟩⟩⟩
 . simp[hW3] at K
 . simp[hW3] at K
 . simp[hW3] at K
 . have Q:(wa::wb::P::wr).Nodup:=hW3▸hV.nodup.filter _
   have m:∀w∈[wa,wb,P],w∈H/\i8 w=true:=fun w W=>by
    have hm:w∈H.filter i8:=by rw[hW3];simp only[A1,A6,D8] at W;rcases W with rfl|rfl|rfl <;> simp
    exact C3.mp hm
   have A:∀w,i8 w=true -> ∃x0 x1 x2,w=[x0,x1,x2]/\x0<4/\4<=x1/\x1<8/\8<=x2/\x2<12:=by
    intro w W
    rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try simp[i8] at W
    exact⟨x0,x1,x2,rfl,by omega,by omega,by omega,by omega,by omega⟩
   rcases A wa (m wa (by simp)).2 with⟨a0,a1,a2,rfl,k3,s1,q3,s2,q4⟩
   rcases A wb (m wb (by simp)).2 with⟨b0,b1,b2,rfl,p1,s3,q5,t0,q6⟩
   rcases A P (m P (by simp)).2 with⟨c0,c1,c2,rfl,u0,u1,q7,u2,r1⟩
   have k0:∃w0 w1:List Nat,w0∈H/\w1∈H/\w0≠w1/\i8 w0=true/\i8 w1=true /\ ∃x0 x1 x2 y0 y1 y2,w0=[x0,x1,x2]/\w1=[y0,y1,y2]/\x0/2=y0/2:=by
    have b5:[a0,a1,a2]≠[b0,b1,b2]:=fun h=>(B5.mp Q).1 (by simp[h]);have d0:[a0,a1,a2]≠[c0,c1,c2]:=fun h=>(B5.mp Q).1 (by simp[h]);have d1:[b0,b1,b2]≠[c0,c1,c2]:=fun h=>(B5.mp (B5.mp Q).2).1 (by simp[h]);have k1:a0/2=b0/2\/a0/2=c0/2\/b0/2=c0/2 :=(by omega);rcases k1 with h|h|h
    . exact⟨[a0,a1,a2],[b0,b1,b2],(m _ (by simp)).1,(m _ (by simp)).1,b5,
             (m _ (by simp)).2,(m _ (by simp)).2,a0,a1,a2,b0,b1,b2,rfl,rfl,h⟩
    . exact⟨[a0,a1,a2],[c0,c1,c2],(m _ (by simp)).1,(m _ (by simp)).1,d0,
             (m _ (by simp)).2,(m _ (by simp)).2,a0,a1,a2,c0,c1,c2,rfl,rfl,h⟩
    . exact⟨[b0,b1,b2],[c0,c1,c2],(m _ (by simp)).1,(m _ (by simp)).1,d1,
             (m _ (by simp)).2,(m _ (by simp)).2,b0,b1,b2,c0,c1,c2,rfl,rfl,h⟩
   rcases k0 with⟨w0,w1,X,Y,j2,q,r,x0,x1,x2,y0,y1,y2,rfl,rfl,j3⟩
   let e:=aJ x0 x1 x2;let H1:=e5 e H;have e0:nI t n3 H1:=l5 e hV
   have I:[0,4,8]∈H1 :=
    r4 q▸j4 e X
   let R:=a4 e [y0,y1,y2];have J:R∈H1:=j4 e Y;have e1:[0,4,8]≠R :=(by intro m3;rw[<-r4 q] at m3;exact j2 (cE e (by simp[c7,q]) (by simp[c7,r]) m3));have e2:i8 R=true :=(by rw[w7 e (by simp[c7,r]),r]);rcases A R e2 with⟨Z,z1,z2,C,u3,u4,r2,v1,s0⟩
   have k2:Z<2:=by
    have h7:b7 e y0∈R:=(e7 e).mpr ⟨y0,A3,rfl⟩;rw[C] at h7;have n2:b7 e y0/4=0 :=(by rw[l0];simp[e,aJ,b6];have:=d8 (show c7 [y0,y1,y2]=true by simp[c7,r]);unfold i8 at r;simp only[C6,B6] at r;omega)
    have i0:b7 e y0=Z:=by
      simp only[A1,A6,D8] at h7
      rcases h7 with h|h|h <;> omega
    have e3:x0<12:=b8 (w:=[x0,x1,x2]) (by simp[c7,q]) A3;have f1:y0<12:=b8 (w:=[y0,y1,y2]) (by simp[c7,r]) A3;have p0:=(n8 e e3 f1).mpr j3
    have k3:b7 e x0=0:=by
      have hm:=(e7 e (w:=[x0,x1,x2])).mpr ⟨x0,A3,rfl⟩;rw[r4 q] at hm;have p1:b7 e x0/4=0 :=(by rw[l0];simp[e,aJ,b6];unfold i8 at q;simp only[C6,B6] at q;omega);simp only[A1,A6,D8] at hm
      rcases hm with h|h|h <;> omega
    rw[k3,i0] at p0;omega
   have f2:=(t3 e0.nodup).mp e0.noC4 [0,4,8] I [Z,z1,z2]
    (C▸J) (C▸e1)
   have m1:z1≠4:=fun h=>f2 0 (by simp) 4 (by simp) (by omega) Z (by simp) z1 (by simp) (by omega) h.symm;have m2:z2≠8:=fun h=>f2 0 (by simp) 8 (by simp) (by omega) Z (by simp) z2 (by simp) (by omega) h.symm
   have L:Z=0->z1≠5/\z2≠9:=fun h =>
    ⟨fun h1=>f2 4 (by simp) 0 (by simp) (by omega) z1 (by simp) Z (by simp) (by omega) h.symm,fun h2=>f2 8 (by simp) 0 (by simp) (by omega) z2 (by simp) Z (by simp) (by omega) h.symm⟩
   have i1:∃π1:nG,∃P∈[[0,6,10],[1,5,9],[1,5,10],[1,6,10]],a4 π1 [0,4,8]=[0,4,8]/\a4 π1 [Z,z1,z2]=P:=by
    have i2:Z=0\/Z=1 :=(by omega);have i3:z1=5\/z1=6\/z1=7 :=(by omega);have j0:z2=9\/z2=10\/z2=11 :=(by omega);rcases i2 with rfl|rfl
    . have ⟨h1,h2⟩:=L rfl;have h0:z1=6\/z1=7 :=(by omega);have h4:z2=10\/z2=11 :=(by omega)
      rcases h0 with rfl|rfl <;> rcases h4 with rfl|rfl
      . exact⟨bQ,[0,6,10],by simp,by decide,by decide⟩
      . exact⟨d3 2,[0,6,10],by simp,by decide,by decide⟩
      . exact⟨d3 1,[0,6,10],by simp,by decide,by decide⟩
      . exact⟨f8 (d3 2) (d3 1),[0,6,10],by simp,by decide,by decide⟩
    . rcases i3 with rfl|rfl|rfl <;> rcases j0 with rfl|rfl|rfl
      . exact⟨bQ,[1,5,9],by simp,by decide,by decide⟩
      . exact⟨bQ,[1,5,10],by simp,by decide,by decide⟩
      . exact⟨d3 2,[1,5,10],by simp,by decide,by decide⟩
      . exact⟨gM,[1,5,10],by simp,by decide,by decide⟩
      . exact⟨bQ,[1,6,10],by simp,by decide,by decide⟩
      . exact⟨d3 2,[1,6,10],by simp,by decide,by decide⟩
      . exact⟨f8 (d3 2) gM,[1,5,10],by simp,by decide,by decide⟩
      . exact⟨d3 1,[1,6,10],by simp,by decide,by decide⟩
      . exact⟨f8 (d3 2) (d3 1),[1,6,10],by simp,by decide,by decide⟩
   rcases i1 with⟨π1,P,E,a3,b4⟩
   let H2:=e5 π1 H1;have p2:nI t n3 H2:=l5 π1 e0;have U:[0,4,8]∈H2:=a3▸j4 π1 I;have O:P∈H2:=b4▸j4 π1 (C▸J)
   have o:i8 P=true/\(∀b<3,(4*b+3)∉P)/\[0,4,8]≠P:=by
    simp only[A1,A6,D8] at E
    rcases E with rfl|rfl|rfl|rfl <;>
      exact⟨by decide,fun b hb=>by
       have q0:b=0\/b=1\/b=2:=by omega
       rcases q0 with rfl|rfl|rfl <;> decide,by decide⟩
   rcases fC (by omega) P o.1 o.2.1 H2 p2 U O o.2.2 with
    ⟨F,H',N,q1,h6⟩
   have h5:e5 F H2=e5 (f8 F (f8 π1 e)) H:=by
    dsimp only[H2,H1];rw[W3 F π1 (e5 e H) (fun w W x hx=>b8 (e0.validW w W) hx),W3 (f8 F π1) e H (fun w W x hx=>b8 (hV.validW w W) hx)];unfold e5;apply w6
    have V:H.map (a4 (f8 (f8 F π1) e)) =
        H.map (a4 (f8 F (f8 π1 e))):=by
      apply E8;intro w W;have j1:=(d8 (hV.validW w W)).1;rw[<-i7 (f8 F π1) e w j1,<- i7 F π1 _ (d8 (g5 e (hV.validW w W))).1,i7 π1 e w j1,i7 F (f8 π1 e) w j1]
    rw[V]
   rw[h5] at N;exact⟨f8 F (f8 π1 e),P,E,H',N,q1,h6⟩
lemma cN {t n3:Nat} {H:List (List Nat)} (K:nI t n3 H) (h0:2*t=8+n3):
  ∀x<12,m5 H x=2:=by
 have X:((List.range 12).map (m5 H)).sum=(H.map List.length).sum:=by
  have e:∀w:List Nat,c7 w=true->((List.range 12).map (fun x=>if w.contains x then 1 else 0)).sum=w.length:=by
   intro w o;have C:=fJ o;have O:=(d8 o).1;have E:((List.range 12).filter (fun x=>w.contains x)).Perm w :=(by refine (M5 (O1.filter _) C).mpr ?_;intro x;simp only[C3,E7,G6,B6];exact⟨fun h=>h.2,fun h=>⟨O x h,h⟩⟩);rw[<-E.length_eq];clear E C O o
   generalize List.range 12=rs
   induction rs with
   | nil=>simp
   | cons a as ih =>
    simp only[G4,J2,H6]
    cases w.contains a <;> simp only[H8,↓reduceIte,D7] <;> omega
  have A:∀L:List (List Nat),(∀w∈L,c7 w=true)->((List.range 12).map (m5 L)).sum=(L.map List.length).sum:=by
   intro L W
   induction L with
   | nil=>decide
   | cons w ws ih =>
    have o:=W w A3;have Y:=fun u hu=>W u (A2 _ hu);simp only[G4,J2];rw[<-ih Y,<- e w o];clear ih e Y o W
    generalize List.range 12=rs
    induction rs with
    | nil=>simp
    | cons x xs ihx =>
      simp only[G4,J2,m5,H6]
      cases w.contains x <;> simp only[H8,↓reduceIte,D7] <;> omega
  exact A H K.validW
 have P:(H.map List.length).sum=24:=by
  have hp:=v9 K;rw[(hp.map List.length).sum_eq];simp only[M9,V6]
  have Q:((H.filter i8).map List.length).sum=3*n3:=by
   have hm:(H.filter i8).map List.length=List.replicate (H.filter i8).length 3:=by
    apply List.eq_replicate_iff.mpr;refine⟨J7 _,?_⟩;intro k hk;rcases D3.mp hk with⟨w,o,rfl⟩;have a3:=(C3.mp o).2
    rcases w with _|⟨a,_|⟨b,_|⟨c,_|_⟩⟩⟩ <;> simp[i8] at a3 ⊢
   rw[hm,List.sum_replicate,K.cnt3];simp;omega
  have q:∀(p:List Nat->Bool),(∀w,p w=true->w.length=2)->(H.filter p).length=t-n3->((H.filter p).map List.length).sum=2*(t-n3):=(by intro p J a0;have hm:(H.filter p).map List.length=List.replicate (H.filter p).length 2 :=(by apply List.eq_replicate_iff.mpr;refine⟨J7 _,?_⟩;intro k hk;rcases D3.mp hk with⟨w,o,rfl⟩;exact J w (C3.mp o).2);rw[hm,List.sum_replicate,a0];simp;omega);have b0:=q g0 (fun w o=>by rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp[g0] at o ⊢) K.cnt01;have b4:=q j7 (fun w o=>by rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp[j7] at o ⊢) K.cnt02;have b5:=q j8 (fun w o=>by rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp[j8] at o ⊢) K.cnt12
  have hn3_le:n3<=t:=by
   have h6:6*t<=24+3*n3 :=(by omega);by_contra c1;have h0:t-n3=0 :=(by omega);have U:(H.map List.length).sum=3*n3 :=(by rw[(hp.map List.length).sum_eq];simp only[M9,V6,Q,b0,b4,b5,h0];omega)
   have V:((List.range 12).map (m5 H)).sum<=24:=by
    have F:∀(L:List Nat),(∀y∈L,m5 H y<=2)->(L.map (m5 H)).sum<=2*L.length:=by
      intro L W;induction L with
      | nil=>simp
      | cons a as ih =>
       simp only[G4,J2,D7];have:=W a A3;have:=ih (fun y I=>W y (A2 _ I));omega
    have:=F (List.range 12) (fun y I=>K.deg_le y (E7.mp I));simpa using this
   omega
  omega
 rw[P] at X;intro x hx;have c2:=K.deg_le x hx;by_contra d0;have O:m5 H x<=1 :=(by omega)
 have Z:((List.range 12).map (m5 H)).sum<=23:=by
  have F:∀(L:List Nat),L.Nodup->(∀y∈L,m5 H y<=2)->x∈L->(L.map (m5 H)).sum<=2*L.length-1:=by
   intro L C r R
   induction L with
   | nil=>cases R
   | cons a as ih =>
    have N:=B5.mp C;simp only[G4,J2,D7];rcases A1.mp R with rfl|a1
    . have a2:(as.map (m5 H)).sum<=2*as.length:=by
       have m:∀y∈as,m5 H y<=2:=fun y I=>r y (A2 _ I);clear C N ih r R
       induction as with
       | nil=>simp
       | cons b bs ihb =>
        simp only[G4,J2,D7];have:=m b A3;have:=ihb (fun y I=>m y (A2 _ I));omega
      omega
    . have ha:=r a A3;have d1:=ih N.2 (fun y I=>r y (A2 _ I)) a1;have c0:1<=as.length:=List.length_pos_of_mem a1;omega
  have h:=F (List.range 12) O1 (fun y I=>K.deg_le y (E7.mp I)) (E7.mpr hx);simp at h;exact h
 omega
lemma dA (H:List (List Nat)) (hV:nI 5 2 H):
  ∃π:nG,∃H',H'.Perm (e5 π H)/\nI 5 2 H'/\bH 5 2 true [2,6,10] H':=by
 have m3:(H.filter i8).length=2:=hV.cnt3
 rcases hW3:H.filter i8 with _|⟨w0,_|⟨w1,_|_⟩⟩ <;> try simp[hW3] at m3
 have s3:[w0,w1].Nodup:=hW3▸hV.nodup.filter _;have n2:w0≠w1:=fun h=>(B5.mp s3).1 (by simp[h]);have F:w0∈H/\i8 w0=true:=C3.mp (by rw[hW3];simp);have L:w1∈H/\i8 w1=true:=C3.mp (by rw[hW3];simp)
 have N:∀w,i8 w=true -> ∃x0 x1 x2,w=[x0,x1,x2]/\x0<4/\4<=x1/\x1<8/\8<=x2/\x2<12:=by
  intro w q
  rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try simp[i8] at q
  exact⟨x0,x1,x2,rfl,by omega,by omega,by omega,by omega,by omega⟩
 rcases N w0 F.2 with⟨x0,x1,x2,rfl,_,_,_,_,_⟩
 let o:=aJ x0 x1 x2;let H1:=e5 o H;have X:nI 5 2 H1:=l5 o hV
 have O:[0,4,8]∈H1 :=
  r4 F.2▸j4 o F.1
 let i3:=a4 o w1;have P:i3∈H1:=j4 o L.1;have j0:[0,4,8]≠i3 :=(by intro y1;rw[<-r4 F.2] at y1;exact n2 (cE o (by simp[c7,F.2]) (by simp[c7,L.2]) y1));have j1:i8 i3=true :=(by rw[w7 o (by simp[c7,L.2]),L.2]);rcases N i3 j1 with⟨z0,z1,z2,K,hz0,hz1,hz1',hz2,hz2'⟩
 have C:∀s<6,∀u∈[0,4,8],∀v∈[z0,z1,z2],u/2=s->v/2≠s:=by
  intro s hs u hu v hv hus hvs;have p0:=cN X rfl (2*s) (by omega);have p1:=cN X rfl (2*s+1) (by omega)
  have t0:X6 H1 s>=6:=by
    have r:∀w∈H1,(if w.any (fun x=>x/2==s) then 1 else 0) =
        (if w.contains (2*s) then 1 else 0)+(if w.contains (2*s+1) then 1 else 0):=by
      intro w q;have y2:=(d8 (X.validW w q)).2.1
      have d1:¬((2*s)∈w/\(2*s+1)∈w):=by
        rintro⟨hm0,hm1⟩;rcases I7 hm0 with⟨i,hi,r1⟩;rcases I7 hm1 with⟨j,hj,r2⟩;have u0:=M7.mp y2;rcases lt_trichotomy i j with hij|rfl|hji
        . have:=u0 i j hi hj hij;rw[r1,r2] at this;omega
        . rw[r1] at r2;omega
        . have:=u0 j i hj hi hji;rw[r1,r2] at this;omega
      by_cases h0:(2*s)∈w <;> by_cases h1:(2*s+1)∈w
      . exact False.elim (d1 ⟨h0,h1⟩)
      . have ha:w.any (fun x=>x/2==s)=true :=
         F1.mpr ⟨2*s,h0,by simp⟩
        simp[ha,h0,h1]
      . have ha:w.any (fun x=>x/2==s)=true :=
         F1.mpr ⟨2*s+1,h1,by simp only[E3];omega⟩
        simp[ha,h0,h1]
      . have ha:w.any (fun x=>x/2==s)=false:=by
         rw[Bool.eq_false_iff];intro ht;rcases F1.mp ht with⟨x,hx,hxs⟩;simp only[E3] at hxs;have:x=2*s\/x=2*s+1 :=(by omega)
         rcases this with rfl|rfl <;> contradiction
        simp[ha,h0,h1]
    have Y:(H1.map (fun w=>if w.any (fun x=>x/2==s) then 1 else 0)).sum=4:=by
      have h1:(H1.map (fun w=>if w.any (fun x=>x/2==s) then 1 else 0)).sum =
         (H1.map (fun w=>if w.contains (2*s) then 1 else 0)).sum +
         (H1.map (fun w=>if w.contains (2*s+1) then 1 else 0)).sum:=by
        have c1:=E8 r;rw[c1];clear c1 r
        generalize H1=L1
        induction L1 with
        | nil=>simp
        | cons w ws ih=>simp only[G4,J2];omega
      have Q:∀y,(H1.map (fun w=>if w.contains y then 1 else 0)).sum=m5 H1 y:=by
        intro y;unfold m5
        generalize H1=L1
        induction L1 with
        | nil=>simp
        | cons w ws ih =>
         simp only[G4,J2,H6]
         cases w.contains y <;> simp only[H8,↓reduceIte,D7] <;> omega
      rw[h1,Q,Q,p0,p1]
    rcases N0 O with c0
    have Z:[z0,z1,z2]∈H1.erase [0,4,8]:=by
      have hm:=c0.mem_iff.mp (K▸P);rcases A1.mp hm with he|s0
      . exact S5 he.symm (K▸j0)
      . exact s0
    rcases N0 Z with e3
    let I:=(H1.erase [0,4,8]).erase [z0,z1,z2]
    have A:H1.Perm ([0,4,8]::[z0,z1,z2]::I):=
      c0.trans (List.Perm.cons _ e3)
    have u1:([0,4,8]:List Nat).any (fun x=>x/2==s)=true :=
      F1.mpr ⟨u,hu,by simp[hus]⟩
    have u2:([z0,z1,z2]:List Nat).any (fun x=>x/2==s)=true :=
      F1.mpr ⟨v,hv,by simp[hvs]⟩
    have a3:(I.map (fun w=>if w.any (fun x=>x/2==s) then 1 else 0)).sum=2 :=(by rw[(A.map _).sum_eq] at Y;simp only[G4,J2,u1,u2,↓reduceIte] at Y;omega)
    have s2:(I.map (fun w=>if w.any (fun x=>x/2==s) then w.length-1 else 0)).sum>=2:=by
      have J:∀w∈I,c7 w=true:=fun w q =>
        X.validW w (A.symm.subset (A2 _ (A2 _ q)))
      have u3:(I.map (fun w=>if w.any (fun x=>x/2==s) then w.length-1 else 0)).sum >=
         (I.map (fun w=>if w.any (fun x=>x/2==s) then 1 else 0)).sum:=by
        clear a3 A e3 c0 Y
        generalize I=R at J ⊢
        induction R with
        | nil=>simp
        | cons w ws ih =>
         simp only[G4,J2];have f2:=(d8 (J w A3)).2.2;have ih':=ih (fun a ha=>J a (A2 _ ha))
         cases w.any (fun x=>x/2==s) <;> simp only[H8,↓reduceIte] <;>
          rcases f2 with hl|hl <;> omega
      omega
    unfold X6;rw[(A.map _).sum_eq];simp only[G4,J2,u1,u2,↓reduceIte,D7,I3];omega
  have y3:=X.sub_eq s hs;omega
 have j2:z0=2\/z0=3 :=(by have:=C 0 (by omega) 0 (by simp) z0 (by simp) (by omega);omega);have j3:z1=6\/z1=7 :=(by have:=C 2 (by omega) 4 (by simp) z1 (by simp) (by omega);omega);have k0:z2=10\/z2=11 :=(by have:=C 4 (by omega) 8 (by simp) z2 (by simp) (by omega);omega)
 have p2:∃π1:nG,a4 π1 [0,4,8]=[0,4,8]/\a4 π1 [z0,z1,z2]=[2,6,10]:=by
  rcases j2 with rfl|rfl <;> rcases j3 with rfl|rfl <;> rcases k0 with rfl|rfl
  . exact⟨bQ,by decide,by decide⟩
  . exact⟨d3 2,by decide,by decide⟩
  . exact⟨d3 1,by decide,by decide⟩
  . exact⟨f8 (d3 2) (d3 1),by decide,by decide⟩
  . exact⟨d3 0,by decide,by decide⟩
  . exact⟨f8 (d3 2) (d3 0),by decide,by decide⟩
  . exact⟨f8 (d3 1) (d3 0),by decide,by decide⟩
  . exact⟨f8 (d3 2) (f8 (d3 1) (d3 0)),by decide,by decide⟩
 rcases p2 with⟨π1,i0,f1⟩
 let H2:=e5 π1 H1;have h4:nI 5 2 H2:=l5 π1 X;have U:[0,4,8]∈H2:=i0▸j4 π1 O;have V:[2,6,10]∈H2:=f1▸j4 π1 (K▸P)
 let e:List Nat->Bool:=fun w=>match w with|x0::_=>x0<2|[]=>false
 have e0:∃π2:nG,[0,4,8]∈e5 π2 H2/\[2,6,10]∈e5 π2 H2/\2<=(((e5 π2 H2).filter g0).filter e).length:=by
  by_cases m2:2<=((H2.filter g0).filter e).length
  . have q0:e5 bQ H2=Y3 H2:=by
      unfold e5;congr 1;conv_rhs=>rw[<-P2 H2]
      apply E8;intro w q;unfold a4
      have hm:w.map (b7 bQ)=w:=by
        conv_rhs=>rw[<-P2 w]
        exact E8 (fun x hx=>eY x (b8 (h4.validW w q) hx))
      rw[hm];exact l9 (o3 w) (n4 w) (aW (h4.validW w q))
    refine⟨bQ,by rw[q0];exact (d7 _).symm.subset U,
          by rw[q0];exact (d7 _).symm.subset V,
          by rw[q0,(((d7 H2).filter g0).filter e).length_eq];exact m2⟩
  . refine⟨X1,?_,?_,?_⟩
    . exact (show a4 X1 [2,6,10]=[0,4,8] by decide)▸j4 X1 V
    . exact (show a4 X1 [0,4,8]=[2,6,10] by decide)▸j4 X1 U
    . unfold e5;rw[(((d7 _).filter g0).filter e).length_eq,K7,K7,J7];have c2:H2.filter (g0 ∘ a4 X1)=H2.filter g0 :=(by apply F6;intro w q;simp only[Function.comp_apply];have hv:=h4.validW w q;rw[q8 hv,q8 (g5 X1 hv)];have hp:=u9 X1 0 1 (by omega) (by omega) hv;exact hp.symm);rw[c2]
      have W:(H2.filter g0).filter (e ∘ a4 X1) =
           (H2.filter g0).filter (fun w=>!e w):=by
        apply F6;intro w q;simp only[Function.comp_apply];have u4:=(C3.mp q).2
        rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[g0] at u4
        have ha:a=0\/a=1\/a=2\/a=3 :=(by omega);have hb:b=4\/b=5\/b=6\/b=7 :=(by omega)
        rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> decide
      rw[W]
      have e1:((H2.filter g0).filter e).length+((H2.filter g0).filter (fun w=>!e w)).length=(H2.filter g0).length:=by
        clear m2 c2 W
        induction (H2.filter g0) with
        | nil=>simp
        | cons w ws ih =>
         simp only[H6,D7]
         cases e w <;> simp <;> omega
      rw[h4.cnt01] at e1;omega
 rcases e0 with⟨π2,i1,i2,s1⟩
 let H3:=e5 π2 H2;have b4:nI 5 2 H3:=l5 π2 h4;have q1:=v9 b4
 have h5:(H3.filter i8).Perm [[0,4,8],[2,6,10]]:=by
  have q2:[0,4,8]∈H3.filter i8:=C3.mpr ⟨i1,by decide⟩;have q3:[2,6,10]∈H3.filter i8:=C3.mpr ⟨i2,by decide⟩;rcases N0 q2 with c0
  have Z:[2,6,10]∈(H3.filter i8).erase [0,4,8]:=by
    have hm:=c0.mem_iff.mp q3;rcases A1.mp hm with he|s0
    . exact S5 he (by decide)
    . exact s0
  rcases N0 Z with e3
  have f2:(((H3.filter i8).erase [0,4,8]).erase [2,6,10]).length=0 :=(by have v1:=(c0.trans (List.Perm.cons _ e3)).length_eq;rw[b4.cnt3] at v1;simp only[D7] at v1;omega);have v2:((H3.filter i8).erase [0,4,8]).erase [2,6,10]=[]:=V4 f2;rw[v2] at e3;exact c0.trans (List.Perm.cons _ e3)
 let b5:=Y3 (H3.filter g0);let q4:=Y3 (H3.filter j7);let q5:=Y3 (H3.filter j8);let H':=[0,4,8]::[2,6,10]::([]++b5++q4++q5)
 have E:H'.Perm H3:=by
  refine ?_;have k1:=((h5.append (d7 (H3.filter g0)).symm).append (d7 (H3.filter j7)).symm).append (d7 (H3.filter j8)).symm;have v3:=q1.trans k1
  simpa [H',I9,K6,F7] using v3.symm
 have w3:nI 5 2 H':=b4.perm E.symm
 have k2:W9 (i6 0 [2,6,10]) ([]++b5++q4++q5):=by
  rw[aK]
  . have z3:h8 (i6 0 [2,6,10]) 0=true :=(by decide);have hb1:h8 (i6 0 [2,6,10]) 1=true :=(by decide);have hb2:h8 (i6 0 [2,6,10]) 2=true :=(by decide);rw[z3,hb1,hb2];exact⟨w8 0 _,w8 1 _,w8 2 _⟩
  . intro w q x hx;exact b8 (w3.validW w (A2 _ (A2 _ q))) hx
 have h6:∀i<2,∀w,b5[i]? = some w -> ∀x,w[0]? = some x->x<2:=by
  have e2:b5.length=3 :=(by rw[(d7 _).length_eq,b4.cnt01]);have m:2<=(b5.filter e).length :=(by rw[((d7 _).filter e).length_eq];exact s1)
  rcases hb:b5 with _|⟨w0,_|⟨w1,_|⟨w2,_|_⟩⟩⟩ <;> try simp[hb] at e2
  have x3:[w0,w1,w2].Pairwise (fun a b=>k6 a b=true):=hb▸o1 _
  have q6:∀w∈[w0,w1,w2],g0 w=true:=fun w q =>
    (C3.mp ((d7 _).subset (hb▸q))).2
  have q7:∀w,g0 w=true -> ∃a b,w=[a,b]:=fun w q=>by
    rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp[g0] at q;exact⟨a,b,rfl⟩
  rcases q7 w0 (q6 w0 (by simp)) with⟨a0,b0,rfl⟩
  rcases q7 w1 (q6 w1 (by simp)) with⟨a1,b1,rfl⟩
  rcases q7 w2 (q6 w2 (by simp)) with⟨a2,b2,rfl⟩
  have hle01:a0<=a1:=by
    have h:=(D1.mp x3).1 [a1,b1] A3
    unfold k6 at h;split_ifs at h <;> omega
  have hle12:a1<=a2:=by
    have h:=(D1.mp (D1.mp x3).2).1 [a2,b2] A3
    unfold k6 at h;split_ifs at h <;> omega
  rw[hb] at m;simp only[H6,List.filter_nil,e] at m
  have y0:a1<2:=by
    by_contra hge;have h0:¬(a1<2):=hge;have h1:¬(a2<2):=(by omega);simp[h0,h1] at m
    split_ifs at m <;> simp at m
  intro i hi w d0 x m1;have hi':i=0\/i=1 :=(by omega);rcases hi' with rfl|rfl
  . simp at d0;subst d0;simp at m1;subst m1;omega
  . simp at d0;subst d0;simp at m1;subst m1;omega
 have k3:H3=e5 (f8 π2 (f8 π1 o)) H:=by
  dsimp only[H3,H2,H1];rw[W3 π2 π1 (e5 o H) (fun w q x hx=>b8 (X.validW w q) hx),W3 (f8 π2 π1) o H (fun w q x hx=>b8 (hV.validW w q) hx)];unfold e5;apply w6
  have hm:H.map (a4 (f8 (f8 π2 π1) o)) =
          H.map (a4 (f8 π2 (f8 π1 o))):=by
    apply E8;intro w q;have h7:=(d8 (hV.validW w q)).1;rw[<-i7 (f8 π2 π1) o w h7,<- i7 π2 π1 _ (d8 (g5 o (hV.validW w q))).1,i7 π1 o w h7,i7 π2 (f8 π1 o) w h7]
  rw[hm]
 rw[k3] at E
 exact⟨f8 π2 (f8 π1 o),H',E,w3,[],b5,q4,q5,rfl,
       rfl,by simp,List.Pairwise.nil,
       by rw[(d7 _).length_eq,b4.cnt01],fun w q=>(C3.mp ((d7 _).subset q)).2,o1 _,
       by rw[(d7 _).length_eq,b4.cnt02],fun w q=>(C3.mp ((d7 _).subset q)).2,o1 _,
       by rw[(d7 _).length_eq,b4.cnt12],fun w q=>(C3.mp ((d7 _).subset q)).2,o1 _,
       k2,fun _=>h6⟩
end N4
namespace N5
open N4
def bY {m:Type*} (e:Nat) (f:Nat->m->m) (o:m):m :=
 f (e+3) (f (e+2) (f (e+1) (f e o)))
def gN {m:Type*} (e:Nat) (f:Nat->m->m) (o:m):m :=
 f (e+1) (f e o)
def r5 (deg x:Nat):Nat:=(deg>>>(2*x))&&&3
def v5 (sw s:Nat):Nat:=(sw>>>(4*s))&&&15
def r9 (so s y:Nat):Bool:=((so>>>(12*s+y))&&&1)==1
def m9 (adj x y:Nat):Bool:=(((adj>>>(12*x))&&&(adj>>>(12*y)))&&&4095) !=0
def aS (t deg sw s:Nat):Bool :=
 v5 sw s+2*((2-r5 deg (2*s))+(2-r5 deg (2*s+1)))>=t
def fL (t deg sw:Nat):Bool :=
 aS t deg sw 0&&aS t deg sw 1&&aS t deg sw 2 &&
 aS t deg sw 3&&aS t deg sw 4&&aS t deg sw 5
def gA (t sw:Nat):Bool :=
 v5 sw 0==t&&v5 sw 1==t&&v5 sw 2==t &&
 v5 sw 3==t&&v5 sw 4==t&&v5 sw 5==t
def l6 (uo x:Nat):Nat :=
 if x%4==2 then uo|||(1<<<(x/4)) else uo
def u6 (uo x:Nat):Bool :=
 !(x%4==3)||(((uo>>>(x/4))&&&1)==1)
def eT (t:Nat) (m:List Nat) (H:List (List Nat)):Bool :=
 let e (br:Nat):Bool :=
  let o:=c3 H br
  o+ca H br==t&&o+cb H br==t&&m.contains o
 e 0&&e 1&&e 2
def bD (t:Nat) (m:List Nat) (o:Bool):
  List Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat->Nat ->
  List (List Nat)->List (List (List Nat))->List (List (List Nat))
 | [],_,_,_,_,_,sw,_,_,_,cur,acc =>
  if gA t sw then
   let H:=cur.reverse
   if !o||eT t m H then H::acc else acc
  else acc
 | ty::rest,prevTy,p0,p1,p2,deg,sw,so,adj,uo,cur,acc =>
  if !fL t deg sw then acc
  else
   let e:=if ty==4 then 0 else ty
   let Q:=if ty==3 then 2 else 1
   let R:=if ty==2 then 1 else 0
   let b1:=if ty==3||ty==0||ty==4 then 1 else 2
   let q (x0:Nat) (acc0:List (List (List Nat))):List (List (List Nat)):=
    if (prevTy==e&&x0<p0)||r5 deg x0>=2||!u6 uo x0 then acc0
    else
     let F:=x0/2
     if v5 sw F+Q>t then acc0
     else
      let O:=l6 uo x0
      let C (x1:Nat) (acc1:List (List (List Nat))):List (List (List Nat)):=
       if (prevTy==e&&x0==p0&&x1<p1)||r5 deg x1>=2||!u6 O x1 then acc1
       else
        let I:=x1/2
        if v5 sw I+Q>t||r9 so F x1||r9 so I x0||m9 adj x0 x1 then acc1
        else
         let J:=l6 O x1
         if ty !=3 then
          let r:=deg+(1<<<(2*x0))+(1<<<(2*x1));let K:=sw+(1<<<(4*F))+(1<<<(4*I));let L:=so|||(1<<<(12*F+x1))|||(1<<<(12*I+x0));let A:=adj|||(1<<<(12*x0+x1))|||(1<<<(12*x1+x0))
          bD t m o rest e x0 x1 0 r K L A J ([x0,x1]::cur) acc1
         else
          let E (x2:Nat) (acc2:List (List (List Nat))):List (List (List Nat)):=
           if (prevTy==e&&x0==p0&&x1==p1&&x2<p2)||r5 deg x2>=2||!u6 J x2 then acc2
           else
            let N:=x2/2
            if v5 sw N+2>t||r9 so F x2||r9 so I x2||r9 so N x0||r9 so N x1||m9 adj x0 x2||m9 adj x1 x2 then acc2
            else
             let P:=l6 J x2;let r:=deg+(1<<<(2*x0))+(1<<<(2*x1))+(1<<<(2*x2));let K:=sw+(2<<<(4*F))+(2<<<(4*I))+(2<<<(4*N))
             let L:=so|||(1<<<(12*F+x1))|||(1<<<(12*F+x2))
              ||| (1<<<(12*I+x0))|||(1<<<(12*I+x2))
              ||| (1<<<(12*N+x0))|||(1<<<(12*N+x1))
             let A:=adj|||(1<<<(12*x0+x1))|||(1<<<(12*x0+x2))
               ||| (1<<<(12*x1+x0))|||(1<<<(12*x1+x2))
               ||| (1<<<(12*x2+x0))|||(1<<<(12*x2+x1))
             bD t m o rest e x0 x1 x2 r K L A P ([x0,x1,x2]::cur) acc2
          bY 8 E acc1
      bY (4*b1) C acc0
   if ty==4 then gN 0 q acc else bY (4*R) q acc
def gO (r:List Nat):(Nat × Nat × Nat × Nat × Nat):=
 let e (st:Nat × Nat × Nat × Nat × Nat) (a b c:Nat):=
  let (deg,sw,so,adj,uo):=st;let o:=a/2;let sb:=b/2;let q:=c/2
  (deg+(1<<<(2*a))+(1<<<(2*b))+(1<<<(2*c)),sw+(2<<<(4*o))+(2<<<(4*sb))+(2<<<(4*q)),so|||(1<<<(12*o+b))|||(1<<<(12*o+c))|||(1<<<(12*sb+a))|||(1<<<(12*sb+c))|||(1<<<(12*q+a))|||(1<<<(12*q+b)),
   adj|||(1<<<(12*a+b))|||(1<<<(12*a+c))
    ||| (1<<<(12*b+a))|||(1<<<(12*b+c))
    ||| (1<<<(12*c+a))|||(1<<<(12*c+b)),
   l6 (l6 (l6 uo a) b) c)
 let m:=e (0,0,0,0,0) 0 4 8
 match r with
 | [a,b,c]=>e m a b c
 | _=>m
def n5 (t n3:Nat) (q:Bool) (e:List Nat) (m:Bool) (r:List Nat):
  List (List (List Nat)):=
 let (deg,sw,so,adj,uo):=gO r;let o:=List.replicate (n3-2) 3++(if q then [4,4]++List.replicate (t-n3-2) 0 else List.replicate (t-n3) 0)++List.replicate (t-n3) 1++List.replicate (t-n3) 2
 bD t e m o 99 0 0 0 deg sw so adj uo [r,[0,4,8]] []
def t5 (canon:List (List (List Nat))):List (List (List Nat))->List Nat->Bool
 | [],[]=>true
 | H::Hs,c::cs=>canon.contains (e5 (fR c) H)&&t5 canon Hs cs
 | _,_=>false
lemma bS {r:Type*} {P:r->Prop} (m x:Nat) (f:Nat->r->r) (A:r)
  (e:∀y a,P a->P (f y a))
  (C:m<=x/\x< m+4)
  (o:∀a,P (f x a)):P (bY m f A):=by
 unfold bY;have q:x=m\/x=m+1\/x=m+2\/x=m+3 :=(by omega);rcases q with rfl|rfl|rfl|rfl
 . exact e _ _ (e _ _ (e _ _ (o _)))
 . exact e _ _ (e _ _ (o _))
 . exact e _ _ (o _)
 . exact o _
lemma gU {r:Type*} {P:r->Prop} (e x:Nat) (f:Nat->r->r) (A:r)
  (q:∀y a,P a->P (f y a))
  (C:e<=x/\x<e+2)
  (o:∀a,P (f x a)):P (gN e f A):=by
 unfold gN;have m:x=e\/x=e+1 :=(by omega);rcases m with rfl|rfl
 . exact q _ _ (o _)
 . exact o _
lemma aM {r:Type*} {P:r->Prop} (m:Nat) (f:Nat->r->r) (o:r)
  (e:∀y a,P a->P (f y a)) (q:P o):P (bY m f o):=by
 unfold bY;exact e _ _ (e _ _ (e _ _ (e _ _ q)))
lemma gV {r:Type*} {P:r->Prop} (m:Nat) (f:Nat->r->r) (o:r)
  (e:∀y a,P a->P (f y a)) (q:P o):P (gN m f o):=by
 unfold gN;exact e _ _ (e _ _ q)
lemma k7 {e:Type*} {X:e} {p:Prop} [Decidable p] {a b:List e}
  (m:X∈a) (o:X∈b):X∈(if p then a else b):=by
 by_cases h:p <;> simp[h,m,o]
lemma v6 (t:Nat) (e:List Nat) (m:Bool):
  ∀(J:List Nat) (o N O Q deg sw so adj uo:Nat)
   (cur:List (List Nat)) (C:List (List (List Nat))) (X:List (List Nat)),
   X∈C->X∈bD t e m J o N O Q deg sw so adj uo cur C
 | [],_,_,_,_,_,sw,_,_,_,cur,C,X,hX=>by unfold bD;exact k7 (k7 (A2 _ hX) hX) hX
 | ty::rest,o,N,O,Q,deg,sw,so,adj,uo,cur,C,X,hX=>by
  unfold bD;apply k7 hX;dsimp only
  have A:∀x0 acc0,X∈acc0->X ∈
    (if (o==(if ty==4 then 0 else ty)&&x0<N)||r5 deg x0>=2||!u6 uo x0 then acc0
    else
     let E:=x0/2
     if v5 sw E+(if ty==3 then 2 else 1)>t then acc0
     else
      let L:=l6 uo x0
      bY (4*(if ty==3||ty==0||ty==4 then 1 else 2)) (fun x1 q =>
       if (o==(if ty==4 then 0 else ty)&&x0==N&&x1<O)||r5 deg x1>=2||!u6 L x1 then q
       else
        let F:=x1/2
        if v5 sw F+(if ty==3 then 2 else 1)>t||r9 so E x1||r9 so F x0||m9 adj x0 x1 then q
        else
         let I:=l6 L x1
         if ty !=3 then
          bD t e m rest (if ty==4 then 0 else ty) x0 x1 0
           (deg+(1<<<(2*x0))+(1<<<(2*x1)))
           (sw+(1<<<(4*E))+(1<<<(4*F)))
           (so|||(1<<<(12*E+x1))|||(1<<<(12*F+x0)))
           (adj|||(1<<<(12*x0+x1))|||(1<<<(12*x1+x0)))
           I ([x0,x1]::cur) q
         else
          bY 8 (fun x2 r =>
           if (o==(if ty==4 then 0 else ty)&&x0==N&&x1==O&&x2<Q)||r5 deg x2>=2||!u6 I x2 then r
           else
            let K:=x2/2
            if v5 sw K+2>t||r9 so E x2||r9 so F x2||r9 so K x0||r9 so K x1||m9 adj x0 x2||m9 adj x1 x2 then r
            else
             bD t e m rest (if ty==4 then 0 else ty) x0 x1 x2
              (deg+(1<<<(2*x0))+(1<<<(2*x1))+(1<<<(2*x2)))
              (sw+(2<<<(4*E))+(2<<<(4*F))+(2<<<(4*K)))
              (so|||(1<<<(12*E+x1))|||(1<<<(12*E+x2))|||(1<<<(12*F+x0))|||(1<<<(12*F+x2))|||(1<<<(12*K+x0))|||(1<<<(12*K+x1)))
              (adj|||(1<<<(12*x0+x1))|||(1<<<(12*x0+x2))|||(1<<<(12*x1+x0))|||(1<<<(12*x1+x2))|||(1<<<(12*x2+x0))|||(1<<<(12*x2+x1)))
              (l6 I x2) ([x0,x1,x2]::cur) r) q) acc0):=by
   intro x0 acc0 P;apply k7 P
   try dsimp only
   apply k7 P
   try dsimp only
   apply aM _ _ acc0 _ P;intro x1 q h1;apply k7 h1
   try dsimp only
   apply k7 h1
   try dsimp only
   apply k7 (v6 t e m rest _ _ _ _ _ _ _ _ _ _ q X h1);apply aM _ _ q _ h1;intro x2 r h2;apply k7 h2
   try dsimp only
   apply k7 h2;exact v6 t e m rest _ _ _ _ _ _ _ _ _ _ r X h2
  exact k7 (gV _ _ C A hX) (aM _ _ C A hX)
lemma gP (B k n a x d:Nat) (U:B=2 ^ k)
  (E:(n/B ^ a)%B+d<B):
  ((n+d*B ^ a)/B ^ x)%B=(n/B ^ x)%B+if x=a then d else 0:=by
 have e:0<B :=(by rw[U];positivity);have F:0<B ^ a:=Nat.pow_pos e;have K:0<B ^ x:=Nat.pow_pos e;rcases lt_trichotomy x a with Q|rfl|R
 . have L:a=x+(a-x):=(by omega);have A:B ^ a=B ^ x*B ^ (a-x):=(by rw[<-Nat.pow_add,<- L]);have h1:B ∣ B ^ (a-x):=dvd_pow_self B (by omega);obtain⟨m,P⟩:=h1;have I:(n+d*B ^ a)/B ^ x=n/B ^ x+d*(B*m):=(by rw[A,P,show d*(B ^ x*(B*m))=(d*(B*m))*B ^ x by ring,S8 _ _ K]);rw[I,G1 (by omega),U6];rw[show n/B ^ x+d*(B*m)=n/B ^ x+B*(d*m) by ring,Nat.add_mul_mod_self_left]
 . rw[K3 rfl,S8 _ _ F];have O:=Nat.div_add_mod (n/B ^ x) B;set q:=n/B ^ x/B;set r:=n/B ^ x%B;have h1:n/B ^ x+d=B*q+(r+d):=(by omega);rw[h1,Nat.mul_add_mod,Nat.mod_eq_of_lt E]
 . have N:x=a+(x-a):=(by omega);have A:B ^ x=B ^ a*B ^ (x-a):=(by rw[<-Nat.pow_add,<- N]);have J:x-a=1+(x-a-1):=(by omega);have o:(n+d*B ^ a)/B ^ a/B=n/B ^ a/B :=(by rw[S8 _ _ F];have O:=Nat.div_add_mod (n/B ^ a) B;set q:=n/B ^ a/B;set r:=n/B ^ a%B;have h1:n/B ^ a+d=(r+d)+B*q :=(by omega);rw[h1,Nat.add_mul_div_left _ _ e,Nat.div_eq_of_lt E,Nat.zero_add]);have C:(n+d*B ^ a)/B ^ x=n/B ^ x :=(by rw[A,<- Q5,<- Q5,J,Nat.pow_add,Nat.pow_one,<- Q5,<- Q5,o]);rw[C,G1 (by omega),U6]
lemma cO (deg x:Nat):r5 deg x=(deg/4 ^ x)%4:=by unfold r5;rw[M6,show 3=2 ^ 2-1 by decide,V1];rw[show 2 ^ (2*x)=4 ^ x by rw[V3]]
lemma cV (sw s:Nat):v5 sw s=(sw/16 ^ s)%16:=by unfold v5;rw[M6,show 15=2 ^ 4-1 by decide,V1];rw[show 2 ^ (4*s)=16 ^ s by rw[V3]]
lemma X2 (deg a x:Nat) (e:r5 deg a<2):
  r5 (deg+(1<<<(2*a))) x=r5 deg x+if x=a then 1 else 0:=by
 rw[cO] at e ⊢;rw[cO,M2,show 2 ^ (2*a)=4 ^ a by rw[V3]];exact gP 4 2 deg a x 1 (by decide) (by omega)
lemma Z6 (sw s x e:Nat) (m:v5 sw s+e<16):
  v5 (sw+(e<<<(4*s))) x=v5 sw x+if x=s then e else 0:=by
 rw[cV] at m ⊢;rw[cV,M2,show 2 ^ (4*s)=16 ^ s by rw[V3]];exact gP 16 4 sw s x e (by decide) m
lemma cP (so s y:Nat):r9 so s y=so.testBit (12*s+y):=by
 unfold r9;rw[Q4,M6,U0];have e:(so/2 ^ (12*s+y))%2=0\/(so/2 ^ (12*s+y))%2=1 :=(by omega)
 rcases e with h|h <;> simp[h]
lemma p4 (so a b s y:Nat) (e:b<12) (m:y<12):
  r9 (so|||(1<<<(12*a+b))) s y=(r9 so s y||(s==a&&y==b)):=by
 rw[cP,cP,R0,M2,R5,N9]
 congr 1
 apply H9.mpr;simp only[B6,C6,E3];constructor
 . intro h;exact⟨by omega,by omega⟩
 . rintro⟨rfl,rfl⟩;rfl
lemma m8 (adj a b x y:Nat) (e:b<12) (m:y<12):
  (adj|||(1<<<(12*a+b))).testBit (12*x+y) =
   (adj.testBit (12*x+y)||(x==a&&y==b)):=by
 rw[R0,M2,R5,N9]
 congr 1
 apply H9.mpr;simp only[B6,C6,E3];constructor
 . intro h;exact⟨by omega,by omega⟩
 . rintro⟨rfl,rfl⟩;rfl
lemma eC (adj x y:Nat):
   m9 adj x y=true ↔
     ∃c<12,adj.testBit (12*x+c)=true/\adj.testBit (12*y+c)=true:=by
 unfold m9;simp only[P1,ne_eq];constructor
 . intro r;by_contra q;apply r;apply Nat.eq_of_testBit_eq;intro c;simp only[Nat.zero_testBit,Nat.testBit_and,Nat.testBit_shiftRight];by_cases C:c<12
   . have e:(4095:Nat).testBit c=true:=by
       have m:c=0\/c=1\/c=2\/c=3\/c=4\/c=5 \/
         c=6\/c=7\/c=8\/c=9\/c=10\/c=11:=by omega
       rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
     cases hx:adj.testBit (12*x+c)
     . simp
     . cases hy:adj.testBit (12*y+c)
       . simp
       . exact (q ⟨c,C,hx,hy⟩).elim
   . have e:(4095:Nat).testBit c=false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:4095<2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)))
     simp[e]
 . rintro⟨c,C,hx,hy⟩ A;have o:=A7 (fun n=>n.testBit c) A;simp only[Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,hx,hy,P8] at o
   have e:(4095:Nat).testBit c=true:=by
     have m:c=0\/c=1\/c=2\/c=3\/c=4\/c=5 \/
        c=6\/c=7\/c=8\/c=9\/c=10\/c=11:=by omega
     rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
   rw[e] at o;exact Bool.noConfusion o
lemma gZ (uo x:Nat):
  u6 uo x=true↔(x%4=3->h8 uo (x/4)=true):=by
 unfold u6;rw[m7]
 have e:(((uo>>>(x/4))&&&1)==1)=uo.testBit (x/4):=by
  rw[Q4,M6,U0];have o:(uo/2 ^ (x/4))%2=0\/(uo/2 ^ (x/4))%2=1 :=(by omega)
  rcases o with h|h <;> simp[h]
 rw[e];by_cases h3:x%4=3
 . simp[h3]
 . have m:(x%4==3)=false:=beq_false_of_ne h3;simp[h3,m]
structure nL (cur:List (List Nat)) (deg sw so adj uo:Nat):Prop where
 hdeg:∀x<12,r5 deg x=m5 cur x
 hsw:∀s<6,v5 sw s=X6 cur s
 hso:∀s<6,∀y<12,r9 so s y=true↔∃w∈cur,∃x∈w,x/2=s/\y∈w/\x≠y
 hadj:∀x<12,∀y<12,adj.testBit (12*x+y)=true↔∃w∈cur,x∈w/\y∈w/\x≠y
 huo:∀b<3,h8 uo b=h8 (cur.reverse.foldl i6 0) b
lemma eK (A B:List (List Nat)) (x:Nat):
  m5 (A++B) x=m5 A x+m5 B x:=by
 simp[m5,List.filter_append]
lemma dX (A:List (List Nat)) (x:Nat):
  m5 A.reverse x=m5 A x:=by
 unfold m5;exact (A.reverse_perm.filter _).length_eq
lemma eL (A B:List (List Nat)) (s:Nat):
  X6 (A++B) s=X6 A s+X6 B s:=by
 simp[X6,M9,V6]
lemma cH (A:List (List Nat)) (s:Nat):
  X6 A.reverse s=X6 A s:=by
 unfold X6;exact (A.reverse_perm.map _).sum_eq
lemma eU (L:List (List Nat)) (E:∀w∈L,c7 w=true) (s:Nat):
  X6 L s<=2*(m5 L (2*s)+m5 L (2*s+1)):=by
 induction L with
 | nil=>simp[X6,m5]
 | cons w ws ih =>
  have F:=E w A3;have o:=ih (fun u I=>E u (A2 _ I));simp only[X6,m5,G4,J2,H6] at o ⊢
  have C:w.length-1<=2:=by
    rcases (d8 F).2.2 with h|h <;> omega
  by_cases e:w.any (fun x=>x/2==s)=true
  . rw[K3 e];obtain⟨x,m,A⟩:=F1.mp e;rw[E3] at A;have q:x=2*s\/x=2*s+1 :=(by omega);rcases q with rfl|rfl
    . have r:w.contains (2*s)=true:=D9.mpr m;simp only[r,↓reduceIte,D7]
      split_ifs <;> (try simp only[D7]) <;> omega
    . have r:w.contains (2*s+1)=true:=D9.mpr m;simp only[r,↓reduceIte,D7]
      split_ifs <;> (try simp only[D7]) <;> omega
  . simp only[Bool.not_eq_true] at e;rw[e];simp only[H8,↓reduceIte,Nat.zero_add]
    split_ifs <;> (try simp only[D7]) <;> omega
lemma eV {cur:List (List Nat)} {deg sw so adj uo x0 x1 t:Nat}
   (R:nL cur deg sw so adj uo)
   (U:x0<12) (V:x1<12) (a0:x0/4<x1/4)
   (W:r5 deg x0<2) (a1:r5 deg x1<2)
   (a2:v5 sw (x0/2)+1<=t) (a3:v5 sw (x1/2)+1<=t) (ht:t<=7):
   nL ([x0,x1]::cur)
     (deg+(1<<<(2*x0))+(1<<<(2*x1)))
     (sw+(1<<<(4*(x0/2)))+(1<<<(4*(x1/2))))
     (so|||(1<<<(12*(x0/2)+x1))|||(1<<<(12*(x1/2)+x0)))
     (adj|||(1<<<(12*x0+x1))|||(1<<<(12*x1+x0)))
     (l6 (l6 uo x0) x1):=by
 have A:x0≠x1 :=(by omega);have E:x0/2≠x1/2 :=(by omega);refine⟨?_,?_,?_,?_,?_⟩
 . intro x Y;have P:r5 (deg+(1<<<(2*x0))) x1<2 :=(by rw[X2 deg x0 x1 W,G1 A.symm];omega);rw[X2 _ x1 x P,X2 deg x0 x W,R.hdeg x Y];unfold m5;simp only[H6,G6,A1,A6,D8];by_cases F:x=x0
   . subst F;simp[A]
   . by_cases h1:x=x1
     . subst h1;simp[F]
     . have X:(x=x0\/x=x1)↔False :=(by tauto);simp[F,h1,X]
 . intro s Z;have Q:v5 (sw+(1<<<(4*(x0/2)))) (x1/2)+1<16 :=(by rw[Z6 sw (x0/2) (x1/2) 1 (by omega),G1 E.symm];omega);rw[Z6 _ (x1/2) s 1 Q,Z6 sw (x0/2) s 1 (by omega),R.hsw s Z];unfold X6;simp only[G4,J2,D7,I3];by_cases F:s=x0/2
   . subst F;simp[E];omega
   . by_cases h1:s=x1/2
     . subst h1;simp[F];omega
     . have ha:([x0,x1].any (fun z=>z/2==s))=false:=by
        simp[beq_false_of_ne (Ne.symm F),beq_false_of_ne (Ne.symm h1)]
       simp[F,h1,ha]
 . intro s Z y I;rw[p4 _ (x1/2) x0 s y U I,p4 _ (x0/2) x1 s y V I];simp only[G2,C6,E3,R.hso s Z y I,A1];constructor
   . rintro ((h|⟨o,e⟩)|⟨o,e⟩)
     . rcases h with⟨w,J,r⟩;exact⟨w,B7 J,r⟩
     . exact⟨[x0,x1],B8 rfl,x0,by simp,o.symm,by simp[e],by rw[e];exact A⟩
     . exact⟨[x0,x1],B8 rfl,x1,by simp,o.symm,by simp[e],by rw[e];exact A.symm⟩
   . rintro⟨w,rfl|J,u,hu,K,q,L⟩
     . simp only[A1,A6,D8] at hu q
       rcases hu with rfl|rfl <;> rcases q with rfl|rfl
       . exact (L rfl).elim
       . exact B8 (B7 ⟨K.symm,rfl⟩)
       . exact B7 ⟨K.symm,rfl⟩
       . exact (L rfl).elim
     . exact B8 (B8 ⟨w,J,u,hu,K,q,L⟩)
 . intro x Y y I;rw[m8 _ x1 x0 x y U I,m8 _ x0 x1 x y V I];simp only[G2,C6,E3,R.hadj x Y y I,A1];constructor
   . rintro ((h|⟨m,e⟩)|⟨m,e⟩)
     . rcases h with⟨w,J,r⟩;exact⟨w,B7 J,r⟩
     . exact⟨[x0,x1],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact A⟩
     . exact⟨[x0,x1],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact A.symm⟩
   . rintro⟨w,rfl|J,N,q,O⟩
     . simp only[A1,A6,D8] at N q
       rcases N with rfl|rfl <;> rcases q with rfl|rfl
       . exact (O rfl).elim
       . exact B8 (B7 ⟨rfl,rfl⟩)
       . exact B7 ⟨rfl,rfl⟩
       . exact (O rfl).elim
     . exact B8 (B8 ⟨w,J,N,q,O⟩)
 . intro b hb;rw[O8,R6,O4,T4];rw[X0,<- R.huo b hb]
   have C:∀u a,h8 (l6 u a) b=(h8 u b||(a%4==2&&a/4==b)):=by
     intro u a;unfold l6;by_cases h2:a%4=2
     . simp only[h2,beq_self_eq_true,↓reduceIte,P8];rw[m7,m7,R0,M2,R5,N9];rfl
     . simp[beq_false_of_ne h2]
   rw[C,C];simp only[M1,R3,O6,S3]
lemma aN {cur:List (List Nat)} {deg sw so adj uo x0 x1 x2 t:Nat}
   (hS:nL cur deg sw so adj uo)
   (a0:x0<4) (a1:4<=x1/\x1<8) (a2:8<=x2/\x2<12)
   (X:r5 deg x0<2) (a3:r5 deg x1<2) (b0:r5 deg x2<2)
   (b4:v5 sw (x0/2)+2<=t) (b5:v5 sw (x1/2)+2<=t) (c0:v5 sw (x2/2)+2<=t)
   (ht:t<=7):
   nL ([x0,x1,x2]::cur)
     (deg+(1<<<(2*x0))+(1<<<(2*x1))+(1<<<(2*x2)))
     (sw+(2<<<(4*(x0/2)))+(2<<<(4*(x1/2)))+(2<<<(4*(x2/2))))
     (so|||(1<<<(12*(x0/2)+x1))|||(1<<<(12*(x0/2)+x2))|||(1<<<(12*(x1/2)+x0))|||(1<<<(12*(x1/2)+x2))|||(1<<<(12*(x2/2)+x0))|||(1<<<(12*(x2/2)+x1)))
     (adj|||(1<<<(12*x0+x1))|||(1<<<(12*x0+x2))|||(1<<<(12*x1+x0))|||(1<<<(12*x1+x2))|||(1<<<(12*x2+x0))|||(1<<<(12*x2+x1)))
     (l6 (l6 (l6 uo x0) x1) x2):=by
 have F:x0≠x1 :=(by omega);have I:x0≠x2 :=(by omega);have J:x1≠x2 :=(by omega);have O:x0/2≠x1/2 :=(by omega);have P:x0/2≠x2/2 :=(by omega);have Q:x1/2≠x2/2 :=(by omega);refine⟨?_,?_,?_,?_,?_⟩
 . intro x hx;have R:r5 (deg+(1<<<(2*x0))) x1<2 :=(by rw[X2 deg x0 x1 X,G1 F.symm];omega);have Y:r5 (deg+(1<<<(2*x0))+(1<<<(2*x1))) x2<2 :=(by rw[X2 _ x1 x2 R,X2 deg x0 x2 X,G1 I.symm,G1 J.symm];omega);rw[X2 _ x2 x Y,X2 _ x1 x R,X2 deg x0 x X,hS.hdeg x hx];unfold m5;simp only[H6,G6,A1,A6,D8];by_cases K:x=x0
   . subst K;simp[F,I]
   . by_cases h1:x=x1
     . subst h1;simp[K,J]
     . by_cases h2:x=x2
       . subst h2;simp[K,h1]
       . have hf:(x=x0\/x=x1\/x=x2)↔False :=(by tauto);simp[K,h1,h2,hf]
 . intro s hs;have U:v5 (sw+(2<<<(4*(x0/2)))) (x1/2)+2<16 :=(by rw[Z6 sw (x0/2) (x1/2) 2 (by omega),G1 O.symm];omega);have Z:v5 (sw+(2<<<(4*(x0/2)))+(2<<<(4*(x1/2)))) (x2/2)+2<16 :=(by rw[Z6 _ (x1/2) (x2/2) 2 U,Z6 sw (x0/2) (x2/2) 2 (by omega),G1 P.symm,G1 Q.symm];omega);rw[Z6 _ (x2/2) s 2 Z,Z6 _ (x1/2) s 2 U,Z6 sw (x0/2) s 2 (by omega),hS.hsw s hs];unfold X6;simp only[G4,J2,D7,I3];by_cases K:s=x0/2
   . subst K;simp[O,P];omega
   . by_cases h1:s=x1/2
     . subst h1;simp[K,Q];omega
     . by_cases h2:s=x2/2
       . subst h2;simp[K,h1];omega
       . have ha:([x0,x1,x2].any (fun z=>z/2==s))=false:=by
          simp[beq_false_of_ne (Ne.symm K),beq_false_of_ne (Ne.symm h1),beq_false_of_ne (Ne.symm h2)]
         simp[K,h1,h2,ha]
 . intro s hs y r;rw[p4 _ (x2/2) x1 s y (by omega) r,p4 _ (x2/2) x0 s y (by omega) r,p4 _ (x1/2) x2 s y (by omega) r,p4 _ (x1/2) x0 s y (by omega) r,p4 _ (x0/2) x2 s y (by omega) r,p4 _ (x0/2) x1 s y (by omega) r];simp only[G2,C6,E3,hS.hso s hs y r,A1];constructor
   . rintro ((((((h|⟨o,e⟩)|⟨o,e⟩)|⟨o,e⟩)|⟨o,e⟩)|⟨o,e⟩)|⟨o,e⟩)
     . rcases h with⟨w,V,E⟩;exact⟨w,B7 V,E⟩
     . exact⟨[x0,x1,x2],B8 rfl,x0,by simp,o.symm,by simp[e],by rw[e];exact F⟩
     . exact⟨[x0,x1,x2],B8 rfl,x0,by simp,o.symm,by simp[e],by rw[e];exact I⟩
     . exact⟨[x0,x1,x2],B8 rfl,x1,by simp,o.symm,by simp[e],by rw[e];exact F.symm⟩
     . exact⟨[x0,x1,x2],B8 rfl,x1,by simp,o.symm,by simp[e],by rw[e];exact J⟩
     . exact⟨[x0,x1,x2],B8 rfl,x2,by simp,o.symm,by simp[e],by rw[e];exact I.symm⟩
     . exact⟨[x0,x1,x2],B8 rfl,x2,by simp,o.symm,by simp[e],by rw[e];exact J.symm⟩
   . rintro⟨w,rfl|V,u,hu,A,C,L⟩
     . simp only[A1,A6,D8] at hu C
       rcases hu with rfl|rfl|rfl <;> rcases C with rfl|rfl|rfl
       . exact (L rfl).elim
       . exact B8 (B8 (B8 (B8 (B8 (B7 ⟨A.symm,rfl⟩)))))
       . exact B8 (B8 (B8 (B8 (B7 ⟨A.symm,rfl⟩))))
       . exact B8 (B8 (B8 (B7 ⟨A.symm,rfl⟩)))
       . exact (L rfl).elim
       . exact B8 (B8 (B7 ⟨A.symm,rfl⟩))
       . exact B8 (B7 ⟨A.symm,rfl⟩)
       . exact B7 ⟨A.symm,rfl⟩
       . exact (L rfl).elim
     . exact B8 (B8 (B8 (B8 (B8 (B8 ⟨w,V,u,hu,A,C,L⟩)))))
 . intro x hx y r;rw[m8 _ x2 x1 x y (by omega) r,m8 _ x2 x0 x y (by omega) r,m8 _ x1 x2 x y (by omega) r,m8 _ x1 x0 x y (by omega) r,m8 _ x0 x2 x y (by omega) r,m8 _ x0 x1 x y (by omega) r];simp only[G2,C6,E3,hS.hadj x hx y r,A1];constructor
   . rintro ((((((h|⟨m,e⟩)|⟨m,e⟩)|⟨m,e⟩)|⟨m,e⟩)|⟨m,e⟩)|⟨m,e⟩)
     . rcases h with⟨w,V,E⟩;exact⟨w,B7 V,E⟩
     . exact⟨[x0,x1,x2],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact F⟩
     . exact⟨[x0,x1,x2],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact I⟩
     . exact⟨[x0,x1,x2],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact F.symm⟩
     . exact⟨[x0,x1,x2],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact J⟩
     . exact⟨[x0,x1,x2],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact I.symm⟩
     . exact⟨[x0,x1,x2],B8 rfl,by simp[m],by simp[e],by rw[m,e];exact J.symm⟩
   . rintro⟨w,rfl|V,W,C,N⟩
     . simp only[A1,A6,D8] at W C
       rcases W with rfl|rfl|rfl <;> rcases C with rfl|rfl|rfl
       . exact (N rfl).elim
       . exact B8 (B8 (B8 (B8 (B8 (B7 ⟨rfl,rfl⟩)))))
       . exact B8 (B8 (B8 (B8 (B7 ⟨rfl,rfl⟩))))
       . exact B8 (B8 (B8 (B7 ⟨rfl,rfl⟩)))
       . exact (N rfl).elim
       . exact B8 (B8 (B7 ⟨rfl,rfl⟩))
       . exact B8 (B7 ⟨rfl,rfl⟩)
       . exact B7 ⟨rfl,rfl⟩
       . exact (N rfl).elim
     . exact B8 (B8 (B8 (B8 (B8 (B8 ⟨w,V,W,C,N⟩)))))
 . intro b hb;rw[O8,R6,O4,T4];rw[X0,<- hS.huo b hb]
   have q:∀u a,h8 (l6 u a) b=(h8 u b||(a%4==2&&a/4==b)):=by
     intro u a;unfold l6;by_cases h2:a%4=2
     . simp only[h2,beq_self_eq_true,↓reduceIte,P8];rw[m7,m7,R0,M2,R5,N9];rfl
     . simp[beq_false_of_ne h2]
   rw[q,q,q];simp only[M1,R3,O6,S3]
def X3 (e:Nat) (w:List Nat):Prop :=
 match e with
 | 3=>i8 w=true
 | 0=>g0 w=true
 | 4=>g0 w=true /\ ∀x,w[0]? = some x->x<2
 | 1=>j7 w=true
 | 2=>j8 w=true
 | _=>False
def Z7 (e:Nat):Nat:=if e==4 then 0 else e
def Z8:List Nat->List (List Nat)->Prop
 | [],[]=>True
 | ty::ts,w::ws=>X3 ty w/\Z8 ts ws
 | _,_=>False
def aT:Nat->Nat->Nat->Nat->List Nat->List (List Nat)->Prop
 | _,_,_,_,[],[]=>True
 | prevTy,p0,p1,p2,ty::ts,w::ws =>
  (prevTy=Z7 ty->(ty=3->k6 [p0,p1,p2] w=true)/\(ty≠3->k6 [p0,p1] w=true)) /\
  match w with
  | [x0,x1]=>aT (Z7 ty) x0 x1 0 ts ws
  | [x0,x1,x2]=>aT (Z7 ty) x0 x1 x2 ts ws
  | _=>False
 | _,_,_,_,_,_=>False
lemma eW {t n3:Nat} (ht:t<=7) (e:List Nat) (o:Bool):
  ∀(e3:List Nat) (Q:List (List Nat)) (m p0 p1 p2 deg sw so adj uo:Nat)
    (cur:List (List Nat)) (h6:List (List (List Nat))),
    nI t n3 (cur.reverse++Q) ->
    (o=true -> ∀br<3,c3 (cur.reverse++Q) br∈e) ->
    Z8 e3 Q ->
    aT m p0 p1 p2 e3 Q ->
    W9 (cur.reverse.foldl i6 0) Q ->
    nL cur deg sw so adj uo ->
    (cur.reverse++Q)∈bD t e o e3 m p0 p1 p2 deg sw so adj uo cur h6
 | [],Q,m,p0,p1,p2,deg,sw,so,adj,uo,cur,h6,hV,halw,hty,_,_,hS=>by
  rcases Q with _|⟨_,_⟩
  . simp only[O5] at hV halw ⊢;unfold bD
    have h7:gA t sw=true:=by
      unfold gA
      have F:∀s<6,(v5 sw s==t)=true:=fun s hs=>by
        rw[E3,hS.hsw s hs,<- cH];exact hV.sub_eq s hs
      simp[F 0 (by omega),F 1 (by omega),F 2 (by omega),F 3 (by omega),F 4 (by omega),F 5 (by omega)]
    rw[K3 h7]
    have v3:(!o||eT t e cur.reverse)=true:=by
      cases o
      . simp
      . simp only[Bool.not_true,K4];unfold eT;dsimp only
        have q2:∀br<3,(c3 cur.reverse br+ca cur.reverse br==t&&c3 cur.reverse br+cb cur.reverse br==t &&
            e.contains (c3 cur.reverse br))=true:=fun br hbr=>by
          have hn:=hV.nbr_eq br hbr;have ha:=halw rfl br hbr;have hc:e.contains (c3 cur.reverse br)=true:=D9.mpr ha;rw[hn.1,hn.2,hc];simp
        change ((c3 cur.reverse 0+ca cur.reverse 0==t&&c3 cur.reverse 0+cb cur.reverse 0==t&&e.contains (c3 cur.reverse 0))&&(c3 cur.reverse 1+ca cur.reverse 1==t&&c3 cur.reverse 1+cb cur.reverse 1==t&&e.contains (c3 cur.reverse 1))&&(c3 cur.reverse 2+ca cur.reverse 2==t&&c3 cur.reverse 2+cb cur.reverse 2==t&&e.contains (c3 cur.reverse 2)))=true;rw[q2 0 (by omega),q2 1 (by omega),q2 2 (by omega)];rfl
    rw[K3 v3];exact A3
  . cases hty
 | ty::ts,Q,m,p0,p1,p2,deg,sw,so,adj,uo,cur,h6,hV,halw,hty,hso_ord,huo_ch,hS=>by
  rcases Q with _|⟨w,ws⟩
  . cases hty
  . have V:cur.reverse++(w::ws)=(w::cur).reverse++ws:=by
      simp[O8,F7]
    have hpr:fL t deg sw=true:=by
      unfold fL
      have F:∀s<6,aS t deg sw s=true:=fun s hs=>by
        unfold aS;rw[B6,hS.hsw s hs,hS.hdeg (2*s) (by omega),hS.hdeg (2*s+1) (by omega)];have q3:=hV.sub_eq s hs;rw[eL,cH] at q3
        have hle:=eU (w::ws)
          (fun u hu=>hV.validW u (Q7 _ hu)) s
        have i0:=hV.deg_le (2*s) (by omega);have i1:=hV.deg_le (2*s+1) (by omega);rw[eK,dX] at i0 i1;omega
      simp[F 0 (by omega),F 1 (by omega),F 2 (by omega),F 3 (by omega),F 4 (by omega),F 5 (by omega)]
    unfold bD;rw[G1 (by simp[hpr])];dsimp only;have i2:=hV.nodup;have i3:=(t3 i2).mp hV.noC4;have q4:=(y4 i2).mp hV.noC6;have W:w∈cur.reverse++(w::ws):=Q7 _ A3;have N:w∉cur :=(by intro hm;have hm':w∈cur.reverse:=E4.mpr hm;have w0:=(J0.mp i2).2.2 w hm' w A3;exact w0 rfl)
    have r:∀a b:Nat,a∈w->b∈w->a≠b->a<12->b<12->r9 so (a/2) b=false:=by
      intro a b ha hb n2 q0 k1;cases h:r9 so (a/2) b
      . rfl
      . exfalso;obtain⟨w',z0,u,hu,hus,z1,_⟩:=(hS.hso (a/2) (by omega) b k1).mp h;have j0:w'∈cur.reverse++(w::ws):=N7 _ (E4.mpr z0);have k3:w'≠w:=fun he=>N (he▸z0);exact i3 w W w' j0 k3.symm a ha b hb n2 u hu b z1 hus.symm rfl
    have E:∀a b:Nat,a∈w->b∈w->a≠b->a<12->b<12->m9 adj a b=false:=by
      intro a b ha hb n2 q0 k1;cases h:m9 adj a b
      . rfl
      . exfalso;obtain⟨c,q1,hca,hcb⟩:=(eC adj a b).mp h;obtain⟨w1,z2,Y,hc1,hac⟩:=(hS.hadj a q0 c q1).mp hca;obtain⟨w2,z3,hb2,hc2,hbc⟩:=(hS.hadj b k1 c q1).mp hcb;have j1:w1∈cur.reverse++(w::ws):=N7 _ (E4.mpr z2);have q5:w2∈cur.reverse++(w::ws):=N7 _ (E4.mpr z3);have f1:w≠w1:=fun he=>N (he▸z2);have m1:w≠w2:=fun he=>N (he▸z3);by_cases w3:w1=w2
        . subst w3;exact i3 w W w1 j1 f1 a ha b hb n2 a Y b hb2 rfl rfl
        . exact q4 w W w2 q5 w1 j1 m1 (Ne.symm w3) f1 a b c n2 hbc hac ha hb hb2 hc2 hc1 Y
    have I:∀x∈w,x<12->r5 deg x<2 :=(by intro x k2 f2;rw[hS.hdeg x f2];have hd:=hV.deg_le x f2;rw[eK,dX] at hd;have hc:w.contains x=true:=D9.mpr k2;have hpos:1<=m5 (w::ws) x :=(by unfold m5;simp only[H6,hc,↓reduceIte,D7];omega);omega);have U:∀x∈w,x<12->v5 sw (x/2)+(w.length-1)<=t :=(by intro x k2 f2;rw[hS.hsw (x/2) (by omega)];have q3:=hV.sub_eq (x/2) (by omega);rw[eL,cH] at q3;have x3:w.any (fun z=>z/2==x/2)=true:=F1.mpr ⟨x,k2,by simp⟩;have hge:w.length-1<=X6 (w::ws) (x/2):=(by unfold X6;simp only[G4,x3,↓reduceIte,J2];omega);omega)
    have b0:∀x0 acc0,(cur.reverse++(w::ws))∈acc0->(cur.reverse++(w::ws)) ∈
        (if (m==(if ty==4 then 0 else ty)&&x0<p0)||r5 deg x0>=2||!u6 uo x0 then acc0
        else
          let s0:=x0/2
          if v5 sw s0+(if ty==3 then 2 else 1)>t then acc0
          else
            let b5:=l6 uo x0
            bY (4*(if ty==3||ty==0||ty==4 then 1 else 2)) (fun x1 A =>
             if (m==(if ty==4 then 0 else ty)&&x0==p0&&x1<p1)||r5 deg x1>=2||!u6 b5 x1 then A
             else
              let s1:=x1/2
              if v5 sw s1+(if ty==3 then 2 else 1)>t||r9 so s0 x1||r9 so s1 x0||m9 adj x0 x1 then A
              else
               let b4:=l6 b5 x1
               if ty !=3 then
                bD t e o ts (if ty==4 then 0 else ty) x0 x1 0
                 (deg+(1<<<(2*x0))+(1<<<(2*x1)))
                 (sw+(1<<<(4*s0))+(1<<<(4*s1)))
                 (so|||(1<<<(12*s0+x1))|||(1<<<(12*s1+x0)))
                 (adj|||(1<<<(12*x0+x1))|||(1<<<(12*x1+x0)))
                 b4 ([x0,x1]::cur) A
               else
                bY 8 (fun x2 O =>
                 if (m==(if ty==4 then 0 else ty)&&x0==p0&&x1==p1&&x2<p2)||r5 deg x2>=2||!u6 b4 x2 then O
                 else
                  let s2:=x2/2
                  if v5 sw s2+2>t||r9 so s0 x2||r9 so s1 x2||r9 so s2 x0||r9 so s2 x1||m9 adj x0 x2||m9 adj x1 x2 then O
                  else
                   bD t e o ts (if ty==4 then 0 else ty) x0 x1 x2
                    (deg+(1<<<(2*x0))+(1<<<(2*x1))+(1<<<(2*x2)))
                    (sw+(2<<<(4*s0))+(2<<<(4*s1))+(2<<<(4*s2)))
                    (so|||(1<<<(12*s0+x1))|||(1<<<(12*s0+x2))|||(1<<<(12*s1+x0))|||(1<<<(12*s1+x2))|||(1<<<(12*s2+x0))|||(1<<<(12*s2+x1)))
                    (adj|||(1<<<(12*x0+x1))|||(1<<<(12*x0+x2))|||(1<<<(12*x1+x0))|||(1<<<(12*x1+x2))|||(1<<<(12*x2+x0))|||(1<<<(12*x2+x1)))
                    (l6 b4 x2) ([x0,x1,x2]::cur) O) A) acc0):=by
      intro x0 acc0 h0;apply k7 h0;apply k7 h0;apply aM _ _ acc0 _ h0;intro x1 A h1;apply k7 h1;apply k7 h1;apply k7
      . exact v6 t e o ts _ _ _ _ _ _ _ _ _ _ A _ h1
      . apply aM _ _ A _ h1;intro x2 O h2;apply k7 h2;apply k7 h2;exact v6 t e o ts _ _ _ _ _ _ _ _ _ _ O _ h2
    have J:∀(u':Nat) (x:Nat),x∈w->x<12->h8 u' (x/4)=h8 (cur.reverse.foldl i6 0) (x/4)->u6 u' x=true :=(by intro u' x k2 f2 y3;rw[gZ,y3];exact huo_ch.1 x k2)
    have C:∀u a b,a/4≠b->h8 (l6 u a) b=h8 u b:=by
      intro u a b hne;unfold l6;split_ifs
      . rw[m7,m7,R0,M2,R5,N9];simp[hne]
      . rfl
    by_cases Z:ty=3
    . subst Z;have hw3:i8 w=true:=hty.1
      rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try simp[i8] at hw3
      have c0:x0<4/\4<=x1/\x1<8/\8<=x2/\x2<12 :=(by omega);rw[G1 (by decide)];apply bS 0 x0 _ h6 b0 (by omega);intro acc0
      have c1:¬(m==3&&x0<p0)=true:=by
        simp only[C6,E3,B6,not_and];intro hp;have hl:=(hso_ord.1 hp).1 rfl
        unfold k6 at hl;split_ifs at hl <;> first|contradiction|omega
      have i0:=I x0 (by simp) (by omega);have q6:u6 uo x0=true:=J uo x0 (by simp) (by omega) (hS.huo (x0/4) (by omega))
      rw[G1 (by
        simp only[G2,P0,B6,J5]
        exact⟨⟨c1,by omega⟩,by simp[q6]⟩)]
      dsimp only;have q7:=U x0 (by simp) (by omega);simp only[D7,I3] at q7;rw[G1 (by simp;omega)]
      try dsimp only
      apply bS 4 x1 _ acc0
      . intro y1 a1 Y;apply k7 Y;apply k7 Y;apply k7
        . exact v6 t e o ts _ _ _ _ _ _ _ _ _ _ a1 _ Y
        . apply aM _ _ a1 _ Y;intro y2 a2 e2;apply k7 e2;apply k7 e2;exact v6 t e o ts _ _ _ _ _ _ _ _ _ _ a2 _ e2
      . omega
      . intro A
        have c2:¬(m==3&&x0==p0&&x1<p1)=true:=by
          simp only[C6,E3,B6,not_and];rintro⟨hp,rfl⟩;have hl:=(hso_ord.1 hp).1 rfl;unfold k6 at hl;simp only[T8,↓reduceIte] at hl
          unfold k6 at hl;split_ifs at hl <;> first|contradiction|omega
        have i1:=I x1 (by simp) (by omega)
        have r1:u6 (l6 uo x0) x1=true :=
          J _ x1 (by simp) (by omega) (by rw[C _ _ _ (by omega)];exact hS.huo (x1/4) (by omega))
        rw[G1 (by
          simp only[G2,P0,B6,J5]
          exact⟨⟨c2,by omega⟩,by simp[r1]⟩)]
        try dsimp only
        have r2:=U x1 (by simp) (by omega);simp only[D7,I3] at r2;have d0:=r x0 x1 (by simp) (by simp) (by omega) (by omega) (by omega);have d1:=r x1 x0 (by simp) (by simp) (by omega) (by omega) (by omega);have e0:=E x0 x1 (by simp) (by simp) (by omega) (by omega) (by omega);rw[G1 (by simp[d0,d1,e0];omega)]
        try dsimp only
        rw[G1 (by decide)];apply bS 8 x2 _ A
        . intro y2 a2 e2;apply k7 e2;apply k7 e2;exact v6 t e o ts _ _ _ _ _ _ _ _ _ _ a2 _ e2
        . omega
        . intro O
          have s3:¬(m==3&&x0==p0&&x1==p1&&x2<p2)=true:=by
            simp only[C6,E3,B6,not_and];rintro⟨⟨hp,rfl⟩,rfl⟩;have hl:=(hso_ord.1 hp).1 rfl;unfold k6 at hl;simp only[T8,↓reduceIte] at hl;unfold k6 at hl;simp only[T8,↓reduceIte] at hl
            unfold k6 at hl;split_ifs at hl <;> first|contradiction|omega
          have hd2:=I x2 (by simp) (by omega)
          have hu2:u6 (l6 (l6 uo x0) x1) x2=true :=
            J _ x2 (by simp) (by omega) (by
              rw[C _ _ _ (by omega),C _ _ _ (by omega)]
              exact hS.huo (x2/4) (by omega))
          rw[G1 (by
            simp only[G2,P0,B6,J5]
            exact⟨⟨s3,by omega⟩,by simp[hu2]⟩)]
          try dsimp only
          have hs2:=U x2 (by simp) (by omega);simp only[D7,I3] at hs2;have t0:=r x0 x2 (by simp) (by simp) (by omega) (by omega) (by omega);have u0:=r x1 x2 (by simp) (by simp) (by omega) (by omega) (by omega);have u1:=r x2 x0 (by simp) (by simp) (by omega) (by omega) (by omega);have u2:=r x2 x1 (by simp) (by simp) (by omega) (by omega) (by omega);have u3:=E x0 x2 (by simp) (by simp) (by omega) (by omega) (by omega);have u4:=E x1 x2 (by simp) (by simp) (by omega) (by omega) (by omega);rw[G1 (by simp[t0,u0,u1,u2,u3,u4];omega)]
          try dsimp only
          rw[V]
          refine eW ht e o ts ws 3 x0 x1 x2 _ _ _ _ _ ([x0,x1,x2]::cur) O
            (V▸hV) (fun h=>V▸halw h) hty.2 hso_ord.2 ?_
            (aN hS c0.1 ⟨c0.2.1,c0.2.2.1⟩ ⟨c0.2.2.2.1,c0.2.2.2.2⟩ i0 i1 hd2 (by omega) (by omega) (by omega) ht)
          rw[O8,R6,O4,T4];exact huo_ch.2
    .
      have m2:∃x0 x1,w=[x0,x1]/\(if ty==2 then 4 else 0)<=x0/\x0<(if ty==4 then 2 else if ty==2 then 8 else 4)/\(if ty==0||ty==4 then 4 else 8)<=x1/\x1<(if ty==0||ty==4 then 8 else 12):=by
        have y0:=hty.1;unfold X3 at y0
        match ty,Z,y0 with
        | 0,_,h =>
          rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[g0] at h
          exact⟨a,b,rfl,by simp,by simp;omega,by simp;omega,by simp;omega⟩
        | 4,_,⟨h,hlt2⟩ =>
          rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[g0] at h
          exact⟨a,b,rfl,by simp,by simpa using hlt2 a rfl,by simp;omega,by simp;omega⟩
        | 1,_,h =>
          rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[j7] at h
          exact⟨a,b,rfl,by simp,by simp;omega,by simp;omega,by simp;omega⟩
        | 2,_,h =>
          rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[j8] at h
          exact⟨a,b,rfl,by simp;omega,by simp;omega,by simp;omega,by simp;omega⟩
        | _+5,_,h=>exact h.elim
      rcases m2 with⟨x0,x1,rfl,R,P,a3,X⟩
      have K:x0<12:=by split_ifs at P <;> omega
      have L:x1<12:=by split_ifs at X <;> omega
      have v1:x0/4<x1/4:=by
        by_cases h0:ty=0
        . subst h0;simp at R P a3 X;omega
        . by_cases h4:ty=4
          . subst h4;simp at R P a3 X;omega
          . by_cases h2:ty=2
            . subst h2;simp at R P a3 X;omega
            . simp[beq_false_of_ne h0,beq_false_of_ne h4,beq_false_of_ne h2] at R P a3 X;omega
      have h5:∀acc0,(cur.reverse++([x0,x1]::ws)) ∈
          (if (m==(if ty==4 then 0 else ty)&&x0<p0)||r5 deg x0>=2||!u6 uo x0 then acc0
          else
            let s0:=x0/2
            if v5 sw s0+(if ty==3 then 2 else 1)>t then acc0
            else
             let b5:=l6 uo x0
             bY (4*(if ty==3||ty==0||ty==4 then 1 else 2)) (fun q A =>
              if (m==(if ty==4 then 0 else ty)&&x0==p0&&q<p1)||r5 deg q>=2||!u6 b5 q then A
              else
               let s1:=q/2
               if v5 sw s1+(if ty==3 then 2 else 1)>t||r9 so s0 q||r9 so s1 x0||m9 adj x0 q then A
               else
                let b4:=l6 b5 q
                if ty !=3 then
                 bD t e o ts (if ty==4 then 0 else ty) x0 q 0
                  (deg+(1<<<(2*x0))+(1<<<(2*q)))
                  (sw+(1<<<(4*s0))+(1<<<(4*s1)))
                  (so|||(1<<<(12*s0+q))|||(1<<<(12*s1+x0)))
                  (adj|||(1<<<(12*x0+q))|||(1<<<(12*q+x0)))
                  b4 ([x0,q]::cur) A
                else A) acc0):=by
        intro acc0
        have c1:¬(m==(if ty==4 then 0 else ty)&&x0<p0)=true:=by
          simp only[C6,E3,B6,not_and];intro hp;have v2:m=Z7 ty :=(by unfold Z7;simpa using hp);have hl:=(hso_ord.1 v2).2 Z
          unfold k6 at hl;split_ifs at hl <;> first|contradiction|omega
        have i0:=I x0 (by simp) K;have q6:u6 uo x0=true:=J uo x0 (by simp) K (hS.huo (x0/4) (by omega))
        rw[G1 (by
          simp only[G2,P0,B6,J5]
          exact⟨⟨c1,by omega⟩,by simp[q6]⟩)]
        dsimp only;have q7:=U x0 (by simp) K;simp only[D7,I3] at q7;have e1:(ty==3)=false:=beq_false_of_ne Z;rw[G1 (by simp[e1];omega)]
        try dsimp only
        have j2:4*(if ty==3||ty==0||ty==4 then 1 else 2)<=x1/\x1<4*(if ty==3||ty==0||ty==4 then 1 else 2)+4:=by
          simp only[e1,K4]
          split_ifs at a3 X ⊢ <;> omega
        refine bS _ x1 _ acc0 ?_ j2 ?_
        . intro y1 a1 Y;apply k7 Y;apply k7 Y;apply k7
          . exact v6 t e o ts _ _ _ _ _ _ _ _ _ _ a1 _ Y
          . exact Y
        . intro A
          have c2:¬(m==(if ty==4 then 0 else ty)&&x0==p0&&x1<p1)=true:=by
            simp only[C6,E3,B6,not_and];rintro⟨hp,rfl⟩;have v2:m=Z7 ty :=(by unfold Z7;simpa using hp);have hl:=(hso_ord.1 v2).2 Z;unfold k6 at hl;simp only[T8,↓reduceIte] at hl
            unfold k6 at hl;split_ifs at hl <;> first|contradiction|omega
          have i1:=I x1 (by simp) L
          have r1:u6 (l6 uo x0) x1=true :=
            J _ x1 (by simp) L (by rw[C _ _ _ (by omega)];exact hS.huo (x1/4) (by omega))
          rw[G1 (by
            simp only[G2,P0,B6,J5]
            exact⟨⟨c2,by omega⟩,by simp[r1]⟩)]
          try dsimp only
          have r2:=U x1 (by simp) L;simp only[D7,I3] at r2;have d0:=r x0 x1 (by simp) (by simp) (by omega) K L;have d1:=r x1 x0 (by simp) (by simp) (by omega) L K;have e0:=E x0 x1 (by simp) (by simp) (by omega) K L;rw[G1 (by simp[e1,d0,d1,e0];omega)]
          try dsimp only
          rw[K3 (by simp[P1,Z])];rw[V]
          refine eW ht e o ts ws (if ty==4 then 0 else ty) x0 x1 0 _ _ _ _ _ ([x0,x1]::cur) A
            (V▸hV) (fun h=>V▸halw h) hty.2 hso_ord.2 ?_
            (eV hS K L v1 i0 i1 (by omega) (by omega) ht)
          rw[O8,R6,O4,T4];exact huo_ch.2
      have m3:(ty !=3)=true:=by simp[P1,Z]
      have a0:∀acc0,(cur.reverse++([x0,x1]::ws)) ∈
          (if (m==(if ty==4 then 0 else ty)&&x0<p0)||r5 deg x0>=2||!u6 uo x0 then acc0
          else
            let s0:=x0/2
            if v5 sw s0+(if ty==3 then 2 else 1)>t then acc0
            else
             let b5:=l6 uo x0
             bY (4*(if ty==3||ty==0||ty==4 then 1 else 2)) (fun q A =>
              if (m==(if ty==4 then 0 else ty)&&x0==p0&&q<p1)||r5 deg q>=2||!u6 b5 q then A
              else
               let s1:=q/2
               if v5 sw s1+(if ty==3 then 2 else 1)>t||r9 so s0 q||r9 so s1 x0||m9 adj x0 q then A
               else
                let b4:=l6 b5 q
                if ty !=3 then
                 bD t e o ts (if ty==4 then 0 else ty) x0 q 0
                  (deg+(1<<<(2*x0))+(1<<<(2*q)))
                  (sw+(1<<<(4*s0))+(1<<<(4*s1)))
                  (so|||(1<<<(12*s0+q))|||(1<<<(12*s1+x0)))
                  (adj|||(1<<<(12*x0+q))|||(1<<<(12*q+x0)))
                  b4 ([x0,q]::cur) A
                else
                 bY 8 (fun x2 O =>
                  if (m==(if ty==4 then 0 else ty)&&x0==p0&&q==p1&&x2<p2)||r5 deg x2>=2||!u6 b4 x2 then O
                  else
                   let s2:=x2/2
                   if v5 sw s2+2>t||r9 so s0 x2||r9 so s1 x2||r9 so s2 x0||r9 so s2 q||m9 adj x0 x2||m9 adj q x2 then O
                   else
                    bD t e o ts (if ty==4 then 0 else ty) x0 q x2
                     (deg+(1<<<(2*x0))+(1<<<(2*q))+(1<<<(2*x2)))
                     (sw+(2<<<(4*s0))+(2<<<(4*s1))+(2<<<(4*s2)))
                     (so|||(1<<<(12*s0+q))|||(1<<<(12*s0+x2))|||(1<<<(12*s1+x0))|||(1<<<(12*s1+x2))|||(1<<<(12*s2+x0))|||(1<<<(12*s2+q)))
                     (adj|||(1<<<(12*x0+q))|||(1<<<(12*x0+x2))|||(1<<<(12*q+x0))|||(1<<<(12*q+x2))|||(1<<<(12*x2+x0))|||(1<<<(12*x2+q)))
                     (l6 b4 x2) ([x0,q,x2]::cur) O) A) acc0):=by
        intro acc0
        simpa only[m3,↓reduceIte] using h5 acc0
      by_cases j3:ty=4
      . subst j3;rw[K3 (by decide)];exact gU 0 x0 _ h6 b0 (by simp at R P;omega) a0
      . rw[G1 (by simp[j3])]
        have k0:4*(if ty==2 then 1 else 0)<=x0/\x0<4*(if ty==2 then 1 else 0)+4:=by
          simp only[beq_false_of_ne j3,↓reduceIte] at R P
          split_ifs at R P ⊢ <;> omega
        exact bS _ x0 _ h6 b0 k0 a0
lemma dU {m:List Nat} {t:Nat} (o:5<=t/\t<=7)
  (e:m∈[[0,6,10],[1,5,9],[1,5,10],[1,6,10],[2,6,10]]):
  let (deg,sw,so,adj,uo):=gO m
  nL [m,[0,4,8]] deg sw so adj uo:=by
 have q:nL ([]:List (List Nat)) 0 0 0 0 0:=by
  refine⟨fun x _=>by simp[r5,m5],fun s _=>by simp[v5,X6],
   fun s _ y _=>by simp[r9],fun x _ y _=>by simp,fun b _=>by simp[h8]⟩
 have h1:=aN q (x0:=0) (x1:=4) (x2:=8) (t:=t)
  (by omega) (by omega) (by omega)
  (by simp[r5]) (by simp[r5]) (by simp[r5])
  (by simp[v5];omega) (by simp[v5];omega) (by simp[v5];omega) o.2
 simp only[A1,A6,D8] at e
 rcases e with rfl|rfl|rfl|rfl|rfl <;>
  exact aN h1 (t:=t) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide)
   (by simp[v5];omega) (by simp[v5];omega) (by simp[v5];omega) o.2
lemma bT {t1 t2:List Nat} {l1 l2:List (List Nat)}
  (h1:Z8 t1 l1) (h2:Z8 t2 l2):Z8 (t1++t2) (l1++l2):=by
 induction t1 generalizing l1 with
 | nil=>cases l1;exact h2;cases h1
 | cons a as ih =>
  rcases l1 with _|⟨w,e⟩
  . cases h1
  . exact⟨h1.1,ih h1.2⟩
lemma z6 (e:Nat) (L:List (List Nat)) (h:∀w∈L,X3 e w):
  Z8 (List.replicate L.length e) L:=by
 induction L with
 | nil=>trivial
 | cons w ws ih =>
  exact⟨h w A3,ih (fun u m=>h u (A2 _ m))⟩
lemma Z9 (K:Nat) (U:K=3\/K=0\/K=1\/K=2)
  (L:List (List Nat)) (R:∀w∈L,X3 K w)
  (N:L.Pairwise (fun a b=>k6 a b=true))
  (Z:List Nat) (P:List (List Nat))
  (C V W Y:Nat) (F:C≠K)
  (I:∀pt q0 q1 q2,(pt=C\/pt=K)->aT pt q0 q1 q2 Z P):
  aT C V W Y (List.replicate L.length K++Z) (L++P):=by
 cases L with
 | nil=>exact I C V W Y (B8 rfl)
 | cons w ws =>
  have J:=R w A3;have o:=D1.mp N;have q:∀u∈ws,X3 K u:=fun u O=>R u (A2 _ O)
  have X:Z7 K=K:=by rcases U with rfl|rfl|rfl|rfl <;> rfl
  have r:C=Z7 K->(K=3->k6 [V,W,Y] w=true)/\(K≠3->k6 [V,W] w=true):=(by intro h;rw[X] at h;exact (F h).elim);rcases U with rfl|rfl|rfl|rfl
  . rcases w with _|⟨a,_|⟨b,_|⟨c,_|_⟩⟩⟩ <;> try simp[X3,i8] at J
    refine⟨r,?_⟩;clear r F R N J;have e:=o.2;have m:=o.1;clear o
    induction ws generalizing a b c with
    | nil=>exact I 3 a b c (B7 rfl)
    | cons w2 ws2 ih2 =>
     have E:=q w2 A3
     rcases w2 with _|⟨Q,_|⟨b2,_|⟨c2,_|_⟩⟩⟩ <;> try simp[X3,i8] at E
     have A:=D1.mp e;refine⟨fun _=>⟨fun _=>m _ A3,fun h=>(h rfl).elim⟩,?_⟩;exact ih2 (fun u O=>q u (A2 _ O)) Q b2 c2 A.2 A.1
  . rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[X3,g0] at J
    refine⟨r,?_⟩;clear r F R N J;have e:=o.2;have m:=o.1;clear o
    induction ws generalizing a b with
    | nil=>exact I 0 a b 0 (B7 rfl)
    | cons w2 ws2 ih2 =>
     have E:=q w2 A3
     rcases w2 with _|⟨Q,_|⟨b2,_|_⟩⟩ <;> try simp[X3,g0] at E
     have A:=D1.mp e;refine⟨fun _=>⟨fun h=>by omega,fun _=>m _ A3⟩,?_⟩;exact ih2 (fun u O=>q u (A2 _ O)) Q b2 A.2 A.1
  . rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[X3,j7] at J
    refine⟨r,?_⟩;clear r F R N J;have e:=o.2;have m:=o.1;clear o
    induction ws generalizing a b with
    | nil=>exact I 1 a b 0 (B7 rfl)
    | cons w2 ws2 ih2 =>
     have E:=q w2 A3
     rcases w2 with _|⟨Q,_|⟨b2,_|_⟩⟩ <;> try simp[X3,j7] at E
     have A:=D1.mp e;refine⟨fun _=>⟨fun h=>by omega,fun _=>m _ A3⟩,?_⟩;exact ih2 (fun u O=>q u (A2 _ O)) Q b2 A.2 A.1
  . rcases w with _|⟨a,_|⟨b,_|_⟩⟩ <;> try simp[X3,j8] at J
    refine⟨r,?_⟩;clear r F R N J;have e:=o.2;have m:=o.1;clear o
    induction ws generalizing a b with
    | nil=>exact I 2 a b 0 (B7 rfl)
    | cons w2 ws2 ih2 =>
     have E:=q w2 A3
     rcases w2 with _|⟨Q,_|⟨b2,_|_⟩⟩ <;> try simp[X3,j8] at E
     have A:=D1.mp e;refine⟨fun _=>⟨fun h=>by omega,fun _=>m _ A3⟩,?_⟩;exact ih2 (fun u O=>q u (A2 _ O)) Q b2 A.2 A.1
lemma j9 {t n3:Nat} (ht:5<=t/\t<=7)
  (J:Bool) (C:List Nat) (K:Bool) (X:List Nat)
  (j0:X∈[[0,6,10],[1,5,9],[1,5,10],[1,6,10],[2,6,10]])
  (O:J=true->t-n3=3)
  {H:List (List Nat)} (hV:nI t n3 H)
  (f2:K=true -> ∀br<3,c3 H br∈C)
  (hN:bH t n3 J X H):
  H∈n5 t n3 J C K X:=by
 rcases hN with⟨b3,q,A,r,rfl,V,W,f1,F,o,I,
  hb02l,hb02t,hb02p,hb12l,hb12t,hb12p,huodd,hlim01⟩
 have P:([X,[0,4,8]]:List (List Nat)).reverse++(b3++q++A++r) =
    [0,4,8]::X::(b3++q++A++r):=rfl
 have h4:=dU ht j0;unfold n5;rw[<-P];have L:([X,[0,4,8]]:List (List Nat)).reverse.foldl i6 0=i6 0 X :=(by simp[i6]);have b5:Z8 (List.replicate (n3-2) 3) b3 :=(by rw[<-V];exact z6 3 b3 W);have Y:Z8 (List.replicate (t-n3) 1) A :=(by rw[<-hb02l];exact z6 1 A hb02t);have Z:Z8 (List.replicate (t-n3) 2) r :=(by rw[<-hb12l];exact z6 2 r hb12t)
 have a3:Z8 (if J then [4,4]++List.replicate (t-n3-2) 0 else List.replicate (t-n3) 0) q:=by
  cases J
  . simp only[H8,↓reduceIte];rw[<-F];exact z6 0 q o
  . simp only[↓reduceIte];have h3:q.length=3 :=(by rw[F];exact O rfl);have Q:t-n3-2=1 :=(by have:=O rfl;omega);rw[Q]
    rcases hb:q with _|⟨u0,_|⟨u1,_|⟨u2,_|_⟩⟩⟩ <;> try simp[hb] at h3
    have h5:=hlim01 rfl 0 (by omega) u0 (by simp[hb]);have h6:=hlim01 rfl 1 (by omega) u1 (by simp[hb]);exact⟨⟨o u0 (by simp[hb]),h5⟩,⟨o u1 (by simp[hb]),h6⟩,o u2 (by simp[hb]),trivial⟩
 have R:Z8 (List.replicate (n3-2) 3++(if J then [4,4]++List.replicate (t-n3-2) 0 else List.replicate (t-n3) 0)++List.replicate (t-n3) 1++List.replicate (t-n3) 2)
    (b3++q++A++r):=
  bT (bT (bT b5 a3) Y) Z
 have m:∀prevTy p0 p1 p2,prevTy≠1->prevTy≠2->aT prevTy p0 p1 p2 (List.replicate (t-n3) 1++List.replicate (t-n3) 2) (A++r):=by
  intro prevTy p0 p1 p2 b0 e0;have h7:List.replicate (t-n3) 1=List.replicate A.length 1 :=(by rw[hb02l]);have i0:List.replicate (t-n3) 2=List.replicate r.length 2 :=(by rw[hb12l]);rw[h7,i0];refine Z9 1 (B7 (B7 (B8 rfl))) A hb02t hb02p _ r prevTy p0 p1 p2 b0 ?_;intro e1 q0 q1 q2 e2
  have U:e1≠2:=by rcases e2 with rfl|rfl <;> omega
  have i1:=Z9 2 (B7 (B7 (B7 rfl))) r hb12t hb12p [] [] e1 q0 q1 q2 U
    (fun _ _ _ _ _=>trivial)
  simpa using i1
 have E:∀prevTy p0 p1 p2,prevTy≠0->prevTy≠1->prevTy≠2->aT prevTy p0 p1 p2
     ((if J then [4,4]++List.replicate (t-n3-2) 0 else List.replicate (t-n3) 0)++List.replicate (t-n3) 1++List.replicate (t-n3) 2)
     (q++A++r):=by
  intro prevTy p0 p1 p2 e3 b0 e0;rw[F7,F7];cases J
  . simp only[H8,↓reduceIte];have i2:List.replicate (t-n3) 0=List.replicate q.length 0 :=(by rw[F]);rw[i2];refine Z9 0 (B7 (B8 rfl)) q o I _ (A++r) prevTy p0 p1 p2 e3 ?_;intro pt q0 q1 q2 b4;rcases b4 with e|e
    . rw[e];exact m prevTy q0 q1 q2 b0 e0
    . rw[e];exact m 0 q0 q1 q2 (by omega) (by omega)
  . simp only[↓reduceIte];have h3:q.length=3 :=(by rw[F];exact O rfl);have Q:t-n3-2=1 :=(by have:=O rfl;omega);rw[Q]
    rcases hb:q with _|⟨u0,_|⟨u1,_|⟨u2,_|_⟩⟩⟩ <;> try simp[hb] at h3
    have h0:=o u0 (by simp[hb]);have h1:=o u1 (by simp[hb]);have h2:=o u2 (by simp[hb])
    rcases u0 with _|⟨a0,_|⟨c0,_|_⟩⟩ <;> try simp[g0] at h0
    rcases u1 with _|⟨a1,_|⟨c1,_|_⟩⟩ <;> try simp[g0] at h1
    rcases u2 with _|⟨a2,_|⟨c2,_|_⟩⟩ <;> try simp[g0] at h2
    rw[hb] at I;have d0:=(D1.mp I).1 _ A3;have d1:=(D1.mp (D1.mp I).2).1 _ A3;exact⟨fun h=>(e3 h).elim,⟨fun _=>⟨fun h=>by omega,fun _=>d0⟩,⟨fun _=>⟨fun h=>by omega,fun _=>d1⟩,m 0 a2 c2 0 (by omega) (by omega)⟩⟩⟩
 have N:aT 99 0 0 0
    (List.replicate (n3-2) 3++(if J then [4,4]++List.replicate (t-n3-2) 0 else List.replicate (t-n3) 0)++List.replicate (t-n3) 1++List.replicate (t-n3) 2)
    (b3++q++A++r):=by
  have i3:List.replicate (n3-2) 3=List.replicate b3.length 3 :=(by rw[V]);rw[F7,F7,F7,F7,i3];refine Z9 3 (B8 rfl) b3 W f1 _ (q++(A++r)) 99 0 0 0 (by omega) ?_;intro pt q0 q1 q2 b4;rw[<-F7,<- F7 (q)];rcases b4 with e|e
  . rw[e];exact E 99 q0 q1 q2 (by omega) (by omega) (by omega)
  . rw[e];exact E 3 q0 q1 q2 (by omega) (by omega) (by omega)
 exact eW ht.2 C K _ (b3++q++A++r) 99 0 0 0 _ _ _ _ _ [X,[0,4,8]] []
  (P.symm▸hV) (fun h=>P.symm▸f2 h) R N (L.symm▸huodd) h4
lemma i5 {e Hs:List (List (List Nat))} {o:List Nat}
  (h:t5 e Hs o=true):
  ∀H∈Hs,∃π:nG,e5 π H∈e:=by
 induction Hs generalizing o with
 | nil=>intro H m;cases m
 | cons H0 rest ih =>
  cases o with
  | nil=>simp[t5] at h
  | cons c cs =>
   simp only[t5,C6] at h;intro H m;rcases A1.mp m with rfl|q
   . exact⟨fR c,D9.mp h.1⟩
   . exact ih h.2 H q
def m0:List (List (List Nat)):=
 [[[0,4],[0,6],[1,5,8],[1,7,10],[2,4,9],[2,6,11],[3,8],[3,10],[5,11],[7,9]],[[0,4],[0,6],[1,5,8],[1,7,10],[2,4,9],[2,10],[3,6,11],[3,8],[5,11],[7,9]],[[0,4],[0,6],[1,5,8],[1,7,10],[2,4,10],[2,6,8],[3,9],[3,11],[5,11],[7,9]],[[0,4],[0,6],[1,5,8],[1,7,10],[2,4,10],[2,9],[3,6,8],[3,11],[5,11],[7,9]],[[0,4],[0,6,8],[1,5],[1,7,9],[2,4,10],[2,8],[3,5,11],[3,9],[6,10],[7,11]],[[0,4],[0,6,8],[1,5],[1,7,9],[2,4,10],[2,8],[3,5,11],[3,9],[6,11],[7,10]],[[0,4],[0,6,8],[1,5],[1,7,10],[2,4,9],[2,10],[3,5,11],[3,8],[6,11],[7,9]],[[0,4],[0,6,8],[1,5],[1,7,10],[2,4,10],[2,8],[3,5,9],[3,11],[6,11],[7,9]],[[0,4],[0,6,8],[1,5],[1,7,10],[2,4,10],[2,9],[3,5,8],[3,11],[6,11],[7,9]],[[0,4],[0,6,8],[1,5],[1,7,10],[2,4,11],[2,8],[3,5,9],[3,10],[6,11],[7,9]],[[0,4],[0,6,8],[1,5,9],[1,10],[2,4,10],[2,6],[3,7,11],[3,8],[5,11],[7,9]],[[0,4],[0,6,8],[1,5,9],[1,10],[2,4,11],[2,8],[3,5],[3,7,10],[6,11],[7,9]],[[0,4],[0,6,8],[1,5,10],[1,7],[2,5,8],[2,11],[3,6,10],[3,9],[4,9],[7,11]],[[0,4],[0,6,8],[1,5,10],[1,9],[2,5,8],[2,7,11],[3,6],[3,10],[4,11],[7,9]],[[0,4],[0,6,8],[1,7,9],[1,10],[2,4,10],[2,6],[3,5,11],[3,8],[5,9],[7,11]],[[0,4],[0,6,8],[1,7,9],[1,10],[2,4,10],[2,6],[3,5,11],[3,9],[5,8],[7,11]],[[0,4],[0,6,8],[1,7,9],[1,10],[2,4,10],[2,7],[3,5,11],[3,8],[5,9],[6,11]],[[0,4],[0,6,8],[1,7,9],[1,10],[2,4,11],[2,8],[3,5,10],[3,7],[5,9],[6,11]]]
def cU:List (List (List Nat)):=
 [[[0,4,8],[0,6],[1,5],[1,9],[2,4,10],[2,9],[3,6,11],[7,8],[7,10]],[[0,4,8],[0,6],[1,5],[1,9],[2,4,10],[3,6,11],[3,9],[7,8],[7,10]],[[0,4,8],[0,6],[1,5],[1,10],[2,4,10],[2,6,9],[3,11],[7,8],[7,11]],[[0,4,8],[0,6],[1,5],[1,10],[2,4,11],[2,6,9],[3,10],[7,8],[7,11]],[[0,4,8],[0,6],[1,5],[1,10],[2,4,11],[3,6,9],[3,10],[7,8],[7,11]],[[0,4,8],[0,6],[1,7,10],[2,4,10],[2,6],[3,8],[3,11],[5,9],[7,9]],[[0,4,8],[0,6],[1,7,10],[2,4,11],[2,6],[3,8],[3,10],[5,9],[7,9]],[[0,4,8],[0,6],[1,7,10],[2,5,11],[2,6],[3,8],[3,10],[5,9],[7,9]]]
def eM:List (List (List Nat)):=
 [[[0,4,8],[0,6],[1,5],[1,7],[2,6,10],[2,8],[3,9],[3,11],[4,10],[5,9],[7,11]],[[0,4,8],[0,6],[1,5],[1,7],[2,6,10],[2,8],[3,9],[3,11],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,7],[2,6,10],[2,8],[3,9],[3,11],[4,11],[5,10],[7,9]],[[0,4,8],[0,6],[1,5],[1,7],[2,6,10],[2,9],[3,8],[3,11],[4,10],[5,9],[7,11]],[[0,4,8],[0,6],[1,5],[1,7],[2,6,10],[2,9],[3,8],[3,11],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,7],[2,6,10],[2,9],[3,8],[3,11],[4,11],[5,10],[7,9]],[[0,4,8],[0,6],[1,5],[1,7],[2,7,10],[2,9],[3,8],[3,11],[4,10],[5,9],[6,11]],[[0,4,8],[0,6],[1,5],[1,7],[2,7,10],[2,9],[3,8],[3,11],[4,10],[5,11],[6,9]],[[0,4,8],[0,6],[1,5],[1,7],[2,7,10],[2,9],[3,8],[3,11],[4,11],[5,10],[6,9]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,6,10],[3,8],[3,11],[5,10],[7,9],[7,11]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,6,10],[3,9],[3,11],[5,10],[7,8],[7,11]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,7,10],[3,8],[3,11],[5,10],[6,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,7,10],[3,9],[3,11],[5,10],[6,11],[7,8]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,10],[3,6,11],[3,8],[5,11],[7,9],[7,10]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,10],[3,6,11],[3,9],[5,11],[7,8],[7,10]],[[0,4,8],[0,6],[1,5],[1,9],[2,4],[2,10],[3,7,11],[3,8],[5,11],[6,10],[7,9]],[[0,4,8],[0,6],[1,5],[1,9],[2,5],[2,6,10],[3,8],[3,11],[4,10],[7,9],[7,11]],[[0,4,8],[0,6],[1,5],[1,9],[2,5],[2,6,10],[3,9],[3,11],[4,10],[7,8],[7,11]],[[0,4,8],[0,6],[1,5],[1,9],[2,5],[2,10],[3,6,11],[3,8],[4,11],[7,9],[7,10]],[[0,4,8],[0,6],[1,5],[1,9],[2,6],[2,10],[3,7,11],[3,8],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,9],[2,6],[2,10],[3,7,11],[3,8],[4,11],[5,10],[7,9]],[[0,4,8],[0,6],[1,5],[1,9],[2,6],[2,10],[3,7,11],[3,9],[4,10],[5,11],[7,8]],[[0,4,8],[0,6],[1,5],[1,9],[2,6],[2,10],[3,7,11],[3,9],[4,11],[5,10],[7,8]],[[0,4,8],[0,6],[1,5],[1,9],[2,6,10],[2,8],[3,7],[3,11],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,9],[2,6,10],[2,8],[3,7],[3,11],[4,11],[5,10],[7,9]],[[0,4,8],[0,6],[1,5],[1,10],[2,4],[2,7,10],[3,9],[3,11],[5,11],[6,9],[7,8]],[[0,4,8],[0,6],[1,5],[1,10],[2,4],[2,7,11],[3,9],[3,10],[5,11],[6,9],[7,8]],[[0,4,8],[0,6],[1,5],[1,10],[2,4],[2,9],[3,7,10],[3,8],[5,11],[6,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,10],[2,4],[2,9],[3,7,11],[3,8],[5,11],[6,10],[7,9]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,7,10],[3,9],[3,11],[4,11],[6,9],[7,8]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,7,11],[3,9],[3,10],[4,11],[6,9],[7,8]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,8],[3,6,10],[3,9],[4,11],[7,9],[7,11]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,8],[3,6,11],[3,9],[4,11],[7,9],[7,10]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,9],[3,6,10],[3,8],[4,11],[7,9],[7,11]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,9],[3,6,11],[3,8],[4,11],[7,9],[7,10]],[[0,4,8],[0,6],[1,5],[1,10],[2,5],[2,10],[3,7,11],[3,9],[4,11],[6,9],[7,8]],[[0,4,8],[0,6],[1,5],[1,10],[2,6],[2,9],[3,7,11],[3,8],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,5],[1,10],[2,6,11],[2,9],[3,7],[3,8],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,7],[1,9],[2,5],[2,6,10],[3,9],[3,11],[4,10],[5,11],[7,8]],[[0,4,8],[0,6],[1,7],[1,10],[2,4],[2,6,11],[3,8],[3,10],[5,9],[5,11],[7,9]],[[0,4,8],[0,6],[1,7],[1,10],[2,4],[2,7,11],[3,8],[3,10],[5,9],[5,11],[6,9]],[[0,4,8],[0,6],[1,7],[1,10],[2,5],[2,8],[3,6,11],[3,9],[4,10],[5,11],[7,9]],[[0,4,8],[0,6],[1,7],[1,10],[2,5],[2,8],[3,6,11],[3,9],[4,11],[5,10],[7,9]],[[0,4,8],[0,6],[1,7],[1,10],[2,5],[2,8],[3,7,11],[3,9],[4,10],[5,11],[6,9]],[[0,4,8],[0,6],[1,7],[1,10],[2,5],[2,9],[3,6,11],[3,8],[4,11],[5,10],[7,9]]]
lemma hI:n5 7 6 false [] false [0,6,10]=[]:=by decide +kernel
lemma hJ:n5 7 6 false [] false [1,5,9]=[]:=by decide +kernel
lemma hK:n5 7 6 false [] false [1,5,10]=[]:=by decide +kernel
lemma hO:n5 7 6 false [] false [1,6,10]=[]:=by decide +kernel
lemma hQ:n5 6 6 false [] false [0,6,10]=[]:=by decide +kernel
lemma hR:n5 6 6 false [] false [1,5,9]=[]:=by decide +kernel
lemma hW:n5 6 6 false [] false [1,5,10]=[]:=by decide +kernel
lemma hZ:n5 6 6 false [] false [1,6,10]=[]:=by decide +kernel
lemma iA:(n5 6 5 false [4,5] true [0,6,10]).all (fun H=>c3 H 0==4||c3 H 1==4||c3 H 2==4)=true:=by decide +kernel
lemma iB:(n5 6 5 false [4,5] true [1,5,9]).all (fun H=>c3 H 0==4||c3 H 1==4||c3 H 2==4)=true:=by decide +kernel
lemma iC:(n5 6 5 false [4,5] true [1,5,10]).all (fun H=>c3 H 0==4||c3 H 1==4||c3 H 2==4)=true:=by decide +kernel
lemma iD:(n5 6 5 false [4,5] true [1,6,10]).all (fun H=>c3 H 0==4||c3 H 1==4||c3 H 2==4)=true:=by decide +kernel
lemma iE:(n5 5 4 false [3,4] true [0,6,10]).all (fun H=>c3 H 0==3||c3 H 1==3||c3 H 2==3)=true:=by decide +kernel
lemma iF:(n5 5 4 false [3,4] true [1,5,9]).all (fun H=>c3 H 0==3||c3 H 1==3||c3 H 2==3)=true:=by decide +kernel
lemma iG:(n5 5 4 false [3,4] true [1,5,10]).all (fun H=>c3 H 0==3||c3 H 1==3||c3 H 2==3)=true:=by decide +kernel
lemma iH:(n5 5 4 false [3,4] true [1,6,10]).all (fun H=>c3 H 0==3||c3 H 1==3||c3 H 2==3)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iI:t5 m0 (n5 6 4 false [4,5] true [0,6,10]) [563,2390,2280,15,15,108,478,561,2612,2280,13,476,2920,194,2140,1161,2580,2920,1098,2192,13,561,2388,2282,13,114,2344,2196,13,110,563,2076,561,2068,2676,1634,1825,2820,2280,706]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iJ:t5 m0 (n5 6 4 false [4,5] true [1,5,9]) [341,341,1109,1920,1941,1088,320,320,191,191,383,1151,191,2261,1130,704,2304,810,341,1471,810,746,159,746,383,1429,2346,768,181,704,768,704,341,1109,149,149,1088,746,149,2303,2240,170,725,1151,170,170,1130,362,767,831,767,138,831,2325,1450,320,149,149,1429,1600,725,160,725,789,1408,362,789,2367,767,1109,2282,128,1088,320,128,128,1621,1408,128,128]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iK:t5 m0 (n5 6 4 false [4,5] true [1,5,10]) [122,127,808,736,543,138,535,128,352,2582,1561,399,95,1830,2857,128,79,1830,1561,128,117,112,746,802,541,138,533,128,85,1836,2851,138,362,2588,1555,389,69,1836,1555,138]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iL:t5 m0 (n5 6 4 false [4,5] true [1,6,10]) [1096,1047,2197,2177,2346,2306,1128,1079,1029,1904,1230,1555,657,68,1888,1029,1226,1555,136,594,136,1228,195,1098,2199,2179,1045,1130,2344,2304,1077,114,2197,2344,590,1553,706,1031,1906,659,70,1031,1890,1553,1224,138,592,261]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iM:t5 cU (n5 5 3 false [3,4] true [0,6,10]) [1536,1536,1024,1024,1426,1924,1546,1056,1920,1410,1924,716,712,2280,2772,240,208,1538,1024,1056,1058,1544,1926,1424,1536,1026,1544,844,836,2388,1920,1920,1408,1408,2920,368,352,1922,1408,1424]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iN:t5 cU (n5 5 3 false [3,4] true [1,5,9]) []=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iO:t5 cU (n5 5 3 false [3,4] true [1,5,10]) [2501,2501,965,965,2240,2240,704,704]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iP:t5 cU (n5 5 3 false [3,4] true [1,6,10]) [544,389,2058,544,716,2281,2772,241,2963,389,2050,544,2048,2945,2947,389,913,8,2439,913,845,2388,2921,368,2594,8,2435,913,2433,2560,2562,8]=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iQ:t5 eM (n5 5 2 true [2,3,4] true [2,6,10]) [2048,960,960,976,960,980,2513,980,2513,976,3028,976,2004,1984,1066,2513,2497,2000,2000,1032,1032,1064,1064,1064,1984,2058,1493,1493,960,1493,976,1493,960,1493,3024,3024,980,964,1026,2004,1984,1058,1024,1024,1473,2048,1473,2048,1473,2048,42,2058,2050,965,965,965,1538,3008,964,1536,1536,1536,961,3029,3029,2056,1578,1578,40,1578,2048,2048,42,2080,965,42,42,42,42,42,2512,2001,2512,3008,3025,1034,42,1066,1066,1985,10,3012,42,40,8,3008,3025,40,8,1064,1064,8,8,8,8,8,960,960,960,1472,1472,1472,1472,1472,1472,2568,34,34,965,1492,34,981,2090,1985,981,1538,3008,1536,1536,1536,2568,961,977,1989,1472,3029,2570,2056,2088,1985,0,1578,2570,32,2005,1989,1578,2058,32,1472,965,1472,981,2090,965,2090,981,981,1538,3008,0,0,1536,1536,34,34,2,2,3008,34,1026,1026,1026,1058,34,34,0,0,1024,1024,0,0,0,0,0,0,0,0]=true:=by decide +kernel
lemma gB (H:List (List Nat)) (A:nI 7 6 H):False:=by
 obtain⟨_,q,m,H',_,o,r⟩:=n9 7 6 (by omega) H A
 have e:=j9 (by omega) false [] false q
  (by simp at m ⊢;tauto) (by simp) o (by simp) r
 simp only[A1,A6,D8] at m;rcases m with rfl|rfl|rfl|rfl
 . rw[hI] at e;cases e
 . rw[hJ] at e;cases e
 . rw[hK] at e;cases e
 . rw[hO] at e;cases e
lemma gC (H:List (List Nat)) (A:nI 6 6 H):False:=by
 obtain⟨_,q,m,H',_,o,r⟩:=n9 6 6 (by omega) H A
 have e:=j9 (by omega) false [] false q
  (by simp at m ⊢;tauto) (by simp) o (by simp) r
 simp only[A1,A6,D8] at m;rcases m with rfl|rfl|rfl|rfl
 . rw[hQ] at e;cases e
 . rw[hR] at e;cases e
 . rw[hW] at e;cases e
 . rw[hZ] at e;cases e
lemma n7 {t n3:Nat} {H H':List (List Nat)} {A:nG} {k:Nat}
  (E:nI t n3 H) (F:H'.Perm (e5 A H))
  (h:(c3 H' 0==k||c3 H' 1==k||c3 H' 2==k)=true):
  ∃br<3,c3 H br=k:=by
 simp only[G2,E3] at h
 have o:∃br'<3,c3 H' br'=k:=by
  rcases h with (C|h1)|h2
  . exact⟨0,by omega,C⟩
  . exact⟨1,by omega,h1⟩
  . exact⟨2,by omega,h2⟩
 obtain⟨br',e,r⟩:=o;let q:=b6 (x9 A.bperm) br';have m:q<3:=k4 _ br' e;refine⟨q,m,?_⟩;rw[<-cT A E.validW q m,l7 _ br' e,<- eJ F br',r]
lemma gD (H:List (List Nat)) (o:j5 6 5 [4,5] H):
  ∃br<3,c3 H br=4:=by
 obtain⟨C,E,m,H',r,A,F⟩:=n9 6 5 (by omega) H o.1;have q:j5 6 5 [4,5] H':=(p5 C o).perm r.symm
 have e:=j9 (by omega) false [4,5] true E
  (by simp at m ⊢;tauto) (by simp) A (fun _=>q.2) F
 simp only[A1,A6,D8] at m;rcases m with rfl|rfl|rfl|rfl
 . exact n7 o.1 r (E0.mp iA H' e)
 . exact n7 o.1 r (E0.mp iB H' e)
 . exact n7 o.1 r (E0.mp iC H' e)
 . exact n7 o.1 r (E0.mp iD H' e)
lemma gE (H:List (List Nat)) (o:j5 5 4 [3,4] H):
  ∃br<3,c3 H br=3:=by
 obtain⟨C,E,m,H',r,A,F⟩:=n9 5 4 (by omega) H o.1;have q:j5 5 4 [3,4] H':=(p5 C o).perm r.symm
 have e:=j9 (by omega) false [3,4] true E
  (by simp at m ⊢;tauto) (by simp) A (fun _=>q.2) F
 simp only[A1,A6,D8] at m;rcases m with rfl|rfl|rfl|rfl
 . exact n7 o.1 r (E0.mp iE H' e)
 . exact n7 o.1 r (E0.mp iF H' e)
 . exact n7 o.1 r (E0.mp iG H' e)
 . exact n7 o.1 r (E0.mp iH H' e)
lemma q9 {t n3:Nat} {e:List (List (List Nat))}
  {H H':List (List Nat)} {o m:nG}
  (A:nI t n3 H) (C:H'.Perm (e5 o H)) (E:e5 m H'∈e):
  ∃π:nG,e5 π H∈e:=by
 refine⟨f8 m o,?_⟩;rw[<-W3 m o H (fun w q x r=>b8 (A.validW w q) r)];rwa[<-dH m C]
lemma gF (H:List (List Nat)) (r:j5 6 4 [4,5] H):
  ∃π:nG,e5 π H∈m0:=by
 obtain⟨E,I,o,H',C,F,J⟩:=n9 6 4 (by omega) H r.1;have A:j5 6 4 [4,5] H':=(p5 E r).perm C.symm
 have m:=j9 (by omega) false [4,5] true I
  (by simp at o ⊢;tauto) (by simp) F (fun _=>A.2) J
 simp only[A1,A6,D8] at o;rcases o with rfl|rfl|rfl|rfl
 . obtain⟨q,e⟩:=i5 iI H' m;exact q9 r.1 C e
 . obtain⟨q,e⟩:=i5 iJ H' m;exact q9 r.1 C e
 . obtain⟨q,e⟩:=i5 iK H' m;exact q9 r.1 C e
 . obtain⟨q,e⟩:=i5 iL H' m;exact q9 r.1 C e
lemma gG (H:List (List Nat)) (r:j5 5 3 [3,4] H):
  ∃π:nG,e5 π H∈cU:=by
 obtain⟨E,I,o,H',C,F,J⟩:=n9 5 3 (by omega) H r.1;have A:j5 5 3 [3,4] H':=(p5 E r).perm C.symm
 have m:=j9 (by omega) false [3,4] true I
  (by simp at o ⊢;tauto) (by simp) F (fun _=>A.2) J
 simp only[A1,A6,D8] at o;rcases o with rfl|rfl|rfl|rfl
 . obtain⟨q,e⟩:=i5 iM H' m;exact q9 r.1 C e
 . obtain⟨q,e⟩:=i5 iN H' m;exact q9 r.1 C e
 . obtain⟨q,e⟩:=i5 iO H' m;exact q9 r.1 C e
 . obtain⟨q,e⟩:=i5 iP H' m;exact q9 r.1 C e
lemma gH (H:List (List Nat)) (A:j5 5 2 [2,3,4] H):
  ∃π:nG,e5 π H∈eM:=by
 obtain⟨o,H',C,q,E⟩:=dA H A.1;have e:j5 5 2 [2,3,4] H':=(p5 o A).perm C.symm
 have m:=j9 (by omega) true [2,3,4] true [2,6,10]
  (by simp) (fun _=>rfl) q (fun _=>e.2) E
 obtain⟨F,r⟩:=i5 iQ H' m;exact q9 A.1 C r
end N5
namespace N6
open SimpleGraph OMA.S_arxiv_2401_08271 N1 N3 N4 N5
section
open scoped Classical
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
def d4 {v0:Fin v} (T:nF G v0) (w:Fin v):List Nat :=
 (List.range 12).filter (fun x=>if hx:x<12 then decide (G.Adj (T.b3 ⟨x,hx⟩) w) else false)
lemma a9 {v0:Fin v} (T:nF G v0) {w:Fin v} {x:Nat}:
  x∈d4 T w↔∃hx:x<12,⟨x,hx⟩∈a8 T w:=by
 unfold d4;rw[C3,E7];constructor
 . rintro⟨hx,e⟩;rw[E6 hx,B6] at e;exact⟨hx,a5.mpr e⟩
 . rintro⟨hx,m⟩;exact⟨hx,by rw[E6 hx,B6];exact a5.mp m⟩
lemma p7 {v0:Fin v} (T:nF G v0) (w:Fin v):
  (d4 T w).Pairwise (· < ·):=
 List.Pairwise.filter _ List.pairwise_lt_range
lemma o6 {v0:Fin v} (T:nF G v0) (w:Fin v):
  (d4 T w).length=(a8 T w).card:=by
 have m:(d4 T w).Nodup:=(p7 T w).imp (fun h=>by omega);rw[<-I5 m];refine K8 (fun x e=>⟨x,(a9 T).mp (B9.mp e) |>.1⟩) ?_ ?_ ?_
 . intro x e;exact ((a9 T).mp (B9.mp e)).2
 . intro x1 _ x2 _ h;exact A7 Fin.val h
 . intro x e;exact⟨x.val,B9.mpr ((a9 T).mpr ⟨x.isLt,e⟩),A9 rfl⟩
lemma aX {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
   {w:Fin v} (V:w∈d2 T):c7 (d4 T w)=true:=by
 have A:w∈d6 T:=(A0.mp V).1;have R:2<=(a8 T w).card:=(A0.mp V).2;have U:(a8 T w).card<=3:=(g4 hE T A).2;have C:=o6 T w;have e:=p7 T w
 have F:∀a b:Nat,a∈d4 T w->b∈d4 T w->a<b->a/4<b/4:=by
   intro a b Z hb a0;obtain⟨L,P⟩:=(a9 T).mp Z;obtain⟨E,Q⟩:=(a9 T).mp hb
   have N:(⟨a,L⟩:Fin 12)≠⟨b,E⟩:=fun h=>by have:=A7 Fin.val h;dsimp at this;omega
   have o:=f3 hE T A P Q N;dsimp at o;omega
 rcases hl:d4 T w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try (rw[hl] at C;simp at C;omega)
 . have q:x0∈d4 T w :=(by rw[hl];simp);have m:x1∈d4 T w :=(by rw[hl];simp);have W:x0<12:=((a9 T).mp q).1;have X:x1<12:=((a9 T).mp m).1;have I:x0<x1 :=(by rw[hl] at e;exact (D1.mp e).1 x1 A3);have J:=F x0 x1 q m I;unfold c7 i8 g0 j7 j8
   have r:(x0<4/\4<=x1/\x1<8)\/(x0<4/\8<=x1/\x1<12) \/
    (4<=x0/\x0<8/\8<=x1/\x1<12):=by omega
   rcases r with⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c,d⟩ <;> simp[a,b,c] <;> omega
 . have q:x0∈d4 T w :=(by rw[hl];simp);have m:x1∈d4 T w :=(by rw[hl];simp);have K:x2∈d4 T w :=(by rw[hl];simp);have Y:x2<12:=((a9 T).mp K).1;rw[hl] at e;have I:x0<x1:=(D1.mp e).1 x1 A3;have O:x1<x2:=(D1.mp (D1.mp e).2).1 x2 A3;have J:=F x0 x1 q m I;have E:=F x1 x2 m K O;unfold c7 i8;simp;omega
lemma bJ {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0):
  V0 (d4 T) (d2 T:Set (Fin v)):=by
 intro O J r K A;by_contra C;have e:O∈d2 T:=J;have q:r∈d2 T:=K;have m:=(A0.mp e).1;have o:=(A0.mp q).1;have N:=(A0.mp e).2;obtain⟨x,P,y,Q,L⟩:=Q1.mp (by omega:1<(a8 T O).card);have E:x∈a8 T r :=(by have F:x.val∈d4 T r:=A▸(a9 T).mpr ⟨x.isLt,P⟩;exact ((a9 T).mp F).2);have I:y∈a8 T r :=(by have F:y.val∈d4 T r:=A▸(a9 T).mpr ⟨y.isLt,Q⟩;exact ((a9 T).mp F).2);exact L (X9 hE T m o C P Q E I rfl)
noncomputable def c5 {v0:Fin v} (T:nF G v0):List (List Nat):=
 Y3 ((d2 T).toList.map (d4 T))
lemma k5 {v0:Fin v} (T:nF G v0):
  (c5 T).Perm ((d2 T).toList.map (d4 T)):=
 d7 _
lemma p3 {v0:Fin v} (T:nF G v0) (y:Fin 12) (s:Fin 6):
  f7 (c5 T) y.val s.val=true↔h9 T y s:=by
 rw[n1 (k5 T)];unfold f7 h9 d9;simp only[F1,D3,F2,C6,D9,E3];constructor
 . rintro⟨_,⟨w,r,rfl⟩,A,u,C,e⟩;obtain⟨_,m⟩:=(a9 T).mp A;obtain⟨q,o⟩:=(a9 T).mp C;exact⟨w,r,m,⟨u,q⟩,o,e⟩
 . rintro⟨w,r,m,u,o,e⟩;exact⟨d4 T w,⟨w,r,rfl⟩,(a9 T).mpr ⟨y.isLt,m⟩,u.val,(a9 T).mpr ⟨u.isLt,o⟩,e⟩
lemma aA {v0:Fin v} (T:nF G v0) (br:Fin 3):
  c3 (c5 T) br.val=eQ T br /\
  ca (c5 T) br.val=fV T br /\
  cb (c5 T) br.val=fW T br:=by
 have e:∀(p1 p2:Bool),((List.range 12).filter (fun y=>y/4 !=br.val&&(f7 (c5 T) y (2*br.val)==p1)&&(f7 (c5 T) y (2*br.val+1)==p2))).length =
    (Finset.univ.filter (fun y:Fin 12=>y.val/4≠br.val/\(h9 T y ⟨2*br.val,by omega⟩↔p1=true)/\(h9 T y ⟨2*br.val+1,by omega⟩↔p2=true))).card:=by
  intro p1 p2
  have r:((List.range 12).filter (fun y=>y/4 !=br.val&&(f7 (c5 T) y (2*br.val)==p1)&&(f7 (c5 T) y (2*br.val+1)==p2))).Nodup :=
    O1.filter _
  rw[<-I5 r];refine K8 (fun y o=>⟨y,E7.mp (C3.mp (B9.mp o)).1⟩) ?_ ?_ ?_
  . intro y o;have A:=C3.mp (B9.mp o);have m:=E7.mp A.1;have q:=A.2;simp only[C6,P1,E3] at q;rw[A0];refine⟨A5 _,q.1.1,?_,?_⟩
    . rw[<-p3 T ⟨y,m⟩ ⟨2*br.val,by omega⟩,q.1.2]
    . rw[<-p3 T ⟨y,m⟩ ⟨2*br.val+1,by omega⟩,q.2]
  . intro C _ E _ h;exact A7 Fin.val h
  . intro y o;simp only[A0,A5,J9] at o;refine⟨y.val,B9.mpr (C3.mpr ⟨E7.mpr y.isLt,?_⟩),A9 rfl⟩;simp only[C6,P1,E3];refine⟨⟨o.1,?_⟩,?_⟩
    . exact H9.mpr (by rw[p3 T y ⟨2*br.val,by omega⟩];exact o.2.1)
    . exact H9.mpr (by rw[p3 T y ⟨2*br.val+1,by omega⟩];exact o.2.2)
 refine⟨?_,?_,?_⟩
 . have h:=e true true;unfold c3 eQ;simpa using h
 . have h:=e true false;unfold ca fV;simpa using h
 . have h:=e false true;unfold cb fW;simpa using h
lemma p8 {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0):
  nI t (j6 T).card (c5 T):=by
 set L:=(d2 T).toList.map (d4 T)
 suffices hL:nI t (j6 T).card L from hL.perm (k5 T).symm
 have R:(d2 T).toList.Nodup:=O0 _;have U:L.Nodup :=(by rw[M8 R];intro w1 F w2 I Z;exact bJ hE T (F2.mp F) (F2.mp I) Z);have b5:∀w∈L,c7 w=true :=(by intro w o;obtain⟨u,hu,rfl⟩:=D3.mp o;exact aX hE T (F2.mp hu))
 have e:∀(P:List Nat->Bool) (Q:Fin v->Prop),(∀w∈d2 T,P (d4 T w)=true↔Q w)->(L.filter P).length=((d2 T).filter Q).card:=by
  intro P Q e1;dsimp only[L];rw[K7,J7];have c0:((d2 T).toList.filter (P ∘ d4 T)).Nodup:=R.filter _;rw[<-I5 c0]
  congr 1;ext w
  simp only[B9,C3,F2,Function.comp_apply,A0];exact⟨fun ⟨o,hp⟩=>⟨o,(e1 w o).mp hp⟩,fun ⟨o,hq⟩=>⟨o,(e1 w o).mpr hq⟩⟩
 have m:∀(a b:Fin 3) (P:List Nat->Bool),(∀w:List Nat,c7 w=true->(P w=true↔w.length=2/\(∃x∈w,x/4=a.val)/\(∃y∈w,y/4=b.val)))->(L.filter P).length=(g1 T a b).card:=by
  intro a b P hP;rw[e P (fun w=>(a8 T w).card=2/\c6 T w a/\c6 T w b)]
  . apply A7 Finset.card;ext w;simp only[A0,d2,g1];constructor
    . rintro⟨⟨J,_⟩,q,ha,W⟩;exact⟨J,q,ha,W⟩
    . rintro⟨J,q,ha,W⟩;exact⟨⟨J,by omega⟩,q,ha,W⟩
  . intro w o;rw[hP (d4 T w) (aX hE T o),o6 T w];constructor
    . rintro⟨q,⟨x,K,a0⟩,⟨y,hy,a1⟩⟩;obtain⟨A,r⟩:=(a9 T).mp K;obtain⟨X,N⟩:=(a9 T).mp hy;exact⟨q,⟨⟨x,A⟩,r,a0⟩,⟨⟨y,X⟩,N,a1⟩⟩
    . rintro⟨q,⟨x,r,a0⟩,⟨y,N,a1⟩⟩;exact⟨q,⟨x.val,(a9 T).mpr ⟨x.isLt,r⟩,a0⟩,⟨y.val,(a9 T).mpr ⟨y.isLt,N⟩,a1⟩⟩
 refine⟨(dN hE T).2,b5,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .
  rw[e i8 (fun w=>(a8 T w).card=3)]
  . apply A7 Finset.card;ext w;simp only[A0,d2,j6];exact⟨fun ⟨⟨h,_⟩,h3⟩=>⟨h,h3⟩,fun ⟨h,h3⟩=>⟨⟨h,by omega⟩,h3⟩⟩
  . intro w o;have hv:=aX hE T o;rw[<-o6 T w]
    rcases hl:d4 T w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;>
      rw[hl] at hv <;> try (simp[c7,i8,g0,j7,j8] at hv)
    . simp[i8]
    . exact⟨fun _=>rfl,fun _=>by unfold i8;simp[hv]⟩
 .
  have h:=m 0 1 g0 (fun w o=>by
    have hp:=d8 o
    rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try (simp at hp)
    . unfold g0;simp only[D7,I3,J9,C6,
       B6,A1,A6,D8]
      have c1:=hp.2;have C:=hp.1.1;have E:=hp.1.2;constructor
      . rintro⟨⟨h0,h1⟩,h2⟩;exact⟨⟨x0,B8 rfl,by omega⟩,⟨x1,B7 rfl,by omega⟩⟩
      . rintro⟨⟨a,rfl|rfl,ha⟩,⟨b,rfl|rfl,W⟩⟩ <;> omega
    . simp[g0])
  have q3:=e9 hE T (by decide:(0:Fin 3)≠1);rw[h];omega
 .
  have h:=m 0 2 j7 (fun w o=>by
    have hp:=d8 o
    rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try (simp at hp)
    . unfold j7;simp only[D7,I3,J9,C6,
       B6,A1,A6,D8]
      have c1:=hp.2;have C:=hp.1.1;have E:=hp.1.2;constructor
      . rintro⟨⟨h0,h1⟩,h2⟩;exact⟨⟨x0,B8 rfl,by omega⟩,⟨x1,B7 rfl,by omega⟩⟩
      . rintro⟨⟨a,rfl|rfl,ha⟩,⟨b,rfl|rfl,W⟩⟩ <;> omega
    . simp[j7])
  have q4:=e9 hE T (by decide:(0:Fin 3)≠2);rw[h];omega
 .
  have h:=m 1 2 j8 (fun w o=>by
    have hp:=d8 o
    rcases w with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩ <;> try (simp at hp)
    . unfold j8;simp only[D7,I3,J9,C6,
       B6,A1,A6,D8]
      have c1:=hp.2;have C:=hp.1.1;have E:=hp.1.2;constructor
      . rintro⟨⟨⟨h0,h1⟩,h2⟩,h3⟩;exact⟨⟨x0,B8 rfl,by omega⟩,⟨x1,B7 rfl,by omega⟩⟩
      . rintro⟨⟨a,rfl|rfl,ha⟩,⟨b,rfl|rfl,W⟩⟩ <;> omega
    . simp[j8])
  have c2:=e9 hE T (by decide:(1:Fin 3)≠2);rw[h];omega
 .
  intro x K;unfold m5;rw[e (fun w=>w.contains x) (fun w=>⟨x,K⟩∈a8 T w)]
  . have d0:(d2 T).filter (fun w=>⟨x,K⟩∈a8 T w)⊆l8 T ⟨x,K⟩:=by
      intro w o;rw[A0] at o;exact A0.mpr ⟨(A0.mp o.1).1,a5.mp o.2⟩
    have i0:=(C8 d0).trans_eq (r8 hE T ⟨x,K⟩)
    convert i0
  . intro w _;rw[D9,a9];exact⟨fun ⟨_,hm⟩=>hm,fun hm=>⟨K,hm⟩⟩
 .
  intro s hs;unfold X6;rw[L7]
  have O:(d2 T).toList.map ((fun w=>if w.any (fun x=>x/2==s) then w.length-1 else 0) ∘ d4 T) =
      (d2 T).toList.map (fun w=>if d9 T w ⟨s,hs⟩ then (a8 T w).card-1 else 0):=by
    apply E8;intro w _;simp only[Function.comp_apply,o6 T w]
    have V:(d4 T w).any (fun x=>x/2==s)=true↔d9 T w ⟨s,hs⟩:=by
      rw[F1];unfold d9;constructor
      . rintro⟨x,K,a2⟩;obtain⟨A,r⟩:=(a9 T).mp K;exact⟨⟨x,A⟩,r,E3.mp a2⟩
      . rintro⟨x,r,a2⟩;exact⟨x.val,(a9 T).mpr ⟨x.isLt,r⟩,E3.mpr a2⟩
    by_cases ht:d9 T w ⟨s,hs⟩
    . rw[K3 (V.mpr ht),K3 ht]
    . have hf:(d4 T w).any (fun x=>x/2==s)=false:=by
       cases W:(d4 T w).any (fun x=>x/2==s);rfl;exact (ht (V.mp W)).elim
      rw[G1 (by simp[hf]),G1 ht]
  rw[O,<- dE hE T ⟨s,hs⟩];rw[<-Multiset.sum_coe,<- Multiset.map_coe,Finset.coe_toList];rfl
 .
  rw[t3 U];intro u1 a3 u2 b0 i1 x K y hy i2 x' i3 y' j0 hs Z;obtain⟨w1,F,rfl⟩:=D3.mp a3;obtain⟨w2,I,rfl⟩:=D3.mp b0;have d1:w1≠w2:=fun h=>i1 (by rw[h]);obtain⟨A,r⟩:=(a9 T).mp K;obtain⟨X,N⟩:=(a9 T).mp hy;obtain⟨p0,e2⟩:=(a9 T).mp i3;obtain⟨p1,e3⟩:=(a9 T).mp j0;subst Z;exact i2 (A7 Fin.val (X9 hE T (A0.mp (F2.mp F)).1 (A0.mp (F2.mp I)).1 d1 r N e2 e3 hs))
 .
  rw[y4 U];intro u1 a3 u2 b0 u3 j1 c2 j2 j3 a b c k0 k1 k2 k3 m1 m2 q m3 n2;obtain⟨w1,F,rfl⟩:=D3.mp a3;obtain⟨w2,I,rfl⟩:=D3.mp b0;obtain⟨w3,p2,rfl⟩:=D3.mp j1;obtain⟨q0,f1⟩:=(a9 T).mp k3;obtain⟨q1,f2⟩:=(a9 T).mp m1;obtain⟨_,h4⟩:=(a9 T).mp m2;obtain⟨q2,h5⟩:=(a9 T).mp q;obtain⟨_,h6⟩:=(a9 T).mp m3;obtain⟨_,h7⟩:=(a9 T).mp n2
  exact hF hE T
    (A0.mp (F2.mp F)).1
    (A0.mp (F2.mp I)).1
    (A0.mp (F2.mp p2)).1
    (fun h=>c2 (by rw[h])) (fun h=>j3 (by rw[h])) (fun h=>j2 (by rw[h]))
    (fun h=>k0 (A7 Fin.val h)) (fun h=>k2 (A7 Fin.val h)) (fun h=>k1 (A7 Fin.val h))
    f1 f2 h4 h5 h6 h7
 .
  intro br b4;rw[<-eJ (k5 T) br,<- fX (k5 T) br,<- fY (k5 T) br];have Y:=aA T ⟨br,b4⟩;rw[Y.1,Y.2.1,Y.2.2];obtain⟨T'⟩:=s9 hE (by omega) (T.b1 ⟨br,b4⟩);have e0:=Y6 hE T ⟨br,b4⟩ T';exact⟨e0.2.1,e0.2.2⟩
def f6 {v0:Fin v} (T:nF G v0) (o:nG):nF G v0 where
 b1 i:=T.b1 ⟨b6 (m6 o).bperm i.val,k4 _ _ i.isLt⟩
 b2 s:=T.b2 ⟨b7 (m6 o) (2*s.val)/2,by
  have:=e4 (m6 o) (2*s.val) (by omega);omega⟩
 b3 x:=T.b3 ⟨b7 (m6 o) x.val,e4 _ _ x.isLt⟩
 adj01 i:=T.adj01 _
 adj12 s:=by
  have h:=T.adj12 ⟨b7 (m6 o) (2*s.val)/2,by
    have:=e4 (m6 o) (2*s.val) (by omega);omega⟩
  have A:(⟨b7 (m6 o) (2*s.val)/2/2,by
      have:=e4 (m6 o) (2*s.val) (by omega);omega⟩:Fin 3)=⟨b6 (m6 o).bperm (s.val/2),k4 _ _ (by omega)⟩:=by
    apply A9;dsimp;rw[show b7 (m6 o) (2*s.val)/2/2=b7 (m6 o) (2*s.val)/4 by omega,l0]
    congr 1;omega
  rwa[A] at h
 adj23 x:=by
  have h:=T.adj23 ⟨b7 (m6 o) x.val,e4 _ _ x.isLt⟩
  have A:(⟨b7 (m6 o) x.val/2,by
      have:=e4 (m6 o) x.val x.isLt;omega⟩:Fin 6)=⟨b7 (m6 o) (2*(x.val/2))/2,by
      have:=e4 (m6 o) (2*(x.val/2)) (by omega);omega⟩:=by
    apply A9;dsimp;exact (n8 (m6 o) x.isLt (by omega)).mpr (by omega)
  rwa[A] at h
 vert_inj:=by
  let ι:=m6 o
  let e:Fin 22->Fin 22:=fun i =>
    if h0:i.val=0 then ⟨0,by omega⟩
    else if h1:i.val<4 then ⟨1+b6 ι.bperm (i.val-1),by
      have:=k4 ι.bperm (i.val-1) (by omega);omega⟩
    else if h2:i.val<10 then ⟨4+b7 ι (2*(i.val-4))/2,by
      have:=e4 ι (2*(i.val-4)) (by omega);omega⟩
    else ⟨10+b7 ι (i.val-10),by
      have:=e4 ι (i.val-10) (by omega);omega⟩
  have E:∀i:Fin 22,(if hi0:i.val=0 then v0
       else if hi1:i.val<4 then T.b1 ⟨b6 ι.bperm (i.val-1),k4 _ _ (by omega)⟩
       else if hi2:i.val<10 then T.b2 ⟨b7 ι (2*(i.val-4))/2,by
         have:=e4 ι (2*(i.val-4)) (by omega);omega⟩
       else T.b3 ⟨b7 ι (i.val-10),e4 _ _ (by omega)⟩)=T.vert (e i):=by
    intro i;dsimp only[e];by_cases h0:i.val=0
    . rw[E6 h0,E6 h0];exact T.lV.symm
    by_cases h1:i.val<4
    . rw[E2 h0,E2 h0,E6 h1,E6 h1];exact (T.mB ⟨b6 ι.bperm (i.val-1),k4 _ _ (by omega)⟩).symm
    by_cases h2:i.val<10
    . rw[E2 h0,E2 h0,E2 h1,E2 h1,E6 h2,E6 h2]
      exact (T.mC ⟨b7 ι (2*(i.val-4))/2,by
        have:=e4 ι (2*(i.val-4)) (by omega);omega⟩).symm
    . rw[E2 h0,E2 h0,E2 h1,E2 h1,E2 h2,E2 h2];exact (T.mD ⟨b7 ι (i.val-10),e4 _ _ (by omega)⟩).symm
  have r:∀k:Fin 22,(k.val=0->(e k).val=0)/\(k.val≠0->k.val<4->1<=(e k).val/\(e k).val<4/\(e k).val=1+b6 ι.bperm (k.val-1))/\(¬k.val<4->k.val<10->4<=(e k).val/\(e k).val<10/\(e k).val=4+b7 ι (2*(k.val-4))/2)/\(¬k.val<10->10<=(e k).val/\(e k).val<22/\(e k).val=10+b7 ι (k.val-10)):=by
    intro k;refine⟨fun h0=>by dsimp only[e];rw[E6 h0],fun h0 h1=>?_,fun h1 h2=>?_,fun h2=>?_⟩
    . have J:=k4 ι.bperm (k.val-1) (by omega);have A:(e k).val=1+b6 ι.bperm (k.val-1):=(by dsimp only[e];rw[E2 h0,E6 h1]);omega
    . have I:=e4 ι (2*(k.val-4)) (by omega);have A:(e k).val=4+b7 ι (2*(k.val-4))/2 :=(by dsimp only[e];rw[E2 (by omega),E2 h1,E6 h2]);omega
    . have I:=e4 ι (k.val-10) (by omega);have A:(e k).val=10+b7 ι (k.val-10):=(by dsimp only[e];rw[E2 (by omega),E2 (by omega),E2 h2]);omega
  intro i j N
  have F:e i=e j:=T.vert_inj (by
    have K:=E i;have L:=E j
    exact K.symm.trans (N.trans L))
  have O:(e i).val=(e j).val:=A7 Fin.val F;have hi:=r i;have hj:=r j
  by_cases hi0:i.val=0 <;> by_cases C:j.val=0
  . exact A9 (by omega)
  . have:=hi.1 hi0;by_cases q:j.val<4
    . have:=hj.2.1 C q;omega
    by_cases m:j.val<10
    . have:=hj.2.2.1 q m;omega
    . have:=hj.2.2.2 m;omega
  . have:=hj.1 C;by_cases hi1:i.val<4
    . have:=hi.2.1 hi0 hi1;omega
    by_cases hi2:i.val<10
    . have:=hi.2.2.1 hi1 hi2;omega
    . have:=hi.2.2.2 hi2;omega
  . by_cases hi1:i.val<4 <;> by_cases q:j.val<4
    . rcases hi.2.1 hi0 hi1 with⟨_,_,I⟩;rcases hj.2.1 C q with⟨_,_,J⟩
      have:=t6 ι.bperm (b1:=i.val-1) (b2:=j.val-1) (by omega) (by omega) (by omega);exact A9 (by omega)
    . have a:=hi.2.1 hi0 hi1;by_cases m:j.val<10
      . have:=hj.2.2.1 q m;omega
      . have:=hj.2.2.2 m;omega
    . have b:=hj.2.1 C q;by_cases hi2:i.val<10
      . have:=hi.2.2.1 hi1 hi2;omega
      . have:=hi.2.2.2 hi2;omega
    . by_cases hi2:i.val<10 <;> by_cases m:j.val<10
      . rcases hi.2.2.1 hi1 hi2 with⟨_,_,I⟩;rcases hj.2.2.1 q m with⟨_,_,J⟩
        have P:=(n8 ι (x:=2*(i.val-4)) (y:=2*(j.val-4)) (by omega) (by omega)).mp (by omega);exact A9 (by omega)
      . have a:=hi.2.2.1 hi1 hi2;have b:=hj.2.2.2 m;omega
      . have a:=hi.2.2.2 hi2;have b:=hj.2.2.1 q m;omega
      . rcases hi.2.2.2 hi2 with⟨_,_,I⟩;rcases hj.2.2.2 m with⟨_,_,J⟩
        have:=s8 ι (x:=i.val-10) (y:=j.val-10) (by omega) (by omega) (by omega);exact A9 (by omega)
lemma fO {v0:Fin v} (T:nF G v0) (e:nG):
  g9 (f6 T e)=g9 T:=by
 have m:g9 (f6 T e)⊆g9 T:=by
  intro z q;obtain⟨i,_,rfl⟩:=A4.mp q;by_cases o:i.val=0
  . have:(f6 T e).vert i=v0 :=(by dsimp[nF.vert];rw[K3 o]);rw[this];exact T.kD
  by_cases h1:i.val<4
  . have:(f6 T e).vert i=(f6 T e).b1 ⟨i.val-1,by omega⟩:=by
     dsimp[nF.vert];rw[G1 o,E6 h1]
    rw[this];exact T.jC _
  by_cases h2:i.val<10
  . have:(f6 T e).vert i=(f6 T e).b2 ⟨i.val-4,by omega⟩:=by
     dsimp[nF.vert];rw[G1 o,E2 h1,E6 h2]
    rw[this];exact T.iW _
  . have:(f6 T e).vert i=(f6 T e).b3 ⟨i.val-10,by omega⟩:=by
     dsimp[nF.vert];rw[G1 o,E2 h1,E2 h2]
    rw[this];exact T.iV _
 exact E5 m (by rw[bO,bO])
lemma fP {v0:Fin v} (T:nF G v0) (e:nG):
   d6 (f6 T e)=d6 T:=by
 ext w
 simp only[a7,fO];constructor
 . rintro⟨o,x,hadj⟩;exact⟨o,⟨b7 (m6 e) x.val,e4 _ _ x.isLt⟩,hadj⟩
 . rintro⟨o,x,hadj⟩;refine⟨o,⟨b7 e x.val,e4 _ _ x.isLt⟩,?_⟩;change G.Adj (T.b3 ⟨b7 (m6 e) (b7 e x.val),_⟩) w
   have m:(⟨b7 (m6 e) (b7 e x.val),e4 _ _ (e4 _ _ x.isLt)⟩:Fin 12)=x :=
    A9 (r3 e x.val x.isLt)
   rwa[m]
lemma dJ {v0:Fin v} (T:nF G v0) (e:nG) (w:Fin v):
   d4 (f6 T e) w=a4 e (d4 T w):=by
 have q:(d4 (f6 T e) w).Nodup:=(p7 _ w).imp (fun h=>by omega);have r:(a4 e (d4 T w)).Nodup :=(by unfold a4;rw[(o3 _).nodup_iff,M8 ((p7 T w).imp (fun h=>by omega))];intro x F y K h;exact s8 e ((a9 T).mp F).1 ((a9 T).mp K).1 h);have A:(d4 (f6 T e) w).Pairwise (· <= ·):=(p7 _ w).imp (fun h=>by omega);have C:(a4 e (d4 T w)).Pairwise (· <= ·):=n4 _;refine l9 ((M5 q r).mpr ?_) A C;intro y;rw[a9,e7];constructor
 . rintro⟨o,I⟩;have hadj:G.Adj ((f6 T e).b3 ⟨y,o⟩) w:=a5.mp I;exact⟨b7 (m6 e) y,(a9 T).mpr ⟨e4 _ _ o,a5.mpr hadj⟩,t9 e y o⟩
 . rintro⟨x,F,rfl⟩;obtain⟨m,J⟩:=(a9 T).mp F;refine⟨e4 e x m,a5.mpr ?_⟩;change G.Adj (T.b3 ⟨b7 (m6 e) (b7 e x),_⟩) w
   have E:(⟨b7 (m6 e) (b7 e x),e4 _ _ (e4 _ _ m)⟩:Fin 12)=⟨x,m⟩ :=
    A9 (r3 e x m)
   rw[E];exact a5.mp J
lemma w9 {v0:Fin v} (T:nF G v0) (e:nG):
  c5 (f6 T e)=e5 e (c5 T):=by
 have o:d2 (f6 T e)=d2 T:=by
  ext w
  simp only[d2,A0,fP];have m:(a8 (f6 T e) w).card=(a8 T w).card :=(by rw[<-o6,<- o6,dJ,t4]);rw[m]
 unfold c5 e5;apply w6
 have r:((d2 (f6 T e)).toList.map (d4 (f6 T e))).Perm
   ((d2 T).toList.map (fun w=>a4 e (d4 T w))):=by
  rw[o]
  have C:(d2 T).toList.map (d4 (f6 T e)) =
    (d2 T).toList.map (fun w=>a4 e (d4 T w)):=
   E8 (fun w _=>dJ T e w)
  rw[C]
 have A:((d2 T).toList.map (fun w=>a4 e (d4 T w))).Perm
   ((Y3 ((d2 T).toList.map (d4 T))).map (a4 e)):=by
  have q:(d2 T).toList.map (fun w=>a4 e (d4 T w)) =
    ((d2 T).toList.map (d4 T)).map (a4 e):=by
   rw[L7];rfl
  rw[q];exact (d7 _).symm.map _
 exact r.trans A
end
section
open scoped Classical
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
def x7 (s:Nat):Nat:=if s%2==0 then s+1 else s-1
def o8 (H:List (List Nat)) (u:Nat):Nat :=
 let e:=x7 (u/2)
 ((H.filter (fun w=>w.contains u)).map (fun w=>((w.filter (fun y=>y !=u)).map (fun y =>
  if f7 H y e then 2 else 1)).sum)).sum
lemma fD {H1 H2:List (List Nat)} (m:H1.Perm H2) (u:Nat):
  o8 H1 u=o8 H2 u:=by
 unfold o8
 have e:∀y,f7 H1 y (x7 (u/2))=f7 H2 y (x7 (u/2)):=
  fun y=>n1 m y _
 simp only[e];exact ((m.filter _).map _).sum_eq
noncomputable def r6 {v0:Fin v} (T:nF G v0):Finset (Fin v):=
 Finset.univ.filter (fun z=>z∉g9 T/\z∉d6 T /\ ∃w∈d6 T,G.Adj w z)
lemma Y4 {e:Type*} (s:Finset e) (f:e->Nat):
  ∑ x∈s,f x=(s.toList.map f).sum:=by
 rw[<-Multiset.sum_coe,<- Multiset.map_coe,Finset.coe_toList];rfl
lemma aY {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  (u:Fin 12):
  let e:Fin 6:=⟨x7 (u.val/2),by unfold x7;split_ifs with h <;> (simp only[E3] at h;omega)⟩
  o8 (c5 T) u.val =
    ∑ y∈(Finset.univ.filter (fun y:Fin 12=>y.val/4≠u.val/4 /\ ∃w∈d2 T,u∈a8 T w/\y∈a8 T w)),(if h9 T y e then 2 else 1):=by
 intro e;rw[fD (k5 T) u.val];unfold o8;dsimp only;rw[K7,L7]
 have q:∀w∈d2 T,(((d4 T w).filter (fun y=>y !=u.val)).map (fun y =>
     if f7 ((d2 T).toList.map (d4 T)) y (x7 (u.val/2)) then 2 else 1)).sum =
    ∑ y∈(a8 T w).erase u,(if h9 T y e then 2 else 1):=by
  intro w _
  have Q:((d4 T w).filter (fun y=>y !=u.val)).Nodup :=
    ((p7 T w).imp (fun h=>by omega)).filter _
  rw[Y4]
  have m:((d4 T w).filter (fun y=>y !=u.val)).Perm
     (((a8 T w).erase u).toList.map Fin.val):=by
    have K:(((a8 T w).erase u).toList.map Fin.val).Nodup :=
     (O0 _).map Fin.val_injective
    rw[M5 Q K];intro y;simp only[C3,P1,D3,F2,D5,a9];constructor
    . rintro⟨⟨N,I⟩,o⟩;exact⟨⟨y,N⟩,⟨fun h=>o (A7 Fin.val h),I⟩,rfl⟩
    . rintro⟨X,⟨o,I⟩,rfl⟩;exact⟨⟨X.isLt,I⟩,fun h=>o (A9 h)⟩
  rw[(m.map _).sum_eq,L7]
  congr 1
  apply E8;intro y Y;simp only[Function.comp_apply];rw[<-n1 (k5 T) y.val e.val];by_cases P:h9 T y e
  . rw[K3 ((p3 T y e).mpr P),K3 P]
  . have W:f7 (c5 T) y.val e.val=false:=by
     cases hb:f7 (c5 T) y.val e.val;rfl;exact (P ((p3 T y e).mp hb)).elim
    rw[G1 (by simp[W]),G1 P]
 have r:(((d2 T).toList.filter ((fun w=>w.contains u.val) ∘ d4 T)).map ((fun w=>((w.filter (fun y=>y !=u.val)).map (fun y =>
     if f7 ((d2 T).toList.map (d4 T)) y (x7 (u.val/2)) then 2 else 1)).sum) ∘ d4 T)).sum =
    ∑ w∈(d2 T).filter (fun w=>u∈a8 T w),∑ y∈(a8 T w).erase u,(if h9 T y e then 2 else 1):=by
  have L:((d2 T).toList.filter ((fun w=>w.contains u.val) ∘ d4 T)).Nodup :=
    (O0 _).filter _
  have m:((d2 T).toList.filter ((fun w=>w.contains u.val) ∘ d4 T)).Perm
     ((d2 T).filter (fun w=>u∈a8 T w)).toList:=by
    rw[M5 L (O0 _)];intro w;simp only[C3,F2,Function.comp_apply,D9,a9,A0];exact⟨fun ⟨hw,_,hm⟩=>⟨hw,hm⟩,fun ⟨hw,hm⟩=>⟨hw,u.isLt,hm⟩⟩
  rw[(m.map _).sum_eq,Y4]
  congr 1
  apply E8;intro w hw;exact q w (A0.mp (F2.mp hw)).1
 rw[r]
 have E:Set.PairwiseDisjoint
    (((d2 T).filter (fun w=>u∈a8 T w)):Set (Fin v))
    (fun w=>(a8 T w).erase u):=by
  intro Z R w2 U o;change Disjoint _ _;rw[K2];intro y J O;rw[D5] at J O;have h1:=A0.mp R;have h2:=A0.mp U;exact J.1 (X9 hE T (A0.mp h1.1).1 (A0.mp h2.1).1 o h1.2 J.2 h2.2 O.2 rfl).symm
 rw[<-Finset.sum_biUnion E]
 congr 1;ext y
 simp only[U4,A0,D5,A5,J9];constructor
 . rintro⟨w,⟨hw,A⟩,V,C⟩;have F:=f3 hE T (A0.mp hw).1 C A V;exact⟨F,w,hw,A,C⟩
 . rintro⟨F,w,hw,A,C⟩;exact⟨w,⟨hw,A⟩,fun h=>F (by rw[h]),C⟩
lemma aB {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
  (u:Fin 12):
  let A:Fin 6:=⟨x7 (u.val/2),by unfold x7;split_ifs with h <;> (simp only[E3] at h;omega)⟩
  o8 (c5 T) u.val<=t /\
  ((∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2)->o8 (c5 T) u.val+((r6 T).filter (fun z=>(∃w1∈d6 T,u∈a8 T w1/\G.Adj w1 z)/\(∃w2∈d6 T,d9 T w2 A/\G.Adj w2 z))).card=t):=by
 intro A;let br:Fin 3:=⟨u.val/4,by omega⟩;let s:Fin 6:=⟨u.val/2,by omega⟩;have s2:s.val/2=br.val :=(by dsimp[s,br];omega)
 have k3:A.val/2=br.val:=by
  dsimp[A,x7,br];split_ifs with h <;> (simp only[E3] at h;omega)
 have q0:s≠A:=by
  intro h;have:=A7 Fin.val h;dsimp[s,A,x7] at this
  split_ifs at this with h0 <;> (simp only[E3] at h0;omega)
 obtain⟨T'⟩:=s9 hE (by omega) (T.b1 br);have v2:G.Adj (T.b1 br) (T.b2 s):=(by have:=T.adj12 s;have e:(⟨s.val/2,by omega⟩:Fin 3)=br:=A9 s2;rwa[e] at this);have q6:G.Adj (T.b1 br) (T.b2 A):=(by have:=T.adj12 A;have e:(⟨A.val/2,by omega⟩:Fin 3)=br:=A9 k3;rwa[e] at this)
 have q1:∀z:Fin v,G.Adj (T.b1 br) z -> ∃k:Fin 3,T'.b1 k=z:=by
  intro z hz;rcases a6 (T'.jT hE) hz with h|h|h
  . exact⟨0,h.symm⟩
  . exact⟨1,h.symm⟩
  . exact⟨2,h.symm⟩
 obtain⟨k0,p1⟩:=q1 v0 (T.adj01 br).symm;obtain⟨k1,j0⟩:=q1 (T.b2 s) v2;obtain⟨k2,p2⟩:=q1 (T.b2 A) q6;have s3:k0≠k1:=fun h=>T.jY s (p1.symm.trans ((A7 T'.b1 h).trans j0));have y0:k0≠k2:=fun h=>T.jY A (p1.symm.trans ((A7 T'.b1 h).trans p2));have t0:k1≠k2:=fun h=>q0 (T.mL (j0.symm.trans ((A7 T'.b1 h).trans p2)))
 have J:∀k:Fin 3,k=k0\/k=k1\/k=k2:=by
  intro k;have h1:k0.val≠k1.val:=fun h=>s3 (A9 h);have h2:k0.val≠k2.val:=fun h=>y0 (A9 h);have h3:k1.val≠k2.val:=fun h=>t0 (A9 h)
  by_cases e0:k=k0;· exact B8 e0
  by_cases e1:k=k1;· exact B7 (B8 e1)
  exact B7 (B7 (A9 (by
    have:k.val≠k0.val:=fun h=>e0 (A9 h)
    have:k.val≠k1.val:=fun h=>e1 (A9 h);omega)))
 have b0:∀s':Fin 6,s'.val/2=k0.val -> ∃j:Fin 3,j≠br/\T'.b2 s'=T.b1 j:=by
  intro s' u4;have hadj:G.Adj v0 (T'.b2 s'):=(by have:=T'.adj12 s';have e:(⟨s'.val/2,by omega⟩:Fin 3)=k0:=A9 u4;rw[e,p1] at this;exact this);have f2:T'.b2 s'≠T.b1 br:=(T'.jY s').symm;rcases a6 (T.jT hE) hadj with h|h|h
  . exact⟨0,fun he=>f2 (h.trans (A7 T.b1 he)),h⟩
  . exact⟨1,fun he=>f2 (h.trans (A7 T.b1 he)),h⟩
  . exact⟨2,fun he=>f2 (h.trans (A7 T.b1 he)),h⟩
 have h4:∀j:Fin 3,j≠br -> ∃s':Fin 6,s'.val/2=k0.val/\T'.b2 s'=T.b1 j:=by
  intro j hj;have hadj:G.Adj (T'.b1 k0) (T.b1 j):=p1.symm▸T.adj01 j;rcases a6 (T'.jB hE k0) hadj with h|h|h
  . exact (T.kU.ne hj h).elim
  . exact⟨⟨2*k0.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*k0.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have b4:∀s':Fin 6,s'.val/2=k1.val -> ∃x:Fin 12,x.val/2=s.val/\T'.b2 s'=T.b3 x:=by
  intro s' u4;have hadj:G.Adj (T.b2 s) (T'.b2 s'):=(by have:=T'.adj12 s';have e:(⟨s'.val/2,by omega⟩:Fin 3)=k1:=A9 u4;rw[e,j0] at this;exact this);have f2:T'.b2 s'≠T.b1 br:=(T'.jY s').symm;rcases a6 (T.jA hE s) hadj with h|h|h
  . have e:(⟨s.val/2,by omega⟩:Fin 3)=br:=A9 s2;rw[e] at h;exact (f2 h).elim
  . exact⟨⟨2*s.val,by omega⟩,by dsimp;omega,h⟩
  . exact⟨⟨2*s.val+1,by omega⟩,by dsimp;omega,h⟩
 have h5:∀x:Fin 12,x.val/2=s.val -> ∃s':Fin 6,s'.val/2=k1.val/\T'.b2 s'=T.b3 x:=by
  intro x hx;have hadj:G.Adj (T'.b1 k1) (T.b3 x):=(by rw[j0];have:=T.adj23 x;have e:(⟨x.val/2,by omega⟩:Fin 6)=s:=A9 hx;rwa[e] at this);rcases a6 (T'.jB hE k1) hadj with h|h|h
  . exact ((T.jF br x).symm h).elim
  . exact⟨⟨2*k1.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*k1.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have b5:∀s':Fin 6,s'.val/2=k2.val -> ∃x:Fin 12,x.val/2=A.val/\T'.b2 s'=T.b3 x:=by
  intro s' u4;have hadj:G.Adj (T.b2 A) (T'.b2 s'):=(by have:=T'.adj12 s';have e:(⟨s'.val/2,by omega⟩:Fin 3)=k2:=A9 u4;rw[e,p2] at this;exact this);have f2:T'.b2 s'≠T.b1 br:=(T'.jY s').symm;rcases a6 (T.jA hE A) hadj with h|h|h
  . have e:(⟨A.val/2,by omega⟩:Fin 3)=br:=A9 k3;rw[e] at h;exact (f2 h).elim
  . exact⟨⟨2*A.val,by omega⟩,by dsimp;omega,h⟩
  . exact⟨⟨2*A.val+1,by omega⟩,by dsimp;omega,h⟩
 have h6:∀x:Fin 12,x.val/2=A.val -> ∃s':Fin 6,s'.val/2=k2.val/\T'.b2 s'=T.b3 x:=by
  intro x hx;have hadj:G.Adj (T'.b1 k2) (T.b3 x):=(by rw[p2];have:=T.adj23 x;have e:(⟨x.val/2,by omega⟩:Fin 6)=A:=A9 hx;rwa[e] at this);rcases a6 (T'.jB hE k2) hadj with h|h|h
  . exact ((T.jF br x).symm h).elim
  . exact⟨⟨2*k2.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*k2.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 obtain⟨I,X,e2⟩:=h5 u rfl
 have c0:∀x':Fin 12,x'.val/4=k0.val -> ∃s0:Fin 6,s0.val/2≠br.val/\T'.b3 x'=T.b2 s0:=by
  intro x' x3;obtain⟨j,hj,L⟩:=b0 ⟨x'.val/2,by omega⟩ (by dsimp;omega);have hadj:G.Adj (T.b1 j) (T'.b3 x'):=L▸T'.adj23 x';have f2:T'.b3 x'≠v0:=fun h=>T'.jF k0 x' (p1.trans h.symm);rcases a6 (T.jB hE j) hadj with h|h|h
  . exact (f2 h).elim
  . exact⟨⟨2*j.val,by omega⟩,fun he=>hj (A9 (by dsimp at he;omega)),h⟩
  . exact⟨⟨2*j.val+1,by omega⟩,fun he=>hj (A9 (by dsimp at he;omega)),h⟩
 have P:∀s0:Fin 6,s0.val/2≠br.val -> ∃x':Fin 12,x'.val/4=k0.val/\T'.b3 x'=T.b2 s0:=by
  intro s0 hs0;obtain⟨s',q3,L⟩:=h4 ⟨s0.val/2,by omega⟩ (fun he=>hs0 (A7 Fin.val he));have hadj:G.Adj (T'.b2 s') (T.b2 s0):=L.symm▸T.adj12 s0;rcases a6 (T'.jA hE s') hadj with h|h|h
  . have hk0':(⟨s'.val/2,by omega⟩:Fin 3)=k0:=A9 q3;rw[hk0',p1] at h;exact ((T.jY s0).symm h).elim
  . exact⟨⟨2*s'.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*s'.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have m1:∀x':Fin 12,x'.val/2=I.val->T'.b3 x'∈d6 T/\u∈a8 T (T'.b3 x'):=(by intro x' x3;have hadj:G.Adj (T.b3 u) (T'.b3 x'):=(by have:=T'.adj23 x';have e:(⟨x'.val/2,by omega⟩:Fin 6)=I:=A9 x3;rw[e,e2] at this;exact this);have c1:T'.b3 x'∉g9 T :=(by intro hm;have e:=T.jQ hE u hadj hm;have hsu:(⟨u.val/2,by omega⟩:Fin 6)=s:=rfl;rw[hsu,<- j0] at e;exact (T'.jF k1 x').symm e);exact⟨a7.mpr ⟨c1,u,hadj⟩,a5.mpr hadj⟩)
 have K:∀w∈d6 T,u∈a8 T w -> ∃x':Fin 12,x'.val/2=I.val/\T'.b3 x'=w:=by
  intro w hw p0;have hadj:G.Adj (T'.b2 I) w:=e2.symm▸a5.mp p0;rcases a6 (T'.jA hE I) hadj with h|h|h
  . have hk1':(⟨I.val/2,by omega⟩:Fin 3)=k1:=A9 X;rw[hk1',j0] at h;exact ((a7.mp hw).1 (h▸T.iW s)).elim
  . exact⟨⟨2*I.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*I.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have m2:∀x':Fin 12,x'.val/4=k1.val->T'.b3 x'∈d6 T/\d9 T (T'.b3 x') s :=(by intro x' x3;obtain⟨x,hx,L⟩:=b4 ⟨x'.val/2,by omega⟩ (by dsimp;omega);have hadj:G.Adj (T.b3 x) (T'.b3 x'):=L▸T'.adj23 x';have c1:T'.b3 x'∉g9 T :=(by intro hm;have e:=T.jQ hE x hadj hm;have y3:(⟨x.val/2,by omega⟩:Fin 6)=s:=A9 hx;rw[y3,<- j0] at e;exact (T'.jF k1 x').symm e);exact⟨a7.mpr ⟨c1,x,hadj⟩,x,a5.mpr hadj,hx⟩);have Q:∀x':Fin 12,x'.val/4=k2.val->T'.b3 x'∈d6 T/\d9 T (T'.b3 x') A :=(by intro x' x3;obtain⟨x,hx,L⟩:=b5 ⟨x'.val/2,by omega⟩ (by dsimp;omega);have hadj:G.Adj (T.b3 x) (T'.b3 x'):=L▸T'.adj23 x';have c1:T'.b3 x'∉g9 T :=(by intro hm;have e:=T.jQ hE x hadj hm;have y3:(⟨x.val/2,by omega⟩:Fin 6)=A:=A9 hx;rw[y3,<- p2] at e;exact (T'.jF k2 x').symm e);exact⟨a7.mpr ⟨c1,x,hadj⟩,x,a5.mpr hadj,hx⟩)
 have R:∀w∈d6 T,d9 T w A -> ∃x':Fin 12,x'.val/4=k2.val/\T'.b3 x'=w:=by
  intro w hw ⟨x,hx,hxopp⟩;obtain⟨s',q3,L⟩:=h6 x hxopp;have hadj:G.Adj (T'.b2 s') w:=L.symm▸a5.mp hx;rcases a6 (T'.jA hE s') hadj with h|h|h
  . have hk2':(⟨s'.val/2,by omega⟩:Fin 3)=k2:=A9 q3;rw[hk2',p2] at h;exact ((a7.mp hw).1 (h▸T.iW A)).elim
  . exact⟨⟨2*s'.val,by omega⟩,by dsimp;omega,h.symm⟩
  . exact⟨⟨2*s'.val+1,by omega⟩,by dsimp;omega,h.symm⟩
 have q7:g9 T'⊆g9 T∪d6 T:=by
  intro z hz;obtain⟨r,_,rfl⟩:=A4.mp hz;rw[G7];by_cases h0:r.val=0
  . left;have:T'.vert r=T.b1 br:=by dsimp[nF.vert];rw[K3 h0]
    rw[this];exact T.jC br
  by_cases h1:r.val<4
  . left;let k:Fin 3:=⟨r.val-1,by omega⟩;have:T'.vert r=T'.b1 k :=(by dsimp[nF.vert];rw[G1 h0,E6 h1]);rw[this];rcases J k with N|N|N
    . rw[N,p1];exact T.kD
    . rw[N,j0];exact T.iW s
    . rw[N,p2];exact T.iW A
  by_cases h2:r.val<10
  . left;let s':Fin 6:=⟨r.val-4,by omega⟩;have:T'.vert r=T'.b2 s' :=(by dsimp[nF.vert];rw[G1 h0,E2 h1,E6 h2]);rw[this];rcases J ⟨s'.val/2,by omega⟩ with N|N|N
    . obtain⟨j,_,e⟩:=b0 s' (A7 Fin.val N);rw[e];exact T.jC j
    . obtain⟨x,_,e⟩:=b4 s' (A7 Fin.val N);rw[e];exact T.iV x
    . obtain⟨x,_,e⟩:=b5 s' (A7 Fin.val N);rw[e];exact T.iV x
  . let x':Fin 12:=⟨r.val-10,by omega⟩;have:T'.vert r=T'.b3 x' :=(by dsimp[nF.vert];rw[G1 h0,E2 h1,E2 h2]);rw[this];rcases J ⟨x'.val/4,by omega⟩ with N|N|N
    . left;obtain⟨s0,_,e⟩:=c0 x' (A7 Fin.val N);rw[e];exact T.iW s0
    . right;exact (m2 x' (A7 Fin.val N)).1
    . right;exact (Q x' (A7 Fin.val N)).1
 have U:∀y:Fin 12,y.val/4≠br.val->T.b3 y∉g9 T':=by
  intro y hy hm;obtain⟨r,_,q⟩:=A4.mp hm;by_cases h0:r.val=0
  . have:T'.vert r=T.b1 br :=(by dsimp[nF.vert];rw[K3 h0]);rw[this] at q;exact T.jF br y q
  by_cases h1:r.val<4
  . let k:Fin 3:=⟨r.val-1,by omega⟩;have:T'.vert r=T'.b1 k :=(by dsimp[nF.vert];rw[G1 h0,E6 h1]);rw[this] at q;rcases J k with N|N|N
    . rw[N,p1] at q;exact T.lN y q
    . rw[N,j0] at q;exact T.jL s y q
    . rw[N,p2] at q;exact T.jL A y q
  by_cases h2:r.val<10
  . let s':Fin 6:=⟨r.val-4,by omega⟩;have:T'.vert r=T'.b2 s' :=(by dsimp[nF.vert];rw[G1 h0,E2 h1,E6 h2]);rw[this] at q;rcases J ⟨s'.val/2,by omega⟩ with N|N|N
    . obtain⟨j,_,e⟩:=b0 s' (A7 Fin.val N);rw[e] at q;exact T.jF j y q
    . obtain⟨x,hx,e⟩:=b4 s' (A7 Fin.val N);rw[e] at q;have z0:=T.jS q;exact hy (by rw[<-z0];dsimp[s,br] at hx ⊢;omega)
    . obtain⟨x,hx,e⟩:=b5 s' (A7 Fin.val N);rw[e] at q;have z0:=T.jS q;exact hy (by rw[<-z0];dsimp[A,x7,br] at hx ⊢;split_ifs at hx with h0 <;> (simp only[E3] at h0;omega))
  . let x':Fin 12:=⟨r.val-10,by omega⟩;have:T'.vert r=T'.b3 x' :=(by dsimp[nF.vert];rw[G1 h0,E2 h1,E2 h2]);rw[this] at q;rcases J ⟨x'.val/4,by omega⟩ with N|N|N
    . obtain⟨s0,_,e⟩:=c0 x' (A7 Fin.val N);rw[e] at q;exact T.jL s0 y q
    . exact (a7.mp (m2 x' (A7 Fin.val N)).1).1 (q▸T.iV y)
    . exact (a7.mp (Q x' (A7 Fin.val N)).1).1 (q▸T.iV y)
 have h7:=dE hE T' I
 have v3 : ∑ z∈d2 T',(if d9 T' z I then (a8 T' z).card-1 else 0) =
    (∑ z∈(d2 T').filter (fun z=>z∈g9 T/\d9 T' z I),((a8 T' z).card-1)) +
    (∑ z∈(d2 T').filter (fun z=>z∉g9 T/\d9 T' z I),((a8 T' z).card-1)):=by
  rw[Finset.sum_filter (p:=fun z=>z∈g9 T/\d9 T' z I),Finset.sum_filter (p:=fun z=>z∉g9 T/\d9 T' z I),<- Q6];apply J3 rfl;intro z _
  by_cases h1:z∈g9 T <;> by_cases h2:d9 T' z I <;> simp[h1,h2]
 have r1 : ∑ z∈(d2 T').filter (fun z=>z∈g9 T/\d9 T' z I),((a8 T' z).card-1) =
    o8 (c5 T) u.val:=by
  rw[aY hE T u];symm;refine Finset.sum_bij (fun y _=>T.b3 y) ?_ ?_ ?_ ?_
  . intro y hy;simp only[A0,A5,J9] at hy;obtain⟨f1,w,q4,p0,r2⟩:=hy;have c2:=(A0.mp q4).1;obtain⟨a2,a3,j1⟩:=P ⟨y.val/2,by omega⟩ (by dsimp[br];omega);obtain⟨o,F,Y⟩:=K w c2 p0;have z1:G.Adj (T'.b3 a2) (T.b3 y):=j1.symm▸T.adj23 y;have O:G.Adj (T'.b3 o) (T.b3 y):=Y.symm▸(a5.mp r2).symm;have V:T.b3 y∈d6 T':=a7.mpr ⟨U y f1,a2,z1⟩;have q5:a2≠o:=fun h=>s3 (A9 (a3.symm.trans (by rw[h];omega)))
    have a1:2<=(a8 T' (T.b3 y)).card:=by
      have W:({a2,o}: Finset (Fin 12))⊆a8 T' (T.b3 y):=by
        intro a ha;simp at ha;rcases ha with rfl|rfl <;> exact a5.mpr ‹_›
      exact (C5 q5)▸C8 W
    exact A0.mpr ⟨A0.mpr ⟨V,a1⟩,T.iV y,o,a5.mpr O,F⟩
  . intro y1 _ y2 _ h;exact T.jS h
  . intro z hz;rw[A0] at hz;have a0:=(A0.mp hz.1).1;obtain⟨o,i2,F⟩:=hz.2.2;obtain⟨c2,p0⟩:=m1 o F;have E:G.Adj (T'.b3 o) z:=a5.mp i2
    have z3:∃y:Fin 12,z=T.b3 y:=by
      obtain⟨r,_,rfl⟩:=A4.mp hz.2.1;have m:T'.b3 o∉g9 T:=(a7.mp c2).1;by_cases h0:r.val=0
      . exfalso;have:T.vert r=v0:=by dsimp[nF.vert];rw[K3 h0]
        rw[this] at E
        rcases a6 (T.jT hE) E.symm with h|h|h <;>
         (rw[h] at m;exact m (T.jC _))
      by_cases h1:r.val<4
      . exfalso;let b:Fin 3:=⟨r.val-1,by omega⟩;have:T.vert r=T.b1 b :=(by dsimp[nF.vert];rw[G1 h0,E6 h1]);rw[this] at E;rcases a6 (T.jB hE b) E.symm with h|h|h
        . rw[h] at m;exact m T.kD
        . rw[h] at m;exact m (T.iW _)
        . rw[h] at m;exact m (T.iW _)
      by_cases h2:r.val<10
      . exfalso;let s0:Fin 6:=⟨r.val-4,by omega⟩;have:T.vert r=T.b2 s0 :=(by dsimp[nF.vert];rw[G1 h0,E2 h1,E6 h2]);rw[this] at E;rcases a6 (T.jA hE s0) E.symm with h|h|h
        . rw[h] at m;exact m (T.jC _)
        . rw[h] at m;exact m (T.iV _)
        . rw[h] at m;exact m (T.iV _)
      . exact⟨⟨r.val-10,by omega⟩,by dsimp[nF.vert];rw[G1 h0,E2 h1,E2 h2]⟩
    obtain⟨y,rfl⟩:=z3;have r2:y∈a8 T (T'.b3 o):=a5.mpr E.symm
    have m3:y≠u:=fun h=>by
      subst h;exact (a7.mp a0).1 (e2▸T'.iW I)
    have f1:y.val/4≠u.val/4:=f3 hE T c2 r2 p0 m3
    have a1:2<=(a8 T (T'.b3 o)).card:=by
      have W:({u,y}: Finset (Fin 12))⊆a8 T (T'.b3 o):=by
        intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption
      exact (C5 m3.symm)▸C8 W
    exact⟨y,A0.mpr ⟨A5 _,f1,T'.b3 o,A0.mpr ⟨c2,a1⟩,p0,r2⟩,rfl⟩
  . intro y hy;simp only[A0,A5,J9] at hy;obtain⟨f1,w,q4,p0,r2⟩:=hy;have c2:=(A0.mp q4).1;obtain⟨a2,a3,j1⟩:=P ⟨y.val/2,by omega⟩ (by dsimp[br];omega);obtain⟨o,F,Y⟩:=K w c2 p0;have h0m:a2∈a8 T' (T.b3 y):=a5.mpr (j1.symm▸T.adj23 y);have h1m:o∈a8 T' (T.b3 y):=a5.mpr (Y.symm▸(a5.mp r2).symm);have V:T.b3 y∈d6 T':=a7.mpr ⟨U y f1,a2,a5.mp h0m⟩;have q5:a2≠o:=fun h=>s3 (A9 (a3.symm.trans (by rw[h];omega)))
    have a1:2<=(a8 T' (T.b3 y)).card:=by
      have W:({a2,o}: Finset (Fin 12))⊆a8 T' (T.b3 y):=by
        intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption
      exact (C5 q5)▸C8 W
    have hle3:(a8 T' (T.b3 y)).card<=3:=(g4 hE T' V).2;by_cases ht:h9 T y A
    . have ht':=ht;obtain⟨w2,i0,hyw2,hwo2⟩:=ht';obtain⟨C,Z,j2⟩:=R w2 (A0.mp i0).1 hwo2;have h2m:C∈a8 T' (T.b3 y):=a5.mpr (j2.symm▸(a5.mp hyw2).symm);have hx02:a2≠C:=fun h=>y0 (A9 (a3.symm.trans (by rw[h];exact Z)));have u0:o≠C:=fun h=>t0 (A9 (by rw[<-X];omega))
      have hsub3:({a2,o,C}: Finset (Fin 12))⊆a8 T' (T.b3 y):=by
        intro a ha;simp at ha;rcases ha with rfl|rfl|rfl <;> assumption
      have u1:({a2,o,C}: Finset (Fin 12)).card=3 :=(by rw[D0,C5 u0];simp[q5,hx02]);have:(a8 T' (T.b3 y)).card=3 :=(by have:=u1▸C8 hsub3;omega);rw[this];rw[K3 (by convert ht)]
    . have hne3:(a8 T' (T.b3 y)).card≠3:=by
        intro u1
        obtain⟨C,e3,Z⟩:=f4 hE T'
         (A0.mpr ⟨V,u1⟩) k2
        obtain⟨d1,z2,hz2m,j3⟩:=Q C Z;have hy2:y∈a8 T (T'.b3 C):=a5.mpr (a5.mp e3).symm
        have hyz2:y≠z2:=fun h=>f1 (by
         rw[h];dsimp[A,x7] at j3
         split_ifs at j3 with h0 <;> (simp only[E3] at h0;omega))
        have i0:T'.b3 C∈d2 T:=by
         refine A0.mpr ⟨d1,?_⟩
         have W:({y,z2}: Finset (Fin 12))⊆a8 T (T'.b3 C):=by
          intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption
         exact (C5 hyz2)▸C8 W
        exact ht ⟨T'.b3 C,i0,hy2,z2,hz2m,j3⟩
      have:(a8 T' (T.b3 y)).card=2 :=(by omega);rw[this];rw[G1 (by convert ht)]
 rw[v3,r1] at h7;refine⟨by omega,?_⟩;intro hNoB4
 have s1 : ∑ z∈(d2 T').filter (fun z=>z∉g9 T/\d9 T' z I),((a8 T' z).card-1) =
    ((r6 T).filter (fun z=>(∃w1∈d6 T,u∈a8 T w1/\G.Adj w1 z)/\(∃w2∈d6 T,d9 T w2 A/\G.Adj w2 z))).card:=by
  have n2:∀z:Fin v,z∉g9 T->¬c6 T' z k0:=by
    rintro z i1 ⟨x',hx'm,hx'br⟩;obtain⟨s0,_,hs0eq⟩:=c0 x' hx'br;have hadj:G.Adj (T.b2 s0) z:=hs0eq▸a5.mp hx'm;rcases a6 (T.jA hE s0) hadj with h|h|h
    . exact i1 (h▸T.jC _)
    . exact i1 (h▸T.iV _)
    . exact i1 (h▸T.iV _)
  have u2:(d2 T').filter (fun z=>z∉g9 T/\d9 T' z I) =
      (r6 T).filter (fun z=>(∃w1∈d6 T,u∈a8 T w1/\G.Adj w1 z)/\(∃w2∈d6 T,d9 T w2 A/\G.Adj w2 z)):=by
    ext z
    simp only[A0,d2,r6,A5,J9];constructor
    . rintro⟨⟨a0,a1⟩,i1,o,i2,F⟩;obtain⟨d0,v1⟩:=m1 o F;have O:G.Adj (T'.b3 o) z:=a5.mp i2;have u3:z∉d6 T:=fun hm=>hNoB4 _ d0 z hm O
      have hex2:∃C∈a8 T' z,C≠o:=by
        obtain⟨a,ha,b,hb,hab⟩:=Q1.mp (by omega:1<(a8 T' z).card);by_cases ha1:a=o
        . exact⟨b,hb,fun h=>hab (ha1.trans h.symm)⟩
        . exact⟨a,ha,ha1⟩
      obtain⟨C,e3,hx21⟩:=hex2;have hbr12:C.val/4≠o.val/4:=f3 hE T' a0 e3 i2 hx21;have w0:o.val/4=k1.val :=(by rw[<-X];omega)
      have w3:C.val/4=k2.val:=by
        rcases J ⟨C.val/4,by omega⟩ with h|h|h
        . exact (n2 z i1 ⟨C,e3,A7 Fin.val h⟩).elim
        . exact (hbr12 ((A7 Fin.val h).trans w0.symm)).elim
        . exact A7 Fin.val h
      obtain⟨d1,i3⟩:=Q C w3;exact⟨⟨i1,u3,T'.b3 o,d0,O⟩,⟨T'.b3 o,d0,v1,O⟩,⟨T'.b3 C,d1,i3,a5.mp e3⟩⟩
    . rintro⟨⟨i1,u3,_⟩,⟨w1,d0,v1,O⟩,⟨w2,d1,i3,hadj2⟩⟩
      have q2:z∉g9 T':=fun hm=>by
        rcases G7.mp (q7 hm) with h|h
        . exact i1 h
        . exact u3 h
      obtain⟨o,F,Y⟩:=K w1 d0 v1;obtain⟨C,Z,j2⟩:=R w2 d1 i3;have h1m:o∈a8 T' z:=a5.mpr (Y.symm▸O);have h2m:C∈a8 T' z:=a5.mpr (j2.symm▸hadj2);have u0:o≠C:=fun h=>t0 (A9 (by rw[<-X,<- Z,<- h];omega))
      have a1:2<=(a8 T' z).card:=by
        have W:({o,C}: Finset (Fin 12))⊆a8 T' z:=by
         intro a ha;simp at ha;rcases ha with rfl|rfl <;> assumption
        exact (C5 u0)▸C8 W
      exact⟨⟨a7.mpr ⟨q2,o,a5.mp h1m⟩,a1⟩,i1,o,h1m,F⟩
  have hval1:∀z∈(d2 T').filter (fun z=>z∉g9 T/\d9 T' z I),(a8 T' z).card-1=1:=by
    intro z hz;rw[A0] at hz;have a0:=(A0.mp hz.1).1;have a1:=(A0.mp hz.1).2;have hle3:=(g4 hE T' a0).2
    have hne3:(a8 T' z).card≠3:=fun u1 =>
      n2 z hz.2.1 (f4 hE T' (A0.mpr ⟨a0,u1⟩) k0)
    omega
  rw[J3 rfl hval1,M3,smul_eq_mul,mul_one,u2]
 rw[s1] at h7;exact h7
end
section
def g8 (H:List (List Nat)):List (Nat × List Nat):=
 let e:=H.filter (fun w=>w.length==2);let m:=(List.range 12).filter (fun u=>m5 H u<2)
 e.mapIdx (fun i w=>(i,w))++(m.mapIdx (fun j u=>[(e.length+j,[u]),(e.length+j,[u])])).flatten
def m4 (H:List (List Nat)) (e m:Nat × List Nat):Bool :=
 e.1 !=m.1 &&
 !(e.2.any (fun x=>m.2.any (fun y=>x/2==y/2))) &&
 !(H.any (fun w=>w.any (fun x=>e.2.contains x)&&w.any (fun y=>m.2.contains y)))
def o4 (e:List (Nat × List Nat)) (u:Nat):Nat :=
 if e.any (fun s=>s.2.contains u)&&e.any (fun s=>s.2.any (fun x=>x/2==x7 (u/2))) then 1 else 0
def o9 (e:List Nat) (m:List (Nat × List Nat)):Option (List Nat):=
 if (List.range 12).all (fun u=>o4 m u<=e.getD u 0) then
  some ((List.range 12).map (fun u=>e.getD u 0-o4 m u))
 else none
def dP (e:List (Nat × List Nat)) (q m:List Nat):Bool :=
 (List.range 12).all (fun u=>m.getD u 0<=(q.filter (fun o=>(e.getD o (0,[])).2.contains u)).length)
def W4 (H:List (List Nat)) (e:List (Nat × List Nat))
  (A sb:Nat × List Nat) (a b:Nat) (m:List Nat)
  (o:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat))):
  List Nat->List Nat->List (List (List Nat))->List (List (List Nat))
 | _,[],acc=>acc
 | pre,c::tail,acc =>
  let r:=e.getD c (0,[])
  let q :=
   if m4 H A r&&m4 H sb r then
    match o9 m [A,sb,r] with
    | some n3=>o [a,b,c] (pre++tail) n3 acc
    | none=>acc
   else acc
  W4 H e A sb a b m o (pre++[c]) tail q
def y5 (H:List (List Nat)) (e:List (Nat × List Nat))
  (A:Nat × List Nat) (a:Nat) (m:List Nat)
  (o:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat))):
  List Nat->List Nat->List (List (List Nat))->List (List (List Nat))
 | _,[],acc=>acc
 | pre,b::post,acc =>
  let sb:=e.getD b (0,[])
  let q :=
   if m4 H A sb then
    let r :=
     match o9 m [A,sb] with
     | some n2=>o [a,b] (pre++post) n2 acc
     | none=>acc
    W4 H e A sb a b m o pre post r
   else acc
  y5 H e A a m o (pre++[b]) post q
def bK (H:List (List Nat)) (e:List (Nat × List Nat)):
  Nat->List Nat->List Nat->List (List Nat)->List (List (List Nat))->List (List (List Nat))
 | 0,_,_,_,acc=>acc
 | _+1,[],need,cur,acc =>
  if need.all (· == 0) then cur.reverse::acc else acc
 | fuel+1,a::rest,need,cur,acc =>
  if !dP e (a::rest) need then acc
  else
   let C:=e.getD a (0,[]);let o:=bK H e fuel rest need ([a]::cur) acc
   y5 H e C a need
    (fun A q m r=>bK H e fuel q m (A::cur) r)
    [] rest o
def fA (t:Nat) (H:List (List Nat)):List (List (List Nat)):=
 if (List.range 12).any (fun u=>o8 H u>t) then []
 else
  let m:=(List.range 12).map (fun u=>t-o8 H u);let e:=g8 H
  bK H e (e.length+1) (List.range e.length) m [] []
lemma X4 (H:List (List Nat)) (stubs:List (Nat × List Nat))
  (sa sb:Nat × List Nat) (a b:Nat) (need:List Nat)
  (step:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat)))
  (hstep:∀blk rem' need' acc' X,X∈acc'->X∈step blk rem' need' acc'):
  ∀pre post acc X,X∈acc->X∈W4 H stubs sa sb a b need step pre post acc
 | _,[],_,_,hX=>hX
 | pre,c::tail,acc,X,hX=>by
  unfold W4;dsimp only;apply X4 H stubs sa sb a b need step hstep;split_ifs
  . cases hm:o9 need [sa,sb,stubs.getD c (0,[])]
    . exact hX
    . exact hstep _ _ _ acc X hX
  . exact hX
lemma W5 (H:List (List Nat)) (stubs:List (Nat × List Nat))
  (sa:Nat × List Nat) (a:Nat) (need:List Nat)
  (step:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat)))
  (hstep:∀blk rem' need' acc' X,X∈acc'->X∈step blk rem' need' acc'):
  ∀pre post acc X,X∈acc->X∈y5 H stubs sa a need step pre post acc
 | _,[],_,_,hX=>hX
 | pre,b::post,acc,X,hX=>by
  unfold y5;dsimp only;apply W5 H stubs sa a need step hstep;split_ifs
  . apply X4 H stubs sa _ a b need step hstep;cases hm:o9 need [sa,stubs.getD b (0,[])]
    . exact hX
    . exact hstep _ _ _ acc X hX
  . exact hX
lemma aC (H:List (List Nat)) (stubs:List (Nat × List Nat)):
  ∀fuel rem need cur acc X,X∈acc->X∈bK H stubs fuel rem need cur acc
 | 0,_,_,_,_,_,hX=>hX
 | _+1,[],need,cur,acc,X,hX=>by unfold bK;split_ifs;exact A2 _ hX;exact hX
 | fuel+1,a::rest,need,cur,acc,X,hX=>by
  unfold bK;split_ifs
  . exact hX
  . dsimp only;apply W5 H stubs _ a need _ (fun _ _ _ e Y m=>aC H stubs fuel _ _ _ e Y m);exact aC H stubs fuel rest need ([a]::cur) acc X hX
lemma cW (H:List (List Nat)) (e:List (Nat × List Nat))
  (A sb:Nat × List Nat) (a b:Nat) (o:List Nat)
  (m:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat)))
  (q:∀blk rem' need' acc' X,X∈acc'->X∈m blk rem' need' acc')
  {X:List (List Nat)}:
  ∀pre mid c tail acc n3,m4 H A (e.getD c (0,[]))=true->m4 H sb (e.getD c (0,[]))=true->o9 o [A,sb,e.getD c (0,[])]=some n3->(∀acc',X∈m [a,b,c] (pre++mid++tail) n3 acc')->X∈W4 H e A sb a b o m pre (mid++c::tail) acc
 | pre,[],c,tail,acc,n3,hc1,hc2,hn3,hhit=>by simp only[K6,O5] at hhit ⊢;unfold W4;dsimp only;apply X4 H e A sb a b o m q;rw[K3 (by rw[hc1,hc2];rfl),hn3];exact hhit acc
 | pre,d::mid,c,tail,acc,n3,hc1,hc2,hn3,hhit=>by
  simp only[I9];unfold W4;dsimp only;have r:(pre++[d])++mid++tail=pre++(d::mid)++tail :=(by simp[F7])
  exact cW H e A sb a b o m q (pre++[d]) mid c tail _ n3 hc1 hc2 hn3
   (fun acc'=>r▸hhit acc')
lemma dK (H:List (List Nat)) (e:List (Nat × List Nat))
  (A:Nat × List Nat) (a:Nat) (o:List Nat)
  (m:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat)))
  (q:∀blk rem' need' acc' X,X∈acc'->X∈m blk rem' need' acc')
  {X:List (List Nat)}:
  ∀pre mid b post acc n2,m4 H A (e.getD b (0,[]))=true->o9 o [A,e.getD b (0,[])]=some n2->(∀acc',X∈m [a,b] (pre++mid++post) n2 acc')->X∈y5 H e A a o m pre (mid++b::post) acc
 | pre,[],b,post,acc,n2,hcb,hn2,hhit=>by simp only[K6,O5] at hhit ⊢;unfold y5;dsimp only;apply W5 H e A a o m q;rw[K3 hcb];apply X4 H e A _ a b o m q;rw[hn2];exact hhit acc
 | pre,d::mid,b,post,acc,n2,hcb,hn2,hhit=>by
  simp only[I9];unfold y5;dsimp only;have r:(pre++[d])++mid++post=pre++(d::mid)++post :=(by simp[F7])
  exact dK H e A a o m q (pre++[d]) mid b post _ n2 hcb hn2
   (fun acc'=>r▸hhit acc')
lemma dL (H:List (List Nat)) (e:List (Nat × List Nat))
  (A:Nat × List Nat) (a:Nat) (o:List Nat)
  (m:List Nat->List Nat->List Nat->List (List (List Nat))->List (List (List Nat)))
  (q:∀blk rem' need' acc' X,X∈acc'->X∈m blk rem' need' acc')
  {X:List (List Nat)}:
  ∀pre mid1 b mid2 c tail acc n3,m4 H A (e.getD b (0,[]))=true->m4 H A (e.getD c (0,[]))=true->m4 H (e.getD b (0,[])) (e.getD c (0,[]))=true->o9 o [A,e.getD b (0,[]),e.getD c (0,[])]=some n3->(∀acc',X∈m [a,b,c] (pre++mid1++mid2++tail) n3 acc')->X∈y5 H e A a o m pre (mid1++b::(mid2++c::tail)) acc
 | pre,[],b,mid2,c,tail,acc,n3,hcb,hcc1,hcc2,hn3,hhit=>by
  simp only[K6,O5] at hhit ⊢;unfold y5;dsimp only;apply W5 H e A a o m q;rw[K3 hcb]
  exact cW H e A (e.getD b (0,[])) a b o m q
   pre mid2 c tail _ n3 hcc1 hcc2 hn3 hhit
 | pre,d::mid1,b,mid2,c,tail,acc,n3,hcb,hcc1,hcc2,hn3,hhit=>by
  simp only[I9];unfold y5;dsimp only;have r:(pre++[d])++mid1++mid2++tail=pre++(d::mid1)++mid2++tail :=(by simp[F7])
  exact dL H e A a o m q (pre++[d]) mid1 b mid2 c tail _ n3
   hcb hcc1 hcc2 hn3 (fun acc'=>r▸hhit acc')
def bM (H:List (List Nat)) (stubs:List (Nat × List Nat)):
  List Nat->List Nat->List (List Nat)->Prop
 | [],need,[]=>need.all (· == 0)=true
 | a::rest,need,blk::restP =>
  (∃rem',((blk=[a]/\rem'=rest /\ ∀u<12,o4 [stubs.getD a (0,[])] u=0)\/(∃pre b post,rest=pre++b::post/\blk=[a,b]/\rem'=pre++post/\m4 H (stubs.getD a (0,[])) (stubs.getD b (0,[]))=true)\/(∃pre b mid c tail,rest=pre++b::(mid++c::tail)/\blk=[a,b,c]/\rem'=pre++mid++tail/\m4 H (stubs.getD a (0,[])) (stubs.getD b (0,[]))=true/\m4 H (stubs.getD a (0,[])) (stubs.getD c (0,[]))=true/\m4 H (stubs.getD b (0,[])) (stubs.getD c (0,[]))=true)) /\ ∃need',o9 need (blk.map (fun e=>stubs.getD e (0,[])))=some need'/\bM H stubs rem' need' restP)
 | _,_,_=>False
lemma aF (H:List (List Nat)) (e:List (Nat × List Nat)):
  ∀P rem need,bM H e rem need P->need.length=12->dP e rem need=true
 | [],[],need,hVP,hlen=>by
  unfold dP;rw[E0];intro u Q;rw[E7] at Q
  have Y:=E0.mp hVP (need.getD u 0) (by
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)];exact F3 _)
  simp at Y;simp[Y]
 | [],_::_,_,hVP,_=>by cases hVP
 | _::_,[],_,hVP,_=>by cases hVP
 | blk::restP,a::rest,need,hVP,hlen=>by
  rcases hVP with⟨r,N,q,m,U⟩
  have E:q.length=12 :=(by unfold o9 at m;split_ifs at m;simp at m;rw[<-m];simp);have F:=aF H e restP r q U E
  have I:(a::rest).Perm (blk++r):=by
   rcases N with⟨rfl,rfl,_⟩|⟨A,b,Z,rfl,rfl,rfl,_⟩|⟨A,b,C,c,tail,rfl,rfl,rfl,_⟩
   . exact List.Perm.refl _
   . simp only[I9,K6];exact List.Perm.cons a P6
   . simp only[I9,K6];refine List.Perm.cons a ?_;have h1:(A++b::(C++c::tail)).Perm (b::(A++(C++c::tail))):=P6;have h2:(A++(C++c::tail)).Perm (c::(A++C++tail)):=(by rw[<-F7];exact P6);exact h1.trans (List.Perm.cons b h2)
  unfold dP at F ⊢;rw[E0] at F ⊢;intro u Q;have O:=E7.mp Q;have J:=B6.mp (F u Q);unfold o9 at m;split_ifs at m with hok;simp only[Option.some.injEq] at m;have W:=B6.mp (E0.mp hok u Q);have X:q.getD u 0=need.getD u 0-o4 (blk.map (fun o=>e.getD o (0,[]))) u :=(by rw[<-m,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range O];simp);rw[X] at J
  have V:o4 (blk.map (fun o=>e.getD o (0,[]))) u <=
    (blk.filter (fun o=>(e.getD o (0,[])).2.contains u)).length:=by
   unfold o4;split_ifs with h1
   . simp only[C6,F1,D3] at h1;obtain⟨_,⟨o,R,rfl⟩,L⟩:=h1.1;exact List.length_pos_of_mem (C3.mpr ⟨R,L⟩)
   . omega
  have K:((a::rest).filter (fun o=>(e.getD o (0,[])).2.contains u)).length =
    (blk.filter (fun o=>(e.getD o (0,[])).2.contains u)).length +
    (r.filter (fun o=>(e.getD o (0,[])).2.contains u)).length:=by
   rw[(I.filter _).length_eq,List.filter_append,R4]
  rw[B6,K];omega
lemma bZ (H:List (List Nat)) (e:List (Nat × List Nat)):
  ∀fuel rem need cur P acc,rem.length<fuel->need.length=12->bM H e rem need P->(cur.reverse++P)∈bK H e fuel rem need cur acc
 | 0,rem,_,_,_,_,hfuel,_,_=>by omega
 | fuel+1,[],need,cur,P,acc,_,_,hVP=>by
  rcases P with _|⟨_,_⟩
  . simp only[O5];change need.all (· == 0)=true at hVP;unfold bK;rw[K3 hVP];exact A3
  . cases hVP
 | fuel+1,a::rest,need,cur,P,acc,hfuel,hlen,hVP=>by
  rcases P with _|⟨K,o⟩
  . cases hVP
  . have R:=aF H e (K::o) (a::rest) need hVP hlen;rcases hVP with⟨V,L,q,m,A⟩;have C:q.length=12 :=(by unfold o9 at m;split_ifs at m;simp at m;rw[<-m];simp);have E:cur.reverse++(K::o)=(K::cur).reverse++o :=(by simp[O8,F7]);unfold bK;rw[G1 (by simp[R])];dsimp only;rcases L with⟨rfl,rfl,N⟩|⟨r,b,F,rfl,rfl,rfl,O⟩|⟨r,b,Q,c,tail,rfl,rfl,rfl,O,W,X⟩
    . have U:q=need:=by
       unfold o9 at m;split_ifs at m;simp only[Option.some.injEq] at m;subst m;apply List.ext_getElem (by simp[hlen]);intro i a1 a0;simp only[List.getElem_map,List.getElem_range,G4,U7];have hz:=N i (by omega);rw[hz,Nat.sub_zero,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a0];rfl
      rw[U] at A;apply W5 H e _ a need _ (fun _ _ _ Z Y hY=>aC H e fuel _ _ _ Z Y hY);rw[E];exact bZ H e fuel V need ([a]::cur) o acc (by simp at hfuel;omega) hlen A
    . have J:(r++F).length<fuel:=by simp at hfuel ⊢;omega
      exact dK H e (e.getD a (0,[])) a need _
       (fun _ _ _ Z Y hY=>aC H e fuel _ _ _ Z Y hY)
       [] r b F _ q O (by simpa using m)
       (fun I=>by
        rw[E];simp only[K6]
        exact bZ H e fuel (r++F) q ([a,b]::cur) o I J C A)
    . have J:(r++Q++tail).length<fuel:=by simp at hfuel ⊢;omega
      exact dL H e (e.getD a (0,[])) a need _
       (fun _ _ _ Z Y hY=>aC H e fuel _ _ _ Z Y hY)
       [] r b Q c tail _ q O W X (by simpa using m)
       (fun I=>by
        rw[E];simp only[K6]
        exact bZ H e fuel (r++Q++tail) q ([a,b,c]::cur) o I J C A)
def eX (P:List (List Nat)):Bool :=
 P.any (fun B=>B.contains 1&&!(B.contains 2)&&!(B.contains 5)&&B.any (fun i=>i==6||i==7)&&B.any (fun i=>i==8||i==9)) &&
 P.any (fun B=>B.contains 2&&!(B.contains 1)&&!(B.contains 5)&&B.any (fun i=>i==6||i==7)&&B.any (fun i=>i==10||i==11)) &&
 P.any (fun B=>B.contains 5&&!(B.contains 1)&&!(B.contains 2)&&B.any (fun i=>i==8||i==9)&&B.any (fun i=>i==10||i==11))
def H7:List (List Nat):=
 [[0,4,8],[0,6],[1,7,10],[2,5,11],[2,6],[3,8],[3,10],[5,9],[7,9]]
lemma gI:eM.all (fun H=>(fA 5 H).isEmpty)=true:=by decide +kernel
lemma dM :
  cU.all (fun H=>H==H7||(List.range 12).any (fun u=>o8 H u>5))=true:=by
 decide +kernel
lemma gQ:(fA 5 H7).all eX=true:=by decide +kernel
def cI (H:List (List Nat)) (P:List (List Nat)):Bool :=
 (H==m0.getD 0 []&&(P==[[0,2],[1,3],[4,5]]||P==[[0,3],[1,2],[4,5]])) ||
 (H==m0.getD 8 []&&P==[[0,3,5],[1,2,4]]) ||
 (H==m0.getD 13 []&&P==[[0,3,5],[1,2,4]]) ||
 (H==m0.getD 17 []&&P==[[0,3],[1,2],[4,5]])
lemma gJ :
  m0.all (fun H=>(fA 6 H).all (fun P=>cI H P))=true:=by
 decide +kernel
end
section
open scoped Classical
variable {v:ℕ} {G:SimpleGraph (Fin v)} [DecidableRel G.Adj]
lemma iR {l:ℕ} (hE:IsEgr G 3 8 l) {a b c d:Fin v}
  (m:[a,b,c,d].Nodup)
  (h1:G.Adj a b) (h2:G.Adj b c) (h3:G.Adj c d) (q:G.Adj d a):False:=by
 let p:G.Walk a d:=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil));have o:p.IsPath :=(by rw[D6];exact m);have e:=e6 hE p o q (by simp[p]);simp[p] at e
lemma iS {l:ℕ} (hE:IsEgr G 3 8 l) {a b c d e:Fin v}
  (o:[a,b,c,d,e].Nodup)
  (h1:G.Adj a b) (h2:G.Adj b c) (h3:G.Adj c d) (r:G.Adj d e) (A:G.Adj e a):False:=by
 let p:G.Walk a e:=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons r Walk.nil)));have q:p.IsPath :=(by rw[D6];exact o);have m:=e6 hE p q A (by simp[p]);simp[p] at m
lemma eN {l:ℕ} (hE:IsEgr G 3 8 l) {a b c d e f:Fin v}
  (o:[a,b,c,d,e,f].Nodup)
  (h1:G.Adj a b) (h2:G.Adj b c) (h3:G.Adj c d)
  (r:G.Adj d e) (A:G.Adj e f) (C:G.Adj f a):False:=by
 let p:G.Walk a f:=Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons r (Walk.cons A Walk.nil))));have q:p.IsPath :=(by rw[D6];exact o);have m:=e6 hE p q C (by simp[p]);simp[p] at m
lemma gR {l:ℕ} (hE:IsEgr G 3 8 l) {a b c d e f g:Fin v}
  (o:[a,b,c,d,e,f,g].Nodup)
  (h1:G.Adj a b) (h2:G.Adj b c) (h3:G.Adj c d) (r:G.Adj d e)
  (A:G.Adj e f) (C:G.Adj f g) (E:G.Adj g a):False:=by
 let p:G.Walk a g :=
  Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons r (Walk.cons A (Walk.cons C Walk.nil)))))
 have q:p.IsPath :=(by rw[D6];exact o);have m:=e6 hE p q E (by simp[p]);simp[p] at m
lemma eO {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
   {w z:Fin v} (o:w∉g9 T) (r:z∈g9 T) (hadj:G.Adj w z):
   ∃x:Fin 12,z=T.b3 x:=by
 obtain⟨e,_,rfl⟩:=A4.mp r;by_cases q:e.val=0
 . exfalso;have m:T.vert e=v0:=by dsimp[nF.vert];rw[K3 q]
   rw[m] at hadj
   rcases a6 (T.jT hE) hadj.symm with h|h|h <;>
    (rw[h] at o;exact o (T.jC _))
 by_cases h1:e.val<4
 . exfalso;let b:Fin 3:=⟨e.val-1,by omega⟩;have m:T.vert e=T.b1 b :=(by dsimp[nF.vert];rw[G1 q,E6 h1]);rw[m] at hadj;rcases a6 (T.jB hE b) hadj.symm with h|h|h
   . rw[h] at o;exact o T.kD
   . rw[h] at o;exact o (T.iW _)
   . rw[h] at o;exact o (T.iW _)
 by_cases h2:e.val<10
 . exfalso;let s:Fin 6:=⟨e.val-4,by omega⟩;have m:T.vert e=T.b2 s :=(by dsimp[nF.vert];rw[G1 q,E2 h1,E6 h2]);rw[m] at hadj;rcases a6 (T.jA hE s) hadj.symm with h|h|h
   . rw[h] at o;exact o (T.jC _)
   . rw[h] at o;exact o (T.iV _)
   . rw[h] at o;exact o (T.iV _)
 . exact⟨⟨e.val-10,by omega⟩,by dsimp[nF.vert];rw[G1 q,E2 h1,E2 h2]⟩
lemma bU {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  (r:∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2)
  {w:Fin v} (F:w∈d6 T):
  ((G.neighborFinset w).filter (·∈r6 T)).card=3-(a8 T w).card:=by
 have A:w∉g9 T:=(a7.mp F).1;have N:(a8 T w).card<=3:=(g4 hE T F).2
 have o:G.neighborFinset w=(a8 T w).image T.b3∪(G.neighborFinset w).filter (·∈r6 T):=by
  ext z
  simp only[G7,A4,A0,D4];constructor
  . intro hadj;by_cases C:z∈g9 T
    . left;obtain⟨x,rfl⟩:=eO hE T A C hadj;exact⟨x,a5.mpr hadj.symm,rfl⟩
    . right;have E:z∉d6 T:=fun O=>r w F z O hadj;exact⟨hadj,A0.mpr ⟨A5 _,C,E,w,F,hadj⟩⟩
  . rintro (⟨x,J,rfl⟩|⟨hadj,_⟩)
    . exact (a5.mp J).symm
    . exact hadj
 have q:Disjoint ((a8 T w).image T.b3) ((G.neighborFinset w).filter (·∈r6 T)):=(by rw[K2];intro z K L;obtain⟨x,_,rfl⟩:=A4.mp K;have I:=(A0.mp L).2;exact (A0.mp I).2.1 (T.iV x));have e:(G.neighborFinset w).card=3:=hE.1 w
 have m:((a8 T w).image T.b3).card=(a8 T w).card :=
  F8 _ T.jS
 rw[o,E1 q,m] at e;omega
lemma g6 {e m:Type*} (L:List e) (f g:Nat->e->m):
  (L.mapIdx (fun j x=>[f j x,g j x])).flatten.length=2*L.length:=by
 have h:∀(k:Nat) (M:List e),(M.mapIdx (fun j x=>[f (k+j) x,g (k+j) x])).flatten.length=2*M.length:=by
  intro k M;induction M generalizing k with
  | nil=>rfl
  | cons x xs ih =>
   simp only[List.mapIdx_cons,List.flatten_cons,R4,D7,I3]
   have h1:(List.mapIdx (fun j a=>[f (k+(j+1)) a,g (k+(j+1)) a]) xs).flatten.length=2*xs.length:=by
    convert ih (k+1) using 3;ext j a;simp[Nat.add_assoc,Nat.add_comm 1]
   rw[h1];omega
 simpa using h 0 L
lemma bL {C F:Type*} (L:List C) (f g:Nat->C->F)
  (i:Nat) (hi:i<(L.mapIdx (fun j x=>[f j x,g j x])).flatten.length):
  (L.mapIdx (fun j x=>[f j x,g j x])).flatten[i] =
   if i%2=0 then f (i/2) (L[i/2]'(by rw[g6] at hi;omega))
   else g (i/2) (L[i/2]'(by rw[g6] at hi;omega)):=by
 have h:∀(k:Nat) (M:List C) (i:Nat)
   (hi:i<(M.mapIdx (fun j x=>[f (k+j) x,g (k+j) x])).flatten.length),
   (M.mapIdx (fun j x=>[f (k+j) x,g (k+j) x])).flatten[i] =
    if i%2=0 then f (k+i/2) (M[i/2]'(by rw[g6] at hi;omega))
    else g (k+i/2) (M[i/2]'(by rw[g6] at hi;omega)):=by
  intro k M;induction M generalizing k with
  | nil=>intro i hi;simp at hi
  | cons x xs ih =>
   intro i hi
   cases i with
   | zero=>simp
   | succ i' =>
    cases i' with
    | zero=>simp
    | succ i'' =>
     simp only[List.mapIdx_cons,List.flatten_cons,I9,K6,List.getElem_cons_succ]
     have e:(List.mapIdx (fun j a=>[f (k+(j+1)) a,g (k+(j+1)) a]) xs) =
       List.mapIdx (fun j a=>[f (k+1+j) a,g (k+1+j) a]) xs:=by
      congr 1;funext j a;simp[Nat.add_assoc,Nat.add_comm 1]
     have m:i''<(List.mapIdx (fun j a=>[f (k+1+j) a,g (k+1+j) a]) xs).flatten.length :=(by rw[g6];rw[g6] at hi;simp at hi;omega);have o:=ih (k+1) i'' m;have q:(i''+2)/2=i''/2+1 :=(by omega);have r:(i''+2)%2=i''%2 :=(by omega);have A:k+(i''/2+1)=k+1+i''/2 :=(by omega);simp only[e,o,q,r,A,List.getElem_cons_succ]
 have E:=h 0 L i (by simpa using hi)
 simpa using E
lemma y7 {α:Type*} (p:α->Bool):
  ∀(L:List α),(L.filter p).length<=2->((L.filter p)=[]/\L.filter (fun x=>!p x)=L)\/(∃pre b post,L=pre++b::post/\L.filter p=[b]/\L.filter (fun x=>!p x)=pre++post)\/(∃pre b mid c tail,L=pre++b::(mid++c::tail)/\L.filter p=[b,c]/\L.filter (fun x=>!p x)=pre++mid++tail)
 | [],_=>B8 ⟨rfl,rfl⟩
 | x::xs,hle=>by
  cases hpx:p x
  . simp only[H6,hpx,H8,↓reduceIte,Bool.not_false] at hle ⊢
    rcases y7 p xs hle with⟨o,h1⟩|⟨pre,b,post,rfl,m,e⟩ |
     ⟨pre,b,mid,c,tail,rfl,m,e⟩
    . exact B8 ⟨o,by rw[h1]⟩
    . exact B7 (B8 ⟨x::pre,b,post,rfl,m,by rw[e];rfl⟩)
    . exact B7 (B7 ⟨x::pre,b,mid,c,tail,rfl,m,by rw[e];rfl⟩)
  . simp only[H6,hpx,↓reduceIte,Bool.not_true,D7] at hle ⊢
    rcases y7 p xs (by omega) with⟨o,h1⟩|⟨pre,b,post,rfl,m,e⟩ |
     ⟨pre,b,mid,c,tail,rfl,m,e⟩
    . exact B7 (B8 ⟨[],x,xs,rfl,by rw[o],h1⟩)
    . exact B7 (B7 ⟨[],x,pre,b,post,rfl,by rw[m],by simpa using e⟩)
    . rw[m] at hle;simp at hle
structure StubData {v0:Fin v} (T:nF G v0) where
 wOf:Nat->Fin v
 zOf:Nat->Fin v
 w_mem_B4:∀i<(g8 (c5 T)).length,wOf i∈d6 T
 z_mem_B5:∀i<(g8 (c5 T)).length,zOf i∈r6 T
 adj_wz:∀i<(g8 (c5 T)).length,G.Adj (wOf i) (zOf i)
 b3List_eq:∀i (hi:i<(g8 (c5 T)).length),d4 T (wOf i)=((g8 (c5 T))[i]'hi).2
 id_eq_iff:∀i (hi:i<(g8 (c5 T)).length) j (hj:j<(g8 (c5 T)).length),((g8 (c5 T))[i]'hi).1=((g8 (c5 T))[j]'hj).1↔wOf i=wOf j
 same_w_ne_z:∀i<(g8 (c5 T)).length,∀j<(g8 (c5 T)).length,i≠j->wOf i=wOf j->zOf i≠zOf j
 surj:∀w∈d6 T,∀z∈r6 T,G.Adj w z -> ∃i<(g8 (c5 T)).length,wOf i=w/\zOf i=z
lemma z7 {l:ℕ} (_hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  (u:Fin 12):
  m5 (c5 T) u.val=((d2 T).filter (fun w=>u∈a8 T w)).card:=by
 unfold m5;rw[((k5 T).filter _).length_eq,K7,J7]
 have e:((d2 T).toList.filter ((fun w=>w.contains u.val) ∘ d4 T)).Nodup :=
  (O0 _).filter _
 rw[<-I5 e];apply A7 Finset.card;ext w;simp only[B9,C3,F2,Function.comp_apply,D9,a9,A0];exact⟨fun ⟨hw,_,hm⟩=>⟨hw,by simpa using hm⟩,fun ⟨hw,hm⟩=>⟨hw,u.isLt,by simpa using hm⟩⟩
lemma aZ {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
   (a2:∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2)
   (e0:∀u<12,1<=m5 (c5 T) u):
   Nonempty (StubData T):=by
 let H:=c5 T;let e:=H.filter (fun w=>w.length==2);let A:=(List.range 12).filter (fun u=>m5 H u<2);have m2:H.Nodup :=(by rw[(k5 T).nodup_iff,M8 (O0 _)];intro w1 t0 w2 u0 h;exact bJ hE T (F2.mp t0) (F2.mp u0) h);have R:e.Nodup:=m2.filter _;have U:A.Nodup:=O1.filter _
 have b5:∀xs∈e,∃w z:Fin v,w∈d6 T/\z∈r6 T/\G.Adj w z/\d4 T w=xs/\(a8 T w).card=2 /\ ∀z'∈r6 T,G.Adj w z'->z'=z:=by
   intro xs u1;have m3:=C3.mp u1;have h6:xs∈(d2 T).toList.map (d4 T):=(k5 T).subset m3.1;obtain⟨w,hw,h5⟩:=D3.mp h6;have P:w∈d2 T:=F2.mp hw;have L:w∈d6 T:=(A0.mp P).1;have V:(a8 T w).card=2 :=(by rw[<-o6 T w,h5];exact E3.mp m3.2);have c0:((G.neighborFinset w).filter (·∈r6 T)).card=1 :=(by rw[bU hE T a2 L,V]);obtain⟨z,K⟩:=L6.mp c0;have h7:z∈(G.neighborFinset w).filter (·∈r6 T):=(by rw[K];simp);rw[A0,D4] at h7;refine⟨w,z,L,h7.2,h7.1,h5,V,fun z' m1 a1=>?_⟩
   have c1:z'∈(G.neighborFinset w).filter (·∈r6 T):=
     A0.mpr ⟨by rw[D4];exact a1,m1⟩
   rw[K,A8] at c1;exact c1
 have O:∀u∈A,∃w z1 z2:Fin v,w∈d6 T/\z1∈r6 T/\z2∈r6 T/\z1≠z2/\G.Adj w z1/\G.Adj w z2/\d4 T w=[u]/\(a8 T w).card=1 /\ ∀z'∈r6 T,G.Adj w z'->z'=z1\/z'=z2:=by
   intro u hu;have n2:=C3.mp hu;have E:u<12:=E7.mp n2.1;have p0:m5 H u<2:=I1 n2.2;have p1:1<=m5 H u:=e0 u E;have p2:((d2 T).filter (fun w=>⟨u,E⟩∈a8 T w)).card=1 :=(by rw[<-z7 hE T ⟨u,E⟩];dsimp only[H] at p0 p1 ⊢;omega);have e1:(l8 T ⟨u,E⟩).card=2:=r8 hE T ⟨u,E⟩;have b0:(d2 T).filter (fun w=>⟨u,E⟩∈a8 T w)⊆l8 T ⟨u,E⟩ :=(by intro w hw;rw[A0] at hw;exact A0.mpr ⟨(A0.mp hw.1).1,a5.mp hw.2⟩);have e2:(l8 T ⟨u,E⟩ \ (d2 T).filter (fun w=>⟨u,E⟩∈a8 T w)).card=1 :=(by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr b0,e1,p2]);obtain⟨w,k0⟩:=L6.mp e2;have e3:w∈l8 T ⟨u,E⟩ \ (d2 T).filter (fun w=>⟨u,E⟩∈a8 T w):=(by rw[k0];simp);rw[Finset.mem_sdiff,A0] at e3;have L:w∈d6 T:=(A0.mp e3.1).1;have c2:⟨u,E⟩∈a8 T w:=a5.mpr (A0.mp e3.1).2;have J:(a8 T w).card=1 :=(by have q0:=(g4 hE T L).1;by_contra u4;exact e3.2 ⟨A0.mpr ⟨L,by omega⟩,c2⟩)
   have f1:d4 T w=[u]:=by
     have h4:(d4 T w).length=1:=by rw[o6 T w,J]
     rcases hl:d4 T w with _|⟨x,_|_⟩ <;> try (rw[hl] at h4;simp at h4)
     have q1:u∈d4 T w:=(a9 T).mpr ⟨E,c2⟩;rw[hl,Q0] at q1;rw[q1]
   have c0:((G.neighborFinset w).filter (·∈r6 T)).card=2 :=(by rw[bU hE T a2 L,J]);obtain⟨z1,z2,r2,K⟩:=U5.mp c0;have i0:z1∈(G.neighborFinset w).filter (·∈r6 T):=(by rw[K];simp);have W:z2∈(G.neighborFinset w).filter (·∈r6 T):=(by rw[K];simp);rw[A0,D4] at i0 W;refine⟨w,z1,z2,L,i0.2,W.2,r2,i0.1,W.1,f1,J,fun z' m1 a1=>?_⟩
   have c1:z'∈(G.neighborFinset w).filter (·∈r6 T):=
     A0.mpr ⟨by rw[D4];exact a1,m1⟩
   rw[K,B4,A8] at c1;exact c1
 have m:(g8 H).length=e.length+2*A.length :=(by unfold g8;dsimp only[e,A];rw[R4,U2,g6])
 let wOf:Nat->Fin v:=fun i =>
   if hi1:i<e.length then
     Classical.choose (b5 e[i] (F3 hi1))
   else if hi2:i<e.length+2*A.length then
     Classical.choose (O (A[(i-e.length)/2]'(by omega)) (F3 (by omega)))
   else v0
 let zOf:Nat->Fin v:=fun i =>
   if hi1:i<e.length then
     Classical.choose (D2 (b5 e[i] (F3 hi1)))
   else if hi2:i<e.length+2*A.length then
     let h1:=D2 (O (A[(i-e.length)/2]'(by omega)) (F3 (by omega)))
     if (i-e.length)%2=0 then Classical.choose h1
     else Classical.choose (D2 h1)
   else v0
 have F:∀i (hi:i<(g8 H).length),(g8 H)[i] =
       if hi1:i<e.length then (i,e[i])
       else (e.length+(i-e.length)/2,[A[(i-e.length)/2]'(by omega)]):=by
   intro i hi
   change (e.mapIdx (fun i w=>(i,w))++(A.mapIdx (fun j u=>[(e.length+j,[u]),(e.length+j,[u])])).flatten)[i]'(by
       rw[R4,U2,g6];exact m▸hi)=_
   by_cases hi1:i<e.length
   . rw[E6 hi1];have h1:i<(e.mapIdx (fun i w=>(i,w))).length :=(by simp[hi1]);rw[L8 h1,List.getElem_mapIdx]
   . rw[E2 hi1];have h1:(e.mapIdx (fun i w=>(i,w))).length<=i :=(by simp;omega);rw[L0 h1];have hl:(e.mapIdx (fun i w=>(i,w))).length=e.length:=U2
     have hk:=bL A
       (fun j u=>(e.length+j,[u])) (fun j u=>(e.length+j,[u]))
       (i-e.length) (by rw[g6];omega)
     simp only[hl]
     rw[hk];split_ifs <;> rfl
 have o:∀i (hi1:i<e.length),wOf i∈d6 T/\zOf i∈r6 T/\G.Adj (wOf i) (zOf i)/\d4 T (wOf i)=e[i]/\(a8 T (wOf i)).card=2 /\ ∀z'∈r6 T,G.Adj (wOf i) z'->z'=zOf i :=(by intro i hi1;dsimp only[wOf,zOf];rw[E6 hi1,E6 hi1];exact D2 (D2 (b5 e[i] (F3 hi1))))
 have r:∀i (hi1:¬i<e.length) (hi2:i<e.length+2*A.length),wOf i∈d6 T/\zOf i∈r6 T/\G.Adj (wOf i) (zOf i)/\d4 T (wOf i)=[A[(i-e.length)/2]'(by omega)]/\(a8 T (wOf i)).card=1:=by
   intro i hi1 hi2;dsimp only[wOf,zOf];rw[E2 hi1,E6 hi2,E2 hi1,E6 hi2];set s:=D2 (D2 (D2 (O (A[(i-e.length)/2]'(by omega)) (F3 (by omega)))));split_ifs
   . exact⟨s.1,s.2.1,s.2.2.2.2.1,s.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.1⟩
   . exact⟨s.1,s.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.1⟩
 refine⟨⟨wOf,zOf,?_,?_,?_,?_,?_,?_,?_⟩⟩
 . intro i hi;rw[m] at hi;by_cases hi1:i<e.length
   . exact (o i hi1).1
   . exact (r i hi1 hi).1
 . intro i hi;rw[m] at hi;by_cases hi1:i<e.length
   . exact (o i hi1).2.1
   . exact (r i hi1 hi).2.1
 . intro i hi;rw[m] at hi;by_cases hi1:i<e.length
   . exact (o i hi1).2.2.1
   . exact (r i hi1 hi).2.2.1
 . intro i hi;rw[F i hi];by_cases hi1:i<e.length
   . rw[E6 hi1];exact (o i hi1).2.2.2.1
   . rw[E2 hi1];exact (r i hi1 (m▸hi)).2.2.2.1
 . intro i hi j hj;rw[F i hi,F j hj];have X:i<e.length+2*A.length:=m▸hi;have Y:j<e.length+2*A.length:=m▸hj
   by_cases hi1:i<e.length <;> by_cases I:j<e.length
   . rw[E6 hi1,E6 I];dsimp only;constructor
     . rintro rfl;rfl
     . intro C;have hb:=(o i hi1).2.2.2.1.symm.trans ((A7 (d4 T) C).trans (o j I).2.2.2.1);exact (List.Nodup.getElem_inj_iff R).mp hb
   . rw[E6 hi1,E2 I];dsimp only;constructor
     . intro h;omega
     . intro C;have J:=(o i hi1).2.2.2.2.1;have V:=(r j I Y).2.2.2.2;rw[C] at J;omega
   . rw[E2 hi1,E6 I];dsimp only;constructor
     . intro h;omega
     . intro C;have J:=(r i hi1 X).2.2.2.2;have V:=(o j I).2.2.2.2.1;rw[C] at J;omega
   . rw[E2 hi1,E2 I];dsimp only;constructor
     . intro h;have hq:(i-e.length)/2=(j-e.length)/2 :=(by omega);dsimp only[wOf];rw[E2 hi1,E6 X,E2 I,E6 Y]
       congr 1;simp[hq]
     . intro C;have hb:=(r i hi1 X).2.2.2.1.symm.trans ((A7 (d4 T) C).trans (r j I Y).2.2.2.1);simp only[List.cons.injEq,I4] at hb;have hq:=(List.Nodup.getElem_inj_iff U).mp hb;omega
 . intro i hi j hj u2 C;have X:i<e.length+2*A.length:=m▸hi;have Y:j<e.length+2*A.length:=m▸hj;by_cases hi1:i<e.length
   . by_cases I:j<e.length
     . have hb:=(o i hi1).2.2.2.1.symm.trans ((A7 (d4 T) C).trans (o j I).2.2.2.1);exact (u2 ((List.Nodup.getElem_inj_iff R).mp hb)).elim
     . have J:=(o i hi1).2.2.2.2.1;have V:=(r j I Y).2.2.2.2;rw[C] at J;omega
   . by_cases I:j<e.length
     . have J:=(r i hi1 X).2.2.2.2;have V:=(o j I).2.2.2.2.1;rw[C] at J;omega
     . have hb:=(r i hi1 X).2.2.2.1.symm.trans ((A7 (d4 T) C).trans (r j I Y).2.2.2.1);simp only[List.cons.injEq,I4] at hb;have hq:(i-e.length)/2=(j-e.length)/2:=(List.Nodup.getElem_inj_iff U).mp hb;have v1:(i-e.length)%2≠(j-e.length)%2 :=(by omega);dsimp only[zOf];rw[E2 hi1,E6 X,E2 I,E6 Y];set q:=(i-e.length)/2;have i1:=D2 (D2 (D2 (O (A[q]'(by omega)) (F3 (by omega)))));have d0:=i1.2.2.2.1;have q2:(⟨(j-e.length)/2,by omega⟩:Fin A.length)=⟨q,by omega⟩:=A9 hq.symm;by_cases hm:(i-e.length)%2=0
       . have W:(j-e.length)%2≠0 :=(by omega);rw[K3 hm,G1 W]
         convert d0 using 2;simp[hq]
       . have W:(j-e.length)%2=0 :=(by omega);rw[G1 hm,K3 W]
         convert d0.symm using 2;simp[hq]
 . intro w hw z hz hadj;have v3:=g4 hE T hw;by_cases s0:(a8 T w).card=3
   . exfalso;have h0:((G.neighborFinset w).filter (·∈r6 T)).card=0 :=(by rw[bU hE T a2 hw,s0])
     have v2:0<((G.neighborFinset w).filter (·∈r6 T)).card :=
       J8.mpr ⟨z,A0.mpr ⟨by rw[D4];exact hadj,hz⟩⟩
     omega
   by_cases V:(a8 T w).card=2
   . have P:w∈d2 T:=A0.mpr ⟨hw,by omega⟩
     have i2:d4 T w∈H :=
       (k5 T).symm.subset (D3.mpr ⟨w,F2.mpr P,rfl⟩)
     have i3:d4 T w∈e :=
       C3.mpr ⟨i2,E3.mpr (by rw[o6 T w,V])⟩
     obtain⟨i,hi,k1⟩:=I7 i3;have s1:i<(g8 H).length :=(by rw[m];omega);have j0:=o i hi
     have C:wOf i=w:=bJ hE T
       (A0.mpr ⟨j0.1,by omega⟩) P (j0.2.2.2.1.trans k1)
     have q3:zOf i=z:=(j0.2.2.2.2.2 z hz (C.symm▸hadj)).symm;exact⟨i,s1,C,q3⟩
   . have J:(a8 T w).card=1 :=(by omega);obtain⟨u,k2⟩:=L6.mp J;have c2:u∈a8 T w :=(by rw[k2];simp);have q4:m5 H u.val<2 :=(by rw[z7 hE T u];have q5:(d2 T).filter (fun x=>u∈a8 T x)⊆(l8 T u).erase w :=(by intro x hx;rw[A0] at hx;refine D5.mpr ⟨?_,A0.mpr ⟨(A0.mp hx.1).1,a5.mp hx.2⟩⟩;intro u3;subst u3;have:=(A0.mp hx.1).2;omega);have j1:w∈l8 T u:=A0.mpr ⟨hw,a5.mp c2⟩;have s2:=C8 q5;rw[G8 j1,r8 hE T u] at s2;omega);have j2:u.val∈A:=C3.mpr ⟨E7.mpr u.isLt,decide_eq_true q4⟩;obtain⟨j,hj,k3⟩:=I7 j2;have a3:=D2 (D2 (D2 (O A[j] (F3 hj))));set w0:=Classical.choose (O A[j] (F3 hj))
     have Q:w0=w:=by
       have q6:u∈a8 T w0 :=(by have hm:u.val∈d4 T w0 :=(by rw[a3.2.2.2.2.2.2.1,k3];simp);exact ((a9 T).mp hm).2);have Z:=z7 hE T u;have q0:1<=((d2 T).filter (fun x=>u∈a8 T x)).card :=(by rw[<-Z];exact e0 u.val u.isLt);obtain⟨wg,d1⟩:=J8.mp (by omega:0<((d2 T).filter (fun x=>u∈a8 T x)).card);rw[A0] at d1
       have b4:wg≠w:=fun h=>by subst h;have:=(A0.mp d1.1).2;omega
       have a0:wg≠w0:=fun h=>by
         have h1:=(A0.mp d1.1).2;have h2:(a8 T w0).card=1:=a3.2.2.2.2.2.2.2.1;rw[h] at h1;omega
       have f2:=r8 hE T u;by_contra s3
       have j3:({wg,w,w0}: Finset (Fin v))⊆l8 T u:=by
         intro x hx;simp only[B4,A8] at hx;rcases hx with rfl|rfl|rfl
         . exact A0.mpr ⟨(A0.mp d1.1).1,a5.mp d1.2⟩
         . exact A0.mpr ⟨hw,a5.mp c2⟩
         . exact A0.mpr ⟨a3.1,a5.mp q6⟩
       have q7:({wg,w,w0}: Finset (Fin v)).card=3 :=(by rw[D0,C5 (Ne.symm s3)];simp[b4,a0]);have r1:=C8 j3;rw[q7,f2] at r1;omega
     rcases a3.2.2.2.2.2.2.2.2 z hz (by rw[<-Q] at hadj;exact hadj) with hz1|hz2
     . refine⟨e.length+2*j,by rw[m];omega,?_,?_⟩
       . dsimp only[wOf];rw[E2 (by omega),E6 (by omega)];have N:(e.length+2*j-e.length)/2=j :=(by omega)
         convert Q using 2;simp[N]
       . dsimp only[zOf];rw[E2 (by omega),E6 (by omega),K3 (by omega)];have N:(e.length+2*j-e.length)/2=j :=(by omega)
         convert hz1.symm using 2;simp[N]
     . refine⟨e.length+2*j+1,by rw[m];omega,?_,?_⟩
       . dsimp only[wOf];rw[E2 (by omega),E6 (by omega)];have N:(e.length+2*j+1-e.length)/2=j :=(by omega)
         convert Q using 2;simp[N]
       . dsimp only[zOf];rw[E2 (by omega),E6 (by omega),G1 (by omega)];have N:(e.length+2*j+1-e.length)/2=j :=(by omega)
         convert hz2.symm using 2;simp[N]
noncomputable def p9 (fZ:Nat->Fin v):List Nat->List (List Nat)
 | []=>[]
 | a::rest =>
  (a::rest.filter (fun i=>decide (fZ i=fZ a)))::
   p9 fZ (rest.filter (fun i=>decide (fZ i≠fZ a)))
termination_by rem=>rem.length
decreasing_by
 simp only[List.length_unattach];exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))
lemma Y9 {t:ℕ} (hE:IsEgr G 3 8 (2*t)) {v0:Fin v} (T:nF G v0)
  (hNoB4:∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2)
  (S:StubData T):
  let H:=c5 T;let P:=p9 S.zOf (List.range (g8 H).length)
  P∈fA t H /\
  (∀B∈P,∃z∈r6 T,(∀i∈B,S.zOf i=z)/\(∀i<(g8 H).length,S.zOf i=z->i∈B)) /\
  (∀i<(g8 H).length,∀j<(g8 H).length,(∃B∈P,i∈B/\j∈B)↔S.zOf i=S.zOf j):=by
 let H:=c5 T;let e:=g8 H;let M:=e.length;have v3:∀u<12,o8 H u<=t:=fun u Q=>(aB hE T ⟨u,Q⟩).1
 have L:∀i (hi:i<M) j (hj:j<M),i≠j->S.zOf i=S.zOf j->m4 H (e[i]'hi) (e[j]'hj)=true:=by
  intro i hi j hj x3 J;have W:S.wOf i≠S.wOf j:=fun hw=>S.same_w_ne_z i hi j hj x3 hw J;have q6:(e[i]'hi).1≠(e[j]'hj).1:=fun h=>W ((S.id_eq_iff i hi j hj).mp h);have q:=S.w_mem_B4 i hi;have r:=S.w_mem_B4 j hj;have e0:=S.z_mem_B5 i hi;have b4:S.zOf i∉g9 T:=(A0.mp e0).2.1;have X:S.zOf i∉d6 T:=(A0.mp e0).2.2.1;have b5:=S.adj_wz i hi;have c0:G.Adj (S.wOf j) (S.zOf i):=J▸S.adj_wz j hj
  have N:∀x∈(e[i]'hi).2,∀y∈(e[j]'hj).2,x/2≠y/2:=by
   intro x hx y hy n2;rw[<-S.b3List_eq i hi] at hx;rw[<-S.b3List_eq j hj] at hy;obtain⟨R,h5⟩:=(a9 T).mp hx;obtain⟨k1,u1⟩:=(a9 T).mp hy;by_cases q7:x=y
   . subst q7;have b0:[T.b3 ⟨x,R⟩,S.wOf i,S.zOf i,S.wOf j].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>(a7.mp q).1 (h▸T.iV _),fun h=>b4 (h▸T.iV _),fun h=>(a7.mp r).1 (h▸T.iV _)⟩,⟨fun h=>X (h▸q),W⟩,fun h=>X (h▸r)⟩);exact iR hE b0 (a5.mp h5) b5 c0.symm (a5.mp u1).symm
   . let s:Fin 6:=⟨x/2,by omega⟩;have hy_s:(⟨y/2,by omega⟩:Fin 6)=s:=A9 n2.symm;have b0:[T.b2 s,T.b3 ⟨x,R⟩,S.wOf i,S.zOf i,S.wOf j,T.b3 ⟨y,k1⟩].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨T.jL s _,fun h=>(a7.mp q).1 (h▸T.iW s),fun h=>b4 (h▸T.iW s),fun h=>(a7.mp r).1 (h▸T.iW s),T.jL s _⟩,⟨fun h=>(a7.mp q).1 (h▸T.iV _),fun h=>b4 (h▸T.iV _),fun h=>(a7.mp r).1 (h▸T.iV _),fun h=>q7 (A7 Fin.val (T.jS h))⟩,⟨fun h=>X (h▸q),W,fun h=>(a7.mp q).1 (h.symm▸T.iV _)⟩,⟨fun h=>X (h▸r),fun h=>b4 (h.symm▸T.iV _)⟩,fun h=>(a7.mp r).1 (h.symm▸T.iV _)⟩)
     exact eN hE b0 (T.adj23 ⟨x,R⟩) (a5.mp h5) b5 c0.symm
       (a5.mp u1).symm (hy_s▸(T.adj23 ⟨y,k1⟩).symm)
  have r1:∀w∈H,¬(w.any (fun x=>(e[i]'hi).2.contains x)&&w.any (fun y=>(e[j]'hj).2.contains y))=true:=by
   intro w hw q4;simp only[C6,F1,D9] at q4;obtain⟨⟨x,hxw,u2⟩,⟨y,hyw,u3⟩⟩:=q4;have w3:w∈(d2 T).toList.map (d4 T):=(k5 T).subset hw;obtain⟨w0,hw0,rfl⟩:=D3.mp w3;have h6:w0∈d6 T:=(A0.mp (F2.mp hw0)).1;have q7:x≠y:=fun h=>N x u2 y u3 (by rw[h])
   have hw0i:w0≠S.wOf i:=fun h=>by
     subst h;rw[S.b3List_eq i hi] at hyw;exact N y hyw y u3 rfl
   have hw0j:w0≠S.wOf j:=fun h=>by
     subst h;rw[S.b3List_eq j hj] at hxw;exact N x u2 x hxw rfl
   rw[<-S.b3List_eq i hi] at u2;rw[<-S.b3List_eq j hj] at u3;obtain⟨R,h5⟩:=(a9 T).mp u2;obtain⟨k1,u1⟩:=(a9 T).mp u3;have hxw0:=((a9 T).mp hxw).2;have hyw0:=((a9 T).mp hyw).2;have b0:[T.b3 ⟨x,R⟩,S.wOf i,S.zOf i,S.wOf j,T.b3 ⟨y,k1⟩,w0].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>(a7.mp q).1 (h▸T.iV _),fun h=>b4 (h▸T.iV _),fun h=>(a7.mp r).1 (h▸T.iV _),fun h=>q7 (A7 Fin.val (T.jS h)),fun h=>(a7.mp h6).1 (h▸T.iV _)⟩,⟨fun h=>X (h▸q),W,fun h=>(a7.mp q).1 (h.symm▸T.iV _),hw0i.symm⟩,⟨fun h=>X (h▸r),fun h=>b4 (h.symm▸T.iV _),fun h=>X (h▸h6)⟩,⟨fun h=>(a7.mp r).1 (h.symm▸T.iV _),hw0j.symm⟩,fun h=>(a7.mp h6).1 (h▸T.iV _)⟩)
   exact eN hE b0 (a5.mp h5) b5 c0.symm
     (a5.mp u1).symm (a5.mp hyw0) (a5.mp hxw0).symm
  unfold m4;have h1:((e[i]'hi).1 !=(e[j]'hj).1)=true:=P1.mpr q6;have h2:((e[i]'hi).2.any (fun x=>(e[j]'hj).2.any (fun y=>x/2==y/2)))=false :=(by rw[R7];intro x hx;intro ht;obtain⟨y,hy,heq⟩:=F1.mp ht;exact N x hx y hy (E3.mp heq));have h3:(H.any (fun w=>w.any (fun x=>(e[i]'hi).2.contains x)&&w.any (fun y=>(e[j]'hj).2.contains y)))=false :=(by rw[R7];intro w hw;intro ht;exact r1 w hw ht);rw[h1,h2,h3];rfl
 have k2:∀(rem:List Nat),rem.Nodup->(∀i∈rem,i<M) -> ∀z:Fin v,(rem.filter (fun i=>decide (S.zOf i=z))).length<=3:=by
  intro rem b0 V z;let F:=rem.filter (fun i=>decide (S.zOf i=z));have hndF:F.Nodup:=b0.filter _
  have hinj:V0 S.wOf (F.toFinset:Set Nat):=by
   intro i hi j hj hweq;have m3:=C3.mp (B9.mp hi);have hfj:=C3.mp (B9.mp hj);by_contra x3
   exact S.same_w_ne_z i (V i m3.1) j (V j hfj.1) x3 hweq
     ((I1 m3.2).trans (I1 hfj.2).symm)
  have n2:F.toFinset.image S.wOf⊆G.neighborFinset z :=(by intro w hw;obtain⟨i,hi,rfl⟩:=A4.mp hw;have m3:=C3.mp (B9.mp hi);rw[D4];exact (I1 m3.2▸S.adj_wz i (V i m3.1)).symm)
  calc F.length=F.toFinset.card:=(I5 hndF).symm
   _=(F.toFinset.image S.wOf).card:=(K5 hinj).symm
   _<=(G.neighborFinset z).card:=C8 n2
   _=3:=hE.1 z
 let m (u:Fin 12) (z:Fin v):Prop :=
  (∃w1∈d6 T,u∈a8 T w1/\G.Adj w1 z) /\
  (∃w2∈d6 T,d9 T w2 ⟨x7 (u.val/2),by unfold x7;split_ifs with h <;> (simp only[E3] at h;omega)⟩/\G.Adj w2 z)
 have p0:∀(B:List Nat) (z:Fin v) (hz:z∈r6 T),(∀i∈B,i<M/\S.zOf i=z)->(∀i<M,S.zOf i=z->i∈B) -> ∀u:Fin 12,o4 (B.map (fun a3=>e.getD a3 (0,[]))) u.val =
     if m u z then 1 else 0:=by
  intro B z hz j3 k0 u;unfold o4
  have u4:((B.map (fun a3=>e.getD a3 (0,[]))).any (fun s=>s.2.contains u.val)&&(B.map (fun a3=>e.getD a3 (0,[]))).any (fun s=>s.2.any (fun x=>x/2==x7 (u.val/2))))=true ↔
     m u z:=by
   simp only[C6,F1,D3,D9,E3];constructor
   . rintro⟨⟨_,⟨i,f1,rfl⟩,t0⟩,⟨_,⟨j,f2,rfl⟩,x,u0,C⟩⟩;have ⟨hiM,hzi⟩:=j3 i f1;have ⟨hjM,hzj⟩:=j3 j f2;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiM] at t0;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjM] at u0;dsimp only[Option.getD_some] at t0 u0;rw[<-S.b3List_eq i hiM] at t0;rw[<-S.b3List_eq j hjM] at u0;obtain⟨_,hum⟩:=(a9 T).mp t0;obtain⟨R,h5⟩:=(a9 T).mp u0;exact⟨⟨S.wOf i,S.w_mem_B4 i hiM,hum,hzi▸S.adj_wz i hiM⟩,⟨S.wOf j,S.w_mem_B4 j hjM,⟨⟨x,R⟩,h5,C⟩,hzj▸S.adj_wz j hjM⟩⟩
   . rintro⟨⟨w1,i3,huw1,j0⟩,⟨w2,z3,⟨x,hxw2,C⟩,hadj2⟩⟩;obtain⟨i,hiM,rfl,hzi⟩:=S.surj w1 i3 z hz j0;obtain⟨j,hjM,rfl,hzj⟩:=S.surj w2 z3 z hz hadj2;refine⟨⟨e.getD i (0,[]),⟨i,k0 i hiM hzi,rfl⟩,?_⟩,⟨e.getD j (0,[]),⟨j,k0 j hjM hzj,rfl⟩,x.val,?_,C⟩⟩
     . rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiM];dsimp only[Option.getD_some];rw[<-S.b3List_eq i hiM];exact (a9 T).mpr ⟨u.isLt,huw1⟩
     . rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjM];dsimp only[Option.getD_some];rw[<-S.b3List_eq j hjM];exact (a9 T).mpr ⟨x.isLt,hxw2⟩
  by_cases hp:m u z
  . rw[K3 (u4.mpr hp),K3 hp]
  . rw[G1 (fun h=>hp (u4.mp h)),G1 hp]
 have e1:∀i (hi:i<M) u,u<12->o4 [e.getD i (0,[])] u=0:=by
  intro i hi u Q;unfold o4;rw[G1];intro h;simp only[C6,M1,R3,O6,D9,F1,E3] at h;obtain⟨d0,x,d1,C⟩:=h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at d0 d1;dsimp only[Option.getD_some] at d0 d1;rw[<-S.b3List_eq i hi] at d0 d1;obtain⟨_,hum⟩:=(a9 T).mp d0;obtain⟨R,h5⟩:=(a9 T).mp d1
  have hne:(⟨x,R⟩:Fin 12)≠⟨u,Q⟩:=fun h=>by
   have hv:=A7 Fin.val h;dsimp at hv
   unfold x7 at C;split_ifs at C with h0 <;> (simp only[E3] at h0;omega)
  have hbr:=f3 hE T (S.w_mem_B4 i hi) h5 hum hne
  dsimp at hbr;unfold x7 at C;split_ifs at C with h0 <;> (simp only[E3] at h0;omega)
 have p1:∀(n:Nat) (rem:List Nat),rem.length<=n->rem.Nodup->(∀i∈rem,i<M)->(∀i∈rem,∀j<M,S.zOf j=S.zOf i->j∈rem) ->
   let Y:Finset (Fin v):=rem.toFinset.image S.zOf
   let need:=(List.range 12).map (fun u =>
     if Q:u<12 then (Y.filter (m ⟨u,Q⟩)).card else 0)
   bM H e rem need (p9 S.zOf rem) /\
   (∀B∈p9 S.zOf rem,∃z∈r6 T,(∀i∈B,S.zOf i=z)/\(∀i<M,S.zOf i=z->i∈B)) /\
   (∀i∈rem,∀j∈rem,(∃B∈p9 S.zOf rem,i∈B/\j∈B)↔S.zOf i=S.zOf j):=by
  intro n;induction n with
  | zero =>
   intro rem v2 _ _ _;have hr:rem=[]:=V4 (by omega);subst hr;refine⟨?_,fun B hB=>by simp[p9] at hB,fun i hi=>by cases hi⟩;unfold p9 bM;rw[E0];intro x hx;obtain⟨u,_,rfl⟩:=D3.mp hx
   split_ifs <;> simp
  | succ n ih =>
   intro rem v2 b0 V h4;rcases rem with _|⟨a,o⟩
   . refine⟨?_,fun B hB=>by simp[p9] at hB,fun i hi=>by cases hi⟩;unfold p9 bM;rw[E0];intro x hx;obtain⟨u,_,rfl⟩:=D3.mp hx
     split_ifs <;> simp
   . have Z:=B5.mp b0;have c1:a<M:=V a A3;have e0:S.zOf a∈r6 T:=S.z_mem_B5 a c1;let p:Nat->Bool:=fun i=>decide (S.zOf i=S.zOf a);have hpa:p a=true:=decide_eq_true rfl;have r2:(o.filter p).length<=2 :=(by have h3:=k2 (a::o) b0 V (S.zOf a);simp only[H6,decide_true,↓reduceIte,D7] at h3;change (o.filter (fun i=>decide (S.zOf i=S.zOf a))).length<=2;omega);let a0:=a::o.filter p;let O:=o.filter (fun i=>decide (S.zOf i≠S.zOf a));have U:O=o.filter (fun i=>!p i):=(by apply F6;intro x _;simp[p])
     have e2:=ih O (by simp only[O,D7] at v2 ⊢;have:=List.length_filter_le (fun i=>decide (S.zOf i≠S.zOf a)) o;omega)
       (Z.2.filter _) (fun i hi=>V i (A2 _ (C3.mp hi).1))
       (fun i hi j hjM J=>by
         have s0:=C3.mp hi;have y0:=h4 i (A2 _ s0.1) j hjM J;have v1:S.zOf j≠S.zOf a:=J.symm▸I1 s0.2;rcases A1.mp y0 with rfl|hjr
         . exact (v1 rfl).elim
         . exact C3.mpr ⟨hjr,decide_eq_true v1⟩)
     let Y:=(a::o).toFinset.image S.zOf;let a1:=O.toFinset.image S.zOf;have p2:S.zOf a∉a1 :=(by intro hm;obtain⟨j,hj,hzj⟩:=A4.mp hm;exact I1 (C3.mp (B9.mp hj)).2 hzj)
     have k3:Y=insert (S.zOf a) a1:=by
       ext z;simp only[Y,a1,B4,A4,B9,A1,O,C3,B6]
       constructor
       . rintro⟨i,rfl|j1,rfl⟩
         . exact B8 rfl
         . by_cases hEq:S.zOf i=S.zOf a
           . exact B8 hEq
           . exact B7 ⟨i,⟨j1,hEq⟩,rfl⟩
       . rintro (rfl|⟨i,⟨j1,_⟩,rfl⟩)
         . exact⟨a,B8 rfl,rfl⟩
         . exact⟨i,B7 j1,rfl⟩
     have E:∀i∈a0,i<M/\S.zOf i=S.zOf a:=by
       intro i hi;rcases A1.mp hi with rfl|s0
       . exact⟨c1,rfl⟩
       . have hf:=C3.mp s0;exact⟨V i (A2 _ hf.1),I1 hf.2⟩
     have I:∀i<M,S.zOf i=S.zOf a->i∈a0:=by
       intro i hiM hzi;have y1:=h4 a A3 i hiM hzi;rcases A1.mp y1 with rfl|j1
       . exact A3
       . exact A2 _ (C3.mpr ⟨j1,decide_eq_true hzi⟩)
     have m1:o9
         ((List.range 12).map (fun u=>if Q:u<12 then (Y.filter (m ⟨u,Q⟩)).card else 0))
         (a0.map (fun a3=>e.getD a3 (0,[]))) =
         some ((List.range 12).map (fun u=>if Q:u<12 then (a1.filter (m ⟨u,Q⟩)).card else 0)):=by
       have e3:∀u (Q:u<12),(Y.filter (m ⟨u,Q⟩)).card =
            (a1.filter (m ⟨u,Q⟩)).card+o4 (a0.map (fun a3=>e.getD a3 (0,[]))) u:=by
         intro u Q;rw[p0 a0 (S.zOf a) e0 E I ⟨u,Q⟩,k3,Finset.filter_insert];by_cases hp:m ⟨u,Q⟩ (S.zOf a)
         . rw[K3 hp,K3 hp,D0 (fun hm=>p2 (A0.mp hm).1)]
         . rw[G1 hp,G1 hp];omega
       unfold o9;have hall:(List.range 12).all (fun u=>o4 (a0.map (fun a3=>e.getD a3 (0,[]))) u<=((List.range 12).map (fun u=>if Q:u<12 then (Y.filter (m ⟨u,Q⟩)).card else 0)).getD u 0)=true :=(by rw[E0];intro u Q;have A:=E7.mp Q;rw[B6,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range A];simp only[Option.map_some,Option.getD_some,E6 A,e3 u A];omega);rw[K3 hall]
       congr 1
       apply E8;intro u Q;have A:=E7.mp Q;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range A];simp only[Option.map_some,Option.getD_some,E6 A,e3 u A];omega
     have c2:p9 S.zOf (a::o)=a0::p9 S.zOf O:=by
       conv_lhs=>unfold p9
     refine⟨?_,?_,?_⟩
     . rw[c2];refine⟨O,?_,_,m1,e2.1⟩
       rcases y7 p o r2 with⟨h0,h1⟩|⟨pre,b,post,K,hf,hnf⟩ |
         ⟨pre,b,mid,c,tail,K,hf,hnf⟩
       . left;refine⟨by simp[a0,h0],by rw[U,h1],fun u Q=>e1 a c1 u Q⟩
       . right;left;have a2:b∈o :=(by rw[K];simp);have h7:b<M:=V b (A2 _ a2);have y2:a≠b:=fun h=>Z.1 (h▸a2);have s1:S.zOf b=S.zOf a :=(by have hm:b∈o.filter p :=(by rw[hf];simp);exact I1 (C3.mp hm).2);have i0:m4 H (e.getD a (0,[])) (e.getD b (0,[]))=true :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem c1,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h7];exact L a c1 b h7 y2 s1.symm);exact⟨pre,b,post,K,by simp[a0,hf],by rw[U,hnf],i0⟩
       . right;right;have a2:b∈o :=(by rw[K];simp);have q0:c∈o :=(by rw[K];simp);have h7:b<M:=V b (A2 _ a2);have s2:c<M:=V c (A2 _ q0);have y2:a≠b:=fun h=>Z.1 (h▸a2);have hca:a≠c:=fun h=>Z.1 (h▸q0);have hbc:b≠c :=(by have q1:=Z.2;rw[K,J0] at q1;have y3:=B5.mp q1.2.1;intro h;subst h;exact y3.1 (by simp));have s1:S.zOf b=S.zOf a :=(by have hm:b∈o.filter p :=(by rw[hf];simp);exact I1 (C3.mp hm).2);have hzc:S.zOf c=S.zOf a :=(by have hm:c∈o.filter p :=(by rw[hf];simp);exact I1 (C3.mp hm).2);have i0:m4 H (e.getD a (0,[])) (e.getD b (0,[]))=true :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem c1,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h7];exact L a c1 b h7 y2 s1.symm);have z0:m4 H (e.getD a (0,[])) (e.getD c (0,[]))=true :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem c1,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem s2];exact L a c1 c s2 hca hzc.symm);have z1:m4 H (e.getD b (0,[])) (e.getD c (0,[]))=true :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h7,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem s2];exact L b h7 c s2 hbc (s1.trans hzc.symm));exact⟨pre,b,mid,c,tail,K,by simp[a0,hf],by rw[U,hnf],i0,z0,z1⟩
     . intro B hB;rw[c2] at hB;rcases A1.mp hB with rfl|j2
       . exact⟨S.zOf a,e0,fun i hi=>(E i hi).2,I⟩
       . exact e2.2.1 B j2
     . intro i hi j hj;rw[c2];by_cases i1:S.zOf i=S.zOf a
       . constructor
         . rintro⟨B,hB,f1,f2⟩;rcases A1.mp hB with rfl|j2
           . exact i1.trans (E j f2).2.symm
           . obtain⟨z',_,q5,_⟩:=e2.2.1 B j2;exact (q5 i f1).trans (q5 j f2).symm
         . intro J;exact⟨a0,A3,I i (V i hi) i1,I j (V j hj) (J.symm.trans i1)⟩
       . have q2:i∈O:=by
           rcases A1.mp hi with rfl|j1
           . exact (i1 rfl).elim
           . exact C3.mpr ⟨j1,decide_eq_true i1⟩
         constructor
         . rintro⟨B,hB,f1,f2⟩;rcases A1.mp hB with rfl|j2
           . exact (i1 (E i f1).2).elim
           . obtain⟨z',_,q5,_⟩:=e2.2.1 B j2;exact (q5 i f1).trans (q5 j f2).symm
         . intro J;have hja:S.zOf j≠S.zOf a:=J▸i1
           have q3:j∈O:=by
            rcases A1.mp hj with rfl|hjr
            . exact (hja rfl).elim
            . exact C3.mpr ⟨hjr,decide_eq_true hja⟩
           obtain⟨B,j2,f1,f2⟩:=(e2.2.2 i q2 j q3).mpr J;exact⟨B,A2 _ j2,f1,f2⟩
 have i2:=p1 M (List.range M) (by simp) O1 (fun i hi=>E7.mp hi)
  (fun _ _ j hjM _=>E7.mpr hjM)
 have m2:(List.range 12).map (fun u =>
   if Q:u<12 then (((List.range M).toFinset.image S.zOf).filter (m ⟨u,Q⟩)).card else 0)=(List.range 12).map (fun u=>t-o8 H u):=by
  apply E8;intro u Q;have A:=E7.mp Q;rw[E6 A];have hdeq:=(aB hE T ⟨u,A⟩).2 hNoB4
  have z2:((List.range M).toFinset.image S.zOf).filter (m ⟨u,A⟩) =
     (r6 T).filter (m ⟨u,A⟩):=by
   ext z;simp only[A0,A4,B9,E7]
   constructor
   . rintro⟨⟨i,hiM,rfl⟩,hp⟩;exact⟨S.z_mem_B5 i hiM,hp⟩
   . rintro⟨hz5,hp⟩;obtain⟨w1,i3,_,j0⟩:=hp.1;obtain⟨i,hiM,_,hzi⟩:=S.surj w1 i3 z hz5 j0;exact⟨⟨i,hiM,hzi⟩,hp⟩
  rw[z2];dsimp only[H,m] at hdeq ⊢;omega
 refine⟨?_,i2.2.1,fun i hi j hj=>i2.2.2 i (E7.mpr hi) j (E7.mpr hj)⟩;unfold fA;have s3:(List.range 12).any (fun u=>o8 H u>t)=false :=(by rw[R7];intro u Q ht;have:=I1 ht;have:=v3 u (E7.mp Q);omega);rw[G1 (by rw[s3];decide)];have hvp:=m2▸i2.1
 simpa using bZ H e (M+1) (List.range M) _ [] _ [] (by simp) (by simp) hvp
lemma X7 {v0:Fin v} (T:nF G v0) {o:List Nat}
  (m:o∈c5 T):∃w∈d2 T,d4 T w=o:=by
 obtain⟨w,q,e⟩:=D3.mp ((k5 T).subset m);exact⟨w,F2.mp q,e⟩
lemma aO {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {e m o:Fin v} (r:e∈d6 T) (A:m∈d6 T) (C:o∈d6 T)
  (E:G.Adj e m) (I:o≠e) (J:o≠m)
  {a b:Fin 12} (K:a≠b)
  (L:a∈a8 T e) (N:a∈a8 T o)
  (O:b∈a8 T o) (P:b∈a8 T m):False:=by
 have q:e≠m:=G.ne_of_adj E;have F:[e,T.b3 a,o,T.b3 b,m].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>(a7.mp r).1 (h.symm▸T.iV a),I.symm,fun h=>(a7.mp r).1 (h.symm▸T.iV b),q⟩,⟨fun h=>(a7.mp C).1 (h▸T.iV a),fun h=>K (T.jS h),fun h=>(a7.mp A).1 (h▸T.iV a)⟩,⟨fun h=>(a7.mp C).1 (h.symm▸T.iV b),J⟩,fun h=>(a7.mp A).1 (h▸T.iV b)⟩)
 exact iS hE F (a5.mp L).symm (a5.mp N)
  (a5.mp O).symm (a5.mp P) E.symm
lemma W6 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {e m o q:Fin v} (r:e∈d6 T) (A:m∈d6 T)
  (C:o∈d6 T) (E:q∈d6 T)
  (I:G.Adj e m)
  (K:o≠e) (L:o≠m) (N:q≠e) (O:q≠m) (P:o≠q)
  {a c b:Fin 12} (Q:a≠c) (R:a≠b) (U:c≠b)
  (V:a∈a8 T e) (W:a∈a8 T o)
  (X:c∈a8 T o) (Y:c∈a8 T q)
  (Z:b∈a8 T q) (a0:b∈a8 T m):False:=by
 have F:e≠m:=G.ne_of_adj I;have J:[e,T.b3 a,o,T.b3 c,q,T.b3 b,m].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>(a7.mp r).1 (h.symm▸T.iV a),K.symm,fun h=>(a7.mp r).1 (h.symm▸T.iV c),N.symm,fun h=>(a7.mp r).1 (h.symm▸T.iV b),F⟩,⟨fun h=>(a7.mp C).1 (h▸T.iV a),fun h=>Q (T.jS h),fun h=>(a7.mp E).1 (h▸T.iV a),fun h=>R (T.jS h),fun h=>(a7.mp A).1 (h▸T.iV a)⟩,⟨fun h=>(a7.mp C).1 (h.symm▸T.iV c),P,fun h=>(a7.mp C).1 (h.symm▸T.iV b),L⟩,⟨fun h=>(a7.mp E).1 (h▸T.iV c),fun h=>U (T.jS h),fun h=>(a7.mp A).1 (h▸T.iV c)⟩,⟨fun h=>(a7.mp E).1 (h.symm▸T.iV b),O⟩,fun h=>(a7.mp A).1 (h▸T.iV b)⟩)
 exact gR hE J (a5.mp V).symm (a5.mp W)
  (a5.mp X).symm (a5.mp Y)
  (a5.mp Z).symm (a5.mp a0) I.symm
lemma Y0 {l:ℕ} (hE:IsEgr G 3 8 l) {v0:Fin v} (T:nF G v0)
  {q r A:Fin v} (e:q∈d6 T) (m:r∈d6 T) (o:A∈d6 T)
  (E:G.Adj q r) (K:A≠q) (L:A≠r)
  {a c b:Fin 12} (N:a≠c) (O:a≠b) (P:c≠b) (F:a.val/2=c.val/2)
  (Q:a∈a8 T q) (R:c∈a8 T A)
  (U:b∈a8 T A) (V:b∈a8 T r):False:=by
 have C:q≠r:=G.ne_of_adj E;let s:Fin 6:=⟨a.val/2,by omega⟩;have I:(⟨c.val/2,by omega⟩:Fin 6)=s:=A9 F.symm;have J:[q,T.b3 a,T.b2 s,T.b3 c,A,T.b3 b,r].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>(a7.mp e).1 (h.symm▸T.iV a),fun h=>(a7.mp e).1 (h.symm▸T.iW s),fun h=>(a7.mp e).1 (h.symm▸T.iV c),K.symm,fun h=>(a7.mp e).1 (h.symm▸T.iV b),C⟩,⟨(T.jL s a).symm,fun h=>N (T.jS h),fun h=>(a7.mp o).1 (h▸T.iV a),fun h=>O (T.jS h),fun h=>(a7.mp m).1 (h▸T.iV a)⟩,⟨T.jL s c,fun h=>(a7.mp o).1 (h▸T.iW s),T.jL s b,fun h=>(a7.mp m).1 (h▸T.iW s)⟩,⟨fun h=>(a7.mp o).1 (h▸T.iV c),fun h=>P (T.jS h),fun h=>(a7.mp m).1 (h▸T.iV c)⟩,⟨fun h=>(a7.mp o).1 (h.symm▸T.iV b),L⟩,fun h=>(a7.mp m).1 (h▸T.iV b)⟩)
 exact gR hE J (a5.mp Q).symm (T.adj23 a).symm
  (I▸T.adj23 c) (a5.mp R) (a5.mp U).symm
  (a5.mp V) E.symm
lemma fQ (hE:IsEgr G 3 8 10) {v0:Fin v} (T:nF G v0)
  (a1:c5 T=H7):
  ∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2:=by
 have A:∀xs:List Nat,xs∈H7 -> ∃w∈d6 T,d4 T w=xs:=fun xs h5=>by
  obtain⟨w,hw,e3⟩:=X7 T (a1.symm▸h5);exact⟨w,(A0.mp hw).1,e3⟩
 have e:∀{w:Fin v} {xs:List Nat},d4 T w=xs -> ∀(x:Fin 12),x.val∈xs->x∈a8 T w:=fun {w xs} h x hx =>
  ((a9 T).mp (h.symm▸hx)).2
 have m:∀{w1 w2:Fin v},d4 T w1≠d4 T w2->w1≠w2 :=
  fun h he=>h (by rw[he])
 obtain⟨h7,R,r⟩:=A [0,4,8] (by decide);obtain⟨f1,K,o⟩:=A [1,7,10] (by decide);obtain⟨f2,L,q⟩:=A [2,5,11] (by decide);obtain⟨i3,c0,O⟩:=A [2,6] (by decide);obtain⟨j0,c1,P⟩:=A [3,8] (by decide);obtain⟨j1,c2,Q⟩:=A [7,9] (by decide)
 have J:∀w∈d6 T,d4 T w∈([[0,4,8],[0,6],[1,7,10],[2,5,11],[2,6],[3,8],[3,10],[5,9],[7,9],[1],[4],[11]]:List (List Nat)):=by
  intro w hw;have i2:=g4 hE T hw;by_cases a2:2<=(a8 T w).card
  . have hm:d4 T w∈H7 :=
     a1▸(k5 T).symm.subset (D3.mpr ⟨w,F2.mpr (A0.mpr ⟨hw,a2⟩),rfl⟩)
    simp only[H7,A1,A6,D8] at hm ⊢;tauto
  . have a3:(a8 T w).card=1 :=(by omega);obtain⟨u,a0⟩:=L6.mp a3;have b0:u∈a8 T w :=(by rw[a0];simp)
    have d1:d4 T w=[u.val]:=by
     have X:(d4 T w).length=1:=by rw[o6 T w,a3]
     rcases hl:d4 T w with _|⟨x,_|_⟩ <;> try (rw[hl] at X;simp at X)
     have hm:=(a9 T).mpr ⟨u.isLt,b0⟩;rw[hl,Q0] at hm;rw[hm]
    have h6:m5 H7 u.val<2 :=(by rw[<-a1,z7 hE T u];have b4:(d2 T).filter (fun x=>u∈a8 T x)⊆(l8 T u).erase w :=(by intro x hx;rw[A0] at hx;refine D5.mpr ⟨fun h=>by subst h;have:=(A0.mp hx.1).2;omega,A0.mpr ⟨(A0.mp hx.1).1,a5.mp hx.2⟩⟩);have Y:w∈l8 T u:=A0.mpr ⟨hw,a5.mp b0⟩;have e0:=C8 b4;rw[G8 Y,r8 hE T u] at e0;omega)
    have U:u.val=1\/u.val=4\/u.val=11:=by
     fin_cases u <;> simp_all [m5,H7]
    rw[d1];rcases U with h|h|h <;> simp[h]
 have I:∀{w1 w2:Fin v},w1∈d6 T->w2∈d6 T->G.Adj w1 w2->((d4 T w1=[0,6]/\d4 T w2=[11])\/(d4 T w1=[2,6]/\d4 T w2=[11])\/(d4 T w1=[3,8]/\d4 T w2=[4])\/(d4 T w1=[3,10]/\d4 T w2=[4])\/(d4 T w1=[5,9]/\d4 T w2=[1])\/(d4 T w1=[7,9]/\d4 T w2=[1])\/(d4 T w1=[1]/\d4 T w2=[4])\/(d4 T w1=[1]/\d4 T w2=[11])\/(d4 T w1=[4]/\d4 T w2=[11]))->False:=by
  intro w1 w2 C E hadj Z;rcases Z with⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  . exact W6 hE T C E c0 L hadj
     (m (by rw[O,h1];decide)) (m (by rw[O,h2];decide))
     (m (by rw[q,h1];decide)) (m (by rw[q,h2];decide))
     (m (by rw[O,q];decide))
     (by decide:(6:Fin 12)≠2) (by decide:(6:Fin 12)≠11) (by decide:(2:Fin 12)≠11)
     (e h1 6 (by decide)) (e O 6 (by decide))
     (e O 2 (by decide)) (e q 2 (by decide))
     (e q 11 (by decide)) (e h2 11 (by decide))
  . exact aO hE T C E L hadj
     (m (by rw[q,h1];decide)) (m (by rw[q,h2];decide))
     (by decide:(2:Fin 12)≠11)
     (e h1 2 (by decide)) (e q 2 (by decide))
     (e q 11 (by decide)) (e h2 11 (by decide))
  . exact aO hE T C E R hadj
     (m (by rw[r,h1];decide)) (m (by rw[r,h2];decide))
     (by decide:(8:Fin 12)≠4)
     (e h1 8 (by decide)) (e r 8 (by decide))
     (e r 4 (by decide)) (e h2 4 (by decide))
  . exact W6 hE T C E c1 R hadj
     (m (by rw[P,h1];decide)) (m (by rw[P,h2];decide))
     (m (by rw[r,h1];decide)) (m (by rw[r,h2];decide))
     (m (by rw[P,r];decide))
     (by decide:(3:Fin 12)≠8) (by decide:(3:Fin 12)≠4) (by decide:(8:Fin 12)≠4)
     (e h1 3 (by decide)) (e P 3 (by decide))
     (e P 8 (by decide)) (e r 8 (by decide))
     (e r 4 (by decide)) (e h2 4 (by decide))
  . exact W6 hE T C E c2 K hadj
     (m (by rw[Q,h1];decide)) (m (by rw[Q,h2];decide))
     (m (by rw[o,h1];decide)) (m (by rw[o,h2];decide))
     (m (by rw[Q,o];decide))
     (by decide:(9:Fin 12)≠7) (by decide:(9:Fin 12)≠1) (by decide:(7:Fin 12)≠1)
     (e h1 9 (by decide)) (e Q 9 (by decide))
     (e Q 7 (by decide)) (e o 7 (by decide))
     (e o 1 (by decide)) (e h2 1 (by decide))
  . exact aO hE T C E K hadj
     (m (by rw[o,h1];decide)) (m (by rw[o,h2];decide))
     (by decide:(7:Fin 12)≠1)
     (e h1 7 (by decide)) (e o 7 (by decide))
     (e o 1 (by decide)) (e h2 1 (by decide))
  . exact Y0 hE T C E R hadj
     (m (by rw[r,h1];decide)) (m (by rw[r,h2];decide))
     (by decide:(1:Fin 12)≠0) (by decide:(1:Fin 12)≠4) (by decide:(0:Fin 12)≠4) rfl
     (e h1 1 (by decide)) (e r 0 (by decide))
     (e r 4 (by decide)) (e h2 4 (by decide))
  . exact Y0 hE T E C K hadj.symm
     (m (by rw[o,h2];decide)) (m (by rw[o,h1];decide))
     (by decide:(11:Fin 12)≠10) (by decide:(11:Fin 12)≠1) (by decide:(10:Fin 12)≠1) rfl
     (e h2 11 (by decide)) (e o 10 (by decide))
     (e o 1 (by decide)) (e h1 1 (by decide))
  . exact Y0 hE T C E L hadj
     (m (by rw[q,h1];decide)) (m (by rw[q,h2];decide))
     (by decide:(4:Fin 12)≠5) (by decide:(4:Fin 12)≠11) (by decide:(5:Fin 12)≠11) rfl
     (e h1 4 (by decide)) (e q 5 (by decide))
     (e q 11 (by decide)) (e h2 11 (by decide))
 intro w1 C w2 E hadj;have N:(d4 T w1).any (fun a=>(d4 T w2).any (fun b=>a/4==b/4))=false :=(by rw[R7];intro a ha ht;obtain⟨b,hb,d0⟩:=F1.mp ht;obtain⟨i0,h0⟩:=(a9 T).mp ha;obtain⟨i1,h4⟩:=(a9 T).mp hb;exact Y1 hE T C E hadj h0 h4 (E3.mp d0));have e1:=J w1 C;have e2:=J w2 E
 let V:List (List Nat):=
  [[0,4,8],[0,6],[1,7,10],[2,5,11],[2,6],[3,8],[3,10],[5,9],[7,9],[1],[4],[11]]
 let F:List (List Nat × List Nat):=
  [([0,6],[11]),([2,6],[11]),([3,8],[4]),([3,10],[4]),([5,9],[1]),([7,9],[1]),([1],[4]),([1],[11]),([4],[11])]
 have b5:V.all (fun L1=>V.all (fun L2=>L1.any (fun a=>L2.any (fun b=>a/4==b/4)) ||
    F.contains (L1,L2)||F.contains (L2,L1)))=true:=by decide
 have W:=E0.mp (E0.mp b5 (d4 T w1) e1) (d4 T w2) e2;rw[N] at W;simp only[K4,G2,D9,F,A1,A6,D8,Prod.mk.injEq] at W;rcases W with h|h
 . exact I C E hadj (by rcases h with h|h|h|h|h|h|h|h|h <;> simp[h])
 . exact I E C hadj.symm (by rcases h with h|h|h|h|h|h|h|h|h <;> simp[h])
lemma hA (hE:IsEgr G 3 8 10) {v0:Fin v} (T:nF G v0)
  (Z:c5 T=H7):False:=by
 have Q:=fQ hE T Z;have b0:∀u<12,1<=m5 (c5 T) u :=(by rw[Z];intro u hu;have R:(List.range 12).all (fun u=>decide (1<=m5 H7 u))=true :=(by decide);exact I1 (E0.mp R u (E7.mpr hu)));obtain⟨S⟩:=aZ (t:=5) hE T Q b0;have hP:=Y9 (t:=5) hE T Q S;have c1:p9 S.zOf (List.range (g8 (c5 T)).length)∈fA 5 H7 :=(by rw[<-Z];exact hP.1)
 have U:eX (p9 S.zOf (List.range (g8 (c5 T)).length))=true :=
  E0.mp gQ _ c1
 have e1:(g8 (c5 T)).length=12:=by rw[Z];decide
 have e:∀i (hi:i<12),((g8 (c5 T))[i]'(by omega)).1 =
   if i<6 then i else if i<8 then 6 else if i<10 then 7 else 8:=by
  intro i hi;have c2:((g8 (c5 T))[i]'(by omega)).1=((g8 (c5 T)).getD i (99,[])).1 :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)];rfl);rw[c2,Z];have R:(List.range 12).all (fun i=>((g8 H7).getD i (99,[])).1==(if i<6 then i else if i<8 then 6 else if i<10 then 7 else 8))=true :=(by decide);exact E3.mp (E0.mp R i (E7.mpr hi))
 have a2:S.wOf 6=S.wOf 7 :=
  (S.id_eq_iff 6 (by omega) 7 (by omega)).mp (by rw[e 6 (by omega),e 7 (by omega)];decide)
 have a3:S.wOf 8=S.wOf 9 :=
  (S.id_eq_iff 8 (by omega) 9 (by omega)).mp (by rw[e 8 (by omega),e 9 (by omega)];decide)
 have O:S.wOf 10=S.wOf 11 :=
  (S.id_eq_iff 10 (by omega) 11 (by omega)).mp (by rw[e 10 (by omega),e 11 (by omega)];decide)
 have a0:S.wOf 6≠S.wOf 8:=fun h=>by
  have:=(S.id_eq_iff 6 (by omega) 8 (by omega)).mpr h;rw[e 6 (by omega),e 8 (by omega)] at this;simp at this
 have V:S.wOf 6≠S.wOf 10:=fun h=>by
  have:=(S.id_eq_iff 6 (by omega) 10 (by omega)).mpr h;rw[e 6 (by omega),e 10 (by omega)] at this;simp at this
 have W:S.wOf 8≠S.wOf 10:=fun h=>by
  have:=(S.id_eq_iff 8 (by omega) 10 (by omega)).mpr h;rw[e 8 (by omega),e 10 (by omega)] at this;simp at this
 unfold eX at U;simp only[C6,F1,D9,P0,G2,E3] at U;obtain⟨⟨⟨B1,hB1,⟨⟨⟨h1B1,h2nB1⟩,h5nB1⟩,i1,hi1B1,hi1⟩,j1,hj1B1,hj1⟩,⟨B2,hB2,⟨⟨⟨h2B2,h1nB2⟩,h5nB2⟩,i2,hi2B2,hi2⟩,k2,hk2B2,hk2⟩⟩,⟨B3,hB3,⟨⟨⟨h5B3,h1nB3⟩,h2nB3⟩,j3,hj3B3,hj3⟩,k3,hk3B3,hk3⟩⟩:=U;obtain⟨z1,b4,a1,E⟩:=hP.2.1 B1 hB1;obtain⟨z2,b5,X,Y⟩:=hP.2.1 B2 hB2;obtain⟨z3,c0,P,_⟩:=hP.2.1 B3 hB3
 have d0:z1≠z2:=fun h =>
  (by simpa [D9] using h2nB1:2∉B1)
   (E 2 (by omega) ((X 2 h2B2).trans h.symm))
 have d1:z1≠z3:=fun h =>
  (by simpa [D9] using h5nB1:5∉B1)
   (E 5 (by omega) ((P 5 h5B3).trans h.symm))
 have e0:z2≠z3:=fun h =>
  (by simpa [D9] using h5nB2:5∉B2)
   (Y 5 (by omega) ((P 5 h5B3).trans h.symm))
 have F:G.Adj (S.wOf 6) z1:=by
  rcases hi1 with rfl|rfl
  . exact a1 6 hi1B1▸S.adj_wz 6 (by omega)
  . exact a2▸(a1 7 hi1B1▸S.adj_wz 7 (by omega))
 have I:G.Adj (S.wOf 8) z1:=by
  rcases hj1 with rfl|rfl
  . exact a1 8 hj1B1▸S.adj_wz 8 (by omega)
  . exact a3▸(a1 9 hj1B1▸S.adj_wz 9 (by omega))
 have J:G.Adj (S.wOf 6) z2:=by
  rcases hi2 with rfl|rfl
  . exact X 6 hi2B2▸S.adj_wz 6 (by omega)
  . exact a2▸(X 7 hi2B2▸S.adj_wz 7 (by omega))
 have A:G.Adj (S.wOf 10) z2:=by
  rcases hk2 with rfl|rfl
  . exact X 10 hk2B2▸S.adj_wz 10 (by omega)
  . exact O▸(X 11 hk2B2▸S.adj_wz 11 (by omega))
 have K:G.Adj (S.wOf 8) z3:=by
  rcases hj3 with rfl|rfl
  . exact P 8 hj3B3▸S.adj_wz 8 (by omega)
  . exact a3▸(P 9 hj3B3▸S.adj_wz 9 (by omega))
 have C:G.Adj (S.wOf 10) z3:=by
  rcases hk3 with rfl|rfl
  . exact P 10 hk3B3▸S.adj_wz 10 (by omega)
  . exact O▸(P 11 hk3B3▸S.adj_wz 11 (by omega))
 have L:=S.w_mem_B4 6 (by omega);have N:=S.w_mem_B4 8 (by omega);have r:=S.w_mem_B4 10 (by omega);have m:z1∉d6 T:=(A0.mp b4).2.2.1;have o:z2∉d6 T:=(A0.mp b5).2.2.1;have q:z3∉d6 T:=(A0.mp c0).2.2.1;have e2:[S.wOf 6,z1,S.wOf 8,z3,S.wOf 10,z2].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>m (h▸L),a0,fun h=>q (h▸L),V,fun h=>o (h▸L)⟩,⟨fun h=>m (h.symm▸N),d1,fun h=>m (h.symm▸r),d0⟩,⟨fun h=>q (h▸N),W,fun h=>o (h▸N)⟩,⟨fun h=>q (h.symm▸r),e0.symm⟩,fun h=>o (h▸r)⟩);exact eN hE e2 F I.symm K C.symm A J.symm
def W7:List (List Nat):=
 [[1,2,3],[0,4,5],[0,6,7],[0,8,9],[1,10,11],[1,12,13],[2,14,15],[2,16,17],[3,18,19],[3,20,21],[4,22,23],[4,24,25],[5,26,27],[5,28,29],[6,22,26],[6,28,30],[7,23,31],[7,24,29],[8,23,27],[8,24,30],[9,25,28],[9,26,31],[10,14,32],[10,16,18],[11,17,19],[11,20,33],[12,14,21],[12,18,33],[13,15,20],[13,17,32],[15,19,34],[16,21,34],[22,29,35],[25,27,35],[30,31,35],[32,33,34]]
def cX (i j:Fin 36):Bool:=(W7.getD i.val []).contains j.val
def dQ (a b x:Fin 36):Bool :=
 (W7.getD a.val []).any (fun e=>e !=b.val&&(W7.getD e []).any (fun m=>m !=a.val&&(W7.getD m []).any (fun o=>o !=e&&o==x.val)))
lemma gW:∀i j:Fin 36,cX i j=cX j i:=by decide
lemma gX:∀i:Fin 36,
 ((Finset.univ:Finset (Fin 36)).filter (fun j=>cX i j=true)).card=3:=by decide
lemma fM :
  ((Finset.univ:Finset (Fin 36 × Fin 36)).filter (fun p=>dQ 4 10 p.1&&dQ 10 4 p.2&&cX p.1 p.2)).card=11:=by
 decide +kernel
lemma dY:∀i:Fin 36,∀x∈W7.getD i.val [],x<36:=by decide
lemma fN:∀i j:Fin 36,i.val<j.val->cX i j=true->(i.val=0/\1<=j.val/\j.val<4)\/(1<=i.val/\i.val<4/\4<=j.val/\j.val<10/\(j.val-4)/2=i.val-1)\/(4<=i.val/\i.val<10/\10<=j.val/\j.val<22/\(j.val-10)/2=i.val-4)\/(10<=i.val/\i.val<22/\22<=j.val/\j.val<32/\((m0.getD 17 []).getD (j.val-22) []).contains (i.val-10)=true)\/(i.val=22/\j.val=32)\/(i.val=29/\j.val=32)\/(i.val=25/\j.val=33)\/(i.val=27/\j.val=33)\/(i.val=30/\j.val=34)\/(i.val=31/\j.val=34)\/(i.val=32/\j.val=35)\/(i.val=33/\j.val=35)\/(i.val=34/\j.val=35):=by decide
lemma cQ (hE:IsEgr G 3 8 12) {v0:Fin v} (T:nF G v0)
   (r:∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2)
   (S:StubData T) {Z:Finset (Fin v)}
   (m:∀i<(g8 (c5 T)).length,S.zOf i∈Z)
   {x y:Fin v} (K:x∈g9 T∪d6 T) (hadj:G.Adj x y):
   y∈g9 T∪d6 T∪Z:=by
 rcases G7.mp K with I|o
 . by_cases e:y∈g9 T
   . exact C7 _ (C7 _ e)
   . obtain⟨u,q⟩:=eO hE T e I hadj.symm;exact C7 _ (F0 _ (a7.mpr ⟨e,u,q▸hadj⟩))
 . by_cases e:y∈g9 T
   . exact C7 _ (C7 _ e)
   . have A:y∉d6 T:=fun J=>r x o y J hadj;have C:y∈r6 T:=A0.mpr ⟨A5 _,e,A,x,o,hadj⟩;obtain⟨i,E,_,F⟩:=S.surj x o y C hadj;exact F0 _ (F▸m i E)
lemma Z1 (hconn:G.Connected) (hE:IsEgr G 3 8 12)
  {v0:Fin v} (T:nF G v0)
  (b5:∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2)
  (U:(d6 T).card=10)
  (S:StubData T) (c0:(g8 (c5 T)).length=6)
  (I:∀i<6,∀j<6,i≠j->S.wOf i≠S.wOf j)
  {q r A:Fin v} (i2:q∈r6 T) (i3:r∈r6 T) (j0:A∈r6 T)
  (c1:q≠r) (c2:q≠A) (d0:r≠A)
  {a0 b0 a1 b1 a2 b2:Nat}
  (s2:a0<6) (s3:b0<6) (j1:a0≠b0) (j2:S.zOf a0=q) (j3:S.zOf b0=q)
  (t0:a1<6) (u0:b1<6) (k0:a1≠b1) (k1:S.zOf a1=r) (k2:S.zOf b1=r)
  (u1:a2<6) (u2:b2<6) (k3:a2≠b2) (m1:S.zOf a2=A) (m2:S.zOf b2=A)
  (P:∀i<6,S.zOf i∈({q,r,A}: Finset (Fin v))):
  let V35:Finset (Fin v):=g9 T∪d6 T∪{q,r,A}
  ∃u:Fin v,u∉V35/\V35ᶜ={u}/\G.Adj q u/\G.Adj r u/\G.Adj A u:=by
 intro V35
 have N:Disjoint (g9 T) (d6 T):=
  K2.mpr (fun x s0 s1=>(a7.mp s1).1 s0)
 have Q:Disjoint (g9 T∪d6 T) ({q,r,A}: Finset (Fin v)):=by
  rw[Q8];intro z V q0;simp only[B4,A8] at V
  rcases G7.mp q0 with hD|hB <;> rcases V with rfl|rfl|rfl
  . exact (A0.mp i2).2.1 hD
  . exact (A0.mp i3).2.1 hD
  . exact (A0.mp j0).2.1 hD
  . exact (A0.mp i2).2.2.1 hB
  . exact (A0.mp i3).2.2.1 hB
  . exact (A0.mp j0).2.2.1 hB
 have K:V35.card=35 :=(by have n2:({q,r,A}: Finset (Fin v)).card=3 :=(by rw[D0,C5 d0];simp[c1,c2]);rw[E1 Q,E1 N,bO T,U,n2]);have J:V35.Nonempty:=⟨v0,C7 _ (C7 _ T.kD)⟩;have E:V35ᶜ.Nonempty :=(by by_contra X;rw[Finset.not_nonempty_iff_eq_empty,Finset.compl_eq_empty_iff] at X;have u3:v=35 :=(by have:=A7 Finset.card X;rw[K,M4,L4] at this;omega);have h4:=aR hE;omega)
 have d1:3<=(c8 G V35).card :=
  cB hconn hE (B7 ⟨rfl,by omega⟩) J E
 have C:∀x y:Fin v,x∈V35->y∉V35->G.Adj x y->x∈({q,r,A}: Finset (Fin v)):=by
  intro x y hx Y hadj;rcases G7.mp hx with i1|Z
  . exact (Y (cQ hE T b5 S (fun i hi=>P i (c0▸hi)) i1 hadj)).elim
  . exact Z
 have m:∀z:Fin v,z∈({q,r,A}: Finset (Fin v))->((G.neighborFinset z).filter (·∉V35)).card<=1:=by
  intro z V
  have e1:∃w1 w2:Fin v,w1≠w2/\w1∈V35/\w2∈V35/\G.Adj z w1/\G.Adj z w2:=by
   simp only[B4,A8] at V;rcases V with rfl|rfl|rfl
   . exact⟨S.wOf a0,S.wOf b0,I a0 s2 b0 s3 j1,
      C7 _ (F0 _ (S.w_mem_B4 a0 (by omega))),
      C7 _ (F0 _ (S.w_mem_B4 b0 (by omega))),
      (j2▸S.adj_wz a0 (by omega)).symm,(j3▸S.adj_wz b0 (by omega)).symm⟩
   . exact⟨S.wOf a1,S.wOf b1,I a1 t0 b1 u0 k0,
      C7 _ (F0 _ (S.w_mem_B4 a1 (by omega))),
      C7 _ (F0 _ (S.w_mem_B4 b1 (by omega))),
      (k1▸S.adj_wz a1 (by omega)).symm,(k2▸S.adj_wz b1 (by omega)).symm⟩
   . exact⟨S.wOf a2,S.wOf b2,I a2 u1 b2 u2 k3,
      C7 _ (F0 _ (S.w_mem_B4 a2 (by omega))),
      C7 _ (F0 _ (S.w_mem_B4 b2 (by omega))),
      (m1▸S.adj_wz a2 (by omega)).symm,(m2▸S.adj_wz b2 (by omega)).symm⟩
  obtain⟨w1,w2,h7,v3,w0,q7,r1⟩:=e1
  have e2:({w1,w2}: Finset (Fin v))⊆(G.neighborFinset z).filter (·∈V35):=by
   intro w hw;simp only[B4,A8] at hw
   rcases hw with rfl|rfl <;>
     exact A0.mpr ⟨by rw[D4];exact ‹_›,‹_›⟩
  have u4:2<=((G.neighborFinset z).filter (·∈V35)).card :=
   (C5 h7)▸C8 e2
  have v1:((G.neighborFinset z).filter (·∈V35)).card+((G.neighborFinset z).filter (·∉V35)).card=3:=by
   have p0:(G.neighborFinset z).filter (·∈V35)∪(G.neighborFinset z).filter (·∉V35) =
      G.neighborFinset z:=by
     ext x;simp only[G7,A0]
     by_cases hx:x∈V35 <;> simp[hx]
   have p1:Disjoint ((G.neighborFinset z).filter (·∈V35)) ((G.neighborFinset z).filter (·∉V35)):=(by rw[K2];intro x h1 h2;exact (A0.mp h2).2 (A0.mp h1).2);rw[<-E1 p1,p0,G.card_neighborFinset_eq_degree,hE.1 z]
  omega
 have F:c8 G V35⊆({q,r,A}: Finset (Fin v)).biUnion
   (fun z=>((G.neighborFinset z).filter (·∉V35)).image (fun y=>s(z,y))):=by
  intro e he;obtain⟨hadj,x,r2,y,i0,rfl⟩:=d5.mp he;rw[U4];exact⟨x,C x y r2 i0 hadj,A4.mpr ⟨y,A0.mpr ⟨by rw[D4];exact hadj,i0⟩,rfl⟩⟩
 have e0:(c8 G V35).card<=3:=by
  calc (c8 G V35).card
     ≤ (({q,r,A}: Finset (Fin v)).biUnion (fun z=>((G.neighborFinset z).filter (·∉V35)).image (fun y=>s(z,y)))).card :=
      C8 F
   _ <= ∑ z∈({q,r,A}: Finset (Fin v)),(((G.neighborFinset z).filter (·∉V35)).image (fun y=>s(z,y))).card :=
      S6
   _ <= ∑ z∈({q,r,A}: Finset (Fin v)),((G.neighborFinset z).filter (·∉V35)).card :=
      N8 (fun _ _=>T6)
   _ <= ∑ _z∈({q,r,A}: Finset (Fin v)),1 :=
      N8 (fun z V=>m z V)
   _=3:=by
      rw[M3,smul_eq_mul,mul_one,D0,C5 d0];simp[c1,c2]
 have O:(c8 G V35).card=3:=by omega
 have W:∀x1 x2 y1 y2:Fin v,x1∈V35->x2∈V35->y1∉V35->y2∉V35->s(x1,y1)∈c8 G V35->s(x2,y2)∈c8 G V35->s(x1,y1)≠s(x2,y2)->x1≠x2:=by
  intro x1 x2 y1 y2 q1 w3 h6 q2 q3 q4 q5 q6;subst q6;have h1:=(d5.mp q3).1;have h2:=(d5.mp q4).1;have Z:=C x1 y1 q1 h6 h1;have e3:y1≠y2:=fun h=>q5 (by rw[h])
  have a3:({y1,y2}: Finset (Fin v))⊆(G.neighborFinset x1).filter (·∉V35):=by
   intro y Y;simp only[B4,A8] at Y;rcases Y with rfl|rfl
   . exact A0.mpr ⟨by rw[D4];exact h1,h6⟩
   . exact A0.mpr ⟨by rw[D4];exact h2,q2⟩
  have:=(C5 e3)▸C8 a3;have:=m x1 Z;omega
 obtain⟨u,b4,L,m3⟩ :=
  aH hconn hE (B7 ⟨rfl,by omega⟩) J E O W
 have o:∀z∈({q,r,A}: Finset (Fin v)),G.Adj z u:=by
  intro z V
  have f1:0<((G.neighborFinset z).filter (·∉V35)).card:=by
   by_contra h0;have f2:((G.neighborFinset z).filter (·∉V35)).card=0 :=(by omega)
   have v2:(c8 G V35).card<=2:=by
     have R : ∑ w∈({q,r,A}: Finset (Fin v)),((G.neighborFinset w).filter (·∉V35)).card<=2:=by
      have h5:(({q,r,A}: Finset (Fin v)).erase z).card=2 :=(by rw[G8 V,D0,C5 d0];simp[c1,c2]);rw[<-T7 _ _ V,f2,zero_add]
      calc ∑ w∈({q,r,A}: Finset (Fin v)).erase z,((G.neighborFinset w).filter (·∉V35)).card
        ≤ ∑ _w∈({q,r,A}: Finset (Fin v)).erase z,1 :=
         N8 (fun w hw=>m w (Finset.mem_of_mem_erase hw))
       _=2:=by rw[M3,smul_eq_mul,mul_one,h5]
     calc (c8 G V35).card
       ≤ ∑ w∈({q,r,A}: Finset (Fin v)),(((G.neighborFinset w).filter (·∉V35)).image (fun y=>s(w,y))).card :=
        (C8 F).trans S6
      _ <= ∑ w∈({q,r,A}: Finset (Fin v)),((G.neighborFinset w).filter (·∉V35)).card :=
        N8 (fun _ _=>T6)
      _<=2:=R
   omega
  obtain⟨y,Y⟩:=J8.mp f1;rw[A0,D4] at Y;have p2:y=u :=(by have hm:y∈V35ᶜ:=L5.mpr Y.2;rw[L,A8] at hm;exact hm);exact p2▸Y.1
 exact⟨u,b4,L,o q (by simp),o r (by simp),o A (by simp)⟩
lemma dV (hconn:G.Connected) (hE:IsEgr G 3 8 12)
  {v0:Fin v} (T:nF G v0) (hn3:(j6 T).card=4)
  (c1:c5 T∈m0):False:=by
 have s3:∀w∈d6 T,2<=(a8 T w).card :=
  Z5 (t:=6) hE T (by omega)
 have f1:∀w1∈d6 T,∀w2∈d6 T,¬G.Adj w1 w2 :=
  fun w1 hw1 w2 hw2=>Z4 hE T s3 hw1 hw2
 have e1:d6 T=d2 T:=by
  ext w;simp only[d2,A0]
  exact⟨fun hw=>⟨hw,s3 w hw⟩,fun h=>h.1⟩
 have y2:(c5 T).length=10 :=(by have f2:m0.all (fun H=>H.length==10)=true :=(by decide);exact E3.mp (E0.mp f2 _ c1));have a2:(d6 T).card=10 :=(by rw[e1,<- Finset.length_toList,<- J7 (d4 T),<- (k5 T).length_eq,y2]);have hdeg1:∀u<12,1<=m5 (c5 T) u :=(by have f2:m0.all (fun H=>(List.range 12).all (fun u=>decide (1<=m5 H u)))=true :=(by decide);intro u hu;exact I1 (E0.mp (E0.mp f2 _ c1) u (E7.mpr hu)));have t0:(g8 (c5 T)).length=6 :=(by have f2:m0.all (fun H=>(g8 H).length==6)=true :=(by decide);exact E3.mp (E0.mp f2 _ c1));have a3:∀i (hi:i<6),((g8 (c5 T))[i]'(by omega)).1=i :=(by have f2:m0.all (fun H=>(List.range 6).all (fun i=>((g8 H).getD i (99,[])).1==i))=true :=(by decide);intro i hi;have h:=E3.mp (E0.mp (E0.mp f2 _ c1) i (E7.mpr hi));rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)] at h;exact h);obtain⟨S⟩:=aZ (t:=6) hE T f1 hdeg1
 have N:∀i<6,∀j<6,i≠j->S.wOf i≠S.wOf j:=fun i hi j hj A hweq=>by
  have:=(S.id_eq_iff i (by omega) j (by omega)).mpr hweq;rw[a3 i hi,a3 j hj] at this;exact A this
 set P:=p9 S.zOf (List.range (g8 (c5 T)).length);have hP:=Y9 (t:=6) hE T f1 S
 have q2:cI (c5 T) P=true :=
  E0.mp (E0.mp gJ (c5 T) c1) P hP.1
 unfold cI at q2;simp only[G2,C6,E3] at q2
 have h7:P=[[0,3,5],[1,2,4]]->False:=by
  intro j1;obtain⟨z0,I,R,Q⟩:=hP.2.1 [0,3,5] (by change [0,3,5]∈P;rw[j1];simp);obtain⟨z1,J,O,_⟩:=hP.2.1 [1,2,4] (by change [1,2,4]∈P;rw[j1];simp)
  have b4:z0≠z1:=fun h=>by
   have hm:1∈([0,3,5]:List Nat):=Q 1 (by omega) ((O 1 (by simp)).trans h.symm);simp at hm
  let V34:Finset (Fin v):=g9 T∪d6 T∪{z0,z1}
  have c2:Disjoint (g9 T) (d6 T):=
   K2.mpr (fun x m2 m3=>(a7.mp m3).1 m2)
  have h0:Disjoint (g9 T∪d6 T) ({z0,z1}: Finset (Fin v)):=by
   rw[Q8];intro z hz s0;simp only[B4,A8] at hz
   rcases G7.mp s0 with hD|hB <;> rcases hz with rfl|rfl
   . exact (A0.mp I).2.1 hD
   . exact (A0.mp J).2.1 hD
   . exact (A0.mp I).2.2.1 hB
   . exact (A0.mp J).2.2.1 hB
  have q3:V34.card=34 :=(by rw[E1 h0,E1 c2,bO T,a2,C5 b4])
  have r1:∀i<(g8 (c5 T)).length,S.zOf i∈({z0,z1}: Finset (Fin v)):=by
   intro i hi;have:i=0\/i=1\/i=2\/i=3\/i=4\/i=5 :=(by omega);rcases this with rfl|rfl|rfl|rfl|rfl|rfl
   . rw[R 0 (by simp)];simp
   . rw[O 1 (by simp)];simp
   . rw[O 2 (by simp)];simp
   . rw[R 3 (by simp)];simp
   . rw[O 4 (by simp)];simp
   . rw[R 5 (by simp)];simp
  have n2:c8 G V34 = ∅ := by
   rw[Q2];intro e he;obtain⟨hadj,x,hxV,y,hyV,rfl⟩:=d5.mp he;rcases G7.mp hxV with hxDB|q1
   . exact hyV (cQ hE T f1 S r1 hxDB hadj)
   . simp only[B4,A8] at q1;rcases q1 with rfl|rfl
     . have p0:({S.wOf 0,S.wOf 3,S.wOf 5}: Finset (Fin v))⊆G.neighborFinset x:=by
        intro w hw;simp only[B4,A8] at hw;rw[D4];rcases hw with rfl|rfl|rfl
        . exact (R 0 (by simp)▸S.adj_wz 0 (by omega)).symm
        . exact (R 3 (by simp)▸S.adj_wz 3 (by omega)).symm
        . exact (R 5 (by simp)▸S.adj_wz 5 (by omega)).symm
       have hc3:({S.wOf 0,S.wOf 3,S.wOf 5}: Finset (Fin v)).card=3 :=(by rw[D0,C5 (N 3 (by omega) 5 (by omega) (by omega))];simp[N 0 (by omega) 3 (by omega) (by omega),N 0 (by omega) 5 (by omega) (by omega)]);have d0:=E5 p0 (by rw[G.card_neighborFinset_eq_degree,hE.1 x,hc3])
       have u0:y∈({S.wOf 0,S.wOf 3,S.wOf 5}: Finset (Fin v)):=
        d0▸(by rw[D4];exact hadj)
       simp only[B4,A8] at u0
       rcases u0 with rfl|rfl|rfl <;>
        exact hyV (C7 _ (F0 _ (S.w_mem_B4 _ (by omega))))
     . have p0:({S.wOf 1,S.wOf 2,S.wOf 4}: Finset (Fin v))⊆G.neighborFinset x:=by
        intro w hw;simp only[B4,A8] at hw;rw[D4];rcases hw with rfl|rfl|rfl
        . exact (O 1 (by simp)▸S.adj_wz 1 (by omega)).symm
        . exact (O 2 (by simp)▸S.adj_wz 2 (by omega)).symm
        . exact (O 4 (by simp)▸S.adj_wz 4 (by omega)).symm
       have hc3:({S.wOf 1,S.wOf 2,S.wOf 4}: Finset (Fin v)).card=3 :=(by rw[D0,C5 (N 2 (by omega) 4 (by omega) (by omega))];simp[N 1 (by omega) 2 (by omega) (by omega),N 1 (by omega) 4 (by omega) (by omega)]);have d0:=E5 p0 (by rw[G.card_neighborFinset_eq_degree,hE.1 x,hc3])
       have u0:y∈({S.wOf 1,S.wOf 2,S.wOf 4}: Finset (Fin v)):=
        d0▸(by rw[D4];exact hadj)
       simp only[B4,A8] at u0
       rcases u0 with rfl|rfl|rfl <;>
        exact hyV (C7 _ (F0 _ (S.w_mem_B4 _ (by omega))))
  have j2:V34ᶜ = ∅ := by
   by_contra hne
   have hce:=p6 hconn
     ⟨v0,C7 _ (C7 _ T.kD)⟩
     (R1.mpr hne)
   rw[n2] at hce;exact Finset.not_nonempty_empty hce
  have hv34:v=34 :=(by have hu:V34=Finset.univ :=(by rw[<-Finset.compl_eq_empty_iff];exact j2);have:=A7 Finset.card hu;rw[q3,M4,L4] at this;omega);have h4:=aR hE;omega
 rcases q2 with (((⟨hH0,hP0⟩|⟨_,hP8⟩)|⟨_,hP13⟩)|⟨hH17,y0⟩)
 .
  have y3:0∈d4 T (S.wOf 0):=(by rw[S.b3List_eq 0 (by omega)];have q0:((g8 (c5 T))[0]'(by omega)).2=((g8 (c5 T)).getD 0 (99,[])).2 :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)];rfl);rw[q0,hH0];decide);have z3:0∈d4 T (S.wOf 1):=(by rw[S.b3List_eq 1 (by omega)];have q0:((g8 (c5 T))[1]'(by omega)).2=((g8 (c5 T)).getD 1 (99,[])).2 :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)];rfl);rw[q0,hH0];decide);have hadj0:G.Adj (T.b3 0) (S.wOf 0):=a5.mp ((a9 T).mp y3).2;have hadj1:G.Adj (T.b3 0) (S.wOf 1):=a5.mp ((a9 T).mp z3).2
  have e2:∀(b0 b1:Nat),(b0=2/\b1=3\/b0=3/\b1=2)->P=[[0,b0],[1,b1],[4,5]]->False:=by
   intro b0 b1 hb j1;obtain⟨z0,I,R,Q⟩:=hP.2.1 [0,b0] (by change [0,b0]∈P;rw[j1];simp);obtain⟨z1,J,O,h6⟩:=hP.2.1 [1,b1] (by change [1,b1]∈P;rw[j1];simp);obtain⟨z2,a0,X,_⟩:=hP.2.1 [4,5] (by change [4,5]∈P;rw[j1];simp)
   have b4:z0≠z1:=fun h=>by
     have hm:1∈([0,b0]:List Nat):=Q 1 (by omega) ((O 1 (by simp)).trans h.symm)
     rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hm
   have i0:z0≠z2:=fun h=>by
     have hm:4∈([0,b0]:List Nat):=Q 4 (by omega) ((X 4 (by simp)).trans h.symm)
     rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hm
   have i3:z1≠z2:=fun h=>by
     have hm:4∈([1,b1]:List Nat):=h6 4 (by omega) ((X 4 (by simp)).trans h.symm)
     rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hm
   have j3:∀i<6,S.zOf i∈({z0,z1,z2}: Finset (Fin v)):=by
     intro i hi;have:i=0\/i=1\/i=2\/i=3\/i=4\/i=5 :=(by omega)
     rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases this with rfl|rfl|rfl|rfl|rfl|rfl
     . rw[R 0 (by simp)];simp
     . rw[O 1 (by simp)];simp
     . rw[R 2 (by simp)];simp
     . rw[O 3 (by simp)];simp
     . rw[X 4 (by simp)];simp
     . rw[X 5 (by simp)];simp
     . rw[R 0 (by simp)];simp
     . rw[O 1 (by simp)];simp
     . rw[O 2 (by simp)];simp
     . rw[R 3 (by simp)];simp
     . rw[X 4 (by simp)];simp
     . rw[X 5 (by simp)];simp
   obtain⟨u,a1,_,w3,x3,_⟩:=Z1 hconn hE T f1 a2 S t0 N
     I J a0 b4 i0 i3
     (by omega) (by rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
     (by rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega) (R 0 (by simp)) (R b0 (by simp))
     (by omega) (by rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
     (by rcases hb with⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega) (O 1 (by simp)) (O b1 (by simp))
     (by omega) (by omega) (by omega) (X 4 (by simp)) (X 5 (by simp)) j3
   have k0:=S.w_mem_B4 0 (by omega);have k3:=S.w_mem_B4 1 (by omega);have hnd:[T.b3 0,S.wOf 0,z0,u,z1,S.wOf 1].Nodup :=(by simp only[B5,A1,A6,D8,J5,F4,E9,I4];refine⟨⟨fun h=>(a7.mp k0).1 (h▸T.iV 0),fun h=>(A0.mp I).2.1 (h▸T.iV 0),fun h=>a1 (C7 _ (C7 _ (h▸T.iV 0))),fun h=>(A0.mp J).2.1 (h▸T.iV 0),fun h=>(a7.mp k3).1 (h▸T.iV 0)⟩,⟨fun h=>(A0.mp I).2.2.1 (h▸k0),fun h=>a1 (C7 _ (F0 _ (h▸k0))),fun h=>(A0.mp J).2.2.1 (h▸k0),N 0 (by omega) 1 (by omega) (by omega)⟩,⟨fun h=>a1 (F0 _ (by rw[<-h];simp)),b4,fun h=>(A0.mp I).2.2.1 (h.symm▸k3)⟩,⟨fun h=>a1 (F0 _ (by rw[h];simp)),fun h=>a1 (C7 _ (F0 _ (h.symm▸k3)))⟩,fun h=>(A0.mp J).2.2.1 (h.symm▸k3)⟩)
   exact eN hE hnd hadj0 (R 0 (by simp)▸S.adj_wz 0 (by omega))
     w3 x3.symm (O 1 (by simp)▸S.adj_wz 1 (by omega)).symm hadj1.symm
  rcases hP0 with hPa|hPb
  . exact e2 2 3 (B8 ⟨rfl,rfl⟩) hPa
  . exact e2 3 2 (B7 ⟨rfl,rfl⟩) hPb
 . exact h7 hP8
 . exact h7 hP13
 .
  obtain⟨z0,I,R,Q⟩:=hP.2.1 [0,3] (by change [0,3]∈P;rw[y0];simp);obtain⟨z1,J,O,h6⟩:=hP.2.1 [1,2] (by change [1,2]∈P;rw[y0];simp);obtain⟨z2,a0,X,_⟩:=hP.2.1 [4,5] (by change [4,5]∈P;rw[y0];simp)
  have b4:z0≠z1:=fun h=>by
   have hm:1∈([0,3]:List Nat):=Q 1 (by omega) ((O 1 (by simp)).trans h.symm);simp at hm
  have i0:z0≠z2:=fun h=>by
   have hm:4∈([0,3]:List Nat):=Q 4 (by omega) ((X 4 (by simp)).trans h.symm);simp at hm
  have i3:z1≠z2:=fun h=>by
   have hm:4∈([1,2]:List Nat):=h6 4 (by omega) ((X 4 (by simp)).trans h.symm);simp at hm
  have j3:∀i<6,S.zOf i∈({z0,z1,z2}: Finset (Fin v)):=by
   intro i hi;have:i=0\/i=1\/i=2\/i=3\/i=4\/i=5 :=(by omega);rcases this with rfl|rfl|rfl|rfl|rfl|rfl
   . rw[R 0 (by simp)];simp
   . rw[O 1 (by simp)];simp
   . rw[O 2 (by simp)];simp
   . rw[R 3 (by simp)];simp
   . rw[X 4 (by simp)];simp
   . rw[X 5 (by simp)];simp
  obtain⟨u,a1,hcompl,w3,x3,hz2u⟩:=Z1 hconn hE T f1 a2 S t0 N
   I J a0 b4 i0 i3
   (by omega) (by omega) (by omega) (R 0 (by simp)) (R 3 (by simp))
   (by omega) (by omega) (by omega) (O 1 (by simp)) (O 2 (by simp))
   (by omega) (by omega) (by omega) (X 4 (by simp)) (X 5 (by simp)) j3
  have d1:(m0.getD 17 []).length=10 :=(by decide);have u3:(m0.getD 17 []).Nodup :=(by decide);have q4:∀k:Fin 10,∃w∈d2 T,d4 T w=(m0.getD 17 []).getD k.val []:=(by intro k;set C17:=m0.getD 17 [];have hk:k.val<C17.length :=(by rw[d1];exact k.isLt);have E:C17.getD k.val []∈c5 T :=(by rw[hH17,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk];exact F3 hk);exact X7 T E);let U:Fin 10->Fin v:=fun k=>Classical.choose (q4 k);have j0:∀k:Fin 10,U k∈d2 T:=fun k=>(D2 (q4 k)).1;have u4:∀k:Fin 10,U k∈d6 T:=fun k=>(A0.mp (j0 k)).1
  have V:∀k:Fin 10,d4 T (U k)=(m0.getD 17 []).getD k.val []:=
   fun k=>(D2 (q4 k)).2
  have r2:Function.Injective U :=(by intro k1 k2 d0;have hk1:k1.val<(m0.getD 17 []).length :=(by rw[d1];exact k1.isLt);have hk2:k2.val<(m0.getD 17 []).length :=(by rw[d1];exact k2.isLt);have hbl:=(V k1).symm.trans ((A7 (d4 T) d0).trans (V k2));have hg1:(m0.getD 17 []).getD k1.val []=(m0.getD 17 [])[k1.val]'hk1 :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk1];rfl);have hg2:(m0.getD 17 []).getD k2.val []=(m0.getD 17 [])[k2.val]'hk2 :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk2];rfl);rw[hg1,hg2] at hbl;exact A9 ((List.Nodup.getElem_inj_iff u3).mp hbl))
  have r:∀(si:Nat) (hsi:si<6) (ki:Fin 10),((g8 (m0.getD 17 [])).getD si (99,[])).2=(m0.getD 17 []).getD ki.val []->S.wOf si=U ki:=by
   intro si hsi ki hlist;have h1:d4 T (S.wOf si)=(m0.getD 17 []).getD ki.val []:=(by rw[S.b3List_eq si (by omega)];have q0:((g8 (c5 T))[si]'(by omega)).2=((g8 (c5 T)).getD si (99,[])).2 :=(by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)];rfl);rw[q0,hH17];exact hlist);have hwGe2:S.wOf si∈d2 T:=e1▸S.w_mem_B4 si (by omega);exact bJ hE T hwGe2 (j0 ki) (h1.trans (V ki).symm)
  have hsw0:S.wOf 0=U 0:=r 0 (by omega) 0 (by decide);have hsw1:S.wOf 1=U 3:=r 1 (by omega) 3 (by decide);have hsw2:S.wOf 2=U 5:=r 2 (by omega) 5 (by decide);have hsw3:S.wOf 3=U 7:=r 3 (by omega) 7 (by decide);have hsw4:S.wOf 4=U 8:=r 4 (by omega) 8 (by decide);have hsw5:S.wOf 5=U 9:=r 5 (by omega) 9 (by decide)
  let C:Fin 36->Fin v:=fun i =>
   if h1:i.val<22 then T.vert ⟨i.val,h1⟩
   else if h2:i.val<32 then U ⟨i.val-22,by omega⟩
   else if i.val=32 then z0
   else if i.val=33 then z1
   else if i.val=34 then z2
   else u
  have K:Function.Injective C:=by
   have E:∀i:Fin 36,(i.val<22->C i∈g9 T)/\(¬i.val<22->i.val<32->C i∈d6 T)/\(i.val=32->C i=z0)/\(i.val=33->C i=z1)/\(i.val=34->C i=z2)/\(i.val=35->C i=u):=by
     intro i
     refine⟨fun h=>by dsimp only[C];rw[E6 h];exact A4.mpr ⟨_,A5 _,rfl⟩,
       fun h1 h2=>by dsimp only[C];rw[E2 h1,E6 h2];exact u4 _,
       fun h=>by dsimp only[C];rw[E2 (by omega),E2 (by omega),K3 h],
       fun h=>by dsimp only[C];rw[E2 (by omega),E2 (by omega),G1 (by omega),K3 h],
       fun h=>by dsimp only[C];rw[E2 (by omega),E2 (by omega),G1 (by omega),G1 (by omega),K3 h],
       fun h=>by dsimp only[C];rw[E2 (by omega),E2 (by omega),G1 (by omega),G1 (by omega),G1 (by omega)]⟩
   intro i j A
   let m1 (k:Fin 36):Nat :=
     if k.val<22 then 0 else if k.val<32 then 1 else if k.val<35 then 2 else 3
   have o:m1 i=m1 j:=by
     have hi:=E i;have hj:=E j;have s0:∀x∈g9 T,x∉d6 T:=fun x m2 m3=>(a7.mp m3).1 m2
     have hDZ:∀x∈g9 T,x∉({z0,z1,z2}: Finset (Fin v)):=by
       intro x m2 q1;simp only[B4,A8] at q1;rcases q1 with rfl|rfl|rfl
       . exact (A0.mp I).2.1 m2
       . exact (A0.mp J).2.1 m2
       . exact (A0.mp a0).2.1 m2
     have hBZ:∀x∈d6 T,x∉({z0,z1,z2}: Finset (Fin v)):=by
       intro x m3 q1;simp only[B4,A8] at q1;rcases q1 with rfl|rfl|rfl
       . exact (A0.mp I).2.2.1 m3
       . exact (A0.mp J).2.2.1 m3
       . exact (A0.mp a0).2.2.1 m3
     have h5:∀k:Fin 36,¬k.val<32->k.val<35->C k∈({z0,z1,z2}: Finset (Fin v)):=by
       intro k h1 h2;have hk:=E k;have:k.val=32\/k.val=33\/k.val=34 :=(by omega);rcases this with h|h|h
       . rw[hk.2.2.1 h];simp
       . rw[hk.2.2.2.1 h];simp
       . rw[hk.2.2.2.2.1 h];simp
     have e0:∀k:Fin 36,k.val<35->C k≠u:=by
       intro k hk d0;apply a1;rw[<-d0];by_cases h1:k.val<22
       . exact C7 _ (C7 _ ((E k).1 h1))
       by_cases h2:k.val<32
       . exact C7 _ (F0 _ ((E k).2.1 h1 h2))
       . exact F0 _ (h5 k h2 hk)
     dsimp only[m1]
     split_ifs with hi1 hj1 hj2 hj3 hi2 hj1' hj2' hj3' hi3 hj1'' hj2'' hj3'' <;> try rfl
     . exact (s0 _ (hi.1 hi1) (A▸hj.2.1 hj1 hj2)).elim
     . exact (hDZ _ (hi.1 hi1) (A▸h5 j hj2 hj3)).elim
     . exact (e0 i (by omega) (A.trans (hj.2.2.2.2.2 (by omega)))).elim
     . exact (s0 _ (hj.1 hj1') (A.symm▸hi.2.1 hi1 hi2)).elim
     . exact (hBZ _ (hi.2.1 hi1 hi2) (A▸h5 j hj2' hj3')).elim
     . exact (e0 i (by omega) (A.trans (hj.2.2.2.2.2 (by omega)))).elim
     . exact (hDZ _ (hj.1 hj1'') (A.symm▸h5 i hi2 hi3)).elim
     . exact (hBZ _ (hj.2.1 hj1'' hj2'') (A.symm▸h5 i hi2 hi3)).elim
     . exact (e0 i (by omega) (A.trans (hj.2.2.2.2.2 (by omega)))).elim
     . exact (e0 j (by omega) (A.symm.trans (hi.2.2.2.2.2 (by omega)))).elim
     . exact (e0 j (by omega) (A.symm.trans (hi.2.2.2.2.2 (by omega)))).elim
     . exact (e0 j (by omega) (A.symm.trans (hi.2.2.2.2.2 (by omega)))).elim
   by_cases hi1:i.val<22
   . have hj1:j.val<22:=by dsimp[m1] at o;split_ifs at o <;> omega
     dsimp only[C] at A;rw[E6 hi1,E6 hj1] at A;have h22:(⟨i.val,hi1⟩:Fin 22)=⟨j.val,hj1⟩:=T.vert_inj A;have hval:i.val=j.val :=(by injection h22);exact A9 hval
   by_cases hi2:i.val<32
   . have hj1:¬j.val<22:=by dsimp[m1] at o;split_ifs at o <;> omega
     have hj2:j.val<32:=by dsimp[m1] at o;split_ifs at o <;> omega
     dsimp only[C] at A;rw[E2 hi1,E6 hi2,E2 hj1,E6 hj2] at A;have:=A7 Fin.val (r2 A);dsimp at this;exact A9 (by omega)
   by_cases hi3:i.val<35
   . have hj2:¬j.val<32:=by dsimp[m1] at o;split_ifs at o <;> omega
     have hj3:j.val<35:=by dsimp[m1] at o;split_ifs at o <;> omega
     have hi_c:i.val=32\/i.val=33\/i.val=34 :=(by omega);have hj_c:j.val=32\/j.val=33\/j.val=34 :=(by omega)
     rcases hi_c with L|L|L <;> rcases hj_c with F|F|F
     . exact A9 (by omega)
     . rw[(E i).2.2.1 L,(E j).2.2.2.1 F] at A;exact (b4 A).elim
     . rw[(E i).2.2.1 L,(E j).2.2.2.2.1 F] at A;exact (i0 A).elim
     . rw[(E i).2.2.2.1 L,(E j).2.2.1 F] at A;exact (b4 A.symm).elim
     . exact A9 (by omega)
     . rw[(E i).2.2.2.1 L,(E j).2.2.2.2.1 F] at A;exact (i3 A).elim
     . rw[(E i).2.2.2.2.1 L,(E j).2.2.1 F] at A;exact (i0 A.symm).elim
     . rw[(E i).2.2.2.2.1 L,(E j).2.2.2.1 F] at A;exact (i3 A.symm).elim
     . exact A9 (by omega)
   . have hj3:¬j.val<35:=by dsimp[m1] at o;split_ifs at o <;> omega
     exact A9 (by omega)
  have hv36:v=36:=by
   have c2:Disjoint (g9 T) (d6 T):=
     K2.mpr (fun x m2 m3=>(a7.mp m3).1 m2)
   have h0:Disjoint (g9 T∪d6 T) ({z0,z1,z2}: Finset (Fin v)):=by
     rw[Q8];intro z hz s0;simp only[B4,A8] at hz
     rcases G7.mp s0 with hD|hB <;> rcases hz with rfl|rfl|rfl
     . exact (A0.mp I).2.1 hD
     . exact (A0.mp J).2.1 hD
     . exact (A0.mp a0).2.1 hD
     . exact (A0.mp I).2.2.1 hB
     . exact (A0.mp J).2.2.1 hB
     . exact (A0.mp a0).2.2.1 hB
   have q5:(g9 T∪d6 T∪{z0,z1,z2}).card=35 :=(by have hZ3:({z0,z1,z2}: Finset (Fin v)).card=3 :=(by rw[D0,C5 i3];simp[b4,i0]);rw[E1 h0,E1 c2,bO T,a2,hZ3]);have htot:=P5 (g9 T∪d6 T∪{z0,z1,z2});rw[q5,hcompl,T2,L4] at htot;omega
  have Y:Function.Surjective C :=(by have hcard:(Finset.univ.image C).card=(Finset.univ:Finset (Fin v)).card :=(by rw[F8 _ K,M4,M4,L4,L4,hv36]);have huniv:=E5 (Finset.subset_univ _) (le_of_eq hcard.symm);intro x;have hx:x∈Finset.univ.image C:=huniv.symm▸A5 x;obtain⟨i,_,hi⟩:=A4.mp hx;exact⟨i,hi⟩)
  have e3:∀i j:Fin 36,i.val<j.val->cX i j=true->G.Adj (C i) (C j):=by
   intro i j A hadj;have hcase:=fN i j A hadj
   rcases hcase with⟨hi0,hj1,hj4⟩|⟨hi1,hi4,hj4,hj10,y1⟩|⟨hi4,hi10,hj10,hj22,y1⟩ |
     ⟨hi10,hi22,hj22,hj32,hcont⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩ |
     ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩
   . have q6:C i=v0:=by
       dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[K3 hi0]
     have q7:C j=T.b1 ⟨j.val-1,by omega⟩ :=(by dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[G1 (by omega),E6 hj4]);rw[q6,q7];exact T.adj01 _
   . have q6:C i=T.b1 ⟨i.val-1,by omega⟩:=by
       dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[G1 (by omega),E6 hi4]
     have q7:C j=T.b2 ⟨j.val-4,by omega⟩ :=(by dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[G1 (by omega),E2 (by omega),E6 hj10]);rw[q6,q7];have h12:=T.adj12 ⟨j.val-4,by omega⟩;have d0:(⟨(j.val-4)/2,by omega⟩:Fin 3)=⟨i.val-1,by omega⟩:=A9 y1;rwa[d0] at h12
   . have q6:C i=T.b2 ⟨i.val-4,by omega⟩:=by
       dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[G1 (by omega),E2 (by omega),E6 hi10]
     have q7:C j=T.b3 ⟨j.val-10,by omega⟩ :=(by dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[G1 (by omega),E2 (by omega),E2 (by omega)]);rw[q6,q7];have h23:=T.adj23 ⟨j.val-10,by omega⟩;have d0:(⟨(j.val-10)/2,by omega⟩:Fin 6)=⟨i.val-4,by omega⟩:=A9 y1;rwa[d0] at h23
   . have q6:C i=T.b3 ⟨i.val-10,by omega⟩:=by
       dsimp only[C];rw[E6 (by omega)];dsimp[nF.vert];rw[G1 (by omega),E2 (by omega),E2 (by omega)]
     have q7:C j=U ⟨j.val-22,by omega⟩ :=(by dsimp only[C];rw[E2 (by omega),E6 hj32]);rw[q6,q7];have hm:i.val-10∈d4 T (U ⟨j.val-22,by omega⟩):=(by rw[V];exact D9.mp hcont);exact a5.mp ((a9 T).mp hm).2
   . have L:i=22:=A9 hi;have F:j=32:=A9 hj;subst L;subst F;change G.Adj (U 0) z0;exact hsw0▸(R 0 (by simp)▸S.adj_wz 0 (by omega))
   . have L:i=29:=A9 hi;have F:j=32:=A9 hj;subst L;subst F;change G.Adj (U 7) z0;exact hsw3▸(R 3 (by simp)▸S.adj_wz 3 (by omega))
   . have L:i=25:=A9 hi;have F:j=33:=A9 hj;subst L;subst F;change G.Adj (U 3) z1;exact hsw1▸(O 1 (by simp)▸S.adj_wz 1 (by omega))
   . have L:i=27:=A9 hi;have F:j=33:=A9 hj;subst L;subst F;change G.Adj (U 5) z1;exact hsw2▸(O 2 (by simp)▸S.adj_wz 2 (by omega))
   . have L:i=30:=A9 hi;have F:j=34:=A9 hj;subst L;subst F;change G.Adj (U 8) z2;exact hsw4▸(X 4 (by simp)▸S.adj_wz 4 (by omega))
   . have L:i=31:=A9 hi;have F:j=34:=A9 hj;subst L;subst F;change G.Adj (U 9) z2;exact hsw5▸(X 5 (by simp)▸S.adj_wz 5 (by omega))
   . have L:i=32:=A9 hi;have F:j=35:=A9 hj;subst L;subst F;exact w3
   . have L:i=33:=A9 hi;have F:j=35:=A9 hj;subst L;subst F;exact x3
   . have L:i=34:=A9 hi;have F:j=35:=A9 hj;subst L;subst F;exact hz2u
  have W:∀i j:Fin 36,cX i j=true->G.Adj (C i) (C j):=by
   intro i j hadj;by_cases hlt:i.val<j.val
   . exact e3 i j hlt hadj
   by_cases hgt:j.val< i.val
   . exact (e3 j i hgt (gW i j▸hadj)).symm
   . exfalso;have A:i=j:=A9 (by omega);subst A;have s1:∀k:Fin 36,cX k k=false :=(by decide);rw[s1] at hadj;cases hadj
  have m:∀i j:Fin 36,G.Adj (C i) (C j)↔cX i j=true:=by
   intro i
   have p0:((Finset.univ:Finset (Fin 36)).filter (fun j=>cX i j=true)).image C ⊆
       G.neighborFinset (C i):=by
     intro y hy;obtain⟨j,hj,rfl⟩:=A4.mp hy;rw[D4];exact W i j (A0.mp hj).2
   have d0:=E5 p0 (by
     rw[F8 _ K,gX i,G.card_neighborFinset_eq_degree,hE.1 (C i)])
   intro j;constructor
   . intro hadj
     have hm:C j∈((Finset.univ:Finset (Fin 36)).filter (fun j=>cX i j=true)).image C :=
       d0▸(by rw[D4];exact hadj)
     obtain⟨j',F,heq'⟩:=A4.mp hm;exact K heq'▸(A0.mp F).2
   . exact W i j
  have b5:∀a b x:Fin 36,C x∈cR G (C a) (C b)↔dQ a b x=true:=by
   intro a b x;unfold cR dQ;simp only[A0,A5,J9,F1,C6,P1,E3];constructor
   . rintro⟨u1,u2,h1,v1,h2,v2,h3,v3⟩;obtain⟨i1,rfl⟩:=Y u1;obtain⟨i2,rfl⟩:=Y u2;have ha1:i1.val∈W7.getD a.val []:=D9.mp ((m a i1).mp h1);have ha2:i2.val∈W7.getD i1.val []:=D9.mp ((m i1 i2).mp h2);have ha3:x.val∈W7.getD i2.val []:=D9.mp ((m i2 x).mp h3);exact⟨i1.val,ha1,fun h=>v1 (A7 C (A9 h)),i2.val,ha2,fun h=>v2 (A7 C (A9 h)),x.val,ha3,fun h=>v3 (A7 C (A9 h)),rfl⟩
   . rintro⟨u1,hu1,v1,u2,hu2,v2,x',hx',v3,w0⟩;have Z:u1<36:=dY a u1 hu1;have c0:u2<36:=dY ⟨u1,Z⟩ u2 hu2;have ha1:G.Adj (C a) (C ⟨u1,Z⟩):=(m a ⟨u1,Z⟩).mpr (D9.mpr hu1)
     have ha2:G.Adj (C ⟨u1,Z⟩) (C ⟨u2,c0⟩):=
       (m ⟨u1,Z⟩ ⟨u2,c0⟩).mpr (D9.mpr hu2)
     have ha3:G.Adj (C ⟨u2,c0⟩) (C x):=
       (m ⟨u2,c0⟩ x).mpr (D9.mpr (w0▸hx'))
     exact⟨C ⟨u1,Z⟩,C ⟨u2,c0⟩,ha1,fun h=>v1 (A7 Fin.val (K h)),ha2,fun h=>v2 (A7 Fin.val (K h)),ha3,fun h=>v3 (w0.symm▸A7 Fin.val (K h))⟩
  have hbd:=bG hE (W 4 10 (by decide))
  have s2:((cR G (C 4) (C 10) ×ˢ cR G (C 10) (C 4)).filter (fun p=>G.Adj p.1 p.2)).card =
     ((Finset.univ:Finset (Fin 36 × Fin 36)).filter (fun p=>dQ 4 10 p.1&&dQ 10 4 p.2&&cX p.1 p.2)).card:=by
   symm;refine K8 (fun p _=>(C p.1,C p.2)) ?_ ?_ ?_
   . intro p hp;simp only[A0,A5,J9,C6] at hp;simp only[A0,U3];exact⟨⟨(b5 4 10 p.1).mpr hp.1.1,(b5 10 4 p.2).mpr hp.1.2⟩,(m p.1 p.2).mpr hp.2⟩
   . intro p1 _ p2 _ h;simp only[Prod.mk.injEq] at h;exact I8 (K h.1) (K h.2)
   . intro q hq;obtain⟨i,hi⟩:=Y q.1;obtain⟨j,hj⟩:=Y q.2;simp only[A0,U3] at hq;refine⟨(i,j),?_,I8 hi hj⟩;simp only[A0,A5,J9,C6];exact⟨⟨(b5 4 10 i).mp (hi.symm▸hq.1.1),(b5 10 4 j).mp (hj.symm▸hq.1.2)⟩,(m i j).mp (hi.symm▸hj.symm▸hq.2)⟩
  rw[s2,fM] at hbd;omega
lemma r7 {t:ℕ} (hE:IsEgr G 3 8 (2*t))
  {e:List Nat}
  (o:∀(u:Fin v) (Tu:nF G u),(j6 Tu).card∈e)
  {v0:Fin v} (T:nF G v0):
  j5 t (j6 T).card e (c5 T):=by
 refine⟨p8 hE T,fun br m=>?_⟩;rw[(aA T ⟨br,m⟩).1];obtain⟨T'⟩:=s9 hE (by omega) (T.b1 ⟨br,m⟩);rw[<-(Y6 hE T ⟨br,m⟩ T').1];exact o (T.b1 ⟨br,m⟩) T'
lemma no_egr_8_14:∀(v:ℕ) (G:SimpleGraph (Fin v)) [DecidableRel G.Adj],¬IsEgr G 3 8 14:=by intro v G _ hE;obtain⟨A,G',_,hconn,e,_⟩:=s5 hE (by omega);obtain⟨v0⟩:=hconn.nonempty;obtain⟨T⟩:=s9 e (by omega) v0;have o:=dN (t:=7) e T;have m:=dF (t:=7) e T (by decide);have q:(j6 T).card=6 :=(by omega);have r:nI 7 6 (c5 T):=q▸p8 (t:=7) e T;exact gB (c5 T) r
lemma no_egr_8_12:∀(v:ℕ) (G:SimpleGraph (Fin v)) [DecidableRel G.Adj],¬IsEgr G 3 8 12:=by
 intro v G _ hE;obtain⟨R,G',_,hconn,e,_⟩:=s5 hE (by omega)
 have m:∀(u:Fin R) (Tu:nF G' u),(j6 Tu).card∈([4,5]:List Nat):=by
  intro u Tu;have V:=dN (t:=6) e Tu
  have P:(j6 Tu).card≠6:=fun Y =>
    gC (c5 Tu) (Y▸p8 (t:=6) e Tu)
  have:(j6 Tu).card=4\/(j6 Tu).card=5:=by omega
  rcases this with h|h <;> simp[h]
 obtain⟨v0⟩:=hconn.nonempty;obtain⟨T0⟩:=s9 e (by omega) v0
 have C:∃(u:Fin R) (Tu:nF G' u),(j6 Tu).card=4:=by
  have Q:=m v0 T0;simp only[A1,A6,D8] at Q;rcases Q with W|X
  . exact⟨v0,T0,W⟩
  . have J:j5 6 5 [4,5] (c5 T0):=
     X▸r7 (t:=6) e m T0
    obtain⟨br,r,I⟩:=gD (c5 T0) J;obtain⟨T1⟩:=s9 e (by omega) (T0.b1 ⟨br,r⟩);have K:=Y6 (t:=6) e T0 ⟨br,r⟩ T1;rw[(aA T0 ⟨br,r⟩).1] at I;exact⟨T0.b1 ⟨br,r⟩,T1,K.1.trans I⟩
 obtain⟨u,Tu,O⟩:=C
 have E:j5 6 4 [4,5] (c5 Tu):=
  O▸r7 (t:=6) e m Tu
 obtain⟨U,o⟩:=gF (c5 Tu) E;let T1:=f6 Tu U;have A:c5 T1∈m0 :=(by rw[w9];exact o);have q:(j6 T1).card=4 :=(by have L:=p8 (t:=6) e T1;have N:=p8 (t:=6) e Tu;have F:=L.cnt3;rw[w9,l5 U N |>.cnt3] at F;omega);exact dV hconn e T1 q A
lemma no_egr_8_10:∀(v:ℕ) (G:SimpleGraph (Fin v)) [DecidableRel G.Adj],¬IsEgr G 3 8 10:=by
 intro v G _ hE;obtain⟨X,G',_,hconn,e,_⟩:=s5 hE (by omega)
 have r:∀(u:Fin X) (Tu:nF G' u),(j6 Tu).card∈([2,3,4]:List Nat):=by
  intro u Tu;have c1:=dN (t:=5) e Tu;have c0:=dF (t:=5) e Tu (by decide);have:(j6 Tu).card=2\/(j6 Tu).card=3\/(j6 Tu).card=4 :=(by omega)
  rcases this with h|h|h <;> simp[h]
 have K:∀(u:Fin X) (Tu:nF G' u),(j6 Tu).card≠2:=by
  intro u Tu h2
  have L:j5 5 2 [2,3,4] (c5 Tu):=
    h2▸r7 (t:=5) e r Tu
  obtain⟨Y,m⟩:=gH (c5 Tu) L;let T1:=f6 Tu Y;have o:c5 T1∈eM :=(by rw[w9];exact m);have W:(j6 T1).card=2 :=(by have Z:=p8 (t:=5) e T1;have a0:=p8 (t:=5) e Tu;have N:=Z.cnt3;rw[w9,(l5 Y a0).cnt3] at N;omega)
  have C:∀w1∈d6 T1,∀w2∈d6 T1,¬G'.Adj w1 w2 :=
    fun w1 b4 w2 b5=>Z4 e T1 (Z5 (t:=5) e T1 (by omega)) b4 b5
  have J:∀x<12,1<=m5 (c5 T1) x :=(by have O:eM.all (fun H=>(List.range 12).all (fun x=>decide (1<=m5 H x)))=true :=(by decide);intro x hx;exact I1 (E0.mp (E0.mp O _ o) x (E7.mpr hx)));obtain⟨S⟩:=aZ (t:=5) e T1 C J;have F:=(Y9 (t:=5) e T1 C S).1;have I:(fA 5 (c5 T1)).isEmpty=true:=E0.mp gI _ o;cases hL:fA 5 (c5 T1)
  . rw[hL] at F;cases F
  . rw[hL] at I;simp at I
 have q:∀(u:Fin X) (Tu:nF G' u),(j6 Tu).card∈([3,4]:List Nat):=by
  intro u Tu;have P:=r u Tu;have hn:=K u Tu;simp only[A1,A6,D8] at P ⊢;rcases P with h|h|h
  . exact (hn h).elim
  . exact B8 h
  . exact B7 h
 obtain⟨v0⟩:=hconn.nonempty;obtain⟨T0⟩:=s9 e (by omega) v0
 have Q:∃(u:Fin X) (Tu:nF G' u),(j6 Tu).card=3:=by
  have P:=q v0 T0;simp only[A1,A6,D8] at P;rcases P with h3|h4
  . exact⟨v0,T0,h3⟩
  . have R:j5 5 4 [3,4] (c5 T0):=
     h4▸r7 (t:=5) e q T0
    obtain⟨br,E,V⟩:=gE (c5 T0) R;obtain⟨T1⟩:=s9 e (by omega) (T0.b1 ⟨br,E⟩);have a1:=Y6 (t:=5) e T0 ⟨br,E⟩ T1;rw[(aA T0 ⟨br,E⟩).1] at V;exact⟨T0.b1 ⟨br,E⟩,T1,a1.1.trans V⟩
 obtain⟨u,Tu,a3⟩:=Q
 have U:j5 5 3 [3,4] (c5 Tu):=
  a3▸r7 (t:=5) e q Tu
 obtain⟨Y,m⟩:=gG (c5 Tu) U;let T1:=f6 Tu Y;have o:c5 T1∈cU :=(by rw[w9];exact m);have A:=E0.mp dM (c5 T1) o;simp only[G2,E3,F1,B6] at A;rcases A with b0|⟨x,hx,c2⟩
 . exact hA e T1 b0
 . have a2:=(aB (t:=5) e T1 ⟨x,E7.mp hx⟩).1;dsimp only at a2;omega
end
end N6
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_08271.main := by
 intro g l h v G _;simp only[B4,A8,Prod.mk.injEq] at h;rcases h with⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 . exact N2.no_egr_7_6 v G
 . exact N6.no_egr_8_10 v G
 . exact N6.no_egr_8_12 v G
 . exact N6.no_egr_8_14 v G
