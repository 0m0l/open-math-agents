import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1
/-! Eliminates all trees on <=14 vertices (5,447 trees on 1..14 plus empty) via fractional tournaments, caterpillars, paths, sandwich bounds, and 167 rigid base tree certs; splits |V|>=15 cherry-free trees into subcubic (H1) vs max-deg>=4 (H2). -/
namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1
open Finset Real SimpleGraph LimitObjects MeasureTheory
open scoped Classical BigOperators Matrix
private structure FracTourn (m:ℕ) [NeZero m] where
 A:Fin m->Fin m->ℝ
 nonneg:∀ i j,0<=A i j
 tour:∀ i j,A i j+A j i=1
namespace FracTourn
variable {m:ℕ} [NeZero m] (T:FracTourn m)
lemma le_one (i j:Fin m):T.A i j<=1:=by linarith [T.nonneg j i,T.tour i j]
lemma diag (i:Fin m):T.A i i=1/2:=by linarith [T.tour i i]
private def outDeg (i:Fin m):ℝ:=∑ j:Fin m,T.A i j
private def inDeg (i:Fin m):ℝ:=∑ j:Fin m,T.A j i
lemma outDeg_add_inDeg (i:Fin m):T.outDeg i+T.inDeg i=(m:ℝ):=by simp only[outDeg,inDeg,<-sum_add_distrib,T.tour,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
lemma outDeg_mul_inDeg_le (i:Fin m):T.outDeg i*T.inDeg i<=(m:ℝ) ^ 2/4:=by have h:=T.outDeg_add_inDeg i;nlinarith [sq_nonneg (T.outDeg i-T.inDeg i)]
lemma sum_A_eq:∑ p:Fin m × Fin m,T.A p.1 p.2=(m:ℝ) ^ 2/2:=by
 have h1:∑ p:Fin m × Fin m,T.A p.1 p.2=∑ p:Fin m × Fin m,T.A p.2 p.1:=by refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _=>rfl)
 have h2:∑ p:Fin m × Fin m,(T.A p.1 p.2+T.A p.2 p.1)=(m:ℝ) ^ 2:=by simp only[T.tour,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul,sq]
 rw[sum_add_distrib] at h2;linarith
end FracTourn
section FracHom
variable {V U:Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
omit [DecidableEq V] in
@[simp] lemma mem_digraphEdgeFinset {D:Digraph V} [DecidableRel D.Adj] {p:V × V} :p ∈ digraphEdgeFinset D↔D.Adj p.1 p.2:=by simp[digraphEdgeFinset]
omit [DecidableEq V] in
lemma ft {D:Digraph V} (d₁ d₂:DecidableRel D.Adj) :
 @digraphEdgeFinset V _ D d₁=@digraphEdgeFinset V _ D d₂:=by
 ext p;simp[digraphEdgeFinset]
private noncomputable def ag (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m) (f:V->Fin m):ℝ:=
 ∏ p ∈ digraphEdgeFinset D,T.A (f p.1) (f p.2)
omit [DecidableEq V] in
lemma b7 (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m) (f:V->Fin m) :0<=ag D T f:=
 prod_nonneg fun _ _=>T.nonneg _ _
private noncomputable def ae (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m):ℝ:=
 ∑ f:V->Fin m,ag D T f
private noncomputable def jm (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m):ℝ:=
 ae D T/(m:ℝ) ^ Fintype.card V
private def ak (D:Digraph V):Prop:=
 ∀ (m:ℕ) [NeZero m] (T:FracTourn m),jm D T<=(1/2:ℝ) ^ (digraphEdgeFinset D).card
lemma aq (D:Digraph V) :ak D↔∀ (m:ℕ) [NeZero m] (T:FracTourn m),ae D T<=(1/2:ℝ) ^ (digraphEdgeFinset D).card*(m:ℝ) ^ Fintype.card V:=by
 constructor
 . intro h m hm T
   have nl:(0:ℝ) < (m:ℝ) ^ Fintype.card V:=by have:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);positivity
   have:=h m T;unfold jm at this
   rwa [div_le_iff₀ nl] at this
 . intro h m hm T
   have nl:(0:ℝ) < (m:ℝ) ^ Fintype.card V:=by have:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);positivity
   unfold jm;rw[div_le_iff₀ nl];exact h m T
lemma b8 (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m) :0<=ae D T:=
 sum_nonneg fun f _=>b7 D T f
lemma mf (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m) :0<=jm D T:=
 div_nonneg (b8 D T) (by positivity)
lemma a7 {D₁:Digraph V} {D₂:Digraph U}
 (e:V ≃ U) (h:∀ a b,D₁.Adj a b↔D₂.Adj (e a) (e b))
 {m:ℕ} [NeZero m] (T:FracTourn m) :ae D₁ T=ae D₂ T:=by
 unfold ae ag;refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin m))) _ _ fun f=> ?_
 refine prod_nbij (fun p=>(e p.1,e p.2)) ?_ ?_ ?_ ?_
 . intro p hp
   simp only[digraphEdgeFinset,mem_filter,mem_univ,true_and] at hp ⊢;exact (h p.1 p.2).mp hp
 . intro a _ b _ hab
   exact Prod.ext (e.injective (congrArg Prod.fst hab)) (e.injective (congrArg Prod.snd hab))
 . intro q hq
   refine ⟨(e.symm q.1,e.symm q.2),?_,by simp⟩
   simp only[digraphEdgeFinset,coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hq ⊢;rw[h];simpa using hq
 . intro p _
   simp[Equiv.arrowCongr_apply]
omit [DecidableEq V] [DecidableEq U] in
lemma jl {D₁:Digraph V} {D₂:Digraph U}
 (e:V ≃ U) (h:∀ a b,D₁.Adj a b↔D₂.Adj (e a) (e b)) :(digraphEdgeFinset D₁).card=(digraphEdgeFinset D₂).card:=by
 refine card_bij (fun p _=>(e p.1,e p.2)) ?_ ?_ ?_
 . intro p hp
   simp only[digraphEdgeFinset,mem_filter,mem_univ,true_and] at hp ⊢;exact (h p.1 p.2).mp hp
 . intro a _ b _ hab
   exact Prod.ext (e.injective (congrArg Prod.fst hab)) (e.injective (congrArg Prod.snd hab))
 . intro q hq
   refine ⟨(e.symm q.1,e.symm q.2),?_,by simp⟩
   simp only[digraphEdgeFinset,mem_filter,mem_univ,true_and] at hq ⊢;rw[h];simpa using hq
lemma bf {D₁:Digraph V} {D₂:Digraph U}
 (e:V ≃ U) (h:∀ a b,D₁.Adj a b↔D₂.Adj (e a) (e b)) :ak D₁->ak D₂:=by
 intro h1 m hm T;unfold jm;rw[<-a7 e h T,<-Fintype.card_congr e,<-jl e h];exact h1 m T
private def dt (D:Digraph V):Digraph V:=⟨fun u v=>D.Adj v u⟩
omit [DecidableEq V] in
lemma lg (D:Digraph V) :(digraphEdgeFinset (dt D)).card=(digraphEdgeFinset D).card:=by
 refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
 . intro p hp
   exact mem_digraphEdgeFinset.mpr (show D.Adj p.2 p.1 from mem_digraphEdgeFinset.mp hp)
 . intro a _ b _ h;exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
 . intro q hq
   exact ⟨(q.2,q.1),mem_digraphEdgeFinset.mpr (show (dt D).Adj q.2 q.1 from mem_digraphEdgeFinset.mp hq),by simp⟩
private def FracTourn.transpose {m:ℕ} [NeZero m] (T:FracTourn m):FracTourn m where
 A i j:=T.A j i
 nonneg i j:=T.nonneg j i
 tour i j:=T.tour j i
lemma lx (D:Digraph V) {m:ℕ} [NeZero m] (T:FracTourn m) :ae (dt D) T=ae D T.transpose:=by
 unfold ae ag;refine sum_congr rfl fun f _=> ?_
 refine prod_nbij (fun p=>(p.2,p.1)) ?_ ?_ ?_ ?_
 . intro p hp
   exact mem_digraphEdgeFinset.mpr (show D.Adj p.2 p.1 from mem_digraphEdgeFinset.mp hp)
 . intro a _ b _ h;exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
 . intro q hq
   exact ⟨(q.2,q.1),mem_coe.mpr (mem_digraphEdgeFinset.mpr (show (dt D).Adj q.2 q.1 from mem_digraphEdgeFinset.mp (mem_coe.mp hq))),by simp⟩
 . intro p _;rfl
lemma e4 {D:Digraph V} (h:ak D):ak (dt D):=by intro m hm T;unfold jm;rw[lx,lg];exact h m T.transpose
private def b4 (D₁:Digraph V) (D₂:Digraph U):Digraph (V ⊕ U) where
 Adj
  | .inl a,.inl b=>D₁.Adj a b
  | .inr a,.inr b=>D₂.Adj a b
  | _,_=>False
lemma ej (D₁:Digraph V) (D₂:Digraph U) :digraphEdgeFinset (b4 D₁ D₂) =(digraphEdgeFinset D₁).map ⟨fun p=>(.inl p.1,.inl p.2),fun _ _ h=>Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩ ∪
 (digraphEdgeFinset D₂).map ⟨fun p=>(.inr p.1,.inr p.2),fun _ _ h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩:=by
 ext ⟨a,b⟩;rw[mem_digraphEdgeFinset,mem_union,mem_map,mem_map];cases a <;> cases b <;> constructor
 . intro h;left;exact ⟨(_,_),mem_digraphEdgeFinset.mpr h,rfl⟩
 . rintro (⟨⟨x,y⟩,h,he⟩|⟨⟨x,y⟩,_,he⟩)
   . cases he;exact (mem_digraphEdgeFinset (D:=D₁)).mp h
   . cases he
 . intro h;cases h
 . rintro (⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩) <;> cases he
 . intro h;cases h
 . rintro (⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩) <;> cases he
 . intro h;right;exact ⟨(_,_),mem_digraphEdgeFinset.mpr h,rfl⟩
 . rintro (⟨⟨x,y⟩,_,he⟩|⟨⟨x,y⟩,h,he⟩)
   . cases he
   . cases he;exact (mem_digraphEdgeFinset (D:=D₂)).mp h
lemma ld (D₁:Digraph V) (D₂:Digraph U) :(digraphEdgeFinset (b4 D₁ D₂)).card =(digraphEdgeFinset D₁).card+(digraphEdgeFinset D₂).card:=by
 rw[ej,card_union_of_disjoint]
 . simp
 . rw[Finset.disjoint_left]
   intro p h1 h2;simp only[mem_map] at h1 h2;obtain ⟨_,_,rfl⟩:=h1;obtain ⟨_,_,h⟩:=h2;cases h
lemma e5 (D₁:Digraph V) (D₂:Digraph U) {m:ℕ} [NeZero m] (T:FracTourn m) :ae (b4 D₁ D₂) T=ae D₁ T*ae D₂ T:=by
 unfold ae;rw[Finset.sum_mul_sum,<-Fintype.sum_prod_type'];refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V U (Fin m)) _ _ fun f=> ?_
 unfold ag;rw[ej,prod_union]
 . simp only[prod_map,Equiv.sumArrowEquivProdArrow]
   rfl
 . rw[Finset.disjoint_left]
   intro p h1 h2;simp only[mem_map] at h1 h2;obtain ⟨_,_,rfl⟩:=h1;obtain ⟨_,_,h⟩:=h2;cases h
private def df (D:Digraph V) (u v:V):Digraph V where
 Adj a b:=D.Adj a b\/(a=u/\b=v)
lemma e8 (D:Digraph V) {u v:V} :digraphEdgeFinset (df D u v)=insert (u,v) (digraphEdgeFinset D):=by ext ⟨a,b⟩;rw[mem_digraphEdgeFinset,mem_insert,mem_digraphEdgeFinset];simp only[df,Prod.mk.injEq];exact or_comm
lemma jk (D:Digraph V) {u v:V}
 (h1:¬ D.Adj u v) (h2:¬ D.Adj v u)
 {m:ℕ} [NeZero m] (T:FracTourn m) (f:V->Fin m) :ag (df D u v) T f+ag (df D v u) T f=ag D T f:=by
 unfold ag;rw[e8 D,e8 D,prod_insert (by simp[h1]),prod_insert (by simp[h2]),<-add_mul,T.tour (f u) (f v),one_mul]
lemma dq (D:Digraph V) {u v:V}
 (h1:¬ D.Adj u v) (h2:¬ D.Adj v u)
 {m:ℕ} [NeZero m] (T:FracTourn m) :ae (df D u v) T+ae (df D v u) T=ae D T:=by
 unfold ae;rw[<-sum_add_distrib];exact sum_congr rfl fun f _=>jk D h1 h2 T f
lemma f7:ak (⟨fun _ _=>False⟩:Digraph V):=by
 rw[aq];intro m hm T;have he:∀ (d:DecidableRel (⟨fun _ _=>False⟩:Digraph V).Adj),
  @digraphEdgeFinset V _ ⟨fun _ _=>False⟩ d=∅:=fun _=>by
  ext p;rw[mem_digraphEdgeFinset];simp
 unfold ae ag;simp only[he,Finset.prod_empty,Finset.card_empty,pow_zero,one_mul,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow];exact le_rfl
private def b9:Digraph (Fin 2):=⟨fun a b=>a=0/\b=1⟩
lemma jc:(digraphEdgeFinset b9).card=1:=by
 have:digraphEdgeFinset b9={(0,1)}:=by ext ⟨a,b⟩;rw[mem_digraphEdgeFinset];fin_cases a <;> fin_cases b <;> simp[b9]
 simp[this]
lemma dp {m:ℕ} [NeZero m] (T:FracTourn m) :ae b9 T=(m:ℝ) ^ 2/2:=by
 unfold ae ag;have he:digraphEdgeFinset b9={(0,1)}:=by ext ⟨a,b⟩;rw[mem_digraphEdgeFinset];fin_cases a <;> fin_cases b <;> simp[b9]
 simp only[he,prod_singleton];rw[<-T.sum_A_eq];let e2:(Fin 2->Fin m) ≃ Fin m × Fin m:=
  { toFun:=fun f=>(f 0,f 1)
    invFun:=fun p i=>if i=0 then p.1 else p.2
    left_inv:=fun f=>by funext i;fin_cases i <;> rfl
    right_inv:=fun ⟨_,_⟩=>rfl }
 exact Fintype.sum_equiv e2 _ _ (fun _=>rfl)
lemma jh:ak b9:=by
 rw[aq];intro m hm T;rw[dp,jc];simp only[Fintype.card_fin,pow_one]
 ring_nf;exact le_rfl
omit [DecidableEq V] in
lemma em {D:Digraph V} {G:SimpleGraph V}
 (hor:D.IsOrientation G) :(digraphEdgeFinset D).card=G.edgeFinset.card:=by
 refine card_bij (fun p _=>s(p.1,p.2)) ?_ ?_ ?_
 . intro p hp
   simp only[digraphEdgeFinset,mem_filter,mem_univ,true_and] at hp;exact G.mem_edgeFinset.mpr (hor.1 p.1 p.2 hp)
 . intro a ha b hb hab
   simp only[digraphEdgeFinset,mem_filter,mem_univ,true_and] at ha hb;rw[Sym2.eq_iff] at hab;rcases hab with ⟨h1,h2⟩|⟨h1,h2⟩
   . exact Prod.ext h1 h2
   . rw[h1,h2] at ha
     have hne:=hor.2 b.2 b.1 (hor.1 b.2 b.1 ha);exact ((hne.mp ha) hb).elim
 . intro e he
   induction e using Sym2.ind with
   | _ u v=>
    have huv:G.Adj u v:=G.mem_edgeFinset.mp he;by_cases h:D.Adj u v
    . exact ⟨(u,v),by simp[digraphEdgeFinset,h],rfl⟩
    . have hvu:D.Adj v u:=by
       have:=hor.2 v u huv.symm
       by_contra hn;exact h ((hor.2 u v huv).mpr hn)
      exact ⟨(v,u),by simp[digraphEdgeFinset,hvu],Sym2.eq_swap⟩
end FracHom
section Gibbs
lemma en {ι:Type*} (s:Finset ι) (p q:ι->ℝ)
 (hp:∀ i ∈ s,0<=p i) (hq:∀ i ∈ s,0<=q i)
 (hsupp:∀ i ∈ s,0 < p i->0 < q i)
 (nt:∑ i ∈ s,p i=1) :∑ i ∈ s,p i*log (q i/p i)<=log (∑ i ∈ s,q i):=by
 have oe:0 < ∑ i ∈ s,q i:=by
  have:∃ i ∈ s,0 < p i:=by
   by_contra od
   push Not at od
   have h0:∑ i ∈ s,p i=0:=sum_eq_zero fun i hi=>le_antisymm (od i hi) (hp i hi)
   linarith
  obtain ⟨i,hi,hpi⟩:=this;exact lt_of_lt_of_le (hsupp i hi hpi) (single_le_sum hq hi)
 have nn:∀ i ∈ s,p i*log (q i/(p i*∑ j ∈ s,q j)) <=q i / ∑ j ∈ s,q j-p i:=by
  intro i hi;rcases eq_or_lt_of_le (hp i hi) with h0|hpi
  . rw[<-h0];simp;exact div_nonneg (hq i hi) oe.le
  . have hqi:0 < q i:=hsupp i hi hpi
    have _bx:=log_le_sub_one_of_pos (div_pos hqi (mul_pos hpi oe));have:=mul_le_mul_of_nonneg_left _bx hpi.le;have hne:p i ≠ 0:=hpi.ne';have _h6:∑ j ∈ s,q j ≠ 0:=oe.ne'
    calc
     p i*log (q i/(p i*∑ j ∈ s,q j))
      <= p i*(q i/(p i*∑ j ∈ s,q j)-1):=this
     _ = q i / ∑ j ∈ s,q j-p i:= by field_simp
 have ub:∑ i ∈ s,p i*log (q i/(p i*∑ j ∈ s,q j))<=0:=by
  calc
   ∑ i ∈ s,p i*log (q i/(p i*∑ j ∈ s,q j))
    <= ∑ i ∈ s,(q i / ∑ j ∈ s,q j-p i):=sum_le_sum nn
   _ = (∑ i ∈ s,q i)/(∑ j ∈ s,q j) - ∑ i ∈ s,p i:= by rw[sum_sub_distrib,<-sum_div]
   _ = 1-1:= by rw[div_self oe.ne',nt]
   _ = 0:=sub_self 1
 have _dl:∑ i ∈ s,p i*log (q i/(p i*∑ j ∈ s,q j)) =(∑ i ∈ s,p i*log (q i/p i))-log (∑ j ∈ s,q j):=by
  have ov:∀ i ∈ s,p i*log (q i/(p i*∑ j ∈ s,q j)) =p i*log (q i/p i)-p i*log (∑ j ∈ s,q j):=by
   intro i hi;rcases eq_or_lt_of_le (hp i hi) with h0|hpi
   . simp[<-h0]
   . have hqi:0 < q i:=hsupp i hi hpi
     rw[show q i/(p i*∑ j ∈ s,q j)=(q i/p i) / ∑ j ∈ s,q j by ring,log_div (div_pos hqi hpi).ne' oe.ne']
     ring
  rw[sum_congr rfl ov,sum_sub_distrib,<-sum_mul,nt,one_mul]
 linarith
lemma jp {ι:Type*} (s:Finset ι) (p:ι->ℝ)
 (hp:∀ i ∈ s,0<=p i) (nt:∑ i ∈ s,p i=1) :∑ i ∈ s,p i*log (1/p i)<=log s.card:=by
 have:=en s p (fun _=>1) hp (fun _ _=>zero_le_one) (fun _ _ _=>one_pos) nt
 simpa using this
end Gibbs
section Sampling
theorem g6 {V:Type*} [Fintype V] [DecidableEq V]
 (D:Digraph V) [DecidableRel D.Adj] (ot:∀ v,¬ D.Adj v v)
 (hfrac:ak D) (W:Tournamenton) :tournamentonHomDensity D W<=(1/2:ℝ) ^ (digraphEdgeFinset D).card:=by
 set k:=Fintype.card V;set e:=(digraphEdgeFinset D).card;set t:=tournamentonHomDensity D W;have xw:∀ m:ℕ,k<=m ->0 < m->((m.descFactorial k:ℕ):ℝ)*t<=(1/2:ℝ) ^ e*(m:ℝ) ^ k:=by
  intro m hkm na;have:NeZero m:=⟨na.ne'⟩;let μ:Measure (Fin m->unitInterval):=Measure.pi fun _=>volume
  let Tx:(Fin m->unitInterval)->FracTourn m:=fun x=>
   { A:=fun i j=>if i=j then (1/2:ℝ) else (W (x i,x j):ℝ)
     nonneg:=fun i j=>by split_ifs <;> [norm_num;exact (W (x i,x j)).2.1]
     tour:=fun i j=>by
      by_cases h:i=j
      . subst h;simp;norm_num
      . simp[h,Ne.symm h];exact W.tournament (x i) (x j) }
  let g:(V ↪ Fin m)->(Fin m->unitInterval)->ℝ:=fun f x=>
   ∏ p ∈ digraphEdgeFinset D,(W (x (f p.1),x (f p.2)):ℝ)
  have z4:Measurable (fun p:unitInterval × unitInterval=>(W p:ℝ)):=
   continuous_subtype_val.measurable.comp W.measurable
  have xe:∀ f:V ↪ Fin m,Integrable (g f) μ:=by
   intro f;refine Integrable.of_bound ?_ 1 ?_
   . exact (measurable_prod _ fun p _=>
      z4.comp ((measurable_pi_apply (f p.1)).prodMk (measurable_pi_apply (f p.2)))).aestronglyMeasurable
   . refine Filter.Eventually.of_forall fun x=> ?_
     rw[norm_eq_abs,abs_of_nonneg (prod_nonneg fun p _=>(W _).2.1)]
     exact prod_le_one (fun p _=>(W _).2.1) (fun p _=>(W _).2.2)
  have _ej:∀ f:V ↪ Fin m,∫ x,g f x ∂μ=t:=by
   intro f;let p:Fin m->Prop:=fun i=>i ∈ Set.range f
   have:DecidablePred p:=Classical.decPred p;have _gr:=measurePreserving_piEquivPiSubtypeProd (fun _:Fin m=>(volume:Measure unitInterval)) p
   let eV:V ≃ {i:Fin m // p i}:=Equiv.ofInjective f f.injective;have _gq:=measurePreserving_piCongrLeft (fun _:Subtype p=>(volume:Measure unitInterval)) eV
   have _ep:(fun z=>g f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _:Fin m=>unitInterval) p).symm z)) =(fun z=>∏ q ∈ digraphEdgeFinset D,(W (z.1 (eV q.1),z.1 (eV q.2)):ℝ)):=by
    funext z;simp only[g];refine prod_congr rfl fun q _=> ?_
    have uh:p (f q.1):=⟨q.1,rfl⟩;have sn:p (f q.2):=⟨q.2,rfl⟩;have _g6:(MeasurableEquiv.piEquivPiSubtypeProd (fun _:Fin m=>unitInterval) p).symm z (f q.1)=z.1 (eV q.1):=by
     change (Equiv.piEquivPiSubtypeProd p (fun _=>unitInterval)).symm z (f q.1)=_
     rw[Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos uh];rfl
    have _g5:(MeasurableEquiv.piEquivPiSubtypeProd (fun _:Fin m=>unitInterval) p).symm z (f q.2)=z.1 (eV q.2):=by
     change (Equiv.piEquivPiSubtypeProd p (fun _=>unitInterval)).symm z (f q.2)=_
     rw[Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos sn];rfl
    rw[_g6,_g5]
   rw[<-_gr.symm.integral_comp' (g f),_ep];have sl:=MeasureTheory.integral_prod_mul
    (μ:=@Measure.pi (Subtype p) (fun _=>unitInterval) (Subtype.fintype p) _ (fun _=>volume))
    (ν:=@Measure.pi (Subtype fun i=>¬ p i) (fun _=>unitInterval) _ _ (fun _=>volume))
    (f:=fun w:Subtype p->unitInterval=>
     ∏ q ∈ digraphEdgeFinset D,(W (w (eV q.1),w (eV q.2)):ℝ))
    (g:=fun _:Subtype (fun i=>¬ p i)->unitInterval=>(1:ℝ))
   simp only[mul_one,MeasureTheory.integral_const (1:ℝ),Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at sl
   trans (∫ w:Subtype p->unitInterval,∏ q ∈ digraphEdgeFinset D,(W (w (eV q.1),w (eV q.2)):ℝ)
    ∂(Measure.pi fun _:Subtype p=>(volume:Measure unitInterval)))
   . convert sl;all_goals rfl
   . have _e1:=_gq.integral_comp' (fun w:Subtype p->unitInterval=>
      ∏ q ∈ digraphEdgeFinset D,(W (w (eV q.1),w (eV q.2)):ℝ))
     have _ge:(∫ y:V->unitInterval,∏ q ∈ digraphEdgeFinset D,(W ((MeasurableEquiv.piCongrLeft (fun _:Subtype p=>unitInterval) eV y) (eV q.1),(MeasurableEquiv.piCongrLeft (fun _:Subtype p=>unitInterval) eV y) (eV q.2)):ℝ)
      ∂(Measure.pi fun _:V=>(volume:Measure unitInterval)))=t:=by
      unfold t tournamentonHomDensity;refine congrArg (fun F:(V->unitInterval)->ℝ=>∫ y,F y ∂(Measure.pi fun _:V=>(volume:Measure unitInterval))) (funext fun y=> ?_)
      simp only[tournamentonHomIntegrand,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
     exact _e1.symm.trans _ge
  have hpt:∀ x:Fin m->unitInterval,∑ f:V ↪ Fin m,g f x<=(1/2:ℝ) ^ e*(m:ℝ) ^ k:=by
   intro x;have zl:∑ f:V ↪ Fin m,g f x<=ae D (Tx x):=by
    calc
     ∑ f:V ↪ Fin m,g f x
      = ∑ f:V ↪ Fin m,ag D (Tx x) f:= by
       refine sum_congr rfl fun f _=>prod_congr (ft _ _) fun p hp=> ?_
       have _bq:D.Adj p.1 p.2:=by simpa [digraphEdgeFinset] using hp
       have hne:p.1 ≠ p.2:=fun heq=>ot p.1 (heq ▸ _bq)
       have _g2:f p.1 ≠ f p.2:=fun heq=>hne (f.injective heq)
       simp[Tx,_g2]
     _ = ∑ f ∈ univ.image (fun f:V ↪ Fin m=>(f:V->Fin m)),ag D (Tx x) f:= by rw[sum_image (fun _ _ _ _ h=>DFunLike.coe_injective h)]
     _ <= ∑ f:V->Fin m,ag D (Tx x) f:=
      sum_le_univ_sum_of_nonneg fun f=>b7 D (Tx x) f
   have uk:=(aq D).mp hfrac m (Tx x);have nq:@digraphEdgeFinset V _ D (fun a b=>Classical.propDecidable (D.Adj a b)) =digraphEdgeFinset D:=ft _ _
   rw[nq] at uk;exact zl.trans uk
  have rx:∫ x,(∑ f:V ↪ Fin m,g f x) ∂μ <=∫ _x:Fin m->unitInterval,((1/2:ℝ) ^ e*(m:ℝ) ^ k) ∂μ:=
   MeasureTheory.integral_mono
    (integrable_finsetSum _ fun f _=>xe f)
    (integrable_const _) hpt
  rw[MeasureTheory.integral_finsetSum _ fun f _=>xe f,MeasureTheory.integral_const] at rx
  simp only[_ej,sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul,Measure.real,measure_univ,ENNReal.toReal_one,one_mul] at rx;exact rx
 by_contra hlt
 push Not at hlt
 set δ:=t-(1/2:ℝ) ^ e with hδ_def;have hδ:0 < δ:=sub_pos.mpr hlt;have td:0 < t:=lt_of_lt_of_le (by positivity) hlt.le
 have _e9:∀ m:ℕ,k<=m ->0 < m->1-(k:ℝ) ^ 2/(m:ℝ)<=((m.descFactorial k:ℕ):ℝ)/(m:ℝ) ^ k:=by
  intro m hkm na;have oy:(0:ℝ) < m:=Nat.cast_pos.mpr na;have _d8:(m-k) ^ k<=m.descFactorial k:=by
   have qo:∀ j:ℕ,(m-j) ^ j<=m.descFactorial j:=by
    intro j;induction j with
    | zero=>simp
    | succ j ih=>
     rw[Nat.descFactorial_succ]
     calc
      (m-(j+1)) ^ (j+1)
       = (m-(j+1))*(m-(j+1)) ^ j:= by ring
      _ <= (m-j)*(m-j) ^ j:=Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ <= (m-j)*m.descFactorial j:=Nat.mul_le_mul_left _ ih
   exact qo k
  have un:((m-k:ℕ):ℝ) ^ k<=((m.descFactorial k:ℕ):ℝ):=by exact_mod_cast _d8
  have nd:((m-k:ℕ):ℝ)=(m:ℝ)-(k:ℝ):=Nat.cast_sub hkm;rw[nd] at un;have _ha:(1-(k:ℝ)/(m:ℝ)) ^ k<=((m.descFactorial k:ℕ):ℝ)/(m:ℝ) ^ k:=by
   rw[show (1-(k:ℝ)/(m:ℝ))=((m:ℝ)-(k:ℝ))/(m:ℝ) by field_simp,div_pow]
   exact div_le_div_of_nonneg_right un (by positivity)
  have _cm:1-(k:ℝ)*((k:ℝ)/(m:ℝ))<=(1-(k:ℝ)/(m:ℝ)) ^ k:=by
   have ze:-2<=-((k:ℝ)/(m:ℝ)):=by
    have:(k:ℝ)/(m:ℝ)<=1:=(div_le_one oy).mpr (by exact_mod_cast hkm)
    linarith
   have:=one_add_mul_le_pow ze k
   simpa [sub_eq_add_neg,mul_neg] using this
  calc
   1-(k:ℝ) ^ 2/(m:ℝ)=1-(k:ℝ)*((k:ℝ)/(m:ℝ)):=by ring
   _ <= (1-(k:ℝ)/(m:ℝ)) ^ k:=_cm
   _ <= ((m.descFactorial k:ℕ):ℝ)/(m:ℝ) ^ k:=_ha
 obtain ⟨m,hm_gt⟩:=exists_nat_gt (max (k:ℝ) ((k:ℝ) ^ 2*t / δ));have _dz:k<=m:=by have:(k:ℝ) < m:=lt_of_le_of_lt (le_max_left _ _) hm_gt;exact Nat.le_of_lt (by exact_mod_cast this)
 have na:0 < m:=by
  have:(0:ℝ) < m:=lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_left _ _) hm_gt)
  exact Nat.cast_pos.mp this
 have oy:(0:ℝ) < m:=Nat.cast_pos.mpr na;have _b1:(k:ℝ) ^ 2*t / δ < (m:ℝ):=lt_of_le_of_lt (le_max_right _ _) hm_gt;have zo:(1/2:ℝ) ^ e/t < 1-(k:ℝ) ^ 2/(m:ℝ):=by
  have h1:(k:ℝ) ^ 2/(m:ℝ) < δ / t:=by rw[div_lt_div_iff₀ oy td];have:=(div_lt_iff₀ hδ).mp _b1;linarith
  have h2:1 - δ / t=(1/2:ℝ) ^ e/t:=by simp only[hδ_def];field_simp;ring
  linarith
 have hbd:=xw m _dz na;have _ie:(((m.descFactorial k:ℕ):ℝ)/(m:ℝ) ^ k)*t<=(1/2:ℝ) ^ e:=by
  rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact hbd
 have _al:=zo.trans_le (_e9 m _dz na);have:=(mul_lt_mul_of_pos_right _al td);rw[div_mul_cancel₀ _ td.ne'] at this;linarith
end Sampling
section Symmetry
variable {A B:Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
private def fe (D:Digraph A) (G:Digraph B) (a:A) (b:B):Digraph (A ⊕ B) where
 Adj
  | .inl i,.inl j=>D.Adj i j
  | .inr i,.inr j=>G.Adj i j
  | .inl i,.inr j=>i=a/\j=b
  | .inr _,.inl _=>False
lemma e7 (D:Digraph A) (G:Digraph B) (a:A) (b:B) :digraphEdgeFinset (fe D G a b) =insert (.inl a,.inr b) (digraphEdgeFinset (b4 D G)):=by ext ⟨i,j⟩;rw[mem_digraphEdgeFinset,mem_insert,mem_digraphEdgeFinset];cases i <;> cases j <;> simp[fe,b4]
lemma j7 (D:Digraph A) (G:Digraph B) (a:A) (b:B) :(digraphEdgeFinset (fe D G a b)).card =(digraphEdgeFinset D).card+(digraphEdgeFinset G).card+1:=by rw[e7,card_insert_of_notMem,ld];rw[mem_digraphEdgeFinset];simp[b4]
private noncomputable def aj (D:Digraph A) (a:A) {m:ℕ} [NeZero m] (T:FracTourn m) (x:Fin m):ℝ:=
 ∑ f:A->Fin m,if f a=x then ag D T f else 0
lemma i1 (D:Digraph A) (a:A) {m:ℕ} [NeZero m] (T:FracTourn m) :∑ x:Fin m,aj D a T x=ae D T:=by
 unfold aj ae;rw[sum_comm];refine sum_congr rfl fun f _=> ?_
 simp
lemma gy (D:Digraph A) (a:A) {m:ℕ} [NeZero m] (T:FracTourn m) :2*ae (fe D D a a) T=ae D T ^ 2:=by
 have heq:ae (fe D D a a) T =∑ x:Fin m,∑ y:Fin m,T.A x y*aj D a T x*aj D a T y:=by
  unfold ae ag;have nr:∀ f:A ⊕ A->Fin m,∏ p ∈ digraphEdgeFinset (fe D D a a),T.A (f p.1) (f p.2) =T.A (f (.inl a)) (f (.inr a)) *(∏ p ∈ digraphEdgeFinset D,T.A (f (.inl p.1)) (f (.inl p.2))) *(∏ p ∈ digraphEdgeFinset D,T.A (f (.inr p.1)) (f (.inr p.2))):=by
   intro f;rw[e7,prod_insert (by rw[mem_digraphEdgeFinset];simp[b4]),ej,prod_union]
   . simp only[prod_map]
     change T.A _ _*((∏ p ∈ digraphEdgeFinset D,T.A (f (.inl p.1)) (f (.inl p.2))) *(∏ p ∈ digraphEdgeFinset D,T.A (f (.inr p.1)) (f (.inr p.2))))=_;ring
   . rw[Finset.disjoint_left];intro p h1 h2
     simp only[mem_map] at h1 h2;obtain ⟨_,_,rfl⟩:=h1;obtain ⟨_,_,h⟩:=h2;cases h
  calc
   ∑ f:A ⊕ A->Fin m,∏ p ∈ digraphEdgeFinset (fe D D a a),T.A (f p.1) (f p.2)
    = ∑ p:(A->Fin m) × (A->Fin m),T.A (p.1 a) (p.2 a)*ag D T p.1*ag D T p.2:= by
     refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A A (Fin m)) _ _ fun f=> ?_
     rw[nr];rfl
   _ = ∑ f1:A->Fin m,∑ f2:A->Fin m,T.A (f1 a) (f2 a)*ag D T f1*ag D T f2:=Fintype.sum_prod_type _
   _ = ∑ x:Fin m,∑ y:Fin m,T.A x y*aj D a T x*aj D a T y:= by
    have hfx:∀ f1 f2:A->Fin m,T.A (f1 a) (f2 a)*ag D T f1*ag D T f2 =∑ x:Fin m,∑ y:Fin m,if f1 a=x/\f2 a=y then T.A x y*ag D T f1*ag D T f2 else 0:=by
     intro f1 f2;rw[sum_eq_single (f1 a)]
     . rw[sum_eq_single (f2 a)]
       . simp
       . intro y _ hy;simp[hy.symm]
       . intro h;exact (h (mem_univ _)).elim
     . intro x _ hx;refine sum_eq_zero fun y _=>by simp[hx.symm]
     . intro h;exact (h (mem_univ _)).elim
    simp_rw[hfx]
    trans ∑ x:Fin m,∑ y:Fin m,∑ f1:A->Fin m,∑ f2:A->Fin m,if f1 a=x/\f2 a=y then T.A x y*ag D T f1*ag D T f2 else 0
    . conv_lhs=>arg 2;ext f1;rw[sum_comm]
      rw[sum_comm];refine sum_congr rfl fun x _=> ?_
      conv_lhs=>arg 2;ext f1;rw[sum_comm]
      rw[sum_comm]
    . refine sum_congr rfl fun x _=>sum_congr rfl fun y _=> ?_
      unfold aj;simp only[mul_sum,sum_mul];rw[sum_comm];refine sum_congr rfl fun f2 _=>sum_congr rfl fun f1 _=> ?_
      by_cases h1:f1 a=x <;> by_cases h2:f2 a=y <;> simp[h1,h2]
 rw[heq];have sa:∑ x:Fin m,∑ y:Fin m,T.A x y*aj D a T x*aj D a T y =∑ x:Fin m,∑ y:Fin m,T.A y x*aj D a T x*aj D a T y:=by rw[sum_comm];refine sum_congr rfl fun y _=>sum_congr rfl fun x _=>by ring
 have nt:2*∑ x:Fin m,∑ y:Fin m,T.A x y*aj D a T x*aj D a T y =∑ x:Fin m,∑ y:Fin m,aj D a T x*aj D a T y:=by
  calc
   2*∑ x,∑ y,T.A x y*aj D a T x*aj D a T y
    = (∑ x,∑ y,T.A x y*aj D a T x*aj D a T y) +(∑ x,∑ y,T.A y x*aj D a T x*aj D a T y):= by linarith
   _ = ∑ x,∑ y,(T.A x y+T.A y x)*aj D a T x*aj D a T y:= by
    simp only[<-sum_add_distrib];refine sum_congr rfl fun x _=>
     sum_congr rfl fun y _=>by ring
   _ = ∑ x,∑ y,aj D a T x*aj D a T y:= by simp only[T.tour,one_mul]
 rw[nt,<-Finset.sum_mul_sum,i1,sq]
lemma gw {D:Digraph A} (hD:ak D) (a:A) :ak (fe D D a a):=by
 rw[aq];intro m hm T;have h1:=(aq D).mp hD m T;have heq:=gy D a T;have hsq:ae D T ^ 2<=((1/2:ℝ) ^ (digraphEdgeFinset D).card*(m:ℝ) ^ Fintype.card A) ^ 2:=
  pow_le_pow_left₀ (b8 D T) h1 2
 rw[j7,Fintype.card_sum];have y8:(1/2:ℝ) ^ ((digraphEdgeFinset D).card+(digraphEdgeFinset D).card+1) *(m:ℝ) ^ (Fintype.card A+Fintype.card A) =((1/2:ℝ) ^ (digraphEdgeFinset D).card*(m:ℝ) ^ Fintype.card A) ^ 2/2:=by rw[pow_add,pow_add,pow_add,pow_one];ring
 linarith
private def bj (G:Digraph B) (D:Digraph A) (b:B) (a:A):Digraph ((B ⊕ A) ⊕ A) where
 Adj
  | .inl (.inl i),.inl (.inl j)=>G.Adj i j
  | .inl (.inr i),.inl (.inr j)=>D.Adj i j
  | .inr i,.inr j=>D.Adj i j
  | .inl (.inl i),.inl (.inr j)=>i=b/\j=a
  | .inr i,.inl (.inl j)=>i=a/\j=b
  | _,_=>False
lemma ee (G:Digraph B) (D:Digraph A) (b:B) (a:A) :digraphEdgeFinset (bj G D b a) =insert (.inl (.inl b),.inl (.inr a))
 (insert (.inr a,.inl (.inl b))
 ((digraphEdgeFinset G).map ⟨fun p=>(.inl (.inl p.1),.inl (.inl p.2)),fun _ _ h=>Prod.ext (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inl.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
  (digraphEdgeFinset D).map ⟨fun p=>(.inl (.inr p.1),.inl (.inr p.2)),fun _ _ h=>Prod.ext (Sum.inr.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inr.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
  (digraphEdgeFinset D).map ⟨fun p=>(.inr p.1,.inr p.2),fun _ _ h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩)):=by
 ext ⟨i,j⟩;rw[mem_digraphEdgeFinset,mem_insert,mem_insert,mem_union,mem_union,mem_map,mem_map,mem_map];rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> constructor
 . intro h;right;right;left;left;exact ⟨(i,j),mem_digraphEdgeFinset.mpr h,rfl⟩
 . rintro (he|he|((⟨⟨x,y⟩,h,he⟩|⟨⟨x,y⟩,_,he⟩)|⟨⟨x,y⟩,_,he⟩)) <;> try cases he
   exact (mem_digraphEdgeFinset (D:=G)).mp h
 . rintro ⟨rfl,rfl⟩;left;rfl
 . rintro (he|he|((⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩)|⟨⟨_,_⟩,_,he⟩)) <;> cases he;exact ⟨rfl,rfl⟩
 . intro h;cases h
 . rintro (he|he|((⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩)|⟨⟨_,_⟩,_,he⟩)) <;> cases he
 . intro h;cases h
 . rintro (he|he|((⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩)|⟨⟨_,_⟩,_,he⟩)) <;> cases he
 . intro h;right;right;left;right;exact ⟨(i,j),mem_digraphEdgeFinset.mpr h,rfl⟩
 . rintro (he|he|((⟨⟨x,y⟩,_,he⟩|⟨⟨x,y⟩,h,he⟩)|⟨⟨x,y⟩,_,he⟩)) <;> try cases he
   exact (mem_digraphEdgeFinset (D:=D)).mp h
 . intro h;cases h
 . rintro (he|he|((⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩)|⟨⟨_,_⟩,_,he⟩)) <;> cases he
 . rintro ⟨rfl,rfl⟩;right;left;rfl
 . rintro (he|he|((⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩)|⟨⟨_,_⟩,_,he⟩)) <;> cases he;exact ⟨rfl,rfl⟩
 . intro h;cases h
 . rintro (he|he|((⟨⟨_,_⟩,_,he⟩|⟨⟨_,_⟩,_,he⟩)|⟨⟨_,_⟩,_,he⟩)) <;> cases he
 . intro h;right;right;right;exact ⟨(i,j),mem_digraphEdgeFinset.mpr h,rfl⟩
 . rintro (he|he|((⟨⟨x,y⟩,_,he⟩|⟨⟨x,y⟩,_,he⟩)|⟨⟨x,y⟩,h,he⟩)) <;> try cases he
   exact (mem_digraphEdgeFinset (D:=D)).mp h
lemma i9 (G:Digraph B) (D:Digraph A) (b:B) (a:A) :(digraphEdgeFinset (bj G D b a)).card =(digraphEdgeFinset G).card+2*(digraphEdgeFinset D).card+2:=by
 have h1:((Sum.inr a,Sum.inl (Sum.inl b)):((B ⊕ A) ⊕ A) × ((B ⊕ A) ⊕ A)) ∉
  ((digraphEdgeFinset G).map ⟨fun p=>(.inl (.inl p.1),.inl (.inl p.2)),fun _ _ h=>Prod.ext (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inl.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
   (digraphEdgeFinset D).map ⟨fun p=>(.inl (.inr p.1),.inl (.inr p.2)),fun _ _ h=>Prod.ext (Sum.inr.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inr.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
   (digraphEdgeFinset D).map ⟨fun p=>(.inr p.1,.inr p.2),fun _ _ h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩):=by
  intro hm;rcases mem_union.mp hm with hm|hm
  . rcases mem_union.mp hm with hm|hm <;> (obtain ⟨_,_,h⟩:=mem_map.mp hm;cases h)
  . obtain ⟨_,_,h⟩:=mem_map.mp hm;cases h
 have h2:((Sum.inl (Sum.inl b),Sum.inl (Sum.inr a)):((B ⊕ A) ⊕ A) × ((B ⊕ A) ⊕ A)) ∉
  insert (.inr a,.inl (.inl b))
  ((digraphEdgeFinset G).map ⟨fun p=>(.inl (.inl p.1),.inl (.inl p.2)),fun _ _ h=>Prod.ext (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inl.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
   (digraphEdgeFinset D).map ⟨fun p=>(.inl (.inr p.1),.inl (.inr p.2)),fun _ _ h=>Prod.ext (Sum.inr.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inr.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
   (digraphEdgeFinset D).map ⟨fun p=>(.inr p.1,.inr p.2),fun _ _ h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩):=by
  intro hm;rcases mem_insert.mp hm with h|hm
  . cases h
  . rcases mem_union.mp hm with hm|hm
    . rcases mem_union.mp hm with hm|hm <;> (obtain ⟨_,_,h⟩:=mem_map.mp hm;cases h)
    . obtain ⟨_,_,h⟩:=mem_map.mp hm;cases h
 rw[ee,card_insert_of_notMem h2,card_insert_of_notMem h1,card_union_of_disjoint,card_union_of_disjoint]
 . simp;ring
 . rw[Finset.disjoint_left];intro p ha hb
   obtain ⟨_,_,rfl⟩:=mem_map.mp ha;obtain ⟨_,_,h⟩:=mem_map.mp hb;cases h
 . rw[Finset.disjoint_left];intro p ha hb
   obtain ⟨_,_,rfl⟩:=mem_map.mp hb;rcases mem_union.mp ha with ha|ha <;> (obtain ⟨_,_,h⟩:=mem_map.mp ha;cases h)
lemma kr (G:Digraph B) (D:Digraph A) (b:B) (a:A)
 {m:ℕ} [NeZero m] (T:FracTourn m) :ae (bj G D b a) T<=(1/4:ℝ)*ae G T*ae D T ^ 2:=by
 have heq:ae (bj G D b a) T =∑ f:B->Fin m,ag G T f *((∑ y:Fin m,T.A (f b) y*aj D a T y) *(∑ z:Fin m,T.A z (f b)*aj D a T z)):=by
  unfold ae ag;let e:=((Equiv.sumArrowEquivProdArrow (B ⊕ A) A (Fin m)).trans
   (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow B A (Fin m)) (Equiv.refl _))).trans
   (Equiv.prodAssoc _ _ _)
  have nr:∀ h:(B ⊕ A) ⊕ A->Fin m,∏ p ∈ digraphEdgeFinset (bj G D b a),T.A (h p.1) (h p.2) =ag G T (fun i=>h (.inl (.inl i))) *(T.A (h (.inl (.inl b))) (h (.inl (.inr a)))*ag D T (fun i=>h (.inl (.inr i)))) *(T.A (h (.inr a)) (h (.inl (.inl b)))*ag D T (fun i=>h (.inr i))):=by
   intro h;have h1:((Sum.inr a,Sum.inl (Sum.inl b)):((B ⊕ A) ⊕ A) × ((B ⊕ A) ⊕ A)) ∉
    ((digraphEdgeFinset G).map ⟨fun p=>(.inl (.inl p.1),.inl (.inl p.2)),fun _ _ h=>Prod.ext (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inl.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
     (digraphEdgeFinset D).map ⟨fun p=>(.inl (.inr p.1),.inl (.inr p.2)),fun _ _ h=>Prod.ext (Sum.inr.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inr.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
     (digraphEdgeFinset D).map ⟨fun p=>(.inr p.1,.inr p.2),fun _ _ h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩):=by
    intro hm;rcases mem_union.mp hm with hm|hm
    . rcases mem_union.mp hm with hm|hm <;> (obtain ⟨_,_,h'⟩:=mem_map.mp hm;cases h')
    . obtain ⟨_,_,h'⟩:=mem_map.mp hm;cases h'
   have h2:((Sum.inl (Sum.inl b),Sum.inl (Sum.inr a)):((B ⊕ A) ⊕ A) × ((B ⊕ A) ⊕ A)) ∉
    insert (.inr a,.inl (.inl b))
    ((digraphEdgeFinset G).map ⟨fun p=>(.inl (.inl p.1),.inl (.inl p.2)),fun _ _ h=>Prod.ext (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inl.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
     (digraphEdgeFinset D).map ⟨fun p=>(.inl (.inr p.1),.inl (.inr p.2)),fun _ _ h=>Prod.ext (Sum.inr.inj (Sum.inl.inj (congrArg Prod.fst h))) (Sum.inr.inj (Sum.inl.inj (congrArg Prod.snd h)))⟩ ∪
     (digraphEdgeFinset D).map ⟨fun p=>(.inr p.1,.inr p.2),fun _ _ h=>Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩):=by
    intro hm;rcases mem_insert.mp hm with h'|hm
    . cases h'
    . rcases mem_union.mp hm with hm|hm
      . rcases mem_union.mp hm with hm|hm <;> (obtain ⟨_,_,h'⟩:=mem_map.mp hm;cases h')
      . obtain ⟨_,_,h'⟩:=mem_map.mp hm;cases h'
   rw[ee,prod_insert h2,prod_insert h1,prod_union,prod_union]
   . simp only[prod_map]
     change T.A _ _*(T.A _ _*(((∏ p ∈ digraphEdgeFinset G,T.A (h (.inl (.inl p.1))) (h (.inl (.inl p.2)))) *(∏ p ∈ digraphEdgeFinset D,T.A (h (.inl (.inr p.1))) (h (.inl (.inr p.2))))) *(∏ p ∈ digraphEdgeFinset D,T.A (h (.inr p.1)) (h (.inr p.2)))))=_;unfold ag;ring
   . rw[Finset.disjoint_left];intro p ha hb
     obtain ⟨_,_,rfl⟩:=mem_map.mp ha;obtain ⟨_,_,h'⟩:=mem_map.mp hb;cases h'
   . rw[Finset.disjoint_left];intro p ha hb
     obtain ⟨_,_,rfl⟩:=mem_map.mp hb;rcases mem_union.mp ha with ha|ha <;> (obtain ⟨_,_,h'⟩:=mem_map.mp ha;cases h')
  calc
   ∑ h:(B ⊕ A) ⊕ A->Fin m,∏ p ∈ digraphEdgeFinset (bj G D b a),T.A (h p.1) (h p.2)
    = ∑ q:(B->Fin m) × (A->Fin m) × (A->Fin m),ag G T q.1 *(T.A (q.1 b) (q.2.1 a)*ag D T q.2.1) *(T.A (q.2.2 a) (q.1 b)*ag D T q.2.2):= by
     refine Fintype.sum_equiv e _ _ fun h=> ?_
     rw[nr];rfl
   _ = ∑ f:B->Fin m,ag G T f *((∑ g1:A->Fin m,T.A (f b) (g1 a)*ag D T g1) *(∑ g2:A->Fin m,T.A (g2 a) (f b)*ag D T g2)):= by
    rw[Fintype.sum_prod_type];refine sum_congr rfl fun f _=> ?_
    rw[Fintype.sum_prod_type,Finset.sum_mul_sum,mul_sum];simp only[mul_sum];refine sum_congr rfl fun g1 _=>sum_congr rfl fun g2 _=>by ring
   _ = _:= by
    refine sum_congr rfl fun f _=>congrArg (ag G T f*·) ?_
    congr 1
    . calc
      ∑ g1:A->Fin m,T.A (f b) (g1 a)*ag D T g1
       = ∑ g1:A->Fin m,∑ y:Fin m,if g1 a=y then T.A (f b) y*ag D T g1 else 0:=
        sum_congr rfl fun g1 _=>by simp
      _ = ∑ y:Fin m,T.A (f b) y*aj D a T y:= by
       rw[sum_comm];refine sum_congr rfl fun y _=> ?_
       unfold aj;simp[mul_sum]
    . calc
      ∑ g2:A->Fin m,T.A (g2 a) (f b)*ag D T g2
       = ∑ g2:A->Fin m,∑ z:Fin m,if g2 a=z then T.A z (f b)*ag D T g2 else 0:=
        sum_congr rfl fun g2 _=>by simp
      _ = ∑ z:Fin m,T.A z (f b)*aj D a T z:= by
       rw[sum_comm];refine sum_congr rfl fun z _=> ?_
       unfold aj;simp[mul_sum]
 rw[heq];have hpt:∀ x:Fin m,(∑ y:Fin m,T.A x y*aj D a T y) *(∑ z:Fin m,T.A z x*aj D a T z)<=(1/4:ℝ)*ae D T ^ 2:=by
  intro x;set p:=∑ y:Fin m,T.A x y*aj D a T y;set q:=∑ y:Fin m,T.A y x*aj D a T y;have hpq:p+q=ae D T:=by simp only[p,q,<-sum_add_distrib,<-add_mul,T.tour,one_mul,i1]
  rw[<-hpq];nlinarith [sq_nonneg (p-q)]
 calc
  ∑ f:B->Fin m,ag G T f *((∑ y,T.A (f b) y*aj D a T y)*(∑ z,T.A z (f b)*aj D a T z))
   <= ∑ f:B->Fin m,ag G T f*((1/4:ℝ)*ae D T ^ 2):=
    sum_le_sum fun f _=>mul_le_mul_of_nonneg_left (hpt (f b)) (b7 G T f)
  _ = (1/4:ℝ)*ae G T*ae D T ^ 2:= by rw[<-sum_mul];unfold ae;ring
lemma gb {G:Digraph B} {D:Digraph A}
 (hG:ak G) (hD:ak D) (b:B) (a:A) :ak (bj G D b a):=by
 rw[aq];intro m hm T;have h1:=(aq G).mp hG m T;have h2:=(aq D).mp hD m T;have hsq:ae D T ^ 2<=((1/2:ℝ) ^ (digraphEdgeFinset D).card*(m:ℝ) ^ Fintype.card A) ^ 2:=
  pow_le_pow_left₀ (b8 D T) h2 2
 calc
  ae (bj G D b a) T
   <= (1/4:ℝ)*ae G T*ae D T ^ 2:=kr G D b a T
  _ <= (1/4:ℝ)*((1/2:ℝ) ^ (digraphEdgeFinset G).card*(m:ℝ) ^ Fintype.card B) *((1/2:ℝ) ^ (digraphEdgeFinset D).card*(m:ℝ) ^ Fintype.card A) ^ 2:= by
   apply mul_le_mul
   . exact mul_le_mul_of_nonneg_left h1 (by norm_num)
   . exact hsq
   . positivity
   . have:=b8 G T;positivity
  _ = (1/2:ℝ) ^ (digraphEdgeFinset (bj G D b a)).card *(m:ℝ) ^ Fintype.card ((B ⊕ A) ⊕ A):= by rw[i9,Fintype.card_sum,Fintype.card_sum,pow_add,pow_add,pow_add,pow_add];ring
end Symmetry
private noncomputable def ent {ι:Type*} [Fintype ι] (p:ι->ℝ):ℝ:=
 ∑ i:ι,p i*log (1/p i)
lemma f5 {α β:Type*} [Fintype α] [Fintype β]
 (q:α × β->ℝ) (hq:∀ p,0<=q p) :let q1:α->ℝ:=fun a=>∑ b:β,q (a,b)
 ent q-ent q1=∑ a:α,∑ b:β,q (a,b)*log (q1 a/q (a,b)):=by
 intro q1;unfold ent;rw[Fintype.sum_prod_type];have h1:∑ a:α,q1 a*log (1/q1 a) =∑ a:α,∑ b:β,q (a,b)*log (1/q1 a):=
  sum_congr rfl fun a _=>by simp only[q1,sum_mul]
 rw[h1,<-sum_sub_distrib];refine sum_congr rfl fun a _=> ?_
 rw[<-sum_sub_distrib];refine sum_congr rfl fun b _=> ?_
 rcases eq_or_lt_of_le (hq (a,b)) with hz|nl
 . simp[<-hz]
 . have y6:0 < q1 a:=
    lt_of_lt_of_le nl (single_le_sum (fun b' _=>hq (a,b')) (mem_univ b))
   rw[one_div,one_div,log_inv,log_inv,log_div y6.ne' nl.ne'];ring
lemma jq {α β:Type*} [Fintype α] [Fintype β]
 (p A:α × β->ℝ) (hp:∀ x,0<=p x) (hA:∀ x,0<=A x)
 (hsupp:∀ x,0 < p x->0 < A x) (nt:∑ x:α × β,p x=1) :(∑ x:α × β,p x*log (A x))+ent p<=log (∑ x:α × β,A x):=by
 have rl:(∑ x:α × β,p x*log (A x))+ent p =∑ x:α × β,p x*log (A x/p x):=by
  unfold ent;rw[<-sum_add_distrib];refine sum_congr rfl fun x _=> ?_
  rcases eq_or_lt_of_le (hp x) with hz|nl
  . simp[<-hz]
  . rw[one_div,log_inv,log_div (hsupp x nl).ne' nl.ne'];ring
 rw[rl];exact en univ p A (fun x _=>hp x) (fun x _=>hA x)
  (fun x _=>hsupp x) nt
lemma js {α β:Type*} [Fintype α] [Fintype β]
 (p A:α × β->ℝ) (hp:∀ x,0<=p x) (hA:∀ x,0<=A x)
 (hsupp:∀ x,0 < p x->0 < A x) :let p1:α->ℝ:=fun a=>∑ b:β,p (a,b)
 (∑ a:α,∑ b:β,p (a,b)*log (A (a,b)))+(ent p-ent p1) <=∑ a:α,p1 a*log (∑ b:β,A (a,b)):=by
 intro p1;have rl:(∑ a:α,∑ b:β,p (a,b)*log (A (a,b)))+(ent p-ent p1) =∑ a:α,∑ b:β,p (a,b)*log (A (a,b)*p1 a/p (a,b)):=by
  rw[f5 p hp,<-sum_add_distrib];refine sum_congr rfl fun a _=> ?_
  rw[<-sum_add_distrib];refine sum_congr rfl fun b _=> ?_
  rcases eq_or_lt_of_le (hp (a,b)) with hz|nl
  . simp[<-hz]
  . have hAp:0 < A (a,b):=hsupp (a,b) nl
    have tr:0 < p1 a:=
     lt_of_lt_of_le nl (single_le_sum (fun b' _=>hp (a,b')) (mem_univ b))
    rw[show A (a,b)*p1 a/p (a,b)=A (a,b)*(p1 a/p (a,b)) by ring,log_mul hAp.ne' (div_pos tr nl).ne']
    ring
 rw[rl];refine sum_le_sum fun a _=> ?_
 rcases eq_or_lt_of_le (sum_nonneg fun b _=>hp (a,b):0<=p1 a) with h0|tr
 . have od:∀ b:β,p (a,b)=0:=fun b=>
    le_antisymm ((single_le_sum (fun b' _=>hp (a,b')) (mem_univ b)).trans_eq h0.symm)
     (hp (a,b))
   simp only[od,zero_mul,sum_const_zero];have _gl:p1 a=0:=h0.symm;rw[_gl,zero_mul]
 . have hg:=en univ (fun b=>p (a,b)/p1 a) (fun b=>A (a,b))
    (fun b _=>div_nonneg (hp (a,b)) tr.le)
    (fun b _=>hA (a,b))
    (fun b _ nl=>hsupp (a,b) (by
     by_contra hle;push Not at hle
     linarith [div_nonpos_of_nonpos_of_nonneg hle tr.le]))
    (by rw[<-sum_div];exact div_self tr.ne')
   calc
    ∑ b:β,p (a,b)*log (A (a,b)*p1 a/p (a,b))
     = p1 a*∑ b:β,(p (a,b)/p1 a)*log (A (a,b)/(p (a,b)/p1 a)):= by
      rw[mul_sum];refine sum_congr rfl fun b _=> ?_
      have hne:p1 a ≠ 0:=tr.ne';rw[show A (a,b)/(p (a,b)/p1 a)=A (a,b)*p1 a/p (a,b) by field_simp]
      field_simp
    _ <= p1 a*log (∑ b:β,A (a,b)):=mul_le_mul_of_nonneg_left hg tr.le
private def aa {n:ℕ} (par:Fin n->Option (Fin n × Bool)):Digraph (Fin n) where
 Adj u v:=par v=some (u,true)\/par u=some (v,false)
private def dk {k:ℕ} (par:Fin (k+1)->Option (Fin (k+1) × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val) :Fin k->Option (Fin k × Bool):=
 fun i=>
  match h:par i.castSucc with
  | none=>none
  | some (p,d)=>some (⟨p.val,lt_trans (hpar i.castSucc p d h) i.isLt⟩,d)
lemma k5 {k:ℕ} (par:Fin (k+1)->Option (Fin (k+1) × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val) :∀ i p d,dk par hpar i=some (p,d)->p.val < i.val:=by
 intro i p d h;unfold dk at h
 split at h
 . cases h
 . rename_i p' d' hp
   simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;exact hpar i.castSucc p' d' hp
private def ao {n m:ℕ} [NeZero m]
 (par:Fin n->Option (Fin n × Bool))
 (T:FracTourn m) (i:Fin n) (f:Fin n->Fin m):ℝ:=
 match par i with
 | none=>1
 | some (p,true)=>T.A (f p) (f i)
 | some (p,false)=>T.A (f i) (f p)
lemma jd {n m:ℕ} [NeZero m]
 (par:Fin n->Option (Fin n × Bool)) (T:FracTourn m) (i:Fin n) (f:Fin n->Fin m) :0<=ao par T i f:=by
 unfold ao;cases par i with
 | none=>exact zero_le_one
 | some pd=>rcases pd with ⟨p,d⟩;cases d <;> exact T.nonneg _ _
lemma a8 {n m:ℕ} [NeZero m]
 (par:Fin n->Option (Fin n × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val)
 (T:FracTourn m) (f:Fin n->Fin m) :ag (aa par) T f=∏ i:Fin n,ao par T i f:=by
 unfold ag;let S:Finset (Fin n):=univ.filter fun i=>(par i).isSome
 have h1:∏ i:Fin n,ao par T i f=∏ i ∈ S,ao par T i f:=by
  refine (prod_subset (subset_univ S) ?_).symm;intro i _ hi;simp only[S,mem_filter,mem_univ,true_and,Option.isSome_iff_exists,not_exists] at hi;cases hp:par i with
  | none=>simp[ao,hp]
  | some pd=>exact (hi pd hp).elim
 rw[h1];refine prod_bij (fun e _=>
  if par e.2=some (e.1,true) then e.2 else e.1) ?_ ?_ ?_ ?_
 . intro ⟨u,v⟩ he
   have he':par v=some (u,true)\/par u=some (v,false):=mem_digraphEdgeFinset.mp he;simp only[S,mem_filter,mem_univ,true_and];rcases he' with h|h
   . simp[h]
   . have hne:¬ (par v=some (u,true)):=fun h2=>by
      have:=hpar u v false h;have:=hpar v u true h2;omega
     simp[hne,h]
 . intro ⟨u1,v1⟩ h1 ⟨u2,v2⟩ h2 heq
   have h1':par v1=some (u1,true)\/par u1=some (v1,false):=mem_digraphEdgeFinset.mp h1;have h2':par v2=some (u2,true)\/par u2=some (v2,false):=mem_digraphEdgeFinset.mp h2;have v8:∀ u v:Fin n,(par v=some (u,true)\/par u=some (v,false))->(let i:=if par v=some (u,true) then v else u
    match par i with
    | some (p,true)=>(p,i)
    | some (p,false)=>(i,p)
    | none=>(u1,v1))=(u,v):=by
    intro u v h;rcases h with h|h
    . simp[h]
    . have hne:¬ (par v=some (u,true)):=fun h2=>by
       have:=hpar u v false h;have:=hpar v u true h2;omega
      simp[hne,h]
   have tb:=congrArg (fun i=>
    match par i with
    | some (p,true)=>(p,i)
    | some (p,false)=>(i,p)
    | none=>(u1,v1)) heq
   exact (v8 u1 v1 h1').symm.trans (tb.trans (v8 u2 v2 h2'))
 . intro i hi
   simp only[S,mem_filter,mem_univ,true_and] at hi;cases h:par i with
   | none=>simp[h] at hi
   | some pd=>
    rcases pd with ⟨p,d⟩;cases d
    . refine ⟨(i,p),mem_digraphEdgeFinset.mpr (Or.inr h),?_⟩
      have hne:¬ (par p=some (i,true)):=fun h2=>by
       have:=hpar i p false h;have:=hpar p i true h2;omega
      simp[hne]
    . exact ⟨(p,i),mem_digraphEdgeFinset.mpr (Or.inl h),by simp[h]⟩
 . intro ⟨u,v⟩ he
   have he':par v=some (u,true)\/par u=some (v,false):=mem_digraphEdgeFinset.mp he;rcases he' with h|h
   . simp[ao,h]
   . have hne:¬ (par v=some (u,true)):=fun h2=>by
      have:=hpar u v false h;have:=hpar v u true h2;omega
     simp[ao,hne,h]
private def cx {n:ℕ} (par:Fin n->Option (Fin n × Bool)):ℕ:=
 (univ.filter fun i:Fin n=>(par i).isSome).card
lemma a9 {n:ℕ} (par:Fin n->Option (Fin n × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val) :(digraphEdgeFinset (aa par)).card=cx par:=by
 refine card_bij (fun e _=>
  if par e.2=some (e.1,true) then e.2 else e.1) ?_ ?_ ?_
 . intro ⟨u,v⟩ he
   have he':par v=some (u,true)\/par u=some (v,false):=mem_digraphEdgeFinset.mp he;simp only[mem_filter,mem_univ,true_and];rcases he' with h|h
   . simp[h]
   . have hne:¬ (par v=some (u,true)):=fun h2=>by
      have:=hpar u v false h;have:=hpar v u true h2;omega
     simp[hne,h]
 . intro ⟨u1,v1⟩ h1 ⟨u2,v2⟩ h2 heq
   have h1':par v1=some (u1,true)\/par u1=some (v1,false):=mem_digraphEdgeFinset.mp h1;have h2':par v2=some (u2,true)\/par u2=some (v2,false):=mem_digraphEdgeFinset.mp h2;have v8:∀ u v:Fin n,(par v=some (u,true)\/par u=some (v,false))->(let i:=if par v=some (u,true) then v else u
    match par i with
    | some (p,true)=>(p,i)
    | some (p,false)=>(i,p)
    | none=>(u1,v1))=(u,v):=by
    intro u v h;rcases h with h|h
    . simp[h]
    . have hne:¬ (par v=some (u,true)):=fun h2=>by
       have:=hpar u v false h;have:=hpar v u true h2;omega
      simp[hne,h]
   have tb:=congrArg (fun i=>
    match par i with
    | some (p,true)=>(p,i)
    | some (p,false)=>(i,p)
    | none=>(u1,v1)) heq
   exact (v8 u1 v1 h1').symm.trans (tb.trans (v8 u2 v2 h2'))
 . intro i hi
   simp only[mem_filter,mem_univ,true_and] at hi;cases h:par i with
   | none=>simp[h] at hi
   | some pd=>
    rcases pd with ⟨p,d⟩;cases d
    . refine ⟨(i,p),mem_digraphEdgeFinset.mpr (Or.inr h),?_⟩
      have hne:¬ (par p=some (i,true)):=fun h2=>by
       have:=hpar i p false h;have:=hpar p i true h2;omega
      simp[hne]
    . exact ⟨(p,i),mem_digraphEdgeFinset.mpr (Or.inl h),by simp[h]⟩
private def a2 {n m:ℕ} (q:(Fin n->Fin m)->ℝ) (v:Fin n) (x:Fin m):ℝ:=
 ∑ f:Fin n->Fin m,if f v=x then q f else 0
private def ay {n m:ℕ} (q:(Fin n->Fin m)->ℝ) (u v:Fin n) (x y:Fin m):ℝ:=
 ∑ f:Fin n->Fin m,if f u=x/\f v=y then q f else 0
lemma fi {n m:ℕ} {q:(Fin n->Fin m)->ℝ} (hq:∀ f,0<=q f) (v:Fin n) (x:Fin m) :0<=a2 q v x:=
 sum_nonneg fun f _=>by split_ifs;exact hq f;exact le_rfl
lemma fj {n m:ℕ} {q:(Fin n->Fin m)->ℝ} (hq:∀ f,0<=q f) (u v:Fin n) (x y:Fin m) :0<=ay q u v x y:=
 sum_nonneg fun f _=>by split_ifs;exact hq f;exact le_rfl
lemma gq {n m:ℕ} (q:(Fin n->Fin m)->ℝ) (v:Fin n) :∑ x:Fin m,a2 q v x=∑ f:Fin n->Fin m,q f:=by unfold a2;rw[sum_comm];exact sum_congr rfl fun f _=>by simp
lemma du {n m:ℕ} (q:(Fin n->Fin m)->ℝ) (u v:Fin n) (x:Fin m) :∑ y:Fin m,ay q u v x y=a2 q u x:=by
 unfold ay a2;rw[sum_comm];refine sum_congr rfl fun f _=> ?_
 by_cases h:f u=x <;> simp[h]
lemma eh {n m:ℕ} (q:(Fin n->Fin m)->ℝ) (u v:Fin n) (y:Fin m) :∑ x:Fin m,ay q u v x y=a2 q v y:=by
 unfold ay a2;rw[sum_comm];refine sum_congr rfl fun f _=> ?_
 by_cases h:f v=y <;> simp[h]
private def a5 {n m:ℕ} [NeZero m] (par:Fin n->Option (Fin n × Bool))
 (T:FracTourn m) (ψ:Fin n->Fin m->ℝ) (f:Fin n->Fin m):ℝ:=
 (∏ i:Fin n,ψ i (f i))*(∏ i:Fin n,ao par T i f)
lemma eo {n m:ℕ} [NeZero m] (par:Fin n->Option (Fin n × Bool))
 (T:FracTourn m) {ψ:Fin n->Fin m->ℝ} (hψ:∀ i x,0<=ψ i x) (f:Fin n->Fin m) :0<=a5 par T ψ f:=
 mul_nonneg (prod_nonneg fun i _=>hψ i (f i))
  (prod_nonneg fun i _=>jd par T i f)
lemma jy {m:ℕ} [NeZero m] :∀ {n:ℕ} (par:Fin n->Option (Fin n × Bool)),(∀ i p d,par i=some (p,d)->p.val < i.val)->∀ (T:FracTourn m) (ψ:Fin n->Fin m->ℝ),(∀ i x,0<=ψ i x)->0 < ∑ f:Fin n->Fin m,a5 par T ψ f->let q:=fun f:Fin n->Fin m=>a5 par T ψ f/(∑ g,a5 par T ψ g)
 ent q=∑ i:Fin n,match par i with
  | none=>ent (a2 q i)
  | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay q p i xy.1 xy.2)-ent (a2 q p)
  | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay q i p xy.1 xy.2)-ent (a2 q p):=by
 intro n;induction n with
 | zero=>
  intro par _ T ψ _ hZ q;have m7:(univ:Finset (Fin 0->Fin m))={default}:=by ext f;simp only[mem_univ,mem_singleton,true_iff];exact Subsingleton.elim f default
  have hq1:q default=1:=by simp only[q,m7,sum_singleton];exact div_self (by rw[m7,sum_singleton] at hZ;exact hZ.ne')
  unfold ent;rw[m7,sum_singleton,hq1];simp
 | succ k ih=>
  intro par hpar T ψ hψ hZ q;set Z:=∑ g:Fin (k+1)->Fin m,a5 par T ψ g with hZ_def;let m4:=dk par hpar;have q4:=k5 par hpar;have ob:∀ i:Fin k,(par i.castSucc=none/\m4 i=none) \/(∃ (p:Fin k) (d:Bool),par i.castSucc=some (p.castSucc,d)/\m4 i=some (p,d)):=by
   intro i;unfold m4 dk;split
   . next h=>exact Or.inl ⟨h,rfl⟩
   . next p d h=>
     exact Or.inr ⟨⟨p.val,lt_trans (hpar i.castSucc p d h) i.isLt⟩,d,h,rfl⟩
  let l:Fin (k+1):=Fin.last k;let m6:(Fin k->Fin m) × Fin m ≃ (Fin (k+1)->Fin m):=
   { toFun:=fun p=>Fin.snoc p.1 p.2
     invFun:=fun f=>(Fin.init f,f l)
     left_inv:=fun ⟨g,y⟩=>Prod.ext (funext fun i=>by simp[Fin.init,Fin.snoc_castSucc]) (by simp[l])
     right_inv:=fun f=>Fin.snoc_init_self f }
  have pf:∀ f,0<=q f:=fun f=>div_nonneg (eo par T hψ f) hZ.le
  let ψ_base:Fin k->Fin m->ℝ:=fun i=>ψ i.castSucc
  have tg:∀ (i:Fin k) (g:Fin k->Fin m) (y:Fin m),ao par T i.castSucc (Fin.snoc g y)=ao m4 T i g:=by
   intro i g y;unfold ao;rcases ob i with ⟨h1,h2⟩|⟨p,d,h1,h2⟩
   . rw[h1,h2]
   . rw[h1,h2];cases d <;> simp[Fin.snoc_castSucc]
  have nr:∀ (g:Fin k->Fin m) (y:Fin m),a5 par T ψ (Fin.snoc g y) =a5 m4 T ψ_base g*(ψ l y*ao par T l (Fin.snoc g y)):=by intro g y;unfold a5;rw[Fin.prod_univ_castSucc,Fin.prod_univ_castSucc];simp only[Fin.snoc_castSucc,Fin.snoc_last,tg,ψ_base,l];ring
  let q':(Fin k->Fin m)->ℝ:=fun g=>∑ y:Fin m,q (Fin.snoc g y)
  have _af:ent q-ent q' =∑ g:Fin k->Fin m,∑ y:Fin m,q (Fin.snoc g y)*log (q' g/q (Fin.snoc g y)):=by
   have zq:ent q=ent (fun p:(Fin k->Fin m) × Fin m=>q (m6 p)):=
    (Fintype.sum_equiv m6 _ _ fun _=>rfl).symm
   rw[zq];exact f5 (fun p=>q (m6 p)) (fun p=>pf _)
  have oh:∀ i:Fin k,a2 q' i=a2 q i.castSucc:=by
   intro i;funext x;unfold a2 q'
   calc
    ∑ g:Fin k->Fin m,(if g i=x then ∑ y:Fin m,q (Fin.snoc g y) else 0)
     = ∑ p:(Fin k->Fin m) × Fin m,(if m6 p i.castSucc=x then q (m6 p) else 0):= by
      rw[Fintype.sum_prod_type];refine sum_congr rfl fun g _=> ?_
      simp[m6,Fin.snoc_castSucc]
    _ = ∑ f:Fin (k+1)->Fin m,(if f i.castSucc=x then q f else 0):=
     Fintype.sum_equiv m6 _ _ fun _=>rfl
  have q5:∀ i j:Fin k,ay q' i j=ay q i.castSucc j.castSucc:=by
   intro i j;funext x y;unfold ay q'
   calc
    ∑ g:Fin k->Fin m,(if g i=x/\g j=y then ∑ z:Fin m,q (Fin.snoc g z) else 0)
     = ∑ p:(Fin k->Fin m) × Fin m,(if m6 p i.castSucc=x/\m6 p j.castSucc=y then q (m6 p) else 0):= by
      rw[Fintype.sum_prod_type];refine sum_congr rfl fun g _=> ?_
      simp[m6,Fin.snoc_castSucc]
    _ = ∑ f:Fin (k+1)->Fin m,(if f i.castSucc=x/\f j.castSucc=y then q f else 0):=
     Fintype.sum_equiv m6 _ _ fun _=>rfl
  cases hpl:par l with
  | none=>
   let D:ℝ:=∑ y:Fin m,ψ l y;let ψ':Fin k->Fin m->ℝ:=fun i x=>ψ_base i x
   have nj:∀ g y,q (Fin.snoc g y)=(a5 m4 T ψ' g/Z)*ψ l y:=by intro g y;simp only[q,nr,ao,hpl,mul_one,ψ'];ring
   have n3:∀ g,q' g=(a5 m4 T ψ' g/Z)*D:=by intro g;simp only[q',nj,D,<-mul_sum]
   have po:0 < ∑ g:Fin k->Fin m,a5 m4 T ψ' g:=by
    have ny:∑ g,q' g=1:=by
     have:∑ p:(Fin k->Fin m) × Fin m,q (m6 p)=1:=by
      rw[Fintype.sum_equiv m6 _ _ fun _=>rfl]
      simp only[q,<-sum_div];exact div_self hZ.ne'
     rw[<-this,Fintype.sum_prod_type];rfl
    have hZD:(∑ g,a5 m4 T ψ' g)*D=Z:=by
     have:(∑ g,a5 m4 T ψ' g)*D/Z=1:=by rw[<-ny,sum_mul,sum_div];exact sum_congr rfl fun g _=>by rw[n3 g];ring
     exact (div_eq_one_iff_eq hZ.ne').mp this
    have yc:0<=D:=sum_nonneg fun y _=>hψ l y
    have x4:0<=∑ g,a5 m4 T ψ' g:=sum_nonneg fun g _=>
     eo m4 T (fun i x=>hψ i.castSucc x) g
    by_contra hle;push Not at hle
    have:(∑ g,a5 m4 T ψ' g)=0:=le_antisymm hle x4;rw[this,zero_mul] at hZD;linarith
   have r7:0 < D:=by
    have hZD:(∑ g,a5 m4 T ψ' g)*D=Z:=by
     have ny:∑ g,q' g=1:=by
      have:∑ p:(Fin k->Fin m) × Fin m,q (m6 p)=1:=by
       rw[Fintype.sum_equiv m6 _ _ fun _=>rfl]
       simp only[q,<-sum_div];exact div_self hZ.ne'
      rw[<-this,Fintype.sum_prod_type];rfl
     have:(∑ g,a5 m4 T ψ' g)*D/Z=1:=by rw[<-ny,sum_mul,sum_div];exact sum_congr rfl fun g _=>by rw[n3 g];ring
     exact (div_eq_one_iff_eq hZ.ne').mp this
    have yc:0<=D:=sum_nonneg fun y _=>hψ l y
    nlinarith
   have sg:q'=fun g=>a5 m4 T ψ' g / ∑ h,a5 m4 T ψ' h:=by
    funext g;rw[n3 g];have hZD:(∑ h,a5 m4 T ψ' h)*D=Z:=by
     have ny:∑ h,q' h=1:=by
      have:∑ p:(Fin k->Fin m) × Fin m,q (m6 p)=1:=by
       rw[Fintype.sum_equiv m6 _ _ fun _=>rfl]
       simp only[q,<-sum_div];exact div_self hZ.ne'
      rw[<-this,Fintype.sum_prod_type];rfl
     have:(∑ h,a5 m4 T ψ' h)*D/Z=1:=by rw[<-ny,sum_mul,sum_div];exact sum_congr rfl fun h _=>by rw[n3 h];ring
     exact (div_eq_one_iff_eq hZ.ne').mp this
    rw[<-hZD];field_simp[r7.ne',po.ne']
   have w0:∀ y,a2 q l y=ψ l y/D:=by
    intro y;unfold a2;rw[<-Fintype.sum_equiv m6 (fun p=>if m6 p l=y then q (m6 p) else 0)
     (fun f=>if f l=y then q f else 0) fun _=>rfl]
    rw[Fintype.sum_prod_type];simp only[m6,Equiv.coe_fn_mk,l,Fin.snoc_last,sum_ite_eq',mem_univ,↓reduceIte,nj];rw[<-sum_mul,<-sum_div];have hZD:(∑ g,a5 m4 T ψ' g)*D=Z:=by
     have ny:∑ g,q' g=1:=by
      have:∑ p:(Fin k->Fin m) × Fin m,q (m6 p)=1:=by
       rw[Fintype.sum_equiv m6 _ _ fun _=>rfl]
       simp only[q,<-sum_div];exact div_self hZ.ne'
      rw[<-this,Fintype.sum_prod_type];rfl
     have:(∑ g,a5 m4 T ψ' g)*D/Z=1:=by rw[<-ny,sum_mul,sum_div];exact sum_congr rfl fun g _=>by rw[n3 g];ring
     exact (div_eq_one_iff_eq hZ.ne').mp this
    rw[<-hZD];field_simp[r7.ne',po.ne']
   have sh:ent q-ent q'=ent (a2 q l):=by
    rw[_af];have h1:∀ g y,q (Fin.snoc g y)*log (q' g/q (Fin.snoc g y)) =q' g*((ψ l y/D)*log (1/(ψ l y/D))):=by
     intro g y;rcases eq_or_lt_of_le (eo m4 T (fun i x=>hψ i.castSucc x) g) with hwg|hwg
     . have _fz:a5 m4 T ψ' g=0:=hwg.symm
       simp[nj,n3,_fz]
     . rcases eq_or_lt_of_le (hψ l y) with hψz|hψp
       . simp[nj,<-hψz]
       . rw[nj,n3]
         have hr:(a5 m4 T ψ' g/Z*D)/(a5 m4 T ψ' g/Z*ψ l y) =1/(ψ l y/D):=by
          have wq:a5 m4 T ψ' g ≠ 0:=hwg.ne'
          field_simp[hZ.ne',r7.ne',hψp.ne',wq]
         rw[hr];field_simp[r7.ne']
    simp_rw[h1,<-mul_sum,<-sum_mul];have ny:∑ g,q' g=1:=by
     have:∑ p:(Fin k->Fin m) × Fin m,q (m6 p)=1:=by
      rw[Fintype.sum_equiv m6 _ _ fun _=>rfl]
      simp only[q,<-sum_div];exact div_self hZ.ne'
     rw[<-this,Fintype.sum_prod_type];rfl
    rw[ny,one_mul];unfold ent;exact sum_congr rfl fun y _=>by rw[w0 y]
   have hih:=ih m4 q4 T ψ' (fun i x=>hψ i.castSucc x) po
   rw[<-sg] at hih;rw[Fin.sum_univ_castSucc];have vq:(match par l with
    | none=>ent (a2 q l)
    | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay q p l xy.1 xy.2)-ent (a2 q p)
    | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay q l p xy.1 xy.2)-ent (a2 q p)) =ent (a2 q l):=by simp[hpl]
   have xb:(∑ i:Fin k,match par i.castSucc with
    | none=>ent (a2 q i.castSucc)
    | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay q p i.castSucc xy.1 xy.2)-ent (a2 q p)
    | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay q i.castSucc p xy.1 xy.2)-ent (a2 q p)) =ent q':=by
    rw[hih];refine sum_congr rfl fun i _=> ?_
    rcases ob i with ⟨h1,h2⟩|⟨p,d,h1,h2⟩
    . rw[h1,h2];simp[oh]
    . rw[h1,h2];cases d <;> simp[oh,q5]
   calc
    ent q=ent q'+ent (a2 q l):=by linarith
    _ = _+_:= by
     refine congrArg₂ (·+·) ?_ (by rw[show Fin.last k=l from rfl,hpl])
     convert xb.symm using 1;refine sum_congr rfl fun i _=> ?_
     rcases ob i with ⟨h1,_⟩|⟨p,d,h1,_⟩
     . simp[h1]
     . cases d <;> simp[h1]
  | some pd=>
   rcases pd with ⟨p_big,dir⟩;have rn:p_big.val < k:=hpar l p_big dir hpl;let p:Fin k:=⟨p_big.val,rn⟩;have ph:p.castSucc=p_big:=Fin.ext rfl;let nx:Fin m->Fin m->ℝ:=fun x y=>ψ l y*if dir then T.A x y else T.A y x
   have s9:∀ x y,0<=nx x y:=fun x y=>
    mul_nonneg (hψ l y) (by cases dir <;> exact T.nonneg _ _)
   let D:Fin m->ℝ:=fun x=>∑ y:Fin m,nx x y
   have yc:∀ x,0<=D x:=fun x=>sum_nonneg fun y _=>s9 x y
   let ψ':Fin k->Fin m->ℝ:=fun i x=>if i=p then ψ_base i x*D x else ψ_base i x
   have hψ'_nn:∀ i x,0<=ψ' i x:=fun i x=>by
    unfold ψ';split_ifs
    . exact mul_nonneg (hψ _ _) (yc x)
    . exact hψ _ _
   have nj:∀ g y,q (Fin.snoc g y)=(a5 m4 T ψ_base g/Z)*nx (g p) y:=by intro g y;simp only[q,nr,ao,hpl,nx,<-ph];cases dir <;> simp[l,Fin.snoc_last] <;> ring
   have n3:∀ g,q' g=a5 m4 T ψ' g/Z:=by
    intro g;simp only[q',nj,<-mul_sum];have _fo:∑ y:Fin m,nx (g p) y=D (g p):=rfl;rw[_fo];unfold a5;have we:∏ i:Fin k,ψ' i (g i)=(∏ i:Fin k,ψ_base i (g i))*D (g p):=by
     rw[<-mul_prod_erase univ (fun i=>ψ' i (g i)) (mem_univ p),<-mul_prod_erase univ (fun i=>ψ_base i (g i)) (mem_univ p)]
     have h1:ψ' p (g p)=ψ_base p (g p)*D (g p):=by simp[ψ']
     have h2:∏ i ∈ univ.erase p,ψ' i (g i) =∏ i ∈ univ.erase p,ψ_base i (g i):=
      prod_congr rfl fun i hi=>by simp[ψ',(mem_erase.mp hi).1]
     rw[h1,h2];ring
    rw[we];ring
   have ny:∑ g,q' g=1:=by
    have:∑ p':(Fin k->Fin m) × Fin m,q (m6 p')=1:=by
     rw[Fintype.sum_equiv m6 _ _ fun _=>rfl]
     simp only[q,<-sum_div];exact div_self hZ.ne'
    rw[<-this,Fintype.sum_prod_type];rfl
   have _cs:∑ g,a5 m4 T ψ' g=Z:=by
    have:(∑ g,a5 m4 T ψ' g)/Z=1:=by rw[<-ny,sum_div];exact sum_congr rfl fun g _=>(n3 g).symm
    exact (div_eq_one_iff_eq hZ.ne').mp this
   have po:0 < ∑ g,a5 m4 T ψ' g:=by linarith
   have wb:q'=fun g=>a5 m4 T ψ' g / ∑ h,a5 m4 T ψ' h:=by funext g;rw[_cs,n3 g]
   let S:Fin m->ℝ:=fun x=>∑ g:Fin k->Fin m,if g p=x then a5 m4 T ψ_base g/Z else 0
   have x4:∀ x,0<=S x:=fun x=>
    sum_nonneg fun g _=>by split_ifs;exact div_nonneg (eo m4 T (fun i x=>hψ i.castSucc x) g) hZ.le;exact le_rfl
   have qh:∀ x y,(if dir then ay q p_big l x y else ay q l p_big y x)=S x*nx x y:=by
    intro x y;have h1:∀ f:Fin (k+1)->Fin m,(if dir then (f p_big=x/\f l=y) else (f l=y/\f p_big=x)) ↔(f p_big=x/\f l=y):=fun f=>by cases dir <;> simp[and_comm]
    have xi:(if dir then ay q p_big l x y else ay q l p_big y x) =∑ f:Fin (k+1)->Fin m,if f p_big=x/\f l=y then q f else 0:=by cases dir <;> simp[ay,and_comm]
    rw[xi];rw[<-Fintype.sum_equiv m6 (fun p'=>if m6 p' p_big=x/\m6 p' l=y then q (m6 p') else 0)
     (fun f=>if f p_big=x/\f l=y then q f else 0) fun _=>rfl]
    rw[Fintype.sum_prod_type];simp only[m6,Equiv.coe_fn_mk,<-ph,Fin.snoc_castSucc,l,Fin.snoc_last,S,sum_mul];refine sum_congr rfl fun g _=> ?_
    by_cases hg:g p=x
    . simp[hg,nj]
    . simp[hg]
   have so:∀ x,a2 q p_big x=S x*D x:=by
    intro x;rw[<-ph,<-oh p];unfold a2;have:∀ g,(if g p=x then q' g else 0) =(if g p=x then a5 m4 T ψ_base g/Z else 0)*D x:=by
     intro g;by_cases hg:g p=x
     . simp only[hg,↓reduceIte,q',nj,<-mul_sum];rfl
     . simp[hg]
    calc
     ∑ g:Fin k->Fin m,(if g p=x then q' g else 0)
      = ∑ g:Fin k->Fin m,(if g p=x then a5 m4 T ψ_base g/Z else 0)*D x:=
       sum_congr rfl fun g _=>by convert this g
     _ = S x*D x:=(sum_mul ..).symm
   have sh:ent q-ent q' =ent (fun xy:Fin m × Fin m=>if dir then ay q p_big l xy.1 xy.2 else ay q l p_big xy.2 xy.1) -
    ent (a2 q p_big):=by
    have qu:∀ x,(∑ y:Fin m,if dir then ay q p_big l x y else ay q l p_big y x)=a2 q p_big x:=by intro x;simp_rw[qh,<-mul_sum];change S x*D x=_;rw[so]
    have _cw:=f5 (fun xy:Fin m × Fin m=>
     if dir then ay q p_big l xy.1 xy.2 else ay q l p_big xy.2 xy.1)
     (fun ⟨x,y⟩=>by cases dir <;> simp[fj pf])
    dsimp only at _cw;have wz:(fun a:Fin m=>∑ b:Fin m,if dir then ay q p_big l a b else ay q l p_big b a) =a2 q p_big:=funext qu
    rw[wz] at _cw;rw[_af,_cw];have hL:∑ g:Fin k->Fin m,∑ y:Fin m,q (Fin.snoc g y)*log (q' g/q (Fin.snoc g y)) =∑ x:Fin m,∑ y:Fin m,S x*nx x y*log (D x/nx x y):=by
     have ov:∀ g y,q (Fin.snoc g y)*log (q' g/q (Fin.snoc g y)) =(a5 m4 T ψ_base g/Z)*(nx (g p) y*log (D (g p)/nx (g p) y)):=by
      intro g y;rcases eq_or_lt_of_le (eo m4 T (fun i x=>hψ i.castSucc x) g) with hw0|hwp
      . have _f0:a5 m4 T ψ_base g=0:=hw0.symm
        simp[nj,q',_f0]
      . rcases eq_or_lt_of_le (s9 (g p) y) with hA0|hAp
        . simp[nj,<-hA0]
        . rw[nj,show q' g=(a5 m4 T ψ_base g/Z)*D (g p) by
           simp only[q',nj,<-mul_sum];rfl]
          have hr:(a5 m4 T ψ_base g/Z*D (g p))/(a5 m4 T ψ_base g/Z*nx (g p) y) =D (g p)/nx (g p) y:=by
           have wq:a5 m4 T ψ_base g ≠ 0:=hwp.ne'
           field_simp[hZ.ne',wq,hAp.ne']
          rw[hr];ring
     simp_rw[ov]
     calc
      ∑ g:Fin k->Fin m,∑ y:Fin m,(a5 m4 T ψ_base g/Z)*(nx (g p) y*log (D (g p)/nx (g p) y))
       = ∑ g:Fin k->Fin m,∑ x:Fin m,∑ y:Fin m,if g p=x then (a5 m4 T ψ_base g/Z)*(nx x y*log (D x/nx x y)) else 0:=
        sum_congr rfl fun g _=>by simp
      _ = ∑ x:Fin m,∑ y:Fin m,S x*nx x y*log (D x/nx x y):= by
       rw[sum_comm];refine sum_congr rfl fun x _=> ?_
       rw[sum_comm];refine sum_congr rfl fun y _=> ?_
       simp only[S,sum_mul];refine sum_congr rfl fun g _=> ?_
       split_ifs <;> ring
    rw[hL];refine sum_congr rfl fun x _=>sum_congr rfl fun y _=> ?_
    rw[qu x,qh x y,so x];rcases eq_or_lt_of_le (x4 x) with hS0|hSp
    . simp[<-hS0]
    . rcases eq_or_lt_of_le (s9 x y) with hA0|hAp
      . simp[<-hA0]
      . rw[show S x*D x/(S x*nx x y)=D x/nx x y by field_simp[hSp.ne',hAp.ne']]
   have ve:ent (fun xy:Fin m × Fin m=>if dir then ay q p_big l xy.1 xy.2 else ay q l p_big xy.2 xy.1) =if dir then ent (fun xy:Fin m × Fin m=>ay q p_big l xy.1 xy.2)
    else ent (fun xy:Fin m × Fin m=>ay q l p_big xy.1 xy.2):=by
    cases dir
    . simp only[Bool.false_eq_true,↓reduceIte,ent]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _=>rfl
    . simp
   have hih:=ih m4 q4 T ψ' hψ'_nn po;rw[<-wb] at hih;rw[Fin.sum_univ_castSucc];have vq:(match par l with
    | none=>ent (a2 q l)
    | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay q p l xy.1 xy.2)-ent (a2 q p)
    | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay q l p xy.1 xy.2)-ent (a2 q p)) =(if dir then ent (fun xy:Fin m × Fin m=>ay q p_big l xy.1 xy.2)
     else ent (fun xy:Fin m × Fin m=>ay q l p_big xy.1 xy.2))-ent (a2 q p_big):=by
    rw[hpl];cases dir <;> simp
   have xb:(∑ i:Fin k,match par i.castSucc with
    | none=>ent (a2 q i.castSucc)
    | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay q p i.castSucc xy.1 xy.2)-ent (a2 q p)
    | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay q i.castSucc p xy.1 xy.2)-ent (a2 q p)) =ent q':=by
    rw[hih];refine sum_congr rfl fun i _=> ?_
    rcases ob i with ⟨h1,h2⟩|⟨p',d',h1,h2⟩
    . rw[h1,h2];simp[oh]
    . rw[h1,h2];cases d' <;> simp[oh,q5]
   rw[ve] at sh
   calc
    ent q=ent q'+((if dir then ent (fun xy:Fin m × Fin m=>ay q p_big l xy.1 xy.2) else ent (fun xy:Fin m × Fin m=>ay q l p_big xy.1 xy.2))-ent (a2 q p_big)):=by linarith
    _ = _+_:= by
     refine congrArg₂ (·+·) ?_ (by rw[show Fin.last k=l from rfl,hpl];cases dir <;> simp)
     convert xb.symm using 1;refine sum_congr rfl fun i _=> ?_
     rcases ob i with ⟨h1,_⟩|⟨p,d,h1,_⟩
     . simp[h1]
     . cases d <;> simp[h1]
lemma g9 {n m:ℕ} [NeZero m]
 (par:Fin n->Option (Fin n × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val)
 (T:FracTourn m)
 (hZ:0 < ae (aa par) T) :let q:=fun f:Fin n->Fin m=>ag (aa par) T f/ae (aa par) T
 ent q=∑ i:Fin n,match par i with
  | none=>ent (a2 q i)
  | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay q p i xy.1 xy.2)-ent (a2 q p)
  | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay q i p xy.1 xy.2)-ent (a2 q p):=by
 have heq:∀ f,a5 par T (fun _ _=>1) f=ag (aa par) T f:=fun f=>by
  unfold a5;simp[a8 par hpar T f]
 have nt:∑ g,a5 par T (fun _ _=>1) g=ae (aa par) T:=by unfold ae;exact sum_congr rfl fun g _=>heq g
 have h:=jy par hpar T (fun _ _=>1) (fun _ _=>zero_le_one) (nt ▸ hZ)
 have q0:(fun f:Fin n->Fin m=>a5 par T (fun _ _=>1) f / ∑ g,a5 par T (fun _ _=>1) g) =(fun f:Fin n->Fin m=>ag (aa par) T f/ae (aa par) T):=by funext f;rw[heq f,nt]
 simpa only [q0] using h
private noncomputable def d3 (p:ℝ × ℝ):ℝ × ℝ:=
 if p.2 < 0\/(p.2=0/\p.1 < 0) then (-p.1,-p.2) else p
lemma l5 (p:ℝ × ℝ) :(d3 p).1 ^ 2+(d3 p).2 ^ 2=p.1 ^ 2+p.2 ^ 2:=by unfold d3;split_ifs <;> ring
lemma kg (p q:ℝ × ℝ) : |(d3 p).1*(d3 q).2-(d3 p).2*(d3 q).1| = |p.1*q.2-p.2*q.1|:=by
 unfold d3;split_ifs
 . congr 1;ring
 . rw[show (-p.1)*q.2-(-p.2)*q.1=-(p.1*q.2-p.2*q.1) by ring,abs_neg]
 . rw[show p.1*(-q.2)-p.2*(-q.1)=-(p.1*q.2-p.2*q.1) by ring,abs_neg]
 . rfl
lemma j3 (p:ℝ × ℝ) :0 < (d3 p).2\/((d3 p).2=0/\0<=(d3 p).1):=by
 unfold d3;split_ifs with h
 . rcases h with h1|⟨h1,h2⟩
   . left;linarith
   . right;constructor <;> linarith
 . push Not at h
   rcases lt_or_eq_of_le h.1 with h1|h1
   . exact Or.inl h1
   . exact Or.inr ⟨h1.symm,h.2 h1.symm⟩
private noncomputable def fh (p:ℝ × ℝ):WithBot (WithTop ℝ):=
 if p.2=0 then
  if p.1=0 then ⊥ else ⊤
 else ((p.1/p.2:ℝ):WithTop ℝ)
lemma ii {p q:ℝ × ℝ}
 (hp:0 < p.2\/(p.2=0/\0<=p.1))
 (hq:0 < q.2\/(q.2=0/\0<=q.1))
 (hle:fh q<=fh p) :0<=p.1*q.2-p.2*q.1:=by
 unfold fh at hle;by_cases hp2:p.2=0
 . rcases hp with h|⟨_,hp1⟩
   . linarith
   . by_cases hq2:q.2=0
     . simp[hp2,hq2]
     . have wa:0 < q.2:=hq.resolve_right (fun h=>hq2 h.1)
       simp[hp2];exact mul_nonneg hp1 wa.le
 . have _dp:0 < p.2:=hp.resolve_right (fun h=>hp2 h.1)
   by_cases hq2:q.2=0
   . rcases hq with h|⟨_,hq1⟩
     . linarith
     . by_cases hq1z:q.1=0
       . simp[hq2,hq1z]
       . simp[hp2,hq2,hq1z] at hle
   . have wa:0 < q.2:=hq.resolve_right (fun h=>hq2 h.1)
     simp only[hp2,hq2,↓reduceIte,WithBot.coe_le_coe,WithTop.coe_le_coe] at hle;have:=(div_le_div_iff₀ wa _dp).mp hle;linarith
lemma km {m:ℕ} (np:Fin m->ℝ × ℝ) :∃ σ:Equiv.Perm (Fin m),∀ i j:Fin m,i < j->fh (np (σ j))<=fh (np (σ i)):=by
 let L:List (Fin m):=(List.finRange m).mergeSort (fun a b=>decide (fh (np b)<=fh (np a)))
 have hlen:L.length=m:=by simp[L]
 have og:L.Perm (List.finRange m):=List.mergeSort_perm _ _;have hnd:L.Nodup:=og.nodup_iff.mpr (List.nodup_finRange m);have rj:L.Pairwise (fun a b=>fh (np b)<=fh (np a)):=by
  have h:=List.pairwise_mergeSort (le:=fun a b=>decide (fh (np b)<=fh (np a)))
   (by intro a b c h1 h2;simp only[decide_eq_true_eq] at h1 h2 ⊢;exact le_trans h2 h1)
   (by intro a b;simp only[Bool.or_eq_true,decide_eq_true_eq];exact le_total _ _)
   (List.finRange m)
  exact h.imp (fun h'=>by simpa only [decide_eq_true_eq] using h')
 let f:Fin m->Fin m:=fun i=>L[i.val]'(by omega)
 have _g0:Function.Injective f:=by
  intro i j hij;have _d4:i.val < L.length:=by omega
  have _d3:j.val < L.length:=by omega
  have:=(List.nodup_iff_injective_getElem.mp hnd) (a₁:=⟨i.val,_d4⟩) (a₂:=⟨j.val,_d3⟩) hij;exact Fin.ext (congrArg (fun x:Fin L.length=>x.val) this)
 let σ:Equiv.Perm (Fin m):=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨_g0,rfl⟩);refine ⟨σ,fun i j hij=> ?_⟩
 exact List.pairwise_iff_getElem.mp rj i.val j.val (by omega) (by omega) hij
private def bz (m:ℕ):Matrix (Fin m) (Fin m) ℂ:=
 fun i j=>if i < j then 1 else if j < i then -1 else 0
lemma i5 {m:ℕ} {z:ℂ} (hz:z ^ m=-1) (hz1:z ≠ 1) (i:Fin m) :∑ j:Fin m,bz m i j*z ^ j.val=((1+z)/(1-z))*z ^ i.val:=by
 have h1z:1-z ≠ 0:=sub_ne_zero.mpr hz1.symm;have nr:∑ j:Fin m,bz m i j*z ^ j.val =(∑ j ∈ Ioi i,z ^ j.val)-(∑ j ∈ Iio i,z ^ j.val):=by
  have h1:univ=Iio i ∪ {i} ∪ Ioi i:=by ext j;simp only[mem_univ,mem_union,mem_Iio,mem_singleton,mem_Ioi,true_iff];rcases lt_trichotomy j i with h|h|h <;> tauto
  rw[h1,sum_union,sum_union]
  . have hi:bz m i i*z ^ i.val=0:=by simp[bz]
    have hlo:∑ j ∈ Iio i,bz m i j*z ^ j.val=- ∑ j ∈ Iio i,z ^ j.val:=by
     rw[<-sum_neg_distrib];exact sum_congr rfl fun j hj=>by
      have u8:=mem_Iio.mp hj;simp[bz,u8,not_lt.mpr u8.le]
    have hhi:∑ j ∈ Ioi i,bz m i j*z ^ j.val=∑ j ∈ Ioi i,z ^ j.val:=
     sum_congr rfl fun j hj=>by simp[bz,mem_Ioi.mp hj]
    rw[sum_singleton,hi,hlo,hhi];ring
  . rw[Finset.disjoint_left];intro j h1 h2;exact (mem_Iio.mp h1).ne (mem_singleton.mp h2)
  . rw[Finset.disjoint_left];intro j h1 h2
    have hgt:=mem_Ioi.mp h2;simp only[mem_union,mem_Iio,mem_singleton] at h1;rcases h1 with hlt|rfl
    . exact lt_asymm hgt hlt
    . exact lt_irrefl _ hgt
 rw[nr]
 suffices sl:(1-z)*((∑ j ∈ Ioi i,z ^ j.val)-(∑ j ∈ Iio i,z ^ j.val)) =(1+z)*z ^ i.val by field_simp[h1z];linear_combination sl
 have _aj:∀ a b:ℕ,a<=b ->(1-z)*∑ k ∈ Ico a b,z ^ k=z ^ a-z ^ b:=by
  intro a b hab;induction b,hab using Nat.le_induction with
  | base=>simp
  | succ b hab ih=>rw[sum_Ico_succ_top hab,mul_add,ih];ring
 have _by:∑ j ∈ Iio i,z ^ j.val=∑ k ∈ Ico 0 i.val,z ^ k:=
  sum_bij (fun j _=>j.val)
   (fun j hj=>mem_Ico.mpr ⟨Nat.zero_le _,Fin.lt_def.mp (mem_Iio.mp hj)⟩)
   (fun _ _ _ _ h=>Fin.ext h)
   (fun k hk=>⟨⟨k,lt_trans (mem_Ico.mp hk).2 i.isLt⟩,mem_Iio.mpr (mem_Ico.mp hk).2,rfl⟩)
   (fun _ _=>rfl)
 have _b7:∑ j ∈ Ioi i,z ^ j.val=∑ k ∈ Ico (i.val+1) m,z ^ k:=
  sum_bij (fun j _=>j.val)
   (fun j hj=>mem_Ico.mpr ⟨mem_Ioi.mp hj,j.isLt⟩)
   (fun _ _ _ _ h=>Fin.ext h)
   (fun k hk=>⟨⟨k,(mem_Ico.mp hk).2⟩,mem_Ioi.mpr (mem_Ico.mp hk).1,rfl⟩)
   (fun _ _=>rfl)
 rw[_by,_b7,mul_sub,_aj (i.val+1) m i.isLt,_aj 0 i.val (Nat.zero_le _),hz];simp only[pow_zero,pow_succ];ring
lemma ib (m:ℕ) [NeZero m] (f g:Fin m->ℝ) : |∑ i:Fin m,∑ j:Fin m,f i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g j| <=(2/Real.pi)*(m:ℝ) *Real.sqrt (∑ i:Fin m,f i ^ 2)*Real.sqrt (∑ j:Fin m,g j ^ 2):=by
 have na:0 < m:=Nat.pos_of_ne_zero NeZero.out;have oy:(0:ℝ) < m:=Nat.cast_pos.mpr na;have _d0:(m:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr na.ne';let θ:Fin m->ℝ:=fun k=>(2*(k.val:ℝ)+1)*Real.pi/(m:ℝ)
 let z:Fin m->ℂ:=fun k=>Complex.exp (θ k*Complex.I)
 have _at:∀ k:Fin m,z k ^ m=-1:=by
  intro k;simp only[z,<-Complex.exp_nat_mul];have heq:(m:ℂ)*((θ k:ℂ)*Complex.I) =((2*k.val+1:ℕ):ℂ)*(Real.pi*Complex.I):=by
   simp only[θ,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
   field_simp[_d0]
  rw[heq,Complex.exp_nat_mul,Complex.exp_pi_mul_I];exact Odd.neg_one_pow ⟨k.val,rfl⟩
 have hθ_range:∀ k:Fin m,Real.pi/(m:ℝ)<=θ k/\θ k<=(2*m-1)*Real.pi/(m:ℝ):=by
  intro k;have hk:(k.val:ℝ)+1<=(m:ℝ):=by exact_mod_cast k.isLt
  have hk0:(0:ℝ)<=k.val:=Nat.cast_nonneg _;exact ⟨div_le_div_of_nonneg_right (by nlinarith [pi_pos]) oy.le,div_le_div_of_nonneg_right (by nlinarith [pi_pos]) oy.le⟩
 have us:∀ k:Fin m,z k ≠ 1:=by
  intro k h;rw[Complex.exp_eq_one_iff] at h;obtain ⟨n,hn⟩:=h;have hθ_eq:θ k=n*(2*Real.pi):=by
   have:=congrArg Complex.im hn;simp only[Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,Complex.intCast_re,Complex.intCast_im,zero_mul,Complex.re_ofNat] at this;have hre:(2*(Real.pi:ℂ)).re=2*Real.pi:=by rw[show (2*(Real.pi:ℂ))=((2*Real.pi:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
   rw[hre] at this;linarith
  have _d8:0 < θ k:=lt_of_lt_of_le (div_pos pi_pos oy) (hθ_range k).1;have _h1:θ k < 2*Real.pi:=by
   calc
    θ k<=(2*m-1)*Real.pi/(m:ℝ):=(hθ_range k).2
    _ = 2*Real.pi-Real.pi/(m:ℝ):= by field_simp
    _ < 2*Real.pi:= by linarith [div_pos pi_pos oy]
  have h1:0 < n:=by exact_mod_cast (by nlinarith [pi_pos]:(0:ℝ) < n)
  have h2:n < 1:=by exact_mod_cast (by nlinarith [pi_pos]:(n:ℝ) < 1)
  omega
 have _ag:∀ i j:Fin m,∑ k:Fin m,z k ^ j.val*starRingEnd ℂ (z k ^ i.val)=if i=j then (m:ℂ) else 0:=by
  intro i j;have ov:∀ k:Fin m,z k ^ j.val*starRingEnd ℂ (z k ^ i.val) =Complex.exp ((((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ))*Complex.I) *(Complex.exp ((2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ))*Complex.I)) ^ k.val:=by
   intro k;have _e0:starRingEnd ℂ (z k ^ i.val)=Complex.exp (-(i.val*θ k)*Complex.I):=by simp only[z,<-Complex.exp_nat_mul,<-Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,map_natCast];congr 1;ring
   rw[_e0,show z k ^ j.val=Complex.exp ((j.val*θ k)*Complex.I) by simp[z,<-Complex.exp_nat_mul,mul_assoc],<-Complex.exp_add,<-Complex.exp_nat_mul,<-Complex.exp_add]
   congr 1;simp only[θ];push_cast;ring
  simp_rw[ov,<-mul_sum];by_cases hij:i=j
  . subst hij;simp
  . simp only[hij,↓reduceIte]
    set ω:=Complex.exp ((2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ))*Complex.I);have hω_pow:ω ^ m=1:=by
     simp only[ω,<-Complex.exp_nat_mul];have heq:(m:ℂ)*((2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ):ℂ)*Complex.I) =((j.val:ℤ)-(i.val:ℤ):ℤ)*(2*Real.pi*Complex.I):=by push_cast;field_simp[_d0]
     rw[heq,Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne:ω ≠ 1:=by
     intro h1;rw[Complex.exp_eq_one_iff] at h1;obtain ⟨n,hn⟩:=h1;have him:=congrArg Complex.im hn;simp only[Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,Complex.intCast_re,Complex.intCast_im,zero_mul] at him;have hL:((2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ):ℂ)).re =2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ):=by rw[show (2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ):ℂ) =((2*((j.val:ℝ)-(i.val:ℝ))*Real.pi/(m:ℝ):ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
     have hR:(2*(Real.pi:ℂ)).re=2*Real.pi:=by rw[show (2*(Real.pi:ℂ))=((2*Real.pi:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
     rw[hL,hR] at him;have xk:((j.val:ℝ)-(i.val:ℝ))/(m:ℝ)=(n:ℝ):=by field_simp[oy.ne'] at him ⊢;nlinarith [pi_pos]
     have u8:(j.val:ℝ) < m:=by exact_mod_cast j.isLt
     have _id:(i.val:ℝ) < m:=by exact_mod_cast i.isLt
     have wt:|(n:ℝ)| < 1:=by rw[<-xk,abs_div,abs_of_pos oy,div_lt_one oy,abs_lt];exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j.val],by linarith [Nat.cast_nonneg (α:=ℝ) i.val]⟩
     have hnz:n=0:=by
      rw[abs_lt] at wt;have h1:-1 < n:=by exact_mod_cast wt.1
      have h2:n < 1:=by exact_mod_cast wt.2
      omega
     subst hnz;simp only[Int.cast_zero,div_eq_zero_iff] at xk;have _b2:(j.val:ℝ)=(i.val:ℝ):=by linarith [xk.resolve_right oy.ne']
     exact hij (Fin.ext (by exact_mod_cast _b2.symm))
    rw[Fin.sum_univ_eq_sum_range (fun k=>ω ^ k),geom_sum_eq hω_ne,hω_pow,sub_self,zero_div,mul_zero]
 have zr:∀ k:Fin m,‖(1+z k)/(1-z k)‖<=(2/Real.pi)*(m:ℝ):=by
  intro k;have tb:‖(1+z k)/(1-z k)‖=|Real.cos (θ k/2)/Real.sin (θ k/2)|:=by
   have _ca:∀ t:ℝ,1+Complex.exp ((2*t)*Complex.I) =2*Complex.exp (t*Complex.I)*Real.cos t:=by
    intro t;have h1:Complex.exp (t*Complex.I)*Complex.exp (t*Complex.I)=Complex.exp (2*t*Complex.I):=by rw[<-Complex.exp_add];congr 1;ring
    have h2:Complex.exp (t*Complex.I)*Complex.exp (-(t*Complex.I))=1:=by rw[<-Complex.exp_add];simp
    have _hf:(Real.cos t:ℂ) =(Complex.exp (t*Complex.I)+Complex.exp (-(t*Complex.I)))/2:=by rw[show (Real.cos t:ℂ)=Complex.cos t by simp,Complex.cos,neg_mul]
    rw[_hf,<-h1,<-h2];ring
   have _en:∀ t:ℝ,1-Complex.exp ((2*t)*Complex.I) = -2*Complex.I*Complex.exp (t*Complex.I)*Real.sin t:=by
    intro t;have h1:Complex.exp (t*Complex.I)*Complex.exp (t*Complex.I)=Complex.exp (2*t*Complex.I):=by rw[<-Complex.exp_add];congr 1;ring
    have h2:Complex.exp (t*Complex.I)*Complex.exp (-(t*Complex.I))=1:=by rw[<-Complex.exp_add];simp
    have _gc:(Real.sin t:ℂ) =(Complex.exp (-(t*Complex.I))-Complex.exp (t*Complex.I))*Complex.I/2:=by rw[show (Real.sin t:ℂ)=Complex.sin t by simp,Complex.sin,neg_mul]
    rw[_gc,<-h1,<-h2]
    linear_combination (Complex.exp (t*Complex.I)*(Complex.exp (-(t*Complex.I))-Complex.exp (t*Complex.I)))*Complex.I_sq
   have h1:=_ca (θ k/2);have h2:=_en (θ k/2);rw[show (2:ℂ)*((θ k/2:ℝ):ℂ)=(θ k:ℂ) by push_cast;ring] at h1 h2
   rw[show z k=Complex.exp ((θ k:ℂ)*Complex.I) from rfl,h1,h2];rw[norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,show ‖(2:ℂ)‖=2 by norm_num,show ‖(-2:ℂ)‖=2 by norm_num,norm_eq_abs,norm_eq_abs,abs_div]
   simp[mul_comm,mul_div_mul_left]
  rw[tb];set x:=θ k/2 with hx_def;have _c6:Real.pi/(2*(m:ℝ))<=x:=by linarith [(hθ_range k).1,show Real.pi/(m:ℝ)/2=Real.pi/(2*m) by ring]
  have _hv:x<=Real.pi-Real.pi/(2*(m:ℝ)):=by
   calc
    θ k/2<=((2*m-1)*Real.pi/(m:ℝ))/2:=by linarith [(hθ_range k).2]
    _ = Real.pi-Real.pi/(2*(m:ℝ)):= by field_simp
  set u:=min x (Real.pi-x) with hu_def;have _ac:Real.pi/(2*(m:ℝ))<=u:=le_min _c6 (by linarith)
  have _dc:u<=Real.pi/2:=by rcases le_total x (Real.pi-x) with h|h <;> [rw[hu_def,min_eq_left h];rw[hu_def,min_eq_right h]] <;> linarith
  have rf:0 < u:=lt_of_lt_of_le (by positivity [pi_pos]) _ac
  have hpm:0 < Real.pi/(2*(m:ℝ)):=by positivity [pi_pos]
  have _de:|Real.cos x/Real.sin x|=Real.cos u/Real.sin u:=by
   rcases le_total x (Real.pi-x) with h|h
   . rw[hu_def,min_eq_left h,abs_of_nonneg]
     exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))
   . rw[hu_def,min_eq_right h,cos_pi_sub,sin_pi_sub,abs_div,abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])),abs_of_pos (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith))]
  rw[_de];have _fv:u*Real.cos u<=Real.sin u:=by
   have wu:MonotoneOn (fun t:ℝ=>Real.sin t-t*Real.cos t) (Set.Icc 0 (Real.pi/2)):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    . exact (continuous_sin.sub (continuous_id.mul continuous_cos)).continuousOn
    . exact ((differentiable_sin.sub (differentiable_id.mul differentiable_cos)).differentiableOn)
    . intro t ht
      have nc:t ∈ Set.Icc 0 (Real.pi/2):=Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      have _cf:HasDerivAt (fun s:ℝ=>Real.sin s-s*Real.cos s) (t*Real.sin t) t:=
       ((hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (hasDerivAt_cos t))).congr_deriv (by dsimp only[id];ring)
      rw[_cf.deriv];exact mul_nonneg nc.1 (sin_nonneg_of_nonneg_of_le_pi nc.1 (by linarith [nc.2,pi_pos]))
   have h0:=wu ⟨le_rfl,by linarith [pi_pos]⟩ ⟨rf.le,_dc⟩ rf.le
   simp at h0;linarith
  have vw:=sin_pos_of_pos_of_lt_pi rf (by linarith [pi_pos])
  calc
   Real.cos u/Real.sin u
    <= 1/u:= by rw[div_le_div_iff₀ vw rf];linarith
   _ <= 1/(Real.pi/(2*(m:ℝ))):=one_div_le_one_div_of_le (by positivity [pi_pos]) _ac
   _ = (2/Real.pi)*(m:ℝ):= by field_simp
 let o1:Fin m->ℂ:=fun k=>∑ i:Fin m,(f i:ℂ)*starRingEnd ℂ (z k ^ i.val)
 let pq:Fin m->ℂ:=fun k=>∑ j:Fin m,(g j:ℂ)*z k ^ j.val
 have q3:∀ (v:Fin m->ℝ),∑ k:Fin m,‖∑ j:Fin m,(v j:ℂ)*z k ^ j.val‖ ^ 2=(m:ℝ)*∑ j:Fin m,v j ^ 2:=by
  intro v;have hC:(∑ k:Fin m,(∑ j:Fin m,(v j:ℂ)*z k ^ j.val) *starRingEnd ℂ (∑ i:Fin m,(v i:ℂ)*z k ^ i.val)) =(m:ℂ)*∑ j:Fin m,((v j ^ 2:ℝ):ℂ):=by
   simp_rw[map_sum,map_mul,Complex.conj_ofReal,mul_sum,sum_mul];rw[sum_comm];conv_lhs=>arg 2;ext j;rw[sum_comm]
   calc
    ∑ i:Fin m,∑ j:Fin m,∑ k:Fin m,(v j:ℂ)*z k ^ j.val*((v i:ℂ)*starRingEnd ℂ (z k ^ i.val))
     = ∑ i:Fin m,∑ j:Fin m,(v j:ℂ)*(v i:ℂ)*∑ k:Fin m,z k ^ j.val*starRingEnd ℂ (z k ^ i.val):=
      sum_congr rfl fun i _=>sum_congr rfl fun j _=>by
       rw[mul_sum];refine sum_congr rfl fun k _=>by ring
    _ = ∑ i:Fin m,(m:ℂ)*((v i ^ 2:ℝ):ℂ):= by
     refine sum_congr rfl fun i _=> ?_
     calc
      ∑ j:Fin m,(v j:ℂ)*(v i:ℂ)*∑ k:Fin m,z k ^ j.val*starRingEnd ℂ (z k ^ i.val)
       = ∑ j:Fin m,(v j:ℂ)*(v i:ℂ)*(if i=j then (m:ℂ) else 0):=
        sum_congr rfl fun j _=>by rw[_ag i j]
      _ = (m:ℂ)*((v i ^ 2:ℝ):ℂ):= by simp;ring
  have hre:=congrArg Complex.re hC;have sx:∀ k:Fin m,((∑ j:Fin m,(v j:ℂ)*z k ^ j.val)*starRingEnd ℂ (∑ i:Fin m,(v i:ℂ)*z k ^ i.val)).re =‖∑ j:Fin m,(v j:ℂ)*z k ^ j.val‖ ^ 2:=fun k=>by
   rw[Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw[Complex.re_sum] at hre;simp_rw[sx] at hre;rw[Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.re_sum] at hre;simp only[Complex.ofReal_re] at hre;exact hre
 have si:∑ k:Fin m,‖o1 k‖ ^ 2=(m:ℝ)*∑ i:Fin m,f i ^ 2:=by
  have:∀ k,‖o1 k‖=‖∑ i:Fin m,(f i:ℂ)*z k ^ i.val‖:=fun k=>by
   rw[<-Complex.norm_conj];congr 1;simp[o1,map_sum,map_mul,Complex.conj_ofReal]
  simp_rw[this];exact q3 f
 have _b4:-(m:ℂ)*(∑ i:Fin m,∑ j:Fin m,(f i:ℂ)*bz m i j*(g j:ℂ)) =∑ k:Fin m,((1+z k)/(1-z k))*o1 k*pq k:=by
  have vz:∑ k:Fin m,((1+z k)/(1-z k))*o1 k*pq k =∑ i:Fin m,∑ j:Fin m,(f i:ℂ)*(g j:ℂ) *(∑ k:Fin m,starRingEnd ℂ (z k ^ i.val)*(((1+z k)/(1-z k))*z k ^ j.val)):=by
   calc
    ∑ k:Fin m,((1+z k)/(1-z k))*o1 k*pq k
     = ∑ k:Fin m,∑ i:Fin m,∑ j:Fin m,(f i:ℂ)*(g j:ℂ)*(starRingEnd ℂ (z k ^ i.val)*(((1+z k)/(1-z k))*z k ^ j.val)):=
      sum_congr rfl fun k _=>by
       simp only[o1,pq,mul_sum,sum_mul];rw[sum_comm];refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
    _ = ∑ i:Fin m,∑ j:Fin m,(f i:ℂ)*(g j:ℂ) *(∑ k:Fin m,starRingEnd ℂ (z k ^ i.val)*(((1+z k)/(1-z k))*z k ^ j.val)):= by
     rw[sum_comm];refine sum_congr rfl fun i _=> ?_
     rw[sum_comm];refine sum_congr rfl fun j _=>(mul_sum ..).symm
  rw[vz];have xq:∀ i j:Fin m,∑ k:Fin m,starRingEnd ℂ (z k ^ i.val)*(((1+z k)/(1-z k))*z k ^ j.val) = -(m:ℂ)*bz m i j:=by
   intro i j;simp_rw[<-i5 (_at _) (us _) j,mul_sum];rw[sum_comm];have:∑ r:Fin m,∑ k:Fin m,starRingEnd ℂ (z k ^ i.val)*(bz m j r*z k ^ r.val) =(m:ℂ)*bz m j i:=by
    calc
     ∑ r:Fin m,∑ k:Fin m,starRingEnd ℂ (z k ^ i.val)*(bz m j r*z k ^ r.val)
      = ∑ r:Fin m,bz m j r*(∑ k:Fin m,z k ^ r.val*starRingEnd ℂ (z k ^ i.val)):=
       sum_congr rfl fun r _=>by
        rw[mul_sum];refine sum_congr rfl fun k _=>by ring
     _ = ∑ r:Fin m,bz m j r*(if i=r then (m:ℂ) else 0):= by simp_rw[_ag]
     _ = (m:ℂ)*bz m j i:= by simp[mul_comm]
   rw[this];rcases lt_trichotomy i j with hij|rfl|hji
   . simp[bz,hij,not_lt.mpr hij.le]
   . simp[bz]
   . simp[bz,hji,not_lt.mpr hji.le]
  simp_rw[xq,mul_sum];refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
 have wm:(m:ℝ)*|∑ i:Fin m,∑ j:Fin m,f i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g j| =‖∑ k:Fin m,((1+z k)/(1-z k))*o1 k*pq k‖:=by
  have h1:‖-(m:ℂ)*(∑ i:Fin m,∑ j:Fin m,(f i:ℂ)*bz m i j*(g j:ℂ))‖ =(m:ℝ)*|∑ i:Fin m,∑ j:Fin m,f i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g j|:=by
   have un:(∑ i:Fin m,∑ j:Fin m,(f i:ℂ)*bz m i j*(g j:ℂ)) =((∑ i:Fin m,∑ j:Fin m,f i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g j:ℝ):ℂ):=by
    push_cast;refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
    unfold bz;split_ifs <;> simp
   rw[un,norm_mul,norm_neg,Complex.norm_natCast,Complex.norm_real,norm_eq_abs]
  rw[<-_b4,h1]
 have hcs:=sum_mul_sq_le_sq_mul_sq univ (fun k:Fin m=>‖o1 k‖) (fun k:Fin m=>‖pq k‖)
 have xm:∑ k:Fin m,‖o1 k‖*‖pq k‖ <=Real.sqrt (∑ k:Fin m,‖o1 k‖ ^ 2)*Real.sqrt (∑ k:Fin m,‖pq k‖ ^ 2):=by
  rw[<-sqrt_mul (sum_nonneg fun k _=>sq_nonneg _)]
  exact le_sqrt_of_sq_le hcs
 have xw:(m:ℝ)*|∑ i:Fin m,∑ j:Fin m,f i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g j| <=(2/Real.pi)*(m:ℝ)*((m:ℝ)*Real.sqrt (∑ i,f i ^ 2)*Real.sqrt (∑ j,g j ^ 2)):=by
  calc
   (m:ℝ)*|∑ i:Fin m,∑ j:Fin m,f i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g j|
    = ‖∑ k:Fin m,((1+z k)/(1-z k))*o1 k*pq k‖:=wm
   _ <= ∑ k:Fin m,‖((1+z k)/(1-z k))*o1 k*pq k‖:=norm_sum_le _ _
   _ = ∑ k:Fin m,‖(1+z k)/(1-z k)‖*(‖o1 k‖*‖pq k‖):=
    sum_congr rfl fun k _=>by rw[norm_mul,norm_mul,mul_assoc]
   _ <= ∑ k:Fin m,((2/Real.pi)*(m:ℝ))*(‖o1 k‖*‖pq k‖):=
    sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (zr k) (by positivity)
   _ = (2/Real.pi)*(m:ℝ)*∑ k:Fin m,‖o1 k‖*‖pq k‖:= by rw[<-mul_sum]
   _ <= (2/Real.pi)*(m:ℝ)*(Real.sqrt (∑ k,‖o1 k‖ ^ 2)*Real.sqrt (∑ k,‖pq k‖ ^ 2)):=
    mul_le_mul_of_nonneg_left xm (by positivity [pi_pos])
   _ = (2/Real.pi)*(m:ℝ)*((m:ℝ)*Real.sqrt (∑ i,f i ^ 2)*Real.sqrt (∑ j,g j ^ 2)):= by
    rw[si,q3 g,sqrt_mul oy.le,sqrt_mul oy.le];have hsq:Real.sqrt m*Real.sqrt m=m:=mul_self_sqrt oy.le
    ring_nf;rw[show Real.sqrt m ^ 2=m from sq_sqrt oy.le];ring
 nlinarith [oy]
lemma jn {m:ℕ} [NeZero m] (C:Fin m->Fin m->ℝ)
 (hskew:∀ i j,C i j=-C j i) (hbdd:∀ i j,|C i j|<=1)
 (f g:Fin m->ℝ) : |∑ i:Fin m,∑ j:Fin m,f i*C i j*g j| <=(1/Real.pi)*(m:ℝ)*(∑ i:Fin m,f i ^ 2+∑ j:Fin m,g j ^ 2):=by
 have _ew:∀ i,C i i=0:=fun i=>by linarith [hskew i i]
 have _f3:∑ i:Fin m,∑ j:Fin m,f i*C i j*g j =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),C p.1 p.2*(f p.1*g p.2-f p.2*g p.1):=by
  have nr:∑ i:Fin m,∑ j:Fin m,f i*C i j*g j =(∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),f p.1*C p.1 p.2*g p.2) +(∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),f p.1*C p.1 p.2*g p.2):=by
   rw[<-Fintype.sum_prod_type'];have o8:(univ:Finset (Fin m × Fin m)) =(univ.filter fun p=>p.1 < p.2) ∪
    ((univ.filter fun p=>p.2 < p.1) ∪ (univ.filter fun p=>p.1=p.2)):=by
    ext ⟨i,j⟩;simp only[mem_univ,mem_union,mem_filter,true_and,true_iff];rcases lt_trichotomy i j with h|h|h <;> tauto
   conv_lhs=>rw[o8]
   rw[sum_union,sum_union]
   . have hz:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1=p.2),f p.1*C p.1 p.2*g p.2=0:=
      sum_eq_zero fun p hp=>by rw[(mem_filter.mp hp).2,_ew];ring
     rw[hz,add_zero]
   . rw[Finset.disjoint_left];intro p h1 h2
     exact (mem_filter.mp h1).2.ne' (mem_filter.mp h2).2
   . rw[Finset.disjoint_left];intro p h1 h2
     rcases mem_union.mp h2 with h2|h2
     . exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
     . exact (mem_filter.mp h1).2.ne (mem_filter.mp h2).2
  rw[nr];have sa:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),f p.1*C p.1 p.2*g p.2 =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),f p.2*C p.2 p.1*g p.1:=
   sum_bij (fun p _=>(p.2,p.1))
    (fun p hp=>by simp[(mem_filter.mp hp).2])
    (fun _ _ _ _ h=>Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq=>⟨(q.2,q.1),by simp[(mem_filter.mp hq).2],rfl⟩)
    (fun _ _=>rfl)
  rw[sa,<-sum_add_distrib];refine sum_congr rfl fun p _=>by rw[hskew p.2 p.1];ring
 let np:Fin m->ℝ × ℝ:=fun i=>d3 (f i,g i)
 obtain ⟨σ,hσ⟩:=km np;let f':Fin m->ℝ:=fun i=>(np (σ i)).1
 let g':Fin m->ℝ:=fun i=>(np (σ i)).2
 have vu:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|f p.1*g p.2-f p.2*g p.1| =∑ i:Fin m,∑ j:Fin m,f' i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g' j:=by
  have tl:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|f p.1*g p.2-f p.2*g p.1| =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|f' p.1*g' p.2-f' p.2*g' p.1|:=by
   have _ak:∀ (a b:Fin m->ℝ),2*∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|a p.1*b p.2-a p.2*b p.1| =∑ i:Fin m,∑ j:Fin m,|a i*b j-a j*b i|:=by
    intro a b;rw[<-Fintype.sum_prod_type'];have o8:(univ:Finset (Fin m × Fin m)) =(univ.filter fun p=>p.1 < p.2) ∪
     ((univ.filter fun p=>p.2 < p.1) ∪ (univ.filter fun p=>p.1=p.2)):=by
     ext ⟨i,j⟩;simp only[mem_univ,mem_union,mem_filter,true_and,true_iff];rcases lt_trichotomy i j with h|h|h <;> tauto
    conv_rhs=>rw[o8]
    rw[sum_union,sum_union]
    . have hz:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1=p.2),|a p.1*b p.2-a p.2*b p.1|=0:=
       sum_eq_zero fun p hp=>by rw[(mem_filter.mp hp).2];simp
      have hs:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),|a p.1*b p.2-a p.2*b p.1| =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|a p.1*b p.2-a p.2*b p.1|:=
       sum_bij (fun p _=>(p.2,p.1))
        (fun p hp=>by simp[(mem_filter.mp hp).2])
        (fun _ _ _ _ h=>Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq=>⟨(q.2,q.1),by simp[(mem_filter.mp hq).2],rfl⟩)
        (fun p _=>by rw[show a p.1*b p.2-a p.2*b p.1=-(a p.2*b p.1-a p.1*b p.2) by ring,abs_neg])
      rw[hz,add_zero,hs];ring
    . rw[Finset.disjoint_left];intro p h1 h2;exact (mem_filter.mp h1).2.ne' (mem_filter.mp h2).2
    . rw[Finset.disjoint_left];intro p h1 h2
      rcases mem_union.mp h2 with h2|h2
      . exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
      . exact (mem_filter.mp h1).2.ne (mem_filter.mp h2).2
   have h1:=_ak f g;have h2:=_ak f' g';have heq:∑ i:Fin m,∑ j:Fin m,|f' i*g' j-f' j*g' i| =∑ i:Fin m,∑ j:Fin m,|f i*g j-f j*g i|:=by
    calc
     ∑ i,∑ j,|f' i*g' j-f' j*g' i|
      = ∑ i,∑ j,|f (σ i)*g (σ j)-f (σ j)*g (σ i)|:=
       sum_congr rfl fun i _=>sum_congr rfl fun j _=>by
        simpa [f',g',np,mul_comm] using kg (f (σ i),g (σ i)) (f (σ j),g (σ j))
     _ = ∑ i,∑ j,|f i*g j-f j*g i|:= by
      rw[sum_congr rfl fun i _=>Equiv.sum_comp σ (fun j=>|f (σ i)*g j-f j*g (σ i)|)]
      exact Equiv.sum_comp σ (fun i=>∑ j,|f i*g j-f j*g i|)
   linarith
  rw[tl];have _cz:∑ i:Fin m,∑ j:Fin m,f' i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g' j =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),(f' p.1*g' p.2-f' p.2*g' p.1):=by
   have nr:∑ i:Fin m,∑ j:Fin m,f' i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g' j =(∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),f' p.1*g' p.2) -
    (∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),f' p.1*g' p.2):=by
    rw[<-Fintype.sum_prod_type'];have o8:(univ:Finset (Fin m × Fin m)) =(univ.filter fun p=>p.1 < p.2) ∪
     ((univ.filter fun p=>p.2 < p.1) ∪ (univ.filter fun p=>p.1=p.2)):=by
     ext ⟨i,j⟩;simp only[mem_univ,mem_union,mem_filter,true_and,true_iff];rcases lt_trichotomy i j with h|h|h <;> tauto
    conv_lhs=>rw[o8]
    rw[sum_union,sum_union]
    . have hz:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1=p.2),f' p.1*(if p.1 < p.2 then (1:ℝ) else if p.2 < p.1 then -1 else 0)*g' p.2=0:=
       sum_eq_zero fun p hp=>by rw[(mem_filter.mp hp).2];simp
      have h1:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),f' p.1*(if p.1 < p.2 then (1:ℝ) else if p.2 < p.1 then -1 else 0)*g' p.2 =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),f' p.1*g' p.2:=
       sum_congr rfl fun p hp=>by simp[(mem_filter.mp hp).2]
      have h2:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),f' p.1*(if p.1 < p.2 then (1:ℝ) else if p.2 < p.1 then -1 else 0)*g' p.2 = - ∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),f' p.1*g' p.2:=by
       rw[<-sum_neg_distrib];exact sum_congr rfl fun p hp=>by
        have hlt:=(mem_filter.mp hp).2;simp[hlt,not_lt.mpr hlt.le]
      rw[hz,add_zero,h1,h2];ring
    . rw[Finset.disjoint_left];intro p h1 h2;exact (mem_filter.mp h1).2.ne' (mem_filter.mp h2).2
    . rw[Finset.disjoint_left];intro p h1 h2
      rcases mem_union.mp h2 with h2|h2
      . exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
      . exact (mem_filter.mp h1).2.ne (mem_filter.mp h2).2
   rw[nr];have sa:∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.2 < p.1),f' p.1*g' p.2 =∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),f' p.2*g' p.1:=
    sum_bij (fun p _=>(p.2,p.1))
     (fun p hp=>by simp[(mem_filter.mp hp).2])
     (fun _ _ _ _ h=>Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
     (fun q hq=>⟨(q.2,q.1),by simp[(mem_filter.mp hq).2],rfl⟩)
     (fun _ _=>rfl)
   rw[sa,<-sum_sub_distrib]
  rw[_cz];refine sum_congr rfl fun p hp=>abs_of_nonneg ?_
  linarith [ii (j3 (f (σ p.1),g (σ p.1))) (j3 (f (σ p.2),g (σ p.2)))
   (hσ p.1 p.2 (mem_filter.mp hp).2)]
 have yl:∑ i:Fin m,f' i ^ 2+∑ j:Fin m,g' j ^ 2=∑ i:Fin m,f i ^ 2+∑ j:Fin m,g j ^ 2:=by
  rw[<-sum_add_distrib,<-sum_add_distrib]
  calc
   ∑ i:Fin m,(f' i ^ 2+g' i ^ 2)
    = ∑ i:Fin m,(f (σ i) ^ 2+g (σ i) ^ 2):=sum_congr rfl fun i _=>l5 _
   _ = ∑ i:Fin m,(f i ^ 2+g i ^ 2):=Equiv.sum_comp σ (fun i=>f i ^ 2+g i ^ 2)
 calc
  |∑ i:Fin m,∑ j:Fin m,f i*C i j*g j|
   = |∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),C p.1 p.2*(f p.1*g p.2-f p.2*g p.1)|:= by rw[_f3]
  _ <= ∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|C p.1 p.2*(f p.1*g p.2-f p.2*g p.1)|:=
   abs_sum_le_sum_abs _ _
  _ <= ∑ p ∈ univ.filter (fun p:Fin m × Fin m=>p.1 < p.2),|f p.1*g p.2-f p.2*g p.1|:=
   sum_le_sum fun p _=>by
    rw[abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (hbdd p.1 p.2)
  _ = ∑ i:Fin m,∑ j:Fin m,f' i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g' j:=vu
  _ <= |∑ i:Fin m,∑ j:Fin m,f' i*(if i < j then (1:ℝ) else if j < i then -1 else 0)*g' j|:=le_abs_self _
  _ <= (2/Real.pi)*(m:ℝ)*Real.sqrt (∑ i,f' i ^ 2)*Real.sqrt (∑ j,g' j ^ 2):=
   ib m f' g'
  _ <= (1/Real.pi)*(m:ℝ)*(∑ i,f' i ^ 2+∑ j,g' j ^ 2):= by
   have hA:=sq_sqrt (sum_nonneg fun i (_:i ∈ univ)=>sq_nonneg (f' i))
   have hB:=sq_sqrt (sum_nonneg fun j (_:j ∈ univ)=>sq_nonneg (g' j))
   have _ff:2*(Real.sqrt (∑ i,f' i ^ 2)*Real.sqrt (∑ j,g' j ^ 2))<=∑ i,f' i ^ 2+∑ j,g' j ^ 2:=by nlinarith [sq_nonneg (Real.sqrt (∑ i,f' i ^ 2)-Real.sqrt (∑ j,g' j ^ 2))]
   have:(2/Real.pi)*(m:ℝ)*Real.sqrt (∑ i,f' i ^ 2)*Real.sqrt (∑ j,g' j ^ 2) =(1/Real.pi)*(m:ℝ)*(2*(Real.sqrt (∑ i,f' i ^ 2)*Real.sqrt (∑ j,g' j ^ 2))):=by ring
   rw[this];exact mul_le_mul_of_nonneg_left _ff (by positivity [pi_pos])
  _ = (1/Real.pi)*(m:ℝ)*(∑ i,f i ^ 2+∑ j,g j ^ 2):= by rw[yl]
theorem kq {m:ℕ} [NeZero m] (C:Fin m->Fin m->ℝ)
 (hskew:∀ i j,C i j=-C j i) (hbdd:∀ i j,|C i j|<=1)
 (f g:Fin m->ℝ) : |∑ i:Fin m,∑ j:Fin m,f i*C i j*g j| <=(2/Real.pi)*(m:ℝ) *Real.sqrt (∑ i:Fin m,f i ^ 2)*Real.sqrt (∑ j:Fin m,g j ^ 2):=by
 set nf:=Real.sqrt (∑ i:Fin m,f i ^ 2);set ng:=Real.sqrt (∑ j:Fin m,g j ^ 2);by_cases hnf:nf=0
 . have hfz:∀ i,f i=0:=fun i=>by
    have hs0:∑ k,f k ^ 2=0:=by
     have:=sq_sqrt (sum_nonneg fun k (_:k ∈ univ)=>sq_nonneg (f k))
     change nf ^ 2=_ at this;rw[hnf] at this;linarith
    have:=(single_le_sum (fun k _=>sq_nonneg (f k)) (mem_univ i)).trans_eq hs0
    nlinarith
   simp[hfz,hnf]
 . by_cases hng:ng=0
   . have hgz:∀ j,g j=0:=fun j=>by
      have hs0:∑ k,g k ^ 2=0:=by
       have:=sq_sqrt (sum_nonneg fun k (_:k ∈ univ)=>sq_nonneg (g k))
       change ng ^ 2=_ at this;rw[hng] at this;linarith
      have:=(single_le_sum (fun k _=>sq_nonneg (g k)) (mem_univ j)).trans_eq hs0
      nlinarith
     simp[hgz,hng]
   . have rr:0 < nf:=lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hnf)
     have rq:0 < ng:=lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hng);have hs1:∑ i:Fin m,(f i/nf) ^ 2=1:=by
      simp_rw[div_pow,<-sum_div];rw[show nf ^ 2=∑ i:Fin m,f i ^ 2 from sq_sqrt (sum_nonneg fun i _=>sq_nonneg (f i))]
      exact div_self (by
       have:∑ i:Fin m,f i ^ 2=nf ^ 2:=(sq_sqrt (sum_nonneg fun i _=>sq_nonneg (f i))).symm
       linarith [sq_pos_of_pos rr])
     have hs2:∑ j:Fin m,(g j/ng) ^ 2=1:=by
      simp_rw[div_pow,<-sum_div];rw[show ng ^ 2=∑ j:Fin m,g j ^ 2 from sq_sqrt (sum_nonneg fun j _=>sq_nonneg (g j))]
      exact div_self (by
       have:∑ j:Fin m,g j ^ 2=ng ^ 2:=(sq_sqrt (sum_nonneg fun j _=>sq_nonneg (g j))).symm
       linarith [sq_pos_of_pos rq])
     have y2:|∑ i:Fin m,∑ j:Fin m,(f i/nf)*C i j*(g j/ng)|<=(2/Real.pi)*(m:ℝ):=by
      have h:=jn C hskew hbdd (fun i=>f i/nf) (fun j=>g j/ng)
      rw[hs1,hs2] at h;linarith [show (1/Real.pi)*(m:ℝ)*(1+1)=(2/Real.pi)*(m:ℝ) by ring]
     have sx:∑ i:Fin m,∑ j:Fin m,(f i/nf)*C i j*(g j/ng) =(∑ i:Fin m,∑ j:Fin m,f i*C i j*g j)/(nf*ng):=by
      simp_rw[sum_div];refine sum_congr rfl fun i _=>
       sum_congr rfl fun j _=>by ring
     rw[sx,abs_div,abs_of_pos (mul_pos rr rq),div_le_iff₀ (mul_pos rr rq)] at y2;linarith
private noncomputable def ga {n m:ℕ}
 (par:Fin n->Option (Fin n × Bool))
 (pV:Fin n->Fin m->ℝ)
 (pE:Fin n->Fin n->Fin m->Fin m->ℝ)
 (i:Fin n) (f:Fin n->Fin m):ℝ:=
 match par i with
 | none=>pV i (f i)
 | some (p,true)=>if pV p (f p)=0 then 0 else pE p i (f p) (f i)/pV p (f p)
 | some (p,false)=>if pV p (f p)=0 then 0 else pE i p (f i) (f p)/pV p (f p)
private structure bu {n m:ℕ} (par:Fin n->Option (Fin n × Bool))
 (pV:Fin n->Fin m->ℝ)
 (pE:Fin n->Fin n->Fin m->Fin m->ℝ):Prop where
 par_lt:∀ i p d,par i=some (p,d)->p.val < i.val
 pV_nn:∀ i x,0<=pV i x
 pE_nn:∀ u v x y,0<=pE u v x y
 pV_sum:∀ i,∑ x:Fin m,pV i x=1
 pE_fst:∀ i p d,par i=some (p,d)->∀ x,(if d then ∑ y:Fin m,pE p i x y else ∑ y:Fin m,pE i p y x)=pV p x
 pE_snd:∀ i p d,par i=some (p,d)->∀ y,(if d then ∑ x:Fin m,pE p i x y else ∑ x:Fin m,pE i p y x)=pV i y
private noncomputable def bc {n m:ℕ}
 (par:Fin n->Option (Fin n × Bool))
 (pV:Fin n->Fin m->ℝ)
 (pE:Fin n->Fin n->Fin m->Fin m->ℝ)
 (f:Fin n->Fin m):ℝ:=
 ∏ i:Fin n,ga par pV pE i f
lemma bu.step_nn {n m:ℕ} {par:Fin n->Option (Fin n × Bool)}
 {pV:Fin n->Fin m->ℝ} {pE:Fin n->Fin n->Fin m->Fin m->ℝ}
 (hM:bu par pV pE) (i:Fin n) (f:Fin n->Fin m) :0<=ga par pV pE i f:=by
 unfold ga;cases h:par i with
 | none=>exact hM.pV_nn i (f i)
 | some pd=>
  rcases pd with ⟨p,d⟩;cases d <;> dsimp only <;> split_ifs
  . exact le_rfl
  . exact div_nonneg (hM.pE_nn _ _ _ _) (hM.pV_nn _ _)
  . exact le_rfl
  . exact div_nonneg (hM.pE_nn _ _ _ _) (hM.pV_nn _ _)
lemma bu.prob_nn {n m:ℕ} {par:Fin n->Option (Fin n × Bool)}
 {pV:Fin n->Fin m->ℝ} {pE:Fin n->Fin n->Fin m->Fin m->ℝ}
 (hM:bu par pV pE) (f:Fin n->Fin m) :0<=bc par pV pE f:=
 prod_nonneg fun i _=>hM.step_nn i f
lemma bu.init {k m:ℕ} {par:Fin (k+1)->Option (Fin (k+1) × Bool)}
 {pV:Fin (k+1)->Fin m->ℝ} {pE:Fin (k+1)->Fin (k+1)->Fin m->Fin m->ℝ}
 (hM:bu par pV pE) :bu (dk par hM.par_lt)
  (fun i=>pV i.castSucc) (fun u v=>pE u.castSucc v.castSucc) where
 par_lt:=k5 par hM.par_lt
 pV_nn:=fun i x=>hM.pV_nn i.castSucc x
 pE_nn:=fun u v x y=>hM.pE_nn u.castSucc v.castSucc x y
 pV_sum:=fun i=>hM.pV_sum i.castSucc
 pE_fst:=fun i p d h x=>by
  unfold dk at h
  split at h
  . simp at h
  . next p' d' hp=>
    simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;have om:(⟨p'.val,lt_trans (hM.par_lt i.castSucc p' d' hp) i.isLt⟩:Fin k).castSucc=p':=Fin.ext rfl;rw[om];exact hM.pE_fst i.castSucc p' d' hp x
 pE_snd:=fun i p d h y=>by
  unfold dk at h
  split at h
  . simp at h
  . next p' d' hp=>
    simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;have om:(⟨p'.val,lt_trans (hM.par_lt i.castSucc p' d' hp) i.isLt⟩:Fin k).castSucc=p':=Fin.ext rfl;rw[om];exact hM.pE_snd i.castSucc p' d' hp y
lemma f0 {k m:ℕ} {par:Fin (k+1)->Option (Fin (k+1) × Bool)}
 {pV:Fin (k+1)->Fin m->ℝ} {pE:Fin (k+1)->Fin (k+1)->Fin m->Fin m->ℝ}
 (hM:bu par pV pE) (g:Fin k->Fin m) (y:Fin m) :bc par pV pE (Fin.snoc g y) =bc (dk par hM.par_lt) (fun i=>pV i.castSucc)
  (fun u v=>pE u.castSucc v.castSucc) g *ga par pV pE (Fin.last k) (Fin.snoc g y):=by
 unfold bc;rw[Fin.prod_univ_castSucc];congr 1;refine prod_congr rfl fun i _=> ?_
 have ob :(par i.castSucc=none/\dk par hM.par_lt i=none) \/(∃ (p:Fin k) (d:Bool),par i.castSucc=some (p.castSucc,d)/\dk par hM.par_lt i=some (p,d)):=by
  unfold dk;split
  . next h=>exact Or.inl ⟨h,rfl⟩
  . next p d h=>exact Or.inr ⟨⟨p.val,lt_trans (hM.par_lt i.castSucc p d h) i.isLt⟩,d,h,rfl⟩
 unfold ga;rcases ob with ⟨h1,h2⟩|⟨p,d,h1,h2⟩
 . rw[h1,h2];simp[Fin.snoc_castSucc]
 . rw[h1,h2];cases d <;> simp[Fin.snoc_castSucc]
lemma bu.pV_pos_of_mProb_pos {m:ℕ} :∀ {n:ℕ} {par:Fin n->Option (Fin n × Bool)}
 {pV:Fin n->Fin m->ℝ} {pE:Fin n->Fin n->Fin m->Fin m->ℝ},bu par pV pE->∀ (f:Fin n->Fin m),0 < bc par pV pE f->(∀ u:Fin n,0 < pV u (f u)) /\(∀ i p d,par i=some (p,d)->0 < if d then pE p i (f p) (f i) else pE i p (f i) (f p)):=by
 intro n;induction n with
 | zero=>intro _ _ _ _ _ _;exact ⟨fun u=>u.elim0,fun i=>i.elim0⟩
 | succ k ih=>
  intro par pV pE hM f nl;have _ae:f=Fin.snoc (Fin.init f) (f (Fin.last k)):=(Fin.snoc_init_self f).symm;rw[_ae,f0 hM] at nl;have nk:0 < ga par pV pE (Fin.last k) (Fin.snoc (Fin.init f) (f (Fin.last k))):=by
   by_contra hle;push Not at hle
   linarith [mul_nonpos_of_nonneg_of_nonpos (hM.init.prob_nn (Fin.init f)) hle]
  have u9:0 < bc (dk par hM.par_lt) (fun i=>pV i.castSucc)
   (fun u v=>pE u.castSucc v.castSucc) (Fin.init f):=by
   by_contra hle;push Not at hle
   linarith [mul_nonpos_of_nonpos_of_nonneg hle nk.le]
  obtain ⟨ihV,ihE⟩:=ih hM.init (Fin.init f) u9;rw[<-_ae] at nk;have hlV:0 < pV (Fin.last k) (f (Fin.last k)):=by
   unfold ga at nk;cases hp:par (Fin.last k) with
   | none=>simpa [hp] using nk
   | some pd=>
    rcases pd with ⟨p,d⟩;have hlt:=hM.par_lt (Fin.last k) p d hp;have u0:0 < pV p (f p):=by simpa [Fin.init,show (⟨p.val,hlt⟩:Fin k).castSucc=p from Fin.ext rfl] using ihV ⟨p.val,hlt⟩
    cases d <;> simp only[hp,↓reduceIte,u0.ne'] at nk
    . have hEp:=(div_pos_iff_of_pos_right u0).mp nk
      have hle:=single_le_sum (fun x _=>hM.pE_nn (Fin.last k) p (f (Fin.last k)) x) (mem_univ (f p))
      have nt:=hM.pE_snd (Fin.last k) p false hp (f (Fin.last k));simp only[Bool.false_eq_true,↓reduceIte] at nt;linarith
    . have hEp:=(div_pos_iff_of_pos_right u0).mp nk
      have hle:=single_le_sum (fun x _=>hM.pE_nn p (Fin.last k) x (f (Fin.last k))) (mem_univ (f p))
      have nt:=hM.pE_snd (Fin.last k) p true hp (f (Fin.last k));simp only[↓reduceIte] at nt;linarith
  refine ⟨fun u=>Fin.lastCases hlV (fun i=>by simpa [Fin.init] using ihV i) u,?_⟩
  intro i p d hp;refine Fin.lastCases ?_ (fun j=> ?_) i hp
  . intro hp'
    unfold ga at nk;have hlt:=hM.par_lt (Fin.last k) p d hp';have u0:0 < pV p (f p):=by simpa [Fin.init,show (⟨p.val,hlt⟩:Fin k).castSucc=p from Fin.ext rfl] using ihV ⟨p.val,hlt⟩
    cases d <;> simp only[hp',Bool.false_eq_true,↓reduceIte,u0.ne'] at nk ⊢ <;>
     exact (div_pos_iff_of_pos_right u0).mp nk
  . intro hp'
    have rn:=hM.par_lt j.castSucc p d hp';have hpi:dk par hM.par_lt j=some (⟨p.val,lt_trans rn j.isLt⟩,d):=by
     unfold dk;split
     . next h=>rw[hp'] at h;simp at h
     . next p' d' h=>
       rw[hp'] at h;simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;rfl
    simpa [Fin.init,show (⟨p.val,lt_trans rn j.isLt⟩:Fin k).castSucc=p from Fin.ext rfl] using
     ihE j ⟨p.val,lt_trans rn j.isLt⟩ d hpi
lemma bu.sum_and_marginals {m:ℕ} :∀ {n:ℕ} {par:Fin n->Option (Fin n × Bool)}
 {pV:Fin n->Fin m->ℝ} {pE:Fin n->Fin n->Fin m->Fin m->ℝ},bu par pV pE->(∑ f:Fin n->Fin m,bc par pV pE f=1) /\(∀ u:Fin n,a2 (bc par pV pE) u=pV u) /\(∀ i p d,par i=some (p,d)->∀ x y:Fin m,(if d then ay (bc par pV pE) p i x y else ay (bc par pV pE) i p y x) =(if d then pE p i x y else pE i p y x)):=by
 intro n;induction n with
 | zero=>
  intro par pV pE hM;refine ⟨?_,fun u=>u.elim0,fun i=>i.elim0⟩
  rw[sum_eq_single (fun i:Fin 0=>i.elim0)]
  . simp[bc]
  . intro f _ hf;exact (hf (Subsingleton.elim _ _)).elim
  . intro h;exact (h (mem_univ _)).elim
 | succ k ih=>
  intro par pV pE hM;obtain ⟨ihSum,ihV,ihE⟩:=ih hM.init;let l:Fin (k+1):=Fin.last k;let m6:(Fin k->Fin m) × Fin m ≃ (Fin (k+1)->Fin m):=
   { toFun:=fun p=>Fin.snoc p.1 p.2
     invFun:=fun f=>(Fin.init f,f l)
     left_inv:=fun ⟨g,y⟩=>Prod.ext (funext fun i=>by simp[Fin.init,Fin.snoc_castSucc]) (by simp[l])
     right_inv:=fun f=>Fin.snoc_init_self f }
  let pI:=fun g:Fin k->Fin m=>bc (dk par hM.par_lt) (fun i=>pV i.castSucc)
   (fun u v=>pE u.castSucc v.castSucc) g
  have pt:∀ g:Fin k->Fin m,pI g*∑ y:Fin m,ga par pV pE l (Fin.snoc g y)=pI g:=by
   intro g;rcases eq_or_lt_of_le (hM.init.prob_nn g) with hz|hgp
   . rw[show pI g=0 from hz.symm,zero_mul]
   . unfold ga
     cases hp:par l with
     | none=>
      simp only[l];rw[show (∑ y:Fin m,pV (Fin.last k) (Fin.snoc (α:=fun _=>Fin m) g y (Fin.last k))) =∑ y:Fin m,pV (Fin.last k) y from
       sum_congr rfl fun y _=>by rw[Fin.snoc_last]]
      rw[hM.pV_sum,mul_one]
     | some pd=>
      rcases pd with ⟨p,d⟩;have hlt:=hM.par_lt l p d hp;have om:(⟨p.val,hlt⟩:Fin k).castSucc=p:=Fin.ext rfl;have ug:0 < pV p (g ⟨p.val,hlt⟩):=by simpa [om] using (hM.init.pV_pos_of_mProb_pos g hgp).1 ⟨p.val,hlt⟩
      have qu:=hM.pE_fst l p d hp (g ⟨p.val,hlt⟩);have y0:∀ y:Fin m,Fin.snoc (α:=fun _=>Fin m) g y p=g ⟨p.val,hlt⟩:=fun y=>by
       have:=Fin.snoc_castSucc (α:=fun _=>Fin m) y g ⟨p.val,hlt⟩
       simpa only [om] using this
      have y1:∀ y:Fin m,Fin.snoc (α:=fun _=>Fin m) g y l=y:=fun y=>
       Fin.snoc_last (α:=fun _=>Fin m) y g
      cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at qu ⊢ <;>
       simp_rw[y0,y1,if_neg ug.ne'] <;>
       rw[<-sum_div,qu,div_self ug.ne',mul_one]
  have p8:∑ f:Fin (k+1)->Fin m,bc par pV pE f=1:=by
   rw[<-Fintype.sum_equiv m6 (fun p=>bc par pV pE (m6 p)) _ fun _=>rfl,Fintype.sum_prod_type]
   have:∀ g,∑ y:Fin m,bc par pV pE (Fin.snoc g y)=pI g:=fun g=>by
    simp_rw[f0 hM,<-mul_sum];exact pt g
   simpa only [m6,Equiv.coe_fn_mk,this] using ihSum
  have z7:∀ i:Fin k,a2 (bc par pV pE) i.castSucc=pV i.castSucc:=by
   intro i;funext x;unfold a2;rw[<-Fintype.sum_equiv m6 (fun p=>if m6 p i.castSucc=x then bc par pV pE (m6 p) else 0) _ fun _=>rfl,Fintype.sum_prod_type]
   have:∀ g:Fin k->Fin m,(∑ y:Fin m,if Fin.snoc (α:=fun _=>Fin m) g y i.castSucc=x then bc par pV pE (Fin.snoc (α:=fun _=>Fin m) g y) else 0) =if g i=x then pI g else 0:=fun g=>by
    have hsc:∀ y:Fin m,Fin.snoc (α:=fun _=>Fin m) g y i.castSucc=g i:=fun y=>
     Fin.snoc_castSucc (α:=fun _=>Fin m) y g i
    simp_rw[hsc];by_cases h:g i=x
    . simp only[h,↓reduceIte,f0 hM,<-mul_sum];exact pt g
    . simp[h]
   simp_rw[show ∀ (g:Fin k->Fin m) (y:Fin m),(if m6 (g,y) i.castSucc=x then bc par pV pE (m6 (g,y)) else 0) =(if Fin.snoc (α:=fun _=>Fin m) g y i.castSucc=x then bc par pV pE (Fin.snoc (α:=fun _=>Fin m) g y) else 0) from fun _ _=>rfl,this]
   exact congrFun (ihV i) x
  have uq:∀ p d,par l=some (p,d)->∀ x y:Fin m,(if d then ay (bc par pV pE) p l x y else ay (bc par pV pE) l p y x) =(if d then pE p l x y else pE l p y x):=by
   intro p d hp x y;have hlt:=hM.par_lt l p d hp;let pk:Fin k:=⟨p.val,hlt⟩;have om:pk.castSucc=p:=Fin.ext rfl;have xi:(if d then ay (bc par pV pE) p l x y else ay (bc par pV pE) l p y x) =∑ f:Fin (k+1)->Fin m,if f p=x/\f l=y then bc par pV pE f else 0:=by cases d <;> simp[ay,and_comm]
   rw[xi,<-Fintype.sum_equiv m6
    (fun q=>if m6 q p=x/\m6 q l=y then bc par pV pE (m6 q) else 0) _ fun _=>rfl,Fintype.sum_prod_type]
   simp only[m6,Equiv.coe_fn_mk,<-om,Fin.snoc_castSucc,l,Fin.snoc_last];have nj:∀ g:Fin k->Fin m,(if g pk=x then bc par pV pE (Fin.snoc g y) else 0) =(if g pk=x then pI g else 0) *(if pV p x=0 then 0 else (if d then pE p l x y else pE l p y x)/pV p x):=by
    intro g;by_cases hg:g pk=x
    . simp only[hg,↓reduceIte,f0 hM,ga]
      have h1:Fin.snoc (α:=fun _=>Fin m) g y (Fin.last k)=y:=
       Fin.snoc_last (α:=fun _=>Fin m) y g
      have h2:Fin.snoc (α:=fun _=>Fin m) g y p=x:=by
       have:=Fin.snoc_castSucc (α:=fun _=>Fin m) y g pk
       simpa only [om,hg] using this
      rw[show par (Fin.last k)=some (p,d) from hp,h1];cases d <;> simp[h2,pI,l]
    . simp[hg]
   have yn:∑ g:Fin k->Fin m,(if g pk=x then pI g else 0)=pV p x:=by have:=congrFun (ihV pk) x;rw[om] at this;exact this
   trans ∑ g:Fin k->Fin m,(if g pk=x then bc par pV pE (Fin.snoc g y) else 0)
   . refine sum_congr rfl fun g _=> ?_
     by_cases hg:g pk=x <;> simp[hg]
   trans ∑ g:Fin k->Fin m,(if g pk=x then pI g else 0) *(if pV p x=0 then 0 else (if d then pE p l x y else pE l p y x)/pV p x)
   . exact sum_congr rfl fun g _=>by convert nj g
   rw[<-sum_mul,yn];by_cases hz:pV p x=0
   . rw[if_pos hz,hz,zero_mul]
     have hf:=hM.pE_fst l p d hp x;rw[hz] at hf;cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hf ⊢
     . exact (le_antisymm ((single_le_sum (fun z _=>hM.pE_nn l p z x) (mem_univ y)).trans_eq hf)
        (hM.pE_nn l p y x)).symm
     . exact (le_antisymm ((single_le_sum (fun z _=>hM.pE_nn p l x z) (mem_univ y)).trans_eq hf)
        (hM.pE_nn p l x y)).symm
   . rw[if_neg hz];exact mul_div_cancel₀ _ hz
  have z6:a2 (bc par pV pE) l=pV l:=by
   funext y;cases hp:par l with
   | none=>
    unfold a2;rw[<-Fintype.sum_equiv m6 (fun q=>if m6 q l=y then bc par pV pE (m6 q) else 0) _ fun _=>rfl,Fintype.sum_prod_type]
    have yu:∀ g:Fin k->Fin m,bc par pV pE (Fin.snoc (α:=fun _=>Fin m) g y)=pI g*pV l y:=fun g=>by
     rw[f0 hM];unfold ga;rw[show par (Fin.last k)=none from hp,Fin.snoc_last]
    simp only[m6,Equiv.coe_fn_mk];have _a4:∀ g:Fin k->Fin m,(∑ z:Fin m,if Fin.snoc (α:=fun _=>Fin m) g z l=y then bc par pV pE (Fin.snoc g z) else 0) =pI g*pV l y:=fun g=>by
     have zm:∀ z:Fin m,Fin.snoc (α:=fun _=>Fin m) g z l=z:=fun z=>
      Fin.snoc_last (α:=fun _=>Fin m) z g
     simp_rw[zm];rw[sum_ite_eq'];simp only[mem_univ,↓reduceIte];exact yu g
    simp_rw[_a4];rw[<-sum_mul,ihSum,one_mul]
   | some pd=>
    rcases pd with ⟨p,d⟩;have he:=fun x=>uq p d hp x y
    cases d
    . simp only[Bool.false_eq_true,↓reduceIte] at he
      rw[<-du (bc par pV pE) l p y];simp_rw[he]
      simpa using hM.pE_snd l p false hp y
    . simp only[↓reduceIte] at he
      rw[<-eh (bc par pV pE) p l y];simp_rw[he]
      simpa using hM.pE_snd l p true hp y
  refine ⟨p8,fun u=>Fin.lastCases z6 z7 u,?_⟩
  intro i p d hp x y;refine Fin.lastCases ?_ (fun j=> ?_) i hp
  . intro hp';exact uq p d hp' x y
  . intro hp'
    have rn:=hM.par_lt j.castSucc p d hp';let pk:Fin k:=⟨p.val,lt_trans rn j.isLt⟩;have om:pk.castSucc=p:=Fin.ext rfl;have hpi:dk par hM.par_lt j=some (pk,d):=by
     unfold dk;split
     . next h=>rw[hp'] at h;simp at h
     . next p' d' h=>
       rw[hp'] at h;simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;rfl
    have z8:∀ a b:Fin k,ay (bc par pV pE) a.castSucc b.castSucc=ay pI a b:=by
     intro a b;funext u v;unfold ay;rw[<-Fintype.sum_equiv m6
      (fun q=>if m6 q a.castSucc=u/\m6 q b.castSucc=v then bc par pV pE (m6 q) else 0)
      _ fun _=>rfl,Fintype.sum_prod_type]
     refine sum_congr rfl fun g _=> ?_
     simp only[m6,Equiv.coe_fn_mk,Fin.snoc_castSucc];by_cases h:g a=u/\g b=v
     . simp only[h.1,h.2,and_self,↓reduceIte]
       simp_rw[f0 hM];rw[<-mul_sum];exact pt g
     . simp[h]
    have _ef:=ihE j pk d hpi x y;cases d <;> (simp only[Bool.false_eq_true,↓reduceIte] at _ef ⊢;rw[<-om,z8];exact _ef)
lemma bu.expected_log_ratio {n m:ℕ} [NeZero m]
 {par:Fin n->Option (Fin n × Bool)}
 {pV:Fin n->Fin m->ℝ} {pE:Fin n->Fin n->Fin m->Fin m->ℝ}
 (hM:bu par pV pE)
 (T:FracTourn m)
 (oj:∀ i p d,par i=some (p,d)->∀ x y,0 < (if d then pE p i x y else pE i p y x)->0 < (if d then T.A x y else T.A y x)) :∑ f:Fin n->Fin m,bc par pV pE f *log (ag (aa par) T f/bc par pV pE f) =∑ i:Fin n,match par i with
  | none=>ent (pV i)
  | some (p,true)=>
   (∑ xy:Fin m × Fin m,pE p i xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE p i xy.1 xy.2)-ent (pV p)
  | some (p,false)=>
   (∑ xy:Fin m × Fin m,pE i p xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE i p xy.1 xy.2)-ent (pV p):=by
 obtain ⟨_,hmargV,hmargE⟩:=hM.sum_and_marginals;have ov:∀ f:Fin n->Fin m,bc par pV pE f*log (ag (aa par) T f/bc par pV pE f) =∑ i:Fin n,bc par pV pE f*log (ao par T i f/ga par pV pE i f):=by
  intro f;rcases eq_or_lt_of_le (hM.prob_nn f) with hz|nl
  . simp[<-hz]
  . obtain ⟨hpVpos,hpEpos⟩:=hM.pV_pos_of_mProb_pos f nl
    rw[a8 par hM.par_lt T f,bc,<-prod_div_distrib,log_prod]
    . rw[mul_sum]
    . intro i _
      apply div_ne_zero
      . unfold ao
        cases hp:par i with
        | none=>exact one_ne_zero
        | some pd=>
         rcases pd with ⟨p,d⟩;have hA:=oj i p d hp (f p) (f i) (hpEpos i p d hp);cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hA ⊢ <;> exact hA.ne'
      . unfold ga
        cases hp:par i with
        | none=>exact (hpVpos i).ne'
        | some pd=>
         rcases pd with ⟨p,d⟩;have hE:=hpEpos i p d hp;have hVp:=(hpVpos p).ne';cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hE ⊢ <;>
          (rw[if_neg hVp];exact div_ne_zero hE.ne' hVp)
 simp_rw[ov];rw[sum_comm];refine sum_congr rfl fun i _=> ?_
 have _fc:∀ (u:Fin n) (g:Fin m->ℝ),∑ f:Fin n->Fin m,bc par pV pE f*g (f u)=∑ x:Fin m,pV u x*g x:=by
  intro u g
  calc
   ∑ f,bc par pV pE f*g (f u)
    = ∑ f,∑ x:Fin m,if f u=x then bc par pV pE f*g x else 0:=
     sum_congr rfl fun f _=>by simp
   _ = ∑ x:Fin m,a2 (bc par pV pE) u x*g x:= by
    rw[sum_comm];refine sum_congr rfl fun x _=> ?_
    unfold a2;rw[sum_mul];refine sum_congr rfl fun f _=>by split_ifs <;> ring
   _ = ∑ x:Fin m,pV u x*g x:= by rw[hmargV u]
 have _fd:∀ (p:Fin n) (d:Bool),par i=some (p,d)->∀ (g:Fin m->Fin m->ℝ),∑ f:Fin n->Fin m,bc par pV pE f*g (f p) (f i) =∑ xy:Fin m × Fin m,(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1)*g xy.1 xy.2:=by
  intro p d hp g
  calc
   ∑ f,bc par pV pE f*g (f p) (f i)
    = ∑ f,∑ xy:Fin m × Fin m,if f p=xy.1/\f i=xy.2 then bc par pV pE f*g xy.1 xy.2 else 0:=
     sum_congr rfl fun f _=>by
      rw[Fintype.sum_prod_type];simp[ite_and]
   _ = ∑ xy:Fin m × Fin m,(if d then ay (bc par pV pE) p i xy.1 xy.2
    else ay (bc par pV pE) i p xy.2 xy.1)*g xy.1 xy.2:=by
    rw[sum_comm];refine sum_congr rfl fun xy _=> ?_
    cases d
    . simp only[ay,Bool.false_eq_true,↓reduceIte,sum_mul]
      refine sum_congr rfl fun f _=>by simp only[and_comm];split_ifs <;> ring
    . simp only[ay,↓reduceIte,sum_mul]
      refine sum_congr rfl fun f _=>by split_ifs <;> ring
   _ = _:=sum_congr rfl fun xy _=>by rw[hmargE i p d hp xy.1 xy.2]
 cases hp:par i with
 | none=>
  simp_rw[ao,ga,hp]
  simpa [ent] using _fc i (fun x=>log (1/pV i x))
 | some pd=>
  rcases pd with ⟨p,d⟩;have rl:∀ f:Fin n->Fin m,bc par pV pE f*log (ao par T i f/ga par pV pE i f) =bc par pV pE f*log ((if d then T.A (f p) (f i) else T.A (f i) (f p))*pV p (f p) /
   (if d then pE p i (f p) (f i) else pE i p (f i) (f p))):=by
   intro f;rcases eq_or_lt_of_le (hM.prob_nn f) with hz|nl
   . simp[<-hz]
   . obtain ⟨hpVpos,_⟩:=hM.pV_pos_of_mProb_pos f nl
     have hVp:=(hpVpos p).ne';unfold ao ga;rw[hp];cases d <;> simp only[Bool.false_eq_true,↓reduceIte,hVp] <;> congr 2 <;> field_simp[hVp]
  simp_rw[rl];rw[_fd p d hp (fun x y=>log ((if d then T.A x y else T.A y x)*pV p x /
   (if d then pE p i x y else pE i p y x)))]
  have nr:∑ xy:Fin m × Fin m,(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1) *log ((if d then T.A xy.1 xy.2 else T.A xy.2 xy.1)*pV p xy.1 /
   (if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1)) =(∑ xy:Fin m × Fin m,(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1) *log (if d then T.A xy.1 xy.2 else T.A xy.2 xy.1)) +(∑ xy:Fin m × Fin m,(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1) *log (1/(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1))) -
   (∑ xy:Fin m × Fin m,(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1) *log (1/pV p xy.1)):=by
   rw[<-sum_add_distrib,<-sum_sub_distrib];refine sum_congr rfl fun xy _=> ?_
   set e:=if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1 with he_def;set a:=if d then T.A xy.1 xy.2 else T.A xy.2 xy.1 with ha_def;have _er:0<=e:=by rw[he_def];cases d <;> exact hM.pE_nn _ _ _ _
   rcases eq_or_lt_of_le _er with hz|hep
   . simp[<-hz]
   . have hap:0 < a:=oj i p d hp xy.1 xy.2 hep
     have hVp:0 < pV p xy.1:=by
      have qu:=hM.pE_fst i p d hp xy.1;rw[<-qu];cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at he_def ⊢
      . exact lt_of_lt_of_le hep (he_def ▸ single_le_sum (fun z _=>hM.pE_nn i p z xy.1) (mem_univ xy.2))
      . exact lt_of_lt_of_le hep (he_def ▸ single_le_sum (fun z _=>hM.pE_nn p i xy.1 z) (mem_univ xy.2))
     rw[log_div (mul_pos hap hVp).ne' hep.ne',log_mul hap.ne' hVp.ne',one_div,one_div,log_inv,log_inv];ring
  rw[nr];have z5:∑ xy:Fin m × Fin m,(if d then pE p i xy.1 xy.2 else pE i p xy.2 xy.1) *log (1/pV p xy.1)=ent (pV p):=by
   rw[Fintype.sum_prod_type];unfold ent;refine sum_congr rfl fun x _=> ?_
   dsimp only;rw[<-sum_mul];have qu:=hM.pE_fst i p d hp x;cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at qu ⊢ <;> rw[qu]
  rw[z5];cases d
  . simp only[Bool.false_eq_true,↓reduceIte]
    have hs1:∑ xy:Fin m × Fin m,pE i p xy.2 xy.1*log (T.A xy.2 xy.1) =∑ xy:Fin m × Fin m,pE i p xy.1 xy.2*log (T.A xy.1 xy.2):=
     Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _=>rfl
    have hs2:∑ xy:Fin m × Fin m,pE i p xy.2 xy.1*log (1/pE i p xy.2 xy.1) =ent (fun xy:Fin m × Fin m=>pE i p xy.1 xy.2):=
     Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _=>rfl
    rw[hs1,hs2]
  . simp[ent]
private noncomputable def bm {n:ℕ} (par:Fin n->Option (Fin n × Bool)) (v:Fin n):ℕ:=
 (if (par v).isSome then 1 else 0) +(univ.filter fun i:Fin n=>match par i with|some (p,_)=>p=v|none=>False).card
lemma er {nF nH:ℕ}
 (parF:Fin nF->Option (Fin nF × Bool)) (φ:Fin nF->Fin nH) (g:Fin nH->ℝ) :(∑ i:Fin nF,match parF i with
  | none=>g (φ i)
  | some (p,_)=>- g (φ p)) =∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),((1:ℝ)-(bm parF u:ℝ)))*g v:=by
 have h1:∀ u:Fin nF,((1:ℝ)-(bm parF u:ℝ)) =(if (parF u).isSome then (0:ℝ) else 1) -
  ((univ.filter fun i:Fin nF=>match parF i with|some (p,_)=>p=u|none=>False).card:ℝ):=by
  intro u;unfold bm;cases parF u <;> simp
 simp_rw[h1,sum_sub_distrib,sub_mul];rw[sum_sub_distrib];have _bh:∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),if (parF u).isSome then (0:ℝ) else 1)*g v =∑ i:Fin nF,if (parF i).isSome then 0 else g (φ i):=by
  calc
   ∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),if (parF u).isSome then (0:ℝ) else 1)*g v
    = ∑ v:Fin nH,∑ u:Fin nF,if φ u=v then (if (parF u).isSome then 0 else g v) else 0:= by
     refine sum_congr rfl fun v _=> ?_
     rw[sum_mul,sum_filter];refine sum_congr rfl fun u _=>by split_ifs <;> ring
   _ = ∑ u:Fin nF,if (parF u).isSome then 0 else g (φ u):= by rw[sum_comm];refine sum_congr rfl fun u _=>by simp
 have hch:∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),((univ.filter fun i:Fin nF=>match parF i with|some (p,_)=>p=u|none=>False).card:ℝ))*g v =∑ i:Fin nF,match parF i with|none=>0|some (p,_)=>g (φ p):=by
  calc
   ∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),((univ.filter fun i:Fin nF=>match parF i with|some (p,_)=>p=u|none=>False).card:ℝ))*g v
    = ∑ v:Fin nH,∑ i:Fin nF,match parF i with
     | none=>0
     | some (p,_)=>if φ p=v then g v else 0:=by
     refine sum_congr rfl fun v _=> ?_
     rw[sum_mul,sum_filter]
     calc
      ∑ u:Fin nF,(if φ u=v then ((univ.filter fun i:Fin nF=>
       match parF i with|some (p,_)=>p=u|none=>False).card:ℝ)*g v else 0)
       = ∑ u:Fin nF,∑ i:Fin nF,match parF i with
        | none=>0
        | some (p,_)=>if p=u/\φ u=v then g v else 0:=by
        refine sum_congr rfl fun u _=> ?_
        by_cases hu:φ u=v
        . simp only[hu,↓reduceIte,and_true,card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
          refine sum_congr rfl fun i _=>by cases parF i <;> simp
        . simp only[hu,↓reduceIte,and_false]
          exact (sum_eq_zero fun i _=>by cases parF i <;> simp).symm
      _ = ∑ i:Fin nF,match parF i with
       | none=>0
       | some (p,_)=>if φ p=v then g v else 0:=by
       rw[sum_comm];refine sum_congr rfl fun i _=> ?_
       cases parF i with
       | none=>simp
       | some pd=>rcases pd with ⟨p,d⟩;simp[ite_and]
   _ = ∑ i:Fin nF,match parF i with|none=>0|some (p,_)=>g (φ p):= by rw[sum_comm];refine sum_congr rfl fun i _=>by cases parF i <;> simp
 rw[_bh,hch,<-sum_sub_distrib];refine sum_congr rfl fun i _=>by cases parF i <;> simp
private def av (ls:List ℕ):ℕ:=ls.length+2+ls.sum
private def lc (ls:List ℕ):ℕ:=ls.length+1+ls.sum
private def bt (ls:List ℕ):ℕ->Bool
 | 0=>true
 | i+1=>
  match ls[i]? with
  | none=>bt ls i
  | some s=>if s % 2=0 then bt ls i else !(bt ls i)
private def ma (ls:List ℕ):ℕ->ℕ
 | 0=>0
 | i+1=>ma ls i+(ls[i]?.getD 0)
private def ap:List ℕ->ℕ->ℕ->ℕ × ℕ
 | [],_,acc=>(acc,0)
 | s :: rest,t,acc=>
  if t < s then (acc,t) else ap rest (t-s) (acc+1)
private def a1 (ls:List ℕ) (t:ℕ):ℕ × ℕ:=
 ap ls t 0
lemma g5:∀ (ls:List ℕ) (t acc:ℕ),t < ls.sum->(ap ls t acc).1 < acc+ls.length
 | [],t,_,ht=>by simp at ht
 | s :: rest,t,acc,ht=>by
  unfold ap;split_ifs with h
  . simp
  . have ht':t-s < rest.sum:=by simp[List.sum_cons] at ht;omega
    have ih:=g5 rest (t-s) (acc+1) ht';simp;omega
lemma cm (ls:List ℕ) (t:ℕ) (ht:t < ls.sum) :(a1 ls t).1 < ls.length:=by simpa [a1] using g5 ls t 0 ht
private def aw (ls:List ℕ) (i:Fin (av ls)):Option (Fin (av ls) × Bool):=
 if h0:i.val=0 then
  none
 else if hsp:i.val < ls.length+2 then
  some (⟨i.val-1,by unfold av;omega⟩,bt ls (i.val-1))
 else
  let t:=i.val-(ls.length+2);have ht:t < ls.sum:=by have hi:=i.isLt;unfold av at hi;omega
  let own:=a1 ls t;let p:Fin (av ls):=⟨own.1+1,by
   have _h7:own.1 < ls.length:=cm ls t ht;unfold av;omega⟩
  let _ab:=bt ls own.1;let yf:=if own.2 % 2=0 then _ab else !_ab
  some (p,yf)
lemma fg (ls:List ℕ):∀ i p d,aw ls i=some (p,d)->p.val < i.val:=by
 intro i p d h;unfold aw at h;by_cases h0:i.val=0
 . rw[dif_pos h0] at h;simp at h
 . rw[dif_neg h0] at h
   by_cases hsp:i.val < ls.length+2
   . rw[dif_pos hsp] at h
     simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;dsimp only;omega
   . rw[dif_neg hsp] at h
     simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;have ht:i.val-(ls.length+2) < ls.sum:=by have:=i.isLt;unfold av at this;omega
     have hlt:=cm ls (i.val-(ls.length+2)) ht;dsimp only;omega
lemma gi:∀ (ls:List ℕ) (j acc:ℕ) (hj:j < ls.length),(univ.filter fun t:Fin ls.sum=>
 (ap ls t.val acc).1=acc+j/\(ap ls t.val acc).2 % 2=0).card =(ls[j]+1)/2 /\(univ.filter fun t:Fin ls.sum=>
 (ap ls t.val acc).1=acc+j/\(ap ls t.val acc).2 % 2=1).card =ls[j]/2:=by
 intro ls;induction ls with
 | nil=>intro j acc hj;simp at hj
 | cons s rest ih=>
  intro j acc hj;cases j with
  | zero=>
   simp only[Nat.add_zero,List.getElem_cons_zero];have _b9:∀ (l:List ℕ) (x a:ℕ),a<=(ap l x a).1:=by
    intro l;induction l with
    | nil=>intro x a;simp[ap]
    | cons s' r' ihr=>
     intro x a;unfold ap;split_ifs
     . exact le_rfl
     . exact le_trans (Nat.le_succ a) (ihr _ _)
   have uf:∀ (r:ℕ) (hr:r<=1),((range s).filter fun k=>k % 2=r).card =if r=0 then (s+1)/2 else s/2:=by
    intro r hr;clear ih hj _b9;induction s with
    | zero=>simp
    | succ s' ihs=>
     rw[range_add_one,filter_insert];split_ifs with h1 h2 h3
     . rw[card_insert_of_notMem (by simp),ihs];simp only[if_pos h2];omega
     . rw[card_insert_of_notMem (by simp),ihs];simp only[if_neg h2];omega
     . rw[ihs];simp only[if_pos h3];omega
     . rw[ihs];simp only[if_neg h3];omega
   constructor
   . rw[show (s+1)/2=if (0:ℕ)=0 then (s+1)/2 else s/2 by simp,<-uf 0 (by omega)]
     refine card_bij (fun (t:Fin (s :: rest).sum) _=>t.val) ?_ ?_ ?_
     . intro t ht
       simp only[mem_filter,mem_univ,true_and] at ht;unfold ap at ht;have hlt:t.val < s:=by by_contra hge;rw[if_neg hge] at ht;have:=_b9 rest (t.val-s) (acc+1);omega
       rw[if_pos hlt] at ht;exact mem_filter.mpr ⟨mem_range.mpr hlt,ht.2⟩
     . intro a _ b _ h;exact Fin.ext h
     . intro k hk
       rcases mem_filter.mp hk with ⟨hk1,hk2⟩;have hlt:=mem_range.mp hk1;refine ⟨⟨k,by simp[List.sum_cons];omega⟩,?_,rfl⟩
       simp only[mem_filter,mem_univ,true_and];unfold ap;rw[if_pos hlt];exact ⟨rfl,hk2⟩
   . rw[show s/2=if (1:ℕ)=0 then (s+1)/2 else s/2 by simp,<-uf 1 (by omega)]
     refine card_bij (fun (t:Fin (s :: rest).sum) _=>t.val) ?_ ?_ ?_
     . intro t ht
       simp only[mem_filter,mem_univ,true_and] at ht;unfold ap at ht;have hlt:t.val < s:=by by_contra hge;rw[if_neg hge] at ht;have:=_b9 rest (t.val-s) (acc+1);omega
       rw[if_pos hlt] at ht;exact mem_filter.mpr ⟨mem_range.mpr hlt,ht.2⟩
     . intro a _ b _ h;exact Fin.ext h
     . intro k hk
       rcases mem_filter.mp hk with ⟨hk1,hk2⟩;have hlt:=mem_range.mp hk1;refine ⟨⟨k,by simp[List.sum_cons];omega⟩,?_,rfl⟩
       simp only[mem_filter,mem_univ,true_and];unfold ap;rw[if_pos hlt];exact ⟨rfl,hk2⟩
  | succ j'=>
   have hj':j' < rest.length:=by simpa using hj
   have ⟨ih0,ih1⟩:=ih j' (acc+1) hj';simp only[List.getElem_cons_succ];constructor
   . rw[<-ih0]
     refine card_bij (fun t ht=>
      ⟨t.val-s,by
       simp only[mem_filter,mem_univ,true_and] at ht;unfold ap at ht;have hge:¬ (t.val < s):=fun h=>by rw[if_pos h] at ht;omega
       have:=t.isLt;simp[List.sum_cons] at this;omega⟩) ?_ ?_ ?_
     . intro t ht
       simp only[mem_filter,mem_univ,true_and] at ht ⊢;unfold ap at ht;have hge:¬ (t.val < s):=fun h=>by rw[if_pos h] at ht;omega
       rw[if_neg hge] at ht;exact ⟨by omega,ht.2⟩
     . intro a ha b hb heq
       simp only[mem_filter,mem_univ,true_and] at ha hb;unfold ap at ha hb;have hna:¬ (a.val < s):=fun h=>by rw[if_pos h] at ha;omega
       have hnb:¬ (b.val < s):=fun h=>by rw[if_pos h] at hb;omega
       have hv:a.val-s=b.val-s:=congrArg Fin.val heq;exact Fin.ext (by omega)
     . intro t ht
       simp only[mem_filter,mem_univ,true_and] at ht;refine ⟨⟨t.val+s,by have:=t.isLt;simp[List.sum_cons];omega⟩,?_,Fin.ext (by dsimp only;omega)⟩
       simp only[mem_filter,mem_univ,true_and];unfold ap;rw[if_neg (show ¬ (t.val+s < s) by omega),Nat.add_sub_cancel,show acc+(j'+1)=acc+1+j' by omega]
       exact ht
   . rw[<-ih1]
     refine card_bij (fun t ht=>
      ⟨t.val-s,by
       simp only[mem_filter,mem_univ,true_and] at ht;unfold ap at ht;have hge:¬ (t.val < s):=fun h=>by rw[if_pos h] at ht;omega
       have:=t.isLt;simp[List.sum_cons] at this;omega⟩) ?_ ?_ ?_
     . intro t ht
       simp only[mem_filter,mem_univ,true_and] at ht ⊢;unfold ap at ht;have hge:¬ (t.val < s):=fun h=>by rw[if_pos h] at ht;omega
       rw[if_neg hge] at ht;exact ⟨by omega,ht.2⟩
     . intro a ha b hb heq
       simp only[mem_filter,mem_univ,true_and] at ha hb;unfold ap at ha hb;have hna:¬ (a.val < s):=fun h=>by rw[if_pos h] at ha;omega
       have hnb:¬ (b.val < s):=fun h=>by rw[if_pos h] at hb;omega
       have hv:a.val-s=b.val-s:=congrArg Fin.val heq;exact Fin.ext (by omega)
     . intro t ht
       simp only[mem_filter,mem_univ,true_and] at ht;refine ⟨⟨t.val+s,by have:=t.isLt;simp[List.sum_cons];omega⟩,?_,Fin.ext (by dsimp only;omega)⟩
       simp only[mem_filter,mem_univ,true_and];unfold ap;rw[if_neg (show ¬ (t.val+s < s) by omega),Nat.add_sub_cancel,show acc+(j'+1)=acc+1+j' by omega]
       exact ht
lemma gk {n m:ℕ} [NeZero m]
 (q:(Fin n->Fin m)->ℝ) (hq:∀ f,0<=q f)
 (T:FracTourn m) (u v:Fin n) (isOut:Bool)
 (hsupp:∀ x y,0 < (if isOut then ay q u v x y else ay q v u y x)->0 < (if isOut then T.A x y else T.A y x)) :(∑ f:Fin n->Fin m,q f*log (if isOut then T.A (f u) (f v) else T.A (f v) (f u))) +((if isOut then ent (fun xy:Fin m × Fin m=>ay q u v xy.1 xy.2)
  else ent (fun xy:Fin m × Fin m=>ay q v u xy.1 xy.2))-ent (a2 q u)) <=∑ x:Fin m,a2 q u x*log (if isOut then T.outDeg x else T.inDeg x):=by
 let p:Fin m × Fin m->ℝ:=fun xy=>if isOut then ay q u v xy.1 xy.2 else ay q v u xy.2 xy.1
 let A:Fin m × Fin m->ℝ:=fun xy=>if isOut then T.A xy.1 xy.2 else T.A xy.2 xy.1
 have _dr:∀ xy,0<=p xy:=fun xy=>by cases isOut <;> exact fj hq _ _ _ _
 have s9:∀ xy,0<=A xy:=fun xy=>by cases isOut <;> exact T.nonneg _ _
 have hp1:(fun x=>∑ y:Fin m,p (x,y))=a2 q u:=by funext x;cases isOut <;> simp[p,eh,du]
 have hcg:=js p A _dr s9 (fun xy=>hsupp xy.1 xy.2)
 rw[hp1] at hcg;have _bx:(∑ f,q f*log (if isOut then T.A (f u) (f v) else T.A (f v) (f u))) =∑ x:Fin m,∑ y:Fin m,p (x,y)*log (A (x,y)):=by
  calc
   ∑ f,q f*log (if isOut then T.A (f u) (f v) else T.A (f v) (f u))
    = ∑ f,∑ x:Fin m,∑ y:Fin m,if f u=x/\f v=y then q f*log (A (x,y)) else 0:=
     sum_congr rfl fun f _=>by
      rw[sum_eq_single (f u)]
      . rw[sum_eq_single (f v)]
        . simp[A]
        . intro y _ hy;simp[hy.symm]
        . intro h;exact (h (mem_univ _)).elim
      . intro x _ hx;exact sum_eq_zero fun y _=>by simp[hx.symm]
      . intro h;exact (h (mem_univ _)).elim
   _ = ∑ x:Fin m,∑ y:Fin m,p (x,y)*log (A (x,y)):= by
    rw[sum_comm];refine sum_congr rfl fun x _=> ?_
    rw[sum_comm];refine sum_congr rfl fun y _=> ?_
    cases isOut
    . simp only[p,ay,Bool.false_eq_true,↓reduceIte,sum_mul]
      refine sum_congr rfl fun f _=>by simp only[and_comm];split_ifs <;> ring
    . simp only[p,ay,↓reduceIte,sum_mul]
      refine sum_congr rfl fun f _=>by split_ifs <;> ring
 have _cd:ent p=if isOut then ent (fun xy:Fin m × Fin m=>ay q u v xy.1 xy.2)
  else ent (fun xy:Fin m × Fin m=>ay q v u xy.1 xy.2):=by
  cases isOut
  . simp only[Bool.false_eq_true,↓reduceIte,p,ent]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _=>rfl
  . simp[p]
 have _hc:∀ x,(∑ y:Fin m,A (x,y))=if isOut then T.outDeg x else T.inDeg x:=fun x=>by
  cases isOut <;> rfl
 rw[_bx];dsimp only at hcg;have _e3:∑ x:Fin m,∑ y:Fin m,p (x,y)*log (A (x,y))+(ent p-ent (a2 q u)) <=∑ x:Fin m,a2 q u x*log (if isOut then T.outDeg x else T.inDeg x):=by simpa only [_hc] using hcg
 rw[_cd] at _e3;exact _e3
theorem gg (ls:List ℕ):ak (aa (aw ls)):=by
 rw[aq];intro m hm T;set n:=av ls;set e:=lc ls;have _es:(digraphEdgeFinset (aa (aw ls))).card=e:=by
  rw[a9 (aw ls) (fg ls)];unfold cx;have _em:(univ.filter fun i:Fin n=>(aw ls i).isSome) =univ.erase ⟨0,by unfold n av;omega⟩:=by ext i;simp only[mem_filter,mem_univ,true_and,mem_erase,ne_eq,Fin.ext_iff];unfold aw;split_ifs with h0 hsp <;> simp[h0]
  rw[_em,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];dsimp only[n,e];unfold av lc;omega
 rw[_es,Fintype.card_fin];set Z:=ae (aa (aw ls)) T;rcases eq_or_lt_of_le (b8 (aa (aw ls)) T) with hz|hZ_pos
 . rw[show Z=0 from hz.symm];positivity
 let q:(Fin n->Fin m)->ℝ:=fun f=>ag (aa (aw ls)) T f/Z
 have pf:∀ f,0<=q f:=fun f=>div_nonneg (b7 _ T f) hZ_pos.le
 have ti:∑ f,q f=1:=by simp only[q,<-sum_div];exact div_self hZ_pos.ne'
 have pr:∀ i p d,aw ls i=some (p,d)->∀ x y,0 < (if d then ay q p i x y else ay q i p y x)->0 < (if d then T.A x y else T.A y x):=by
  intro i p d hp x y hmp;cases d
  . simp only[Bool.false_eq_true,↓reduceIte] at hmp ⊢
    have n5:(aa (aw ls)).Adj i p:=by simp[aa,hp]
    have rm:∃ f:Fin n->Fin m,0 < (if f i=y/\f p=x then q f else 0):=by
     by_contra od;push Not at od
     have h0:=sum_nonpos fun f (_:f ∈ univ)=>od f
     unfold ay at hmp;linarith
    obtain ⟨f,hf⟩:=rm;split_ifs at hf with hfeq
    . have hw:0 < ag (aa (aw ls)) T f:=(div_pos_iff_of_pos_right hZ_pos).mp hf
      by_contra hle;push Not at hle
      have hAz:T.A y x=0:=le_antisymm hle (T.nonneg _ _);have nc:(i,p) ∈ digraphEdgeFinset (aa (aw ls)):=mem_digraphEdgeFinset.mpr n5;have _bn:ag (aa (aw ls)) T f=0:=
       prod_eq_zero nc (by rw[hfeq.1,hfeq.2];exact hAz)
      linarith
    . linarith
  . simp only[↓reduceIte] at hmp ⊢
    have n5:(aa (aw ls)).Adj p i:=by simp[aa,hp]
    have rm:∃ f:Fin n->Fin m,0 < (if f p=x/\f i=y then q f else 0):=by
     by_contra od;push Not at od
     have h0:=sum_nonpos fun f (_:f ∈ univ)=>od f
     unfold ay at hmp;linarith
    obtain ⟨f,hf⟩:=rm;split_ifs at hf with hfeq
    . have hw:0 < ag (aa (aw ls)) T f:=(div_pos_iff_of_pos_right hZ_pos).mp hf
      by_contra hle;push Not at hle
      have hAz:T.A x y=0:=le_antisymm hle (T.nonneg _ _);have nc:(p,i) ∈ digraphEdgeFinset (aa (aw ls)):=mem_digraphEdgeFinset.mpr n5;have _bn:ag (aa (aw ls)) T f=0:=
       prod_eq_zero nc (by rw[hfeq.1,hfeq.2];exact hAz)
      linarith
    . linarith
 have _ea:log Z =∑ i:Fin n,match aw ls i with
  | none=>ent (a2 q i)
  | some (p,true)=>
   (∑ f,q f*log (T.A (f p) (f i))) +ent (fun xy:Fin m × Fin m=>ay q p i xy.1 xy.2)-ent (a2 q p)
  | some (p,false)=>
   (∑ f,q f*log (T.A (f i) (f p))) +ent (fun xy:Fin m × Fin m=>ay q i p xy.1 xy.2)-ent (a2 q p):=by
  have _g7:=g9 (aw ls) (fg ls) T hZ_pos;have w3:(∑ f,q f*log (ag (aa (aw ls)) T f)) =∑ i:Fin n,∑ f,q f*log (ao (aw ls) T i f):=by
   rw[sum_comm];refine sum_congr rfl fun f _=> ?_
   rcases eq_or_lt_of_le (pf f) with h0|hp
   . simp[<-h0]
   . have hwp:0 < ag (aa (aw ls)) T f:=(div_pos_iff_of_pos_right hZ_pos).mp hp
     rw[<-mul_sum,<-log_prod,a8 (aw ls) (fg ls) T f];intro i _ h0;have:=prod_eq_zero (f:=fun j=>ao (aw ls) T j f) (mem_univ i) h0
     rw[a8 (aw ls) (fg ls) T f] at hwp;linarith
  have _fb:log Z=(∑ f,q f*log (ag (aa (aw ls)) T f))+ent q:=by
   unfold ent;rw[<-sum_add_distrib]
   calc
    log Z=∑ f,q f*log Z:=by rw[<-sum_mul,ti,one_mul]
    _ = ∑ f,(q f*log (ag (aa (aw ls)) T f)+q f*log (1/q f)):= by
     refine sum_congr rfl fun f _=> ?_
     rcases eq_or_lt_of_le (pf f) with h0|hp
     . simp[<-h0]
     . have hwp:0 < ag (aa (aw ls)) T f:=(div_pos_iff_of_pos_right hZ_pos).mp hp
       rw[<-mul_add,<-log_mul hwp.ne' (one_div_pos.mpr hp).ne'];have:ag (aa (aw ls)) T f*(1/q f)=Z:=by simp only[q];field_simp[hwp.ne',hZ_pos.ne']
       rw[this]
  rw[_fb,w3,_g7,<-sum_add_distrib];refine sum_congr rfl fun i _=> ?_
  cases hp:aw ls i with
  | none=>simp[ao,hp];rfl
  | some pd=>rcases pd with ⟨p,d⟩;cases d <;> simp[ao,hp] <;> ring
 let m5:Fin n->ℝ:=fun i=>
  match aw ls i with
  | none=>0
  | some (p,true)=>(∑ f,q f*log (T.A (f p) (f i))) +ent (fun xy:Fin m × Fin m=>ay q p i xy.1 xy.2)
  | some (p,false)=>(∑ f,q f*log (T.A (f i) (f p))) +ent (fun xy:Fin m × Fin m=>ay q i p xy.1 xy.2)
 let m8:Fin n->ℝ:=fun v=>ent (a2 q v)
 let sp:(j:ℕ)->j < ls.length+2->Fin n:=fun j hj=>⟨j,by unfold n av;omega⟩
 have pn:∀ i p d,aw ls i=some (p,d)->m5 i<=log ((m:ℝ) ^ 2/2):=by
  intro i p d hp;have _a9:∑ xy:Fin m × Fin m,T.A xy.1 xy.2=(m:ℝ) ^ 2/2:=T.sum_A_eq;have u5:∑ xy:Fin m × Fin m,ay q (if d then p else i) (if d then i else p) xy.1 xy.2=1:=by rw[Fintype.sum_prod_type];simp_rw[du,gq,ti]
  have _fn:m5 i=(∑ xy:Fin m × Fin m,ay q (if d then p else i) (if d then i else p) xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>ay q (if d then p else i) (if d then i else p) xy.1 xy.2):=by
   unfold m5;rw[hp];cases d <;> simp only[Bool.false_eq_true,↓reduceIte]
   . congr 1
     calc
      ∑ f,q f*log (T.A (f i) (f p))
       = ∑ f,∑ xy:Fin m × Fin m,if f i=xy.1/\f p=xy.2 then q f*log (T.A xy.1 xy.2) else 0:=
        sum_congr rfl fun f _=>by rw[Fintype.sum_prod_type];simp[ite_and]
      _ = ∑ xy:Fin m × Fin m,ay q i p xy.1 xy.2*log (T.A xy.1 xy.2):= by
       rw[sum_comm];refine sum_congr rfl fun xy _=> ?_
       unfold ay;rw[sum_mul];refine sum_congr rfl fun f _=>by split_ifs <;> ring
   . congr 1
     calc
      ∑ f,q f*log (T.A (f p) (f i))
       = ∑ f,∑ xy:Fin m × Fin m,if f p=xy.1/\f i=xy.2 then q f*log (T.A xy.1 xy.2) else 0:=
        sum_congr rfl fun f _=>by rw[Fintype.sum_prod_type];simp[ite_and]
      _ = ∑ xy:Fin m × Fin m,ay q p i xy.1 xy.2*log (T.A xy.1 xy.2):= by
       rw[sum_comm];refine sum_congr rfl fun xy _=> ?_
       unfold ay;rw[sum_mul];refine sum_congr rfl fun f _=>by split_ifs <;> ring
  rw[_fn,<-_a9];exact jq _ _ (fun _=>fj pf _ _ _ _) (fun _=>T.nonneg _ _)
   (fun xy nl=>by
    have:=pr i p d hp (if d then xy.1 else xy.2) (if d then xy.2 else xy.1);cases d <;> exact this nl) u5
 have os:∀ i p d,aw ls i=some (p,d)->m5 i-(if d then m8 p else m8 i) <=∑ x:Fin m,a2 q (if d then p else i) x*log (T.outDeg x):=by
  intro i p d hp;have h:=gk q pf T (if d then p else i) (if d then i else p) true
   (fun x y nl=>by
    have hs:=pr i p d hp (if d then x else y) (if d then y else x);cases d <;> simpa using hs nl)
  unfold m5 m8;rw[hp];cases d <;> (simp only[Bool.false_eq_true,↓reduceIte] at h ⊢;linarith)
 have o5:∀ i p d,aw ls i=some (p,d)->m5 i-(if d then m8 i else m8 p) <=∑ x:Fin m,a2 q (if d then i else p) x*log (T.inDeg x):=by
  intro i p d hp;have h:=gk q pf T (if d then i else p) (if d then p else i) false
   (fun x y nl=>by
    have hs:=pr i p d hp (if d then y else x) (if d then x else y);cases d <;> simpa using hs nl)
  unfold m5 m8;rw[hp];cases d <;> (simp only[Bool.false_eq_true,↓reduceIte] at h ⊢;linarith)
 have u6:log Z =(m5 (sp 1 (by omega))+m5 (sp (ls.length+1) (by omega)))/2 +∑ j:Fin ls.length,((∑ t ∈ univ.filter (fun t:Fin ls.sum=>(a1 ls t.val).1=j.val),(m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ -
  m8 (sp (j.val+1) (by omega)))) +((m5 (sp (j.val+1) (by omega))-m8 (sp (j.val+1) (by omega))) +(m5 (sp (j.val+2) (by omega))-m8 (sp (j.val+1) (by omega))))/2):=by
  rw[_ea];have nh:∀ g:Fin n->ℝ,∑ i:Fin n,g i=g (sp 0 (by omega)) +(∑ j:Fin (ls.length+1),g (sp (j.val+1) (by omega))) +(∑ t:Fin ls.sum,g ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩):=by
   intro g;let eV:Unit ⊕ Fin (ls.length+1) ⊕ Fin ls.sum ≃ Fin n:=
    { toFun
       | .inl ()=>sp 0 (by omega)
       | .inr (.inl j)=>sp (j.val+1) (by omega)
       | .inr (.inr t)=>⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩
      invFun:=fun i=>
       if h0:i.val=0 then .inl ()
       else if hsp:i.val < ls.length+2 then .inr (.inl ⟨i.val-1,by omega⟩)
       else .inr (.inr ⟨i.val-(ls.length+2),by have hi:i.val < av ls:=i.isLt;unfold av at hi;omega⟩)
      left_inv:=by
       rintro (⟨⟩|j|t)
       . simp[sp]
       . simp only[sp,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,show j.val+1 < ls.length+2 by omega,Nat.add_sub_cancel]
       . simp only[show ls.length+2+t.val ≠ 0 by omega,↓reduceDIte,show ¬ (ls.length+2+t.val < ls.length+2) by omega,Nat.add_sub_cancel_left]
      right_inv:=fun i=>by
       by_cases h0:i.val=0
       . simp only[dif_pos h0];exact Fin.ext (by simp[sp,h0])
       . by_cases hsp:i.val < ls.length+2
         . simp only[dif_neg h0,dif_pos hsp];exact Fin.ext (by simp[sp];omega)
         . simp only[dif_neg h0,dif_neg hsp];exact Fin.ext (by simp;omega) }
   rw[<-Fintype.sum_equiv eV (fun x=>g (eV x)) g fun _=>rfl,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique]
   simp[eV,add_assoc]
  have _c0:aw ls (sp 0 (by omega))=none:=by simp[aw,sp]
  have yw:∀ j:Fin (ls.length+1),aw ls (sp (j.val+1) (by omega)) =some (sp j.val (by omega),bt ls j.val):=by intro j;simp[aw,sp,show j.val+1 < ls.length+2 by omega]
  have u7:∀ t:Fin ls.sum,aw ls ⟨ls.length+2+t.val,by have:=t.isLt;unfold av;omega⟩ =some (sp ((a1 ls t.val).1+1) (by
   have:=cm ls t.val t.isLt;omega),if (a1 ls t.val).2 % 2=0 then bt ls (a1 ls t.val).1
   else !(bt ls (a1 ls t.val).1)):=by
   intro t;unfold aw;rw[dif_neg (show ls.length+2+t.val ≠ 0 by omega),dif_neg (show ¬ (ls.length+2+t.val < ls.length+2) by omega)]
   simp[sp]
  have _fk:(match aw ls (sp 0 (by omega)) with
   | none=>m8 (sp 0 (by omega))
   | some (p,true)=>m5 (sp 0 (by omega))-m8 p
   | some (p,false)=>m5 (sp 0 (by omega))-m8 p) +(∑ j:Fin (ls.length+1),match aw ls (sp (j.val+1) (by omega)) with
   | none=>m8 (sp (j.val+1) (by omega))
   | some (p,true)=>m5 (sp (j.val+1) (by omega))-m8 p
   | some (p,false)=>m5 (sp (j.val+1) (by omega))-m8 p) =(∑ j:Fin (ls.length+1),m5 (sp (j.val+1) (by omega))) -
   (∑ j:Fin ls.length,m8 (sp (j.val+1) (by omega))):=by
   rw[_c0];have ov:∀ j:Fin (ls.length+1),(match aw ls (sp (j.val+1) (by omega)) with
    | none=>m8 (sp (j.val+1) (by omega))
    | some (p,true)=>m5 (sp (j.val+1) (by omega))-m8 p
    | some (p,false)=>m5 (sp (j.val+1) (by omega))-m8 p) =m5 (sp (j.val+1) (by omega))-m8 (sp j.val (by omega)):=by
    intro j;rw[yw j];cases bt ls j.val <;> rfl
   simp_rw[ov,sum_sub_distrib,Fin.sum_univ_succ];simp only[Fin.val_zero,Fin.val_succ];ring
  have _fl:(∑ t:Fin ls.sum,match aw ls ⟨ls.length+2+t.val,by have:=t.isLt;unfold av;omega⟩ with
   | none=>m8 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩
   | some (p,true)=>m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ - m8 p
   | some (p,false)=>m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ - m8 p) =∑ j:Fin ls.length,∑ t ∈ univ.filter (fun t:Fin ls.sum=>(a1 ls t.val).1=j.val),(m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ -
    m8 (sp (j.val+1) (by omega))):=by
   have h1:∀ t:Fin ls.sum,(match aw ls ⟨ls.length+2+t.val,by have:=t.isLt;unfold av;omega⟩ with
    | none=>m8 ⟨ls.length+2+t.val,by have:=t.isLt;dsimp only[n];unfold av;omega⟩
    | some (p,true)=>m5 ⟨ls.length+2+t.val,by have:=t.isLt;dsimp only[n];unfold av;omega⟩ - m8 p
    | some (p,false)=>m5 ⟨ls.length+2+t.val,by have:=t.isLt;dsimp only[n];unfold av;omega⟩ - m8 p) =m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ -
    m8 (sp ((a1 ls t.val).1+1) (by have:=cm ls t.val t.isLt;omega)):=by
    intro t;rw[u7 t];cases (if (a1 ls t.val).2 % 2=0 then bt ls (a1 ls t.val).1
     else !(bt ls (a1 ls t.val).1)) <;> rfl
   simp_rw[h1]
   calc
    ∑ t:Fin ls.sum,(m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ -
     m8 (sp ((a1 ls t.val).1+1) (by have:=cm ls t.val t.isLt;omega)))
     = ∑ t:Fin ls.sum,∑ j:Fin ls.length,if (a1 ls t.val).1=j.val then
      m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ -
      m8 (sp (j.val+1) (by omega))
      else 0:=by
      refine sum_congr rfl fun t _=> ?_
      have hlt:=cm ls t.val t.isLt;rw[sum_eq_single ⟨(a1 ls t.val).1,hlt⟩]
      . simp
      . intro j _ hj;simp[show (a1 ls t.val).1 ≠ j.val from fun h=>hj (Fin.ext h.symm)]
      . intro h;exact (h (mem_univ _)).elim
    _ = _:= by rw[sum_comm];simp_rw[<-sum_filter]
  have _co:∑ j:Fin (ls.length+1),m5 (sp (j.val+1) (by omega)) =(m5 (sp 1 (by omega))+m5 (sp (ls.length+1) (by omega)))/2 +∑ j:Fin ls.length,(m5 (sp (j.val+1) (by omega))+m5 (sp (j.val+2) (by omega)))/2:=by
   have h1:∑ j:Fin ls.length,m5 (sp (j.val+1) (by omega))+m5 (sp (ls.length+1) (by omega)) =∑ j:Fin (ls.length+1),m5 (sp (j.val+1) (by omega)):=
    (Fin.sum_univ_castSucc (fun j:Fin (ls.length+1)=>m5 (sp (j.val+1) (by omega)))).symm
   have h2:m5 (sp 1 (by omega))+∑ j:Fin ls.length,m5 (sp (j.val+2) (by omega)) =∑ j:Fin (ls.length+1),m5 (sp (j.val+1) (by omega)):=
    (Fin.sum_univ_succ (fun j:Fin (ls.length+1)=>m5 (sp (j.val+1) (by omega)))).symm
   rw[<-sum_div,sum_add_distrib];linarith
  have w1:(∑ i:Fin n,match aw ls i with
   | none=>ent (a2 q i)
   | some (p,true)=>
    (∑ f,q f*log (T.A (f p) (f i))) +ent (fun xy:Fin m × Fin m=>ay q p i xy.1 xy.2)-ent (a2 q p)
   | some (p,false)=>
    (∑ f,q f*log (T.A (f i) (f p))) +ent (fun xy:Fin m × Fin m=>ay q i p xy.1 xy.2)-ent (a2 q p)) =∑ i:Fin n,match aw ls i with
   | none=>m8 i
   | some (p,true)=>m5 i-m8 p
   | some (p,false)=>m5 i-m8 p:=
   sum_congr rfl fun i _=>by
    cases hp:aw ls i with
    | none=>rfl
    | some pd=>rcases pd with ⟨p,d⟩;cases d <;> simp[m5,m8,hp]
  rw[w1,nh,_fk,_fl,_co];simp_rw[sum_add_distrib,show ∀ a b c:ℝ,(a-c+(b-c))/2=(a+b)/2-c by intros;ring,sum_sub_distrib]
  ring
 have _bp:∀ j:Fin ls.length,(∑ t ∈ univ.filter (fun t:Fin ls.sum=>(a1 ls t.val).1=j.val),(m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ -
  m8 (sp (j.val+1) (by omega)))) +((m5 (sp (j.val+1) (by omega))-m8 (sp (j.val+1) (by omega))) +(m5 (sp (j.val+2) (by omega))-m8 (sp (j.val+1) (by omega))))/2 <=((ls[j.val]+1:ℕ):ℝ)*log ((m:ℝ)/2):=by
  intro j;set u:=sp (j.val+1) (by omega)
  set s:=ls[j.val];set dir:=bt ls j.val;set nextDir:=bt ls (j.val+1);have wo:nextDir=if s % 2=0 then dir else !dir:=by simp[nextDir,bt,dir,s,j.isLt]
  have _be:=o5 (sp (j.val+1) (by omega)) (sp j.val (by omega)) dir (by simp[aw,sp,show j.val+1 < ls.length+2 by omega];rfl)
  have yx:=os (sp (j.val+1) (by omega)) (sp j.val (by omega)) dir (by simp[aw,sp,show j.val+1 < ls.length+2 by omega];rfl)
  have yy:=o5 (sp (j.val+2) (by omega)) u nextDir (by simp[aw,sp,u,show j.val+2 < ls.length+2 by omega];rfl)
  have vv:=os (sp (j.val+2) (by omega)) u nextDir (by simp[aw,sp,u,show j.val+2 < ls.length+2 by omega];rfl)
  set logOut:=∑ x:Fin m,a2 q u x*log (T.outDeg x);set logIn:=∑ x:Fin m,a2 q u x*log (T.inDeg x);have ⟨hc0,hc1⟩:=gi ls j.val 0 j.isLt;simp only[Nat.zero_add] at hc0 hc1;set S_even:=univ.filter fun t:Fin ls.sum=>(a1 ls t.val).1=j.val/\(a1 ls t.val).2 % 2=0
  set S_odd:=univ.filter fun t:Fin ls.sum=>(a1 ls t.val).1=j.val/\(a1 ls t.val).2 % 2=1
  have wi:(univ.filter fun t:Fin ls.sum=>(a1 ls t.val).1=j.val)=S_even ∪ S_odd:=by ext t;simp only[S_even,S_odd,mem_filter,mem_univ,true_and,mem_union];omega
  have xj:Disjoint S_even S_odd:=by rw[Finset.disjoint_left];intro t h1 h2;simp only[S_even,S_odd,mem_filter,mem_univ,true_and] at h1 h2;omega
  have w5:∀ t ∈ S_even,m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ - m8 u <=if dir then logOut else logIn:=by
   intro t ht;rcases (mem_filter.mp ht).2 with ⟨h1,h2⟩;have qc:aw ls ⟨ls.length+2+t.val,by have:=t.isLt;unfold av;omega⟩ =some (u,dir):=by
    unfold aw;rw[dif_neg (show ls.length+2+t.val ≠ 0 by omega),dif_neg (show ¬ (ls.length+2+t.val < ls.length+2) by omega)]
    simp[u,sp,h1,h2];rfl
   cases hd:dir
   . simpa [hd,logIn] using o5 _ u false (hd ▸ qc)
   . simpa [hd,logOut] using os _ u true (hd ▸ qc)
  have zk:∀ t ∈ S_odd,m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ - m8 u <=if dir then logIn else logOut:=by
   intro t ht;rcases (mem_filter.mp ht).2 with ⟨h1,h2⟩;have qc:aw ls ⟨ls.length+2+t.val,by have:=t.isLt;unfold av;omega⟩ =some (u,!dir):=by
    unfold aw;rw[dif_neg (show ls.length+2+t.val ≠ 0 by omega),dif_neg (show ¬ (ls.length+2+t.val < ls.length+2) by omega)]
    simp[u,sp,h1,h2];rfl
   cases hd:dir
   . simpa [hd,logOut] using os _ u true (by simpa [hd] using qc)
   . simpa [hd,logIn] using o5 _ u false (by simpa [hd] using qc)
  have _gt:(∑ t ∈ univ.filter (fun t:Fin ls.sum=>(a1 ls t.val).1=j.val),(m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ - m8 u)) <=((s+1)/2:ℕ)*(if dir then logOut else logIn) +(s/2:ℕ)*(if dir then logIn else logOut):=by rw[wi,sum_union xj];have h1:=sum_le_sum w5;have h2:=sum_le_sum zk;rw[sum_const,nsmul_eq_mul,show S_even.card=(s+1)/2 from hc0] at h1;rw[sum_const,nsmul_eq_mul,show S_odd.card=s/2 from hc1] at h2;linarith
  have wj:logOut+logIn<=2*log ((m:ℝ)/2):=by
   have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);have _a5:∑ x:Fin m,a2 q u x=1:=by rw[gq,ti]
   calc
    logOut+logIn
     = ∑ x:Fin m,a2 q u x*(log (T.outDeg x)+log (T.inDeg x)):= by simp only[logOut,logIn,<-sum_add_distrib,<-mul_add]
    _ <= ∑ x:Fin m,a2 q u x*(2*log ((m:ℝ)/2)):= by
     refine sum_le_sum fun x _=> ?_
     rcases eq_or_lt_of_le (fi pf u x) with hz|hp
     . simp[<-hz]
     ·
      apply mul_le_mul_of_nonneg_left _ hp.le;have hop:0 < T.outDeg x:=
       lt_of_lt_of_le (by rw[T.diag x];norm_num)
        (single_le_sum (fun j _=>T.nonneg x j) (mem_univ x))
      have hip:0 < T.inDeg x:=
       lt_of_lt_of_le (by rw[T.diag x];norm_num)
        (single_le_sum (fun j _=>T.nonneg j x) (mem_univ x))
      rw[<-log_mul hop.ne' hip.ne',show (2:ℝ)*log ((m:ℝ)/2) =log (((m:ℝ)/2) ^ 2) by rw[log_pow];ring]
      exact log_le_log (mul_pos hop hip) (by linarith [T.outDeg_mul_inDeg_le x])
    _ = 2*log ((m:ℝ)/2):= by rw[<-sum_mul,_a5,one_mul]
  have _dh :((m5 (sp (j.val+1) (by omega))-m8 u) +(m5 (sp (j.val+2) (by omega))-m8 u))/2 <=((if dir then logIn else logOut) +(if nextDir then logOut else logIn))/2:=by
   have h1:m5 (sp (j.val+1) (by omega))-m8 u<=if dir then logIn else logOut:=by
    cases hd:dir
    . simpa [hd,u,logOut] using yx
    . simpa [hd,u,logIn] using _be
   have h2:m5 (sp (j.val+2) (by omega))-m8 u<=if nextDir then logOut else logIn:=by
    cases hn:nextDir
    . simpa [hn,u,logIn] using yy
    . simpa [hn,u,logOut] using vv
   linarith
  have xq:((s+1)/2:ℕ)*(if dir then logOut else logIn) +(s/2:ℕ)*(if dir then logIn else logOut) +((if dir then logIn else logOut)+(if nextDir then logOut else logIn))/2 =(((s+1:ℕ):ℝ)/2)*(logOut+logIn):=by
   rw[wo];by_cases hev:s % 2=0
   . have hs1:((s+1)/2:ℕ)=s/2:=by omega
     have hs2:((s+1:ℕ):ℝ)=2*(s/2:ℕ)+1:=by exact_mod_cast (show s+1=2*(s/2)+1 by omega)
     simp only[hev,↓reduceIte,hs1,hs2];cases dir <;> simp <;> ring
   . have hs1:((s+1)/2:ℕ)=s/2+1:=by omega
     have hs2:((s+1:ℕ):ℝ)=2*(s/2:ℕ)+2:=by exact_mod_cast (show s+1=2*(s/2)+2 by omega)
     simp only[hev,↓reduceIte,hs1,hs2,Nat.cast_add,Nat.cast_one];cases dir <;> simp <;> ring
  calc
   (∑ t ∈ univ.filter (fun t:Fin ls.sum=>(a1 ls t.val).1=j.val),(m5 ⟨ls.length+2+t.val,by have:=t.isLt;unfold n av;omega⟩ - m8 u)) +((m5 (sp (j.val+1) (by omega))-m8 u) +(m5 (sp (j.val+2) (by omega))-m8 u))/2
    <= (((s+1:ℕ):ℝ)/2)*(logOut+logIn):= by linarith
   _ <= (((s+1:ℕ):ℝ)/2)*(2*log ((m:ℝ)/2)):=
    mul_le_mul_of_nonneg_left wj (by positivity)
   _ = ((s+1:ℕ):ℝ)*log ((m:ℝ)/2):= by ring
 have _eg:=pn (sp 1 (by omega)) (sp 0 (by omega)) (bt ls 0)
  (by simp[aw,sp,show (1:ℕ) < ls.length+2 by omega])
 have _dg:=pn (sp (ls.length+1) (by omega)) (sp ls.length (by omega)) (bt ls ls.length)
  (by simp[aw,sp,show ls.length+1 < ls.length+2 by omega])
 have ub:∑ j:Fin ls.length,((ls[j.val]+1:ℕ):ℝ)=((ls.sum+ls.length:ℕ):ℝ):=by
  have:∑ j:Fin ls.length,(ls[j.val]+1)=ls.sum+ls.length:=by rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one];congr 1;rw[<-List.sum_ofFn];congr 1;apply List.ext_getElem <;> simp
  exact_mod_cast this
 have rv:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);have pa:log Z<=log ((1/2:ℝ) ^ e*(m:ℝ) ^ n):=by
  have na:(0:ℝ) < m:=rv;have h1:=sum_le_sum fun j (_:j ∈ univ)=>_bp j
  rw[<-sum_mul,ub] at h1;have vz:log ((1/2:ℝ) ^ e*(m:ℝ) ^ n) =log ((m:ℝ) ^ 2/2)+((ls.sum+ls.length:ℕ):ℝ)*log ((m:ℝ)/2):=by
   rw[log_mul (by positivity) (by positivity),log_pow,log_pow,log_div (by positivity:(m:ℝ) ^ 2 ≠ 0) (by norm_num:(2:ℝ) ≠ 0),log_pow,log_div na.ne' (by norm_num:(2:ℝ) ≠ 0),log_div one_ne_zero (by norm_num:(2:ℝ) ≠ 0),log_one]
   have _dy:(n:ℝ)=2+(ls.sum+ls.length:ℕ):=by unfold n av;push_cast;ring
   have _ce:(e:ℝ)=1+(ls.sum+ls.length:ℕ):=by unfold e lc;push_cast;ring
   rw[_dy,_ce];push_cast;ring
  rw[vz,u6];linarith
 exact (log_le_log_iff hZ_pos (by positivity)).mp pa
private noncomputable def FracTourn.skewU {m:ℕ} [NeZero m] (T:FracTourn m) (i j:Fin m):ℝ:=
 T.A i j-1/2
lemma FracTourn.skewU_skew {m:ℕ} [NeZero m] (T:FracTourn m) (i j:Fin m) :T.skewU i j=-T.skewU j i:=by unfold FracTourn.skewU;linarith [T.tour i j]
lemma FracTourn.skewU_abs_le {m:ℕ} [NeZero m] (T:FracTourn m) (i j:Fin m) : |T.skewU i j|<=1/2:=by unfold FracTourn.skewU;rw[abs_le];constructor <;> linarith [T.nonneg i j,T.le_one i j]
private def ah {m:ℕ} (M:Matrix (Fin m) (Fin m) ℝ):ℕ->(Fin m->ℝ)->(Fin m->ℝ)
 | 0,v=>v
 | k+1,v=>M *ᵥ ah M k v
private noncomputable def a6 {m:ℕ} [NeZero m] (U:Matrix (Fin m) (Fin m) ℝ) (k:ℕ):ℝ:=
 (1/(m:ℝ) ^ (2*k+1))*∑ x:Fin m,(ah Uᵀ k (fun _=>1) x) ^ 2
lemma ke {m:ℕ} [NeZero m] (U:Matrix (Fin m) (Fin m) ℝ) (k:ℕ) :0<=a6 U k:=
 mul_nonneg (by positivity) (sum_nonneg fun _ _=>sq_nonneg _)
theorem ik {m:ℕ} [NeZero m]
 (U:Matrix (Fin m) (Fin m) ℝ)
 (hskew:∀ i j,U i j=-U j i)
 (hbdd:∀ i j,|U i j|<=1/2)
 (terms:List (ℕ × ℝ))
 (_hpos_deg:∀ ka ∈ terms,1<=ka.1)
 (q2:∀ x:ℝ,0<=x ->x<=1/Real.pi ^ 2->0<=(terms.map fun ka=>ka.2*x ^ ka.1).sum) :0<=(terms.map fun ka=>ka.2*a6 U ka.1).sum:=by
 have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero NeZero.out);have su:(m:ℝ) ≠ 0:=na.ne';have hUT:Uᵀ=-U:=by ext i j;simp[Matrix.transpose_apply,hskew j i]
 let M:Matrix (Fin m) (Fin m) ℝ:=((1/(m:ℝ) ^ 2):ℝ) • (Uᵀ*U);have p4:M.IsHermitian:=by ext i j;simp only[M,Matrix.conjTranspose_apply,star_trivial,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply];congr 1;refine sum_congr rfl fun k _=>mul_comm _ _
 have _e2:∀ v:Fin m->ℝ,Uᵀ *ᵥ (M *ᵥ v)=M *ᵥ (Uᵀ *ᵥ v):=by
  intro v;have _gs:Uᵀ*M=M*Uᵀ:=by simp only[M,Matrix.mul_smul,Matrix.smul_mul,hUT];congr 1;simp[Matrix.mul_assoc]
  rw[Matrix.mulVec_mulVec,_gs,<-Matrix.mulVec_mulVec]
 have wh:∀ k:ℕ,a6 U k =(1/(m:ℝ))*dotProduct (fun _=>1) (ah M k (fun _=>1)):=by
  intro k;have _g9:∀ (a b:Fin m->ℝ),dotProduct (Uᵀ *ᵥ a) (Uᵀ *ᵥ b)=(m:ℝ) ^ 2*dotProduct a (M *ᵥ b):=by
   intro a b;have h1:dotProduct (Uᵀ *ᵥ a) (Uᵀ *ᵥ b)=dotProduct a (U *ᵥ (Uᵀ *ᵥ b)):=by
    simp only[dotProduct,Matrix.mulVec,mul_sum,sum_mul,Matrix.transpose_apply]
    calc
     ∑ r:Fin m,∑ j:Fin m,∑ i:Fin m,U i r*a i*(U j r*b j)
      = ∑ i:Fin m,∑ j:Fin m,∑ r:Fin m,a i*(U i r*(U j r*b j)):= by
       conv_lhs=>arg 2;ext r;rw[sum_comm]
       rw[sum_comm];refine sum_congr rfl fun i _=> ?_
       rw[sum_comm];exact sum_congr rfl fun j _=>sum_congr rfl fun r _=>by ring
     _ = ∑ i:Fin m,∑ r:Fin m,∑ j:Fin m,a i*(U i r*(U j r*b j)):=
      sum_congr rfl fun i _=>sum_comm
   rw[h1,show U *ᵥ (Uᵀ *ᵥ b)=(Uᵀ*U) *ᵥ b by rw[Matrix.mulVec_mulVec,hUT,Matrix.neg_mul,Matrix.mul_neg]]
   simp only[M,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
   field_simp[su]
  have uw:∀ (n:ℕ) (w:Fin m->ℝ),ah Uᵀ (n+1) w=ah Uᵀ n (Uᵀ *ᵥ w):=by
   intro n;induction n with
   | zero=>intro w;rfl
   | succ s ihs=>
    intro w;change Uᵀ *ᵥ ah Uᵀ (s+1) w=Uᵀ *ᵥ ah Uᵀ s (Uᵀ *ᵥ w);exact congrArg (Uᵀ *ᵥ ·) (ihs w)
  have _b5:∀ (r:ℕ) (v:Fin m->ℝ),dotProduct (ah Uᵀ r v) (ah Uᵀ r v) =((m:ℝ) ^ 2) ^ r*dotProduct v (ah M r v):=by
   intro r;induction r with
   | zero=>intro v;simp[ah]
   | succ r ih=>
    intro v;have nn:ah Uᵀ (r+1) v=ah Uᵀ r (Uᵀ *ᵥ v):=uw r v;have _f9:ah M (r+1) v=M *ᵥ ah M r v:=rfl;have wc:∀ (s:ℕ) (w:Fin m->ℝ),Uᵀ *ᵥ ah M s w=ah M s (Uᵀ *ᵥ w):=by
     intro s;induction s with
     | zero=>intro w;rfl
     | succ s ihs=>intro w;simp only[ah,_e2,ihs]
    rw[nn,ih (Uᵀ *ᵥ v)];have h2:dotProduct (Uᵀ *ᵥ v) (ah M r (Uᵀ *ᵥ v)) =dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ ah M r v):=by rw[wc]
    rw[h2,_g9 v (ah M r v),pow_succ,show ah M (r+1) v=M *ᵥ ah M r v from rfl];change ((m:ℝ) ^ 2) ^ r*((m:ℝ) ^ 2*v ⬝ᵥ (M *ᵥ ah M r v)) =((m:ℝ) ^ 2) ^ r*(m:ℝ) ^ 2*v ⬝ᵥ (M *ᵥ ah M r v);ring
  unfold a6;have hsq:∑ x:Fin m,(ah Uᵀ k (fun _=>1) x) ^ 2 =dotProduct (ah Uᵀ k (fun _=>1)) (ah Uᵀ k (fun _=>1)):=by simp[dotProduct,sq]
  rw[hsq,_b5 k (fun _=>1),show (m:ℝ) ^ (2*k+1)=((m:ℝ) ^ 2) ^ k*m by rw[pow_succ,pow_mul]]
  field_simp[su]
 let b:=p4.eigenvectorBasis;let ev:=p4.eigenvalues;have s1:∀ r:Fin m,M *ᵥ (b r)=ev r • (b r):=fun r=>p4.mulVec_eigenvectorBasis r
 have qj:∀ r:Fin m,0<=ev r/\ev r<=1/Real.pi ^ 2:=by
  intro r;let v:Fin m->ℝ:=b r;have sk:∑ i:Fin m,v i ^ 2=1:=by
   have h1:=p4.eigenvectorBasis.orthonormal.1 r;have hsq:‖b r‖ ^ 2=1:=by rw[h1];norm_num
   rw[EuclideanSpace.norm_eq,sq_sqrt (sum_nonneg fun i _=>sq_nonneg _)] at hsq
   simpa [v] using hsq
  let w:Fin m->ℝ:=Uᵀ *ᵥ v;have _dn:∑ k:Fin m,w k ^ 2=(m:ℝ) ^ 2*ev r:=by
   have h1:dotProduct v (M *ᵥ v)=ev r:=by rw[s1 r,dotProduct_smul,smul_eq_mul,show dotProduct v v=∑ i,v i ^ 2 by simp[dotProduct,sq],sk,mul_one]
   have h2:dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ v)=(m:ℝ) ^ 2*dotProduct v (M *ᵥ v):=by
    have h':dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ v)=dotProduct v (U *ᵥ (Uᵀ *ᵥ v)):=by
     simp only[dotProduct,Matrix.mulVec,mul_sum,sum_mul,Matrix.transpose_apply]
     calc
      ∑ r':Fin m,∑ j:Fin m,∑ i:Fin m,U i r'*v i*(U j r'*v j)
       = ∑ i:Fin m,∑ j:Fin m,∑ r':Fin m,v i*(U i r'*(U j r'*v j)):= by
        conv_lhs=>arg 2;ext r';rw[sum_comm]
        rw[sum_comm];refine sum_congr rfl fun i _=> ?_
        rw[sum_comm];exact sum_congr rfl fun j _=>sum_congr rfl fun r' _=>by ring
      _ = ∑ i:Fin m,∑ r':Fin m,∑ j:Fin m,v i*(U i r'*(U j r'*v j)):=
       sum_congr rfl fun i _=>sum_comm
    rw[h',show U *ᵥ (Uᵀ *ᵥ v)=(Uᵀ*U) *ᵥ v by rw[Matrix.mulVec_mulVec,hUT,Matrix.neg_mul,Matrix.mul_neg]]
    simp only[M,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul];field_simp[su]
   have hsq:∑ k:Fin m,w k ^ 2=dotProduct w w:=by simp[dotProduct,sq]
   rw[hsq,h2,h1]
  have hnn:0<=ev r:=by
   have:0<=∑ k:Fin m,w k ^ 2:=sum_nonneg fun _ _=>sq_nonneg _
   nlinarith [sq_pos_of_pos na]
  refine ⟨hnn,?_⟩;have hop:=kq (fun i j=>2*U i j)
   (fun i j=>by linarith [hskew i j])
   (fun i j=>by rw[abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)];linarith [hbdd i j])
   w v
  have vt:∑ i:Fin m,∑ j:Fin m,w i*(2*U i j)*v j=- (2*∑ i,w i ^ 2):=by
   calc
    ∑ i:Fin m,∑ j:Fin m,w i*(2*U i j)*v j
     = ∑ i:Fin m,- (2*w i ^ 2):=sum_congr rfl fun i _=>by
      have hw:w i=- ∑ j:Fin m,U i j*v j:=by simp only[w,Matrix.mulVec,dotProduct,Matrix.transpose_apply,<-sum_neg_distrib];refine sum_congr rfl fun j _=>by rw[hskew i j];ring
      have:∑ j,w i*(2*U i j)*v j=2*w i*∑ j,U i j*v j:=by rw[mul_sum];refine sum_congr rfl fun j _=>by ring
      rw[this,hw];ring
    _ = - (2*∑ i,w i ^ 2):= by rw[sum_neg_distrib,<-mul_sum]
  have _fa:2*(∑ i,w i ^ 2)<=(2/Real.pi)*(m:ℝ)*Real.sqrt (∑ i,w i ^ 2):=by
   rw[vt,abs_neg,abs_of_nonneg (by positivity [sum_nonneg fun i (_:i ∈ univ)=>sq_nonneg (w i)]),sk,sqrt_one,mul_one] at hop
   exact hop
  rw[_dn,sqrt_mul (sq_nonneg _),sqrt_sq na.le] at _fa;have hsr:ev r<=(1/Real.pi)*Real.sqrt (ev r):=by
   have _hi:2*(m:ℝ) ^ 2*ev r<=2*(m:ℝ) ^ 2*((1/Real.pi)*Real.sqrt (ev r)):=by linarith [show (2/Real.pi)*(m:ℝ)*((m:ℝ)*Real.sqrt (ev r)) =2*(m:ℝ) ^ 2*((1/Real.pi)*Real.sqrt (ev r)) by ring]
   exact le_of_mul_le_mul_left _hi (by positivity)
  have _bb:Real.sqrt (ev r) ^ 2=ev r:=sq_sqrt hnn;have _bg:Real.sqrt (ev r)<=1/Real.pi:=by
   rcases eq_or_lt_of_le (sqrt_nonneg (ev r)) with hz|hp
   . rw[<-hz];positivity [pi_pos]
   . nlinarith
  calc
   ev r=Real.sqrt (ev r) ^ 2:=_bb.symm
   _ <= (1/Real.pi) ^ 2:=pow_le_pow_left₀ (sqrt_nonneg _) _bg 2
   _ = 1/Real.pi ^ 2:= by ring
 let ye:EuclideanSpace ℝ (Fin m):=WithLp.equiv 2 (Fin m->ℝ) |>.symm (fun _=>1)
 let c:Fin m->ℝ:=fun r=>@inner ℝ _ _ (b r) ye
 have wk:(fun _:Fin m=>(1:ℝ))=∑ r:Fin m,c r • (b r:Fin m->ℝ):=by
  have hb:=b.sum_repr' ye;funext i;have:=congrArg (fun x:EuclideanSpace ℝ (Fin m)=>x i) hb
  simpa [c,ye,Finset.sum_apply,real_inner_comm] using this.symm
 have x9:∀ k:ℕ,ah M k (fun _=>1) =∑ r:Fin m,(c r*ev r ^ k) • (b r:Fin m->ℝ):=by
  intro k;induction k with
  | zero=>simpa [ah] using wk
  | succ k ih=>
   simp only[ah,ih,Matrix.mulVec_sum,Matrix.mulVec_smul,s1];refine sum_congr rfl fun r _=> ?_
   rw[smul_smul];congr 1;ring
 have zv:∀ k:ℕ,dotProduct (fun _=>1) (ah M k (fun _=>1)) =∑ r:Fin m,c r ^ 2*ev r ^ k:=by
  intro k;rw[x9 k,dotProduct_sum];refine sum_congr rfl fun r _=> ?_
  rw[dotProduct_smul,smul_eq_mul];have hcr:dotProduct (fun _:Fin m=>(1:ℝ)) (b r:Fin m->ℝ)=c r:=by simp[c,ye,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  rw[hcr];ring
 have vn:∀ k:ℕ,a6 U k=(1/(m:ℝ))*∑ r:Fin m,c r ^ 2*ev r ^ k:=
  fun k=>by rw[wh k,zv k]
 have vi:(terms.map fun ka=>ka.2*a6 U ka.1).sum =(1/(m:ℝ))*∑ r:Fin m,c r ^ 2*(terms.map fun ka=>ka.2*ev r ^ ka.1).sum:=by
  clear _hpos_deg q2;induction terms with
  | nil=>simp
  | cons ka rest ih=>
   simp only[List.map_cons,List.sum_cons,vn ka.1];rw[ih];have _hk:(∑ r:Fin m,c r ^ 2*(ka.2*ev r ^ ka.1+(rest.map fun x=>x.2*ev r ^ x.1).sum)) =(∑ r:Fin m,c r ^ 2*(ka.2*ev r ^ ka.1)) +(∑ r:Fin m,c r ^ 2*(rest.map fun x=>x.2*ev r ^ x.1).sum):=by rw[<-sum_add_distrib];exact sum_congr rfl fun r _=>by ring
   rw[_hk,mul_add];have h1:ka.2*((1/(m:ℝ))*∑ r:Fin m,c r ^ 2*ev r ^ ka.1) =(1/(m:ℝ))*∑ r:Fin m,c r ^ 2*(ka.2*ev r ^ ka.1):=by rw[mul_sum,mul_sum,mul_sum];exact sum_congr rfl fun r _=>by ring
   rw[h1]
 rw[vi];refine mul_nonneg (by positivity) (sum_nonneg fun r _=>
  mul_nonneg (sq_nonneg _) (q2 (ev r) (qj r).1 (qj r).2))
private def dw (k:ℕ) (i:Fin (k+1)):Option (Fin (k+1) × Bool):=
 if h:i.val=0 then none else some (⟨i.val-1,by omega⟩,true)
private def ai (a b:ℕ) (i:Fin (a+b+1)):Option (Fin (a+b+1) × Bool):=
 if h0:i.val=0 then none
 else if ha:i.val<=a then some (⟨i.val-1,by omega⟩,true)
 else some (⟨i.val-1,by omega⟩,false)
lemma e0 (a b:ℕ):∀ i p d,ai a b i=some (p,d)->p.val < i.val:=by
 intro i p d h;unfold ai at h;by_cases h0:i.val=0
 . rw[dif_pos h0] at h;cases h
 . rw[dif_neg h0] at h
   by_cases ha:i.val<=a
   . rw[dif_pos ha] at h;simp only[Option.some.injEq,Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl⟩;dsimp only;omega
   . rw[dif_neg ha] at h;simp only[Option.some.injEq,Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl⟩;dsimp only;omega
private def cw:Fin 6->Option (Fin 6 × Bool)
 | ⟨0,_⟩=>none
 | ⟨1,_⟩=>some (0,true)
 | ⟨2,_⟩=>some (1,true)
 | ⟨3,_⟩=>none
 | ⟨4,_⟩=>some (3,true)
 | ⟨5,_⟩=>some (3,true)
lemma k6:∀ i p d,cw i=some (p,d)->p.val < i.val:=by intro i p d h;fin_cases i <;> simp[cw] at h <;> rcases h with ⟨rfl,rfl⟩ <;> decide
private def cn:Fin 9->Option (Fin 9 × Bool)
 | ⟨0,_⟩=>none
 | ⟨1,_⟩=>some (0,true)
 | ⟨2,_⟩=>some (1,false)
 | ⟨3,_⟩=>some (2,false)
 | ⟨4,_⟩=>some (3,false)
 | ⟨5,_⟩=>some (4,true)
 | ⟨6,_⟩=>some (5,true)
 | ⟨7,_⟩=>some (6,true)
 | ⟨8,_⟩=>some (7,false)
lemma ko:∀ i p d,cn i=some (p,d)->p.val < i.val:=by intro i p d h;fin_cases i <;> simp[cn] at h <;> rcases h with ⟨rfl,rfl⟩ <;> decide
theorem j4 (k:ℕ):ak (aa (dw k)):=by
 cases k with
 | zero=>
  have heq:aa (dw 0)=⟨fun _ _=>False⟩:=by ext a b;fin_cases a;fin_cases b;simp[aa,dw]
  rw[heq];exact f7
 | succ k'=>
  have py:=gg (List.replicate k' 0);have hlen:(List.replicate k' 0).length=k':=List.length_replicate;have nt:(List.replicate k' 0).sum=0:=by simp
  have _ev:∀ i:ℕ,bt (List.replicate k' 0) i=true:=by
   intro i;induction i with
   | zero=>rfl
   | succ i ih=>
    unfold bt;cases h:(List.replicate k' 0)[i]? with
    | none=>exact ih
    | some s=>
     have hs0:s=0:=List.eq_of_mem_replicate (List.mem_of_getElem? h);simp[hs0,ih]
  let e:Fin (av (List.replicate k' 0)) ≃ Fin (k'+2):=
   finCongr (by unfold av;rw[hlen,nt])
  refine bf e ?_ py;intro a b;have _d7:a.val < k'+2:=by have ha:=a.isLt;unfold av at ha;simp at ha;omega
  have _d6:b.val < k'+2:=by have hb:=b.isLt;unfold av at hb;simp at hb;omega
  have hpa:aw (List.replicate k' 0) a =if h0:a.val=0 then none else some (⟨a.val-1,by omega⟩,true):=by
   unfold aw;by_cases h0:a.val=0
   . simp[h0]
   . simp only[h0,↓reduceDIte]
     have hsp:a.val < (List.replicate k' 0).length+2:=by rw[hlen];exact _d7
     rw[dif_pos hsp];simp[_ev]
  have hpb:aw (List.replicate k' 0) b =if h0:b.val=0 then none else some (⟨b.val-1,by omega⟩,true):=by
   unfold aw;by_cases h0:b.val=0
   . simp[h0]
   . simp only[h0,↓reduceDIte]
     have hsp:b.val < (List.replicate k' 0).length+2:=by rw[hlen];exact _d6
     rw[dif_pos hsp];simp[_ev]
  simp only[aa,hpa,hpb,dw,e,finCongr_apply,Fin.val_cast];by_cases ha0:a.val=0 <;> by_cases hb0:b.val=0 <;>
   simp[ha0,hb0,Fin.ext_iff]
theorem jw:ak (aa (ai 1 2)):=by
 rw[aq];intro m hm T;let F:Digraph (Fin 4):=⟨fun a b=>(a=0/\b=1)\/(a=3/\b=2)⟩
 have nt:=dq F (u:=1) (v:=2) (by simp[F]) (by simp[F]) T
 have h12:ae (df F 1 2) T=ae (aa (ai 1 2)) T:=
  a7
   { toFun|0=>3|1=>2|2=>1|3=>0
     invFun|0=>3|1=>2|2=>1|3=>0
     left_inv:=fun i=>by fin_cases i <;> rfl
     right_inv:=fun i=>by fin_cases i <;> rfl }
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F,df,aa,ai]) T
 have h21:ae (df F 2 1) T=ae (aa (ai 1 2)) T:=
  a7 (Equiv.refl _) (fun a b=>by
   fin_cases a <;> fin_cases b <;> simp[F,df,aa,ai]) T
 have hF:ae F T=(m:ℝ) ^ 4/4:=by
  have heq:=a7
   { toFun|0=>.inl 0|1=>.inl 1|2=>.inr 1|3=>.inr 0
     invFun|.inl 0=>0|.inl 1=>1|.inr 0=>3|.inr 1=>2
     left_inv:=fun i=>by fin_cases i <;> rfl
     right_inv:=fun i=>by rcases i with i|i <;> fin_cases i <;> rfl }
   (D₁:=F) (D₂:=b4 b9 b9)
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F,b4,b9]) T
  rw[heq,e5,dp];ring
 have he:(digraphEdgeFinset (aa (ai 1 2))).card=3:=by rw[a9 _ (e0 1 2)];decide
 rw[he,Fintype.card_fin];linarith
theorem lw:ak (aa (ai 1 3)):=by
 have hG:ak (⟨fun _ _=>False⟩:Digraph (Fin 1)):=f7
 have hD:ak b9:=jh;have qv:=gb hG hD 0 0;let e:(Fin 1 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 5:=
  { toFun
     | .inl (.inl _)=>2
     | .inl (.inr 0)=>3
     | .inl (.inr 1)=>4
     | .inr 0=>1
     | .inr 1=>0
    invFun|0=>.inr 1|1=>.inr 0|2=>.inl (.inl 0)|3=>.inl (.inr 0)|4=>.inl (.inr 1)
    left_inv:=by rintro ((i|i)|i) <;> fin_cases i <;> rfl
    right_inv:=fun i=>by fin_cases i <;> rfl }
 have th:=e4 qv;refine bf e ?_ th;intro a b;rcases a with (a|a)|a <;> rcases b with (b|b)|b <;>
  fin_cases a <;> fin_cases b <;>
  simp[dt,bj,b9,aa,ai,e]
lemma kf (x y:Fin 4) :(aa (ai 1 2)).Adj x y ↔(x.val=0/\y.val=1)\/(x.val=2/\y.val=1)\/(x.val=3/\y.val=2):=by
 unfold aa ai;constructor
 . rintro (hy|hx)
   . by_cases h0:y.val=0
     . rw[dif_pos h0] at hy;cases hy
     . rw[dif_neg h0] at hy
       by_cases ha:y.val<=1
       . rw[dif_pos ha] at hy;simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hy;omega
       . rw[dif_neg ha] at hy;simp only[Option.some.injEq,Prod.mk.injEq] at hy;cases hy.2
   . by_cases h0:x.val=0
     . rw[dif_pos h0] at hx;cases hx
     . rw[dif_neg h0] at hx
       by_cases ha:x.val<=1
       . rw[dif_pos ha] at hx;simp only[Option.some.injEq,Prod.mk.injEq] at hx;cases hx.2
       . rw[dif_neg ha] at hx;simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hx;omega
 . intro h;rcases h with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
   . left;rw[dif_neg (by omega),dif_pos (by omega)];simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,and_true];omega
   . right;rw[dif_neg (by omega),dif_neg (by omega)];simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,and_true];omega
   . right;rw[dif_neg (by omega),dif_neg (by omega)];simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,and_true];omega
lemma iv {m:ℕ} [NeZero m] (T:FracTourn m) :let F:Digraph (Fin 6):=⟨fun a b=>(a=0/\b=1)\/(a=2/\b=1)\/(a=3/\b=2)\/(a=5/\b=4)⟩
 ae F T<=(m:ℝ) ^ 6/16:=by
 intro F;have heq:=a7
  { toFun|0=>.inl 0|1=>.inl 1|2=>.inl 2|3=>.inl 3|4=>.inr 1|5=>.inr 0
    invFun|.inl 0=>0|.inl 1=>1|.inl 2=>2|.inl 3=>3|.inr 0=>5|.inr 1=>4
    left_inv:=fun i=>by fin_cases i <;> rfl
    right_inv:=fun i=>by rcases i with i|i <;> fin_cases i <;> rfl }
  (D₁:=F) (D₂:=b4 (aa (ai 1 2)) b9)
  (fun a b=>by
   fin_cases a <;> fin_cases b <;>
    simp[F,b4,kf,b9]) T
 rw[heq,e5];have h1:=(aq _).mp jw m T;have h2:(digraphEdgeFinset (aa (ai 1 2))).card=3:=by rw[a9 _ (e0 1 2)];unfold cx;rw[card_eq_sum_ones,sum_filter,Fin.sum_univ_four];norm_num [ai]
 rw[h2,Fintype.card_fin] at h1;rw[dp]
 calc
  ae (aa (ai 1 2)) T*((m:ℝ) ^ 2/2)
   <= ((1/2:ℝ) ^ 3*(m:ℝ) ^ 4)*((m:ℝ) ^ 2/2):=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  _ = (m:ℝ) ^ 6/16:= by ring
theorem lv:ak (aa (ai 1 4)):=by
 rw[aq];intro m hm T;let F:Digraph (Fin 6):=⟨fun a b=>(a=0/\b=1)\/(a=2/\b=1)\/(a=3/\b=2)\/(a=5/\b=4)⟩
 have nt:=dq F (u:=3) (v:=4) (by decide) (by decide) T
 have _ih:ae (df F 4 3) T=ae (aa (ai 1 4)) T:=
  a7 (Equiv.refl _) (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F,df,aa,ai]) T
 let F2:Digraph (Fin 6):=⟨fun a b=>(a=0/\b=1)\/(a=2/\b=1)\/(a=3/\b=4)\/(a=5/\b=4)⟩
 have _hw:=dq F2 (u:=2) (v:=3) (by decide) (by decide) T
 have _gz:ae (df F2 2 3) T=ae (df F 3 4) T:=
  a7
   { toFun|0=>5|1=>4|2=>3|3=>2|4=>1|5=>0
     invFun|0=>5|1=>4|2=>3|3=>2|4=>1|5=>0
     left_inv:=fun i=>by fin_cases i <;> rfl
     right_inv:=fun i=>by fin_cases i <;> rfl }
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F,F2,df]) T
 have _gy:ae (df F2 3 2) T=ae (df F 3 4) T:=
  a7
   (Equiv.refl _)
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F,F2,df]) T
 let p11:Digraph (Fin 3):=⟨fun a b=>(a=0/\b=1)\/(a=2/\b=1)⟩
 have hF2:ae F2 T=ae p11 T ^ 2:=by
  have heq:=a7
   { toFun|0=>.inl 0|1=>.inl 1|2=>.inl 2|3=>.inr 0|4=>.inr 1|5=>.inr 2
     invFun|.inl 0=>0|.inl 1=>1|.inl 2=>2|.inr 0=>3|.inr 1=>4|.inr 2=>5
     left_inv:=fun i=>by fin_cases i <;> rfl
     right_inv:=fun i=>by rcases i with i|i <;> fin_cases i <;> rfl }
   (D₁:=F2) (D₂:=b4 p11 p11)
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F2,b4,p11]) T
  rw[heq,e5,sq]
 have zc:(m:ℝ) ^ 3/4<=ae p11 T:=by
  have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);have tb:ae p11 T=∑ y:Fin m,T.inDeg y ^ 2:=by
   unfold ae;have he:digraphEdgeFinset p11={(0,1),(2,1)}:=by ext ⟨a,b⟩;rw[mem_digraphEdgeFinset];fin_cases a <;> fin_cases b <;> simp[p11]
   have hne:((0:Fin 3),(1:Fin 3)) ≠ (2,1):=by simp
   have _do:∀ f:Fin 3->Fin m,ag p11 T f=T.A (f 0) (f 1)*T.A (f 2) (f 1):=by intro f;unfold ag;exact (prod_congr (by convert he) fun _ _=>rfl).trans (prod_pair hne)
   rw[sum_congr rfl fun f _=>_do f]
   let e:Fin m × Fin m × Fin m ≃ (Fin 3->Fin m):=
    { toFun:=fun ⟨y,a,c⟩ i=>match i with|0=>a|1=>y|2=>c
      invFun:=fun f=>(f 1,f 0,f 2)
      left_inv:=fun ⟨y,a,c⟩=>rfl
      right_inv:=fun f=>by funext i;fin_cases i <;> rfl }
   rw[<-Fintype.sum_equiv e _ _ fun _=>rfl,Fintype.sum_prod_type]
   refine sum_congr rfl fun y _=> ?_
   rw[Fintype.sum_prod_type,sq,FracTourn.inDeg,Finset.sum_mul_sum];rfl
  rw[tb];have hcs:=sum_mul_sq_le_sq_mul_sq univ (fun _:Fin m=>(1:ℝ)) T.inDeg
  have yp:∑ y:Fin m,T.inDeg y=(m:ℝ) ^ 2/2:=by rw[<-T.sum_A_eq,Fintype.sum_prod_type,sum_comm];rfl
  simp only[one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,yp] at hcs;nlinarith
 have _c1:(m:ℝ) ^ 6/32<=ae (df F 3 4) T:=by
  have hsq:((m:ℝ) ^ 3/4) ^ 2<=ae p11 T ^ 2:=
   pow_le_pow_left₀ (by positivity) zc 2
  linarith
 have _h4:ae F T<=(m:ℝ) ^ 6/16:=iv T;have he:(digraphEdgeFinset (aa (ai 1 4))).card=5:=by rw[a9 _ (e0 1 4)];unfold cx;rw[card_eq_sum_ones,sum_filter,Fin.sum_univ_six];norm_num [ai]
 rw[he,Fintype.card_fin];linarith
theorem et:ak (aa cw):=by
 rw[aq];intro m hm T;let F1:Digraph (Fin 3):=⟨fun a b=>a=1/\b=2⟩
 have nt:=dq F1 (u:=0) (v:=1) (by decide) (by decide) T
 have hF1:ae F1 T=(m:ℝ) ^ 3/2:=by
  have heq:=a7
   { toFun|0=>.inr 0|1=>.inl 0|2=>.inl 1
     invFun|.inl 0=>1|.inl 1=>2|.inr 0=>0
     left_inv:=fun i=>by fin_cases i <;> rfl
     right_inv:=fun i=>by rcases i with i|i <;> fin_cases i <;> rfl }
   (D₁:=F1) (D₂:=b4 b9 (⟨fun _ _=>False⟩:Digraph (Fin 1)))
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[F1,b4,b9]) T
  rw[heq,e5,dp];have _hh:ae (⟨fun _ _=>False⟩:Digraph (Fin 1)) T=(m:ℝ):=by
   have _b8:∀ (D:Digraph (Fin 1)),(∀ a b,¬ D.Adj a b)->ae D T=(m:ℝ):=by
    intro D hD;unfold ae;have h1:∀ f:Fin 1->Fin m,ag D T f=1:=fun f=>by
     unfold ag;exact prod_eq_one fun p hp=>(hD p.1 p.2 (mem_digraphEdgeFinset.mp hp)).elim
    exact (sum_congr rfl fun f _=>h1 f).trans (by
     rw[sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_one])
   exact _b8 _ fun _ _ h=>h
  rw[_hh];ring
 let p2:=df F1 0 1;let p11:=df F1 1 0;have heq:ae (aa cw) T=ae p2 T*ae p11 T:=by
  have h:=a7
   { toFun|0=>.inl 0|1=>.inl 1|2=>.inl 2|3=>.inr 1|4=>.inr 0|5=>.inr 2
     invFun|.inl 0=>0|.inl 1=>1|.inl 2=>2|.inr 0=>4|.inr 1=>3|.inr 2=>5
     left_inv:=fun i=>by fin_cases i <;> rfl
     right_inv:=fun i=>by rcases i with i|i <;> fin_cases i <;> rfl }
   (D₁:=aa cw) (D₂:=b4 p2 p11)
   (fun a b=>by fin_cases a <;> fin_cases b <;> simp[aa,cw,b4,p2,p11,df,F1]) T
  rw[h,e5]
 have he:(digraphEdgeFinset (aa cw)).card=4:=by rw[a9 _ k6];unfold cx;rw[card_eq_sum_ones,sum_filter];rw[Fin.sum_univ_six];simp[cw]
 rw[he,Fintype.card_fin,heq];have y8:(1/2:ℝ) ^ 4*(m:ℝ) ^ 6=(m:ℝ) ^ 6/16:=by ring
 rw[y8];have yq:ae p2 T+ae p11 T=(m:ℝ) ^ 3/2:=nt.trans hF1;have wd:4*(ae p2 T*ae p11 T) =(ae p2 T+ae p11 T) ^ 2-(ae p2 T-ae p11 T) ^ 2:=by ring
 rw[yq] at wd;nlinarith [sq_nonneg (ae p2 T-ae p11 T)]
section SkewPathIdentities
lemma l6 {m:ℕ} {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) (a b:Fin m->ℝ) :dotProduct (Uᵀ *ᵥ a) b=- dotProduct a (Uᵀ *ᵥ b):=by
 simp only[dotProduct,Matrix.mulVec,mul_sum,sum_mul,Matrix.transpose_apply];rw[sum_comm,<-sum_neg_distrib];refine sum_congr rfl fun i _=> ?_
 rw[<-sum_neg_distrib];refine sum_congr rfl fun j _=>by rw[hskew i j];ring
lemma d5 {m:ℕ} {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) (i j:ℕ) (v:Fin m->ℝ) :dotProduct (ah Uᵀ i v) (ah Uᵀ j v) =(-1:ℝ) ^ i*dotProduct v (ah Uᵀ (i+j) v):=by
 induction i generalizing j with
 | zero=>simp[ah]
 | succ i ih=>
  have nn:∀ r,ah Uᵀ (r+1) v=Uᵀ *ᵥ ah Uᵀ r v:=fun _=>rfl
  rw[nn i,l6 hskew,show Uᵀ *ᵥ ah Uᵀ j v=ah Uᵀ (j+1) v from rfl,ih (j+1),show i+(j+1)=i+1+j by omega,pow_succ]
  ring
lemma g0 {m:ℕ} {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) (s:ℕ) :dotProduct (fun _=>1) (ah Uᵀ (2*s+1) (fun _=>1))=0:=by
 have h1:=d5 hskew s (s+1) (fun _=>1)
 have h2:=d5 hskew (s+1) s (fun _=>1)
 rw[show s+(s+1)=2*s+1 by omega] at h1
 rw[show s+1+s=2*s+1 by omega,dotProduct_comm,pow_succ] at h2
 have y8:(-1:ℝ) ^ s ≠ 0:=pow_ne_zero s (by norm_num)
 have:(-1:ℝ) ^ s*dotProduct (fun _=>1) (ah Uᵀ (2*s+1) (fun _=>1))=0:=by linarith
 exact (mul_eq_zero.mp this).resolve_left y8
lemma gf {m:ℕ} [NeZero m] {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) (k:ℕ) :dotProduct (fun _=>1) (ah Uᵀ (2*k) (fun _=>1)) =(-1:ℝ) ^ k*(m:ℝ) ^ (2*k+1)*a6 U k:=by
 have h1:=d5 hskew k k (fun _=>1)
 rw[show k+k=2*k by omega] at h1
 have hsq:dotProduct (ah Uᵀ k (fun _=>1)) (ah Uᵀ k (fun _=>1)) =(m:ℝ) ^ (2*k+1)*a6 U k:=by unfold a6;have su:(m:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr NeZero.out;simp only[dotProduct,sq];field_simp[su]
 have _gn:((-1:ℝ) ^ k) ^ 2=1:=by rw[<-pow_mul,mul_comm];exact Even.neg_one_pow ⟨k,by omega⟩
 rw[hsq] at h1
 calc
  dotProduct (fun _=>1) (ah Uᵀ (2*k) (fun _=>1))
   = ((-1:ℝ) ^ k) ^ 2*dotProduct (fun _=>1) (ah Uᵀ (2*k) (fun _=>1)):= by rw[_gn,one_mul]
  _ = (-1:ℝ) ^ k*((-1:ℝ) ^ k*dotProduct (fun _=>1) (ah Uᵀ (2*k) (fun _=>1))):= by ring
  _ = (-1:ℝ) ^ k*(m:ℝ) ^ (2*k+1)*a6 U k:= by rw[<-h1];ring
lemma ea {m:ℕ} {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) {i j:ℕ} (_dv:(i+j) % 2=1) :dotProduct (ah Uᵀ i (fun _=>1)) (ah Uᵀ j (fun _=>1))=0:=by
 rw[d5 hskew i j (fun _=>1),show i+j=2*((i+j)/2)+1 by omega,g0 hskew,mul_zero]
lemma cg {m:ℕ} [NeZero m] {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) {i j:ℕ} (k:ℕ) (heq:i+j=2*k) :dotProduct (ah Uᵀ i (fun _=>1)) (ah Uᵀ j (fun _=>1)) =(-1:ℝ) ^ (i+k)*(m:ℝ) ^ (2*k+1)*a6 U k:=by
 rw[d5 hskew i j (fun _=>1),heq,gf hskew k,pow_add];ring
lemma ip {m:ℕ} [NeZero m] {U:Matrix (Fin m) (Fin m) ℝ}
 (hskew:∀ i j,U i j=-U j i) :a6 U 1 ^ 2<=a6 U 2:=by
 have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero NeZero.out);have hcs:=sum_mul_sq_le_sq_mul_sq univ (fun _:Fin m=>(1:ℝ))
  (ah Uᵀ 2 (fun _=>1))
 have sx:∑ x:Fin m,1*ah Uᵀ 2 (fun _=>1) x = - (m:ℝ) ^ 3*a6 U 1:=by
  have h:=gf hskew 1;change ∑ x:Fin m,1*ah Uᵀ 2 (fun _=>1) x=(-1:ℝ) ^ 1*(m:ℝ) ^ 3*a6 U 1 at h
  linarith
 have _hu:∑ _x:Fin m,(1:ℝ) ^ 2=(m:ℝ):=by simp
 have _dd:∑ x:Fin m,(ah Uᵀ 2 (fun _=>1) x) ^ 2=(m:ℝ) ^ 5*a6 U 2:=by unfold a6;field_simp[na.ne']
 rw[sx,_hu,_dd] at hcs;nlinarith [pow_pos na 6]
lemma ie {m:ℕ} [NeZero m] (T:FracTourn m) :a6 (Matrix.of T.skewU) 1<=1/12:=by
 have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero NeZero.out);have xg:∃ σ:Equiv.Perm (Fin m),Monotone (fun i:Fin m=>T.inDeg (σ i)):=by
  let l:=List.finRange m;let f:Fin m->ℝ:=T.inDeg;let p5:=l.mergeSort (fun a b=>decide (f a<=f b))
  have og:p5.Perm l:=List.mergeSort_perm l _;have hlen:p5.length=m:=by rw[og.length_eq,List.length_finRange]
  have rj:p5.Pairwise (fun a b=>f a<=f b):=by
   have hp:=List.pairwise_mergeSort (le:=fun a b=>decide (f a<=f b))
    (by intro a b c hab hbc;simp only[decide_eq_true_eq] at hab hbc ⊢;linarith)
    (by intro a b;simp only[Bool.or_eq_true,decide_eq_true_eq];exact le_total (f a) (f b))
    l
   exact hp.imp fun h=>decide_eq_true_eq.mp h
  let g:Fin m->Fin m:=fun i=>p5.get ⟨i.val,by omega⟩
  have _bs:p5.Nodup:=og.nodup_iff.mpr (List.nodup_finRange m);have _eh:Function.Injective g:=fun i j hij=>by
   have n1:=(List.nodup_iff_injective_get.mp _bs) hij;exact Fin.ext (by simpa using congrArg Fin.val n1)
  let σ:Equiv.Perm (Fin m):=Equiv.ofBijective g (Finite.injective_iff_bijective.mp _eh);refine ⟨σ,fun i j hij=> ?_⟩
  rcases eq_or_lt_of_le hij with rfl|hlt
  . exact le_rfl
  . exact List.pairwise_iff_get.mp rj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ hlt
 obtain ⟨σ,wu⟩:=xg;let d:Fin m->ℝ:=fun i=>T.inDeg (σ i)
 let s:Fin m->ℝ:=fun i=>(i.val:ℝ)+1/2
 have sb:∀ k:ℕ,k<=m ->(∑ i:Fin m,if i.val < k then s i else 0) <=(∑ i:Fin m,if i.val < k then d i else 0):=by
  intro k hk;let S:Finset (Fin m):=univ.filter fun i=>i.val < k
  have pl:S.card=k:=by
   have:S=univ.map ⟨fun i:Fin k=>(⟨i.val,by omega⟩:Fin m),fun _ _ h=>Fin.ext (congrArg (fun x:Fin m=>x.val) h)⟩:=by ext i;simp only[S,mem_filter,mem_univ,true_and,mem_map];exact ⟨fun hi=>⟨⟨i.val,hi⟩,rfl⟩,fun ⟨j,hj⟩=>by rw[<-hj];exact j.isLt⟩
   rw[this,card_map,card_univ,Fintype.card_fin]
  have _ig:∑ i ∈ S,s i=(k:ℝ) ^ 2/2:=by
   have h1:∀ r:ℕ,r<=m ->∑ i ∈ univ.filter (fun i:Fin m=>i.val < r),((i.val:ℝ)+1/2)=(r:ℝ) ^ 2/2:=by
    intro r hr;induction r with
    | zero=>simp
    | succ r ih=>
     have heq:(univ.filter fun i:Fin m=>i.val < r+1) =insert ⟨r,by omega⟩ (univ.filter fun i:Fin m=>i.val < r):=by ext i;simp only[mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff];omega
     rw[heq,sum_insert (by simp),ih (by omega)];push_cast;ring
   exact h1 k hk
  have _fw:(k:ℝ) ^ 2/2<=∑ i ∈ S,d i:=by
   have nd:∑ i ∈ S,∑ j ∈ S,T.A (σ j) (σ i)<=∑ i ∈ S,d i:=by
    refine sum_le_sum fun i _=> ?_
    unfold d FracTourn.inDeg;rw[<-Equiv.sum_comp σ (fun y=>T.A y (σ i))]
    exact sum_le_univ_sum_of_nonneg fun j=>T.nonneg _ _
   have _hy:2*(∑ i ∈ S,∑ j ∈ S,T.A (σ j) (σ i))=(k:ℝ) ^ 2:=by
    have sa:∑ i ∈ S,∑ j ∈ S,T.A (σ j) (σ i)=∑ i ∈ S,∑ j ∈ S,T.A (σ i) (σ j):=by rw[sum_comm]
    calc
     2*(∑ i ∈ S,∑ j ∈ S,T.A (σ j) (σ i))
      = (∑ i ∈ S,∑ j ∈ S,T.A (σ i) (σ j))+(∑ i ∈ S,∑ j ∈ S,T.A (σ j) (σ i)):= by linarith
     _ = ∑ i ∈ S,∑ j ∈ S,(T.A (σ i) (σ j)+T.A (σ j) (σ i)):= by simp_rw[<-sum_add_distrib]
     _ = ∑ _i ∈ S,∑ _j ∈ S,(1:ℝ):= by refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>T.tour _ _
     _ = (k:ℝ) ^ 2:= by simp[pl,sq]
   linarith
  simp only[<-sum_filter];linarith
 have sd:∑ i:Fin m,(d i-s i)=0:=by
  have _bf:∑ i:Fin m,s i=(m:ℝ) ^ 2/2:=by
   have h1:∀ r:ℕ,∑ i ∈ range r,((i:ℝ)+1/2)=(r:ℝ) ^ 2/2:=by
    intro r;induction r with
    | zero=>simp
    | succ r ih=>rw[sum_range_succ,ih];push_cast;ring
   rw[show (∑ i:Fin m,s i)=∑ i ∈ range m,((i:ℝ)+1/2) from
    sum_bij (fun i _=>i.val) (fun i _=>mem_range.mpr i.isLt)
     (fun _ _ _ _ h=>Fin.ext h) (fun r hr=>⟨⟨r,mem_range.mp hr⟩,mem_univ _,rfl⟩)
     (fun _ _=>rfl)]
   exact h1 m
  have tz:∑ i:Fin m,d i=(m:ℝ) ^ 2/2:=by have:=Equiv.sum_comp σ T.inDeg;rw[show (∑ i:Fin m,d i)=∑ y:Fin m,T.inDeg y from this];rw[<-T.sum_A_eq,Fintype.sum_prod_type,sum_comm];rfl
  rw[sum_sub_distrib,_bf,tz];ring
 have _an:∀ g:Fin m->ℝ,Monotone g->∑ i:Fin m,(d i-s i)*g i<=0:=by
  intro g hg;let P:ℕ->ℝ:=fun k=>∑ i:Fin m,if i.val < k then d i-s i else 0
  have hP0:P 0=0:=by simp[P]
  have hPm:P m=0:=by simp only[P,show ∀ i:Fin m,i.val < m from fun i=>i.isLt,↓reduceIte];exact sd
  have _hp:∀ k,k<=m ->0<=P k:=fun k hk=>by
   have h:=sb k hk;simp only[P,sum_ite,sum_const_zero,add_zero,sum_sub_distrib] at h ⊢;linarith
  have _b5:∀ r:ℕ,(hr:r<=m)->∀ last:ℝ,(∀ i:Fin m,i.val < r->g i<=last)->∑ i:Fin m,(if i.val < r then (d i-s i)*g i else 0)<=P r*last:=by
   intro r hr;induction r with
   | zero=>intro last _;simp[hP0]
   | succ r ih=>
    intro last hlast;have nn:(∑ i:Fin m,if i.val < r+1 then (d i-s i)*g i else 0) =(∑ i:Fin m,if i.val < r then (d i-s i)*g i else 0) +(d ⟨r,by omega⟩ - s ⟨r,by omega⟩)*g ⟨r,by omega⟩:=by
     have:∀ i:Fin m,(if i.val < r+1 then (d i-s i)*g i else 0) =(if i.val < r then (d i-s i)*g i else 0) +(if i=⟨r,by omega⟩ then (d i-s i)*g i else 0):=by
      intro i;by_cases hi:i.val < r
      . have hne:i ≠ ⟨r,by omega⟩:=fun h=>by have hv:=congrArg Fin.val h;dsimp only at hv;omega
        simp[hi,show i.val < r+1 by omega,hne]
      . by_cases he:i.val=r
        . have heq:i=⟨r,by omega⟩:=Fin.ext he
          simp[heq,show r < r+1 by omega]
        . have hne:i ≠ ⟨r,by omega⟩:=fun h=>by have hv:=congrArg Fin.val h;dsimp only at hv;omega
          simp[hi,show ¬ (i.val < r+1) by omega,hne]
     simp_rw[this,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    have _cx:P (r+1)=P r+(d ⟨r,by omega⟩ - s ⟨r,by omega⟩):=by
     have:∀ i:Fin m,(if i.val < r+1 then d i-s i else 0) =(if i.val < r then d i-s i else 0) +(if i=⟨r,by omega⟩ then d i-s i else 0):=by
      intro i;by_cases hi:i.val < r
      . have hne:i ≠ ⟨r,by omega⟩:=fun h=>by have hv:=congrArg Fin.val h;dsimp only at hv;omega
        simp[hi,show i.val < r+1 by omega,hne]
      . by_cases he:i.val=r
        . have heq:i=⟨r,by omega⟩:=Fin.ext he
          simp[heq,show r < r+1 by omega]
        . have hne:i ≠ ⟨r,by omega⟩:=fun h=>by have hv:=congrArg Fin.val h;dsimp only at hv;omega
          simp[hi,show ¬ (i.val < r+1) by omega,hne]
     simp only[P];simp_rw[this,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    have h1:=ih (by omega) (g ⟨r,by omega⟩) (fun i hi=>hg (show i.val<=r by omega))
    have hgr:g ⟨r,by omega⟩<=last:=hlast ⟨r,by omega⟩ (by dsimp only;omega)
    have _h2:0<=P (r+1):=_hp (r+1) hr;rw[nn,_cx];nlinarith
  have h0:=_b5 m le_rfl (g ⟨m-1,by have:=NeZero.pos m;omega⟩)
   (fun i hi=>hg (show i.val<=m-1 by omega))
  simp only[show ∀ i:Fin m,i.val < m from fun i=>i.isLt,↓reduceIte,hPm,zero_mul] at h0
  exact h0
 have h1:=_an d wu;have h2:=_an s (fun i j hij=>by dsimp only[s];linarith [Nat.cast_le (α:=ℝ).mpr hij])
 have _ex:∑ i:Fin m,d i ^ 2<=∑ i:Fin m,s i ^ 2:=by
  have ha:∑ i:Fin m,d i ^ 2<=∑ i:Fin m,s i*d i:=by simp_rw[sub_mul,sum_sub_distrib,<-sq] at h1;linarith
  have hb:∑ i:Fin m,s i*d i<=∑ i:Fin m,s i ^ 2:=by
   simp_rw[sub_mul,sum_sub_distrib,<-sq] at h2;have hc:∑ i:Fin m,d i*s i=∑ i:Fin m,s i*d i:=sum_congr rfl fun i _=>mul_comm _ _
   linarith
  linarith
 have _di:∑ i:Fin m,s i ^ 2<=(m:ℝ) ^ 3/3:=by
  have h1:∀ r:ℕ,∑ i ∈ range r,((i:ℝ)+1/2) ^ 2=(r:ℝ)*(4*(r:ℝ) ^ 2-1)/12:=by
   intro r;induction r with
   | zero=>simp
   | succ r ih=>rw[sum_range_succ,ih];push_cast;ring
  rw[show (∑ i:Fin m,s i ^ 2)=∑ i ∈ range m,((i:ℝ)+1/2) ^ 2 from
   sum_bij (fun i _=>i.val) (fun i _=>mem_range.mpr i.isLt)
    (fun _ _ _ _ h=>Fin.ext h) (fun r hr=>⟨⟨r,mem_range.mp hr⟩,mem_univ _,rfl⟩)
    (fun _ _=>rfl),h1 m]
  nlinarith
 have _h5:∑ i:Fin m,(d i-(m:ℝ)/2) ^ 2<=(m:ℝ) ^ 3/12:=by
  have tz:∑ i:Fin m,d i=(m:ℝ) ^ 2/2:=by have:=Equiv.sum_comp σ T.inDeg;rw[show (∑ i:Fin m,d i)=∑ y:Fin m,T.inDeg y from this];rw[<-T.sum_A_eq,Fintype.sum_prod_type,sum_comm];rfl
  have xf:∑ i:Fin m,(d i-(m:ℝ)/2) ^ 2 =(∑ i:Fin m,d i ^ 2)-(m:ℝ)*(∑ i:Fin m,d i)+(m:ℝ)*((m:ℝ)/2) ^ 2:=by
   have:∀ i:Fin m,(d i-(m:ℝ)/2) ^ 2=d i ^ 2-(m:ℝ)*d i+((m:ℝ)/2) ^ 2:=fun _=>by ring
   simp_rw[this,sum_add_distrib,sum_sub_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw[xf,tz];linarith
 unfold a6;have heq:∑ x:Fin m,(ah (Matrix.of T.skewU)ᵀ 1 (fun _=>1) x) ^ 2 =∑ i:Fin m,(d i-(m:ℝ)/2) ^ 2:=by
  rw[<-Equiv.sum_comp σ];refine sum_congr rfl fun i _=> ?_
  congr 1;simp only[ah,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply,FracTourn.skewU,mul_one,d,FracTourn.inDeg,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
 rw[heq,show (1:ℝ)/(m:ℝ) ^ (2*1+1)*∑ i:Fin m,(d i-(m:ℝ)/2) ^ 2 =(∑ i:Fin m,(d i-(m:ℝ)/2) ^ 2)/(m:ℝ) ^ 3 by ring,div_le_iff₀ (pow_pos na 3)];linarith
lemma ix {m:ℕ} [NeZero m] (T:FracTourn m) (v:Fin m->ℝ) :(fun x:Fin m=>∑ y:Fin m,T.A y x*v y) =fun x:Fin m=>((Matrix.of T.skewU)ᵀ *ᵥ v) x+(1/2:ℝ)*(∑ y:Fin m,v y):=by funext x;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply,FracTourn.skewU,mul_sum,<-sum_add_distrib];exact sum_congr rfl fun y _=>by ring
lemma je {m:ℕ} [NeZero m] (T:FracTourn m) (v:Fin m->ℝ) :(fun x:Fin m=>∑ y:Fin m,T.A x y*v y) =fun x:Fin m=>- (((Matrix.of T.skewU)ᵀ *ᵥ v) x)+(1/2:ℝ)*(∑ y:Fin m,v y):=by
 funext x;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply,FracTourn.skewU,mul_sum,<-sum_neg_distrib,<-sum_add_distrib];exact sum_congr rfl fun y _=>by
  rw[show T.A x y=1-T.A y x by linarith [T.tour x y]];ring
lemma li {m:ℕ} [NeZero m] (T:FracTourn m) (x:Fin m) :(∑ a:Fin m,∑ b:Fin m,T.A a b*T.A b x) =ah (Matrix.of T.skewU)ᵀ 2 (fun _=>1) x +((m:ℝ)/2)*ah (Matrix.of T.skewU)ᵀ 1 (fun _=>1) x +(m:ℝ) ^ 2/4:=by
 let U:Matrix (Fin m) (Fin m) ℝ:=Matrix.of T.skewU;have h1:∀ b:Fin m,∑ a:Fin m,T.A a b=ah Uᵀ 1 (fun _=>1) b+(m:ℝ)/2:=by
  intro b;have h:=congrFun (ix T (fun _=>1)) b
  simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h;have h':ah Uᵀ 1 (fun _=>1) b=((Matrix.of T.skewU)ᵀ *ᵥ fun _=>1) b:=rfl
  rw[h,h'];ring
 have hs1:∑ b:Fin m,(ah Uᵀ 1 (fun _=>1) b+(m:ℝ)/2)=(m:ℝ) ^ 2/2:=by
  rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];have _dv:∑ b:Fin m,ah Uᵀ 1 (fun _=>1) b=0:=by
   have h:=g0 (U:=U) T.skewU_skew 0
   simpa [dotProduct] using h
  rw[_dv];ring
 calc
  ∑ a,∑ b,T.A a b*T.A b x
   = ∑ b,T.A b x*(∑ a,T.A a b):= by
    rw[sum_comm];exact sum_congr rfl fun b _=>by
     rw[mul_sum];exact sum_congr rfl fun a _=>by ring
  _ = ∑ b,T.A b x*(ah Uᵀ 1 (fun _=>1) b+(m:ℝ)/2):=
   sum_congr rfl fun b _=>by rw[h1 b]
  _ = (Uᵀ *ᵥ (fun b=>ah Uᵀ 1 (fun _=>1) b+(m:ℝ)/2)) x+(1/2)*(m:ℝ) ^ 2/2:= by
   have:=congrFun (ix T (fun b=>ah Uᵀ 1 (fun _=>1) b+(m:ℝ)/2)) x
   rw[hs1] at this;linarith
  _ = ah Uᵀ 2 (fun _=>1) x+((m:ℝ)/2)*ah Uᵀ 1 (fun _=>1) x+(m:ℝ) ^ 2/4:= by
   have tv:(Uᵀ *ᵥ (fun b=>ah Uᵀ 1 (fun _=>1) b+(m:ℝ)/2)) x =ah Uᵀ 2 (fun _=>1) x+((m:ℝ)/2)*ah Uᵀ 1 (fun _=>1) x:=by simp only[Matrix.mulVec,dotProduct,mul_add,sum_add_distrib,ah];congr 1;rw[mul_sum];exact sum_congr rfl fun b _=>by ring
   rw[tv];ring
lemma k7 {m:ℕ} [NeZero m] (T:FracTourn m) (x:Fin m) :(∑ a:Fin m,∑ b:Fin m,∑ c:Fin m,∑ d:Fin m,T.A a b*T.A c b*T.A d c*T.A x d) =(let U:Matrix (Fin m) (Fin m) ℝ:=Matrix.of T.skewU
 let c1:=a6 U 1
 (- ah Uᵀ 4 (fun _=>1) x -
  ((m:ℝ)/2)*ah Uᵀ 3 (fun _=>1) x +((m:ℝ) ^ 2/4)*ah Uᵀ 2 (fun _=>1) x -
  ((m:ℝ) ^ 3*(c1/2+1/8))*ah Uᵀ 1 (fun _=>1) x +(m:ℝ) ^ 4/16)):=by
 dsimp only;let U:Matrix (Fin m) (Fin m) ℝ:=Matrix.of T.skewU;let c1:=a6 U 1;let u:ℕ->Fin m->ℝ:=fun k=>ah Uᵀ k (fun _=>1)
 have _ft:∀ k (y:Fin m),(Uᵀ *ᵥ u k) y=u (k+1) y:=fun _ _=>rfl
 have rg:∀ s,∑ y:Fin m,u (2*s+1) y=0:=fun s=>by
  have h:=g0 (U:=U) T.skewU_skew s
  simpa [dotProduct,u] using h
 have _ad:∀ k,∑ y:Fin m,u (2*k) y=(-1:ℝ) ^ k*(m:ℝ) ^ (2*k+1)*a6 U k:=fun k=>by
  have h:=gf (U:=U) T.skewU_skew k
  simpa [dotProduct,u] using h
 let v1:Fin m->ℝ:=fun b=>∑ a,T.A a b
 let v2:Fin m->ℝ:=fun c=>∑ b,T.A c b*v1 b
 let v3:Fin m->ℝ:=fun d=>∑ c,T.A d c*v2 c
 have rl:(∑ a,∑ b,∑ c,∑ d,T.A a b*T.A c b*T.A d c*T.A x d)=∑ d,T.A x d*v3 d:=by
  calc
   ∑ a,∑ b,∑ c,∑ d,T.A a b*T.A c b*T.A d c*T.A x d
    = ∑ d,∑ c,∑ b,∑ a,T.A x d*(T.A d c*(T.A c b*T.A a b)):= by
     rw[show (∑ a,∑ b,∑ c,∑ d,T.A a b*T.A c b*T.A d c*T.A x d) =∑ p:(Fin m × Fin m) × (Fin m × Fin m),T.A p.1.1 p.1.2*T.A p.2.1 p.1.2*T.A p.2.2 p.2.1*T.A x p.2.2 by simp only[Fintype.sum_prod_type]]
     rw[show (∑ d,∑ c,∑ b,∑ a,T.A x d*(T.A d c*(T.A c b*T.A a b))) =∑ p:(Fin m × Fin m) × (Fin m × Fin m),T.A x p.1.1*(T.A p.1.1 p.1.2*(T.A p.1.2 p.2.1*T.A p.2.2 p.2.1)) by simp only[Fintype.sum_prod_type]]
     let es:(Fin m × Fin m) × (Fin m × Fin m) ≃ (Fin m × Fin m) × (Fin m × Fin m):=
      { toFun:=fun ⟨⟨a,b⟩,⟨c,d⟩⟩=>⟨⟨d,c⟩,⟨b,a⟩⟩
        invFun:=fun ⟨⟨d,c⟩,⟨b,a⟩⟩=>⟨⟨a,b⟩,⟨c,d⟩⟩
        left_inv:=fun ⟨⟨_,_⟩,⟨_,_⟩⟩=>rfl
        right_inv:=fun ⟨⟨_,_⟩,⟨_,_⟩⟩=>rfl }
     exact Fintype.sum_equiv es _ _ fun ⟨⟨_,_⟩,⟨_,_⟩⟩=>by simp only[es,Equiv.coe_fn_mk];ring
   _ = ∑ d,T.A x d*v3 d:= by simp only[v3,v2,v1,mul_sum]
 have hv1:∀ b,v1 b=u 1 b+(m:ℝ)/2:=fun b=>by
  have h:=congrFun (ix T (fun _=>1)) b
  simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h;have h':u 1 b=((Matrix.of T.skewU)ᵀ *ᵥ fun _=>1) b:=rfl
  change ∑ a:Fin m,T.A a b=u 1 b+(m:ℝ)/2;rw[h,h'];ring
 have _f8:∑ b:Fin m,v1 b=(m:ℝ) ^ 2/2:=by simp_rw[hv1,sum_add_distrib,rg 0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
 have hv2:∀ c,v2 c=- u 2 c-((m:ℝ)/2)*u 1 c+(m:ℝ) ^ 2/4:=by
  intro c;have h:=congrFun (je T v1) c;have tv:(Uᵀ *ᵥ v1) c=u 2 c+((m:ℝ)/2)*u 1 c:=by simp only[Matrix.mulVec,dotProduct,hv1,mul_add,sum_add_distrib];rw[show ∑ b,Uᵀ c b*u 1 b=u 2 c from rfl];congr 1;change ∑ b,Uᵀ c b*((m:ℝ)/2)=(m:ℝ)/2*∑ b,Uᵀ c b*1;rw[mul_sum];exact sum_congr rfl fun b _=>by ring
  change v2 c=_ at h;rw[_f8,tv] at h;linarith
 have _f7:∑ c:Fin m,v2 c=(m:ℝ) ^ 3*(c1+1/4):=by simp_rw[hv2,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,<-mul_sum,_ad 1,rg 0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];simp only[c1];ring
 have hv3:∀ d,v3 d=u 3 d+((m:ℝ)/2)*u 2 d-((m:ℝ) ^ 2/4)*u 1 d +(m:ℝ) ^ 3*(c1/2+1/8):=by
  intro d;have h:=congrFun (je T v2) d;have tv:(Uᵀ *ᵥ v2) d=- u 3 d-((m:ℝ)/2)*u 2 d+((m:ℝ) ^ 2/4)*u 1 d:=by
   simp only[Matrix.mulVec,dotProduct,hv2,mul_add,mul_sub,mul_neg,sum_add_distrib,sum_sub_distrib,sum_neg_distrib];rw[show ∑ c,Uᵀ d c*u 2 c=u 3 d from rfl];have ha:∑ c,Uᵀ d c*((m:ℝ)/2*u 1 c)=(m:ℝ)/2*u 2 d:=by change ∑ c,Uᵀ d c*((m:ℝ)/2*u 1 c)=(m:ℝ)/2*∑ c,Uᵀ d c*u 1 c;rw[mul_sum];exact sum_congr rfl fun c _=>by ring
   have hb:∑ c,Uᵀ d c*((m:ℝ) ^ 2/4)=(m:ℝ) ^ 2/4*u 1 d:=by change ∑ c,Uᵀ d c*((m:ℝ) ^ 2/4)=(m:ℝ) ^ 2/4*∑ c,Uᵀ d c*1;rw[mul_sum];exact sum_congr rfl fun c _=>by ring
   rw[ha,hb]
  change v3 d=_ at h;rw[_f7,tv] at h;linarith
 have _f6:∑ d:Fin m,v3 d=(m:ℝ) ^ 4/8:=by simp_rw[hv3];simp only[sum_add_distrib,sum_sub_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];have h1':=rg 1;have h2':=_ad 1;have h0':=rg 0;simp only[Nat.mul_one] at h1' h2' h0';rw[h1',h2',h0'];dsimp only[c1];ring
 rw[rl];have h:=congrFun (je T v3) x;have tv:(Uᵀ *ᵥ v3) x=u 4 x+((m:ℝ)/2)*u 3 x-((m:ℝ) ^ 2/4)*u 2 x +(m:ℝ) ^ 3*(c1/2+1/8)*u 1 x:=by
  set K:ℝ:=(m:ℝ) ^ 3*(c1/2+1/8);simp only[Matrix.mulVec,dotProduct,hv3,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib];rw[show ∑ d,Uᵀ x d*u 3 d=u 4 x from rfl];have ha:∑ d,Uᵀ x d*((m:ℝ)/2*u 2 d)=(m:ℝ)/2*u 3 x:=by change ∑ d,Uᵀ x d*((m:ℝ)/2*u 2 d)=(m:ℝ)/2*∑ d,Uᵀ x d*u 2 d;rw[mul_sum];exact sum_congr rfl fun d _=>by ring
  have hb:∑ d,Uᵀ x d*((m:ℝ) ^ 2/4*u 1 d)=(m:ℝ) ^ 2/4*u 2 x:=by change ∑ d,Uᵀ x d*((m:ℝ) ^ 2/4*u 1 d)=(m:ℝ) ^ 2/4*∑ d,Uᵀ x d*u 1 d;rw[mul_sum];exact sum_congr rfl fun d _=>by ring
  have hc:∑ d,Uᵀ x d*K=K*u 1 x:=by change ∑ d,Uᵀ x d*K=K*∑ d,Uᵀ x d*1;rw[mul_sum];exact sum_congr rfl fun d _=>by ring
  have _h3:∑ d,Uᵀ x d*((m:ℝ) ^ 3*(c1/2)+(m:ℝ) ^ 3*(1/8)) =(m:ℝ) ^ 3*(c1/2+1/8)*u 1 x:=by rw[show (m:ℝ) ^ 3*(c1/2)+(m:ℝ) ^ 3*(1/8)=K by simp[K];ring,hc]
  rw[ha,hb];linarith [hc]
 rw[_f6,tv] at h;linarith
end SkewPathIdentities
theorem f8:ak (aa (ai 2 2)):=by
 rw[aq];intro m hm T;let U:Matrix (Fin m) (Fin m) ℝ:=Matrix.of T.skewU;let u:ℕ->Fin m->ℝ:=fun k=>ah Uᵀ k (fun _=>1)
 have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);have he:(digraphEdgeFinset (aa (ai 2 2))).card=4:=by rw[a9 _ (e0 2 2)];decide
 rw[he,Fintype.card_fin];have t1:ae (aa (ai 2 2)) T =∑ x:Fin m,(∑ a:Fin m,∑ b:Fin m,T.A a b*T.A b x) ^ 2:=by
  unfold ae ag;have hE:digraphEdgeFinset (aa (ai 2 2))={(0,1),(1,2),(3,2),(4,3)}:=by ext ⟨a,b⟩;rw[mem_digraphEdgeFinset];fin_cases a <;> fin_cases b <;> simp[aa,ai]
  simp only[hE,prod_insert (by simp:((0:Fin 5),(1:Fin 5)) ∉ ({(1,2),(3,2),(4,3)}:Finset _)),prod_insert (by simp:((1:Fin 5),(2:Fin 5)) ∉ ({(3,2),(4,3)}:Finset _)),prod_insert (by simp:((3:Fin 5),(2:Fin 5)) ∉ ({(4,3)}:Finset _)),prod_singleton]
  let e:Fin m × (Fin m × Fin m) × (Fin m × Fin m) ≃ (Fin 5->Fin m):=
   { toFun:=fun ⟨x,⟨a,b⟩,⟨d,c⟩⟩ i=>match i with|0=>a|1=>b|2=>x|3=>c|4=>d
     invFun:=fun f=>(f 2,(f 0,f 1),(f 4,f 3))
     left_inv:=fun ⟨_,⟨_,_⟩,⟨_,_⟩⟩=>rfl
     right_inv:=fun f=>by funext i;fin_cases i <;> rfl }
  rw[<-Fintype.sum_equiv e _ _ fun _=>rfl,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=> ?_
  rw[Fintype.sum_prod_type,sq];simp_rw[sum_mul,mul_sum,Fintype.sum_prod_type];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>
   sum_congr rfl fun d _=>sum_congr rfl fun c _=>by simp[e];ring
 rw[t1];have xf:∑ x:Fin m,(∑ a,∑ b,T.A a b*T.A b x) ^ 2 =(m:ℝ) ^ 5*(a6 U 2-(1/4:ℝ)*a6 U 1+1/16):=by
  simp_rw[li T];have hsq:∀ x:Fin m,(u 2 x+(m:ℝ)/2*u 1 x+(m:ℝ) ^ 2/4) ^ 2 =u 2 x*u 2 x+((m:ℝ) ^ 2/4)*(u 1 x*u 1 x)+((m:ℝ) ^ 2/2)*(u 2 x*1) +(m:ℝ)*(u 2 x*u 1 x)+((m:ℝ) ^ 3/4)*(u 1 x*1)+(m:ℝ) ^ 4/16:=fun _=>by ring
  have _gb:∀ x:Fin m,(ah Uᵀ 2 (fun _=>1) x+(m:ℝ)/2*ah Uᵀ 1 (fun _=>1) x+(m:ℝ) ^ 2/4) ^ 2 =u 2 x*u 2 x+((m:ℝ) ^ 2/4)*(u 1 x*u 1 x)+((m:ℝ) ^ 2/2)*(u 2 x*1) +(m:ℝ)*(u 2 x*u 1 x)+((m:ℝ) ^ 3/4)*(u 1 x*1)+(m:ℝ) ^ 4/16:=fun x=>hsq x
  change ∑ x:Fin m,(ah Uᵀ 2 (fun _=>1) x+(m:ℝ)/2*ah Uᵀ 1 (fun _=>1) x+(m:ℝ) ^ 2/4) ^ 2=_
  simp_rw[_gb,sum_add_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];have d22:∑ x,u 2 x*u 2 x=(m:ℝ) ^ 5*a6 U 2:=by have h:=cg (U:=U) T.skewU_skew (i:=2) (j:=2) 2 rfl;simp only[dotProduct,u] at h ⊢;norm_num at h;exact h
  have d11:∑ x,u 1 x*u 1 x=(m:ℝ) ^ 3*a6 U 1:=by have h:=cg (U:=U) T.skewU_skew (i:=1) (j:=1) 1 rfl;simp only[dotProduct,u] at h ⊢;norm_num at h;exact h
  have d20:∑ x,u 2 x*1=- (m:ℝ) ^ 3*a6 U 1:=by
   have h:=cg (U:=U) T.skewU_skew (i:=2) (j:=0) 1 rfl;have h0:∀ x,ah Uᵀ 0 (fun _=>1) x=1:=fun _=>rfl
   simp only[dotProduct,h0] at h;change ∑ x,u 2 x*1=(-1:ℝ) ^ (2+1)*(m:ℝ) ^ (2*1+1)*a6 U 1 at h;rw[h];ring
  have d21:∑ x,u 2 x*u 1 x=0:=by
   have h:=ea (U:=U) T.skewU_skew (i:=2) (j:=1) (by omega)
   simp only[dotProduct,u] at h ⊢;exact h
  have d10:∑ x,u 1 x*1=0:=by
   have h:=ea (U:=U) T.skewU_skew (i:=1) (j:=0) (by omega)
   simp only[dotProduct,u,ah] at h ⊢;exact h
  rw[d22,d11,d20,d21,d10];ring
 rw[xf];have q2:=ik U T.skewU_skew T.skewU_abs_le
  [(1,1/4),(2,-1)]
  (by intro ka h;simp only[List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl <;> omega)
  (by
   intro x hx0 hx1;have hx4:x<=1/4:=hx1.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [pi_gt_three]))
   simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero];nlinarith)
 simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at q2;nlinarith [pow_pos na 5]
lemma kt {m:ℕ} [NeZero m] (T:FracTourn m) :let U:Matrix (Fin m) (Fin m) ℝ:=Matrix.of T.skewU
 a6 U 4+(3/4:ℝ)*a6 U 3-(3/16:ℝ)*a6 U 2 -
  (35/6336:ℝ)*a6 U 1<=0:=by
 intro U;have q2:=ik U T.skewU_skew T.skewU_abs_le
  [(1,35/6336),(2,3/16),(3,-3/4),(4,-1)]
  (by
   intro ka h;simp only[List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl <;> omega)
  (by
   intro x hx0 hx1;have hx9:x<=1/9:=hx1.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [pi_gt_three]))
   simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero];have hq:0<=(35/6336:ℝ)+(3/16:ℝ)*x-(3/4:ℝ)*x ^ 2-x ^ 3:=by
    have h1:x ^ 2<=x/9:=by nlinarith
    have h2:x ^ 3<=x/81:=by nlinarith
    nlinarith
   have _df:(35/6336:ℝ)*x ^ 1+((3/16:ℝ)*x ^ 2+((-3/4:ℝ)*x ^ 3+(-1:ℝ)*x ^ 4)) =x*((35/6336:ℝ)+(3/16:ℝ)*x-(3/4:ℝ)*x ^ 2-x ^ 3):=by ring
   rw[_df];exact mul_nonneg hx0 hq)
 simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at q2;linarith
lemma ks (x y:ℝ) (hx0:0<=x) (hx1:x<=1/12) (hxy:x ^ 2<=y) : -(1/2:ℝ)*x*y+(1/4:ℝ)*x ^ 3+(1/8:ℝ)*x ^ 2-(1/99:ℝ)*x<=0:=by
 have hq:-(1/4:ℝ)*x ^ 2+(1/8:ℝ)*x-(1/99:ℝ)<=0:=by
  have hp:0<=(1/12-x)*(1/8-(1/4)*(x+1/12)):=
   mul_nonneg (by linarith) (by linarith)
  have hC:-(1/4:ℝ)*(1/12) ^ 2+(1/8)*(1/12)-1/99<=0:=by norm_num
  nlinarith
 nlinarith
theorem ku:ak (aa cn):=by
 rw[aq];intro m hm T;let U:Matrix (Fin m) (Fin m) ℝ:=Matrix.of T.skewU;let u:ℕ->Fin m->ℝ:=fun k=>ah Uᵀ k (fun _=>1)
 set c1:=a6 U 1;set c2:=a6 U 2;set c3:=a6 U 3;set c4:=a6 U 4;have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);have he:(digraphEdgeFinset (aa cn)).card=8:=by rw[a9 _ ko];decide
 rw[he,Fintype.card_fin];have t1:ae (aa cn) T =∑ x:Fin m,(∑ a,∑ b,∑ c,∑ d,T.A a b*T.A c b*T.A d c*T.A x d) ^ 2:=by
  unfold ae ag;have hE:digraphEdgeFinset (aa cn) ={(0,1),(2,1),(3,2),(4,3),(4,5),(5,6),(6,7),(8,7)}:=by ext ⟨a,b⟩;rw[mem_digraphEdgeFinset];fin_cases a <;> fin_cases b <;> simp[aa,cn]
  simp only[hE,prod_insert (by simp:((0:Fin 9),(1:Fin 9)) ∉ ({(2,1),(3,2),(4,3),(4,5),(5,6),(6,7),(8,7)}:Finset _)),prod_insert (by simp:((2:Fin 9),(1:Fin 9)) ∉ ({(3,2),(4,3),(4,5),(5,6),(6,7),(8,7)}:Finset _)),prod_insert (by simp:((3:Fin 9),(2:Fin 9)) ∉ ({(4,3),(4,5),(5,6),(6,7),(8,7)}:Finset _)),prod_insert (by simp:((4:Fin 9),(3:Fin 9)) ∉ ({(4,5),(5,6),(6,7),(8,7)}:Finset _)),prod_insert (by simp:((4:Fin 9),(5:Fin 9)) ∉ ({(5,6),(6,7),(8,7)}:Finset _)),prod_insert (by simp:((5:Fin 9),(6:Fin 9)) ∉ ({(6,7),(8,7)}:Finset _)),prod_insert (by simp:((6:Fin 9),(7:Fin 9)) ∉ ({(8,7)}:Finset _)),prod_singleton]
  let e:Fin m × ((Fin m × Fin m) × (Fin m × Fin m)) × ((Fin m × Fin m) × (Fin m × Fin m)) ≃ (Fin 9->Fin m):=
   { toFun:=fun ⟨x,⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨a',b'⟩,⟨c',d'⟩⟩⟩ i=>
      match i with|0=>a|1=>b|2=>c|3=>d|4=>x|5=>d'|6=>c'|7=>b'|8=>a'
     invFun:=fun f=>(f 4,((f 0,f 1),(f 2,f 3)),((f 8,f 7),(f 6,f 5)))
     left_inv:=fun ⟨_,⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩=>rfl
     right_inv:=fun f=>by funext i;fin_cases i <;> rfl }
  rw[<-Fintype.sum_equiv e _ _ fun _=>rfl,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _=> ?_
  rw[Fintype.sum_prod_type,sq];simp_rw[sum_mul,mul_sum,Fintype.sum_prod_type];refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>
   sum_congr rfl fun c _=>sum_congr rfl fun d _=>
   sum_congr rfl fun a' _=>sum_congr rfl fun b' _=>
   sum_congr rfl fun c' _=>sum_congr rfl fun d' _=>by simp[e];ring
 rw[t1];have xf:∑ x:Fin m,(∑ a,∑ b,∑ c,∑ d,T.A a b*T.A c b*T.A d c*T.A x d) ^ 2 =(m:ℝ) ^ 9*((c4+(3/4:ℝ)*c3-(3/16:ℝ)*c2-(35/6336:ℝ)*c1) +(-(1/2:ℝ)*c1*c2+(1/4:ℝ)*c1 ^ 3+(1/8:ℝ)*c1 ^ 2-(1/99:ℝ)*c1) +(1/256:ℝ)):=by
  simp_rw[k7 T];set k4:ℝ:=-1;set k3:ℝ:=-((m:ℝ)/2);set k2:ℝ:=(m:ℝ) ^ 2/4;set k1:ℝ:=-((m:ℝ) ^ 3*(c1/2+1/8));set k0:ℝ:=(m:ℝ) ^ 4/16;have hsq:∀ x:Fin m,(k4*u 4 x+k3*u 3 x+k2*u 2 x+k1*u 1 x+k0) ^ 2 =(k4^2*(u 4 x*u 4 x)+k3^2*(u 3 x*u 3 x)+k2^2*(u 2 x*u 2 x) +k1^2*(u 1 x*u 1 x)+k0^2) +(2*k4*k2*(u 4 x*u 2 x)+2*k4*k0*(u 4 x*1) +2*k3*k1*(u 3 x*u 1 x)+2*k2*k0*(u 2 x*1)) +(2*k4*k3*(u 4 x*u 3 x)+2*k4*k1*(u 4 x*u 1 x) +2*k3*k2*(u 3 x*u 2 x)+2*k3*k0*(u 3 x*1) +2*k2*k1*(u 2 x*u 1 x)+2*k1*k0*(u 1 x*1)):=fun _=>by ring
  have rl:∀ x:Fin m,(- u 4 x-(m:ℝ)/2*u 3 x+(m:ℝ) ^ 2/4*u 2 x -
   (m:ℝ) ^ 3*(c1/2+1/8)*u 1 x+(m:ℝ) ^ 4/16) ^ 2 =(k4*u 4 x+k3*u 3 x+k2*u 2 x+k1*u 1 x+k0) ^ 2:=fun _=>by ring
  change ∑ x:Fin m,(- u 4 x-(m:ℝ)/2*u 3 x+(m:ℝ) ^ 2/4*u 2 x -
   (m:ℝ) ^ 3*(c1/2+1/8)*u 1 x+(m:ℝ) ^ 4/16) ^ 2=_
  simp_rw[rl,hsq,sum_add_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];rw[show ∑ x,u 4 x*u 4 x=(m:ℝ) ^ 9*c4 by
   have h:=cg (U:=U) T.skewU_skew (i:=4) (j:=4) 4 rfl;simp only[dotProduct,u,c4] at h ⊢;norm_num at h;exact h,show ∑ x,u 3 x*u 3 x=(m:ℝ) ^ 7*c3 by
   have h:=cg (U:=U) T.skewU_skew (i:=3) (j:=3) 3 rfl;simp only[dotProduct,u,c3] at h ⊢;norm_num at h;exact h,show ∑ x,u 2 x*u 2 x=(m:ℝ) ^ 5*c2 by
   have h:=cg (U:=U) T.skewU_skew (i:=2) (j:=2) 2 rfl;simp only[dotProduct,u,c2] at h ⊢;norm_num at h;exact h,show ∑ x,u 1 x*u 1 x=(m:ℝ) ^ 3*c1 by
   have h:=cg (U:=U) T.skewU_skew (i:=1) (j:=1) 1 rfl;simp only[dotProduct,u,c1] at h ⊢;norm_num at h;exact h,show ∑ x,u 4 x*u 2 x=- (m:ℝ) ^ 7*c3 by
   have h:=cg (U:=U) T.skewU_skew (i:=4) (j:=2) 3 rfl;change ∑ x,u 4 x*u 2 x=(-1:ℝ) ^ (4+3)*(m:ℝ) ^ (2*3+1)*c3 at h;rw[h];ring,show ∑ x,u 4 x*1=(m:ℝ) ^ 5*c2 by
   have h:=cg (U:=U) T.skewU_skew (i:=4) (j:=0) 2 rfl;have h0:∀ x,ah Uᵀ 0 (fun _=>1) x=1:=fun _=>rfl
   simp only[dotProduct,h0] at h;change ∑ x,u 4 x*1=(-1:ℝ) ^ (4+2)*(m:ℝ) ^ (2*2+1)*c2 at h;rw[h];ring,show ∑ x,u 3 x*u 1 x=- (m:ℝ) ^ 5*c2 by
   have h:=cg (U:=U) T.skewU_skew (i:=3) (j:=1) 2 rfl;change ∑ x,u 3 x*u 1 x=(-1:ℝ) ^ (3+2)*(m:ℝ) ^ (2*2+1)*c2 at h;rw[h];ring,show ∑ x,u 2 x*1=- (m:ℝ) ^ 3*c1 by
   have h:=cg (U:=U) T.skewU_skew (i:=2) (j:=0) 1 rfl;have h0:∀ x,ah Uᵀ 0 (fun _=>1) x=1:=fun _=>rfl
   simp only[dotProduct,h0] at h;change ∑ x,u 2 x*1=(-1:ℝ) ^ (2+1)*(m:ℝ) ^ (2*1+1)*c1 at h;rw[h];ring,show ∑ x,u 4 x*u 3 x=0 by simpa [dotProduct,u] using ea (U:=U) T.skewU_skew (i:=4) (j:=3) (by omega),show ∑ x,u 4 x*u 1 x=0 by simpa [dotProduct,u] using ea (U:=U) T.skewU_skew (i:=4) (j:=1) (by omega),show ∑ x,u 3 x*u 2 x=0 by simpa [dotProduct,u] using ea (U:=U) T.skewU_skew (i:=3) (j:=2) (by omega),show ∑ x,u 3 x*1=0 by
   have h:=ea (U:=U) T.skewU_skew (i:=3) (j:=0) (by omega)
   simp only[dotProduct,u,ah] at h ⊢;exact h,show ∑ x,u 2 x*u 1 x=0 by simpa [dotProduct,u] using ea (U:=U) T.skewU_skew (i:=2) (j:=1) (by omega),show ∑ x,u 1 x*1=0 by
   have h:=ea (U:=U) T.skewU_skew (i:=1) (j:=0) (by omega)
   simp only[dotProduct,u,ah] at h ⊢;exact h]
  simp only[k4,k3,k2,k1,k0];ring
 rw[xf];have _eo:=kt T;have _ei:=ks c1 c2 (ke U 1) (ie T)
  (ip (U:=U) T.skewU_skew)
 have _a1:(c4+(3/4:ℝ)*c3-(3/16:ℝ)*c2-(35/6336:ℝ)*c1) +(-(1/2:ℝ)*c1*c2+(1/4:ℝ)*c1 ^ 3+(1/8:ℝ)*c1 ^ 2-(1/99:ℝ)*c1) +(1/256:ℝ)<=(1/2:ℝ) ^ 8:=
  (add_le_add (add_le_add _eo _ei) le_rfl).trans_eq (by norm_num)
 have _bw:=mul_le_mul_of_nonneg_left _a1 (pow_nonneg na.le 9)
 calc
  (m:ℝ) ^ 9*(c4+(3/4:ℝ)*c3-(3/16:ℝ)*c2-(35/6336:ℝ)*c1 +(-(1/2:ℝ)*c1*c2+(1/4:ℝ)*c1 ^ 3+(1/8:ℝ)*c1 ^ 2-(1/99:ℝ)*c1) +(1/256:ℝ))
   <= (m:ℝ) ^ 9*(1/2:ℝ) ^ 8:=_bw
  _ = (1/2:ℝ) ^ 8*(m:ℝ) ^ 9:=mul_comm _ _
private def kj {V₁ V₂:Type*} [DecidableEq V₁] [DecidableEq V₂]
 (D₁:Digraph V₁) (D₂:Digraph V₂) (a₁:V₁) (a₂:V₂) :Digraph (V₁ ⊕ {v:V₂ // v ≠ a₂}) where
 Adj
  | .inl u,.inl v=>D₁.Adj u v
  | .inr u,.inr v=>D₂.Adj u.1 v.1
  | .inl u,.inr v=>u=a₁/\D₂.Adj a₂ v.1
  | .inr u,.inl v=>v=a₁/\D₂.Adj u.1 a₂
lemma f4 {V₁ V₂:Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
 (D₁:Digraph V₁) (D₂:Digraph V₂) (a₁:V₁) (a₂:V₂)
 (ot₂:¬ D₂.Adj a₂ a₂)
 {m:ℕ} [NeZero m] (T:FracTourn m) :ae (kj D₁ D₂ a₁ a₂) T =∑ x:Fin m,aj D₁ a₁ T x*aj D₂ a₂ T x:=by
 let e:(Σ x:Fin m,{f₁:V₁->Fin m // f₁ a₁=x} × {f₂:V₂->Fin m // f₂ a₂=x}) ≃
  (V₁ ⊕ {v:V₂ // v ≠ a₂}->Fin m):=
  { toFun:=fun ⟨_,⟨f₁,_⟩,⟨f₂,_⟩⟩ v=>match v with|.inl u=>f₁ u|.inr u=>f₂ u.1
    invFun:=fun g=>
     ⟨g (.inl a₁),⟨fun u=>g (.inl u),rfl⟩,⟨fun u=>if h:u=a₂ then g (.inl a₁) else g (.inr ⟨u,h⟩),by simp⟩⟩
    left_inv:=by
     rintro ⟨x,⟨f₁,h₁⟩,⟨f₂,h₂⟩⟩
     subst h₁;refine Sigma.ext rfl ?_;apply heq_of_eq;refine Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun u=> ?_))
     by_cases hu:u=a₂ <;> simp[hu,h₂]
    right_inv:=fun g=>by
     funext v;cases v with
     | inl u=>rfl
     | inr u=>simp[u.2] }
 have yg:∀ (x:Fin m) (f₁:V₁->Fin m) (h₁:f₁ a₁=x) (f₂:V₂->Fin m) (h₂:f₂ a₂=x),ag (kj D₁ D₂ a₁ a₂) T (e ⟨x,⟨f₁,h₁⟩,⟨f₂,h₂⟩⟩) =ag D₁ T f₁*ag D₂ T f₂:=by
  intro x f₁ h₁ f₂ h₂;let g:=e ⟨x,⟨f₁,h₁⟩,⟨f₂,h₂⟩⟩;let _aa:V₁ × V₁ ↪ (V₁ ⊕ {v:V₂ // v ≠ a₂}) × (V₁ ⊕ {v:V₂ // v ≠ a₂}):=
   ⟨fun p=>(.inl p.1,.inl p.2),fun _ _ h=>Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  let ou:V₂->V₁ ⊕ {v:V₂ // v ≠ a₂}:=fun v=>if h:v=a₂ then .inl a₁ else .inr ⟨v,h⟩
  have q6:Function.Injective ou:=by
   intro u v huv;simp only[ou] at huv;by_cases h1:u=a₂ <;> by_cases h2:v=a₂
   . exact h1.trans h2.symm
   . simp[h1,h2] at huv
   . simp[h1,h2] at huv
   . simp only[h1,h2,↓reduceDIte,Sum.inr.injEq,Subtype.mk.injEq] at huv;exact huv
  let qr:V₂ × V₂ ↪ (V₁ ⊕ {v:V₂ // v ≠ a₂}) × (V₁ ⊕ {v:V₂ // v ≠ a₂}):=
   ⟨fun p=>(ou p.1,ou p.2),fun _ _ h=>Prod.ext (q6 (congrArg Prod.fst h)) (q6 (congrArg Prod.snd h))⟩
  have o8:digraphEdgeFinset (kj D₁ D₂ a₁ a₂) =(digraphEdgeFinset D₁).map _aa ∪ (digraphEdgeFinset D₂).map qr:=by
   ext ⟨p,q⟩;simp only[digraphEdgeFinset,mem_filter,mem_univ,true_and,mem_union,mem_map];cases p <;> cases q
   . rename_i u v;constructor
     . intro h;left;exact ⟨(u,v),h,rfl⟩
     . rintro (⟨⟨a,b⟩,h,he⟩|⟨⟨a,b⟩,h,he⟩)
       . have ha:a=u:=Sum.inl.inj (congrArg Prod.fst he)
         have hb:b=v:=Sum.inl.inj (congrArg Prod.snd he);exact ha ▸ hb ▸ h
       . by_cases h1:a=a₂ <;> by_cases h2:b=a₂ <;> simp[qr,ou,h1,h2] at he
         subst h1;subst h2;exact (ot₂ h).elim
   . rename_i u v;constructor
     . rintro ⟨rfl,h⟩;right;exact ⟨(a₂,v.1),h,by simp[qr,ou,v.2]⟩
     . rintro (⟨⟨a,b⟩,_,he⟩|⟨⟨a,b⟩,h,he⟩)
       . cases congrArg Prod.snd he
       . by_cases h1:a=a₂ <;> by_cases h2:b=a₂ <;> simp[qr,ou,h1,h2] at he
         subst h1;rcases he with ⟨hu,hv⟩;exact ⟨hu.symm,hv ▸ h⟩
   . rename_i u v;constructor
     . rintro ⟨rfl,h⟩;right;exact ⟨(u.1,a₂),h,by simp[qr,ou,u.2]⟩
     . rintro (⟨⟨a,b⟩,_,he⟩|⟨⟨a,b⟩,h,he⟩)
       . cases congrArg Prod.fst he
       . by_cases h1:a=a₂ <;> by_cases h2:b=a₂ <;> simp[qr,ou,h1,h2] at he
         subst h2;rcases he with ⟨hu,hv⟩;exact ⟨hv.symm,hu ▸ h⟩
   . rename_i u v;constructor
     . intro h;right;exact ⟨(u.1,v.1),h,by simp[qr,ou,u.2,v.2]⟩
     . rintro (⟨⟨a,b⟩,_,he⟩|⟨⟨a,b⟩,h,he⟩)
       . cases congrArg Prod.fst he
       . by_cases h1:a=a₂ <;> by_cases h2:b=a₂ <;> simp[qr,ou,h1,h2] at he
         rcases he with ⟨hu,hv⟩;exact hu ▸ hv ▸ h
  have nz:Disjoint ((digraphEdgeFinset D₁).map _aa) ((digraphEdgeFinset D₂).map qr):=by
   rw[Finset.disjoint_left];intro p hp1 hp2;simp only[mem_map,digraphEdgeFinset,mem_filter,mem_univ,true_and] at hp1 hp2;obtain ⟨⟨a,b⟩,_,rfl⟩:=hp1;obtain ⟨⟨c,d⟩,hcd,he⟩:=hp2;have h1:c=a₂:=by by_contra hne;have:=congrArg Prod.fst he;simp[_aa,qr,ou,hne] at this
   have h2:d=a₂:=by by_contra hne;have:=congrArg Prod.snd he;simp[_aa,qr,ou,hne] at this
   subst h1;subst h2;exact ot₂ hcd
  unfold ag;rw[o8,prod_union nz,prod_map,prod_map];congr 1;have hgp:∀ v:V₂,g (ou v)=f₂ v:=fun v=>by
   simp only[ou];split_ifs with hv
   . subst hv;exact h₁.trans h₂.symm
   . rfl
  exact prod_congr rfl fun (p:V₂ × V₂) _=>by
   change T.A (g (ou p.1)) (g (ou p.2))=T.A (f₂ p.1) (f₂ p.2);rw[hgp p.1,hgp p.2]
 unfold ae;rw[<-Fintype.sum_equiv e _ _ fun _=>rfl,Fintype.sum_sigma]
 refine sum_congr rfl fun x _=> ?_
 rw[Fintype.sum_prod_type];simp_rw[show ∀ (f₁:{f₁:V₁->Fin m // f₁ a₁=x}) (f₂:{f₂:V₂->Fin m // f₂ a₂=x}),ag (kj D₁ D₂ a₁ a₂) T (e ⟨x,f₁,f₂⟩)=ag D₁ T f₁.1*ag D₂ T f₂.1 from
  fun ⟨f₁,h₁⟩ ⟨f₂,h₂⟩=>yg x f₁ h₁ f₂ h₂,<-Finset.sum_mul_sum]
 congr 1
 . unfold aj;rw[<-sum_filter]
   exact sum_bij (fun f _=>f.1) (fun f _=>by simp[f.2]) (fun _ _ _ _ h=>Subtype.ext h)
    (fun f hf=>⟨⟨f,(mem_filter.mp hf).2⟩,mem_univ _,rfl⟩) (fun _ _=>rfl)
 . unfold aj;rw[<-sum_filter]
   exact sum_bij (fun f _=>f.1) (fun f _=>by simp[f.2]) (fun _ _ _ _ h=>Subtype.ext h)
    (fun f hf=>⟨⟨f,(mem_filter.mp hf).2⟩,mem_univ _,rfl⟩) (fun _ _=>rfl)
lemma ci (k:ℕ) (x y:Fin (k+1)) :(aa (dw k)).Adj x y↔x.val+1=y.val:=by
 unfold aa dw;constructor
 . rintro (hy|hx)
   . by_cases h0:y.val=0
     . rw[dif_pos h0] at hy;cases hy
     . rw[dif_neg h0] at hy;simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hy
       omega
   . by_cases h0:x.val=0
     . rw[dif_pos h0] at hx;cases hx
     . rw[dif_neg h0] at hx;simp only[Option.some.injEq,Prod.mk.injEq] at hx
       cases hx.2
 . intro hxy;left
   have h0:y.val ≠ 0:=by omega
   rw[dif_neg h0];simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,and_true];omega
lemma bo (a b:ℕ) (x y:Fin (a+b+1)) :(aa (ai a b)).Adj x y ↔(x.val+1=y.val/\y.val<=a)\/(y.val+1=x.val/\a < x.val):=by
 unfold aa ai;constructor
 . rintro (hy|hx)
   . by_cases h0:y.val=0
     . rw[dif_pos h0] at hy;cases hy
     . rw[dif_neg h0] at hy
       by_cases ha:y.val<=a
       . rw[dif_pos ha] at hy;simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hy
         left;exact ⟨by omega,ha⟩
       . rw[dif_neg ha] at hy;simp only[Option.some.injEq,Prod.mk.injEq] at hy
         cases hy.2
   . by_cases h0:x.val=0
     . rw[dif_pos h0] at hx;cases hx
     . rw[dif_neg h0] at hx
       by_cases ha:x.val<=a
       . rw[dif_pos ha] at hx;simp only[Option.some.injEq,Prod.mk.injEq] at hx
         cases hx.2
       . rw[dif_neg ha] at hx;simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hx
         right;exact ⟨by omega,by omega⟩
 . rintro (⟨hxy,hya⟩|⟨hyx,hxa⟩)
   . left;have h0:y.val ≠ 0:=by omega
     rw[dif_neg h0,dif_pos hya];simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,and_true];omega
   . right;have h0:x.val ≠ 0:=by omega
     rw[dif_neg h0,dif_neg (by omega)];simp only[Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,and_true]
     omega
lemma kn {m:ℕ} [NeZero m] (r:ℕ) (T:FracTourn m) :let D₂:=aa (dw r)
 ∑ x:Fin m,aj D₂ ⟨r,Nat.lt_succ_self r⟩ T x ^ 2 =ae (aa (ai r r)) T:=by
 intro D₂;have ot₂:¬ D₂.Adj ⟨r,Nat.lt_succ_self r⟩ ⟨r,Nat.lt_succ_self r⟩:=by rw[ci];omega
 have:∑ x:Fin m,aj D₂ ⟨r,Nat.lt_succ_self r⟩ T x ^ 2 =∑ x:Fin m,aj D₂ ⟨r,Nat.lt_succ_self r⟩ T x*aj D₂ ⟨r,Nat.lt_succ_self r⟩ T x:=
  sum_congr rfl fun _ _=>sq _
 rw[this,<-f4 D₂ D₂ ⟨r,Nat.lt_succ_self r⟩ ⟨r,Nat.lt_succ_self r⟩ ot₂ T];let e:Fin (r+1) ⊕ {v:Fin (r+1) // v ≠ ⟨r,Nat.lt_succ_self r⟩} ≃ Fin (r+r+1):=
  { toFun
     | .inl i=>⟨i.val,by omega⟩
     | .inr ⟨j,_⟩=>⟨r+r-j.val,by omega⟩
    invFun:=fun i=>
     if h:i.val < r+1 then .inl ⟨i.val,h⟩
     else .inr ⟨⟨r+r-i.val,by omega⟩,fun heq=>by
      have hv:=congrArg Fin.val heq;dsimp only at hv;omega⟩
    left_inv:=by
     rintro (i|⟨j,hj⟩)
     . simp[i.isLt]
     . have hne:j.val ≠ r:=fun h=>hj (Fin.ext h)
       have u8:j.val < r:=by have:=j.isLt;omega
       dsimp only;rw[dif_neg (by omega)]
       congr 1;apply Subtype.ext;exact Fin.ext (by dsimp only;omega)
    right_inv:=fun i=>by
     dsimp only;by_cases h:i.val < r+1
     . rw[dif_pos h]
     . rw[dif_neg h];exact Fin.ext (by dsimp only;omega) }
 refine a7 e ?_ T;intro u v;rcases u with u|⟨u,hu⟩ <;> rcases v with v|⟨v,hv⟩
 . change D₂.Adj u v↔(aa (ai r r)).Adj ⟨u.val,_⟩ ⟨v.val,_⟩
   rw[ci,bo];dsimp only;have:=u.isLt;have:=v.isLt;omega
 . have hvn:v.val ≠ r:=fun h=>hv (Fin.ext h)
   have _ax:v.val < r:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) hvn;have r9:u.val < r+r+1:=by have:=u.isLt;omega
   have p6:r+r-v.val < r+r+1:=by omega
   have hL:¬ (kj D₂ D₂ ⟨r,Nat.lt_succ_self r⟩ ⟨r,Nat.lt_succ_self r⟩).Adj (.inl u) (.inr ⟨v,hv⟩):=by rintro ⟨_,h⟩;rw[ci] at h;dsimp only at h;omega
   have hR:¬ (aa (ai r r)).Adj ⟨u.val,r9⟩ ⟨r+r-v.val,p6⟩:=by intro h;rw[bo] at h;dsimp only at h;omega
   exact iff_of_false hL hR
 . have hun:u.val ≠ r:=fun h=>hu (Fin.ext h)
   have _a0:u.val < r:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt) hun;have r9:r+r-u.val < r+r+1:=by omega
   have p6:v.val < r+r+1:=by have:=v.isLt;omega
   change (v=⟨r,Nat.lt_succ_self r⟩/\D₂.Adj u ⟨r,Nat.lt_succ_self r⟩) ↔(aa (ai r r)).Adj ⟨r+r-u.val,r9⟩ ⟨v.val,p6⟩;rw[ci,bo,Fin.ext_iff];dsimp only;omega
 . have hun:u.val ≠ r:=fun h=>hu (Fin.ext h)
   have hvn:v.val ≠ r:=fun h=>hv (Fin.ext h)
   have _a0:u.val < r:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt) hun;have _ax:v.val < r:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) hvn;have r9:r+r-u.val < r+r+1:=by omega
   have p6:r+r-v.val < r+r+1:=by omega
   change D₂.Adj u v↔(aa (ai r r)).Adj ⟨r+r-u.val,r9⟩ ⟨r+r-v.val,p6⟩;rw[ci,bo];dsimp only;omega
lemma fy (a b:ℕ) :(digraphEdgeFinset (aa (ai a b))).card=a+b:=by
 rw[a9 _ (e0 a b)];unfold cx;have hf:(univ.filter fun i:Fin (a+b+1)=>(ai a b i).isSome) =univ.erase ⟨0,by omega⟩:=by
  ext i;rw[mem_filter,mem_erase];simp only[mem_univ,true_and,and_true,ne_eq,Fin.ext_iff];unfold ai;by_cases h0:i.val=0
  . rw[dif_pos h0];simp[h0]
  . rw[dif_neg h0];by_cases h1:i.val<=a
    . rw[dif_pos h1];simp[h0]
    . rw[dif_neg h1];simp[h0]
 rw[hf,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
lemma la {m:ℕ} [NeZero m] (T:FracTourn m) :let D₁:=aa (ai 1 3)
 ∑ x:Fin m,aj D₁ ⟨4,by omega⟩ T x ^ 2=ae (aa cn) T:=by
 intro D₁;have ot₁:¬ D₁.Adj ⟨4,by omega⟩ ⟨4,by omega⟩:=by rw[bo];omega
 have:∑ x:Fin m,aj D₁ ⟨4,by omega⟩ T x ^ 2 =∑ x:Fin m,aj D₁ ⟨4,by omega⟩ T x*aj D₁ ⟨4,by omega⟩ T x:=
  sum_congr rfl fun _ _=>sq _
 rw[this,<-f4 D₁ D₁ ⟨4,by omega⟩ ⟨4,by omega⟩ ot₁ T]
 let e:Fin 5 ⊕ {v:Fin 5 // v ≠ ⟨4,by omega⟩} ≃ Fin 9:=
  { toFun
     | .inl i=>⟨i.val,by omega⟩
     | .inr ⟨j,_⟩=>⟨8-j.val,by omega⟩
    invFun:=fun i=>
     if h:i.val < 5 then .inl ⟨i.val,h⟩
     else .inr ⟨⟨8-i.val,by omega⟩,fun heq=>by
      have hv:=congrArg Fin.val heq;dsimp only at hv;omega⟩
    left_inv:=by
     rintro (i|⟨j,hj⟩)
     . simp[i.isLt]
     . have hne:j.val ≠ 4:=fun h=>hj (Fin.ext h)
       have u8:j.val < 4:=by have:=j.isLt;omega
       dsimp only;rw[dif_neg (by omega)]
       congr 1;apply Subtype.ext;exact Fin.ext (by dsimp only;omega)
    right_inv:=fun i=>by
     dsimp only;by_cases h:i.val < 5
     . rw[dif_pos h]
     . rw[dif_neg h];exact Fin.ext (by dsimp only;omega) }
 refine a7 e ?_ T;intro u v;rcases u with u|⟨u,hu⟩ <;> rcases v with v|⟨v,hv⟩
 . change D₁.Adj u v↔(aa cn).Adj ⟨u.val,_⟩ ⟨v.val,_⟩
   rw[bo];fin_cases u <;> fin_cases v <;> simp[aa,cn]
 . have hun:=u.isLt;have hvn:=v.isLt
   have hv4:v.val ≠ 4:=fun h=>hv (Fin.ext h)
   change (u=⟨4,by omega⟩/\D₁.Adj ⟨4,by omega⟩ v) ↔(aa cn).Adj ⟨u.val,_⟩ ⟨8-v.val,_⟩
   rw[bo,Fin.ext_iff];fin_cases u <;> fin_cases v <;> simp_all [aa,cn]
 . have hun:=u.isLt;have hvn:=v.isLt
   have hu4:u.val ≠ 4:=fun h=>hu (Fin.ext h)
   change (v=⟨4,by omega⟩/\D₁.Adj u ⟨4,by omega⟩) ↔(aa cn).Adj ⟨8-u.val,_⟩ ⟨v.val,_⟩
   rw[bo,Fin.ext_iff];fin_cases u <;> fin_cases v <;> simp_all [aa,cn]
 . have hu4:u.val ≠ 4:=fun h=>hu (Fin.ext h)
   have hv4:v.val ≠ 4:=fun h=>hv (Fin.ext h)
   change D₁.Adj u v↔(aa cn).Adj ⟨8-u.val,_⟩ ⟨8-v.val,_⟩;rw[bo];fin_cases u <;> fin_cases v <;> simp_all [aa,cn]
lemma l4 {m:ℕ} [NeZero m] (k:ℕ) (hk:5<=k) (T:FracTourn m) :let r:=k-3
 let D₁:=aa (ai 1 3);let D₂:=aa (dw r)
 ae (aa (ai 1 k)) T =∑ x:Fin m,aj D₁ ⟨4,by omega⟩ T x*aj D₂ ⟨r,by omega⟩ T x:=by
 intro r D₁ D₂;have ot₂:¬ D₂.Adj ⟨r,by omega⟩ ⟨r,by omega⟩:=by rw[ci];omega
 rw[<-f4 D₁ D₂ ⟨4,by omega⟩ ⟨r,by omega⟩ ot₂ T]
 let e:Fin 5 ⊕ {v:Fin (r+1) // v ≠ ⟨r,by omega⟩} ≃ Fin (1+k+1):=
  { toFun
     | .inl i=>⟨i.val,by omega⟩
     | .inr ⟨j,_⟩=>⟨1+k-j.val,by omega⟩
    invFun:=fun i=>
     if h:i.val < 5 then .inl ⟨i.val,h⟩
     else .inr ⟨⟨1+k-i.val,by omega⟩,fun heq=>by
      have hv:=congrArg Fin.val heq;dsimp only at hv;omega⟩
    left_inv:=by
     rintro (i|⟨j,hj⟩)
     . simp[i.isLt]
     . have hne:j.val ≠ r:=fun h=>hj (Fin.ext h)
       have u8:j.val < r:=by have:=j.isLt;omega
       dsimp only;rw[dif_neg (by omega)]
       congr 1;apply Subtype.ext;exact Fin.ext (by dsimp only;omega)
    right_inv:=fun i=>by
     dsimp only;by_cases h:i.val < 5
     . rw[dif_pos h]
     . rw[dif_neg h];exact Fin.ext (by dsimp only;omega) }
 refine a7 e.symm ?_ T;intro a b
 suffices hfwd:∀ u v,(kj D₁ D₂ ⟨4,by omega⟩ ⟨r,by omega⟩).Adj u v ↔(aa (ai 1 k)).Adj (e u) (e v) by simpa using (hfwd (e.symm a) (e.symm b)).symm
 intro u v;rcases u with u|⟨u,hu⟩ <;> rcases v with v|⟨v,hv⟩
 . change D₁.Adj u v↔(aa (ai 1 k)).Adj ⟨u.val,_⟩ ⟨v.val,_⟩
   rw[bo,bo]
 . have hvn:v.val ≠ r:=fun h=>hv (Fin.ext h)
   have _ax:v.val < r:=by have:=v.isLt;omega
   change (u=⟨4,by omega⟩/\D₂.Adj ⟨r,by omega⟩ v) ↔(aa (ai 1 k)).Adj ⟨u.val,_⟩ ⟨1+k-v.val,_⟩
   rw[ci,bo,Fin.ext_iff];dsimp only;omega
 . have hun:u.val ≠ r:=fun h=>hu (Fin.ext h)
   have _a0:u.val < r:=by have:=u.isLt;omega
   change (v=⟨4,by omega⟩/\D₂.Adj u ⟨r,by omega⟩) ↔(aa (ai 1 k)).Adj ⟨1+k-u.val,_⟩ ⟨v.val,_⟩
   rw[ci,bo,Fin.ext_iff];dsimp only;omega
 . have hun:u.val ≠ r:=fun h=>hu (Fin.ext h)
   have hvn:v.val ≠ r:=fun h=>hv (Fin.ext h)
   have _a0:u.val < r:=by have:=u.isLt;omega
   have _ax:v.val < r:=by have:=v.isLt;omega
   change D₂.Adj u v↔(aa (ai 1 k)).Adj ⟨1+k-u.val,_⟩ ⟨1+k-v.val,_⟩;rw[ci,bo];dsimp only;omega
theorem dm (k:ℕ) (hk:5<=k)
 (hkk:ak (aa (ai (k-3) (k-3)))) :ak (aa (ai 1 k)):=by
 rw[aq];intro m hm T;set r:=k-3 with hr_def;have v9:r+3=k:=by omega
 let D₁:=aa (ai 1 3);let D₂:=aa (dw r);have _hq:=l4 k hk T;have _fj:∑ x:Fin m,aj D₁ ⟨4,by omega⟩ T x ^ 2 =ae (aa cn) T:=la T
 have _fi:∑ x:Fin m,aj D₂ ⟨r,by omega⟩ T x ^ 2 =ae (aa (ai r r)) T:=kn r T
 have hcs:=sum_mul_sq_le_sq_mul_sq univ
  (fun x=>aj D₁ ⟨4,by omega⟩ T x) (fun x=>aj D₂ ⟨r,by omega⟩ T x)
 rw[<-_hq,_fj,_fi] at hcs;have h1:=(aq _).mp ku m T;have he1:(digraphEdgeFinset (aa cn)).card=8:=by rw[a9 _ ko];decide
 rw[he1,Fintype.card_fin] at h1;have h2:=(aq _).mp hkk m T;have he2:(digraphEdgeFinset (aa (ai r r))).card=2*r:=by rw[fy r r];omega
 rw[he2,Fintype.card_fin] at h2;have zu:(digraphEdgeFinset (aa (ai 1 k))).card=1+k:=
  fy 1 k
 rw[zu,Fintype.card_fin];have sl:=mul_le_mul h1 h2 (b8 _ T) (by positivity)
 have _bc:((1/2:ℝ) ^ 8*(m:ℝ) ^ 9)*((1/2:ℝ) ^ (2*r)*(m:ℝ) ^ (r+r+1)) =((1/2:ℝ) ^ (1+k)*(m:ℝ) ^ (1+k+1)) ^ 2:=by rw[mul_pow,<-pow_mul,<-pow_mul,mul_mul_mul_comm,<-pow_add,<-pow_add];congr 2 <;> omega
 have _al:ae (aa (ai 1 k)) T ^ 2 <=((1/2:ℝ) ^ (1+k)*(m:ℝ) ^ (1+k+1)) ^ 2:=
  hcs.trans (sl.trans_eq _bc)
 have hnn:=b8 (aa (ai 1 k)) T;have _ij:(0:ℝ)<=(1/2:ℝ) ^ (1+k)*(m:ℝ) ^ (1+k+1):=by positivity
 nlinarith
lemma de {α:Type*} {s:Finset α} {f:α->ℝ}
 (h:0 < ∑ x ∈ s,f x):∃ x ∈ s,0 < f x:=by
 by_contra od;push Not at od
 linarith [sum_nonpos od]
private def ey {nG:ℕ} (parG:Fin nG->Option (Fin nG × Bool)) (dir:Bool) :Fin (nG+1)->Option (Fin (nG+1) × Bool):=
 Fin.cases none fun i=>
  if i.val=0 then some (0,dir)
  else match parG i with
   | none=>none
   | some (p,d)=>some (p.succ,d)
lemma l8 {nG:ℕ} (parG:Fin nG->Option (Fin nG × Bool))
 (hparG:∀ i p d,parG i=some (p,d)->p.val < i.val) (dir:Bool) :∀ i p d,ey parG dir i=some (p,d)->p.val < i.val:=by
 intro i p d h;refine Fin.cases ?_ (fun j=> ?_) i h
 . simp[ey]
 . intro hj
   simp only[ey,Fin.cases_succ] at hj;split_ifs at hj with h0
   . simp only[Option.some.injEq,Prod.mk.injEq] at hj
     rcases hj with ⟨rfl,rfl⟩;simp
   . cases hp:parG j with
     | none=>simp[hp] at hj
     | some pd=>
      rcases pd with ⟨p',d'⟩;simp only[hp,Option.some.injEq,Prod.mk.injEq] at hj;rcases hj with ⟨rfl,rfl⟩;exact Nat.succ_lt_succ (hparG j p' d' hp)
lemma ia {nG nH m:ℕ} [NeZero m]
 (parG:Fin (nG+1)->Option (Fin (nG+1) × Bool))
 (hparG:∀ i p d,parG i=some (p,d)->p.val < i.val)
 (h0:parG 0=none)
 (parH:Fin nH->Option (Fin nH × Bool))
 (z:Fin nH) (φ:Fin (nG+1)->Fin nH) (dir:Bool)
 (h_att:if dir then (aa parH).Adj z (φ 0) else (aa parH).Adj (φ 0) z)
 (h_hom:∀ i p d,parG i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p))
 (T:FracTourn m) {ZH:ℝ} (hZH_pos:0 < ZH)
 (qH:(Fin nH->Fin m)->ℝ)
 (hqH_eq:∀ f,qH f=ag (aa parH) T f/ZH)
 (n0:∀ f,0<=qH f) (n2:∑ f,qH f=1) :let m2:Fin nH->Fin nH->ℝ:=fun a b=>
  (∑ xy:Fin m × Fin m,ay qH a b xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>ay qH a b xy.1 xy.2)
 (if dir then m2 z (φ 0) else m2 (φ 0) z)-ent (a2 qH z) +(∑ i:Fin (nG+1),match parG i with
  | none=>if i=0 then 0 else ent (a2 qH (φ i))
  | some (p,true)=>m2 (φ p) (φ i)-ent (a2 qH (φ p))
  | some (p,false)=>m2 (φ i) (φ p)-ent (a2 qH (φ p))) <=∑ x:Fin m,a2 qH z x*log
  (∑ g:Fin (nG+1)->Fin m,(if dir then T.A x (g 0) else T.A (g 0) x)*ag (aa parG) T g):=by
 intro m2;let m4:=ey parG dir;have q4:=l8 parG hparG dir;let ψ:Fin (nG+2)->Fin nH:=Fin.cons z φ;let pV:Fin (nG+2)->Fin m->ℝ:=fun u x=>a2 qH (ψ u) x
 let pE:Fin (nG+2)->Fin (nG+2)->Fin m->Fin m->ℝ:=fun u v x y=>ay qH (ψ u) (ψ v) x y
 have hM:bu m4 pV pE:=
  { par_lt:=q4
    pV_nn:=fun u x=>fi n0 _ _
    pE_nn:=fun u v x y=>fj n0 _ _ _ _
    pV_sum:=fun u=>by simp[pV,gq,n2]
    pE_fst:=fun i p d _ x=>by cases d <;> simp[pE,pV,eh,du]
    pE_snd:=fun i p d _ y=>by cases d <;> simp[pE,pV,eh,du] }
 have qy:∀ (a b:Fin nH) (u v:Fin m),(aa parH).Adj a b->0 < ay qH a b u v->0 < T.A u v:=by
  intro a b u v hab hmp;unfold ay at hmp;obtain ⟨f,_,hf⟩:=de hmp;split_ifs at hf with hfeq
  . rcases hfeq with ⟨h1,h2⟩
    rw[hqH_eq f] at hf;have hw:0 < ag (aa parH) T f:=(div_pos_iff_of_pos_right hZH_pos).mp hf
    by_contra hle;push Not at hle
    have hAz:T.A u v=0:=le_antisymm hle (T.nonneg u v);have nc:(a,b) ∈ digraphEdgeFinset (aa parH):=mem_digraphEdgeFinset.mpr hab;unfold ag at hw;linarith [prod_eq_zero (f:=fun p=>T.A (f p.1) (f p.2)) nc (by dsimp only;rw[h1,h2,hAz])]
  . linarith
 have _cr:∀ i p d,m4 i=some (p,d)->if d then (aa parH).Adj (ψ p) (ψ i) else (aa parH).Adj (ψ i) (ψ p):=by
  intro i p d h;refine Fin.cases ?_ (fun j=> ?_) i h
  . simp[m4,ey]
  . intro hj
    simp only[m4,ey,Fin.cases_succ] at hj;split_ifs at hj with hj0
    . simp only[Option.some.injEq,Prod.mk.injEq] at hj
      rcases hj with ⟨rfl,rfl⟩;have ui:j=0:=Fin.ext hj0;subst ui;simpa [ψ] using h_att
    . cases hp:parG j with
      | none=>simp[hp] at hj
      | some pd=>
       rcases pd with ⟨p',d'⟩;simp only[hp,Option.some.injEq,Prod.mk.injEq] at hj;rcases hj with ⟨rfl,rfl⟩
       simpa [ψ] using h_hom j p' d' hp
 have oj:∀ i p d,m4 i=some (p,d)->∀ x y,0 < (if d then pE p i x y else pE i p y x)->0 < (if d then T.A x y else T.A y x):=by
  intro i p d hp x y hmp;have n5:=_cr i p d hp;cases d <;> simp only[Bool.false_eq_true,↓reduceIte,pE] at n5 hmp ⊢
  . exact qy (ψ i) (ψ p) y x n5 hmp
  . exact qy (ψ p) (ψ i) x y n5 hmp
 have t9:∀ (x:Fin m) (g:Fin (nG+1)->Fin m),ag (aa m4) T (Fin.cons x g) =(if dir then T.A x (g 0) else T.A (g 0) x)*ag (aa parG) T g:=by
  intro x g;rw[a8 m4 q4 T (Fin.cons x g),a8 parG hparG T g,Fin.prod_univ_succ (n:=nG+1),Fin.prod_univ_succ (n:=nG)];have h0':ao m4 T 0 (Fin.cons x g)=1:=by simp[ao,m4,ey]
  have h1':ao m4 T (Fin.succ 0) (Fin.cons x g) =if dir then T.A x (g 0) else T.A (g 0) x:=by unfold ao;simp only[m4,ey,Fin.cases_succ,Fin.val_zero,↓reduceIte,Fin.cons_succ];cases dir <;> rfl
  rw[h0',one_mul,h1']
  conv_rhs=>rw[Fin.prod_univ_succ (n:=nG)]
  have h0G:ao parG T 0 g=1:=by simp[ao,h0]
  rw[h0G,one_mul];congr 1;refine prod_congr rfl fun j _=> ?_
  unfold ao;have _gx:j.succ.val ≠ 0:=Nat.succ_ne_zero _;simp only[m4,ey,Fin.cases_succ,_gx,↓reduceIte];cases hp:parG j.succ with
  | none=>simp
  | some pd=>rcases pd with ⟨p,d⟩;cases d <;> simp
 let w_x:Fin m->(Fin (nG+1)->Fin m)->ℝ:=fun x g=>
  (if dir then T.A x (g 0) else T.A (g 0) x)*ag (aa parG) T g
 have tf:∀ x:Fin m,∑ g:Fin (nG+1)->Fin m,bc m4 pV pE (Fin.cons x g)=pV 0 x:=by
  intro x;have hv:=congrFun (hM.sum_and_marginals.2.1 0) x;unfold a2 at hv;rw[<-hv];let eC:Fin m × (Fin (nG+1)->Fin m) ≃ (Fin (nG+2)->Fin m):=
   { toFun:=fun p=>Fin.cons p.1 p.2
     invFun:=fun f=>(f 0,Fin.tail f)
     left_inv:=fun ⟨y,g⟩=>Prod.ext rfl (by funext i;simp)
     right_inv:=fun f=>Fin.cons_self_tail f }
  rw[<-Fintype.sum_equiv eC (fun p=>if eC p 0=x then bc m4 pV pE (eC p) else 0) _ fun _=>rfl,Fintype.sum_prod_type]
  simp[eC]
 have _bo:∀ x:Fin m,∑ g:Fin (nG+1)->Fin m,bc m4 pV pE (Fin.cons x g) *log (w_x x g/bc m4 pV pE (Fin.cons x g)) <=pV 0 x*log (∑ g:Fin (nG+1)->Fin m,w_x x g) -
  pV 0 x*log (pV 0 x):=by
  intro x;rcases eq_or_lt_of_le (hM.pV_nn 0 x) with hz|hxp
  . have hzg:∀ g,bc m4 pV pE (Fin.cons x g)=0:=fun g=>
     le_antisymm (by
      have:=(single_le_sum (fun g' _=>hM.prob_nn (Fin.cons x g')) (mem_univ g)).trans_eq (tf x)
      linarith) (hM.prob_nn _)
    simp[hzg,show pV 0 x=0 from hz.symm]
  . let qx:(Fin (nG+1)->Fin m)->ℝ:=fun g=>bc m4 pV pE (Fin.cons x g)/pV 0 x
    have _bm:∀ g ∈ univ,0<=qx g:=fun g _=>div_nonneg (hM.prob_nn _) hxp.le
    have _au:∀ g ∈ univ,0<=w_x x g:=fun g _=>
     mul_nonneg (by cases dir <;> exact T.nonneg _ _) (b7 _ T g)
    have y5:∑ g ∈ univ,qx g=1:=by simp only[qx,<-sum_div,tf x,div_self hxp.ne']
    have vr:∀ g ∈ univ,0 < qx g->0 < w_x x g:=by
     intro g _ hgp;have zf:0 < bc m4 pV pE (Fin.cons x g):=(div_pos_iff_of_pos_right hxp).mp hgp;obtain ⟨_,hpEpos⟩:=hM.pV_pos_of_mProb_pos (Fin.cons x g) zf;change 0 < (if dir then T.A x (g 0) else T.A (g 0) x)*ag (aa parG) T g;rw[<-t9 x g,a8 m4 q4 T (Fin.cons x g)];refine prod_pos fun i _=> ?_
     unfold ao;cases hp:m4 i with
     | none=>exact one_pos
     | some pd=>
      rcases pd with ⟨p,d⟩;have hpE:=hpEpos i p d hp;cases d
      . simp only[Bool.false_eq_true,↓reduceIte] at hpE ⊢
        exact oj i p false hp (Fin.cons (α:=fun _=>Fin m) x g p) (Fin.cons (α:=fun _=>Fin m) x g i) hpE
      . simp only[↓reduceIte] at hpE ⊢
        exact oj i p true hp (Fin.cons (α:=fun _=>Fin m) x g p) (Fin.cons (α:=fun _=>Fin m) x g i) hpE
    have hg:=en univ qx (w_x x) _bm _au vr y5;have sl:=mul_le_mul_of_nonneg_left hg hxp.le;rw[mul_sum] at sl;have sx:∑ g:Fin (nG+1)->Fin m,pV 0 x*(qx g*log (w_x x g/qx g)) =(∑ g:Fin (nG+1)->Fin m,bc m4 pV pE (Fin.cons x g) *log (w_x x g/bc m4 pV pE (Fin.cons x g))) +pV 0 x*log (pV 0 x):=by
     have ov:∀ g:Fin (nG+1)->Fin m,pV 0 x*(qx g*log (w_x x g/qx g)) =bc m4 pV pE (Fin.cons x g)*log (w_x x g/bc m4 pV pE (Fin.cons x g)) +bc m4 pV pE (Fin.cons x g)*log (pV 0 x):=by
      intro g;rcases eq_or_lt_of_le (hM.prob_nn (Fin.cons x g)) with h0g|hpg
      . simp[qx,show bc m4 pV pE (Fin.cons x g)=0 from h0g.symm]
      . have _gh:0 < qx g:=div_pos hpg hxp
        have _fy:0 < w_x x g:=vr g (mem_univ g) _gh;have _ca:pV 0 x*qx g=bc m4 pV pE (Fin.cons x g):=mul_div_cancel₀ _ hxp.ne';rw[<-mul_assoc,_ca,<-mul_add,<-log_mul (div_pos _fy hpg).ne' hxp.ne'];congr 2;simp only[qx];field_simp[hpg.ne',hxp.ne']
     simp_rw[ov,sum_add_distrib,<-sum_mul,tf x]
    linarith
 have te:=sum_le_sum fun x (_:x ∈ univ)=>_bo x
 let eC:Fin m × (Fin (nG+1)->Fin m) ≃ (Fin (nG+2)->Fin m):=
  { toFun:=fun p=>Fin.cons p.1 p.2
    invFun:=fun f=>(f 0,Fin.tail f)
    left_inv:=fun ⟨y,g⟩=>Prod.ext rfl (by funext i;simp)
    right_inv:=fun f=>Fin.cons_self_tail f }
 have zj:∑ x:Fin m,∑ g:Fin (nG+1)->Fin m,bc m4 pV pE (Fin.cons x g)*log (w_x x g/bc m4 pV pE (Fin.cons x g)) =∑ f:Fin (nG+2)->Fin m,bc m4 pV pE f *log (ag (aa m4) T f/bc m4 pV pE f):=by rw[<-Fintype.sum_prod_type'];refine Fintype.sum_equiv eC _ _ fun ⟨x,g⟩=>by simp[eC,w_x,t9]
 rw[zj,hM.expected_log_ratio T oj] at te;rw[sum_sub_distrib] at te;have wp:- ∑ x:Fin m,pV 0 x*log (pV 0 x)=ent (pV 0):=by unfold ent;rw[<-sum_neg_distrib];refine sum_congr rfl fun x _=>by rw[one_div,log_inv];ring
 have ux:(∑ i:Fin (nG+2),match m4 i with
  | none=>ent (pV i)
  | some (p,true)=>
   (∑ xy:Fin m × Fin m,pE p i xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE p i xy.1 xy.2)-ent (pV p)
  | some (p,false)=>
   (∑ xy:Fin m × Fin m,pE i p xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE i p xy.1 xy.2)-ent (pV p)) =ent (pV 0) +((if dir then m2 z (φ 0) else m2 (φ 0) z)-ent (pV 0)) +(∑ i:Fin (nG+1),match parG i with
  | none=>if i=0 then 0 else ent (a2 qH (φ i))
  | some (p,true)=>m2 (φ p) (φ i)-ent (a2 qH (φ p))
  | some (p,false)=>m2 (φ i) (φ p)-ent (a2 qH (φ p))):=by
  rw[Fin.sum_univ_succ,Fin.sum_univ_succ]
  conv_rhs=>rw[Fin.sum_univ_succ]
  have h0':m4 0=none:=by simp[m4,ey]
  have h1':m4 (Fin.succ 0)=some (0,dir):=by change ey parG dir (Fin.succ 0)=some (0,dir);unfold ey;rw[Fin.cases_succ,if_pos (by rfl)]
  rw[h0',h1',h0];simp only[↓reduceIte,zero_add];have _ga:(match (some (0,dir):Option (Fin (nG+2) × Bool)) with
   | none=>ent (pV (Fin.succ 0))
   | some (p,true)=>
    (∑ xy:Fin m × Fin m,pE p (Fin.succ 0) xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE p (Fin.succ 0) xy.1 xy.2)-ent (pV p)
   | some (p,false)=>
    (∑ xy:Fin m × Fin m,pE (Fin.succ 0) p xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE (Fin.succ 0) p xy.1 xy.2)-ent (pV p)) =(if dir then m2 z (φ 0) else m2 (φ 0) z)-ent (pV 0):=by
   cases dir <;> simp[m2,pE,pV,ψ]
  have uy:∀ (f_term:Fin nG->ℝ),(∀ j:Fin nG,f_term j=(match parG j.succ with
   | none=>if j.succ=0 then 0 else ent (a2 qH (φ j.succ))
   | some (p,true)=>m2 (φ p) (φ j.succ)-ent (a2 qH (φ p))
   | some (p,false)=>m2 (φ j.succ) (φ p)-ent (a2 qH (φ p))))->∑ j:Fin nG,f_term j=∑ j:Fin nG,(match parG j.succ with
   | none=>if j.succ=0 then 0 else ent (a2 qH (φ j.succ))
   | some (p,true)=>m2 (φ p) (φ j.succ)-ent (a2 qH (φ p))
   | some (p,false)=>m2 (φ j.succ) (φ p)-ent (a2 qH (φ p))):=
   fun _ hf=>sum_congr rfl fun j _=>hf j
  cases dir <;> simp only[Bool.false_eq_true,↓reduceIte,m2,pE,pV,ψ,Fin.cons_zero,Fin.cons_succ]
  all_goals {
   rw[uy _ fun j=>by
    simp only[m4,ey,Fin.cases_succ,↓reduceIte,Fin.succ_ne_zero];cases hp:parG j.succ with
    | none=>simp
    | some pd=>rcases pd with ⟨p,d⟩;cases d <;> simp[m2]]
   ring
  }
 have ri:(∑ i:Fin (nG+2),match m4 i with
  | none=>ent (pV i)
  | some (p,true)=>
   (∑ xy:Fin m × Fin m,pE p i xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE p i xy.1 xy.2)-ent (pV p)
  | some (p,false)=>
   (∑ xy:Fin m × Fin m,pE i p xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>pE i p xy.1 xy.2)-ent (pV p)) <=(∑ x:Fin m,pV 0 x*log (∑ g,w_x x g)) - ∑ x:Fin m,pV 0 x*log (pV 0 x):=by
  convert te using 1
  . rfl
  . refine sum_congr rfl fun i _=> ?_
    cases m4 i with
    | none=>rfl
    | some pd=>rcases pd with ⟨p,d⟩;cases d <;> rfl
 rw[ux] at ri;have yt:(∑ x:Fin m,pV 0 x*log (∑ g,w_x x g)) - ∑ x,pV 0 x*log (pV 0 x) =(∑ x:Fin m,pV 0 x*log (∑ g,w_x x g))+ent (pV 0):=by linarith [wp]
 rw[yt] at ri;have _gk:pV 0=a2 qH z:=by funext x;simp[pV,ψ]
 rw[_gk] at ri;linarith
private structure eg {nH:ℕ} (parH:Fin nH->Option (Fin nH × Bool)) where
 nF:ℕ
 parF:Fin nF->Option (Fin nF × Bool)
 parF_lt:∀ i p d,parF i=some (p,d)->p.val < i.val
 tas:ak (aa parF)
 φ:Fin nF->Fin nH
 w:ℕ
 hom:∀ i p d,parF i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p)
private structure d8 {nH:ℕ} (parH:Fin nH->Option (Fin nH × Bool)) where
 nG:ℕ
 parG:Fin (nG+1)->Option (Fin (nG+1) × Bool)
 parG_lt:∀ i p d,parG i=some (p,d)->p.val < i.val
 parG_zero:parG 0=none
 tas:ak (aa parG)
 z:Fin nH
 φp:Fin (nG+1)->Fin nH
 φm:Fin (nG+1)->Fin nH
 w:ℕ
 att_p:(aa parH).Adj z (φp 0)
 att_m:(aa parH).Adj (φm 0) z
 hom_p:∀ i p d,parG i=some (p,d)->if d then (aa parH).Adj (φp p) (φp i) else (aa parH).Adj (φp i) (φp p)
 hom_m:∀ i p d,parG i=some (p,d)->if d then (aa parH).Adj (φm p) (φm i) else (aa parH).Adj (φm i) (φm p)
private noncomputable def cl {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (fs:eg parH) (v:Fin nH):ℕ:=
 fs.w*(univ.filter fun u:Fin fs.nF=>fs.φ u=v).card
private noncomputable def be {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (fs:eg parH) (a b:Fin nH):ℕ:=
 fs.w*(univ.filter fun i:Fin fs.nF=>
  match fs.parF i with
  | some (p,true)=>fs.φ p=a/\fs.φ i=b
  | some (p,false)=>fs.φ i=a/\fs.φ p=b
  | none=>False).card
private noncomputable def cj {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (ps:d8 parH) (v:Fin nH):ℕ:=
 ps.w*((univ.filter fun u:Fin (ps.nG+1)=>ps.φp u=v).card +(univ.filter fun u:Fin (ps.nG+1)=>ps.φm u=v).card)
private noncomputable def bb {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (ps:d8 parH) (a b:Fin nH):ℕ:=
 ps.w*((if ps.z=a/\ps.φp 0=b then 1 else 0) +(if ps.φm 0=a/\ps.z=b then 1 else 0) +(univ.filter fun i:Fin (ps.nG+1)=>
  match ps.parG i with
  | some (p,true)=>ps.φp p=a/\ps.φp i=b
  | some (p,false)=>ps.φp i=a/\ps.φp p=b
  | none=>False).card +(univ.filter fun i:Fin (ps.nG+1)=>
  match ps.parG i with
  | some (p,true)=>ps.φm p=a/\ps.φm i=b
  | some (p,false)=>ps.φm i=a/\ps.φm p=b
  | none=>False).card)
private noncomputable def co {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (fs:eg parH) (v:Fin nH):ℕ:=
 ∑ u ∈ univ.filter (fun u:Fin fs.nF=>fs.φ u=v),bm fs.parF u
lemma kv {nH m:ℕ} [NeZero m]
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (T:FracTourn m) {ZH:ℝ} (hZH_eq:ZH=ae (aa parH) T) (hZH_pos:0 < ZH)
 (qH:(Fin nH->Fin m)->ℝ)
 (hqH_eq:∀ f,qH f=ag (aa parH) T f/ZH)
 (n0:∀ f,0<=qH f) (n2:∑ f,qH f=1) :let m2:Fin nH->Fin nH->ℝ:=fun a b=>
  (∑ xy:Fin m × Fin m,ay qH a b xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>ay qH a b xy.1 xy.2)
 let m3:Fin nH->ℝ:=fun v=>ent (a2 qH v)
 (∑ j:Fin nH,match parH j with|none=>(0:ℝ)|some (p,true)=>m2 p j|some (p,false)=>m2 j p) +(∑ j:Fin nH,match parH j with|none=>m3 j|some (p,_)=>- m3 p)=log ZH:=by
 intro m2 m3;rw[<-sum_add_distrib];have yv:(∑ j:Fin nH,((match parH j with|none=>(0:ℝ)|some (p,true)=>m2 p j|some (p,false)=>m2 j p) +(match parH j with|none=>m3 j|some (p,_)=>- m3 p))) =(∑ j:Fin nH,match parH j with
  | none=>(0:ℝ)
  | some (p,true)=>∑ xy:Fin m × Fin m,ay qH p j xy.1 xy.2*log (T.A xy.1 xy.2)
  | some (p,false)=>∑ xy:Fin m × Fin m,ay qH j p xy.1 xy.2*log (T.A xy.1 xy.2)) +ent qH:=by
  have hfe:=g9 parH hparH T (hZH_eq ▸ hZH_pos);have p3:∀ f,qH f=ag (aa parH) T f/ae (aa parH) T:=
   fun f=>by rw[hqH_eq f,hZH_eq]
  have _g3:ent qH=∑ j:Fin nH,match parH j with
   | none=>m3 j
   | some (p,true)=>ent (fun xy:Fin m × Fin m=>ay qH p j xy.1 xy.2)-m3 p
   | some (p,false)=>ent (fun xy:Fin m × Fin m=>ay qH j p xy.1 xy.2)-m3 p:=by
   refine (congrArg ent (funext p3)).trans (hfe.trans (sum_congr rfl fun j _=> ?_))
   cases parH j with
   | none=>exact congrArg ent (funext fun x=>congrArg (fun g=>a2 g j x) (funext p3).symm)
   | some qd=>
    rcases qd with ⟨p,d⟩;cases d <;> (
     dsimp only[m3];refine congrArg₂ (· - ·) ?_ ?_
     . exact congrArg ent (funext fun xy=>congrArg (fun g=>ay g _ _ xy.1 xy.2) (funext p3).symm)
     . exact congrArg ent (funext fun x=>congrArg (fun g=>a2 g p x) (funext p3).symm))
  rw[_g3,<-sum_add_distrib];refine sum_congr rfl fun j _=>by
   cases parH j with
   | none=>dsimp only[m3]
   | some qd=>rcases qd with ⟨p,d⟩;cases d <;> (dsimp only[m2,m3];ring)
 rw[yv];have w3:(∑ j:Fin nH,match parH j with
  | none=>(0:ℝ)
  | some (p,true)=>∑ xy:Fin m × Fin m,ay qH p j xy.1 xy.2*log (T.A xy.1 xy.2)
  | some (p,false)=>∑ xy:Fin m × Fin m,ay qH j p xy.1 xy.2*log (T.A xy.1 xy.2)) =∑ f:Fin nH->Fin m,qH f*log (ag (aa parH) T f):=by
  have _gi:∀ j:Fin nH,(match parH j with
   | none=>(0:ℝ)
   | some (p,true)=>∑ xy:Fin m × Fin m,ay qH p j xy.1 xy.2*log (T.A xy.1 xy.2)
   | some (p,false)=>∑ xy:Fin m × Fin m,ay qH j p xy.1 xy.2*log (T.A xy.1 xy.2)) =∑ f:Fin nH->Fin m,qH f*log (ao parH T j f):=by
   intro j;cases hp:parH j with
   | none=>simp[ao,hp]
   | some qd=>
    rcases qd with ⟨p,d⟩;have he:∀ (a b:Fin nH),∑ xy:Fin m × Fin m,ay qH a b xy.1 xy.2*log (T.A xy.1 xy.2) =∑ f:Fin nH->Fin m,qH f*log (T.A (f a) (f b)):=by
     intro a b;unfold ay
     calc
      ∑ xy:Fin m × Fin m,(∑ f,if f a=xy.1/\f b=xy.2 then qH f else 0)*log (T.A xy.1 xy.2)
       = ∑ f,∑ xy:Fin m × Fin m,if f a=xy.1/\f b=xy.2 then qH f*log (T.A xy.1 xy.2) else 0:= by simp_rw[sum_mul];rw[sum_comm];refine sum_congr rfl fun f _=>sum_congr rfl fun xy _=>by split_ifs <;> ring
      _ = ∑ f,qH f*log (T.A (f a) (f b)):=
       sum_congr rfl fun f _=>by rw[Fintype.sum_prod_type];simp[ite_and]
    cases d <;> simp only[ao,hp,he]
  simp_rw[_gi];rw[sum_comm];refine sum_congr rfl fun f _=> ?_
  rcases eq_or_lt_of_le (n0 f) with hz|hp
  . simp[<-hz]
  . have rd:0 < ag (aa parH) T f:=by
     have:=hp;rw[hqH_eq f] at this;exact (div_pos_iff_of_pos_right hZH_pos).mp this
    rw[<-mul_sum,<-log_prod,a8 parH hparH T f];intro j _ h0;have hz0:=prod_eq_zero (f:=fun j=>ao parH T j f) (mem_univ j) h0
    rw[a8 parH hparH T f] at rd;linarith
 rw[w3];unfold ent;rw[<-sum_add_distrib]
 calc
  ∑ f:Fin nH->Fin m,(qH f*log (ag (aa parH) T f)+qH f*log (1/qH f))
   = ∑ f:Fin nH->Fin m,qH f*log ZH:= by
    refine sum_congr rfl fun f _=> ?_
    rcases eq_or_lt_of_le (n0 f) with hz|hp
    . simp[<-hz]
    . have rd:0 < ag (aa parH) T f:=by
       have:=hp;rw[hqH_eq f] at this;exact (div_pos_iff_of_pos_right hZH_pos).mp this
      rw[<-mul_add,<-log_mul rd.ne' (one_div_pos.mpr hp).ne'];have:ag (aa parH) T f*(1/qH f)=ZH:=by rw[hqH_eq f];field_simp[rd.ne',hZH_pos.ne']
      rw[this]
  _ = log ZH:= by rw[<-sum_mul,n2,one_mul]
private abbrev fb {n nH:ℕ} (par:Fin n->Option (Fin n × Bool))
 (φ:Fin n->Fin nH) (a b:Fin nH) (i:Fin n):Prop:=
 match par i with
 | some (p,true)=>φ p=a/\φ i=b
 | some (p,false)=>φ i=a/\φ p=b
 | none=>False
private noncomputable abbrev bx {n nH:ℕ} (par:Fin n->Option (Fin n × Bool))
 (φ:Fin n->Fin nH) (a b:Fin nH):ℕ:=
 (univ.filter (fb par φ a b)).card
lemma gz {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (fs:eg parH) (a b:Fin nH):be fs a b=fs.w*bx fs.parF fs.φ a b:=by
 unfold be bx;congr 1;exact congrArg card (filter_congr fun i _=>by
  unfold fb;cases fs.parF i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl)
lemma gu {nH:ℕ} {parH:Fin nH->Option (Fin nH × Bool)}
 (ps:d8 parH) (a b:Fin nH) :bb ps a b=ps.w*((if ps.z=a/\ps.φp 0=b then 1 else 0) +(if ps.φm 0=a/\ps.z=b then 1 else 0)+bx ps.parG ps.φp a b+bx ps.parG ps.φm a b):=by
 unfold bb bx;congr 1;congr 1
 . congr 1;exact congrArg card (filter_congr fun i _=>by
    unfold fb;cases ps.parG i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl)
 . exact congrArg card (filter_congr fun i _=>by
    unfold fb;cases ps.parG i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl)
lemma ir {α:Type} (ls:List α) (c:ℕ) (f:α->ℕ) :(ls.map fun x=>c*f x).sum=c*(ls.map f).sum:=by induction ls with|nil=>simp|cons _ _ ih=>simp[ih,mul_add]
private abbrev az {nH:ℕ} {M:Type*} [AddCommMonoid M]
 (parH:Fin nH->Option (Fin nH × Bool)) (g:Fin nH->Fin nH->M):M:=
 ∑ j:Fin nH,match parH j with|none=>0|some (p,true)=>g p j|some (p,false)=>g j p
lemma bn {nH:ℕ} {M:Type*} [AddCommMonoid M]
 {parH:Fin nH->Option (Fin nH × Bool)} {g₁ g₂:Fin nH->Fin nH->M}
 (h:∀ a b,g₁ a b=g₂ a b):az parH g₁=az parH g₂:=
 sum_congr rfl fun j _=>by cases parH j with|none=>rfl|some qd=>rcases qd with ⟨_,d⟩;cases d <;> exact h _ _
lemma g8 {nH:ℕ} {M:Type*} [AddCommMonoid M]
 {parH:Fin nH->Option (Fin nH × Bool)}:az parH (fun _ _=>(0:M))=0:=
 sum_eq_zero fun j _=>by cases parH j with|none=>rfl|some qd=>rcases qd with ⟨_,d⟩;cases d <;> rfl
lemma ce {nH:ℕ} {M:Type*} [AddCommMonoid M]
 {parH:Fin nH->Option (Fin nH × Bool)} (g₁ g₂:Fin nH->Fin nH->M) :az parH (fun a b=>g₁ a b+g₂ a b)=az parH g₁+az parH g₂:=by
 unfold az;rw[<-sum_add_distrib];refine sum_congr rfl fun j _=>by cases parH j with|none=>simp|some qd=>rcases qd with ⟨_,d⟩;cases d <;> rfl
lemma ca {nH:ℕ} {R:Type*} [Semiring R]
 {parH:Fin nH->Option (Fin nH × Bool)} (c:R) (g:Fin nH->Fin nH->R) :c*az parH g=az parH (fun a b=>c*g a b):=by
 unfold az;rw[mul_sum];refine sum_congr rfl fun j _=>by cases parH j with|none=>simp|some qd=>rcases qd with ⟨_,d⟩;cases d <;> rfl
lemma fa {α:Type*} {nH:ℕ} {M:Type*} [AddCommMonoid M]
 (parH:Fin nH->Option (Fin nH × Bool)) (ls:List α) (g:α->Fin nH->Fin nH->M) :(ls.map fun x=>az parH (g x)).sum=az parH (fun a b=>(ls.map fun x=>g x a b).sum):=by
 induction ls with
 | nil=>simp[g8]
 | cons x rest ih=>simp only[List.map_cons,List.sum_cons,ih,ce]
lemma dh {nH:ℕ} {M:Type*} [AddCommMonoid M]
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (g:Fin nH->Fin nH->M) (a b:Fin nH) (hab:(aa parH).Adj a b) :az parH (fun x y=>if a=x/\b=y then g x y else 0)=g a b:=by
 unfold az;rcases hab with hb|ha
 . rw[sum_eq_single b]
   . simp[hb]
   . intro j _ hjb;cases hj:parH j with
     | none=>rfl
     | some qd=>
      rcases qd with ⟨p,dj⟩;cases dj
      . simp only[ite_eq_right_iff,and_imp];intro hap hbp;subst hap;subst hbp
        have:=hparH b a true hb;have:=hparH a b false hj;omega
      . simp[hjb.symm]
   . intro h;exact (h (mem_univ b)).elim
 . rw[sum_eq_single a]
   . simp[ha]
   . intro j _ hja;cases hj:parH j with
     | none=>rfl
     | some qd=>
      rcases qd with ⟨p,dj⟩;cases dj
      . simp[hja.symm]
      . simp only[ite_eq_right_iff,and_imp];intro hap hbp;subst hap;subst hbp
        have:=hparH a b false ha;have:=hparH b a true hj;omega
   . intro h;exact (h (mem_univ a)).elim
lemma fz {n nH:ℕ} {M:Type*} [AddCommMonoid M]
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (par:Fin n->Option (Fin n × Bool)) (φ:Fin n->Fin nH)
 (hhom:∀ i p d,par i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p))
 (g:Fin nH->Fin nH->M) :az par (fun u v=>g (φ u) (φ v))=az parH (fun a b=>bx par φ a b • g a b):=by
 have _gd:∀ i:Fin n,(match par i with
  | none=>(0:M)|some (p,true)=>g (φ p) (φ i)|some (p,false)=>g (φ i) (φ p)) =az parH (fun a b=>if fb par φ a b i then g a b else 0):=by
  intro i;cases hp:par i with
  | none=>
   exact (bn (g₂:=fun _ _=>0) fun a b=>by simp[fb,hp]).trans g8 |>.symm
  | some pd=>
   rcases pd with ⟨p,d⟩;have n5:=hhom i p d hp;cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at n5 ⊢
   . exact (dh parH hparH g (φ i) (φ p) n5).symm.trans
      (bn fun a b=>by simp[fb,hp])
   . exact (dh parH hparH g (φ p) (φ i) n5).symm.trans
      (bn fun a b=>by simp[fb,hp])
 unfold az;simp_rw[_gd];rw[sum_comm];refine sum_congr rfl fun j _=>by
  cases parH j with
  | none=>simp
  | some qd=>rcases qd with ⟨_,d⟩;cases d <;> simp[<-sum_filter,sum_const]
lemma fc {nH:ℕ}
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 {a b:Fin nH} (hab:(aa parH).Adj a b):bx parH id a b=1:=by
 rcases hab with hb|ha
 . rw[bx,show (univ.filter (fb parH id a b))={b} by
    ext i;simp only[mem_filter,mem_univ,true_and,mem_singleton,fb,id];constructor
    . intro hi;cases hi':parH i with
      | none=>simp[hi'] at hi
      | some pd'=>
       rcases pd' with ⟨p',d'⟩;cases d'
       . simp only[hi'] at hi;rcases hi with ⟨rfl,rfl⟩;have:=hparH p' i true hb;have:=hparH i p' false hi';omega
       . simp only[hi'] at hi;exact hi.2
    . rintro rfl;simp[hb]]
   simp
 . rw[bx,show (univ.filter (fb parH id a b))={a} by
    ext i;simp only[mem_filter,mem_univ,true_and,mem_singleton,fb,id];constructor
    . intro hi;cases hi':parH i with
      | none=>simp[hi'] at hi
      | some pd'=>
       rcases pd' with ⟨p',d'⟩;cases d'
       . simp only[hi'] at hi;exact hi.1
       . simp only[hi'] at hi;rcases hi with ⟨rfl,rfl⟩;have:=hparH p' i false ha;have:=hparH i p' true hi';omega
    . rintro rfl;simp[ha]]
   simp
lemma dn {nH m:ℕ} [NeZero m]
 (parH:Fin nH->Option (Fin nH × Bool)) (T:FracTourn m) (f:Fin nH->Fin m)
 (hw:0 < ag (aa parH) T f) {a b:Fin nH} (hab:(aa parH).Adj a b) :0 < T.A (f a) (f b):=by
 by_contra hle;push Not at hle
 have nc:(a,b) ∈ digraphEdgeFinset (aa parH):=mem_digraphEdgeFinset.mpr hab;unfold ag at hw;linarith [prod_eq_zero (f:=fun p=>T.A (f p.1) (f p.2)) nc (le_antisymm hle (T.nonneg _ _))]
lemma dg {n nH:ℕ}
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (par:Fin n->Option (Fin n × Bool)) (φ:Fin n->Fin nH)
 (hhom:∀ i p d,par i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p))
 (v:Fin nH) :∑ u ∈ univ.filter (fun u:Fin n=>φ u=v),bm par u =az parH (fun a b=>((if a=v then 1 else 0)+(if b=v then 1 else 0))*bx par φ a b):=by
 have hL:∑ u ∈ univ.filter (fun u:Fin n=>φ u=v),bm par u =az par (fun u w=>(if φ u=v then 1 else 0)+(if φ w=v then 1 else 0)):=by
  have hd:∀ u,bm par u=(if (par u).isSome then 1 else 0) +(univ.filter fun i:Fin n=>match par i with|some (p,_)=>p=u|none=>False).card:=fun _=>rfl
  simp_rw[hd,sum_add_distrib];have h1:∑ u ∈ univ.filter (fun u:Fin n=>φ u=v),(if (par u).isSome then 1 else 0) =∑ i:Fin n,match par i with|none=>0|some _=>if φ i=v then 1 else 0:=by rw[sum_filter];exact sum_congr rfl fun i _=>by cases par i <;> simp
  have h2:∑ u ∈ univ.filter (fun u:Fin n=>φ u=v),(univ.filter fun i:Fin n=>match par i with|some (p,_)=>p=u|none=>False).card =∑ i:Fin n,match par i with|none=>0|some (p,_)=>if φ p=v then 1 else 0:=by
   simp_rw[card_eq_sum_ones,sum_filter];have wc:∀ a:Fin n,(if φ a=v then ∑ i:Fin n,if (match par i with|some (p,_)=>p=a|none=>False) then 1 else 0 else 0) =∑ i:Fin n,if φ a=v then (if (match par i with|some (p,_)=>p=a|none=>False) then 1 else 0) else 0:=
    fun _=>by split_ifs <;> simp
   simp_rw[wc];rw[sum_comm];refine sum_congr rfl fun i _=>by
    cases par i with
    | none=>simp
    | some pd=>
     rcases pd with ⟨p,_⟩;rw[sum_eq_single p]
     . simp
     . intro a _ hap;simp[Ne.symm hap]
     . intro h;exact (h (mem_univ p)).elim
  rw[h1,h2,<-sum_add_distrib];unfold az;exact sum_congr rfl fun i _=>by cases par i with|none=>simp|some pd=>rcases pd with ⟨_,d⟩;cases d <;> simp[add_comm]
 rw[hL,fz parH hparH par φ hhom (fun a b=>(if a=v then 1 else 0)+(if b=v then 1 else 0))]
 exact bn fun a b=>by simp[smul_eq_mul,mul_comm]
lemma dr {n nH:ℕ}
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (par:Fin n->Option (Fin n × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val)
 (φ:Fin n->Fin nH)
 (hhom:∀ i p d,par i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p)) :(digraphEdgeFinset (aa par)).card=az parH (bx par φ):=by
 rw[a9 par hpar];unfold cx;rw[card_eq_sum_ones,sum_filter];have h1:(∑ i:Fin n,if (par i).isSome then 1 else 0)=az par (fun _ _=>1):=
  sum_congr rfl fun i _=>by cases par i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl
 rw[h1,fz parH hparH par φ hhom (fun _ _=>1)]
 exact bn fun a b=>by simp
lemma kz {nH:ℕ}
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (q:ℕ) (frees:List (eg parH)) (pairs:List (d8 parH))
 (s5:∀ j p d,parH j=some (p,d)->(frees.map (fun fs=>be fs (if d then p else j) (if d then j else p))).sum +(pairs.map (fun ps=>bb ps (if d then p else j) (if d then j else p))).sum=q) :(frees.map fun fs=>fs.w*(digraphEdgeFinset (aa fs.parF)).card).sum +(pairs.map fun ps=>ps.w*(2*((digraphEdgeFinset (aa ps.parG)).card+1))).sum =q*(digraphEdgeFinset (aa parH)).card:=by
 have s0:(frees.map fun fs=>fs.w*(digraphEdgeFinset (aa fs.parF)).card).sum =az parH (fun a b=>(frees.map fun fs=>be fs a b).sum):=by
  calc
   _ = (frees.map fun fs=>az parH (fun a b=>be fs a b)).sum:=by
    congr 1;refine List.map_congr_left fun fs _=> ?_
    rw[dr parH hparH fs.parF fs.parF_lt fs.φ fs.hom,ca];exact bn fun a b=>(gz fs a b).symm
   _ = _:=fa parH frees (fun fs a b=>be fs a b)
 have ph:(pairs.map fun ps=>ps.w*(2*((digraphEdgeFinset (aa ps.parG)).card+1))).sum =az parH (fun a b=>(pairs.map fun ps=>bb ps a b).sum):=by
  calc
   _ = (pairs.map fun ps=>az parH (fun a b=>bb ps a b)).sum:=by
    congr 1;refine List.map_congr_left fun ps _=> ?_
    have h1:=dr parH hparH ps.parG ps.parG_lt ps.φp ps.hom_p;have h2:=dr parH hparH ps.parG ps.parG_lt ps.φm ps.hom_m;have ha1:=dh parH hparH (fun _ _=>(1:ℕ)) ps.z (ps.φp 0) ps.att_p
    have ha2:=dh parH hparH (fun _ _=>(1:ℕ)) (ps.φm 0) ps.z ps.att_m
    calc
     ps.w*(2*((digraphEdgeFinset (aa ps.parG)).card+1))
      = ps.w*(1+1+(digraphEdgeFinset (aa ps.parG)).card+(digraphEdgeFinset (aa ps.parG)).card):= by ring
     _ = ps.w*(az parH (fun x y=>if ps.z=x/\ps.φp 0=y then 1 else 0) +az parH (fun x y=>if ps.φm 0=x/\ps.z=y then 1 else 0) +az parH (bx ps.parG ps.φp)+az parH (bx ps.parG ps.φm)):= by rw[ha1,ha2,<-h1,<-h2]
     _ = az parH (fun a b=>bb ps a b):= by rw[<-ce,<-ce,<-ce,ca];exact bn fun a b=>(gu ps a b).symm
   _ = _:=fa parH pairs (fun ps a b=>bb ps a b)
 have _fm:(digraphEdgeFinset (aa parH)).card=az parH (fun _ _=>1):=by
  rw[dr parH hparH parH hparH id (fun i p d hp=>by cases d <;> simp[aa,hp])]
  refine sum_congr rfl fun j _=>by
   cases hp:parH j with
   | none=>rfl
   | some qd=>
    rcases qd with ⟨p,d⟩;cases d
    . exact fc parH hparH (Or.inr hp)
    . exact fc parH hparH (Or.inl hp)
 rw[s0,ph,<-ce,_fm,ca];refine sum_congr rfl fun j _=>by
  cases hp:parH j with
  | none=>simp
  | some qd=>rcases qd with ⟨p,d⟩;have hc:=s5 j p d hp;cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hc ⊢ <;> (rw[hc,mul_one])
theorem iy {nH:ℕ}
 (parH:Fin nH->Option (Fin nH × Bool))
 (hparH:∀ i p d,parH i=some (p,d)->p.val < i.val)
 (q:ℕ) (hq:1<=q)
 (frees:List (eg parH))
 (pairs:List (d8 parH))
 (hV:∀ v:Fin nH,(frees.map (fun fs=>cl fs v)).sum +(pairs.map (fun ps=>cj ps v)).sum<=q)
 (hE:∀ j qd,parH j=some qd->let a:=if qd.2 then qd.1 else j
  let b:=if qd.2 then j else qd.1
  (frees.map (fun fs=>be fs a b)).sum +(pairs.map (fun ps=>bb ps a b)).sum=q) :ak (aa parH):=by
 rw[aq];intro m hm T;set ZH:=ae (aa parH) T;rcases eq_or_lt_of_le (b8 (aa parH) T) with hz|hZH_pos
 . exact hz.symm.le.trans (by positivity)
 have na:(0:ℝ) < m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out);let qH:(Fin nH->Fin m)->ℝ:=fun f=>ag (aa parH) T f/ZH
 have n0:∀ f,0<=qH f:=fun f=>div_nonneg (b7 _ T f) hZH_pos.le
 have n2:∑ f,qH f=1:=by simp only[qH,<-sum_div];exact div_self hZH_pos.ne'
 let m2:Fin nH->Fin nH->ℝ:=fun a b=>
  (∑ xy:Fin m × Fin m,ay qH a b xy.1 xy.2*log (T.A xy.1 xy.2)) +ent (fun xy:Fin m × Fin m=>ay qH a b xy.1 xy.2)
 let m3:Fin nH->ℝ:=fun v=>ent (a2 qH v)
 have qi:∀ {n:ℕ} (par:Fin n->Option (Fin n × Bool)) (φ:Fin n->Fin nH)
  (hhom:∀ i p d,par i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p)),az par (fun u w=>m2 (φ u) (φ w)) =az parH (fun a b=>(bx par φ a b:ℝ)*m2 a b):=fun par φ hhom=>
  (fz parH hparH par φ hhom m2).trans (bn fun _ _=>nsmul_eq_mul _ _)
 have ty:∀ fs:eg parH,(fs.w:ℝ)*(az parH (fun a b=>(bx fs.parF fs.φ a b:ℝ)*m2 a b) +(∑ v:Fin nH,((univ.filter fun u:Fin fs.nF=>fs.φ u=v).card:ℝ)*m3 v -
  ∑ v:Fin nH,(co fs v:ℝ)*m3 v)) <=(fs.w:ℝ)*((fs.nF:ℝ)*log m -
  ((digraphEdgeFinset (aa fs.parF)).card:ℝ)*log 2):=by
  intro fs;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _);set ZF:=ae (aa fs.parF) T;let pV:Fin fs.nF->Fin m->ℝ:=fun u x=>a2 qH (fs.φ u) x
  let pE:Fin fs.nF->Fin fs.nF->Fin m->Fin m->ℝ:=fun u v x y=>ay qH (fs.φ u) (fs.φ v) x y
  have hM:bu fs.parF pV pE:=
   { par_lt:=fs.parF_lt
     pV_nn:=fun _ _=>fi n0 _ _
     pE_nn:=fun _ _ _ _=>fj n0 _ _ _ _
     pV_sum:=fun _=>by simp[pV,gq,n2]
     pE_fst:=fun _ _ d _ _=>by cases d <;> simp[pE,pV,eh,du]
     pE_snd:=fun _ _ d _ _=>by cases d <;> simp[pE,pV,eh,du] }
  have oj:∀ i p d,fs.parF i=some (p,d)->∀ x y,0 < (if d then pE p i x y else pE i p y x)->0 < (if d then T.A x y else T.A y x):=by
   intro i p d hp x y hmp;have n5:=fs.hom i p d hp;have hsh:∀ {a b:Fin nH} {u v:Fin m},(aa parH).Adj a b->0 < ay qH a b u v->0 < T.A u v:=by
    intro a b u v hab hm';obtain ⟨f,_,hf⟩:=de hm';split_ifs at hf with hfeq
    . rcases hfeq with ⟨rfl,rfl⟩
      exact dn parH T f ((div_pos_iff_of_pos_right hZH_pos).mp hf) hab
    . linarith
   cases d <;> simp only[Bool.false_eq_true,↓reduceIte,pE] at n5 hmp ⊢
   . exact hsh n5 hmp
   . exact hsh n5 hmp
  obtain ⟨hmp_sum,_,_⟩:=hM.sum_and_marginals;have vs:∀ f ∈ univ,0 < bc fs.parF pV pE f->0 < ag (aa fs.parF) T f:=by
   intro f _ nl;rw[a8 fs.parF fs.parF_lt T f];obtain ⟨_,hpEpos⟩:=hM.pV_pos_of_mProb_pos f nl;refine prod_pos fun i _=> ?_
   unfold ao;cases hp:fs.parF i with
   | none=>exact one_pos
   | some pd=>
    rcases pd with ⟨p,d⟩;have hA:=oj i p d hp (f p) (f i) (hpEpos i p d hp);cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hA ⊢ <;> exact hA
  have xc:=en univ (bc fs.parF pV pE) (ag (aa fs.parF) T)
   (fun f _=>hM.prob_nn f) (fun f _=>b7 _ T f) vs hmp_sum
  rw[hM.expected_log_ratio T oj] at xc;have nr:(∑ i:Fin fs.nF,match fs.parF i with
   | none=>ent (pV i)
   | some (p,true)=>(∑ xy:Fin m × Fin m,pE p i xy.1 xy.2*log (T.A xy.1 xy.2))+ent (fun xy:Fin m × Fin m=>pE p i xy.1 xy.2)-ent (pV p)
   | some (p,false)=>(∑ xy:Fin m × Fin m,pE i p xy.1 xy.2*log (T.A xy.1 xy.2))+ent (fun xy:Fin m × Fin m=>pE i p xy.1 xy.2)-ent (pV p)) =az fs.parF (fun u w=>m2 (fs.φ u) (fs.φ w)) +∑ i:Fin fs.nF,match fs.parF i with|none=>m3 (fs.φ i)|some (p,_)=>- m3 (fs.φ p):=by
   unfold az;rw[<-sum_add_distrib];exact sum_congr rfl fun i _=>by cases fs.parF i with|none=>simp[pV,m3]|some pd=>rcases pd with ⟨_,d⟩;cases d <;> simp[m2,pE,pV,m3] <;> ring
  have _db:(∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>fs.φ u=v),((1:ℝ)-(bm fs.parF u:ℝ)))*m3 v) =∑ v:Fin nH,((univ.filter fun u:Fin fs.nF=>fs.φ u=v).card:ℝ)*m3 v -
   ∑ v:Fin nH,(co fs v:ℝ)*m3 v:=by
   rw[<-sum_sub_distrib];exact sum_congr rfl fun v _=>by simp[co,sum_sub_distrib,sub_mul,Nat.cast_sum]
  have z3:0 < ZF:=by
   obtain ⟨f,_,hf⟩:=de (by linarith:0 < ∑ f ∈ univ,bc fs.parF pV pE f)
   exact lt_of_lt_of_le (vs f (mem_univ f) hf) (single_le_sum (fun g _=>b7 _ T g) (mem_univ f))
  have rh:=(aq _).mp fs.tas m T;have _d9:log ZF<=(fs.nF:ℝ)*log m-((digraphEdgeFinset (aa fs.parF)).card:ℝ)*log 2:=by have:=log_le_log z3 rh;rw[Fintype.card_fin,log_mul (by positivity) (by positivity),log_pow,log_pow,one_div,log_inv] at this;linarith
  have uj:(∑ i:Fin fs.nF,match fs.parF i with
   | none=>ent (pV i)
   | some (p,true)=>(∑ xy:Fin m × Fin m,pE p i xy.1 xy.2*log (T.A xy.1 xy.2))+ent (fun xy:Fin m × Fin m=>pE p i xy.1 xy.2)-ent (pV p)
   | some (p,false)=>(∑ xy:Fin m × Fin m,pE i p xy.1 xy.2*log (T.A xy.1 xy.2))+ent (fun xy:Fin m × Fin m=>pE i p xy.1 xy.2)-ent (pV p))<=log ZF:=by
   refine (sum_congr rfl fun i _=> ?_).trans_le xc
   cases fs.parF i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl
  rw[nr,qi fs.parF fs.φ fs.hom] at uj;have hvc:=er fs.parF fs.φ m3;have ta:(∑ i:Fin fs.nF,match fs.parF i with|none=>m3 (fs.φ i)|some (p,_)=>- m3 (fs.φ p)) =∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>fs.φ u=v),((1:ℝ)-(bm fs.parF u:ℝ)))*m3 v:=
   (sum_congr rfl fun i _=>by cases fs.parF i <;> rfl).trans (hvc.trans (sum_congr rfl fun v _=>by rfl))
  rw[ta,_db] at uj;linarith
 let m9:d8 parH->Fin nH->ℕ:=fun ps v=>
  (if ps.z=v then 2 else 0) +(∑ u ∈ univ.filter (fun u=>ps.φp u=v),(bm ps.parG u+(if u=0 then 1 else 0))) +(∑ u ∈ univ.filter (fun u=>ps.φm u=v),(bm ps.parG u+(if u=0 then 1 else 0)))
 have tp:∀ ps:d8 parH,(ps.w:ℝ)*(az parH (fun a b=>((if ps.z=a/\ps.φp 0=b then 1 else 0)+(if ps.φm 0=a/\ps.z=b then 1 else 0) +bx ps.parG ps.φp a b+bx ps.parG ps.φm a b:ℕ)*m2 a b) +(∑ v:Fin nH,(((univ.filter fun u:Fin (ps.nG+1)=>ps.φp u=v).card +(univ.filter fun u:Fin (ps.nG+1)=>ps.φm u=v).card:ℕ):ℝ)*m3 v -
  ∑ v:Fin nH,(m9 ps v:ℝ)*m3 v)) <=(ps.w:ℝ)*(2*(((ps.nG+1:ℕ):ℝ)*log m -
  (((digraphEdgeFinset (aa ps.parG)).card+1:ℕ):ℝ)*log 2)):=by
  intro ps;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _);have tq:=ia ps.parG ps.parG_lt ps.parG_zero parH ps.z ps.φp true ps.att_p ps.hom_p T hZH_pos qH (fun _=>rfl) n0 n2
  have tu:=ia ps.parG ps.parG_lt ps.parG_zero parH ps.z ps.φm false ps.att_m ps.hom_m T hZH_pos qH (fun _=>rfl) n0 n2
  dsimp only at tq tu;simp only[Bool.false_eq_true,↓reduceIte] at tq tu;let o6:Bool->Fin m->ℝ:=fun dir x=>
   ∑ g,(if dir then T.A x (g 0) else T.A (g 0) x)*ag (aa ps.parG) T g
  have ym:∀ x:Fin m,o6 true x+o6 false x=ae (aa ps.parG) T:=fun x=>by
   simp only[o6,↓reduceIte,Bool.false_eq_true,ae,<-sum_add_distrib];exact sum_congr rfl fun g _=>by rw[<-add_mul,T.tour,one_mul]
  have wf:∀ (dir:Bool) (φ:Fin (ps.nG+1)->Fin nH)
   (_hatt:if dir then (aa parH).Adj ps.z (φ 0) else (aa parH).Adj (φ 0) ps.z)
   (_hhom:∀ i p d,ps.parG i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p))
   (x:Fin m),0 < a2 qH ps.z x->0 < o6 dir x:=by
   intro dir φ qv hhom x hpx;obtain ⟨f,_,hf⟩:=de hpx;split_ifs at hf with hfz
   . have hwp:0 < ag (aa parH) T f:=(div_pos_iff_of_pos_right hZH_pos).mp hf
     have hwg:0 < ag (aa ps.parG) T (fun i=>f (φ i)):=prod_pos fun p hp=>by
      rcases mem_digraphEdgeFinset.mp hp with hb|ha
      . exact dn parH T f hwp (hhom p.2 p.1 true hb)
      . exact dn parH T f hwp (hhom p.1 p.2 false ha)
     have hAz:0 < if dir then T.A x (f (φ 0)) else T.A (f (φ 0)) x:=by
      cases dir <;> simp only[Bool.false_eq_true,↓reduceIte] at qv ⊢
      . rw[<-hfz];exact dn parH T f hwp qv
      . rw[<-hfz];exact dn parH T f hwp qv
     refine lt_of_lt_of_le (mul_pos hAz hwg) (single_le_sum (f:=fun g=>(if dir then T.A x (g 0) else T.A (g 0) x)*ag (aa ps.parG) T g) (fun g _=> ?_) (mem_univ (fun i=>f (φ i))))
     exact mul_nonneg (by cases dir <;> simp[T.nonneg]) (b7 _ T g)
   . linarith
  have y3:(∑ x:Fin m,a2 qH ps.z x*log (o6 true x)) +(∑ x:Fin m,a2 qH ps.z x*log (o6 false x)) <=2*(((ps.nG+1:ℕ):ℝ)*log m-(((digraphEdgeFinset (aa ps.parG)).card+1:ℕ):ℝ)*log 2):=by
   have rh:=(aq _).mp ps.tas m T;rw[Fintype.card_fin] at rh;rw[<-sum_add_distrib]
   calc
    _ <= ∑ x:Fin m,a2 qH ps.z x*(2*(((ps.nG+1:ℕ):ℝ)*log m-(((digraphEdgeFinset (aa ps.parG)).card+1:ℕ):ℝ)*log 2)):=by
     refine sum_le_sum fun x _=> ?_
     rcases eq_or_lt_of_le (fi n0 ps.z x) with h0x|hpx
     . simp[<-h0x]
     . rw[<-mul_add];apply mul_le_mul_of_nonneg_left _ hpx.le
       have hpP:=wf true ps.φp ps.att_p ps.hom_p x hpx;have hpM:=wf false ps.φm ps.att_m ps.hom_m x hpx;rw[<-log_mul hpP.ne' hpM.ne'];have _b0:o6 true x*o6 false x<=((1/2:ℝ) ^ ((digraphEdgeFinset (aa ps.parG)).card+1)*(m:ℝ) ^ (ps.nG+1)) ^ 2:=by
        have h1:o6 true x*o6 false x<=(ae (aa ps.parG) T/2) ^ 2:=by nlinarith [sq_nonneg (o6 true x-o6 false x),ym x]
        have h2:(ae (aa ps.parG) T/2) ^ 2<=((1/2:ℝ) ^ ((digraphEdgeFinset (aa ps.parG)).card+1)*(m:ℝ) ^ (ps.nG+1)) ^ 2:=by apply pow_le_pow_left₀ (by have:=b8 (aa ps.parG) T;positivity);rw[pow_succ];linarith
        exact h1.trans h2
       calc
        log (o6 true x*o6 false x)
         <= log (((1/2:ℝ) ^ ((digraphEdgeFinset (aa ps.parG)).card+1)*(m:ℝ) ^ (ps.nG+1)) ^ 2):=log_le_log (mul_pos hpP hpM) _b0
        _ = _:= by rw[log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,one_div,log_inv];push_cast;ring
    _ = _:= by rw[<-sum_mul,gq,n2,one_mul]
  have uo:∀ (φ:Fin (ps.nG+1)->Fin nH) (dir:Bool)
   (qv:if dir then (aa parH).Adj ps.z (φ 0) else (aa parH).Adj (φ 0) ps.z)
   (hhom:∀ i p d,ps.parG i=some (p,d)->if d then (aa parH).Adj (φ p) (φ i) else (aa parH).Adj (φ i) (φ p)),(if dir then m2 ps.z (φ 0) else m2 (φ 0) ps.z)-m3 ps.z +(∑ i:Fin (ps.nG+1),match ps.parG i with
    | none=>if i=0 then 0 else m3 (φ i)
    | some (p,true)=>m2 (φ p) (φ i)-m3 (φ p)
    | some (p,false)=>m2 (φ i) (φ p)-m3 (φ p)) =az parH (fun a b=>((if (if dir then ps.z=a/\φ 0=b else φ 0=a/\ps.z=b) then 1 else 0)+bx ps.parG φ a b:ℕ)*m2 a b) +((∑ v:Fin nH,((univ.filter fun u:Fin (ps.nG+1)=>φ u=v).card:ℝ)*m3 v) -
    (∑ v:Fin nH,(((if ps.z=v then 1 else 0)+∑ u ∈ univ.filter (fun u=>φ u=v),(bm ps.parG u+(if u=0 then 1 else 0)):ℕ):ℝ)*m3 v)):=by
   intro φ dir qv hhom;have ya:(∑ i:Fin (ps.nG+1),match ps.parG i with
    | none=>if i=0 then 0 else m3 (φ i)
    | some (p,true)=>m2 (φ p) (φ i)-m3 (φ p)
    | some (p,false)=>m2 (φ i) (φ p)-m3 (φ p)) =az ps.parG (fun u w=>m2 (φ u) (φ w)) +(∑ i:Fin (ps.nG+1),match ps.parG i with|none=>m3 (φ i)|some (p,_)=>- m3 (φ p))-m3 (φ 0):=by
    have nd:(∑ i:Fin (ps.nG+1),match ps.parG i with
     | none=>if i=0 then 0 else m3 (φ i)
     | some (p,true)=>m2 (φ p) (φ i)-m3 (φ p)
     | some (p,false)=>m2 (φ i) (φ p)-m3 (φ p))+m3 (φ 0) =az ps.parG (fun u w=>m2 (φ u) (φ w)) +(∑ i:Fin (ps.nG+1),match ps.parG i with|none=>m3 (φ i)|some (p,_)=>- m3 (φ p)):=by
     rw[show m3 (φ 0)=∑ i:Fin (ps.nG+1),if i=0 then m3 (φ i) else 0 by simp,<-sum_add_distrib]
     unfold az;rw[<-sum_add_distrib];refine sum_congr rfl fun i _=> ?_
     by_cases hi:i=0
     . subst hi;simp[ps.parG_zero]
     . cases ps.parG i with|none=>simp[hi]|some pd=>rcases pd with ⟨_,d⟩;cases d <;> simp[hi] <;> ring
    linarith
   have _cp:(if dir then m2 ps.z (φ 0) else m2 (φ 0) ps.z) =az parH (fun a b=>if (if dir then ps.z=a/\φ 0=b else φ 0=a/\ps.z=b) then m2 a b else 0):=by
    cases dir <;> simp only[Bool.false_eq_true,↓reduceIte] at qv ⊢
    . exact (dh parH hparH m2 (φ 0) ps.z qv).symm
    . exact (dh parH hparH m2 ps.z (φ 0) qv).symm
   have _ii:(if dir then m2 ps.z (φ 0) else m2 (φ 0) ps.z)+az parH (fun a b=>(bx ps.parG φ a b:ℝ)*m2 a b) =az parH (fun a b=>((if (if dir then ps.z=a/\φ 0=b else φ 0=a/\ps.z=b) then 1 else 0)+bx ps.parG φ a b:ℕ)*m2 a b):=by rw[_cp,<-ce];exact bn fun a b=>by push_cast;split_ifs <;> ring
   have _fr:m3 (φ 0)=∑ v:Fin nH,(∑ u ∈ univ.filter (fun u:Fin (ps.nG+1)=>φ u=v),((if u=0 then 1 else 0:ℕ):ℝ))*m3 v:=by
    calc
     m3 (φ 0)=∑ v:Fin nH,if φ 0=v then m3 v else 0:=by simp
     _ = _:=sum_congr rfl fun v _=>by
      rw[sum_filter,sum_eq_single (0:Fin (ps.nG+1))]
      . by_cases hv:φ 0=v <;> simp[hv]
      . intro x _ hx;simp[hx]
      . intro h;exact (h (mem_univ 0)).elim
   have _if:(∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),((1:ℝ)-(bm ps.parG u:ℝ)))*m3 v)-m3 ps.z-m3 (φ 0) =(∑ v:Fin nH,((univ.filter fun u:Fin (ps.nG+1)=>φ u=v).card:ℝ)*m3 v) -
    (∑ v:Fin nH,(((if ps.z=v then 1 else 0)+∑ u ∈ univ.filter (fun u=>φ u=v),(bm ps.parG u+(if u=0 then 1 else 0)):ℕ):ℝ)*m3 v):=by
    rw[show m3 ps.z=∑ v:Fin nH,((if ps.z=v then 1 else 0:ℕ):ℝ)*m3 v by simp,_fr,<-sum_sub_distrib,<-sum_sub_distrib,<-sum_sub_distrib]
    exact sum_congr rfl fun v _=>by push_cast;simp only[sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one];ring
   rw[ya,qi ps.parG φ hhom];have hvc:=er ps.parG φ m3;have ta:(∑ i:Fin (ps.nG+1),match ps.parG i with|none=>m3 (φ i)|some (p,_)=>- m3 (φ p)) =∑ v:Fin nH,(∑ u ∈ univ.filter (fun u=>φ u=v),((1:ℝ)-(bm ps.parG u:ℝ)))*m3 v:=
    (sum_congr rfl fun i _=>by cases ps.parG i <;> rfl).trans (hvc.trans (sum_congr rfl fun v _=>by rfl))
   rw[ta];linarith
  have hbp:=uo ps.φp true ps.att_p ps.hom_p;have hbm:=uo ps.φm false ps.att_m ps.hom_m;simp only[Bool.false_eq_true,↓reduceIte] at hbp hbm;have z2:az parH (fun a b=>((if ps.z=a/\ps.φp 0=b then 1 else 0)+bx ps.parG ps.φp a b:ℕ)*m2 a b) +az parH (fun a b=>((if ps.φm 0=a/\ps.z=b then 1 else 0)+bx ps.parG ps.φm a b:ℕ)*m2 a b) =az parH (fun a b=>((if ps.z=a/\ps.φp 0=b then 1 else 0)+(if ps.φm 0=a/\ps.z=b then 1 else 0)+bx ps.parG ps.φp a b+bx ps.parG ps.φm a b:ℕ)*m2 a b):=by rw[<-ce];exact bn fun _ _=>by push_cast;ring
  have hvp:(∑ v:Fin nH,((univ.filter fun u:Fin (ps.nG+1)=>ps.φp u=v).card:ℝ)*m3 v) +(∑ v:Fin nH,((univ.filter fun u:Fin (ps.nG+1)=>ps.φm u=v).card:ℝ)*m3 v) =∑ v:Fin nH,(((univ.filter fun u:Fin (ps.nG+1)=>ps.φp u=v).card+(univ.filter fun u:Fin (ps.nG+1)=>ps.φm u=v).card:ℕ):ℝ)*m3 v:=by rw[<-sum_add_distrib];exact sum_congr rfl fun _ _=>by push_cast;ring
  have hdp:(∑ v:Fin nH,(((if ps.z=v then 1 else 0)+∑ u ∈ univ.filter (fun u=>ps.φp u=v),(bm ps.parG u+(if u=0 then 1 else 0)):ℕ):ℝ)*m3 v) +(∑ v:Fin nH,(((if ps.z=v then 1 else 0)+∑ u ∈ univ.filter (fun u=>ps.φm u=v),(bm ps.parG u+(if u=0 then 1 else 0)):ℕ):ℝ)*m3 v) =∑ v:Fin nH,(m9 ps v:ℝ)*m3 v:=by rw[<-sum_add_distrib];exact sum_congr rfl fun _ _=>by simp only[m9];split_ifs <;> push_cast <;> ring
  have zb:m2 ps.z (ps.φp 0)-m3 ps.z+(∑ i:Fin (ps.nG+1),match ps.parG i with|none=>if i=0 then 0 else m3 (ps.φp i)|some (p,true)=>m2 (ps.φp p) (ps.φp i)-m3 (ps.φp p)|some (p,false)=>m2 (ps.φp i) (ps.φp p)-m3 (ps.φp p))<=∑ x:Fin m,a2 qH ps.z x*log (o6 true x):=by refine (le_of_eq ?_).trans tq;congr 1;exact sum_congr rfl fun i _=>by cases ps.parG i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl
  have zi:m2 (ps.φm 0) ps.z-m3 ps.z+(∑ i:Fin (ps.nG+1),match ps.parG i with|none=>if i=0 then 0 else m3 (ps.φm i)|some (p,true)=>m2 (ps.φm p) (ps.φm i)-m3 (ps.φm p)|some (p,false)=>m2 (ps.φm i) (ps.φm p)-m3 (ps.φm p))<=∑ x:Fin m,a2 qH ps.z x*log (o6 false x):=by refine (le_of_eq ?_).trans tu;congr 1;exact sum_congr rfl fun i _=>by cases ps.parG i with|none=>rfl|some pd=>rcases pd with ⟨_,d⟩;cases d <;> rfl
  linarith [zb,zi,y3,hbp,hbm,z2,hvp,hdp]
 have s5:∀ j p d,parH j=some (p,d)->(frees.map (fun fs=>be fs (if d then p else j) (if d then j else p))).sum +(pairs.map (fun ps=>bb ps (if d then p else j) (if d then j else p))).sum=q:=
  fun j p d hp=>hE j (p,d) hp
 let o7:Fin nH->ℕ:=fun v=>(frees.map fun fs=>cl fs v).sum+(pairs.map fun ps=>cj ps v).sum
 let _fs:Fin nH->ℕ:=fun v=>(frees.map fun fs=>fs.w*co fs v).sum+(pairs.map fun ps=>ps.w*m9 ps v).sum
 have qt:∀ (ps:d8 parH) (v:Fin nH),m9 ps v =az parH (fun a b=>((if a=v then 1 else 0)+(if b=v then 1 else 0)) *((if ps.z=a/\ps.φp 0=b then 1 else 0)+(if ps.φm 0=a/\ps.z=b then 1 else 0)+bx ps.parG ps.φp a b+bx ps.parG ps.φm a b)):=by
  intro ps v;have h0s:∀ φ:Fin (ps.nG+1)->Fin nH,∑ u ∈ univ.filter (fun u=>φ u=v),(if u=0 then 1 else 0)=if φ 0=v then 1 else 0:=fun φ=>by
   rw[sum_filter,sum_eq_single (0:Fin (ps.nG+1))]
   . simp
   . intro u _ hu;simp[hu]
   . intro h;exact (h (mem_univ 0)).elim
  have hL:m9 ps v=((if ps.z=v then 1 else 0)+(if ps.φp 0=v then 1 else 0)) +((if ps.φm 0=v then 1 else 0)+(if ps.z=v then 1 else 0)) +(∑ u ∈ univ.filter (fun u=>ps.φp u=v),bm ps.parG u) +(∑ u ∈ univ.filter (fun u=>ps.φm u=v),bm ps.parG u):=by unfold m9;simp only[sum_add_distrib,h0s];split_ifs <;> omega
  rw[hL,<-dh parH hparH (fun a b=>(if a=v then 1 else 0)+(if b=v then 1 else 0)) ps.z (ps.φp 0) ps.att_p,<-dh parH hparH (fun a b=>(if a=v then 1 else 0)+(if b=v then 1 else 0)) (ps.φm 0) ps.z ps.att_m,dg parH hparH ps.parG ps.φp ps.hom_p v,dg parH hparH ps.parG ps.φm ps.hom_m v,<-ce,<-ce,<-ce]
  exact bn fun _ _=>by split_ifs <;> ring
 have xl:∀ v:Fin nH,_fs v=q*bm parH v:=by
  intro v;have _cy:bm parH v=az parH (fun a b=>(if a=v then 1 else 0)+(if b=v then 1 else 0)):=by
   have h0:=dg parH hparH parH id (fun i p d hp=>by cases d <;> simp[aa,hp]) v
   have hL:∑ u ∈ univ.filter (fun u:Fin nH=>u=v),bm parH u=bm parH v:=by rw[show (univ.filter fun u:Fin nH=>u=v)={v} by ext u;simp,sum_singleton]
   refine hL.symm.trans (h0.trans (sum_congr rfl fun j _=>by
    cases hp:parH j with
    | none=>rfl
    | some qd=>
     rcases qd with ⟨p,d⟩;cases d
     . dsimp only;rw[fc parH hparH (Or.inr hp),mul_one]
     . dsimp only;rw[fc parH hparH (Or.inl hp),mul_one]))
  let wv:Fin nH->Fin nH->ℕ:=fun a b=>(if a=v then 1 else 0)+(if b=v then 1 else 0)
  have _g4:(frees.map fun fs=>fs.w*co fs v).sum=az parH (fun a b=>wv a b*(frees.map fun fs=>be fs a b).sum):=by
   calc
    _ = (frees.map fun fs=>az parH (fun a b=>wv a b*be fs a b)).sum:=by
     congr 1;refine List.map_congr_left fun fs _=> ?_
     rw[co,dg parH hparH fs.parF fs.φ fs.hom v,ca];exact bn fun a b=>by rw[gz];dsimp only[wv];ring
    _ = az parH (fun a b=>(frees.map fun fs=>wv a b*be fs a b).sum):=fa parH frees _
    _ = _:=bn fun a b=>ir frees (wv a b) (fun fs=>be fs a b)
  have _gj:(pairs.map fun ps=>ps.w*m9 ps v).sum=az parH (fun a b=>wv a b*(pairs.map fun ps=>bb ps a b).sum):=by
   calc
    _ = (pairs.map fun ps=>az parH (fun a b=>wv a b*bb ps a b)).sum:=by
     congr 1;refine List.map_congr_left fun ps _=> ?_
     rw[qt ps v,ca];exact bn fun a b=>by rw[gu];dsimp only[wv];ring
    _ = az parH (fun a b=>(pairs.map fun ps=>wv a b*bb ps a b).sum):=fa parH pairs _
    _ = _:=bn fun a b=>ir pairs (wv a b) (fun ps=>bb ps a b)
  unfold _fs;rw[_g4,_gj,<-ce,_cy,ca];refine sum_congr rfl fun j _=>by
   cases hp:parH j with
   | none=>simp
   | some qd=>rcases qd with ⟨p,d⟩;have hc:=s5 j p d hp;cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hc ⊢ <;> (rw[<-mul_add,hc,mul_comm])
 have _a7:(frees.map fun fs=>(fs.w*fs.nF:ℕ)).sum+(pairs.map fun ps=>(ps.w*(2*(ps.nG+1)):ℕ)).sum=∑ v:Fin nH,o7 v:=by
  have _cj:∀ {k:ℕ} (φ:Fin k->Fin nH),∑ v:Fin nH,(univ.filter fun u=>φ u=v).card=k:=fun φ=>by
   simp_rw[card_eq_sum_ones,sum_filter];rw[sum_comm];simp
  have h1:∀ ls:List (eg parH),(ls.map fun fs=>(fs.w*fs.nF:ℕ)).sum=∑ v:Fin nH,(ls.map fun fs=>cl fs v).sum:=fun ls=>by
   induction ls with
   | nil=>simp
   | cons fs _ ih=>simp only[List.map_cons,List.sum_cons,ih,sum_add_distrib];congr 1;unfold cl;rw[<-mul_sum,_cj]
  have h2:∀ ls:List (d8 parH),(ls.map fun ps=>(ps.w*(2*(ps.nG+1)):ℕ)).sum=∑ v:Fin nH,(ls.map fun ps=>cj ps v).sum:=fun ls=>by
   induction ls with
   | nil=>simp
   | cons ps _ ih=>simp only[List.map_cons,List.sum_cons,ih,sum_add_distrib];congr 1;unfold cj;rw[<-mul_sum,sum_add_distrib,_cj,_cj];ring
  simp only[o7,sum_add_distrib];rw[h1 frees,h2 pairs]
 have _a8:=kz parH hparH q frees pairs s5;have _bd:∑ v:Fin nH,((q-o7 v:ℕ):ℝ)*m3 v<=∑ v:Fin nH,((q-o7 v:ℕ):ℝ)*log m:=
  sum_le_sum fun v _=>mul_le_mul_of_nonneg_left
   (by simpa [m3,ent] using jp univ (a2 qH v) (fun x _=>fi n0 v x) (by rw[gq,n2]))
   (Nat.cast_nonneg _)
 have qa:=List.sum_le_sum (l:=frees) fun fs _=>ty fs
 have p9:=List.sum_le_sum (l:=pairs) fun ps _=>tp ps
 have sw:∀ ls:List (eg parH),(ls.map fun fs=>(fs.w:ℝ)*(az parH (fun a b=>(bx fs.parF fs.φ a b:ℝ)*m2 a b) +(∑ v:Fin nH,((univ.filter fun u:Fin fs.nF=>fs.φ u=v).card:ℝ)*m3 v -
  ∑ v:Fin nH,(co fs v:ℝ)*m3 v))).sum =az parH (fun a b=>((ls.map fun fs=>be fs a b).sum:ℝ)*m2 a b) +(∑ v:Fin nH,((ls.map fun fs=>cl fs v).sum:ℝ)*m3 v) -
  (∑ v:Fin nH,((ls.map fun fs=>fs.w*co fs v).sum:ℝ)*m3 v):=fun ls=>by
  induction ls with
  | nil=>simp[g8]
  | cons fs rest ih=>
   rw[List.map_cons,List.sum_cons,ih,mul_add,mul_sub];have he:(fs.w:ℝ)*az parH (fun a b=>(bx fs.parF fs.φ a b:ℝ)*m2 a b)=az parH (fun a b=>(be fs a b:ℝ)*m2 a b):=by rw[ca];exact bn fun a b=>by rw[gz];push_cast;ring
   have hv1:(fs.w:ℝ)*∑ v:Fin nH,((univ.filter fun u:Fin fs.nF=>fs.φ u=v).card:ℝ)*m3 v=∑ v:Fin nH,(cl fs v:ℝ)*m3 v:=by rw[mul_sum];exact sum_congr rfl fun _ _=>by simp[cl];ring
   have hv2:(fs.w:ℝ)*∑ v:Fin nH,(co fs v:ℝ)*m3 v=∑ v:Fin nH,((fs.w*co fs v:ℕ):ℝ)*m3 v:=by rw[mul_sum];exact sum_congr rfl fun _ _=>by push_cast;ring
   rw[he,hv1,hv2];simp only[List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib];rw[show (az parH fun a b=>((be fs a b:ℝ)*m2 a b+((rest.map fun f=>be f a b).sum:ℝ)*m2 a b)) =az parH (fun a b=>(be fs a b:ℝ)*m2 a b)+az parH (fun a b=>((rest.map fun f=>be f a b).sum:ℝ)*m2 a b) from ce _ _]
   ring
 have sv:∀ ls:List (d8 parH),(ls.map fun ps=>(ps.w:ℝ)*(az parH (fun a b=>((if ps.z=a/\ps.φp 0=b then 1 else 0)+(if ps.φm 0=a/\ps.z=b then 1 else 0)+bx ps.parG ps.φp a b+bx ps.parG ps.φm a b:ℕ)*m2 a b) +(∑ v:Fin nH,(((univ.filter fun u:Fin (ps.nG+1)=>ps.φp u=v).card+(univ.filter fun u:Fin (ps.nG+1)=>ps.φm u=v).card:ℕ):ℝ)*m3 v -
  ∑ v:Fin nH,(m9 ps v:ℝ)*m3 v))).sum =az parH (fun a b=>((ls.map fun ps=>bb ps a b).sum:ℝ)*m2 a b) +(∑ v:Fin nH,((ls.map fun ps=>cj ps v).sum:ℝ)*m3 v) -
  (∑ v:Fin nH,((ls.map fun ps=>ps.w*m9 ps v).sum:ℝ)*m3 v):=fun ls=>by
  induction ls with
  | nil=>simp[g8]
  | cons ps rest ih=>
   rw[List.map_cons,List.sum_cons,ih,mul_add,mul_sub];have he:(ps.w:ℝ)*az parH (fun a b=>(((if ps.z=a/\ps.φp 0=b then 1 else 0:ℕ)+(if ps.φm 0=a/\ps.z=b then 1 else 0:ℕ)+bx ps.parG ps.φp a b+bx ps.parG ps.φm a b:ℕ):ℝ)*m2 a b) =az parH (fun a b=>(bb ps a b:ℝ)*m2 a b):=by rw[ca];exact bn fun a b=>by rw[gu];push_cast;ring
   have hv1:(ps.w:ℝ)*∑ v:Fin nH,(((univ.filter fun u:Fin (ps.nG+1)=>ps.φp u=v).card+(univ.filter fun u:Fin (ps.nG+1)=>ps.φm u=v).card:ℕ):ℝ)*m3 v=∑ v:Fin nH,(cj ps v:ℝ)*m3 v:=by rw[mul_sum];exact sum_congr rfl fun _ _=>by dsimp only[cj];push_cast;ring
   have hv2:(ps.w:ℝ)*∑ v:Fin nH,(m9 ps v:ℝ)*m3 v=∑ v:Fin nH,((ps.w*m9 ps v:ℕ):ℝ)*m3 v:=by rw[mul_sum];exact sum_congr rfl fun _ _=>by push_cast;ring
   rw[he,hv1,hv2];simp only[List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib];rw[show (az parH fun a b=>((bb ps a b:ℝ)*m2 a b+((rest.map fun p=>bb p a b).sum:ℝ)*m2 a b)) =az parH (fun a b=>(bb ps a b:ℝ)*m2 a b)+az parH (fun a b=>((rest.map fun p=>bb p a b).sum:ℝ)*m2 a b) from ce _ _]
   ring
 have _bj:∀ ls:List (eg parH),(ls.map fun fs=>(fs.w:ℝ)*((fs.nF:ℝ)*log m-((digraphEdgeFinset (aa fs.parF)).card:ℝ)*log 2)).sum =((ls.map fun fs=>(fs.w*fs.nF:ℕ)).sum:ℝ)*log m-((ls.map fun fs=>(fs.w*(digraphEdgeFinset (aa fs.parF)).card:ℕ)).sum:ℝ)*log 2:=fun ls=>by
  induction ls with|nil=>simp|cons _ _ ih=>simp only[List.map_cons,List.sum_cons,ih,Nat.cast_add,Nat.cast_mul];ring
 have _bi:∀ ls:List (d8 parH),(ls.map fun ps=>(ps.w:ℝ)*(2*(((ps.nG+1:ℕ):ℝ)*log m-(((digraphEdgeFinset (aa ps.parG)).card+1:ℕ):ℝ)*log 2))).sum =((ls.map fun ps=>(ps.w*(2*(ps.nG+1)):ℕ)).sum:ℝ)*log m-((ls.map fun ps=>(ps.w*(2*((digraphEdgeFinset (aa ps.parG)).card+1)):ℕ)).sum:ℝ)*log 2:=fun ls=>by
  induction ls with|nil=>simp|cons _ _ ih=>simp only[List.map_cons,List.sum_cons];rw[ih];push_cast;ring
 rw[sw frees,_bj frees] at qa;rw[sv pairs,_bi pairs] at p9;have vh :(az parH (fun a b=>((frees.map fun fs=>be fs a b).sum:ℝ)*m2 a b) +(∑ v:Fin nH,((frees.map fun fs=>cl fs v).sum:ℝ)*m3 v) -
  (∑ v:Fin nH,((frees.map fun fs=>fs.w*co fs v).sum:ℝ)*m3 v)) +(az parH (fun a b=>((pairs.map fun ps=>bb ps a b).sum:ℝ)*m2 a b) +(∑ v:Fin nH,((pairs.map fun ps=>cj ps v).sum:ℝ)*m3 v) -
  (∑ v:Fin nH,((pairs.map fun ps=>ps.w*m9 ps v).sum:ℝ)*m3 v)) +(∑ v:Fin nH,((q-o7 v:ℕ):ℝ)*m3 v)=(q:ℝ)*log ZH:=by
  have _hr:az parH (fun a b=>((frees.map fun fs=>be fs a b).sum:ℝ)*m2 a b) +az parH (fun a b=>((pairs.map fun ps=>bb ps a b).sum:ℝ)*m2 a b)=(q:ℝ)*az parH m2:=by
   rw[<-ce,ca];exact sum_congr rfl fun j _=>by
    cases hp:parH j with
    | none=>simp
    | some qd=>rcases qd with ⟨p,d⟩;have hc:=s5 j p d hp;cases d <;> simp only[Bool.false_eq_true,↓reduceIte] at hc ⊢ <;> (rw[<-add_mul,<-Nat.cast_add,hc])
  have _hn:((∑ v:Fin nH,((frees.map fun fs=>cl fs v).sum:ℝ)*m3 v) +(∑ v:Fin nH,((pairs.map fun ps=>cj ps v).sum:ℝ)*m3 v) +(∑ v:Fin nH,((q-o7 v:ℕ):ℝ)*m3 v)) -
   ((∑ v:Fin nH,((frees.map fun fs=>fs.w*co fs v).sum:ℝ)*m3 v) +(∑ v:Fin nH,((pairs.map fun ps=>ps.w*m9 ps v).sum:ℝ)*m3 v)) =(q:ℝ)*∑ j:Fin nH,match parH j with|none=>m3 j|some (p,_)=>- m3 p:=by
   have _f1:(∑ j:Fin nH,match parH j with|none=>m3 j|some (p,_)=>- m3 p) =∑ v:Fin nH,(∑ u ∈ univ.filter (fun u:Fin nH=>u=v),((1:ℝ)-(bm parH u:ℝ)))*m3 v:=
    (sum_congr rfl fun j _=>by cases parH j <;> rfl).trans (er parH id m3)
   rw[_f1,mul_sum];simp only[<-sum_add_distrib,<-sum_sub_distrib];refine sum_congr rfl fun v _=> ?_
   rw[show (univ.filter fun u:Fin nH=>u=v)={v} by ext u;simp,sum_singleton]
   have r2:((frees.map fun fs=>cl fs v).sum:ℝ)+((pairs.map fun ps=>cj ps v).sum:ℝ)+((q-o7 v:ℕ):ℝ)=(q:ℝ):=by exact_mod_cast (show o7 v+(q-o7 v)=q by have:=hV v;dsimp only[o7];omega)
   have _cg:((frees.map fun fs=>fs.w*co fs v).sum:ℝ)+((pairs.map fun ps=>ps.w*m9 ps v).sum:ℝ)=(q:ℝ)*(bm parH v:ℝ):=by exact_mod_cast xl v
   linear_combination r2*m3 v-_cg*m3 v
  have _eb:=kv parH hparH T rfl hZH_pos qH (fun _=>rfl) n0 n2
  rw[<-_eb,mul_add];linarith
 have vg :(((frees.map fun fs=>(fs.w*fs.nF:ℕ)).sum:ℝ)*log m-((frees.map fun fs=>(fs.w*(digraphEdgeFinset (aa fs.parF)).card:ℕ)).sum:ℝ)*log 2) +(((pairs.map fun ps=>(ps.w*(2*(ps.nG+1)):ℕ)).sum:ℝ)*log m-((pairs.map fun ps=>(ps.w*(2*((digraphEdgeFinset (aa ps.parG)).card+1)):ℕ)).sum:ℝ)*log 2) +(∑ v:Fin nH,((q-o7 v:ℕ):ℝ)*log m) =(q:ℝ)*log ((1/2:ℝ) ^ (digraphEdgeFinset (aa parH)).card*(m:ℝ) ^ nH):=by
  have _ct:(frees.map fun fs=>(fs.w*fs.nF:ℕ)).sum+(pairs.map fun ps=>(ps.w*(2*(ps.nG+1)):ℕ)).sum+∑ v:Fin nH,(q-o7 v)=q*nH:=by
   rw[_a7,<-sum_add_distrib]
   calc
    ∑ v:Fin nH,(o7 v+(q-o7 v))=∑ _v:Fin nH,q:=sum_congr rfl fun v _=>by have:=hV v;dsimp only[o7];omega
    _ = q*nH:= by simp[mul_comm]
  have _ho:((frees.map fun fs=>(fs.w*fs.nF:ℕ)).sum:ℝ)+((pairs.map fun ps=>(ps.w*(2*(ps.nG+1)):ℕ)).sum:ℝ)+(∑ v:Fin nH,((q-o7 v:ℕ):ℝ))=(q:ℝ)*(nH:ℝ):=by exact_mod_cast _ct
  have _hs:((frees.map fun fs=>(fs.w*(digraphEdgeFinset (aa fs.parF)).card:ℕ)).sum:ℝ)+((pairs.map fun ps=>(ps.w*(2*((digraphEdgeFinset (aa ps.parG)).card+1)):ℕ)).sum:ℝ)=(q:ℝ)*((digraphEdgeFinset (aa parH)).card:ℝ):=by exact_mod_cast _a8
  rw[<-sum_mul,log_mul (by positivity) (by positivity),log_pow,log_pow,one_div,log_inv]
  linear_combination _ho*log m-_hs*log 2
 have pa:(q:ℝ)*log ZH<=(q:ℝ)*log ((1/2:ℝ) ^ (digraphEdgeFinset (aa parH)).card*(m:ℝ) ^ nH):=by linarith only [qa,p9,_bd,vh,vg]
 rw[Fintype.card_fin];exact (log_le_log_iff hZH_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos na _))).mp
  (le_of_mul_le_mul_left pa (Nat.cast_pos.mpr (by omega)))
private inductive ar where
 | path (dirs:List Bool) (root:Nat)
 | p2p11 (mid:Bool)
 | p2p11Out
 deriving DecidableEq,Repr
private def ar.numVerts:ar->Nat
 | .path dirs _=>dirs.length+1
 | .p2p11 _=>6
 | .p2p11Out=>6
private def f9:Bool->List Bool->Nat
 | _,[]=>0
 | ur,d :: rest=>(if d=ur then 0 else 1)+f9 d rest
private def iz:List Bool->Nat
 | []=>0
 | d :: rest=>f9 d rest
private def k8 (dirs:List Bool):Bool:=
 let fl:=iz dirs
 fl == 0 || (fl == 1 && dirs.length>=3)
private def ar.toParList:ar->List (Option (Nat × Bool))
 | .path dirs root=>
  let k:=min root dirs.length
  none ::(List.range k).map (fun j=>
   some (j,!(dirs.getD (k-1 - j) true))) ++(List.range (dirs.length-k)).map (fun j=>
   let _fx:=if j=0 then 0 else k+j
   some (_fx,dirs.getD (k+j) true))
 | .p2p11 false=>
  [none,some (0,true),some (1,true),none,some (3,false),some (3,false)]
 | .p2p11 true=>
  [none,some (0,true),some (0,false),none,some (3,false),some (3,false)]
 | .p2p11Out=>
  [none,some (0,true),some (1,true),none,some (3,true),some (3,true)]
private structure da where
 n:Nat
 par:List (Option (Nat × Bool))
 q:Nat
 key:Nat
 frees:List (Nat × ar × List Nat)
 pairs:List (Nat × ar × Nat × List Nat × List Nat)
 deriving Repr
private def am {n:Nat} (par:List (Option (Nat × Bool))) (i:Fin n):Option (Fin n × Bool):=
 match par[i.val]? with
 | some (some (p,d))=>if h:p < n then some (⟨p,h⟩,d) else none
 | _=>none
private def bd (n:Nat) (par:List (Option (Nat × Bool))):Bool:=
 par.length == n &&
 (List.range n).all fun i=>
  match par[i]? with
  | some none=>true
  | some (some (p,_))=>p < i
  | none=>false
lemma dl {n:Nat} {par:List (Option (Nat × Bool))}
 (h:bd n par=true) :∀ (i p:Fin n) (d:Bool),am (n:=n) par i=some (p,d)->p.val < i.val:=by
 intro i p d hEq;simp only[bd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h;have hi:=h.2 i.val i.isLt;unfold am at hEq;cases hp:par[i.val]? with
 | none=>simp[hp] at hEq
 | some opt=>
  cases opt with
  | none=>simp[hp] at hEq
  | some pd=>
   rcases pd with ⟨p',d'⟩;simp only[hp,decide_eq_true_eq] at hi hEq;have hp':p' < n:=lt_trans hi i.isLt;simp only[hp',↓reduceDIte,Option.some.injEq,Prod.mk.injEq] at hEq;rcases hEq with ⟨rfl,rfl⟩;exact hi
private def g4 (par:List (Option (Nat × Bool))) (u v:Nat):Bool:=
 (match par[v]? with
  | some (some (p,true))=>p == u
  | _=>false) ||
 (match par[u]? with
  | some (some (p,false))=>p == v
  | _=>false)
private def g3:ar->Bool
 | .path dirs root=>k8 dirs && root<=dirs.length
 | .p2p11 _=>true
 | .p2p11Out=>true
private def ed (n:Nat) (parH parG:List (Option (Nat × Bool))) (φ:List Nat):Bool:=
 φ.length == parG.length &&
 φ.all (· < n) &&
 (List.range parG.length).all fun i=>
  match parG[i]? with
  | some (some (p,true))=>g4 parH (φ.getD p 0) (φ.getD i 0)
  | some (some (p,false))=>g4 parH (φ.getD i 0) (φ.getD p 0)
  | _=>true
private def ct (φ:List Nat) (v:Nat):Nat:=
 φ.countP (· == v)
private def cu (parG:List (Option (Nat × Bool))) (φ:List Nat) (a b:Nat):Nat:=
 (List.range parG.length).countP fun i=>
  match parG[i]? with
  | some (some (p,true))=>φ.getD p 0 == a && φ.getD i 0 == b
  | some (some (p,false))=>φ.getD i 0 == a && φ.getD p 0 == b
  | _=>false
private def fu (c:da):Bool:=
 0 < c.q &&
 bd c.n c.par &&
 c.frees.all (fun (w,k,φ)=>
  0 < w && g3 k && ed c.n c.par k.toParList φ) &&
 c.pairs.all (fun (w,k,z,φm,φp)=>
  0 < w && g3 k && z < c.n &&
  ed c.n c.par k.toParList φm &&
  ed c.n c.par k.toParList φp &&
  g4 c.par (φm.getD 0 0) z &&
  g4 c.par z (φp.getD 0 0)) &&
 (List.range c.n).all (fun v=>
  let vf:=(c.frees.map fun (w,_,φ)=>w*ct φ v).sum
  let vp:=(c.pairs.map fun (w,_,_,φm,φp)=>
   w*(ct φp v+ct φm v)).sum
  vf+vp<=c.q) &&
 (List.range c.n).all (fun j=>
  match c.par[j]? with
  | some (some (p,d))=>
   let a:=if d then p else j;let b:=if d then j else p;let ef:=(c.frees.map fun (w,k,φ)=>w*cu k.toParList φ a b).sum
   let ep:=(c.pairs.map fun (w,k,z,φm,φp)=>
    w*((if z == a && φp.getD 0 0 == b then 1 else 0) +(if φm.getD 0 0 == a && z == b then 1 else 0) +cu k.toParList φp a b +cu k.toParList φm a b)).sum
   ef+ep == c.q
  | _=>true)
lemma d7 {n:Nat} {par:List (Option (Nat × Bool))}
 (u v:Fin n) :g4 par u.val v.val=true↔(aa (am par)).Adj u v:=by
 unfold g4 aa am;simp only[Bool.or_eq_true];constructor
 . rintro (h1|h2)
   . left
     cases hp:par[v.val]? with
     | none=>simp[hp] at h1
     | some opt=>cases opt with
      | none=>simp[hp] at h1
      | some pd=>
       rcases pd with ⟨p,d⟩;cases d
       . simp[hp] at h1
       . simp only[hp,beq_iff_eq] at h1;subst h1
         simp[u.isLt]
   . right
     cases hp:par[u.val]? with
     | none=>simp[hp] at h2
     | some opt=>cases opt with
      | none=>simp[hp] at h2
      | some pd=>
       rcases pd with ⟨p,d⟩;cases d
       . simp only[hp,beq_iff_eq] at h2;subst h2
         simp[v.isLt]
       . simp[hp] at h2
 . rintro (h1|h2)
   . left
     cases hp:par[v.val]? with
     | none=>simp[hp] at h1
     | some opt=>cases opt with
      | none=>simp[hp] at h1
      | some pd=>
       rcases pd with ⟨p,d⟩;cases d
       . simp[hp] at h1
       . simp only[hp] at h1 ⊢;split_ifs at h1 with hlt
         . simp only[Option.some.injEq,Prod.mk.injEq] at h1
           have:p=u.val:=congrArg Fin.val h1.1;simp[this]
   . right
     cases hp:par[u.val]? with
     | none=>simp[hp] at h2
     | some opt=>cases opt with
      | none=>simp[hp] at h2
      | some pd=>
       rcases pd with ⟨p,d⟩;cases d
       . simp only[hp] at h2 ⊢;split_ifs at h2 with hlt
         . simp only[Option.some.injEq,Prod.mk.injEq] at h2
           have:p=v.val:=congrArg Fin.val h2.1;simp[this]
       . simp[hp] at h2
lemma jr (m:Nat) (p:Nat->Bool) :(List.range m).countP p=∑ i ∈ range m,if p i then 1 else 0:=by
 induction m with
 | zero=>simp
 | succ k ih=>
  rw[List.range_succ,List.countP_append,List.countP_cons,List.countP_nil,sum_range_succ,ih];cases p k <;> simp
lemma ew {m n:Nat} (parG:List (Option (Nat × Bool)))
 (hvG:bd m parG=true) (φ:List Nat)
 (hφ:∀ u:Fin m,φ.getD u.val 0 < n) (a b:Fin n) :(univ.filter fun i:Fin m=>
  match am (n:=m) parG i with
  | some (p,true)=>(⟨φ.getD p.val 0,hφ p⟩:Fin n)=a/\(⟨φ.getD i.val 0,hφ i⟩:Fin n)=b
  | some (p,false)=>(⟨φ.getD i.val 0,hφ i⟩:Fin n)=a/\(⟨φ.getD p.val 0,hφ p⟩:Fin n)=b
  | none=>False).card=cu parG φ a.val b.val:=by
 have hlen:parG.length=m:=by simp only[bd,Bool.and_eq_true,beq_iff_eq] at hvG;exact hvG.1
 unfold cu;rw[hlen,jr,card_eq_sum_ones,sum_filter,<-Fin.sum_univ_eq_sum_range];refine sum_congr rfl fun i _=> ?_
 unfold am;cases hp:parG[i.val]? with
 | none=>simp
 | some opt=>cases opt with
  | none=>simp
  | some pd=>
   rcases pd with ⟨p,d⟩;have rn:p < m:=by simp only[bd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at hvG;have:=hvG.2 i.val i.isLt;simp only[hp,decide_eq_true_eq] at this;exact lt_trans this i.isLt
   simp only[rn,↓reduceDIte];cases d <;> simp[Fin.ext_iff]
lemma eu {m n:Nat} (φ:List Nat)
 (hφ:∀ u:Fin m,φ.getD u.val 0 < n) (hlen:φ.length=m) (v:Fin n) :(univ.filter fun u:Fin m=>(⟨φ.getD u.val 0,hφ u⟩:Fin n)=v).card =ct φ v.val:=by
 unfold ct;rw[card_eq_sum_ones,sum_filter];simp only[Fin.ext_iff];rw[Fin.sum_univ_eq_sum_range (fun i=>if φ.getD i 0=v.val then 1 else 0),<-hlen]
 have h1:∀ (l:List Nat),∑ i ∈ range l.length,(if l.getD i 0=v.val then 1 else 0) =l.countP (· == v.val):=by
  intro l;induction l with
  | nil=>simp
  | cons a rest ih=>
   simp only[List.length_cons,List.countP_cons,beq_iff_eq];rw[sum_range_succ'];simp only[List.getD_cons_zero,List.getD_cons_succ,ih]
 exact h1 φ
lemma ds {nG m n:Nat} (hEq:nG+1=m)
 (parG:List (Option (Nat × Bool))) (hvG:bd m parG=true)
 (φ:List Nat) (hφ:∀ u:Fin m,φ.getD u.val 0 < n) (a b:Fin n) :(univ.filter fun i:Fin (nG+1)=>
  match (match am (n:=m) parG (finCongr hEq i) with
   | none=>none
   | some (p,d)=>some ((finCongr hEq).symm p,d)) with
  | some (p,true)=>(⟨φ.getD (finCongr hEq p).val 0,hφ _⟩:Fin n)=a /\(⟨φ.getD (finCongr hEq i).val 0,hφ _⟩:Fin n)=b
  | some (p,false)=>(⟨φ.getD (finCongr hEq i).val 0,hφ _⟩:Fin n)=a /\(⟨φ.getD (finCongr hEq p).val 0,hφ _⟩:Fin n)=b
  | none=>False).card=cu parG φ a.val b.val:=by
 rw[<-ew parG hvG φ hφ a b];refine card_bij (fun i _=>finCongr hEq i) ?_ ?_ ?_
 . intro i hi;simp only[mem_filter,mem_univ,true_and] at hi ⊢
   cases h:am (n:=m) parG (finCongr hEq i) with
   | none=>simp only[h] at hi
   | some pd=>rcases pd with ⟨p,d⟩;simp only[h] at hi ⊢;cases d <;> simpa [Equiv.apply_symm_apply] using hi
 . intro x _ y _ h;exact (finCongr hEq).injective h
 . intro j hj;refine ⟨(finCongr hEq).symm j,?_,by simp⟩
   simp only[mem_filter,mem_univ,true_and] at hj ⊢;cases h:am (n:=m) parG j with
   | none=>simp only[h] at hj
   | some pd=>
    rcases pd with ⟨p,d⟩;simp only[Equiv.apply_symm_apply,h] at hj ⊢;cases d <;> simpa [Equiv.apply_symm_apply] using hj
lemma g7 {α β:Type*} {p:α->Prop} (l:List α) (f:∀ a,p a->β)
 (g:β->Nat) (h:α->Nat) (hp:∀ a ∈ l,p a)
 (heq:∀ a (ha:p a),g (f a ha)=h a) :((l.pmap f hp).map g).sum=(l.map h).sum:=by
 induction l with
 | nil=>rfl
 | cons a r ih=>
  simp only[List.pmap_cons,List.map_cons,List.sum_cons,heq,ih (fun x hx=>hp x (List.mem_cons_of_mem a hx))]
theorem gj (c:da) (hchk:fu c=true)
 (P:ar->Prop)
 (hPf:∀ x ∈ c.frees,P x.2.1)
 (hPp:∀ x ∈ c.pairs,P x.2.1)
 (hkind:∀ k:ar,P k->g3 k=true->ak (aa (am (n:=k.numVerts) k.toParList))) :ak (aa (am (n:=c.n) c.par)):=by
 simp only[fu,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at hchk;rcases hchk with ⟨⟨⟨⟨⟨hq,hparV⟩,hfV⟩,hpV⟩,hVV⟩,hEV⟩;have za:=dl hparV;have pv:∀ k:ar,k.toParList.length=k.numVerts:=by
  intro k;cases k with
  | path dirs root=>
   simp[ar.toParList,ar.numVerts]
  | p2p11 b=>cases b <;> rfl
  | p2p11Out=>rfl
 have oz:∀ k:ar,bd k.numVerts k.toParList=true:=by
  intro k;cases k with
  | path dirs root=>
   simp only[bd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range];refine ⟨pv (.path dirs root),fun i hi=> ?_⟩
   simp only[ar.toParList,ar.numVerts] at hi ⊢;set kk:=min root dirs.length;by_cases h0:i=0
   . subst h0;simp
   . by_cases h1:i<=kk
     . have n1:((none :: (List.range kk).map (fun j=>some (j,!dirs.getD (kk-1 - j) true))) ++(List.range (dirs.length-kk)).map (fun j=>some (if j=0 then 0 else kk+j,dirs.getD (kk+j) true)))[i]? =some (some (i-1,!dirs.getD (kk-1 - (i-1)) true)):=by
        rw[List.getElem?_append_left (by simp;omega)]
        have xa:i=(i-1)+1:=by omega
        conv_lhs=>rw[xa]
        rw[List.getElem?_cons_succ];simp[show i-1 < kk by omega]
       rw[n1];simp only[decide_eq_true_eq];omega
     . have n1:((none :: (List.range kk).map (fun j=>some (j,!dirs.getD (kk-1 - j) true))) ++(List.range (dirs.length-kk)).map (fun j=>some (if j=0 then 0 else kk+j,dirs.getD (kk+j) true)))[i]? =some (some (if i-(kk+1)=0 then 0 else kk+(i-(kk+1)),dirs.getD (kk+(i-(kk+1))) true)):=by
        rw[List.getElem?_append_right (by simp;omega)]
        simp[show i-(kk+1) < dirs.length-kk by omega]
       rw[n1];simp only[decide_eq_true_eq];split_ifs <;> omega
  | p2p11 b=>cases b <;> decide
  | p2p11Out=>decide
 have zn:∀ k:ar,am (n:=k.numVerts) k.toParList ⟨0,by cases k <;> simp[ar.numVerts]⟩=none:=by
  intro k;cases k with
  | path dirs root=>simp[am,ar.toParList]
  | p2p11 b=>cases b <;> simp[am,ar.toParList]
  | p2p11Out=>simp[am,ar.toParList]
 have oa:∀ (k:ar) (φ:List Nat),ed c.n c.par k.toParList φ=true->(∀ u:Fin k.numVerts,φ.getD u.val 0 < c.n) /\(∀ i p d,am (n:=k.numVerts) k.toParList i=some (p,d)->g4 c.par (if d then φ.getD p.val 0 else φ.getD i.val 0)
  (if d then φ.getD i.val 0 else φ.getD p.val 0)=true):=by
  intro k φ hhom;simp only[ed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hhom;rcases hhom with ⟨⟨hφlen,hφlt⟩,hedge⟩;refine ⟨fun u=>by
   have hu:u.val < φ.length:=by rw[hφlen,pv];exact u.isLt
   have n1:φ.getD u.val 0=φ[u.val]'hu:=by simp[List.getD,List.getElem?_eq_getElem hu]
   rw[n1];exact hφlt _ (List.getElem_mem hu),fun i p d hpi_eq=>by
   have hi:=hedge i.val (by rw[pv];exact i.isLt)
   unfold am at hpi_eq;cases hpi:k.toParList[i.val]? with
   | none=>simp[hpi] at hpi_eq
   | some opt=>cases opt with
    | none=>simp[hpi] at hpi_eq
    | some pd=>
     rcases pd with ⟨p',d'⟩;simp only[hpi] at hpi_eq hi;split_ifs at hpi_eq with hlt
     . simp only[Option.some.injEq,Prod.mk.injEq] at hpi_eq
       rcases hpi_eq with ⟨rfl,rfl⟩;cases d' <;> exact hi⟩
 let wx:∀ x ∈ c.frees,eg (am (n:=c.n) c.par):=
  fun ⟨w,k,φ⟩ hx=>
   { nF:=k.numVerts
     parF:=am k.toParList
     parF_lt:=dl (oz k)
     tas:=hkind k (hPf _ hx) (hfV _ hx).1.2
     φ:=fun u=>⟨φ.getD u.val 0,(oa k φ (hfV _ hx).2).1 u⟩
     w:=w
     hom:=fun i p d hp=>by
      have hh:=(oa k φ (hfV _ hx).2).2 i p d hp;cases d <;> exact (d7 _ _).mp hh }
 let ww:∀ x ∈ c.pairs,d8 (am (n:=c.n) c.par):=
  fun ⟨w,k,z,φm,φp⟩ hx=>
   { nG:=k.numVerts-1
     parG:=fun i=>
      match am (n:=k.numVerts) k.toParList
       (finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts]) i) with
      | none=>none
      | some (p,d)=>
       some ((finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts])).symm p,d)
     parG_lt:=fun i p d hEq=>by
      set ec:=finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts])
      cases h1:am (n:=k.numVerts) k.toParList (ec i) with
      | none=>simp[h1] at hEq
      | some pd=>
       rcases pd with ⟨p',d'⟩;simp only[h1,Option.some.injEq,Prod.mk.injEq] at hEq;rcases hEq with ⟨rfl,rfl⟩;exact dl (oz k) (ec i) p' d' h1
     parG_zero:=by
      have ru:0 < k.numVerts:=by cases k <;> simp[ar.numVerts]
      have hz':finCongr (show k.numVerts-1+1=k.numVerts by omega) 0=⟨0,ru⟩:=Fin.ext rfl
      simp[hz',zn k]
     tas:=bf
      (finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts])).symm
      (fun a b=>by
       simp only[aa,finCongr_apply,finCongr_symm_apply,Fin.cast_cast,Fin.cast_eq_self];cases am k.toParList b <;> cases am k.toParList a <;>
        simp[Prod.ext_iff,Fin.ext_iff])
      (hkind k (hPp _ hx) (hpV _ hx).1.1.1.1.1.2)
     z:=⟨z,(hpV _ hx).1.1.1.1.2⟩
     φp:=fun i=>⟨φp.getD (finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts]) i).val 0,(oa k φp (hpV _ hx).1.1.2).1 _⟩
     φm:=fun i=>⟨φm.getD (finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts]) i).val 0,(oa k φm (hpV _ hx).1.1.1.2).1 _⟩
     w:=w
     att_p:=(d7 ⟨z,(hpV _ hx).1.1.1.1.2⟩
      ⟨φp.getD 0 0,(oa k φp (hpV _ hx).1.1.2).1 ⟨0,by cases k <;> simp[ar.numVerts]⟩⟩).mp (hpV _ hx).2
     att_m:=(d7
      ⟨φm.getD 0 0,(oa k φm (hpV _ hx).1.1.1.2).1 ⟨0,by cases k <;> simp[ar.numVerts]⟩⟩
      ⟨z,(hpV _ hx).1.1.1.1.2⟩).mp (hpV _ hx).1.2
     hom_p:=fun i p d hEq=>by
      set ec:=finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts])
      cases h1:am (n:=k.numVerts) k.toParList (ec i) with
      | none=>simp[h1] at hEq
      | some pd=>
       rcases pd with ⟨p',d'⟩;simp only[h1,Option.some.injEq,Prod.mk.injEq] at hEq;rcases hEq with ⟨rfl,rfl⟩;have hh:=(oa k φp (hpV _ hx).1.1.2).2 (ec i) p' d' h1;cases d' <;> exact (d7 _ _).mp (by simpa [ec] using hh)
     hom_m:=fun i p d hEq=>by
      set ec:=finCongr (show k.numVerts-1+1=k.numVerts by cases k <;> simp[ar.numVerts])
      cases h1:am (n:=k.numVerts) k.toParList (ec i) with
      | none=>simp[h1] at hEq
      | some pd=>
       rcases pd with ⟨p',d'⟩;simp only[h1,Option.some.injEq,Prod.mk.injEq] at hEq;rcases hEq with ⟨rfl,rfl⟩;have hh:=(oa k φm (hpV _ hx).1.1.1.2).2 (ec i) p' d' h1;cases d' <;> exact (d7 _ _).mp (by simpa [ec] using hh) }
 let frees:List (eg (am (n:=c.n) c.par)):=c.frees.pmap wx (fun _ h=>h)
 let pairs:List (d8 (am (n:=c.n) c.par)):=c.pairs.pmap ww (fun _ h=>h)
 refine iy (am c.par) za c.q (by omega) frees pairs ?_ ?_
 . intro v
   have hv:=hVV v.val v.isLt;have s0:(frees.map fun fs=>cl fs v).sum =(c.frees.map fun (w,_,φ)=>w*ct φ v.val).sum:=
    g7 c.frees wx _ _ _ fun ⟨w,k,φ⟩ hx=>by
     have hf:=hfV (w,k,φ) hx;simp only[Bool.and_eq_true,ed,beq_iff_eq] at hf;unfold cl;dsimp only[wx];rw[eu φ _ (by rw[hf.2.1.1,pv]) v]
   have ph:(pairs.map fun ps=>cj ps v).sum =(c.pairs.map fun (w,_,_,φm,φp)=>
    w*(ct φp v.val+ct φm v.val)).sum:=
    g7 c.pairs ww _ _ _ fun ⟨w,k,z,φm,φp⟩ hx=>by
     have hp:=hpV (w,k,z,φm,φp) hx;simp only[Bool.and_eq_true,ed,beq_iff_eq] at hp;have ru:0 < k.numVerts:=by cases k <;> simp[ar.numVerts]
     have oc:k.numVerts-1+1=k.numVerts:=by omega
     have hcv:∀ (φ:List Nat) (hfl:φ.length=k.numVerts)
      (hfb:∀ u:Fin k.numVerts,φ.getD u.val 0 < c.n),(univ.filter fun u:Fin (k.numVerts-1+1)=>
       (⟨φ.getD (finCongr oc u).val 0,hfb (finCongr oc u)⟩:Fin c.n)=v).card =ct φ v.val:=by
      intro φ hfl hfb;rw[<-eu φ hfb hfl v];exact card_bij (fun u _=>finCongr oc u) (fun _ h=>by simpa using h)
       (fun _ _ _ _ h=>(finCongr oc).injective h)
       (fun u hu=>⟨(finCongr oc).symm u,by simpa using hu,by simp⟩)
     unfold cj;dsimp only[ww];refine congrArg (w*·) (congrArg₂ (·+·) ?_ ?_)
     . exact hcv φp (by rw[hp.1.1.2.1.1,pv]) _
     . exact hcv φm (by rw[hp.1.1.1.2.1.1,pv]) _
   rw[s0,ph];exact hv
 . intro j ⟨p,d⟩ hqd
   have hev:=hEV j.val j.isLt;unfold am at hqd;cases hpj:c.par[j.val]? with
   | none=>simp[hpj] at hqd
   | some opt=>cases opt with
    | none=>simp[hpj] at hqd
    | some pd=>
     rcases pd with ⟨p',d'⟩;simp only[hpj] at hqd hev;split_ifs at hqd with hlt
     . simp only[Option.some.injEq,Prod.mk.injEq] at hqd
       rcases hqd with ⟨rfl,rfl⟩;set a:Fin c.n:=if d' then ⟨p',hlt⟩ else j;set b:Fin c.n:=if d' then j else ⟨p',hlt⟩;have _hm:a.val=if d' then p' else j.val:=by cases d' <;> rfl
       have _hj:b.val=if d' then j.val else p':=by cases d' <;> rfl
       have s0:(frees.map fun fs=>be fs a b).sum =(c.frees.map fun (w,k,φ)=>w*cu k.toParList φ a.val b.val).sum:=
        g7 c.frees wx _ _ _ fun ⟨w,k,φ⟩ hx=>by
         unfold be;dsimp only[wx];exact congrArg (w*·) (by
          convert ew k.toParList (oz k) φ
           (oa k φ (hfV _ hx).2).1 a b using 2
          ext i;cases h:am k.toParList i with
          | none=>simp[h]
          | some pd=>rcases pd with ⟨p,d⟩;cases d <;> simp[h])
       have ph:(pairs.map fun ps=>bb ps a b).sum =(c.pairs.map fun (w,k,z,φm,φp)=>
        w*((if z == a.val && φp.getD 0 0 == b.val then 1 else 0) +(if φm.getD 0 0 == a.val && z == b.val then 1 else 0) +cu k.toParList φp a.val b.val +cu k.toParList φm a.val b.val)).sum:=
        g7 c.pairs ww _ _ _ fun ⟨w,k,z,φm,φp⟩ hx=>by
         have ru:0 < k.numVerts:=by cases k <;> simp[ar.numVerts]
         have oc:k.numVerts-1+1=k.numVerts:=by omega
         unfold bb;dsimp only[ww];refine congrArg (w*·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_)
         . have hz0:(finCongr oc 0).val=0:=rfl
           simp only[Fin.ext_iff,hz0,Bool.and_eq_true,beq_iff_eq]
         . refine (congrArg card (filter_congr fun i _=> ?_)).trans
            (ds oc k.toParList (oz k) φp
             (oa k φp (hpV _ hx).1.1.2).1 a b)
           cases am k.toParList (finCongr oc i) with
           | none=>rfl
           | some pd=>rcases pd with ⟨p,d⟩;cases d <;> rfl
         . refine (congrArg card (filter_congr fun i _=> ?_)).trans
            (ds oc k.toParList (oz k) φm
             (oa k φm (hpV _ hx).1.1.1.2).1 a b)
           cases am k.toParList (finCongr oc i) with
           | none=>rfl
           | some pd=>rcases pd with ⟨p,d⟩;cases d <;> rfl
       change (frees.map fun fs=>be fs a b).sum +(pairs.map fun ps=>bb ps a b).sum=c.q
       rw[s0,ph,_hm,_hj]
       simpa only [beq_iff_eq,Bool.and_eq_true] using hev
private def bg (dirs:List Bool) (i:Fin (dirs.length+1)) :Option (Fin (dirs.length+1) × Bool):=
 if h:i.val=0 then none
 else some (⟨i.val-1,by omega⟩,dirs.getD (i.val-1) true)
lemma fx (dirs:List Bool) (root:Nat)
 (h:ak (aa (bg dirs))) :ak (aa (am (n:=(ar.path dirs root).numVerts)
  (ar.path dirs root).toParList)):=by
 set L:=dirs.length;set k:=min root L;have _h0:k<=L:=Nat.min_le_right root L;let f:Fin (L+1)->Fin (L+1):=fun t=>
  if t.val=0 then ⟨k,by omega⟩
  else if t.val<=k then ⟨k-t.val,by omega⟩
  else ⟨t.val,t.isLt⟩
 let g:Fin (L+1)->Fin (L+1):=fun v=>
  if v.val=k then ⟨0,by omega⟩
  else if v.val < k then ⟨k-v.val,by omega⟩
  else ⟨v.val,v.isLt⟩
 have n6:∀ t:Fin (L+1),(f t).val=if t.val=0 then k else if t.val<=k then k-t.val else t.val:=fun t=>by
  dsimp only[f];split_ifs <;> rfl
 have xd:∀ v:Fin (L+1),(g v).val=if v.val=k then 0 else if v.val < k then k-v.val else v.val:=fun v=>by
  dsimp only[g];split_ifs <;> rfl
 let e:Fin (L+1) ≃ Fin (L+1):=
  { toFun:=f
    invFun:=g
    left_inv:=fun t=>Fin.ext (by rw[xd,n6];split_ifs <;> omega)
    right_inv:=fun v=>Fin.ext (by rw[n6,xd];split_ifs <;> omega) }
 have ro:∀ t:Fin (L+1),am (n:=L+1) (ar.path dirs root).toParList t =if t.val=0 then none
  else if t.val<=k then some (⟨t.val-1,by omega⟩,!(dirs.getD (k-t.val) true))
  else some (⟨if t.val=k+1 then 0 else t.val-1,by split_ifs <;> omega⟩,dirs.getD (t.val-1) true):=by
  intro t;unfold am ar.toParList;change (match (none :: (List.range k).map (fun j=>some (j,!dirs.getD (k-1 - j) true)) ++(List.range (L-k)).map (fun j=>some (if j=0 then 0 else k+j,dirs.getD (k+j) true)))[t.val]? with
   | some (some (p,d))=>if h:p < L+1 then some ((⟨p,h⟩:Fin (L+1)),d) else none
   | _=>none)=_
  by_cases h0:t.val=0
  . simp[h0]
  . rw[if_neg h0]
    by_cases h1:t.val<=k
    . rw[if_pos h1]
      have xa:(none :: (List.range k).map (fun j=>some (j,!dirs.getD (k-1 - j) true)) ++(List.range (L-k)).map (fun j=>some (if j=0 then 0 else k+j,dirs.getD (k+j) true)))[t.val]? =some (some (t.val-1,!dirs.getD (k-1 - (t.val-1)) true)):=by
       rw[List.getElem?_append_left (by simp;omega)]
       have ht:t.val=(t.val-1)+1:=by omega
       conv_lhs=>rw[ht]
       rw[List.getElem?_cons_succ];simp[show t.val-1 < k by omega]
      rw[xa];simp only[show t.val-1 < L+1 by omega,↓reduceDIte]
      congr 2;congr 2;omega
    . rw[if_neg h1]
      have xa:(none :: (List.range k).map (fun j=>some (j,!dirs.getD (k-1 - j) true)) ++(List.range (L-k)).map (fun j=>some (if j=0 then 0 else k+j,dirs.getD (k+j) true)))[t.val]? =some (some (if t.val-(k+1)=0 then 0 else k+(t.val-(k+1)),dirs.getD (k+(t.val-(k+1))) true)):=by
       rw[List.getElem?_append_right (by simp;omega)]
       simp[show t.val-(k+1) < L-k by omega]
      rw[xa];have _dt:(if t.val-(k+1)=0 then 0 else k+(t.val-(k+1))) < L+1:=by split_ifs <;> omega
      simp only[_dt,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff];exact ⟨by split_ifs <;> omega,by congr 1;omega⟩
 have w4:∀ u v:Fin (L+1),(aa (bg dirs)).Adj u v ↔(v.val=u.val+1/\dirs.getD u.val true=true) \/(u.val=v.val+1/\dirs.getD v.val true=false):=by
  intro u v;simp only[aa,bg];by_cases hv:v.val=0 <;> by_cases hu:u.val=0
  . simp[hu,hv]
  . simp only[hu,hv,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,reduceCtorEq,false_or]
    constructor
    . rintro ⟨h1,h2⟩;exact Or.inr ⟨by omega,by simpa [show u.val-1=0 by omega] using h2⟩
    . rintro (⟨h1,_⟩|⟨h1,h2⟩)
      . cases h1
      . exact ⟨by omega,by simpa [show u.val-1=0 by omega] using h2⟩
  . simp only[hu,hv,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,reduceCtorEq,or_false]
    constructor
    . rintro ⟨h1,h2⟩;exact Or.inl ⟨by omega,by simpa [show v.val-1=0 by omega] using h2⟩
    . rintro (⟨h1,h2⟩|⟨h1,_⟩)
      . exact ⟨by omega,by simpa [show v.val-1=0 by omega] using h2⟩
      . cases h1
  . simp only[hu,hv,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff]
    constructor
    . rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      . left;exact ⟨by omega,by simpa [show v.val-1=u.val by omega] using h2⟩
      . right;exact ⟨by omega,by simpa [show u.val-1=v.val by omega] using h2⟩
    . rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      . left;exact ⟨by omega,by simpa [show v.val-1=u.val by omega] using h2⟩
      . right;exact ⟨by omega,by simpa [show u.val-1=v.val by omega] using h2⟩
 have s4:∀ a b:Fin (L+1),(am (n:=L+1) (ar.path dirs root).toParList b=some (a,true)->((f b).val=(f a).val+1/\dirs.getD (f a).val true=true) \/((f a).val=(f b).val+1/\dirs.getD (f b).val true=false)) /\(am (n:=L+1) (ar.path dirs root).toParList a=some (b,false)->((f b).val=(f a).val+1/\dirs.getD (f a).val true=true) \/((f a).val=(f b).val+1/\dirs.getD (f b).val true=false)):=by
  intro a b;constructor
  . intro hb
    rw[ro b] at hb;by_cases hb0:b.val=0
    . simp[hb0] at hb
    . by_cases hbk:b.val<=k
      . simp only[hb0,hbk,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,Bool.not_eq_true'] at hb
        right;rw[n6 a,n6 b];have ha1:a.val=b.val-1:=hb.1.symm;rw[if_neg hb0,if_pos hbk];have hfa:(if a.val=0 then k else if a.val<=k then k-a.val else a.val)=k-a.val:=by split_ifs <;> omega
        rw[hfa];exact ⟨by omega,hb.2⟩
      . simp only[hb0,hbk,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hb
        left;rw[n6 a,n6 b];have ha1:a.val=if b.val=k+1 then 0 else b.val-1:=hb.1.symm;rw[if_neg hb0,if_neg hbk];by_cases hbk1:b.val=k+1
        . rw[if_pos hbk1] at ha1;rw[if_pos ha1];exact ⟨by omega,by convert hb.2 using 2;omega⟩
        . rw[if_neg hbk1] at ha1;rw[if_neg (by omega),if_neg (by omega)];exact ⟨by omega,ha1 ▸ hb.2⟩
  . intro ha
    rw[ro a] at ha;by_cases ha0:a.val=0
    . simp[ha0] at ha
    . by_cases hak:a.val<=k
      . simp only[ha0,hak,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,Bool.not_eq_false'] at ha
        left;rw[n6 a,n6 b];have hb1:b.val=a.val-1:=ha.1.symm;rw[if_neg ha0,if_pos hak];have hfb:(if b.val=0 then k else if b.val<=k then k-b.val else b.val)=k-b.val:=by split_ifs <;> omega
        rw[hfb];exact ⟨by omega,ha.2⟩
      . simp only[ha0,hak,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at ha
        right;rw[n6 a,n6 b];have hb1:b.val=if a.val=k+1 then 0 else a.val-1:=ha.1.symm;rw[if_neg ha0,if_neg hak];by_cases hak1:a.val=k+1
        . rw[if_pos hak1] at hb1;rw[if_pos hb1];exact ⟨by omega,by convert ha.2 using 2;omega⟩
        . rw[if_neg hak1] at hb1;rw[if_neg (by omega),if_neg (by omega)];exact ⟨by omega,hb1 ▸ ha.2⟩
 have v0:∀ a b:Fin (L+1),(((f b).val=(f a).val+1/\dirs.getD (f a).val true=true) \/((f a).val=(f b).val+1/\dirs.getD (f b).val true=false))->(aa (am (n:=L+1) (ar.path dirs root).toParList)).Adj a b:=by
  intro a b hr;simp only[aa,ro];rw[n6 a,n6 b] at hr;rcases hr with ⟨h1,hd⟩|⟨h1,hd⟩
  . by_cases hbk:b.val > k
    . left;simp only[show b.val ≠ 0 by omega,show ¬ b.val<=k by omega,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff]
      refine ⟨by split_ifs at h1 ⊢ <;> omega,?_⟩
      convert hd using 2;split_ifs at h1 ⊢ <;> omega
    . right;simp only[show a.val ≠ 0 by split_ifs at h1 <;> omega,show a.val<=k by split_ifs at h1 <;> omega,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,Bool.not_eq_false']
      refine ⟨by split_ifs at h1 ⊢ <;> omega,?_⟩
      convert hd using 2;split_ifs at h1 ⊢ <;> omega
  . by_cases hak:a.val > k
    . right;simp only[show a.val ≠ 0 by omega,show ¬ a.val<=k by omega,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff]
      refine ⟨by split_ifs at h1 ⊢ <;> omega,?_⟩
      convert hd using 2;split_ifs at h1 ⊢ <;> omega
    . left;simp only[show b.val ≠ 0 by split_ifs at h1 <;> omega,show b.val<=k by split_ifs at h1 <;> omega,↓reduceIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,Bool.not_eq_true']
      refine ⟨by split_ifs at h1 ⊢ <;> omega,?_⟩
      convert hd using 2;split_ifs at h1 ⊢ <;> omega
 refine bf e.symm ?_ h;intro x y;have hx:f (e.symm x)=x:=e.apply_symm_apply x;have hy:f (e.symm y)=y:=e.apply_symm_apply y;have heq:=w4 (f (e.symm x)) (f (e.symm y));have sx:(aa (bg dirs)).Adj x y ↔(aa (bg dirs)).Adj (f (e.symm x)) (f (e.symm y)):=by rw[hx,hy]
 change (aa (bg dirs)).Adj x y ↔(aa (am (n:=L+1) (ar.path dirs root).toParList)).Adj (e.symm x) (e.symm y);rw[sx,heq];exact ⟨fun hr=>v0 _ _ hr,fun n5=>n5.elim (s4 _ _).1 (s4 _ _).2⟩
lemma dv (dirs:List Bool)
 (h:ak (aa (bg dirs))) :ak (aa (bg (dirs.map (!·)))):=by
 let e:Fin (dirs.length+1) ≃ Fin ((dirs.map (!·)).length+1):=finCongr (by simp)
 refine bf e ?_ (e4 h);intro a b;have n1:∀ j:Nat,j < dirs.length->(dirs.map (!·)).getD j true=!(dirs.getD j true):=by intro j hj;simp[List.getD,List.getElem?_eq_getElem hj,List.getElem?_map]
 simp only[dt,aa,bg,e,finCongr_apply,Fin.val_cast];by_cases ha0:a.val=0 <;> by_cases hb0:b.val=0
 . simp[ha0,hb0]
 . simp only[ha0,hb0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,n1 (b.val-1) (by omega),Bool.not_eq_true']
   cases dirs.getD (b.val-1) true <;> simp[ha0]
 . simp only[ha0,hb0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,n1 (a.val-1) (by omega),Bool.not_eq_false']
   cases dirs.getD (a.val-1) true <;> simp[hb0]
 . simp only[ha0,hb0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,n1 (a.val-1) (by omega),n1 (b.val-1) (by omega)]
   cases dirs.getD (a.val-1) true <;> cases dirs.getD (b.val-1) true <;> simp[or_comm]
lemma f3 (dirs:List Bool)
 (h:ak (aa (bg dirs))) :ak (aa (bg (dirs.reverse.map (!·)))):=by
 let e:Fin (dirs.length+1) ≃ Fin ((dirs.reverse.map (!·)).length+1):=
  { toFun:=fun i=>⟨dirs.length-i.val,by simp⟩
    invFun:=fun j=>⟨dirs.length-j.val,by have:=j.isLt;simp at this;omega⟩
    left_inv:=fun i=>Fin.ext (by dsimp only;omega)
    right_inv:=fun j=>Fin.ext (by have:=j.isLt;simp at this;dsimp only;omega) }
 refine bf e ?_ h;intro a b;simp only[aa,bg,e,Equiv.coe_fn_mk];have pe:∀ j:Nat,j < dirs.length->(dirs.reverse.map (!·)).getD j true=!(dirs.getD (dirs.length-1 - j) true):=by
  intro j hj;have hj':j < dirs.reverse.length:=by simpa using hj
  have h1:dirs.length-1 - j < dirs.length:=by omega
  simp only[List.getD,List.getElem?_eq_getElem (by simpa using hj':j < (dirs.reverse.map (!·)).length),List.getElem?_eq_getElem h1,Option.getD_some]
  rw[List.getElem_map,List.getElem_reverse]
 constructor
 . rintro (hb|ha)
   . right
     have hb0:b.val ≠ 0:=by intro h0;simp[h0] at hb
     simp only[hb0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hb;rcases hb with ⟨hab,hdb⟩;have x0:dirs.length-a.val ≠ 0:=by omega
     simp only[x0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff];refine ⟨by omega,?_⟩
     rw[pe (dirs.length-a.val-1) (by omega),show dirs.length-1 - (dirs.length-a.val-1)=b.val-1 by omega,hdb]
     rfl
   . left
     have ha0:a.val ≠ 0:=by intro h0;simp[h0] at ha
     simp only[ha0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at ha;rcases ha with ⟨hab,hda⟩;have xx:dirs.length-b.val ≠ 0:=by omega
     simp only[xx,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff];refine ⟨by omega,?_⟩
     rw[pe (dirs.length-b.val-1) (by omega),show dirs.length-1 - (dirs.length-b.val-1)=a.val-1 by omega,hda]
     rfl
 . rintro (hb|ha)
   . right
     have hb0:dirs.length-b.val ≠ 0:=by intro h0;simp[h0] at hb
     simp only[hb0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hb;rcases hb with ⟨hab,hdb⟩;have x0:a.val ≠ 0:=by omega
     simp only[x0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff];refine ⟨by omega,?_⟩
     rw[pe (dirs.length-b.val-1) (by omega),show dirs.length-1 - (dirs.length-b.val-1)=a.val-1 by omega] at hdb
     cases hd:dirs.getD (a.val-1) true <;> simp_all
   . left
     have ha0:dirs.length-a.val ≠ 0:=by intro h0;simp[h0] at ha
     simp only[ha0,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at ha;rcases ha with ⟨hab,hda⟩;have xx:b.val ≠ 0:=by omega
     simp only[xx,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff];refine ⟨by omega,?_⟩
     rw[pe (dirs.length-a.val-1) (by omega),show dirs.length-1 - (dirs.length-a.val-1)=b.val-1 by omega] at hda
     cases hd:dirs.getD (b.val-1) true <;> simp_all
lemma b2 (k:Nat) :ak (aa (bg (List.replicate k true))):=by
 let e:Fin (k+1) ≃ Fin ((List.replicate k true).length+1):=finCongr (by simp)
 refine bf e ?_ (j4 k);intro a b;have hg:∀ j:Nat,(List.replicate k true).getD j true=true:=fun j=>by
  simp only[List.getD,List.getElem?_replicate];split_ifs <;> rfl
 simp only[aa,dw,bg,e,finCongr_apply,Fin.val_cast,hg];by_cases ha0:a.val=0 <;> by_cases hb0:b.val=0 <;> simp[ha0,hb0,Fin.ext_iff]
lemma d9 (k:Nat) :ak (aa (bg (List.replicate k false))):=by
 have h:=dv (List.replicate k true) (b2 k);rw[show (List.replicate k true).map (!·)=List.replicate k false by simp[List.map_replicate]] at h
 exact h
lemma cb (a b:Nat)
 (h:ak (aa (ai a b))) :ak (aa (bg (List.replicate a true ++ List.replicate b false))):=by
 let e:Fin (a+b+1) ≃ Fin ((List.replicate a true ++ List.replicate b false).length+1):=
  finCongr (by simp)
 refine bf e ?_ h;intro x y;have hg:∀ j:Nat,j < a+b->(List.replicate a true ++ List.replicate b false).getD j true=decide (j < a):=by
  intro j hj;by_cases hja:j < a
  . rw[List.getD,List.getElem?_append_left (by simp;exact hja),List.getElem?_eq_getElem (by simp;exact hja),List.getElem_replicate,Option.getD_some,decide_eq_true hja]
  . rw[List.getD,List.getElem?_append_right (by simp;omega),List.getElem?_eq_getElem (by simp;omega),List.getElem_replicate,Option.getD_some,decide_eq_false hja]
 simp only[aa,ai,bg,e,finCongr_apply,Fin.val_cast];have nn:∀ i:Fin (a+b+1),i.val ≠ 0->(List.replicate a true ++ List.replicate b false).getD (i.val-1) true=decide (i.val<=a):=by intro i hi;rw[hg (i.val-1) (by omega)];by_cases hia:i.val<=a <;> simp[hia] <;> omega
 by_cases hx0:x.val=0 <;> by_cases hy0:y.val=0
 . simp[hx0,hy0]
 . simp only[hx0,hy0,↓reduceDIte,nn y hy0,Option.some.injEq,Prod.mk.injEq]
   by_cases hya:y.val<=a <;> simp[hya,Fin.ext_iff]
 . simp only[hx0,hy0,↓reduceDIte,nn x hx0,Option.some.injEq,Prod.mk.injEq]
   by_cases hxa:x.val<=a <;> simp[hxa,Fin.ext_iff]
 . simp only[hx0,hy0,↓reduceDIte,nn x hx0,nn y hy0,Option.some.injEq,Prod.mk.injEq]
   by_cases hxa:x.val<=a <;> by_cases hya:y.val<=a <;> simp[hxa,hya,Fin.ext_iff]
lemma gv :ak (aa (am (n:=6) ar.p2p11Out.toParList)):=by
 refine bf (Equiv.refl _) ?_ et;intro a b;fin_cases a <;> fin_cases b <;>
  simp[aa,cw,am,ar.toParList]
lemma i7 :ak (aa (am (n:=6) (ar.p2p11 false).toParList)):=by
 let e:Fin 6 ≃ Fin 6:=
  { toFun|0=>2|1=>1|2=>0|3=>3|4=>4|5=>5
    invFun|0=>2|1=>1|2=>0|3=>3|4=>4|5=>5
    left_inv:=fun i=>by fin_cases i <;> rfl
    right_inv:=fun i=>by fin_cases i <;> rfl }
 refine bf e ?_ (e4 et);intro a b;fin_cases a <;> fin_cases b <;>
  simp[dt,aa,cw,am,ar.toParList,e]
lemma jg :ak (aa (am (n:=6) (ar.p2p11 true).toParList)):=by
 let e:Fin 6 ≃ Fin 6:=
  { toFun|0=>1|1=>0|2=>2|3=>3|4=>4|5=>5
    invFun|0=>1|1=>0|2=>2|3=>3|4=>4|5=>5
    left_inv:=fun i=>by fin_cases i <;> rfl
    right_inv:=fun i=>by fin_cases i <;> rfl }
 refine bf e ?_ (e4 et);intro a b;fin_cases a <;> fin_cases b <;>
  simp[dt,aa,cw,am,ar.toParList,e]
private def cf:ar->Bool
 | .path [] _=>true
 | .path [true] _=>true
 | .path [false] _=>true
 | .path [true,true,false,false] _=>true
 | .path [false,false,true,true] _=>true
 | .p2p11Out=>true
 | _=>false
lemma j0 (k:ar) (hb:cf k=true) :ak (aa (am (n:=k.numVerts) k.toParList)):=by
 cases k with
 | p2p11Out=>exact gv
 | p2p11 _=>simp[cf] at hb
 | path dirs root=>
  apply fx
  match dirs with
  | []=>exact b2 0
  | [true]=>exact b2 1
  | [false]=>exact d9 1
  | [true,true,false,false]=>exact cb 2 2 f8
  | [false,false,true,true]=>
   exact dv [true,true,false,false]
    (cb 2 2 f8)
  | _ :: _ :: _ :: _ :: _ :: _=>simp[cf] at hb
  | [_,_]=>simp[cf] at hb
  | [_,_,_]=>simp[cf] at hb
  | [true,false,_,_]=>simp[cf] at hb
  | [false,true,_,_]=>simp[cf] at hb
  | [true,true,true,_]=>simp[cf] at hb
  | [true,true,false,true]=>simp[cf] at hb
  | [false,false,false,_]=>simp[cf] at hb
  | [false,false,true,false]=>simp[cf] at hb
private def mo:da:=
 { n:=6
   par:=[none,some (0,false),some (1,false),some (2,true),some (3,true),some (4,true)]
   q:=4,key:=0
   frees:=[(2,.path [false,false,true,true] 0,[0,1,2,1,0]),(1,.path [true] 0,[3,4]),(1,.path [true] 0,[4,5])]
   pairs:=[(2,.path [true] 0,3,[2,3],[4,5]),(1,.path [] 0,4,[3],[5])] }
private def mn:da:=
 { n:=7
   par:=[none,some (0,false),some (1,false),some (2,true),some (3,true),some (4,true),some (5,true)]
   q:=2,key:=0
   frees:=[(1,.path [false,false,true,true] 0,[0,1,2,1,0])]
   pairs:=[(1,.path [true] 0,3,[2,3],[4,5]),(1,.path [true] 1,5,[4,3],[6,5])] }
private def mm:da:=
 { n:=7
   par:=[none,some (0,false),some (1,false),some (2,false),some (3,true),some (4,true),some (5,true)]
   q:=4,key:=0
   frees:=[(1,.path [true] 0,[2,1]),(1,.path [true] 0,[1,0]),(1,.path [true] 0,[4,5]),(1,.path [true] 0,[5,6])]
   pairs:=[(2,.path [true] 0,2,[3,2],[1,0]),(1,.path [] 0,1,[2],[0]),(2,.path [true] 0,4,[3,4],[5,6]),(1,.path [] 0,5,[4],[6])] }
private def ml:da:=
 { n:=10
   par:=[none,some (0,false),some (1,false),some (2,false),some (3,true),some (4,true),some (5,true),some (6,true),some (7,true),some (8,true)]
   q:=4,key:=0
   frees:=[(1,.path [true] 0,[2,1]),(1,.path [true] 0,[1,0]),(2,.path [false,false,true,true] 0,[9,8,7,8,9])]
   pairs:=[(2,.path [true] 0,2,[3,2],[1,0]),(1,.path [] 0,1,[2],[0]),(2,.path [true] 0,4,[3,4],[5,6]),(2,.path [true] 1,6,[5,4],[7,6])] }
private def mj:da:=
 { n:=9
   par:=[none,some (0,false),some (1,false),some (2,false),some (3,false),some (4,true),some (5,true),some (6,true),some (7,true)]
   q:=2,key:=0
   frees:=[]
   pairs:=[(1,.path [true] 0,3,[4,3],[2,1]),(1,.path [true] 1,1,[2,3],[0,1]),(1,.path [true] 0,5,[4,5],[6,7]),(1,.path [true] 1,7,[6,5],[8,7])] }
private def mi:da:=
 { n:=11
   par:=[none,some (0,false),some (1,false),some (2,false),some (3,false),some (4,false),some (5,true),some (6,true),some (7,true),some (8,true),some (9,true)]
   q:=8,key:=0
   frees:=[]
   pairs:=[(2,.path [true] 0,4,[5,4],[3,2]),(2,.path [false] 0,2,[3,4],[1,2]),(1,.path [] 0,1,[2],[0]),(1,.path [] 0,2,[3],[1]),(1,.p2p11Out,4,[5,4,3,5,4,4],[3,2,1,1,0,0]),(1,.p2p11Out,3,[4,3,2,1,0,0],[2,1,0,1,0,0]),(2,.path [true] 0,6,[5,6],[7,8]),(2,.path [false] 0,8,[7,6],[9,8]),(1,.path [] 0,9,[8],[10]),(1,.path [] 0,8,[7],[9]),(1,.p2p11Out,6,[5,6,7,5,6,6],[7,8,9,9,10,10]),(1,.p2p11Out,7,[6,7,8,9,10,10],[8,9,10,9,10,10])] }
private def mh:da:=
 { n:=13
   par:=[none,some (0,false),some (1,false),some (2,false),some (3,false),some (4,false),some (5,false),some (6,true),some (7,true),some (8,true),some (9,true),some (10,true),some (11,true)]
   q:=2,key:=0
   frees:=[(1,.path [false,false,true,true] 0,[0,1,2,1,0]),(1,.path [false,false,true,true] 0,[12,11,10,11,12])]
   pairs:=[(1,.path [true] 0,5,[6,5],[4,3]),(1,.path [true] 1,3,[4,5],[2,3]),(1,.path [true] 0,7,[6,7],[8,9]),(1,.path [true] 1,9,[8,7],[10,9])] }
private def mg:da:=
 { n:=19
   par:=[none,some (0,false),some (1,false),some (2,false),some (3,false),some (4,false),some (5,false),some (6,false),some (7,false),some (8,false),some (9,true),some (10,true),some (11,true),some (12,true),some (13,true),some (14,true),some (15,true),some (16,true),some (17,true)]
   q:=8,key:=0
   frees:=[]
   pairs:=[(4,.path [true] 0,8,[9,8],[7,6]),(4,.path [true] 1,6,[7,8],[5,6]),(2,.path [true] 0,4,[5,4],[3,2]),(2,.path [false] 0,2,[3,4],[1,2]),(1,.path [] 0,1,[2],[0]),(1,.path [] 0,2,[3],[1]),(1,.p2p11Out,4,[5,4,3,5,4,4],[3,2,1,1,0,0]),(1,.p2p11Out,3,[4,3,2,1,0,0],[2,1,0,1,0,0]),(4,.path [true] 0,10,[9,10],[11,12]),(4,.path [true] 1,12,[11,10],[13,12]),(2,.path [true] 0,14,[13,14],[15,16]),(2,.path [false] 0,16,[15,14],[17,16]),(1,.path [] 0,17,[16],[18]),(1,.path [] 0,16,[15],[17]),(1,.p2p11Out,14,[13,14,15,13,14,14],[15,16,17,17,18,18]),(1,.p2p11Out,15,[14,15,16,17,18,18],[16,17,18,17,18,18])] }
lemma ck (a b:Nat) (c:da)
 (hchk:fu c=true)
 (hn:c.n=a+b+1)
 (hf:c.frees.all (fun x=>cf x.2.1)=true)
 (hp:c.pairs.all (fun x=>cf x.2.1)=true)
 (hpar:c.par=none :: (List.range (a+b)).map (fun j=>some (j,decide (a<=j)))) :ak (aa (ai a b)):=by
 have rh:=gj c hchk (fun k=>cf k=true)
  (by intro x hx;exact (List.all_eq_true.mp hf) x hx)
  (by intro x hx;exact (List.all_eq_true.mp hp) x hx)
  (fun k hk _=>j0 k hk)
 have th:=e4 rh;let e:Fin c.n ≃ Fin (a+b+1):=finCongr hn;refine bf e ?_ th;intro x y;simp only[dt,aa,am,ai,hpar,e,finCongr_apply,Fin.val_cast];have n1:∀ i:Nat,i < a+b+1->(none :: (List.range (a+b)).map (fun j=>some (j,decide (a<=j))))[i]? =if i=0 then some none else some (some (i-1,decide (a<=i-1))):=by
  intro i hi;cases i with
  | zero=>simp
  | succ r=>
   rw[List.getElem?_cons_succ];simp[show r < a+b by omega]
 rw[n1 x.val (hn ▸ x.isLt),n1 y.val (hn ▸ y.isLt)];by_cases hx0:x.val=0 <;> by_cases hy0:y.val=0
 . simp[hx0,hy0]
 . simp only[hx0,hy0,↓reduceIte,↓reduceDIte,show y.val-1 < c.n by omega,Option.some.injEq,Prod.mk.injEq]
   by_cases hya:y.val<=a <;> simp[hya,show a<=y.val-1↔¬ y.val<=a by omega,Fin.ext_iff]
 . simp only[hx0,hy0,↓reduceIte,↓reduceDIte,show x.val-1 < c.n by omega,Option.some.injEq,Prod.mk.injEq]
   by_cases hxa:x.val<=a <;> simp[hxa,show a<=x.val-1↔¬ x.val<=a by omega,Fin.ext_iff]
 . simp only[hx0,hy0,↓reduceIte,↓reduceDIte,show x.val-1 < c.n by omega,show y.val-1 < c.n by omega,Option.some.injEq,Prod.mk.injEq]
   by_cases hxa:x.val<=a <;> by_cases hya:y.val<=a <;>
    simp[hxa,hya,show a<=x.val-1↔¬ x.val<=a by omega,show a<=y.val-1↔¬ y.val<=a by omega,Fin.ext_iff,or_comm]
theorem ln:ak (aa (ai 2 3)):=
 ck 2 3 mo (by decide) rfl (by decide) (by decide) (by decide)
theorem lm:ak (aa (ai 2 4)):=
 ck 2 4 mn (by decide) rfl (by decide) (by decide) (by decide)
theorem jv:ak (aa (ai 3 3)):=
 ck 3 3 mm (by decide) rfl (by decide) (by decide) (by decide)
theorem ll:ak (aa (ai 3 6)):=
 ck 3 6 ml (by decide) rfl (by decide) (by decide) (by decide)
theorem ju:ak (aa (ai 4 4)):=
 ck 4 4 mj (by decide) rfl (by decide) (by decide) (by decide)
theorem lk:ak (aa (ai 5 5)):=
 ck 5 5 mi (by decide) rfl (by decide) (by decide) (by decide)
theorem jt:ak (aa (ai 6 6)):=
 ck 6 6 mh (by decide) rfl (by decide) (by decide) (by decide)
theorem lj:ak (aa (ai 9 9)):=
 ck 9 9 mg (by decide) rfl (by decide) (by decide) (by decide)
theorem lu:ak (aa (ai 1 5)):=
 dm 5 (by omega) f8
theorem lr:ak (aa (ai 1 6)):=
 dm 6 (by omega) jv
theorem lq:ak (aa (ai 1 7)):=
 dm 7 (by omega) ju
theorem lp:ak (aa (ai 1 9)):=
 dm 9 (by omega) jt
private def ic (a b:Nat):Bool:=
 let (x,y):=if a<=b then (a,b) else (b,a)
 (x,y) ∈ [(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(2,2),(2,3),(2,4),(3,3),(3,6),(4,4),(5,5),(6,6),(9,9)]
theorem ig (a b:Nat) (h:ic a b=true) :ak (aa (ai a b)):=by
 have hle:∀ x y:Nat,(x,y) ∈ [(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(2,2),(2,3),(2,4),(3,3),(3,6),(4,4),(5,5),(6,6),(9,9)]->ak (aa (ai x y)):=by
  intro x y nc;simp only[List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at nc;rcases nc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  . exact jw
  . exact lw
  . exact lv
  . exact lu
  . exact lr
  . exact lq
  . exact lp
  . exact f8
  . exact ln
  . exact lm
  . exact jv
  . exact ll
  . exact ju
  . exact lk
  . exact jt
  . exact lj
 unfold ic at h;split_ifs at h with hab
 . exact hle a b (by simpa using h)
 . have hba:=hle b a (by simpa using h)
   have h1:=cb b a hba;have h2:=f3 (List.replicate b true ++ List.replicate a false) h1;have _eu:((List.replicate b true ++ List.replicate a false).reverse.map (!·)) =List.replicate a true ++ List.replicate b false:=by simp[List.reverse_append,List.map_append,List.map_replicate]
   rw[_eu] at h2;let e:Fin ((List.replicate a true ++ List.replicate b false).length+1) ≃ Fin (a+b+1):=
    finCongr (by simp)
   refine bf e ?_ h2;intro x y;have hg:∀ j:Nat,j < a+b->(List.replicate a true ++ List.replicate b false).getD j true=decide (j < a):=by
    intro j hj;by_cases hja:j < a
    . rw[List.getD,List.getElem?_append_left (by simp;exact hja),List.getElem?_eq_getElem (by simp;exact hja),List.getElem_replicate,Option.getD_some,decide_eq_true hja]
    . rw[List.getD,List.getElem?_append_right (by simp;omega),List.getElem?_eq_getElem (by simp;omega),List.getElem_replicate,Option.getD_some,decide_eq_false hja]
   have _gv:x.val < a+b+1:=by have:=x.isLt;simp at this;omega
   have _gu:y.val < a+b+1:=by have:=y.isLt;simp at this;omega
   have nn:∀ i:Fin ((List.replicate a true ++ List.replicate b false).length+1),i.val ≠ 0->(List.replicate a true ++ List.replicate b false).getD (i.val-1) true=decide (i.val<=a):=by
    intro i hi;have:=i.isLt;simp at this;rw[hg (i.val-1) (by omega)]
    by_cases hia:i.val<=a <;> simp[hia] <;> omega
   simp only[aa,ai,bg,e,finCongr_apply,Fin.val_cast];by_cases hx0:x.val=0 <;> by_cases hy0:y.val=0
   . simp[hx0,hy0]
   . simp only[hx0,hy0,↓reduceDIte,nn y hy0]
     by_cases hya:y.val<=a <;> simp[hya,Fin.ext_iff]
   . simp only[hx0,hy0,↓reduceDIte,nn x hx0]
     by_cases hxa:x.val<=a <;> simp[hxa,Fin.ext_iff]
   . simp only[hx0,hy0,↓reduceDIte,nn x hx0,nn y hy0]
     by_cases hxa:x.val<=a <;> by_cases hya:y.val<=a <;> simp[hxa,hya,Fin.ext_iff]
private def fk:ar->Bool
 | .p2p11 _=>true
 | .p2p11Out=>true
 | .path dirs root=>
  root<=dirs.length &&
  let fl:=iz dirs
  if fl == 0 then true
  else if fl == 1 then
   let b0:=dirs.headD true;let a:=(dirs.takeWhile (· == b0)).length;let b:=dirs.length-a
   dirs == List.replicate a b0 ++ List.replicate b (!b0) && ic a b
  else false
theorem jf (k:ar) (h:fk k=true) :ak (aa (am (n:=k.numVerts) k.toParList)):=by
 cases k with
 | p2p11 b=>cases b <;> [exact i7;exact jg]
 | p2p11Out=>exact gv
 | path dirs root=>
  simp only[fk,Bool.and_eq_true,decide_eq_true_eq] at h;apply fx;have hfl:=h.2;by_cases h0:iz dirs=0
  . simp only[h0,beq_self_eq_true,↓reduceIte] at hfl
    cases dirs with
    | nil=>exact b2 0
    | cons d rest=>
     have od:∀ x ∈ d :: rest,x=d:=by
      have:∀ (p:Bool) (l:List Bool),f9 p l=0->∀ x ∈ l,x=p:=by
       intro p l;induction l generalizing p with
       | nil=>simp
       | cons a r ih=>
        intro hz x hx;simp only[f9] at hz;have had:a=p:=by by_contra hne;simp[hne] at hz
        subst had;simp only[↓reduceIte,zero_add] at hz;rcases List.mem_cons.mp hx with rfl|hx'
        . rfl
        . exact ih a hz x hx'
      intro x hx;rcases List.mem_cons.mp hx with rfl|hx'
      . rfl
      . exact this d rest h0 x hx'
     have _gg:d :: rest=List.replicate (d :: rest).length d:=
      List.eq_replicate_iff.mpr ⟨rfl,od⟩
     rw[_gg];cases d
     . exact d9 _
     . exact b2 _
  . have h1:iz dirs=1:=by
     split_ifs at hfl with h0' h1'
     . exact (h0 (beq_iff_eq.mp h0')).elim
     . exact beq_iff_eq.mp h1'
    simp only[beq_iff_eq,h1,one_ne_zero,↓reduceIte,Bool.and_eq_true] at hfl;set a:=(dirs.takeWhile (· == dirs.headD true)).length;set b:=dirs.length-a;have _hb:dirs=List.replicate a (dirs.headD true) ++ List.replicate b (!dirs.headD true):=hfl.1;have ua:=cb a b (ig a b hfl.2);rw[_hb];cases hb0:dirs.headD true
    . rw[show List.replicate a false ++ List.replicate b (!false) =(List.replicate a true ++ List.replicate b false).map (!·) by
       simp[List.map_append,List.map_replicate]]
      exact dv _ ua
    . exact ua
private def rdB (v w:Nat):Nat × Nat:=
 (v &&& ((1 <<< w)-1),v >>> w)
private def mq:Nat->Nat->List (Option (Nat × Bool)) × Nat
 | 0,v=>([],v)
 | k+1,v=>
  let (e,v1):=rdB v 5;let (r,v2):=mq k v1;let ent:=if e == 0 then none else some ((e-1)/2,(e-1) % 2 == 0)
  (ent :: r,v2)
private def l1:Nat->Nat->List Nat × Nat
 | 0,v=>([],v)
 | k+1,v=>
  let (x,v1):=rdB v 4;let (r,v2):=l1 k v1
  (x :: r,v2)
private def me (L mask:Nat):List Bool:=
 (List.range L).map fun j=>((mask >>> j) &&& 1) == 1
private def mc:Nat->Nat->List (Nat × ar × List Nat) × Nat
 | 0,v=>([],v)
 | k+1,v=>
  let (w,v1):=rdB v 7;let (L,v2):=rdB v1 5;let (mask,v3):=rdB v2 L;let (seq,v4):=l1 (L+1) v3;let (r,v5):=mc k v4
  ((w,.path (me L mask) 0,seq) :: r,v5)
private def mb:Nat->Nat->List (Nat × ar × Nat × List Nat × List Nat) × Nat
 | 0,v=>([],v)
 | k+1,v=>
  let (tag,v1):=rdB v 2;let (w,v2):=rdB v1 7;let (z,v3):=rdB v2 4;let (kind,len,v4):=
   if tag == 0 then
    let (L,va):=rdB v3 5;let (rk,vb):=rdB va 3;let (mask,vc):=rdB vb L
    (ar.path (me L mask) rk,L+1,vc)
   else if tag == 1 then (ar.p2p11 false,6,v3)
   else if tag == 2 then (ar.p2p11 true,6,v3)
   else (ar.p2p11Out,6,v3)
  let (fm,v5):=l1 len v4;let (fp,v6):=l1 len v5;let (r,v7):=mb k v6
  ((w,kind,z,fm,fp) :: r,v7)
private def l9 (v:Nat):da:=
 let (n,v1):=rdB v 4;let (q,v2):=rdB v1 8;let (key,v3):=rdB v2 (2*n);let (par,v4):=mq n v3;let (nf,v5):=rdB v4 3;let (frees,v6):=mc nf v5;let (np,v7):=rdB v6 4;let (pairs,_):=mb np v7
 { n:=n,par:=par,q:=q,key:=key,frees:=frees,pairs:=pairs }
private def l7:List Nat:=[0x2a6932f2aea0a9973459975797029a2a2bcbc635022a1a4babb63502091cba8048205439750090288246f2ead0d020460321214100008a26191a3084042110a0d6254828c20de3c020a,0x9638410080092c6f082000cc084a404b84025ca3a0a408440d9ce002a,0x4a93084808c52ae62008c8092a210120200d4239a08022081189cc020085730259504c06a122b0806a10522b8301715a50628c41083673c005b,0xa74810a0129d06028040263008010058c02004495259c2012f5a92828c41083679c002b,0xa85173040c6004a85173020c600429626932013172ce618822083671e002b,0xa70090254bac05c10b000c0446005022a43005408690c015021191a008091a21810c40080840002049a9840cbc2061810221081937b96c51ca308378f8004b,0xd2052160428d4239b10022082145cc02008348a843201316a50520c4108371ce004b,0xe100026049516a72000620434000024a8d3900400441061cc32082208366ce002b,0x10800c08864280a0426c02810f4012049775baa9246e040123ba97006a0c5301909051e1a104c9082ba0412bcbae100cb520d6250528c20de3f0008c,0x2ade643408a97580b82160018088c00a04548600a810d21802a04232340101234430218801010800040930c08110840aacdee5b14728c20df0f8004c,0xe801c112a4c212024a904048097083014025c2208604204695271030860086b848bc201a704128c169418a310420d9e3c004c,0x1a9c802c0467002025ca8c1820630025ca8c181063002209b5673146208820d9b1e002c,0x14c6e213025300c04c0972a54c63c0c008e708011023d31c00a0431022dca900a427f200dca9012cdf8200a9b56a41ca418440d9cf8004c,0x2d31485431172921804081b884c10ac0040ca510809062e1244282089004045c20c0502803708e6a4008820c014730008410c4e60101235293881843004608ad49418a310420d9cec014c,0x38001022e5451ca0c3d10410a306010041dca4de100d3135610129b5282948310420d9cdc004c,0x22c5243004a62710901254c20220495841a6302c44002208b5693146308820d9b9c002c,0x2549042404952080901041cc02204170030225c2459900d31b56100a9356a41ca620440d9f38002c,0x14e902140253a0c0500804c60100200b1804008972a4b37c18099bd6a4a0a310420d9e78002c,0x59b800a8106e151cc1a18810500000804e601002253135610099356c4146210420d9c76002c,0x9b2690c8102589610421801014004090826211022539bd190099c1a94148320440d9c7c002c,0xb5009041053804808c32b068008c410c306010041025390040045a727a3201b984129c1683106110820d9c6e004c,0x2e58a02a08014810a012e55883022045cab153980f1200204e100220804001023539bd6101420a41900a9bd6a394a418440dc79c006c,0x98c00240485141088121482022041300002253a3d1900dcb4de100a9c1ab5146410420de1ce002c,0x9a6dcc09801240804d2e60400d8088a0020851a847341004410428d4239b10022082145cc020186a848ac2049b962079415cb4de100dcb10134df820149c5a94148310420dc73c00cc,
 0x3dc2005c08f00080495241090125482024044ca6310136ac07d404d9ee5a92829881103673f0002d,0x2e16442a04b85280a810098c020040163008011329d051eb3c1004d62f62d2828c41083679f0002d,0x9ca600c81268018087400c0485246310006404b7431000880840392c211811add1ecc80614960c8054e0e6b1483148110367e70003d,0x520038129d06028040263008010058c020044b85258be0c0725e7308054e2f7ad2828c4108367cf0002d,0x245b1268500c8b48956264681c73173ca7ca32470439e5005c20c49086204cf0840c460020a4a88484879170c492a4620f4520245c24a9030320839b98e56539a218422e118a5480c5e4a00437310aca73804104312101880998208200c00409d94f58640d2a4cc6115a306250629481103671f8020d,0x170a5015025c2a0860440450002020e53a1cb10032081329d065880c21000826000046b858bc20196269c201ca747ace0c05d62f6ad2528c4108378df0004d,0x298020121e1db2b2a0d11c088a8ad95950688e04640050210000810c40080846468020246886047b979bc20210840b2c205da727c1cb49ca308378fe0004d,0x4a920848092a410120208398044082e006044b848b3201ca636ace0c05564d5a9072988110371f38002d,0x25895cc43019012e1504002202651b9020f233021a0008112e162cc80729eb30806589a70805d64f6b0e5290611037879c003d,0xb95526108808c572ae6a4008840462b95734100442025caa086044040148ca730184012c010072a11ce10400ca2046273008041ee566f080ab2a1041f301ca8acc201ca848ace0c0656715a50628c4108371cf8008d,0x1950901702653c20e048040263008010058c020044b95259be0c04d66f5a52828c4108371e78002d,0x332f2eb32ea1a027997750cc90c8c13b800a0865005842ada003420a86480b0800054d265e55d41532e68b32eaf2e05345457978c6a04543497576c6a04123975009040a872ea012051048de5d5a1a0408c064242820001147884220deb183589520a30837e1f0020d,0xb6009045cb140581172ca218110232a1603004ca8851c09409950b2c41c0c410480001014000084654566100e5428ac5678200b981b99025cc20a56716ad05188410836787c008d,0x45234860210c85014084e005821ec024092eeb977248dc080247972e00d418a6032120a3e582095e5d70805629183589414a30837c3f0008d,0x56244868099509018040134db981300248232a1210543188111400408a39508e7082006510228e54239cb100194408a3508e6820088204ca849620e062045173008062b2a2b30809cc09a6e409c0cdcb103ca06e58809a6fc100a56716a50520c410837873c00cd,0xd4e5216023380101100ae0c02002200dc18040044c95159ce0c04ce4d5a0c51884108366e3c002d,0x531bdc20803302531dc20042042c952010259cf81404ce4e5a8e829061103678f8002d,0xa526b73000640491004024a084044094a56e60100113212330804c60c4a50530c41083678ec002d,0x3254602804a627b830006404c94510c084094c570601001104e4e4a0a618c41083678dc002d,0x1ee0c02e047800302561348680814c4b28210c0080a002049413108811855ed4a0e520c8110366c7c002d,
 0x6b7290b01272964320867002025b084048113400a08c95180a8229500022081400004394180402136c4d784028070c6094dac5a0c51884108366c76006d,0x51ca00a81145b294021022049dbc10230042030dbc10230042652d61900c9c2095a0c394c32082208366c6e004d,0xd6e72160433801822d806026081025a841020045022d014854094400a0ca52080901043254a12d8c40ca0087384008841ed8e0050218812b25673080e96720c0c20205cdab5a90729061103673d8009d,0x6531405420f7072170a5b9c084c08f000614b7018098632949adcc4381083194ac41811043294409882507e8a00c83940088b0425002204aca525ace0c0e50524c81155eb520e529061103673b8017d,0x7b8490b82244014216e90214023c002022dd060280c2ca6362008641095208088222dd0d44021884210c002208230000456535661024a8ace100cac211d5ed5a92518c410836737800cd,0xc94a10a011c00080992a28e5061e8820451830080112d89af0804cdaa4a0a520c4108366e6c002d,0x16c4e2120464a418604208a5c941b68302c328020c56944c804cdab49cc518c220836739c004d,0x20400c094c4a212020531241884300202000811325670c806dcdef080551ed61ce53106110366f38002d,0x22e5243004890040228a39800420451730080113298809ab3c1004d62d5250520c4108366e78002d,0x9ca590c81268014096e4101202530aa4183431045b91020840046183008021b256730806dc9ef08054dec5a0a41884108366d9c004d,0x929402404600020252b141808230020c0018113252730806dcdef08054dec4a0e531481103671ec002d,0x7b8490b8129842024042c95352008640478004025ba0c0500908600110209800011f256730806989ab08054ded5a92528c4108367738003d,0x1895cc0022024880201250420220462730080113296b30806e122f0805562b4a50628c41083679b8002d,0x298420260452c900a81204010096f08a46008c409082604210011698dab080725670c806dd1ecc805d20d6254730c2208367c78003d,0x653140580970b2215025c28c05409370a8c4010c40828000080273008011b29ab30805cc0dcc805562d62d051884108367678003d,0x92a20140c01013e56531a2102189f298022043800102329b298ae0ee0c476600c653395c1a0812003114004180a0023094131088326e0e2cc80dc809f080e50527080dda4e4a0a620c81103671dc015d,0xb84180a0109eb0434042a007025c220b0842049530808821a545cc08218021ae122f080729eb0c8055a305a4c418c22083671bc004d,0x1934c2b076e41f6510441820840114c36e4010020d67254c804ce0e59cc418822083671ce004d,0x62ca00b0122c52430048100402313e5300440495308088212545cc0a218021b29ab0c806e122f08055a2e5a4a618c220836e1ce004d,0x5c2398604204b8417302e060042ca626ac1cc065456708055a2e5a4e618c2208378e78002d,
 0x17082b92c40008204b841c9620060042a73037ae0c04d24f728e61902208371e3c002d,0x9d0002404615830008408480000461830080112e566f080729eb30805566f5a0a4188410836786e002d,0xa600820445978ddbd9b9056edbc4eedcded815e2626f6e31c81261e36e6db1c81159f6e4028104c3edc8050148567bdb9687010674590b0a19001450400022031002101191a008091a2188372a2b3084042110b15a46506ad2728c20de3fc0020e,0x5e806022b002c1175753b9b96689408345579109c08024752ea00d01086ea0140222a1bcbac0340209091cbcba9a220108c0642408200010454323461026e020842104f58b520d6254828c20df0fe0008e,0xab7990d022a5d602e08580060223002811521802a04348600a8108c8d004048d10c08620040420001024ee5e6e10143020442102f37acdee5b14728c20df83f0004e,0xf7092170a64a9405428f000814b75280a022dd0a02808b7845210e4640c8410909052dd8c40910b698c43fd390100c0041992a40c6284027b4dfd1cc080c627b4dd0cc08c7b521602664ace6102ed3189b5687a01ed3569901e4a9009b56d318812ce7fc012032d37b96a4a0a520440d9e3f0012e,0x2325243008625a10a873218a02808c9486a52e8687494a50091f27212989421907180008619128c421c8c860c040639100619cc40836dcc7f0a00c620731013db7fa29831cf6e42e0ccdb731020137bd03f60cdb7310137bd07d4276dcc4def43d0276def4c81b2213771183149414c520440d9b1f8051e,0x642c88541990a5015065308404811390a682010c8103b6e874c400c8208db741a62030840043531356100edba3def0604af17b58b494a310420d9cdf0008e,0x464ac8602190b221502448028325722994c11a8125722984c11a833204e02a14d0247b731024fc2b820c76dd08299d0804c0538820c50829804c1104112b4c013165531ac64026077b6e84026d4ffa816dbdee1016dba10123defc0a05b6e8402048f7bf80c096f17b98b4a0e520440d9cfe0018e,0x423e085c090e0080402c700a012b6d80340495841090231d0ad8c4018010069a026043b0060444a90098812cfc0a03b4d5b8402ab073569520a620440d9cfb0004e,0x948c10c02260010112400808db6380b013210c43422042000102069481f6d8c190411b6cc6e2118105c00c113b6d7b84034a4b58404af26ad2a41ca520440d9cf70006e,0x4ac60860e93000a7402c800aa20298b256021a900f6dd1cc42199e29a54425305a6242010860200a624201086040a62201c08090680027804001245d312c647c62190b18640bb6f7b843c820286431b6e626f7be083d6f27b56c394c418440d9cef0096e,0x4e52c864093400a04625730008808c4e60100226dc2080a45efc0a026f38b169418a310420d9b9f0002e,0xc84910a013214a0280450002022100c040086d6e0130218db804c08db4d5b84026b18354941ca520440d9be70002e,0x1500281180008094ac5080208c008270801102264ace6100edb9bdef0602af37b16a394c418440d9bcf0002e,0x24801411912a824188c811b6e9017026dbba0e0480430db741a6952030218010b4c6d4640590b198405b6f7b8402ef17b96b4a0a310420d9f1f0006e,
 0x192d42160464b1405811592c8a2010c811b70b018026dc428e04a04240000800b9804010fb717b8403b70a2b17be0802e606e6404ef38b9ab4146210420d9d87c006e,0x64b508580992c70160209ba00440820e80110226dc29012c5efc0a026f38b9ab51ca418440d9e7e0002e,0xc85910a813214a02a04b4007025ba0c0500804c60100200b1804008db4f5b84026b17bd8b4a0a310420d9e7b0002e,0x36e1202e04c95a10a813254a02a04db7841c0900804c60100200b1804008c2f37b1694a0a310420d9e770002e,0x6dc240601804d4e60400d808d40521604510030400a99cc401190236e1210543188111400419b70a294c4e61f451026dc28a420b987d14411b7094c41c0c40804e60100428b98040319b717b840792d39840eaf38b5a94148310420d9e6f000ee,0x49002822548202408dada630301c444026d6d332320e222010c400010b90b1984056e8f78404ab17b56b4a4a308440d9de70004e,0x1394d219046dbc28e048089a0060464b14058114c60012044290404409b6e90a21c0c41046000088512031080093b6e828f7be08026f37b9ab4946310420d9dcf0006e,0x8c9500c012dd1842804b74280a01008c6420040185809810e401408db4d5a64026d17b98b4a90520440d9fce0002e,0x36f6de1614b111081394c019186dbedba429429070cc40cdb747420e06420400020a6dba21429000f894020620634c74c6486183101a636206618db742042018520130136fc34982268018607400c28b8520131f8c2325a730839d2110ef37b9ab4a0a520440d9f9e0034e,0xa40070253a0c0500804c60100200b18040089b70a4b17be080392f398402af38bdeb4a0a310420d9f3e0002e,0x35c0280918912ac4c8d0887600e2c460021e4a88484889919088484188840831031b73b73243041881018dbd6d5b8e4c60836201bada7164304180d9b8446083201bda7086624bb7a7b3201da7adc20ab737b3202952663092b183d89418a520440d9c7d8026e,0x9625109012588202404da7b10b81369d202e0414300088104c00008d90b1864026b283dac494c310420d9ee70002e,0xadb890d0418b255cd0401108315601010da8480c042e00642808b8014627307441043139804020eb392a64066b394569418a310420d9f37000ce,0x14b2002a04520c850088096800e08b74180a02080658c020042e42c61900ed3d6e1014b181b48e602eb27bdcc4a0c310820d9f8f0004e,0x5a8040106e151cc02188105000008e60421002264b134e0e603b515b8402ab48c5cb3986208820d9e1ec002e,0x3539005808b801204670020239064a804404384109a6250642026dc24060082860011020980001236e2f7080724102af48b589314c310820d9c6f8003e,
 0x1200a4280414207a630862041700302531a884c08992b386403b717b8402af48b58941d0520440d9c7f0002e,0x1252804808c000404a56283010460041800302264a4e6100edb9bdef0602af37b128394c520440d9c7b8002e,0x4e2cd3393235ae6edc5c4189e3242d36e0e0301857002745308484ad19392aa4a41888474dbdb883831c443043d3120989430223d31208094300c6dc6dc1c18c18a70cc208bdb833831470411a5edc1b900a3820a00d000530080032cedb8bdc213a6276340af38b967314a418440d9c7780e8e,0x730c95008808e60392a400c00854c4d58403b7082917be0802af48b589414c310820de39f0002e,0xa7361098129cc60260402410080101000408992d386403b70a4b17be0802af48bdcb3a0a418440dce1f8002e,0x1384b219021853004809020080430841a695204400226dba3def06026f37b969498a310820dc7738002e,0x1828eda402340453930848114e21012042a0008208c00010b92d386405b717a6402b1493dca2986410420dbc1ce004e,0x2080100908e8402180c8086b4c0130218d3004c089b6f7a640392b398402b1383969520e520440dc7e70002e,0x50002022900c040086d4e0130218d3804c08992d398403b7084917be0802af38c1a941ca520440de1f38002e,0x1600a42a04a74610a01069d0d4802188104c00008992d386403b717b8402af48bdcb4a8a310420de3be0002e,0x408018129894424040a6248310860040400102264ace1900edb9bdef0602af47b587394c418440db879c002e,0x53128848094c410120209c2004408210801102264ace1900edb9bdef0602af47b58a394c418440de3cf0002e,0x3254842a08c90210a821580083034e604204d0c8408db8db84a73a730e198421b709b70834e614e605e11000412000063e4ace61026dc20a78a0906104ef38bd69398a308820dc78f800ce,0x33801091cb29a0d880110810e594d06a200884202ca6451008640cdb9580c880576e5025441114183b72a92a200c8214ca6262040c6008db951951040840060a000051ca0c02058bca6acc20ddb9bdc20b401043203403863132f59b5683146210420d9b87c029e,0x32998dc4230439e53421008221823298807023040812cdec20812c800d6041025841000640410db95284ca6310218010e7080110c3e535661016dcacdef0603b72a4b37be0806ef59b56a41ca418440dc73f000ce,0x312b9800440491004024a08404408c4e6010022652d66100edc245ef0602af58ad29418a310420dc73b8002e,0x194e4ca3061e8840850001043941804010794d598403b7282937be0804af59b5283146310420dc7378004e,0x3165005809b712a381201189f298022024a9840440892a2e60510c010b94d586403b70917bc180edc2081fc602ef68b9692986308820db873c004e,0x1b712a5812023284e02c0440002040ca903e53183208232984dc423022a45edc20e6026f58b56941ca520440dc7cf0004e,0x32a1202e04ca7841c0900804c60100200b18040089b72a4b37be08026f59bd694a0a310420dc79f0002e,
 0x30a6009812709643204c95280a81325548302202408020236de1210483890410612a54c20608800413000024531b5190164ace6100edba3def0604ef37b9694a0a310420dc7c78006e,0x36e5603004db8951c09408e60994c400c008e60394c400c00882f68b96b4186110820d9e1dc002e,0xa6371098a298420262852c900a8714b6e10432698c0940539022f52243608db8480c02076e10a98c0190421b7094c61c0c418e6a40100e6dc20d318104200136e106104082100117082820418c011992b386413b717b8405b7082917be0807b708202917bf0280b9812ce3e6076f48b58941cc308820d9f0f801ee,0x8054e60100110069cc02002164b134e70603b70a2b17be0802af38c1ab4146210420dc787c002e,0x156d121a205432405880002a6932f2aea0a9973459975797029a2a2bcbc635022a1a4babb63502091cba8048205439750090288246f2ead0d020460321214100008a2f72f37084042110b37ac60d6254828c20df87e0020e,0x1214642804a7108098109a704320862c900b020a4018108a00204db84a730e0621ca73302108011b708a34e60c5f2500828b10040115b7082a3f181edc5ee100d39bd6100e4b4e1902288134e3e6056f48bdc93988308820de1e3c010e,0x6539c05c0994ee638118136e58b29cc7c100106a0020805001082e53d66100edcb10134defc0a05082906406ef59bdaa3948418440d9e1f8006e,0x36e56032082ca74720086408560010430edcac1ca88019441048000086183008041b6e6f7080b29c81009eb3e0501ca7acc202403863052f59bd682906210420d9e1bc008e,0x9562db59046a08db95201ca731483f1900908394e0118219400810c0004040db9524ca7317c280136e54b29cc4010009082194e600c41006002089db9bd320237aca73e0c058809b080a10520c80610103716a418a414c420440de1e78009e,0x5623c8680994f0a38120336e5a032042db9638510064202653a4b1070310253a31060420440001026dcb14288184200208c000093b737b84026f59bdab4946310420df073c006e,0x1589121a06654240600804d3b6e6052c0259046542420a86310228e54239cb100194408a3508e682008820451a847362004410465424b1070310228b980403139515984037b72c40f9816dcdee1016dcb10134defc0a032f59c5a94148310420de1cf800ce,0x6b7200b0119c00809b4a3280618c009b4a3280418c00899071864026b26ad283146110820d9ce3c002e,0x1ee0e42e047800302289e4a004204510c940084089b4c404d5be08026b47b5483948418440d9b8f8002e,0x1adca42c0467002026cad085409b2a301502201641804004401c83008008c2726b1683146210420d9b8ec002e,0x3694602a04c93080981102dc0240456001021a00001190062dc9a180118608020047da5adc201c939cc201827b6302eb382ce63106208820d9b8dc003e,0x52ce886408d6e60160420e4005010ce006081700304548028128801411b34a624008c8100800208520b631084115909186405b2b3a6402a926ad8a41ca420440d9e3d8006e,
 0x1b4c50150226004811072402804b738109812dc0602604da5620c08809b4ac56e603c4800483940088123241026b47ad48394a418440d9e3b8003e,0x1ee1242e089c1590c813254602a0891005023c002022dd46028082da634100864088b7435100862088b74362008620884300088208c00011792b398407b4d5b8405b4c404d5be0804eb37b56a4946310420d9e37800ae,0x9da400c8126801008340081027b6009022d89f20c0019011c000810a80020850001085b1641804014a41c830080115b293b8406a202b8402a72729282986410420d9bc6c008e,0x38001023669451cb20c3eca208a51c830080107b293b84036c4d78404a726b1282948310420d9e39c004e,0x7c8300b8106000c096400c040b62594108600405001024a39884408db4d5b84026af6b5283948320440d9b1ec002e,0x1b6e50160649c608601894a2014081ce4004c11300060451c8009851690724e0219821c000821b6ce418110336d9c9c81078900200a00210a49310888144320c021066edb135ef06086f26a4e82948320440d9b1dc012e,0x5b6e6e4010c81139094c2a10c43139086c2010c430460000843027bdb720307d4076def7080b6dc809ef7c100a9410d2f17b14928c8310420d9b1bc00ce,0x413e085c095b6b21a02558028121c008090000408b6154930686208240000430c98040111b4b5b84038e4f86402ab062d053106210420d9b1b6004e,0x1463804808818e012025b0ed2e394980114409b4b2618108124c1042004140000249c10840096ca38f0408c0091b4b5b84036c2d66402ab072ce53106208820d9b1ce004e,0x6d31405409078f280208cc09b56ac421c8c80907280110225a82071e102aaf62d48394a418440d9bcd8002e,0x15b6d21a02488028131d2042804c74180a012ac01809b4c5016025b180048092a4101102463a1a8804310211800012a561026af7356a4946310420d9cdd8003e,0xc7381098131c0602604b6259410006404da5b62c73941fa280120e50022045da5adc201b6202302aaf72d48398a418440d9cf38003e,0x16d8058114200a08c84910a0132106028047600208644a3918723104644a28987231041180002236daf4c80a9456b080696104f1172d492986310420d9cdb8006e,0x464a4860083400a0489004026db1405809294a0110228e4239b10022081009cc02004017300801236daf7080694102af16b1494148310420d9ce78003e,0x7c8200b8116d8642a04930728108809b48a2c2108136924c3021045aed20e3c9816194008d6a318e410c008e2af5a4e62906308820d9c736004e,0x8c9490c01224010096400c04b620809011451cc00210228b9804008db4d5b84026b16b5494148310420d9b9d8002e,
 0x15ab56ce4c8d429192721804280010522400c1118712682c8cc099003013045b3949a0b2300a646418080a6220810100040922b172d07314a418440d9bb3800ae,0x13568868085400c04948c10c0126001009220080830b7009021140041060a36ec448c0111b4d5a6403909186402ad28392a3188310820d9b738004e,0x192942140464a0c05011b6e4ca3061e8840850001043941804010bb6d7b84026f36a9283146310420d9b9b8004e,0x232500300889004040c8020c2b49a43408da6280b0236b69945883110820a80021050001186d36d313103101f0cc004da6da625105103e198009b4d4c4a20407c450041180008252506dedccd10021b9091984156e6f66411b4d5b8404eb1835494146410420d9bc78018e,0x1394b219064d002820b6dd1c80219022985520c1a1883186560c801188109000008c306010083e4ace6100edb902013defc0a03b6f7b8404ef37b1682906210420d9b678008e,0x1c9ac42c048c9490c021d8008084b6c0120438001023695c83022044480202321060280894300088204c000215b4b5b84056c4d66402ab172d49298a310420d9c6ec006e,0x3986d280440891004043984a0ed2db1011401064d6c46403909198404ad16b129414c310820d9e738004e,0xda5210a86252304301030b700981158008300c004089800408488020432321189880d10411908602c416e67450066420b10190300609800012525044040b1100119b4b5b840d6e6f6640f282938402eb282d2a418a310820d9f1b8012e,0x4e52c86449b6cc4e2110219c00808e5b6d06c4008840472db6835100442063934180044149a0051264a8c05431402a9060d0c4194a80011060a0000c1ca0c02028cdb6bdc20940204320240386304ef36b1683146210420d9b876018e,0xad2590d012440100814a4f6c610c0081282f6c610c00899091984026b16ad2941ca310420d9ec78002e,0x190b2215026428c054088056e6010011006dcc0200226d31356f06026b18358b4146210420d9dc78002e,0x3698a02c04c801809811800080816e4b282d0c0096fb4c52990620650021a8008201400408fb4d5b84039071984036e4f664032829264032b1835473148418440d9c79c004e,0x36c0842e045a6190a823254602804db7728108811b6e0502110132514584210264a20b084208a5308088600e08020086c9418db7206400864a528edb98171140117b6f7b8403929398402af37ad262906308820d9c6dc00ce,0x2d30c854084f7a21b02158038115800409929061810823251860c1cbc90010db6f7a64034a2b58402b1382d273106308820d9c73c004e,0x1c9a0c002202528a0844094a210110239418040089b6d7b8403929386402af46ad483146410420dc739c002e,0x9514b730006204951b730080085909198403b4c404d5be0802ab1835894148310420de3c78002e,0x201c084c0992a34db6e4800251042180001325476dc801802120c0e0c8069a104b148358830c8110820d9e1ce004e,0x106f6217022600481007240280487003022a0008136989440c3180125146de0c118011f698809ab7c100724102ab4835474146410420d9f0dc003e,0x80c338b308d41861700130e39206d13823204328008332545b69c800104206097060100310c000208400024c95c951da7da721d98039370716640fb4f5a6404c202d840aed49418830c8110820dc6e3c018e
]
private def a3:List da:=l7.map l9
private def a0 (c:da):Bool:=
 fu c &&
 c.frees.all (fun x=>fk x.2.1) &&
 c.pairs.all (fun x=>fk x.2.1)
lemma c0:(a3.take 10).all a0=true:=by decide
lemma c1:((a3.drop 10).take 10).all a0=true:=by decide
lemma c2:((a3.drop 20).take 10).all a0=true:=by decide
lemma c3:((a3.drop 30).take 10).all a0=true:=by decide
lemma c4:((a3.drop 40).take 10).all a0=true:=by decide
lemma c5:((a3.drop 50).take 10).all a0=true:=by decide
lemma c6:((a3.drop 60).take 10).all a0=true:=by decide
lemma c7:((a3.drop 70).take 10).all a0=true:=by decide
lemma c8:((a3.drop 80).take 10).all a0=true:=by decide
lemma c9:((a3.drop 90).take 10).all a0=true:=by decide
lemma c10:((a3.drop 100).take 10).all a0=true:=by decide
lemma c11:((a3.drop 110).take 10).all a0=true:=by decide
lemma c12:((a3.drop 120).take 10).all a0=true:=by decide
lemma c13:((a3.drop 130).take 10).all a0=true:=by decide
lemma c14:((a3.drop 140).take 10).all a0=true:=by decide
lemma c15:((a3.drop 150).take 10).all a0=true:=by decide
lemma c16:(a3.drop 160).all a0=true:=by decide
lemma kc {l:List da}
 (h1:(l.take 10).all a0=true)
 (h2:(l.drop 10).all a0=true):l.all a0=true:=by
 rw[<-List.take_append_drop 10 l,List.all_append,h1,h2];rfl
lemma cq (k:Nat)
 (h1:((a3.drop k).take 10).all a0=true)
 (h2:(a3.drop (k+10)).all a0=true) :(a3.drop k).all a0=true:=
 kc h1 (by simpa [List.drop_drop,Nat.add_comm] using h2)
theorem jx:a3.all a0=true:=by have h15:=cq 150 c15 c16;have h14:=cq 140 c14 h15;have h13:=cq 130 c13 h14;have h12:=cq 120 c12 h13;have h11:=cq 110 c11 h12;have h10:=cq 100 c10 h11;have h9:=cq 90 c9 h10;have h8:=cq 80 c8 h9;have h7:=cq 70 c7 h8;have h6:=cq 60 c6 h7;have h5:=cq 50 c5 h6;have h4:=cq 40 c4 h5;have h3:=cq 30 c3 h4;have h2:=cq 20 c2 h3;have h1:=cq 10 c1 h2;exact kc c0 h1
theorem kx (c:da) (hc:c ∈ a3) :ak (aa (am (n:=c.n) c.par)):=by
 have od:=(List.all_eq_true.mp jx) c hc;simp only[a0,Bool.and_eq_true,List.all_eq_true] at od;exact gj c od.1.1 (fun k=>fk k=true)
  (fun x hx=>od.1.2 x hx)
  (fun x hx=>od.2 x hx)
  (fun k hk _=>jf k hk)
private inductive af where
 | node (cs:List af)
 deriving Repr
mutual
 private def af.size:af->Nat
  | .node cs=>1+af.sizeList cs
 private def af.sizeList:List af->Nat
  | []=>0
  | c :: r=>c.size+af.sizeList r
end
lemma af.sizeList_eq (cs:List af):af.sizeList cs=(cs.map af.size).sum:=by
 induction cs with
 | nil=>rfl
 | cons c r ih=>simp[af.sizeList,ih]
lemma af.size_node_eq (cs:List af):(af.node cs).size=1+(cs.map af.size).sum:=by rw[af.size,af.sizeList_eq]
lemma af.size_pos (t:af):1<=t.size:=by cases t with|node cs=>rw[af.size];omega
mutual
 private def af.toDyck:af->List Bool
  | .node cs=>true :: af.toDyckList cs ++ [false]
 private def af.toDyckList:List af->List Bool
  | []=>[]
  | c :: r=>c.toDyck ++ af.toDyckList r
end
lemma af.toDyckList_eq (cs:List af):af.toDyckList cs=(cs.map af.toDyck).flatten:=by
 induction cs with
 | nil=>rfl
 | cons c r ih=>simp[af.toDyckList,ih]
lemma af.toDyck_node_eq (cs:List af) :(af.node cs).toDyck=true :: (cs.map af.toDyck).flatten ++ [false]:=by rw[af.toDyck,af.toDyckList_eq]
private def bq:Nat->List Bool->Nat
 | acc,[]=>acc
 | acc,b :: r=>bq (2*acc+if b then 1 else 0) r
private def bh (l:List Bool):Nat:=bq 0 l
mutual
 private def af.toBitsAux (acc:Nat):af->Nat
  | .node cs=>af.toBitsAuxList (2*acc+1) cs*2
 private def af.toBitsAuxList (acc:Nat):List af->Nat
  | []=>acc
  | c :: r=>af.toBitsAuxList (c.toBitsAux acc) r
end
private def af.toBits (t:af):Nat:=t.toBitsAux 0
lemma d0 (acc:Nat) (l₁ l₂:List Bool) :bq acc (l₁ ++ l₂)=bq (bq acc l₁) l₂:=by
 induction l₁ generalizing acc with
 | nil=>rfl
 | cons b r ih=>exact ih _
lemma j9:∀ {l₁ l₂:List Bool},l₁.length=l₂.length->bh l₁=bh l₂->l₁=l₂:=by
 intro l₁;induction l₁ using List.reverseRecOn with
 | nil=>intro l₂ hl _;cases l₂ <;> simp_all
 | append_singleton xs x ih=>
  intro l₂ hl heq;cases l₂ using List.reverseRecOn with
  | nil=>simp at hl
  | append_singleton ys y=>
   simp only[List.length_append,List.length_singleton] at hl;simp only[bh,d0,bq] at heq;cases x <;> cases y <;> simp only[↓reduceIte,Bool.false_eq_true] at heq
   . have hxs:bh xs=bh ys:=by unfold bh;omega
     rw[ih (by omega) hxs]
   . omega
   . omega
   . have hxs:bh xs=bh ys:=by unfold bh;omega
     rw[ih (by omega) hxs]
lemma gl (acc:Nat) (l:List Bool) :bq acc l=acc*2 ^ l.length+bh l:=by
 induction l generalizing acc with
 | nil=>simp[bh,bq]
 | cons b r ih=>
  simp only[bq,bh,List.length_cons,pow_succ];rw[ih (2*acc+if b then 1 else 0),ih (2*0+if b then 1 else 0)];ring
lemma j8 (l:List Bool):bh l < 2 ^ l.length:=by
 induction l using List.reverseRecOn with
 | nil=>simp[bh,bq]
 | append_singleton xs x ih=>
  simp only[bh,d0,bq,List.length_append,List.length_singleton,pow_succ];cases x <;> simp only[↓reduceIte,Bool.false_eq_true] <;> unfold bh at ih <;> omega
lemma iw {r₁ r₂:List Bool}
 (h:bh (true :: r₁)=bh (true :: r₂)):r₁=r₂:=by
 have h1:bh (true :: r₁)=2 ^ r₁.length+bh r₁:=by
  simp only[bh,bq,↓reduceIte,Nat.mul_zero,zero_add]
  simpa [bh] using gl 1 r₁
 have h2:bh (true :: r₂)=2 ^ r₂.length+bh r₂:=by
  simp only[bh,bq,↓reduceIte,Nat.mul_zero,zero_add]
  simpa [bh] using gl 1 r₂
 have _ia:=j8 r₁;have _h9:=j8 r₂;have hlen:r₁.length=r₂.length:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  . have:2 ^ (r₁.length+1)<=2 ^ r₂.length:=Nat.pow_le_pow_right (by omega) (by omega)
    rw[pow_succ] at this;omega
  . have:2 ^ (r₂.length+1)<=2 ^ r₁.length:=Nat.pow_le_pow_right (by omega) (by omega)
    rw[pow_succ] at this;omega
 exact j9 hlen (by rw[h1,h2,hlen] at h;omega)
mutual
 lemma af.toBitsAux_eq (acc:Nat):∀ t:af,t.toBitsAux acc=bq acc t.toDyck
  | .node cs=>by
   rw[af.toBitsAux,af.toDyck,List.cons_append,bq,d0];simp only[↓reduceIte,bq,Bool.false_eq_true,add_zero];rw[af.toBitsAuxList_eq (2*acc+1) cs];ring
 lemma af.toBitsAuxList_eq (acc:Nat) :∀ cs:List af,af.toBitsAuxList acc cs=bq acc (af.toDyckList cs)
  | []=>rfl
  | c :: r=>by
   rw[af.toBitsAuxList,af.toDyckList,d0,af.toBitsAux_eq acc c,af.toBitsAuxList_eq _ r]
end
private def e9:Nat->List Bool->Option (List af × List Bool)
 | 0,_=>none
 | fuel+1,true :: rest=>
  match e9 fuel rest with
  | some (cs,false :: after)=>
   match e9 fuel after with
   | some (sibs,tail)=>some (.node cs :: sibs,tail)
   | none=>none
  | _=>none
 | _+1,rest=>some ([],rest)
lemma fw :∀ (sz:Nat) (cs:List af) (rest:List Bool) (fuel:Nat),(cs.map (fun t=>t.toDyck.length)).sum<=sz ->sz < fuel->(match rest with|true :: _=>False|_=>True)->e9 fuel ((cs.map af.toDyck).flatten ++ rest)=some (cs,rest):=by
 intro sz;induction sz using Nat.strong_induction_on with
 | h sz ih=>
  intro cs rest fuel nt hfuel hrest;cases cs with
  | nil=>
   cases fuel with
   | zero=>omega
   | succ f=>
    cases rest with
    | nil=>rfl
    | cons b r=>
     cases b
     . rfl
     . exact hrest.elim
  | cons t sibs=>
   cases t with
   | node kids=>
    cases fuel with
    | zero=>omega
    | succ f=>
     have _am:(af.node kids).toDyck =true :: (kids.map af.toDyck).flatten ++ [false]:=af.toDyck_node_eq kids;have hkl:(kids.map (fun c=>c.toDyck.length)).sum+2 =(af.node kids).toDyck.length:=by rw[_am];simp[List.length_flatten,List.map_map,Function.comp_def]
     have _hx:(af.node kids).toDyck.length +(sibs.map (fun c=>c.toDyck.length)).sum<=sz:=by simpa using nt
     have _ee:(kids.map (fun c=>c.toDyck.length)).sum < sz:=by omega
     have _dj:(sibs.map (fun c=>c.toDyck.length)).sum < sz:=by omega
     have h1:=ih _ _ee kids (false :: ((sibs.map af.toDyck).flatten ++ rest)) f
      le_rfl (by omega) trivial
     have h2:=ih _ _dj sibs rest f le_rfl (by omega) hrest
     simp only[List.map_cons,List.flatten_cons,_am,List.cons_append,List.append_assoc,List.nil_append,e9,h1,h2]
theorem af.toDyck_inj {a b:af} (h:a.toDyck=b.toDyck):a=b:=by
 have ha:=fw a.toDyck.length [a] [] (a.toDyck.length+1)
  (by simp) (by omega) trivial
 have hb:=fw b.toDyck.length [b] [] (b.toDyck.length+1)
  (by simp) (by omega) trivial
 simp only[List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at ha hb;have hlen:a.toDyck.length=b.toDyck.length:=congrArg List.length h;rw[hlen,h] at ha;have heq:=ha.symm.trans hb
 simpa using heq
theorem af.toBits_inj {a b:af} (h:a.toBits=b.toBits):a=b:=by
 simp only[af.toBits,af.toBitsAux_eq] at h;change bh a.toDyck=bh b.toDyck at h;have ha:∃ ra,a.toDyck=true :: ra:=by cases a with|node cs=>exact ⟨_,by rw[af.toDyck_node_eq];rfl⟩
 have hb:∃ rb,b.toDyck=true :: rb:=by cases b with|node cs=>exact ⟨_,by rw[af.toDyck_node_eq];rfl⟩
 obtain ⟨ra,hra⟩:=ha;obtain ⟨rb,hrb⟩:=hb;rw[hra,hrb] at h;exact af.toDyck_inj (by rw[hra,hrb,iw h])
private instance:DecidableEq af:=
 fun a b=>decidable_of_iff (a.toBits=b.toBits) ⟨af.toBits_inj,congrArg af.toBits⟩
private def an:List af->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>(a.toBits < b.toBits) && an (b :: rest)
mutual
 private def af.isRigid:af->Bool
  | .node cs=>an cs && af.allRigid cs
 private def af.allRigid:List af->Bool
  | []=>true
  | c :: r=>c.isRigid && af.allRigid r
end
lemma af.allRigid_eq (cs:List af):af.allRigid cs=cs.all af.isRigid:=by
 induction cs with
 | nil=>rfl
 | cons c r ih=>simp[af.allRigid,ih]
lemma af.isRigid_node_eq (cs:List af) :(af.node cs).isRigid=(an cs && cs.all af.isRigid):=by rw[af.isRigid,af.allRigid_eq]
private def db:List af->Nat->List (List af)
 | _,0=>[[]]
 | [],_+1=>[]
 | t :: rest,rem=>
  (if t.size<=rem then (db rest (rem-t.size)).map (t :: ·) else []) ++db rest rem
private def gr {α:Type*} (le:α->α->Bool) (x:α):List α->List α
 | []=>[x]
 | y :: ys=>if le x y then x :: y :: ys else y :: gr le x ys
private def gn {α:Type*} (le:α->α->Bool):List α->List α
 | []=>[]
 | x :: xs=>gr le x (gn le xs)
lemma jj {α:Type*} (le:α->α->Bool) (x:α) (l:List α) :(gr le x l).Perm (x :: l):=by
 induction l with
 | nil=>exact List.Perm.refl _
 | cons y ys ih=>
  unfold gr;split_ifs
  . exact List.Perm.refl _
  . exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
lemma gm {α:Type*} (le:α->α->Bool) (l:List α) :(gn le l).Perm l:=by
 induction l with
 | nil=>exact List.Perm.refl _
 | cons x xs ih=>exact (jj le x _).trans (List.Perm.cons x ih)
lemma j1 {α:Type*} {le:α->α->Bool}
 (htrans:∀ a b c,le a b=true->le b c=true->le a c=true)
 (p8:∀ a b,le a b=true\/le b a=true)
 (x:α) {l:List α} (hp:l.Pairwise (fun a b=>le a b=true)) :(gr le x l).Pairwise (fun a b=>le a b=true):=by
 induction l with
 | nil=>exact List.pairwise_singleton _ _
 | cons y ys ih=>
  unfold gr;split_ifs with hxy
  . refine List.pairwise_cons.mpr ⟨fun z hz=> ?_,hp⟩
    rcases List.mem_cons.mp hz with rfl|hzs
    . exact hxy
    . exact htrans x y z hxy ((List.pairwise_cons.mp hp).1 z hzs)
  . have hyx:le y x=true:=(p8 x y).resolve_left hxy
    refine List.pairwise_cons.mpr ⟨fun z hz=> ?_,ih (List.pairwise_cons.mp hp).2⟩
    have hz':=(jj le x ys).mem_iff.mp hz;rcases List.mem_cons.mp hz' with rfl|hzs
    . exact hyx
    . exact (List.pairwise_cons.mp hp).1 z hzs
lemma ki {α:Type*} {le:α->α->Bool}
 (htrans:∀ a b c,le a b=true->le b c=true->le a c=true)
 (p8:∀ a b,le a b=true\/le b a=true) (l:List α) :(gn le l).Pairwise (fun a b=>le a b=true):=by
 induction l with
 | nil=>exact List.Pairwise.nil
 | cons x xs ih=>exact j1 htrans p8 x ih
private def eb:Nat->List af
 | 0=>[]
 | 1=>[.node []]
 | s+2=>
  let ur:=gn (fun a b=>decide (a.toBits<=b.toBits)) (eb (s+1))
  ur ++ (db ur (s+1)).map .node
private def gp:Nat->List af
 | 0=>[]
 | 1=>[.node []]
 | s+2=>
  let ur:=gn (fun a b=>decide (a.toBits<=b.toBits)) (eb (s+1))
  (db ur (s+1)).map .node
private def il:List af:=
 gn (fun a b=>decide (a.toBits<=b.toBits)) (eb 7)
private def cc (cs:List af):List af:=
 gn (fun a b=>decide (a.toBits<=b.toBits)) cs
mutual
 private def rtreeToParAux:af->Nat->Nat->List (Option (Nat × Bool)) × Nat
  | .node cs,nextId,parId=>
   let q9:=if parId=nextId then none else some (parId,true);let (children,endId):=rtreeToParList cs (nextId+1) nextId
   (q9 :: children,endId)
 private def rtreeToParList:List af->Nat->Nat->List (Option (Nat × Bool)) × Nat
  | [],nid,_=>([],nid)
  | c :: r,nid,myId=>
   let (cp,nid1):=rtreeToParAux c nid myId;let (rp,nid2):=rtreeToParList r nid1 myId
   (cp ++ rp,nid2)
end
lemma ff (cs:List af) (acc0:List (Option (Nat × Bool))) (nid0 myId:Nat) :cs.foldl (fun (acc,nid) c=>
 let (cp,nid'):=rtreeToParAux c nid myId
 (acc ++ cp,nid')) (acc0,nid0) =let (ch,endId):=rtreeToParList cs nid0 myId
 (acc0 ++ ch,endId):=by
 induction cs generalizing acc0 nid0 with
 | nil=>simp[rtreeToParList]
 | cons c r ih=>
  simp only[List.foldl_cons,rtreeToParList];rw[ih (acc0 ++ (rtreeToParAux c nid0 myId).1) (rtreeToParAux c nid0 myId).2];cases h:rtreeToParList r (rtreeToParAux c nid0 myId).2 myId;simp[List.append_assoc]
lemma bs (cs:List af) (nextId parId:Nat) :rtreeToParAux (.node cs) nextId parId =let q9:=if parId=nextId then none else some (parId,true)
 let (children,endId):=cs.foldl (fun (acc,nid) c=>
  let (cp,nid'):=rtreeToParAux c nid nextId
  (acc ++ cp,nid')) ([],nextId+1)
 (q9 :: children,endId):=by
 rw[rtreeToParAux,ff];simp
private def bi (t:af):List (Option (Nat × Bool)):=
 (rtreeToParAux t 0 0).1
private def bw (n:Nat) (par:List (Option (Nat × Bool))):Nat->Nat->Nat->af
 | 0,_,_=>.node []
 | fuel+1,parent,u=>
  let _ar:=(List.range n).filter fun v=>
   v != parent &&
   ((match par[v]? with|some (some (p,_))=>p == u|_=>false) ||
    (match par[u]? with|some (some (p,_))=>p == v|_=>false))
  let cs:=_ar.map fun v=>bw n par fuel u v
  .node (cc cs)
private def fv (n:Nat) (par:List (Option (Nat × Bool))):Nat:=
 let o2:=(List.range n).map fun r=>(bw n par n n r).toBits
 o2.foldl (fun best s=>if s < best then s else best) (o2.headD 0)
private def lh (t:af):Nat:=
 fv t.size (bi t)
mutual
 private def isCatSub:af->Bool
  | .node cs=>isCatBigCount cs<=1 && isCatBigAll cs
 private def isCatBigCount:List af->Nat
  | []=>0
  | c :: r=>(if 2<=c.size then 1 else 0)+isCatBigCount r
 private def isCatBigAll:List af->Bool
  | []=>true
  | c :: r=>(if 2<=c.size then isCatSub c else true) && isCatBigAll r
end
lemma iu (cs:List af) :isCatBigCount cs=(cs.filter (fun c=>2<=c.size)).length:=by
 induction cs with
 | nil=>rfl
 | cons c r ih=>
  simp only[isCatBigCount,List.filter_cons,ih];by_cases h:2<=c.size <;> simp[h,Nat.add_comm]
lemma ji (cs:List af) :isCatBigAll cs=(cs.filter (fun c=>2<=c.size)).all isCatSub:=by
 induction cs with
 | nil=>rfl
 | cons c r ih=>
  simp only[isCatBigAll,List.filter_cons,ih];by_cases h:2<=c.size <;> simp[h]
lemma kh (cs:List af) :isCatSub (.node cs) =let big:=cs.filter (fun c=>2<=c.size)
 (big.length<=1 && big.all isCatSub):=by
 simp[isCatSub,iu,ji]
private def it (cs:List af):Bool:=
 isCatBigCount cs<=2 && isCatBigAll cs
lemma l3 (cs:List af) :it cs =let big:=cs.filter (fun c=>2<=c.size)
 (big.length<=2 && big.all isCatSub):=by
 simp[it,iu,ji]
private def gd (l₁ l₂:List af):Bool:=
 l₁.map af.toBits == l₂.map af.toBits
lemma jo {l₁ l₂:List af} :gd l₁ l₂=true↔l₁=l₂:=by simp only[gd,beq_iff_eq];exact ⟨fun h=>List.map_injective_iff.mpr (fun _ _ he=>af.toBits_inj he) h,fun h=>by rw[h]⟩
private def i3 (cs:List af):Bool:=
 let n:=1+(cs.map af.size).sum
 if n % 2 != 0 then false
 else (List.range cs.length).any fun i=>
  let c:=cs.getD i (.node [])
  c.size == n/2 &&
  gd (cc (cs.eraseIdx i)) (match c with|.node kcs=>kcs)
private def kp:List Nat:=
 a3.map da.key
private def b1 (cs:List af):Bool:=
 i3 cs || it cs ||
 kp.any (fun k=>k == lh (.node cs))
private def b6 (i:Nat):Bool:=
 let n:=i+1;let yd:=il.filter (fun t=>t.size<=n/2)
 (db yd i).all b1
lemma cc0:b6 0=true:=by decide
lemma cc1:b6 1=true:=by decide
lemma cc2:b6 2=true:=by decide
lemma cc3:b6 3=true:=by decide
lemma cc4:b6 4=true:=by decide
lemma cc5:b6 5=true:=by decide
lemma cc6:b6 6=true:=by decide
lemma cc7:b6 7=true:=by decide
lemma cc8:b6 8=true:=by decide
lemma cc9:b6 9=true:=by decide
lemma cc10:b6 10=true:=by decide
lemma cc11:b6 11=true:=by decide
lemma cc12:b6 12=true:=by decide
private def d6:List (List af):=
 db (il.filter (fun t=>t.size<=7)) 13
lemma m1:(d6.take 20).all b1=true:=by decide
lemma m0:((d6.drop 20).take 20).all b1=true:=by decide
lemma mz:((d6.drop 40).take 20).all b1=true:=by decide
lemma my:((d6.drop 60).take 20).all b1=true:=by decide
lemma mx:((d6.drop 80).take 20).all b1=true:=by decide
lemma mw:((d6.drop 100).take 20).all b1=true:=by decide
lemma mv:((d6.drop 120).take 20).all b1=true:=by decide
lemma mu:((d6.drop 140).take 20).all b1=true:=by decide
lemma mt:(d6.drop 160).all b1=true:=by decide
lemma lb {l:List (List af)}
 (h1:(l.take 20).all b1=true) (h2:(l.drop 20).all b1=true) :l.all b1=true:=by
 rw[<-List.take_append_drop 20 l,List.all_append,h1,h2];rfl
lemma f6 (k:Nat)
 (h1:((d6.drop k).take 20).all b1=true)
 (h2:(d6.drop (k+20)).all b1=true) :(d6.drop k).all b1=true:=
 lb h1 (by simpa [List.drop_drop,Nat.add_comm] using h2)
lemma cc13:b6 13=true:=by change d6.all b1=true;have h7:=f6 140 mu mt;have h6:=f6 120 mv h7;have h5:=f6 100 mw h6;have h4:=f6 80 mx h5;have h3:=f6 60 my h4;have h2:=f6 40 mz h3;have h1:=f6 20 m0 h2;exact lb m1 h1
theorem kd :(List.range 14).all (fun i=>
 let n:=i+1;let yd:=il.filter (fun t=>t.size<=n/2)
 (db yd i).all b1)=true:=by
 rw[List.all_eq_true];intro i hi;have hlt:i < 14:=List.mem_range.mp hi;change b6 i=true;interval_cases i
 . exact cc0
 . exact cc1
 . exact cc2
 . exact cc3
 . exact cc4
 . exact cc5
 . exact cc6
 . exact cc7
 . exact cc8
 . exact cc9
 . exact cc10
 . exact cc11
 . exact cc12
 . exact cc13
private def d4 (par:List (Option (Nat × Bool))):Bool:=
 match par with
 | none :: rest=>rest.all Option.isSome
 | _=>false
private def b3 (c:da):Bool:=
 0 < c.n && d4 c.par && c.key == fv c.n c.par
lemma ck0:(a3.take 10).all b3=true:=by decide
lemma ck1:((a3.drop 10).take 10).all b3=true:=by decide
lemma ck2:((a3.drop 20).take 10).all b3=true:=by decide
lemma ck3:((a3.drop 30).take 10).all b3=true:=by decide
lemma ck4:((a3.drop 40).take 10).all b3=true:=by decide
lemma ck5:((a3.drop 50).take 10).all b3=true:=by decide
lemma ck6:((a3.drop 60).take 10).all b3=true:=by decide
lemma ck7:((a3.drop 70).take 10).all b3=true:=by decide
lemma ck8:((a3.drop 80).take 10).all b3=true:=by decide
lemma ck9:((a3.drop 90).take 10).all b3=true:=by decide
lemma ck10:((a3.drop 100).take 10).all b3=true:=by decide
lemma ck11:((a3.drop 110).take 10).all b3=true:=by decide
lemma ck12:((a3.drop 120).take 10).all b3=true:=by decide
lemma ck13:((a3.drop 130).take 10).all b3=true:=by decide
lemma ck14:((a3.drop 140).take 10).all b3=true:=by decide
lemma ck15:((a3.drop 150).take 10).all b3=true:=by decide
lemma ck16:(a3.drop 160).all b3=true:=by decide
lemma l0 {l:List da}
 (h1:(l.take 10).all b3=true) (h2:(l.drop 10).all b3=true) :l.all b3=true:=by
 rw[<-List.take_append_drop 10 l,List.all_append,h1,h2];rfl
lemma dd (k:Nat)
 (h1:((a3.drop k).take 10).all b3=true)
 (h2:(a3.drop (k+10)).all b3=true) :(a3.drop k).all b3=true:=
 l0 h1 (by simpa [List.drop_drop,Nat.add_comm] using h2)
theorem ky :a3.all (fun c=>0 < c.n && d4 c.par && c.key == fv c.n c.par)=true:=by change a3.all b3=true;have h15:=dd 150 ck15 ck16;have h14:=dd 140 ck14 h15;have h13:=dd 130 ck13 h14;have h12:=dd 120 ck12 h13;have h11:=dd 110 ck11 h12;have h10:=dd 100 ck10 h11;have h9:=dd 90 ck9 h10;have h8:=dd 80 ck8 h9;have h7:=dd 70 ck7 h8;have h6:=dd 60 ck6 h7;have h5:=dd 50 ck5 h6;have h4:=dd 40 ck4 h5;have h3:=dd 30 ck3 h4;have h2:=dd 20 ck2 h3;have h1:=dd 10 ck1 h2;exact l0 ck0 h1
lemma br (cs:List af):(cc cs).Perm cs:=
 gm _ cs
lemma e3:∀ {cs:List af},an cs=true->cs.Nodup
 | [],_=>List.nodup_nil
 | [_],_=>List.nodup_singleton _
 | a :: b :: rest,h=>by
  simp only[an,Bool.and_eq_true,decide_eq_true_eq] at h;have ih:=e3 h.2;refine List.nodup_cons.mpr ⟨?_,ih⟩;intro nc;have hlt:∀ {l:List af},an l=true->∀ x y,l=x :: y->∀ z ∈ y,x.toBits < z.toBits:=by
   intro l;induction l with
   | nil=>intro _ _ _ h;cases h
   | cons p r ihr=>
    intro hs x y h z hz;cases h;cases r with
    | nil=>cases hz
    | cons q r'=>
     simp only[an,Bool.and_eq_true,decide_eq_true_eq] at hs;rcases List.mem_cons.mp hz with rfl|hz'
     . exact hs.1
     . exact lt_trans hs.1 (ihr hs.2 q r' rfl z hz')
  exact lt_irrefl _ (hlt (by simp[an,h.1,h.2]) a (b :: rest) rfl a nc)
lemma i2 {items cs:List af} {rem:Nat}
 (hsort_items:an items=true)
 (hsort_cs:an cs=true)
 (nd:∀ c ∈ cs,c ∈ items)
 (nt:(cs.map af.size).sum=rem) :cs ∈ db items rem:=by
 induction items generalizing cs rem with
 | nil=>
  cases cs with
  | nil=>subst nt;simp[db]
  | cons a _=>exact (List.not_mem_nil (nd a (by simp))).elim
 | cons t rest ih=>
  unfold db;have qb:an rest=true:=by
   cases rest with
   | nil=>rfl
   | cons b r=>
    simp only[an,Bool.and_eq_true,decide_eq_true_eq] at hsort_items;exact hsort_items.2
  have w2:∀ x ∈ rest,t.toBits < x.toBits:=by
   intro x hx;have qo:∀ {p:af} {l:List af},an (p :: l)=true->∀ y ∈ l,p.toBits < y.toBits:=by
    intro p l;induction l generalizing p with
    | nil=>simp
    | cons q r ihl=>
     intro hs y hy;simp only[an,Bool.and_eq_true,decide_eq_true_eq] at hs;rcases List.mem_cons.mp hy with rfl|hy'
     . exact hs.1
     . exact lt_trans hs.1 (ihl hs.2 y hy')
   exact qo hsort_items x hx
  cases cs with
  | nil=>
   subst nt;simp
  | cons c r=>
   have o0:=nd c (by simp)
   rcases List.mem_cons.mp o0 with rfl|hcrest
   . have hts:c.size<=rem:=by simp only[List.map_cons,List.sum_cons] at nt;omega
     have _dm:(r.map af.size).sum=rem-c.size:=by simp only[List.map_cons,List.sum_cons] at nt;omega
     have y4:an r=true:=by
      cases r with
      | nil=>rfl
      | cons b r'=>
       simp only[an,Bool.and_eq_true,decide_eq_true_eq] at hsort_cs;exact hsort_cs.2
     have _bl:∀ x ∈ r,x ∈ rest:=by
      intro x hx;rcases List.mem_cons.mp (nd x (List.mem_cons_of_mem c hx)) with rfl|hxr
      . have hnd:=e3 hsort_cs
        exact ((List.nodup_cons.mp hnd).1 hx).elim
      . exact hxr
     have _bv:=ih qb y4 _bl _dm;cases rem with
     | zero=>have:=c.size_pos;omega
     | succ k=>
      simp only[List.mem_append];left;rw[if_pos hts];exact List.mem_map.mpr ⟨r,_bv,rfl⟩
   . have vl:∀ x ∈ c :: r,x ∈ rest:=by
      intro x hx;rcases List.mem_cons.mp (nd x hx) with rfl|hxr
      . rcases List.mem_cons.mp hx with hxc|hxr'
        . exact hxc ▸ hcrest
        . have qo:∀ {p:af} {l:List af},an (p :: l)=true->∀ y ∈ l,p.toBits < y.toBits:=by
           intro p l;induction l generalizing p with
           | nil=>simp
           | cons q r' ihl=>
            intro hs y hy;simp only[an,Bool.and_eq_true,decide_eq_true_eq] at hs;rcases List.mem_cons.mp hy with rfl|hy'
            . exact hs.1
            . exact lt_trans hs.1 (ihl hs.2 y hy')
          have h1:=qo hsort_cs x hxr';have h2:=w2 c hcrest;exact (lt_asymm h1 h2).elim
      . exact hxr
     have zh:=ih qb hsort_cs vl nt;cases rem with
     | zero=>
      have:=c.size_pos;simp only[List.map_cons,List.sum_cons] at nt;omega
     | succ k=>
      simp only[List.mem_append];right;exact zh
theorem iq:∀ (t:af),t.size<=7 ->t.isRigid=true->t ∈ il:=by
 have hup:∀ (m k:Nat) (u:af),u ∈ gp k->1<=k ->k<=m ->u ∈ eb m:=by
  intro m;induction m with
  | zero=>intro k u _ h1 h2;omega
  | succ m' ihm=>
   intro k u hu h1 h2;cases m' with
   | zero=>
    have hk:k=1:=by omega
    subst hk;change u ∈ [af.node []];exact hu
   | succ m''=>
    rw[eb];simp only[List.mem_append,List.mem_map];by_cases hlt:k<=m''+1
    . left;exact (gm _ _).mem_iff.mpr (ihm k u hu h1 hlt)
    . right
      have hk:k=m''+2:=by omega
      subst hk;exact List.mem_map.mp hu
 have _b8:∀ (s:Nat) (t:af),t.size=s->s<=7 ->t.isRigid=true->t ∈ gp s:=by
  intro s;induction s using Nat.strong_induction_on with
  | h s ih=>
   intro t hsz hle hrig;cases t with
   | node cs=>
    cases s with
    | zero=>have:=(af.node cs).size_pos;omega
    | succ s'=>
     cases s' with
     | zero=>
      have _hd:cs=[]:=by
       cases cs with
       | nil=>rfl
       | cons c r=>
        have:=c.size_pos;rw[af.size_node_eq] at hsz;simp at hsz;omega
      subst _hd;simp[gp]
     | succ s''=>
      have yr:(cs.map af.size).sum=s''+1:=by rw[af.size_node_eq] at hsz;omega
      simp only[af.isRigid_node_eq,Bool.and_eq_true,List.all_eq_true] at hrig;have q8:∀ c ∈ cs,c ∈ gn (fun a b=>decide (a.toBits<=b.toBits)) (eb (s''+1)):=by
       intro c hc;have zw:=c.size_pos;have _ch:c.size<=s''+1:=by
        have ud:c.size<=(cs.map af.size).sum:=
         List.single_le_sum (fun x _=>Nat.zero_le x) c.size (List.mem_map_of_mem hc)
        omega
       have nc:=ih c.size (by omega) c rfl (by omega) (hrig.2 c hc)
       exact (gm _ _).mem_iff.mpr (hup (s''+1) c.size c nc zw _ch)
      have tk:an
       (gn (fun a b=>decide (a.toBits<=b.toBits)) (eb (s''+1)))=true:=by
       have:s'' < 6:=by omega
       interval_cases s'' <;> decide
      have zg:=i2 tk hrig.1 q8 yr;unfold gp;exact List.mem_map_of_mem zg
 intro t hle hrig;have nl:=t.size_pos;have hm:=_b8 t.size t rfl hle hrig;exact (gm _ _).mem_iff.mpr (hup 7 t.size t hm nl hle)
lemma ek (cs:List af) :(cc cs).Pairwise (fun a b=>a.toBits<=b.toBits):=by
 have hp:=ki (le:=fun a b:af=>decide (a.toBits<=b.toBits))
  (fun a b c h1 h2=>by
   simp only[decide_eq_true_eq] at h1 h2 ⊢;exact le_trans h1 h2)
  (fun a b=>by
   simp only[decide_eq_true_eq];exact le_total a.toBits b.toBits) cs
 exact hp.imp fun h=>decide_eq_true_eq.mp h
lemma e6:∀ {l₁ l₂:List af},l₁.Perm l₂->l₁.Pairwise (fun a b=>a.toBits<=b.toBits)->l₂.Pairwise (fun a b=>a.toBits<=b.toBits)->l₁=l₂:=by
 intro l₁;induction l₁ with
 | nil=>intro l₂ hp _ _;exact hp.nil_eq
 | cons a r₁ ih=>
  intro l₂ hp hs₁ hs₂;cases l₂ with
  | nil=>exact hp.symm.nil_eq.symm
  | cons b r₂=>
   have hab:a=b:=by
    have _cq:a ∈ b :: r₂:=hp.subset (List.mem_cons_self ..);have _cn:b ∈ a :: r₁:=hp.symm.subset (List.mem_cons_self ..);have hba:b.toBits<=a.toBits:=by
     rcases List.mem_cons.mp _cq with rfl|h
     . exact le_rfl
     . exact (List.pairwise_cons.mp hs₂).1 a h
    have _hl:a.toBits<=b.toBits:=by
     rcases List.mem_cons.mp _cn with rfl|h
     . exact le_rfl
     . exact (List.pairwise_cons.mp hs₁).1 b h
    exact af.toBits_inj (le_antisymm _hl hba)
   subst hab;congr 1;exact ih (hp.cons_inv) (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2
lemma ez {l₁ l₂:List af} (hp:l₁.Perm l₂) :cc l₁=cc l₂:=
 e6
  ((br l₁).trans (hp.trans (br l₂).symm))
  (ek l₁) (ek l₂)
lemma gs {cs:List af} (hs:an cs=true) :cc cs=cs:=by
 have hp:cs.Pairwise (fun a b=>a.toBits<=b.toBits):=by
  induction cs with
  | nil=>exact List.Pairwise.nil
  | cons a r ih=>
   cases r with
   | nil=>exact List.pairwise_singleton _ _
   | cons b r'=>
    simp only[an,Bool.and_eq_true,decide_eq_true_eq] at hs;have hih:=ih hs.2;refine List.pairwise_cons.mpr ⟨?_,hih⟩;intro z hz;rcases List.mem_cons.mp hz with rfl|hz'
    . exact le_of_lt hs.1
    . exact le_trans (le_of_lt hs.1) ((List.pairwise_cons.mp hih).1 z hz')
 exact e6 (br cs) (ek cs) hp
private def au {V:Type*} (D:Digraph V):SimpleGraph V where
 Adj u v:=u ≠ v/\(D.Adj u v\/D.Adj v u)
 symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
 loopless:=⟨fun _ h=>h.1 rfl⟩
lemma cz {n:Nat} (par:Fin n->Option (Fin n × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val) :(aa par).IsOrientation (au (aa par)):=by
 have hne:∀ u v,(aa par).Adj u v->u ≠ v:=by intro u v h heq;subst heq;rcases h with h|h <;> (have:=hpar u u _ h;omega)
 have _fe:∀ u v,(aa par).Adj u v->¬ (aa par).Adj v u:=by
  intro u v h1 h2;rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  . have:=hpar v u _ h1;have:=hpar u v _ h2;omega
  . rw[h1] at h2;cases h2
  . rw[h1] at h2;cases h2
  . have:=hpar u v _ h1;have:=hpar v u _ h2;omega
 exact ⟨fun u v h=>⟨hne u v h,Or.inl h⟩,fun u v h=>⟨_fe u v,fun hnot=>h.2.resolve_right hnot⟩⟩
lemma gc {n:Nat} (par:Fin n->Option (Fin n × Bool))
 (hpar:∀ i p d,par i=some (p,d)->p.val < i.val)
 (hn:0 < n) (hroot:∀ i:Fin n,i.val ≠ 0->(par i).isSome) :(au (aa par)).IsTree:=by
 set G:=au (aa par);have ue:∀ k (i:Fin n),i.val=k->G.Reachable ⟨0,hn⟩ i:=by
  intro k;induction k using Nat.strong_induction_on with
  | h k ih=>
   intro i hi;by_cases h0:k=0
   . have:i=⟨0,hn⟩:=Fin.ext (by dsimp only;omega)
     subst this;exact Reachable.refl _
   . have hs:=hroot i (by omega)
     cases hp:par i with
     | none=>simp[hp] at hs
     | some pd=>
      rcases pd with ⟨p,d⟩;have hlt:=hpar i p d hp;have hrp:=ih p.val (by omega) p rfl
      have n5:G.Adj p i:=by
       have hne:p ≠ i:=fun h=>by rw[h] at hlt;omega
       cases d
       . exact ⟨hne,Or.inr (Or.inr hp)⟩
       . exact ⟨hne,Or.inl (Or.inl hp)⟩
      exact hrp.trans n5.reachable
 have xp:G.Connected:=
  @Connected.mk _ G (fun u v=>(ue u.val u rfl).symm.trans (ue v.val v rfl)) ⟨⟨0,hn⟩⟩
 have xz:G.IsAcyclic:=by
  intro v p hp;have yk:p.support.toFinset.Nonempty:=⟨v,List.mem_toFinset.mpr p.start_mem_support⟩;obtain ⟨m,hm_mem,hm_max⟩:=exists_max_image p.support.toFinset Fin.val yk;have pj:m ∈ p.support:=List.mem_toFinset.mp hm_mem;let q:=p.rotate m pj;have hq:q.IsCycle:=hp.rotate pj;have tj:3<=q.length:=hq.three_le_length;cases q0:q with
  | nil=>simp[q0] at tj
  | cons hmx r=>
   rename_i x
   have wy:∀ z ∈ (Walk.cons hmx r).support,z ∈ p.support:=fun z hz=>by
    have hzt:z ∈ (p.rotate m pj).support:=by simpa [q,q0] using hz
    have hnn:¬ (p.rotate m pj).Nil:=fun hnil=>by
     have wn:∀ {a b:Fin n} (w:G.Walk a b),w.Nil->w.length=0:=by rintro _ _ _ ⟨⟩;rfl
     have hl:(p.rotate m pj).length=0:=wn _ hnil;change q.length=0 at hl;omega
    have vo:(p.rotate m pj).support=m :: (p.rotate m pj).support.tail:=by have hc:=Walk.cons_support_tail hnn;rw[<-hc,List.tail_cons]
    rw[vo] at hzt;rcases List.mem_cons.mp hzt with rfl|vq
    . exact pj
    . exact List.mem_of_mem_tail ((Walk.support_rotate p m pj).perm.mem_iff.mp vq)
   have _c8:x ∈ p.support:=wy x (by simp[Walk.support_cons,r.start_mem_support])
   have _c7:x.val<=m.val:=hm_max x (List.mem_toFinset.mpr _c8);have _c5:x.val < m.val:=lt_of_le_of_ne _c7 (fun h=>hmx.ne (Fin.ext h.symm))
   have sf:1<=r.reverse.length:=by rw[q0] at tj;simp only[Walk.length_cons] at tj;simp;omega
   cases hrv:r.reverse with
   | nil=>rw[hrv] at sf;simp at sf
   | cons hmy s=>
    rename_i y
    have _c4:y ∈ p.support:=by
     have:y ∈ r.reverse.support:=by rw[hrv];simp[Walk.support_cons,s.start_mem_support]
     have:y ∈ r.support:=by rwa [Walk.support_reverse,List.mem_reverse] at this
     exact wy y (List.mem_cons_of_mem _ this)
    have _c3:y.val<=m.val:=hm_max y (List.mem_toFinset.mpr _c4);have _c2:y.val < m.val:=lt_of_le_of_ne _c3 (fun h=>hmy.ne (Fin.ext h.symm))
    have qe:∀ z:Fin n,G.Adj m z->z.val < m.val->∃ d,par m=some (z,d):=by
     intro z hmz hlt;rcases hmz.2 with (h|h)|(h|h)
     . have:=hpar z m _ h;omega
     . exact ⟨false,h⟩
     . exact ⟨true,h⟩
     . have:=hpar z m _ h;omega
    obtain ⟨dx,hpx⟩:=qe x hmx _c5;obtain ⟨dy,hpy⟩:=qe y hmy _c2;have hxy:x=y:=by rw[hpx] at hpy;exact (Prod.mk.inj (Option.some.inj hpy)).1
    have zt:s(m,y) ∈ r.edges:=by
     have:s(m,y) ∈ r.reverse.edges:=by rw[hrv];simp
     rwa [Walk.edges_reverse,List.mem_reverse] at this
    have hnd:=(q0 ▸ hq).edges_nodup;simp only[Walk.edges_cons,List.nodup_cons] at hnd;exact hnd.1 (by convert zt using 1;rw[hxy])
 exact ⟨xp,xz⟩
lemma bv {V U:Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
 {T:SimpleGraph V} {G:SimpleGraph U} (iso:T ≃g G)
 (hG:∃ D:Digraph U,D.IsOrientation G/\ak D) :∃ D:Digraph V,D.IsOrientation T/\ak D:=by
 obtain ⟨D,hor,rh⟩:=hG;refine ⟨⟨fun u v=>D.Adj (iso u) (iso v)⟩,⟨?_,?_⟩,?_⟩
 . intro u v h;exact iso.map_rel_iff.mp (hor.1 _ _ h)
 . intro u v h;exact hor.2 _ _ (iso.map_rel_iff.mpr h)
 . exact bf iso.symm.toEquiv (fun a b=>by simp) rh
private def af.norm:af->af
 | .node cs=>.node (cc (cs.map af.norm))
termination_by t=>sizeOf t
lemma af.norm_eq_self_of_isRigid:∀ {t:af},t.isRigid=true->t.norm=t
 | .node cs,hrig=>by
  simp only[af.isRigid_node_eq,Bool.and_eq_true,List.all_eq_true] at hrig;unfold af.norm;have sr:cs.map af.norm=cs:=by
   calc
    cs.map af.norm=cs.map id:=List.map_congr_left fun c hc=>
     af.norm_eq_self_of_isRigid (hrig.2 c hc)
    _ = cs:=List.map_id cs
  rw[sr,gs hrig.1]
termination_by t=>sizeOf t
private def a4 (cs:List af) (acc0:List (Option (Nat × Bool))) (nid0 myId:Nat) :List (Option (Nat × Bool)) × Nat:=
 cs.foldl (fun (acc,nid) c=>
  let (cp,nid'):=rtreeToParAux c nid myId
  (acc ++ cp,nid')) (acc0,nid0)
lemma j6 (cs:List af) (acc0:List (Option (Nat × Bool))) (nid0 myId:Nat) :a4 cs acc0 nid0 myId =(acc0 ++ (a4 cs [] nid0 myId).1,(a4 cs [] nid0 myId).2):=by
 induction cs generalizing acc0 nid0 with
 | nil=>simp[a4]
 | cons c r ih=>
  simp only[a4,List.foldl_cons,List.nil_append];have h1:=ih (acc0 ++ (rtreeToParAux c nid0 myId).1) (rtreeToParAux c nid0 myId).2;have h2:=ih (rtreeToParAux c nid0 myId).1 (rtreeToParAux c nid0 myId).2;change a4 r (acc0 ++ (rtreeToParAux c nid0 myId).1) (rtreeToParAux c nid0 myId).2 myId =(acc0 ++ (a4 r (rtreeToParAux c nid0 myId).1 (rtreeToParAux c nid0 myId).2 myId).1,(a4 r (rtreeToParAux c nid0 myId).1 (rtreeToParAux c nid0 myId).2 myId).2);rw[h1,h2,List.append_assoc]
lemma ly (l:List af) (nid nid0:Nat) (hlt:nid < nid0)
 (nc:∀ c ∈ l,∀ nid' m4,(rtreeToParAux c nid' m4).1.length=c.size /\(rtreeToParAux c nid' m4).2=nid'+c.size /\(rtreeToParAux c nid' m4).1[0]?=some (if m4=nid' then none else some (m4,true)) /\(∀ j,1<=j ->j < c.size->∃ p,(rtreeToParAux c nid' m4).1[j]?=some (some (p,true))/\nid'<=p/\p < nid'+j)) :let (ps,endId):=a4 l [] nid0 nid
 ps.length=(l.map af.size).sum /\endId=nid0+(l.map af.size).sum /\(∀ j,j < ps.length->∃ p,ps[j]?=some (some (p,true))/\(p=nid\/(nid0<=p/\p < nid0+j))):=by
 induction l generalizing nid0 with
 | nil=>simp[a4]
 | cons c r ihr=>
  have hc:=nc c (by simp) nid0 nid
  have _ez:=c.size_pos;have nn:=ihr (nid0+c.size) (by omega) (fun x hx=>nc x (List.mem_cons_of_mem c hx))
  have hfk:a4 (c :: r) [] nid0 nid =((rtreeToParAux c nid0 nid).1 ++ (a4 r [] (rtreeToParAux c nid0 nid).2 nid).1,(a4 r [] (rtreeToParAux c nid0 nid).2 nid).2):=by simp only[a4,List.foldl_cons,List.nil_append];exact j6 r (rtreeToParAux c nid0 nid).1 (rtreeToParAux c nid0 nid).2 nid
  rw[hfk,hc.2.1];refine ⟨?_,?_,?_⟩
  . simp only[List.length_append,hc.1,List.map_cons,List.sum_cons]
    have hs1:(a4 r [] (nid0+c.size) nid).1.length=(r.map af.size).sum:=nn.1;rw[hs1]
  . simp only[List.map_cons,List.sum_cons]
    have hs2:(a4 r [] (nid0+c.size) nid).2=nid0+c.size+(r.map af.size).sum:=nn.2.1;omega
  . intro j hj
    simp only[List.length_append,hc.1] at hj;by_cases hjc:j < c.size
    . rw[List.getElem?_append_left (by omega)]
      by_cases hj0:j=0
      . subst hj0
        exact ⟨nid,by simpa [show nid ≠ nid0 by omega] using hc.2.2.1,Or.inl rfl⟩
      . obtain ⟨p,hp,h1,h2⟩:=hc.2.2.2 j (by omega) hjc
        exact ⟨p,hp,Or.inr ⟨h1,h2⟩⟩
    . rw[List.getElem?_append_right (by omega)]
      have hj':j-(rtreeToParAux c nid0 nid).1.length < (a4 r [] (nid0+c.size) nid).1.length:=by omega
      obtain ⟨p,hp,hcond⟩:=nn.2.2 (j-(rtreeToParAux c nid0 nid).1.length) hj';refine ⟨p,hp,?_⟩;rcases hcond with rfl|⟨h1,h2⟩
      . exact Or.inl rfl
      . exact Or.inr ⟨by omega,by omega⟩
lemma b5:∀ (t:af) (nid parId:Nat),let (ps,endId):=rtreeToParAux t nid parId
 ps.length=t.size /\endId=nid+t.size /\ps[0]?=some (if parId=nid then none else some (parId,true)) /\(∀ j,1<=j ->j < t.size->∃ p,ps[j]?=some (some (p,true))/\nid<=p/\p < nid+j)
 | .node cs,nid,parId=>by
  have w9:=ly cs nid (nid+1) (by omega) (fun c hc nid' m4=>by
   have:sizeOf c < sizeOf (af.node cs):=by have h1:sizeOf c < sizeOf cs:=List.sizeOf_lt_of_mem hc;simp;omega
   exact b5 c nid' m4)
  rw[bs];change ((if parId=nid then none else some (parId,true)) :: (a4 cs [] (nid+1) nid).1).length=_/\_;refine ⟨?_,?_,?_,?_⟩
  . simp[af.size_node_eq];omega
  . simp[af.size_node_eq,w9.2.1];omega
  . simp
  . intro j h1 h2
    have hlen:(a4 cs [] (nid+1) nid).1.length=(cs.map af.size).sum:=w9.1;have hj':j-1 < (a4 cs [] (nid+1) nid).1.length:=by rw[af.size_node_eq] at h2;omega
    obtain ⟨p,hp,hcond⟩:=w9.2.2 (j-1) hj';refine ⟨p,?_,?_⟩
    . rw[show j=(j-1)+1 by omega,List.getElem?_cons_succ];exact hp
    . rcases hcond with rfl|⟨ha,hb⟩ <;> omega
termination_by t _ _=>sizeOf t
lemma i6 (t:af) :bd t.size (bi t)=true/\d4 (bi t)=true:=by
 have hs:=b5 t 0 0;have h1:bd t.size (bi t)=true:=by
  simp only[bd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range];refine ⟨hs.1,fun i hi=> ?_⟩
  by_cases h0:i=0
  . subst h0;simp[bi,hs.2.2.1]
  . obtain ⟨p,hp,_,hlt⟩:=hs.2.2.2 i (by omega) hi
    simp[bi,hp];omega
 have h2:d4 (bi t)=true:=by
  cases hpar:bi t with
  | nil=>have _ai:(bi t).length=t.size:=hs.1;rw[hpar] at _ai;have:=t.size_pos;simp at _ai;omega
  | cons p0 rest=>
   have hp0:p0=none:=by have:=hs.2.2.1;change (bi t)[0]?=some none at this;simp[hpar] at this;exact this
   subst hp0;simp only[d4,List.all_eq_true];intro x hx;obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hx;have hlen:rest.length+1=t.size:=by have:=hs.1;change (bi t).length=t.size at this;rw[hpar] at this;simpa using this
   obtain ⟨p,hp,_,_⟩:=hs.2.2.2 (j+1) (by omega) (by omega)
   change (bi t)[j+1]?=_ at hp;rw[hpar,List.getElem?_cons_succ,List.getElem?_eq_getElem hj] at hp;have:=Option.some.inj hp;simp[this]
 exact ⟨h1,h2⟩
lemma i8 (cs:List af) (nid nid0:Nat) (hlt:nid < nid0) :∃ slices:List (Nat × af),slices.map Prod.snd=cs /\(∀ s c,(s,c) ∈ slices->nid0<=s/\s+c.size<=nid0+(a4 cs [] nid0 nid).1.length /\(∀ j < c.size,(a4 cs [] nid0 nid).1[s-nid0+j]?=(rtreeToParAux c s nid).1[j]?)) /\(∀ j < (a4 cs [] nid0 nid).1.length,((a4 cs [] nid0 nid).1[j]?=some (some (nid,true))) ↔∃ s c,(s,c) ∈ slices/\s-nid0=j) /\(∀ s₁ c₁ s₂ c₂,(s₁,c₁) ∈ slices->(s₂,c₂) ∈ slices->(s₁ ≠ s₂\/c₁ ≠ c₂)->s₁+c₁.size<=s₂\/s₂+c₂.size<=s₁) /\(∀ j < (a4 cs [] nid0 nid).1.length,∃ s c,(s,c) ∈ slices/\s<=nid0+j/\nid0+j < s+c.size /\(a4 cs [] nid0 nid).1[j]?=(rtreeToParAux c s nid).1[nid0+j-s]?) /\slices.Nodup:=by
 induction cs generalizing nid0 with
 | nil=>exact ⟨[],rfl,by simp,by simp[a4],by simp,by simp[a4],List.nodup_nil⟩
 | cons c r ih=>
  have hc:=b5 c nid0 nid;have _ez:=c.size_pos;have hfk:a4 (c :: r) [] nid0 nid =((rtreeToParAux c nid0 nid).1 ++ (a4 r [] (nid0+c.size) nid).1,(a4 r [] (nid0+c.size) nid).2):=by simp only[a4,List.foldl_cons,List.nil_append];have _fg:=j6 r (rtreeToParAux c nid0 nid).1 (rtreeToParAux c nid0 nid).2 nid;simp only[a4,hc.2.1] at _fg ⊢;exact _fg
  obtain ⟨rs,hrmap,hrslice,hrroot,hrdisj,hrcov,hrnd⟩:=ih (nid0+c.size) (by omega)
  refine ⟨(nid0,c) :: rs,by simp[hrmap],?_,?_,?_,?_,?_⟩
  . intro s x hx
    rw[hfk];simp only[List.length_append,hc.1];rcases List.mem_cons.mp hx with ⟨rfl,rfl⟩|hxr
    . refine ⟨le_rfl,by omega,fun j hj=>by simp[List.getElem?_append_left (by omega:j < (rtreeToParAux c nid0 nid).1.length)]⟩
    . obtain ⟨h1,h2,h3⟩:=hrslice s x hxr
      refine ⟨by omega,by omega,fun j hj=> ?_⟩
      rw[List.getElem?_append_right (by omega:(rtreeToParAux c nid0 nid).1.length<=s-nid0+j)]
      simpa [hc.1,show s-nid0+j-c.size=s-(nid0+c.size)+j by omega] using h3 j hj
  . intro j hj
    rw[hfk] at hj ⊢;simp only[List.length_append,hc.1] at hj;by_cases hjc:j < c.size
    . rw[List.getElem?_append_left (by omega)]
      constructor
      . intro heq
        by_cases hj0:j=0
        . exact ⟨nid0,c,by simp,by omega⟩
        . obtain ⟨p,hp,h1,_⟩:=hc.2.2.2 j (by omega) hjc
          rw[hp] at heq;have:=(Prod.mk.inj (Option.some.inj (Option.some.inj heq))).1;omega
      . rintro ⟨s,x,hsx,hsj⟩
        rcases List.mem_cons.mp hsx with ⟨rfl,rfl⟩|hxr
        . have hj0:j=0:=by omega
          subst hj0;simpa [show nid ≠ nid0 by omega] using hc.2.2.1
        . obtain ⟨h1,_,_⟩:=hrslice s x hxr;omega
    . rw[List.getElem?_append_right (by omega)]
      have hj':j-c.size < (a4 r [] (nid0+c.size) nid).1.length:=by omega
      rw[show j-(rtreeToParAux c nid0 nid).1.length=j-c.size by rw[hc.1],hrroot (j-c.size) hj']
      constructor
      . rintro ⟨s,x,hxr,hsj⟩;exact ⟨s,x,List.mem_cons_of_mem _ hxr,by have:=(hrslice s x hxr).1;omega⟩
      . rintro ⟨s,x,hsx,hsj⟩
        rcases List.mem_cons.mp hsx with ⟨rfl,rfl⟩|hxr
        . omega
        . have:=(hrslice s x hxr).1;exact ⟨s,x,hxr,by omega⟩
  . intro s₁ x₁ s₂ x₂ h1 h2 hne
    rcases List.mem_cons.mp h1 with ⟨rfl,rfl⟩|hr1 <;> rcases List.mem_cons.mp h2 with ⟨rfl,rfl⟩|hr2
    . exact (hne.elim (fun h=>h rfl) (fun h=>h rfl)).elim
    . left;exact (hrslice s₂ x₂ hr2).1
    . right;exact (hrslice s₁ x₁ hr1).1
    . exact hrdisj s₁ x₁ s₂ x₂ hr1 hr2 hne
  . intro j hj
    rw[hfk] at hj ⊢;simp only[List.length_append,hc.1] at hj;by_cases hjc:j < c.size
    . exact ⟨nid0,c,by simp,by omega,by omega,by simp[List.getElem?_append_left (by omega:j < (rtreeToParAux c nid0 nid).1.length)]⟩
    . obtain ⟨s,x,hxr,h1,h2,h3⟩:=hrcov (j-c.size) (by omega)
      refine ⟨s,x,List.mem_cons_of_mem _ hxr,by omega,by omega,?_⟩
      rw[List.getElem?_append_right (by omega:(rtreeToParAux c nid0 nid).1.length<=j),hc.1]
      simpa [show nid0+c.size+(j-c.size)-s=nid0+j-s by omega] using h3
  . refine List.nodup_cons.mpr ⟨fun h=>by have:=(hrslice nid0 c h).1;omega,hrnd⟩
lemma el:∀ (t:af) (par:List (Option (Nat × Bool)))
 (fuel nid parId excl:Nat),t.size<=fuel ->parId<=nid ->(parId=nid->excl=par.length\/excl=nid)->(parId < nid->excl=parId)->nid+t.size<=par.length->(∀ j < t.size,par[nid+j]?=(rtreeToParAux t nid parId).1[j]?)->(∀ v < par.length,(v < nid\/nid+t.size<=v)->match par[v]? with|some (some (p,_))=>p < nid\/nid+t.size<=p|_=>True)->bw par.length par fuel excl nid=t.norm
 | .node cs,par,fuel,nid,parId,excl,hsz,hpar,hex0,hexl,hlen,hmatch,hout=>by
  cases fuel with
  | zero=>have:=(af.node cs).size_pos;omega
  | succ f=>
   have zp:(a4 cs [] (nid+1) nid).1.length=(cs.map af.size).sum:=by have hs:=b5 (.node cs) nid parId;rw[bs] at hs;have h1:((if parId=nid then none else some (parId,true)) :: (a4 cs [] (nid+1) nid).1).length=(af.node cs).size:=hs.1;rw[List.length_cons,af.size_node_eq] at h1;omega
   obtain ⟨slices,hsmap,hsslice,hsroot,hsdisj,hscov,hsnd⟩:=i8 cs nid (nid+1) (by omega)
   have qf:par[nid]?=some (if parId=nid then none else some (parId,true)):=by
    have h0:=b5 (.node cs) nid parId;rw[bs] at h0;have hm:=hmatch 0 (af.node cs).size_pos;rw[show nid+0=nid by omega] at hm
    exact hm.trans h0.2.2.1
   have vj:∀ s c,(s,c) ∈ slices->bw par.length par f nid s=c.norm:=by
    intro s c hsc;obtain ⟨hs1,hs2,hs3⟩:=hsslice s c hsc;have q8:c ∈ cs:=hsmap ▸ List.mem_map_of_mem hsc;have _e6:c.size<=f:=by
     have:=List.single_le_sum (fun x _=>Nat.zero_le x) c.size (List.mem_map_of_mem q8)
     rw[af.size_node_eq] at hsz;omega
    have xv:∀ j < c.size,par[s+j]?=(rtreeToParAux c s nid).1[j]?:=by
     intro j hj;have hm:=hmatch (s-nid+j) (by rw[af.size_node_eq];omega)
     rw[show nid+(s-nid+j)=s+j by omega] at hm
     rw[hm,bs];change ((if parId=nid then none else some (parId,true)) :: (a4 cs [] (nid+1) nid).1)[s-nid+j]?=_;rw[show s-nid+j=(s-(nid+1)+j)+1 by omega,List.getElem?_cons_succ]
     exact hs3 j hj
    have _ck:∀ v < par.length,(v < s\/s+c.size<=v)->match par[v]? with|some (some (p,_))=>p < s\/s+c.size<=p|_=>True:=by
     intro v hv hvo;by_cases hv_in:nid < v/\v < nid+(af.node cs).size
     . have hjv:v-(nid+1) < (a4 cs [] (nid+1) nid).1.length:=by rw[af.size_node_eq] at hv_in;omega
       have n1:par[v]?=(a4 cs [] (nid+1) nid).1[v-(nid+1)]?:=by
        have hm:=hmatch (v-nid) (by omega)
        rw[show nid+(v-nid)=v by omega,bs] at hm
        dsimp only at hm;rw[show v-nid=(v-(nid+1))+1 by omega,List.getElem?_cons_succ] at hm
        exact hm
       rw[n1];obtain ⟨s',c',hsc',hv1,hv2,hcv⟩:=hscov (v-(nid+1)) hjv;have _bt:s' ≠ s\/c' ≠ c:=by by_contra hboth;push Not at hboth;rcases hboth with ⟨rfl,rfl⟩;omega
       have hd:=hsdisj s' c' s c hsc' hsc _bt;rw[show nid+1+(v-(nid+1))=v by omega] at hv1 hv2 hcv
       rw[hcv];have hsp:=b5 c' s' nid;by_cases hvs:v=s'
       . rw[hvs,show s'-s'=0 by omega,hsp.2.2.1]
         split_ifs <;> simp;exact Or.inl (by omega)
       . obtain ⟨p,hp,hp1,hp2⟩:=hsp.2.2.2 (v-s') (by omega) (by omega)
         rw[hp];dsimp only;omega
     . by_cases hvn:v=nid
       . subst hvn;rw[qf];split_ifs <;> simp;left;omega
       . have:=hout v hv (by omega)
         cases hpv:par[v]? with
         | none=>simp
         | some opt=>cases opt with
          | none=>simp
          | some pd=>rcases pd with ⟨p,d⟩;simp[hpv] at this;rw[af.size_node_eq] at this;rcases this with h|h <;> (have:=c.size_pos;rw[zp] at hs2;omega)
    have:sizeOf c < sizeOf (af.node cs):=by have:=List.sizeOf_lt_of_mem q8;simp;omega
    exact el c par f s nid nid _e6 (by omega) (fun h=>by omega) (fun _=>rfl)
     (by rw[af.size_node_eq] at hlen;omega) xv _ck
   simp only[bw,af.norm];congr 1;have u4:((List.range par.length).filter fun v=>
    v != excl &&
    ((match par[v]? with|some (some (p,_))=>p == nid|_=>false) ||
     (match par[nid]? with|some (some (p,_))=>p == v|_=>false))).Perm
    (slices.map Prod.fst):=by
    have vx:(slices.map Prod.fst).Nodup:=by
     refine List.Nodup.map_on ?_ hsnd;intro ⟨s₁,c₁⟩ h1 ⟨s₂,c₂⟩ h2 heq;dsimp only at heq;subst heq
     by_contra hne
     have:=hsdisj s₁ c₁ s₁ c₂ h1 h2 (by by_cases h:c₁=c₂;exact (hne (by subst h;rfl)).elim;exact Or.inr h)
     have:=c₁.size_pos;have:=c₂.size_pos;omega
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) vx).mpr fun v=> ?_
    simp only[List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,List.mem_map];constructor
    . rintro ⟨hv,hne,h1|h2⟩
      . by_cases hvin:nid < v/\v < nid+(af.node cs).size
        . have n1:par[v]?=(a4 cs [] (nid+1) nid).1[v-(nid+1)]?:=by
           have hm:=hmatch (v-nid) (by omega)
           rw[show nid+(v-nid)=v by omega,bs] at hm
           dsimp only at hm;rw[show v-nid=(v-(nid+1))+1 by omega,List.getElem?_cons_succ] at hm
           exact hm
          rw[n1] at h1;cases hopt:(a4 cs [] (nid+1) nid).1[v-(nid+1)]? with
          | none=>simp[hopt] at h1
          | some o=>cases o with
           | none=>simp[hopt] at h1
           | some pd=>
            rcases pd with ⟨p,d⟩;simp only[hopt,beq_iff_eq] at h1;have hd:d=true:=by
             have hsp:=(b5 (.node cs) nid parId).2.2.2 (v-nid) (by omega) (by omega)
             obtain ⟨p',hp',_,_⟩:=hsp;rw[show v-nid=(v-(nid+1))+1 by omega,List.getElem?_cons_succ] at hp'
             have _g1:par[v]?=(a4 cs [] (nid+1) nid).1[v-(nid+1)]?:=by
              have hm:=hmatch (v-nid) (by omega)
              rw[show nid+(v-nid)=v by omega,bs] at hm
              rw[show v-nid=(v-(nid+1))+1 by omega,List.getElem?_cons_succ] at hm
              exact hm
             have hfl:(a4 cs [] (nid+1) nid).1=(rtreeToParList cs (nid+1) nid).1:=by simpa [a4,List.nil_append] using congrArg Prod.fst (ff cs [] (nid+1) nid)
             exact (Prod.mk.inj (Option.some.inj (Option.some.inj (hopt.symm.trans (by rw[hfl];exact hp'))))).2
            subst hd;obtain ⟨s,c,hsc,hsj⟩:=(hsroot (v-(nid+1)) (by rw[af.size_node_eq] at hvin;omega)).mp (by rwa [h1] at hopt)
            exact ⟨(s,c),hsc,by have:=(hsslice s c hsc).1;omega⟩
        . by_cases hvn:v=nid
          . rw[hvn,qf] at h1;split_ifs at h1;simp at h1;omega
          . have:=hout v hv (by omega)
            cases hpv:par[v]? with
            | none=>simp[hpv] at h1
            | some o=>cases o with
             | none=>simp[hpv] at h1
             | some pd=>rcases pd with ⟨p,d⟩;simp[hpv] at h1 this;rcases h1 with ⟨rfl,_⟩;rw[af.size_node_eq] at this;rcases this with h|h <;> omega
      . rw[qf] at h2
        by_cases om:parId=nid
        . simp[om] at h2
        . simp[om] at h2
          exact (hne (h2.symm.trans (hexl (lt_of_le_of_ne hpar om)).symm)).elim
    . rintro ⟨⟨s,c⟩,hsc,rfl⟩
      obtain ⟨hs1,hs2,_⟩:=hsslice s c hsc;have p6:s < par.length:=by have:=c.size_pos;rw[af.size_node_eq] at hlen;omega
      have n1:par[s]?=some (some (nid,true)):=by
       have hm:=hmatch (s-nid) (by have:=c.size_pos;rw[af.size_node_eq];omega)
       rw[show nid+(s-nid)=s by omega,bs] at hm
       dsimp only at hm;rw[show s-nid=(s-(nid+1))+1 by omega,List.getElem?_cons_succ] at hm
       exact hm.trans ((hsroot (s-(nid+1)) (by have:=c.size_pos;omega)).mpr ⟨s,c,hsc,rfl⟩)
      have _bu:s ≠ excl:=by
       by_cases om:parId=nid
       . rcases hex0 om with heq_e|heq_e <;> omega
       . rw[hexl (lt_of_le_of_ne hpar om)];omega
      exact ⟨p6,_bu,Or.inl (by simp[n1])⟩
   have sr:=u4.map (fun v=>bw par.length par f nid v)
   simp only[List.map_map] at sr;have _ci:slices.map (fun sc=>bw par.length par f nid sc.1) =slices.map (fun sc=>sc.2.norm):=
    List.map_congr_left fun ⟨s,c⟩ hsc=>vj s c hsc
   have vz:slices.map (fun sc=>sc.2.norm)=cs.map af.norm:=by rw[<-hsmap,List.map_map];rfl
   refine ez (sr.trans ?_);rw[show List.map ((fun v=>bw par.length par f nid v) ∘ Prod.fst) slices =slices.map (fun sc=>bw par.length par f nid sc.1) from rfl,_ci,vz]
private noncomputable def ac {n:Nat} (T:SimpleGraph (Fin n)) (parent:Option (Fin n)) (u:Fin n) :Finset (Fin n):=
 univ.filter fun v=>∃ p:T.Walk u v,∀ x,parent=some x->x ∉ p.support
private noncomputable def bl {n:Nat} (T:SimpleGraph (Fin n)) (r c:Fin n):Finset (Fin n):=
 ac T (some r) c
lemma cr {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree) (r:Fin n) :ac T none r=univ:=by ext v;simp only[ac,mem_filter,mem_univ,true_and,iff_true];obtain ⟨p,_⟩:=hT.existsUnique_path r v;exact ⟨p,fun _ h=>by cases h⟩
lemma al {n:Nat} {T:SimpleGraph (Fin n)} {parent:Option (Fin n)} {u:Fin n}
 (h:parent ≠ some u):u ∈ ac T parent u:=by
 simp only[ac,mem_filter,mem_univ,true_and];exact ⟨Walk.nil,fun x hx=>by
  simp only[Walk.support_nil,List.mem_singleton];intro heq;exact h (hx.trans (congrArg some heq))⟩
lemma ba {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree)
 {parent:Option (Fin n)} {u:Fin n}
 (pg:∀ x,parent=some x->T.Adj x u) :let C:=univ.filter fun v:Fin n=>T.Adj u v/\some v ≠ parent
 (∀ v ∈ C,u ∉ ac T (some u) v) /\(∀ v₁ ∈ C,∀ v₂ ∈ C,v₁ ≠ v₂->Disjoint (ac T (some u) v₁) (ac T (some u) v₂)) /\(ac T parent u=insert u (C.biUnion fun v=>ac T (some u) v)) /\(∀ v₁ ∈ C,∀ v₂ ∈ C,v₁ ≠ v₂->∀ w₁ ∈ ac T (some u) v₁,∀ w₂ ∈ ac T (some u) v₂,¬ T.Adj w₁ w₂) /\(∀ v ∈ C,∀ w ∈ ac T (some u) v,T.Adj u w↔w=v):=by
 intro C;have _ah:parent ≠ some u:=by intro h;exact T.loopless.irrefl u (pg u h)
 have nv:∀ v (hv:v ∈ C),∀ w ∈ ac T (some u) v,∃ q:T.Walk v w,u ∉ q.support/\(∀ x,parent=some x->x ∉ q.support) /\(Walk.cons (mem_filter.mp hv).2.1 q).IsPath:=by
  intro v hv w hw;have ⟨huv,_aw⟩:=(mem_filter.mp hv).2;simp only[ac,mem_filter,mem_univ,true_and] at hw;obtain ⟨q,huq⟩:=hw;let q':=q.bypass;have _az:u ∉ q'.support:=fun h=>huq u rfl (q.support_bypass_subset_support h)
  have t2:(Walk.cons huv q').IsPath:=
   Walk.IsPath.cons q.bypass_isPath _az
  refine ⟨q',_az,?_,t2⟩;intro x hpx hxq';have hxu:T.Adj x u:=pg x hpx;let q1:=(q'.takeUntil x hxq').bypass;have _f2:u ∉ q1.support:=fun h=>
   _az (q'.support_takeUntil_subset_support hxq' (Walk.support_bypass_subset_support _ h))
  have hp1:(Walk.cons huv q1).IsPath:=
   Walk.IsPath.cons (q'.takeUntil x hxq').bypass_isPath _f2
  have hp2:(Walk.cons hxu.symm Walk.nil).IsPath:=
   Walk.IsPath.cons Walk.IsPath.nil (by simp[hxu.ne.symm])
  have m7:(Walk.cons huv q1)=(Walk.cons hxu.symm Walk.nil):=
   (hT.existsUnique_path u x).unique hp1 hp2
  have hlen:=congrArg Walk.length m7;simp only[Walk.length_cons,Walk.length_nil] at hlen;have hq0:q1.length=0:=by omega
  exact _aw (by rw[hpx,Walk.eq_of_length_eq_zero hq0])
 have pu:∀ v ∈ C,u ∉ ac T (some u) v:=by intro v _ hu;simp only[ac,mem_filter,mem_univ,true_and] at hu;obtain ⟨p,hp⟩:=hu;exact hp u rfl p.end_mem_support
 have nz:∀ v₁ ∈ C,∀ v₂ ∈ C,v₁ ≠ v₂->Disjoint (ac T (some u) v₁) (ac T (some u) v₂):=by
  intro v₁ hv₁ v₂ hv₂ hne;rw[Finset.disjoint_left];intro w hw₁ hw₂;obtain ⟨q₁,_,_,hp₁⟩:=nv v₁ hv₁ w hw₁;obtain ⟨q₂,_,_,hp₂⟩:=nv v₂ hv₂ w hw₂;have m7:=(hT.existsUnique_path u w).unique hp₁ hp₂;have:v₁=v₂:=by
   have _a3:=congrArg (fun p=>p.support.getD 1 u) m7
   simpa using _a3
  exact hne this
 have nh:ac T parent u=insert u (C.biUnion fun v=>ac T (some u) v):=by
  ext w;constructor
  . intro hw
    by_cases hwu:w=u
    . subst hwu;simp
    . simp only[ac,mem_filter,mem_univ,true_and] at hw
      obtain ⟨p,hp⟩:=hw;let p':=p.bypass;have _du:∀ x,parent=some x->x ∉ p'.support:=fun x hx h=>
       hp x hx (p.support_bypass_subset_support h)
      cases hp'_eq:p' with
      | nil=>exact (hwu rfl).elim
      | cons huv q=>
       rename_i v
       have _aw:some v ≠ parent:=by intro h;exact _du v h.symm (by rw[hp'_eq];simp[q.start_mem_support])
       have hvC:v ∈ C:=mem_filter.mpr ⟨mem_univ v,huv,_aw⟩;have huq:u ∉ q.support:=fun h=>by
        have hnd:=p.bypass_isPath.support_nodup;change p'.support.Nodup at hnd;rw[hp'_eq,Walk.support_cons,List.nodup_cons] at hnd;exact hnd.1 h
       refine mem_insert_of_mem (mem_biUnion.mpr ⟨v,hvC,?_⟩);simp only[ac,mem_filter,mem_univ,true_and];exact ⟨q,fun x hx=>by cases hx;exact huq⟩
  . intro hw
    rcases mem_insert.mp hw with rfl|nc
    . exact al _ah
    . obtain ⟨v,hvC,hwv⟩:=mem_biUnion.mp nc
      obtain ⟨q,_,hxq,_⟩:=nv v hvC w hwv;simp only[ac,mem_filter,mem_univ,true_and];exact ⟨Walk.cons (mem_filter.mp hvC).2.1 q,fun x hx hmem'=>by
       simp only[Walk.support_cons,List.mem_cons] at hmem';rcases hmem' with rfl|hq
       . exact _ah hx
       . exact hxq x hx hq⟩
 have u3:∀ v₁ ∈ C,∀ v₂ ∈ C,v₁ ≠ v₂->∀ w₁ ∈ ac T (some u) v₁,∀ w₂ ∈ ac T (some u) v₂,¬ T.Adj w₁ w₂:=by
  intro v₁ hv₁ v₂ hv₂ hne w₁ hw₁ w₂ hw₂ n5;obtain ⟨q₁,hu₁,_,hp₁⟩:=nv v₁ hv₁ w₁ hw₁;obtain ⟨q₂,hu₂,_,hp₂⟩:=nv v₂ hv₂ w₂ hw₂;have wl:∀ x ∈ q₁.support,x ∉ q₂.support:=by
   intro x hx1 hx2;have h1:x ∈ ac T (some u) v₁:=by simp only[ac,mem_filter,mem_univ,true_and];exact ⟨q₁.takeUntil x hx1,fun y hy h=>by cases hy;exact hu₁ (q₁.support_takeUntil_subset_support hx1 h)⟩
   have h2:x ∈ ac T (some u) v₂:=by simp only[ac,mem_filter,mem_univ,true_and];exact ⟨q₂.takeUntil x hx2,fun y hy h=>by cases hy;exact hu₂ (q₂.support_takeUntil_subset_support hx2 h)⟩
   exact Finset.disjoint_left.mp (nz v₁ hv₁ v₂ hv₂ hne) h1 h2
  have y9:(Walk.cons (mem_filter.mp hv₁).2.1 (q₁.concat n5)).IsPath:=by
   rw[Walk.isPath_def,Walk.support_cons,Walk.support_concat];refine List.nodup_cons.mpr ⟨?_,?_⟩
   . intro h
     rcases List.mem_append.mp h with h1|h2
     . exact hu₁ h1
     . exact pu v₂ hv₂ (List.mem_singleton.mp h2 ▸ hw₂)
   . rw[List.nodup_append]
     refine ⟨(List.nodup_cons.mp hp₁.support_nodup).2,List.nodup_singleton _,?_⟩;intro a ha b hb heq;subst heq;exact wl a ha (by rw[List.mem_singleton.mp hb];exact q₂.end_mem_support)
  have m7:Walk.cons (mem_filter.mp hv₁).2.1 (q₁.concat n5)=Walk.cons (mem_filter.mp hv₂).2.1 q₂:=
   (hT.existsUnique_path u w₂).unique y9 hp₂
  have:v₁=v₂:=by
   have _a3:=congrArg (fun p=>p.support.getD 1 u) m7
   simpa using _a3
  exact hne this
 have ws:∀ v ∈ C,∀ w ∈ ac T (some u) v,T.Adj u w↔w=v:=by
  intro v hv w hw;constructor
  . intro huw
    obtain ⟨q,huq,_,hpq⟩:=nv v hv w hw;have h1:(Walk.cons huw Walk.nil).IsPath:=
     Walk.IsPath.cons Walk.IsPath.nil (by simp[huw.ne])
    have m7:Walk.cons (mem_filter.mp hv).2.1 q=Walk.cons huw Walk.nil:=
     (hT.existsUnique_path u w).unique hpq h1
    have hlen:=congrArg Walk.length m7;simp only[Walk.length_cons,Walk.length_nil] at hlen;exact (Walk.eq_of_length_eq_zero (by omega:q.length=0)).symm
  . rintro rfl;exact (mem_filter.mp hv).2.1
 exact ⟨pu,nz,nh,u3,ws⟩
private noncomputable def ad {n:Nat} (T:SimpleGraph (Fin n)) :Nat->Option (Fin n)->Fin n->af
 | 0,_,_=>.node []
 | fuel+1,parent,u=>
  let _ar:List (Fin n):=(univ.filter fun v=>T.Adj u v/\some v ≠ parent).toList
  .node (cc (_ar.map fun v=>ad T fuel (some u) v))
lemma cv {n:Nat} (par:List (Option (Nat × Bool)))
 (hv:bd n par=true) :∀ (fuel parent:Nat) (u:Fin n),bw n par fuel parent u.val =ad (au (aa (am par))) fuel
  (if h:parent < n then some ⟨parent,h⟩ else none) u:=by
 intro fuel;induction fuel with
 | zero=>intro _ _;rfl
 | succ f ih=>
  intro parent u;simp only[bw,ad];congr 1;set T:=au (aa (am par));have sm:∀ v:Fin n,(v.val != parent &&
   ((match par[v.val]? with|some (some (p,_))=>p == u.val|_=>false) ||
    (match par[u.val]? with|some (some (p,_))=>p == v.val|_=>false)))=true ↔T.Adj u v/\some v ≠ (if h:parent < n then some ⟨parent,h⟩ else none):=by
   intro v;have _dx:(v.val != parent)=true ↔some v ≠ (if h:parent < n then some ⟨parent,h⟩ else none):=by
    split_ifs with hp
    . simp[Fin.ext_iff]
    . simp only[bne_iff_ne,ne_eq,reduceCtorEq,not_false_eq_true,iff_true]
      intro h;exact hp (h ▸ v.isLt)
   have qp:((match par[v.val]? with|some (some (p,_))=>p == u.val|_=>false) ||
    (match par[u.val]? with|some (some (p,_))=>p == v.val|_=>false))=true ↔T.Adj u v:=by
    have h1:∀ (a b:Fin n),(match par[b.val]? with|some (some (p,_))=>p == a.val|_=>false)=true ↔∃ d,am (n:=n) par b=some (a,d):=by
     intro a b;simp only[bd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at hv;unfold am;cases hp:par[b.val]? with
     | none=>simp
     | some opt=>cases opt with
      | none=>simp
      | some pd=>
       rcases pd with ⟨p,d⟩;have hlt:=hv.2 b.val b.isLt;simp only[hp,decide_eq_true_eq] at hlt;have hpn:p < n:=lt_trans hlt b.isLt;simp[hpn,Fin.ext_iff]
    simp only[Bool.or_eq_true,h1];constructor
    . rintro (⟨d,hd⟩|⟨d,hd⟩)
      . have hlt:=dl hv v u d hd
        refine ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hlt),?_⟩;cases d
        . exact Or.inr (Or.inr hd)
        . exact Or.inl (Or.inl hd)
      . have hlt:=dl hv u v d hd
        refine ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hlt).symm,?_⟩;cases d
        . exact Or.inl (Or.inr hd)
        . exact Or.inr (Or.inl hd)
    . rintro ⟨_,(h|h)|(h|h)⟩
      . exact Or.inl ⟨true,h⟩
      . exact Or.inr ⟨false,h⟩
      . exact Or.inr ⟨true,h⟩
      . exact Or.inl ⟨false,h⟩
   simp[Bool.and_eq_true,_dx,qp,and_comm]
  refine ez ?_;have uz:(((List.range n).filter fun v=>
   v != parent &&
   ((match par[v]? with|some (some (p,_))=>p == u.val|_=>false) ||
    (match par[u.val]? with|some (some (p,_))=>p == v|_=>false)))).Perm
   (((univ.filter fun v:Fin n=>
    T.Adj u v/\some v ≠ (if h:parent < n then some ⟨parent,h⟩ else none)).toList).map Fin.val):=by
   refine List.perm_ext_iff_of_nodup
    (List.nodup_range.filter _)
    ((nodup_toList _).map Fin.val_injective) |>.mpr ?_
   intro x;simp only[List.mem_filter,List.mem_range,List.mem_map,mem_toList,mem_filter,mem_univ,true_and];constructor
   . rintro ⟨hx,hpred⟩
     exact ⟨⟨x,hx⟩,(sm ⟨x,hx⟩).mp hpred,rfl⟩
   . rintro ⟨v,hv',rfl⟩
     exact ⟨v.isLt,(sm v).mpr hv'⟩
  have sr:=uz.map (fun v=>bw n par f u.val v)
  simp only[List.map_map] at sr;refine sr.trans (List.Perm.of_eq ?_);exact List.map_congr_left fun v _=>by simpa [u.isLt] using ih u.val v
lemma bp {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree) :∀ (fuel:Nat) (parent:Option (Fin n)) (u:Fin n),(∀ x,parent=some x->T.Adj x u)->(ac T parent u).card<=fuel ->(ad T fuel parent u).size=(ac T parent u).card:=by
 intro fuel;induction fuel with
 | zero=>
  intro parent u hpar hle;have hne:parent ≠ some u:=fun h=>T.loopless.irrefl u (hpar u h)
  have nl:0 < (ac T parent u).card:=card_pos.mpr ⟨u,al hne⟩;omega
 | succ f ih=>
  intro parent u hpar hle;obtain ⟨pu,nz,nh,_,_⟩:=ba hT hpar;set C:=univ.filter fun v:Fin n=>T.Adj u v/\some v ≠ parent
  have nq:(ac T parent u).card=1+∑ v ∈ C,(ac T (some u) v).card:=by
   rw[nh,card_insert_of_notMem,card_biUnion]
   . omega
   . intro v₁ hv₁ v₂ hv₂ hne;exact nz v₁ hv₁ v₂ hv₂ hne
   . intro nc
     obtain ⟨v,hv,huv⟩:=mem_biUnion.mp nc;exact pu v hv huv
  simp only[ad,af.size_node_eq];have og:((cc (C.toList.map fun v=>ad T f (some u) v)).map af.size).Perm
   ((C.toList.map fun v=>(ad T f (some u) v).size)):=by
   have hp:=(br (C.toList.map fun v=>ad T f (some u) v)).map af.size
   rwa [List.map_map] at hp
  rw[og.sum_eq,nq];congr 1;have _a6:(C.toList.map fun v=>(ad T f (some u) v).size).sum =∑ v ∈ C,(ad T f (some u) v).size:=
   sum_map_toList C (fun v=>(ad T f (some u) v).size)
  rw[_a6];refine sum_congr rfl fun v hv=> ?_
  have _da:(ac T (some u) v).card<=f:=by
   have ud:=single_le_sum (fun x _=>Nat.zero_le (ac T (some u) x).card) hv
   omega
  exact ih (some u) v (fun x hx=>by cases hx;exact (mem_filter.mp hv).2.1) _da
lemma bk {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree) :∀ (f₁ f₂:Nat) (parent:Option (Fin n)) (u:Fin n),(∀ x,parent=some x->T.Adj x u)->(ac T parent u).card<=f₁->(ac T parent u).card<=f₂->ad T f₁ parent u=ad T f₂ parent u:=by
 intro f₁;induction f₁ with
 | zero=>
  intro f₂ parent u hpar h1 _;have hne:parent ≠ some u:=fun h=>T.loopless.irrefl u (hpar u h)
  have nl:0 < (ac T parent u).card:=card_pos.mpr ⟨u,al hne⟩;omega
 | succ f₁' ih=>
  intro f₂ parent u hpar h1 h2;cases f₂ with
  | zero=>
   have hne:parent ≠ some u:=fun h=>T.loopless.irrefl u (hpar u h)
   have nl:0 < (ac T parent u).card:=card_pos.mpr ⟨u,al hne⟩;omega
  | succ f₂'=>
   obtain ⟨pu,nz,nh,_,_⟩:=ba hT hpar;set C:=univ.filter fun v:Fin n=>T.Adj u v/\some v ≠ parent
   have nq:(ac T parent u).card=1+∑ v ∈ C,(ac T (some u) v).card:=by
    rw[nh,card_insert_of_notMem,card_biUnion]
    . omega
    . intro v₁ hv₁ v₂ hv₂ hne;exact nz v₁ hv₁ v₂ hv₂ hne
    . intro nc;obtain ⟨v,hv,huv⟩:=mem_biUnion.mp nc;exact pu v hv huv
   simp only[ad];congr 2;refine List.map_congr_left fun v hv=> ?_
   have hvC:v ∈ C:=mem_toList.mp hv;have ud:=single_le_sum (fun x _=>Nat.zero_le (ac T (some u) x).card) hvC
   exact ih f₂' (some u) v (fun x hx=>by cases hx;exact (mem_filter.mp hvC).2.1)
    (by omega) (by omega)
lemma fr {α β:Type*} (l₁:List α) (l₂:List β)
 (f₁:α->af) (f₂:β->af)
 (heq:cc (l₁.map f₁)=cc (l₂.map f₂)) :∃ (hl:l₁.length=l₂.length) (σ:Fin l₁.length ≃ Fin l₂.length),∀ i:Fin l₁.length,f₁ (l₁[i])=f₂ (l₂[σ i]):=by
 have og:(l₁.map f₁).Perm (l₂.map f₂):=
  (br _).symm.trans (heq ▸ br _)
 have hlen:l₁.length=l₂.length:=by simpa using og.length_eq
 suffices qo:∀ (xs:List af) (ys:List af),xs.Perm ys->∃ σ:Fin xs.length ≃ Fin ys.length,∀ i:Fin xs.length,xs[i]=ys[σ i] by obtain ⟨σ,hσ⟩:=qo (l₁.map f₁) (l₂.map f₂) og;refine ⟨hlen,(finCongr (by simp:l₁.length=(l₁.map f₁).length)).trans (σ.trans (finCongr (by simp:(l₂.map f₂).length=l₂.length))),fun i=>by simpa using hσ (finCongr (by simp) i)⟩
 intro xs ys hp;induction hp with
 | nil=>exact ⟨Equiv.refl _,fun i=>i.elim0⟩
 | cons x _ ih=>
  obtain ⟨σ,hσ⟩:=ih;refine ⟨{ 
   toFun:=Fin.cases 0 (fun j=>(σ j).succ)
   invFun:=Fin.cases 0 (fun j=>(σ.symm j).succ)
   left_inv:=fun i=>Fin.cases rfl (fun j=>by simp) i
   right_inv:=fun i=>Fin.cases rfl (fun j=>by simp) i },fun i=>Fin.cases rfl (fun j=>by simpa using hσ j) i⟩
 | swap x y l=>
  refine ⟨Equiv.swap ⟨0,by simp⟩ ⟨1,by simp⟩,fun i=> ?_⟩
  cases i using Fin.cases with
  | zero=>simp[Equiv.swap_apply_left]
  | succ j=>
   cases j using Fin.cases with
   | zero=>simp[Equiv.swap_apply_right]
   | succ k=>
    have h1:k.succ.succ ≠ (⟨0,by simp⟩:Fin (y :: x :: l).length):=by simp[Fin.ext_iff]
    have h2:k.succ.succ ≠ (⟨1,by simp⟩:Fin (y :: x :: l).length):=by simp[Fin.ext_iff]
    have hsw:(Equiv.swap (⟨0,by simp⟩:Fin (y :: x :: l).length) ⟨1,by simp⟩) k.succ.succ=k.succ.succ:=
     Equiv.swap_apply_of_ne_of_ne h1 h2
    change (y :: x :: l)[k.succ.succ.val]=(x :: y :: l)[((Equiv.swap (⟨0,by simp⟩:Fin (y :: x :: l).length) ⟨1,by simp⟩) k.succ.succ).val]
    rw[hsw];rfl
 | trans _ _ ih₁ ih₂=>
  obtain ⟨σ₁,h₁⟩:=ih₁;obtain ⟨σ₂,h₂⟩:=ih₂;exact ⟨σ₁.trans σ₂,fun i=>(h₁ i).trans (h₂ (σ₁ i))⟩
private noncomputable def fq {α β:Type} {S₁:Finset α} {S₂:Finset β}
 {u₁:α} {u₂:β} (hu₁:u₁ ∈ S₁) (hu₂:u₂ ∈ S₂)
 {k₁ k₂:Nat} (A₁:Fin k₁->Finset α) (A₂:Fin k₂->Finset β)
 (σ:Fin k₁ ≃ Fin k₂)
 (ec:∀ i:Fin k₁,{x // x ∈ A₁ i} ≃ {y // y ∈ A₂ (σ i)})
 (nd₁:∀ i,A₁ i ⊆ S₁) (nd₂:∀ j,A₂ j ⊆ S₂)
 (hnu₁:∀ i,u₁ ∉ A₁ i) (hnu₂:∀ j,u₂ ∉ A₂ j)
 (m7₁:∀ x ∈ S₁,x=u₁\/∃! i,x ∈ A₁ i)
 (m7₂:∀ y ∈ S₂,y=u₂\/∃! j,y ∈ A₂ j) :{x // x ∈ S₁} ≃ {y // y ∈ S₂}:=
 let fwd:{x // x ∈ S₁}->{y // y ∈ S₂}:=fun a=>
  if ha:a.val=u₁ then ⟨u₂,hu₂⟩
  else
   let hex:=(m7₁ a.val a.property).resolve_left ha;let i:=Classical.choose hex;let hi:=(Classical.choose_spec hex).1;let b:=ec i ⟨a.val,hi⟩
   ⟨b.val,nd₂ (σ i) b.property⟩
 let bwd:{y // y ∈ S₂}->{x // x ∈ S₁}:=fun b=>
  if hb:b.val=u₂ then ⟨u₁,hu₁⟩
  else
   let hex:=(m7₂ b.val b.property).resolve_left hb;let j:=Classical.choose hex;let hj:=(Classical.choose_spec hex).1;let i:=σ.symm j;let a:=(ec i).symm ⟨b.val,by rw[show σ i=j from Equiv.apply_symm_apply σ j];exact hj⟩
   ⟨a.val,nd₁ i a.property⟩
 have hfi:∀ (a:{x // x ∈ S₁}) (i:Fin k₁) (hi:a.val ∈ A₁ i),(fwd a).val=(ec i ⟨a.val,hi⟩).val:=fun a i hi=>by
  have hne:a.val ≠ u₁:=fun h=>hnu₁ i (h ▸ hi)
  dsimp only[fwd];rw[dif_neg hne];have _b6:Classical.choose ((m7₁ a.val a.property).resolve_left hne)=i:=
   ((Classical.choose_spec ((m7₁ a.val a.property).resolve_left hne)).2 i hi).symm
  cases _b6;rfl
 have hbj:∀ (b:{y // y ∈ S₂}) (j:Fin k₂) (hj:b.val ∈ A₂ j),(bwd b).val=((ec (σ.symm j)).symm ⟨b.val,by rw[Equiv.apply_symm_apply];exact hj⟩).val:=fun b j hj=>by
  have hne:b.val ≠ u₂:=fun h=>hnu₂ j (h ▸ hj)
  dsimp only[bwd];rw[dif_neg hne];have _b2:Classical.choose ((m7₂ b.val b.property).resolve_left hne)=j:=
   ((Classical.choose_spec ((m7₂ b.val b.property).resolve_left hne)).2 j hj).symm
  cases _b2;rfl
 { toFun:=fwd
   invFun:=bwd
   left_inv:=fun a=>Subtype.ext <| by
    rcases m7₁ a.val a.property with ha|⟨i,hi,_⟩
    . have h1:(fwd a).val=u₂:=by dsimp only[fwd];rw[dif_pos ha]
      dsimp only[bwd];rw[dif_pos h1];exact ha.symm
    . have hfv:=hfi a i hi
      have sn:(fwd a).val ∈ A₂ (σ i):=by rw[hfv];exact (ec i ⟨a.val,hi⟩).property
      rw[hbj (fwd a) (σ i) sn];have qo:∀ (i₂:Fin k₁) (hi₂:i₂=i) (hm:(fwd a).val ∈ A₂ (σ i₂)),((ec i₂).symm ⟨(fwd a).val,hm⟩).val=a.val:=by intro i₂ hi₂ hm;subst hi₂;have:(⟨(fwd a).val,hm⟩:{y // y ∈ A₂ (σ i₂)})=ec i₂ ⟨a.val,hi⟩:=Subtype.ext hfv;rw[this,Equiv.symm_apply_apply]
      exact qo (σ.symm (σ i)) (Equiv.symm_apply_apply σ i) _
   right_inv:=fun b=>Subtype.ext <| by
    rcases m7₂ b.val b.property with hb|⟨j,hj,_⟩
    . have h1:(bwd b).val=u₁:=by dsimp only[bwd];rw[dif_pos hb]
      dsimp only[fwd];rw[dif_pos h1];exact hb.symm
    . have hbv:=hbj b j hj
      have tt:b.val ∈ A₂ (σ (σ.symm j)):=by rw[Equiv.apply_symm_apply];exact hj
      have uh:(bwd b).val ∈ A₁ (σ.symm j):=by rw[hbv];exact ((ec (σ.symm j)).symm ⟨b.val,tt⟩).property
      rw[hfi (bwd b) (σ.symm j) uh];have:(⟨(bwd b).val,uh⟩:{x // x ∈ A₁ (σ.symm j)})=(ec (σ.symm j)).symm ⟨b.val,tt⟩:=Subtype.ext hbv;exact congrArg Subtype.val ((congrArg (ec (σ.symm j)) this).trans ((ec (σ.symm j)).apply_symm_apply ⟨b.val,tt⟩)) }
lemma j5 {α β:Type} {S₁:Finset α} {S₂:Finset β}
 {u₁:α} {u₂:β} (hu₁:u₁ ∈ S₁) (hu₂:u₂ ∈ S₂)
 {k₁ k₂:Nat} (A₁:Fin k₁->Finset α) (A₂:Fin k₂->Finset β)
 (σ:Fin k₁ ≃ Fin k₂) (ec:∀ i:Fin k₁,{x // x ∈ A₁ i} ≃ {y // y ∈ A₂ (σ i)})
 (nd₁ nd₂ hnu₁ hnu₂ m7₁ m7₂) :(fq hu₁ hu₂ A₁ A₂ σ ec nd₁ nd₂ hnu₁ hnu₂ m7₁ m7₂ ⟨u₁,hu₁⟩).val=u₂:=by
 unfold fq;simp only[Equiv.coe_fn_mk,dite_true]
lemma j2 {α β:Type} {S₁:Finset α} {S₂:Finset β}
 {u₁:α} {u₂:β} (hu₁:u₁ ∈ S₁) (hu₂:u₂ ∈ S₂)
 {k₁ k₂:Nat} (A₁:Fin k₁->Finset α) (A₂:Fin k₂->Finset β)
 (σ:Fin k₁ ≃ Fin k₂) (ec:∀ i:Fin k₁,{x // x ∈ A₁ i} ≃ {y // y ∈ A₂ (σ i)})
 (nd₁ nd₂ hnu₁ hnu₂ m7₁ m7₂) (a:{x // x ∈ S₁}) (i:Fin k₁) (hi:a.val ∈ A₁ i) :(fq hu₁ hu₂ A₁ A₂ σ ec nd₁ nd₂ hnu₁ hnu₂ m7₁ m7₂ a).val=(ec i ⟨a.val,hi⟩).val:=by
 have hne:a.val ≠ u₁:=fun h=>hnu₁ i (h ▸ hi)
 unfold fq;simp only[Equiv.coe_fn_mk,dif_neg hne];have _b6:Classical.choose ((m7₁ a.val a.property).resolve_left hne)=i:=
  ((Classical.choose_spec ((m7₁ a.val a.property).resolve_left hne)).2 i hi).symm
 cases _b6;rfl
lemma l2 {α:Type} {l:List α} (hnd:l.Nodup) {i j:Fin l.length}
 (h:l[i]=l[j]):i=j:=
 List.nodup_iff_injective_getElem.mp hnd h
theorem fd {n₁ n₂:Nat}
 {T₁:SimpleGraph (Fin n₁)} {T₂:SimpleGraph (Fin n₂)}
 (hT₁:T₁.IsTree) (hT₂:T₂.IsTree) :∀ (s:Nat) (p₁:Option (Fin n₁)) (u₁:Fin n₁) (p₂:Option (Fin n₂)) (u₂:Fin n₂)
  (hp₁:∀ x,p₁=some x->T₁.Adj x u₁)
  (hp₂:∀ x,p₂=some x->T₂.Adj x u₂),(ac T₁ p₁ u₁).card=s->(ac T₂ p₂ u₂).card=s->ad T₁ s p₁ u₁=ad T₂ s p₂ u₂->∃ e:↥(ac T₁ p₁ u₁) ≃ ↥(ac T₂ p₂ u₂),e ⟨u₁,al (fun h=>T₁.loopless.irrefl u₁ (hp₁ u₁ h))⟩ =⟨u₂,al (fun h=>T₂.loopless.irrefl u₂ (hp₂ u₂ h))⟩ /\∀ a b:↥(ac T₁ p₁ u₁),T₁.Adj a.val b.val↔T₂.Adj (e a).val (e b).val:=by
 intro s;induction s using Nat.strong_induction_on with
 | h s ih=>
  intro p₁ u₁ p₂ u₂ hp₁ hp₂ hs₁ hs₂ heq;have hu₁_ne:p₁ ≠ some u₁:=fun h=>T₁.loopless.irrefl u₁ (hp₁ u₁ h)
  have hu₂_ne:p₂ ≠ some u₂:=fun h=>T₂.loopless.irrefl u₂ (hp₂ u₂ h)
  cases s with
  | zero=>
   have:0 < (ac T₁ p₁ u₁).card:=card_pos.mpr ⟨u₁,al hu₁_ne⟩;omega
  | succ f=>
   obtain ⟨hnu₁,hd₁,nh₁,hnc₁,hna₁⟩:=ba hT₁ hp₁;obtain ⟨hnu₂,hd₂,nh₂,hnc₂,hna₂⟩:=ba hT₂ hp₂;set C₁:=univ.filter fun v:Fin n₁=>T₁.Adj u₁ v/\some v ≠ p₁
   set C₂:=univ.filter fun v:Fin n₂=>T₂.Adj u₂ v/\some v ≠ p₂
   simp only[ad,af.node.injEq] at heq;obtain ⟨hlen,σ,hσ⟩:=fr C₁.toList C₂.toList
    (fun v=>ad T₁ f (some u₁) v)
    (fun v=>ad T₂ f (some u₂) v) heq
   have t5:∀ i:Fin C₁.toList.length,(ac T₁ (some u₁) (C₁.toList[i])).card<=f:=by
    intro i;have nc:=mem_toList.mp (List.getElem_mem i.isLt);have hce:(ac T₁ p₁ u₁).card=1+∑ v ∈ C₁,(ac T₁ (some u₁) v).card:=by
     rw[nh₁,card_insert_of_notMem (fun h=>by
      obtain ⟨v,hv,huv⟩:=mem_biUnion.mp h;exact hnu₁ v hv huv),card_biUnion (fun a ha b hb hne=>hd₁ a ha b hb hne),Nat.add_comm]
    have se:=single_le_sum (fun x _=>Nat.zero_le (ac T₁ (some u₁) x).card) nc
    simp only[Fin.getElem_fin] at se ⊢;rw[hs₁] at hce;omega
   have xu:∀ j:Fin C₂.toList.length,(ac T₂ (some u₂) (C₂.toList[j])).card<=f:=by
    intro j;have nc:=mem_toList.mp (List.getElem_mem j.isLt);have hce:(ac T₂ p₂ u₂).card=1+∑ v ∈ C₂,(ac T₂ (some u₂) v).card:=by
     rw[nh₂,card_insert_of_notMem (fun h=>by
      obtain ⟨v,hv,huv⟩:=mem_biUnion.mp h;exact hnu₂ v hv huv),card_biUnion (fun a ha b hb hne=>hd₂ a ha b hb hne),Nat.add_comm]
    have se:=single_le_sum (fun x _=>Nat.zero_le (ac T₂ (some u₂) x).card) nc
    simp only[Fin.getElem_fin] at se ⊢;rw[hs₂] at hce;omega
   have t3:∀ i:Fin C₁.toList.length,∃ e:↥(ac T₁ (some u₁) (C₁.toList[i])) ≃ ↥(ac T₂ (some u₂) (C₂.toList[σ i])),e ⟨C₁.toList[i],al (fun h=>T₁.loopless.irrefl _ (by
    have:=(mem_filter.mp (mem_toList.mp (List.getElem_mem i.isLt))).2.1
    injection h with h';rw[h'] at this;exact this))⟩ =⟨C₂.toList[σ i],al (fun h=>T₂.loopless.irrefl _ (by
    have:=(mem_filter.mp (mem_toList.mp (List.getElem_mem (σ i).isLt))).2.1
    injection h with h';rw[h'] at this;exact this))⟩ /\∀ a b,T₁.Adj a.val b.val↔T₂.Adj (e a).val (e b).val:=by
    intro i;have hm₁:=mem_toList.mp (List.getElem_mem i.isLt);have hm₂:=mem_toList.mp (List.getElem_mem (σ i).isLt);have ha₁:∀ x,some u₁=some x->T₁.Adj x (C₁.toList[i]):=fun x hx=>by
     cases hx;exact (mem_filter.mp hm₁).2.1
    have ha₂:∀ x,some u₂=some x->T₂.Adj x (C₂.toList[σ i]):=fun x hx=>by
     cases hx;exact (mem_filter.mp hm₂).2.1
    have _f5:=bp hT₁ f (some u₁) (C₁.toList[i]) ha₁ (t5 i);have _f4:=bp hT₂ f (some u₂) (C₂.toList[σ i]) ha₂ (xu (σ i));have xt:(ac T₁ (some u₁) (C₁.toList[i])).card=(ac T₂ (some u₂) (C₂.toList[σ i])).card:=by rw[<-_f5,<-_f4,hσ i]
    set cs:=(ac T₁ (some u₁) (C₁.toList[i])).card;have _d1:cs < f+1:=by have:=t5 i;omega
    have ht₁:=bk hT₁ cs f (some u₁) (C₁.toList[i]) ha₁ le_rfl (t5 i);have ht₂:=bk hT₂ cs f (some u₂) (C₂.toList[σ i]) ha₂ xt.symm.le (xu (σ i));exact ih cs _d1 (some u₁) (C₁.toList[i]) (some u₂) (C₂.toList[σ i]) ha₁ ha₂ rfl xt.symm
     (ht₁.trans ((hσ i).trans ht₂.symm))
   choose ec hec_root hec_adj using t3
   have m7₁:∀ w ∈ ac T₁ p₁ u₁,w=u₁\/∃! i:Fin C₁.toList.length,w ∈ ac T₁ (some u₁) (C₁.toList[i]):=by
    intro w hw;rw[nh₁] at hw;rcases mem_insert.mp hw with rfl|nc
    . exact Or.inl rfl
    . right
      obtain ⟨v,hv,hwv⟩:=mem_biUnion.mp nc;obtain ⟨i,hi⟩:=List.mem_iff_getElem.mp (mem_toList.mpr hv);refine ⟨⟨i,hi.1⟩,by simpa [hi.2] using hwv,fun j hj=> ?_⟩
      by_contra hne
      have hvn:C₁.toList[j.val]'j.isLt ≠ C₁.toList[i]'hi.1:=fun h=>
       hne (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_toList C₁)) (a₁:=j) (a₂:=⟨i,hi.1⟩) h)))
      exact Finset.disjoint_left.mp
       (hd₁ _ (mem_toList.mp (List.getElem_mem j.isLt)) _ (mem_toList.mp (List.getElem_mem hi.1)) hvn)
       hj (by simpa [hi.2] using hwv)
   have m7₂:∀ w ∈ ac T₂ p₂ u₂,w=u₂\/∃! j:Fin C₂.toList.length,w ∈ ac T₂ (some u₂) (C₂.toList[j]):=by
    intro w hw;rw[nh₂] at hw;rcases mem_insert.mp hw with rfl|nc
    . exact Or.inl rfl
    . right
      obtain ⟨v,hv,hwv⟩:=mem_biUnion.mp nc;obtain ⟨j,hj⟩:=List.mem_iff_getElem.mp (mem_toList.mpr hv);refine ⟨⟨j,hj.1⟩,by simpa [hj.2] using hwv,fun k hk=> ?_⟩
      by_contra hne
      have hvn:C₂.toList[k.val]'k.isLt ≠ C₂.toList[j]'hj.1:=fun h=>
       hne (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_toList C₂)) (a₁:=k) (a₂:=⟨j,hj.1⟩) h)))
      exact Finset.disjoint_left.mp
       (hd₂ _ (mem_toList.mp (List.getElem_mem k.isLt)) _ (mem_toList.mp (List.getElem_mem hj.1)) hvn)
       hk (by simpa [hj.2] using hwv)
   let A₁:Fin C₁.toList.length->Finset (Fin n₁):=fun i=>ac T₁ (some u₁) (C₁.toList[i])
   let A₂:Fin C₂.toList.length->Finset (Fin n₂):=fun j=>ac T₂ (some u₂) (C₂.toList[j])
   have nd₁:∀ i,A₁ i ⊆ ac T₁ p₁ u₁:=fun i x hx=>by
    rw[nh₁];exact mem_insert_of_mem (mem_biUnion.mpr ⟨C₁.toList[i],mem_toList.mp (List.getElem_mem i.isLt),hx⟩)
   have nd₂:∀ j,A₂ j ⊆ ac T₂ p₂ u₂:=fun j y hy=>by
    rw[nh₂];exact mem_insert_of_mem (mem_biUnion.mpr ⟨C₂.toList[j],mem_toList.mp (List.getElem_mem j.isLt),hy⟩)
   have hnu₁':∀ i,u₁ ∉ A₁ i:=fun i=>hnu₁ _ (mem_toList.mp (List.getElem_mem i.isLt))
   have hnu₂':∀ j,u₂ ∉ A₂ j:=fun j=>hnu₂ _ (mem_toList.mp (List.getElem_mem j.isLt))
   obtain ⟨e,hroot_val,hfwd_i⟩ :∃ e:↥(ac T₁ p₁ u₁) ≃ ↥(ac T₂ p₂ u₂),(e ⟨u₁,al hu₁_ne⟩).val=u₂ /\∀ (a:↥(ac T₁ p₁ u₁)) (i:Fin C₁.toList.length) (hi:a.val ∈ A₁ i),(e a).val=(ec i ⟨a.val,hi⟩).val:=
    ⟨fq (al hu₁_ne) (al hu₂_ne)
     A₁ A₂ σ ec nd₁ nd₂ hnu₁' hnu₂' m7₁ m7₂,j5 (al hu₁_ne) (al hu₂_ne)
     A₁ A₂ σ ec nd₁ nd₂ hnu₁' hnu₂' m7₁ m7₂,j2 (al hu₁_ne) (al hu₂_ne)
     A₁ A₂ σ ec nd₁ nd₂ hnu₁' hnu₂' m7₁ m7₂⟩
   have pc:∀ (a:↥(ac T₁ p₁ u₁)),a.val=u₁->(e a).val=u₂:=fun a ha=>by
    have:a=⟨u₁,al hu₁_ne⟩:=Subtype.ext ha;rw[this];exact hroot_val
   have hna₁':∀ k:Fin C₁.toList.length,∀ x ∈ A₁ k,T₁.Adj u₁ x↔x=C₁.toList[k]:=
    fun k x hx=>hna₁ _ (mem_toList.mp (List.getElem_mem k.isLt)) x hx
   have hna₂':∀ k:Fin C₂.toList.length,∀ y ∈ A₂ k,T₂.Adj u₂ y↔y=C₂.toList[k]:=
    fun k y hy=>hna₂ _ (mem_toList.mp (List.getElem_mem k.isLt)) y hy
   have _ey:∀ k:Fin C₁.toList.length,C₁.toList[k] ∈ A₁ k:=fun k=>
    al (fun h=>T₁.loopless.irrefl _ (by
     have:=(mem_filter.mp (mem_toList.mp (List.getElem_mem k.isLt))).2.1
     injection h with h';rw[h'] at this;exact this))
   have qz:∀ (x:↥(ac T₁ p₁ u₁)) (k:Fin C₁.toList.length) (hk:x.val ∈ A₁ k),T₁.Adj u₁ x.val↔T₂.Adj u₂ (e x).val:=fun x k hk=>by
    have hfv:=hfwd_i x k hk;have sn:(e x).val ∈ A₂ (σ k):=by rw[hfv];exact (ec k ⟨x.val,hk⟩).property
    rw[hna₁' k x.val hk,hna₂' (σ k) (e x).val sn];constructor
    . intro hx
      have h1:(⟨x.val,hk⟩:↥(A₁ k))=⟨C₁.toList[k],_ey k⟩:=Subtype.ext hx;exact hfv.trans ((congrArg (fun z=>(ec k z).val) h1).trans (congrArg Subtype.val (hec_root k)))
    . intro hex
      have h1:ec k ⟨x.val,hk⟩=ec k ⟨C₁.toList[k],_ey k⟩:=
       Subtype.ext (hfv.symm.trans (hex.trans (congrArg Subtype.val (hec_root k)).symm))
      exact congrArg Subtype.val ((ec k).injective h1)
   refine ⟨e,Subtype.ext hroot_val,?_⟩;intro a b;rcases m7₁ a.val a.property with ha|⟨i,hi,_⟩ <;>
   rcases m7₁ b.val b.property with hb|⟨j,hj,_⟩
   . simp[ha,hb,pc a ha,pc b hb]
   . rw[ha,pc a ha];exact qz b j hj
   . rw[hb,pc b hb,T₁.adj_comm,T₂.adj_comm];exact qz a i hi
   . have _el:=hfwd_i a i hi
     have _ek:=hfwd_i b j hj;by_cases hij:i=j
     . subst hij
       rw[_el,_ek];exact hec_adj i ⟨a.val,hi⟩ ⟨b.val,hj⟩
     . have hvn₁:C₁.toList[i.val]'i.isLt ≠ C₁.toList[j.val]'j.isLt:=fun h=>
        hij (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_toList C₁)) (a₁:=i) (a₂:=j) h)))
       have hvn₂:C₂.toList[(σ i).val]'(σ i).isLt ≠ C₂.toList[(σ j).val]'(σ j).isLt:=fun h=>
        hij (σ.injective (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_toList C₂)) (a₁:=σ i) (a₂:=σ j) h))))
       have hm1:(e a).val ∈ A₂ (σ i):=by rw[_el];exact (ec i ⟨a.val,hi⟩).property
       have hm2:(e b).val ∈ A₂ (σ j):=by rw[_ek];exact (ec j ⟨b.val,hj⟩).property
       exact ⟨fun h=>(hnc₁ _ (mem_toList.mp (List.getElem_mem i.isLt))
        _ (mem_toList.mp (List.getElem_mem j.isLt)) hvn₁ a.val hi b.val hj h).elim,fun h=>(hnc₂ _ (mem_toList.mp (List.getElem_mem (σ i).isLt))
        _ (mem_toList.mp (List.getElem_mem (σ j).isLt)) hvn₂ (e a).val hm1 (e b).val hm2 h).elim⟩
theorem lz {n₁ n₂:Nat}
 (T₁:SimpleGraph (Fin n₁)) (T₂:SimpleGraph (Fin n₂))
 (hT₁:T₁.IsTree) (hT₂:T₂.IsTree) (r₁:Fin n₁) (r₂:Fin n₂)
 (heq:ad T₁ n₁ none r₁=ad T₂ n₂ none r₂) :n₁=n₂/\Nonempty (T₁ ≃g T₂):=by
 have hc1:(ac T₁ none r₁).card=n₁:=by rw[cr hT₁ r₁];simp
 have hc2:(ac T₂ none r₂).card=n₂:=by rw[cr hT₂ r₂];simp
 have hs1:=bp hT₁ n₁ none r₁ (fun _ h=>by cases h) hc1.le
 have hs2:=bp hT₂ n₂ none r₂ (fun _ h=>by cases h) hc2.le
 have hn:n₁=n₂:=by rw[<-hc1,<-hc2,<-hs1,<-hs2,heq]
 subst hn;obtain ⟨e,_,n5⟩:=fd hT₁ hT₂ n₁ none r₁ none r₂
  (fun _ h=>by cases h) (fun _ h=>by cases h) hc1 hc2 heq
 let e1:Fin n₁ ≃ ↥(ac T₁ none r₁):=
  { toFun:=fun v=>⟨v,by rw[cr hT₁ r₁];simp⟩
    invFun:=Subtype.val
    left_inv:=fun _=>rfl
    right_inv:=fun _=>Subtype.ext rfl }
 let e2:↥(ac T₂ none r₂) ≃ Fin n₁:=
  { toFun:=Subtype.val
    invFun:=fun v=>⟨v,by rw[cr hT₂ r₂];simp⟩
    left_inv:=fun _=>Subtype.ext rfl
    right_inv:=fun _=>rfl }
 exact ⟨rfl,⟨{ 
  toEquiv:=(e1.trans e).trans e2
  map_rel_iff':=fun {a b}=>(n5 (e1 a) (e1 b)).symm }⟩⟩
private structure md {n:Nat} (T:SimpleGraph (Fin n)) where
 sp:List (Fin n)
 lvs:List (List (Fin n))
 hlen:sp.length=lvs.length+2
 nodup_all:(sp ++ lvs.flatten).Nodup
 cover:∀ v:Fin n,v ∈ sp\/v ∈ lvs.flatten
 adj_sp_sp:∀ (i j:Fin sp.length),T.Adj sp[i] sp[j]↔i.val+1=j.val\/j.val+1=i.val
 adj_sp_lf:∀ (i:Fin sp.length) (j:Fin lvs.length) (w:Fin n),w ∈ lvs[j]->(T.Adj sp[i] w↔i.val=j.val+1)
 adj_lf_lf:∀ v w,v ∈ lvs.flatten->w ∈ lvs.flatten->¬ T.Adj v w
lemma fo {n:Nat} {T:SimpleGraph (Fin n)} (cd:md T) :∃ D:Digraph (Fin n),D.IsOrientation T/\ak D:=by
 let ls:=cd.lvs.map List.length;have nt:ls.sum=cd.lvs.flatten.length:=by simp[ls,List.length_flatten]
 have _a1:av ls=n:=by
  have hnd:=cd.nodup_all;have w8:(cd.sp ++ cd.lvs.flatten).length=n:=by
   have pl:(cd.sp ++ cd.lvs.flatten).toFinset=univ:=by ext v;simp only[List.mem_toFinset,List.mem_append,mem_univ,iff_true];exact cd.cover v
   rw[<-List.toFinset_card_of_nodup hnd,pl,card_univ,Fintype.card_fin]
  simp only[av,ls,List.length_map,nt,List.length_append] at w8 ⊢;have:=cd.hlen;omega
 have _br:∀ (l:List (List (Fin n))) (t acc:Nat) (ht:t < (l.map List.length).sum),let ow:=ap (l.map List.length) t acc
  ∃ (hj:ow.1-acc < l.length) (hk:ow.2 < (l[ow.1-acc]'hj).length),l.flatten[t]'(by simpa [List.length_flatten] using ht)=(l[ow.1-acc]'hj)[ow.2]'hk:=by
  intro l;induction l with
  | nil=>intro t _ ht;simp at ht
  | cons xs rest ih=>
   intro t acc ht;simp only[List.map_cons,List.sum_cons] at ht;simp only[List.map_cons,ap];split_ifs with h
   . simp only[Nat.sub_self]
     refine ⟨by simp,h,?_⟩
     simp[List.getElem_append_left h]
   . have ht':t-xs.length < (rest.map List.length).sum:=by omega
     obtain ⟨hj,hk,heq⟩:=ih (t-xs.length) (acc+1) ht';have hge:acc+1<=(ap (rest.map List.length) (t-xs.length) (acc+1)).1:=by
      have:∀ (m:List Nat) (x a:Nat),a<=(ap m x a).1:=by
       intro m;induction m with
       | nil=>intro _ a;simp[ap]
       | cons _ r ihm=>
        intro x a;unfold ap;split_ifs
        . exact le_rfl
        . exact le_trans (Nat.le_succ a) (ihm _ _)
      exact this _ _ _
     have nd:(ap (rest.map List.length) (t-xs.length) (acc+1)).1-acc =((ap (rest.map List.length) (t-xs.length) (acc+1)).1-(acc+1))+1:=by omega
     refine ⟨by simp[nd];omega,by simp[nd,hk],?_⟩
     simp only[List.flatten_cons,List.getElem_append_right (by omega:xs.length<=t),nd,List.getElem_cons_succ]
     exact heq
 let f:Fin (av ls)->Fin n:=fun i=>
  if hsp:i.val < ls.length+2 then
   cd.sp[i.val]'(by simp[ls,cd.hlen] at hsp ⊢;omega)
  else
   cd.lvs.flatten[i.val-(ls.length+2)]'(by
    have hi:=i.isLt;unfold av at hi;omega)
 have _cb:Function.Injective f:=by
  intro a b hab;have hnd:=cd.nodup_all;rw[List.nodup_append] at hnd;unfold f at hab;split_ifs at hab with ha hb hb
  . exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd.1) (a₁:=⟨a.val,by simp[ls,cd.hlen] at ha ⊢;omega⟩) (a₂:=⟨b.val,by simp[ls,cd.hlen] at hb ⊢;omega⟩) hab))
  . exact (hnd.2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) hab).elim
  . exact (hnd.2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) hab.symm).elim
  . have:=Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd.2.1)
     (a₁:=⟨a.val-(ls.length+2),by have:=a.isLt;unfold av at this;omega⟩)
     (a₂:=⟨b.val-(ls.length+2),by have:=b.isLt;unfold av at this;omega⟩) hab)
    have hga:=Nat.le_of_not_lt ha;have hgb:=Nat.le_of_not_lt hb;exact Fin.ext (by omega)
 have _cc:Function.Bijective f:=
  (Fintype.bijective_iff_injective_and_card f).mpr ⟨_cb,by simp[_a1]⟩
 let e:Fin (av ls) ≃ Fin n:=Equiv.ofBijective f _cc;have qp:∀ a b:Fin (av ls),(au (aa (aw ls))).Adj a b↔T.Adj (e a) (e b):=by
  intro a b;have pg:∀ u v:Fin (av ls),(au (aa (aw ls))).Adj u v ↔(∃ d,aw ls v=some (u,d))\/(∃ d,aw ls u=some (v,d)):=by
   intro u v;constructor
   . rintro ⟨_,(h|h)|(h|h)⟩
     . exact Or.inl ⟨true,h⟩
     . exact Or.inr ⟨false,h⟩
     . exact Or.inr ⟨true,h⟩
     . exact Or.inl ⟨false,h⟩
   . rintro (⟨d,hd⟩|⟨d,hd⟩)
     . have hlt:=fg ls v u d hd
       refine ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hlt),?_⟩;cases d;exact Or.inr (Or.inr hd);exact Or.inl (Or.inl hd)
     . have hlt:=fg ls u v d hd
       refine ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hlt).symm,?_⟩;cases d;exact Or.inl (Or.inr hd);exact Or.inr (Or.inl hd)
  have o3:∀ (u:Fin (av ls)) (hu:¬ u.val < ls.length+2),∃ (j:Fin cd.lvs.length) (k:Fin (cd.lvs[j].length)),e u=cd.lvs[j][k] /\(a1 ls (u.val-(ls.length+2))).1=j.val:=by
   intro u hu;have ht:u.val-(ls.length+2) < ls.sum:=by have:=u.isLt;unfold av at this;omega
   obtain ⟨hj,hk,heq⟩:=_br cd.lvs (u.val-(ls.length+2)) 0 ht;simp only[Nat.sub_zero] at hj hk heq;refine ⟨⟨(a1 ls (u.val-(ls.length+2))).1,hj⟩,⟨(a1 ls (u.val-(ls.length+2))).2,hk⟩,?_,rfl⟩;simp only[e,Equiv.ofBijective_apply,f,hu,↓reduceDIte];exact heq
  have uc:∀ (u:Fin (av ls)) (hu:u.val < ls.length+2),e u=cd.sp[u.val]'(by simp[ls,cd.hlen] at hu ⊢;omega):=fun u hu=>by
   simp[e,Equiv.ofBijective_apply,f,hu]
  rw[pg];by_cases ha:a.val < ls.length+2 <;> by_cases hb:b.val < ls.length+2
  . rw[uc a ha,uc b hb]
    have hss:=cd.adj_sp_sp ⟨a.val,by simp[ls,cd.hlen] at ha ⊢;omega⟩ ⟨b.val,by simp[ls,cd.hlen] at hb ⊢;omega⟩
    simp only[Fin.getElem_fin] at hss;rw[hss];unfold aw;split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  . obtain ⟨j,k,hbe,hbj⟩:=o3 b hb
    rw[uc a ha,hbe];have hsl:=cd.adj_sp_lf ⟨a.val,by simp[ls,cd.hlen] at ha ⊢;omega⟩ j _ (List.getElem_mem k.isLt)
    simp only[Fin.getElem_fin] at hsl ⊢;rw[hsl];unfold aw;have _go:b.val ≠ 0:=by omega
    simp only[_go,hb,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,hbj];constructor
    . rintro (⟨_,h1,_⟩|⟨d,hd⟩)
      . omega
      . split_ifs at hd;simp_all [Fin.ext_iff];omega
    . intro h;left;exact ⟨_,by omega,rfl⟩
  . obtain ⟨j,k,hae,haj⟩:=o3 a ha
    rw[hae,uc b hb,T.adj_comm];have hsl:=cd.adj_sp_lf ⟨b.val,by simp[ls,cd.hlen] at hb ⊢;omega⟩ j _ (List.getElem_mem k.isLt)
    simp only[Fin.getElem_fin] at hsl ⊢;rw[hsl];unfold aw;have _gp:a.val ≠ 0:=by omega
    simp only[_gp,ha,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,haj];constructor
    . rintro (⟨d,hd⟩|⟨_,h1,_⟩)
      . split_ifs at hd;simp_all [Fin.ext_iff];omega
      . omega
    . intro h;right;exact ⟨_,by omega,rfl⟩
  . obtain ⟨ja,ka,hae,_⟩:=o3 a ha
    obtain ⟨jb,kb,hbe,_⟩:=o3 b hb;have hma:e a ∈ cd.lvs.flatten:=hae ▸ List.mem_flatten.mpr ⟨cd.lvs[ja],List.getElem_mem _,List.getElem_mem _⟩;have hmb:e b ∈ cd.lvs.flatten:=hbe ▸ List.mem_flatten.mpr ⟨cd.lvs[jb],List.getElem_mem _,List.getElem_mem _⟩;have hno:=cd.adj_lf_lf (e a) (e b) hma hmb;refine ⟨?_,fun h=>(hno h).elim⟩
    rintro (⟨d,hd⟩|⟨d,hd⟩)
    . unfold aw at hd;simp only[show b.val ≠ 0 by omega,hb,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hd
      have:=cm ls (b.val-(ls.length+2)) (by have:=b.isLt;unfold av at this;omega)
      omega
    . unfold aw at hd;simp only[show a.val ≠ 0 by omega,ha,↓reduceDIte,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at hd
      have:=cm ls (a.val-(ls.length+2)) (by have:=a.isLt;unfold av at this;omega)
      omega
 let iso:T ≃g au (aa (aw ls)):=
  { toEquiv:=e.symm
    map_rel_iff':=fun {u v}=>by simpa using qp (e.symm u) (e.symm v) }
 exact bv iso
  ⟨aa (aw ls),cz (aw ls) (fg ls),gg ls⟩
private structure i0 {n:Nat} (T:SimpleGraph (Fin n)) (parent:Option (Fin n)) (u:Fin n) where
 sp:List (Fin n)
 lvs:List (List (Fin n))
 hsp_ne:2<=sp.length
 hsp_head:sp.head?=some u
 hlen:sp.length=lvs.length+1
 nodup_all:(sp ++ lvs.flatten).Nodup
 mem_iff:∀ v:Fin n,v ∈ sp\/v ∈ lvs.flatten↔v ∈ ac T parent u
 adj_sp_sp:∀ (i j:Fin sp.length),T.Adj sp[i] sp[j]↔i.val+1=j.val\/j.val+1=i.val
 adj_sp_lf:∀ (i:Fin sp.length) (j:Fin lvs.length) (w:Fin n),w ∈ lvs[j]->(T.Adj sp[i] w↔i.val=j.val)
 adj_lf_lf:∀ v w,v ∈ lvs.flatten->w ∈ lvs.flatten->¬ T.Adj v w
lemma jz {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree) :∀ (fuel:Nat) (parent:Option (Fin n)) (u:Fin n),(∀ x,parent=some x->T.Adj x u)->2<=(ac T parent u).card->(ac T parent u).card<=fuel ->isCatSub (ad T fuel parent u)=true->Nonempty (i0 T parent u):=by
 intro fuel;induction fuel with
 | zero=>intro _ _ _ h2 hle _;omega
 | succ f ih=>
  intro parent u hpar h2 hle py;obtain ⟨hnu,nz,nh,hnc,hna⟩:=ba hT hpar;set C:=univ.filter fun v:Fin n=>T.Adj u v/\some v ≠ parent
  have nq:(ac T parent u).card=1+∑ v ∈ C,(ac T (some u) v).card:=by
   rw[nh,card_insert_of_notMem,card_biUnion]
   . omega
   . intro a ha b hb hne;exact nz a ha b hb hne
   . intro h;obtain ⟨v,hv,huv⟩:=mem_biUnion.mp h;exact hnu v hv huv
  have t0:∀ v ∈ C,(ad T f (some u) v).size=(ac T (some u) v).card:=by
   intro v hv;have se:=single_le_sum (fun x _=>Nat.zero_le (ac T (some u) x).card) hv
   exact bp hT f (some u) v (fun x hx=>by cases hx;exact (mem_filter.mp hv).2.1) (by omega)
  have nb:∀ v ∈ C,(ac T (some u) v).card=1->ac T (some u) v={v}:=by
   intro v hv hc1;have hvm:v ∈ ac T (some u) v:=al (fun h=>T.loopless.irrefl v (by
    have:=(mem_filter.mp hv).2.1;cases h;exact this))
   obtain ⟨x,hx⟩:=card_eq_one.mp hc1;rw[hx] at hvm;rw[hx,mem_singleton.mp hvm]
  set bigC:=C.filter fun v=>2<=(ac T (some u) v).card
  set leafC:=C.filter fun v=>(ac T (some u) v).card=1
  have ol:∀ v ∈ C,v ∈ bigC\/v ∈ leafC:=by
   intro v hv;have nl:0 < (ac T (some u) v).card:=card_pos.mpr
    ⟨v,al (fun h=>T.loopless.irrefl v (by have:=(mem_filter.mp hv).2.1;cases h;exact this))⟩
   by_cases h:2<=(ac T (some u) v).card
   . left;exact mem_filter.mpr ⟨hv,h⟩
   . right;exact mem_filter.mpr ⟨hv,by omega⟩
  have r6:bigC.card<=1/\∀ v ∈ bigC,isCatSub (ad T f (some u) v)=true:=by
   simp only[ad,kh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_filter] at py;have og:=(br (C.toList.map fun v=>ad T f (some u) v)).filter
    (fun c=>decide (2<=c.size))
   have w7:bigC.card=((C.toList.map fun v=>ad T f (some u) v).filter
    (fun c=>decide (2<=c.size))).length:=by
    rw[List.filter_map,List.length_map];dsimp only[Function.comp_def];have:bigC.toList.Perm (C.toList.filter fun v=>decide (2<=(ad T f (some u) v).size)):=by
     refine List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).filter _) |>.mpr ?_;intro v;simp only[mem_toList,List.mem_filter,bigC,mem_filter,decide_eq_true_eq];constructor
     . rintro ⟨hv,h2v⟩;exact ⟨hv,by rw[t0 v hv];exact h2v⟩
     . rintro ⟨hv,h2v⟩;exact ⟨hv,by rw[<-t0 v hv];exact h2v⟩
    rw[<-length_toList bigC,this.length_eq]
   have _e5:((C.toList.map fun v=>ad T f (some u) v).filter
    (fun c=>decide (2<=c.size))).length<=1:=by
    rw[<-og.length_eq];exact py.1
   refine ⟨by omega,fun v hv=> ?_⟩
   have hvC:=(mem_filter.mp hv).1;have qg:ad T f (some u) v ∈ cc (C.toList.map fun w=>ad T f (some u) w):=
    (br _).mem_iff.mpr (List.mem_map_of_mem (mem_toList.mpr hvC))
   exact py.2 _ ⟨qg,by rw[t0 v hvC];exact (mem_filter.mp hv).2⟩
  have pb:bigC=∅\/∃ c,bigC={c}:=by
   have:bigC.card=0\/bigC.card=1:=by omega
   rcases this with h0|h1
   . exact Or.inl (card_eq_zero.mp h0)
   . exact Or.inr (card_eq_one.mp h1)
  rcases pb with hno_big|⟨c,hbig_eq⟩
  ·
   have _bz:leafC.Nonempty:=by
    by_contra he;rw[not_nonempty_iff_eq_empty] at he
    have hC0:C=∅:=eq_empty_of_forall_notMem fun v hv=>by
     rcases ol v hv with h|h <;> simp[hno_big,he] at h
    rw[hC0] at nq;simp at nq;omega
   obtain ⟨w₀,hw₀⟩:=_bz;let rest:=(leafC.erase w₀).toList;have hw₀C:w₀ ∈ C:=(mem_filter.mp hw₀).1;have n8:∀ x ∈ rest,x ∈ leafC/\x ≠ w₀:=fun x hx=>by
    have:=mem_erase.mp (mem_toList.mp hx);exact ⟨this.2,this.1⟩
   refine ⟨{ 
    sp:=[u,w₀]
    lvs:=[rest]
    hsp_ne:=by simp
    hsp_head:=rfl
    hlen:=by simp
    nodup_all:=by
     simp only[List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,List.nodup_cons,List.mem_cons,not_or];refine ⟨⟨(mem_filter.mp hw₀C).2.1.ne,fun hr=> ?_⟩,fun hr=>(n8 w₀ hr).2 rfl,nodup_toList _⟩
     exact T.loopless.irrefl u (mem_filter.mp (mem_filter.mp (n8 u hr).1).1).2.1
    mem_iff:=fun v=>by
     rw[nh];simp only[List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_biUnion];constructor
     . rintro ((rfl|rfl)|hv)
       . exact Or.inl rfl
       . exact Or.inr ⟨v,hw₀C,by rw[nb v hw₀C (mem_filter.mp hw₀).2];simp⟩
       . obtain ⟨hvl,_⟩:=n8 v hv
         exact Or.inr ⟨v,(mem_filter.mp hvl).1,by rw[nb v (mem_filter.mp hvl).1 (mem_filter.mp hvl).2];simp⟩
     . rintro (rfl|⟨x,hx,hvx⟩)
       . exact Or.inl (Or.inl rfl)
       . have hxl:x ∈ leafC:=(ol x hx).resolve_left (by simp[hno_big])
         rw[nb x hx (mem_filter.mp hxl).2,mem_singleton] at hvx;subst hvx;by_cases hvw:v=w₀
         . exact Or.inl (Or.inr hvw)
         . exact Or.inr (mem_toList.mpr (mem_erase.mpr ⟨hvw,hxl⟩))
    adj_sp_sp:=fun i j=>by
     fin_cases i <;> fin_cases j <;> simp[(mem_filter.mp hw₀C).2.1,(mem_filter.mp hw₀C).2.1.symm]
    adj_sp_lf:=fun i j w hw=>by
     fin_cases j;obtain ⟨hwl,hne⟩:=n8 w hw;have hwC:=(mem_filter.mp hwl).1;fin_cases i
     . simp[(mem_filter.mp hwC).2.1]
     . simp only[List.length_cons,List.length_nil,Fin.getElem_fin,List.getElem_cons_succ,List.getElem_cons_zero]
       have _c9:w ∈ ac T (some u) w:=by rw[nb w hwC (mem_filter.mp hwl).2];simp
       have _av:w₀ ∈ ac T (some u) w₀:=by rw[nb w₀ hw₀C (mem_filter.mp hw₀).2];simp
       exact iff_of_false (hnc w₀ hw₀C w hwC hne.symm w₀ _av w _c9) (by omega)
    adj_lf_lf:=fun v w hv hw=>by
     simp only[List.flatten_cons,List.flatten_nil,List.append_nil] at hv hw;by_cases hvw:v=w
     . subst hvw;exact T.loopless.irrefl v
     . obtain ⟨hvl,_⟩:=n8 v hv;obtain ⟨hwl,_⟩:=n8 w hw
       have hvC:=(mem_filter.mp hvl).1;have hwC:=(mem_filter.mp hwl).1;exact hnc v hvC w hwC hvw v (by rw[nb v hvC (mem_filter.mp hvl).2];simp)
        w (by rw[nb w hwC (mem_filter.mp hwl).2];simp) }⟩
  ·
   have o0:c ∈ bigC:=by rw[hbig_eq];simp
   have hcC:c ∈ C:=(mem_filter.mp o0).1;have hc2:2<=(ac T (some u) c).card:=(mem_filter.mp o0).2;have _hg:(ac T (some u) c).card<=f:=by have:=single_le_sum (fun x _=>Nat.zero_le (ac T (some u) x).card) hcC;omega
   have _e4:isCatSub (ad T f (some u) c)=true:=r6.2 c o0;obtain ⟨dc⟩:=ih (some u) c (fun x hx=>by cases hx;exact (mem_filter.mp hcC).2.1) hc2 _hg _e4
   have pm:∀ h0:0 < dc.sp.length,dc.sp[0]'h0=c:=fun h0=>by
    have hne:dc.sp ≠ []:=fun hn=>by simp[hn] at h0
    have:=dc.hsp_head;rw[List.head?_eq_some_head hne] at this;exact (List.head_eq_getElem hne).symm.trans (Option.some.inj this)
   have sj:∀ x,x ∈ dc.sp\/x ∈ dc.lvs.flatten->x ≠ u:=fun x hx hxu=>
    hnu c hcC (hxu ▸ (dc.mem_iff x).mp hx)
   let _as:=leafC.toList;have n4:∀ x ∈ _as,x ∈ leafC/\x ≠ c:=fun x hx=>by
    have hxl:=mem_toList.mp hx;refine ⟨hxl,fun h=>by subst h;have:=(mem_filter.mp hxl).2;omega⟩
   have oo:∀ x ∈ _as,∀ y,y ∈ dc.sp\/y ∈ dc.lvs.flatten->¬ T.Adj x y:=by intro x hx y hy;obtain ⟨hxl,hne⟩:=n4 x hx;have hxC:=(mem_filter.mp hxl).1;exact hnc x hxC c hcC hne x (by rw[nb x hxC (mem_filter.mp hxl).2];simp) y ((dc.mem_iff y).mp hy)
   refine ⟨{ 
    sp:=u :: dc.sp
    lvs:=_as :: dc.lvs
    hsp_ne:=by simp;have:=dc.hsp_ne;omega
    hsp_head:=rfl
    hlen:=by simp[dc.hlen]
    nodup_all:=by
     have rt:=dc.nodup_all;rw[List.nodup_append] at rt;rw[List.nodup_append];refine ⟨List.nodup_cons.mpr ⟨fun h=>sj u (Or.inl h) rfl,rt.1⟩,?_,?_⟩
     . simp only[List.flatten_cons];rw[List.nodup_append]
       refine ⟨nodup_toList _,rt.2.1,fun a ha b hb heq=>by
        subst heq;obtain ⟨hal,hne⟩:=n4 a ha;have haC:=(mem_filter.mp hal).1;exact Finset.disjoint_left.mp (nz a haC c hcC hne)
         (by rw[nb a haC (mem_filter.mp hal).2];simp) ((dc.mem_iff a).mp (Or.inr hb))⟩
     . intro a ha b hb heq;subst heq
       simp only[List.mem_cons] at ha;simp only[List.flatten_cons,List.mem_append] at hb;rcases ha with rfl|had
       . rcases hb with hbl|hbd
         . exact (mem_filter.mp (mem_filter.mp (n4 a hbl).1).1).2.1.ne rfl
         . exact sj a (Or.inr hbd) rfl
       . rcases hb with hbl|hbd
         . obtain ⟨hal,hne⟩:=n4 a hbl
           have haC:=(mem_filter.mp hal).1;exact Finset.disjoint_left.mp (nz a haC c hcC hne)
            (by rw[nb a haC (mem_filter.mp hal).2];simp) ((dc.mem_iff a).mp (Or.inl had))
         . exact rt.2.2 a had a hbd rfl
    mem_iff:=fun v=>by
     rw[nh];simp only[List.mem_cons,List.flatten_cons,List.mem_append,mem_insert,mem_biUnion];constructor
     . rintro ((rfl|hsp)|(hlf|hdl))
       . exact Or.inl rfl
       . exact Or.inr ⟨c,hcC,(dc.mem_iff v).mp (Or.inl hsp)⟩
       . have hvl:=(n4 v hlf).1
         exact Or.inr ⟨v,(mem_filter.mp hvl).1,by rw[nb v (mem_filter.mp hvl).1 (mem_filter.mp hvl).2];simp⟩
       . exact Or.inr ⟨c,hcC,(dc.mem_iff v).mp (Or.inr hdl)⟩
     . rintro (rfl|⟨x,hx,hvx⟩)
       . exact Or.inl (Or.inl rfl)
       . rcases ol x hx with hxb|hxl
         . rw[hbig_eq,mem_singleton] at hxb;subst hxb
           rcases (dc.mem_iff v).mpr hvx with h1|h2
           . exact Or.inl (Or.inr h1)
           . exact Or.inr (Or.inr h2)
         . rw[nb x (mem_filter.mp hxl).1 (mem_filter.mp hxl).2,mem_singleton] at hvx;subst hvx
           exact Or.inr (Or.inl (mem_toList.mpr hxl))
    adj_sp_sp:=fun i j=>by
     cases i using Fin.cases with
     | zero=>
      cases j using Fin.cases with
      | zero=>simp
      | succ j'=>
       simp only[Fin.getElem_fin,List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ];rw[hna c hcC _ ((dc.mem_iff _).mp (Or.inl (List.getElem_mem j'.isLt)))];constructor
       . intro h
         have h0:=pm (by have:=dc.hlen;omega)
         have:j'.val=0:=congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (List.nodup_append.mp dc.nodup_all).1)
          (a₁:=j') (a₂:=⟨0,by have:=dc.hlen;omega⟩) (h.trans h0.symm))
         omega
       . intro h;have hj0:j'.val=0:=by omega
         have h0:=pm (by have:=dc.hlen;omega)
         simpa [hj0] using h0
     | succ i'=>
      cases j using Fin.cases with
      | zero=>
       simp only[Fin.getElem_fin,List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ];rw[T.adj_comm,hna c hcC _ ((dc.mem_iff _).mp (Or.inl (List.getElem_mem i'.isLt)))];constructor
       . intro h
         have h0:=pm (by have:=dc.hlen;omega)
         have:i'.val=0:=congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (List.nodup_append.mp dc.nodup_all).1)
          (a₁:=i') (a₂:=⟨0,by have:=dc.hlen;omega⟩) (h.trans h0.symm))
         omega
       . intro h;have hi0:i'.val=0:=by omega
         have h0:=pm (by have:=dc.hlen;omega)
         simpa [hi0] using h0
      | succ j'=>
       simp only[Fin.getElem_fin,List.getElem_cons_succ,Fin.val_succ]
       simpa using dc.adj_sp_sp i' j'
    adj_sp_lf:=fun i j w hw=>by
     cases j using Fin.cases with
     | zero=>
      simp only[Fin.getElem_fin,List.getElem_cons_zero,Fin.val_zero] at hw ⊢;cases i using Fin.cases with
      | zero=>
       simp only[List.getElem_cons_zero,Fin.val_zero,iff_true];exact (mem_filter.mp (mem_filter.mp (n4 w hw).1).1).2.1
      | succ i'=>
       simp only[List.getElem_cons_succ,Fin.val_succ,Nat.add_eq_zero_iff,one_ne_zero,and_false,iff_false];intro h;exact oo w hw _ (Or.inl (List.getElem_mem i'.isLt)) h.symm
     | succ j'=>
      simp only[Fin.getElem_fin,List.getElem_cons_succ,Fin.val_succ] at hw ⊢;cases i using Fin.cases with
      | zero=>
       simp only[List.getElem_cons_zero,Fin.val_zero];rw[hna c hcC w ((dc.mem_iff w).mp (Or.inr (List.mem_flatten.mpr ⟨dc.lvs[j'],List.getElem_mem _,hw⟩)))];constructor
       . intro hwc
         have vk:c ∈ dc.sp:=Eq.subst (motive:=fun x=>x ∈ dc.sp)
          (pm (by have:=dc.hlen;omega)) (List.getElem_mem (by have:=dc.hlen;omega))
         exact ((List.nodup_append.mp dc.nodup_all).2.2 c vk
          w (List.mem_flatten.mpr ⟨dc.lvs[j'],List.getElem_mem _,hw⟩) hwc.symm).elim
       . omega
      | succ i'=>
       simp only[List.getElem_cons_succ,Fin.val_succ]
       simpa using dc.adj_sp_lf i' j' w hw
    adj_lf_lf:=fun v w hv hw=>by
     simp only[List.flatten_cons,List.mem_append] at hv hw;rcases hv with hvl|hvd <;> rcases hw with hwl|hwd
     . by_cases hvw:v=w
       . subst hvw;exact T.loopless.irrefl v
       . have h1:=(mem_filter.mp (n4 v hvl).1).1
         have h2:=(mem_filter.mp (n4 w hwl).1).1;exact hnc v h1 w h2 hvw v (by rw[nb v h1 (mem_filter.mp (n4 v hvl).1).2];simp)
          w (by rw[nb w h2 (mem_filter.mp (n4 w hwl).1).2];simp)
     . exact oo v hvl w (Or.inr hwd)
     . intro h;exact oo w hwl v (Or.inr hvd) h.symm
     . exact dc.adj_lf_lf v w hvd hwd }⟩
theorem gx {n:Nat} (T:SimpleGraph (Fin n)) (hT:T.IsTree)
 (r:Fin n) (hn3:3<=n)
 (py:match ad T n none r with|.node cs=>it cs=true) :∃ D:Digraph (Fin n),D.IsOrientation T/\ak D:=by
 obtain ⟨hnu,nz,nh,hnc,hna⟩:=ba hT (parent:=none) (u:=r) (fun _ h=>by cases h)
 set C:=univ.filter fun v:Fin n=>T.Adj r v/\some v ≠ none
 have z1:(ac T none r).card=n:=by rw[cr hT r];simp
 have nq:n=1+∑ v ∈ C,(ac T (some r) v).card:=by
  have h1:(ac T none r).card =(insert r (Finset.biUnion (univ.filter fun v:Fin n=>T.Adj r v/\some v ≠ none)
   fun v=>ac T (some r) v)).card:=congrArg card nh
  rw[z1,card_insert_of_notMem (fun h=>by
   obtain ⟨v,hv,huv⟩:=mem_biUnion.mp h;exact hnu v hv huv),card_biUnion (fun a ha b hb hne=>nz a ha b hb hne),Nat.add_comm] at h1
  exact h1
 have t0:∀ v ∈ C,(ad T (n-1) (some r) v).size=(ac T (some r) v).card:=by
  intro v hv;have se:=single_le_sum (fun x _=>Nat.zero_le (ac T (some r) x).card) hv
  exact bp hT (n-1) (some r) v (fun x hx=>by cases hx;exact (mem_filter.mp hv).2.1) (by omega)
 have nb:∀ v ∈ C,(ac T (some r) v).card=1->ac T (some r) v={v}:=by
  intro v hv hc1;have hvm:v ∈ ac T (some r) v:=al (fun h=>T.loopless.irrefl v (by
   have:=(mem_filter.mp hv).2.1;cases h;exact this))
  obtain ⟨x,hx⟩:=card_eq_one.mp hc1;rw[hx] at hvm;rw[hx,mem_singleton.mp hvm]
 set bigC:=C.filter fun v=>2<=(ac T (some r) v).card
 set leafC:=C.filter fun v=>(ac T (some r) v).card=1
 have ol:∀ v ∈ C,v ∈ bigC\/v ∈ leafC:=fun v hv=>by
  have nl:0 < (ac T (some r) v).card:=card_pos.mpr
   ⟨v,al (fun h=>T.loopless.irrefl v (by have:=(mem_filter.mp hv).2.1;cases h;exact this))⟩
  by_cases h:2<=(ac T (some r) v).card
  . exact Or.inl (mem_filter.mpr ⟨hv,h⟩)
  . exact Or.inr (mem_filter.mpr ⟨hv,by omega⟩)
 have r6:bigC.card<=2/\∀ v ∈ bigC,isCatSub (ad T (n-1) (some r) v)=true:=by
  have hgn:ad T n none r = .node (cc (C.toList.map fun v=>ad T (n-1) (some r) v)):=by
   have ⟨k,hk⟩:∃ k,n=k+1:=⟨n-1,by omega⟩
   subst hk;simp[ad,C]
  rw[hgn] at py;simp only[l3,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_filter] at py;have og:=(br (C.toList.map fun v=>ad T (n-1) (some r) v)).filter
   (fun c=>decide (2<=c.size))
  have w7:bigC.card=((C.toList.map fun v=>ad T (n-1) (some r) v).filter
   (fun c=>decide (2<=c.size))).length:=by
   rw[List.filter_map,List.length_map];dsimp only[Function.comp_def];have:bigC.toList.Perm (C.toList.filter fun v=>decide (2<=(ad T (n-1) (some r) v).size)):=by
    refine List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).filter _) |>.mpr ?_;intro v;simp only[mem_toList,List.mem_filter,bigC,mem_filter,decide_eq_true_eq];constructor
    . rintro ⟨hv,h2v⟩;exact ⟨hv,by rw[t0 v hv];exact h2v⟩
    . rintro ⟨hv,h2v⟩;exact ⟨hv,by rw[<-t0 v hv];exact h2v⟩
   rw[<-length_toList bigC,this.length_eq]
  have _e5:((C.toList.map fun v=>ad T (n-1) (some r) v).filter
   (fun c=>decide (2<=c.size))).length<=2:=by
   rw[<-og.length_eq];exact py.1
  refine ⟨by omega,fun v hv=> ?_⟩
  have hvC:=(mem_filter.mp hv).1;have qg:ad T (n-1) (some r) v ∈ cc (C.toList.map fun w=>ad T (n-1) (some r) w):=
   (br _).mem_iff.mpr (List.mem_map_of_mem (mem_toList.mpr hvC))
  exact py.2 _ ⟨qg,by rw[t0 v hvC];exact (mem_filter.mp hv).2⟩
 have rz:∀ c ∈ bigC,Nonempty (i0 T (some r) c):=fun c hc=>by
  have hcC:=(mem_filter.mp hc).1;have se:=single_le_sum (fun x _=>Nat.zero_le (ac T (some r) x).card) hcC
  exact jz hT (n-1) (some r) c (fun x hx=>by cases hx;exact (mem_filter.mp hcC).2.1)
   (mem_filter.mp hc).2 (by omega) (r6.2 c hc)
 have pb:bigC=∅\/(∃ c,bigC={c})\/(∃ c₁ c₂,c₁ ≠ c₂/\bigC={c₁,c₂}):=by
  have h:bigC.card=0\/bigC.card=1\/bigC.card=2:=by omega
  rcases h with h0|h1|h2
  . exact Or.inl (card_eq_zero.mp h0)
  . exact Or.inr (Or.inl (card_eq_one.mp h1))
  . obtain ⟨a,b,hab,heq⟩:=card_eq_two.mp h2
    exact Or.inr (Or.inr ⟨a,b,hab,heq⟩)
 have nw:∀ x ∈ leafC,T.Adj r x:=fun x hx=>(mem_filter.mp (mem_filter.mp hx).1).2.1
 have oq:∀ x ∈ leafC,x ∈ ac T (some r) x:=fun x hx=>by
  rw[nb x (mem_filter.mp hx).1 (mem_filter.mp hx).2];simp
 have oi:∀ x ∈ leafC,∀ y ∈ leafC,¬ T.Adj x y:=fun x hx y hy=>by
  by_cases hxy:x=y
  . subst hxy;exact T.loopless.irrefl x
  . exact hnc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy x (oq x hx) y (oq y hy)
 let px:∀ (l:List (List (Fin n))),l.reverse.flatten.Perm l.flatten:=fun l=>by
  induction l with
  | nil=>simp
  | cons xs rs ihr=>
   simp only[List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil];exact List.perm_append_comm.trans (List.Perm.append_left xs ihr)
 have tw:∀ (sp₁:List (Fin n)) (lvs₁:List (List (Fin n)))
  (sp₂:List (Fin n)) (lvs₂:List (List (Fin n))) (lf:List (Fin n))
  (_hs1:1<=sp₁.length) (hl1:sp₁.length=lvs₁.length+1)
  (_hs2:1<=sp₂.length) (hl2:sp₂.length=lvs₂.length+1)
  (hnd1:(sp₁ ++ lvs₁.flatten).Nodup) (hnd2:(sp₂ ++ lvs₂.flatten).Nodup) (hndl:lf.Nodup)
  (hnr1:∀ x,x ∈ sp₁\/x ∈ lvs₁.flatten->x ≠ r)
  (hnr2:∀ x,x ∈ sp₂\/x ∈ lvs₂.flatten->x ≠ r)
  (hnlr:∀ x ∈ lf,x ∈ leafC)
  (hd12:∀ x y,(x ∈ sp₁\/x ∈ lvs₁.flatten)->(y ∈ sp₂\/y ∈ lvs₂.flatten)->x ≠ y)
  (hnc12:∀ x y,(x ∈ sp₁\/x ∈ lvs₁.flatten)->(y ∈ sp₂\/y ∈ lvs₂.flatten)->¬ T.Adj x y)
  (hdl1:∀ x ∈ lf,∀ y,(y ∈ sp₁\/y ∈ lvs₁.flatten)->x ≠ y)
  (hdl2:∀ x ∈ lf,∀ y,(y ∈ sp₂\/y ∈ lvs₂.flatten)->x ≠ y)
  (hncl1:∀ x ∈ leafC,∀ y,(y ∈ sp₁\/y ∈ lvs₁.flatten)->¬ T.Adj x y)
  (hncl2:∀ x ∈ leafC,∀ y,(y ∈ sp₂\/y ∈ lvs₂.flatten)->¬ T.Adj x y)
  (hr1:∀ (i:Nat) (hi:i < sp₁.length),T.Adj r (sp₁[i]'hi)↔i=0)
  (hr2:∀ (i:Nat) (hi:i < sp₂.length),T.Adj r (sp₂[i]'hi)↔i=0)
  (hrl1:∀ w ∈ lvs₁.flatten,¬ T.Adj r w) (hrl2:∀ w ∈ lvs₂.flatten,¬ T.Adj r w)
  (hss1:∀ (i j:Fin sp₁.length),T.Adj sp₁[i] sp₁[j]↔i.val+1=j.val\/j.val+1=i.val)
  (hss2:∀ (i j:Fin sp₂.length),T.Adj sp₂[i] sp₂[j]↔i.val+1=j.val\/j.val+1=i.val)
  (hsl1:∀ (i:Fin sp₁.length) (j:Fin lvs₁.length) (w:Fin n),w ∈ lvs₁[j]->(T.Adj sp₁[i] w↔i.val=j.val))
  (hsl2:∀ (i:Fin sp₂.length) (j:Fin lvs₂.length) (w:Fin n),w ∈ lvs₂[j]->(T.Adj sp₂[i] w↔i.val=j.val))
  (hll1:∀ v w,v ∈ lvs₁.flatten->w ∈ lvs₁.flatten->¬ T.Adj v w)
  (hll2:∀ v w,v ∈ lvs₂.flatten->w ∈ lvs₂.flatten->¬ T.Adj v w)
  (hcov:∀ v:Fin n,v=r\/(v ∈ sp₁\/v ∈ lvs₁.flatten)\/(v ∈ sp₂\/v ∈ lvs₂.flatten)\/v ∈ lf),∃ D:Digraph (Fin n),D.IsOrientation T/\ak D:=by
  intro sp₁ lvs₁ sp₂ lvs₂ lf hs1 hl1 hs2 hl2 hnd1 hnd2 hndl hnr1 hnr2 hnlr hd12 hnc12 hdl1 hdl2 hncl1 hncl2 hr1 hr2 hrl1 hrl2 hss1 hss2 hsl1 hsl2 hll1 hll2 hcov;have hf1:=px lvs₁;have wr:(sp₁.reverse ++ lvs₁.reverse.flatten).Nodup:=
   (List.Perm.append (List.reverse_perm sp₁) hf1).nodup_iff.mpr hnd1
  have hn1:=List.nodup_append.mp wr;have hn2:=List.nodup_append.mp hnd2;have _dk:∀ (i:Nat) (hi:i < sp₁.reverse.length),T.Adj r (sp₁.reverse[i]'hi)↔i=sp₁.length-1:=fun i hi=>by
   rw[List.getElem_reverse hi,hr1];simp at hi;omega
  refine fo
   { sp:=sp₁.reverse ++ r :: sp₂
     lvs:=lvs₁.reverse ++ lf :: lvs₂
     hlen:=by simp;omega
     nodup_all:=by
      rw[List.nodup_append];refine ⟨?_,?_,?_⟩
      . rw[List.nodup_append];refine ⟨hn1.1,List.nodup_cons.mpr ⟨fun h=>hnr2 r (Or.inl h) rfl,hn2.1⟩,fun x hx y hy heq=>by
         rw[heq] at hx;rcases List.mem_cons.mp hy with hyr|hy2
         . rw[hyr] at hx;exact hnr1 r (Or.inl (List.mem_reverse.mp hx)) rfl
         . exact hd12 y y (Or.inl (List.mem_reverse.mp hx)) (Or.inl hy2) rfl⟩
      . simp only[List.flatten_append,List.flatten_cons]
        rw[List.nodup_append];refine ⟨hn1.2.1,?_,fun x hx y hy heq=>by
         subst heq;rcases List.mem_append.mp hy with hyl|hy2
         . exact hdl1 x hyl x (Or.inr (hf1.mem_iff.mp hx)) rfl
         . exact hd12 x x (Or.inr (hf1.mem_iff.mp hx)) (Or.inr hy2) rfl⟩
        exact List.nodup_append.mpr ⟨hndl,hn2.2.1,fun x hx y hy heq=>by
         subst heq;exact hdl2 x hx x (Or.inr hy) rfl⟩
      . intro x hx y hy heq;subst heq
        simp only[List.mem_append,List.mem_cons] at hx;simp only[List.flatten_append,List.flatten_cons,List.mem_append] at hy;rcases hx with hx1|(rfl|hx2)
        . rcases hy with hy1|(hyl|hy2)
          . exact hn1.2.2 x hx1 x hy1 rfl
          . exact hdl1 x hyl x (Or.inl (List.mem_reverse.mp hx1)) rfl
          . exact hd12 x x (Or.inl (List.mem_reverse.mp hx1)) (Or.inr hy2) rfl
        . rcases hy with hy1|(hyl|hy2)
          . exact hnr1 x (Or.inr (hf1.mem_iff.mp hy1)) rfl
          . exact (nw x (hnlr x hyl)).ne rfl
          . exact hnr2 x (Or.inr hy2) rfl
        . rcases hy with hy1|(hyl|hy2)
          . exact hd12 x x (Or.inr (hf1.mem_iff.mp hy1)) (Or.inl hx2) rfl
          . exact hdl2 x hyl x (Or.inl hx2) rfl
          . exact hn2.2.2 x hx2 x hy2 rfl
     cover:=fun v=>by
      rcases hcov v with rfl|(h1|h2)|(h3|h4)|h5
      . exact Or.inl (by simp)
      . exact Or.inl (by simp[h1])
      . exact Or.inr (by simp[List.flatten_append,hf1.mem_iff.mpr h2])
      . exact Or.inl (by simp[h3])
      . exact Or.inr (by simp[List.flatten_append,List.flatten_cons,h4])
      . exact Or.inr (by simp[List.flatten_append,List.flatten_cons,h5])
     adj_sp_sp:=fun i j=>by
      have hi:=i.isLt;have hj:=j.isLt;simp only[List.length_append,List.length_reverse,List.length_cons] at hi hj;simp only[Fin.getElem_fin];by_cases h1:i.val < sp₁.length <;> by_cases h2:j.val < sp₁.length
      . rw[List.getElem_append_left (by simp[h1]),List.getElem_append_left (by simp[h2]),List.getElem_reverse,List.getElem_reverse]
        have hss:=hss1 ⟨sp₁.length-1 - i.val,by omega⟩ ⟨sp₁.length-1 - j.val,by omega⟩
        simp only[Fin.getElem_fin] at hss;rw[hss];omega
      . rw[List.getElem_append_left (by simp[h1]),List.getElem_append_right (by simp;omega)]
        by_cases hjr:j.val=sp₁.length
        . simp only[List.length_reverse,hjr,Nat.sub_self,List.getElem_cons_zero]
          rw[T.adj_comm,_dk i.val (by simp[h1])];omega
        . obtain ⟨dj,hdj⟩:∃ d,j.val-sp₁.length=d+1:=⟨j.val-sp₁.length-1,by omega⟩
          simp only[List.length_reverse,hdj,List.getElem_cons_succ];exact iff_of_false (hnc12 _ _ (Or.inl (List.mem_reverse.mp (List.getElem_mem (l:=sp₁.reverse) (by simp[h1])))) (Or.inl (List.getElem_mem _))) (by omega)
      . rw[List.getElem_append_right (by simp;omega),List.getElem_append_left (by simp[h2])]
        by_cases hir:i.val=sp₁.length
        . simp only[List.length_reverse,hir,Nat.sub_self,List.getElem_cons_zero]
          rw[_dk j.val (by simp[h2])];omega
        . obtain ⟨di,hdi⟩:∃ d,i.val-sp₁.length=d+1:=⟨i.val-sp₁.length-1,by omega⟩
          simp only[List.length_reverse,hdi,List.getElem_cons_succ];exact iff_of_false (fun h=>hnc12 _ _ (Or.inl (List.mem_reverse.mp (List.getElem_mem (l:=sp₁.reverse) (by simp[h2])))) (Or.inl (List.getElem_mem _)) h.symm) (by omega)
      . rw[List.getElem_append_right (by simp;omega),List.getElem_append_right (by simp;omega)]
        by_cases hir:i.val=sp₁.length <;> by_cases hjr:j.val=sp₁.length
        . have:i=j:=Fin.ext (by omega);subst this;simp
        . obtain ⟨dj,hdj⟩:∃ d,j.val-sp₁.length=d+1:=⟨j.val-sp₁.length-1,by omega⟩
          simp only[List.length_reverse,hir,Nat.sub_self,hdj,List.getElem_cons_zero,List.getElem_cons_succ];rw[hr2 dj (by omega)];omega
        . obtain ⟨di,hdi⟩:∃ d,i.val-sp₁.length=d+1:=⟨i.val-sp₁.length-1,by omega⟩
          simp only[List.length_reverse,hjr,Nat.sub_self,hdi,List.getElem_cons_zero,List.getElem_cons_succ];rw[T.adj_comm,hr2 di (by omega)];omega
        . obtain ⟨di,hdi⟩:∃ d,i.val-sp₁.length=d+1:=⟨i.val-sp₁.length-1,by omega⟩
          obtain ⟨dj,hdj⟩:∃ d,j.val-sp₁.length=d+1:=⟨j.val-sp₁.length-1,by omega⟩
          simp only[List.length_reverse,hdi,hdj,List.getElem_cons_succ];have hss:=hss2 ⟨di,by omega⟩ ⟨dj,by omega⟩
          simp only[Fin.getElem_fin] at hss;rw[hss];omega
     adj_sp_lf:=fun i j w hw=>by
      have hi:=i.isLt;have hj:=j.isLt;simp only[List.length_append,List.length_reverse,List.length_cons] at hi hj;simp only[Fin.getElem_fin] at hw ⊢;by_cases hjl:j.val < lvs₁.length
      . rw[List.getElem_append_left (by simp[hjl]),List.getElem_reverse] at hw
        have hwm:w ∈ lvs₁.reverse.flatten:=hf1.mem_iff.mpr (List.mem_flatten.mpr ⟨_,List.getElem_mem _,hw⟩);by_cases hi1:i.val < sp₁.length
        . rw[List.getElem_append_left (by simp[hi1]),List.getElem_reverse]
          have hsl:=hsl1 ⟨sp₁.length-1 - i.val,by omega⟩ ⟨lvs₁.length-1 - j.val,by omega⟩ w hw
          simp only[Fin.getElem_fin] at hsl;rw[hsl];omega
        . rw[List.getElem_append_right (by simp;omega)]
          by_cases hir:i.val=sp₁.length
          . simp only[List.length_reverse,hir,Nat.sub_self,List.getElem_cons_zero]
            exact iff_of_false (hrl1 w (hf1.mem_iff.mp hwm)) (by omega)
          . obtain ⟨di,hdi⟩:∃ d,i.val-sp₁.length=d+1:=⟨i.val-sp₁.length-1,by omega⟩
            simp only[List.length_reverse,hdi,List.getElem_cons_succ];exact iff_of_false (fun h=>hnc12 w _ (Or.inr (hf1.mem_iff.mp hwm)) (Or.inl (List.getElem_mem _)) h.symm) (by omega)
      . rw[List.getElem_append_right (by simp;omega)] at hw
        by_cases hjl2:j.val=lvs₁.length
        . simp only[List.length_reverse,hjl2,Nat.sub_self,List.getElem_cons_zero] at hw
          have hwl:=hnlr w hw;by_cases hi1:i.val < sp₁.length
          . rw[List.getElem_append_left (by simp[hi1])]
            exact iff_of_false (fun h=>hncl1 w hwl _ (Or.inl (List.mem_reverse.mp (List.getElem_mem (l:=sp₁.reverse) (by simp[hi1])))) h.symm) (by omega)
          . rw[List.getElem_append_right (by simp;omega)]
            by_cases hir:i.val=sp₁.length
            . simp only[List.length_reverse,hir,Nat.sub_self,List.getElem_cons_zero,nw w hwl,true_iff];omega
            . obtain ⟨di,hdi⟩:∃ d,i.val-sp₁.length=d+1:=⟨i.val-sp₁.length-1,by omega⟩
              simp only[List.length_reverse,hdi,List.getElem_cons_succ];exact iff_of_false (fun h=>hncl2 w hwl _ (Or.inl (List.getElem_mem (l:=sp₂) (by omega))) h.symm) (by omega)
        . obtain ⟨dj,hdj⟩:∃ d,j.val-lvs₁.length=d+1:=⟨j.val-lvs₁.length-1,by omega⟩
          simp only[List.length_reverse,hdj,List.getElem_cons_succ] at hw;have hwm:w ∈ lvs₂.flatten:=List.mem_flatten.mpr ⟨_,List.getElem_mem _,hw⟩;by_cases hi1:i.val < sp₁.length
          . rw[List.getElem_append_left (by simp[hi1])]
            exact iff_of_false (hnc12 _ w (Or.inl (List.mem_reverse.mp (List.getElem_mem (l:=sp₁.reverse) (by simp[hi1])))) (Or.inr hwm)) (by omega)
          . rw[List.getElem_append_right (by simp;omega)]
            by_cases hir:i.val=sp₁.length
            . simp only[List.length_reverse,hir,Nat.sub_self,List.getElem_cons_zero,hrl2 w hwm,false_iff];omega
            . obtain ⟨di,hdi⟩:∃ d,i.val-sp₁.length=d+1:=⟨i.val-sp₁.length-1,by omega⟩
              simp only[List.length_reverse,hdi,List.getElem_cons_succ];have hsl:=hsl2 ⟨di,by omega⟩ ⟨dj,by omega⟩ w hw
              simp only[Fin.getElem_fin] at hsl;rw[hsl];omega
     adj_lf_lf:=fun v w hv hw=>by
      simp only[List.flatten_append,List.flatten_cons,List.mem_append] at hv hw;rcases hv with h1|(h2|h3) <;> rcases hw with h4|(h5|h6)
      . exact hll1 v w (hf1.mem_iff.mp h1) (hf1.mem_iff.mp h4)
      . intro h;exact hncl1 w (hnlr w h5) v (Or.inr (hf1.mem_iff.mp h1)) h.symm
      . exact hnc12 v w (Or.inr (hf1.mem_iff.mp h1)) (Or.inr h6)
      . exact hncl1 v (hnlr v h2) w (Or.inr (hf1.mem_iff.mp h4))
      . exact oi v (hnlr v h2) w (hnlr w h5)
      . exact hncl2 v (hnlr v h2) w (Or.inr h6)
      . intro h;exact hnc12 w v (Or.inr (hf1.mem_iff.mp h4)) (Or.inr h3) h.symm
      . intro h;exact hncl2 w (hnlr w h5) v (Or.inr h3) h.symm
      . exact hll2 v w h3 h6 }
 have o9:∀ c (hc:c ∈ bigC) (dc:i0 T (some r) c),(∀ x,x ∈ dc.sp\/x ∈ dc.lvs.flatten->x ≠ r) /\(∀ (i:Nat) (hi:i < dc.sp.length),T.Adj r (dc.sp[i]'hi)↔i=0) /\(∀ w ∈ dc.lvs.flatten,¬ T.Adj r w) /\(∀ x ∈ leafC,∀ y,y ∈ dc.sp\/y ∈ dc.lvs.flatten->x ≠ y) /\(∀ x ∈ leafC,∀ y,y ∈ dc.sp\/y ∈ dc.lvs.flatten->¬ T.Adj x y):=by
  intro c hc dc;have hcC:=(mem_filter.mp hc).1;have hch:∀ h0:0 < dc.sp.length,dc.sp[0]'h0=c:=fun h0=>by
   have hne:dc.sp ≠ []:=fun hn=>by simp[hn] at h0
   have:=dc.hsp_head;rw[List.head?_eq_some_head hne] at this;exact (List.head_eq_getElem hne).symm.trans (Option.some.inj this)
  refine ⟨fun x hx hxr=>hnu c hcC (hxr ▸ (dc.mem_iff x).mp hx),fun i hi=>by
   rw[hna c hcC _ ((dc.mem_iff _).mp (Or.inl (List.getElem_mem hi)))];have h0:=hch (by have:=dc.hsp_ne;omega)
   exact ⟨fun h=>by have:=congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (List.nodup_append.mp dc.nodup_all).1) (a₁:=⟨i,hi⟩) (a₂:=⟨0,by have:=dc.hsp_ne;omega⟩) (h.trans h0.symm));dsimp only at this;exact this,fun h=>by subst h;exact h0⟩,fun w hw=>by
   rw[hna c hcC w ((dc.mem_iff w).mp (Or.inr hw))];intro hwc;have hcm:c ∈ dc.sp:=Eq.subst (motive:=fun x=>x ∈ dc.sp) (hch (by have:=dc.hsp_ne;omega)) (List.getElem_mem (by have:=dc.hsp_ne;omega))
   exact (List.nodup_append.mp dc.nodup_all).2.2 c hcm w hw hwc.symm,fun x hx y hy hxy=>by subst hxy;exact Finset.disjoint_left.mp (nz x (mem_filter.mp hx).1 c hcC (fun h=>by subst h;have:=(mem_filter.mp hx).2;have:=(mem_filter.mp hc).2;omega)) (oq x hx) ((dc.mem_iff x).mp hy),fun x hx y hy=>hnc x (mem_filter.mp hx).1 c hcC (fun h=>by subst h;have:=(mem_filter.mp hx).2;have:=(mem_filter.mp hc).2;omega) x (oq x hx) y ((dc.mem_iff y).mp hy)⟩
 rcases pb with h0|⟨c,hc_eq⟩|⟨c₁,c₂,hne12,h12_eq⟩
 ·
  have yo:∑ v ∈ leafC,(ac T (some r) v).card=leafC.card:=by rw[card_eq_sum_ones];exact sum_congr rfl fun v hv=>(mem_filter.mp hv).2
  have _fp:C=leafC:=ext fun v=>⟨fun hv=>(ol v hv).resolve_left (by simp[h0]),fun hv=>(mem_filter.mp hv).1⟩
  have _ib:2<=leafC.card:=by rw[_fp,yo] at nq;omega
  obtain ⟨a,ha⟩:=card_pos.mp (by omega:0 < leafC.card)
  obtain ⟨b,hb⟩:=card_pos.mp (by rw[card_erase_of_mem ha];omega:0 < (leafC.erase a).card)
  have hba:b ≠ a:=(mem_erase.mp hb).1;have hbl:b ∈ leafC:=(mem_erase.mp hb).2;refine tw [a] [] [b] [] ((leafC.erase a).erase b).toList (by simp) (by simp) (by simp) (by simp)
   (by simp) (by simp) (nodup_toList _)
   (by rintro x (hx|hx) <;> simp at hx;rw[hx];exact (nw a ha).ne.symm)
   (by rintro x (hx|hx) <;> simp at hx;rw[hx];exact (nw b hbl).ne.symm)
   (fun x hx=>(mem_erase.mp (mem_erase.mp (mem_toList.mp hx)).2).2)
   (by rintro x y (hx|hx) (hy|hy) <;> simp at hx hy;rw[hx,hy];exact hba.symm)
   (by rintro x y (hx|hx) (hy|hy) <;> simp at hx hy;rw[hx,hy];exact oi a ha b hbl)
   (fun x hx y hy hxy=>by subst hxy;rcases hy with hy|hy <;> simp at hy;subst hy;exact (mem_erase.mp (mem_erase.mp (mem_toList.mp hx)).2).1 rfl)
   (fun x hx y hy hxy=>by subst hxy;rcases hy with hy|hy <;> simp at hy;subst hy;exact (mem_erase.mp (mem_toList.mp hx)).1 rfl)
   (by rintro x hx y (hy|hy) <;> simp at hy;rw[hy];exact oi x hx a ha)
   (by rintro x hx y (hy|hy) <;> simp at hy;rw[hy];exact oi x hx b hbl)
   (fun i hi=>by simp only[List.length_singleton,Nat.lt_one_iff] at hi;subst hi;simp[nw a ha])
   (fun i hi=>by simp only[List.length_singleton,Nat.lt_one_iff] at hi;subst hi;simp[nw b hbl])
   (by simp) (by simp)
   (fun i j=>by fin_cases i;fin_cases j;simp) (fun i j=>by fin_cases i;fin_cases j;simp)
   (fun _ j=>j.elim0) (fun _ j=>j.elim0) (by simp) (by simp)
   (fun v=>by
    have hv:v ∈ ac T none r:=by rw[cr hT r];simp
    rw[nh,_fp] at hv;rcases mem_insert.mp hv with rfl|nc
    . exact Or.inl rfl
    . obtain ⟨x,hx,hvx⟩:=mem_biUnion.mp nc
      rw[nb x (mem_filter.mp hx).1 (mem_filter.mp hx).2,mem_singleton] at hvx;subst hvx;by_cases hva:v=a;exact Or.inr (Or.inl (Or.inl (by simp[hva])))
      by_cases hvb:v=b;exact Or.inr (Or.inr (Or.inl (Or.inl (by simp[hvb]))))
      exact Or.inr (Or.inr (Or.inr (mem_toList.mpr (mem_erase.mpr ⟨hvb,mem_erase.mpr ⟨hva,hx⟩⟩)))))
 ·
  have t7:c ∈ bigC:=by rw[hc_eq];simp
  have hcC:c ∈ C:=(mem_filter.mp t7).1;obtain ⟨dc⟩:=rz c t7;obtain ⟨hnr,hrsp,hrlv,hdl,hncl⟩:=o9 c t7 dc;have r2:∀ v:Fin n,v=r\/v ∈ leafC\/v ∈ ac T (some r) c:=fun v=>by
   have hv:v ∈ ac T none r:=by rw[cr hT r];simp
   rw[nh] at hv;rcases mem_insert.mp hv with rfl|nc
   . exact Or.inl rfl
   . obtain ⟨x,hx,hvx⟩:=mem_biUnion.mp nc
     rcases ol x hx with hxb|hxl
     . rw[hc_eq,mem_singleton] at hxb;subst hxb;exact Or.inr (Or.inr hvx)
     . rw[nb x (mem_filter.mp hxl).1 (mem_filter.mp hxl).2,mem_singleton] at hvx;subst hvx;exact Or.inr (Or.inl hxl)
  by_cases hlf0:leafC=∅
  . have hf1:=px dc.lvs
    have wr:(dc.sp.reverse ++ dc.lvs.reverse.flatten).Nodup:=
     (List.Perm.append (List.reverse_perm dc.sp) hf1).nodup_iff.mpr dc.nodup_all
    have hri:∀ (i:Nat) (hi:i < dc.sp.reverse.length),T.Adj r (dc.sp.reverse[i]'hi)↔i=dc.sp.length-1:=fun i hi=>by
     rw[List.getElem_reverse hi,hrsp];simp at hi;omega
    refine fo
     { sp:=dc.sp.reverse ++ [r]
       lvs:=dc.lvs.reverse
       hlen:=by simp[dc.hlen]
       nodup_all:=by
        have h1:=List.nodup_append.mp wr;rw[List.nodup_append];refine ⟨?_,h1.2.1,fun a ha b hb heq=>by
         rw[heq] at ha;rcases List.mem_append.mp ha with hsp|hsr
         . exact h1.2.2 b hsp b hb rfl
         . rw[List.mem_singleton.mp hsr] at hb;exact hnr r (Or.inr (hf1.mem_iff.mp hb)) rfl⟩
        exact List.nodup_append.mpr ⟨h1.1,List.nodup_singleton _,fun a ha b hb heq=>by
         rw[List.mem_singleton.mp hb] at heq;rw[heq] at ha;exact hnr r (Or.inl (List.mem_reverse.mp ha)) rfl⟩
       cover:=fun v=>by
        rcases r2 v with rfl|hl|hs
        . exact Or.inl (by simp)
        . simp[hlf0] at hl
        . rcases (dc.mem_iff v).mpr hs with h1|h2
          . exact Or.inl (List.mem_append_left _ (List.mem_reverse.mpr h1))
          . exact Or.inr (hf1.mem_iff.mpr h2)
       adj_sp_sp:=fun i j=>by
        have hi:=i.isLt;have hj:=j.isLt;simp only[List.length_append,List.length_reverse,List.length_singleton] at hi hj;simp only[Fin.getElem_fin];by_cases h1:i.val < dc.sp.length <;> by_cases h2:j.val < dc.sp.length
        . rw[List.getElem_append_left (by simp[h1]),List.getElem_append_left (by simp[h2]),List.getElem_reverse,List.getElem_reverse]
          have hss:=dc.adj_sp_sp ⟨dc.sp.length-1 - i.val,by omega⟩ ⟨dc.sp.length-1 - j.val,by omega⟩
          simp only[Fin.getElem_fin] at hss;rw[hss];omega
        . have ui:j.val=dc.sp.length:=by omega
          rw[List.getElem_append_left (by simp[h1]),List.getElem_append_right (by simp[ui])]
          simp only[List.length_reverse,ui,Nat.sub_self,List.getElem_singleton];rw[T.adj_comm,hri i.val (by simp[h1])];omega
        . have sy:i.val=dc.sp.length:=by omega
          rw[List.getElem_append_right (by simp[sy]),List.getElem_append_left (by simp[h2])]
          simp only[List.length_reverse,sy,Nat.sub_self,List.getElem_singleton];rw[hri j.val (by simp[h2])];omega
        . have:i=j:=Fin.ext (by omega);subst this;simp
       adj_sp_lf:=fun i j w hw=>by
        have hi:=i.isLt;have hj:=j.isLt;simp only[List.length_append,List.length_reverse,List.length_singleton] at hi;simp only[List.length_reverse] at hj;simp only[Fin.getElem_fin] at hw ⊢;rw[List.getElem_reverse] at hw;by_cases h1:i.val < dc.sp.length
        . rw[List.getElem_append_left (by simp[h1]),List.getElem_reverse]
          have hsl:=dc.adj_sp_lf ⟨dc.sp.length-1 - i.val,by omega⟩ ⟨dc.lvs.length-1 - j.val,by omega⟩ w hw
          simp only[Fin.getElem_fin] at hsl;rw[hsl];have:=dc.hlen;omega
        . have sy:i.val=dc.sp.length:=by omega
          rw[List.getElem_append_right (by simp[sy])]
          simp only[List.length_reverse,sy,Nat.sub_self,List.getElem_singleton];exact iff_of_false (hrlv w (List.mem_flatten.mpr ⟨_,List.getElem_mem _,hw⟩)) (by have:=dc.hlen;omega)
       adj_lf_lf:=fun v w hv hw=>dc.adj_lf_lf v w (hf1.mem_iff.mp hv) (hf1.mem_iff.mp hw) }
  . obtain ⟨a,ha⟩:=nonempty_iff_ne_empty.mpr hlf0
    refine tw dc.sp dc.lvs [a] [] (leafC.erase a).toList (by have:=dc.hsp_ne;omega) dc.hlen (by simp) (by simp)
     dc.nodup_all (by simp) (nodup_toList _) hnr
     (by rintro x (hx|hx) <;> simp at hx;rw[hx];exact (nw a ha).ne.symm)
     (fun x hx=>(mem_erase.mp (mem_toList.mp hx)).2)
     (by rintro x y hx (hy|hy) <;> simp at hy;rw[hy];exact (hdl a ha x hx).symm)
     (by rintro x y hx (hy|hy) <;> simp at hy;rw[hy];exact fun h=>hncl a ha x hx h.symm)
     (fun x hx=>hdl x (mem_erase.mp (mem_toList.mp hx)).2)
     (fun x hx y hy hxy=>by subst hxy;rcases hy with hy|hy <;> simp at hy;subst hy;exact (mem_erase.mp (mem_toList.mp hx)).1 rfl)
     hncl
     (by rintro x hx y (hy|hy) <;> simp at hy;rw[hy];exact oi x hx a ha)
     hrsp (fun i hi=>by simp only[List.length_singleton,Nat.lt_one_iff] at hi;subst hi;simp[nw a ha])
     hrlv (by simp) dc.adj_sp_sp (fun i j=>by fin_cases i;fin_cases j;simp)
     dc.adj_sp_lf (fun _ j=>j.elim0) dc.adj_lf_lf (by simp)
     (fun v=>by
      rcases r2 v with rfl|hl|hs
      . exact Or.inl rfl
      . by_cases hva:v=a
        . exact Or.inr (Or.inr (Or.inl (Or.inl (by simp[hva]))))
        . exact Or.inr (Or.inr (Or.inr (mem_toList.mpr (mem_erase.mpr ⟨hva,hl⟩))))
      . exact Or.inr (Or.inl ((dc.mem_iff v).mpr hs)))
 ·
  have r5:c₁ ∈ bigC:=by rw[h12_eq];simp
  have r4:c₂ ∈ bigC:=by rw[h12_eq];simp
  have _e8:c₁ ∈ C:=(mem_filter.mp r5).1;have _e7:c₂ ∈ C:=(mem_filter.mp r4).1;obtain ⟨dc1⟩:=rz c₁ r5;obtain ⟨dc2⟩:=rz c₂ r4;obtain ⟨hnr1,hr1,hrl1,hdl1,hncl1⟩:=o9 c₁ r5 dc1;obtain ⟨hnr2,hr2,hrl2,hdl2,hncl2⟩:=o9 c₂ r4 dc2;refine tw dc1.sp dc1.lvs dc2.sp dc2.lvs leafC.toList (by have:=dc1.hsp_ne;omega) dc1.hlen
   (by have:=dc2.hsp_ne;omega) dc2.hlen dc1.nodup_all dc2.nodup_all (nodup_toList _)
   hnr1 hnr2 (fun _ hx=>mem_toList.mp hx)
   (fun x y hx hy hxy=>Finset.disjoint_left.mp (nz c₁ _e8 c₂ _e7 hne12) ((dc1.mem_iff x).mp hx) (hxy ▸ (dc2.mem_iff y).mp hy))
   (fun x y hx hy=>hnc c₁ _e8 c₂ _e7 hne12 x ((dc1.mem_iff x).mp hx) y ((dc2.mem_iff y).mp hy))
   (fun x hx=>hdl1 x (mem_toList.mp hx)) (fun x hx=>hdl2 x (mem_toList.mp hx)) hncl1 hncl2 hr1 hr2 hrl1 hrl2 dc1.adj_sp_sp dc2.adj_sp_sp dc1.adj_sp_lf dc2.adj_sp_lf dc1.adj_lf_lf dc2.adj_lf_lf
   (fun v=>by
    have hv:v ∈ ac T none r:=by rw[cr hT r];simp
    rw[nh] at hv;rcases mem_insert.mp hv with rfl|nc
    . exact Or.inl rfl
    . obtain ⟨x,hx,hvx⟩:=mem_biUnion.mp nc
      rcases ol x hx with hxb|hxl
      . rw[h12_eq,mem_insert,mem_singleton] at hxb
        rcases hxb with rfl|rfl
        . exact Or.inr (Or.inl ((dc1.mem_iff v).mpr hvx))
        . exact Or.inr (Or.inr (Or.inl ((dc2.mem_iff v).mpr hvx)))
      . rw[nb x (mem_filter.mp hxl).1 (mem_filter.mp hxl).2,mem_singleton] at hvx;subst hvx
        exact Or.inr (Or.inr (Or.inr (mem_toList.mpr hxl))))
theorem kw {n:Nat} [NeZero n] (T:SimpleGraph (Fin n)) (hT:T.IsTree) :∃ r:Fin n,∀ c:Fin n,T.Adj r c->(bl T r c).card<=n/2:=by
 let qw:Fin n->Nat:=fun r=>
  (univ.filter (T.Adj r)).sup fun c=>(bl T r c).card
 obtain ⟨r,_,hr_min⟩:=exists_min_image univ qw univ_nonempty;refine ⟨r,fun c hrc=> ?_⟩
 by_contra hgt;push Not at hgt
 have h1:n < 2*(bl T r c).card:=by omega
 have _d5:qw c < qw r:=by
  have _cl:∀ c':Fin n,T.Adj c c'->(bl T c c').card < (bl T r c).card:=by
   intro c' hcc';by_cases hcr:c'=r
   . subst c'
     have nd:bl T c r ⊆ univ \ bl T r c:=by
      intro v hv;simp only[bl,ac,mem_filter,mem_univ,true_and,mem_sdiff,not_exists] at hv ⊢;obtain ⟨q,hcq⟩:=hv;intro p hrp;let p':=p.bypass;let q':=q.bypass;have zd:r ∉ p'.support:=fun h=>hrp r rfl (p.support_bypass_subset_support h)
      have y7:c ∉ q'.support:=fun h=>hcq c rfl (q.support_bypass_subset_support h)
      have tn:(Walk.cons hrc p').IsPath:=
       Walk.IsPath.cons p.bypass_isPath zd
      have m7:=(hT.existsUnique_path r v).unique tn q.bypass_isPath;have q8:c ∈ q'.support:=by
       have:c ∈ (Walk.cons hrc p').support:=by simp[p'.start_mem_support]
       simpa [m7] using this
      exact y7 q8
     have pl:=card_le_card nd;rw[card_sdiff,inter_univ,card_univ,Fintype.card_fin] at pl;omega
   . have nd:bl T c c' ⊆ (bl T r c).erase c:=by
      intro v hv;simp only[bl,ac,mem_filter,mem_univ,true_and,mem_erase] at hv ⊢;obtain ⟨p,hcp⟩:=hv;refine ⟨fun hvc=>hcp c rfl (by rw[<-hvc];exact p.end_mem_support),?_⟩
      have hrp:r ∉ p.support:=by
       intro hr_in;let p':=(p.takeUntil r hr_in).bypass;have _he:c ∉ p'.support:=fun h=>
        hcp c rfl (p.support_takeUntil_subset_support hr_in ((p.takeUntil r hr_in).support_bypass_subset_support h))
       have tn:(Walk.cons hcc' p').IsPath:=
        Walk.IsPath.cons (p.takeUntil r hr_in).bypass_isPath _he
       have tm:(Walk.cons hrc.symm Walk.nil).IsPath:=
        Walk.IsPath.cons Walk.IsPath.nil (by simp[hrc.ne.symm])
       have m7:=(hT.existsUnique_path c r).unique tn tm;have hlen:=congrArg Walk.length m7;simp only[Walk.length_cons,Walk.length_nil] at hlen;exact hcr (Walk.eq_of_length_eq_zero (by omega:p'.length=0))
      exact ⟨Walk.cons hcc' p,fun x hx h_in=>by
       cases hx;simp only[Walk.support_cons,List.mem_cons] at h_in;rcases h_in with h|h;exact hrc.ne h;exact hrp h⟩
     have o0:c ∈ bl T r c:=al (by simp[hrc.ne])
     have pl:=card_le_card nd;rw[card_erase_of_mem o0] at pl;have nl:0 < (bl T r c).card:=card_pos.mpr ⟨c,o0⟩;omega
  have _fu:qw c < (bl T r c).card:=by
   unfold qw;refine Finset.sup_lt_iff (by omega:0 < (bl T r c).card) |>.mpr ?_
   intro c' hc';exact _cl c' (mem_filter.mp hc').2
  have _hz:(bl T r c).card<=qw r:=
   le_sup (f:=fun x=>(bl T r x).card) (by simp[hrc])
  omega
 exact not_lt_of_ge (hr_min c (mem_univ c)) _d5
lemma k9 {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree) :∀ (fuel:Nat) (parent:Option (Fin n)) (u:Fin n),(∀ x,parent=some x->T.Adj x u)->(ac T parent u).card<=fuel ->(ad T fuel parent u).isRigid=false->∃ (w:Fin n) (pw:Option (Fin n)) (v₁ v₂:Fin n),(∀ x,pw=some x->T.Adj x w) /\T.Adj w v₁/\some v₁ ≠ pw /\T.Adj w v₂/\some v₂ ≠ pw /\v₁ ≠ v₂ /\ad T n (some w) v₁=ad T n (some w) v₂:=by
 intro fuel;induction fuel with
 | zero=>
  intro parent u hpar hle _;have nl:0 < (ac T parent u).card:=card_pos.mpr
   ⟨u,al (fun h=>T.loopless.irrefl u (hpar u h))⟩
  omega
 | succ f ih=>
  intro parent u hpar hle hnr;obtain ⟨hnu,nz,nh,_,_⟩:=ba hT hpar;set C:=univ.filter fun v:Fin n=>T.Adj u v/\some v ≠ parent
  have nq:(ac T parent u).card=1+∑ v ∈ C,(ac T (some u) v).card:=by
   rw[nh,card_insert_of_notMem,card_biUnion]
   . omega
   . intro a ha b hb hne;exact nz a ha b hb hne
   . intro h;obtain ⟨v,hv,huv⟩:=mem_biUnion.mp h;exact hnu v hv huv
  simp only[ad,af.isRigid_node_eq,Bool.and_eq_false_iff,List.all_eq_false] at hnr;rcases hnr with hns|⟨t,ht_mem,htnr⟩
  ·
   have _g8:∀ (l:List af),l.Pairwise (fun a b=>a.toBits<=b.toBits)->an l=false->∃ x,2<=l.count x:=by
    intro l;induction l with
    | nil=>simp[an]
    | cons a r ihl=>
     cases r with
     | nil=>simp[an]
     | cons b r'=>
      intro hpw hns';simp only[an,Bool.and_eq_false_iff,decide_eq_false_iff_not,not_lt] at hns';rcases hns' with hle'|hrns
      . have hab:a=b:=af.toBits_inj (le_antisymm ((List.pairwise_cons.mp hpw).1 b (by simp)) hle')
        subst hab;exact ⟨a,by simp⟩
      . obtain ⟨x,hx⟩:=ihl (List.pairwise_cons.mp hpw).2 hrns
        exact ⟨x,Nat.le_trans hx (by rw[List.count_cons (l:=b :: r')];split_ifs;exact Nat.le_succ _;exact le_rfl)⟩
   obtain ⟨x,hx2⟩:=_g8 _ (ek _) hns;rw[(br _).count_eq x] at hx2;have hnd:¬ (C.toList.map fun v=>ad T f (some u) v).Nodup:=fun hnd=>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide:1 < 2) hx2) (List.nodup_iff_count_le_one.mp hnd x)
   have xh:∃ v₁ ∈ C,∃ v₂ ∈ C,v₁ ≠ v₂ /\ad T f (some u) v₁=ad T f (some u) v₂:=by
    have _dw:=List.nodup_iff_injective_getElem.not.mp hnd;simp only[Function.Injective,not_forall] at _dw;obtain ⟨i,j,hij_eq,hij_ne⟩:=_dw;have hlen:(C.toList.map fun v=>ad T f (some u) v).length=C.toList.length:=by simp
    let i':Fin C.toList.length:=⟨i.val,by omega⟩
    let j':Fin C.toList.length:=⟨j.val,by omega⟩
    refine ⟨C.toList[i'],mem_toList.mp (List.getElem_mem i'.isLt),C.toList[j'],mem_toList.mp (List.getElem_mem j'.isLt),?_,?_⟩
    . intro hv
      exact hij_ne (Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp (nodup_toList C)) hv)))
    . simpa using hij_eq
   obtain ⟨v₁,hv₁,v₂,hv₂,hne12,heqf⟩:=xh;have hc1:=single_le_sum (fun y _=>Nat.zero_le (ac T (some u) y).card) hv₁
   have hc2:=single_le_sum (fun y _=>Nat.zero_le (ac T (some u) y).card) hv₂
   have hu1:∀ z,some u=some z->T.Adj z v₁:=fun z hz=>by cases hz;exact (mem_filter.mp hv₁).2.1
   have hu2:∀ z,some u=some z->T.Adj z v₂:=fun z hz=>by cases hz;exact (mem_filter.mp hv₂).2.1
   have hb1:(ac T (some u) v₁).card<=n:=by simpa using card_le_univ (ac T (some u) v₁)
   have hb2:(ac T (some u) v₂).card<=n:=by simpa using card_le_univ (ac T (some u) v₂)
   exact ⟨u,parent,v₁,v₂,hpar,(mem_filter.mp hv₁).2.1,(mem_filter.mp hv₁).2.2,(mem_filter.mp hv₂).2.1,(mem_filter.mp hv₂).2.2,hne12,(bk hT n f (some u) v₁ hu1 hb1 (by omega)).trans
    (heqf.trans (bk hT f n (some u) v₂ hu2 (by omega) hb2))⟩
  . have nc:=(br _).mem_iff.mp ht_mem
    obtain ⟨v,hv_l,rfl⟩:=List.mem_map.mp nc;have hvC:=mem_toList.mp hv_l;have se:=single_le_sum (fun y _=>Nat.zero_le (ac T (some u) y).card) hvC
    have _ed:(ac T (some u) v).card<=f:=by
     have h1:(ac T (some u) v).card<=∑ y ∈ C,(ac T (some u) y).card:=se;have h2:1+∑ y ∈ C,(ac T (some u) y).card<=f+1:=by rwa [<-nq]
     omega
    exact ih (some u) v (fun x hx=>by cases hx;exact (mem_filter.mp hvC).2.1) _ed
     (Bool.eq_false_iff.mpr (by simpa using htnr))
lemma cy {n:Nat} {T:SimpleGraph (Fin n)} (hT:T.IsTree)
 (S:Finset (Fin n)) (u:Fin n) (hu:u ∈ S)
 (hclosed:∀ v ∈ S,∀ p:T.Walk u v,p.IsPath->∀ x ∈ p.support,x ∈ S) :(T.induce (S:Set (Fin n))).IsTree:=by
 have _ec:∀ {a b:Fin n} (p:T.Walk a b) (hp:∀ x ∈ p.support,x ∈ S),∃ q:(T.induce (S:Set (Fin n))).Walk ⟨a,hp a p.start_mem_support⟩ ⟨b,hp b p.end_mem_support⟩,q.map (Embedding.induce (S:Set (Fin n))).toHom=p:=by
  intro a b p;induction p with
  | nil=>intro hp;exact ⟨Walk.nil,rfl⟩
  | cons n5 r ih=>
   intro hp;have hpr:∀ x ∈ r.support,x ∈ S:=fun x hx=>hp x (List.mem_cons_of_mem _ hx)
   obtain ⟨q,hq⟩:=ih hpr;refine ⟨Walk.cons (show (T.induce (S:Set (Fin n))).Adj ⟨_,hp _ (by simp)⟩ ⟨_,hpr _ r.start_mem_support⟩ from n5) q,by simp[hq]⟩
 have xp:(T.induce (S:Set (Fin n))).Connected:=by
  have hru:∀ v:↥S,(T.induce (S:Set (Fin n))).Reachable ⟨u,hu⟩ v:=fun v=>by
   obtain ⟨p,hp⟩:=hT.existsUnique_path u v.val;obtain ⟨q,_⟩:=_ec p (hclosed v.val v.property p hp.1);exact ⟨q⟩
  exact @Connected.mk _ _ (fun a b=>(hru a).symm.trans (hru b)) ⟨⟨u,hu⟩⟩
 have xz:(T.induce (S:Set (Fin n))).IsAcyclic:=fun v p hp=>
  hT.isAcyclic (p.map (Embedding.induce (G:=T) (S:Set (Fin n))).toHom)
   (hp.map (Embedding.induce (G:=T) (S:Set (Fin n))).injective)
 exact ⟨xp,xz⟩
lemma ei {V:Type} [DecidableEq V] {G:SimpleGraph V}
 {w y x:V} (p:G.Walk w x) (hp:p.IsPath) (hy:y ∈ p.support) (hne:w ≠ y) :w ∉ (p.dropUntil y hy).support:=fun h=>by
 have hnd:=hp.support_nodup;have hsp:p.support=(p.takeUntil y hy).support ++ (p.dropUntil y hy).support.tail:=by have hs:=congrArg Walk.support (p.take_spec hy).symm;rw[Walk.support_append] at hs;exact hs
 have htl:w ∈ (p.dropUntil y hy).support.tail:=by
  have qo:∀ {a b:V} (q:G.Walk a b),w ∈ q.support->w ≠ a->w ∈ q.support.tail:=by
   rintro _ _ q hq hne'
   cases q with
   | nil=>exact (hne' (by simpa using hq)).elim
   | cons _ r=>exact (List.mem_cons.mp hq).resolve_left hne'
  exact qo _ h hne
 rw[hsp,List.nodup_append] at hnd;exact hnd.2.2 w (p.takeUntil y hy).start_mem_support w htl rfl
theorem i4 :∀ (n:Nat) (T:SimpleGraph (Fin n)),T.IsTree->n<=14 ->∃ D:Digraph (Fin n),D.IsOrientation T/\ak D:=by
 intro n;induction n using Nat.strong_induction_on with
 | h n ih=>
  intro T hT hn;cases n with
  | zero=>
   refine ⟨⟨fun u _=>u.elim0⟩,⟨fun u _=>u.elim0,fun u _=>u.elim0⟩,f7⟩
  | succ k=>
   have:NeZero (k+1):=⟨Nat.succ_ne_zero k⟩;obtain ⟨r,hcent⟩:=kw T hT;let n9:=ad T (k+1) none r;have t8:(ac T none r).card=k+1:=by rw[cr hT r];simp
   have ry:∀ (S:Finset (Fin (k+1))),S.card < k+1->(T.induce (S:Set (Fin (k+1)))).IsTree->∃ D:Digraph ↥S,D.IsOrientation (T.induce (S:Set (Fin (k+1))))/\ak D:=by
    intro S hlt hST;let e:=Fintype.equivFin ↥S;have x3:Fintype.card ↥S=S.card:=Fintype.card_coe S;let T':SimpleGraph (Fin S.card):=(T.induce (S:Set _)).comap (e.trans (finCongr x3)).symm;let iso:T.induce (S:Set _) ≃g T':={ toEquiv:=e.trans (finCongr x3),map_rel_iff':=by intro a b;simp[T'] }
    exact bv iso (ih S.card hlt T' (iso.isTree_iff.mp hST) (by omega))
   have ox:∀ (u v:Fin (k+1)),T.Adj u v->∀ w ∈ ac T (some u) v,∀ p:T.Walk v w,p.IsPath->∀ x ∈ p.support,x ∈ ac T (some u) v:=by
    intro u v huv w hw p hp x hx;have ⟨_,_,_,_,_⟩:=ba hT (parent:=some u) (u:=v) (fun y hy=>by cases hy;exact huv)
    simp only[ac,mem_filter,mem_univ,true_and] at hw ⊢;obtain ⟨q,huq⟩:=hw;have m7:=(hT.existsUnique_path v w).unique hp q.bypass_isPath;have hup:u ∉ p.support:=by rw[m7];exact fun h=>huq u rfl (q.support_bypass_subset_support h)
    exact ⟨p.takeUntil x hx,fun y hy h=>by cases hy;exact hup (p.support_takeUntil_subset_support hx h)⟩
   by_cases hrig:n9.isRigid=false
   . obtain ⟨w,pw,v₁,v₂,hpw,hw1,wq,hw2,hne2,hne12,heq_sub⟩:=
      k9 hT (k+1) none r (fun _ h=>by cases h) t8.le hrig
     obtain ⟨_,hdisj_w,_,hnc_w,hna_w⟩:=ba hT hpw;set Cw:=univ.filter fun v:Fin (k+1)=>T.Adj w v/\some v ≠ pw
     have uu:v₁ ∈ Cw:=mem_filter.mpr ⟨mem_univ _,hw1,wq⟩;have ut:v₂ ∈ Cw:=mem_filter.mpr ⟨mem_univ _,hw2,hne2⟩;set S₁:=ac T (some w) v₁;set S₂:=ac T (some w) v₂;set B:=univ \ (S₁ ∪ S₂);have p7:v₁ ∈ S₁:=al (by simp[hw1.ne])
     have _ay:v₂ ∈ S₂:=al (by simp[hw2.ne])
     have pz:w ∈ B:=by
      have ⟨hnu_w,_,_,_,_⟩:=ba hT hpw;exact mem_sdiff.mpr ⟨mem_univ _,by
       intro hu;rcases mem_union.mp hu with h1|h2
       . exact hnu_w v₁ uu h1
       . exact hnu_w v₂ ut h2⟩
     have _cv:S₁.card < k+1:=by
      have nd:S₁ ⊆ univ.erase w:=fun x hx=>mem_erase.mpr
       ⟨fun h=>(mem_sdiff.mp pz).2 (mem_union_left _ (h ▸ hx)),mem_univ _⟩
      have:=card_le_card nd;rw[card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin] at this;omega
     have _fq:B.card < k+1:=by
      have nd:B ⊆ univ.erase v₁:=fun x hx=>mem_erase.mpr
       ⟨fun h=>(mem_sdiff.mp hx).2 (mem_union_left _ (h ▸ p7)),mem_univ _⟩
      have:=card_le_card nd;rw[card_erase_of_mem (mem_univ v₁),card_univ,Fintype.card_fin] at this;omega
     have qq:=cy hT S₁ v₁ p7 (ox w v₁ hw1);have _fh:=cy hT S₂ v₂ _ay (ox w v₂ hw2);have z9:=cy hT B w pz fun x hx p hp y hy=>by
      have r8:∀ (v:Fin (k+1)),v ∈ Cw->y ∈ ac T (some w) v->x ∈ ac T (some w) v:=by
       intro v hv hym';have ⟨hnu',_,_,_,_⟩:=ba hT hpw;let hdq:=p.dropUntil y hy;have vm:w ∉ hdq.support:=ei p hp hy (fun hwy=>hnu' v hv (hwy ▸ hym'))
       simp only[ac,mem_filter,mem_univ,true_and] at hym' ⊢;obtain ⟨r0,hr0⟩:=hym';exact ⟨r0.append hdq,fun z hz hzmem=>by
        cases hz;have nc:w ∈ r0.support ++ hdq.support.tail:=by rw[<-Walk.support_append];exact hzmem
        rcases List.mem_append.mp nc with h1|h2
        . exact hr0 w rfl h1
        . exact vm (List.mem_of_mem_tail h2)⟩
      simp only[B,mem_sdiff,mem_univ,true_and,mem_union,not_or] at hx ⊢;exact ⟨fun hym=>hx.1 (r8 v₁ uu hym),fun hym=>hx.2 (r8 v₂ ut hym)⟩
     have x8:S₁.card<=k+1:=by simpa using card_le_univ S₁
     have x7:=bp hT (k+1) (some w) v₁ (fun x hx=>by cases hx;exact hw1) x8
     have x6:S₂.card<=k+1:=by simpa using card_le_univ S₂
     have x5:=bp hT (k+1) (some w) v₂ (fun x hx=>by cases hx;exact hw2) x6
     have xt:S₁.card=S₂.card:=by rw[<-x7,<-x5,heq_sub]
     have hf1:=bk hT S₁.card (k+1) (some w) v₁ (fun x hx=>by cases hx;exact hw1) le_rfl x8
     have hf2:=bk hT S₁.card (k+1) (some w) v₂ (fun x hx=>by cases hx;exact hw2) xt.symm.le x6
     obtain ⟨e12,he12_root,he12_adj⟩:=fd hT hT S₁.card (some w) v₁ (some w) v₂
      (fun x hx=>by cases hx;exact hw1) (fun x hx=>by cases hx;exact hw2) rfl xt.symm
      (hf1.trans (heq_sub.trans hf2.symm))
     obtain ⟨DB,horB,htasB⟩:=ry B _fq z9;obtain ⟨D1,hor1,htas1⟩:=ry S₁ _cv qq;let ni:=bj DB D1 ⟨w,pz⟩ ⟨v₁,p7⟩;have o4:=hdisj_w v₁ uu v₂ ut hne12;let n7:(↥B ⊕ ↥S₁) ⊕ ↥S₁ ≃ Fin (k+1):=
      { toFun
         | .inl (.inl x)=>x.val
         | .inl (.inr x)=>x.val
         | .inr x=>(e12 x).val
        invFun:=fun u=>
         if h1:u ∈ S₁ then .inl (.inr ⟨u,h1⟩)
         else if h2:u ∈ S₂ then .inr (e12.symm ⟨u,h2⟩)
         else .inl (.inl ⟨u,by simp[B,h1,h2]⟩)
        left_inv:=by
         rintro ((⟨x,hx⟩|⟨x,hx⟩)|x)
         . simp[B] at hx;simp[hx.1,hx.2]
         . simp[hx]
         . have h1:(e12 x).val ∉ S₁:=fun h=>Finset.disjoint_left.mp o4 h (e12 x).property
           dsimp only;rw[dif_neg h1,dif_pos (e12 x).property];simp
        right_inv:=fun u=>by
         dsimp only;split_ifs with h1 h2
         . rfl
         . simp[Equiv.apply_symm_apply]
         . rfl }
     have _b3:T ≃g au ni:=
      { toEquiv:=n7.symm
        map_rel_iff':=by
         have th:∀ a b:(↥B ⊕ ↥S₁) ⊕ ↥S₁,(au ni).Adj a b↔T.Adj (n7 a) (n7 b):=by
          have _h8:ni.IsOrientation (au ni):=by
           have hno:∀ p q,¬ (ni.Adj p q/\ni.Adj q p):=by
            rintro ((a|a)|a) ((b|b)|b) ⟨h1,h2⟩ <;> simp[ni,bj] at h1 h2
            . exact (horB.2 _ _ (horB.1 _ _ h1)).mp h1 h2
            . exact (hor1.2 _ _ (hor1.1 _ _ h1)).mp h1 h2
            . exact (hor1.2 _ _ (hor1.1 _ _ h1)).mp h1 h2
           have hl:∀ p,¬ ni.Adj p p:=by
            rintro ((a|a)|a) h <;> simp[ni,bj] at h
            . exact (T.induce _).loopless.irrefl a (horB.1 _ _ h)
            . exact (T.induce _).loopless.irrefl a (hor1.1 _ _ h)
            . exact (T.induce _).loopless.irrefl a (hor1.1 _ _ h)
           exact ⟨fun u v h=>⟨fun heq=>hl u (heq ▸ h),Or.inl h⟩,fun u v h=>⟨fun h1 h2=>hno u v ⟨h1,h2⟩,fun hnot=>h.2.resolve_right hnot⟩⟩
          have q7:∀ (v:Fin (k+1)),v ∈ Cw->∀ (a b:Fin (k+1)),a ∉ ac T (some w) v->b ∈ ac T (some w) v->(T.Adj a b↔a=w/\b=v):=by
           intro v hvC a b ha hb;constructor
           . intro hab
             have haw:a=w:=by
              by_contra hne
              obtain ⟨p,hp⟩:=hT.existsUnique_path w a;have _et:¬ b ∈ p.support:=fun hbp=>by
               let hdp:=p.dropUntil b hbp;have hwd:w ∉ hdp.support:=ei p hp.1 hbp
                (fun hbw=>(ba hT hpw).1 v hvC (hbw ▸ hb))
               obtain ⟨r0,hr0⟩:=(mem_filter.mp hb).2;exact ha (mem_filter.mpr ⟨mem_univ _,r0.append hdp,fun z hz hzmem=>by
                cases hz;have nc:w ∈ r0.support ++ hdp.support.tail:=by rw[<-Walk.support_append];exact hzmem
                rcases List.mem_append.mp nc with h1|h2
                . exact hr0 w rfl h1
                . exact hwd (List.mem_of_mem_tail h2)⟩)
              have hpa:(p.concat hab).IsPath:=by
               rw[Walk.isPath_def,Walk.support_concat,List.nodup_append];exact ⟨hp.1.support_nodup,List.nodup_singleton _,fun x hx y hy heq=>by
                rw[List.mem_singleton.mp hy] at heq;subst heq;exact _et hx⟩
              obtain ⟨r0,hr0⟩:=(mem_filter.mp hb).2;have hwv:=(mem_filter.mp hvC).2.1;have tm:(Walk.cons hwv r0.bypass).IsPath:=
               Walk.IsPath.cons r0.bypass_isPath (fun h=>hr0 w rfl (r0.support_bypass_subset_support h))
              have m7:=(hT.existsUnique_path w b).unique hpa tm;have _ao:a ∈ r0.bypass.support:=by
               have nc:a ∈ (p.concat hab).support:=by simp[p.end_mem_support]
               rw[m7] at nc;exact (List.mem_cons.mp nc).resolve_left hne
              exact ha (mem_filter.mpr ⟨mem_univ _,r0.bypass.takeUntil a _ao,fun z hz h=>by
               cases hz;exact hr0 w rfl (r0.support_bypass_subset_support (r0.bypass.support_takeUntil_subset_support _ao h))⟩)
             exact ⟨haw,(hna_w v hvC b hb).mp (haw ▸ hab)⟩
           . rintro ⟨rfl,rfl⟩;exact (mem_filter.mp hvC).2.1
          have s3:∀ (a:↥B) (b:↥S₁),T.Adj a.val b.val↔a.val=w/\b.val=v₁:=
           fun a b=>q7 v₁ uu a.val b.val
            (fun h=>(mem_sdiff.mp a.property).2 (mem_union_left _ h)) b.property
          have s2:∀ (a:↥B) (b:↥S₁),T.Adj a.val (e12 b).val↔a.val=w/\b.val=v₁:=fun a b=>by
           rw[q7 v₂ ut a.val (e12 b).val
            (fun h=>(mem_sdiff.mp a.property).2 (mem_union_right _ h)) (e12 b).property]
           refine and_congr_right fun _=>⟨fun hv2=> ?_,fun hb=> ?_⟩
           . exact congrArg Subtype.val (e12.injective (Subtype.ext (hv2.trans (congrArg Subtype.val he12_root).symm)))
           . rw[show b=⟨v₁,p7⟩ from Subtype.ext hb];exact congrArg Subtype.val he12_root
          rintro ((a|a)|a) ((b|b)|b)
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,ne_eq,Sum.inl.injEq]
            constructor
            . rintro ⟨_,h|h⟩;exact horB.1 _ _ h;exact (horB.1 _ _ h).symm
            . intro h;refine ⟨fun heq=>T.loopless.irrefl _ (heq ▸ h),?_⟩
              by_cases h2:DB.Adj b a;exact Or.inr h2;exact Or.inl ((horB.2 a b h).2 h2)
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,ne_eq,Sum.inl.injEq,reduceCtorEq,not_false_eq_true,true_and,or_false]
            rw[s3 a b];exact ⟨fun ⟨h1,h2⟩=>⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩,fun ⟨h1,h2⟩=>⟨Subtype.ext h1,Subtype.ext h2⟩⟩
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,ne_eq,reduceCtorEq,not_false_eq_true,true_and,false_or]
            rw[s2 a b];exact ⟨fun ⟨h1,h2⟩=>⟨congrArg Subtype.val h2,congrArg Subtype.val h1⟩,fun ⟨h1,h2⟩=>⟨Subtype.ext h2,Subtype.ext h1⟩⟩
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,ne_eq,Sum.inl.injEq,reduceCtorEq,not_false_eq_true,true_and,false_or]
            rw[T.adj_comm,s3 b a];exact ⟨fun ⟨h1,h2⟩=>⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩,fun ⟨h1,h2⟩=>⟨Subtype.ext h1,Subtype.ext h2⟩⟩
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk]
            constructor
            . rintro ⟨_,h|h⟩;exact hor1.1 _ _ h;exact (hor1.1 _ _ h).symm
            . intro h;refine ⟨fun heq=>T.loopless.irrefl _ (by cases heq;exact h),?_⟩
              by_cases h2:D1.Adj b a;exact Or.inr h2;exact Or.inl ((hor1.2 a b h).2 h2)
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,or_self,and_false,false_iff]
            exact hnc_w v₁ uu v₂ ut hne12 a.val a.property (e12 b).val (e12 b).property
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,ne_eq,reduceCtorEq,not_false_eq_true,true_and,or_false]
            rw[T.adj_comm,s2 b a];exact ⟨fun ⟨h1,h2⟩=>⟨congrArg Subtype.val h2,congrArg Subtype.val h1⟩,fun ⟨h1,h2⟩=>⟨Subtype.ext h2,Subtype.ext h1⟩⟩
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk,or_self,and_false,false_iff]
            intro h;exact hnc_w v₁ uu v₂ ut hne12 b.val b.property (e12 a).val (e12 a).property h.symm
          . simp only[au,ni,bj,n7,Equiv.coe_fn_mk]
            rw[<-he12_adj a b];constructor
            . rintro ⟨_,h|h⟩;exact hor1.1 _ _ h;exact (hor1.1 _ _ h).symm
            . intro h;refine ⟨fun heq=>T.loopless.irrefl _ (by cases heq;exact h),?_⟩
              by_cases h2:D1.Adj b a;exact Or.inr h2;exact Or.inl ((hor1.2 a b h).2 h2)
         intro u v;simpa using th (n7.symm u) (n7.symm v) }
     have yb:ni.IsOrientation (au ni):=by
      have hno:∀ p q,¬ (ni.Adj p q/\ni.Adj q p):=by
       rintro ((a|a)|a) ((b|b)|b) ⟨h1,h2⟩ <;> simp[ni,bj] at h1 h2
       . exact (horB.2 _ _ (horB.1 _ _ h1)).mp h1 h2
       . exact (hor1.2 _ _ (hor1.1 _ _ h1)).mp h1 h2
       . exact (hor1.2 _ _ (hor1.1 _ _ h1)).mp h1 h2
      have hl:∀ p,¬ ni.Adj p p:=by
       rintro ((a|a)|a) h <;> simp[ni,bj] at h
       . exact (T.induce _).loopless.irrefl a (horB.1 _ _ h)
       . exact (T.induce _).loopless.irrefl a (hor1.1 _ _ h)
       . exact (T.induce _).loopless.irrefl a (hor1.1 _ _ h)
      exact ⟨fun u v h=>⟨fun heq=>hl u (heq ▸ h),Or.inl h⟩,fun u v h=>⟨fun h1 h2=>hno u v ⟨h1,h2⟩,fun hnot=>h.2.resolve_right hnot⟩⟩
     exact bv _b3 ⟨ni,yb,gb htasB htas1 ⟨w,pz⟩ ⟨v₁,p7⟩⟩
   ·
    have vy:n9.isRigid=true:=Bool.eq_true_of_not_eq_false hrig;cases hrt_eq:n9 with
    | node cs=>
     have r1:(af.node cs).isRigid=true:=hrt_eq ▸ vy;simp only[af.isRigid_node_eq,Bool.and_eq_true,List.all_eq_true] at r1;have yj:(cs.map af.size).sum=k:=by
      have:=bp hT (k+1) none r (fun _ h=>by cases h) t8.le
      change n9.size=_ at this;rw[hrt_eq,t8,af.size_node_eq] at this;omega
     have um:∀ c ∈ cs,c.size<=(k+1)/2:=by
      intro c hc;have hgn:n9=.node (cc ((univ.filter fun v=>T.Adj r v/\some v ≠ none).toList.map
       fun v=>ad T k (some r) v)):=rfl
      rw[hrt_eq] at hgn;have qk:=af.node.inj hgn;have nc:=(br _).mem_iff.mp (qk ▸ hc);obtain ⟨v,hv,rfl⟩:=List.mem_map.mp nc;have hrv:T.Adj r v:=(mem_filter.mp (mem_toList.mp hv)).2.1;have hbr:(ac T (some r) v).card<=(k+1)/2:=hcent v hrv;have hsz:=bp hT k (some r) v (fun x hx=>by cases hx;exact hrv) (by omega)
      rw[hsz];exact hbr
     have t6:∀ c ∈ cs,c ∈ il.filter (fun t=>t.size<=(k+1)/2):=fun c hc=>
      List.mem_filter.mpr ⟨iq c (by have:=um c hc;omega) (r1.2 c hc),decide_eq_true (um c hc)⟩
     have s6:an (il.filter (fun t=>t.size<=(k+1)/2))=true:=by
      have _ic:k < 14:=by omega
      interval_cases k <;> rfl
     have zx:=i2 s6 r1.1 t6 yj;have od:=List.all_eq_true.mp kd k (List.mem_range.mpr (by omega))
     have hok:=List.all_eq_true.mp od cs zx;simp only[b1,kp,Bool.or_eq_true,List.any_eq_true,List.mem_map,beq_iff_eq] at hok;rcases hok with (hsw|py)|⟨_,⟨cert,hcert_mem,rfl⟩,hcert_key⟩
     ·
      simp only[i3] at hsw;have _a2:1+(cs.map af.size).sum=k+1:=by omega
      rw[_a2] at hsw;by_cases hev:(k+1) % 2=0
      . rw[if_neg (by simp[hev])] at hsw
        simp only[List.any_eq_true,Bool.and_eq_true,beq_iff_eq,jo] at hsw;obtain ⟨i,hi_lt,hci_sz,hci_eq⟩:=hsw;have zy:cs.getD i (.node []) ∈ cs:=by have hi:i < cs.length:=List.mem_range.mp hi_lt;simp[List.getD,List.getElem?_eq_getElem hi,List.getElem_mem]
        have hgn:n9=.node (cc ((univ.filter fun v=>T.Adj r v/\some v ≠ none).toList.map
         fun v=>ad T k (some r) v)):=rfl
        rw[hrt_eq] at hgn;have qk:=af.node.inj hgn;set C:=univ.filter fun v:Fin (k+1)=>T.Adj r v/\some v ≠ none
        have qg:=(br _).mem_iff.mp (qk ▸ zy);obtain ⟨c,hc_l,hceq_t⟩:=List.mem_map.mp qg;have r3:ad T k (some r) c=cs.getD i (.node []):=hceq_t.trans (by rw[qk])
        have hrc:T.Adj r c:=(mem_filter.mp (mem_toList.mp hc_l)).2.1;set S₁:=bl T r c;set S₂:=bl T c r;have _cu:=bp hT k (some r) c (fun x hx=>by cases hx;exact hrc)
         (by have:(ac T (some r) c).card<=(k+1)/2:=hcent c hrc;omega)
        have pp:S₁.card=(k+1)/2:=by change (ac T (some r) c).card=_;rw[<-_cu,r3];exact hci_sz
        have o4:Disjoint S₁ S₂:=by
         rw[Finset.disjoint_left];intro v hv1 hv2;simp only[S₁,S₂,bl,ac,mem_filter,mem_univ,true_and] at hv1 hv2;obtain ⟨p1,hp1⟩:=hv1;obtain ⟨p2,hp2⟩:=hv2;have _gm:(Walk.cons hrc p1.bypass).IsPath:=
          Walk.IsPath.cons p1.bypass_isPath (fun h=>hp1 r rfl (p1.support_bypass_subset_support h))
         have m7:=(hT.existsUnique_path r v).unique _gm p2.bypass_isPath;have:c ∈ p2.bypass.support:=by rw[<-m7];simp[p1.bypass.start_mem_support]
         exact hp2 c rfl (p2.support_bypass_subset_support this)
        have xo:S₁ ∪ S₂=univ:=by
         ext v;simp only[mem_union,mem_univ,iff_true];obtain ⟨p,hp⟩:=hT.existsUnique_path r v;by_cases hcp:c ∈ p.support
         . left;simp only[S₁,bl,ac,mem_filter,mem_univ,true_and]
           exact ⟨p.dropUntil c hcp,fun x hx=>by cases hx;exact ei p hp.1 hcp hrc.ne⟩
         . right;simp only[S₂,bl,ac,mem_filter,mem_univ,true_and]
           exact ⟨p,fun x hx=>by cases hx;exact hcp⟩
        have s8:S₂.card=(k+1)/2:=by have hu:=card_union_of_disjoint o4;rw[xo,card_univ,Fintype.card_fin,pp] at hu;omega
        have wg:((C.erase c).toList.map fun v=>ad T k (some r) v).Perm (cs.eraseIdx i):=by
         have hi_l:i < cs.length:=List.mem_range.mp hi_lt;have zz:cs[i]'hi_l=ad T k (some r) c:=by
          have hgd:cs[i]'hi_l=cs.getD i (.node []):=by simp[List.getD,hi_l]
          exact hgd.trans r3.symm
         have her:∀ {α:Type} [DecidableEq α] (l:List α) (j:Nat) (hj:j < l.length),l.Perm (l[j]'hj :: l.eraseIdx j):=by
          intro α _ l;induction l with
          | nil=>intro _ hj;simp at hj
          | cons a rest ihl=>
           intro j hj;cases j with
           | zero=>simp
           | succ j'=>
            simp only[List.getElem_cons_succ,List.eraseIdx_cons_succ];exact (List.Perm.cons a (ihl j' (by simp at hj;omega))).trans (List.Perm.swap _ _ _)
         have h1:(cs.eraseIdx i).Perm (cs.erase (ad T k (some r) c)):=by have he0:=(her cs i hi_l).symm.erase (cs[i]'hi_l);rw[List.erase_cons_head,zz] at he0;exact he0
         have h2:((C.toList.map fun v=>ad T k (some r) v).erase (ad T k (some r) c)).Perm
          ((C.erase c).toList.map fun v=>ad T k (some r) v):=by
          have _ba:(C.toList).Perm (c :: (C.erase c).toList):=by
           refine List.perm_ext_iff_of_nodup (nodup_toList C)
            (List.nodup_cons.mpr ⟨by simp,nodup_toList _⟩) |>.mpr ?_
           intro x;simp only[mem_toList,List.mem_cons,mem_erase];exact ⟨fun hx=>by by_cases h:x=c;exact Or.inl h;exact Or.inr ⟨h,hx⟩,by rintro (rfl|⟨_,hx⟩);exact mem_toList.mp hc_l;exact hx⟩
          have _ds:=(_ba.map (fun v=>ad T k (some r) v)).erase (ad T k (some r) c)
          rw[List.map_cons,List.erase_cons_head] at _ds;exact _ds
         have yz:(cc (C.toList.map fun v=>ad T k (some r) v)).Perm cs:=by rw[<-qk]
         have h3:((C.toList.map fun v=>ad T k (some r) v).erase (ad T k (some r) c)).Perm
          (cs.erase (ad T k (some r) c)):=
          ((br _).symm.trans yz).erase _
         exact h2.symm.trans (h3.trans h1.symm)
        have yh:ad T (k+1) (some c) r = .node (cc (cs.eraseIdx i)):=by
         simp only[ad];congr 1;have _ht:(univ.filter fun v:Fin (k+1)=>T.Adj r v/\some v ≠ some c)=C.erase c:=by ext v;simp[C,ne_comm,and_comm]
         rw[_ht];refine ez ?_;have sr:((C.erase c).toList.map fun v=>ad T k (some r) v) =((C.erase c).toList.map fun v=>ad T k (some r) v):=rfl
         exact wg
        have tc:ad T ((k+1)/2) (some r) c=ad T ((k+1)/2) (some c) r:=by
         have _dq:0 < S₁.card:=card_pos.mpr ⟨c,al (by simp[hrc.ne])⟩
         have _gw:1<=k:=by rw[pp] at _dq;omega
         have tx:(k+1)/2<=k:=by omega
         have _aq:(ac T (some r) c).card=(k+1)/2:=pp;have _ap:(ac T (some c) r).card=(k+1)/2:=s8;have hf1:=bk hT ((k+1)/2) k (some r) c
          (fun x hx=>by cases hx;exact hrc) _aq.le (by rw[_aq];exact tx)
         have hf2:=bk hT ((k+1)/2) (k+1) (some c) r
          (fun x hx=>by cases hx;exact hrc.symm) _ap.le (by rw[_ap];omega)
         rw[hf1,hf2,yh,r3];cases hci:cs.getD i (.node []) with
         | node kcs=>simp only[hci] at hci_eq;exact congrArg af.node hci_eq.symm
        obtain ⟨e12,he12_root,he12_adj⟩:=fd hT hT ((k+1)/2) (some r) c (some c) r
         (fun x hx=>by cases hx;exact hrc) (fun x hx=>by cases hx;exact hrc.symm)
         pp s8 tc
        have qn:c ∈ S₁:=al (by simp[hrc.ne])
        have qq:=cy hT S₁ c qn (ox r c hrc);obtain ⟨D1,hor1,htas1⟩:=ry S₁ (by omega) qq
        let D_j:=fe D1 D1 ⟨c,qn⟩ ⟨c,qn⟩;let n7:↥S₁ ⊕ ↥S₁ ≃ Fin (k+1):=
         { toFun|.inl x=>x.val|.inr x=>(e12 x).val
           invFun:=fun u=>if h1:u ∈ S₁ then .inl ⟨u,h1⟩ else .inr (e12.symm ⟨u,(mem_union.mp (xo ▸ mem_univ u)).resolve_left h1⟩)
           left_inv:=by
            rintro (x|x)
            . dsimp only;rw[dif_pos x.property]
            . have hn:(e12 x).val ∉ S₁:=fun h=>Finset.disjoint_left.mp o4 h (e12 x).property
              dsimp only;rw[dif_neg hn];exact congrArg Sum.inr (e12.symm_apply_apply x)
           right_inv:=fun u=>by dsimp only;split_ifs with h1;rfl;simp[Equiv.apply_symm_apply] }
        have xn:∀ (a b:↥S₁),T.Adj a.val (e12 b).val↔a.val=c/\b.val=c:=by
         intro a b;constructor
         . intro hab
           have h1:a.val=c:=by
            obtain ⟨p1,hp1⟩:=(mem_filter.mp a.property).2;obtain ⟨p2,hp2⟩:=(mem_filter.mp (e12 b).property).2;have hpa:(Walk.cons hrc p1.bypass).IsPath:=
             Walk.IsPath.cons p1.bypass_isPath (fun h=>hp1 r rfl (p1.support_bypass_subset_support h))
            have hpb:(Walk.cons hab p2.bypass.reverse).IsPath:=by
             refine Walk.IsPath.cons p2.bypass_isPath.reverse fun h=> ?_
             have nc:a.val ∈ p2.bypass.support:=by rwa [Walk.support_reverse,List.mem_reverse] at h
             exact Finset.disjoint_left.mp o4 a.property
              (mem_filter.mpr ⟨mem_univ _,p2.bypass.takeUntil a.val nc,fun z hz hzm=>by cases hz;exact hp2 c rfl (p2.support_bypass_subset_support (p2.bypass.support_takeUntil_subset_support nc hzm))⟩)
            have m7:=(hT.existsUnique_path r a.val).unique hpa hpb.reverse;have:(e12 b).val ∈ (Walk.cons hrc p1.bypass).support:=by rw[m7,Walk.support_reverse,List.mem_reverse];simp[Walk.support_cons]
            rcases List.mem_cons.mp this with v9|hp1m
            . have hbc:b.val=c:=by
               have _gf:(e12 b).val=r:=v9;exact congrArg Subtype.val (e12.injective (Subtype.ext (_gf.trans (congrArg Subtype.val he12_root).symm)))
              have hre:(e12 b).val=r:=v9;rw[hre] at hab;exact ((ba hT (parent:=none) (u:=r) (fun _ h=>by cases h)).2.2.2.2 c (mem_filter.mpr ⟨mem_univ _,hrc,by simp⟩) a.val a.property).mp hab.symm
            . exact (Finset.disjoint_left.mp o4
               (mem_filter.mpr ⟨mem_univ _,p1.bypass.takeUntil _ hp1m,fun z hz hzm=>by cases hz;exact hp1 r rfl (p1.support_bypass_subset_support (p1.bypass.support_takeUntil_subset_support hp1m hzm))⟩)
               (e12 b).property).elim
           have hre:(e12 b).val=r:=by
            have h1':T.Adj c (e12 b).val:=Eq.subst (motive:=fun x=>T.Adj x (e12 b).val) h1 hab
            exact ((ba hT (parent:=none) (u:=c) (fun _ h=>by cases h)).2.2.2.2
             r (mem_filter.mpr ⟨mem_univ _,hrc.symm,by simp⟩) _ (e12 b).property).mp h1'
           exact ⟨h1,congrArg Subtype.val (e12.injective (Subtype.ext (hre.trans (congrArg Subtype.val he12_root).symm)))⟩
         . rintro ⟨h1,h2⟩
           have hb':b=⟨c,qn⟩:=Subtype.ext h2;have _bk:∀ (x:↥S₁),x.val=c->(e12 x).val=r:=fun x hx=>by
            have:x=⟨c,al (by simp[hrc.ne])⟩:=Subtype.ext hx
            rw[this];exact congrArg Subtype.val he12_root
           rw[h1,_bk b h2];exact hrc.symm
        have yb:D_j.IsOrientation (au D_j):=by
         have hno:∀ p q,¬ (D_j.Adj p q/\D_j.Adj q p):=by
          rintro (a|a) (b|b) ⟨h1,h2⟩ <;> simp[D_j,fe] at h1 h2
          . exact (hor1.2 _ _ (hor1.1 _ _ h1)).mp h1 h2
          . exact (hor1.2 _ _ (hor1.1 _ _ h1)).mp h1 h2
         have hl:∀ p,¬ D_j.Adj p p:=by rintro (a|a) h <;> simp[D_j,fe] at h <;> exact (T.induce _).loopless.irrefl a (hor1.1 _ _ h)
         exact ⟨fun u v h=>⟨fun heq=>hl u (heq ▸ h),Or.inl h⟩,fun u v h=>⟨fun h1 h2=>hno u v ⟨h1,h2⟩,fun hnot=>h.2.resolve_right hnot⟩⟩
        let _b3:T ≃g au D_j:=
         { toEquiv:=n7.symm
           map_rel_iff':=by
            have th:∀ a b:↥S₁ ⊕ ↥S₁,(au D_j).Adj a b↔T.Adj (n7 a) (n7 b):=by
             rintro (a|a) (b|b)
             . simp only[au,D_j,fe,n7,Equiv.coe_fn_mk]
               constructor
               . rintro ⟨_,h|h⟩;exact hor1.1 _ _ h;exact (hor1.1 _ _ h).symm
               . intro h;refine ⟨fun heq=>T.loopless.irrefl _ (by cases heq;exact h),?_⟩
                 by_cases h2:D1.Adj b a;exact Or.inr h2;exact Or.inl ((hor1.2 a b h).2 h2)
             . simp only[au,D_j,fe,n7,Equiv.coe_fn_mk,ne_eq,reduceCtorEq,not_false_eq_true,true_and,or_false]
               rw[xn a b];exact ⟨fun ⟨h1,h2⟩=>⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩,fun ⟨h1,h2⟩=>⟨Subtype.ext h1,Subtype.ext h2⟩⟩
             . simp only[au,D_j,fe,n7,Equiv.coe_fn_mk,ne_eq,reduceCtorEq,not_false_eq_true,true_and,false_or]
               rw[T.adj_comm,xn b a];exact ⟨fun ⟨h1,h2⟩=>⟨congrArg Subtype.val h1,congrArg Subtype.val h2⟩,fun ⟨h1,h2⟩=>⟨Subtype.ext h1,Subtype.ext h2⟩⟩
             . simp only[au,D_j,fe,n7,Equiv.coe_fn_mk]
               rw[<-he12_adj a b];constructor
               . rintro ⟨_,h|h⟩;exact hor1.1 _ _ h;exact (hor1.1 _ _ h).symm
               . intro h;refine ⟨fun heq=>T.loopless.irrefl _ (by cases heq;exact h),?_⟩
                 by_cases h2:D1.Adj b a;exact Or.inr h2;exact Or.inl ((hor1.2 a b h).2 h2)
            intro u v;simpa using th (n7.symm u) (n7.symm v) }
        exact bv _b3 ⟨D_j,yb,gw htas1 ⟨c,qn⟩⟩
      . simp[hev] at hsw
     ·
      by_cases h3:3<=k+1
      . have z0:∀ t:af,t=.node cs->match t with|.node l=>it l=true:=by
         rintro _ rfl;exact py
        exact gx T hT r h3 (z0 n9 hrt_eq)
      . have hk1:k=0\/k=1:=by omega
        rcases hk1 with rfl|rfl
        . exact ⟨⟨fun _ _=>False⟩,⟨fun _ _ h=>h.elim,fun u v h=>by
           have h1:u=v:=Fin.ext (by omega);subst h1;exact (T.loopless.irrefl _ h).elim⟩,f7⟩
        . have h01:T.Adj 0 1:=by
           obtain ⟨p,_,_⟩:=hT.existsUnique_path (0:Fin 2) 1;have nn:∀ {a b:Fin 2},T.Walk a b->a ≠ b->∃ w,T.Adj a w:=by rintro _ _ q hab;cases q with|nil=>exact (hab rfl).elim|cons h _=>exact ⟨_,h⟩
           obtain ⟨w,hw⟩:=nn p (Fin.ne_of_val_ne (by omega))
           rcases (by omega:w.val=0\/w.val=1) with hw0|hw1
           . have:w=0:=Fin.ext hw0;subst this;exact (T.loopless.irrefl 0 hw).elim
           . have:w=1:=Fin.ext hw1;subst this;exact hw
          exact bv
           { toEquiv:=Equiv.refl (Fin 2)
             map_rel_iff':=by
              rintro ⟨u,hu⟩ ⟨v,hv⟩
              rcases (by omega:u=0\/u=1) with rfl|rfl <;>
              rcases (by omega:v=0\/v=1) with rfl|rfl
              . exact iff_of_false (fun h=>h.1 rfl) (T.loopless.irrefl _)
              . exact iff_of_true ⟨fun h=>Nat.zero_ne_one (congrArg Fin.val h),Or.inl (Or.inl (by show aw [] ⟨1,hv⟩=some (⟨0,hu⟩,true);rfl))⟩ h01
              . exact iff_of_true ⟨fun h=>Nat.one_ne_zero (congrArg Fin.val h),Or.inr (Or.inl (by show aw [] ⟨1,hu⟩=some (⟨0,hv⟩,true);rfl))⟩ h01.symm
              . exact iff_of_false (fun h=>h.1 rfl) (T.loopless.irrefl _) }
           ⟨aa (aw []),cz (aw []) (fg []),gg []⟩
     ·
      have ql:=List.all_eq_true.mp ky cert hcert_mem;simp only[Bool.and_eq_true,beq_iff_eq] at ql;obtain ⟨⟨hcn_pos,htree_par⟩,hckey_eq⟩:=ql;have qm:=List.all_eq_true.mp jx cert hcert_mem;simp only[a0,Bool.and_eq_true] at qm;have nu:bd cert.n cert.par=true:=by have h:=qm.1.1;simp only[fu,Bool.and_eq_true] at h;exact h.1.1.1.1.2
      have t4:∀ i:Fin cert.n,i.val ≠ 0->(am (n:=cert.n) cert.par i).isSome:=by
       intro i hi;cases hp:cert.par with
       | nil=>simp[hp,d4] at htree_par
       | cons p0 rest=>
        cases p0 with
        | some _=>rw[hp] at htree_par;simp[d4] at htree_par
        | none=>
        rw[hp] at htree_par;simp only[d4,List.all_eq_true] at htree_par;have hlen:cert.par.length=cert.n:=by simp only[bd,Bool.and_eq_true,beq_iff_eq] at nu;exact nu.1
        obtain ⟨m,hm⟩:∃ m,i.val=m+1:=⟨i.val-1,by omega⟩
        have hm':m < rest.length:=by rw[hp,List.length_cons] at hlen;omega
        have hs:=htree_par (rest[m]'hm') (List.getElem_mem hm');have n1:cert.par[i.val]?=some (rest[m]'hm'):=by have:=List.getElem?_eq_getElem hm';rw[hp,hm];exact this
        dsimp only[am];rw[<-hp,n1];cases hopt:rest[m]'hm' with
        | none=>simp[hopt] at hs
        | some pd=>
         have hlt:pd.1 < i.val:=by simp only[bd,Bool.and_eq_true,List.all_eq_true,List.mem_range] at nu;have:=nu.2 i.val i.isLt;simp[n1,hopt] at this;exact this
         have _d2:pd.1 < cert.n:=lt_trans hlt i.isLt;simp[_d2]
      let Tc:=au (aa (am (n:=cert.n) cert.par));have x2:Tc.IsTree:=gc (am cert.par) (dl nu) (decide_eq_true_eq.mp hcn_pos) t4;have ul:∀ (m:Nat) (par:List (Option (Nat × Bool))),0 < m->∃ rc:Fin m,(bw m par m m rc.val).toBits=fv m par:=by
       intro m par hm;unfold fv;set o2:=(List.range m).map fun rc=>(bw m par m m rc).toBits
       have hne:o2 ≠ []:=by intro h;have:=congrArg List.length h;simp[o2] at this;omega
       have vd:∀ (l:List Nat) (acc:Nat),acc ∈ o2->(∀ s ∈ l,s ∈ o2)->l.foldl (fun best s=>if s < best then s else best) acc ∈ o2:=by
        intro l;induction l with
        | nil=>intro acc ha _;exact ha
        | cons x r ih=>
         intro acc ha hl;simp only[List.foldl_cons];refine ih _ ?_ (fun s hs=>hl s (List.mem_cons_of_mem x hs))
         split_ifs;exact hl x (by simp);exact ha
       have nc:=vd o2 (o2.headD 0) (by cases hc:o2 with|nil=>exact (hne hc).elim|cons a _=>simp) (fun _ h=>h)
       obtain ⟨rc,hrc,heq⟩:=List.mem_map.mp nc;exact ⟨⟨rc,List.mem_range.mp hrc⟩,heq⟩
      obtain ⟨r_c,hr_c⟩:=ul cert.n cert.par (decide_eq_true_eq.mp hcn_pos);obtain ⟨r_t,hr_t⟩:=ul (af.node cs).size (bi (.node cs)) (af.node cs).size_pos;obtain ⟨ht_valid,ht_tree_par⟩:=i6 (.node cs);have yi:∀ i:Fin (af.node cs).size,i.val ≠ 0->(am (n:=(af.node cs).size) (bi (.node cs)) i).isSome:=by
       intro i hi;cases hp:bi (.node cs) with
       | nil=>simp[hp,d4] at ht_tree_par
       | cons p0 rest=>
        cases p0 with
        | some _=>rw[hp] at ht_tree_par;simp[d4] at ht_tree_par
        | none=>
        rw[hp] at ht_tree_par;simp only[d4,List.all_eq_true] at ht_tree_par;have hlen:(bi (.node cs)).length=(af.node cs).size:=by simp only[bd,Bool.and_eq_true,beq_iff_eq] at ht_valid;exact ht_valid.1
        obtain ⟨m,hm⟩:∃ m,i.val=m+1:=⟨i.val-1,by omega⟩
        have hm':m < rest.length:=by rw[hp,List.length_cons] at hlen;omega
        have hs:=ht_tree_par (rest[m]'hm') (List.getElem_mem hm');have n1:(bi (.node cs))[i.val]?=some (rest[m]'hm'):=by have:=List.getElem?_eq_getElem hm';rw[hp,hm];exact this
        dsimp only[am];rw[<-hp,n1];cases hopt:rest[m]'hm' with
        | none=>simp[hopt] at hs
        | some pd=>
         have hlt:pd.1 < i.val:=by simp only[bd,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht_valid;have:=ht_valid.2 i.val i.isLt;simp[n1,hopt] at this;exact this
         simp[lt_trans hlt i.isLt]
      let Tt:=au (aa (am (n:=(af.node cs).size) (bi (.node cs))));have s7:Tt.IsTree:=gc _ (dl ht_valid) (af.node cs).size_pos yi;have x1:ad Tt (af.node cs).size none ⟨0,(af.node cs).size_pos⟩ =ad T (k+1) none r:=by
       have h1:=cv (bi (.node cs)) ht_valid
        (af.node cs).size (af.node cs).size ⟨0,(af.node cs).size_pos⟩
       simp only[lt_irrefl,↓reduceDIte] at h1;rw[<-h1];have w6:(bi (.node cs)).length=(af.node cs).size:=(b5 (.node cs) 0 0).1;have sk:=el (.node cs) (bi (.node cs))
        (af.node cs).size 0 0 (af.node cs).size le_rfl le_rfl
        (fun _=>Or.inl w6.symm) (fun h=>by omega)
        (by omega)
        (fun j _=>by simp[bi])
        (fun v hv ho=>by omega)
       rw[show (af.node cs).size=(bi (.node cs)).length from w6.symm] at sk ⊢;rw[sk,af.norm_eq_self_of_isRigid (hrt_eq ▸ vy),<-hrt_eq]
      obtain ⟨_,⟨iso_t⟩⟩:=lz T Tt hT s7 r ⟨0,(af.node cs).size_pos⟩ x1.symm;have xr:(ad Tt (af.node cs).size none r_t).toBits =(ad Tc cert.n none r_c).toBits:=by
       have h1:=cv (bi (.node cs)) ht_valid
        (af.node cs).size (af.node cs).size r_t
       have h2:=cv cert.par nu cert.n cert.n r_c;simp only[lt_irrefl,↓reduceDIte] at h1 h2;rw[<-h1,<-h2,hr_t,hr_c,<-hckey_eq,hcert_key];rfl
      obtain ⟨_,⟨iso_c⟩⟩:=lz Tt Tc s7 x2 r_t r_c (af.toBits_inj xr);exact bv (iso_t.trans iso_c)
       ⟨aa (am cert.par),cz _ (dl nu),kx cert hcert_mem⟩
theorem tournamenton_trees_le14
 {V:Type} [Fintype V] [DecidableEq V] (T:SimpleGraph V) [DecidableRel T.Adj]
 (hT:T.IsTree) (hle:Fintype.card V<=14) :∃ D:Digraph V,D.IsOrientation T /\∀ W:Tournamenton,tournamentonHomDensity D W<=(1/2:ℝ) ^ T.edgeFinset.card:=by
 classical
 let e:V ≃ Fin (Fintype.card V):=Fintype.equivFin V;let T':SimpleGraph (Fin (Fintype.card V)):=T.comap e.symm;let iso:T ≃g T':={ toEquiv:=e,map_rel_iff':=by intro a b;simp[T'] }
 have hT':T'.IsTree:=iso.isTree_iff.mp hT;obtain ⟨D',hor',htas'⟩:=i4 (Fintype.card V) T' hT' hle;obtain ⟨D,hor,rh⟩:=bv iso ⟨D',hor',htas'⟩;refine ⟨D,hor,fun W=> ?_⟩
 have ot:∀ v:V,¬ D.Adj v v:=fun v h=>T.loopless.irrefl v (hor.1 v v h)
 have pl:(digraphEdgeFinset D).card=T.edgeFinset.card:=by convert em hor
 rw[<-pl];exact g6 D ot rh W

open scoped Classical in
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 15 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∀ v : V, T.degree v ≤ 3) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

open scoped Classical in
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 15 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∃ v : V, 4 ≤ T.degree v) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem main : H1 → H2 → OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ T _ hT _ hnstar hds hch
  by_cases hle : Fintype.card V ≤ 14
  · exact tournamenton_trees_le14 T hT hle
  · have h15 : 15 ≤ Fintype.card V := by omega
    by_cases hdeg : ∀ v : V, T.degree v ≤ 3
    · exact h1 T hT h15 hnstar hds hch hdeg
    · push Not at hdeg
      exact h2 T hT h15 hnstar hds hch (let ⟨v, hv⟩ := hdeg; ⟨v, hv⟩)

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1_H2_R1_H2_R1
