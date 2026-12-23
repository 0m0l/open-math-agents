import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1

/-
Sharp sparse bisections in ordered balanced hexagon stacks; stability under additions.
Credit: @damred. The parent covering-neighbourhood case is by @silvermpx. The
unordered induced-edge counting identity follows the merged Erdős 128 R2.
For an arbitrary list of balanced hexagonal layers of weights a, total H, an
integer selector chooses exactly 3H vertices at cost at most c H², with
c=(5-√13)/2. Cyclically rotate a giant layer to the front, then either take two
colours there, or one parity there together with a recursive outside bisection.
When all layers are small a threshold on one colour costs at most 5H²/8.
The theorem tolerates ALL missing model edges; no limit on the number, order
or relative weights of layers. The written matching lower bound uses geometric
stacks. The natural hypothesis of a triangle-free minimum-one-third graph
with a directed factor in a proper cyclic three-colouring is also sufficient: Lean
constructs its layer model from degree equality and neighbourhood partitions.
Related cyclic-layer ideas: Neutron-ICEY, goldbach-proofs discussion 9055.
Not a proof of unrestricted #128.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1
open Finset SimpleGraph
lemma counted_induced {V : Type} [DecidableEq V]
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



namespace StackTransfer
open SimpleGraph Finset
open scoped BigOperators Classical
noncomputable section
variable {V:Type} [Fintype V] {K:Type} [Fintype K] [DecidableEq K]
omit [Fintype V] in
theorem gather (f:V→K)(S:Finset V)(v:K→ℕ): (∑x∈S,v (f x))=∑i,((S:Finset V).filter (fun v=>f v=i)).card*v i:=by
  calc _ = ∑x∈S,∑i:K,if f x=i then v i else 0 :=by simp
       _ = _ :=by rw[sum_comm];apply sum_congr rfl;intro i _;rw[←sum_filter];simp
omit [Fintype V] in
theorem total (f:V→K)(S:Finset V) : S.card=∑i,((S:Finset V).filter (fun v=>f v=i)).card:= by simpa using gather f S (fun _=>1)
omit [Fintype V] in
theorem edge_upper (G:SimpleGraph V)(C:K→K→Bool)(f:V→K)
    (map:∀u v,G.Adj u v → C (f u) (f v)=true)(S:Finset V):
    2*(G.induce (S:Set V)).edgeSet.ncard ≤ ∑i,∑j,if C i j then ((S:Finset V).filter (fun v=>f v=i)).card*((S:Finset V).filter (fun v=>f v=j)).card else 0:=by
  classical
  rw[counted_induced]
  let row:K→ℕ := fun i=>∑j,if C i j then ((S:Finset V).filter (fun v=>f v=j)).card else 0
  have one (u:V): (S.filter (G.Adj u)).card≤row (f u):=by
    calc _ ≤ (S.filter (fun v=>C (f u) (f v)=true)).card :=by
                apply card_le_card;intro v hv;rcases mem_filter.mp hv with ⟨hs,ha⟩
                exact mem_filter.mpr ⟨hs,map u v ha⟩
         _ = ∑v∈S,if C (f u) (f v) then 1 else 0:=by rw[←sum_filter];simp
         _ = _ :=by rw[gather f S (fun j=>if C (f u) j then 1 else 0)];simp[row,mul_ite]
  calc _ ≤ ∑u∈S,row (f u) :=sum_le_sum (fun u _=>one u)
       _ = _ :=by rw[gather];simp only[row,mul_sum,mul_ite,mul_zero]
theorem realize (f:V→K)(z:K→ℕ)(hz:∀i,z i≤ ((univ:Finset V).filter (fun v=>f v=i)).card):∃S:Finset V,∀i,((S:Finset V).filter (fun v=>f v=i)).card=z i:=by
  classical
  have ex (i:K):∃A:Finset V,A⊆univ.filter (fun v=>f v=i)∧A.card=z i:=
    exists_subset_card_eq (hz i)
  choose a incl size using ex
  let S:Finset V:=univ.biUnion a
  refine ⟨S,fun i=>?_⟩
  have eq:S.filter (fun v=>f v=i)=a i:=by
    ext v;constructor
    · intro hv;rcases mem_filter.1 hv with ⟨hs,hi⟩
      obtain ⟨j,_,hj⟩:=mem_biUnion.mp hs
      have hj':f v=j:=(mem_filter.1 (incl j hj)).2
      rwa[←hj',hi]at hj
    · intro hv;exact mem_filter.2 ⟨mem_biUnion.2 ⟨i,mem_univ _,hv⟩,(mem_filter.1 (incl i hv)).2⟩
  exact (congrArg Finset.card eq).trans (size i)
end
end StackTransfer

open scoped Classical
noncomputable section
open Finset SimpleGraph
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem graph {V:Type} [Fintype V] (G:SimpleGraph V)(l:List ℕ)
    (F:V→ℕ)(v:∀x,F x<l.length)(B:V→Fin 6)
    (fibres:∀i:Fin l.length,∀a:Fin 6, ((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i])
    (maps:∀x y,G.Adj x y → (if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true):
    ∃S:Finset V,2*S.card=Fintype.card V ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤((5-Real.sqrt 13)/72)*(Fintype.card V:ℝ)^2:=by
  classical
  let Pick:Type:={z:ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×ℕ // z.2.1≤z.1 ∧ z.2.2.1≤z.1 ∧ z.2.2.2.1≤z.1 ∧ z.2.2.2.2.1≤z.1 ∧ z.2.2.2.2.2.1≤z.1 ∧ z.2.2.2.2.2.2≤z.1}
  let pack (w a b d e f g:ℕ)(v:a≤w ∧ b≤w ∧ d≤w ∧ e≤w ∧ f≤w ∧ g≤w):Pick:=⟨(w,a,b,d,e,f,g),v⟩
  let kw (s:Pick):ℕ:=s.val.1
  let kp0 (s:Pick):ℕ:=s.val.2.1
  let kp1 (s:Pick):ℕ:=s.val.2.2.1
  let kq0 (s:Pick):ℕ:=s.val.2.2.2.1
  let kq1 (s:Pick):ℕ:=s.val.2.2.2.2.1
  let kr0 (s:Pick):ℕ:=s.val.2.2.2.2.2.1
  let kr1 (s:Pick):ℕ:=s.val.2.2.2.2.2.2
  have caps (s:Pick):kp0 s≤kw s ∧ kp1 s≤kw s ∧ kq0 s≤kw s ∧ kq1 s≤kw s ∧ kr0 s≤kw s ∧ kr1 s≤kw s:=s.property
  let kp (s:Pick):ℕ:=(kp0 s)+(kp1 s)
  let kq (s:Pick):ℕ:=(kq0 s)+(kq1 s)
  let kr (s:Pick):ℕ:=(kr0 s)+(kr1 s)
  let kinternal (s:Pick):ℕ:=(kp0 s)*(kq1 s)+(kp1 s)*(kq0 s)+(kq0 s)*(kr1 s)+(kq1 s)*(kr0 s)+(kr0 s)*(kp1 s)+(kr1 s)*(kp0 s)
  let P (l:List Pick):ℕ:=(l.map kp).sum
  let Q (l:List Pick):ℕ:=(l.map kq).sum
  let R (l:List Pick):ℕ:=(l.map kr).sum
  let e:List Pick→ℕ:=List.rec 0 (fun x l z=>(kinternal x)+(kp x)*Q l+(kq x)*R l+(kr x)*P l+z)
  have eNil:e []=0:=rfl
  have eCons (x:Pick)(l:List Pick):e (x::l)=(kinternal x)+(kp x)*Q l+(kq x)*R l+(kr x)*P l+e l:=rfl
  have p_cons x l : P (x::l)=(kp x)+P l:=rfl
  have q_cons x l : Q (x::l)=(kq x)+Q l:=rfl
  have r_cons x l : R (x::l)=(kr x)+R l:=rfl
  have p_app (l m:List Pick):P (l++m)=P l+P m:=by simp[P]
  have q_app (l m:List Pick):Q (l++m)=Q l+Q m:=by simp[Q]
  have r_app (l m:List Pick):R (l++m)=R l+R m:=by simp[R]
  have e_app (l m:List Pick):e (l++m)=e l+e m+P l*Q m+Q l*R m+R l*P m:=by
    induction l with
    | nil => simp[eNil,P,Q,R]
    | cons h t ih =>simp only[List.cons_append,eCons,ih,p_app,q_app,r_app,p_cons,q_cons,r_cons];ring
  let krot (s:Pick):Pick:=pack (kw s) (kq0 s) (kq1 s) (kr0 s) (kr1 s) (kp0 s) (kp1 s) (by rcases (caps s) with ⟨a,b,c,d,e0,f⟩;exact ⟨c,d,e0,f,a,b⟩)
  have rotP (l:List Pick):P (l.map krot)=Q l:=by simp[P,Q,List.map_map];rfl
  have rotQ (l:List Pick):Q (l.map krot)=R l:=by simp[Q,R,List.map_map];rfl
  have rotR (l:List Pick):R (l.map krot)=P l:=by simp[R,P,List.map_map];rfl
  have rotW (l:List Pick):(l.map krot).map kw=l.map kw:=by simp[List.map_map,krot,kw,pack]
  have rotE (l:List Pick):e (l.map krot)=e l:=by
    induction l with
    | nil =>rfl
    | cons h t ih =>
      simp only[List.map_cons,eCons,rotP,rotQ,rotR,ih];dsimp[krot,kinternal,kp,kq,kr];ring
  have switch (a b:List Pick): e (a++b)=e (b++(a.map krot)):=by rw[e_app,e_app,rotE,rotP,rotQ,rotR];ring
  let chosen (s:List Pick):ℕ:=P s+Q s+R s
  have cardSwitch (a b:List Pick): chosen (a++b)=chosen (b++a.map krot):=by simp[chosen,p_app,q_app,r_app,rotP,rotQ,rotR];ring
  have els (s:List Pick)(A B:List ℕ)(h:s.map kw=A++B):
      ∃a b:List Pick,s=a++b ∧ a.map kw=A ∧ b.map kw=B:=by
    induction A generalizing s with
    | nil => exact ⟨[],s,rfl,rfl,by simpa using h⟩
    | cons w t ih =>
      cases s with
      | nil =>simp at h
      | cons x l =>
        have h':(kw x)=w ∧ l.map kw=t++B:=by simpa using h
        obtain ⟨g,f,d,g0,f0⟩:=ih l h'.2
        exact ⟨x::g,f,by simp[d],by simp[h'.1,g0],f0⟩
  let noneQ (w:ℕ):Pick:=pack w w w 0 0 0 0 (by omega)
  let both (w:ℕ):Pick:=pack w w w w w 0 0 (by omega)
  let mid (w t:ℕ)(v:t≤2*w):Pick:=pack w w w (min t w) (t-min t w) 0 0 (by omega)
  let giant (a b:ℕ)(v:b≤a):Pick:=pack a a a a b 0 0 (by omega)
  let parity (w:ℕ):Pick:=pack w w 0 w 0 w 0 (by omega)
  have noneFacts (l:List ℕ): (l.map noneQ).map kw=l ∧ P (l.map noneQ)=2*l.sum ∧ Q (l.map noneQ)=0 ∧ R (l.map noneQ)=0 ∧ e (l.map noneQ)=0:=by
    induction l with
    | nil =>simp [eNil,P,Q,R]
    | cons a t ih =>
      rcases ih with ⟨u,v,x,y,z⟩
      simp only[List.map_cons,List.sum_cons,eCons,p_cons,q_cons,r_cons,u,v,x,y,z]
      dsimp[kw,kp0,kp1,kq0,kq1,kr0,kr1,pack,noneQ,kinternal,kp,kq,kr]
      refine ⟨rfl,by ring,rfl,rfl,by ring⟩
  have bothFacts (l:List ℕ): (l.map both).map kw=l ∧ P (l.map both)=2*l.sum ∧ Q (l.map both)=2*l.sum ∧ R (l.map both)=0 ∧ e (l.map both)=2*l.sum^2:=by
    induction l with
    | nil =>simp [eNil,P,Q,R]
    | cons a t ih =>
      rcases ih with ⟨u,v,x,y,z⟩
      simp only[List.map_cons,List.sum_cons,eCons,p_cons,q_cons,r_cons,u,v,x,y,z]
      dsimp[kw,kp0,kp1,kq0,kq1,kr0,kr1,pack,both,kinternal,kp,kq,kr]
      constructor
      · rfl
      · refine ⟨by ring,by ring,by omega,by ring⟩
  let c:ℝ:=(5-Real.sqrt 13)/2
  have cFacts : 5/8<c ∧ c<1 ∧ c^2-5*c+3=0:=by
    have s:=Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
    have nn:=Real.sqrt_nonneg 13
    have lo :3<Real.sqrt 13:=by exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hi :Real.sqrt 13<15/4:=by exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    unfold c;refine ⟨by linarith,by linarith,by nlinarith⟩
  have crossLayer (l:List ℕ)(k:ℕ)(v:0<k)(b:k≤2*l.sum):
      ∃A a B,l=A++a::B ∧ 2*A.sum≤k ∧ k≤2*(A.sum+a):=by
    induction l generalizing k with
    | nil =>simp at b;omega
    | cons h t ih =>
      by_cases h0:k≤2*h
      · exact ⟨[],h,t,rfl,by simp,by simpa using h0⟩
      · rw[List.sum_cons]at b
        obtain ⟨u,a,v0,dx,g,f⟩:=ih (k-2*h) (by omega) (by omega)
        exact ⟨h::u,a,v0,by simp[dx],by simp only[List.sum_cons];omega,by simp only[List.sum_cons];omega⟩
  have splitPick (A B:List ℕ)(a H t:ℕ)(sizes:H=A.sum+a+B.sum)
      (ht:2*A.sum+t=H)(cap:t≤2*a):
      ∃s:List Pick, s.map kw=A++a::B ∧ chosen s=3*H ∧ e s=2*A.sum^2+t*(2*A.sum+a):=by
    let m:=mid a t cap
    have mp:(kp m)=2*a:=by change a+a=2*a;omega
    have mq:(kq m)=t:=by change min t a+(t-min t a)=t;omega
    have mr:(kr m)=0:=rfl
    have mi:(kinternal m)=a*t:=by
      change a*(t-min t a)+a*(min t a)+(min t a)*0+(t-min t a)*0+0*a+0*a=a*t; simp only[Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      have z:min t a+(t-min t a)=t:=by omega
      nlinarith [congrArg (fun v=>a*v) z]
    obtain ⟨aw,ap,aq,ar,ae⟩:=bothFacts A
    obtain ⟨bw,bp,bq,br,be⟩:=noneFacts B
    refine ⟨A.map both ++ m::B.map noneQ,?_,?_,?_⟩
    · simp[aw,bw,m,mid,kw,pack]
    · simp only[chosen,p_app,q_app,r_app,p_cons,q_cons,r_cons,ap,aq,ar,bp,bq,br,mp,mq,mr];omega
    · simp only[e_app,eCons,p_cons,q_cons,r_cons,ap,aq,ar,ae,bp,bq,br,be,mp,mq,mr,mi];ring
  have smallCase (l:List ℕ)(nonzero:0<l.sum)(small:∀i∈l,2*i≤l.sum):
      ∃s:List Pick, s.map kw=l ∧ chosen s=3*l.sum ∧ (Nat.cast (R := ℝ) (e s))≤c*(l.sum:ℝ)^2:=by
    obtain ⟨A,a,B,eq,h0,h1⟩:=crossLayer l l.sum nonzero (by omega)
    have sizes:l.sum=A.sum+a+B.sum:=by simp[eq,Nat.add_assoc]
    have bound:=small a (by simp[eq])
    let t:=l.sum-2*A.sum
    have t0:2*A.sum+t=l.sum:=by dsimp[t];omega
    obtain ⟨s,w,card,en⟩:=splitPick A B a l.sum t sizes t0 (by omega)
    refine ⟨s,w.trans eq.symm,card,?_⟩
    rw[en];simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have s0:2*(A.sum:ℝ)+t=l.sum:=by exact_mod_cast t0
    have za:2*(a:ℝ)≤l.sum:=by exact_mod_cast bound
    have nA:(0:ℝ)≤l.sum+2*a:=by positivity
    have ns0:(5/8:ℝ)*l.sum^2≤c*(l.sum:ℝ)^2:=mul_le_mul_of_nonneg_right cFacts.1.le (sq_nonneg _)
    apply le_trans _ ns0
    nlinarith [sq_nonneg ((a:ℝ)-t),mul_nonneg (sub_nonneg.mpr za) nA,
      congrArg (fun x:ℝ=>x*x) s0]
  have twoGiant (a b:ℕ)(cap:b≤a)(l:List ℕ)(rest:l.sum=b):
      ∃s:List Pick,s.map kw=a::l ∧ chosen s=3*(a+b) ∧ e s=a*(a+b):=by
    obtain ⟨w,p,q,r,e0⟩:=noneFacts l
    let h:=giant a b cap
    refine ⟨h::l.map noneQ,by simp[w,h,giant,kw,pack],?_,?_⟩
    · simp only[chosen,p_cons,q_cons,r_cons,h,giant,kp,kq,kr,kp0,kp1,kq0,kq1,kr0,kr1,pack,p,q,r,rest];omega
    · simp only[eCons,h,giant,kinternal,kp,kq,kr,kp0,kp1,kq0,kq1,kr0,kr1,pack,e0,p,q,r,rest];ring
  have parGiant (a:ℕ)(l:List ℕ)(s:List Pick)(ws:s.map kw=l)(z:chosen s=3*l.sum):
      ∃u:List Pick,u.map kw=a::l ∧ chosen u=3*(a+l.sum) ∧ e u=3*a*l.sum+e s:=by
    refine ⟨parity a::s,by simp[parity,ws,kw,pack],?_,?_⟩
    · unfold chosen at *;simp only[p_cons,q_cons,r_cons,parity,kp,kq,kr,kp0,kp1,kq0,kq1,kr0,kr1,pack];omega
    · simp only[eCons,parity,kinternal,kp,kq,kr,kp0,kp1,kq0,kq1,kr0,kr1,pack];unfold chosen at z
      nlinarith [congrArg (fun v=>a*v) z]
  have parEval (a b:ℝ)(a0:0≤a)(h:c*(a+b)≤a) : 3*a*b+c*b^2≤c*(a+b)^2:=by
    have f:=cFacts
    have p:(3-c)*b≤c*(a+b):=by
      have e:(3-c)*(1-c)=c:=by nlinarith [f.2.2]
      calc (3-c)*b ≤ (3-c)*((1-c)*(a+b)) :=by apply mul_le_mul_of_nonneg_left _ (by linarith [f.2.1]);linarith
           _ = c*(a+b):=by rw[←mul_assoc,e]
    nlinarith [mul_nonneg a0 (sub_nonneg.mpr p)]
  have selectors (l:List ℕ): ∃s:List Pick, s.map kw=l ∧ chosen s=3*l.sum ∧ (Nat.cast (R := ℝ) (e s))≤c*(l.sum:ℝ)^2:=by
    induction eqL:l.length using Nat.strong_induction_on generalizing l with
    | h k ih =>
      by_cases zero:l.sum=0
      · obtain ⟨w,p,q,r,e0⟩:=noneFacts l
        exact ⟨l.map noneQ,w,by simp[chosen,p,q,r,zero],by simp[e0,zero]⟩
      by_cases small:∀i∈l,2*i≤l.sum
      · exact smallCase l (by omega) small
      push Not at small
      obtain ⟨a,ma,large⟩:=small
      obtain ⟨A,B,w⟩:=List.mem_iff_append.mp ma
      let L:=B++A
      have sm:l.sum=a+L.sum:=by simp[w,L];omega
      have szL:L.length<l.length:=by simp[w,L];omega
      have ba:L.sum≤a:=by omega
      have whole:∃s:List Pick,s.map kw=a::L ∧ chosen s=3*l.sum ∧ (Nat.cast (R := ℝ) (e s))≤c*(l.sum:ℝ)^2:=by
        by_cases tiny:(a:ℝ)≤c*l.sum
        · obtain ⟨s,t,z,f⟩:=twoGiant a L.sum ba L rfl
          refine ⟨s,t,sm ▸ z,?_⟩
          rw [←sm] at f
          rw [f,Nat.cast_mul]
          nlinarith [mul_nonneg (sub_nonneg.mpr tiny) (Nat.cast_nonneg (α:=ℝ) l.sum)]
        · obtain ⟨s,w0,k,b0⟩:=ih L.length (by omega) L rfl
          obtain ⟨u,n,d,y⟩:=parGiant a L s w0 k
          refine ⟨u,n,sm ▸ d,?_⟩
          have v:(l.sum:ℝ)=a+L.sum:=by exact_mod_cast sm
          have g:=parEval (a:ℝ) (L.sum:ℝ) (by positivity) (by rw [←v];linarith)
          rw[y,v,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat];linarith
      obtain ⟨s,h,card,cost⟩:=whole
      have sp:s.map kw=(a::B)++A:=h
      obtain ⟨u,v,cat,up,vp⟩:=els s _ _ sp
      refine ⟨v++u.map krot,?_,?_,?_⟩
      · rw[List.map_append,rotW,up,vp,w]
      · rwa[←cardSwitch,←cat]
      · rwa[←switch,←cat]
  
  let katom (x:Pick):Fin 6→ℕ:=![(kp0 x),(kp1 x),(kq0 x),(kq1 x),(kr0 x),(kr1 x)]
  let inHex (a b:Fin 6):Bool:=decide (a.val/2≠b.val/2 ∧ a.val%2≠b.val%2)
  let outHex (a b:Fin 6):Bool:=decide (b.val/2=(a.val/2+1)%3)
  let mix (x y:Pick):ℕ:=(kp x)*(kq y)+(kq x)*(kr y)+(kr x)*(kp y)
  have atomTotal x: ∑a,(katom x a)=(kp x)+(kq x)+(kr x):=by simp [katom,Fin.sum_univ_succ,kp,kq,kr];omega
  have atomCap (x:Pick)(a:Fin 6):(katom x) a≤(kw x):=by rcases (caps x) with ⟨h0,h1,h2,h3,h4,h5⟩;fin_cases a <;> simp [katom, *]
  have inMatrix x: (∑a,∑b,if inHex a b then katom x a*(katom x) b else 0)=2*(kinternal x):=by
    norm_num [Fin.sum_univ_succ,inHex,katom,kinternal];ring
  have outMatrix x y: (∑a,∑b,if outHex a b then katom x a*katom y b else 0)=mix x y:=by
    norm_num [Fin.sum_univ_succ,outHex,katom,mix,kp,kq,kr];ring
  have revMatrix x y: (∑a,∑b,if outHex b a then katom x a*katom y b else 0)=mix y x:=by rw[sum_comm];simpa only[Nat.mul_comm] using outMatrix y x
  let matrix (s:List Pick)(i j:Fin s.length):ℕ:=if i=j then 2*(kinternal s[i]) else if i<j then mix s[i] s[j] else mix s[j] s[i]
  have sumMix (h:Pick)(t:List Pick): ∑i:Fin t.length,mix h t[i]=(kp h)*Q t+(kq h)*R t+(kr h)*P t:=by
     induction t with
     | nil =>simp[P,Q,R]
     | cons v l ih =>
        change (∑i:Fin (l.length+1),mix h (v::l)[i])=_
        rw[Fin.sum_univ_succ];change mix h v+(∑i:Fin l.length,mix h l[i])=_
        rw[ih,p_cons,q_cons,r_cons];unfold mix;ring
  have matrixTotal (s:List Pick) : (∑i,∑j,matrix s i j)=2*e s:=by
    induction s with
    | nil =>simp[eNil]
    | cons h t ih =>
      have d:matrix (h::t) 0 0=2*(kinternal h):=by simp [matrix]
      have lo (i:Fin t.length):matrix (h::t) 0 i.succ=mix h t[i]:=by simp[matrix, Ne.symm (Fin.succ_ne_zero i)]
      have hi (i:Fin t.length):matrix (h::t) i.succ 0=mix h t[i]:=by simp[matrix]
      have ss (i j:Fin t.length):matrix (h::t) i.succ j.succ=matrix t i j:=by simp[matrix]
      change (∑i:Fin (t.length+1),∑j:Fin (t.length+1),matrix (h::t) i j)=_
      rw[Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp only [d,lo]
      simp_rw [Fin.sum_univ_succ (fun j=> matrix (h::t) _ j),hi,ss]
      rw[Finset.sum_add_distrib (f:=fun i:Fin t.length => mix h t[i]) (g:=fun i=>∑j,matrix t i j),ih,sumMix,eCons];ring
  let rule {n:ℕ}(x y:Fin n × Fin 6):Bool:=
    if x.1=y.1 then inHex x.2 y.2 else if x.1<y.1 then outHex x.2 y.2 else outHex y.2 x.2
  have sumAt {X:Type}(s:List X)(f:X→ℕ): (∑i:Fin s.length,f s[i])=(s.map f).sum:=by
    induction s with
    | nil =>simp
    | cons h t ih =>
      change (∑i:Fin (t.length+1),f (h::t)[i])=_
      rw[Fin.sum_univ_succ];change f h+(∑i:Fin t.length,f t[i])=_
      rw[ih];rfl
  have totalAtoms (s:List Pick): (∑x:Fin s.length × Fin 6,(katom s[x.1]) x.2)=chosen s:=by
    rw[Fintype.sum_prod_type];change (∑i:Fin s.length,∑a:Fin 6,(katom s[i]) a)=_
    have t(i:Fin s.length):(∑a:Fin 6,(katom s[i]) a)=(kp s[i])+(kq s[i])+(kr s[i]):=atomTotal _
    simp_rw[t];rw[sum_add_distrib,sum_add_distrib]
    rw[sumAt,sumAt,sumAt]
  have countPlan (s:List Pick):
      (∑x:Fin s.length × Fin 6,∑y:Fin s.length × Fin 6,if rule x y then (katom s[x.1]) x.2*(katom s[y.1]) y.2 else 0)=2*e s:=by
    rw[←matrixTotal]
    simp_rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    by_cases eq:i=j
    · subst j;simp [rule,matrix];exact inMatrix _
    · by_cases lo:i<j
      · simp [eq,lo,rule,matrix];exact outMatrix _ _
      · simp [eq,lo,rule,matrix];exact revMatrix _ _
  obtain ⟨s,w,z,ec⟩:=selectors l
  subst l
  let f:V→Fin s.length × Fin 6:=fun x=>(⟨F x,by simpa using v x⟩,B x)
  have fmass (i:Fin s.length)(a:Fin 6):((univ:Finset V).filter fun x=>f x=(i,a)).card=(kw s[i]):=by
    let j:Fin (s.map kw).length:=⟨i.val,by simp⟩
    have q:=fibres j a
    have eq:∀x:V,f x=(i,a)↔F x=i.val ∧ B x=a:=fun x=>by simp[f,Fin.ext_iff]
    simpa [eq,j] using q
  have n:Fintype.card V=6*(s.map kw).sum:=by
    have t:=StackTransfer.total f univ
    rw[Fintype.sum_prod_type]at t
    simp_rw [fmass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]at t
    rw[←Finset.mul_sum,sumAt]at t
    simpa using t
  let plan:Fin s.length × Fin 6→ℕ:=fun x=>(katom s[x.1]) x.2
  obtain ⟨S,hm⟩:=StackTransfer.realize f plan (fun ⟨i,a⟩=>by rw[fmass];exact atomCap _ _)
  have hcard:=StackTransfer.total f S
  simp_rw [hm] at hcard
  change S.card=(∑x:Fin s.length × Fin 6,(katom s[x.1]) x.2) at hcard
  rw[totalAtoms,z]at hcard
  have ml (x y:V)(ed:G.Adj x y):rule (f x) (f y)=true:=by
    dsimp only [rule,f];simp only [Fin.mk.injEq];exact maps x y ed
  have en:=StackTransfer.edge_upper G rule f ml S
  simp_rw [hm] at en
  change 2*(G.induce (S:Set V)).edgeSet.ncard≤(∑x:Fin s.length × Fin 6,∑y:Fin s.length × Fin 6,if rule x y then (katom s[x.1]) x.2*(katom s[y.1]) y.2 else 0)at en
  rw[countPlan]at en
  have ni:(G.induce (S:Set V)).edgeSet.ncard≤e s:=by omega
  have nr:((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Nat.cast (R := ℝ) (e s)):=by exact_mod_cast ni
  refine ⟨S,by omega,?_⟩
  rw[n,Nat.cast_mul,Nat.cast_ofNat];dsimp[c]at ec
  nlinarith
end

namespace HexSides
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem partition_sum (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    2*(G.induce (S:Set V)).edgeSet.ncard+(∑u∈S, (Sᶜ.filter (G.Adj u)).card)
      =∑u∈S, G.degree u :=by
  rw[counted_induced,←sum_add_distrib]
  apply sum_congr rfl;intro u _
  rw[←card_union_of_disjoint (show Disjoint (S.filter (G.Adj u)) (Sᶜ.filter (G.Adj u)) from
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_compl_right),←filter_union,Finset.union_compl]
  rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
theorem interchange (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    (∑u∈S,(Sᶜ.filter (G.Adj u)).card)=(∑v∈Sᶜ,(S.filter (G.Adj v)).card):=by
  simp_rw[card_filter];rw[sum_comm];apply sum_congr rfl;intro v _
  apply sum_congr rfl;intro u _;simp[G.adj_comm]
theorem regular_sides (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ)(deg:∀v,G.degree v=k)
    (S:Finset V)(bal:2*S.card=Fintype.card V):
    (G.induce (S:Set V)).edgeSet.ncard=(G.induce ((Sᶜ:Finset V):Set V)).edgeSet.ncard:=by
  have t:=partition_sum G S
  have u:=partition_sum G Sᶜ
  simp only [compl_compl] at u
  rw[interchange G S]at t
  have cards:=Finset.card_compl S
  have same:S.card=Sᶜ.card:=by omega
  simp only[deg,sum_const,nsmul_eq_mul]at t u
  rw[same]at t
  omega
theorem both_le (G:SimpleGraph V) [DecidableRel G.Adj](S:Finset V):
    (G.induce (S:Set V)).edgeSet.ncard+(G.induce ((Sᶜ:Finset V):Set V)).edgeSet.ncard≤G.edgeSet.ncard:=by
  have t:=partition_sum G S;have u:=partition_sum G Sᶜ
  have v: (∑x∈S,G.degree x)+(∑x∈Sᶜ,G.degree x)=∑x,G.degree x:=by rw[←sum_union disjoint_compl_right,Finset.union_compl]
  have z:=G.sum_degrees_eq_twice_card_edges
  have p:G.edgeSet.ncard=G.edgeFinset.card:=by rw [SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
  omega
omit [DecidableEq V] in
theorem induced_diff (G H:SimpleGraph V)(S:Finset V) :
    (G.induce (S:Set V)).edgeSet.ncard ≤ (H.induce (S:Set V)).edgeSet.ncard+
      ((G\H).induce (S:Set V)).edgeSet.ncard:=by
  have e: (G\H).induce (S:Set V)=(G.induce (S:Set V))\(H.induce (S:Set V)):=by ext;rfl
  rw[e,SimpleGraph.edgeSet_sdiff,add_comm]
  exact Set.ncard_le_ncard_sdiff_add_ncard _ _
end
end HexSides

open scoped Classical
noncomputable section
theorem modelDegree {V:Type} [Fintype V] (H:SimpleGraph V) (l:List ℕ)(F:V→ℕ)(v:∀x,F x<l.length)(B:V→Fin 6)
    (fibres:∀i:Fin l.length,∀a:Fin 6, ((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i])
    (edge:∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true)(x:V): (H.neighborSet x).ncard=2*l.sum:=by
  let inHex (a b:Fin 6):Bool:=decide (a.val/2≠b.val/2 ∧ a.val%2≠b.val%2)
  let outHex (a b:Fin 6):Bool:=decide (b.val/2=(a.val/2+1)%3)
  have rowCount (a:Fin 6): (∑b:Fin 6,if inHex a b then 1 else 0)=2 ∧ (∑b:Fin 6,if outHex a b then 1 else 0)=2 ∧ (∑b:Fin 6,if outHex b a then 1 else 0)=2:=by fin_cases a <;> decide
  classical
  let f:V→Fin l.length × Fin 6:=fun y=>(⟨F y,v y⟩,B y)
  have fs (i:Fin l.length)(a:Fin 6):((univ:Finset V).filter fun z=>f z=(i,a)).card=l[i]:=by
    have e:∀y:V,f y=(i,a)↔F y=i.val ∧ B y=a:=fun y=>by simp[f,Fin.ext_iff]
    simpa [e] using fibres i a
  let row:Fin l.length × Fin 6→ℕ:=fun (i,b)=>if (if F x=i.val then inHex (B x) b else if F x < i.val then outHex (B x) b else outHex b (B x)) then 1 else 0
  have n:(∑y:V,row (f y))=(H.neighborSet x).ncard:=by
    rw[←H.coe_neighborFinset,Set.ncard_coe_finset,H.neighborFinset_eq_filter,card_filter];apply sum_congr rfl;intro y _;simp only [edge];rfl
  rw[←n,StackTransfer.gather f univ row,Fintype.sum_prod_type]
  have z(i:Fin l.length):(∑b:Fin 6,((univ:Finset V).filter fun z=>f z=(i,b)).card*row (i,b))=2*l[i]:=by
    simp_rw [fs];rw[←Finset.mul_sum,mul_comm]
    congr 1
    have u:=rowCount (B x)
    by_cases h:F x=i.val
    · simpa[row,h]using u.1
    · by_cases d:F x < i.val
      · simpa[row,h,d]using u.2.1
      · simpa[row,h,d]using u.2.2
  simp_rw[z];rw[←Finset.mul_sum];congr 1
  have su (l:List ℕ): (∑i:Fin l.length,l[i])=l.sum:=by
    induction l with
    | nil =>simp
    | cons h t ih =>
      change (∑i:Fin (t.length+1),(h::t)[i])=_
      rw[Fin.sum_univ_succ];change h+(∑i:Fin t.length,t[i])=_;rw[ih];rfl
  exact su l

theorem edit {V:Type} [Fintype V] (G H:SimpleGraph V)(l:List ℕ)
    (F:V→ℕ)(v:∀x,F x<l.length)(B:V→Fin 6)
    (fibres:∀i:Fin l.length,∀a:Fin 6, ((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i])
    (maps:∀x y,H.Adj x y → (if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true)
    (k:ℕ)(reg:∀v,(H.neighborSet v).ncard=k)
    (budget:800*(G.edgeSet\H.edgeSet).ncard≤Fintype.card V^2):
    ∃A:Set V,2*A.ncard=Fintype.card V ∧ 50*(G.induce A).edgeSet.ncard≤Fintype.card V^2:=by
  classical
  obtain ⟨S,bal,actual⟩:=graph H l F v B fibres maps
  have sq:721/200<(Real.sqrt 13):=by exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have f:(5-Real.sqrt 13)/72≤31/1600:=by linarith
  have b:=le_trans actual (mul_le_mul_of_nonneg_right f (sq_nonneg _))
  have small:1600*(H.induce (S:Set V)).edgeSet.ncard≤31*(Fintype.card V)^2:=by
    exact_mod_cast (show (1600:ℝ)*(H.induce (S:Set V)).edgeSet.ncard≤31*(Fintype.card V:ℝ)^2 by linarith)
  have d (x:V):H.degree x=k:=by have u:=reg x;rw[←H.coe_neighborFinset,Set.ncard_coe_finset]at u;exact u
  have rs:=HexSides.regular_sides H k d S bal
  have n:=HexSides.both_le (G\H) S
  rw[SimpleGraph.edgeSet_sdiff]at n
  have el:=HexSides.induced_diff G H S
  have er:=HexSides.induced_diff G H Sᶜ
  have card:=Finset.card_compl S
  have same:S.card=Sᶜ.card:=by omega
  by_cases a:50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2
  · exact ⟨S,by simpa using bal,a⟩
  · refine ⟨((Sᶜ:Finset V):Set V),?_,?_⟩
    · rw[Set.ncard_coe_finset,←same,bal]
    · omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem coverFit {V:Type} [Fintype V] (G:SimpleGraph V)(c:G.Coloring (Fin 3))(tri:G.CliqueFree 3)(t:Equiv.Perm V)
    (ed:∀x,G.Adj x (t x))(tr:∀x,c (t x)=c x+1)(md:∀x,Fintype.card V≤3*(G.neighborSet x).ncard):
    ∃ (l:List ℕ)(F:V→ℕ)(B:V→Fin 6),(∀x,F x<l.length) ∧
    (∀i:Fin l.length,∀a:Fin 6, ((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,G.Adj x y → (if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    ∃k:ℕ,∀x,(G.neighborSet x).ncard=k:=by
  classical
  let inHex (a b:Fin 6):Bool:=decide (a.val/2≠b.val/2 ∧ a.val%2≠b.val%2)
  let outHex (a b:Fin 6):Bool:=decide (b.val/2=(a.val/2+1)%3)
  let colour (c:V→(Fin 3))(i:(Fin 3)):Finset V:=univ.filter fun x=>c x=i
  let out (G:SimpleGraph V)(c:V→(Fin 3))(x:V):Finset V:=univ.filter fun y=>G.Adj x y ∧ c y=c x+1
  let inc (G:SimpleGraph V)(c:V→(Fin 3))(x:V):Finset V:=univ.filter fun y=>G.Adj y x ∧ c x=c y+1
  have bcases {i j:(Fin 3)}(h:i≠j):j=i+1∨i=j+1:=by revert i j;decide
  have twiceC (i:(Fin 3)):i+1+1+1=i:=by decide +revert
  have notBack {i j:(Fin 3)}(h:j=i+1):i≠j+1:=by revert i j;decide
  have shiftCover (c:V→(Fin 3))(P:V→Prop)(t:Equiv.Perm V)(tr:∀x,c (t x)=c x+1)(same:∀x,P (t x)↔P x)
    (i:(Fin 3)): ((univ:Finset V).filter fun x=>c x=i ∧ P x).card=((univ:Finset V).filter fun x=>c x=i+1 ∧ P x).card:=by
    let A:=fun i:(Fin 3)=>(univ:Finset V).filter fun x=>c x=i ∧ P x
    have sm:(A i).map t.toEmbedding=A (i+1):=by
      ext x;constructor
      · intro hx;obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
        obtain ⟨v,p⟩:c y=i ∧ P y:=(mem_filter.mp hy).2
        exact mem_filter.mpr ⟨mem_univ _,by simpa [t.coe_toEmbedding,tr,v] using (same y).mpr p⟩
      · intro hx;obtain ⟨v,p⟩:c x=i+1 ∧ P x:=(mem_filter.mp hx).2
        let y:=t.symm x
        have u:t y=x:=t.apply_symm_apply _
        have s:c y=i:=by have z:=tr y;rw[u,v]at z;exact add_right_cancel z.symm
        exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,s,(same y).mp (u ▸ p)⟩,u⟩
    exact (card_map _).symm.trans (congrArg Finset.card sm)
  have allSame (f:(Fin 3)→ℕ)(v:∀i,f i=f (i+1))(i j:(Fin 3)):f i=f j:=by
    have h0:f 0=f 1:=v 0;have h1:f 1=f 2:=v 1
    fin_cases i <;> fin_cases j <;> first | exact rfl | exact h0 | exact h1 | exact h0.trans h1 | exact h0.symm | exact h1.symm | exact (h0.trans h1).symm
  have balance (c:V→(Fin 3))(P:V→Prop)(t:Equiv.Perm V)(tr:∀x,c (t x)=c x+1)(same:∀x,P (t x)↔P x)(i j:(Fin 3)):
    ((univ:Finset V).filter fun x=>c x=i ∧ P x).card=((univ:Finset V).filter fun x=>c x=j ∧ P x).card:=
    allSame _ (shiftCover c P t tr same) i j
  have colours (c:V→(Fin 3))(t:Equiv.Perm V)(tr:∀x,c (t x)=c x+1):
    ∃m:ℕ,Fintype.card V=3*m ∧ ∀i,(colour c i).card=m:=by
    have e(i j:(Fin 3)):(colour c i).card=(colour c j).card:=by
      simpa [colour] using balance c (fun _=>True) t tr (by tauto) i j
    have u:=sum_card_fiberwise_eq_card_filter (univ:Finset V) (univ:Finset (Fin 3)) c
    have v:(colour c 0).card+(colour c 1).card+(colour c 2).card=Fintype.card V:=by simpa [colour,Fin.sum_univ_three] using u
    refine ⟨(colour c 0).card,?_,fun i=>e i 0⟩
    rw[e 1 0,e 2 0]at v;omega
  have neigh (G:SimpleGraph V)(c:G.Coloring (Fin 3))(x:V):
      (G.neighborSet x).ncard=(out G c x).card+(inc G c x).card:=by
    have d:Disjoint (out G c x) (inc G c x):=by
      refine disjoint_left.mpr ?_;intro y ho hi
      exact notBack (mem_filter.mp ho).2.2 (mem_filter.mp hi).2.2
    have w:out G c x∪inc G c x=G.neighborFinset x:=by
      ext y;constructor
      · intro h;rcases mem_union.mp h with u|u
        · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp u).2.1
        · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp u).2.1.symm
      · intro h;have xy: G.Adj x y:=(G.mem_neighborFinset _ _).mp h
        rcases bcases (c.valid xy) with l|r
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,xy,l⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,xy.symm,r⟩)
    rw[←G.coe_neighborFinset,Set.ncard_coe_finset,←w,card_union_of_disjoint d]
  have blocks (G:SimpleGraph V)(c:G.Coloring (Fin 3))(tri:G.CliqueFree 3){x y:V}
      (xy:G.Adj x y)(j:c y=c x+1):
      Disjoint (inc G c x) (out G c y) ∧ inc G c x∪out G c y⊆colour c (c y+1):=by
    constructor
    · apply Finset.disjoint_left.mpr;intro z a b
      have zx: G.Adj z x:=(mem_filter.mp a).2.1
      have yz: G.Adj y z:=(mem_filter.mp b).2.1
      exact G.isIndepSet_neighborSet_of_triangleFree tri x xy zx.symm yz.ne yz
    · intro z hz;rcases mem_union.mp hz with h|h
      · have h':c x=c z+1:=(mem_filter.mp h).2.2
        exact mem_filter.mpr ⟨mem_univ _,by rw[j,h',twiceC]⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have constOut (d:V→ℕ)(t:Equiv.Perm V)(le:∀x,d (t x)≤d x):∀x,d (t x)=d x:=by
    have s:(∑x,d (t x))=∑x,d x:=Equiv.sum_comp t d
    intro x
    by_contra h
    have z:d (t x)<d x:=lt_of_le_of_ne (le x) h
    have g:(∑x,d (t x))<∑x,d x:=sum_lt_sum (fun y _=>le y) ⟨x,mem_univ _,z⟩
    omega
  have orient (G:SimpleGraph V)(c:G.Coloring (Fin 3))(tri:G.CliqueFree 3)(t:Equiv.Perm V)
      (ed:∀x,G.Adj x (t x))(tr:∀x,c (t x)=c x+1)(m:ℕ)
      (cols:∀i,(colour c i).card=m)(md:∀x,m≤(G.neighborSet x).ncard):
      (∀x,(out G c (t x)).card=(out G c x).card) ∧
      (∀x,(G.neighborSet x).ncard=m) ∧
      (∀x,inc G c x∪out G c (t x)=colour c (c (t x)+1)) ∧
      ∀x y,c y=c x+1 → (out G c y).card≠(out G c x).card →
        (G.Adj x y ↔ (out G c y).card<(out G c x).card):=by
    have mono {x y:V}(xy:G.Adj x y)(j:c y=c x+1):(out G c y).card≤(out G c x).card:=by
      obtain ⟨d,sub⟩:=blocks G c tri xy j
      have g:=card_le_card sub;rw[card_union_of_disjoint d,cols]at g
      have a:=md x;rw[neigh G c x]at a;omega
    have eq:=constOut (fun x=>(out G c x).card) t (fun x=>mono (ed x) (tr x))
    have reg (x:V):(G.neighborSet x).ncard=m:=by
      obtain ⟨dj,sub⟩:=blocks G c tri (ed x) (tr x);have g:=card_le_card sub
      rw[card_union_of_disjoint dj,cols,eq]at g;have a:=md x;rw[neigh G c x]at a ⊢;omega
    have parts (x:V):inc G c x∪out G c (t x)=colour c (c (t x)+1):=by
      obtain ⟨dj,sub⟩:=blocks G c tri (ed x) (tr x)
      exact eq_of_subset_of_card_le sub (by rw[cols,card_union_of_disjoint dj,eq];have q:=reg x;rw[neigh G c x]at q;omega)
    refine ⟨eq,reg,parts,?_⟩
    intro x y arrow diff
    refine ⟨fun h=>lt_of_le_of_ne (mono h arrow) diff,?_⟩
    intro lt
    let z:=t.symm x
    have zz:t z=x:=t.apply_symm_apply _
    have full:=parts z;rw[zz]at full
    have hy:y∈colour c (c x+1):=mem_filter.mpr ⟨mem_univ _,arrow⟩
    rw[←full,mem_union]at hy
    rcases hy with hl|hr
    · have q:=mono (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
      have u:=eq z;rw[zz]at u;omega
    · exact (mem_filter.mp hr).2.1
  let band (c:V→(Fin 3))(P:V→Prop)(i:(Fin 3)):Finset V:=univ.filter fun x=>c x=i ∧ P x
  have mem_band (c:V→(Fin 3))(P:V→Prop)(i:(Fin 3))(x:V):x∈band c P i ↔ c x=i ∧ P x:=by simp[band]
  have biCount (G:SimpleGraph V)(A B:Finset V)(m n:ℕ)
     (ha:∀x∈A,(B.filter (G.Adj x)).card=m)(hb:∀x∈B,(A.filter (G.Adj x)).card=n):
     A.card*m=B.card*n:=by
    calc _ = ∑x∈A,(B.filter (G.Adj x)).card:=by rw[sum_congr rfl ha];simp
         _ = ∑y∈B,(A.filter (G.Adj y)).card:=by
           simp_rw[card_filter];rw[sum_comm];apply sum_congr rfl;intro y _;apply sum_congr rfl;intro x _;simp[G.adj_comm]
         _ = _:=by rw[sum_congr rfl hb];simp
  have levelRegular (G:SimpleGraph V)(c:G.Coloring (Fin 3))(t:Equiv.Perm V)(tr:∀x,c (t x)=c x+1)
      (d:V→ℕ)(deg:∀x,(out G c x).card=d x)(eq:∀x,d (t x)=d x)(m:ℕ)
      (cols:∀i,(colour c i).card=m)(reg:∀x,(G.neighborSet x).ncard=m)
      (cross:∀ x y,c y=c x+1 → d y≠d x → (G.Adj x y↔d y<d x))
      (j:ℕ) : ∃h:ℕ,(∀i,(band c (fun y=>d y=j) i).card=2*h) ∧
      ∀x,d x=j → ((band c (fun y=>d y=j) (c x+1)).filter (G.Adj x)).card=h ∧
                  ((band c (fun y=>d y=j) (c x+1+1)).filter (G.Adj x)).card=h:=by
    classical
    let L:=band c (fun y=>d y=j);let D:=band c (fun y=>d y<j);let A:=band c (fun y=>j<d y)
    have eql (i:(Fin 3)):(L i).card=(L 0).card:=balance c _ t tr (by intro x;rw[eq]) i 0
    have eqd (i:(Fin 3)):(D i).card=(D 0).card:=balance c _ t tr (by intro x;rw[eq]) i 0
    have eqa (i:(Fin 3)):(A i).card=(A 0).card:=balance c _ t tr (by intro x;rw[eq]) i 0
    have partition:(D 0∪L 0)∪A 0=colour c 0:=by ext x;by_cases k:c x=0 <;> simp [D,L,A,colour,k,band];omega
    have d0:Disjoint (D 0) (L 0):=by apply Finset.disjoint_left.mpr;intro x h g;simp[D,L,band]at h g;omega
    have d1:Disjoint (D 0∪L 0) (A 0):=by apply Finset.disjoint_left.mpr;intro x h g;simp[D,L,A,band]at h g;omega
    have total:(D 0).card+(L 0).card+(A 0).card=m:=by rw[←card_union_of_disjoint d0,←card_union_of_disjoint d1,partition,cols]
    have pre (i k:(Fin 3))(h:i=k+1):k=i+1+1:=by rw[h,twiceC]
    let q:=j-(D 0).card
    let p:=m-j-(A 0).card
    have within (x:V)(xx:d x=j):
       ((L (c x+1)).filter (G.Adj x)).card=q ∧ ((L (c x+1+1)).filter (G.Adj x)).card=p:=by
      let B:=L (c x+1);let C:=L (c x+1+1)
      have ou:out G c x=D (c x+1)∪B.filter (G.Adj x):=by
        ext y;constructor
        · intro w;obtain ⟨xy,cl⟩:G.Adj x y ∧ c y=c x+1:=(mem_filter.mp w).2
          by_cases f:d y=j
          · exact mem_union_right _ (mem_filter.mpr ⟨(mem_band ..).mpr ⟨cl,f⟩,xy⟩)
          · exact mem_union_left _ ((mem_band ..).mpr ⟨cl,xx ▸ (cross _ _ cl (xx ▸ f)).mp xy⟩)
        · intro h;rcases mem_union.mp h with h|h
          · obtain ⟨cl,lt⟩:= (mem_band ..).mp h
            exact mem_filter.mpr ⟨mem_univ _,(cross _ _ cl (by omega)).mpr (by omega),cl⟩
          · obtain ⟨v,e⟩:=mem_filter.mp h
            exact mem_filter.mpr ⟨mem_univ _,e,((mem_band ..).mp v).1⟩
      have ind:inc G c x=A (c x+1+1)∪C.filter (G.Adj x):=by
        ext y;constructor
        · intro w;obtain ⟨xy,cl⟩:G.Adj y x ∧ c x=c y+1:=(mem_filter.mp w).2
          by_cases f:d y=j
          · exact mem_union_right _ (mem_filter.mpr ⟨(mem_band ..).mpr ⟨pre _ _ cl,f⟩,xy.symm⟩)
          · exact mem_union_left _ ((mem_band ..).mpr ⟨pre _ _ cl,by have g: d x<d y:=(cross _ _ cl (by omega)).mp xy;omega⟩)
        · intro h;rcases mem_union.mp h with h|h
          · obtain ⟨cl,lt⟩:=(mem_band ..).mp h
            have z:c x=c y+1:=by rw[cl,twiceC]
            exact mem_filter.mpr ⟨mem_univ _,(cross _ _ z (by omega)).mpr (by omega),z⟩
          · obtain ⟨v,e⟩:=mem_filter.mp h
            have z:c y=c x+1+1:=((mem_band ..).mp v).1
            exact mem_filter.mpr ⟨mem_univ _,e.symm,by rw[z,twiceC]⟩
      have djD:Disjoint (D (c x+1)) (B.filter (G.Adj x)):=by
        apply Finset.disjoint_left.mpr;intro y u v;simp[D,B,L,band]at u v;omega
      have djA:Disjoint (A (c x+1+1)) (C.filter (G.Adj x)):=by
        apply Finset.disjoint_left.mpr;intro y u v;simp[A,C,L,band]at u v;omega
      have s:=deg x;rw[ou,card_union_of_disjoint djD,eqd]at s
      have v:=reg x;rw[neigh G c x,deg,ind,card_union_of_disjoint djA,eqa]at v
      change (B.filter (G.Adj x)).card=q ∧ (C.filter (G.Adj x)).card=p
      dsimp[q,p];omega
    by_cases empty:(L 0).card=0
    · refine ⟨0,fun i=>(eql i).trans empty,?_⟩
      intro x h
      have b:x∈L (c x):=(mem_band ..).mpr ⟨rfl,h⟩
      have g:=card_pos.mpr ⟨x,b⟩;rw[eql,empty]at g;omega
    have hEq: (L 0).card*q=(L 0).card*p:=by
      have v:=biCount G (L 0) (L 1) q p (by
        intro x hx;obtain ⟨w,z⟩:(c x=0 ∧ d x=j):=(mem_band ..).mp hx
        simpa only[w,show (0:(Fin 3))+1=1 by decide] using (within x z).1) (by
        intro x hx;obtain ⟨w,z⟩:(c x=1 ∧ d x=j):=(mem_band ..).mp hx
        simpa only[w,show (1:(Fin 3))+1+1=0 by decide] using (within x z).2)
      rwa[eql 1]at v
    have qp:q=p:=by exact Nat.eq_of_mul_eq_mul_left (by omega) hEq
    obtain ⟨x,hx⟩:=card_pos.mp (Nat.pos_of_ne_zero empty)
    have j0:d x=j:=((mem_band ..).mp hx).2
    obtain ⟨o,ins⟩:=within x j0
    have nj:(D 0).card≤j:=by
      have all: D (c x+1)⊆out G c x:=by
        intro y h;obtain ⟨cl,lt⟩:=(mem_band ..).mp h
        exact mem_filter.mpr ⟨mem_univ _,(cross _ _ cl (by omega)).mpr (by omega),cl⟩
      have v:=card_le_card all;rw[eqd,deg,j0]at v;exact v
    have jm:j+(A 0).card ≤ m:=by
      have all:A (c x+1+1)⊆inc G c x:=by
        intro y h;obtain ⟨cl,lt⟩:=(mem_band ..).mp h;have r:c x=c y+1:=by rw[cl,twiceC]
        exact mem_filter.mpr ⟨mem_univ _,(cross _ _ r (by omega)).mpr (by omega),r⟩
      have v:=card_le_card all;rw[eqa]at v;have g:=reg x;rw[neigh G c x,deg,j0]at g;omega
    refine ⟨q,fun i=>?_ ,fun x hx=>⟨(within x hx).1,(within x hx).2.trans qp.symm⟩⟩
    rw[eql];dsimp[q,p]at qp ⊢;omega
  have rowAvoid (G:SimpleGraph V)(x:V)(Q S:Finset V)(h:ℕ)(sub:S⊆Q)
      (Qn:Q.card=2*h)(Sn:S.card=h)(n:(Q.filter (G.Adj x)).card=h)(no:∀y∈S,¬G.Adj x y):
      Q.filter (G.Adj x)=Q\S:=by
    apply eq_of_subset_of_card_le
    · intro y u;rcases mem_filter.mp u with ⟨v,e⟩;exact mem_sdiff.mpr ⟨v,fun p=>(no y p) e⟩
    · rw[card_sdiff_of_subset sub,Qn,Sn,n];omega
  have rowExact (G:SimpleGraph V)(x:V)(Q S:Finset V)(h:ℕ)(sub:Q.filter (G.Adj x)⊆S)
     (Sn:S.card=h)(n:(Q.filter (G.Adj x)).card=h):Q.filter (G.Adj x)=S:=
    eq_of_subset_of_card_le sub (by rw[Sn,n])
  have hexBlock (G:SimpleGraph V)(tri:G.CliqueFree 3)(A B C:Finset V)(h:ℕ)
      (nA:A.card=2*h)(nB:B.card=2*h)(nC:C.card=2*h)
      (AB:∀x∈A,(B.filter (G.Adj x)).card=h)(AC:∀x∈A,(C.filter (G.Adj x)).card=h)
      (BA:∀x∈B,(A.filter (G.Adj x)).card=h)(BC:∀x∈B,(C.filter (G.Adj x)).card=h)
      (CB:∀x∈C,(B.filter (G.Adj x)).card=h) :
      ∃X Y Z:Finset V, X⊆A ∧ Y⊆B ∧ Z⊆C ∧ X.card=h ∧ Y.card=h ∧ Z.card=h ∧
        (∀x∈A,∀y∈B,G.Adj x y→(x∈X↔y∉Y)) ∧ (∀x∈A,∀z∈C,G.Adj x z→(x∈X↔z∉Z)) ∧
        (∀y∈B,∀z∈C,G.Adj y z→(y∈Y↔z∉Z)):=by
    classical
    by_cases zero:h=0
    · have a:A=∅:=card_eq_zero.mp (by omega)
      have b:B=∅:=card_eq_zero.mp (by omega)
      have c:C=∅:=card_eq_zero.mp (by omega)
      exact ⟨∅,∅,∅,by simp,by simp,by simp,by simp[zero],by simp[zero],by simp[zero],by simp[a],by simp[a],by simp[b]⟩
    have pos:0<h:=by omega
    obtain ⟨x0,hx0⟩:=card_pos.mp (show 0<A.card by omega)
    let BE:=B.filter (G.Adj x0);let CE:=C.filter (G.Adj x0)
    have bs:BE⊆B:=filter_subset _ _;have cs:CE⊆C:=filter_subset _ _
    have be:BE.card=h:=AB x0 hx0;have ce:CE.card=h:=AC x0 hx0
    have forbid {x y z:V}(u:G.Adj x y)(v:G.Adj x z)(q:G.Adj y z):False:=
      G.isIndepSet_neighborSet_of_triangleFree tri x u v q.ne q
    have sep (b:V)(hb:b∈BE)(c:V)(hc:c∈CE):¬G.Adj b c:=fun e=>forbid (mem_filter.mp hb).2 (mem_filter.mp hc).2 e
    have bRow (b:V)(hb:b∈BE):C.filter (G.Adj b)=C\CE:=rowAvoid G b C CE h cs nC ce (BC b (bs hb)) (sep b hb)
    have cRow (c:V)(hc:c∈CE):B.filter (G.Adj c)=B\BE:=rowAvoid G c B BE h bs nB be (CB c (cs hc)) (fun b hb e=>sep b hb c hc e.symm)
    obtain ⟨b0,hb0⟩:=card_pos.mp (show 0<BE.card by omega)
    obtain ⟨c0,hc0⟩:=card_pos.mp (show 0<CE.card by omega)
    have ycard:(B\BE).card=h:=by rw[card_sdiff_of_subset bs,nB,be];omega
    have zcard:(C\CE).card=h:=by rw[card_sdiff_of_subset cs,nC,ce];omega
    obtain ⟨b1,hb1⟩:=card_pos.mp (show 0<(B\BE).card by omega)
    have direct (x:V)(hx:x∈A)(b:V)(hb:b∈BE)(ad:G.Adj x b):B.filter (G.Adj x)=BE ∧ C.filter (G.Adj x)=CE:=by
      have d:C.filter (G.Adj x)=CE:=by
        apply rowExact G x C CE h _ ce (AC x hx)
        intro z hz;by_contra nz
        have zc:=mem_sdiff.mpr ⟨(mem_filter.mp hz).1,nz⟩
        rw[←bRow b hb]at zc
        exact forbid ad (mem_filter.mp hz).2 (mem_filter.mp zc).2
      have e:G.Adj x c0:=(mem_filter.mp (d ▸ hc0)).2
      refine ⟨?_,d⟩
      apply rowExact G x B BE h _ be (AB x hx)
      intro y hy;by_contra ny
      have yc:=mem_sdiff.mpr ⟨(mem_filter.mp hy).1,ny⟩
      rw[←cRow c0 hc0]at yc
      exact forbid e (mem_filter.mp hy).2 (mem_filter.mp yc).2
    let X:=A.filter (G.Adj b0)
    have ab (x:V)(hx:x∈A): x∈X ↔ G.Adj x b0:=by
      change x∈A.filter (G.Adj b0)↔_;simp[hx,G.adj_comm]
    have away (x:V)(hx:x∈A)(nx:x∉X):
        B.filter (G.Adj x)=B\BE ∧ C.filter (G.Adj x)=C\CE:=by
      have d:B.filter (G.Adj x)=B\BE:=by
        apply rowAvoid G x B BE h bs nB be (AB x hx)
        intro y hy e;have b0in:b0∈B.filter (G.Adj x):=by rw[(direct x hx y hy e).1];exact hb0
        exact nx ((ab x hx).mpr (mem_filter.mp b0in).2)
      have xb1:G.Adj x b1:=(mem_filter.mp (d ▸ hb1)).2
      refine ⟨d,?_⟩
      apply rowAvoid G x C CE h cs nC ce (AC x hx)
      intro z hz e
      have bz:b1∈B.filter (G.Adj z):=by rw[cRow z hz];exact hb1
      exact forbid e xb1 (mem_filter.mp bz).2
    refine ⟨X,B\BE,C\CE,filter_subset _ _,sdiff_subset,sdiff_subset,BA b0 (bs hb0),ycard,zcard,?_,?_,?_⟩
    · intro x hx y hy e;have u:=mem_filter.mpr ⟨hy,e⟩;by_cases a:x∈X
      · rw[(direct x hx b0 hb0 ((ab x hx).mp a)).1]at u;simp[a,u]
      · rw[(away x hx a).1]at u;simp[a,u]
    · intro x hx z hz e;have u:=mem_filter.mpr ⟨hz,e⟩;by_cases a:x∈X
      · rw[(direct x hx b0 hb0 ((ab x hx).mp a)).2]at u;simp[a,u]
      · rw[(away x hx a).2]at u;simp[a,u]
    · intro y hy z hz e;by_cases yes:y∈BE
      · have h:z∈C\CE:=by rw[←bRow y yes];exact mem_filter.mpr ⟨hz,e⟩
        simp[yes,h]
      · have yz:y∈B\BE:=mem_sdiff.mpr ⟨hy,yes⟩
        have rows:C.filter (G.Adj y)=CE:=by
          apply Eq.symm;apply eq_of_subset_of_card_le
          · intro w hw;have v:y∈B.filter (G.Adj w):=by rw[cRow w hw];exact yz
            exact mem_filter.mpr ⟨cs hw,(mem_filter.mp v).2.symm⟩
          · rw[BC y hy,ce]
        have z0:z∈CE:=by rw[←rows];exact mem_filter.mpr ⟨hz,e⟩
        simp[yes,hy,z0]
  have levelHalves (G:SimpleGraph V)(c:G.Coloring (Fin 3))(tri:G.CliqueFree 3)
      (d:V→ℕ)(j h:ℕ)(sizes:∀i,(band c (fun y=>d y=j) i).card=2*h)
      (near:∀x,d x=j → ((band c (fun y=>d y=j) (c x+1)).filter (G.Adj x)).card=h ∧
                      ((band c (fun y=>d y=j) (c x+1+1)).filter (G.Adj x)).card=h):
      ∃A:(Fin 3)→Finset V,(∀i,A i⊆band c (fun y=>d y=j) i) ∧ (∀i,(A i).card=h) ∧
        ∀x y,d x=j→d y=j→G.Adj x y→(x∈A (c x)↔y∉A (c y)):=by
    let L:=band c (fun y=>d y=j)
    have fwd (i:(Fin 3))(x:V)(inX:x∈L i):((L (i+1)).filter (G.Adj x)).card=h:=by
      obtain ⟨cl,lv⟩:= (mem_band ..).mp inX;simpa only [cl] using (near x lv).1
    have bwd (i:(Fin 3))(x:V)(inX:x∈L i):((L (i+1+1)).filter (G.Adj x)).card=h:=by
      obtain ⟨cl,lv⟩:= (mem_band ..).mp inX;simpa only [cl] using (near x lv).2
    obtain ⟨X,Y,Z,xs,ys,zs,nx,ny,nz,ab,ac,bc⟩:=hexBlock G tri (L 0) (L 1) (L 2) h (sizes _) (sizes _) (sizes _)
      (fwd 0) (bwd 0) (bwd 1) (fwd 1) (bwd 2)
    let A:(Fin 3)→Finset V:=![X,Y,Z]
    refine ⟨A,(by intro i;fin_cases i <;> first | exact xs | exact ys | exact zs),
      (by intro i;fin_cases i <;> first | exact nx | exact ny | exact nz),?_⟩
    have pairs (i k:(Fin 3))(ne:i≠k)(x:V)(u:x∈L i)(y:V)(v:y∈L k)(e:G.Adj x y): x∈A i↔y∉A k:=by
      fin_cases i <;> fin_cases k <;> first
        | exact False.elim (ne rfl)
        | exact ab x u y v e
        | exact ac x u y v e
        | exact bc x u y v e
        | exact (by have q:=ab y v x u e.symm; change _∈Y↔_∉X; tauto)
        | exact (by have q:=ac y v x u e.symm; change _∈Z↔_∉X; tauto)
        | exact (by have q:=bc y v x u e.symm; change _∈Z↔_∉Y; tauto)
    intro x y dx dy ed
    exact pairs _ _ (c.valid ed) x ((mem_band ..).mpr ⟨rfl,dx⟩) y ((mem_band ..).mpr ⟨rfl,dy⟩) ed
  let site (i:(Fin 3))(b:Bool):Fin 6:=⟨2*i.val+if b then 0 else 1,by split <;> omega⟩
  let colSite (a:Fin 6):(Fin 3):=⟨a.val/2,by omega⟩
  let evenSite (a:Fin 6):Bool:=a.val%2==0
  have site_iff (i:(Fin 3))(b:Bool)(a:Fin 6):site i b=a ↔ i=colSite a ∧ b=evenSite a:=by decide +revert
  have site_inner (i j:(Fin 3))(b e:Bool): inHex (site i b) (site j e)=true ↔ i≠j ∧ b≠e:=by decide +revert
  have site_outer (i j:(Fin 3))(b e:Bool): outHex (site i b) (site j e)=true ↔ j=i+1:=by decide +revert
  obtain ⟨m,card,cols⟩:=colours c t tr
  let d:V→ℕ:=fun x=>(out G c x).card
  obtain ⟨eq,reg,_,cross⟩:=orient G c tri t ed tr m cols (by intro x;have q:=md x;omega)
  have bound (x:V):d x ≤ m:=by have q:=reg x;rw[neigh G c x]at q;change (out G c x).card ≤ m;omega
  choose h sizes inner using levelRegular G c t tr d (by intro;rfl) eq m cols reg cross
  choose A sub ns flip using fun j=>levelHalves G c tri d j (h j) (sizes j) (inner j)
  let F:=fun x:V=>m-d x
  let B:=fun x:V=>site (c x) (decide (x∈A (d x) (c x)))
  let l:=List.ofFn (fun (i:Fin (m+1))=>h (m-i.val))
  have len:l.length=m+1:=List.length_ofFn
  have lenAt (i:Fin l.length):l[i]=h (m-i.val):=by
    change (List.ofFn (fun (t:Fin (m+1))=>h (m-t.val)))[i.val]'i.isLt=h (m-i.val)
    rw[List.getElem_ofFn]
  have arrow (x y:V)(ed:G.Adj x y)(gt:d y<d x):c y=c x+1:=by
    rcases bcases (c.valid ed) with e|e
    · exact e
    · have h:d x<d y:=(cross y x e (by change d x≠d y;omega)).mp ed.symm;omega
  refine ⟨l,F,B,(by intro x;rw[len];dsimp[F];omega),?_,?_,m,reg⟩
  · intro i a
    let j:=m-i.val;let k:=colSite a
    have ij:i.val ≤ m:=by have v:=lt_of_lt_of_eq i.isLt len;omega
    have pos (x:V):F x=i.val↔d x=j:=by dsimp[F,j];have v:=bound x;omega
    have enc (x:V):B x=a↔c x=k ∧ decide (x∈A (d x) (c x))=evenSite a:=site_iff .. 
    by_cases b:evenSite a=true
    · have same:((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a)=A j k:=by
        ext x;simp only[mem_filter,mem_univ,true_and,pos,enc,b,decide_eq_true_eq]
        constructor
        · rintro ⟨dx,cx,z⟩;simpa only[dx,cx] using z
        · intro z;obtain ⟨cx,dx⟩:= (mem_band ..).mp (sub j k z)
          exact ⟨dx,cx,by simpa only[dx,cx] using z⟩
      rw[same,ns,lenAt]
    · have b':evenSite a=false:=Bool.eq_false_iff.mpr b
      have same:((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a)=band c (fun y=>d y=j) k\A j k:=by
        ext x;simp only[mem_filter,mem_univ,true_and,pos,enc,b',decide_eq_false_iff_not,mem_sdiff,mem_band]
        constructor
        · rintro ⟨dx,cx,z⟩;exact ⟨⟨cx,dx⟩,by simpa only[dx,cx] using z⟩
        · rintro ⟨⟨cx,dx⟩,z⟩;exact ⟨dx,cx,by simpa only[dx,cx] using z⟩
      rw[same,card_sdiff_of_subset (sub j k),sizes,ns,lenAt];change 2*h j-h j=h j;omega
  · intro x y g
    by_cases eqF:F x=F y
    · rw[if_pos eqF];apply (site_inner ..).mpr;refine ⟨c.valid g,?_⟩
      have dx:d x=d y:=by have u:=bound x;have v:=bound y;dsimp[F]at eqF;omega
      have fl:=flip (d y) x y dx rfl g
      rw[dx]
      by_cases z:x∈A (d y) (c x)
      · have z' := fl.mp z; rw[decide_eq_true z,decide_eq_false z'];decide
      · have z': y∈A (d y) (c y):=by by_contra v;exact z (fl.mpr v)
        rw[decide_eq_false z,decide_eq_true z'];decide
    · rw[if_neg eqF];by_cases lt:F x<F y
      · rw[if_pos lt];apply (site_outer ..).mpr;apply arrow _ _ g;dsimp[F]at lt;omega
      · rw[if_neg lt];apply (site_outer ..).mpr;apply arrow _ _ g.symm;dsimp[F]at lt eqF;omega

theorem natural {V:Type} [Fintype V] (G:SimpleGraph V)(c:G.Coloring (Fin 3))(tri:G.CliqueFree 3)(t:Equiv.Perm V)
    (ed:∀x,G.Adj x (t x))(tr:∀x,c (t x)=c x+1)(md:∀x,Fintype.card V≤3*(G.neighborSet x).ncard):
    ∃S:Finset V,2*S.card=Fintype.card V ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤((5-Real.sqrt 13)/72)*(Fintype.card V:ℝ)^2:=by
  obtain ⟨l,F,B,v,n,m,_⟩:=coverFit G c tri t ed tr md
  exact graph G l F v B n m
theorem naturalEdit {V:Type} [Fintype V] (G H:SimpleGraph V)(c:H.Coloring (Fin 3))(tri:H.CliqueFree 3)(t:Equiv.Perm V)
    (ed:∀x,H.Adj x (t x))(tr:∀x,c (t x)=c x+1)(md:∀x,Fintype.card V≤3*(H.neighborSet x).ncard)
    (b:800*(G.edgeSet\H.edgeSet).ncard≤Fintype.card V^2):
    ∃S:Set V,2*S.ncard=Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
  obtain ⟨l,F,B,v,n,m,k,rg⟩:=coverFit H c tri t ed tr md
  exact edit G H l F v B n m k rg b

def H1 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V), let n:=Fintype.card V
  G.CliqueFree 3 → 4∣n → G.Colorable 3 →
  (¬∃φ:V→Fin 5,∀u v,G.Adj u v→φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃φ:V→Fin 8,∀u v,G.Adj u v→φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  (∃v,3*(G.neighborSet v).ncard≤n) → 2*n^2<25*G.edgeSet.ncard →
  (∀I:Finset V,G.IsIndepSet (I:Set V)→n≤4*I.card→n^2<25*I.card*(n-2*I.card)) →
  (∀I:Finset V,I.Nonempty→G.IsIndepSet (I:Set V)→23*I.card+2*n<25*({x:V|∃y∈I,G.Adj y x}:Set V).ncard) →
  (∃τ:Equiv.Perm V,(∀v,τ (τ v)=v) ∧ ∀v,G.Adj v (τ v)) →
  (∀D:Finset V,24*D.card≤n→∃σ:Equiv.Perm {v:V//v∉D},∀v,G.Adj v.val (σ v).val) →
  (∃x y:V,x≠y ∧ n≤2*(G.neighborSet x∪G.neighborSet y).ncard) →
  ¬((∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) ∨ (∃(H:SimpleGraph V)(c:H.Coloring (Fin 3))(t:Equiv.Perm V),H.CliqueFree 3 ∧
    (∀x,H.Adj x (t x)) ∧ (∀x,c (t x)=c x+1) ∧ (∀x,n≤3*(H.neighborSet x).ncard) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2)) →
  (∃v,3*(G.neighborSet v).ncard<n) → ∃S:Set V,2*S.ncard+1≥n ∧ 50*(G.induce S).edgeSet.ncard≤n^2

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V), let n:=Fintype.card V
  G.CliqueFree 3 → 4∣n → G.Colorable 3 →
  (¬∃φ:V→Fin 5,∀u v,G.Adj u v→φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃φ:V→Fin 8,∀u v,G.Adj u v→φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  (∃v,3*(G.neighborSet v).ncard≤n) → 2*n^2<25*G.edgeSet.ncard →
  (∀I:Finset V,G.IsIndepSet (I:Set V)→n≤4*I.card→n^2<25*I.card*(n-2*I.card)) →
  (∀I:Finset V,I.Nonempty→G.IsIndepSet (I:Set V)→23*I.card+2*n<25*({x:V|∃y∈I,G.Adj y x}:Set V).ncard) →
  (∃τ:Equiv.Perm V,(∀v,τ (τ v)=v) ∧ ∀v,G.Adj v (τ v)) →
  (∀D:Finset V,24*D.card≤n→∃σ:Equiv.Perm {v:V//v∉D},∀v,G.Adj v.val (σ v).val) →
  (∃x y:V,x≠y ∧ n≤2*(G.neighborSet x∪G.neighborSet y).ncard) →
  ¬((∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) ∨ (∃(H:SimpleGraph V)(c:H.Coloring (Fin 3))(t:Equiv.Perm V),H.CliqueFree 3 ∧
    (∀x,H.Adj x (t x)) ∧ (∀x,c (t x)=c x+1) ∧ (∀x,n≤3*(H.neighborSet x).ncard) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2)) →
  (∀v,n≤3*(G.neighborSet v).ncard) → ∃S:Set V,2*S.ncard+1≥n ∧ 50*(G.induce S).edgeSet.ncard≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H1 :=by
  intro deep boundary V _ G tri even col pent oct low de fi ex ma perm pair
  let n:=Fintype.card V
  by_cases near:(∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) ∨ (∃(H:SimpleGraph V)(c:H.Coloring (Fin 3))(t:Equiv.Perm V),H.CliqueFree 3 ∧
    (∀x,H.Adj x (t x)) ∧ (∀x,c (t x)=c x+1) ∧ (∀x,n≤3*(H.neighborSet x).ncard) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2)
  · rcases near with model|intrinsic
    · obtain ⟨H,l,F,B,hf,fb,ar,bu⟩:=model
      obtain ⟨S,hs,cost⟩:=edit G H l F hf B fb (fun x y h=>(ar x y).mp h) (2*l.sum) (modelDegree H l F hf B fb ar) bu
      exact ⟨S,by omega,cost⟩
    · obtain ⟨H,c,t,tf,ed,tr,md,bu⟩:=intrinsic
      obtain ⟨S,hs,cost⟩:=naturalEdit G H c tf t ed tr md bu
      exact ⟨S,by omega,cost⟩
  · by_cases d:∃v,3*(G.neighborSet v).ncard<n
    · exact deep V G tri even col pent oct low de fi ex ma perm pair near d
    · exact boundary V G tri even col pent oct low de fi ex ma perm pair near (fun v=>le_of_not_gt fun h=>d ⟨v,h⟩)
end
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1
