import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1

/-!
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
stacks, and the structural characterization for oriented three-colour cycle
covers is separate, not assumed in Lean. Not a proof of unrestricted #128.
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
  ¬(∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) →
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
  ¬(∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) →
  (∀v,n≤3*(G.neighborSet v).ncard) → ∃S:Set V,2*S.ncard+1≥n ∧ 50*(G.induce S).edgeSet.ncard≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H1 :=by
  intro deep boundary V _ G tri even col pent oct low de fi ex ma perm pair
  let n:=Fintype.card V
  by_cases near:(∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2)
  · obtain ⟨H,l,F,B,hf,fb,ar,bu⟩:=near
    obtain ⟨S,hs,cost⟩:=edit G H l F hf B fb (fun x y h=>(ar x y).mp h) (2*l.sum) (modelDegree H l F hf B fb ar) bu
    exact ⟨S,by omega,cost⟩
  · by_cases d:∃v,3*(G.neighborSet v).ncard<n
    · exact deep V G tri even col pent oct low de fi ex ma perm pair near d
    · exact boundary V G tri even col pent oct low de fi ex ma perm pair near (fun v=>le_of_not_gt fun h=>d ⟨v,h⟩)
end
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1
