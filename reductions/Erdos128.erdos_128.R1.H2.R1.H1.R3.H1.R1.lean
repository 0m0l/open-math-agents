import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3
import Mathlib
/-
# A quantitative odd-girth reduction for sparse halves
Any n-vertex graph without a triangle or pentagon has an exact floor-half
spanning at most n²/(44+20√5) edges. No minimum degree, regularity,
even-order, or four-cycle condition is assumed. The proof combines
independent one- and two-walk endpoint sets, an induced-subgraph induction
with complementary rational policies, a golden-ratio inequality, and
zero-loss rounding. Arbitrary deletions followed by ≤19n²/2200 edge
additions therefore preserve the original n²/50 sparse-half conclusion.

The parent treated a local two-walk condition and a single protected
maximum-degree vertex. Our first residual is the narrow annulus from
19n²/2200 up to 12n²/1225 extra edges from a triangle/pentagon-free model;
the second is the exterior. The outer cutoff is natural: a model proved
at the sharper n²/98 threshold would already settle the entire annulus.
We do not claim the n²/98 bound for all odd-girth-seven graphs or the
unrestricted Erdős prize conjecture.

Credit: @damred. Merged parent #344721 by @damred. The induced-edge
identity is from @ashnewmanjones; the general rounding theorem adapts
@bigdegenenergy #260573. Related: @faddat's near-regular two-walk analysis,
https://gist.github.com/faddat/af11f2866fae4eb3865dc9ea72710f64 .
Bedenknecht–Mota–Reiher–Schacht, https://arxiv.org/abs/1609.05712 ,
Theorem 1.4 and Corollary 1.5, prove the sharper bound for generalized
Andrásfai-homomorphic models, including minimum degree >n/5. No priority claim.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1
namespace OddSeven
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse
theorem golden {a b d:ℝ}(ha:0≤a)(hb:0≤b)(hd:0≤d):
    ((11+5*Real.sqrt 5)/2)*a*b*d≤(a+b)*(b+d)*(a+b+d):=by
  let w:=Real.sqrt (a*d)
  have ww:0≤w:=Real.sqrt_nonneg _
  have s:w^2=a*d:=Real.sq_sqrt (mul_nonneg ha hd)
  have av:2*w≤a+d:=by
    by_contra! h
    have q:=mul_pos (sub_pos.mpr h) (show 0<2*w+(a+d) by linarith)
    nlinarith only[q,s,sq_nonneg (a-d)]
  have l:(w+b)^2≤(a+b)*(b+d):=by nlinarith only[s,mul_le_mul_of_nonneg_right av hb]
  have z:=mul_le_mul l (show 2*w+b≤a+b+d by linarith)
    (show 0≤2*w+b by positivity) (show 0≤(a+b)*(b+d) by positivity)
  let h:ℝ:=(Real.sqrt 5-1)/2
  have sq5:(Real.sqrt 5)^2=5:=Real.sq_sqrt (by norm_num)
  have hh:h^2+h-1=0:=by dsimp[h];nlinarith only[sq5]
  have hp:0≤h:=by
    dsimp[h]
    have z:1≤Real.sqrt 5:=by exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have fac:(w+b)^2*(2*w+b)-(8+5*h)*w^2*b=(b-h*w)^2*(b+(4+2*h)*w):=by
    linear_combination (3*b*w^2-2*h*w^3-2*w^3)*hh
  have nonneg:0≤(b-h*w)^2*(b+(4+2*h)*w):=by positivity
  have gem:(11+5*Real.sqrt 5)/2=8+5*h:=by dsimp[h];ring
  rw[gem];rw[s]at fac
  nlinarith only[fac,nonneg,z]
theorem golden_endgame {n a δ t:ℝ}(ha:0≤a)(hδ:0≤δ)(ht:0≤t)(hn:n=2*(a+δ)+2*t):
    (44+20*Real.sqrt 5)*a*δ*t≤(n^2-4*t^2)*(2*t+δ):=by
  have z:=golden ha hδ (show 0≤2*t by positivity)
  rw[hn];nlinarith only[z]
theorem policies {e f r q a c k:ℚ}(hk:0≤k)(hs:0≤1-2*k)(ef:e≤f)(deg:q+2*r≤a*c):
  2*k*(e+(1-2*k)*(r-e-f)+(1-2*k)^2*f)+
    (1-2*k)*(k*q+2*k^2*(e+f))≤4*k^2*e+(1-2*k)*k*a*c:=by
  have z:=mul_le_mul_of_nonneg_right deg (mul_nonneg hs hk)
  have h:=mul_le_mul_of_nonneg_right ef (mul_nonneg hs (sq_nonneg k))
  nlinarith only[z,h]
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
theorem oddGraphFacts {V:Type}[Fintype V](G H:SimpleGraph V)(tri:H.CliqueFree 3)
    (no5:(∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v)) :
  (∃ S:Finset V,S.card=Fintype.card V/2 ∧ ((H.induce (S:Set V)).edgeSet.ncard:ℝ)≤(44+20*Real.sqrt 5)⁻¹*(Fintype.card V:ℝ)^2) ∧
  (2200*(G.edgeSet\H.edgeSet).ncard≤19*(Fintype.card V)^2 →
     ∃ S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):=by
  classical
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0
  have sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
      (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
    simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  have monoR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(hf:∀x,0≤ f x)(hg:∀x,g x≤ h x):
    energy G f g≤ energy G f h:=by
    unfold energy;apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
    split_ifs;exact mul_le_mul_of_nonneg_left (hg y) (hf x);rfl
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  have internal {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
      energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
    rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  have maxbound {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (hd:∀x∈C,G.degree x≤ A.card) (hBC:Disjoint B C):
      energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ):=by
    have eq:(fun (_:V)=>(1:ℚ))=mark (univ:Finset V):=by funext x;simp[mark]
    have z:=monoR G (mark C) (fun x=>mark B x+1*mark C x) (fun _=>1)
      (fun x=>by simp[mark];split_ifs <;> norm_num) (fun x=>by
        by_cases xb:x∈B
        · have xc:x∉C:=fun h=>Finset.disjoint_left.mp hBC xb h;simp[mark,xb,xc]
        · simp[mark,xb];split_ifs <;> norm_num)
    rw[linR,one_mul,eq,count G C univ]at z
    have bd:(∑x∈C,#((univ:Finset V).filter (G.Adj x)))≤ C.card*A.card:=by
      calc _ ≤ ∑_x∈C,A.card:=by
            apply sum_le_sum;intro x hx;rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree];exact hd x hx
           _ = _ :=by simp
    rw[symmetric G (mark B)];exact z.trans (by exact_mod_cast (mul_comm C.card A.card ▸ bd))
  let rootedPentagon {V:Type} (G:SimpleGraph V)(a:V):Prop:=
    ∃b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  have genuine {V:Type} (G:SimpleGraph V)(tri:G.CliqueFree 3){a b c d e:V}
      (ab:G.Adj a b)(bc:G.Adj b c)(cd:G.Adj c d)(de:G.Adj d e)(ea:G.Adj e a):rootedPentagon G a:=by
    classical
    have tr {u v w:V} (uv:G.Adj u v)(uw:G.Adj u w)(vw:G.Adj v w):False:=
      tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
    have ac:a≠c:=by rintro rfl;exact tr cd ea.symm de
    have ad:a≠d:=by rintro rfl;exact tr ab cd.symm bc
    have bd:b≠d:=by rintro rfl;exact tr ab ea.symm de
    have be:b≠e:=by rintro rfl;exact tr bc de.symm cd
    have ce:c≠e:=by rintro rfl;exact tr ab ea.symm bc
    refine ⟨b,c,d,e,?_,ab,bc,cd,de,ea⟩
    simp [ab.ne,bc.ne,cd.ne,de.ne,ea.symm.ne,ac,ad,bd,be,ce]
  let two {V:Type} (G:SimpleGraph V)(v:V):Set V:={y|∃x,G.Adj v x ∧ G.Adj x y}

  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0
  have sum_extend {V:Type} [Fintype V] [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ): (∑x:V,extend C f x)=∑x:↥C,f x:=by
    calc _ = ∑x:V,if x∈C then extend C f x else 0:=by
            apply sum_congr rfl;intro x _;by_cases hx:x∈C <;> simp[extend,hx]
         _ = ∑x∈C,extend C f x:=sum_guard C _
         _ = ∑x:↥C,f x:=by rw[←sum_coe_sort C (extend C f)];simp[extend]
  have energy_extend {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f g:(↥C)→ℚ):
      energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g:=by
    have inner (x:↥C):
      (∑y:V,if G.Adj x.val y then f x*extend C g y else 0)=
      ∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0:=by
      let h:(↥C)→ℚ:=fun y=>if (G.induce (C:Set V)).Adj x y then f x*g y else 0
      rw[←sum_extend C h]
      apply sum_congr rfl;intro y _
      by_cases yc:y∈C <;> by_cases adj:G.Adj x.val y <;> simp[extend,h,yc,adj]
    unfold energy
    let row:(↥C)→ℚ:=fun x=>∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0
    change _ = ∑x:↥C, row x
    rw[←sum_extend C row]
    apply sum_congr rfl;intro x _
    by_cases xc:x∈C
    · rw[show extend C f x=f ⟨x,xc⟩ by simp[extend,xc],show extend C row x=row ⟨x,xc⟩ by simp[extend,xc]]
      exact inner ⟨x,xc⟩
    · simp[extend,xc]
  have all_budget {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ℚ)(a:ℚ)(nf:∀v,0≤ f v)(deg:∀v,(G.degree v:ℚ)≤ a):
      energy G f (fun _=>1)≤ a*∑x:V,f x:=by
    have row (x:V):(∑y:V,if G.Adj x y then f x*(1:ℚ) else 0)=f x*(G.degree x:ℚ):=by
      simp only[mul_one];rw[←sum_filter,sum_const,nsmul_eq_mul,←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree,mul_comm]
    unfold energy;rw[mul_sum]
    apply sum_le_sum;intro x _;rw[row,mul_comm (f x)];exact mul_le_mul_of_nonneg_right (deg x) (nf x)
  have away {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(f:V→ℚ)
      (support:∀x,x∉C→ f x=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y):energy G (mark A) f=0:=by
    unfold energy;apply sum_eq_zero;intro x _;apply sum_eq_zero;intro y _
    by_cases a:x∈A
    · by_cases c:y∈C
      · simp[ac x a y c]
      · simp[support y c]
    · simp[mark,a]
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring

  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  have add_shore {V:Type} [DecidableEq V] (S C:Finset V)(disj:Disjoint S C)(f:V→ℚ)
      (floor:∀x,0≤ f x)(cap:∀x,f x≤ mark C x):
      ∀x,0≤ mark S x+f x ∧ mark S x+f x≤1:=by
    intro x;have flo:=floor x;have top:=cap x
    by_cases xs:x∈S
    · have xc:x∉C:=fun h=>Finset.disjoint_left.mp disj xs h
      simp[mark,xc] at top;have hx:f x=0:=le_antisymm top flo;simp[mark,xs,hx]
    · by_cases xc:x∈C <;> simp[mark,xc] at top <;> simp[mark,xs,flo] <;> linarith
  have nzmark {V:Type} [DecidableEq V] (S:Finset V)(x:V):0≤ mark S x:=by by_cases h:x∈S <;> simp[mark,h]
  have shore_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(disj:Disjoint A C)(f:V→ℚ)
      (lo:∀x,0≤ f x)(hi:∀x,f x≤ mark C x)(n:ℚ)(mass:(A.card:ℚ)+(∑x:V,f x)=n/2):
      halfPlan G n (energy G (mark A) (mark A)/2+energy G (mark A) f+energy G f f/2):=by
    refine ⟨fun x=>mark A x+f x,add_shore A C disj f lo hi,?_,?_⟩
    · rwa[sum_add_distrib,sum_mark]
    · have q:=quadratic G (mark A) f 1
      simp only[one_mul,one_pow,mul_one]at q;linarith
  have least_plan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj]{n l₁ l₂ l₃ u k:ℚ}
      (p₁:halfPlan G n l₁)(p₂:halfPlan G n l₂)(p₃:halfPlan G n l₃)
      (k₀:0≤ k)(k₁:0≤1-k)(bd:k*l₁+(1-k)*((l₂+l₃)/2)≤ u):halfPlan G n u:=by
    by_cases h:l₁≤ u
    · exact mono_plan p₁ h
    by_cases h₂:l₂≤ u
    · exact mono_plan p₂ h₂
    by_cases h₃:l₃≤ u
    · exact mono_plan p₃ h₃
    have t:min l₁ ((l₂+l₃)/2)>u:=lt_min (by linarith) (by linarith)
    have x:=mul_le_mul_of_nonneg_left (min_le_left l₁ ((l₂+l₃)/2)) k₀
    have y:=mul_le_mul_of_nonneg_left (min_le_right l₁ ((l₂+l₃)/2)) k₁
    exfalso;linarith only[t,x,y,bd]
  have both_plans {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (dA:Disjoint A C)(dB:Disjoint B C)(Ia:energy G (mark A) (mark A)=0)
      (Ib:energy G (mark B) (mark B)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
      (z w:V→ℚ)(nz:∀x,0≤ z x)(nw:∀x,0≤ w x)(tot:∀x,z x+w x=mark C x)
      (mz:(∑x:V,z x)=(C.card:ℚ)/2)(mw:(∑x:V,w x)=(C.card:ℚ)/2)
      (n k:ℚ)(k0:0≤ k)(s0:0≤1-2*k)
      (ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2)
      (mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2)
      (degree:energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ))
      (cheap:energy G z z≤ energy G w w):
    halfPlan G n (4*k^2*(energy G z z/2)+(1-2*k)*k*(A.card:ℚ)*(C.card:ℚ)):=by
    let s:=1-2*k
    let v:V→ℚ:=fun x=>z x+s*w x
    have s1:s≤1:=by dsimp[s];linarith
    have v0 (x:V):0≤ v x:=add_nonneg (nz x) (mul_nonneg s0 (nw x))
    have v1 (x:V):v x≤ mark C x:=by dsimp[v];nlinarith only[tot x,mul_le_mul_of_nonneg_right s1 (nw x)]
    have av:=away G A C v (by
      intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
    have pm:=shore_plan G A C dA v v0 v1 n (by
      dsimp[v];rw[sum_add_distrib,←mul_sum,mz,mw];dsimp[s];linarith)
    rw[Ia,av]at pm
    have make (y y':V→ℚ)(fy:∀x,0≤ y x)(fy':∀x,0≤ y' x)(si:∀x,y x+y' x=mark C x)
        (mass:(∑x:V,y x)=(C.card:ℚ)/2):
        halfPlan G n (2*k*energy G (mark B) y+(2*k)^2*(energy G y y)/2):=by
      let j:V→ℚ:=fun x=>2*k*y x
      have hu:=shore_plan G B C dB j (fun x=>mul_nonneg (by linarith : 0≤2*k) (fy x)) (fun x=>by
        have mul:=mul_le_mul_of_nonneg_right (show 2*k≤1 by linarith) (fy x)
        dsimp[j];linarith only[si x,fy' x,mul]) n (by
          dsimp[j];rw[←mul_sum,mass];linarith)
      dsimp[j]at hu
      have sq:energy G j j=(2*k)^2*energy G y y:=by
        dsimp[j];rw[scaleR,symmetric G (fun x=>2*k*y x) y,scaleR];ring
      change halfPlan G n (energy G (mark B) (mark B)/2+energy G (mark B) (fun x=>2*k*y x)+energy G j j/2) at hu
      rw[Ib,sq,scaleR]at hu
      apply mono_plan hu; ring_nf; rfl
    have pz:=make z w nz nw tot mz
    have pw:=make w z nw nz (fun x=>by rw[add_comm];exact tot x) mw
    have total:(fun x=>z x+1*w x)=mark C:=by funext x;simpa only[one_mul] using tot x
    have q:=linR G (mark B) z w 1
    have r:=quadratic G z w 1
    rw[total]at q r
    have vg:=quadratic G z w s
    change energy G v v=_ at vg
    apply least_plan G pm pz pw (k:=2*k) (by linarith) s0
    have h:=policies (e:=energy G z z/2) (f:=energy G w w/2)
      (r:=energy G (mark C) (mark C)/2) (q:=energy G (mark B) (mark C))
      (a:=A.card) (c:=C.card) k0 s0 (by linarith) (by linarith)
    rw[vg];dsimp[s]
    simp only [one_mul,one_pow,mul_one] at q r
    rw[q,r]at h
    ring_nf at h ⊢;exact h

  have small_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(d:Disjoint A C)
      (Ia:energy G (mark A) (mark A)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
      (z:V→ℚ)(nz:∀x,0≤ z x)(cap:∀x,z x≤ mark C x)(mass:(∑x:V,z x)=(C.card:ℚ)/2)
      (n k:ℚ)(k0:0≤ k)(k1:k≤1)(ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2):
      halfPlan G n (k^2*(energy G z z/2)):=by
    let v:V→ℚ:=fun x=>k*z x
    have v0 (x:V):0≤ v x:=mul_nonneg k0 (nz x)
    have v1 (x:V):v x≤ mark C x:=(show k*z x≤ z x by simpa only[one_mul] using mul_le_mul_of_nonneg_right k1 (nz x)).trans (cap x)
    have av:=away G A C v (by
      intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
    have pp:=shore_plan G A C d v v0 v1 n (by dsimp[v];rw[←mul_sum,mass];linarith)
    have vv:energy G v v=k^2*energy G z z:=by
      dsimp[v];rw[scaleR,symmetric G (fun x=>k*z x) z,scaleR];ring
    rw[Ia,av,vv]at pp;apply mono_plan pp;ring_nf;rfl
  have large_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V)
      (Is:energy G (mark S) (mark S)=0)(n:ℚ)(npos:0<n)(big:n/2≤ S.card):halfPlan G n 0:=by
    let k:ℚ:=(n/2)/(S.card:ℚ)
    have sc:0<(S.card:ℚ):=by linarith
    have k0:0≤ k:=div_nonneg (by linarith) sc.le
    have k1:k≤1:=(div_le_one sc).2 big
    refine ⟨fun x=>k*mark S x,fun x=>by by_cases hx:x∈S <;> simp[mark,hx,k0,k1],?_,?_⟩
    · rw[←mul_sum,sum_mark];exact div_mul_cancel₀ _ sc.ne'
    · rw[scaleR,symmetric G (fun x=>k*mark S x) (mark S),scaleR,Is];ring_nf;rfl
  have complementary {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f:(↥C)→ℚ)
      (box:∀x,0≤ f x ∧ f x≤1)(mass:(∑x:↥C,f x)=(C.card:ℚ)/2):
      ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
         (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
         energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f:=by
    let z:=extend C f
    let w:=extend C (fun x=>1-f x)
    have nz(x:V):0≤ z x:=by dsimp[z,extend];split <;> rename_i h;exact (box _).1;rfl
    have nw(x:V):0≤ w x:=by dsimp[w,extend];split <;> rename_i h;linarith [(box ⟨x,h⟩).2];rfl
    have total(x:V): z x+w x=mark C x:=by by_cases h:x∈C <;> simp[z,w,extend,mark,h]
    have mz:(∑x:V,z x)=(C.card:ℚ)/2:=by dsimp[z];rwa[sum_extend]
    have mw:(∑x:V,w x)=(C.card:ℚ)/2:=by
      dsimp[w];rw[sum_extend C (fun y=>1-f y),sum_sub_distrib,mass];simp;ring
    have eg:energy G z z=energy (G.induce (C:Set V)) f f:=energy_extend G C f f
    by_cases ch:energy G z z≤ energy G w w
    · exact ⟨z,w,nz,nw,total,mz,mw,ch,eg.le⟩
    · have c₂:energy G w w≤ energy G z z:=by linarith
      exact ⟨w,z,nw,nz,fun x=>by rw[add_comm];exact total x,mw,mz,c₂,c₂.trans eg.le⟩

  let realHalf {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](γ:ℝ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=(Fintype.card V:ℚ)/2 ∧
     ((energy G p p/2:ℚ):ℝ)≤γ*(Fintype.card V:ℝ)^2
  have upgrade {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{γ:ℝ}{L:ℚ}
      (h:halfPlan G (Fintype.card V) L)(b:(L:ℝ)≤γ*(Fintype.card V:ℝ)^2):realHalf G γ:=by
    obtain ⟨p,hb,hm,he⟩:=h;exact ⟨p,hb,hm,(by exact_mod_cast he:((energy G p p/2:ℚ):ℝ)≤(L:ℝ)).trans b⟩
  have glue {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)(γ:ℝ)(hγ:0≤γ)
   (sc:∀n a δ t:ℝ,0≤ a→0≤δ→0≤ t→ n=2*(a+δ)+2*t→ a*δ*t≤γ*(n^2-4*t^2)*(2*t+δ))
   (dA:Disjoint A C)(dB:Disjoint B C)(Ia:energy G (mark A) (mark A)=0)(Ib:energy G (mark B) (mark B)=0)
   (ac:∀x∈A,∀y∈C,¬G.Adj x y)(sz:A.card+B.card+C.card=Fintype.card V)
   (dg:∀x∈C,G.degree x≤ A.card)(nn:0<Fintype.card V)(rec:realHalf (G.induce (C:Set V)) γ):
   realHalf G γ:=by
    let n:ℚ:=Fintype.card V
    have n0:0<n:=by dsimp[n];exact_mod_cast nn
    have posG:0≤γ*(Fintype.card V:ℝ)^2:=by positivity
    by_cases ba:n/2≤ A.card
    · exact upgrade (large_plan G A Ia n n0 ba) (by simpa using posG)
    by_cases bb:n/2≤ B.card
    · exact upgrade (large_plan G B Ib n n0 bb) (by simpa using posG)
    obtain ⟨f,box,mf,cf⟩:=rec
    have cv:Fintype.card ((C:Set V))=C.card:=by exact Fintype.card_coe C
    rw[cv]at mf cf
    obtain ⟨z,w,nz,nw,total,mz,mw,cheap,cmp⟩:=complementary G C f box mf
    let e:=energy G z z/2
    have eb:(e:ℝ)≤γ*(C.card:ℝ)^2:=by
      apply le_trans _ cf;exact_mod_cast (show e≤ energy (G.induce (C:Set V)) f f/2 by exact div_le_div_of_nonneg_right cmp (by norm_num))
    let u:=n/2-(A.card:ℚ)
    let t:=n/2-(B.card:ℚ)
    have hu:0<u:=sub_pos.mpr (lt_of_not_ge ba)
    have ht:0<t:=sub_pos.mpr (lt_of_not_ge bb)
    have eq:(A.card:ℚ)+B.card+C.card=n:=by dsimp[n];exact_mod_cast sz
    have cs:(C.card:ℚ)=u+t:=by dsimp[u,t];linarith
    have cp:(0:ℚ)<C.card:=by linarith
    by_cases a:u≤ t
    · let k:=2*u/(C.card:ℚ)
      have k0:0≤ k:=div_nonneg (by positivity) cp.le
      have k1:k≤1:=(div_le_one cp).2 (by linarith)
      have kc:k*(C.card:ℚ)=2*u:=div_mul_cancel₀ _ cp.ne'
      have p:=small_plan G A C dA Ia ac z nz (fun x=>by linarith only[total x,nw x]) mz n k k0 k1
        (by dsimp[u]at kc;linarith)
      apply upgrade p
      change ((k^2*e:ℚ):ℝ)≤_
      push_cast
      have kcR:(k:ℝ)*(C.card:ℝ)=2*(u:ℝ):=by exact_mod_cast kc
      have nu:2*u≤ n:=by
        have ha:(0:ℚ)≤ A.card:=by positivity
        dsimp[u];linarith
      have nuR:2*(u:ℝ)≤(Fintype.card V:ℝ):=by dsimp[n]at nu;exact_mod_cast nu
      have uR:(0:ℝ)≤(u:ℝ):=by exact_mod_cast hu.le
      calc _ ≤ (k:ℝ)^2*(γ*(C.card:ℝ)^2):=mul_le_mul_of_nonneg_left eb (sq_nonneg _)
           _ = γ*(2*(u:ℝ))^2:=by rw[←kcR];ring
           _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) nuR 2) hγ
    · let δ:=u-t
      let k:=t/(C.card:ℚ)
      have kp:k*(C.card:ℚ)=t:=div_mul_cancel₀ _ cp.ne'
      have k0:0≤ k:=div_nonneg ht.le cp.le
      have s0:0≤1-2*k:=by
        have bd:2*t≤ C.card:=by linarith
        have kk:t/(C.card:ℚ)≤1/2:=(div_le_iff₀ cp).2 (by linarith)
        dsimp[k];linarith
      have ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2:=by dsimp[u,t]at cs kp;nlinarith only[cs,kp]
      have mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2:=by dsimp[t]at kp;linarith
      have p:=both_plans G A B C dA dB Ia Ib ac z w nz nw total mz mw n k k0 s0 ma mb (maxbound G A B C dg dB) cheap
      apply upgrade p
      change ((4*k^2*e+(1-2*k)*k*(A.card:ℚ)*(C.card:ℚ):ℚ):ℝ)≤_
      push_cast
      have kcR:(k:ℝ)*(C.card:ℝ)=(t:ℝ):=by exact_mod_cast kp
      have skR:(1-2*(k:ℝ))*(C.card:ℝ)=(δ:ℝ):=by
        exact_mod_cast (show (1-2*k)*(C.card:ℚ)=δ by dsimp[δ];nlinarith only[kp,cs])
      have coR:(C.card:ℝ)=2*(t:ℝ)+(δ:ℝ):=by exact_mod_cast (show (C.card:ℚ)=2*t+δ by dsimp[δ];linarith)
      have nR:(Fintype.card V:ℝ)=2*((A.card:ℝ)+(δ:ℝ))+2*(t:ℝ):=by
        exact_mod_cast (show n=2*((A.card:ℚ)+δ)+2*t by dsimp[δ,u];ring)
      have de:(0:ℝ)≤(δ:ℝ):=by exact_mod_cast (show (0:ℚ)≤δ by dsimp[δ];linarith)
      have tt:(0:ℝ)≤(t:ℝ):=by exact_mod_cast ht.le
      have bound:=sc _ _ _ _ (by positivity:0≤(A.card:ℝ)) de tt nR
      rw[←coR]at bound
      have cz:(0:ℝ)<C.card:=by exact_mod_cast cp
      have m:(1-2*(k:ℝ))*(k:ℝ)*(A.card:ℝ)*(C.card:ℝ)≤γ*((Fintype.card V:ℝ)^2-4*(t:ℝ)^2):=by
        apply (le_of_mul_le_mul_right _ cz)
        calc _ = (A.card:ℝ)*((1-2*(k:ℝ))*(C.card:ℝ))*((k:ℝ)*(C.card:ℝ)):=by ring
             _ = _:=by rw[skR,kcR]
             _ ≤ _:=bound
      calc _ ≤ 4*(k:ℝ)^2*(γ*(C.card:ℝ)^2)+(1-2*(k:ℝ))*(k:ℝ)*(A.card:ℝ)*(C.card:ℝ):=by
               exact add_le_add_left (mul_le_mul_of_nonneg_left eb (by positivity)) _
           _ = 4*γ*(t:ℝ)^2+(1-2*(k:ℝ))*(k:ℝ)*(A.card:ℝ)*(C.card:ℝ):=by rw[←kcR];ring
           _ ≤ _:=by linarith only[m]

  let noShort  {V:Type}(G:SimpleGraph V):Prop:=
   (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
   (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a)
  let γ :ℝ:=(44+20*Real.sqrt 5)⁻¹
  have gamma_pos :0<γ:=by dsimp[γ];positivity
  have gamma_scalar  (n a δ t:ℝ)(a0:0≤ a)(d0:0≤δ)(t0:0≤ t)(hn:n=2*(a+δ)+2*t):
      a*δ*t≤γ*(n^2-4*t^2)*(2*t+δ):=by
    let D:ℝ:=44+20*Real.sqrt 5
    have p:0<D:=by dsimp[D];positivity
    have z:=golden_endgame a0 d0 t0 hn
    change D*a*δ*t≤_ at z
    have h:a*δ*t≤((n^2-4*t^2)*(2*t+δ))/D:=(le_div_iff₀ p).2 (by linarith only[z])
    simpa only[div_eq_mul_inv,γ,D,mul_assoc,mul_comm,mul_left_comm] using h
  have fractionAll  (N:ℕ) : ∀ (V:Type) [Fintype V] [DecidableEq V]
      (G:SimpleGraph V)[DecidableRel G.Adj],Fintype.card V=N→ noShort G→ realHalf G γ:=by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro V _ _ G _ n short
      classical
      by_cases edge:∃x y,G.Adj x y
      swap
      · have zero (x y:V):¬G.Adj x y:=fun h=>edge ⟨x,y,h⟩
        refine ⟨fun _=>1/2,fun _=>by norm_num,?_,?_⟩
        · simp;ring
        · simp[energy,zero];exact mul_nonneg gamma_pos.le (sq_nonneg _)
      obtain ⟨x,y,xy⟩:=edge
      obtain ⟨v,_,hd⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>G.degree u) ⟨x,mem_univ x⟩
      have maxd(w:V):G.degree w≤ G.degree v:=hd w (mem_univ w)
      let A:=G.neighborFinset v
      let B:Finset V:=(two G v).toFinset
      let C:Finset V:=(A∪B)ᶜ
      have Ba:A.card=G.degree v:=G.card_neighborFinset_eq_degree _
      have Ia:∀x∈A,∀y∈A,¬G.Adj x y:=fun x hx y hy => short.1 v x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)
      have Ib:∀x∈B,∀y∈B,¬G.Adj x y:=by
        intro i hi j hj ij
        obtain ⟨a,va,ai⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hi
        obtain ⟨b,vb,bj⟩:j∈two G v:=by simpa only[B,Set.mem_toFinset] using hj
        exact short.2 v a i j b va ai ij bj.symm vb.symm
      have Dab:Disjoint A B:=by
        apply Finset.disjoint_left.mpr
        intro i hi hB
        obtain ⟨j,vj,ji⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hB
        exact short.1 v j i vj ((G.mem_neighborFinset v i).mp hi) ji
      have Dac:Disjoint A C:=by
        apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_left _ hi)
      have Dbc:Disjoint B C:=by
        apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_right _ hi)
      have size:A.card+B.card+C.card=Fintype.card V:=by
        rw[←card_union_of_disjoint Dab];exact Finset.card_add_card_compl _
      have ac:∀i∈A,∀j∈C,¬G.Adj i j:=by
        intro i hi j hj e
        have mem:j∈two G v:=⟨i,(G.mem_neighborFinset v i).mp hi,e⟩
        exact (Finset.disjoint_left.mp Dbc (by simpa only[B,Set.mem_toFinset] using mem)) hj
      have xp:0<(G.neighborFinset x).card:=Finset.card_pos.mpr ⟨y,(G.mem_neighborFinset x y).mpr xy⟩
      rw[G.card_neighborFinset_eq_degree]at xp
      have ap:0<A.card:=by rw[Ba];exact lt_of_lt_of_le xp (maxd x)
      have cv:Fintype.card ((C:Set V))=C.card:=Fintype.card_coe C
      have smaller:Fintype.card ((C:Set V))<N:=by omega
      have child:noShort (G.induce (C:Set V)):=⟨fun a b c=>short.1 a.val b.val c.val,fun a b c d e=>short.2 a.val b.val c.val d.val e.val⟩
      exact glue G A B C γ gamma_pos.le gamma_scalar Dac Dbc (no_edges G A A Ia) (no_edges G B B Ib) ac size
        (fun i _=>Ba.symm ▸ maxd i) (by omega) (ih _ smaller _ (G.induce (C:Set V)) rfl child)
  have finite  {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀v,¬rootedPentagon G v):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤γ*(Fintype.card V:ℝ)^2:=by
    classical
    have sh:noShort G:=⟨fun v x y vx vy xy=>tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩),
      fun a b c d e ab bc cd de ea=>no5 a (genuine G tri ab bc cd de ea)⟩
    obtain ⟨p,box,mass,cost⟩:=fractionAll _ V G rfl sh
    have pos:0≤ energy G p p:=by
      unfold energy;apply sum_nonneg;intro x _;apply sum_nonneg;intro y _;split_ifs
      · exact mul_nonneg (box x).1 (box y).1
      · rfl
    obtain ⟨S,hs,bd⟩:=round_to G p (energy G p p/2) (by linarith) box mass.ge (show energy G p p≤2*(energy G p p/2) by linarith)
    refine ⟨S,hs,?_⟩
    exact (by exact_mod_cast bd :((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤((energy G p p/2:ℚ):ℝ)).trans cost

  have gamma88 :γ≤1/88:=by
    unfold γ
    have sq:(Real.sqrt 5)^2=5:=Real.sq_sqrt (by norm_num)
    have rt:=Real.sqrt_nonneg 5
    have ge:44≤20*Real.sqrt 5:=by
      by_contra! h
      have r:=mul_pos (sub_pos.mpr h) (show 0<44+20*Real.sqrt 5 by positivity)
      nlinarith only[sq,r]
    rw[inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have finite88  {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀v,¬rootedPentagon G v):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 88*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
    obtain ⟨S,hs,bd⟩:=finite G tri no5
    have h:=bd.trans (mul_le_mul_of_nonneg_right gamma88 (sq_nonneg _))
    exact ⟨S,hs,by exact_mod_cast (show (88:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2 by linarith only[h])⟩
  have finite_edit  {V:Type}[Fintype V](G H:SimpleGraph V)(tri:H.CliqueFree 3)(no5:∀v,¬rootedPentagon H v)
      (small:((G.edgeSet\H.edgeSet).ncard:ℝ)≤(1/50-γ)*(Fintype.card V:ℝ)^2):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
    classical
    obtain ⟨S,hs,bd⟩:=finite H tri no5
    have add:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.induced_diff G H S
    have count:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.both_le (G\H) S
    rw[SimpleGraph.edgeSet_sdiff]at count
    have nat:(G.induce (S:Set V)).edgeSet.ncard≤(H.induce (S:Set V)).edgeSet.ncard+(G.edgeSet\H.edgeSet).ncard:=by omega
    have total:((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(H.induce (S:Set V)).edgeSet.ncard+(G.edgeSet\H.edgeSet).ncard:=by exact_mod_cast nat
    exact ⟨S,hs,by exact_mod_cast (show (50:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2 by linarith only[total,bd,small])⟩
  have edit88  {V:Type}[Fintype V](G H:SimpleGraph V)(tri:H.CliqueFree 3)(no5:∀v,¬rootedPentagon H v)
      (small:2200*(G.edgeSet\H.edgeSet).ncard≤19*(Fintype.card V)^2):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
    have s:(2200:ℝ)*(G.edgeSet\H.edgeSet).ncard≤19*(Fintype.card V:ℝ)^2:=by exact_mod_cast small
    have e:=mul_le_mul_of_nonneg_right gamma88 (sq_nonneg (Fintype.card V:ℝ))
    exact finite_edit G H tri no5 (by linarith only[s,e])
  exact ⟨finite H tri no5, edit88 G H tri no5⟩
end OddSeven

open Finset SimpleGraph
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 2200*(G.edgeSet\H.edgeSet).ncard≤19*(Fintype.card V)^2)) →
    (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.H1 :=by
  intro annulus exterior V _ G tri lo hi localCost pentFar density
  classical
  by_contra absent
  have finish (x:∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):False:=by
    obtain ⟨S,hS,eS⟩:=x
    apply absent;exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,hS];omega,eS⟩
  have far:¬(∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 2200*(G.edgeSet\H.edgeSet).ncard≤19*(Fintype.card V)^2):=by
    rintro ⟨H,ht,h5,dist⟩
    exact finish ((OddSeven.oddGraphFacts G H ht h5).2 dist)
  by_cases mid:(∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)
  · exact absent (annulus V G tri lo hi localCost pentFar density far mid)
  · exact absent (exterior V G tri lo hi localCost pentFar density mid)
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1
