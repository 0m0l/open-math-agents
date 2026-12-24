import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1
import Mathlib
/-
# Sharp one-third boundary and its one-sided edit neighbourhood

A triangle-free properly three-colourable graph of minimum degree at least
n/3 and independence number at most n/3 has an integral floor-half with at
most n²/54 edges. For sharpness one may take two ordered layers of six-cycle
blow-ups, with respectively two and one vertices per cell (order 18 and
minimum six over all its nine-sets). The universal upper bound, not a finite
search or this illustrative example, is what the reduction uses.

The proof orders each colour by forward degree, identifies the complete
cross-level pairs, balances the half-regular ties, and selects vertices
from two colours. The level sizes are even, giving an exact bisection.
Regularity gives identical model-edge counts in the two sides. Choosing the
side with fewer extra actual edges loses at most half the edit budget. Consequently arbitrary missing model edges and at most
2n²/675 additional edges are harmless, even if the actual graph has no such
colouring, degree or independence bound. Any remaining low-minimum-degree
non-three-colourable counterexample is farther from every such model; the residuals
distinguish whether its independence number exceeds n/3. Neither is asserted here.

Credit: @iskamag's merged R2.H3.R1 parent (#10355), its ancestor R2 and its finite induced-edge double count.
The previously merged proof at Erdos128.erdos_128.R2.H3.R1.H1.R1.H1, and
the related discussion at github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9055,
prove the n²/50 bound at the one-third threshold in a wider class. This
submission by @damred gives the sharper equality-boundary estimate and edit
transfer, not the first one-third theorem or a solution of unrestricted #128.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2

/- Local-coordinate form of the triangle-free boundary selection proof. No auxiliary declarations other than lemmas. -/
namespace HexStrong
open Finset
noncomputable section
open scoped Classical

theorem ordered_pairs {X:Type} (F:Finset X)(f:X→ℕ) :
 (∑b∈F, (2*(F.filter (fun z=>f b < f z)).card + (F.filter (fun z=>f z=f b)).card))=F.card^2 :=by
  let gt:=fun b=>(F.filter (fun z=>f b<f z)).card
  let lt:=fun b=>(F.filter (fun z=>f z<f b)).card
  let eq0:=fun b=>(F.filter (fun z=>f z=f b)).card
  have measure (S:Finset X)(g:X→Prop) [DecidablePred g] :
      (S.filter g).card=∑x∈S,if g x then (1:ℕ) else 0 :=by rw[←sum_filter];simp
  have swap : (∑b∈F,gt b)=(∑b∈F,lt b) :=by simp only [gt,lt];simp_rw[measure];exact sum_comm
  have tot (b:X) : gt b+lt b+eq0 b=F.card :=by
    simp only [gt,lt,eq0];simp_rw[measure];rw[←sum_add_distrib,←sum_add_distrib]
    calc _ = ∑_z∈F,(1:ℕ) :=by
                apply sum_congr rfl;intro z _
                rcases lt_trichotomy (f b) (f z) with h|h|h
                · simp[h,h.ne']; omega
                · simp[h]
                · simp[h,h.ne]; omega
         _ = _ :=by simp
  change (∑b∈F,(2*gt b+eq0 b))=_
  have h : (∑b∈F,(gt b+lt b+eq0 b))=F.card^2 :=by simp [tot,pow_two]
  simp only [sum_add_distrib]at h ⊢
  rw[←mul_sum];omega
theorem small_arith (m r h t l e:ℕ)(hr:2*r ≤ m)(hl:l≤r)(ht:h+t=r)
    (hc:2*e=h^2+t*(2*h+l)) : 6*e ≤ m^2 :=by
  subst r
  have a:=Nat.pow_le_pow_left hr 2
  have b:=Nat.pow_le_pow_left hl 2
  zify at hr hl hc a b ⊢
  nlinarith [sq_nonneg ((l:ℤ)-2*t)]

set_option maxHeartbeats 6000000 in
theorem ordered_half {X:Type} [Fintype X] (edgeR:Fin 3→X→X→Prop)
    (ht: ∀i x y z, edgeR i x y → edgeR (i+1) y z → ¬edgeR (i+1+1) z x)
    (hr: ∀i x, ((univ:Finset X).filter (edgeR i x)).card + ((univ:Finset X).filter (fun z=>edgeR (i+1+1) z x)).card=Fintype.card X)
    (hp: ∀i (A B:Finset X), (∀x∈A,∀y∈B,¬edgeR i x y) → A.card+B.card ≤ Fintype.card X)
    (hp3: ∀i (A B C:Finset X), (∀x∈A,∀y∈B,¬edgeR i x y) → (∀x∈B,∀y∈C,¬edgeR (i+1) x y) →
            (∀x∈C,∀y∈A,¬edgeR (i+1+1) x y) → A.card+B.card+C.card ≤ Fintype.card X)
    (i0:Fin 3) : ∃A B:Finset X, 3*Fintype.card X=2*(A.card+B.card) ∧
               6*(∑y∈B,(A.filter (fun x=>edgeR i0 x y)).card)≤(Fintype.card X)^2 :=by
  classical
  let s (i:(Fin 3)) := i+1
  let p (i:(Fin 3)) := s (s i)
  have sss (i:(Fin 3)) : s (s (s i)) = i := by decide +revert
  have sp (i:(Fin 3)) : s (p i)=i := sss i
  have ps (i:(Fin 3)) : p (s i)=i := sss i
  have pp (i:(Fin 3)) : p (p i)=s i :=by simp [sss,p]
  let Rel:=Fin 3 → X → X → Prop
  let out (e:Rel)(i:(Fin 3))(x:X) : Finset X := univ.filter (e i x)
  let inc (e:Rel)(i:(Fin 3))(x:X) : Finset X := univ.filter (fun z=>e (p i) z x)
  let d (e:Rel)(i:(Fin 3))(x:X) := (out e i x).card
  let none (e:Rel)(i:(Fin 3))(A B:Finset X):Prop := ∀x∈A,∀y∈B,¬e i x y
  have noTriangle (i:Fin 3)(x y z:X):edgeR i x y → edgeR (s i) y z → ¬edgeR (p i) z x:=ht i x y z
  have balanced (i:Fin 3)(x:X):d edgeR i x + (inc edgeR i x).card=Fintype.card X:=hr i x
  have paircap (i:Fin 3)(A B:Finset X):none edgeR i A B → A.card+B.card≤Fintype.card X:=hp i A B
  have triplecap (i:Fin 3)(A B C:Finset X):none edgeR i A B → none edgeR (s i) B C →
      none edgeR (p i) C A → A.card+B.card+C.card≤Fintype.card X:=hp3 i A B C
  have in_out (i:(Fin 3))(x y:X) : y∈out edgeR i x ↔ edgeR i x y := by simp [out]
  have in_inc (i:(Fin 3))(x y:X) : y∈inc edgeR i x ↔ edgeR (p i) y x := by simp [inc]
  let lo (i:(Fin 3))(k:ℕ) : Finset X := univ.filter (fun x=>d edgeR i x<k)
  let lev (i:(Fin 3))(k:ℕ) : Finset X := univ.filter (fun x=>d edgeR i x=k)
  let hi (i:(Fin 3))(k:ℕ) : Finset X := univ.filter (fun x=>k<d edgeR i x)
  have in_lo (i:(Fin 3))(k:ℕ)(x:X) : x∈lo i k ↔ d edgeR i x<k :=by simp [lo]
  have in_hi (i:(Fin 3))(k:ℕ)(x:X) : x∈hi i k ↔ k<d edgeR i x :=by simp [hi]
  have in_lev (i:(Fin 3))(k:ℕ)(x:X) : x∈lev i k ↔ d edgeR i x=k :=by simp [lev]
  have disj_edge (i:(Fin 3))(x y:X)(h:edgeR i x y) :
      Disjoint (out edgeR (s i) y) (inc edgeR i x) :=by
    refine disjoint_left.mpr ?_; intro z hz h'z
    exact noTriangle i x y z h ((in_out _ _ _).1 hz) ((in_inc _ _ _).1 h'z)
  have mono (i:(Fin 3))(x y:X)(h:edgeR i x y) : d edgeR (s i) y≤d edgeR i x :=by
    have hh := card_union_of_disjoint (disj_edge i x y h)
    have ub := card_le_univ (out edgeR (s i) y ∪ inc edgeR i x)
    have r := balanced i x
    change _ ≤ Fintype.card X at ub
    change (out edgeR (s i) y).card ≤ (out edgeR i x).card
    change (out edgeR i x).card + _ = Fintype.card X at r
    omega
  have lo_mono (i:(Fin 3))(k:ℕ) : (lo i k).card ≤ (lo (s i) k).card :=by
    let T := univ \ lo (s i) k
    have ha : none edgeR i (lo i k) T :=by
      intro x hx y hy he
      have low := (in_lo _ _ _).1 hx
      have nh := (mem_sdiff.1 hy).2
      exact nh ((in_lo _ _ _).2 (lt_of_le_of_lt (mono _ _ _ he) low))
    have b := paircap i _ _ ha
    have tt : T.card + (lo (s i) k).card = Fintype.card X := by
      exact card_sdiff_add_card_eq_card (subset_univ _)
    omega
  have lo_eq (i:(Fin 3))(k:ℕ) : (lo (s i) k).card=(lo i k).card :=by
    have a:=lo_mono i k;have b:=lo_mono (s i) k
    have c:=lo_mono (s (s i)) k;rw[sss]at c;omega
  have lo_step (i:(Fin 3))(k:ℕ) :
      (lo i (k+1)).card=(lo i k).card+(lev i k).card :=by
    have u:lo i (k+1) = lo i k ∪ lev i k :=by ext x;simp [in_lo,in_lev];omega
    rw[u,card_union_of_disjoint]; refine disjoint_left.mpr ?_
    intro x a b; have h:=(in_lo _ _ _).1 a;have h':=(in_lev _ _ _).1 b;omega
  have lev_eq (i:(Fin 3))(k:ℕ) : (lev (s i) k).card=(lev i k).card :=by
    have a:=lo_step i k; have b:=lo_step (s i) k
    rw[lo_eq i (k+1),lo_eq i k]at b;omega
  have trichotomy_card (i:(Fin 3))(k:ℕ) :
     (lo i k).card+(lev i k).card+(hi i k).card=Fintype.card X :=by
    rw[←lo_step]
    have u:lo i (k+1) ∪ hi i k=univ :=by ext x;simp [in_lo,in_hi];omega
    have dd:Disjoint (lo i (k+1)) (hi i k) :=by
      refine disjoint_left.mpr ?_;intro x a b;have h:=(in_lo _ _ _).1 a;have h':=(in_hi _ _ _).1 b;omega
    rw[←card_union_of_disjoint dd,u]; rfl
  have hi_eq (i:(Fin 3))(k:ℕ) : (hi (s i) k).card=(hi i k).card :=by
    have a:=trichotomy_card i k; have b:=trichotomy_card (s i) k
    rw[lo_eq i k,lev_eq i k]at b;omega
  have edge_partition (i:(Fin 3))(x y:X)(h:edgeR i x y)(hd:d edgeR i x=d edgeR (s i) y)(z:X) :
      edgeR (s i) y z ∨ edgeR (p i) z x :=by
    have hu : out edgeR (s i) y ∪ inc edgeR i x = univ :=by
      apply eq_univ_of_card
      rw[card_union_of_disjoint (disj_edge i x y h)]
      have r := balanced i x
      change d edgeR (s i) y + _ = _; rwa[←hd]
    have zmem : z ∈ out edgeR (s i) y ∪ inc edgeR i x :=by rw[hu];simp
    simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using zmem
  have cyclic_equal (a:(Fin 3)→ℕ)(h:∀j,a (s j)=a j)(i j:(Fin 3)) : a i=a j :=by
    have h1:a 1=a 0:=h 0; have h2:a 2=a 1:=h 1
    fin_cases i <;> fin_cases j <;> simp_all
  have lo_all (i j:(Fin 3))(k:ℕ) : (lo i k).card=(lo j k).card :=
    cyclic_equal (fun j=>(lo j k).card) (fun t=>lo_eq t k) i j
  have lev_all (i j:(Fin 3))(k:ℕ) : (lev i k).card=(lev j k).card :=
    cyclic_equal (fun j=>(lev j k).card) (fun t=>lev_eq t k) i j
  have hi_all (i j:(Fin 3))(k:ℕ) : (hi i k).card=(hi j k).card :=
    cyclic_equal (fun j=>(hi j k).card) (fun t=>hi_eq t k) i j
  have peer (i j:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) : ∃y:X,d edgeR j y=k :=by
    have ba:(lev i k).Nonempty:=⟨x,by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using hx⟩
    have aa:=card_pos.mpr ba
    rw[lev_all i j k] at aa
    obtain ⟨y,hy⟩:=card_pos.mp aa
    exact ⟨y,(in_lev _ _ _).1 hy⟩
  have out_sub (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) : out edgeR i x⊆lo (s i) (k+1) :=by
    intro y hy;apply (in_lo _ _ _).2
    have h:=mono i x y ((in_out _ _ _).1 hy);omega
  have strict_upper (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
      k<(lo i (k+1)).card :=by
    by_contra! h
    have full : ∀j y,d edgeR j y=k → out edgeR j y = lo (s j) (k+1) :=by
      intro j y hy
      refine eq_of_subset_of_card_le (out_sub j y hy) ?_
      change _ ≤ d edgeR j y
      rw [hy,lo_all (s j) i]; exact h
    obtain ⟨y,hy⟩:=peer i (s i) x hx;obtain ⟨z,hz⟩:=peer i (p i) x hx
    have allpairs (j:(Fin 3))(a b:X)(ha:d edgeR j a=k)(hb:d edgeR (s j) b=k) : edgeR j a b :=by
      apply (in_out _ _ _).1;rw[full _ _ ha];simp [in_lo,hb]
    have hxy:=allpairs i x y hx hy
    have hyz:=allpairs (s i) y z hy hz
    have hzx:=allpairs (p i) z x hz (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using hx)
    exact noTriangle i x y z hxy hyz hzx
  have internal_predecessor (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
      ∃z:X,d edgeR (p i) z=k ∧ edgeR (p i) z x :=by
    by_contra! h
    have sub : inc edgeR i x ⊆ hi (p i) k :=by
      intro z hz; apply (in_hi _ _ _).2
      have e:=(in_inc _ _ _).1 hz
      have a:=mono (p i) z x e;rw[sp,hx]at a
      have b : d edgeR (p i) z ≠ k := fun heq => h z heq e
      omega
    have a:=card_le_card sub;rw[hi_all (p i) i]at a
    have b:=strict_upper i x hx
    have c:=trichotomy_card i k;rw[←lo_step]at c
    have dd:=balanced i x;rw[hx]at dd;omega
  have forward (i:(Fin 3))(x y:X)(h:d edgeR (s i) y<d edgeR i x) : edgeR i x y :=by
    obtain ⟨z,hz,he⟩:=internal_predecessor i x rfl
    have hd : d edgeR (p i) z=d edgeR (s (p i)) x :=by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using hz
    have ee:=edge_partition (p i) z x he hd y;rw[sp,pp]at ee
    obtain hxy|hyz:=ee
    · exact hxy
    · have a:=mono (s i) y z hyz
      change d edgeR (p i) z ≤ _ at a;omega
  let rowTie (i:(Fin 3))(k:ℕ)(x:X) : Finset X := (lev (s i) k).filter (edgeR i x)
  let colTie (i:(Fin 3))(k:ℕ)(x:X) : Finset X := (lev (p i) k).filter (fun z=>edgeR (p i) z x)
  have out_break (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
      (lo i k).card+(rowTie i k x).card=k :=by
    have eq:out edgeR i x = lo (s i) k ∪ rowTie i k x :=by
      ext y;simp only[in_out,mem_union,in_lo,rowTie,mem_filter,in_lev]
      constructor
      · intro he;have m:=mono i x y he;by_cases b:d edgeR (s i) y<k
        · exact Or.inl b
        · exact Or.inr ⟨by omega,he⟩
      · rintro(h|⟨_,h⟩)
        · exact forward i x y (by omega)
        · exact h
    have dis:Disjoint (lo (s i) k) (rowTie i k x) :=by
      refine disjoint_left.mpr ?_;intro y hy hz
      have h:=(in_lo _ _ _).1 hy;have hb:=(in_lev _ _ _).1 (mem_filter.1 hz).1;omega
    rw[←lo_eq i k,←card_union_of_disjoint dis,←eq,←hx]
  have in_break (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
      (hi i k).card+(colTie i k x).card+k=Fintype.card X :=by
    have eq:inc edgeR i x = hi (p i) k ∪ colTie i k x :=by
      ext z;simp only[in_inc,mem_union,in_hi,colTie,mem_filter,in_lev]
      constructor
      · intro he;have m:=mono (p i) z x he;rw[sp,hx]at m
        by_cases b:k<d edgeR (p i) z
        · exact Or.inl b
        · exact Or.inr ⟨by omega,he⟩
      · rintro(h|⟨_,h⟩)
        · exact forward (p i) z x (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev,hx] using h)
        · exact h
    have dis:Disjoint (hi (p i) k) (colTie i k x) :=by
      refine disjoint_left.mpr ?_;intro y hy hz
      have h:=(in_hi _ _ _).1 hy;have hb:=(in_lev _ _ _).1 (mem_filter.1 hz).1;omega
    rw[←hi_all (p i) i,←card_union_of_disjoint dis,←eq,←hx,add_comm]
    exact balanced i x
  have swap (i:(Fin 3))(A B:Finset X) :
     (∑x∈A,(B.filter (edgeR i x)).card)=(∑y∈B,(A.filter (fun x=>edgeR i x y)).card) :=by
    have measure (S:Finset X)(f:X→Prop) :
        (S.filter f).card=∑x∈S,if f x then (1:ℕ) else 0 :=by rw[←sum_filter];simp
    simp_rw[measure];exact sum_comm
  have tie_rowcol (i:(Fin 3))(x y:X){k:ℕ}(hx:d edgeR i x=k)(hy:d edgeR (s i) y=k) :
     (rowTie i k x).card=(colTie (s i) k y).card :=by
    have b:=swap i (lev i k) (lev (s i) k)
    change (∑a∈lev i k,(rowTie i k a).card)=(∑a∈lev (s i) k,_) at b
    have lt0 :=out_break i x hx
    have t0 :=in_break (s i) y hy
    have ls:(∑a∈lev i k,(rowTie i k a).card)=
       (lev i k).card*(rowTie i k x).card :=by
      calc _ = ∑_a∈lev i k,(rowTie i k x).card :=by
                  apply sum_congr rfl;intro a ha
                  have h:=out_break i a ((in_lev _ _ _).1 ha);omega
           _ = _ := by simp
    have rs:(∑a∈lev (s i) k,((lev i k).filter (fun u=>edgeR i u a)).card)=
       (lev i k).card*(colTie (s i) k y).card :=by
      calc _ = ∑_a∈lev (s i) k,(colTie (s i) k y).card :=by
                  apply sum_congr rfl;intro a ha
                  have h:=in_break (s i) a ((in_lev _ _ _).1 ha)
                  simp only[colTie,ps] at h t0 ⊢
                  omega
           _ = _ := by simp [lev_eq i k]
    have pos:0<(lev i k).card:=card_pos.mpr ⟨x,by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using hx⟩
    rw[ls,rs]at b
    exact Nat.eq_of_mul_eq_mul_left pos b
  have row_twice (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
     2*(rowTie i k x).card=(lev i k).card :=by
    obtain ⟨y,hy⟩:=peer i (s i) x hx
    have eq:=tie_rowcol i x y hx hy
    have a:=out_break i x hx; have b:=in_break (s i) y hy
    have c:=trichotomy_card i k;rw[hi_eq i k]at b;omega
  have col_twice (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
     2*(colTie i k x).card=(lev i k).card :=by
    have a:=row_twice i x hx;have b:=out_break i x hx
    have c:=in_break i x hx; have f:=trichotomy_card i k;omega
  have tie_equiv (i:(Fin 3))(a b c:X){k:ℕ}(ha:d edgeR i a=k)(hb:d edgeR (s i) b=k)
      (hc:d edgeR (p i) c=k)(ab:¬edgeR i a b) :
      edgeR (s i) b c ↔ edgeR (p i) c a :=by
    constructor
    · intro bc
      have eq: d edgeR (s i) b=d edgeR (s (s i)) c:=hb.trans hc.symm
      have q:=edge_partition (s i) b c bc eq a
      change edgeR (p i) c a ∨ _ at q;rw[ps]at q;exact q.resolve_right ab
    · intro ca
      have eq: d edgeR (p i) c=d edgeR (s (p i)) a:=by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using hc.trans ha.symm
      have q:=edge_partition (p i) c a ca eq b;rw[sp,pp]at q
      exact q.resolve_left ab
  have layer_cap (i:(Fin 3))(k:ℕ) : 3*(lev i k).card ≤ 2*Fintype.card X :=by
    by_cases empty : (lev i k).card=0
    · simp [empty]
    have lp : 0<(lev i k).card :=by omega
    obtain ⟨x,hx0⟩:=card_pos.mp lp
    have hx:=(in_lev _ _ _).1 hx0
    let A:=rowTie i k x
    let B:=colTie i k x
    have ac:2*A.card=(lev i k).card:=row_twice i x hx
    have bc:2*B.card=(lev i k).card:=col_twice i x hx
    obtain ⟨a,ha⟩:=card_pos.mp (show 0<A.card by omega)
    obtain ⟨b,hb⟩:=card_pos.mp (show 0<B.card by omega)
    have ae {v:X}(hv:v∈A) : edgeR i x v := (mem_filter.1 hv).2
    have be {v:X}(hv:v∈B) : edgeR (p i) v x := (mem_filter.1 hv).2
    have ar {v:X}(hv:v∈A) : d edgeR (s i) v=k :=(in_lev _ _ _).1 (mem_filter.1 hv).1
    have br {v:X}(hv:v∈B) : d edgeR (p i) v=k :=(in_lev _ _ _).1 (mem_filter.1 hv).1
    have ab : none edgeR (s i) A B :=by
      intro u hu v hv e;exact noTriangle i x u v (ae hu) e (be hv)
    let C:Finset X := lev i k \ colTie (s i) k a
    have ha0:colTie (s i) k a⊆lev i k:=by simp [ps,colTie]
    have cc:C.card+(colTie (s i) k a).card=(lev i k).card:=card_sdiff_add_card_eq_card ha0
    have ca0:=col_twice (s i) a (ar ha);rw[lev_eq]at ca0
    have zr {v:X}(hv:v∈C) : d edgeR i v=k :=(in_lev _ _ _).1 (mem_sdiff.1 hv).1
    have za {v:X}(hv:v∈C) : ¬ edgeR i v a :=by
      intro h;have hn:=(mem_sdiff.1 hv).2
      exact hn (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev,colTie, zr hv] using h)
    have bc0 : none edgeR (p i) B C :=by
      intro v hv z hz e
      have hh:=tie_equiv (s i) a v z (ar ha) (br hv) (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using zr hz) (ab a ha v hv)
      have h':=hh.mp e;rw[ps]at h';exact za hz h'
    have ca : none edgeR i C A :=by
      intro z hz a' ha' e
      have hh:=tie_equiv (s i) a' b z (ar ha') (br hb) (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using zr hz) (ab a' ha' b hb)
      apply bc0 b hb z hz
      exact hh.mpr (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using e)
    have allc:=triplecap (s i) A B C ab bc0 (by simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev] using ca)
    omega
  let E (i:(Fin 3))(A B:Finset X) : ℕ := ∑y∈B,(A.filter (fun x=>edgeR i x y)).card
  have in_twice (i:(Fin 3))(x:X){k:ℕ}(hx:d edgeR i x=k) :
    2*(inc edgeR i x).card=2*(hi i k).card+(lev i k).card :=by
    have a:=in_break i x hx; have b:=col_twice i x hx
    have c:=balanced i x;rw[hx]at c;omega
  have cost_hi (i:(Fin 3))(k:ℕ) : 2*E i univ (hi (s i) k)=(hi (s i) k).card^2 :=by
    let H:=hi (s i) k
    let f:=d edgeR (s i)
    have both {b:X}(hb:b∈H) :
        2*((univ:Finset X).filter (fun x=>edgeR i x b)).card =
         2*(H.filter (fun z=>f b<f z)).card+(H.filter (fun z=>f z=f b)).card :=by
      have eq1 : H.filter (fun z=>f b<f z)=hi (s i) (f b) :=by
        ext z;simp only[H,mem_filter,in_hi];change (k<f z ∧ f b<f z)↔f b<f z
        have bb:k<f b:=(in_hi _ _ _).1 hb;omega
      have eq2 : H.filter (fun z=>f z=f b)=lev (s i) (f b) :=by
        ext z;simp only[H,mem_filter,in_hi,in_lev];change (k<f z ∧ f z=f b)↔f z=f b
        have bb:k<f b:=(in_hi _ _ _).1 hb;omega
      rw[eq1,eq2]
      simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev,inc,f] using in_twice (s i) b rfl
    change 2*(∑b∈H,_) = H.card^2
    rw[mul_sum,←ordered_pairs H f];apply sum_congr rfl;intro b hb;exact both hb
  have cost_univ_tie (i:(Fin 3))(k:ℕ)(T:Finset X)(sub:T⊆lev (s i) k) :
      2*E i univ T=T.card*(2*(hi i k).card+(lev i k).card) :=by
    change 2*(∑b∈T,(univ.filter (fun x=>edgeR i x b)).card)=_;rw[mul_sum]
    calc _ = ∑_b∈T,(2*(hi i k).card+(lev i k).card) :=by
              apply sum_congr rfl;intro b hb
              have hy:=(in_lev _ _ _).1 (sub hb)
              simpa [sss,ps,sp,pp,in_out,in_inc,in_lo,in_hi,in_lev,inc,hi_eq i k,lev_eq i k] using in_twice (s i) b hy
         _ = _ :=by simp
  have cost_large (i:(Fin 3))(k:ℕ)(T:Finset X)(sub:T⊆lev (s i) k) :
      2*E i (lo i (k+1)) (hi (s i) k ∪ T)=T.card*(lev i k).card :=by
    let A:=lo i (k+1)
    have dj:Disjoint (hi (s i) k) T :=by
      apply disjoint_left.mpr;intro v hv ht
      have a:=(in_hi _ _ _).1 hv;have b:=(in_lev _ _ _).1 (sub ht);omega
    have nod (y:X)(hy:y∈hi (s i) k) : (A.filter (fun x=>edgeR i x y)).card=0 :=by
      apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr;intro x hx
      have a:=(in_lo _ _ _).1 (mem_filter.1 hx).1;have b:=(in_hi _ _ _).1 hy
      have c:=mono i x y (mem_filter.1 hx).2;omega
    have ins (y:X)(hy:y∈T) : A.filter (fun x=>edgeR i x y)=colTie (s i) k y :=by
      have byk :=(in_lev _ _ _).1 (sub hy)
      ext x; simp only[Finset.mem_filter,colTie,ps,in_lev]
      change (x∈lo i (k+1)∧_)↔_; rw[in_lo]
      constructor
      · rintro ⟨leq,e⟩;have ge:=mono i x y e;exact ⟨by omega,e⟩
      · rintro ⟨heq,e⟩;exact ⟨by omega,e⟩
    change 2*(∑y∈hi (s i) k ∪ T,(A.filter (fun x=>edgeR i x y)).card)=_
    rw[sum_union dj,Finset.sum_eq_zero (fun y hy=>nod y hy),zero_add,mul_sum]
    calc _ = ∑_y∈T,(lev i k).card :=by
              apply sum_congr rfl;intro y hy;rw[ins y hy,←lev_eq i k]
              exact col_twice (s i) y ((in_lev _ _ _).1 (sub hy))
         _ = _ :=by simp
  have threshold (i:(Fin 3))(r:ℕ)(hr:r≤Fintype.card X) :
   ∃k:ℕ,(hi i k).card≤r ∧ r≤(hi i k).card+(lev i k).card :=by
    have hit : ∃k:ℕ,(hi i k).card≤r :=by
      use Fintype.card X
      have z:hi i (Fintype.card X)=∅ :=by
        ext x;simp only[in_hi,notMem_empty,iff_false]
        exact Nat.not_lt_of_ge (card_le_univ (out edgeR i x))
      simp [z]
    let k:=Nat.find hit
    refine ⟨k,Nat.find_spec hit,?_⟩
    by_cases hk:k=0
    · have zz:lo i k=∅:=by ext x;simp [in_lo,hk]
      have q:=trichotomy_card i k;rw[zz]at q;simp only[card_empty,zero_add]at q;omega
    · obtain ⟨k',hs⟩:=Nat.exists_eq_succ_of_ne_zero hk
      have pre:(hi i k').card>r:=by
        have ne:=Nat.find_min hit (show k'<Nat.find hit by change k'<k;omega)
        omega
      have z:=trichotomy_card i k;have zz:=trichotomy_card i k'
      have hstep:=lo_step i k';rw[hs]at z ⊢;simp only[Nat.succ_eq_add_one] at z ⊢;omega
  have evenly (i:Fin 3) : Even (Fintype.card X) :=by
    have leq (k:ℕ) : Even ((lev i k).card) :=by
      by_cases h : (lev i k).Nonempty
      · obtain ⟨x,hx⟩:=h
        have r:=row_twice i x ((in_lev _ _ _).1 hx)
        exact ⟨_,show (lev i k).card=(rowTie i k x).card+(rowTie i k x).card by omega⟩
      · rw[not_nonempty_iff_eq_empty.mp h,card_empty];exact ⟨0,rfl⟩
    have evenLo (k:ℕ) : Even ((lo i k).card) :=by
      induction k with
      | zero =>
        have z:lo i 0=∅:=by ext x;simp[in_lo]
        rw[z,card_empty];exact ⟨0,rfl⟩
      | succ k ih => rw[lo_step];exact ih.add (leq k)
    have z:lo i (Fintype.card X+1)=univ:=by
      ext x;simp only[in_lo,mem_univ,iff_true]
      exact Nat.lt_succ_of_le (card_le_univ (out edgeR i x))
    have ans:=evenLo (Fintype.card X+1);simpa only[z,card_univ] using ans
  have half (i:(Fin 3)) : ∃A B:Finset X,
     3*Fintype.card X=2*(A.card+B.card) ∧ 6*E i A B ≤ (Fintype.card X)^2 :=by
    let r:=Fintype.card X / 2
    have hr:2*r≤Fintype.card X :=by dsimp[r];omega
    have rr:Fintype.card X=2*r:=by
      obtain ⟨y,hy⟩:=evenly i
      dsimp[r];omega
    by_cases big:∃k,r≤(lev i k).card
    · obtain ⟨k,large⟩:=big
      obtain ⟨T,ts,tc⟩:=exists_subset_card_eq (show r≤(lev (s i) k).card by rwa[lev_eq])
      have dj:Disjoint (hi (s i) k) T:=by
        apply disjoint_left.mpr;intro z hz zt
        have ha:=(in_hi _ _ _).1 hz; have hb:=(in_lev _ _ _).1 (ts zt);omega
      refine ⟨lo i (k+1),hi (s i) k∪T,?_,?_⟩
      · rw[card_union_of_disjoint dj,tc,hi_eq,lo_step]
        have h:=trichotomy_card i k;omega
      · have h:=cost_large i k T ts;rw[tc]at h
        have lc:=layer_cap i k
        have aa:=Nat.mul_le_mul_left r lc
        have bb:=Nat.mul_le_mul_right (Fintype.card X) hr
        nlinarith
    · obtain ⟨k,hsmall,hroom⟩:=threshold (s i) r (by omega)
      let H:=hi (s i) k
      let l:=(lev (s i) k).card
      let t:=r-H.card
      have ht:H.card+t=r:=by dsimp[t,H];omega
      have sl : l≤r:=by
        have b : ¬r≤(lev i k).card:=fun h=>big ⟨k,h⟩
        dsimp[l];rw[lev_eq];omega
      have tr:t≤l:=by dsimp[t,l,H];omega
      obtain ⟨T,ts,tc⟩:=exists_subset_card_eq tr
      have dj : Disjoint H T:=by
        apply disjoint_left.mpr;intro z hz zt
        have ha:=(in_hi _ _ _).1 hz;have hb:=(in_lev _ _ _).1 (ts zt);omega
      refine ⟨univ,H∪T,?_,?_⟩
      · rw[card_union_of_disjoint dj,tc,ht]; change 3*Fintype.card X=2*(Fintype.card X+r);omega
      · apply small_arith (Fintype.card X) r H.card t l _ hr sl ht
        have c0:=cost_hi i k
        have c1:=cost_univ_tie i k T ts
        rw[←hi_eq i k,←lev_eq i k,tc]at c1
        change 2*(∑y∈H∪T,_) = _
        rw[sum_union dj,mul_add]; exact congrArg₂ (·+·) c0 c1
  exact half i0
end
end HexStrong

namespace HexSides
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2 (two_mul_induce_edgeSet_ncard)
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem partition_sum (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    2*(G.induce (S:Set V)).edgeSet.ncard+(∑u∈S, (Sᶜ.filter (G.Adj u)).card)
      =∑u∈S, G.degree u :=by
  rw[two_mul_induce_edgeSet_ncard,←sum_add_distrib]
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
theorem transfer (G H:SimpleGraph V) [DecidableRel H.Adj] (S:Finset V)(k:ℕ)
    (reg:∀v,H.degree v=k)(bal:2*S.card=Fintype.card V)
    (cost:54*(H.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
    (edits:675*(G.edgeSet\H.edgeSet).ncard≤2*(Fintype.card V)^2) :
    ∃A:Set V,2*A.ncard=Fintype.card V ∧ 50*(G.induce A).edgeSet.ncard≤Fintype.card V^2:=by
  classical
  have rs:=regular_sides H k reg S bal
  have n:=both_le (G\H) S
  rw[SimpleGraph.edgeSet_sdiff]at n
  have l:=induced_diff G H S
  have r:=induced_diff G H Sᶜ
  have cards:=Finset.card_compl S
  have same:S.card=Sᶜ.card:=by omega
  by_cases a:50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2
  · exact ⟨S,by simpa using bal,a⟩
  · refine ⟨((Sᶜ:Finset V):Set V),?_,?_⟩
    · rw[Set.ncard_coe_finset,←same,bal]
    · omega
end
end HexSides

namespace HexStrong
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2 (two_mul_induce_edgeSet_ncard)
noncomputable section
open scoped Classical
theorem equal_coords {V:Type} [Fintype V] (G:SimpleGraph V) (c:G.Coloring (Fin 3))
    (alpha:∀S:Finset V,G.IsIndepSet (S:Set V) → 3*S.card≤Fintype.card V) :
    ∃m:ℕ, Fintype.card V=3*m ∧ ∃ emb:(Fin 3)→Fin m↪V, (∀i x,c (emb i x)=i) ∧ (∀v,∃x,emb (c v) x=v) :=by
  let F:=fun i:(Fin 3)=>(univ:Finset V).filter (fun v=>c v=i)
  have hc(i:(Fin 3)):3*(F i).card≤Fintype.card V:=by
    apply alpha
    intro x hx y hy _ e
    exact c.valid e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hm := sum_card_fiberwise_eq_card_filter (univ:Finset V) (univ:Finset (Fin 3)) c
  have su : (F 0).card+(F 1).card+(F 2).card=Fintype.card V :=by
    simpa [F,Fin.sum_univ_three] using hm
  let m:=(F 0).card
  have eq(i:(Fin 3)):(F i).card=m:=by
    have s0:=hc 0;have s1:=hc 1;have s2:=hc 2
    fin_cases i <;> dsimp[m] <;> omega
  have tot:Fintype.card V=3*m:=by rw[eq 0,eq 1,eq 2]at su;omega
  let E(i:(Fin 3)):Fin m ≃ ↥(F i):=Fintype.equivOfCardEq (by simp[eq])
  let emb(i:(Fin 3)):Fin m ↪ V :=(E i).toEmbedding.trans (Function.Embedding.subtype _)
  have hx(i:(Fin 3))(x:Fin m):c (emb i x)=i:=(mem_filter.mp (E i x).property).2
  refine ⟨m,tot,emb,hx,?_⟩
  intro v
  let v':↥(F (c v)):=⟨v,by simp[F]⟩
  use (E (c v)).symm v'
  change ((E (c v)) ((E (c v)).symm v') : V)=v
  rw[Equiv.apply_symm_apply]
theorem indep_union {V:Type} [DecidableEq V] {G:SimpleGraph V} {A B:Finset V}(ha:G.IsIndepSet (A:Set V))(hb:G.IsIndepSet (B:Set V))
  (ab:∀x∈A,∀y∈B,¬G.Adj x y) : G.IsIndepSet (A∪B:Finset V) :=by
  intro x hx y hy hxy e
  rcases mem_union.mp hx with a|b <;> rcases mem_union.mp hy with c|d
  · exact ha a c hxy e
  · exact ab x a y d e
  · exact ab y c x b e.symm
  · exact hb b d hxy e
theorem cross_fin {V:Type} [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj] {P Q:Finset V}(dj:Disjoint P Q)(hp:G.IsIndepSet (P:Set V))(hq:G.IsIndepSet (Q:Set V)) :
    (G.induce ((P∪Q:Finset V):Set V)).edgeSet.ncard=∑v∈Q,(P.filter (G.Adj v)).card :=by
  have el (S:Finset V)(hi:G.IsIndepSet (S:Set V))(x:V)(hx:x∈S) : (S.filter (G.Adj x)).card=0 :=by
    rw[card_eq_zero,filter_eq_empty_iff]
    intro y hy e
    exact hi hx hy e.ne e
  have eq1 (u:V) : ((P∪Q).filter (G.Adj u)).card=(P.filter (G.Adj u)).card+(Q.filter (G.Adj u)).card :=by
    rw[filter_union,card_union_of_disjoint (dj.mono (filter_subset _ _) (filter_subset _ _))]
  have e:=two_mul_induce_edgeSet_ncard G (P∪Q)
  rw[sum_union dj]at e
  simp_rw[eq1,sum_add_distrib]at e
  have pp:(∑u∈P,(P.filter (G.Adj u)).card)=0:=sum_eq_zero (fun u hu=>el P hp u hu)
  have qq:(∑u∈Q,(Q.filter (G.Adj u)).card)=0:=sum_eq_zero (fun u hu=>el Q hq u hu)
  have pq:(∑u∈P,(Q.filter (G.Adj u)).card)=∑v∈Q,(P.filter (G.Adj v)).card :=by
    simp_rw[card_filter];rw[sum_comm];apply sum_congr rfl;intro v _
    apply sum_congr rfl;intro u _;simp[G.adj_comm]
  omega

set_option maxHeartbeats 6000000 in
theorem model_bisection {V:Type} [Fintype V] (G:SimpleGraph V) (c:G.Coloring (Fin 3))
    (tri:G.CliqueFree 3) (deg:∀v:V,Fintype.card V≤3*(G.neighborSet v).ncard)
    (alpha:∀S:Set V,G.IsIndepSet S→3*S.ncard≤Fintype.card V):
    ∃ (S:Finset V) (k:ℕ),2*S.card=Fintype.card V ∧ (∀v:V,(G.neighborSet v).ncard=k) ∧ 54*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
  classical
  have ac(S:Finset V)(hi:G.IsIndepSet (S:Set V)):3*S.card≤Fintype.card V:=by simpa using alpha (S:Set V) hi
  obtain ⟨m,size,emb,colour,allv⟩:=equal_coords G c ac
  have ne(v:V):(G.neighborSet v).ncard=G.degree v:=by
    calc _ = ((G.neighborFinset v:Set V)).ncard := congrArg Set.ncard (G.coe_neighborFinset v).symm
         _ = _ := by rw[Set.ncard_coe_finset];rfl
  have aa(S:Finset V)(hi:G.IsIndepSet (S:Set V)):S.card≤Fintype.card (Fin m):=by
    have d:=ac S hi;rw[size]at d;simpa using (show S.card ≤ m by omega)
  have rg(v:V):G.degree v=Fintype.card (Fin m):=by
    have a:=alpha (G.neighborSet v) (G.isIndepSet_neighborSet_of_triangleFree tri v)
    have b:=deg v
    change 3*_≤Fintype.card V at a;change Fintype.card V≤3*_ at b;rw[ne,size]at a b
    simpa using (show G.degree v=m by omega)
  let s (i:(Fin 3)) := i+1
  let p (i:(Fin 3)) := s (s i)
  have sss (i:Fin 3) : s (s (s i)) = i := by decide +revert
  have sp (i:Fin 3) : s (p i)=i := sss i
  have ps (i:Fin 3) : p (s i)=i := sss i
  have pp (i:Fin 3) : p (p i)=s i :=by simp [p,sss]
  let out (e:(Fin 3 → Fin m → Fin m → Prop))(i:(Fin 3))(x:(Fin m)) : Finset (Fin m) := univ.filter (e i x)
  let inc (e:(Fin 3 → Fin m → Fin m → Prop))(i:(Fin 3))(x:(Fin m)) : Finset (Fin m) := univ.filter (fun z=>e (p i) z x)
  let d (e:(Fin 3 → Fin m → Fin m → Prop))(i:(Fin 3))(x:(Fin m)) := (out e i x).card
  let none (e:(Fin 3 → Fin m → Fin m → Prop))(i:(Fin 3))(A B:Finset (Fin m)):Prop := ∀x∈A,∀y∈B,¬e i x y
  let Erel : (Fin 3 → Fin m → Fin m → Prop) :=fun i x y=>G.Adj (emb i x) (emb (s i) y)
  let pts (i:(Fin 3))(A:Finset (Fin m)):Finset V:=A.map (emb i)
  have layer_col (i:(Fin 3))(A:Finset (Fin m)){v:V}(hv:v∈pts i A):c v=i :=by
    obtain ⟨x,_,rfl⟩:=mem_map.mp hv;exact colour _ _
  have separate (i j:(Fin 3))(h:i≠j)(A B:Finset (Fin m)): Disjoint (pts i A) (pts j B) :=by
    apply Finset.disjoint_left.mpr;intro v hv hw;exact h ((layer_col _ _ hv).symm.trans (layer_col _ _ hw))
  have indep (i:(Fin 3))(A:Finset (Fin m)) : G.IsIndepSet (pts i A:Set V) :=by
    intro u hu v hv _ e
    exact c.valid e ((layer_col _ _ hu).trans (layer_col _ _ hv).symm)
  have no_link (i:(Fin 3))(A B:Finset (Fin m))(h:none Erel i A B)
     {u v:V}(hu:u∈pts i A)(hv:v∈pts (s i) B) : ¬G.Adj u v :=by
    obtain ⟨a,ha,rfl⟩:=mem_map.mp hu
    obtain ⟨b,hb,rfl⟩:=mem_map.mp hv
    exact h a ha b hb
  have sep12 (i:(Fin 3)) : i≠s i :=by fin_cases i <;> decide
  have sep13 (i:(Fin 3)) : i≠p i :=by fin_cases i <;> decide
  have sep23 (i:(Fin 3)) : s i≠p i :=by fin_cases i <;> decide
  have three_cases (i j:(Fin 3)) : j=i ∨ j=s i ∨ j=p i := by fin_cases i <;> fin_cases j <;> decide
  have theta (i:(Fin 3))(x:(Fin m)) :
      pts (s i) (out Erel i x) ∪ pts (p i) (inc Erel i x) = G.neighborFinset (emb i x) :=by
    ext v
    constructor
    · intro hv;apply (G.mem_neighborFinset _ _).mpr;rcases mem_union.mp hv with u|u
      · obtain ⟨y,hy,rfl⟩:=mem_map.mp u
        exact (mem_filter.mp hy).2
      · obtain ⟨y,hy,rfl⟩:=mem_map.mp u
        have ha: Erel (p i) y x :=(mem_filter.mp hy).2
        simpa [sss,sp,ps,pp,Erel] using ha.symm
    · intro hv; have e:=(G.mem_neighborFinset _ _).mp hv
      obtain ⟨y,hy⟩:=allv v
      rcases three_cases i (c v) with hi|hs|hp
      · exact (c.valid e (by rw[colour,hi])).elim
      · apply mem_union_left;apply mem_map.mpr;rw[hs]at hy
        exact ⟨y,by simp [out,Erel,hy,e],hy⟩
      · apply mem_union_right;apply mem_map.mpr;rw[hp]at hy
        exact ⟨y,by simp [sp,inc,Erel,hy,e.symm],hy⟩
  have tr : ∀ i x y z, Erel i x y → Erel (s i) y z → ¬Erel (p i) z x :=by
      intro i x y z xy yz zx
      have e1 : G.Adj (emb i x) (emb (s i) y):=xy
      have e2 : G.Adj (emb (s i) y) (emb (p i) z):=yz
      have e3 : G.Adj (emb i x) (emb (p i) z):=by simpa [sss,ps,sp,pp,Erel] using zx.symm
      exact G.isIndepSet_neighborSet_of_triangleFree tri _ e1 e3 e2.ne e2
  have rb : ∀i x,d Erel i x+(inc Erel i x).card=Fintype.card (Fin m) :=by
      intro i x
      have h:=congrArg Finset.card (theta i x)
      rw[card_union_of_disjoint (separate _ _ (sep23 i) _ _)]at h
      simpa [sss,ps,sp,pp,pts,d,SimpleGraph.card_neighborFinset_eq_degree,rg] using h
  have pc : ∀i A B,none Erel i A B → A.card+B.card ≤ Fintype.card (Fin m) :=by
      intro i A B h
      have a:=aa _ (indep_union (indep i A) (indep (s i) B) (fun _ hx _ hy=>no_link _ _ _ h hx hy))
      rw[card_union_of_disjoint (separate _ _ (sep12 i) _ _)]at a
      simpa [sss,ps,sp,pp,pts] using a
  have tc : ∀i A B C,none Erel i A B → none Erel (s i) B C → none Erel (p i) C A → A.card+B.card+C.card ≤ Fintype.card (Fin m) :=by
      intro i A B C ab bc ca
      let P:=pts i A;let Q:=pts (s i) B;let R:=pts (p i) C
      have h1:=indep_union (indep i A) (indep (s i) B) (fun _ hx _ hy=>no_link _ _ _ ab hx hy)
      have h2: G.IsIndepSet (P∪Q∪R:Finset V):=by
        apply indep_union h1 (indep (p i) C)
        intro x hx y hy e;rcases mem_union.mp hx with h|h
        · exact no_link (p i) C A ca hy (by simpa [sss,ps,sp,pp] using h) e.symm
        · exact no_link (s i) B C bc h hy e
      have a:=aa _ h2
      have d1:Disjoint P Q:=separate _ _ (sep12 i) _ _
      have d2:Disjoint (P∪Q) R:=disjoint_union_left.mpr ⟨separate _ _ (sep13 i) _ _,separate _ _ (sep23 i) _ _⟩
      rw[card_union_of_disjoint d2,card_union_of_disjoint d1]at a
      simpa [sss,ps,sp,pp,P,Q,R,pts] using a

  obtain ⟨A,B,mass,edge⟩:=ordered_half Erel tr rb pc tc 0
  let S:=pts 0 A∪pts (s 0) B
  have e:(G.induce (S:Set V)).edgeSet.ncard=∑y∈B,(A.filter (fun x=>Erel 0 x y)).card:=by
    change (G.induce ((pts 0 A∪pts (s 0) B:Finset V):Set V)).edgeSet.ncard=_
    rw[cross_fin (separate _ _ (sep12 _) _ _) (indep 0 A) (indep (s 0) B)]
    simp only [pts,Finset.sum_map,Finset.filter_map,Finset.card_map]
    apply sum_congr rfl;intro y _;apply congrArg Finset.card;apply filter_congr;intro x _
    exact G.adj_comm _ _
  have sq:(Fintype.card V)^2=9*m^2:=by rw[size];ring
  have count:S.card=A.card+B.card:=by
    change (pts 0 A∪pts (s 0) B).card=_
    rw[card_union_of_disjoint (separate _ _ (sep12 _) _ _)];simp[pts]
  simp only [Fintype.card_fin] at edge mass
  refine ⟨S,Fintype.card (Fin m),?_,fun v=>(ne v).trans (rg v),?_⟩
  · rw[count];omega
  · rw[e,sq];omega
theorem close_sparse {V:Type} [Fintype V] (G H:SimpleGraph V) (c:H.Coloring (Fin 3))
    (tri:H.CliqueFree 3) (deg:∀v:V,Fintype.card V≤3*(H.neighborSet v).ncard)
    (alpha:∀S:Set V,H.IsIndepSet S→3*S.ncard≤Fintype.card V)
    (edits:675*(G.edgeSet\H.edgeSet).ncard≤2*(Fintype.card V)^2) :
    ∃S:Set V,2*S.ncard=Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
  classical
  obtain ⟨S,k,bal,rg,cost⟩:= model_bisection H c tri deg alpha
  apply HexSides.transfer G H S k _ bal cost edits
  intro v
  have h : (H.neighborSet v).ncard=H.degree v:=by
    calc _ = ((H.neighborFinset v:Set V)).ncard := congrArg Set.ncard (H.coe_neighborFinset v).symm
         _ = _ := by rw[Set.ncard_coe_finset];rfl
  exact h.symm.trans (rg v)
end
end HexStrong

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    ¬ G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ I : Set V, G.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
    (∀ (H : SimpleGraph V), H.Colorable 3 → H.CliqueFree 3 →
      (∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard) →
      (∀ I : Set V, H.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
      2 * Fintype.card V ^ 2 < 675 * (G.edgeSet \ H.edgeSet).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    ¬ G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V < 3 * I.ncard) →
    (∀ (H : SimpleGraph V), H.Colorable 3 → H.CliqueFree 3 →
      (∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard) →
      (∀ I : Set V, H.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
      2 * Fintype.card V ^ 2 < 675 * (G.edgeSet \ H.edgeSet).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1.H2 := by
  intro hc hn V _ G n lo hi ia c4 c5 two ncol mind bip fail
  classical
  by_cases near : ∃ (H:SimpleGraph V) (_ : H.Coloring (Fin 3)),
      H.CliqueFree 3 ∧ (∀v:V,Fintype.card V≤3*(H.neighborSet v).ncard) ∧
      (∀I:Set V,H.IsIndepSet I→3*I.ncard≤Fintype.card V) ∧
      675*(G.edgeSet\H.edgeSet).ncard ≤ 2*Fintype.card V^2
  · obtain ⟨H,col,tri,deg,alpha,edits⟩:=near
    obtain ⟨S,hs,es⟩:=HexStrong.close_sparse G H col tri deg alpha edits
    exact (not_lt_of_ge es (fail S (by omega))).elim
  · have far : ∀ (H : SimpleGraph V), H.Colorable 3 → H.CliqueFree 3 →
          (∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard) →
          (∀ I : Set V, H.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
          2 * Fintype.card V ^ 2 < 675 * (G.edgeSet \ H.edgeSet).ncard := by
      intro H hh tr dg al
      obtain ⟨cl⟩:=hh
      exact lt_of_not_ge (fun h=>near ⟨H,cl,tr,dg,al,h⟩)
    by_cases large:∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V < 3 * I.ncard
    · exact hn V G n lo hi ia c4 c5 two ncol mind bip large far fail
    · apply hc V G n lo hi ia c4 c5 two ncol mind bip _ far fail
      intro S h
      exact le_of_not_gt (fun z=>large ⟨S,h,z⟩)
end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2
