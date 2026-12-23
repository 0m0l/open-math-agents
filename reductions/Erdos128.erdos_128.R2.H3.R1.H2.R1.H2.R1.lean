import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R1
import Mathlib
/-
# Three 16-site models for sparse halves: the complete regular-fibre cone

A finite simple graph can have arbitrarily missing inter-fibre edges, uneven or empty fibres, and independence number above n/3. If it maps to any of the three explicit four-chromatic triangle-free targets below, and each target neighbourhood pulls back to at most n/3 vertices, it has an actual bisection inducing at most n²/54 unordered edges. For the 4d and twelve-position targets the stronger n²/64 holds. Positive stationary weights imply equality in every neighbourhood bound. A global independence cap also implies these bounds, but is unnecessary.

In the six-run model the regular weight cone is the nonnegative hull of four six-cycles. Away from its middle range, split its two mass pairs by order. Each of the eight resulting cones is generated over the nonnegative integers by seven explicit rays. Integral balanced selections extend to every combination by a pairwise cost certificate; the Lean kernel checks all 49 polar inequalities on each cone. Thus cardinalities are exact at the original graph order. The middle range uses a direct two-way selection. A four-chromatic 18-vertex example in the 4e subfamily attains n²/54.

The six-cycle signatures and the twelve-position GENREG-11 survivor/selector are from @Neutron-ICEY, github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9055, §§5–9 and first mathematical reply. That source proves n²/50 for graphs of minimum degree at least n/3, and already gives n²/64 for its classified twelve-position family. We do not claim first priority. This finite-template argument assumes no structure theorem as an axiom and imposes no minimum degree on the actual graph. See also Mota, Densidade local em grafos (2019): the strict upper-degree regular theorem for non-3-colourable graphs applies to degree greater than n/3, not to the equality endpoint. Credit @BigBastid for merged parent #159290, @iskamag for its parent #10355 and the merged R2 induced-edge count. This is a partial reduction, not all of Erdős #128.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1
open Finset
open scoped BigOperators
namespace EqualSlack
lemma recover {K n:ℕ}(p d:Fin K→ℕ)(hp:∀i,0<p i)(hd:∀i,d i≤n)
    (eq:(∑i,p i*d i)=(∑i,p i)*n):∀i,d i=n:=by
  intro i
  apply le_antisymm (hd i)
  by_contra! lt
  have bad:(∑j,p j*d j)<∑j,p j*n:=Finset.sum_lt_sum
    (fun j _=> Nat.mul_le_mul_left _ (hd j)) ⟨i,mem_univ _,Nat.mul_lt_mul_of_pos_left lt (hp i)⟩
  rw[eq,←sum_mul] at bad
  exact lt_irrefl _ bad
lemma nat_eq {x y m:ℕ}(hm:0 < m)(h:(m:ℤ)*(x:ℤ)=m*(y:ℤ)): x=y:=by
  have nn:(m:ℤ)≠0:=by exact_mod_cast ne_of_gt hm
  exact_mod_cast mul_left_cancel₀ nn h
end EqualSlack
namespace Signature
open SimpleGraph Finset
open scoped BigOperators Classical
noncomputable section
variable {V:Type} [Fintype V] {k:ℕ}
omit [Fintype V] in
theorem gather (f:V→Fin k)(S:Finset V)(v:Fin k→ℕ): (∑x∈S,v (f x))=∑i,(S.filter (fun v=>f v=i)).card*v i:=by
  calc _ = ∑x∈S,∑i:Fin k,if f x=i then v i else 0 :=by simp
       _ = _ :=by rw[sum_comm];apply sum_congr rfl;intro i _;rw[←sum_filter];simp
omit [Fintype V] in
theorem total (f:V→Fin k)(S:Finset V) : S.card=∑i,(S.filter (fun v=>f v=i)).card:= by simpa using gather f S (fun _=>1)
theorem indep_mass (G:SimpleGraph V)(C:Fin k→Fin k→Bool)(f:V→Fin k)
    (map:∀u v,G.Adj u v → C (f u) (f v)=true)
    (bound:∀S:Set V,G.IsIndepSet S→3*S.ncard≤Fintype.card V)
    (p:Fin k→Bool)(hp:∀i j,p i=true→p j=true→C i j=false) :
    3*(∑i:Fin k,if p i then ((univ:Finset V).filter (fun v=>f v=i)).card else 0)≤Fintype.card V:=by
  let S:Finset V:=univ.filter fun v=>p (f v)=true
  have h:G.IsIndepSet (S:Set V):=by
    intro x hx y hy _he a
    have hx':p (f x)=true:=(mem_filter.1 hx).2
    have hy':p (f y)=true:=(mem_filter.1 hy).2
    exact Bool.noConfusion ((map _ _ a).symm.trans (hp _ _ hx' hy'))
  have t:=bound S h
  rw[Set.ncard_coe_finset] at t
  have sc:S.card=∑x:V,if p (f x) then 1 else 0:=by rw[←sum_filter];simp[S]
  rw[sc,gather f univ (fun i=>if p i then 1 else 0)] at t
  simpa only[mul_ite,mul_one,mul_zero] using t
omit [Fintype V] in
theorem edge_upper (G:SimpleGraph V)(C:Fin k→Fin k→Bool)(f:V→Fin k)
    (map:∀u v,G.Adj u v → C (f u) (f v)=true)(S:Finset V):
    2*(G.induce (S:Set V)).edgeSet.ncard ≤ ∑i,∑j,if C i j then (S.filter (fun v=>f v=i)).card*(S.filter (fun v=>f v=j)).card else 0:=by
  classical
  rw[OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard]
  let row:Fin k→ℕ := fun i=>∑j,if C i j then (S.filter (fun v=>f v=j)).card else 0
  have one (u:V): (S.filter (G.Adj u)).card≤row (f u):=by
    calc _ ≤ (S.filter (fun v=>C (f u) (f v)=true)).card :=by
                apply card_le_card;intro v hv;rcases mem_filter.mp hv with ⟨hs,ha⟩
                exact mem_filter.mpr ⟨hs,map u v ha⟩
         _ = ∑v∈S,if C (f u) (f v) then 1 else 0:=by rw[←sum_filter];simp
         _ = _ :=by rw[gather f S (fun j=>if C (f u) j then 1 else 0)];simp[row,mul_ite]
  calc _ ≤ ∑u∈S,row (f u) :=sum_le_sum (fun u _=>one u)
       _ = _ :=by rw[gather];simp only[row,mul_sum,mul_ite,mul_zero]
theorem realize (f:V→Fin k)(z:Fin k→ℕ)(hz:∀i,z i≤ ((univ:Finset V).filter (fun v=>f v=i)).card):∃S:Finset V,∀i,(S.filter (fun v=>f v=i)).card=z i:=by
  classical
  have ex (i:Fin k):∃A:Finset V,A⊆univ.filter (fun v=>f v=i)∧A.card=z i:=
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
end Signature
namespace NatureCone
open Finset
open scoped BigOperators
lemma cycleSum {I J K:Type} [Fintype I] [Fintype J] [Fintype K] (f:I→J→K→ℕ):
    (∑i,∑j,∑k,f i j k) = ∑k,∑i,∑j,f i j k:=by
  calc _ = ∑i,∑k,∑j,f i j k:=by apply sum_congr rfl;intro i _;exact sum_comm
       _ = _ :=sum_comm
lemma scaleSum {K:Type} [Fintype K] (t:ℕ)(v:K→K→ℕ): t*(∑a,∑b,v a b)=∑a,∑b,t*v a b:=by simp only[mul_sum]
lemma bi {I K:Type} [Fintype I] [Fintype K] (R:I→I→ℕ)(v:K→I→ℕ)(l:K→ℕ):
    (∑i,∑j,R i j*(∑a,l a*v a i)*(∑b,l b*v b j)) =
      ∑a,∑b,l a*l b*(∑i,∑j,R i j*v a i*v b j):=by
  calc _ = ∑i,∑j,∑a,∑b,l a*l b*(R i j*v a i*v b j):=by
             apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
             rw[show R i j*(∑a,l a*v a i) = ∑a,R i j*(l a*v a i) by rw[mul_sum]];rw[sum_mul];apply sum_congr rfl;intro a _;rw[mul_sum];apply sum_congr rfl;intro b _;ring
       _ = ∑a,∑i,∑j,∑b,l a*l b*(R i j*v a i*v b j):=cycleSum _
       _ = ∑a,∑b,∑i,∑j,l a*l b*(R i j*v a i*v b j):=by apply sum_congr rfl;intro a _;exact cycleSum _
       _ = _ :=by simp only[mul_sum]
lemma combine {I K:Type} [Fintype I] [Fintype K] (C:I→I→Bool)(v w:K→I→ℕ)(h l:K→ℕ)
    (cap:∀a i,v a i≤w a i)(sz:∀a,(∑i,v a i)=3*h a)
    (pol:∀a b,3*(∑i,∑j,if C i j then v a i*v b j else 0)≤4*h a*h b):
    ∃z:I→ℕ,(∀i,z i≤∑a,l a*w a i) ∧ (∑i,z i)=3*(∑a,l a*h a) ∧
      54*(∑i,∑j,if C i j then z i*z j else 0)≤2*(6*(∑a,l a*h a))^2:=by
  let z:I→ℕ:=fun i=>∑a,l a*v a i
  refine ⟨z,fun i=>sum_le_sum (fun a _=>Nat.mul_le_mul_left _ (cap a i)),?_,?_⟩
  · change (∑i,∑a,l a*v a i)=_;rw[sum_comm];simp only[←mul_sum,sz];rw[mul_sum];apply sum_congr rfl;intro a _;ring
  · let R:=fun i j=>if C i j then 1 else (0:ℕ)
    have rv (a b:K):3*(∑i,∑j,R i j*v a i*v b j)≤4*h a*h b:=by simpa only[R,ite_mul,one_mul,zero_mul] using pol a b
    have H:3*(∑i,∑j,R i j*z i*z j)≤4*(∑a,l a*h a)^2:=by
      calc _ = ∑a,∑b,l a*l b*(3*(∑i,∑j,R i j*v a i*v b j)):=by
                 dsimp only[z];rw[bi,scaleSum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
           _ ≤ ∑a,∑b,l a*l b*(4*h a*h b):=sum_le_sum fun a _=>sum_le_sum fun b _=>Nat.mul_le_mul_left _ (rv a b)
           _ = _ :=by
             have E:(∑a,l a*h a)^2=∑a,∑b,l a*h a*(l b*h b):=by
               rw[pow_two,sum_mul];apply sum_congr rfl;intro a _;rw[mul_sum]
             rw[E,scaleSum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
    simp only[R,ite_mul,one_mul,zero_mul] at H
    nlinarith only[H]
lemma pack (p q r s:ℕ)(hp:p≤q)(hr:r≤ s)(small:2*(p+q)≤r+s):
    ∃a b c d e f g:ℕ,p=e+f+g ∧ q=c+d+e+f+g ∧ r=b+d+f+2*g ∧ s=a+b+2*c+d+4*e+3*f+2*g:=by
  let B:=r+s-2*(p+q)
  let P:=q-p
  let b:=min r (B/2)
  let d:=min (r-b) P
  let S:=r-b-d
  refine ⟨B-2*b,b,P-d,d,p-(S/2+S%2),S%2,S/2,?_⟩
  dsimp only[B,P,b,d,S]
  omega
end NatureCone
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c0 (p q r s:ℕ)(hm:p ≤ q)(hr:r ≤ s)(sm:2*(p+q) ≤ r+s):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack p q r s hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,2,2,1,0,0,0,0,0,0,0,0,1],![0,0,0,0,2,2,1,1,0,0,1,0,1,1,0,0],![0,0,0,0,2,2,1,1,0,0,1,0,1,1,0,0],![0,0,0,0,4,3,4,2,0,1,1,0,2,1,0,0],![0,0,0,0,4,4,2,2,0,1,1,0,2,1,1,0],![0,0,0,0,4,4,2,2,0,1,1,0,2,1,1,0]]
  let w0:Fin 7→Fin 16→ℕ:=![![1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0],![2,2,1,0,2,2,1,0,1,0,0,0,0,0,0,1],![2,2,2,1,2,2,2,1,0,0,1,1,1,1,0,0],![2,2,1,1,2,2,1,1,1,0,1,1,1,1,0,1],![4,4,4,2,4,4,4,2,0,1,1,2,2,1,1,0],![4,4,3,2,4,4,3,2,1,1,1,2,2,1,1,1],![4,4,2,2,4,4,2,2,2,1,1,2,2,1,1,2]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c1 (p q r s:ℕ)(hm:p ≤ q)(hr:s ≤ r)(sm:2*(p+q) ≤ s+r):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack p q s r hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,1],![0,2,0,0,0,2,1,0,0,0,0,0,0,0,0,1],![0,2,0,0,0,2,0,0,0,0,1,1,0,1,0,2],![0,2,0,0,0,2,0,1,0,0,1,1,0,1,0,1],![0,3,0,0,0,4,0,2,0,1,0,2,0,1,1,4],![0,4,0,0,0,4,0,1,0,1,1,2,0,1,1,3],![0,4,0,0,0,4,0,2,0,1,1,2,0,1,1,2]]
  let w0:Fin 7→Fin 16→ℕ:=![![1,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1],![2,2,1,0,2,2,1,0,1,0,0,0,0,0,0,1],![2,2,0,1,2,2,0,1,2,0,1,1,1,1,0,2],![2,2,1,1,2,2,1,1,1,0,1,1,1,1,0,1],![4,4,0,2,4,4,0,2,4,1,1,2,2,1,1,4],![4,4,1,2,4,4,1,2,3,1,1,2,2,1,1,3],![4,4,2,2,4,4,2,2,2,1,1,2,2,1,1,2]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c2 (p q r s:ℕ)(hm:q ≤ p)(hr:r ≤ s)(sm:2*(q+p) ≤ r+s):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack q p r s hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,2,2,1,0,0,0,0,0,0,0,0,1],![0,0,0,0,2,2,1,1,0,1,0,0,1,0,1,0],![0,0,0,0,2,2,1,1,0,1,0,0,1,0,1,0],![0,0,0,0,4,3,4,2,0,1,1,0,2,1,0,0],![0,0,0,0,4,4,2,2,0,1,1,0,2,1,1,0],![0,0,0,0,4,4,2,2,0,1,1,0,2,1,1,0]]
  let w0:Fin 7→Fin 16→ℕ:=![![1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0],![2,2,1,0,2,2,1,0,1,0,0,0,0,0,0,1],![2,2,2,1,2,2,2,1,0,1,0,1,1,0,1,0],![2,2,1,1,2,2,1,1,1,1,0,1,1,0,1,1],![4,4,4,2,4,4,4,2,0,1,1,2,2,1,1,0],![4,4,3,2,4,4,3,2,1,1,1,2,2,1,1,1],![4,4,2,2,4,4,2,2,2,1,1,2,2,1,1,2]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c3 (p q r s:ℕ)(hm:q ≤ p)(hr:s ≤ r)(sm:2*(q+p) ≤ s+r):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack q p s r hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,1],![0,2,0,0,0,2,1,0,0,0,0,0,0,0,0,1],![0,2,0,0,0,2,0,0,0,1,0,1,0,0,1,2],![0,2,0,0,0,2,0,1,0,1,0,1,0,0,1,1],![0,3,0,0,0,4,0,2,0,1,0,2,0,1,1,4],![0,4,0,0,0,4,0,1,0,1,1,2,0,1,1,3],![0,4,0,0,0,4,0,2,0,1,1,2,0,1,1,2]]
  let w0:Fin 7→Fin 16→ℕ:=![![1,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1],![2,2,1,0,2,2,1,0,1,0,0,0,0,0,0,1],![2,2,0,1,2,2,0,1,2,1,0,1,1,0,1,2],![2,2,1,1,2,2,1,1,1,1,0,1,1,0,1,1],![4,4,0,2,4,4,0,2,4,1,1,2,2,1,1,4],![4,4,1,2,4,4,1,2,3,1,1,2,2,1,1,3],![4,4,2,2,4,4,2,2,2,1,1,2,2,1,1,2]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c4 (p q r s:ℕ)(hm:r ≤ s)(hr:p ≤ q)(sm:2*(r+s) ≤ p+q):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack r s p q hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,2,0,0,0,2,0,1,1,0],![0,0,0,0,1,1,0,2,0,0,1,2,0,2,0,0],![0,0,0,0,1,1,0,2,0,1,0,2,0,1,1,0],![0,0,0,0,2,2,0,4,0,0,1,4,0,4,0,1],![0,0,0,0,2,2,0,4,0,1,0,4,0,3,1,1],![0,0,0,0,2,2,0,4,0,2,0,4,0,2,2,0]]
  let w0:Fin 7→Fin 16→ℕ:=![![0,0,0,1,0,0,0,1,0,0,1,1,1,1,0,0],![0,0,0,2,0,0,0,2,0,1,1,2,2,1,1,0],![1,1,1,2,1,1,1,2,0,0,2,2,2,2,0,0],![1,1,1,2,1,1,1,2,0,1,1,2,2,1,1,0],![2,2,1,4,2,2,1,4,1,0,4,4,4,4,0,1],![2,2,1,4,2,2,1,4,1,1,3,4,4,3,1,1],![2,2,1,4,2,2,1,4,1,2,2,4,4,2,2,1]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c5 (p q r s:ℕ)(hm:r ≤ s)(hr:q ≤ p)(sm:2*(r+s) ≤ q+p):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack r s q p hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0],![0,0,0,0,0,0,0,2,0,1,0,0,2,1,0,0],![0,0,0,0,1,1,0,2,0,2,0,0,2,0,1,0],![0,0,0,0,1,1,0,2,0,1,1,0,2,1,0,0],![0,0,0,0,2,2,0,4,0,4,0,0,4,0,1,1],![0,0,0,0,2,2,0,4,0,3,1,0,4,1,0,1],![0,0,0,0,2,2,0,4,0,2,2,0,4,2,0,0]]
  let w0:Fin 7→Fin 16→ℕ:=![![0,0,0,1,0,0,0,1,0,1,0,1,1,0,1,0],![0,0,0,2,0,0,0,2,0,1,1,2,2,1,1,0],![1,1,1,2,1,1,1,2,0,2,0,2,2,0,2,0],![1,1,1,2,1,1,1,2,0,1,1,2,2,1,1,0],![2,2,1,4,2,2,1,4,1,4,0,4,4,0,4,1],![2,2,1,4,2,2,1,4,1,3,1,4,4,1,3,1],![2,2,1,4,2,2,1,4,1,2,2,4,4,2,2,1]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c6 (p q r s:ℕ)(hm:s ≤ r)(hr:p ≤ q)(sm:2*(s+r) ≤ p+q):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack s r p q hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,2,0,0,0,2,0,1,1,0],![0,0,0,0,1,1,0,2,0,0,0,2,0,2,0,1],![0,0,0,0,1,1,0,2,0,1,0,2,0,1,1,0],![0,0,0,0,2,2,0,4,0,0,1,4,0,4,0,1],![0,0,0,0,2,2,0,4,0,1,0,4,0,3,1,1],![0,0,0,0,2,2,0,4,0,2,0,4,0,2,2,0]]
  let w0:Fin 7→Fin 16→ℕ:=![![0,0,0,1,0,0,0,1,0,0,1,1,1,1,0,0],![0,0,0,2,0,0,0,2,0,1,1,2,2,1,1,0],![1,1,0,2,1,1,0,2,1,0,2,2,2,2,0,1],![1,1,0,2,1,1,0,2,1,1,1,2,2,1,1,1],![2,2,1,4,2,2,1,4,1,0,4,4,4,4,0,1],![2,2,1,4,2,2,1,4,1,1,3,4,4,3,1,1],![2,2,1,4,2,2,1,4,1,2,2,4,4,2,2,1]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace IntegralTail
open Finset
open scoped BigOperators
set_option maxHeartbeats 25000000 in
theorem c7 (p q r s:ℕ)(hm:s ≤ r)(hr:q ≤ p)(sm:2*(s+r) ≤ q+p):
    ∃z:Fin 16→ℕ,(∀i,z i≤![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*(6*(p+q+r+s))^2 :=by
  obtain ⟨a,b,c,d,e,f,g,hp,hq,hr0,hs⟩:=NatureCone.pack s r q p hm hr sm
  let l:Fin 7→ℕ:=![a,b,c,d,e,f,g]
  let h:Fin 7→ℕ:=![1,2,3,3,6,6,6]
  let z0:Fin 7→Fin 16→ℕ:=![![0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0],![0,0,0,0,0,0,0,2,0,1,0,0,2,1,0,0],![0,0,0,0,1,1,0,2,0,2,0,0,2,0,1,0],![0,0,0,0,1,1,0,2,0,1,1,0,2,1,0,0],![0,0,0,0,2,2,0,4,0,4,0,0,4,0,1,1],![0,0,0,0,2,2,0,4,0,3,1,0,4,1,0,1],![0,0,0,0,2,2,0,4,0,2,2,0,4,2,0,0]]
  let w0:Fin 7→Fin 16→ℕ:=![![0,0,0,1,0,0,0,1,0,1,0,1,1,0,1,0],![0,0,0,2,0,0,0,2,0,1,1,2,2,1,1,0],![1,1,0,2,1,1,0,2,1,2,0,2,2,0,2,1],![1,1,0,2,1,1,0,2,1,1,1,2,2,1,1,1],![2,2,1,4,2,2,1,4,1,4,0,4,4,0,4,1],![2,2,1,4,2,2,1,4,1,3,1,4,4,1,3,1],![2,2,1,4,2,2,1,4,1,2,2,4,4,2,2,1]]
  have cap:∀a i,z0 a i ≤ w0 a i:=by dsimp only[z0,w0];decide +kernel
  have sz:∀a,(∑i,z0 a i)=3*h a:=by dsimp only[z0,h];decide +kernel
  have pol:∀a b,3*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z0 a i*z0 b j else 0)≤4*h a*h b:=by dsimp only[z0,h];decide +kernel
  obtain ⟨z,capz,sumz,cost⟩:=NatureCone.combine (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) z0 w0 h l cap sz pol
  have weights:(fun i=>∑a,l a*w0 a i)=![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] :=by
    rw[hp,hq,hr0,hs];funext i;fin_cases i <;> simp [Fin.sum_univ_succ,l,w0] <;> ring
  have hh:(∑a,l a*h a)=(p+q+r+s):=by rw[hp,hq,hr0,hs];simp [Fin.sum_univ_succ,l,h];ring
  exact ⟨z,fun i=>le_of_le_of_eq (capz i) (congrFun weights i),by simpa only[hh] using sumz,by simpa only[hh] using cost⟩
end IntegralTail
namespace NaturalSix
open Finset
open scoped BigOperators
set_option maxHeartbeats 15000000 in
theorem middle (p q r s:ℕ)(u:p+q ≤ 2*(r+s))(v:r+s ≤ 2*(p+q)):
  ∃z:Fin 16→ℕ,(∀i,z i ≤ ![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0) ≤ 2*(6*(p+q+r+s))^2 :=by
  let C:Fin 16→Fin 16→Bool:=fun i j=> match i.val with
  | 0 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=11 ∨ j.val=15)
  | 1 => decide (j.val=4 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=12)
  | 2 => decide (j.val=4 ∨ j.val=5 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 3 => decide (j.val=4 ∨ j.val=5 ∨ j.val=7 ∨ j.val=9 ∨ j.val=13)
  | 4 => decide (j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=11 ∨ j.val=15)
  | 5 => decide (j.val=0 ∨ j.val=2 ∨ j.val=3 ∨ j.val=8 ∨ j.val=12)
  | 6 => decide (j.val=0 ∨ j.val=1 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 7 => decide (j.val=0 ∨ j.val=1 ∨ j.val=3 ∨ j.val=10 ∨ j.val=14)
  | 8 => decide (j.val=1 ∨ j.val=5 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 9 => decide (j.val=2 ∨ j.val=3 ∨ j.val=6 ∨ j.val=8 ∨ j.val=11 ∨ j.val=15)
  | 10 => decide (j.val=2 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=11 ∨ j.val=15)
  | 11 => decide (j.val=0 ∨ j.val=4 ∨ j.val=9 ∨ j.val=10 ∨ j.val=12)
  | 12 => decide (j.val=1 ∨ j.val=5 ∨ j.val=11 ∨ j.val=13 ∨ j.val=14)
  | 13 => decide (j.val=2 ∨ j.val=3 ∨ j.val=6 ∨ j.val=8 ∨ j.val=12 ∨ j.val=15)
  | 14 => decide (j.val=2 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=12 ∨ j.val=15)
  | 15 => decide (j.val=0 ∨ j.val=4 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | _ => false
  have ec:(fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only[C];funext i j;revert i j;decide +kernel
  rw[ec]
  by_cases mid:r+s ≤ p+q
  · let z:Fin 16→ℕ:=![0,0,s,p+q,0,0,s,p+q,r,0,0,p+q,r+s,0,0,r]
    refine ⟨z,?_,?_,?_⟩
    · intro i;fin_cases i
      · change 0 ≤ r+s;omega
      · change 0 ≤ r+s;omega
      · change s ≤ s;omega
      · change p+q ≤ p+q;omega
      · change 0 ≤ r+s;omega
      · change 0 ≤ r+s;omega
      · change s ≤ s;omega
      · change p+q ≤ p+q;omega
      · change r ≤ r;omega
      · change 0 ≤ p;omega
      · change 0 ≤ q;omega
      · change p+q ≤ p+q;omega
      · change r+s ≤ p+q;omega
      · change 0 ≤ q;omega
      · change 0 ≤ p;omega
      · change r ≤ r;omega
    · simp [z,Fin.sum_univ_succ];ring
    · simp [z,C,Fin.sum_univ_succ]
      nlinarith only [Nat.mul_le_mul_right (p+q+r+s) u]
  · let z:Fin 16→ℕ:=![r+s,r+s,0,0,r+s,p+q,0,0,0,p,q,0,0,q,p,0]
    refine ⟨z,?_,?_,?_⟩
    · intro i;fin_cases i
      · change r+s ≤ r+s;omega
      · change r+s ≤ r+s;omega
      · change 0 ≤ s;omega
      · change 0 ≤ p+q;omega
      · change r+s ≤ r+s;omega
      · change p+q ≤ r+s;omega
      · change 0 ≤ s;omega
      · change 0 ≤ p+q;omega
      · change 0 ≤ r;omega
      · change p ≤ p;omega
      · change q ≤ q;omega
      · change 0 ≤ p+q;omega
      · change 0 ≤ p+q;omega
      · change q ≤ q;omega
      · change p ≤ p;omega
      · change 0 ≤ r;omega
    · simp [z,Fin.sum_univ_succ];ring
    · simp [z,C,Fin.sum_univ_succ]
      nlinarith only [Nat.mul_le_mul_right (p+q+r+s) v]
end NaturalSix
namespace NaturalSix
open Finset
open scoped BigOperators
theorem all (p q r s:ℕ) : ∃z:Fin 16→ℕ,(∀i,z i ≤ ![r+s,r+s,s,p+q,r+s,r+s,s,p+q,r,p,q,p+q,p+q,q,p,r] i) ∧ (∑i,z i)=3*(p+q+r+s) ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0) ≤ 2*(6*(p+q+r+s))^2 :=by
  by_cases L:2*(p+q) ≤ r+s
  · by_cases LM:p ≤ q <;> by_cases LR:r ≤ s
    · exact IntegralTail.c0 p q r s (by omega) (by omega) (by omega)
    · exact IntegralTail.c1 p q r s (by omega) (by omega) (by omega)
    · exact IntegralTail.c2 p q r s (by omega) (by omega) (by omega)
    · exact IntegralTail.c3 p q r s (by omega) (by omega) (by omega)
  · by_cases R:2*(r+s) ≤ p+q
    · by_cases RM:r ≤ s <;> by_cases RS:p ≤ q
      · exact IntegralTail.c4 p q r s (by omega) (by omega) (by omega)
      · exact IntegralTail.c5 p q r s (by omega) (by omega) (by omega)
      · exact IntegralTail.c6 p q r s (by omega) (by omega) (by omega)
      · exact IntegralTail.c7 p q r s (by omega) (by omega) (by omega)
    · exact NaturalSix.middle p q r s (by omega) (by omega)
end NaturalSix
namespace Signature.Regular4d
open Finset SimpleGraph
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 25000000 in
theorem plan {n:ℕ} (w:Fin 16→ℕ)(hm:(∑i,w i)=n)
  (cap:∀i,3*(∑j,if (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i j then w j else 0)≤n) :
  ∃z:Fin 16→ℕ, (∀i,z i≤w i) ∧ 2*(∑i,z i)=n ∧ 64*(∑i,∑j,if (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*n^2 :=by
  let C:Fin 16→Fin 16→Bool:=(fun (i j:Fin 16)=>match i.val with
  | 0 => decide (j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=13 ∨ j.val=14)
  | 1 => decide (j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=13)
  | 2 => decide (j.val=5 ∨ j.val=6 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=15)
  | 3 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=11 ∨ j.val=12)
  | 4 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=9 ∨ j.val=11)
  | 5 => decide (j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=13 ∨ j.val=14)
  | 6 => decide (j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=14)
  | 7 => decide (j.val=0 ∨ j.val=1 ∨ j.val=3 ∨ j.val=4 ∨ j.val=10 ∨ j.val=15)
  | 8 => decide (j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=11 ∨ j.val=12)
  | 9 => decide (j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=4 ∨ j.val=12)
  | 10 => decide (j.val=2 ∨ j.val=7 ∨ j.val=11 ∨ j.val=12)
  | 11 => decide (j.val=3 ∨ j.val=4 ∨ j.val=8 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 12 => decide (j.val=3 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 13 => decide (j.val=0 ∨ j.val=1 ∨ j.val=5 ∨ j.val=11 ∨ j.val=12 ∨ j.val=15)
  | 14 => decide (j.val=0 ∨ j.val=5 ∨ j.val=6 ∨ j.val=11 ∨ j.val=12 ∨ j.val=15)
  | 15 => decide (j.val=2 ∨ j.val=7 ∨ j.val=13 ∨ j.val=14)
  | _ => false)
  have fromMask:(fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only[C];funext i j;revert i j;decide +kernel
  rw[fromMask]at cap ⊢

  let x0:ℕ:=w 0
  let x1:ℕ:=w 1
  let x2:ℕ:=w 2
  let x3:ℕ:=w 3
  let x4:ℕ:=w 4
  let x5:ℕ:=w 5
  let x6:ℕ:=w 6
  let x7:ℕ:=w 7
  let x8:ℕ:=w 8
  let x9:ℕ:=w 9
  let x10:ℕ:=w 10
  let x11:ℕ:=w 11
  let x12:ℕ:=w 12
  let x13:ℕ:=w 13
  let x14:ℕ:=w 14
  let x15:ℕ:=w 15
  have total : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15=n:=by simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] using hm
  have r0 : 3*(x7 + x8 + x9 + x13 + x14)≤n:=by
    have a:=cap 0
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x7,x8,x9,x13,x14] using a
  have r1 : 3*(x6 + x7 + x8 + x9 + x13)≤n:=by
    have a:=cap 1
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x6,x7,x8,x9,x13] using a
  have r2 : 3*(x5 + x6 + x8 + x9 + x10 + x15)≤n:=by
    have a:=cap 2
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x8,x9,x10,x15] using a
  have r3 : 3*(x5 + x6 + x7 + x11 + x12)≤n:=by
    have a:=cap 3
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x11,x12] using a
  have r4 : 3*(x5 + x6 + x7 + x9 + x11)≤n:=by
    have a:=cap 4
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x9,x11] using a
  have r5 : 3*(x2 + x3 + x4 + x13 + x14)≤n:=by
    have a:=cap 5
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x4,x13,x14] using a
  have r6 : 3*(x1 + x2 + x3 + x4 + x14)≤n:=by
    have a:=cap 6
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x1,x2,x3,x4,x14] using a
  have r7 : 3*(x0 + x1 + x3 + x4 + x10 + x15)≤n:=by
    have a:=cap 7
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x3,x4,x10,x15] using a
  have r8 : 3*(x0 + x1 + x2 + x11 + x12)≤n:=by
    have a:=cap 8
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x11,x12] using a
  have r9 : 3*(x0 + x1 + x2 + x4 + x12)≤n:=by
    have a:=cap 9
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x4,x12] using a
  have r10 : 3*(x2 + x7 + x11 + x12)≤n:=by
    have a:=cap 10
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x7,x11,x12] using a
  have r11 : 3*(x3 + x4 + x8 + x10 + x13 + x14)≤n:=by
    have a:=cap 11
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x3,x4,x8,x10,x13,x14] using a
  have r12 : 3*(x3 + x8 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap 12
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x3,x8,x9,x10,x13,x14] using a
  have r13 : 3*(x0 + x1 + x5 + x11 + x12 + x15)≤n:=by
    have a:=cap 13
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x5,x11,x12,x15] using a
  have r14 : 3*(x0 + x5 + x6 + x11 + x12 + x15)≤n:=by
    have a:=cap 14
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x5,x6,x11,x12,x15] using a
  have r15 : 3*(x2 + x7 + x13 + x14)≤n:=by
    have a:=cap 15
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x7,x13,x14] using a
  let deg:Fin 16→ℕ:=![3*(x7 + x8 + x9 + x13 + x14),3*(x6 + x7 + x8 + x9 + x13),3*(x5 + x6 + x8 + x9 + x10 + x15),3*(x5 + x6 + x7 + x11 + x12),3*(x5 + x6 + x7 + x9 + x11),3*(x2 + x3 + x4 + x13 + x14),3*(x1 + x2 + x3 + x4 + x14),3*(x0 + x1 + x3 + x4 + x10 + x15),3*(x0 + x1 + x2 + x11 + x12),3*(x0 + x1 + x2 + x4 + x12),3*(x2 + x7 + x11 + x12),3*(x3 + x4 + x8 + x10 + x13 + x14),3*(x3 + x8 + x9 + x10 + x13 + x14),3*(x0 + x1 + x5 + x11 + x12 + x15),3*(x0 + x5 + x6 + x11 + x12 + x15),3*(x2 + x7 + x13 + x14)]
  let mul:Fin 16→ℕ:=![1,2,3,1,2,1,2,3,1,2,2,2,2,2,2,2]
  have pos:∀i, 0 < mul i:=by intro i;fin_cases i <;> decide
  have hdeg:∀i,deg i≤n:=by
    intro i;fin_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8
    · exact r9
    · exact r10
    · exact r11
    · exact r12
    · exact r13
    · exact r14
    · exact r15
  have sumdeg:(∑i,mul i*deg i)=(∑i,mul i)*n:=by
    rw[←total]; simp [mul,deg,Fin.sum_univ_succ]; ring
  have alldeg:=EqualSlack.recover mul deg pos hdeg sumdeg
  have d0z : 3*((x7:ℤ) + (x8:ℤ) + (x9:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x7 + x8 + x9 + x13 + x14)=n from alldeg 0)
  have d1z : 3*((x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x9:ℤ) + (x13:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x6 + x7 + x8 + x9 + x13)=n from alldeg 1)
  have d2z : 3*((x5:ℤ) + (x6:ℤ) + (x8:ℤ) + (x9:ℤ) + (x10:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x8 + x9 + x10 + x15)=n from alldeg 2)
  have d3z : 3*((x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x11:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x7 + x11 + x12)=n from alldeg 3)
  have d4z : 3*((x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x9:ℤ) + (x11:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x7 + x9 + x11)=n from alldeg 4)
  have d5z : 3*((x2:ℤ) + (x3:ℤ) + (x4:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x3 + x4 + x13 + x14)=n from alldeg 5)
  have d6z : 3*((x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x4:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x1 + x2 + x3 + x4 + x14)=n from alldeg 6)
  have d7z : 3*((x0:ℤ) + (x1:ℤ) + (x3:ℤ) + (x4:ℤ) + (x10:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x3 + x4 + x10 + x15)=n from alldeg 7)
  have d8z : 3*((x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x11:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x2 + x11 + x12)=n from alldeg 8)
  have d9z : 3*((x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x4:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x2 + x4 + x12)=n from alldeg 9)
  have d10z : 3*((x2:ℤ) + (x7:ℤ) + (x11:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x7 + x11 + x12)=n from alldeg 10)
  have d11z : 3*((x3:ℤ) + (x4:ℤ) + (x8:ℤ) + (x10:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x3 + x4 + x8 + x10 + x13 + x14)=n from alldeg 11)
  have d12z : 3*((x3:ℤ) + (x8:ℤ) + (x9:ℤ) + (x10:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x3 + x8 + x9 + x10 + x13 + x14)=n from alldeg 12)
  have d13z : 3*((x0:ℤ) + (x1:ℤ) + (x5:ℤ) + (x11:ℤ) + (x12:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x5 + x11 + x12 + x15)=n from alldeg 13)
  have d14z : 3*((x0:ℤ) + (x5:ℤ) + (x6:ℤ) + (x11:ℤ) + (x12:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x5 + x6 + x11 + x12 + x15)=n from alldeg 14)
  have d15z : 3*((x2:ℤ) + (x7:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x7 + x13 + x14)=n from alldeg 15)
  have dtz : (x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x4:ℤ) + (x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x9:ℤ) + (x10:ℤ) + (x11:ℤ) + (x12:ℤ) + (x13:ℤ) + (x14:ℤ) + (x15:ℤ)=(n:ℤ):=by exact_mod_cast total
  have n6: n=6*(x0+2*x1):=by
    apply EqualSlack.nat_eq (m:=2) (by decide)
    push_cast
    linear_combination 0 * dtz - 3 * d0z - d2z - 5 * d3z + 2 * d4z - d5z - 3 * d7z - 7 * d8z + 2 * d9z + 6 * d10z + 2 * d11z + 2 * d12z + 4 * d14z
  have v2: x2=x0+x1:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z + d2z - d3z + d5z - d7z - d8z + 2 * d10z
  have v3: x3=x0:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - 3 * d0z + 2 * d1z - d2z - d3z - d5z + 2 * d6z - d7z - 3 * d8z + 2 * d10z + 2 * d12z + 2 * d13z
  have v4: x4=x1:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z - d2z - 3 * d3z + 2 * d4z - d5z - d7z - 3 * d8z + 2 * d9z + 2 * d10z + 2 * d11z + 2 * d14z
  have v5: x5=x0:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z + d2z + d3z + d5z - d7z - d8z + 2 * d13z - 2 * d14z
  have v6: x6=x1:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d13z + d14z
  have v7: x7=x0+x1:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d8z + d10z
  have v8: x8=x0:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z + d1z - d3z - d5z + d6z - d7z - d8z + d10z + d11z + d13z
  have v9: x9=x1:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z - d2z - 3 * d3z + 2 * d4z - d5z - d7z - 3 * d8z + 2 * d9z + 2 * d10z + 2 * d12z + 2 * d14z
  have v10: x10=x1:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d0z - 2 * d1z + d2z + d3z + d5z - 2 * d6z + d7z + d8z - 2 * d13z
  have v11: x11=x1:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z - d2z - 3 * d3z + 2 * d4z - d5z - d7z - d8z + 2 * d10z + 2 * d11z + 2 * d14z
  have v12: x12=x1:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z - d2z - d3z - d5z - d7z - 3 * d8z + 2 * d9z + 2 * d10z + 2 * d12z + 2 * d14z
  have v13: x13=x1:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination d5z - d6z
  have v14: x14=x1:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination d0z - d1z - d13z + d14z
  have v15: x15=x1:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d3z - d8z + d10z + d14z
  let z:Fin 16→ℕ:=![x0,x1,x0+x1,x0,x1,0,0,0,0,0,0,x1,x1,0,0,x1]
  refine ⟨z,?_,?_,?_⟩
  · intro i; fin_cases i <;> dsimp only [z,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one]
    · exact le_rfl
    · exact le_rfl
    · change x0+x1≤x2;exact le_of_eq v2.symm
    · change x0≤x3;exact le_of_eq v3.symm
    · change x1≤x4;exact le_of_eq v4.symm
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change x1≤x11;exact le_of_eq v11.symm
    · change x1≤x12;exact le_of_eq v12.symm
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change x1≤x15;exact le_of_eq v15.symm
  · simp [z,Fin.sum_univ_succ]; linarith only [n6]
  · simp [z,C,Fin.sum_univ_succ]
    rw[n6]; zify; nlinarith only [sq_nonneg (3*(x0:ℤ)-2*(x1:ℤ))]
theorem graph {V:Type} [Fintype V] (G:SimpleGraph V)(f:V→Fin 16)
   (map:∀u v,G.Adj u v → (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) (f u) (f v)=true)
   (bound:∀i,3*(∑j,if (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i j then ((univ:Finset V).filter (fun v=>f v=j)).card else 0)≤Fintype.card V) :
   ∃S:Set V,2*S.ncard=Fintype.card V ∧ 64*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  have tot:=Signature.total f univ
  rw[Finset.card_univ]at tot
  obtain ⟨z,hz,totalZ,cost⟩:=plan (fun i => ((univ:Finset V).filter (fun v=>f v=i)).card) tot.symm bound
  obtain ⟨S,hs⟩:=Signature.realize f z hz
  have b:=Signature.edge_upper G (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) f map S
  simp_rw[hs]at b
  have card:=Signature.total f S; simp_rw[hs]at card
  refine ⟨S,?_,?_⟩
  · rw[Set.ncard_coe_finset,card];exact totalZ
  · have double:=le_trans (Nat.mul_le_mul_left 64 b) cost
    omega
end
end Signature.Regular4d
namespace Signature.Regular6
open Finset SimpleGraph
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 25000000 in
theorem plan {n:ℕ} (w:Fin 16→ℕ)(hm:(∑i,w i)=n)
  (cap:∀i,3*(∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then w j else 0)≤n) :
  ∃z:Fin 16→ℕ, (∀i,z i≤w i) ∧ 2*(∑i,z i)=n ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*n^2 :=by
  let C:Fin 16→Fin 16→Bool:=(fun (i j:Fin 16)=>match i.val with
  | 0 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=11 ∨ j.val=15)
  | 1 => decide (j.val=4 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=12)
  | 2 => decide (j.val=4 ∨ j.val=5 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 3 => decide (j.val=4 ∨ j.val=5 ∨ j.val=7 ∨ j.val=9 ∨ j.val=13)
  | 4 => decide (j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=11 ∨ j.val=15)
  | 5 => decide (j.val=0 ∨ j.val=2 ∨ j.val=3 ∨ j.val=8 ∨ j.val=12)
  | 6 => decide (j.val=0 ∨ j.val=1 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 7 => decide (j.val=0 ∨ j.val=1 ∨ j.val=3 ∨ j.val=10 ∨ j.val=14)
  | 8 => decide (j.val=1 ∨ j.val=5 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | 9 => decide (j.val=2 ∨ j.val=3 ∨ j.val=6 ∨ j.val=8 ∨ j.val=11 ∨ j.val=15)
  | 10 => decide (j.val=2 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=11 ∨ j.val=15)
  | 11 => decide (j.val=0 ∨ j.val=4 ∨ j.val=9 ∨ j.val=10 ∨ j.val=12)
  | 12 => decide (j.val=1 ∨ j.val=5 ∨ j.val=11 ∨ j.val=13 ∨ j.val=14)
  | 13 => decide (j.val=2 ∨ j.val=3 ∨ j.val=6 ∨ j.val=8 ∨ j.val=12 ∨ j.val=15)
  | 14 => decide (j.val=2 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=12 ∨ j.val=15)
  | 15 => decide (j.val=0 ∨ j.val=4 ∨ j.val=9 ∨ j.val=10 ∨ j.val=13 ∨ j.val=14)
  | _ => false)
  have fromMask:(fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only[C];funext i j;revert i j;decide +kernel
  rw[fromMask]at cap ⊢

  let x0:ℕ:=w 0
  let x1:ℕ:=w 1
  let x2:ℕ:=w 2
  let x3:ℕ:=w 3
  let x4:ℕ:=w 4
  let x5:ℕ:=w 5
  let x6:ℕ:=w 6
  let x7:ℕ:=w 7
  let x8:ℕ:=w 8
  let x9:ℕ:=w 9
  let x10:ℕ:=w 10
  let x11:ℕ:=w 11
  let x12:ℕ:=w 12
  let x13:ℕ:=w 13
  let x14:ℕ:=w 14
  let x15:ℕ:=w 15
  have total : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15=n:=by simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] using hm
  have r0 : 3*(x5 + x6 + x7 + x11 + x15)≤n:=by
    have a:=cap 0
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x11,x15] using a
  have r1 : 3*(x4 + x6 + x7 + x8 + x12)≤n:=by
    have a:=cap 1
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x4,x6,x7,x8,x12] using a
  have r2 : 3*(x4 + x5 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap 2
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x4,x5,x9,x10,x13,x14] using a
  have r3 : 3*(x4 + x5 + x7 + x9 + x13)≤n:=by
    have a:=cap 3
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x4,x5,x7,x9,x13] using a
  have r4 : 3*(x1 + x2 + x3 + x11 + x15)≤n:=by
    have a:=cap 4
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x1,x2,x3,x11,x15] using a
  have r5 : 3*(x0 + x2 + x3 + x8 + x12)≤n:=by
    have a:=cap 5
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x2,x3,x8,x12] using a
  have r6 : 3*(x0 + x1 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap 6
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x9,x10,x13,x14] using a
  have r7 : 3*(x0 + x1 + x3 + x10 + x14)≤n:=by
    have a:=cap 7
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x3,x10,x14] using a
  have r8 : 3*(x1 + x5 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap 8
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x1,x5,x9,x10,x13,x14] using a
  have r9 : 3*(x2 + x3 + x6 + x8 + x11 + x15)≤n:=by
    have a:=cap 9
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x6,x8,x11,x15] using a
  have r10 : 3*(x2 + x6 + x7 + x8 + x11 + x15)≤n:=by
    have a:=cap 10
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x6,x7,x8,x11,x15] using a
  have r11 : 3*(x0 + x4 + x9 + x10 + x12)≤n:=by
    have a:=cap 11
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x4,x9,x10,x12] using a
  have r12 : 3*(x1 + x5 + x11 + x13 + x14)≤n:=by
    have a:=cap 12
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x1,x5,x11,x13,x14] using a
  have r13 : 3*(x2 + x3 + x6 + x8 + x12 + x15)≤n:=by
    have a:=cap 13
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x6,x8,x12,x15] using a
  have r14 : 3*(x2 + x6 + x7 + x8 + x12 + x15)≤n:=by
    have a:=cap 14
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x6,x7,x8,x12,x15] using a
  have r15 : 3*(x0 + x4 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap 15
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x4,x9,x10,x13,x14] using a
  let deg:Fin 16→ℕ:=![3*(x5 + x6 + x7 + x11 + x15),3*(x4 + x6 + x7 + x8 + x12),3*(x4 + x5 + x9 + x10 + x13 + x14),3*(x4 + x5 + x7 + x9 + x13),3*(x1 + x2 + x3 + x11 + x15),3*(x0 + x2 + x3 + x8 + x12),3*(x0 + x1 + x9 + x10 + x13 + x14),3*(x0 + x1 + x3 + x10 + x14),3*(x1 + x5 + x9 + x10 + x13 + x14),3*(x2 + x3 + x6 + x8 + x11 + x15),3*(x2 + x6 + x7 + x8 + x11 + x15),3*(x0 + x4 + x9 + x10 + x12),3*(x1 + x5 + x11 + x13 + x14),3*(x2 + x3 + x6 + x8 + x12 + x15),3*(x2 + x6 + x7 + x8 + x12 + x15),3*(x0 + x4 + x9 + x10 + x13 + x14)]
  let mul:Fin 16→ℕ:=![3,3,1,2,3,3,1,2,2,1,1,2,2,1,1,2]
  have pos:∀i, 0 < mul i:=by intro i;fin_cases i <;> decide
  have hdeg:∀i,deg i≤n:=by
    intro i;fin_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8
    · exact r9
    · exact r10
    · exact r11
    · exact r12
    · exact r13
    · exact r14
    · exact r15
  have sumdeg:(∑i,mul i*deg i)=(∑i,mul i)*n:=by
    rw[←total]; simp [mul,deg,Fin.sum_univ_succ]; ring
  have alldeg:=EqualSlack.recover mul deg pos hdeg sumdeg
  have d0z : 3*((x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x11:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x7 + x11 + x15)=n from alldeg 0)
  have d1z : 3*((x4:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x4 + x6 + x7 + x8 + x12)=n from alldeg 1)
  have d2z : 3*((x4:ℤ) + (x5:ℤ) + (x9:ℤ) + (x10:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x4 + x5 + x9 + x10 + x13 + x14)=n from alldeg 2)
  have d3z : 3*((x4:ℤ) + (x5:ℤ) + (x7:ℤ) + (x9:ℤ) + (x13:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x4 + x5 + x7 + x9 + x13)=n from alldeg 3)
  have d4z : 3*((x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x11:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x1 + x2 + x3 + x11 + x15)=n from alldeg 4)
  have d5z : 3*((x0:ℤ) + (x2:ℤ) + (x3:ℤ) + (x8:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x2 + x3 + x8 + x12)=n from alldeg 5)
  have d6z : 3*((x0:ℤ) + (x1:ℤ) + (x9:ℤ) + (x10:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x9 + x10 + x13 + x14)=n from alldeg 6)
  have d7z : 3*((x0:ℤ) + (x1:ℤ) + (x3:ℤ) + (x10:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x3 + x10 + x14)=n from alldeg 7)
  have d8z : 3*((x1:ℤ) + (x5:ℤ) + (x9:ℤ) + (x10:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x1 + x5 + x9 + x10 + x13 + x14)=n from alldeg 8)
  have d9z : 3*((x2:ℤ) + (x3:ℤ) + (x6:ℤ) + (x8:ℤ) + (x11:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x3 + x6 + x8 + x11 + x15)=n from alldeg 9)
  have d10z : 3*((x2:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x11:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x6 + x7 + x8 + x11 + x15)=n from alldeg 10)
  have d11z : 3*((x0:ℤ) + (x4:ℤ) + (x9:ℤ) + (x10:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x4 + x9 + x10 + x12)=n from alldeg 11)
  have d12z : 3*((x1:ℤ) + (x5:ℤ) + (x11:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x1 + x5 + x11 + x13 + x14)=n from alldeg 12)
  have d13z : 3*((x2:ℤ) + (x3:ℤ) + (x6:ℤ) + (x8:ℤ) + (x12:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x3 + x6 + x8 + x12 + x15)=n from alldeg 13)
  have d14z : 3*((x2:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x12:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x6 + x7 + x8 + x12 + x15)=n from alldeg 14)
  have d15z : 3*((x0:ℤ) + (x4:ℤ) + (x9:ℤ) + (x10:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x4 + x9 + x10 + x13 + x14)=n from alldeg 15)
  have dtz : (x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x4:ℤ) + (x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x9:ℤ) + (x10:ℤ) + (x11:ℤ) + (x12:ℤ) + (x13:ℤ) + (x14:ℤ) + (x15:ℤ)=(n:ℤ):=by exact_mod_cast total
  have n6: n=6*(x2+x8+x3):=by
    apply EqualSlack.nat_eq (m:=2) (by decide)
    push_cast
    linear_combination 3 * d0z + d1z + d2z - 2 * d3z + d4z - d5z + 3 * d6z - 2 * d7z - 2 * d8z - 2 * d9z - 2 * d10z
  have v0: x0=(x2+x8):=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination d0z + d6z - d8z - d10z
  have v1: x1=(x2+x8):=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d0z + d1z - d2z + d4z - d5z + d6z - 2 * d10z
  have v4: x4=(x2+x8):=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d0z + d1z + d2z + d4z - d5z + d6z - 2 * d8z - 2 * d10z
  have v5: x5=(x2+x8):=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination d0z - d10z
  have v6: x6=x2:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d0z + d1z - d2z - d4z - d5z + d6z + 2 * d9z - 2 * d10z
  have v7: x7=x3:=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d9z + d10z
  have v11: x11=x3:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z - d1z - d2z - d4z - d5z - d6z + 2 * d10z + 2 * d11z + 2 * d12z
  have v12: x12=x3:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d0z + d1z + d2z - 2 * d3z + d4z + d5z + d6z - 2 * d7z - 2 * d9z
  have v15: x15=x8:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 3 * d0z + d1z + 3 * d2z - 2 * d3z + 3 * d4z + d5z + 3 * d6z - 2 * d7z - 2 * d8z - 2 * d9z - 2 * d10z - 2 * d11z - 2 * d12z
  have splitB: x9+x10=x3:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z - d1z - d2z - d4z - d5z - d6z + 2 * d8z + 2 * d10z + 2 * d11z
  have splitD: x13+x14=x3:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d0z + d1z + 3 * d2z - 2 * d3z + d4z + d5z + 3 * d6z - 2 * d7z - 2 * d8z - 2 * d9z - 2 * d11z
  have v13: x13=x10:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz + d0z + d1z + d2z + d4z + d5z + 3 * d6z - 2 * d7z - 2 * d8z - 2 * d10z - 2 * d11z
  have v14: x14=x9:=by linarith only [v13,splitB,splitD]
  have n':n=6*(x9+x10+x8+x2):=by linarith only [n6,splitB]
  have ww: ![x8+x2,x8+x2,x2,x9+x10,x8+x2,x8+x2,x2,x9+x10,x8,x9,x10,x9+x10,x9+x10,x10,x9,x8]=w:=by
    funext i; fin_cases i
    · change x8+x2=x0;omega
    · change x8+x2=x1;omega
    · change x2=x2;omega
    · change x9+x10=x3;omega
    · change x8+x2=x4;omega
    · change x8+x2=x5;omega
    · change x2=x6;omega
    · change x9+x10=x7;omega
    · change x8=x8;omega
    · change x9=x9;omega
    · change x10=x10;omega
    · change x9+x10=x11;omega
    · change x9+x10=x12;omega
    · change x10=x13;omega
    · change x9=x14;omega
    · change x8=x15;omega
  obtain ⟨z,hz,size,cost⟩:=NaturalSix.all x9 x10 x8 x2
  have ec:(fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only[C];funext i j;revert i j;decide +kernel
  rw[ec,←n']at cost
  exact ⟨z,fun i=>le_of_le_of_eq (hz i) (congrFun ww i),by omega,cost⟩
theorem graph {V:Type} [Fintype V] (G:SimpleGraph V)(f:V→Fin 16)
   (map:∀u v,G.Adj u v → (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) (f u) (f v)=true)
   (bound:∀i,3*(∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then ((univ:Finset V).filter (fun v=>f v=j)).card else 0)≤Fintype.card V) :
   ∃S:Set V,2*S.ncard=Fintype.card V ∧ 54*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  have tot:=Signature.total f univ
  rw[Finset.card_univ]at tot
  obtain ⟨z,hz,totalZ,cost⟩:=plan (fun i => ((univ:Finset V).filter (fun v=>f v=i)).card) tot.symm bound
  obtain ⟨S,hs⟩:=Signature.realize f z hz
  have b:=Signature.edge_upper G (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) f map S
  simp_rw[hs]at b
  have card:=Signature.total f S; simp_rw[hs]at card
  refine ⟨S,?_,?_⟩
  · rw[Set.ncard_coe_finset,card];exact totalZ
  · have double:=le_trans (Nat.mul_le_mul_left 54 b) cost
    omega
end
end Signature.Regular6
namespace Signature.Regular12
open Finset SimpleGraph
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 25000000 in
theorem plan {n:ℕ} (w:Fin 16→ℕ)(hm:(∑i,w i)=n)
  (cap:∀i,3*(∑j,if (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i j then w j else 0)≤n) :
  ∃z:Fin 16→ℕ, (∀i,z i≤w i) ∧ 2*(∑i,z i)=n ∧ 64*(∑i,∑j,if (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*n^2 :=by
  let C:Fin 16→Fin 16→Bool:=(fun (i j:Fin 16)=>match i.val with
  | 0 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9)
  | 1 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=10 ∨ j.val=11)
  | 2 => decide (j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=9 ∨ j.val=12)
  | 3 => decide (j.val=5 ∨ j.val=6 ∨ j.val=10 ∨ j.val=12 ∨ j.val=13)
  | 4 => decide (j.val=5 ∨ j.val=7 ∨ j.val=9 ∨ j.val=12 ∨ j.val=14 ∨ j.val=15)
  | 5 => decide (j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4)
  | 6 => decide (j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=14 ∨ j.val=15)
  | 7 => decide (j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=4 ∨ j.val=13)
  | 8 => decide (j.val=0 ∨ j.val=1 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14)
  | 9 => decide (j.val=0 ∨ j.val=2 ∨ j.val=4 ∨ j.val=10 ∨ j.val=11 ∨ j.val=13)
  | 10 => decide (j.val=1 ∨ j.val=3 ∨ j.val=9 ∨ j.val=14 ∨ j.val=15)
  | 11 => decide (j.val=1 ∨ j.val=9 ∨ j.val=12 ∨ j.val=14 ∨ j.val=15)
  | 12 => decide (j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=8 ∨ j.val=11)
  | 13 => decide (j.val=3 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=15)
  | 14 => decide (j.val=4 ∨ j.val=6 ∨ j.val=8 ∨ j.val=10 ∨ j.val=11)
  | 15 => decide (j.val=4 ∨ j.val=6 ∨ j.val=10 ∨ j.val=11 ∨ j.val=13)
  | _ => false)
  have fromMask:(fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only[C];funext i j;revert i j;decide +kernel
  rw[fromMask]at cap ⊢

  let x0:ℕ:=w 0
  let x1:ℕ:=w 1
  let x2:ℕ:=w 2
  let x3:ℕ:=w 3
  let x4:ℕ:=w 4
  let x5:ℕ:=w 5
  let x6:ℕ:=w 6
  let x7:ℕ:=w 7
  let x8:ℕ:=w 8
  let x9:ℕ:=w 9
  let x10:ℕ:=w 10
  let x11:ℕ:=w 11
  let x12:ℕ:=w 12
  let x13:ℕ:=w 13
  let x14:ℕ:=w 14
  let x15:ℕ:=w 15
  have total : x0+x1+x2+x3+x4+x5+x6+x7+x8+x9+x10+x11+x12+x13+x14+x15=n:=by simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] using hm
  have r0:3*(x5+x6+x7+x8+x9)≤n:=by
    have h:=cap 0
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x8,x9] using h
  have r1:3*(x5+x6+x7+x8+x10+x11)≤n:=by
    have h:=cap 1
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x8,x10,x11] using h
  have r2:3*(x5+x6+x7+x9+x12)≤n:=by
    have h:=cap 2
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x9,x12] using h
  have r3:3*(x5+x6+x10+x12+x13)≤n:=by
    have h:=cap 3
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x10,x12,x13] using h
  have r4:3*(x5+x7+x9+x12+x14+x15)≤n:=by
    have h:=cap 4
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x5,x7,x9,x12,x14,x15] using h
  have r5:3*(x0+x1+x2+x3+x4)≤n:=by
    have h:=cap 5
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x4] using h
  have r6:3*(x0+x1+x2+x3+x14+x15)≤n:=by
    have h:=cap 6
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x14,x15] using h
  have r7:3*(x0+x1+x2+x4+x13)≤n:=by
    have h:=cap 7
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x4,x13] using h
  have r8:3*(x0+x1+x12+x13+x14)≤n:=by
    have h:=cap 8
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x12,x13,x14] using h
  have r9:3*(x0+x2+x4+x10+x11+x13)≤n:=by
    have h:=cap 9
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x0,x2,x4,x10,x11,x13] using h
  have r10:3*(x1+x3+x9+x14+x15)≤n:=by
    have h:=cap 10
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x1,x3,x9,x14,x15] using h
  have r11:3*(x1+x9+x12+x14+x15)≤n:=by
    have h:=cap 11
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x1,x9,x12,x14,x15] using h
  have r12:3*(x2+x3+x4+x8+x11)≤n:=by
    have h:=cap 12
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x4,x8,x11] using h
  have r13:3*(x3+x7+x8+x9+x15)≤n:=by
    have h:=cap 13
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x3,x7,x8,x9,x15] using h
  have r14:3*(x4+x6+x8+x10+x11)≤n:=by
    have h:=cap 14
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x4,x6,x8,x10,x11] using h
  have r15:3*(x4+x6+x10+x11+x13)≤n:=by
    have h:=cap 15
    simpa [C,Fin.sum_univ_succ,Nat.add_assoc,x4,x6,x10,x11,x13] using h
  let deg:Fin 16→ℕ:=![3*(x5 + x6 + x7 + x8 + x9),3*(x5 + x6 + x7 + x8 + x10 + x11),3*(x5 + x6 + x7 + x9 + x12),3*(x5 + x6 + x10 + x12 + x13),3*(x5 + x7 + x9 + x12 + x14 + x15),3*(x0 + x1 + x2 + x3 + x4),3*(x0 + x1 + x2 + x3 + x14 + x15),3*(x0 + x1 + x2 + x4 + x13),3*(x0 + x1 + x12 + x13 + x14),3*(x0 + x2 + x4 + x10 + x11 + x13),3*(x1 + x3 + x9 + x14 + x15),3*(x1 + x9 + x12 + x14 + x15),3*(x2 + x3 + x4 + x8 + x11),3*(x3 + x7 + x8 + x9 + x15),3*(x4 + x6 + x8 + x10 + x11),3*(x4 + x6 + x10 + x11 + x13)]
  let mul:Fin 16→ℕ:=![1,2,1,2,2,1,2,1,2,2,1,1,2,2,1,1]
  have pos:∀i, 0 < mul i:=by intro i;fin_cases i <;> decide
  have hdeg:∀i,deg i≤n:=by
    intro i;fin_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8
    · exact r9
    · exact r10
    · exact r11
    · exact r12
    · exact r13
    · exact r14
    · exact r15
  have sumdeg:(∑i,mul i*deg i)=(∑i,mul i)*n:=by
    rw[←total]; simp [mul,deg,Fin.sum_univ_succ]; ring
  have alldeg:=EqualSlack.recover mul deg pos hdeg sumdeg
  have d0z : 3*((x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x9:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x7 + x8 + x9)=n from alldeg 0)
  have d1z : 3*((x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x10:ℤ) + (x11:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x7 + x8 + x10 + x11)=n from alldeg 1)
  have d2z : 3*((x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x9:ℤ) + (x12:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x7 + x9 + x12)=n from alldeg 2)
  have d3z : 3*((x5:ℤ) + (x6:ℤ) + (x10:ℤ) + (x12:ℤ) + (x13:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x6 + x10 + x12 + x13)=n from alldeg 3)
  have d4z : 3*((x5:ℤ) + (x7:ℤ) + (x9:ℤ) + (x12:ℤ) + (x14:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x5 + x7 + x9 + x12 + x14 + x15)=n from alldeg 4)
  have d5z : 3*((x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x4:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x2 + x3 + x4)=n from alldeg 5)
  have d6z : 3*((x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x14:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x2 + x3 + x14 + x15)=n from alldeg 6)
  have d7z : 3*((x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x4:ℤ) + (x13:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x2 + x4 + x13)=n from alldeg 7)
  have d8z : 3*((x0:ℤ) + (x1:ℤ) + (x12:ℤ) + (x13:ℤ) + (x14:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x1 + x12 + x13 + x14)=n from alldeg 8)
  have d9z : 3*((x0:ℤ) + (x2:ℤ) + (x4:ℤ) + (x10:ℤ) + (x11:ℤ) + (x13:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x0 + x2 + x4 + x10 + x11 + x13)=n from alldeg 9)
  have d10z : 3*((x1:ℤ) + (x3:ℤ) + (x9:ℤ) + (x14:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x1 + x3 + x9 + x14 + x15)=n from alldeg 10)
  have d11z : 3*((x1:ℤ) + (x9:ℤ) + (x12:ℤ) + (x14:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x1 + x9 + x12 + x14 + x15)=n from alldeg 11)
  have d12z : 3*((x2:ℤ) + (x3:ℤ) + (x4:ℤ) + (x8:ℤ) + (x11:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x2 + x3 + x4 + x8 + x11)=n from alldeg 12)
  have d13z : 3*((x3:ℤ) + (x7:ℤ) + (x8:ℤ) + (x9:ℤ) + (x15:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x3 + x7 + x8 + x9 + x15)=n from alldeg 13)
  have d14z : 3*((x4:ℤ) + (x6:ℤ) + (x8:ℤ) + (x10:ℤ) + (x11:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x4 + x6 + x8 + x10 + x11)=n from alldeg 14)
  have d15z : 3*((x4:ℤ) + (x6:ℤ) + (x10:ℤ) + (x11:ℤ) + (x13:ℤ))=(n:ℤ):=by exact_mod_cast (show 3*(x4 + x6 + x10 + x11 + x13)=n from alldeg 15)
  have dtz : (x0:ℤ) + (x1:ℤ) + (x2:ℤ) + (x3:ℤ) + (x4:ℤ) + (x5:ℤ) + (x6:ℤ) + (x7:ℤ) + (x8:ℤ) + (x9:ℤ) + (x10:ℤ) + (x11:ℤ) + (x12:ℤ) + (x13:ℤ) + (x14:ℤ) + (x15:ℤ)=(n:ℤ):=by exact_mod_cast total
  have hN: n=12*(x2+x0):=by
    apply EqualSlack.nat_eq (m:=4) (by decide)
    push_cast
    linear_combination 0 * dtz - 12 * d0z + 5 * d1z + d2z + d3z + 5 * d4z - 4 * d5z - 11 * d6z + 9 * d7z + d8z - 11 * d9z + 13 * d10z - 8 * d11z + d12z + d13z + 5 * d14z
  have v1: x1=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z + d1z - d6z + d7z - d9z + d10z
  have v3: x3=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination 0 * dtz - 4 * d0z + d1z + d2z + d3z + d4z - 3 * d6z + d7z + d8z - 3 * d9z + 5 * d10z - 4 * d11z + d12z + d13z + d14z
  have v4: x4=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z + d4z - d6z + d7z - d9z + d10z - d11z + d14z
  have v5: x5=x0:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination d1z - d2z + d3z + d4z - d6z + d7z - d8z - d9z + d10z + d12z - d13z - d14z
  have v6: x6=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d0z + d2z - d5z + d7z - d9z + d10z - d11z + d14z
  have v7: x7=x2:=by
    apply EqualSlack.nat_eq (m:=6) (by decide)
    push_cast
    linear_combination 0 * dtz - 2 * d0z + d1z + d2z - d3z + d4z - d6z + d7z + d8z - d9z + d10z - 2 * d11z - d12z + d13z + d14z
  have v8: x8=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination d1z - 3 * d2z + d3z + d4z - 3 * d6z + d7z + d8z - 3 * d9z + d10z + d12z + d13z + d14z
  have v9: x9=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=3) (by decide)
    push_cast
    linear_combination 0 * dtz - d6z + d10z
  have v10: x10=x2:=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination d1z - 3 * d2z + d3z + d4z + 4 * d5z - 3 * d6z - 3 * d7z + d8z + d9z + d10z - 3 * d12z + d13z + d14z
  have v11: x11=x0:=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination 0 * dtz - 4 * d0z + 3 * d1z + 3 * d2z - d3z - d4z - 4 * d5z - d6z + 3 * d7z - d8z - d9z + 3 * d10z + 3 * d12z - d13z - d14z
  have v12: x12=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination 0 * dtz - 4 * d0z + d1z + d2z + d3z + d4z - 3 * d6z + d7z + d8z - 3 * d9z + d10z + d12z + d13z + d14z
  have v13: x13=(x2+x0):=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination 0 * dtz - 4 * d0z + d1z + d2z + d3z + d4z - 4 * d5z - 3 * d6z + 5 * d7z + d8z - 3 * d9z + 5 * d10z - 4 * d11z + d12z + d13z + d14z
  have v14: x14=x2:=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination 0 * dtz - d1z - d2z - d3z + 3 * d4z - d6z - d7z + 3 * d8z - d9z + 3 * d10z - 4 * d11z - d12z - d13z + 3 * d14z
  have v15: x15=x0:=by
    apply EqualSlack.nat_eq (m:=12) (by decide)
    push_cast
    linear_combination 0 * dtz - 4 * d0z + d1z + d2z + d3z + d4z - 4 * d5z + d6z + 5 * d7z - 3 * d8z - 3 * d9z + d10z + d12z + d13z + d14z
  let z:Fin 16→ℕ:=![x0,(x2+x0),x2,(x2+x0),(x2+x0),0,0,0,0,0,0,x0,0,(x2+x0),x2,0]
  refine ⟨z,?_,?_,?_⟩
  · intro i; fin_cases i <;> dsimp only [z,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one]
    · exact le_rfl
    · change (x2+x0)≤x1; exact le_of_eq v1.symm
    · exact le_rfl
    · change (x2+x0)≤x3; exact le_of_eq v3.symm
    · change (x2+x0)≤x4; exact le_of_eq v4.symm
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change x0≤x11; exact le_of_eq v11.symm
    · exact Nat.zero_le _
    · change (x2+x0)≤x13; exact le_of_eq v13.symm
    · change x2≤x14; exact le_of_eq v14.symm
    · exact Nat.zero_le _
  · simp [z,Fin.sum_univ_succ]; rw[hN]; ring
  · simp [z,C,Fin.sum_univ_succ]; rw[hN]; zify; nlinarith only [sq_nonneg ((x2:ℤ)-x0)]
theorem graph {V:Type} [Fintype V] (G:SimpleGraph V)(f:V→Fin 16)
   (map:∀u v,G.Adj u v → (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) (f u) (f v)=true)
   (bound:∀i,3*(∑j,if (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i j then ((univ:Finset V).filter (fun v=>f v=j)).card else 0)≤Fintype.card V) :
   ∃S:Set V,2*S.ncard=Fintype.card V ∧ 64*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  have tot:=Signature.total f univ
  rw[Finset.card_univ]at tot
  obtain ⟨z,hz,totalZ,cost⟩:=plan (fun i => ((univ:Finset V).filter (fun v=>f v=i)).card) tot.symm bound
  obtain ⟨S,hs⟩:=Signature.realize f z hz
  have b:=Signature.edge_upper G (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) f map S
  simp_rw[hs]at b
  have card:=Signature.total f S; simp_rw[hs]at card
  refine ⟨S,?_,?_⟩
  · rw[Set.ncard_coe_finset,card];exact totalZ
  · have double:=le_trans (Nat.mul_le_mul_left 64 b) cost
    omega
end
end Signature.Regular12
open SimpleGraph
def H1 : Prop :=
  ∀(V:Type)[Fintype V](G:SimpleGraph V), let n:=Fintype.card V
  12≤n → 58*n^2<625*G.edgeSet.ncard → 500000*G.edgeSet.ncard<99999*n^2 →
  (∀I:Set V,G.IsIndepSet I→5*I.ncard<2*n) →
  (∃a b c d:V,a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∃a b c d e:V,a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
  (∃a b c d:V,a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b c ∧ ¬G.Adj b d) →
  ¬G.Colorable 3 →
  (∀A:Set V,37*n^2<1250*((G.induce A).edgeSet.ncard+(G.induce Aᶜ).edgeSet.ncard)) →
  (∀x y:V,x≠y→¬G.Adj x y→∃z,G.Adj x z∧G.Adj y z) →
  (∃v:V,3*(G.neighborSet v).ncard≤n) →
  (∃I:Set V,G.IsIndepSet I ∧ n<3*I.ncard) →
  (∀d:ℕ, (d=43656308973125890960463311013818493338752056208263319583500750649426997961600 ∨ d=46166953008265949755005633367302109648359220050843359791310472320144469166304 ∨ d=20043204996196105491053955636351157292944872361378418153177914209917690971104) → ∀f:V→Fin 16,
    (∀u v,G.Adj u v → d.testBit (16*(f u).val+(f v).val)) →
    ∃i:Fin 16,n<3*(∑j:Fin 16,if d.testBit (16*i.val+j.val) then ((Finset.univ:Finset V).filter (fun v=>f v=j)).card else 0)) →
  (∀S:Set V,2*S.ncard+1≥n →50*(G.induce S).edgeSet.ncard>n^2) → ¬G.CliqueFree 3
def H2 : Prop :=
  ∀(V:Type)[Fintype V](G:SimpleGraph V), let n:=Fintype.card V
  12≤n → 58*n^2<625*G.edgeSet.ncard → 500000*G.edgeSet.ncard<99999*n^2 →
  (∀I:Set V,G.IsIndepSet I→5*I.ncard<2*n) →
  (∃a b c d:V,a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∃a b c d e:V,a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
  (∃a b c d:V,a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b c ∧ ¬G.Adj b d) →
  ¬G.Colorable 3 →
  (∀A:Set V,37*n^2<1250*((G.induce A).edgeSet.ncard+(G.induce Aᶜ).edgeSet.ncard)) →
  (∀x y:V,x≠y→¬G.Adj x y→∃z,G.Adj x z∧G.Adj y z) →
  (∃v:V,3*(G.neighborSet v).ncard≤n) →
  (∀I:Set V,G.IsIndepSet I→3*I.ncard≤n) →
  (¬∃f:V→Fin 16,∀u v,G.Adj u v → (43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*(f u).val+(f v).val)) →
  (¬∃f:V→Fin 16,∀u v,G.Adj u v → (46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*(f u).val+(f v).val)) →
  (¬∃f:V→Fin 16,∀u v,G.Adj u v → (20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*(f u).val+(f v).val)) →
  (∀S:Set V,2*S.ncard+1≥n →50*(G.induce S).edgeSet.ncard>n^2) → ¬G.CliqueFree 3
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1.H2 :=by
  intro hbig hsmall V _ G hm sat low
  obtain ⟨hn,lo,hi,ind,sq,pent,pair,ncol,cut,bad⟩:=hm
  by_cases big:∃I:Set V,G.IsIndepSet I ∧ Fintype.card V<3*I.ncard
  · apply hbig V G hn lo hi ind sq pent pair ncol cut sat low big _ bad
    intro d hd f hf
    rcases hd with rfl|rfl|rfl
    · by_contra! hregular
      obtain ⟨S,hs,cost⟩:=Signature.Regular4d.graph G f hf hregular
      have h:=bad S (by omega)
      omega
    · by_contra! hregular
      obtain ⟨S,hs,cost⟩:=Signature.Regular6.graph G f hf hregular
      have h:=bad S (by omega)
      omega
    · by_contra! hregular
      obtain ⟨S,hs,cost⟩:=Signature.Regular12.graph G f hf hregular
      have h:=bad S (by omega)
      omega
  · have cap (I:Set V)(hI:G.IsIndepSet I):3*I.ncard≤Fintype.card V:=le_of_not_gt fun h=>big ⟨I,hI,h⟩
    apply hsmall V G hn lo hi ind sq pent pair ncol cut sat low cap _ _ _ bad
    · rintro ⟨f,map⟩
      have rows (i:Fin 16):3*(∑j:Fin 16,if (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i j then ((Finset.univ:Finset V).filter (fun v=>f v=j)).card else 0)≤Fintype.card V:=by
        apply Signature.indep_mass G (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) f map cap ((fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i)
        revert i;decide +kernel
      obtain ⟨S,hs,cost⟩:=Signature.Regular4d.graph G f map rows
      have h:=bad S (by omega)
      omega
    · rintro ⟨f,map⟩
      have rows (i:Fin 16):3*(∑j:Fin 16,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then ((Finset.univ:Finset V).filter (fun v=>f v=j)).card else 0)≤Fintype.card V:=by
        apply Signature.indep_mass G (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) f map cap ((fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i)
        revert i;decide +kernel
      obtain ⟨S,hs,cost⟩:=Signature.Regular6.graph G f map rows
      have h:=bad S (by omega)
      omega
    · rintro ⟨f,map⟩
      have rows (i:Fin 16):3*(∑j:Fin 16,if (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i j then ((Finset.univ:Finset V).filter (fun v=>f v=j)).card else 0)≤Fintype.card V:=by
        apply Signature.indep_mass G (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) f map cap ((fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i)
        revert i;decide +kernel
      obtain ⟨S,hs,cost⟩:=Signature.Regular12.graph G f map rows
      have h:=bad S (by omega)
      omega
end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1
