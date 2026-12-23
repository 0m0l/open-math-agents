import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R1
import Mathlib
/-
# Three 16-site endpoint templates for the sparse-half problem

Fix any of the explicit 16-vertex triangle-free four-chromatic templates below (six-position types 4d and 6, and the twelve-position GENREG-11 survivor). Every finite graph mapping into it and of independence number at most one third of its order has an exact bisection inducing at most n²/54 unordered edges. The map need only preserve edges: no regularity, minimum degree, surjectivity, equal fibres, or completeness of the actual graph is needed. The 4d and twelve-position templates both give the smaller n²/64 bound. The 14-site single-active 4e template is induced in the 6-run host; an order-18 four-chromatic example from 4e attains n²/54.

The 0–1 matrices are written both as readable rows and compact adjacency bit sets, whose equality Lean checks exhaustively. Neighbourhood cap inequalities force the weighted-template degree equations. Additional independent supports pin down the ranges of the three free masses. Explicit integral selections from the fibres give the bisection.

This resolves model cases, not all of Erdős 128. The remaining saturated low-degree cases have either larger independence number or do not map into any of the three templates. The file does not use a graph-structure classification as an axiom or prove it. Six-cycle signature notation 4d, 4e, 6 and the switched positions follow @Neutron-ICEY, github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9055, §§5–9. The 12-position graph and its six-site selectors are from the same source’s first mathematical reply (GENREG graph 11); that source already proves n²/64 for its classified family. We formalize the selector argument for arbitrary cap-constrained homomorphic preimages with missing edges. The source’s ≥n/3 minimum-degree theorem n²/50 is distinct. Credit @BigBastid for merged parent #159290, @iskamag for its parent #10355 and the merged R2 induced-edge double count. No priority claim.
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
namespace Signature.T4d
open Finset SimpleGraph
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 25000000 in
theorem plan {n:ℕ} (w:Fin 16→ℕ)(hm:(∑i,w i)=n)
  (cap:∀(p:Fin 16→Bool),(∀i j,p i=true→p j=true→(fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i j=false)→3*(∑i,if p i then w i else 0)≤n) :
  ∃z:Fin 16→ℕ, (∀i,z i≤w i) ∧ 2*(∑i,z i)=n ∧ 64*(∑i,∑j,if (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*n^2 :=by
  let C:Fin 16→Fin 16→Bool := (fun (i j:Fin 16)=>match i.val with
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
  have ec : (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only [C]; funext i j; revert i j; decide +kernel
  rw[ec]at cap ⊢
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
    have a:=cap (fun i=> decide (i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x7,x8,x9,x13,x14] using a
  have r1 : 3*(x6 + x7 + x8 + x9 + x13)≤n:=by
    have a:=cap (fun i=> decide (i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=13)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x6,x7,x8,x9,x13] using a
  have r2 : 3*(x5 + x6 + x8 + x9 + x10 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x8,x9,x10,x15] using a
  have r3 : 3*(x5 + x6 + x7 + x11 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=11 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x11,x12] using a
  have r4 : 3*(x5 + x6 + x7 + x9 + x11)≤n:=by
    have a:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=9 ∨ i.val=11)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x9,x11] using a
  have r5 : 3*(x2 + x3 + x4 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x4,x13,x14] using a
  have r6 : 3*(x1 + x2 + x3 + x4 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x1,x2,x3,x4,x14] using a
  have r7 : 3*(x0 + x1 + x3 + x4 + x10 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=3 ∨ i.val=4 ∨ i.val=10 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x3,x4,x10,x15] using a
  have r8 : 3*(x0 + x1 + x2 + x11 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=11 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x11,x12] using a
  have r9 : 3*(x0 + x1 + x2 + x4 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=4 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x4,x12] using a
  have r10 : 3*(x2 + x7 + x11 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=7 ∨ i.val=11 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x7,x11,x12] using a
  have r11 : 3*(x3 + x4 + x8 + x10 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=3 ∨ i.val=4 ∨ i.val=8 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x3,x4,x8,x10,x13,x14] using a
  have r12 : 3*(x3 + x8 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=3 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x3,x8,x9,x10,x13,x14] using a
  have r13 : 3*(x0 + x1 + x5 + x11 + x12 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=5 ∨ i.val=11 ∨ i.val=12 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x5,x11,x12,x15] using a
  have r14 : 3*(x0 + x5 + x6 + x11 + x12 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=5 ∨ i.val=6 ∨ i.val=11 ∨ i.val=12 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x5,x6,x11,x12,x15] using a
  have r15 : 3*(x2 + x7 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=7 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x7,x13,x14] using a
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
   (bound:∀S:Set V,G.IsIndepSet S→3*S.ncard≤Fintype.card V) :
   ∃S:Set V,2*S.ncard=Fintype.card V ∧ 64*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  have tot:=Signature.total f univ
  rw[Finset.card_univ]at tot
  obtain ⟨z,hz,totalZ,cost⟩:=plan (fun i => ((univ:Finset V).filter (fun v=>f v=i)).card) tot.symm (Signature.indep_mass G (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) f map bound)
  obtain ⟨S,hs⟩:=Signature.realize f z hz
  have b:=Signature.edge_upper G (fun (i j:Fin 16)=>(43656308973125890960463311013818493338752056208263319583500750649426997961600:ℕ).testBit (16*i.val+j.val)) f map S
  simp_rw[hs]at b
  have card:=Signature.total f S; simp_rw[hs]at card
  refine ⟨S,?_,?_⟩
  · rw[Set.ncard_coe_finset,card];exact totalZ
  · have double:=le_trans (Nat.mul_le_mul_left 64 b) cost
    omega
end
end Signature.T4d
namespace Signature.T6
open Finset SimpleGraph
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 25000000 in
theorem plan {n:ℕ} (w:Fin 16→ℕ)(hm:(∑i,w i)=n)
  (cap:∀(p:Fin 16→Bool),(∀i j,p i=true→p j=true→(fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j=false)→3*(∑i,if p i then w i else 0)≤n) :
  ∃z:Fin 16→ℕ, (∀i,z i≤w i) ∧ 2*(∑i,z i)=n ∧ 54*(∑i,∑j,if (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*n^2 :=by
  let C:Fin 16→Fin 16→Bool := (fun (i j:Fin 16)=>match i.val with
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
  have ec : (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only [C]; funext i j; revert i j; decide +kernel
  rw[ec]at cap ⊢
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
    have a:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=11 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x11,x15] using a
  have r1 : 3*(x4 + x6 + x7 + x8 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=4 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x4,x6,x7,x8,x12] using a
  have r2 : 3*(x4 + x5 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=4 ∨ i.val=5 ∨ i.val=9 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x4,x5,x9,x10,x13,x14] using a
  have r3 : 3*(x4 + x5 + x7 + x9 + x13)≤n:=by
    have a:=cap (fun i=> decide (i.val=4 ∨ i.val=5 ∨ i.val=7 ∨ i.val=9 ∨ i.val=13)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x4,x5,x7,x9,x13] using a
  have r4 : 3*(x1 + x2 + x3 + x11 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=11 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x1,x2,x3,x11,x15] using a
  have r5 : 3*(x0 + x2 + x3 + x8 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=2 ∨ i.val=3 ∨ i.val=8 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x2,x3,x8,x12] using a
  have r6 : 3*(x0 + x1 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=9 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x9,x10,x13,x14] using a
  have r7 : 3*(x0 + x1 + x3 + x10 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=3 ∨ i.val=10 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x3,x10,x14] using a
  have r8 : 3*(x1 + x5 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=1 ∨ i.val=5 ∨ i.val=9 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x1,x5,x9,x10,x13,x14] using a
  have r9 : 3*(x2 + x3 + x6 + x8 + x11 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=3 ∨ i.val=6 ∨ i.val=8 ∨ i.val=11 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x6,x8,x11,x15] using a
  have r10 : 3*(x2 + x6 + x7 + x8 + x11 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=11 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x6,x7,x8,x11,x15] using a
  have r11 : 3*(x0 + x4 + x9 + x10 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=4 ∨ i.val=9 ∨ i.val=10 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x4,x9,x10,x12] using a
  have r12 : 3*(x1 + x5 + x11 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=1 ∨ i.val=5 ∨ i.val=11 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x1,x5,x11,x13,x14] using a
  have r13 : 3*(x2 + x3 + x6 + x8 + x12 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=3 ∨ i.val=6 ∨ i.val=8 ∨ i.val=12 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x6,x8,x12,x15] using a
  have r14 : 3*(x2 + x6 + x7 + x8 + x12 + x15)≤n:=by
    have a:=cap (fun i=> decide (i.val=2 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=12 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x6,x7,x8,x12,x15] using a
  have r15 : 3*(x0 + x4 + x9 + x10 + x13 + x14)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=4 ∨ i.val=9 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x4,x9,x10,x13,x14] using a
  have r16 : 3*(x0 + x1 + x2 + x3)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3] using a
  have r17 : 3*(x0 + x4 + x8 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=4 ∨ i.val=8 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x4,x8,x12] using a
  have r18 : 3*(x4 + x7 + x9 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=4 ∨ i.val=7 ∨ i.val=9 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x4,x7,x9,x12] using a
  have r19 : 3*(x0 + x3 + x10 + x12)≤n:=by
    have a:=cap (fun i=> decide (i.val=0 ∨ i.val=3 ∨ i.val=10 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x3,x10,x12] using a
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
  have capc: 3*x3≤2*(x2+x8+x3):=by linarith only [n6,v0,v1,v4,v5,v6,v7,v11,v12,v15,splitB,splitD,r18,r19]
  have capp: 3*(x2+x8)≤2*(x2+x8+x3):=by linarith only [n6,v0,v1,v4,v5,v6,v7,v11,v12,v15,splitB,splitD,r16,r17]
  by_cases mid:(x2+x8)≤x3
  · let z:Fin 16→ℕ:=![0,0,x2,x3,0,0,x2,x3,x8,0,0,x3,(x2+x8),0,0,x8]
    refine ⟨z,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp only [z,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact le_rfl
      · exact le_rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · change x2≤x6;exact le_of_eq v6.symm
      · change x3≤x7;exact le_of_eq v7.symm
      · exact le_rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · change x3≤x11;exact le_of_eq v11.symm
      · change (x2+x8)≤x12; linarith only [v12,mid]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · change x8≤x15;exact le_of_eq v15.symm
    · simp [z,Fin.sum_univ_succ]; linarith only [n6]
    · simp [z,C,Fin.sum_univ_succ]
      rw[n6]; nlinarith only [Nat.mul_le_mul_right (x2+x8+x3) capc]
  · have sb : x9+x10+x13+x14=2*x3:=by linarith only [splitB,splitD]
    let z:Fin 16→ℕ:=![(x2+x8),(x2+x8),0,0,(x2+x8),x3,0,0,0,x9,x10,0,0,x13,x14,0]
    refine ⟨z,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp only [z,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one]
      · change (x2+x8)≤x0;exact le_of_eq v0.symm
      · change (x2+x8)≤x1;exact le_of_eq v1.symm
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · change (x2+x8)≤x4;exact le_of_eq v4.symm
      · change x3≤x5; linarith only [v5,mid]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact le_rfl
      · exact le_rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact le_rfl
      · exact le_rfl
      · exact Nat.zero_le _
    · simp [z,Fin.sum_univ_succ]; linarith only [n6,sb]
    · simp [z,C,Fin.sum_univ_succ]
      rw[n6]; nlinarith only [Nat.mul_le_mul_right (x2+x8+x3) capp]
theorem graph {V:Type} [Fintype V] (G:SimpleGraph V)(f:V→Fin 16)
   (map:∀u v,G.Adj u v → (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) (f u) (f v)=true)
   (bound:∀S:Set V,G.IsIndepSet S→3*S.ncard≤Fintype.card V) :
   ∃S:Set V,2*S.ncard=Fintype.card V ∧ 54*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  have tot:=Signature.total f univ
  rw[Finset.card_univ]at tot
  obtain ⟨z,hz,totalZ,cost⟩:=plan (fun i => ((univ:Finset V).filter (fun v=>f v=i)).card) tot.symm (Signature.indep_mass G (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) f map bound)
  obtain ⟨S,hs⟩:=Signature.realize f z hz
  have b:=Signature.edge_upper G (fun (i j:Fin 16)=>(46166953008265949755005633367302109648359220050843359791310472320144469166304:ℕ).testBit (16*i.val+j.val)) f map S
  simp_rw[hs]at b
  have card:=Signature.total f S; simp_rw[hs]at card
  refine ⟨S,?_,?_⟩
  · rw[Set.ncard_coe_finset,card];exact totalZ
  · have double:=le_trans (Nat.mul_le_mul_left 54 b) cost
    omega
end
end Signature.T6
namespace Signature.T12
open Finset SimpleGraph
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 25000000 in
theorem plan {n:ℕ} (w:Fin 16→ℕ)(hm:(∑i,w i)=n)
  (cap:∀(p:Fin 16→Bool),(∀i j,p i=true→p j=true→(fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i j=false)→3*(∑i,if p i then w i else 0)≤n) :
  ∃z:Fin 16→ℕ, (∀i,z i≤w i) ∧ 2*(∑i,z i)=n ∧ 64*(∑i,∑j,if (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) i j then z i*z j else 0)≤2*n^2 :=by
  let C:Fin 16→Fin 16→Bool := (fun (i j:Fin 16)=>match i.val with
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
  have ec : (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val))=C:=by dsimp only [C]; funext i j; revert i j; decide +kernel
  rw[ec]at cap ⊢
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
    have h:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x8,x9] using h
  have r1:3*(x5+x6+x7+x8+x10+x11)≤n:=by
    have h:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=10 ∨ i.val=11)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x8,x10,x11] using h
  have r2:3*(x5+x6+x7+x9+x12)≤n:=by
    have h:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=9 ∨ i.val=12)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x7,x9,x12] using h
  have r3:3*(x5+x6+x10+x12+x13)≤n:=by
    have h:=cap (fun i=> decide (i.val=5 ∨ i.val=6 ∨ i.val=10 ∨ i.val=12 ∨ i.val=13)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x6,x10,x12,x13] using h
  have r4:3*(x5+x7+x9+x12+x14+x15)≤n:=by
    have h:=cap (fun i=> decide (i.val=5 ∨ i.val=7 ∨ i.val=9 ∨ i.val=12 ∨ i.val=14 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x5,x7,x9,x12,x14,x15] using h
  have r5:3*(x0+x1+x2+x3+x4)≤n:=by
    have h:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x4] using h
  have r6:3*(x0+x1+x2+x3+x14+x15)≤n:=by
    have h:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=14 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x3,x14,x15] using h
  have r7:3*(x0+x1+x2+x4+x13)≤n:=by
    have h:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=4 ∨ i.val=13)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x2,x4,x13] using h
  have r8:3*(x0+x1+x12+x13+x14)≤n:=by
    have h:=cap (fun i=> decide (i.val=0 ∨ i.val=1 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x1,x12,x13,x14] using h
  have r9:3*(x0+x2+x4+x10+x11+x13)≤n:=by
    have h:=cap (fun i=> decide (i.val=0 ∨ i.val=2 ∨ i.val=4 ∨ i.val=10 ∨ i.val=11 ∨ i.val=13)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x0,x2,x4,x10,x11,x13] using h
  have r10:3*(x1+x3+x9+x14+x15)≤n:=by
    have h:=cap (fun i=> decide (i.val=1 ∨ i.val=3 ∨ i.val=9 ∨ i.val=14 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x1,x3,x9,x14,x15] using h
  have r11:3*(x1+x9+x12+x14+x15)≤n:=by
    have h:=cap (fun i=> decide (i.val=1 ∨ i.val=9 ∨ i.val=12 ∨ i.val=14 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x1,x9,x12,x14,x15] using h
  have r12:3*(x2+x3+x4+x8+x11)≤n:=by
    have h:=cap (fun i=> decide (i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=8 ∨ i.val=11)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x2,x3,x4,x8,x11] using h
  have r13:3*(x3+x7+x8+x9+x15)≤n:=by
    have h:=cap (fun i=> decide (i.val=3 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=15)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x3,x7,x8,x9,x15] using h
  have r14:3*(x4+x6+x8+x10+x11)≤n:=by
    have h:=cap (fun i=> decide (i.val=4 ∨ i.val=6 ∨ i.val=8 ∨ i.val=10 ∨ i.val=11)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x4,x6,x8,x10,x11] using h
  have r15:3*(x4+x6+x10+x11+x13)≤n:=by
    have h:=cap (fun i=> decide (i.val=4 ∨ i.val=6 ∨ i.val=10 ∨ i.val=11 ∨ i.val=13)) (by dsimp only [C]; decide +kernel)
    simpa [Fin.sum_univ_succ,Nat.add_assoc,x4,x6,x10,x11,x13] using h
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
   (bound:∀S:Set V,G.IsIndepSet S→3*S.ncard≤Fintype.card V) :
   ∃S:Set V,2*S.ncard=Fintype.card V ∧ 64*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  have tot:=Signature.total f univ
  rw[Finset.card_univ]at tot
  obtain ⟨z,hz,totalZ,cost⟩:=plan (fun i => ((univ:Finset V).filter (fun v=>f v=i)).card) tot.symm (Signature.indep_mass G (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) f map bound)
  obtain ⟨S,hs⟩:=Signature.realize f z hz
  have b:=Signature.edge_upper G (fun (i j:Fin 16)=>(20043204996196105491053955636351157292944872361378418153177914209917690971104:ℕ).testBit (16*i.val+j.val)) f map S
  simp_rw[hs]at b
  have card:=Signature.total f S; simp_rw[hs]at card
  refine ⟨S,?_,?_⟩
  · rw[Set.ncard_coe_finset,card];exact totalZ
  · have double:=le_trans (Nat.mul_le_mul_left 64 b) cost
    omega
end
end Signature.T12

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
  · exact hbig V G hn lo hi ind sq pent pair ncol cut sat low big bad
  · have cap (I:Set V)(hI:G.IsIndepSet I):3*I.ncard≤Fintype.card V:=le_of_not_gt fun h=>big ⟨I,hI,h⟩
    apply hsmall V G hn lo hi ind sq pent pair ncol cut sat low cap _ _ _ bad
    · rintro ⟨f,map⟩
      obtain ⟨S,hs,cost⟩:=Signature.T4d.graph G f map cap
      have h:=bad S (by omega)
      omega
    · rintro ⟨f,map⟩
      obtain ⟨S,hs,cost⟩:=Signature.T6.graph G f map cap
      have h:=bad S (by omega)
      omega
    · rintro ⟨f,map⟩
      obtain ⟨S,hs,cost⟩:=Signature.T12.graph G f map cap
      have h:=bad S (by omega)
      omega
end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1
