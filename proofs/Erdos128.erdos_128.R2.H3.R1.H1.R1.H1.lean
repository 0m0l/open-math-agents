import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A sparse half at the one-third minimum-degree boundary
A three-colourable triangle-free graph of arbitrary finite order n and minimum degree at least n/3 has
a floor(n/2)-set spanning at most n²/50 edges. The proof constructs a triangle-free ordinal
supergraph, proves a circular-window estimate for its small six-cycle components, and
treats a large component by two-colour selectors or induction after peeling a balanced slice.
It uses the merged R2 high-independence theorem. The circular argument is informed by the
ordered-neighbour method of Bedenknecht–Mota–Reiher–Schacht, and the high-independence
regime by Razborov's sparse-half bound. This proves an exact subcase, not the general
Erdős sparse-half conjecture. -/

/- # Exact saturation of a shortest colored cycle by a minimum-degree graph -/
namespace SparseSix
open Finset
theorem degree_saturation {V : Type} [Fintype V] (k : ℕ) (w : V→ℚ)
    (wpos : ∀u,0 < w u) (wmass : ∑u,w u=1) (b : V→Fin (3*k)→ℚ)
    (row_cap : ∀u,∑i,b u i ≤ k) (col_floor : ∀i,1/3≤∑u,w u*b u i) :
    (∀u,∑i,b u i=k) ∧ (∀i,∑u,w u*b u i=1/3) := by
  let row (u : V) := ∑i,b u i
  let col (i : Fin (3*k)) := ∑u,w u*b u i
  have dbl : ∑i,col i=∑u,w u*row u := by
    dsimp [row,col];rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
  have upper : ∑i,col i ≤ k := calc
    _ = ∑u,w u*row u := dbl
    _ ≤ ∑u,w u*k := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (row_cap u) (wpos u).le
    _ = k := by rw [←Finset.sum_mul,wmass,one_mul]
  have co : ∑_i : Fin (3*k),(1/3:ℚ)=k := by simp;ring
  have total : ∑i,col i=k := le_antisymm upper (co ▸ Finset.sum_le_sum (fun i _ => col_floor i))
  have z1 : ∑u,w u*((k:ℚ)-row u)=0 := by
    simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul,wmass,one_mul,←dbl,total,sub_self]
  have z2 : ∑i,(col i-1/3)=0 := by rw [sum_sub_distrib,co,total,sub_self]
  constructor
  · intro u
    have le := Finset.single_le_sum (f:=fun a=>w a*((k:ℚ)-row a))
      (fun a _ => mul_nonneg (wpos a).le (sub_nonneg.mpr (row_cap a))) (Finset.mem_univ u)
    rw [z1] at le
    have h : (k:ℚ)-row u ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge le) (mul_pos (wpos u) h)
    exact (row_cap u).antisymm (sub_nonpos.mp h)
  · intro i
    have le := Finset.single_le_sum (f:=fun i=>col i-1/3)
      (fun q _ => sub_nonneg.mpr (col_floor q)) (Finset.mem_univ i)
    rw [z2] at le
    exact (sub_nonpos.mp le).antisymm (col_floor i)

/-- Permuting a periodic cyclic window does not change its sum. -/
theorem sum_period_shift (f : ℕ→ℚ) (n r : ℕ) (per : ∀i,f (n+i)=f i) :
    ∑i∈range n,f (r+i) = ∑ i∈range n,f i := by
  have a:=sum_range_add f r n
  have b:=sum_range_add f n r
  rw [Nat.add_comm r n] at a
  simp only [per] at b
  linarith only [a,b]
/-- In a repeated oriented palette, after shifting to the color of a fixed
vertex, its own-color slot is forbidden and at most one of the other two slots
can be a neighbor. This yields the k bound for any properly colored triangle-
free cyclic witness of length 3k. -/
theorem matching_cap (f : ℕ→ℚ) (k r : ℕ)
    (per : ∀i,f (3*k+i)=f i) (triple : ∀j < k,
      f (r+3*j)+f (r+3*j+1)+f (r+3*j+2) ≤ 1) :
    ∑i∈range (3*k),f i ≤ k := by
  rw [←sum_period_shift f (3*k) r per]
  have h (m : ℕ) : m ≤ k → ∑i∈range (3*m),f (r+i) ≤ m := by
    induction m with
    | zero => intro _;simp
    | succ m ih =>
      intro hm;have hm' : m < k := by omega
      have hh:=ih hm'.le
      rw [show 3*(m+1)=3*m+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
      simp only [←Nat.add_assoc]
      push_cast;linarith only [hh,triple m hm']
  exact h k le_rfl
end SparseSix

/- # Shortest directed closed walks are chordless, in a periodic indexing -/
namespace SparseSix
variable {V : Type}
def HasWalk (R : V→V→Prop) (n : ℕ) : Prop :=
  ∃ x : ℕ→V, x n=x 0 ∧ ∀t < n,R (x t) (x (t+1))

theorem lift_walk (R : V→V→Prop) (n : ℕ) (hn : 0 < n) (walk : HasWalk R n) :
    ∃ w : ℕ→V, (∀i,w (n+i)=w i) ∧ (∀i,R (w i) (w (i+1))) := by
  obtain ⟨x,xe,xr⟩:=walk
  refine ⟨fun i=>x (i%n),?_,?_⟩
  · intro i;simp
  · intro i
    have h := Nat.mod_lt i hn
    by_cases H : i%n+1=n
    · have h' : (i+1)%n=0 := by rw [←Nat.mod_add_mod i n 1,H,Nat.mod_self]
      simpa only [H,h',xe] using xr (i%n) h
    · have h' : (i+1)%n=i%n+1 := by rw [←Nat.mod_add_mod i n 1]; exact Nat.mod_eq_of_lt (by omega)
      simpa only [h'] using xr (i%n) h

theorem no_shortcut (R : V→V→Prop) (n : ℕ) (minim : ∀ l,0 < l→l < n→¬HasWalk R l)
    (w : ℕ→V) (per : ∀i,w (n+i)=w i) (edge : ∀i,R (w i) (w (i+1)))
    (i d : ℕ) (h2 : 2 ≤ d) (hn : d ≤ n) : ¬R (w i) (w (i+d)) := by
  intro chord
  let L:=n-d+1
  let x (t : ℕ) := if t=0 then w i else w (i+d+(t-1))
  have pos : 0 < L := by dsimp [L];omega
  apply minim L pos (by dsimp [L];omega)
  refine ⟨x,?_,?_⟩
  · have eq : i+d+(L-1)=n+i := by dsimp [L];omega
    simp [x,Nat.ne_of_gt pos,eq,per]
  · intro t _
    by_cases z : t=0
    · simpa [x,z] using chord
    · have eq : i+d+(t+1-1)=(i+d+(t-1))+1 := by omega
      simpa only [x,if_neg z,if_neg (Nat.succ_ne_zero t),eq] using edge (i+d+(t-1))

theorem long_chord_absent (R A : V→V→Prop) (orient : ∀u v,A u v→R u v∨R v u)
    (n : ℕ) (minim : ∀ l,0 < l→l < n→¬HasWalk R l)
    (w : ℕ→V) (per : ∀i,w (n+i)=w i) (edge : ∀i,R (w i) (w (i+1)))
    (i d : ℕ) (hd : 2 ≤ d) (hu : d+2 ≤ n) : ¬A (w i) (w (i+d)) := by
  intro e
  rcases orient _ _ e with e|e
  · exact no_shortcut R n minim w per edge i d hd (by omega) e
  · have neg:=no_shortcut R n minim w per edge (i+d) (n-d) (by omega) (by omega)
    rw [show i+d+(n-d)=n+i by omega,per] at neg
    exact neg e
end SparseSix

/- # A shortest cyclically oriented cycle in a minimum-one-third graph has
six vertices, and every vertex hits exactly two positions of that cycle. -/
namespace SparseSix
open Finset
variable {V : Type} (A : V→V→Prop) [DecidableRel A] (c : V→Fin 3)
def Dir (x y : V) : Prop := A x y ∧ c y=c x+1

omit [DecidableRel A] in
theorem color_period (w : ℕ→V) (edge : ∀i, Dir A c (w i) (w (i+1))) (t : ℕ) :
    c (w (t+3))=c (w t) := by
  rw [(edge (t+2)).2,(edge (t+1)).2,(edge t).2]
  exact (by decide : ∀i : Fin 3,i+1+1+1=i) _
theorem matching_row (proper : ∀x y,A x y→c x≠c y)
    (tri : ∀x y z,A x y→A x z→A y z→False) (w : ℕ→V) (k : ℕ)
    (per : ∀j,w (3*k+j)=w j) (edge : ∀i,Dir A c (w i) (w (i+1))) (u : V) :
    (∑j : Fin (3*k), if A u (w j) then (1:ℚ) else 0) ≤ k := by
  obtain ⟨r,hr⟩ : ∃r : ℕ,c (w r)=c u := by
    rcases (by decide : ∀i j : Fin 3,i=j∨i+1=j∨i+1+1=j) (c (w 0)) (c u) with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,(edge 0).2.trans h⟩
    · exact ⟨2,by rw [(edge 1).2,(edge 0).2];exact h⟩
  have pal (j) : c (w (r+3*j))=c u := by
    induction j with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using hr
    | succ j ih => rw [show r+3*(j+1)=r+3*j+3 by omega,color_period A c w edge,ih]
  rw [Fin.sum_univ_eq_sum_range (fun j=>if A u (w j) then (1:ℚ) else 0)]
  apply matching_cap (fun j=>if A u (w j) then (1:ℚ) else 0) k r
  · intro i;rw [per]
  · intro j _
    have non : ¬A u (w (r+3*j)) := fun e => proper _ _ e (pal j).symm
    have other : ¬(A u (w (r+3*j+1)) ∧ A u (w (r+3*j+2))) :=
      fun h=>tri _ _ _ h.1 h.2 (edge (r+3*j+1)).1
    rw [if_neg non]
    by_cases h : A u (w (r+3*j+1))
    · have h' : ¬A u (w (r+3*j+2)) := fun e=>other ⟨h,e⟩
      rw [if_pos h,if_neg h'];norm_num
    · rw [if_neg h];split_ifs <;> norm_num

theorem shortest_row (proper : ∀x y,A x y→c x≠c y) (sym : ∀x y,A x y→A y x)
    (w : ℕ→V) (k : ℕ) (hk : 0 < k) (per : ∀j,w (3*k+j)=w j)
    (edge : ∀i,Dir A c (w i) (w (i+1))) (minimal : ∀l,0 < l→l < 3*k→¬HasWalk (Dir A c) l) :
    (∑j : Fin (3*k), if A (w 0) (w j) then (1:ℚ) else 0) ≤ 2 := by
  have orient : ∀x y,A x y→Dir A c x y ∨ Dir A c y x := by
    intro x y he
    have case3 := (by decide : ∀ i j : Fin 3,i≠j→j=i+1∨i=j+1) _ _ (proper _ _ he)
    exact case3.imp (fun h=>⟨he,h⟩) (fun h=>⟨sym _ _ he,h⟩)
  let a : Fin (3*k) := ⟨1,by omega⟩
  let b : Fin (3*k) := ⟨3*k-1,by omega⟩
  have h (j : Fin (3*k)) : A (w 0) (w j) → j=a ∨ j=b := by
    intro e
    by_cases h0 : j.val=0
    · rw [h0] at e;exact False.elim (proper _ _ e rfl)
    by_cases h1 : j.val=1
    · exact Or.inl (Fin.ext h1)
    by_cases hl : j.val=3*k-1
    · exact Or.inr (Fin.ext hl)
    have no:=long_chord_absent (Dir A c) A orient (3*k) minimal w per edge 0 j.val (by omega) (by omega)
    simp only [zero_add] at no;contradiction
  have hh (j : Fin (3*k)) : (if A (w 0) (w j) then (1:ℚ) else 0)≤
      (if j=a then 1 else 0)+(if j=b then 1 else 0) := by
    by_cases he : A (w 0) (w j)
    · rw [if_pos he]
      rcases h j he with hx|hx <;> rw [if_pos hx] <;> split_ifs <;> norm_num
    · simp [he];split_ifs <;> norm_num
  have H := Finset.sum_le_sum (s:=Finset.univ) fun j _=>hh j
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,show (1:ℚ)+1=2 by norm_num] using H

theorem six_and_saturated [Fintype V] (weight : V→ℚ) (pos : ∀u,0 < weight u)
    (wm : ∑u,weight u=1) (proper : ∀x y,A x y→c x≠c y)
    (tri : ∀x y z,A x y→A x z→A y z→False) (sym : ∀x y,A x y→A y x)
    (deg : ∀y,1/3≤∑u,weight u*(if A u y then 1 else 0)) (w : ℕ→V) (k : ℕ) (hk : 0 < k)
    (per : ∀j,w (3*k+j)=w j) (edge : ∀i,Dir A c (w i) (w (i+1)))
    (minimal : ∀l,0 < l→l < 3*k→¬HasWalk (Dir A c) l) :
    k=2 ∧ (∀u,(∑j : Fin (3*k), if A u (w j) then (1:ℚ) else 0)=2) ∧
      (∀j : Fin (3*k), (∑u,weight u*(if A u (w j) then 1 else 0))=1/3) := by
  obtain ⟨rows,cols⟩ := degree_saturation k weight pos wm (fun u j=>if A u (w j) then 1 else 0)
    (matching_row A c proper tri w k per edge) (fun j=>deg (w j))
  have top:=shortest_row A c proper sym w k hk per edge minimal
  rw [rows] at top
  have htop : k ≤ 2 := by exact_mod_cast top
  have h1 : k≠1 := by
    intro h;subst k
    have p : w 3=w 0 := per 0
    have e:= (edge 2).1
    rw [show 2+1=3 by decide,p] at e
    exact tri _ _ _ (edge 0).1 (sym _ _ e) (edge 1).1
  have h2 : k=2 := by omega
  exact ⟨h2,fun u=>(rows u).trans (by rw [h2];norm_num),cols⟩
end SparseSix

/- # The 12 rooted neighborhood types and their allowed transitions -/
namespace SparseSix
def root (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def seedColor (i : Fin 6) : Fin 3 := Fin.ofNat 3 i.val
def roleMask (i : Fin 3) (r : Fin 4) : Finset (Fin 6) :=
  let v:=root i
  match r.val with
  | 0 => {v+1,v+4}
  | 1 => {v-1,v+1}
  | 2 => {v+2,v+4}
  | _ => {v-1,v+2}
def layer (r : Fin 4) : Fin 3 := if r=0 then 0 else if r=3 then 2 else 1
def markedCenter (i : Fin 3) (r : Fin 4) : Fin 6 := if r=1 then root i else root i+3
set_option maxHeartbeats 0 in
theorem finite_type : ∀ (i : Fin 3) (s : Finset (Fin 6)), s.card=2 →
    (∀ v∈s,seedColor v≠i) → (∀ v∈s,v+1∉s) → ∃ r : Fin 4,s=roleMask i r := by decide +kernel
set_option maxHeartbeats 0 in
theorem finite_order : ∀ (i : Fin 3) (r s : Fin 4), Disjoint (roleMask i r) (roleMask (i+1) s) →
    layer r ≤ layer s := by decide +kernel
set_option maxHeartbeats 0 in
theorem middle_neighbors : ∀ (i j : Fin 3) (r s : Fin 4), i≠j → layer r=1 →
    Disjoint (roleMask i r) (roleMask j s) → markedCenter i r∈roleMask j s := by decide +kernel
set_option maxHeartbeats 0 in
theorem matching_graph : ∀ (i : Fin 3) (r s : Fin 4), layer r=1 → layer s=1 →
    (Disjoint (roleMask i r) (roleMask (i+1) s) ↔
      (markedCenter (i+1) s = markedCenter i r+1 ∨ markedCenter i r = markedCenter (i+1) s+1)) := by decide +kernel

section Graph
variable {V : Type} (A : V→V→Prop) [DecidableRel A] (c : V→Fin 3) (w : Fin 6→V)
def marks (u : V) := Finset.univ.filter fun k=>A u (w k)
@[simp] theorem mem_marks (u : V) (k : Fin 6) : k∈marks A w u ↔ A u (w k) := by simp [marks]
theorem roles_exist (proper : ∀ u v,A u v→c u≠c v)
    (tri : ∀ x y z,A x y→A x z→A y z→False) (wc : ∀ k,c (w k)=seedColor k)
    (cycle : ∀ k,A (w k) (w (k+1))) (two : ∀ u,(marks A w u).card=2) :
    ∃ r : V→Fin 4, ∀ u,marks A w u=roleMask (c u) (r u) := by
  classical
  have h (u : V) : ∃ r : Fin 4,marks A w u=roleMask (c u) r := by
    apply finite_type _ _ (two u)
    · intro v hv;have H:=proper u (w v) ((mem_marks _ _ _ _).mp hv)
      simpa only [wc,ne_eq,eq_comm] using H
    · intro v hv hnext
      exact tri u (w v) (w (v+1)) ((mem_marks _ _ _ _).mp hv) ((mem_marks _ _ _ _).mp hnext) (cycle v)
  exact ⟨fun u=>Classical.choose (h u),fun u=>Classical.choose_spec (h u)⟩
theorem masks_of_edge (tri : ∀ x y z,A x y→A x z→A y z→False) {u v : V} (uv : A u v) :
    Disjoint (marks A w u) (marks A w v) := by
  refine Finset.disjoint_left.mpr ?_
  intro k hk hk'
  exact tri u v (w k) uv ((mem_marks _ _ _ _).mp hk) ((mem_marks _ _ _ _).mp hk')
theorem edge_order (tri : ∀ x y z,A x y→A x z→A y z→False)
    (r : V→Fin 4) (hr : ∀ u,marks A w u=roleMask (c u) (r u)) {u v : V}
    (next : c v=c u+1) (adj : A u v) : layer (r u) ≤ layer (r v) := by
  have h := masks_of_edge A w tri adj
  rw [hr,hr,next] at h
  exact finite_order _ _ _ h
theorem mid_dominated (proper : ∀ u v,A u v→c u≠c v) (tri : ∀ x y z,A x y→A x z→A y z→False)
    (sym : ∀ u v,A u v→A v u) (r : V→Fin 4) (hr : ∀ u,marks A w u=roleMask (c u) (r u))
    {u : V} (hm : layer (r u)=1) (v : V) (uv : A u v) : A (w (markedCenter (c u) (r u))) v := by
  have h := masks_of_edge A w tri uv
  rw [hr,hr] at h
  apply sym
  apply (mem_marks A w v _).mp
  rw [hr]
  exact middle_neighbors _ _ _ _ (proper u v uv) hm h
end Graph
end SparseSix

/- # Six-cycle extraction inside an arbitrary induced subgraph

Minimum degrees and the resulting saturation are measured in the full graph,
so this lemma remains valid after restricting the search for cycles. -/
namespace SparseSix
variable {V : Type} (A : V→V→Prop) (c : V→Fin 3)
theorem three_divides_period (w : ℕ→V) (n : ℕ)
    (per : ∀j,w (n+j)=w j) (edge : ∀i, Dir A c (w i) (w (i+1))) : ∃ k,n=3*k := by
  have pal (j) : c (w (3*j))=c (w 0) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [show 3*(j+1)=3*j+3 by omega,color_period A c w edge,ih]
  have h0 : c (w n)=c (w 0) := congrArg c (by simpa only [Nat.add_zero] using per 0)
  let k:=n/3
  have alt : n=3*k ∨ n=3*k+1 ∨ n=3*k+2 := by dsimp [k];omega
  rcases alt with h|h|h
  · exact ⟨k,h⟩
  · rw [h,(edge (3*k)).2,pal] at h0
    exact False.elim ((by decide : ∀x:Fin 3,x+1≠x) _ h0)
  · rw [h,(edge (3*k+1)).2,(edge (3*k)).2,pal] at h0
    exact False.elim ((by decide : ∀x:Fin 3,x+1+1≠x) _ h0)

theorem relative_seed [Fintype V] [DecidableRel A] (weight : V→ℚ) (pos : ∀u,0 < weight u)
    (wm : ∑u,weight u=1) (proper : ∀x y,A x y→c x≠c y)
    (tri : ∀x y z,A x y→A x z→A y z→False) (sym : ∀x y,A x y→A y x)
    (deg : ∀y,1/3≤∑u,weight u*(if A u y then 1 else 0))
    (W : V→Prop)
    (cycle : ∃n,0 < n ∧ HasWalk (Dir (fun x y=>A x y∧W x∧W y) c) n) :
    ∃w : ℕ→V, (∀i,W (w i)) ∧ (∀i,w (6+i)=w i) ∧ (∀i,Dir A c (w i) (w (i+1))) ∧
      (∀u,(∑j : Fin 6, if A u (w j) then (1:ℚ) else 0)=2) ∧
      (∀j : Fin 6, (∑u,weight u*(if A u (w j) then 1 else 0))=1/3) := by
  classical
  let B (x y : V) := A x y∧W x∧W y
  have chooseN : ∃n, (0 < n ∧ HasWalk (Dir B c) n) ∧
      ∀l,0 < l→l < n→¬HasWalk (Dir B c) l := by
    refine ⟨Nat.find cycle,Nat.find_spec cycle,?_⟩
    intro l hl lt h;exact (Nat.find_min cycle lt) ⟨hl,h⟩
  obtain ⟨n,⟨hn,cycleN⟩,minimal⟩:=chooseN
  obtain ⟨w,per,edgeB⟩:=lift_walk (Dir B c) n hn cycleN
  have edge (i) : Dir A c (w i) (w (i+1)) := ⟨(edgeB i).1.1,(edgeB i).2⟩
  have good (i) : W (w i) := (edgeB i).1.2.1
  obtain ⟨k,hnk⟩:=three_divides_period A c w n per edge
  subst n
  have hk : 0 < k := by omega
  have properB : ∀x y,B x y→c x≠c y := fun x y h=>proper x y h.1
  have symB : ∀x y,B x y→B y x := fun x y h=>⟨sym x y h.1,h.2.2,h.2.1⟩
  have bound:=shortest_row B c properB symB w k hk per edgeB minimal
  have chance (i : Fin (3*k)) : B (w 0) (w i)↔A (w 0) (w i) := by simp [B,good]
  simp only [chance] at bound
  obtain ⟨rows,cols⟩:=degree_saturation k weight pos wm (fun u j=>if A u (w j) then 1 else 0)
    (matching_row A c proper tri w k per edge) (fun j=>deg (w j))
  rw [rows] at bound
  have htop : k ≤ 2 := by exact_mod_cast bound
  have h1 : k≠1 := by
    intro h;subst k
    have e:=(edge 2).1
    rw [show 2+1=3 by decide,show w 3=w 0 from per 0] at e
    exact tri _ _ _ (edge 0).1 (sym _ _ e) (edge 1).1
  have h2 : k=2 := by omega
  subst k
  exact ⟨w,good,per,edge,by simpa using rows,cols⟩
end SparseSix

/- # The three ordered zones of a shortest six-cycle, with all six middle
parts present and all their internal edges compatible with the cycle. -/
namespace SparseSix
def nameColor (a b : Fin 3) : Fin 3 := b-a
def palette (i : Fin 3) : ℕ→Fin 3
  | 0 => i
  | t+1 => palette i t+1
theorem name_inj : ∀a b c : Fin 3,nameColor a b=nameColor a c → b=c := by decide
theorem name_next : ∀a b : Fin 3,nameColor a (b+1)=nameColor a b+1 := by decide
theorem palette_correct : ∀ (a : Fin 3) (i : Fin 6),nameColor a (palette a i.val)=seedColor i := by decide
theorem finite_seed_role : ∀ (i : Fin 6) (r : Fin 4),
    i-1∈roleMask (seedColor i) r → i+1∈roleMask (seedColor i) r →
    layer r=1 ∧ markedCenter (seedColor i) r=i := by decide
theorem finite_mid_color : ∀ (i : Fin 3) (r : Fin 4),layer r=1 → seedColor (markedCenter i r)=i := by decide

variable {V : Type} (A : V→V→Prop) (c : V→Fin 3)
structure MiddleBlock (S : V→Prop) : Prop where
  data : ∃ (shift : Fin 3) (point : V→Fin 6) (w : Fin 6→V),
    (∀j,S (w j) ∧ point (w j)=j) ∧
    (∀v,S v→seedColor (point v)=nameColor shift (c v)) ∧
    (∀j,A (w j) (w (j+1))) ∧ (∀u v,S u→S v→Dir A c u v→point v=point u+1 ∨ point u=point v+1)

theorem cycle_partition [Fintype V] [DecidableRel A] (weight : V→ℚ) (pos : ∀u,0 < weight u)
    (wm : ∑u,weight u=1) (proper : ∀x y,A x y→c x≠c y)
    (tri : ∀x y z,A x y→A x z→A y z→False) (sym : ∀x y,A x y→A y x)
    (deg : ∀y,1/3≤∑u,weight u*(if A u y then 1 else 0))
    (W : V→Prop)
    (cycle : ∃n,0 < n ∧ HasWalk (Dir (fun x y=>A x y∧W x∧W y) c) n) :
    ∃ zone : V→Fin 3, (∀u v,Dir A c u v→zone u ≤ zone v) ∧ MiddleBlock A c (fun u=>W u ∧ zone u=1) := by
  obtain ⟨w,good,per,edge,num,_⟩:=relative_seed A c weight pos wm proper tri sym deg W cycle
  let base:=c (w 0)
  let col (u : V) := nameColor base (c u)
  let seed (j : Fin 6):=w j.val
  have P (t : ℕ) : c (w t)=palette base t := by
    induction t with
    | zero=>rfl
    | succ t ih=>rw [(edge t).2,ih];rfl
  have cols (j : Fin 6) : col (seed j)=seedColor j := by
    change nameColor base (c (w j.val))=seedColor j
    rw [P];exact palette_correct _ _
  have wr (j : Fin 6) : seed (j+1)=w (j.val+1) := by
    fin_cases j <;> first | rfl | exact (per 0).symm
  have Wedge (j : Fin 6) : A (seed j) (seed (j+1)) := by rw [wr]; exact (edge j.val).1
  have hcard (u : V) : (marks A seed u).card=2 := by
    have H := num u
    have eq : ((marks A seed u).card:ℚ)=∑ j : Fin 6, if A u (seed j) then (1:ℚ) else 0 := by
      simp only [marks,Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl;intro j _;split_ifs <;> simp
    have hQ : ((marks A seed u).card:ℚ)=2 := eq.trans H
    exact_mod_cast hQ
  have prep : ∀x y,A x y→col x≠col y := fun x y h e=>proper _ _ h (name_inj base _ _ e)
  obtain ⟨r,hr⟩:=roles_exist A col seed prep tri cols Wedge hcard
  let center (v : V):=markedCenter (col v) (r v)
  have ws (j : Fin 6) : layer (r (seed j))=1 ∧ center (seed j)=j := by
    have ji := (by decide : ∀j:Fin 6,j-1+1=j) j
    have nj : A (seed j) (seed (j-1)) := sym _ _ (by simpa only [ji] using Wedge (j-1))
    have ha := (mem_marks A seed (seed j) (j-1)).mpr nj
    have hb := (mem_marks A seed (seed j) (j+1)).mpr (Wedge j)
    rw [hr,cols] at ha hb
    simpa only [center,cols] using finite_seed_role j _ ha hb
  have order (u v) (h:Dir A c u v) : layer (r u) ≤ layer (r v) := by
    apply edge_order A col seed tri r hr _ h.1
    dsimp [col];rw [h.2,name_next]
  refine ⟨fun u=>layer (r u),order,⟨base,center,seed,?_,?_,Wedge,?_⟩⟩
  · intro j;exact ⟨⟨good j.val,(ws j).1⟩,(ws j).2⟩
  · intro v hv;exact finite_mid_color _ _ hv.2
  · intro u v hu hv h
    have co : col v=col u+1 := by dsimp [col];rw [h.2,name_next]
    have dis:=masks_of_edge A seed tri h.1
    rw [hr,hr,co] at dis
    have match' := (matching_graph (col u) (r u) (r v) hu.2 hv.2).mp dis
    simpa only [center,co] using match'
end SparseSix

/- # Ordered decompositions into singleton and six-cycle blocks -/
namespace SparseSix
variable {V : Type} [DecidableEq V]
inductive Decomp (R : V→V→Prop) (ok : Finset V→Prop) : Finset V → Prop
  | atom {S} : ok S → Decomp R ok S
  | join {S T} : Decomp R ok S → Decomp R ok T → Disjoint S T →
      (∀x∈T,∀y∈S,¬R x y) → Decomp R ok (S∪T)

omit [DecidableEq V] in
theorem source_or_cycle (R : V→V→Prop) (W:Finset V) (ne:W.Nonempty) :
    (∃x∈W,∀y∈W,¬R y x) ∨ ∃n,0 < n ∧ HasWalk (fun x y=>R x y ∧ x∈W ∧ y∈W) n := by
  classical
  by_cases h : ∃x∈W,∀y∈W,¬R y x
  · exact Or.inl h
  right
  push Not at h
  let p (x:W) : W := ⟨(h x x.property).choose, (h x x.property).choose_spec.1⟩
  have pred (x:W) : R (p x) x := (h x x.property).choose_spec.2
  obtain ⟨o,ho⟩:=ne
  let f : ℕ→W:=Nat.rec ⟨o,ho⟩ (fun _ x=>p x)
  obtain ⟨a,b,ab,eq⟩:=Finite.exists_ne_map_eq_of_infinite f
  have witness : ∃i j,i < j ∧ f i=f j := by
    rcases lt_or_gt_of_ne ab with l|l
    · exact ⟨a,b,l,eq⟩
    · exact ⟨b,a,l,eq.symm⟩
  obtain ⟨i,j,ij,eq⟩:=witness
  refine ⟨j-i,by omega,fun t=>(f (j-t)).val,?_,?_⟩
  · simpa only [show j-(j-i)=i by omega,Nat.sub_zero] using congrArg Subtype.val eq
  · intro t ht
    have e : j-t=(j-(t+1))+1 := by omega
    have r : R (f (j-t)).val (f (j-(t+1))).val := by
      conv_lhs => rw [e]
      exact pred _
    exact ⟨r,(f _).property,(f _).property⟩

theorem ordered_pieces [Fintype V] (A : V→V→Prop) [DecidableRel A] (c : V→Fin 3)
    (weight : V→ℚ) (pos : ∀u,0 < weight u) (wm : ∑u,weight u=1)
    (proper : ∀x y,A x y→c x≠c y)
    (tri : ∀x y z,A x y→A x z→A y z→False) (sym : ∀x y,A x y→A y x)
    (deg : ∀y,1/3≤∑u,weight u*(if A u y then 1 else 0)) (W : Finset V) :
    Decomp (Dir A c) (fun S=>S.card ≤ 1 ∨ MiddleBlock A c (·∈S)) W := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with h|ne
    · subst W; exact .atom (Or.inl (by simp))
    rcases source_or_cycle (Dir A c) W ne with ⟨x,hx,src⟩|⟨n,np,w,cl,edges⟩
    · have h := Decomp.join (R:=Dir A c) (ok:=fun S=>S.card ≤ 1 ∨ MiddleBlock A c (·∈S))
          (S:={x}) (T:=W.erase x) (.atom (Or.inl (by simp))) (ih _ (Finset.erase_ssubset hx))
          (by simp) (by intro u hu v hv;simp only [Finset.mem_singleton] at hv;subst v
                        exact src u (Finset.mem_of_mem_erase hu))
      simpa only [Finset.singleton_union,Finset.insert_erase hx] using h
    · have cyc : ∃n,0 < n ∧ HasWalk (Dir (fun x y=>A x y∧x∈W∧y∈W) c) n := by
        refine ⟨n,np,w,cl,?_⟩
        intro t ht;obtain ⟨r,hx,hy⟩:=edges t ht;exact ⟨⟨r.1,hx,hy⟩,r.2⟩
      obtain ⟨z,ord,middle⟩:=cycle_partition A c weight pos wm proper tri sym deg (·∈W) cyc
      let F (i:Fin 3) := W.filter (fun v=>z v=i)
      have mem (i:Fin 3) (v:V) : v∈F i ↔ v∈W ∧ z v=i := Finset.mem_filter
      obtain ⟨s,pt,wit,present,colors,gap,inside⟩:=middle.data
      have mid : MiddleBlock A c (·∈F 1) := ⟨s,pt,wit,
        fun j=>⟨(mem _ _).mpr (present j).1,(present j).2⟩,
        fun v hv=>colors v ((mem _ _).mp hv),gap,
        fun u v hu hv=>inside u v ((mem _ _).mp hu) ((mem _ _).mp hv)⟩
      have sub (i:Fin 3) (hi:i≠1) : F i ⊂ W := Finset.filter_ssubset.mpr
        ⟨wit 0,(present 0).1.1,fun e=>hi (e.symm.trans (present 0).1.2)⟩
      have dis (i j:Fin 3) (neq:i≠j) : Disjoint (F i) (F j) := by
        apply Finset.disjoint_left.mpr
        intro v hv hw;exact neq (((mem _ _).mp hv).2.symm.trans ((mem _ _).mp hw).2)
      have rev (i j:Fin 3) (ij:i < j) : ∀v∈F j,∀u∈F i,¬Dir A c v u := by
        intro v hv u hu e
        have h := ord v u e
        rw [((mem _ _).mp hv).2,((mem _ _).mp hu).2] at h
        exact (not_le_of_gt ij) h
      have a:=ih _ (sub 0 (by decide))
      have b : Decomp (Dir A c) (fun S=>S.card ≤ 1 ∨ MiddleBlock A c (·∈S)) (F 1) := .atom (Or.inr mid)
      have d:=ih _ (sub 2 (by decide))
      have lm:=Decomp.join a b (dis 0 1 (by decide)) (rev 0 1 (by decide))
      have ds : Disjoint (F 0∪F 1) (F 2) := Finset.disjoint_union_left.mpr ⟨dis 0 2 (by decide),dis 1 2 (by decide)⟩
      have all:=Decomp.join lm d ds (by
        intro v hv u hu
        rcases Finset.mem_union.mp hu with hu|hu
        · exact rev 0 2 (by decide) v hv u hu
        · exact rev 1 2 (by decide) v hv u hu)
      have cover : F 0∪F 1∪F 2 = W := by
        ext u; simp only [Finset.mem_union,mem]
        have e : z u=0 ∨ z u=1 ∨ z u=2 := (by decide : ∀i:Fin 3,i=0∨i=1∨i=2) _
        tauto
      rwa [cover] at all
end SparseSix

/- # A finite ordinal layout, recording the vertex set of every block -/
namespace SparseSix
variable {V:Type} [DecidableEq V] (R : V→V→Prop) (ok:Finset V→Prop)
theorem phase_layout (W:Finset V) (D:Decomp R ok W) :
    ∃n:ℕ, ∃f:V→ℕ, (∀x∈W,f x < n) ∧ (∀x∈W,∀y∈W,R x y→f x ≤ f y) ∧
      (∀i < n,ok (W.filter (fun x=>f x=i))) := by
  classical
  induction D with
  | @atom S h =>
    refine ⟨1,fun _=>0,by simp,by simp,?_⟩
    intro i hi;have : i=0:=by omega
    simpa [this] using h
  | @join S T a b dis back ha hb =>
    obtain ⟨n,f,fn,fo,fok⟩:=ha
    obtain ⟨m,g,gm,go,gok⟩:=hb
    let l (x:V):=if x∈S then f x else n+g x
    have nl (x) (hx:x∈T) : x∉S := fun t=>Finset.disjoint_left.mp dis t hx
    have ls (x) (hx:x∈S) : l x=f x := if_pos hx
    have lt' (x) (hx:x∈T) : l x=n+g x := if_neg (nl _ hx)
    refine ⟨n+m,l,?_,?_,?_⟩
    · intro x h;rcases Finset.mem_union.mp h with h|h
      · rw [ls x h];have:=fn x h;omega
      · rw [lt' x h];have:=gm x h;omega
    · intro x hx y hy e
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · rw [ls _ hx,ls _ hy];exact fo x hx y hy e
      · rw [ls _ hx,lt' _ hy];have:=fn x hx;omega
      · exact False.elim (back x hx y hy e)
      · rw [lt' _ hx,lt' _ hy];exact Nat.add_le_add_left (go x hx y hy e) n
    · intro i hi
      by_cases low:i < n
      · have E : (S∪T).filter (fun x=>l x=i)=S.filter (fun x=>f x=i) := by
          ext x; simp only [Finset.mem_filter,Finset.mem_union]
          constructor
          · rintro ⟨hs|ht,e⟩
            · exact ⟨hs,(ls x hs).symm.trans e⟩
            · rw [lt' x ht] at e;omega
          · rintro ⟨hs,e⟩;exact ⟨Or.inl hs,(ls x hs).trans e⟩
        rw [E];exact fok i low
      · have E : (S∪T).filter (fun x=>l x=i)=T.filter (fun x=>g x=i-n) := by
          ext x; simp only [Finset.mem_filter,Finset.mem_union]
          constructor
          · rintro ⟨hs|ht,e⟩
            · rw [ls x hs] at e;have:=fn x hs;omega
            · rw [lt' x ht] at e;exact ⟨ht,by omega⟩
          · rintro ⟨ht,e⟩;refine ⟨Or.inr ht,?_⟩;rw [lt' x ht,e];omega
        rw [E];exact gok (i-n) (by omega)
end SparseSix

/- # The triangle-free ordinal supergraph, on the very same vertices -/
namespace SparseSix
variable {V:Type}
def ringAdj (i j:Fin 6) : Prop := j=i+1 ∨ i=j+1
instance decRing (i j:Fin 6) : Decidable (ringAdj i j) := inferInstanceAs (Decidable (j=i+1 ∨ i=j+1))
theorem ring_sym (i j:Fin 6) : ringAdj i j → ringAdj j i := Or.symm
theorem ring_tri : ∀i j k:Fin 6,ringAdj i j → ringAdj i k → ringAdj j k → False := by decide
theorem ring_color : ∀i j:Fin 6,ringAdj i j → seedColor i≠seedColor j := by decide
theorem next_unique : ∀a b:Fin 3,a≠b → b=a+1∨a=b+1 := by decide
theorem next_asym : ∀a b:Fin 3,b=a+1 → a≠b+1 := by decide
theorem next_neq : ∀a:Fin 3,a+1≠a := by decide
def ordinalAdj (f:V → ℕ) (tag:V → Fin 6) (cyc:ℕ → Prop) (c:V → Fin 3) (x y:V) : Prop :=
  (f x < f y ∧ c y=c x+1) ∨ (f y < f x ∧ c x=c y+1) ∨
    (f x=f y ∧ cyc (f x) ∧ ringAdj (tag x) (tag y))
theorem ordinal_sym (f:V → ℕ) (tag:V → Fin 6) (cyc:ℕ → Prop) (c:V → Fin 3) (x y:V) :
    ordinalAdj f tag cyc c x y  →  ordinalAdj f tag cyc c y x := by
  rintro (e|e|⟨h,hh,rr⟩)
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr ⟨h.symm,h ▸ hh,ring_sym _ _ rr⟩)
theorem ordinal_proper (f:V → ℕ) (tag:V → Fin 6) (cyc:ℕ → Prop) (c:V → Fin 3)
    (shift:ℕ → Fin 3) (col:∀v,cyc (f v) → seedColor (tag v)=nameColor (shift (f v)) (c v)) :
    ∀ x y,ordinalAdj f tag cyc c x y → c x≠c y := by
  intro x y e E
  obtain ⟨_,h⟩|⟨_,h⟩|⟨eq,h,adj⟩:=e
  · exact next_neq _ (h.symm.trans E.symm)
  · exact next_neq _ (h.symm.trans E)
  · have hh:=ring_color _ _ adj
    rw [col _ h,col _ (eq ▸ h),←eq,E] at hh
    exact hh rfl
theorem ordinal_forward (f:V → ℕ) (tag:V → Fin 6) (cyc:ℕ → Prop) (c:V → Fin 3) (x y:V)
    (e:Dir (ordinalAdj f tag cyc c) c x y) : f x ≤ f y := by
  rcases e.1 with h|h|h
  · exact h.1.le
  · exact False.elim (next_asym _ _ e.2 h.2)
  · exact h.1.le
theorem ordinal_internal (f:V → ℕ) (tag:V → Fin 6) (cyc:ℕ → Prop) (c:V → Fin 3) (x y:V)
    (eq:f x=f y) (e:ordinalAdj f tag cyc c x y) : ringAdj (tag x) (tag y) := by
  rcases e with h|h|h
  · exact False.elim ((ne_of_lt h.1) eq)
  · exact False.elim ((ne_of_gt h.1) eq)
  · exact h.2.2
theorem ordinal_triangle_free (f:V → ℕ) (tag:V → Fin 6) (cyc:ℕ → Prop) (c:V → Fin 3)
    (prop:∀x y,ordinalAdj f tag cyc c x y → c x≠c y) :
    ∀x y z,ordinalAdj f tag cyc c x y → ordinalAdj f tag cyc c x z → ordinalAdj f tag cyc c y z → False := by
  let B:=ordinalAdj f tag cyc c
  have oriented (x y z:V) (xy:B x y) (yz:B y z) (zx:B z x)
      (a:c y=c x+1) (b:c z=c y+1) (d:c x=c z+1) : False := by
    have leq:=ordinal_forward f tag cyc c
    have hxy:=leq x y ⟨xy,a⟩;have hyz:=leq y z ⟨yz,b⟩;have hzx:=leq z x ⟨zx,d⟩
    exact ring_tri _ _ _ (ordinal_internal f tag cyc c x y (by omega) xy)
      (ring_sym _ _ (ordinal_internal f tag cyc c z x (by omega) zx))
      (ordinal_internal f tag cyc c y z (by omega) yz)
  have orient3 : ∀a b d:Fin 3,a≠b → a≠d → b≠d → 
       (b=a+1∧d=b+1∧a=d+1)∨(d=a+1∧b=d+1∧a=b+1) := by
    intro a b d;fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
  intro x y z xy xz yz
  rcases orient3 _ _ _ (prop _ _ xy) (prop _ _ xz) (prop _ _ yz) with ⟨a,b,d⟩|⟨a,b,d⟩
  · exact oriented x y z xy yz (ordinal_sym _ _ _ _ _ _ xz) a b d
  · exact oriented x z y xz (ordinal_sym _ _ _ _ _ _ yz) (ordinal_sym _ _ _ _ _ _ xy) a b d

structure OrdinalDescription (A:V → V → Prop) (c:V → Fin 3) where
  phase : V → ℕ
  tag : V → Fin 6
  cyc : ℕ → Prop
  shift : ℕ → Fin 3
  col : ∀v,cyc (phase v) → seedColor (tag v)=nameColor (shift (phase v)) (c v)
  witness : ∀k,cyc k → ∃w:Fin 6 → V,(∀j,phase (w j)=k ∧ tag (w j)=j) ∧ (∀j,A (w j) (w (j+1)))
  includeEdge : ∀x y,A x y → ordinalAdj phase tag cyc c x y
  singletonPhase : ∀x y,phase x=phase y → ¬cyc (phase x) → x=y
end SparseSix

/- # Constructing the ordinal supergraph from the weighted minimum degree -/
namespace SparseSix
variable {V:Type} [Fintype V] [DecidableEq V]
theorem find_ordinal (A:V → V → Prop) [DecidableRel A] (c:V → Fin 3) (weight:V → ℚ)
    (pos:∀u,0 < weight u) (wm:∑u,weight u=1) (proper:∀x y,A x y → c x≠c y)
    (tri:∀x y z,A x y → A x z → A y z → False) (sym:∀x y,A x y → A y x)
    (deg:∀y,1/3≤∑u,weight u*(if A u y then 1 else 0)) : Nonempty (OrdinalDescription A c) := by
  classical
  have D:=ordered_pieces A c weight pos wm proper tri sym deg Finset.univ
  obtain ⟨n,f,ran,ord,blocks⟩:=phase_layout _ _ _ D
  let S (i:ℕ) := Finset.univ.filter (fun v=>f v=i)
  have mem (i:ℕ) (v:V) : v∈S i ↔ f v=i := by simp [S]
  let cyc (i:ℕ) := i < n ∧ MiddleBlock A c (·∈S i)
  have data (k:ℕ) (hk:cyc k) := hk.2.data
  let shift (k:ℕ) := if h:cyc k then (data k h).choose else 0
  let tags (k:ℕ) := if h:cyc k then (data k h).choose_spec.choose else (fun _=>0)
  let tag (v:V):=tags (f v) v
  have witnesses (k:ℕ) (h:cyc k) : ∃ w:Fin 6 → V,
      (∀j,w j∈S k ∧ tags k (w j)=j) ∧ (∀v,v∈S k → seedColor (tags k v)=nameColor (shift k) (c v)) ∧
        (∀j,A (w j) (w (j+1))) ∧ (∀u v,u∈S k → v∈S k → Dir A c u v → ringAdj (tags k v) (tags k u)) := by
    obtain ⟨w,ws,cc,ed,fw⟩:=(data k h).choose_spec.choose_spec
    refine ⟨w,?_,?_,ed,?_⟩
    · simpa only [tags,dif_pos h] using ws
    · simpa only [shift,tags,dif_pos h] using cc
    · intro u v hu hv de
      exact ring_sym _ _ (by simpa only [tags,dif_pos h,ringAdj] using fw u v hu hv de)
  have cols (v:V) (h:cyc (f v)) := (witnesses (f v) h).choose_spec.2.1 v ((mem _ _).mpr rfl)
  have forward (x y:V) (e:Dir A c x y) : ordinalAdj f tag cyc c x y := by
    have leq:=ord x (Finset.mem_univ _) y (Finset.mem_univ _) e
    rcases lt_or_eq_of_le leq with l|l
    · exact Or.inl ⟨l,e.2⟩
    · have range:=ran x (Finset.mem_univ _)
      have xm: x∈S (f x):=(mem _ _).mpr rfl
      have ym: y∈S (f x):=(mem _ _).mpr l.symm
      have cycX : cyc (f x) := by
        rcases blocks _ range with single|mb
        · have eq:=Finset.card_le_one.mp single x xm y ym
          exact False.elim (proper x y e.1 (congrArg c eq))
        · exact ⟨range,mb⟩
      have same := (witnesses _ cycX).choose_spec.2.2.2 x y xm ym e
      refine Or.inr (Or.inr ⟨l,cycX,?_⟩)
      simpa only [tag,←l] using ring_sym _ _ same
  refine ⟨⟨f,tag,cyc,shift,cols,?_,?_,?_⟩⟩
  · intro k h; obtain ⟨w,ws,_,ed,_⟩:=witnesses k h
    refine ⟨w,fun j=>?_,ed⟩
    have eq: f (w j)=k := (mem _ _).mp (ws j).1
    exact ⟨eq,by simpa only [tag,eq] using (ws j).2⟩
  · intro x y e;rcases next_unique _ _ (proper _ _ e) with c1|c2
    · exact forward x y ⟨e,c1⟩
    · exact ordinal_sym _ _ _ _ _ _ (forward y x ⟨sym _ _ e,c2⟩)
  · intro x y same ac
    have r:=ran x (Finset.mem_univ _)
    rcases blocks _ r with single|mb
    · exact Finset.card_le_one.mp single x ((mem _ _).mpr rfl) y ((mem _ _).mpr same.symm)
    · exact False.elim (ac ⟨r,mb⟩)
end SparseSix

/- # Exact degrees in every cyclic block of the ordinal graph -/
namespace SparseSix
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
abbrev B (u v:V) := ordinalAdj O.phase O.tag O.cyc c u v
def degreeR (w:V → ℚ) (G:V → V → Prop) [DecidableRel G] (v:V) := ∑u,w u*(if G u v then 1 else 0)
theorem color_back : ∀s a b:Fin 3,a=nameColor s b → b=a+s := by decide
theorem six_next_count : ∀s t:Fin 3,(∑j:Fin 6, if seedColor j+s=t+1 then (1:ℚ) else 0)=2 := by decide +kernel
theorem six_prev_count : ∀s t:Fin 3,(∑j:Fin 6, if t=seedColor j+s+1 then (1:ℚ) else 0)=2 := by decide +kernel
theorem six_ring_count : ∀t:Fin 6,(∑j:Fin 6, if ringAdj t j then (1:ℚ) else 0)=2 := by decide +kernel

omit [Fintype V] in
theorem six_neighbor_row (k:ℕ) (hk:O.cyc k) (v:Fin 6 → V)
    (vs:∀j,O.phase (v j)=k∧O.tag (v j)=j) (x:V) [DecidableRel (B A c O)] :
    (∑j:Fin 6,if B A c O x (v j) then (1:ℚ) else 0)=2 := by
  classical
  have co (j:Fin 6) : c (v j)=seedColor j+O.shift k := by
    apply color_back
    simpa only [(vs j).1,(vs j).2] using O.col (v j) ((vs j).1 ▸ hk)
  rcases lt_trichotomy (O.phase x) k with h|h|h
  · convert six_next_count (O.shift k) (c x) using 1
    apply Finset.sum_congr rfl;intro j _
    simp only [B,ordinalAdj,(vs j).1,h,true_and,not_lt_of_ge h.le,false_and,or_false,ne_of_lt h,co]
  · convert six_ring_count (O.tag x) using 1
    apply Finset.sum_congr rfl; intro j _
    simp only [B,ordinalAdj,(vs j).1,(vs j).2,h,lt_self_iff_false,false_and,false_or,true_and,hk]
  · convert six_prev_count (O.shift k) (c x) using 1
    apply Finset.sum_congr rfl;intro j _
    simp only [B,ordinalAdj,(vs j).1,h,true_and,not_lt_of_ge h.le,false_and,false_or,ne_of_gt h,co,or_false]

theorem all_core_degrees (weight:V → ℚ) (pos:∀x,0 < weight x) (total:∑x,weight x=1)
    [DecidableRel (B A c O)] (floor:∀y,1/3 ≤ degreeR weight (B A c O) y)
    (x:V) (cx:O.cyc (O.phase x)) :
    degreeR weight (B A c O) x=1/3 := by
  classical
  let k:=O.phase x
  obtain ⟨v,present,_⟩:=O.witness k cx
  let w (i:Fin 6):=if i=O.tag x then x else v i
  have where' (i:Fin 6):O.phase (w i)=k∧O.tag (w i)=i := by
    by_cases h : i=O.tag x
    · simp [w,h,k]
    · simpa only [w,if_neg h] using present i
  have sumrow (u:V) := six_neighbor_row A c O k cx w where' u
  have cols := (degree_saturation 2 weight pos total (fun u i=>if B A c O u (w i) then (1:ℚ) else 0)
    (fun u=>(sumrow u).le) (fun i=>floor (w i))).2
  simpa only [w,if_pos rfl,degreeR] using cols (O.tag x)
end SparseSix

/- # Opposite types of every cyclic block have equal positive mass -/
namespace SparseSix
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
def fiberMass (weight:V → ℚ) (k:ℕ) (j:Fin 6) : ℚ := ∑u,weight u*(if O.phase u=k ∧ O.tag u=j then 1 else 0)
def outsideMass (weight:V → ℚ) (k:ℕ) (a:Fin 3) : ℚ := ∑u,weight u*
    (if (O.phase u < k ∧ a=c u+1)∨(k < O.phase u ∧ c u=a+1) then 1 else 0)
theorem pair_bits : ∀u j:Fin 6,ringAdj u j ↔ u=j-1∨u=j+1 := by decide
theorem split_distinct : ∀j:Fin 6,j-1≠j+1 := by decide

theorem degree_by_type (weight:V → ℚ) [DecidableRel (B A c O)] (v:V) (cv:O.cyc (O.phase v)) :
    degreeR weight (B A c O) v=outsideMass A c O weight (O.phase v) (c v)+
      fiberMass A c O weight (O.phase v) (O.tag v-1)+fiberMass A c O weight (O.phase v) (O.tag v+1) := by
  classical
  unfold degreeR outsideMass fiberMass
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro u _
  by_cases same:O.phase u=O.phase v
  · simp only [B,ordinalAdj,same,lt_self_iff_false,false_and,false_or,true_and,cv,pair_bits,if_false,mul_zero,zero_add]
    by_cases lo:O.tag u=O.tag v-1
    · simp [lo,split_distinct]
    · simp [lo]
  · simp only [B,ordinalAdj,same,false_and,or_false,if_false,mul_zero,add_zero]

theorem balance_of_neighbor_sums (m:Fin 6 → ℚ)
    (h:∀j:Fin 6,m (j-1)+m (j+1)=m (j+3-1)+m (j+3+1)) :
    ∀j:Fin 6,m j=m (j+3) := by
  have E0 : m 5+m 1=m 2+m 4 := h 0
  have E1 : m 0+m 2=m 3+m 5 := h 1
  have E2 : m 1+m 3=m 4+m 0 := h 2
  have h0:m 0=m 3:=by linarith
  have h1:m 1=m 4:=by linarith
  have h2:m 2=m 5:=by linarith
  intro j;fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h0.symm | exact h1.symm | exact h2.symm

theorem core_balanced (weight:V → ℚ) (pos:∀x,0 < weight x) (total:∑x,weight x=1)
    [DecidableRel (B A c O)] (floor:∀y,1/3 ≤ degreeR weight (B A c O) y)
    (k:ℕ) (h:O.cyc k) : ∀j:Fin 6,fiberMass A c O weight k j=fiberMass A c O weight k (j+3) := by
  obtain ⟨v,present,_⟩:=O.witness k h
  have co (j:Fin 6) : c (v j)=seedColor j+O.shift k := by
    apply color_back
    simpa only [(present j).1,(present j).2] using O.col (v j) ((present j).1 ▸ h)
  have eql (j:Fin 6) : 1/3=outsideMass A c O weight k (seedColor j+O.shift k)+
      fiberMass A c O weight k (j-1)+fiberMass A c O weight k (j+1) := by
    have site:= (present j).1 ▸ h
    have eq:=(all_core_degrees A c O weight pos total floor (v j) site).symm.trans (degree_by_type A c O weight (v j) site)
    simpa only [(present j).1,(present j).2,co] using eq
  apply balance_of_neighbor_sums
  intro j;have a:=eql j;have b:=eql (j+3)
  rw [(by decide : ∀j:Fin 6,seedColor (j+3)=seedColor j) j] at b
  linarith only [a,b]
end SparseSix

/- # Structure theorem for three-coloured triangle-free graphs of minimum weighted degree at least a third -/
namespace SparseSix
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem structure_third (A:V → V → Prop) [DecidableRel A] (c:V → Fin 3)
    (weight:V → ℚ) (pos:∀u,0 < weight u) (total:∑u,weight u=1)
    (proper:∀x y,A x y → c x≠c y)
    (triangleFree:∀x y z,A x y → A x z → A y z → False)
    (sym:∀x y,A x y → A y x)
    (floor:∀y,1/3 ≤ degreeR weight A y) :
    ∃ O:OrdinalDescription A c,
      (∀x y,B A c O x y → c x≠c y) ∧
      (∀x y z,B A c O x y → B A c O x z → B A c O y z → False) ∧
      (∀y,1/3 ≤ degreeR weight (B A c O) y) ∧
      (∀x,O.cyc (O.phase x) → degreeR weight (B A c O) x=1/3) ∧
      (∀k,O.cyc k → ∀j:Fin 6,fiberMass A c O weight k j=fiberMass A c O weight k (j+3)) := by
  obtain ⟨O⟩:=find_ordinal A c weight pos total proper triangleFree sym floor
  have prop:=ordinal_proper O.phase O.tag O.cyc c O.shift O.col
  have large (v:V):1/3 ≤ degreeR weight (B A c O) v := by
    apply (floor v).trans
    apply Finset.sum_le_sum
    intro x _
    by_cases h:A x v
    · simp [h,O.includeEdge _ _ h]
    · by_cases g:B A c O x v <;> simp [h,g,(pos _).le]
  exact ⟨O,prop,ordinal_triangle_free O.phase O.tag O.cyc c prop,large,
    all_core_degrees A c O weight pos total large,core_balanced A c O weight pos total large⟩
end SparseSix

/- # A discrete sparse-half gap principle
A minimum of the centered prefix sums finds a start for which every initial
segment has at least the global mean gap. No limiting or measure argument is needed. -/
namespace SparseHalfCircle
open Finset

theorem exists_prefix_nonnegative (n : ℕ) (hn : 0 < n) (g : ℕ→ℚ)
    (period : ∀ i, g (n+i)=g i) (mass : 0≤∑ j∈range n, g j) :
    ∃ a < n, ∀ t ≤ n, 0≤∑ j∈range t, g (a+j) := by
  let S (i : ℕ) := ∑ j∈range i, g j
  have addS (a t : ℕ) : S (a+t) = S a + ∑ j∈range t, g (a+j) :=
    Finset.sum_range_add g a t
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image (range n) S (by exact nonempty_range_iff.mpr (Nat.ne_of_gt hn))
  refine ⟨a,mem_range.mp ha,?_⟩
  intro t ht
  have inc : S a ≤ S (a+t) := by
    by_cases h : a+t < n
    · exact hm (a+t) (mem_range.mpr h)
    · let b := a+t-n
      have hb : b < n := by dsimp [b];have := mem_range.mp ha;omega
      have hab : a+t=n+b := by dsimp [b];omega
      have hs : S (n+b)=S n+S b := by rw [addS];simp only [period];rfl
      rw [hab,hs]
      exact (hm b (mem_range.mpr hb)).trans (le_add_of_nonneg_left mass)
  linarith only [inc,addS a t]

/-- If the gap-to-first-neighbor upper bound is valid for each half window,
one of the windows spans at most n²/50 edges. The gap sum uses midpoints of
the discrete atoms, so the sharp constant has no lattice error. -/
theorem midpoint_sparse_window (n : ℕ) (hn : 0 < n) (gap cost : ℕ→ℚ)
    (per : ∀ i, gap (n+i) = gap i)
    (mean : (3:ℚ)*n^2/10 ≤ ∑ i∈range n, gap i)
    (window : ∀ a < n, ∃ t ≤ n, cost a ≤ (n:ℚ)*t/2 - (t:ℚ)^2/2 - ∑ j∈range t, gap (a+j)) :
    ∃ a < n, 50*cost a ≤ (n:ℚ)^2 := by
  let g (j : ℕ) := gap j - 3*(n:ℚ)/10
  have sumg (a t : ℕ) : ∑ j∈range t,g (a+j) =
      (∑ j∈range t,gap (a+j)) - t*(3*(n:ℚ)/10) := by simp [g,sum_sub_distrib]
  have hmass : 0≤∑ j∈range n,g j := by
    have hh := sumg 0 n
    simp only [zero_add] at hh
    nlinarith only [mean,hh]
  obtain ⟨a,ha,hpre⟩ := exists_prefix_nonnegative n hn g (fun i => by simp [g,per]) hmass
  obtain ⟨t,ht,htc⟩ := window a ha
  have hg := hpre t ht
  rw [sumg] at hg
  refine ⟨a,ha,?_⟩
  nlinarith only [htc,hg,sq_nonneg ((n:ℚ)-5*t)]

end SparseHalfCircle

/- # The finite half-window bound from its monotone first-neighbor frontier -/
namespace SparseHalfCircle
open Finset
theorem prefix_pospart (k : ℕ) (f : ℕ→ℚ) (hf : Antitone f) :
    ∃ t ≤ k, ∑ j∈range k,max 0 (f j) = ∑ j∈range t,f j := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    by_cases h : 0 ≤ f k
    · refine ⟨k+1,le_rfl,Finset.sum_congr rfl ?_⟩
      intro i hi
      exact max_eq_right (h.trans (hf (Nat.le_of_lt_succ (mem_range.mp hi))))
    · obtain ⟨t,ht,eq⟩:=ih
      exact ⟨t,ht.step,by rw [sum_range_succ,max_eq_left (le_of_not_ge h),add_zero,eq]⟩

theorem midpoint_sum (t : ℕ) : ∑ j∈range t,((j:ℚ)+1/2)=(t:ℚ)^2/2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih];push_cast;ring

theorem monotone_sparse_circle (n k : ℕ) (hn : 0 < n) (kh : 2*k ≤ n)
    (F cost : ℕ→ℚ) (mono : Monotone F) (liftF : ∀ i,F (n+i)=n+F i)
    (mean : (3:ℚ)*n^2/10 ≤ ∑ j∈range n,(F j-j-1/2))
    (count : ∀ a < n,cost a≤∑ j∈range k,max 0 ((a:ℚ)+k-F (a+j))) :
    ∃ a < n,50*cost a ≤ (n:ℚ)^2 := by
  let gap (i : ℕ) := F i-i-1/2
  apply midpoint_sparse_window n hn gap cost _ mean
  · intro a ha
    let f (j : ℕ) := (a:ℚ)+k-F (a+j)
    have ant : Antitone f := by
      intro i j h
      exact sub_le_sub_left (mono (Nat.add_le_add_left h a)) _
    obtain ⟨t,ht,hp⟩ := prefix_pospart k f ant
    have parts (j : ℕ) : f j = (k:ℚ)-((j:ℚ)+1/2)-gap (a+j) := by
      dsimp [f,gap];push_cast;ring
    have sumf : ∑ j∈range t,f j = t*k - (t:ℚ)^2/2 - ∑ j∈range t,gap (a+j) := by
      simp_rw [parts]
      rw [sum_sub_distrib,sum_sub_distrib,midpoint_sum]
      simp
    have H := count a ha
    change cost a≤∑ j∈range k,max 0 (f j) at H
    rw [hp,sumf] at H
    refine ⟨t,by omega,?_⟩
    have hk : 2*(k:ℚ) ≤ n := by exact_mod_cast kh
    nlinarith only [H,mul_le_mul_of_nonneg_right hk (show 0 ≤ (t:ℚ) by positivity)]
  · intro i;dsimp [gap];rw [liftF];push_cast;ring
end SparseHalfCircle

/- # A discrete sparse-half theorem for a cyclic layout admitting long empty forward gaps -/
namespace SparseHalfCircle
open Finset
def windowEdges (A : ℕ→ℕ→Prop) [DecidableRel A] (a k : ℕ) : ℕ :=
  ∑ j∈range k, ((range k).filter fun h => j < h ∧ A (a+j) (a+h)).card

theorem window_count (A : ℕ→ℕ→Prop) [DecidableRel A] (F : ℕ→ℕ)
    (empty : ∀ i j,i < j → A i j → F i ≤ j) (a k : ℕ) :
    (windowEdges A a k : ℚ) ≤ ∑ j∈range k,max 0 ((a:ℚ)+k-(F (a+j):ℚ)) := by
  unfold windowEdges
  push_cast
  apply sum_le_sum;intro j _
  let Y := ((range k).filter fun h => j < h ∧ A (a+j) (a+h))
  have sub : Y ⊆ Ico (F (a+j)-a) k := by
    intro h hh
    obtain ⟨hl,hh',edge⟩:=mem_filter.mp hh
    have H := empty (a+j) (a+h) (by omega) edge
    exact mem_Ico.mpr ⟨by omega,mem_range.mp hl⟩
  have hc := card_le_card sub
  rw [Nat.card_Ico] at hc
  change (Y.card:ℚ) ≤ _
  by_cases hx : F (a+j) ≤ a
  · have hy : Y.card ≤ k := by omega
    apply (show (Y.card:ℚ) ≤ k by exact_mod_cast hy).trans
    apply le_trans _ (le_max_right _ _)
    have hq : (F (a+j):ℚ) ≤ a := by exact_mod_cast hx
    linarith
  · by_cases hz : F (a+j) ≤ a+k
    · have hN : Y.card + F (a+j) ≤ a+k := by omega
      have hQ : (Y.card:ℚ)+(F (a+j):ℚ) ≤ (a:ℚ)+k := by exact_mod_cast hN
      exact (le_sub_iff_add_le.mpr hQ).trans (le_max_right _ _)
    · have hy : Y.card=0 := by omega
      rw [hy,Nat.cast_zero];exact le_max_left _ _

/-- This conclusion bounds the actual, non-fractional edge count on a window
of k consecutive vertices (for an enumeration mod n, every such window is a
genuine set when k ≤ n). -/
theorem long_gaps_sparse (A : ℕ→ℕ→Prop) [DecidableRel A] (n k : ℕ)
    (hn : 0 < n) (kh : 2*k ≤ n) (F : ℕ→ℕ) (mono : Monotone F)
    (per : ∀ i, F (n+i)=n+F i)
    (empty : ∀ i j,i < j → A i j → F i ≤ j)
    (mean : (3:ℚ)*n^2/10 ≤ ∑ j∈range n,((F j:ℚ)-j-1/2)) :
    ∃ a < n, 50*windowEdges A a k ≤ n^2 := by
  obtain ⟨a,ha,hh⟩:=monotone_sparse_circle n k hn kh (fun i=>(F i:ℚ))
    (fun a=>(windowEdges A a k:ℚ)) (fun x y h=>show (F x:ℚ) ≤ (F y:ℚ) from by exact_mod_cast mono h)
    (fun i=>by rw [per];push_cast;rfl) mean (fun a _=>window_count A F empty a k)
  exact ⟨a,ha,by exact_mod_cast hh⟩
end SparseHalfCircle

/- # Exact first-neighbour gap formula for a three-colour ordered histogram -/
namespace SparseSix
open Finset
def prefixMass (g:ℕ → ℚ) (t:ℕ) : ℚ := ∑i∈range t,g i
theorem prefix_succ (g:ℕ → ℚ) (t:ℕ) : prefixMass g (t+1)=prefixMass g t+g t := sum_range_succ g t
theorem prefix_square (g:ℕ → ℚ) (n:ℕ) :
    ∑t∈range n,g t*(prefixMass g t+g t/2)=(prefixMass g n)^2/2 := by
  induction n with
  | zero=>simp [prefixMass]
  | succ n ih =>rw [sum_range_succ,ih,prefix_succ];ring

/-- Each source position in a cell contributes the distance to the first
potential neighbor in the next color, minus one half for a discrete vertex
at its midpoint. This is the combined contribution of all positions in all
cells of a single color. -/
theorem one_color_gap (g h:ℕ → ℚ) (n:ℕ) :
    ∑t∈range n,g t*(prefixMass g n-prefixMass g t-g t/2+prefixMass h t)=
      (prefixMass g n)^2/2 + ∑t∈range n,g t*prefixMass h t := by
  have E (t:ℕ):g t*(prefixMass g n-prefixMass g t-g t/2+prefixMass h t)=
      g t*prefixMass g n-g t*(prefixMass g t+g t/2)+g t*prefixMass h t := by ring
  simp_rw [E];rw [sum_add_distrib,sum_sub_distrib,←sum_mul,prefix_square]
  change prefixMass g n*prefixMass g n-(prefixMass g n)^2/2+_=_
  ring

theorem three_color_pairs (a:Fin 3 → ℚ) :
    (∑i,a i)^2/2 = (∑i,(a i)^2/2)+∑i,a i*a (i+1) := by
  change (a 0+(a 1+(a 2+0)))^2/2=(a 0^2/2+(a 1^2/2+(a 2^2/2+0)))+
    (a 0*a 1+(a 1*a 2+(a 2*a 0+0)))
  ring

/-- Forward ordered inter-color slots include all inter-color edges plus
the missed first-to-second rectangles of a cyclic block. -/
theorem exact_gap_formula (g:Fin 3 → ℕ → ℚ) (n:ℕ) (E D:ℚ)
    (edges: E+D = ∑i:Fin 3,∑t∈range n,g i t*(prefixMass (g (i+1)) n-prefixMass (g (i+1)) t)) :
    (∑i:Fin 3, ∑t∈range n,g i t*(prefixMass (g i) n-prefixMass (g i) t-g i t/2+prefixMass (g (i+1)) t))=
      (∑i:Fin 3,prefixMass (g i) n)^2/2-E-D := by
  let L (i:Fin 3):=prefixMass (g i) n
  let back (i:Fin 3):=∑t∈range n,g i t*prefixMass (g (i+1)) t
  have eb : E+D=(∑i,L i*L (i+1))-(∑i,back i) := by
    rw [edges,←sum_sub_distrib]
    apply sum_congr rfl;intro i _
    simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul];rfl
  simp_rw [one_color_gap];rw [sum_add_distrib]
  have area:=three_color_pairs L
  change (∑i,(L i)^2/2)+(∑i,back i)=(∑i,L i)^2/2-E-D
  linarith only [area,eb]

/-- At every small core, the ignored rectangles are bounded by one thirtieth
of its mass times the global order. -/
theorem local_deficit (a b c N:ℚ) (lo:0 ≤ a+b+c) (small:a+b+c ≤ 2*N/5) :
    (a*b+b*c+c*a)/4 ≤ N*(a+b+c)/30 := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),
    mul_nonneg lo (sub_nonneg.mpr small)]

theorem enough_gap (E D N M:ℚ) (edgeBound:2*E ≤ (N-M)*(2*N/5)+M*(N/3))
    (deficit:D ≤ N*M/30) : 3*N^2/10 ≤ N^2/2-E-D := by linarith only [edgeBound,deficit]
end SparseSix

/- # Exact estimates for the balanced six-cycle blocks in the minimum-degree argument -/
namespace SparseSix
/-- The selected parts of two halves with opposite biases expose no more
matching edges than arbitrary biases on an aligned matching. -/
theorem match_compare (u v s t hu hv a b : ℚ)
    (hu0 : 0 ≤ hu) (hs : -hu ≤ s ∧ s ≤ hu) (ht : -hv ≤ t ∧ t ≤ hv)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b*(u*v-hu*hv)/2 ≤ a*b*(u*v+s*t)/2 := by
  have H : -hu*hv ≤ s*t := by
    rcases le_total 0 t with hh|hh
    · nlinarith only [mul_nonneg (show 0 ≤ s+hu by linarith [hs.1]) hh,
          mul_nonneg hu0 (show 0 ≤ hv-t by linarith [ht.2])]
    · nlinarith only [mul_nonneg (show 0 ≤ hu-s by linarith [hs.2]) (neg_nonneg.mpr hh),
          mul_nonneg hu0 (show 0 ≤ hv+t by linarith [ht.1])]
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (show 0 ≤ s*t+hu*hv by linarith only [H])]
/-- Small pair of core colors; top up from the remaining color. -/
theorem small_pair (x y : ℚ) (lo : 4/15 ≤ x+y) (hi : x+y ≤ 1/3) :
    x*y/2+(1/6-(x+y)/2)/3 ≤ 1/50 := by
  have H:=mul_nonneg (show 0 ≤ x+y-4/15 by linarith) (show 0 ≤ 16/15-(x+y) by linarith)
  nlinarith only [H,sq_nonneg (x-y)]
/-- Large core pair: fill from its second color only. -/
theorem large_pair (x y : ℚ) (hy : y ≤ x) (lo : 1/3 ≤ x+y) :
    x*(1/3+y-x)/4 ≤ (x+y)/24 ∧ x*(1/3+y-x)/4 ≤ (1/3+y)^2/16 := by
  constructor
  · have H:=mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 3*(x+y)-1 by linarith)
    nlinarith only [H,sq_nonneg (x-y)]
  · nlinarith only [sq_nonneg (2*x-(1/3+y))]
theorem large_pair_sparse (x y : ℚ) (hy0 : 0 ≤ y) (hy : y ≤ x) (lo : 1/3 ≤ x+y)
    (h : x+y ≤ 12/25 ∨ y ≤ 13/57) : x*(1/3+y-x)/4 ≤ 1/50 := by
  obtain ⟨hl,hr⟩:=large_pair x y hy lo
  rcases h with hh|hh
  · linarith only [hl,hh]
  · have H:=mul_nonneg (show 0 ≤ 13/57-y by linarith) (show 0 ≤ 2/3+13/57+y by linarith)
    nlinarith only [H,hr]
/-- In a large cyclic block, either two sizes give one of the safe pair tests
or the minimum core color is big enough for a balanced-peeling step. -/
theorem pair_or_slice (a b c : ℚ) (hb : b ≤ a) (hc : c ≤ b)
    (mass : 2/5 ≤ a+b+c) (spread : a-c ≤ 2/15) :
    (4/15 ≤ a+b ∧ a+b ≤ 12/25) ∨
    (4/15 ≤ a+c ∧ (a+c ≤ 12/25 ∨ c ≤ 13/57)) ∨ 13/19 ≤ 3*c := by
  by_cases ch : 13/57 ≤ c
  · exact Or.inr (Or.inr (by linarith))
  · by_cases lo : 4/15 ≤ a+c
    · exact Or.inr (Or.inl ⟨lo,Or.inr (le_of_not_ge ch)⟩)
    · exact Or.inl ⟨by linarith only [mass,hb,hc],by linarith only [spread,hb,lo]⟩
theorem dominant_peel (s : ℚ) (hl : 13/19 ≤ s) :
    (1-s)^2/50+s*(1-s)/12 ≤ 1/50 := by
  have hs : 0 ≤ s := by linarith
  nlinarith only [mul_nonneg hs (show 0 ≤ 19*s-13 by linarith)]
end SparseSix

/- # Constructing the integer circular frontier from an ordered list of cell sizes -/
namespace SparseSix
open Finset
def boundary (m:ℕ → ℕ) (j:ℕ) : ℕ := ∑i∈range j,m i
theorem boundary_succ (m:ℕ → ℕ) (j:ℕ) : boundary m (j+1)=boundary m j+m j := sum_range_succ _ _
theorem boundary_mono (m:ℕ → ℕ) : Monotone (boundary m) :=
  monotone_nat_of_le_succ (fun j=>by rw [boundary_succ];omega)
theorem boundary_period (m:ℕ → ℕ) (p:ℕ) (period:∀i,m (p+i)=m i) (j:ℕ) :
    boundary m (p+j)=boundary m p+boundary m j := by
  induction j with
  | zero=>simp [boundary]
  | succ j ih=>rw [show p+(j+1)=p+j+1 by omega,boundary_succ,ih,period,boundary_succ];omega

theorem boundary_unbounded (m:ℕ → ℕ) (p:ℕ) (period:∀i,m (p+i)=m i) (N:0 < boundary m p) :
    ∀ x:ℕ,∃t,x < boundary m (t+1) := by
  have B (j:ℕ):boundary m (j*p)=j*boundary m p := by
    induction j with
    | zero=>simp [boundary]
    | succ j ih=>rw [Nat.succ_mul,Nat.add_comm,boundary_period m p period,ih,Nat.succ_mul,Nat.add_comm]
  intro x;refine ⟨(x+1)*p,?_⟩
  have e:=B (x+1)
  have lower:(x+1) ≤ (x+1)*boundary m p := Nat.le_mul_of_pos_right _ N
  exact lt_of_lt_of_le (by omega) (boundary_mono m (Nat.le_succ ((x+1)*p)))

noncomputable def slot (m:ℕ → ℕ) (U:∀x:ℕ,∃t,x < boundary m (t+1)) (x:ℕ) : ℕ := Nat.find (U x)
theorem slot_bounds (m:ℕ → ℕ) (U:∀x:ℕ,∃t,x < boundary m (t+1)) (x:ℕ) :
    boundary m (slot m U x) ≤ x ∧ x < boundary m (slot m U x+1) := by
  refine ⟨?_,Nat.find_spec (U x)⟩
  cases h:slot m U x with
  | zero=>simp [boundary]
  | succ j =>
    have ltj:j < Nat.find (U x) := by change j < slot m U x;omega
    exact le_of_not_gt (Nat.find_min (U x) ltj)

theorem slot_eq (m:ℕ → ℕ) (U:∀x:ℕ,∃t,x < boundary m (t+1)) (x j:ℕ)
    (low:boundary m j ≤ x) (high:x < boundary m (j+1)) : slot m U x=j := by
  have b:=slot_bounds m U x
  rcases lt_trichotomy (slot m U x) j with h|h|h
  · have hh:=boundary_mono m (show slot m U x+1 ≤ j by omega);omega
  · exact h
  · have hh:=boundary_mono m (show j+1 ≤ slot m U x by omega);omega
theorem slot_mono (m:ℕ → ℕ) (U:∀x:ℕ,∃t,x < boundary m (t+1)) : Monotone (slot m U) := by
  intro x y le
  by_contra! h
  have u:=slot_bounds m U x;have v:=slot_bounds m U y
  have q:=boundary_mono m (show slot m U y+1 ≤ slot m U x by omega)
  omega

theorem slot_period (m:ℕ → ℕ) (p:ℕ) (per:∀i,m (p+i)=m i) (U:∀x:ℕ,∃t,x < boundary m (t+1)) (x:ℕ) :
    slot m U (boundary m p+x)=p+slot m U x := by
  apply slot_eq
  · rw [boundary_period _ _ per];have h:=slot_bounds m U x;omega
  · rw [show p+slot m U x+1=p+(slot m U x+1) by omega,boundary_period _ _ per];have h:=slot_bounds m U x;omega

theorem sum_by_slots (m:ℕ → ℕ) (f:ℕ → ℚ) (j:ℕ) :
    ∑x∈range (boundary m j),f x=∑i∈range j,∑k∈range (m i),f (boundary m i+k) := by
  induction j with
  | zero=>simp [boundary]
  | succ j ih=>rw [sum_range_succ,boundary_succ,sum_range_add,ih]

theorem frontier_gap_sum (m:ℕ → ℕ) (p d:ℕ) (U:∀x:ℕ,∃t,x < boundary m (t+1)) :
    ∑x∈range (boundary m p),(((boundary m (slot m U x+d):ℕ):ℚ)-x-1/2) =
      ∑i∈range p,(m i:ℚ)*((boundary m (i+d):ℚ)-boundary m i-(m i:ℚ)/2) := by
  rw [sum_by_slots]
  apply sum_congr rfl;intro i _
  have E (j:ℕ) (hj:j∈range (m i)) : slot m U (boundary m i+j)=i :=
    slot_eq _ _ _ _ (by omega) (by rw [boundary_succ];have:=mem_range.mp hj;omega)
  calc
    _ = ∑j∈range (m i),(((boundary m (i+d):ℚ)-boundary m i)-((j:ℚ)+1/2)) := by
      apply sum_congr rfl;intro j hj;rw [E j hj];push_cast;ring
    _ = _ := by rw [sum_sub_distrib,SparseHalfCircle.midpoint_sum];simp;ring

theorem slots_sparse_half (m:ℕ → ℕ) (p d k:ℕ) (per:∀i,m (p+i)=m i) (N:0 < boundary m p)
    (K:2*k ≤ boundary m p) (A:ℕ → ℕ → Prop) [DecidableRel A]
    (gap:∀x y,x < y → A x y → slot m (boundary_unbounded m p per N) x+d ≤ slot m (boundary_unbounded m p per N) y)
    (avg:3*(boundary m p:ℚ)^2/10≤∑i∈range p,(m i:ℚ)*((boundary m (i+d):ℚ)-boundary m i-(m i:ℚ)/2)) :
    ∃a < boundary m p,50*SparseHalfCircle.windowEdges A a k ≤ (boundary m p)^2 := by
  let U:=boundary_unbounded m p per N
  let F (x:ℕ):=boundary m (slot m U x+d)
  apply SparseHalfCircle.long_gaps_sparse A (boundary m p) k N K F
  · intro x y h;exact boundary_mono m (Nat.add_le_add_right ((slot_mono m U) h) d)
  · intro x;dsimp [F];rw [slot_period m p per U x,Nat.add_assoc,boundary_period _ _ per]
  · intro x y h e;exact (boundary_mono m (gap x y h e)).trans (slot_bounds m U y).1
  · exact avg.trans (frontier_gap_sum m p d U).symm.le
end SparseSix

/- # An actual sparse half from the three-colour slot histogram -/
namespace SparseSix
open Finset
def colorCounts (m:ℕ → ℕ) (d:ℕ) (i:Fin 3) (t:ℕ) : ℚ := m (i.val*d+t)
theorem three_ranges (f:ℕ → ℚ) (d:ℕ) : ∑t∈range (3*d),f t=∑i:Fin 3,∑u∈range d,f (i.val*d+u) := by
  change _=(∑u∈range d,f (0*d+u))+((∑u∈range d,f (1*d+u))+((∑u∈range d,f (2*d+u))+0))
  simp only [zero_mul,zero_add,one_mul,add_zero]
  rw [show 3*d=d+d+d by omega,sum_range_add,sum_range_add,show 2*d=d+d by omega,add_assoc]
theorem boundary_tail (m:ℕ → ℕ) (a t:ℕ) :
    (boundary m (a+t):ℚ)=boundary m a+∑u∈range t,(m (a+u):ℚ) := by
  simp only [boundary,sum_range_add,Nat.cast_add,Nat.cast_sum]
theorem block_next (m:ℕ → ℕ) (d:ℕ) (per:∀x,m (3*d+x)=m x) (i:Fin 3) (t:ℕ) :
    (m ((i.val*d+d)+t):ℚ)=colorCounts m d (i+1) t := by
  fin_cases i
  · change (m ((0*d+d)+t):ℚ)=(m (1*d+t):ℚ);simp
  · change (m ((1*d+d)+t):ℚ)=(m (2*d+t):ℚ);rw [one_mul,two_mul]
  · change (m ((2*d+d)+t):ℚ)=(m (0*d+t):ℚ);simp only [zero_mul,zero_add,show 2*d+d=3*d by omega,per]
theorem interval_width (m:ℕ → ℕ) (d:ℕ) (per:∀x,m (3*d+x)=m x) (i:Fin 3) (t:ℕ) :
    (boundary m ((i.val*d+t)+d):ℚ)-boundary m (i.val*d+t)=
      prefixMass (colorCounts m d i) d-prefixMass (colorCounts m d i) t+prefixMass (colorCounts m d (i+1)) t := by
  rw [show i.val*d+t+d=(i.val*d+d)+t by omega,boundary_tail m (i.val*d+d) t,boundary_tail m (i.val*d) d,boundary_tail m (i.val*d) t]
  simp_rw [block_next m d per];unfold prefixMass;dsimp only [colorCounts];ring
theorem total_colors (m:ℕ → ℕ) (d:ℕ) :
    (boundary m (3*d):ℚ)=∑i:Fin 3,prefixMass (colorCounts m d i) d := by
  unfold boundary;push_cast;exact three_ranges _ _
theorem three_color_frontier (m:ℕ → ℕ) (d k:ℕ) (per:∀x,m (3*d+x)=m x)
    (N:0 < boundary m (3*d)) (K:2*k ≤ boundary m (3*d)) (A:ℕ → ℕ → Prop) [DecidableRel A]
    (gap:∀x y,x < y → A x y → slot m (boundary_unbounded m (3*d) per N) x+d ≤ slot m (boundary_unbounded m (3*d) per N) y)
    (E D M:ℚ) (edges:E+D=∑i:Fin 3,∑t∈range d,colorCounts m d i t*
      (prefixMass (colorCounts m d (i+1)) d-prefixMass (colorCounts m d (i+1)) t))
    (edgeBound:2*E ≤ ((boundary m (3*d):ℚ)-M)*(2*boundary m (3*d)/5)+M*(boundary m (3*d)/3))
    (deficit:D ≤ (boundary m (3*d):ℚ)*M/30) :
    ∃a < boundary m (3*d),50*SparseHalfCircle.windowEdges A a k ≤ (boundary m (3*d))^2 := by
  apply slots_sparse_half m (3*d) d k per N K A gap
  have E1:=exact_gap_formula (colorCounts m d) d E D edges
  have L:=enough_gap E D (boundary m (3*d)) M edgeBound deficit
  rw [←total_colors] at E1
  apply L.trans
  rw [←E1,three_ranges]
  apply le_of_eq
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro t _
  rw [interval_width m d per];dsimp only [colorCounts];ring
end SparseSix

/- # Integral alignment of a window selector with the actual bipartition of a six-cycle -/
namespace SparseSix
def highPart (a r:ℕ):=min a r
def lowPart (a r:ℕ):=r-highPart a r
theorem pair_bounds (a x y:ℕ) (hx:x ≤ a) (hy:y ≤ a) :
    lowPart a (x+y) ≤ x ∧ lowPart a (x+y) ≤ y ∧ x ≤ highPart a (x+y) ∧ y ≤ highPart a (x+y)
      ∧ highPart a (x+y) ≤ a ∧ lowPart a (x+y) ≤ a ∧ highPart a (x+y)+lowPart a (x+y)=x+y := by
  dsimp [lowPart,highPart];omega
theorem aligned_opposite (a b u0 u1 v0 v1:ℕ) (u0a:u0 ≤ a) (u1a:u1 ≤ a) (v0b:v0 ≤ b) (v1b:v1 ≤ b) :
    highPart a (u0+u1)*lowPart b (v0+v1)+lowPart a (u0+u1)*highPart b (v0+v1) ≤ u0*v0+u1*v1 := by
  obtain ⟨hl0,hl1,_,_,_,_,sumU⟩:=pair_bounds a u0 u1 u0a u1a
  obtain ⟨hr0,hr1,hh0,_,_,_,sumV⟩:=pair_bounds b v0 v1 v0b v1b
  have aux {x y s t H L K M:ℤ} (xy:y ≤ x) (yL:L ≤ y) (sM:M ≤ s) (MK:M ≤ K)
      (su:H+L=x+y) (sv:K+M=s+t) : H*M+L*K ≤ x*s+y*t := by
    obtain rfl : H=x+y-L:=by linarith
    obtain rfl : K=s+t-M:=by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr yL) (sub_nonneg.mpr MK),mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr sM)]
  have natAux {x y s t H L K M:ℕ} (xy:y ≤ x) (yL:L ≤ y) (sM:M ≤ s) (MK:M ≤ K)
      (su:H+L=x+y) (sv:K+M=s+t) : H*M+L*K ≤ x*s+y*t := by
    exact_mod_cast aux (x:=(x:ℤ)) (y:=(y:ℤ)) (s:=(s:ℤ)) (t:=(t:ℤ))
      (H:=(H:ℤ)) (L:=(L:ℤ)) (K:=(K:ℤ)) (M:=(M:ℤ))
      (by exact_mod_cast xy) (by exact_mod_cast yL) (by exact_mod_cast sM) (by exact_mod_cast MK)
      (by exact_mod_cast su) (by exact_mod_cast sv)
  have big:=hr0.trans hh0
  rcases le_total u1 u0 with h|h
  · exact natAux h hl1 hr0 big sumU sumV
  · have su : highPart a (u0+u1)+lowPart a (u0+u1)=u1+u0:=by omega
    have sv : highPart b (v0+v1)+lowPart b (v0+v1)=v1+v0:=by omega
    have hh := natAux h hl0 hr1 big su sv
    omega
end SparseSix

/- # Exact integral selectors and quadratic edge counts under a finite partition -/
namespace SparseSix
open Finset
variable {V K:Type} [DecidableEq V] [DecidableEq K] [Fintype K]
def bin (S:Finset V) (atBin:V → K) (k:K) : Finset V:=S.filter (atBin ·=k)
def amount (S:Finset V) (atBin:V → K) (k:K) : ℕ:=(bin S atBin k).card
omit [DecidableEq V] [Fintype K] in
theorem bin_mem (S:Finset V) (atBin:V → K) (k:K) (x:V) : x∈bin S atBin k ↔ x∈S∧atBin x=k := mem_filter
omit [DecidableEq V] in
theorem group_bins (S:Finset V) (atBin:V → K) (f:K → ℕ) :
    ∑x∈S,f (atBin x)=∑k,amount S atBin k*f k := by
  calc
    _ = ∑x∈S,∑k:K,if k=atBin x then f k else 0 := by simp
    _ = ∑k:K,∑x∈S,if atBin x=k then f k else 0 := by
      rw [sum_comm];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro x _; by_cases eq:k=atBin x <;> simp [eq,eq_comm]
    _ = _ := by
      apply sum_congr rfl;intro k _;rw [←sum_filter];simp [amount,bin]
omit [DecidableEq V] in
theorem total_bins (S:Finset V) (atBin:V → K) : ∑k,amount S atBin k=S.card := by
  simpa using (group_bins S atBin (fun _=>1)).symm

theorem realize_counts (S:Finset V) (atBin:V → K) (take:K → ℕ)
    (bound:∀k,take k ≤ amount S atBin k) : ∃W⊆S,∀k,amount W atBin k=take k := by
  classical
  have ch (k:K):∃B⊆bin S atBin k,B.card=take k := exists_subset_card_eq (bound k)
  let pick (k:K):= (ch k).choose
  have sub (k:K):pick k⊆bin S atBin k := (ch k).choose_spec.1
  let W:=univ.biUnion pick
  have wm (x:V):x∈W ↔ ∃k,x∈pick k := by simp [W]
  refine ⟨W,?_,?_⟩
  · intro x hx;obtain ⟨k,hk⟩:=(wm _).mp hx;exact ((bin_mem _ _ _ _).mp (sub k hk)).1
  · intro k;have E : bin W atBin k=pick k := by
      ext x;rw [bin_mem,wm]
      constructor
      · rintro ⟨⟨j,hj⟩,eq⟩
        have key:=((bin_mem _ _ _ _).mp (sub j hj)).2
        simpa only [key.symm.trans eq] using hj
      · intro hx;exact ⟨⟨k,hx⟩,((bin_mem _ _ _ _).mp (sub k hx)).2⟩
    exact (congrArg Finset.card E).trans (ch k).choose_spec.2

def quadraticBins (take:K → ℕ) (rate:K → K → ℕ) := ∑k,∑j,take k*take j*rate k j
omit [DecidableEq V] in
theorem quadratic_bin_cost (S:Finset V) (atBin:V → K) (rate:K → K → ℕ) :
    (∑x∈S,∑y∈S,rate (atBin x) (atBin y))=quadraticBins (amount S atBin) rate := by
  calc
    _ = ∑x∈S,∑j,amount S atBin j*rate (atBin x) j := by
      apply sum_congr rfl;intro x _;exact group_bins S atBin (rate (atBin x))
    _ = ∑k,amount S atBin k*(∑j,amount S atBin j*rate k j) :=
      group_bins S atBin (fun k=>∑j,amount S atBin j*rate k j)
    _ = _ := by simp only [quadraticBins,mul_sum,mul_assoc]
end SparseSix

/- # The real six-cycle graph never costs more than its aligned circular comparison -/
namespace SparseSix
open Finset
abbrev CountTable (L:Type):=Fin 3 → L → Bool → ℕ
def colorTotal {L:Type} (t:CountTable L) (c:Fin 3) (b:L):=t c b false+t c b true
def outsideCost {L:Type} [Fintype L] [LinearOrder L] (t:CountTable L):=
  ∑c,∑b,∑d,if b < d then colorTotal t c b*colorTotal t (c+1) d else 0
def inCost {L:Type} [Fintype L] (cyc:L → Bool) (opp:Bool) (t:CountTable L) :=
  ∑c,∑b,if cyc b then t c b false*t (c+1) b opp+t c b true*t (c+1) b (!opp) else 0
def modelCost {L:Type} [Fintype L] [LinearOrder L] (cyc:L → Bool) (opp:Bool) (t:CountTable L):=
  outsideCost t+inCost cyc opp t
def totalTake {L:Type} [Fintype L] (t:CountTable L):=∑c,∑b,colorTotal t c b
def reassign {L:Type} (cyc:L → Bool) (cap t:CountTable L):CountTable L := fun c b i=>
  if cyc b then if i then lowPart (cap c b false) (colorTotal t c b) else highPart (cap c b false) (colorTotal t c b) else t c b i
theorem aligned_transfer {L:Type} [Fintype L] [LinearOrder L] (cyc:L → Bool) (cap t:CountTable L)
    (bound:∀c b j,t c b j ≤ cap c b j)
    (evenSides:∀c b,cyc b=true → cap c b true=cap c b false) :
    (∀c b j,reassign cyc cap t c b j ≤ cap c b j) ∧
    totalTake (reassign cyc cap t)=totalTake t ∧
    modelCost cyc true (reassign cyc cap t) ≤ modelCost cyc false t := by
  let r:=reassign cyc cap t
  have B (c:Fin 3) (b:L) (h:cyc b=true) := pair_bounds (cap c b false) (t c b false) (t c b true)
    (bound _ _ false) ((bound _ _ true).trans_eq (evenSides _ _ h))
  have same (c:Fin 3) (b:L) : colorTotal r c b=colorTotal t c b := by
    cases h:cyc b with
    | false=>simp only [r,reassign,h,Bool.false_eq_true,if_false,colorTotal]
    | true=>simpa only [r,reassign,h,colorTotal,if_true,Bool.false_eq_true,if_false] using (B c b h).2.2.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · intro c b j;cases h:cyc b
    · simpa only [reassign,h,Bool.false_eq_true,if_false] using bound c b j
    · rcases j with _|_
      · simpa only [reassign,h,if_true,Bool.false_eq_true,if_false,colorTotal] using (B c b h).2.2.2.2.1
      · simpa only [reassign,h,if_true,evenSides _ _ h,colorTotal] using (B c b h).2.2.2.2.2.1
  · unfold totalTake;change (∑c,∑b,colorTotal r c b)=_;simp_rw [same]
  · have E:outsideCost r=outsideCost t := by dsimp only [outsideCost];simp_rw [same]
    change outsideCost r+inCost cyc true r ≤ outsideCost t+inCost cyc false t
    rw [E];apply Nat.add_le_add_left
    apply sum_le_sum;intro c _;apply sum_le_sum;intro b _
    cases h:cyc b with
    | false=>simp
    | true=>
      have I:=aligned_opposite (cap c b false) (cap (c+1) b false) (t c b false) (t c b true)
        (t (c+1) b false) (t (c+1) b true) (bound _ _ _) ((bound c b true).trans_eq (evenSides _ _ h))
        (bound _ _ _) ((bound (c+1) b true).trans_eq (evenSides _ _ h))
      simpa only [r,reassign,h,if_true,if_false,Bool.false_eq_true,Bool.not_true,Bool.not_false,colorTotal] using I
end SparseSix

/- # Extracting an integer color-bin selector from any consecutive sparse window -/
namespace SparseSix
open Finset
def arr (P:Prop) [Decidable P] : ℕ := if P then 1 else 0
theorem window_direction (R:ℕ → ℕ → Prop) [DecidableRel R] (asym:∀u v,R u v → ¬R v u) (a k:ℕ) :
    SparseHalfCircle.windowEdges (fun x y=>R x y∨R y x) a k =
      ∑i∈range k,∑j∈range k,arr (R (a+i) (a+j)) := by
  let Q (i j:ℕ) := arr (R (a+i) (a+j))
  let U (i j:ℕ) := if i < j then Q i j else 0
  let L (i j:ℕ) := if j < i then Q i j else 0
  have split (i j:ℕ) : Q i j=U i j+L i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [U,L,h,not_lt_of_ge h.le]
    · subst j;have neg:¬R (a+i) (a+i):=fun e=>asym _ _ e e
      simp [Q,U,L,arr,neg]
    · simp [U,L,h,not_lt_of_ge h.le]
  have ul (i j:ℕ) : (if i < j ∧ (R (a+i) (a+j)∨R (a+j) (a+i)) then 1 else 0)=U i j+L j i := by
    by_cases h:i < j
    · by_cases e:R (a+i) (a+j)
      · have rev:=asym _ _ e;simp [U,L,Q,arr,h,e,rev]
      · simp [U,L,Q,arr,h,e]
    · simp [U,L,h]
  unfold SparseHalfCircle.windowEdges
  simp_rw [card_filter,ul]
  change _=∑i∈range k,∑j∈range k,Q i j
  have right (i:ℕ) : ∑j∈range k,Q i j=(∑j∈range k,U i j)+∑j∈range k,L i j := by
    simp_rw [split i];exact sum_add_distrib
  simp_rw [right,sum_add_distrib]
  congr 1;exact sum_comm

theorem window_bins_bound {K:Type} [DecidableEq K] (atBin:ℕ → K) (N:ℕ) (nz:0 < N) (a k:ℕ) (h:k ≤ N) :
    ∀j,amount (range k) (fun u=>atBin ((a+u)%N)) j ≤ amount (range N) atBin j := by
  intro j
  let S:=bin (range k) (fun u=>atBin ((a+u)%N)) j
  let T:=bin (range N) atBin j
  let f (u:ℕ):=(a+u)%N
  have inj (u:ℕ) (hu:u∈S) (v:ℕ) (hv:v∈S) (e:f u=f v) : u=v := by
    have hu':=mem_range.mp ((bin_mem _ _ _ _).mp hu).1
    have hv':=mem_range.mp ((bin_mem _ _ _ _).mp hv).1
    exact (Nat.ModEq.add_left_cancel' a (show a+u≡a+v [MOD N] from e)).eq_of_lt_of_lt (by omega) (by omega)
  apply Finset.card_le_card_of_injOn f
  · intro u hu;exact (bin_mem _ _ _ _).mpr ⟨mem_range.mpr (Nat.mod_lt _ nz),((bin_mem _ _ _ _).mp hu).2⟩
  · exact inj

theorem window_take {K:Type} [Fintype K] [DecidableEq K] (atBin:ℕ → K) (rate:K → K → Prop)
    [DecidableRel rate] (asym:∀u v,rate u v → ¬rate v u) (N a k:ℕ) (nz:0 < N) (hk:k ≤ N) :
    ∃ t:K → ℕ, (∀j,t j ≤ amount (range N) atBin j) ∧ (∑j,t j)=k ∧
      quadraticBins t (fun i j=>arr (rate i j))=
        SparseHalfCircle.windowEdges (fun x y=>rate (atBin (x%N)) (atBin (y%N))∨rate (atBin (y%N)) (atBin (x%N))) a k := by
  let label (x:ℕ):=atBin ((a+x)%N)
  let t:=amount (range k) label
  refine ⟨t,window_bins_bound atBin N nz a k hk,by simpa only [card_range] using total_bins (range k) label,?_⟩
  rw [window_direction (fun x y=>rate (atBin (x%N)) (atBin (y%N))) (fun _ _=>asym _ _)]
  exact (quadratic_bin_cost (range k) label (fun i j=>arr (rate i j))).symm
end SparseSix

/- # Exact energy accounting for two slots per ordered phase -/
namespace SparseSix
open Finset
def flat2 (g:ℕ → Bool → ℚ) (t:ℕ) : ℚ := g (t/2) (decide (t%2=1))
def both2 (g:ℕ → Bool → ℚ) (i:ℕ) := g i false+g i true
theorem flat_even (g:ℕ → Bool → ℚ) (b:ℕ) : flat2 g (2*b)=g b false := by simp [flat2]
theorem flat_odd (g:ℕ → Bool → ℚ) (b:ℕ) : flat2 g (2*b+1)=g b true := by
  simp only [flat2,show (2*b+1)/2=b by omega,show (2*b+1)%2=1 by omega,decide_true]
theorem sum_even_odd (f:ℕ → ℚ) (n:ℕ) : ∑t∈range (2*n),f t=∑b∈range n,(f (2*b)+f (2*b+1)) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]
theorem prefix_even (g:ℕ → Bool → ℚ) (b:ℕ) : prefixMass (flat2 g) (2*b)=prefixMass (both2 g) b := by
  dsimp only [prefixMass,both2];rw [sum_even_odd];simp only [flat_even,flat_odd]
theorem forward_by_phase (g h:ℕ → Bool → ℚ) (n:ℕ) :
    (∑t∈range (2*n),flat2 g t*(prefixMass (flat2 h) (2*n)-prefixMass (flat2 h) t))=
      (∑b∈range n,both2 g b*(prefixMass (both2 h) n-prefixMass (both2 h) (b+1)))+
      (∑b∈range n,(g b false*h b false+g b true*h b true))+
      (∑b∈range n,g b false*h b true) := by
  rw [sum_even_odd,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro b _
  rw [prefix_succ (flat2 h) (2*b),prefix_succ (both2 h) b]
  simp only [prefix_even,flat_even,flat_odd,both2];ring

/-- On a cyclic phase the aligned and real costs of the *whole graph* agree;
on a singleton there can be no nonzero product between successive colors. -/
theorem full_phase_cost (a b c d:ℚ) (h:(a=b∧c=d)∨(a=0∧b=0)∨(c=0∧d=0)) :
    a*c+b*d=a*d+b*c ∧ a*d=(a+b)*(c+d)/4 := by
  rcases h with ⟨eq,eq'⟩|⟨eq,eq'⟩|⟨eq,eq'⟩ <;> subst_vars <;> constructor <;> ring
end SparseSix

/- # Edge counting for the finite ordered core template, not just for its window graph -/
namespace SparseSix
open Finset
abbrev Cell (L:Type):=Fin 3 × L × Bool
def lookup {L:Type} (t:CountTable L) (x:Cell L):=t x.1 x.2.1 x.2.2
def binEdge {L:Type} [LinearOrder L] (cyc:L → Bool) (opp:Bool) (x y:Cell L):Prop :=
  y.1=x.1+1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1=y.2.1 ∧ cyc x.2.1=true ∧ y.2.2=(Bool.xor x.2.2 opp)))
instance binEdgeDec {L:Type} [LinearOrder L] (cyc:L → Bool) (opp:Bool) (x y:Cell L):
    Decidable (binEdge cyc opp x y) := by unfold binEdge;infer_instance
theorem binEdge_asym {L:Type} [LinearOrder L] (cyc:L → Bool) (opp:Bool) (x y:Cell L) :
    binEdge cyc opp x y → ¬binEdge cyc opp y x := fun e b=>(by decide : ∀u v:Fin 3,v=u+1 → u≠v+1) _ _ e.1 b.1

theorem cell_cost {L:Type} [LinearOrder L] [Fintype L] (cyc:L → Bool) (opp:Bool) (t:CountTable L) :
    quadraticBins (lookup t) (fun u v=>arr (binEdge cyc opp u v)) = modelCost cyc opp t := by
  let ext (i:Fin 3) (b d:L) (u v:Bool) := if b < d then t i b u*t (i+1) d v else 0
  let int (i:Fin 3) (b d:L) (u v:Bool) := if d=b ∧ cyc b=true ∧ v=Bool.xor u opp then t i b u*t (i+1) d v else 0
  have row (i:Fin 3) (b:L) (u:Bool): (∑y:Cell L,lookup t (i,b,u)*lookup t y*arr (binEdge cyc opp (i,b,u) y))=
      ∑d,(∑v:Bool,(ext i b d u v+int i b d u v)) := by
    rw [Fintype.sum_prod_type]
    calc
      _=∑j:Fin 3,if j=i+1 then ∑d,∑v:Bool,(ext i b d u v+int i b d u v) else 0 := by
        apply sum_congr rfl;intro j _
        by_cases color:j=i+1
        · subst j;rw [Fintype.sum_prod_type,if_pos rfl]
          apply sum_congr rfl; intro d _;apply sum_congr rfl;intro v _
          by_cases lt:b < d
          · have neq:=ne_of_lt lt;simp [lookup,arr,binEdge,ext,int,lt,neq,Ne.symm neq]
          · by_cases eq:b=d
            · subst d;simp [lookup,arr,binEdge,ext,int,mul_ite]
            · simp [lookup,arr,binEdge,ext,int,lt,eq,Ne.symm eq]
        · simp [lookup,arr,binEdge,color]
      _=_:=by simp
  have extSum (i:Fin 3) (b d:L) : (∑u:Bool,∑v:Bool,ext i b d u v)=
      if b < d then colorTotal t i b*colorTotal t (i+1) d else 0 := by
    by_cases h:b < d
    · simp [ext,colorTotal,h];ring
    · simp [ext,h]
  have intSum (i:Fin 3) (b d:L) : (∑u:Bool,∑v:Bool,int i b d u v)=
      if d=b then (if cyc b then t i b false*t (i+1) b opp+t i b true*t (i+1) b (!opp) else 0) else 0 := by
    by_cases h:d=b
    · subst d;cases eq:cyc b <;> cases opp <;> simp [int,eq,add_comm]
    · simp [int,h]
  have base : quadraticBins (lookup t) (fun u v=>arr (binEdge cyc opp u v))=
      ∑i,∑b,∑u:Bool,∑d,∑v:Bool,(ext i b d u v+int i b d u v) := by
    unfold quadraticBins;rw [Fintype.sum_prod_type];apply sum_congr rfl;intro i _
    rw [Fintype.sum_prod_type];apply sum_congr rfl; intro b _;apply sum_congr rfl;intro u _
    exact row i b u
  rw [base]
  calc
    _ = ∑i,∑b,∑d,((∑u:Bool,∑v:Bool,ext i b d u v)+(∑u:Bool,∑v:Bool,int i b d u v)) := by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro b _
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun (u:Bool) (d:L)=>∑v:Bool,(ext i b d u v+int i b d u v))]
      simp_rw [sum_add_distrib]
    _ = _ := by
      simp_rw [extSum,intSum,sum_add_distrib];simp only [sum_ite_eq',mem_univ,if_true]
      rfl
end SparseSix

/- # The finite cell labels of the structural supergraph and their real edge relation -/
namespace SparseSix
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
def numPhases:= (∑v:V,O.phase v)+1
theorem phase_lt (v:V) : O.phase v < numPhases A c O := by
  apply Nat.lt_add_one_of_le
  exact Finset.single_le_sum (f:=O.phase) (fun u _=>Nat.zero_le (O.phase u)) (Finset.mem_univ v)
def sideOf (j:Fin 6) : Bool := decide (j.val%2=1)
theorem sideNext : ∀u v:Fin 6,seedColor v=seedColor u+1 →
    (ringAdj u v ↔ sideOf v=Bool.xor (sideOf u) true) := by decide
theorem shade_bij : ∀i:Fin 3,∀s:Bool,∃! j:Fin 6,seedColor j=i∧sideOf j=s := by
  intro i s;unfold ExistsUnique;fin_cases i <;> cases s <;> decide
theorem opposite_three : ∀j:Fin 6,seedColor (j+3)=seedColor j ∧ sideOf (j+3)=!(sideOf j) := by decide
def label (u:V):Cell (Fin (numPhases A c O)) := (c u,⟨O.phase u,phase_lt A c O u⟩,sideOf (O.tag u))
open scoped Classical
noncomputable def cyclicBin (j:Fin (numPhases A c O)):Bool := decide (O.cyc j.val)
theorem oriented_label (x y:V) :
    Dir (B A c O) c x y ↔ binEdge (cyclicBin A c O) true (label A c O x) (label A c O y) := by
  change ((ordinalAdj O.phase O.tag O.cyc c x y) ∧ c y=c x+1) ↔
    c y=c x+1 ∧ ((⟨O.phase x,phase_lt A c O x⟩:Fin (numPhases A c O))<⟨O.phase y,phase_lt A c O y⟩ ∨
      (⟨O.phase x,phase_lt A c O x⟩:Fin (numPhases A c O))=⟨O.phase y,phase_lt A c O y⟩ ∧
      cyclicBin A c O ⟨O.phase x,phase_lt A c O x⟩=true ∧ sideOf (O.tag y)=Bool.xor (sideOf (O.tag x)) true)
  change (_∧_) ↔ _∧(O.phase x < O.phase y ∨ _)
  simp only [Fin.mk.injEq,cyclicBin,decide_eq_true_eq]
  by_cases col:c y=c x+1
  · have nr := next_asym _ _ col
    by_cases same:O.phase x=O.phase y
    · by_cases cy:O.cyc (O.phase x)
      · have cy':O.cyc (O.phase y):=same ▸ cy
        have cc : seedColor (O.tag y)=seedColor (O.tag x)+1 := by
          rw [O.col y cy',O.col x cy,same,col,name_next]
        simp only [ordinalAdj,col,true_and,and_true,same,lt_self_iff_false,false_and,false_or,cy',sideNext _ _ cc]
      · simp [ordinalAdj,col,same,show ¬O.cyc (O.phase y) from same ▸ cy]
    · have nx:c x≠c x+1+1 := by rw [←col];exact nr
      simp [ordinalAdj,col,same,nx]
  · simp [col]
end SparseSix

/- # Counting the two equally large color fibers using the uniform vertex law -/
namespace SparseSix
open Finset
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
open scoped Classical
theorem label_as_type (b:Fin (numPhases A c O)) (h:O.cyc b.val) (i:Fin 3) (u:Bool) :
    ∃ j:Fin 6,seedColor j=nameColor (O.shift b.val) i ∧ sideOf j=u ∧
      ∀v:V,label A c O v=(i,b,u) ↔ O.phase v=b.val∧O.tag v=j := by
  obtain ⟨j,⟨color,side⟩,unique⟩:=shade_bij (nameColor (O.shift b.val) i) u
  refine ⟨j,color,side,?_⟩
  intro v
  constructor
  · intro l
    have cc:=congrArg Prod.fst l
    have bb:=congrArg (fun q:Cell _=>q.2.1.val) l
    have ss:=congrArg (fun q:Cell _=>q.2.2) l
    change O.phase v=b.val at bb; change c v=i at cc
    apply And.intro bb
    apply unique
    refine ⟨?_,ss⟩
    rw [O.col v (bb ▸ h),bb,cc]
  · rintro ⟨bb,jj⟩
    have co:=O.col v (bb ▸ h)
    rw [bb,jj,color] at co
    have cc: c v=i := (name_inj _ _ _ co).symm
    change (c v,(⟨O.phase v,phase_lt A c O v⟩:Fin (numPhases A c O)),sideOf (O.tag v))=_
    rw [cc,jj,side,show (⟨O.phase v,phase_lt A c O v⟩:Fin (numPhases A c O))=b from Fin.ext bb]

theorem unit_fiber_card (w:ℚ) (b:Fin (numPhases A c O)) (i:Fin 3) (u:Bool) (j:Fin 6)
    (test:∀v:V,label A c O v=(i,b,u) ↔ O.phase v=b.val∧O.tag v=j) :
    fiberMass A c O (fun _=>w) b.val j=w*(amount univ (label A c O) (i,b,u):ℕ) := by
  classical
  unfold fiberMass amount bin
  rw [card_filter,Nat.cast_sum,Finset.mul_sum]
  apply sum_congr rfl;intro v _
  by_cases e:label A c O v=(i,b,u)
  · simp [e,(test v).mp e]
  · simp [e,mt (test v).mpr e]

theorem balanced_labels (w:ℚ) (pos:0 < w) (b:Fin (numPhases A c O)) (cy:cyclicBin A c O b=true)
    (bal:∀j:Fin 6,fiberMass A c O (fun _=>w) b.val j=fiberMass A c O (fun _=>w) b.val (j+3))
    (i:Fin 3) :
    amount univ (label A c O) (i,b,true)=amount univ (label A c O) (i,b,false) := by
  have h:O.cyc b.val := by simpa [cyclicBin] using cy
  obtain ⟨j,col,s0,test⟩:=label_as_type A c O b h i false
  obtain ⟨l,col',s1,test'⟩:=label_as_type A c O b h i true
  have u:=shade_bij (nameColor (O.shift b.val) i) true
  obtain ⟨z,_,un⟩:=u
  have lc:l=z:=un _ ⟨col',s1⟩
  have lj:j+3=l := by
    apply (un _ (?_ : seedColor (j+3)=_ ∧ sideOf (j+3)=true)).trans lc.symm
    rw [(opposite_three _).1,(opposite_three _).2,col,s0];exact ⟨rfl,rfl⟩
  have E:=bal j;rw [lj,unit_fiber_card A c O w b i true l test',unit_fiber_card A c O w b i false j test] at E
  have e:=mul_left_cancel₀ (ne_of_gt pos) E
  exact_mod_cast e.symm
end SparseSix

/- # Return a selector in the actual graph using only an aligned window histogram -/
namespace SparseSix
open Finset
variable {V:Type} [Fintype V] [DecidableEq V] (A:V → V → Prop) (c:V → Fin 3)
    (O:OrdinalDescription A c)
open scoped Classical
noncomputable def capacities : CountTable (Fin (numPhases A c O)) := fun i b j=>amount univ (label A c O) (i,b,j)

set_option maxHeartbeats 1400000 in
theorem real_from_virtual (t:CountTable (Fin (numPhases A c O)))
    (bound:∀i b j,t i b j ≤ capacities A c O i b j)
    (evenSides:∀i b,cyclicBin A c O b=true → capacities A c O i b true=capacities A c O i b false) :
    ∃W:Finset V,W.card=totalTake t ∧
      (∑x∈W,∑y∈W,arr (Dir A c x y)) ≤ modelCost (cyclicBin A c O) false t := by
  classical
  let cyc:=cyclicBin A c O
  let r:=reassign cyc (capacities A c O) t
  obtain ⟨le,tots,cost⟩:=aligned_transfer cyc (capacities A c O) t bound evenSides
  have Bnd (k:Cell (Fin (numPhases A c O))):lookup r k ≤ amount univ (label A c O) k := by
    obtain ⟨i,b,j⟩:=k;exact le i b j
  obtain ⟨W,_,counts⟩:=realize_counts univ (label A c O) (lookup r) Bnd
  refine ⟨W,?_,?_⟩
  · rw [←total_bins W (label A c O)];simp_rw [counts]
    apply Eq.trans _ tots;unfold totalTake colorTotal
    rw [Fintype.sum_prod_type];apply sum_congr rfl;intro i _
    rw [Fintype.sum_prod_type];apply sum_congr rfl;intro b _;simp [lookup,add_comm,r]
  · have H (x y:V):arr (Dir A c x y) ≤ arr (binEdge cyc true (label A c O x) (label A c O y)) := by
      by_cases e:Dir A c x y
      · have d:Dir (SparseSix.B A c O) c x y:=⟨O.includeEdge x y e.1,e.2⟩
        have g:binEdge cyc true (label A c O x) (label A c O y):=(oriented_label A c O x y).mp d
        simp [arr,e,g]
      · simp [arr,e]
    calc
      _≤ ∑x∈W,∑y∈W,arr (binEdge cyc true (label A c O x) (label A c O y)) :=
        sum_le_sum fun x _=>sum_le_sum fun y _=>H x y
      _=quadraticBins (amount W (label A c O)) (fun k l=>arr (binEdge cyc true k l)) :=
        quadratic_bin_cost W (label A c O) (fun k l:Cell (Fin (numPhases A c O))=>arr (binEdge cyc true k l))
      _=quadraticBins (lookup r) (fun k l=>arr (binEdge cyc true k l)) := by rw [funext counts]
      _=modelCost cyc true r:=cell_cost cyc true r
      _ ≤ _:=cost
end SparseSix

/- # The common circular ordering of all virtual color/phase/parity cells -/
namespace SparseSix
open Finset
def shade (q:ℕ):Fin 3:=⟨q%3,Nat.mod_lt _ (by decide)⟩
theorem shade_next (q:ℕ):shade (q+1)=shade q+1 := by
  apply Fin.ext;change (q+1)%3=(q%3+1)%3;omega
theorem shade_period (q:ℕ):shade (3+q)=shade q := by apply Fin.ext;change (3+q)%3=q%3;omega
theorem shade_anti : ∀u:Fin 3, u≠u+1 ∧ u≠u+1+1 := by decide
def piece (l:ℕ) (hl:0 < l) (s:ℕ):Cell (Fin l) :=
  let t:=s%(2*l)
  (shade (s/(2*l)),⟨t/2,by have:=Nat.mod_lt s (show 0 < 2*l by omega);dsimp only [t];omega⟩,decide (t%2=1))
def place {l:ℕ} (a:Cell (Fin l)):ℕ:=a.1.val*(2*l)+2*a.2.1.val+ a.2.2.toNat
theorem piece_repr (l:ℕ) (hl:0 < l) (q t:ℕ) (ht:t < 2*l) :
    piece l hl (q*(2*l)+t)=(shade q,⟨t/2,by omega⟩,decide (t%2=1)) := by
  have E:q*(2*l)+t=t+(2*l)*q := by ac_rfl
  simp [piece,E,Nat.add_mul_div_left,_root_.Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt ht,show 0 < 2*l by omega]
theorem place_range {l:ℕ} (a:Cell (Fin l)) : place a < 3*(2*l) := by
  obtain ⟨i,b,j⟩:=a;have h:=b.isLt
  fin_cases i <;> cases j <;> simp [place] <;> omega
theorem piece_place (l:ℕ) (hl:0 < l) (a:Cell (Fin l)) : piece l hl (place a)=a := by
  obtain ⟨i,b,j⟩:=a
  have h:=b.isLt
  simp only [place,Nat.add_assoc]
  have z:2*b.val+j.toNat < 2*l:=by
    cases j
    all_goals simp
    all_goals omega
  rw [piece_repr _ _ _ _ z]
  have c:shade i.val=i:=by apply Fin.ext;exact Nat.mod_eq_of_lt i.isLt
  rw [c];congr 1
  cases j <;> simp [show (2*b.val+1)/2=b.val by omega,show (2*b.val+1)%2=1 by omega]
theorem piece_period (l:ℕ) (hl:0 < l) (s:ℕ) : piece l hl (3*(2*l)+s)=piece l hl s := by
  let d:=2*l;have hd:0 < d:=by dsimp [d];omega
  let q:=s/d; let t:=s%d
  have S:s=q*d+t:=by dsimp [q,t];exact (Nat.div_add_mod' s d).symm
  have tlt:t < 2*l:=Nat.mod_lt _ hd
  calc
    _=piece l hl ((3+q)*(2*l)+t) := by congr 1;rw [Nat.add_mul];change 3*d+s=3*d+q*d+t;omega
    _=_:= by rw [piece_repr _ _ _ _ tlt,shade_period];conv_rhs=>rw [S,piece_repr _ _ _ _ tlt]
theorem place_piece (l:ℕ) (hl:0 < l) (s:ℕ) (hs:s < 3*(2*l)) :
    place (piece l hl s)=s := by
  let d:=2*l;have hd:0 < d:=by dsimp [d];omega
  let q:=s/d;let t:=s%d
  have S:s=q*d+t:=by dsimp [q,t];exact (Nat.div_add_mod' s d).symm
  have tlt:t < 2*l:=Nat.mod_lt _ hd
  have qq:q < 3:= (Nat.div_lt_iff_lt_mul hd).mpr hs
  conv_lhs=>rw [S,piece_repr _ _ _ _ tlt]
  simp only [place,shade,Nat.mod_eq_of_lt qq]
  change q*d+2*(t/2)+(decide (t%2=1)).toNat=s
  by_cases e:t%2=1 <;> simp [e] <;> omega
theorem aligned_gap (l:ℕ) (hl:0 < l) (cyc:Fin l → Bool) (x y:ℕ) (H:x ≤ y)
    (adj:binEdge cyc false (piece l hl x) (piece l hl y) ∨ binEdge cyc false (piece l hl y) (piece l hl x)) :
    x+2*l ≤ y := by
  let d:=2*l;have hd:0 < d:=by dsimp [d];omega
  let q:=x/d;let t:=x%d;let r:=y/d;let u:=y%d
  have X:x=q*d+t:=by dsimp [q,t];exact (Nat.div_add_mod' x d).symm
  have Y:y=r*d+u:=by dsimp [r,u];exact (Nat.div_add_mod' y d).symm
  have tl:t < 2*l:=Nat.mod_lt _ hd;have ul:u < 2*l:=Nat.mod_lt _ hd
  have qr:q ≤ r:=Nat.div_le_div_right H
  rw [X,Y,piece_repr _ _ _ _ tl,piece_repr _ _ _ _ ul] at adj
  by_contra! h
  have near:r ≤ q+1:=by
    by_contra! nn
    have big:=Nat.mul_le_mul_right d (show q+2 ≤ r by omega)
    rw [Nat.add_mul] at big;change x+d > y at h;change t < d at tl;omega
  rcases Nat.eq_or_lt_of_le qr with eq|lt
  · have eq':shade r=shade q:=congrArg shade eq.symm
    rcases adj with e|e
    · exact (shade_anti _).1 (eq'.symm.trans e.1)
    · exact (shade_anti _).1 (eq'.trans e.1)
  · have R:r=q+1:=by omega
    have col:shade r=shade q+1:=by rw [R,shade_next]
    have uu:u < t:=by rw [R,Nat.add_mul,one_mul] at Y;change x+d > y at h;omega
    rcases adj with e|e
    · rcases e.2 with lt|⟨eq,_,side⟩
      · change t/2 < u/2 at lt;omega
      · have eq':t/2=u/2:=congrArg Fin.val eq
        change decide (u%2=1)=Bool.xor (decide (t%2=1)) false at side
        by_cases he:t%2=1 <;> simp [he] at side <;> omega
    · have h':shade q=shade r+1:=e.1
      rw [col] at h';exact (shade_anti _).2 h'
theorem period_reduce {K:Type} (f:ℕ → K) (N:ℕ) (pos:0 < N) (p:∀x,f (N+x)=f x) (x:ℕ) : f x=f (x%N) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small:x < N
    · rw [Nat.mod_eq_of_lt small]
    · have le:N ≤ x:=by omega
      have decomp:x=N+(x-N):=by omega
      have eq:f x=f (x-N):=by conv_lhs=>rw [decomp,p]
      exact eq.trans ((ih (x-N) (by omega)).trans (congrArg f (Nat.mod_eq_sub_mod le).symm))
end SparseSix

/- # Exact multiplicities and a controlled sparse selector from the circular cell histogram -/
namespace SparseSix
open Finset
def flatten {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (s:ℕ):ℕ:=lookup t (piece l hl s)
theorem flatten_period {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (s:ℕ) :
    flatten hl t (3*(2*l)+s)=flatten hl t s:=congrArg (lookup t) (piece_period _ _ _)

theorem exact_pieces {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (N:0 < boundary (flatten hl t) (3*(2*l)))
    (j:Cell (Fin l)) :
    let m:=flatten hl t
    let U:=boundary_unbounded m (3*(2*l)) (flatten_period hl t) N
    amount (range (boundary m (3*(2*l)))) (fun x=>piece l hl (slot m U x)) j=lookup t j := by
  let m:=flatten hl t;let p:=3*(2*l);let U:=boundary_unbounded m p (flatten_period hl t) N
  let e:=place j
  have ep:e < p:=place_range j
  have eq:bin (range (boundary m p)) (fun x=>piece l hl (slot m U x)) j=
      Ico (boundary m e) (boundary m (e+1)) := by
    ext x;rw [bin_mem,mem_range,mem_Ico]
    have b:=slot_bounds m U x
    constructor
    · rintro ⟨le,k⟩
      have sl:slot m U x < p:=by
        by_contra! h
        have hh:=boundary_mono m h;omega
      have slot_eq_e:slot m U x=e:=(place_piece _ _ _ sl).symm.trans (congrArg place k)
      rwa [slot_eq_e] at b
    · rintro ⟨lo,hi⟩
      exact ⟨hi.trans_le (boundary_mono m (by omega)),(congrArg (piece l hl) (slot_eq m U x e lo hi)).trans (piece_place _ _ _)⟩
  change (bin (range (boundary m p)) (fun x=>piece l hl (slot m U x)) j).card=lookup t j
  rw [eq,Nat.card_Ico,boundary_succ,Nat.add_sub_cancel_left]
  exact congrArg (lookup t) (piece_place _ _ _)

theorem flattened_count {l:ℕ} (t:CountTable (Fin l)) : ∑k:Cell (Fin l),lookup t k=totalTake t := by
  rw [Fintype.sum_prod_type];apply sum_congr rfl;intro i _
  rw [Fintype.sum_prod_type];apply sum_congr rfl;intro b _;simp [lookup,colorTotal,add_comm]
theorem flatten_total {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (N:0 < boundary (flatten hl t) (3*(2*l))) :
    boundary (flatten hl t) (3*(2*l))=totalTake t := by
  let m:=flatten hl t;let p:=3*(2*l);let U:=boundary_unbounded m p (flatten_period hl t) N
  have e:=total_bins (range (boundary m p)) (fun x=>piece l hl (slot m U x))
  rw [card_range] at e
  have counts (j:Cell (Fin l)):amount (range (boundary m p)) (fun x=>piece l hl (slot m U x)) j=lookup t j:=exact_pieces hl t N j
  simp_rw [counts] at e
  exact e.symm.trans (flattened_count _)
theorem aligned_half {l:ℕ} (hl:0 < l) (cyc:Fin l → Bool) (t:CountTable (Fin l)) (k:ℕ)
    (N:0 < boundary (flatten hl t) (3*(2*l))) (K:2*k ≤ boundary (flatten hl t) (3*(2*l)))
    (E D M:ℚ) (edges:E+D=∑i:Fin 3,∑u∈range (2*l),colorCounts (flatten hl t) (2*l) i u*
      (prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) (2*l)-prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) u))
    (edgeBound:2*E ≤ ((boundary (flatten hl t) (3*(2*l)):ℚ)-M)*(2*boundary (flatten hl t) (3*(2*l))/5)+M*(boundary (flatten hl t) (3*(2*l))/3))
    (deficit:D ≤ (boundary (flatten hl t) (3*(2*l)):ℚ)*M/30) :
    ∃r:CountTable (Fin l),(∀i b j,r i b j ≤ t i b j) ∧ totalTake r=k ∧ 50*modelCost cyc false r ≤ (totalTake t)^2 := by
  let m:=flatten hl t;let p:=3*(2*l);let n:=boundary m p
  let U:=boundary_unbounded m p (flatten_period hl t) N
  let lab (x:ℕ):=piece l hl (slot m U x)
  have periodic (x:ℕ):lab (n+x)=lab x:=by dsimp only [lab,n];rw [slot_period m p (flatten_period hl t) U x];exact piece_period _ _ _
  have small (x:ℕ):lab x=lab (x%n):=period_reduce lab n N periodic x
  let edge:=binEdge cyc false
  let A (x y:ℕ):Prop:=edge (lab (x%n)) (lab (y%n))∨edge (lab (y%n)) (lab (x%n))
  have gap (x y:ℕ) (ord:x < y) (adj:A x y):slot m U x+2*l ≤ slot m U y := by
    dsimp only [A] at adj;rw [←small,←small] at adj
    exact aligned_gap l hl cyc _ _ (slot_mono m U ord.le) adj
  obtain ⟨a,_,sp⟩:=three_color_frontier m (2*l) k (flatten_period hl t) N K A gap E D M edges edgeBound deficit
  obtain ⟨w,cap,total,cost⟩:=window_take lab edge (binEdge_asym cyc false) n a k N (by change k ≤ boundary (flatten hl t) (3*(2*l));omega)
  let r (i:Fin 3) (b:Fin l) (j:Bool):=w (i,b,j)
  have eq:lookup r=w:=rfl
  refine ⟨r,fun i b j=>(cap (i,b,j)).trans (exact_pieces hl t N (i,b,j)).le,?_,?_⟩
  · rw [←flattened_count,eq,total]
  · have cst:modelCost cyc false r=SparseHalfCircle.windowEdges A a k:=(cell_cost cyc false r).symm.trans cost
    rw [cst,←flatten_total hl t N];exact sp
end SparseSix

/- # Exact first-neighbour energy of the finite ordinal graph table -/
namespace SparseSix
open Finset
def toPhase {l:ℕ} (hl:0 < l) (b:ℕ):Fin l:=⟨b%l,Nat.mod_lt _ hl⟩
theorem phase_val {l:ℕ} (hl:0 < l) (b:Fin l):toPhase hl b.val=b:=Fin.ext (Nat.mod_eq_of_lt b.isLt)
theorem phase_sum {l:ℕ} (hl:0 < l) (f:Fin l → ℚ):
    ∑b∈range l,f (toPhase hl b)=∑b:Fin l,f b := by
  calc
    _=∑b:Fin l,f (toPhase hl b.val) := (Fin.sum_univ_eq_sum_range (fun b=>f (toPhase hl b)) l).symm
    _=_:=by simp_rw [phase_val]
def tableRow {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (i:Fin 3) (b:ℕ) (u:Bool):ℚ:= t i (toPhase hl b) u
theorem flatten_row {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (i:Fin 3) (u:ℕ) (hu:u < 2*l):
    colorCounts (flatten hl t) (2*l) i u=flat2 (tableRow hl t i) u := by
  dsimp only [colorCounts,flatten];rw [piece_repr _ _ _ _ hu]
  have cc:shade i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [cc,lookup,flat2,tableRow,toPhase,Nat.mod_eq_of_lt (by omega : u/2 < l)]
theorem flatten_prefix {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (i:Fin 3) (u:ℕ) (hu:u ≤ 2*l):
    prefixMass (colorCounts (flatten hl t) (2*l) i) u=prefixMass (flat2 (tableRow hl t i)) u := by
  apply sum_congr rfl;intro b bb;exact flatten_row _ _ _ _ ((mem_range.mp bb).trans_le hu)

theorem tail_pay {l:ℕ} (hl:0 < l) (f:Fin l → ℚ) (b:ℕ) (bb:b < l):
    prefixMass (fun d=>f (toPhase hl d)) l-prefixMass (fun d=>f (toPhase hl d)) (b+1)=
      ∑d:Fin l,if toPhase hl b < d then f d else 0 := by
  let v (k:ℕ):=f (toPhase hl k)
  have cut:(range l).filter (·≤b)=range (b+1):=by ext a;simp;omega
  have E:=sum_filter_add_sum_filter_not (s:=range l) (p:=fun k=>k ≤ b) (f:=v)
  rw [cut] at E
  have H := phase_sum hl (fun d=>if toPhase hl b < d then f d else 0)
  rw [←H,←sum_filter]
  have filt:(range l).filter (fun k=> toPhase hl b < toPhase hl k)=(range l).filter (fun k=>¬k ≤ b):=by
    ext a;simp only [mem_filter,mem_range]
    by_cases h:a < l
    · simp [h,toPhase,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt bb,Fin.lt_def]
    · simp [h]
  rw [filt];change _=∑k∈(range l).filter (fun k=>¬k ≤ b),v k
  dsimp only [prefixMass];linarith only [E]

def missed {l:ℕ} (t:CountTable (Fin l)):ℚ:=∑i:Fin 3,∑b:Fin l,(t i b false:ℚ)*t (i+1) b true

theorem row_energy {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)) (i:Fin 3) :
    (∑u∈range (2*l),colorCounts (flatten hl t) (2*l) i u*
      (prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) (2*l)-prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) u))=
    (∑b:Fin l,∑d:Fin l,if b < d then (colorTotal t i b:ℚ)*colorTotal t (i+1) d else 0)+
    (∑b:Fin l,((t i b false:ℚ)*t (i+1) b false+(t i b true:ℚ)*t (i+1) b true))+
    (∑b:Fin l,(t i b false:ℚ)*t (i+1) b true) := by
  let g:=tableRow hl t
  have eq:(∑u∈range (2*l),colorCounts (flatten hl t) (2*l) i u*
      (prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) (2*l)-prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) u))=
      ∑u∈range (2*l),flat2 (g i) u*(prefixMass (flat2 (g (i+1))) (2*l)-prefixMass (flat2 (g (i+1))) u) := by
    apply sum_congr rfl;intro u hu
    have ux:=mem_range.mp hu
    rw [flatten_prefix _ _ _ _ (by omega),flatten_prefix _ _ _ _ ux.le,flatten_row _ _ _ _ ux]
  rw [eq,forward_by_phase]
  have both (j:Fin 3):both2 (g j)=fun b=>(colorTotal t j (toPhase hl b):ℚ) := by
    funext b;simp [both2,g,tableRow,colorTotal]
  simp_rw [both]
  congr 1
  · congr 1
    · rw [←phase_sum hl (fun b=>∑d:Fin l,if b < d then (colorTotal t i b:ℚ)*colorTotal t (i+1) d else 0)]
      apply sum_congr rfl;intro b hb;rw [tail_pay hl (fun d=>(colorTotal t (i+1) d:ℚ)) b (mem_range.mp hb),mul_sum]
      apply sum_congr rfl;intro d _;by_cases h:toPhase hl b < d <;> simp [h]
    · exact phase_sum hl (fun b=>(t i b false:ℚ)*t (i+1) b false+(t i b true:ℚ)*t (i+1) b true)
  · exact phase_sum hl (fun b=>(t i b false:ℚ)*t (i+1) b true)
end SparseSix

/- # For all small cores, the missed rectangles fit inside the degree saving -/
namespace SparseSix
open Finset
def coreOrder {L:Type} (t:CountTable L) (b:L):ℕ:=∑i:Fin 3,colorTotal t i b
def coreCount {L:Type} [Fintype L] (cyc:L → Bool) (t:CountTable L):ℕ:=
  ∑b:L,if cyc b then coreOrder t b else 0
def goodCells {L:Type} (cyc:L → Bool) (t:CountTable L):Prop:=
  (∀i b,cyc b=true → t i b true=t i b false) ∧
  (∀i b,cyc b=false → colorTotal t i b=0 ∨ colorTotal t (i+1) b=0)
theorem cyclic_pay {L:Type} (cyc:L → Bool) (t:CountTable L) (G:goodCells cyc t) (i:Fin 3) (b:L) :
    (t i b false:ℚ)*t (i+1) b false+(t i b true:ℚ)*t (i+1) b true=
      (if cyc b then (t i b false*t (i+1) b true+t i b true*t (i+1) b false:ℕ) else 0) ∧
    (t i b false:ℚ)*t (i+1) b true=
      if cyc b then (colorTotal t i b:ℚ)*colorTotal t (i+1) b/4 else 0 := by
  cases h:cyc b
  · rcases G.2 i b h with e|e
    · obtain ⟨eq,eq'⟩:=Nat.add_eq_zero_iff.mp e;simp [eq,eq']
    · obtain ⟨eq,eq'⟩:=Nat.add_eq_zero_iff.mp e;simp [eq,eq']
  · simp [G.1 _ _ h,colorTotal];ring
theorem table_energy {l:ℕ} (hl:0 < l) (cyc:Fin l → Bool) (t:CountTable (Fin l)) (G:goodCells cyc t) :
    (modelCost cyc true t:ℚ)+missed t=
    ∑i:Fin 3,∑u∈range (2*l),colorCounts (flatten hl t) (2*l) i u*
      (prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) (2*l)-prefixMass (colorCounts (flatten hl t) (2*l) (i+1)) u) := by
  simp_rw [row_energy hl t]
  unfold modelCost outsideCost inCost missed
  push_cast
  simp_rw [sum_add_distrib]
  congr 2
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro b _
  have e:=(cyclic_pay cyc t G i b).1.symm
  push_cast at e;simpa only [Bool.not_true] using e
theorem bound_missed {l:ℕ} (cyc:Fin l → Bool) (t:CountTable (Fin l)) (G:goodCells cyc t) (N:ℚ)
    (small:∀b,cyc b=true → (coreOrder t b:ℚ) ≤ 2*N/5) :
    missed t ≤ N*(coreCount cyc t:ℚ)/30 := by
  unfold missed coreCount
  rw [sum_comm]
  push_cast
  rw [mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_le_sum;intro b _
  simp only [←div_eq_mul_inv]
  have row (i:Fin 3):=(cyclic_pay cyc t G i b).2
  simp_rw [row]
  cases h:cyc b
  · simp
  · simp only [if_true]
    let a:ℚ:=colorTotal t 0 b
    let d:ℚ:=colorTotal t 1 b
    let e:ℚ:=colorTotal t 2 b
    have size:(coreOrder t b:ℚ)=a+d+e:=by
      change ((colorTotal t 0 b+(colorTotal t 1 b+(colorTotal t 2 b+0)):ℕ):ℚ)=_
      simp [a,d,e,add_assoc]
    have lim:=small b h;rw [size] at lim
    have gap:=local_deficit a d e N (by dsimp [a,d,e];positivity) lim
    rw [size]
    change a*d/4+(d*e/4+(e*a/4+0)) ≤ _
    linarith only [gap]
theorem table_sparse {l:ℕ} (hl:0 < l) (cyc:Fin l → Bool) (t:CountTable (Fin l)) (G:goodCells cyc t) (k:ℕ)
    (N:0 < boundary (flatten hl t) (3*(2*l))) (K:2*k ≤ totalTake t)
    (small:∀b,cyc b=true → (coreOrder t b:ℚ) ≤ 2*totalTake t/5)
    (degree:2*(modelCost cyc true t:ℚ) ≤ ((totalTake t:ℚ)-coreCount cyc t)*(2*totalTake t/5)+coreCount cyc t*(totalTake t/3)) :
    ∃r:CountTable (Fin l),(∀i b j,r i b j ≤ t i b j) ∧ totalTake r=k ∧ 50*modelCost cyc false r ≤ (totalTake t)^2 := by
  apply aligned_half hl cyc t k N _ (modelCost cyc true t) (missed t) (coreCount cyc t) (table_energy hl cyc t G)
  · rwa [flatten_total hl t N]
  · rw [flatten_total hl t N];exact bound_missed cyc t G _ small
  · rwa [flatten_total hl t N]
end SparseSix

/- # Exact energy and core cardinality of the ordinal supergraph on the actual vertices -/
namespace SparseSix
open Finset
def cellFlag {l:ℕ} (cyc:Fin l → Bool) (k:Cell (Fin l)):ℕ:=if cyc k.2.1 then 1 else 0
theorem core_sum {l:ℕ} (cyc:Fin l → Bool) (t:CountTable (Fin l)) :
    ∑k:Cell (Fin l),lookup t k*cellFlag cyc k=coreCount cyc t := by
  rw [Fintype.sum_prod_type]
  calc
    _=∑i,∑b:Fin l,if cyc b then colorTotal t i b else 0 := by
      apply sum_congr rfl;intro i _
      rw [Fintype.sum_prod_type];apply sum_congr rfl;intro b _
      cases hb:cyc b <;> simp [lookup,cellFlag,colorTotal,hb,add_comm]
    _=_:=by
      rw [sum_comm]
      apply sum_congr rfl;intro b _
      cases h:cyc b <;> simp [coreOrder]
def cellEquiv (l:ℕ) (hl:0 < l) : Fin (3*(2*l)) ≃ Cell (Fin l) where
  toFun x:=piece l hl x.val
  invFun x:=⟨place x,place_range x⟩
  left_inv x:=Fin.ext (place_piece l hl x.val x.isLt)
  right_inv x:=piece_place _ _ x
theorem flatten_size {l:ℕ} (hl:0 < l) (t:CountTable (Fin l)):
    boundary (flatten hl t) (3*(2*l))=totalTake t := by
  calc
    _=∑j:Fin (3*(2*l)),lookup t (cellEquiv l hl j) := (Fin.sum_univ_eq_sum_range (flatten hl t) _).symm
    _=∑j:Cell (Fin l),lookup t j:=(cellEquiv l hl).sum_comp _
    _=totalTake t:=flattened_count _

variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
open scoped Classical
theorem cap_size : totalTake (capacities A c O)=Fintype.card V := by
  have C:lookup (capacities A c O)=amount univ (label A c O):=by funext x; obtain ⟨i,b,j⟩:=x; rfl
  rw [←flattened_count,C];simpa only [card_univ] using total_bins (univ:Finset V) (label A c O)
theorem cap_core : coreCount (cyclicBin A c O) (capacities A c O)=∑x:V,cellFlag (cyclicBin A c O) (label A c O x) := by
  rw [←core_sum];exact (group_bins (univ:Finset V) (label A c O) (cellFlag _)).symm
theorem cap_oriented : modelCost (cyclicBin A c O) true (capacities A c O)=∑x:V,∑y:V,arr (Dir (B A c O) c x y) := by
  rw [←cell_cost]
  calc
    _=∑x:V,∑y:V,arr (binEdge (cyclicBin A c O) true (label A c O x) (label A c O y)) :=
        (quadratic_bin_cost (univ:Finset V) (label A c O) (fun k j:Cell (Fin (numPhases A c O))=>arr (binEdge (cyclicBin A c O) true k j))).symm
    _=_:=by
      apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
      by_cases h:Dir (B A c O) c x y
      · simp [arr,h,(oriented_label A c O x y).mp h]
      · simp [arr,h,mt (oriented_label A c O x y).mpr h]

theorem cap_degrees : 2*modelCost (cyclicBin A c O) true (capacities A c O)=∑x:V,∑y:V,arr (B A c O y x) := by
  let G:=B A c O
  let D (x y:V):=arr (Dir G c x y)
  have sym:=ordinal_sym O.phase O.tag O.cyc c
  have prop:=ordinal_proper O.phase O.tag O.cyc c O.shift O.col
  have pair (x y:V):arr (G y x)=D y x+D x y:=by
    by_cases h:G y x
    · have h':G x y:=sym _ _ h
      rcases next_unique _ _ (prop y x h) with f|r
      · simp [arr,D,Dir,h,h',f,(shade_anti (c y)).2]
      · simp [arr,D,Dir,h,h',r,(shade_anti (c x)).2]
    · have h':¬G x y:=mt (sym x y) h
      simp [arr,D,Dir,h,h']
  rw [cap_oriented]
  change 2*(∑x:V,∑y:V,D x y)=∑x:V,∑y:V,arr (G y x)
  simp_rw [pair,sum_add_distrib]
  rw [sum_comm (f:=fun (x y:V)=>D y x),two_mul]
theorem cap_good (w:ℚ) (pos:0 < w) (bal:∀k,O.cyc k → ∀j:Fin 6,
    fiberMass A c O (fun _=>w) k j=fiberMass A c O (fun _=>w) k (j+3)) :
    goodCells (cyclicBin A c O) (capacities A c O) := by
  constructor
  · intro i b cy;exact balanced_labels A c O w pos b cy (bal _ (by simpa [cyclicBin] using cy)) i
  · intro i b no
    have non:¬O.cyc b.val:=by simpa [cyclicBin] using no
    by_contra! h
    have get (j:Fin 3) (p:colorTotal (capacities A c O) j b≠0):∃v:V,O.phase v=b.val∧c v=j := by
      have ex:∃u:Bool,0 < capacities A c O j b u := by
        by_contra! bad
        have f:=bad false;have s:=bad true
        dsimp only [colorTotal] at p;omega
      obtain ⟨u,uu⟩:=ex
      obtain ⟨v,hv⟩:=card_pos.mp uu
      have vv:=((bin_mem _ _ _ _).mp hv).2
      exact ⟨v,congrArg (fun k:Cell (Fin (numPhases A c O))=>k.2.1.val) vv,congrArg Prod.fst vv⟩
    obtain ⟨x,bx,cx⟩:=get i h.1
    obtain ⟨y,by',cy⟩:=get _ h.2
    have same:=O.singletonPhase x y (bx.trans by'.symm) (bx ▸ non)
    exact (next_neq i) (cy.symm.trans ((congrArg c same).symm.trans cx))
end SparseSix

/- # The real degree saving on the cyclic vertices gives an actual small-core sparse half -/
namespace SparseSix
open Finset
open scoped Classical
noncomputable def degNat {V:Type} [Fintype V] (G:V → V → Prop) (x:V):ℕ:=∑y:V,arr (G y x)
theorem unit_degree {V:Type} [Fintype V] (G:V → V → Prop) [DecidableRel G] (w:ℚ) (x:V):
    degreeR (fun _=>w) G x=w*degNat G x:=by
  unfold degreeR degNat
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl;intro y _
  by_cases h:G y x <;> simp [h,arr]
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
theorem independent_neighborhoods
    (tri:∀x y z,B A c O x y → B A c O x z → B A c O y z → False)
    (alpha:∀S:Finset V,(∀x∈S,∀y∈S,¬A x y) → 5*S.card ≤ 2*Fintype.card V) (x:V) :
    (degNat (B A c O) x:ℚ) ≤ 2*Fintype.card V/5 := by
  let G:=B A c O
  let S:=univ.filter (fun y=>G y x)
  have iid (y:V) (hy:y∈S) (z:V) (hz:z∈S) (e:A y z):False:=
    tri y z x (O.includeEdge _ _ e) (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have E:S.card=degNat G x:=by dsimp only [S,degNat,arr];rw [card_filter]
  have h:=alpha S iid;rw [E] at h
  have h':5*(degNat (B A c O) x:ℚ) ≤ 2*Fintype.card V:=by exact_mod_cast h
  linarith
theorem saved_degree (maxdeg:∀x,(degNat (B A c O) x:ℚ) ≤ 2*Fintype.card V/5)
    (onCore:∀x,O.cyc (O.phase x) → (degNat (B A c O) x:ℚ)=Fintype.card V/3) :
    let t:=capacities A c O
    let cyc:=cyclicBin A c O
    2*(modelCost cyc true t:ℚ) ≤ ((totalTake t:ℚ)-coreCount cyc t)*(2*totalTake t/5)+coreCount cyc t*(totalTake t/3) := by
  let t:=capacities A c O;let cyc:=cyclicBin A c O
  let q:ℚ:=Fintype.card V
  let flag (x:V):ℚ:=cellFlag cyc (label A c O x)
  have px (x:V): (degNat (B A c O) x:ℚ) ≤ (1-flag x)*(2*q/5)+flag x*(q/3) := by
    by_cases h:O.cyc (O.phase x)
    · have eq:flag x=1:=by simp [flag,cellFlag,cyc,label,cyclicBin,h]
      simp [eq,q,onCore x h]
    · have eq:flag x=0:=by simp [flag,cellFlag,cyc,label,cyclicBin,h]
      simpa only [eq,sub_zero,one_mul,zero_mul,add_zero] using maxdeg x
  have E:2*(modelCost cyc true t:ℚ)=∑x:V,(degNat (B A c O) x:ℚ):=by
    exact_mod_cast cap_degrees A c O
  have F:(coreCount cyc t:ℚ)=∑x:V,flag x:=by
    change ((coreCount (cyclicBin A c O) (capacities A c O):ℕ):ℚ)=∑x:V,(cellFlag (cyclicBin A c O) (label A c O x):ℚ)
    rw [cap_core,Nat.cast_sum]
  have ident:∑x:V,((1-flag x)*(2*q/5)+flag x*(q/3))=(q-∑x:V,flag x)*(2*q/5)+(∑x:V,flag x)*(q/3):=by
    rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib];simp [q]
  change 2*(modelCost cyc true t:ℚ) ≤ ((totalTake t:ℚ)-coreCount cyc t)*(2*totalTake t/5)+coreCount cyc t*(totalTake t/3)
  rw [show totalTake t=Fintype.card V from cap_size A c O,E,F,←ident]
  exact sum_le_sum (fun x _=>px x)
theorem actual_small_sparse (cardPos:0 < Fintype.card V) (k:ℕ) (half:2*k ≤ Fintype.card V)
    (good:goodCells (cyclicBin A c O) (capacities A c O))
    (small:∀b,cyclicBin A c O b=true → (coreOrder (capacities A c O) b:ℚ) ≤ 2*Fintype.card V/5)
    (maxdeg:∀x,(degNat (B A c O) x:ℚ) ≤ 2*Fintype.card V/5)
    (onCore:∀x,O.cyc (O.phase x) → (degNat (B A c O) x:ℚ)=Fintype.card V/3) :
    ∃W:Finset V,W.card=k ∧ 50*(∑x∈W,∑y∈W,arr (Dir A c x y)) ≤ (Fintype.card V)^2 := by
  let t:=capacities A c O;let cyc:=cyclicBin A c O;let l:=numPhases A c O
  have hl:0 < l:=by dsimp [l,numPhases];omega
  have tot:totalTake t=Fintype.card V:=cap_size A c O
  obtain ⟨r,bnd,sz,budget⟩:=table_sparse hl cyc t good k (by rw [flatten_size,tot];exact cardPos)
    (by rwa [tot]) (by rw [tot];exact small) (saved_degree A c O maxdeg onCore)
  obtain ⟨W,ss,e⟩:=real_from_virtual A c O r bnd good.1
  rw [tot] at budget
  exact ⟨W,ss.trans sz,(Nat.mul_le_mul_left 50 e).trans budget⟩
end SparseSix

/- # A genuine sparse half unless some real six-cycle component has more than two fifths of all vertices -/
namespace SparseSix
open Finset
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem large_or_sparse (A:V → V → Prop) [DecidableRel A] (c:V → Fin 3)
    (cardPos:0 < Fintype.card V) (proper:∀x y,A x y → c x≠c y)
    (tri:∀x y z,A x y → A x z → A y z → False)
    (sym:∀x y,A x y → A y x)
    (floor:∀y,Fintype.card V ≤ 3*degNat A y)
    (alpha:∀S:Finset V,(∀x∈S,∀y∈S,¬A x y) → 5*S.card ≤ 2*Fintype.card V)
    (k:ℕ) (half:2*k ≤ Fintype.card V) :
    (∃W:Finset V,W.card=k ∧ 50*(∑x∈W,∑y∈W,arr (Dir A c x y)) ≤ (Fintype.card V)^2) ∨
    (∃(O:OrdinalDescription A c) (b:Fin (numPhases A c O)),cyclicBin A c O b=true ∧
      2*(Fintype.card V:ℚ)/5 < coreOrder (capacities A c O) b ∧
      goodCells (cyclicBin A c O) (capacities A c O) ∧
      (∀x y z,B A c O x y → B A c O x z → B A c O y z → False) ∧
      (∀x,Fintype.card V ≤ 3*degNat (B A c O) x) ∧
      (∀x,O.cyc (O.phase x) → (degNat (B A c O) x:ℚ)=Fintype.card V/3)) := by
  let n:ℚ:=Fintype.card V
  have pos:0 < n:=by dsimp only [n];exact_mod_cast cardPos
  let w:ℚ:=1/n
  have pw:0 < w:=one_div_pos.mpr pos
  have tot:(∑_x:V,w)=1:=by simp [w,n,show (Fintype.card V:ℚ)≠0 by exact ne_of_gt pos]
  have F (x:V):1/3 ≤ degreeR (fun _:V=>w) A x:=by
    rw [unit_degree]
    have h:n ≤ 3*(degNat A x:ℚ):=by dsimp only [n];exact_mod_cast floor x
    change 1/3 ≤ 1/n*_
    rw [one_div_mul_eq_div,le_div_iff₀ pos];linarith
  obtain ⟨O,_,triangle,minimum,exactDeg,bal⟩:=structure_third A c (fun _=>w) (fun _=>pw) tot proper tri sym F
  have G:=cap_good A c O w pw bal
  have M (x:V):Fintype.card V ≤ 3*degNat (B A c O) x:=by
    have d:=minimum x
    rw [unit_degree] at d
    change 1/3 ≤ 1/n*_ at d
    rw [one_div_mul_eq_div,le_div_iff₀ pos] at d
    have h:n ≤ 3*(degNat (B A c O) x:ℚ):=by linarith
    dsimp only [n] at h;exact_mod_cast h
  have core (x:V) (b:O.cyc (O.phase x)):(degNat (B A c O) x:ℚ)=Fintype.card V/3:=by
    have d:=exactDeg x b
    rw [unit_degree] at d
    change 1/n*_=1/3 at d
    rw [one_div_mul_eq_div,div_eq_iff (ne_of_gt pos)] at d
    change _=n/3;linarith
  by_cases small:∀b,cyclicBin A c O b=true → (coreOrder (capacities A c O) b:ℚ) ≤ 2*Fintype.card V/5
  · exact Or.inl (actual_small_sparse A c O cardPos k half G small (independent_neighborhoods A c O triangle alpha) core)
  · push Not at small
    obtain ⟨b,hb,gt⟩:=small;exact Or.inr ⟨O,b,hb,gt,G,triangle,M,core⟩
end SparseSix

/- # The nine true vertex types seen from one cyclic ordinal component -/
namespace SparseSix
open Finset
abbrev HeavyKey:Type:=(Fin 3 × Bool) ⊕ Fin 3
def seeCore (i:Fin 3) (u:Bool):HeavyKey → Prop
  | .inl (j,v) => i≠j ∧ u≠v
  | .inr j => i=j
instance decSeeCore (i:Fin 3) (u:Bool) (k:HeavyKey):Decidable (seeCore i u k):=by cases k with
  | inl a=>rcases a with ⟨j,v⟩;dsimp [seeCore];infer_instance
  | inr j=>dsimp [seeCore];infer_instance
theorem ring_as_bits : ∀u v:Fin 6,ringAdj u v ↔ seedColor u≠seedColor v ∧ sideOf u≠sideOf v:=by decide
theorem back_two : ∀u v:Fin 3,v=u+1 ↔ u=v+2:=by decide
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
def coreMark (b:Fin (numPhases A c O)) (v:V):HeavyKey:=
  if O.phase v=b.val then .inl (c v,sideOf (O.tag v))
  else .inr (if O.phase v < b.val then c v+1 else c v+2)
theorem inside_mark (b:Fin (numPhases A c O)) (i:Fin 3) (u:Bool) (v:V):
    coreMark A c O b v=.inl (i,u) ↔ label A c O v=(i,b,u) := by
  by_cases h:O.phase v=b.val
  · have eq:(⟨O.phase v,phase_lt A c O v⟩:Fin (numPhases A c O))=b:=Fin.ext h
    simp [coreMark,h,label]
  · have eq:(⟨O.phase v,phase_lt A c O v⟩:Fin (numPhases A c O))≠b:=fun e=>h (congrArg Fin.val e)
    simp [coreMark,h,label,eq]
theorem inside_adj (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true) (x y:V) (xx:O.phase x=b.val):
    B A c O x y ↔ seeCore (c x) (sideOf (O.tag x)) (coreMark A c O b y) := by
  have cy:O.cyc b.val:=by simpa [cyclicBin] using cb
  rcases lt_trichotomy (O.phase y) b.val with lo|eq|hi
  · simp [B,ordinalAdj,xx,coreMark,ne_of_lt lo,ne_of_gt lo,lo,not_lt_of_ge lo.le,seeCore]
  · have cxy:seedColor (O.tag x)=seedColor (O.tag y) ↔ c x=c y:=by
      rw [O.col x (xx ▸ cy),O.col y (eq ▸ cy),xx,eq]
      exact ⟨name_inj _ _ _,congrArg (nameColor _)⟩
    simp [B,ordinalAdj,xx,eq,cy,coreMark,seeCore,ring_as_bits,cxy]
  · simp [B,ordinalAdj,xx,coreMark,ne_of_lt hi,ne_of_gt hi,hi,not_lt_of_ge hi.le,seeCore,back_two]
theorem type_witness (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true) (i:Fin 3) (u:Bool):
    ∃v:V,coreMark A c O b v=.inl (i,u) := by
  have cy:O.cyc b.val:=by simpa [cyclicBin] using cb
  obtain ⟨j,_,_,jj⟩:=label_as_type A c O b cy i u
  obtain ⟨v,present,_⟩:=O.witness b.val cy
  exact ⟨v j,(inside_mark A c O b i u _).mpr ((jj _).mpr (present j))⟩
theorem type_same (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true) (x y:V) (i:Fin 3) (u:Bool)
    (hx:coreMark A c O b x=.inl (i,u)):B A c O x y ↔ seeCore i u (coreMark A c O b y) := by
  have l:=(inside_mark A c O b i u x).mp hx
  have col:c x=i:=congrArg Prod.fst l
  have ph:O.phase x=b.val:=congrArg (fun k:Cell _=>k.2.1.val) l
  have side:sideOf (O.tag x)=u:=congrArg (fun k:Cell _=>k.2.2) l
  exact (inside_adj A c O b cb x y ph).trans (by rw [col,side])
open scoped Classical
theorem exterior_independent (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true)
    (tri:∀x y z,B A c O x y → B A c O x z → B A c O y z → False)
    (i:Fin 3) (x y:V) (hx:coreMark A c O b x=.inr i) (hy:coreMark A c O b y=.inr i) :
    ¬B A c O x y := by
  obtain ⟨w,hw⟩:=type_witness A c O b cb i false
  exact tri w x y ((type_same A c O b cb w x i false hw).mpr (by rw [hx];exact rfl))
     ((type_same A c O b cb w y i false hw).mpr (by rw [hy];exact rfl))
theorem type_count (b:Fin (numPhases A c O)) (i:Fin 3) (h:Bool) :
    amount univ (coreMark A c O b) (.inl (i,h))=capacities A c O i b h := by
  unfold amount capacities
  congr 1;ext v;simp only [bin_mem,mem_univ,true_and];exact inside_mark A c O b i h v
end SparseSix

/- # Exact integer costs of heavy-component selectors using the nine real vertex classes -/
namespace SparseSix
open Finset
def heavyRate : HeavyKey → HeavyKey → ℕ
  | .inl (i,u), z=>arr (seeCore i u z)
  | .inr i, .inl (j,_)=>arr (j=i)
  | .inr i, .inr j=>arr (i≠j)
def keys (e:ℕ) (g:Fin 3 → Bool → ℕ):HeavyKey → ℕ
  | .inl (i,j)=>g i j
  | .inr j=> if j=0 then e else 0
def six (a b c d e f:ℕ) (i:Fin 3) (j:Bool):ℕ:=
  if i=0 then (if j then b else a) else if i=1 then (if j then d else c) else (if j then f else e)
theorem finite_key_sum (f:HeavyKey → ℕ): ∑k:HeavyKey,f k =
    f (.inl (0,false))+f (.inl (0,true))+f (.inl (1,false))+f (.inl (1,true))+
    f (.inl (2,false))+f (.inl (2,true))+f (.inr 0)+f (.inr 1)+f (.inr 2) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [Fin.sum_univ_three,add_assoc,add_comm]
@[simp] theorem shade_two_zero:(2:Fin 3)≠0:=by decide
@[simp] theorem shade_two_one:(2:Fin 3)≠1:=by decide
@[simp] theorem shade_zero_two:(0:Fin 3)≠2:=by decide
@[simp] theorem shade_one_two:(1:Fin 3)≠2:=by decide
theorem key_count (e a b c d f g:ℕ):
    (∑k:HeavyKey,keys e (six a b c d f g) k)=e+a+b+c+d+f+g := by
  rw [finite_key_sum];norm_num [keys,six];omega
theorem key_energy (e a b c d f g:ℕ):
    quadraticBins (keys e (six a b c d f g)) heavyRate=
    2*(e*(a+b)+a*(d+g)+b*(c+f)+c*g+d*f) := by
  unfold quadraticBins
  simp_rw [finite_key_sum]
  norm_num [keys,six,heavyRate,seeCore,arr]
  ring
open scoped Classical
theorem realize_heavy {V:Type} [Fintype V] [DecidableEq V] (R:V → V → Prop) (lab:V → HeavyKey)
    (bound:∀x y,R x y → heavyRate (lab x) (lab y)=1)
    (e a b c d f g:ℕ) (ok:∀k,keys e (six a b c d f g) k ≤ amount univ lab k) :
    ∃W:Finset V,W.card=e+a+b+c+d+f+g ∧
      (∑x∈W,∑y∈W,arr (R x y)) ≤ 2*(e*(a+b)+a*(d+g)+b*(c+f)+c*g+d*f) := by
  let t:=keys e (six a b c d f g)
  obtain ⟨W,_,counts⟩:=realize_counts univ lab t ok
  have C:amount W lab=t:=funext counts
  refine ⟨W,?_,?_⟩
  · rw [←total_bins W lab,C,key_count]
  · calc
      _≤ ∑x∈W,∑y∈W,heavyRate (lab x) (lab y) := by
        apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
        by_cases h:R x y
        · simp [arr,h,bound x y h]
        · simp [arr,h]
      _=quadraticBins (amount W lab) heavyRate:=quadratic_bin_cost W lab heavyRate
      _=_:=by rw [C,key_energy]
theorem three_ordered (g:Fin 3 → ℕ):∃i j k:Fin 3,i≠j ∧ j≠k ∧ i≠k ∧ g k ≤ g j ∧ g j ≤ g i := by
  rcases le_total (g 0) (g 1) with a|a
  · rcases le_total (g 1) (g 2) with b|b
    · exact ⟨2,1,0,by decide,by decide,by decide,a,b⟩
    · rcases le_total (g 0) (g 2) with c|c
      · exact ⟨1,2,0,by decide,by decide,by decide,c,b⟩
      · exact ⟨1,0,2,by decide,by decide,by decide,c,a⟩
  · rcases le_total (g 0) (g 2) with b|b
    · exact ⟨2,0,1,by decide,by decide,by decide,a,b⟩
    · rcases le_total (g 1) (g 2) with c|c
      · exact ⟨0,2,1,by decide,by decide,by decide,c,b⟩
      · exact ⟨0,1,2,by decide,by decide,by decide,c,a⟩
end SparseSix

/- # The two-colour integer construction on a heavy component -/
namespace SparseSix
open Finset
theorem scaled_small (q b c D:ℕ) (lo:4*q ≤ 5*(b+c)) (hi:b+c+D=q):
    50*(2*b*c+2*q*D) ≤ (6*q)^2 := by
  have E:(b:ℤ)+c+D=q:=by exact_mod_cast hi
  have L:4*(q:ℤ) ≤ 5*(b+c):=by exact_mod_cast lo
  have D0:0 ≤ (D:ℤ):=by positivity
  have h:=mul_nonneg (sub_nonneg.mpr L) (show (0:ℤ) ≤ 16*q-5*(b+c) by omega)
  have z:50*(2*(b:ℤ)*c+2*q*D) ≤ (6*(q:ℤ))^2:=by
    nlinarith only [h,sq_nonneg ((b:ℤ)-c),congrArg (fun x:ℤ=>x*(100*q)) E]
  exact_mod_cast z
theorem scaled_large (q b c D:ℕ) (ord:c ≤ b) (lo:q ≤ b+c) (cut:25*(b+c) ≤ 36*q ∨ 19*c ≤ 13*q)
    (de:D+b=q+c):50*b*D ≤ (6*q)^2 := by
  have E:(D:ℤ)+b=q+c:=by exact_mod_cast de
  have CB:(c:ℤ) ≤ b:=by exact_mod_cast ord
  have BQ:(q:ℤ) ≤ b+c:=by exact_mod_cast lo
  have q0:0 ≤ (q:ℤ):=by positivity
  have de':(D:ℤ)=q+c-b:=by omega
  have bd:50*(b:ℤ)*D ≤ (6*(q:ℤ))^2:=by
    rw [de']
    rcases cut with h|h
    · have h':25*((b:ℤ)+c) ≤ 36*q:=by exact_mod_cast h
      have mul:=mul_nonneg (sub_nonneg.mpr CB) (sub_nonneg.mpr BQ)
      have mul':=mul_nonneg q0 (sub_nonneg.mpr h')
      nlinarith only [mul,mul',sq_nonneg ((b:ℤ)-c)]
    · have h':19*(c:ℤ) ≤ 13*q:=by exact_mod_cast h
      have h'':0 ≤ (32*(q:ℤ)+19*(q+c)):=by positivity
      have mul:=mul_nonneg (sub_nonneg.mpr h') h''
      nlinarith only [mul,sq_nonneg (2*(b:ℤ)-q-c),sq_nonneg (q:ℤ)]
  exact_mod_cast bd

def enough (f:HeavyKey → ℕ) (e a b c:ℕ):Prop :=
  e ≤ f (.inr 0) ∧ (∀j,a ≤ f (.inl (0,j))) ∧ (∀j,b ≤ f (.inl (1,j))) ∧ (∀j,c ≤ f (.inl (2,j)))
theorem fits (f:HeavyKey → ℕ) (e a b c:ℕ) (cap:enough f e a b c)
    (a0 a1 b0 b1 c0 c1:ℕ) (aa:a0 ≤ a∧a1 ≤ a) (bb:b0 ≤ b∧b1 ≤ b) (cc:c0 ≤ c∧c1 ≤ c) :
    ∀k,keys e (six a0 a1 b0 b1 c0 c1) k ≤ f k := by
  rintro (⟨i,u⟩|i)
  · fin_cases i <;> cases u <;> simp only [keys,six] <;> norm_num <;>
      first | exact aa.1.trans (cap.2.1 _) | exact aa.2.trans (cap.2.1 _) |
              exact bb.1.trans (cap.2.2.1 _) | exact bb.2.trans (cap.2.2.1 _) |
              exact cc.1.trans (cap.2.2.2 _) | exact cc.2.trans (cap.2.2.2 _)
  · fin_cases i <;> norm_num [keys];exact cap.1
open scoped Classical
theorem pair_selector {V:Type} [Fintype V] [DecidableEq V] (R:V → V → Prop) (lab:V → HeavyKey)
    (bound:∀x y,R x y → heavyRate (lab x) (lab y)=1)
    (q e a b c:ℕ) (cap:enough (amount univ lab) e a b c) (ord:c ≤ b) (degree:e+b+c=2*q)
    (mass:12*q ≤ 10*(a+b+c)) (spare:e+2*b ≤ 3*q)
    (lo:4*q ≤ 5*(b+c)) (cut:25*(b+c) ≤ 36*q ∨ 19*c ≤ 13*q) :
    ∃W:Finset V,W.card=3*q ∧ 25*(∑x∈W,∑y∈W,arr (R x y)) ≤ (6*q)^2 := by
  by_cases small:b+c ≤ q
  · let D:=q-(b+c);have DE:b+c+D=q:=by dsimp only [D];omega
    let x:=min a D;let y:=D-x
    have X:x ≤ a∧y ≤ a∧x+y=D:=by dsimp only [x,y];omega
    obtain ⟨W,sz,cost⟩:=realize_heavy R lab bound e x y b b c c
      (fits _ _ _ _ _ cap x y b b c c ⟨X.1,X.2.1⟩ ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩)
    have A:e*(x+y)+x*(b+c)+y*(b+c)+b*c+b*c=2*b*c+2*q*D:=by
      calc
        _=2*b*c+(e+b+c)*(x+y):=by ring
        _=_:=by rw [degree,X.2.2]
    rw [A] at cost
    exact ⟨W,by omega,(Nat.mul_le_mul_left 25 cost).trans (by simpa only [←Nat.mul_assoc] using scaled_small q b c D lo DE)⟩
  · let D:=3*q-e-2*b;have DE:D+b=q+c:=by dsimp only [D];omega
    let x:=min c D;let y:=D-x
    have X:x ≤ c∧y ≤ c∧x+y=D:=by dsimp only [x,y];omega
    obtain ⟨W,sz,cost⟩:=realize_heavy R lab bound e 0 0 b b x y
      (fits _ _ _ _ _ cap 0 0 b b x y ⟨Nat.zero_le _,Nat.zero_le _⟩ ⟨le_rfl,le_rfl⟩ ⟨X.1,X.2.1⟩)
    simp only [zero_add,zero_mul,mul_zero,add_zero] at cost sz
    have A:b*y+b*x=b*D:=by rw [←Nat.mul_add,Nat.add_comm y x,X.2.2]
    rw [A] at cost
    exact ⟨W,by omega,(Nat.mul_le_mul_left 25 cost).trans (by simpa only [←Nat.mul_assoc] using scaled_large q b c D ord (by omega) cut DE)⟩
end SparseSix

/- # Any ordering of the three colors gives an exact heavy-component test -/
namespace SparseSix
open Finset
def orderName (i j:Fin 3) (z:Fin 3):Fin 3:=if z=i then 0 else if z=j then 1 else 2
def undoName (i j k:Fin 3) (z:Fin 3):Fin 3:=if z=0 then i else if z=1 then j else k
theorem names_law : ∀ i j k:Fin 3,i≠j → j≠k → i≠k → (∀z,undoName i j k (orderName i j z)=z) ∧ (∀z,orderName i j (undoName i j k z)=z) := by decide
def colorPerm (i j k:Fin 3) (ij:i≠j) (jk:j≠k) (ik:i≠k):Equiv.Perm (Fin 3):=
  ⟨orderName i j,undoName i j k,(names_law i j k ij jk ik).1,(names_law i j k ij jk ik).2⟩
def keyPerm (p:Equiv.Perm (Fin 3)):Equiv.Perm HeavyKey:=
  Equiv.sumCongr (Equiv.prodCongr p (Equiv.refl Bool)) p
theorem rename_rate (p:Equiv.Perm (Fin 3)) (k l:HeavyKey):heavyRate (keyPerm p k) (keyPerm p l)=heavyRate k l:=by
  rcases k with ⟨i,u⟩|i <;> rcases l with ⟨j,v⟩|j <;>
    simp [keyPerm,heavyRate,seeCore,arr]
theorem rename_seen (p:Equiv.Perm (Fin 3)) (i:Fin 3) (u:Bool) (k:HeavyKey):
    seeCore (p i) u (keyPerm p k) ↔ seeCore i u k:=by
  rcases k with ⟨j,v⟩|j <;> simp [keyPerm,seeCore]
theorem rename_count {V:Type} [Fintype V] (lab:V → HeavyKey) (p:Equiv.Perm (Fin 3)) (k:HeavyKey):
    amount univ (fun x=>keyPerm p (lab x)) (keyPerm p k)=amount univ lab k := by
  unfold amount;congr 1;ext v;simp [bin]
open scoped Classical
variable {V:Type} [Fintype V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
def view (b:Fin (numPhases A c O)) (p:Equiv.Perm (Fin 3)) (x:V):HeavyKey:=keyPerm p (coreMark A c O b x)
theorem view_side (b:Fin (numPhases A c O)) (p:Equiv.Perm (Fin 3)) (i:Fin 3) (u:Bool):
  amount univ (view A c O b p) (.inl (p i,u))=capacities A c O i b u :=
  (rename_count (coreMark A c O b) p (.inl (i,u))).trans (type_count A c O b i u)
theorem view_bound (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true)
    (tri:∀x y z,B A c O x y → B A c O x z → B A c O y z → False)
    (p:Equiv.Perm (Fin 3)) (x y:V) (edge:B A c O x y):
    heavyRate (view A c O b p x) (view A c O b p y)=1 := by
  dsimp only [view];rw [rename_rate]
  cases hx:coreMark A c O b x with
  | inl a =>
    rcases a with ⟨i,u⟩
    change arr (seeCore i u _)=1
    simp [arr,(type_same A c O b cb x y i u hx).mp edge]
  | inr i =>
    cases hy:coreMark A c O b y with
    | inl a =>
      rcases a with ⟨j,u⟩
      have e:=(type_same A c O b cb y x j u hy).mp (ordinal_sym _ _ _ _ x y edge)
      rw [hx] at e
      exact if_pos e
    | inr j =>
      have e:i≠j:=fun eq=>(exterior_independent A c O b cb tri i x y hx (eq ▸ hy)) edge
      exact if_pos e
theorem view_exterior_degree (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true)
    (p:Equiv.Perm (Fin 3)) (x:V) (hx:coreMark A c O b x=.inl (p.symm 0,false)):
    let f:=amount univ (view A c O b p)
    degNat (B A c O) x=f (.inr 0)+f (.inl (1,true))+f (.inl (2,true)) := by
  let lab:=view A c O b p
  have E (y:V):B A c O y x ↔ seeCore 0 false (lab y) := by
    have d:=type_same A c O b cb x y (p.symm 0) false hx
    have e:=rename_seen p (p.symm 0) false (coreMark A c O b y)
    rw [p.apply_symm_apply] at e
    exact (Iff.intro (ordinal_sym _ _ _ _ y x) (ordinal_sym _ _ _ _ x y)).trans (d.trans e.symm)
  have pay (y:V):arr (B A c O y x)=arr (seeCore 0 false (lab y)) := by
    by_cases h:B A c O y x
    · simp [arr,h,(E _).mp h]
    · simp [arr,h,mt (E _).mpr h]
  change (∑y:V,arr (B A c O y x))=_
  simp_rw [pay]
  rw [group_bins (univ:Finset V) lab (fun key=>arr (seeCore 0 false key)),finite_key_sum]
  simp [seeCore,arr,lab,add_assoc,add_comm];omega
end SparseSix

/- # Either a heavy block already supplies a half, or it contains a large uniform peelable slice -/
namespace SparseSix
open Finset
open scoped Classical
theorem zero_independent {V:Type} [DecidableEq V] (R:V → V → Prop) (s:Finset V)
    (none:(∑x∈s,∑y∈s,arr (R x y))=0):
    ∀x∈s,∀y∈s,¬R x y := by
  intro x hx y hy e
  have one:arr (R x y)≤∑v∈s,arr (R x v):=single_le_sum (f:=fun v=>arr (R x v)) (fun v _=>Nat.zero_le _) hy
  have two:(∑v∈s,arr (R x v))≤∑u∈s,∑v∈s,arr (R u v):=single_le_sum (f:=fun u=>∑v∈s,arr (R u v)) (fun _ _=>Nat.zero_le _) hx
  have impossible:=one.trans <| two.trans_eq none
  simp [arr,e] at impossible
variable {V:Type} [Fintype V] [DecidableEq V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
structure PairData (A:V → V → Prop) (q a b c:ℕ) where
  lab:V → HeavyKey
  e:ℕ
  bound:∀x y,A x y → heavyRate (lab x) (lab y)=1
  cap:enough (amount univ lab) e a b c
  degree:e+b+c=2*q
  alpha:5*(e+2*b) ≤ 12*q
theorem data_for (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true)
    (G:goodCells (cyclicBin A c O) (capacities A c O))
    (tri:∀x y z,B A c O x y → B A c O x z → B A c O y z → False)
    (onCore:∀x,O.cyc (O.phase x) → (degNat (B A c O) x:ℚ)=Fintype.card V/3)
    (alpha:∀S:Finset V,(∀x∈S,∀y∈S,¬A x y) → 5*S.card ≤ 2*Fintype.card V)
    (q:ℕ) (n:Fintype.card V=6*q) (i j k:Fin 3) (ij:i≠j) (jk:j≠k) (ik:i≠k) :
    Nonempty (PairData A q (capacities A c O i b false) (capacities A c O j b false) (capacities A c O k b false)) := by
  let p:=colorPerm i j k ij jk ik
  have I:p i=0:=by simp [p,colorPerm,orderName]
  have J:p j=1:=by simp [p,colorPerm,orderName,ij.symm]
  have K:p k=2:=by simp [p,colorPerm,orderName,ik.symm,jk.symm]
  let lab:=view A c O b p;let f:=amount univ lab;let e:=f (.inr 0)
  let a:=capacities A c O i b false;let z:=capacities A c O j b false;let v:=capacities A c O k b false
  have side (m:Fin 3) (u:Bool): f (.inl (p m,u))=capacities A c O m b false:=by
    rw [show f (.inl (p m,u))=capacities A c O m b u from view_side A c O b p m u]
    cases u
    · rfl
    · exact G.1 m b cb
  have S0 (u:Bool): f (.inl (0,u))=a:=by rw [←I];exact side i u
  have S1 (u:Bool): f (.inl (1,u))=z:=by rw [←J];exact side j u
  have S2 (u:Bool): f (.inl (2,u))=v:=by rw [←K];exact side k u
  have cap:enough f e a z v:=⟨le_rfl,fun _=>(S0 _).ge,fun _=>(S1 _).ge,fun _=>(S2 _).ge⟩
  have bd (x y:V) (a:A x y):heavyRate (lab x) (lab y)=1:=view_bound A c O b cb tri p x y (O.includeEdge x y a)
  obtain ⟨x,hx⟩:=type_witness A c O b cb (p.symm 0) false
  have whereX:O.phase x=b.val:=congrArg (fun v:Cell (Fin (numPhases A c O))=>v.2.1.val) ((inside_mark A c O b _ _ x).mp hx)
  have exactD:=onCore x (whereX ▸ (by simpa [cyclicBin] using cb : O.cyc b.val))
  have D:=view_exterior_degree A c O b cb p x hx
  change degNat (B A c O) x=e+f (.inl (1,true))+f (.inl (2,true)) at D
  rw [S1,S2] at D;rw [D,n] at exactD;push_cast at exactD
  have eq':(e:ℚ)+z+v=2*q:=by linarith
  have degree:e+z+v=2*q:=by exact_mod_cast eq'
  obtain ⟨W,sz,cost⟩:=realize_heavy A lab bd e 0 0 z z 0 0
    (fits _ _ _ _ _ cap 0 0 z z 0 0 ⟨Nat.zero_le _,Nat.zero_le _⟩ ⟨le_rfl,le_rfl⟩ ⟨Nat.zero_le _,Nat.zero_le _⟩)
  simp only [add_zero,zero_mul,mul_zero,Nat.le_zero] at cost sz
  have bound:=alpha W (zero_independent A W cost)
  rw [sz,n] at bound
  exact ⟨⟨lab,e,bd,cap,degree,by omega⟩⟩

theorem color_order_sum (f:Fin 3 → ℕ) (i j k:Fin 3) (ij:i≠j) (jk:j≠k) (ik:i≠k) :
    ∑x,f x=f i+f j+f k := by
  let p:=colorPerm i j k ij jk ik
  have E:∑x:Fin 3,f (p.symm x)=∑x:Fin 3,f x:=p.symm.sum_comp _
  rw [←E,Fin.sum_univ_three]
  simp [p,colorPerm,undoName,add_assoc]
theorem use_pair {q a b c:ℕ} (D:PairData A q a b c) (ord:c ≤ b) (mass:12*q ≤ 10*(a+b+c))
    (lo:4*q ≤ 5*(b+c)) (cut:25*(b+c) ≤ 36*q ∨ 19*c ≤ 13*q) :
    ∃W:Finset V,W.card=3*q ∧ 25*(∑x∈W,∑y∈W,arr (A x y)) ≤ (6*q)^2 :=
  pair_selector A D.lab D.bound q D.e a b c D.cap ord D.degree mass (by have:=D.alpha;omega) lo cut
theorem heavy_or_peel (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true)
    (G:goodCells (cyclicBin A c O) (capacities A c O))
    (tri:∀x y z,B A c O x y → B A c O x z → B A c O y z → False)
    (onCore:∀x,O.cyc (O.phase x) → (degNat (B A c O) x:ℚ)=Fintype.card V/3)
    (alpha:∀S:Finset V,(∀x∈S,∀y∈S,¬A x y) → 5*S.card ≤ 2*Fintype.card V)
    (q:ℕ) (n:Fintype.card V=6*q) (big:2*(Fintype.card V:ℚ)/5 < coreOrder (capacities A c O) b) :
    (∃W:Finset V,W.card=3*q ∧ 25*(∑x∈W,∑y∈W,arr (A x y)) ≤ (6*q)^2) ∨
    (∃h:ℕ,13*q ≤ 19*h ∧ ∀i:Fin 3,h ≤ capacities A c O i b false) := by
  let s (i:Fin 3):=capacities A c O i b false
  obtain ⟨i,j,k,ij,jk,ik,ord1,ord2⟩:=three_ordered s
  have M:coreOrder (capacities A c O) b=2*(s i+s j+s k):=by
    unfold coreOrder
    rw [color_order_sum _ i j k ij jk ik]
    simp only [colorTotal,G.1 _ _ cb,s];omega
  rw [M,n] at big;push_cast at big
  have mass': (12:ℚ)*q ≤ 10*((s i:ℚ)+s j+s k):=by linarith
  have mass:12*q ≤ 10*(s i+s j+s k):=by exact_mod_cast mass'
  by_cases peel:13*q ≤ 19*s k
  · right;refine ⟨s k,peel, ?_⟩
    intro x;change s k ≤ s x
    have choices:∀a b d x:Fin 3,a≠b → b≠d → a≠d → x=a∨x=b∨x=d:=by decide
    rcases choices i j k x ij jk ik with rfl|rfl|rfl <;> omega
  · left
    obtain ⟨P⟩:=data_for A c O b cb G tri onCore alpha q n j i k ij.symm ik jk
    change PairData A q (s j) (s i) (s k) at P
    have deg:=P.degree;have spread:=P.alpha
    by_cases ok:4*q ≤ 5*(s i+s k)
    · apply use_pair A P (ord1.trans ord2) (by omega) ok (Or.inr (by omega))
    · obtain ⟨Q⟩:=data_for A c O b cb G tri onCore alpha q n k i j ik.symm ij jk.symm
      change PairData A q (s k) (s i) (s j) at Q
      change P.e+s i+s k=2*q at deg
      change 5*(P.e+2*s i) ≤ 12*q at spread
      apply use_pair A Q ord2 (by omega) (by omega) (Or.inl (by omega))
end SparseSix

/- # A large symmetric slice has two independent halves and reduces every degree by exactly 2h -/
namespace SparseSix
open Finset
def slicePay (side:Bool) (h:ℕ):HeavyKey → ℕ
  | .inl (_,u)=>if u=side then h else 0
  | .inr _=>0
def seenPay (v:HeavyKey):HeavyKey → ℕ
  | .inl (i,u)=>arr (seeCore i u v)
  | .inr _=>0
theorem slice_size (s:Bool) (h:ℕ):(∑k:HeavyKey,slicePay s h k)=3*h := by
  rw [finite_key_sum];cases s <;> simp [slicePay] <;> omega
theorem slice_degree (v:HeavyKey) (h:ℕ):
    (∑k:HeavyKey,slicePay false h k*seenPay v k)+(∑k:HeavyKey,slicePay true h k*seenPay v k)=2*h := by
  simp_rw [finite_key_sum];rcases v with ⟨i,u⟩|i
  · fin_cases i <;> cases u <;> norm_num [slicePay,seenPay,seeCore,arr,Fin.ext_iff] <;> omega
  · fin_cases i <;> norm_num [slicePay,seenPay,seeCore,arr,Fin.ext_iff] <;> omega
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V] (A:V → V → Prop) (c:V → Fin 3) (O:OrdinalDescription A c)
theorem peel_partition (b:Fin (numPhases A c O)) (cb:cyclicBin A c O b=true)
    (G:goodCells (cyclicBin A c O) (capacities A c O)) (h:ℕ)
    (bound:∀i,h ≤ capacities A c O i b false) :
    ∃L R:Finset V,Disjoint L R ∧ L.card=3*h ∧ R.card=3*h ∧
      (∀x∈L,∀y∈L,¬B A c O x y) ∧ (∀x∈R,∀y∈R,¬B A c O x y) ∧
      ∀x:V,(∑y∈L,arr (B A c O y x))+(∑y∈R,arr (B A c O y x))=2*h := by
  let lab:=coreMark A c O b
  have avail (s:Bool) (k:HeavyKey):slicePay s h k ≤ amount univ lab k := by
    rcases k with ⟨i,u⟩|i
    · change (if u=s then h else 0) ≤ _
      rw [show amount univ lab (.inl (i,u))=capacities A c O i b u from type_count A c O b i u]
      by_cases eq:u=s
      · rw [if_pos eq];cases u
        · exact bound i
        · rw [G.1 i b cb];exact bound i
      · simp [eq]
    · exact Nat.zero_le _
  have choose (s:Bool):∃W:Finset V,∀k,amount W lab k=slicePay s h k:=by
    obtain ⟨W,_,ww⟩:=realize_counts univ lab _ (avail s)
    exact ⟨W,ww⟩
  let W (s:Bool):=(choose s).choose
  have counts (s:Bool) (k:HeavyKey):amount (W s) lab k=slicePay s h k:=(choose s).choose_spec k
  have atSide (s:Bool) (x:V) (xx:x∈W s): ∃i:Fin 3,lab x=.inl (i,s) := by
    have mem:x∈bin (W s) lab (lab x):=(bin_mem _ _ _ _).mpr ⟨xx,rfl⟩
    have pos:0 < amount (W s) lab (lab x):=card_pos.mpr ⟨x,mem⟩
    rw [counts] at pos;cases e:lab x with
    | inr i=>simp [e,slicePay] at pos
    | inl a=>rcases a with ⟨i,u⟩
             by_cases eq:u=s
             · subst u;exact ⟨i,rfl⟩
             · simp [e,slicePay,eq] at pos
  have size (s:Bool):(W s).card=3*h:=by rw [←total_bins (W s) lab];simp_rw [counts];exact slice_size s h
  have independent (s:Bool) (x:V) (hx:x∈W s) (y:V) (hy:y∈W s) :¬B A c O x y:=by
    obtain ⟨i,ii⟩:=atSide s x hx
    obtain ⟨j,jj⟩:=atSide s y hy
    intro e;have f:=(type_same A c O b cb x y i s ii).mp e
    change seeCore i s (lab y) at f;rw [jj] at f;exact f.2 rfl
  have degree (s:Bool) (x:V):(∑y∈W s,arr (B A c O y x))=∑k:HeavyKey,slicePay s h k*seenPay (lab x) k := by
    calc
      _=∑y∈W s,seenPay (lab x) (lab y):=by
        apply sum_congr rfl;intro y yy;obtain ⟨i,ii⟩:=atSide s y yy
        rw [ii]
        have e:=type_same A c O b cb y x i s ii
        by_cases q:B A c O y x
        · exact (if_pos q).trans (if_pos (e.mp q)).symm
        · exact (if_neg q).trans (if_neg (mt e.mpr q)).symm
      _=_:=by rw [group_bins (W s) lab (seenPay (lab x))];simp_rw [counts]
  refine ⟨W false,W true,?_,size false,size true,independent false,independent true,?_⟩
  · apply Finset.disjoint_left.mpr;intro x xx yy
    obtain ⟨i,ii⟩:=atSide false x xx;obtain ⟨j,jj⟩:=atSide true x yy
    rw [ii] at jj;simp at jj
  · intro x;rw [degree,degree];exact slice_degree (lab x) h
end SparseSix

/- # Exact two-choice averaging after removing the uniform bipartite slice -/
namespace SparseSix
open Finset
open scoped Classical
variable {V:Type} [DecidableEq V]
noncomputable def cross (G:V → V → Prop) (s t:Finset V):ℕ:=∑x∈s,∑y∈t,arr (G x y)
omit [DecidableEq V] in
theorem cross_sym (G:V → V → Prop) (sym:∀x y,G x y → G y x) (s t:Finset V):
    cross G s t=cross G t s := by
  unfold cross;rw [sum_comm]
  apply sum_congr rfl;intro y _;apply sum_congr rfl;intro x _
  by_cases e:G x y
  · simp [arr,e,sym x y e]
  · simp [arr,e,mt (sym y x) e]
omit [DecidableEq V] in
theorem cross_zero (G:V → V → Prop) (s:Finset V) (free:∀x∈s,∀y∈s,¬G x y):cross G s s=0 := by
  apply sum_eq_zero;intro x hx;apply sum_eq_zero;intro y hy;simp [arr,free x hx y hy]
theorem cross_union (G:V → V → Prop) (sym:∀x y,G x y → G y x) (s t:Finset V) (dis:Disjoint s t):
    cross G (s∪t) (s∪t)=cross G s s+cross G t t+2*cross G s t := by
  unfold cross; simp_rw [sum_union dis,sum_add_distrib]
  have e:=cross_sym G sym t s;dsimp only [cross] at e;omega
theorem join_slice (G:V → V → Prop) (sym:∀x y,G x y → G y x) (L R W:Finset V)
    (dl:Disjoint W L) (dr:Disjoint W R) (q h:ℕ) (bound:h ≤ q) (threshold:13*q ≤ 19*h)
    (l:L.card=3*h) (r:R.card=3*h) (w:W.card=3*(q-h))
    (il:∀x∈L,∀y∈L,¬G x y) (ir:∀x∈R,∀y∈R,¬G x y)
    (full:∀x:V,(∑v∈L,arr (G v x))+(∑v∈R,arr (G v x))=2*h)
    (resid:25*cross G W W ≤ (6*(q-h))^2) :
    ∃S:Finset V,S.card=3*q∧25*cross G S S ≤ (6*q)^2 := by
  have E:cross G W L+cross G W R=W.card*(2*h):=by
    rw [cross_sym G sym W L,cross_sym G sym W R]
    dsimp only [cross]
    rw [sum_comm (s:=L),sum_comm (s:=R),←sum_add_distrib]
    simp_rw [full];simp
  rw [w] at E
  obtain ⟨S,dis,sz,free,best⟩:∃S:Finset V,Disjoint W S∧S.card=3*h∧cross G S S=0∧2*cross G W S ≤ 3*(q-h)*(2*h):= by
    rcases le_total (cross G W L) (cross G W R) with le|le
    · exact ⟨L,dl,l,cross_zero G L il,by omega⟩
    · exact ⟨R,dr,r,cross_zero G R ir,by omega⟩
  refine ⟨W∪S,by rw [card_union_of_disjoint dis,w,sz];omega,?_⟩
  rw [cross_union G sym W S dis,free,add_zero]
  let d:=q-h;have split:d+h=q:=by dsimp only [d];omega
  have mul:=Nat.mul_le_mul_left 25 best
  have bound':25*(cross G W W+2*cross G W S) ≤ (6*d)^2+150*h*d := by
    unfold d
    calc
      _=25*cross G W W+25*(2*cross G W S):=by ring
      _ ≤ (6*(q-h))^2+25*(3*(q-h)*(2*h)):=Nat.add_le_add resid mul
      _=_:=by ring
  apply bound'.trans
  have h0:(0:ℤ) ≤ h:=by positivity
  have s:(d:ℤ)+h=q:=by exact_mod_cast split
  have b:13*(q:ℤ) ≤ 19*h:=by exact_mod_cast threshold
  have L:=mul_nonneg h0 (sub_nonneg.mpr b)
  have bd:(6*(d:ℤ))^2+150*h*d ≤ (6*(q:ℤ))^2:=by rw [←s] at L ⊢;nlinarith only [L]
  exact_mod_cast bd
end SparseSix

/- # Exact restriction of the ordinal graph to the complementary vertex type -/
namespace SparseSix
open Finset
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
def remaining (L R:Finset V):Finset V:=univ \ (L∪R)
theorem remaining_size (L R:Finset V) (q h:ℕ) (n:Fintype.card V=6*q)
    (dis:Disjoint L R) (l:L.card=3*h) (r:R.card=3*h):
    h ≤ q ∧ Fintype.card (remaining L R)=6*(q-h) := by
  have E:(L∪R).card=6*h:=by rw [card_union_of_disjoint dis,l,r];omega
  have small:(L∪R).card ≤ Fintype.card V:=card_le_univ _
  unfold remaining;rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,n,E];omega
theorem remaining_degree (G:V → V → Prop) (L R:Finset V) (q h:ℕ) (n:Fintype.card V=6*q)
    (dis:Disjoint L R) (l:L.card=3*h) (r:R.card=3*h)
    (floor:∀x,Fintype.card V ≤ 3*degNat G x)
    (loss:∀x:V,(∑v∈L,arr (G v x))+(∑v∈R,arr (G v x))=2*h) (x:remaining L R):
    Fintype.card (remaining L R) ≤ 3*degNat (fun (u v:remaining L R)=>G u.val v.val) x := by
  let U:=remaining L R
  have decomp:Disjoint U (L∪R):=Finset.disjoint_left.mpr (fun x xx yy=>(mem_sdiff.mp xx).2 yy)
  have allv:U∪(L∪R)=univ:=sdiff_union_of_subset (subset_univ _)
  have old:=floor x.val;unfold degNat at old
  rw [←allv,sum_union decomp,sum_union dis,loss] at old
  have card:=(remaining_size L R q h n dis l r).2
  rw [card]
  change 6*(q-h) ≤ 3*∑y:U,arr (G ↑y ↑x)
  rw [sum_coe_sort U (fun y=>arr (G y ↑x)),n] at *
  omega
theorem lift_residual (G:V → V → Prop) (L R:Finset V) (q h:ℕ) (s:Finset (remaining L R))
    (size:s.card=3*(q-h)) (budget:25*cross (fun (u v:remaining L R)=>G u.val v.val) s s ≤ (6*(q-h))^2) :
    ∃W:Finset V,Disjoint W L∧Disjoint W R∧W.card=3*(q-h)∧25*cross G W W ≤ (6*(q-h))^2 := by
  let emb:=Function.Embedding.subtype (·∈remaining L R)
  let W:=s.map emb
  have yes (x:V) (xx:x∈W):x∈remaining L R:=by
    obtain ⟨y,_,yy⟩:=mem_map.mp xx;exact yy ▸ y.property
  have dis (x:V) (xx:x∈W):x∉L∧x∉R:=by
    have d:=(mem_sdiff.mp (yes x xx)).2
    exact ⟨fun h=>d (mem_union_left R h),fun h=>d (mem_union_right L h)⟩
  refine ⟨W,Finset.disjoint_left.mpr (fun x xx=> (dis x xx).1),Finset.disjoint_left.mpr (fun x xx=>(dis x xx).2),by simpa [W] using size,?_⟩
  have eq:cross G W W=cross (fun (u v:remaining L R)=>G u.val v.val) s s := by
    simp [cross,W,emb];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;by_cases e:G x.val y.val <;> simp [arr,e]
  rw [eq];exact budget
omit [Fintype V] [DecidableEq V] in
theorem orient_twice (A:V → V → Prop) (c:V → Fin 3) (sym:∀x y,A x y → A y x)
    (proper:∀x y,A x y → c x≠c y) (S:Finset V) :
    cross A S S=2*(∑x∈S,∑y∈S,arr (Dir A c x y)) := by
  have pair (x y:V):arr (A x y)=arr (Dir A c x y)+arr (Dir A c y x):=by
    by_cases h:A x y
    · have h':=sym x y h
      rcases next_unique _ _ (proper x y h) with f|r
      · simp [arr,Dir,h,h',f,(shade_anti (c x)).2]
      · simp [arr,Dir,h,h',r,(shade_anti (c y)).2]
    · have h':¬A y x:=mt (sym y x) h;simp [arr,Dir,h,h']
  unfold cross;simp_rw [pair,sum_add_distrib]
  rw [sum_comm (f:=fun (x y:V)=>arr (Dir A c y x)),two_mul]
omit [Fintype V] [DecidableEq V] in
theorem cross_mono (A B:V → V → Prop) (inc:∀x y,A x y → B x y) (s:Finset V):cross A s s ≤ cross B s s:=by
  apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
  by_cases e:A x y
  · simp [arr,e,inc x y e]
  · simp [arr,e]
end SparseSix

/- # Strong induction closes the entire three-color minimum-degree-one-third case -/
namespace SparseSix
open Finset
open scoped Classical
def SparseAt {V:Type} [Fintype V] (A:V → V → Prop) (q:ℕ):Prop :=
  ∃W:Finset V,W.card=3*q∧25*cross A W W ≤ (6*q)^2
def AlphaAlternative:Prop:=∀(V:Type) [Fintype V] [DecidableEq V] (A:V → V → Prop) (c:V → Fin 3)
    (q:ℕ),Fintype.card V=6*q → (∀x y,A x y → c x≠c y) → (∀x y z,A x y → A x z → A y z → False) →
    (∀x y,A x y → A y x) → SparseAt A q ∨ ∀I:Finset V,(∀x∈I,∀y∈I,¬A x y) → 5*I.card ≤ 2*Fintype.card V
theorem complete_third (high:AlphaAlternative) (q:ℕ) : ∀(V:Type) [Fintype V] [DecidableEq V]
    (A:V → V → Prop) (c:V → Fin 3), Fintype.card V=6*q →
    (∀x y,A x y → c x≠c y) → (∀x y z,A x y → A x z → A y z → False) → (∀x y,A x y → A y x) →
    (∀x,Fintype.card V ≤ 3*degNat A x) → SparseAt A q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro V _ _ A c n proper tri sym floor
    by_cases zero:q=0
    · subst q;exact ⟨∅,by simp,by simp [cross]⟩
    have pos:0 < Fintype.card V:=by omega
    rcases high V A c q n proper tri sym with win|alpha
    · exact win
    obtain sparse|heavy:=large_or_sparse A c pos proper tri sym floor alpha (3*q) (by omega)
    · obtain ⟨W,sz,e⟩:=sparse;rw [n] at e
      refine ⟨W,sz,?_⟩;rw [orient_twice A c sym proper];omega
    obtain ⟨O,b,cb,big,G,triangle,minDeg,cyDeg⟩:=heavy
    have ss:=ordinal_sym O.phase O.tag O.cyc c
    have pp:=ordinal_proper O.phase O.tag O.cyc c O.shift O.col
    rcases heavy_or_peel A c O b cb G triangle cyDeg alpha q n big with win|peel
    · exact win
    obtain ⟨h,hh,cap⟩:=peel
    obtain ⟨L,R,dis,szL,szR,freeL,freeR,loss⟩:=peel_partition A c O b cb G h cap
    let U:=remaining L R
    let G':U → U → Prop:=fun x y=>B A c O x.val y.val
    obtain ⟨hq,n'⟩:=remaining_size L R q h n dis szL szR
    have shrink:q-h < q:=by omega
    obtain ⟨w,ws,price⟩:=ih (q-h) shrink U G' (fun x=>c x.val) n'
      (fun x y=> pp x.val y.val) (fun x y z=>triangle x.val y.val z.val) (fun x y=>ss x.val y.val)
      (remaining_degree (B A c O) L R q h n dis szL szR minDeg loss)
    obtain ⟨W,wl,wr,sz,cost⟩:=lift_residual (B A c O) L R q h w ws price
    obtain ⟨S,szS,budget⟩:=join_slice (B A c O) ss L R W wl wr q h hq hh szL szR sz freeL freeR loss cost
    exact ⟨S,szS,(Nat.mul_le_mul_left 25 (cross_mono A (B A c O) O.includeEdge S)).trans budget⟩
end SparseSix

/- # The existing high-independence theorem supplies the only external mathematical input -/
namespace SparseSix
open Finset
open scoped Classical
theorem cross_subset {V:Type} [DecidableEq V] (A:V → V → Prop) (s t:Finset V) (sub:s⊆t):cross A s s ≤ cross A t t:=by
  calc
    _≤∑x∈s,∑y∈t,arr (A x y):=sum_le_sum (fun x _=>sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _))
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
theorem counted_edges {V:Type} [DecidableEq V] (G:SimpleGraph V) (s:Finset V):
    2*(G.induce (s:Set V)).edgeSet.ncard=cross G.Adj s s:=by
  classical
  rw [OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard];unfold cross;simp only [card_filter,arr]
theorem high_from_main : AlphaAlternative:=by
  intro V _ _ A c q n proper triangle sym
  classical
  let G:SimpleGraph V:={Adj:=A,symm:=⟨sym⟩,loopless:=⟨fun x h=>(proper x x h) rfl⟩}
  have tf:G.CliqueFree 3:=by
    intro s clique
    obtain ⟨x,y,z,xy,xz,yz,_⟩:=SimpleGraph.is3Clique_iff.mp clique
    exact triangle x y z xy xz yz
  by_cases win:SparseAt A q
  · exact Or.inl win
  right
  have dense (S:Set V) (size:2*S.ncard+1 ≥ Fintype.card V):50*(G.induce S).edgeSet.ncard > (Fintype.card V)^2:=by
    by_contra! h
    let T:=S.toFinset
    have card:T.card=S.ncard:=by simp [T,Set.ncard_eq_toFinset_card']
    have sufficient:3*q ≤ T.card:=by omega
    obtain ⟨W,sub,sz⟩:=exists_subset_card_eq sufficient
    have E:=counted_edges G T
    have coeff:(T:Set V)=S:=by simp [T]
    rw [coeff] at E
    have small:25*cross G.Adj T T ≤ (6*q)^2:=by rw [←E,←n];omega
    exact win ⟨W,sz,(Nat.mul_le_mul_left 25 (cross_subset G.Adj W T sub)).trans small⟩
  intro I no
  have independent:G.IsIndepSet (I:Set V):=fun _ hu _ hv _=>no _ hu _ hv
  have sz:=OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G tf dense (I:Set V) independent
  rw [Set.ncard_coe_finset] at sz;exact sz.le
end SparseSix

/- # All finite orders: sixfold blowup removes the integer divisibility hypothesis -/
namespace SparseSix
open Finset
open scoped Classical
theorem degree_graph {V:Type} [Fintype V] (G:SimpleGraph V) (x:V):
    (G.neighborSet x).ncard=degNat G.Adj x:=by
  classical
  have eq:(G.neighborSet x).toFinset=univ.filter (fun y=>G.Adj y x):=by ext y;simp [G.adj_comm]
  rw [Set.ncard_eq_toFinset_card',eq,card_filter]
  unfold degNat arr;rfl
/-- No parity or divisibility hypothesis on the number of vertices. -/
theorem all_orders {V:Type} [Fintype V] (G:SimpleGraph V) (c:G.Coloring (Fin 3)) (tf:G.CliqueFree 3)
    (floor:∀x,Fintype.card V ≤ 3*(G.neighborSet x).ncard) :
    ∃W:Finset V,W.card=Fintype.card V/2 ∧ 50*(G.induce (W:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  by_contra no
  have dense (S:Set V) (size:2*S.ncard+1 ≥ Fintype.card V):50*(G.induce S).edgeSet.ncard > (Fintype.card V)^2:=by
    by_contra! h
    let T:=S.toFinset
    have card:T.card=S.ncard:=by simp [T,Set.ncard_eq_toFinset_card']
    have sufficient:Fintype.card V/2 ≤ T.card:=by omega
    obtain ⟨W,sub,sz⟩:=exists_subset_card_eq sufficient
    have A:=counted_edges G W;have B:=counted_edges G T
    have coeff:(T:Set V)=S:=by simp [T]
    rw [coeff] at B
    have cmp:=cross_subset G.Adj W T sub
    rw [←A,←B] at cmp
    exact no ⟨W,sz,by omega⟩
  obtain ⟨H,adj,HT,HD,_,degree⟩:=OMA.R_Erdos128_erdos_128_R2.blowup_counterexample G tf dense 3 (by decide)
  let Y:=V × Fin (2*3)
  have size:Fintype.card Y=6*Fintype.card V:=by simp [Y,Fintype.card_prod,Nat.mul_comm]
  let col:Y → Fin 3:=fun p=>c p.1
  have proper (x y:Y) (e:H.Adj x y): col x≠col y:=c.valid ((adj x.1 x.2 y.1 y.2).mp e)
  have tri (x y z:Y) (xy:H.Adj x y) (xz:H.Adj x z) (yz:H.Adj y z):False:=
    HT {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  have floorH (x:Y):Fintype.card Y ≤ 3*degNat H.Adj x := by
    rw [←degree_graph,size]
    obtain ⟨v,j⟩:=x
    rw [degree];have h:=floor v;omega
  obtain ⟨W,sz,edge⟩:=complete_third high_from_main (Fintype.card V) Y H.Adj col size proper tri (fun _ _ h=>H.adj_symm h) floorH
  have reject:=HD (W:Set Y) (by change 2*(W:Set Y).ncard+1 ≥ Fintype.card Y;rw [Set.ncard_coe_finset,sz,size];omega)
  have ww:=counted_edges H W;rw [←ww] at edge
  change 50*(H.induce (W:Set Y)).edgeSet.ncard > (Fintype.card Y)^2 at reject
  rw [size] at reject;omega
end SparseSix

/- # The entire three-color, minimum-degree-one-third step of Erdős #128 -/
open SparseSix
open Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1.H1 := by
  intro V _ G c w size six connected maximal minimal names cycle floor exactSeed two classes twins external edgelo edgehi alpha cut colorbound c4 c5 dense tf
  classical
  obtain ⟨W,sz,edge⟩:=all_orders G c tf floor
  have reject:=dense (W:Set V) (by rw [Set.ncard_coe_finset,sz];omega)
  exact (not_lt_of_ge edge) reject
