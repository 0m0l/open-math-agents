import OMAStatements.S_oeis_a253202
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged oeis-a253202.R1.H1 and H2 proofs.

/-!
Three pairs of residue classes modulo six cover the tail of the circle.
The proof splices through them at three specified edges of one fixed
connector cycle. The two hypotheses concern only the orders where these
paths fail to exist, or the initial orders too short for a connector.
The accompanying written proof shows that both sets of orders are finite.
-/
namespace OMA.R_oeis_a253202_R1
open ArithmeticFunction

/-- Exceptional orders with even half-length. -/
def H1 : Prop := ∀ n : ℕ, 3<n → n%2=0 → (
  let r:=2*n%6
  let B:=18+r
  let group (x : ℕ) : Fin 3 := if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let path (g : Fin 3) (a b : ℕ) := ∃ s : List ℕ,
    s.Perm ((List.range' (1+B) (2*n-B)).filter (fun x=>group x=g)) ∧
    (a::(s++[b])).IsChain (fun x y=>3∣x+y ∧ ((x+y)/3).Prime)
  ¬(B≤2*n ∧ path 0 (if r=0 then 8 else 20) 1 ∧
    path 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    path 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4))) →
  ∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n),
    cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2

/-- Exceptional orders with odd half-length. -/
def H2 : Prop := ∀ n : ℕ, 3<n → n%2=1 → (
  let r:=2*n%6
  let B:=18+r
  let group (x : ℕ) : Fin 3 := if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let path (g : Fin 3) (a b : ℕ) := ∃ s : List ℕ,
    s.Perm ((List.range' (1+B) (2*n-B)).filter (fun x=>group x=g)) ∧
    (a::(s++[b])).IsChain (fun x y=>3∣x+y ∧ ((x+y)/3).Prime)
  ¬(B≤2*n ∧ path 0 (if r=0 then 8 else 20) 1 ∧
    path 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    path 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4))) →
  ∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n),
    cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253202.main := by
  intro hEven hOdd n hn
  let Edge (x y : ℕ) := cardFactors (x+y)=2
  have triple_prime {x y a b : ℕ} (eq : x+y=3*(a+b)) (prime : (a+b).Prime) : Edge x y := by
    change cardFactors (x+y)=2
    rw [eq,cardFactors_mul (by decide) prime.ne_zero,cardFactors_apply_prime prime,
      cardFactors_apply_prime (by decide : Nat.Prime 3)]
  have of_list {N : ℕ} (pos : 0<N) (xs : List ℕ)
      (perm : xs.Perm (List.range' 1 N))
      (chain : (xs++[xs[0]?.getD 0]).IsChain Edge) :
      ∃ f : Equiv.Perm (Fin N), ∀ i : Fin N, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    classical
    have len : xs.length=N := by simpa using perm.length_eq
    have bound (i : ℕ) (hi : i<xs.length) : 1≤xs[i] ∧ xs[i]≤N := by
      have mem:=perm.mem_iff.mp (List.getElem_mem hi)
      rw [List.mem_range'_1] at mem
      omega
    let f (i : Fin N) : Fin N := ⟨xs[i.val]'(by simpa [len] using i.isLt)-1,by
      have := bound i.val (by simpa [len] using i.isLt)
      omega⟩
    have val (i : Fin N) : (f i).val+1=xs[i.val]'(by simpa [len] using i.isLt) := by
      have := bound i.val (by simpa [len] using i.isLt)
      dsimp [f]; omega
    have nd : xs.Nodup := perm.nodup_iff.mpr (List.nodup_range' 1)
    have inj : Function.Injective f := by
      intro i j eq
      apply Fin.ext
      exact nd.getElem_inj_iff.mp (by rw [←val i,←val j,eq])
    let F := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    refine ⟨F,fun i=>?_⟩
    change Edge ((f i).val+1) ((f (finRotate N i)).val+1)
    rw [val,val]
    have hi : i.val<xs.length := by simpa [len] using i.isLt
    have h:=List.isChain_iff_getElem.mp chain i.val (by simp; omega)
    rw [List.getElem_append_left hi] at h
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
    rcases i with ⟨k,hk⟩
    by_cases low : k < m
    · rw [finRotate_of_lt low]
      simpa only [List.getElem_append_left (show k+1<xs.length by omega)] using h
    · have same : k=m := by omega
      subst k
      rw [finRotate_last']
      simpa [List.getElem_append_right (show xs.length ≤ m+1 by omega),len,
        List.getElem?_eq_getElem (show 0<xs.length by omega)] using h
  let fill {α : Type} (ins : α→α→List α) (last x : α) (xs : List α) :=
    (xs.foldr (fun y (next : α→List α) x=>x :: (ins x y ++ next y)) (fun x=>x :: ins x last)) x
  have fill_nil {α : Type} (ins : α→α→List α) (last x : α) : fill ins last x [] = x :: ins x last := rfl
  have fill_cons {α : Type} (ins : α→α→List α) (last x y : α) (ys : List α) : fill ins last x (y::ys) = x :: (ins x y ++ fill ins last y ys) := rfl
  let extras {α : Type} (ins : α→α→List α) (last x : α) (xs : List α) :=
    (xs.foldr (fun y (next : α→List α) x=>(ins x y ++ next y)) (fun x=>ins x last)) x
  have extras_nil {α : Type} (ins : α→α→List α) (last x : α) : extras ins last x [] = ins x last := rfl
  have extras_cons {α : Type} (ins : α→α→List α) (last x y : α) (ys : List α) : extras ins last x (y::ys) = (ins x y ++ extras ins last y ys) := rfl
  have fill_perm {α : Type} (ins : α→α→List α) (last x : α) (l : List α) :
      (fill ins last x l).Perm ((x::l)++extras ins last x l) := by
    induction l generalizing x with
    | nil => simp [fill_nil,fill_cons,extras_nil,extras_cons]
    | cons y ys ih =>
      simp only [fill_nil,fill_cons,extras_nil,extras_cons,List.cons_append]
      apply List.Perm.cons
      apply ((ih y).append_left (ins x y)).trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_append_comm (l₁:=ins x y) (l₂:=y::ys)).append_right (extras ins last y ys)
  have fill_chain {α : Type} {r : α→α→Prop} (ins : α→α→List α) (last x : α) (l : List α)
      (chain : ((x::l)++[last]).IsChain (fun a b=>(a::(ins a b++[b])).IsChain r)) :
      ((fill ins last x l)++[last]).IsChain r := by
    induction l generalizing x with
    | nil => simpa only [List.cons_append,List.nil_append,List.isChain_pair,fill_nil,fill_cons] using chain
    | cons y ys ih =>
      obtain ⟨edge,tail⟩:=List.isChain_cons_cons.mp chain
      have next:=ih y tail
      obtain ⟨rest,eq⟩ : ∃ rest,fill ins last y ys = y::rest := by
        cases ys <;> exact ⟨_,rfl⟩
      rw [eq] at next
      simpa only [fill_nil,fill_cons,List.cons_append,List.append_assoc,eq] using
        (List.isChain_cons_split.mpr ⟨edge,next⟩ :
          (x::(ins x y++y::(rest++[last]))).IsChain r)
  have assembled {B N : ℕ} (pos : 0<N) (size : B≤N) (x : ℕ) (seed : List ℕ)
      (ins : ℕ→ℕ→List ℕ) (base : (x::seed).Perm (List.range' 1 B))
      (partition : (extras ins x x seed).Perm (List.range' (1+B) (N-B)))
      (paths : ((x::seed)++[x]).IsChain (fun a b=>(a::(ins a b++[b])).IsChain Edge)) :
      ∃ f : Equiv.Perm (Fin N), ∀ i : Fin N, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    refine of_list pos (fill ins x x seed) ?_ ?_
    · apply (fill_perm ins x x seed).trans
      simpa only [List.range'_append_1,Nat.add_sub_of_le size] using base.append partition
    · have head : (fill ins x x seed)[0]?.getD 0=x := by cases seed <;> rfl
      rw [head]
      exact fill_chain _ _ _ _ paths
  let group (x : ℕ) : Fin 3 :=
    if x%6=1 ∨ x%6=2 then 0 else if x%6=0 ∨ x%6=3 then 1 else 2
  let block (xs : List ℕ) (g : Fin 3) := xs.filter (fun x=>group x=g)
  have count_block (xs : List ℕ) (z : ℕ) (g : Fin 3) :
      (block xs g).count z = if group z=g then xs.count z else 0 := by
    by_cases eq : group z=g
    · simp [block,eq,List.count_filter]
    · rw [if_neg eq,List.count_eq_zero]
      simp [block,eq]
  have classes (xs : List ℕ) : (block xs 0 ++ block xs 1 ++ block xs 2).Perm xs := by
    apply List.perm_iff_count.mpr
    intro z
    have alternatives : group z=0 ∨ group z=1 ∨ group z=2 := by
      generalize group z=c
      fin_cases c <;> decide
    rcases alternatives with h|h|h <;> simp [List.count_append,count_block,h]
  let Third (x y : ℕ) : Prop := 3∣x+y ∧ ((x+y)/3).Prime
  have of_third {x y : ℕ} (hit : Third x y) : Edge x y := by
    obtain ⟨dvd,pr⟩:=hit
    exact triple_prime (a:=(x+y)/3) (b:=0) (by simpa [Nat.mul_comm] using (Nat.div_mul_cancel dvd).symm) (by simpa using pr)
  let Strand (B N : ℕ) (g : Fin 3) (a b : ℕ) : Prop :=
    ∃ mid : List ℕ, mid.Perm (block (List.range' (1+B) (N-B)) g) ∧ (a::(mid++[b])).IsChain Third
  have fixed_edges {x y : ℕ} (allowed : x+y ∈ ({9,10,14,15,21,22,25,26,33,34,35,39} : Finset ℕ)) : Edge x y := by
    have pair {p q : ℕ} (eq : x+y=p*q) (hp : p.Prime) (hq : q.Prime) : Edge x y := by
      change cardFactors (x+y)=2
      rw [eq,ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]
    simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
    rcases allowed with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
    · exact pair (p:=3) (q:=3) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=5) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=7) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=5) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=7) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=11) (by omega) (by decide) (by decide)
    · exact pair (p:=5) (q:=5) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=13) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=11) (by omega) (by decide) (by decide)
    · exact pair (p:=2) (q:=17) (by omega) (by decide) (by decide)
    · exact pair (p:=5) (q:=7) (by omega) (by decide) (by decide)
    · exact pair (p:=3) (q:=13) (by omega) (by decide) (by decide)
  have lift18 {N : ℕ} (size : 18≤N)
      (p0 : Strand 18 N 0 8 1)
      (p1 : Strand 18 N 1 9 6)
      (p2 : Strand 18 N 2 16 17)
      : ∃ f : Equiv.Perm (Fin N), ∀ i, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    obtain ⟨s0,m0,h0⟩:=p0
    have e0:=h0.imp (fun _ _ h=>of_third h)
    obtain ⟨s1,m1,h1⟩:=p1
    have e1:=h1.imp (fun _ _ h=>of_third h)
    obtain ⟨s2,m2,h2⟩:=p2
    have e2:=h2.imp (fun _ _ h=>of_third h)
    let ins (a b : ℕ) :=
      if a=8 ∧ b=1 then s0 else if a=9 ∧ b=6 then s1 else if a=16 ∧ b=17 then s2 else []
    refine assembled (B:=18) (by omega) size 1 [13,2,12,14,7,3,11,15,10,4,5,9,6,16,17,18,8] ins ?_ ?_ ?_
    · decide
    · apply List.perm_iff_count.mpr
      intro z
      have all := (classes (List.range' (1+18) (N-18))).count_eq z
      simpa [extras_nil,extras_cons,ins,List.count_append,m0.count_eq z,m1.count_eq z,m2.count_eq z,add_comm,add_left_comm,add_assoc] using all
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      norm_num [ins]
      repeat' apply And.intro
      all_goals first | assumption | (apply fixed_edges; decide)
  have lift20 {N : ℕ} (size : 20≤N)
      (p0 : Strand 20 N 0 20 1)
      (p1 : Strand 20 N 1 15 6)
      (p2 : Strand 20 N 2 17 16)
      : ∃ f : Equiv.Perm (Fin N), ∀ i, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    obtain ⟨s0,m0,h0⟩:=p0
    have e0:=h0.imp (fun _ _ h=>of_third h)
    obtain ⟨s1,m1,h1⟩:=p1
    have e1:=h1.imp (fun _ _ h=>of_third h)
    obtain ⟨s2,m2,h2⟩:=p2
    have e2:=h2.imp (fun _ _ h=>of_third h)
    let ins (a b : ℕ) :=
      if a=20 ∧ b=1 then s0 else if a=15 ∧ b=6 then s1 else if a=17 ∧ b=16 then s2 else []
    refine assembled (B:=20) (by omega) size 1 [13,9,12,2,8,14,7,3,11,10,4,5,17,16,18,15,6,19,20] ins ?_ ?_ ?_
    · decide
    · apply List.perm_iff_count.mpr
      intro z
      have all := (classes (List.range' (1+20) (N-20))).count_eq z
      simpa [extras_nil,extras_cons,ins,List.count_append,m0.count_eq z,m1.count_eq z,m2.count_eq z,add_comm,add_left_comm,add_assoc] using all
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      norm_num [ins]
      repeat' apply And.intro
      all_goals first | assumption | (apply fixed_edges; decide)
  have lift22 {N : ℕ} (size : 22≤N)
      (p0 : Strand 22 N 0 20 1)
      (p1 : Strand 22 N 1 12 21)
      (p2 : Strand 22 N 2 17 4)
      : ∃ f : Equiv.Perm (Fin N), ∀ i, Edge ((f i).val+1) ((f (finRotate N i)).val+1) := by
    obtain ⟨s0,m0,h0⟩:=p0
    have e0:=h0.imp (fun _ _ h=>of_third h)
    obtain ⟨s1,m1,h1⟩:=p1
    have e1:=h1.imp (fun _ _ h=>of_third h)
    obtain ⟨s2,m2,h2⟩:=p2
    have e2:=h2.imp (fun _ _ h=>of_third h)
    let ins (a b : ℕ) :=
      if a=20 ∧ b=1 then s0 else if a=12 ∧ b=21 then s1 else if a=17 ∧ b=4 then s2 else []
    refine assembled (B:=22) (by omega) size 1 [9,5,10,11,15,6,16,17,4,22,3,12,21,13,2,8,18,7,14,19,20] ins ?_ ?_ ?_
    · decide
    · apply List.perm_iff_count.mpr
      intro z
      have all := (classes (List.range' (1+22) (N-22))).count_eq z
      simpa [extras_nil,extras_cons,ins,List.count_append,m0.count_eq z,m1.count_eq z,m2.count_eq z,add_comm,add_left_comm,add_assoc] using all
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      norm_num [ins]
      repeat' apply And.intro
      all_goals first | assumption | (apply fixed_edges; decide)
  let r:=2*n%6
  let B:=18+r
  let fits := B≤2*n ∧ Strand B (2*n) 0 (if r=0 then 8 else 20) 1 ∧
    Strand B (2*n) 1 (if r=0 then 9 else if r=2 then 15 else 12) (if r=4 then 21 else 6) ∧
    Strand B (2*n) 2 (if r=0 then 16 else 17) (if r=0 then 17 else if r=2 then 16 else 4)
  by_cases yes : fits
  · obtain ⟨size,p0,p1,p2⟩:=yes
    have residues : r=0 ∨ r=2 ∨ r=4 := by dsimp [r]; omega
    rcases residues with h|h|h
    · norm_num [B,h] at size p0 p1 p2
      exact lift18 size p0 p1 p2
    · norm_num [B,h] at size p0 p1 p2
      exact lift20 size p0 p1 p2
    · norm_num [B,h] at size p0 p1 p2
      exact lift22 size p0 p1 p2
  · by_cases par : n%2=0
    · exact hEven n hn par yes
    · exact hOdd n hn (by omega) yes

end OMA.R_oeis_a253202_R1

-- Outer construction and walk verifier by @asieke, https://github.com/lefttosolve2/open-math-agents/pull/261260

/-!
We use prime multiples to build cycles on an outer interval of length 2hp.
The inductive hypothesis supplies paths on the remaining interval with freely
chosen endpoints in its top half, one even and one odd.

For N ≥ 138 choose a prime p with 46p ≤ N < 92p by Bertrand. Remove
a smaller interval [1,R], where 16p ≤ R < 18p and 2p divides N-R.
In the outer interval pair the h even numbers of each residue r modulo p
with the h odd numbers of residue -r. Sums between the sides have the
form p(c+2i+2j), where 32 < c < 40 is odd and 0 ≤ i,j < h ≤ 37.
This leaves only finitely many bipartite graphs to check. The certificates
below give spanning paths from the lowest even vertex to any one of the
first thirteen odd vertices of each graph.

To join the paths, choose a single odd semiprime T coprime to p in
[38p,58p]. Visit the residues in steps of T, and end each path at T
minus the first vertex of the next path. The bounds on T ensure this
endpoint is among the thirteen choices. The resulting cycle alternates
in parity. Cutting after two prescribed vertices of opposite parity
leaves two loose ends. Each reaches a vertex in the top half of [1,R]
by making their sum a suitable prime multiple of p. The inductive path
joins those vertices, and reversing one outer arc completes the path.
A single cut instead gives the cycle required by the problem.
-/

namespace SumRing

open ArithmeticFunction

def Edge (x y : ℕ) : Prop := cardFactors (x+y) = 2

def Alt (x y : ℕ) : Prop := Edge x y ∧ x%2 ≠ y%2

theorem edge_mul {x y p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : x+y = p*q) : Edge x y := by
  unfold Edge
  rw [he, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_eq_one_iff_prime.mpr hp, cardFactors_eq_one_iff_prime.mpr hq]

theorem edge_symm {x y : ℕ} (h : Edge x y) : Edge y x := by
  simpa only [Edge, Nat.add_comm y x] using h

structure Walk (E : ℕ → ℕ → Prop) (a b : ℕ) (l : List ℕ) : Prop where
  hd : l.head? = some a
  tl : l.getLast? = some b
  chain : l.IsChain E

structure Block (L N : ℕ) (l : List ℕ) : Prop where
  len : l.length = N-L
  mem : ∀ z, z ∈ l ↔ L < z ∧ z ≤ N

def Ring (E : ℕ → ℕ → Prop) (L N : ℕ) : Prop :=
  ∃ a b l, Block L N l ∧ Walk E a b l ∧ E b a

def Path (N a b : ℕ) : Prop := ∃ l, Block 0 N l ∧ Walk Edge a b l

def Hi (N a : ℕ) : Prop := N < 2*a ∧ a ≤ N

def HighPaths (N : ℕ) : Prop :=
  ∀ a b, Hi N a → Hi N b → a%2 ≠ b%2 → Path N a b

def Hooks (R N : ℕ) : Prop :=
  ∀ z, R < z → z ≤ N → ∃ a, Hi R a ∧ Alt z a

variable {E F : ℕ → ℕ → Prop} {a b c d : ℕ} {l m : List ℕ}

theorem Walk.weaken (w : Walk E a b l) (h : ∀ x y, E x y → F x y) :
    Walk F a b l := ⟨w.hd,w.tl,w.chain.imp (fun {x y} => h x y)⟩

theorem Walk.join (u : Walk E a b l) (v : Walk E c d m) (e : E b c) :
    Walk E a d (l ++ m) := by
  refine ⟨by simp [u.hd], by simp [v.tl], u.chain.append v.chain ?_⟩
  simpa [u.tl,v.hd] using e

theorem Walk.rev (u : Walk Edge a b l) : Walk Edge b a l.reverse := by
  refine ⟨by simpa using u.tl, by simpa using u.hd, List.isChain_reverse.mpr ?_⟩
  exact u.chain.imp (fun {_ _} h => edge_symm h)

theorem Path.rev {N : ℕ} (u : Path N a b) : Path N b a := by
  rcases u with ⟨s,h,w⟩
  exact ⟨s.reverse, ⟨by simpa using h.len, fun z => by simpa using h.mem z⟩, w.rev⟩

theorem from_even {N : ℕ}
    (h : ∀ a b, Hi N a → Hi N b → a%2 = 0 → b%2 = 1 → Path N a b) : HighPaths N := by
  intro a b ha hb hn
  by_cases hx : a%2 = 0
  · exact h a b ha hb hx (by omega)
  · exact (h b a hb ha (by omega) (by omega)).rev

theorem extract {N : ℕ} (hN : 1 < N) (H : Ring Edge 0 N) :
    ∃ f : Fin N ≃ Fin N, ∀ i : Fin N,
      cardFactors (((f i : ℕ) + 1) + ((f (finRotate N i) : ℕ) + 1)) = 2 := by
  obtain ⟨a,b,l,h,w,e⟩ := H
  have hl : l.length = N := by simpa using h.len
  have hv (i : Fin N) : 0 < l[i.val]'(by omega) ∧ l[i.val]'(by omega) ≤ N :=
    (h.mem _).mp (List.getElem_mem _)
  let f : Fin N → Fin N := fun i => ⟨l[i.val]'(by omega) - 1, by have := hv i; omega⟩
  have hf (i : Fin N) : (f i).val + 1 = l[i.val]'(by omega) := by
    have := hv i
    simp only [f]
    omega
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((h.mem (j.val+1)).mpr ⟨by omega,by omega⟩)
    refine ⟨⟨i.val,by omega⟩, Fin.ext ?_⟩
    simp only [f, ← List.get_eq_getElem, hi, Nat.add_sub_cancel]
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩, ?_⟩
  intro i
  change Edge ((f i).val+1) ((f (finRotate N i)).val+1)
  rw [hf,hf]
  have : NeZero N := ⟨by omega⟩
  have hr : (finRotate N i).val = (i.val + 1) % N := by
    rw [finRotate_apply, Fin.val_add, show (1 : Fin N).val = 1%N by rfl, Nat.mod_eq_of_lt hN]
  by_cases hlt : i.val+1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hr
    simp only [hr]
    exact List.isChain_iff_getElem.mp w.chain i.val (by omega)
  · have ht := w.tl
    have hh := w.hd
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at ht
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hh
    have hr' : (finRotate N i).val = 0 := by rw [hr, show i.val+1=N by omega, Nat.mod_self]
    simpa only [show l.length-1=i.val by omega, ← ht, ← hh, hr'] using e

end SumRing


namespace SumRing

def Closed (E : ℕ → ℕ → Prop) (l : List ℕ) : Prop :=
  ∃ a b, Walk E a b l ∧ E b a

variable {E : ℕ → ℕ → Prop} {a b x y L R N : ℕ} {l m : List ℕ}

lemma list_ends (h : l ≠ []) : ∃ a b, l.head? = some a ∧ l.getLast? = some b := by
  cases hh : l.head? with
  | none => simp_all
  | some a =>
    cases ht : l.getLast? with
    | none => simp_all
    | some b => exact ⟨a,b,rfl,rfl⟩

lemma cut (h : Closed E (l ++ m)) (hl : l ≠ []) (hm : m ≠ []) :
    ∃ a b c d, Walk E a b l ∧ Walk E c d m ∧ E b c ∧ E d a := by
  obtain ⟨a,b,h₁,h₂⟩ := list_ends hl
  obtain ⟨c,d,h₃,h₄⟩ := list_ends hm
  obtain ⟨u,v,w,e⟩ := h
  obtain ⟨cl,cm,hbc⟩ := List.isChain_append.mp w.chain
  have hu : a = u := by simpa [h₁] using w.hd
  have hv : d = v := by simpa [h₄] using w.tl
  exact ⟨a,b,c,d,⟨h₁,h₂,cl⟩,⟨h₃,h₄,cm⟩,hbc _ h₂ _ h₃,by rwa [hu,hv]⟩

lemma rotate_cut (h : Closed E (l ++ m)) : Closed E (m ++ l) := by
  by_cases hl : l = []
  · simpa [hl] using h
  by_cases hm : m = []
  · simpa [hm] using h
  obtain ⟨a,b,c,d,u,v,e,f⟩ := cut h hl hm
  exact ⟨c,b,v.join u f,e⟩

lemma cut_at (h : Closed E l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    ∃ s t a b, (s ++ t).Perm l ∧ Walk E a x s ∧ Walk E b y t ∧ E x b ∧ E y a := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
  have eq : u ++ y :: v = (u ++ [y]) ++ v := by simp
  rw [eq] at h hx ⊢
  have hc := rotate_cut h
  have hx' : x ∈ v ++ u := by simp only [List.mem_append,List.mem_singleton] at hx ⊢; tauto
  obtain ⟨j,k,hjk⟩ := List.mem_iff_append.mp hx'
  have decomp : v ++ (u ++ [y]) = (j ++ [x]) ++ (k ++ [y]) := by
    rw [← List.append_assoc,hjk]
    simp
  rw [decomp] at hc
  obtain ⟨a,b,c,d,w₁,w₂,e,f⟩ := cut hc (by simp) (by simp)
  have hb : x = b := by simpa using w₁.tl
  have hd : y = d := by simpa using w₂.tl
  subst b d
  exact ⟨_,_,_,_,by rw [← decomp]; exact List.perm_append_comm,w₁,w₂,e,f⟩

lemma hooking {u v : ℕ} (h : Hooks R N) (ih : HighPaths R)
    (hu : R < u ∧ u ≤ N) (hv : R < v ∧ v ≤ N) (hne : u%2 ≠ v%2) :
    ∃ a b s, Block 0 R s ∧ Walk Edge a b s ∧ Edge u a ∧ Edge b v := by
  obtain ⟨i,hi,ei,pi⟩ := h u hu.1 hu.2
  obtain ⟨j,hj,ej,pj⟩ := h v hv.1 hv.2
  obtain ⟨s,hb,w⟩ := ih i j hi hj (by omega)
  exact ⟨i,j,s,hb,w,ei,edge_symm ej⟩

lemma merge (hr : R ≤ N) (outer : Ring Alt R N) (h : Hooks R N)
    (ih : HighPaths R) : Ring Edge 0 N := by
  obtain ⟨x,y,l,bl,w,e⟩ := outer
  obtain ⟨i,j,s,bs,ws,f,g⟩ := hooking h ih
    ((bl.mem _).mp (List.mem_of_getLast? w.tl))
    ((bl.mem _).mp (List.mem_of_mem_head? w.hd)) e.2
  refine ⟨x,j,l ++ s,⟨?_,?_⟩,(w.weaken fun _ _ a => a.1).join ws f,g⟩
  · rw [List.length_append,bl.len,bs.len]
    omega
  · intro z
    rw [List.mem_append,bl.mem,bs.mem]
    omega

lemma extend_paths (hr : 2*R ≤ N) (outer : Ring Alt R N) (h : Hooks R N)
    (ih : HighPaths R) : HighPaths N := by
  intro x y hx hy hn
  obtain ⟨u,v,l,bl,w,e⟩ := outer
  unfold Hi at hx hy
  obtain ⟨s,t,a,b,hp,ws,wt,ex,ey⟩ :=
    cut_at (show Closed Alt l from ⟨u,v,w,e⟩)
      ((bl.mem x).mpr (by omega)) ((bl.mem y).mpr (by omega)) (by omega)
  have m (z : ℕ) : z ∈ s ∨ z ∈ t ↔ R < z ∧ z ≤ N := by
    rw [← List.mem_append,hp.mem_iff,bl.mem]
  have ma := (m a).mp (.inl (List.mem_of_mem_head? ws.hd))
  have mb := (m b).mp (.inr (List.mem_of_mem_head? wt.hd))
  obtain ⟨i,j,k,bk,wk,f,g⟩ := hooking h ih ma mb (by have := ex.2; have := ey.2; omega)
  have sv : Walk Edge x a s.reverse := (ws.weaken (F := Edge) fun _ _ u => u.1).rev
  have tv : Walk Edge b y t := wt.weaken fun _ _ u => u.1
  refine ⟨s.reverse ++ k ++ t,⟨?_,?_⟩,(sv.join wk f).join tv g⟩
  · have len := hp.length_eq
    rw [List.length_append,bl.len] at len
    simp only [List.length_append,List.length_reverse,bk.len]
    omega
  · intro z
    simp only [List.mem_append,List.mem_reverse,bk.mem]
    rw [or_right_comm, m z]
    omega

end SumRing


namespace SumRing

/-! Certificates are base-256 lists, with one byte per vertex.
The bit mask verifies exact coverage together with the length. -/

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, k => k % 256 :: unpack n (k / 256)

theorem unpack_len (n k : ℕ) : (unpack n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

def mask : List ℕ → ℕ
  | [] => 0
  | x::l => 2^x ||| mask l

lemma mask_spec (l : List ℕ) (i : ℕ) : (mask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons x l ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := x) (b := i)]

def checkLinks (e : ℕ → ℕ → Bool) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => a == b
  | a, z::s => e a z && checkLinks e b z s

lemma links_spec {e : ℕ → ℕ → Bool} {E : ℕ → ℕ → Prop} (he : ∀ x y, e x y → E x y)
    {a b : ℕ} {s : List ℕ} (h : checkLinks e b a s) : Walk E a b (a::s) := by
  induction s generalizing a with
  | nil =>
    simp [checkLinks] at h
    subst b
    exact ⟨rfl,rfl,by simp⟩
  | cons y s ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have w := ih h₂
    exact ⟨rfl,w.tl,List.isChain_cons_cons.mpr ⟨he _ _ h₁,w.chain⟩⟩

def checkWalk (e : ℕ → ℕ → Bool) (n a b k : ℕ) : Bool :=
  match unpack n k with
  | [] => false
  | z::s => (z == a) && checkLinks e b z s && (mask (z::s) == 2^n-1)

theorem checkWalk_spec {e : ℕ → ℕ → Bool} {E : ℕ → ℕ → Prop} (he : ∀ x y, e x y → E x y)
    {n a b k : ℕ} (h : checkWalk e n a b k) :
    ∃ l, l.length = n ∧ (∀ i, i ∈ l ↔ i < n) ∧ Walk E a b l := by
  refine ⟨unpack n k,unpack_len n k,?_⟩
  unfold checkWalk at h
  cases hl : unpack n k with
  | nil => simp [hl] at h
  | cons z s =>
    simp only [hl,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,hc⟩,hm⟩ := h
    refine ⟨fun i => ?_,links_spec he hc⟩
    rw [← mask_spec,hm,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem walk_map {E F : ℕ → ℕ → Prop} (f : ℕ → ℕ) (he : ∀ x y, E x y → F (f x) (f y))
    {l : List ℕ} {a b : ℕ} (w : Walk E a b l) : Walk F (f a) (f b) (l.map f) := by
  exact ⟨by simp [w.hd], by simp [w.tl], (List.isChain_map f).mpr
    (w.chain.imp fun {x y} => he x y)⟩

def primeBits : ℕ :=
  15934017845547527751939463349734315575032128066792749677883109155917229132242220982347948

def semiBits : ℕ :=
  1596656766819853844063523479923034859757880804688354652110721557396907060944513211448739408

def pcheck (n : ℕ) : Bool := decide (n < 300) && primeBits.testBit n
def scheck (n : ℕ) : Bool := decide (n < 300) && semiBits.testBit n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem pcheck_spec {n : ℕ} (h : pcheck n) : n.Prime := by
  have ht : ∀ k : Fin 300, primeBits.testBit k.val = true → k.val.Prime := by decide +kernel
  exact ht ⟨n, of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩ (Bool.and_eq_true_iff.mp h).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem scheck_spec {n : ℕ} (h : scheck n) : ArithmeticFunction.cardFactors n = 2 := by
  have ht : ∀ k : Fin 300, semiBits.testBit k.val = true →
      ArithmeticFunction.cardFactors k.val = 2 := by decide +kernel
  exact ht ⟨n, of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩ (Bool.and_eq_true_iff.mp h).2

def grid (c i j : ℕ) : Prop :=
  i%2 ≠ j%2 ∧ Nat.Prime (c + 2 * (i/2 + j/2))

def gridCheck (c i j : ℕ) : Bool :=
  (i%2 != j%2) && pcheck (c + 2 * (i/2 + j/2))

theorem gridCheck_spec (c i j : ℕ) (h : gridCheck c i j) : grid c i j := by
  exact ⟨by simpa using (Bool.and_eq_true_iff.mp h).1,pcheck_spec (Bool.and_eq_true_iff.mp h).2⟩

def GridPath (c h j : ℕ) : Prop :=
  ∃ l, l.length = 2*h ∧ (∀ i, i ∈ l ↔ i < 2*h) ∧ Walk (grid c) 0 (2*j+1) l

end SumRing

namespace SumRing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_15 (j : ℕ) (hj : j < 13) : GridPath 33 15 j := by
  let certs : List ℕ := [
    7119431007617043856869223843507336914921859666371069994836302920684800,
    20762007316683166730143419403705410495786324227236432253125153562561280,
    34942522954064990772628029605503033308765725524041997900746548650187520,
    48368995994804221435635420416977145956905912574655561685247892399328000,
    62170382458721743662769259928635546052132553129329612719811223690026240,
    76027580316858893032598322005221577512382422912865398205307515966987520,
    90100890467848836437442119791811026172668207302224647989608013160776960,
    103904379870420655698533649380663144012840661073479286056779268087356160,
    117440169550936406953871672815345377156515094848969755033731189190168320,
    131675226256509232786777470476693669430912533461131965125665628550595840,
    145098759609797508978115626857117358704411478459705929572759701264794880,
    159174159583751382245459725805697004375516794899124604932389581282740480,
    172599588558189256333895845539569825696481896481952240912849495275214080]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 30 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_16 (j : ℕ) (hj : j < 13) : GridPath 33 16 j := by
  let certs : List ℕ := [
    477235594580968053007527029674938509884323721436509807151313501538950582016,
    1378258689683357207634780113880080625786659217855980196907209166711927741696,
    2290006934735347537243334232790221365892768731992114591555796299133142044416,
    3191112361934288436910953479731866961981047786261668297104084482572084321536,
    4074398185651540077920716001448370745880364170815857716573780071462265953536,
    4993241370139101743253049379445337760900416893403604255442022242681791585536,
    5919110642553628645017726730128182144542677551608768118023969625939741383936,
    6809614990099512110893525582687742868472575156688254319923157785033222528256,
    7696392988164008538687835379270612305176243019837371889748981837681220787456,
    8629426812696084481992920142126222099294881693392287232528142352770002590976,
    9544722232065658443227772282732346361612195329738517063464266439050736573696,
    10410435881854614051412166133814992722857965045521612652583358536966193549056,
    11315006420239782295423765082320515082736374812542149863289434021639459049216]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 32 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_17 (j : ℕ) (hj : j < 13) : GridPath 33 17 j := by
  let certs : List ℕ := [
    30110936346450640821954136170359060844251150510496153044437944781174361707781376,
    89866877277455543533349147498373920437518131820746930143696689646553222994468096,
    151691718463082573042052897558334577269394829184181270305809936619364773129886976,
    207735135619412526502361766916794008832844000987221803643862541841980145979366656,
    269802388000984299074155204230976126474103822079412149474042343032451596535209216,
    328165226519270290266400699205729686884959284865949399435964993039339452378782976,
    385599883763306956016776317591633239783284098842015268852881251842356290430704896,
    445337778228603006524687103783126020035448444635374172440985411143109386626800896,
    504393545951246062633988698920538815325216603897177482895820658597578349788011776,
    563448412430537573215490741615672198442921223379861621861289252486838281485819136,
    624126156511566737283207331258915649144209305868354695424001832293976592184253696,
    685029173261642058707800518014108292884823519241651140860663118540468491943419136,
    741305082880284840558043386093768271344872212407876566067658884151833204569677056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 34 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_18 (j : ℕ) (hj : j < 13) : GridPath 33 18 j := by
  let certs : List ℕ := [
    2003469239910287491288320914809382697441695203749485895759551391602436545845825117440,
    5889637944789812811086485556322641561216254668934758411014746759110267794202212179200,
    9880504021247417547573235565914887633652856184014732897830507456406111880091554028800,
    13705901094470436235569656443001141080315028670829915871788706011289709690103644560640,
    17500176274563517960465806491696308441915505238518237196074362086488923595807947234560,
    21399919755540404328163497383720678232305369845812878253535868410708282893658436148480,
    25377153841049793942381476849444882651316508981825693897173556052840348315666685369600,
    29292074195668186028435237902836906261292315248301698674555508053342839054547591896320,
    33162233250168388422172057826193364981717714310871829058623495689013723399241282100480,
    36971805261839803162106251759421661205914807198919556874200546745310665984566739344640,
    40903265354933573603060329128386798952828596997398213651422429201001613580241689386240,
    44939545314017088342882920864098576340104240425851847666766742398730196188072813272320,
    48673349917366236695153695661983396865597413672587524801085740483133453427807952313600]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 36 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_19 (j : ℕ) (hj : j < 13) : GridPath 33 19 j := by
  let certs : List ℕ := [
    137298367058684704002558503877444652335099499131760842481035815049509724476897517002169088,
    385959985204304217662333324308832332603430834079853571476540200465747335273519493771697408,
    638576892275099247448673016959523967029287117131680197848707868461023401046117982859042048,
    892262101532797851076575759077555884353830522847478282515058241863092986467818930462661888,
    1158769014821143674552481130912705258473262168049722867317319831825250558785295724993977088,
    1402484628084434626238756151794479390128645512584083224676372712346965649910228419042614528,
    1672010556253221591429889829132829055153740631876550954123384877263798543215115708827180288,
    1919708595036644481716929385239552922037454123526787152355549132617294881164808209498512128,
    2176307988574059090420514479710660690343788558152459995792823186592712638965012257846992128,
    2424025348932191089424077116888099983188310692070434878871110183989895564623648955019042048,
    2677613665976353657504774823700675404115838564811157628147393653804786565782529385350044928,
    2942166240722493133244647176349678764907126313412461893804201537895188305329727617177099008,
    3198796686722613391857731624636290738449633406829212896872401530758304374382634357959301888]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 38 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_20 (j : ℕ) (hj : j < 13) : GridPath 33 20 j := by
  let certs : List ℕ := [
    9582603231410539637123459547350131695796987575139295852487365524529457012295517259227809455360,
    26274585206728095958129569123024687040506589466970058369295339251028331038540857137452055010560,
    42894506175526171696575309049311049816788539255850901905166665142793698523445523940574179892480,
    58862335821216255417164410616645870131169969748115503904230273168870856832360417680262608723200,
    75945667493131579807764820501442831422908537726296809316891654463175997131381305054478839717120,
    92697997715969398938261844887134363989380166895356341912568514404495529752926772307848085249280,
    109580968843216054445790178880209584935231661911985460196665990852029800168555567024072195185920,
    125612687596595904658141159216852496918366464291117308372858358882478928023652925378601481411840,
    142238984190898440436641401824931025911242350940318320174895122564660153488764297606898615328000,
    159574406093233737857264098253179318318199008212193376288096562962609954499597148390885582183680,
    175869669398707110699565699582741719936313497738157662717812211676566779062325945503316725996800,
    192297344988495759557637849564864863986016370331431535806910629776018916944512716105351855217920,
    209441547105236248328928453325789511100750617014770498097463045737054584943142562928021980192000]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 40 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_21 (j : ℕ) (hj : j < 13) : GridPath 33 21 j := by
  let certs : List ℕ := [
    628306441901793455929010464519066898028599286990747495432211117449267769670917029755597999876610816,
    1717376408752708321493388834597716618750777988945231314164404424446504884432171664089570080166121216,
    2742866334872592875709135460330316901120014601995879354976683101273680781327942436236831460437138176,
    3900354178634039759175932506013345662036711097998181346770638509468027379033642702736804323120647936,
    4934155866951751505693717361133092116600131054407869041275434111303864027195058582670150159622213376,
    6100387453389385206825098805598971838712069792614167224506428500713539490519249503964810442939702016,
    7181531031872771770266872988460491109286374444102653602500559760661483876844256701139612252562788096,
    8232153490017715210146503336112529646006593232742070915147992140768430132058755146083636076097182976,
    9381597937078603817574673687229201863351623641243477053464113054805007843291575186905485989144827136,
    10423708847152605242277882777856397404124608053858156418257129651960552215253295299967598214388390656,
    11495908433679807035781673067787353859376975789209106995747811327600949850764079790990661564876856576,
    12615164663494003398292082580021937500659304683903950003518131121358144463078898829325016579831503616,
    13691986920961669550779516506368479122144971754589505359397302117695339774059021306726921808101773056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 42 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_22 (j : ℕ) (hj : j < 13) : GridPath 33 22 j := by
  let certs : List ℕ := [
    39759327125284384972982861876173826148316656146170020953322145711142434313384615991460449887561482245376,
    112850709976895037008502905207044444528437160486447931877856952963759889204287849241495352742875833308416,
    184237131056190250995900792384975924137699616530619213910318233080649392447530490751969618859841396413696,
    256464473208685775131418908070571351007988766536103254079381459959420862372563731583014331284360751355136,
    324224458317410900517507922954560689423689110406249329769285476128379570451759812604388794970021960094976,
    394778583620433195641952308264814919600420438717846585508550681918991385747306321624177425472825340073216,
    471209843294529522159514314160969063905725861258635704859507516032410215118514999419743395496751668270336,
    539522096127624221162921002001537742464137980055451560994064546979869022873066857474904828068151512929536,
    614826955603019942644481025087864267897943689626019883655126488940498431266944730756598872557586996925696,
    684825549042271837926412551205968369756395605504915338383638118407210174341624215910434936544926358574336,
    753697648651456749226851346371444941646731837653585992466718064921772209534144134369173323285305541266176,
    829009044197060365540203963665225806276118414215648988866128629506011350099558689100264680661794686244096,
    900395461386558210098221513700801838678380057144084738729957730528759307835597078379213736301930451440896]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 44 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_23 (j : ℕ) (hj : j < 13) : GridPath 33 23 j := by
  let certs : List ℕ := [
    2715753789703680958699028214981484177207660534697451296339487844278732729066676023006089435159536090322315520,
    7119489231854786989305272198355998825813618986269805584979214302292485655142510568626311783492993919998365440,
    11798083045147454031267634177391037098326585964560286256557423218094957947253707206941484360912935875517748480,
    16458473092458366653634481076993234103874341801394365935639971139529590747488666290446353777869084567471663360,
    21487040460163391978868366017890240671536942330516324610560058365002809516461666942374340800054685808100250880,
    26092166767869516944739013246166310008873698812104579517420697599296397974757054576587986953888478954521235200,
    30844512312306995391812444455148548123500356703140782805106356413814628369298947122390248536658171007721411840,
    35466771790161153590899098999899132558227335540471774594338531876794337343127024583111001988651715000498522880,
    40292578457697280755206980138693485239104821044753592307842243010113399705216857678450343377315906362121260800,
    44971387029534116390806069473524282800784093430781285599226547837823339956087302988314619388298195072912592640,
    49449013869763963491480118850819432636290796366187910521405710840555122521944897239340800010596852291517157120,
    54053430153238124314137050660332456933913311747707153925915478818793196520295385445000969916713583123597233920,
    58805344289768003504060827325131292821777049208449914953240154158489947818783519833729873121754629368932209920]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 46 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_24 (j : ℕ) (hj : j < 13) : GridPath 33 24 j := by
  let certs : List ℕ := [
    176838614618685751159800249399211295170818709186305781044992852894667056816562749703629301319693451358824138419968,
    465432152250224066429690839447690144912117406802120941490778155237495156525102640602868730361775326955635976843008,
    773260324728091120476569764975509387217075598181472050878027853370417310269062317652833503186483709449888804777728,
    1078678857539349372191565864847018888772470999895370031562442777585079976259290955075524696639254609619445789896448,
    1404552974208084936084839405902809767655922468111358315460606981303034780008110480463704473733391163900129914793728,
    1709976240009000410470282214550710181473137407252605543899462900822777908241551823342373703528496385191427226087168,
    2009316817007132749353542377161685363647275279344820811056399525487899331053399051737701892513694853947760164613888,
    2327957718737215242993173339250563984737165944870060289600527773463273212267055113879373471097521296275331586862848,
    2618956345299334217896197329564722378030327970141475585868976973131186222837167862548649862943282045367702798085888,
    2930382687346693352254332308076561992977517579386626515582758847070012121226710158498969053067443282262807563874048,
    3237022204712134316490167022310457729352138265900468658209758426456009759306207686858484405462476793528563614756608,
    3560468296385406730931479767319020164638839870916445351255486579976988135986860890822940508230694881717527321390848,
    3850329972182056503522000575355766907567185440560852429201289094568244818363050195115500509960132673100686258745088]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 48 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_25 (j : ℕ) (hj : j < 13) : GridPath 33 25 j := by
  let certs : List ℕ := [
    10408155139008553257054145057718936841798591092793624403460566027974077609995244653994152957784791213099200200670457600,
    30582590819146624501010159752348047194106011383823043950395898308196849413792090468988441435890622306043965814990711040,
    51774398574571201171959931030597646941472244078193297062126960244017393682284190405659124701374437799790988931761711360,
    71950069010165649921557420292976327295367323921128257413379233426266843349579904598331242128350872237324372041699823360,
    92286136064229627642792113100080353525286638384085836738034463136438057876464558460094084069844111928799319679310506240,
    112062236089377623389326880515397640194261652385751401157378785883656746934036063954269621294652125778317288733326053120,
    132469703657424607634353529438570567519315357958617628434062392151400602889486090986688987654321744844133637378991066880,
    151547049201333209279761496869972409383806748799930855535906529940764317013239311106068773345134774130084563455475984640,
    172423648135835352153376626465279159715935427302138738119720239668224670305915712909149484496353092613890728202512902400,
    192051089967206236190179736804016690390888980883997422263990939905552713619233021164287191594211060615682573851226548480,
    212535822373900590300645579177206100308985354630702498256001382660282012284639657142729817162375422145061474990019324160,
    232239898859303762153595221969907358393877221674028710317536457160770159348523941441267961321203043536907390823577954560,
    253438809561078959553677098693904451478927067125622498305102517514234220446683154110763656592599395673412154838703804160]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 50 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_26 (j : ℕ) (hj : j < 13) : GridPath 33 26 j := by
  let certs : List ℕ := [
    682047388670042634124040008101081937119812550227365229261529546925616860312984330289275568931429651992667100200815173314816,
    2081424853465904217690300572540537307439083710518149979424131701268256958020260170560485840907132296651985810105226538526976,
    3393086590045577895927108482833570480775885386671375569154055667097405418934000748481651610738215750879458525644195196055296,
    4632587808902756606747106388618213854995956075239150629681729028299194616051027942080126906969808065878054547747155733391616,
    6016773428484325393012751975721392652180832104866932508931368255971316900758651581518653243161978620052913916716000790720256,
    7282259168429586395599387256767042296720554803389831993029210251574783128574990589919811905954424486033513466375636662628096,
    8666525165948904983956263691844279168206886446647234743709202096044763769446470980352828038988725178695957053755544724057856,
    10045225160627375597483976802077325806497930419572956576923858126780639888239111858046513638474063333568217881099094698503936,
    11315812833639421930536657703592558793149559179094959557923818946051440185006285672292446543782310647518225153552215299860736,
    12689670947895685264479465914602221913967374532961363902565232551252164698397789213588490142476039788879368267566215823634176,
    14011298245412608052515993399263877483986576869513325925650997009989166624769179766334569381837249639569727997790825961500416,
    15245796751622205938375604898957904813866731962209877781844263232191199256495775775922964620790434917721275194819170433774336,
    16567847222069400831027645604853087011154424979974941405427494847018134700864563675143985830757720789318830371130211287708416]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 52 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_27 (j : ℕ) (hj : j < 13) : GridPath 33 27 j := by
  let certs : List ℕ := [
    45716735500895703630031553976748563025672881865512865518984849803485513220233066739119208922589662709209405679916351078386903296,
    131331333923376740160291713792268139887106674956430174926109230727572209020352443304920132690214698640183588512299494912853289216,
    220342597528036441211501885067577490933795414943248340964097965841873558413902971631782717447965017944353144521704069180175165696,
    303968811051468272892538539851897818787832282299383078500429538740588662883922067643519277544791150570853393890770254812689213696,
    395343959396265380377695688566430440745012003166973579209925832306548619789604943839055913706847003578093255761859726570532385536,
    484349810485955406095742170538109896844068636433588179669061993186229103521239914262905469465096080701009132424000242967206966016,
    564554455929246063116173276494151397529317741819600965359579365221360497947810312913635823603284087414533570349712224505364490496,
    651904986599828005629326380763116535748180601347672223296479350294942237972353052949216724768123272556873883750162795791198464256,
    740241968051668141318802320439851086503579956299051332967789913090132828127062690407823931327581194277788095049210574860381071616,
    826541543860095002247204774336966631560155811626924034634981600381129001173347657573514351376585328227438983782176062493533153536,
    914208059606463887178972972747204509578154170465080153385474764336159811790419660283639478678516783940533070442726413661333104896,
    999488323685375901753648356313413201457929170887353291044798120066266584297049060527291373363590166385331917242447258772079913216,
    1083771580463104663686188999974229327093191232316291225320376175187752772714205392451859750228603416695464930070465069976023214336]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 54 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_28 (j : ℕ) (hj : j < 13) : GridPath 33 28 j := by
  let certs : List ℕ := [
    2928506809430125297943299049654062119181700650841438555724827589855624292475857376341580522288431888256258253147996955487106547459840,
    8940257176906191634561076829810440410487065991181987939170409761199111776028654762668860182777540141157186276416453224205555617248000,
    14707585784467317944805541141903469662781128948835336602623764646655236833037894023245871193508816675917286524936911677692236260192000,
    19919860256595672881196579889647397272277852367887319982514417463214568695618312521507438136438248508783172274436559912929789857509120,
    25908653525075656587560922893268461877151291328236174455304530230486484607698320430442556326655102382027169125855681664695064924399360,
    31677363057613680281503415704434621816773830070352822854745048229549401094231790031263212615670773081193898290104192123109154677336320,
    37222183231302374080872798234645797379377053206357849877645320108815608455292047447568142701771809877261011645449084868617019794794240,
    42854600091421734731371094830639177510746817456280398805267060796479430724040017906545820314651712988217843870010898387939522821891840,
    48644022744310111315199087806568932358346667309321672908530349635339932212200143156506118283949858414349459186572110381490242050074880,
    53969369483304917299879825284936174545332269432893417190603228466701752237855457106889910429518987363207718602036314970389519339628800,
    60112830459807996760787783652168093313848082792193353550499406448121236052079567654786003645698210262257151456520838613799437790621440,
    65347798365887962468539306876471920630400238419590188233059225182101952833020475865631034350473690128456082875500979277466254561388800,
    71025012515320467127361336187829604107935374437491310837159510594389561974731978556929027080702414950303498030566155304771676239701760]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 56 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_29 (j : ℕ) (hj : j < 13) : GridPath 33 29 j := by
  let certs : List ℕ := [
    213727584619417954311010842280338631458977100662156027423698086605532651865902551448904748037111392011110167256389249437303156386233465088,
    559703017968417407647684446143230452380748902339137314569854183677252651018302714459441285276276474624434125521186603150001475460243536128,
    952286560385143370905766070947312732515463310331590611065690089745995899274183981939497287630911965457058437745034712162634729531288858368,
    1317074511951442635555611962856888453657190282385014070665805538652350393584349414764380490356740862981482795897823405047610508491390728448,
    1689249878606284729098304446482147874952982582813742013509977599735894268630494383910830801102992125952867016426325537516834751887785078528,
    2049705100281881218052129366830456266072254398075734981446420644668553510839562930671754429170821211232840260841485194800380491295433828608,
    2437962149316412795344139736309300479432721139508331374959301030597055455793394628197816109650840800511367030428244655997180641169928105728,
    2805737152708825350173774138387803771644492352388785106939844155867225820628436108836108401058720224758442205937046609490040240750636314368,
    3187951643314712384441369701430670341514449716052800975391872679504789297496610128165498568036064016285937641559343470764991456514247637248,
    3563000358588739327143296426512973537413425529989593255866517688589826400700421876613734518109880681807453490321929291468978487452936845568,
    3913376574324125396932816812598453489985711938085855415466015738458882075607763405664681486371909635900210975132488500985598103496485515008,
    4304461056137905821138874177900786900919320310158334602090060864650714151453512983785459179910685340265908221284450970579113783576586627328,
    4692530982123212188173528764071374812473351046390746589091436909292638070855025695957176724277643059954710046497579407646371981928506076928]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 58 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_30 (j : ℕ) (hj : j < 13) : GridPath 33 30 j := by
  let certs : List ℕ := [
    14870972084167208226136452474709110795527083739623500345101733838228001238476752706516704544480706898724364672596372383831549338227646239750400,
    36965367733202995937886504436278598418568944284930357597158772752151115843363991163239120035709060356238403261223556875158319499298453500606720,
    62028759836464187718569571269164594230240553928205046904324557025064620704337448292270195023897541544164106120472670728436942575698361260325120,
    86322113050758780100739464193673913379945844337821578117941500642121581306473194811233729578227116438232441307517686211817375278313742604581120,
    111280149835395083252371968703555299624473813244405932144499638883564044161119362394234909983691260748873284057285841310062643967001666454698240,
    135471576995760084147556655782379023655798151561278370316631829780522222857399933018544406091124461928366775591003824758333427016872294349420800,
    161013140299714771023756258192723253919287314541731707721806008565825042937571534365242601331623364823182969377174423179000461126104531776190720,
    184157389116225457997981472551662496372675367184180805271593727024170579798316846800312669893996080993039831322335611621669472637883344946346240,
    208352533147675020362084971540537664012957222083554662911739462131605665283136779213378680355109098146074574273885032505160241241721693859887360,
    234083113826045084739026321884995469200847013618234069222555056204333683300414143495120877119433549613065762437598723908713889990208081864833280,
    257517608129250635734363379531920611983937833947494559221164921178473844688216834263219176688126616482250016484358079415081635763799294737004800,
    281240900198548635107474247079776832341446780206522161983530586329830751649327474292865420038316559338921811758072580684798716405167124034238720,
    304959697395387856774701788487379321963017547344592095247017379781122064392996399942845711383064880890571245058719287908882971829576894585125120]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 60 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_31 (j : ℕ) (hj : j < 13) : GridPath 33 31 j := by
  let certs : List ℕ := [
    843203747828492968394436363877706815348110389792773171491096073666450061795536301941899138796548181914037146710844628188265041482720174134818908416,
    2516605295045057789077950368629877848590955524283636326418945949461050977520224974937838371388493418349358362037474182388874839878453201773815019776,
    4140037151399767175361021076037496058892697344124632305351730629861990087237168736474631333723229771608054044930316936573100335943609021037291120896,
    5619747298379453031206317002710182450499744009397439891521970114709007624336718984437028754863418038927044363679929698536697213088558477564627794176,
    7367852745248458223383468595733815773336125729450081464796519395977279650844152001694448135814255983363680965142216499317271743938803979593469801216,
    8822271478333850425506299260955291106202443552105276534804946820060842318772449298961133097326271146641299379487954898422812761101882348188959385856,
    10476822494837461045451517560628555905794815615394952287437826974311809046289761799460778580085981058441817049988761103705610101638254121532238735616,
    12143907386052511639318560133830894260985676009066022811053189966492603744768695102482700662038951269047526594396426765833900423224844551402814843136,
    13617789408311326153904430194330848014334277620704125884506625807160602375067786557068502758777338112290025933357465124687812796854057712193958720256,
    15234781420904949722921862908500749345756335646036475604725542434325702168682401250397794985752797225653628876604440782010570469836885503739522593536,
    16864064083250331072785996518250096654944322869557289477830952045093726430080262008810128056941173187841803209930535404113744708035554914315732920576,
    18487446304493574927574348749591147445368141433162606048357317307433485809640389195668900754929238843264738513156157024450772358647965550822366262016,
    19992423672046450903332846859449194071888782589590896675135343928956730244317607824884408858494009423975900713884845406792756880600969055053586772736]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 62 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_32 (j : ℕ) (hj : j < 13) : GridPath 33 32 j := by
  let certs : List ℕ := [
    57704017745750377314111278688134554876190575946834348575752475347328685594975696625555307480427475560858324874354658840204563322315705043568747496747776,
    157539134648102015431788805571850226134348497898973197979306022958772142204122294833316118547506280937137346781362106096292981318239490850558516461578496,
    270495179666999254106877729259302836857834567893313554602036034599747290852573701744980442526446656833165194794543599805577351807832811058042155899958016,
    368258941189667961026625600520390533797790804675297519198654782519150860520949046654191280046725385637505484607881652296307866399982652119245920524055296,
    477965382596493156445003110069743801147565139096877933379767608366768036783232284781505749849001395715145223411381073373985781549540775531777246394462976,
    581029342972895209335623669710787313729319220975610344314574310311066518540595277033905444555196974041416406286292667633183189036122428170489502321223936,
    693552058293980939934660982402309791746224410399071196194425952753973865009421260330210112088122331909879195472768338904743480354534846588107506436679936,
    788528485217009119245315891698556282707614822807894979460927915551738162382498681447759439685527179488311376878181370667335921195580424188826744735675136,
    892408938999140845202969794737785489407790046457177515919792112292368258419125435472418508794561166070467064859812683328833666228571856763068052251617536,
    997200618842740100465046002432745115740161256036914514646165793729543401497993823536065584046129416845305927080726287025148917200447147522903976875799296,
    1102733987973919777609639494703439891852487554185953877046201879959323148963247075803237452359649022976708643873462556257897623295623537043025203918940416,
    1210346747595940330103618931827719217230052163429573680801631849429550622014507495719127337490268451180854464590490594906378795837364959864364896346450176,
    1309791890180687456630792353237239769838869710492617179541092704748056434944709580354141541550324069225948079437227167168435910708744623423308257550674176]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 64 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_33 (j : ℕ) (hj : j < 13) : GridPath 33 33 j := by
  let certs : List ℕ := [
    3891466932801567833860478876528254091459928176319739283142832619152608875828788360486147756634432316647428323409901304072286824955858470693635098034631095040,
    10406091606069156931760597419728305423117202964013366673382011091414869485705210049462794405792620225195457255340838493052115461835794919847103850762541740800,
    17379089960314979434325076580852725260656524763067224066138669159346190955848002097258614882880924167582847166966694398452654440881013927982453376470324622080,
    24484282567323675462780529449573101616124499389801450448603073083643371477928786736404260390534551371598334217501679785601239449780768495399388747629287453440,
    31402722916085035914089514086372382341196421430839220342506367201851270782834427433572376768284587571017108199097782495114657826364598703437056184334102311680,
    37811650167778963884925984791421144813946015841317648892873058424835813848751101762669762397011996910256916198363115713297100800606128520376450912374876025600,
    45079000797733895616645546889394133682497261816155520398510893298927422994716240560474417164645326080492456827235453699509936891674002350046502933115320677120,
    51916973066735903933779477035453087510858937504014246495228728183293316459053737693430318793325381604022362575797301063410271770882862258083825214583659836160,
    58486175731084920023511008846302032885183777938073859194926608287499292022541241449101637769756834727084807768831968504691489065574410480620341342495801619200,
    66047238748053590485840022534167023132515534473158707619803158757158333396272575713150034317217262004263270313379669768940871054885639863957174051245285978880,
    72187701760336456185628857583600717152271213023331580359979558708093796936646828193172832019438191971381317126639519459316636088875096835728703854583363941120,
    79403291477825836455118850243604875176696555140903421175122442769018581912436334959271657625992396478715829962924113575498251194215001077804464492464443503360,
    86160937157836314438789511890228054247780065743936128163836950426223810717246304570596502386041195531575392841573960762824934679567119808090288072988283646720]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 66 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_34 (j : ℕ) (hj : j < 13) : GridPath 33 34 j := by
  let certs : List ℕ := [
    231999460340860975686785977252475547367183705152008988397512255942900556649336688359954311794940087644772536906138816710019094906815208733274513129852208342382848,
    682076134028862731569302028681743921713344011768240048648140975778422757142394988263930544058385573393841359281972169074275619199116259355139839963045350087865088,
    1181194895797285163833731700237040126117521700690885479148113654474885015746041783645878605001366988024193521759489358307615454423492281444417121304246324571418368,
    1604498916744995755833120767940964253862712144316738914901998561562220624848970021105267095943684735375954590110123979729548525687686116161848729077389839865754368,
    2035278726223568955919260498519060996205635732184554715086042094625479058096993041968892781038463131174579675414775638370097647692471601171832861653889760264991488,
    2530642495832992403146375975836596576174434724609334173499157494492829402378980791648109013434658930386445886695580027951088994364444040567183438367666753242151168,
    2936620302533673981647321089722018275145760080716584347323348744771771980926547147651727118961924302675566684851166800435292131099990183963931565273519748704909568,
    3384850375607961356765177191130936860788149974883583421135923576981284846549433191410911940591960763284616629339691524612146346871128083475927466688491389579180288,
    3875079276269741355217059749651252230249708809288698365746387272206406873465408291867282820532745495534298874370136936945491493660696947391459661394350031657513728,
    4307403477292389426257912731682693596796025816114439861010008998521758774673452192349539899975098466314219640876173142166663004738251121888315526106887169361590528,
    4731036819674374097701843197879108682597148064389093870509671217398480882984621267216130955851836151631247555485333864309487515252359290764563612950911833999422208,
    5203630271641524093645509860420476346642607211438195499185758414785505947936231821209412267135632878099702627362210596039700919442798578492725697515825431535693568,
    5625465277953262022363241721141166842094197136878804236698631650636966932191804747290364856282788468596297730603937533034988901253629004774408183005729851809216768]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 68 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_35 (j : ℕ) (hj : j < 13) : GridPath 33 35 j := by
  let certs : List ℕ := [
    15205666183791104271420649920792377594437056940866488206029445131228577801384602173794162501990956069230939770701730007286880413793546449437354396209245628291826200320,
    46417341123258775748625027340570950160071708572307951013087170756979606572129875611446013297744915050329025157765635022513024318921316152376081029232992005021257445120,
    74069919897010891921268984393679414771157637980055147429365666364354129583735766151806543956819806853270157537585847241848627460915081939306900306494172367340963639040,
    104003470939975571206264846400510185086749037409152974130478069437432817327036979318092178705480880922124377686371239460692828018969371719256452104403316820509860048640,
    134529504339923269467185363871789761421919107917923495931254680376216836471036742560419323324673413257335112510614849854007696944560316655061212162371643118246547173120,
    164480972141480410757991786443401519164611279692870290161173324756315512826551947016244621795855615693963812051834948959926102231893575510262818700229787187985366920960,
    193841781466955076083854740061535552775178688746097226110543605788506974918450103892743650512592493009330107863898761380955318687543372067205443970919582784269395439360,
    222632620803715420286656162309116722843871820402209164965265336176367749844786752166111800631532419926764468808205243305239373625657885231428112812716416722362285960960,
    251319898860770524454315109283348901585172445952353288148382405297165118534405648104397769508455526261924132654520178549159562965483311808725659048564742772800253341440,
    283683285050819097075687966922816076424009610307743636630405627573383935524441794254527805618973227815620865962073941556323355482482391786327264773531500038809759788800,
    310396490775055421774977096663775998167440466731865548995771448517737844615520552554919646377666576364041509333516969548569729951657673187129741131727509497488858689280,
    340456431413798897826940489390153769534060704060153498216255899475202752345301294859010458713868102751925061297569494230951858403598977088591133889771838636451350327040,
    371442707216195818794330658058374494885872372646714447043670049305214493123386409494338605695261179886214622832836745900749359353084938895219753470255005604807697903360]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 70 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_36 (j : ℕ) (hj : j < 13) : GridPath 33 36 j := by
  let certs : List ℕ := [
    982220142483342184935749490464918207412686478354334141582812450578937681169244874648733775514744695500482163624485291298341578012636291775836304023716387465580594786616576,
    3042006867006722641955134857229048126520447650142394032392739182084612903098129934823897536629481624086206831591144706748653823045941486773209185365038065905134581396293376,
    5080241999779631722166380528690504932027119849707100300317611508125368942331105947100868201154526585505846780657572883018494775679422953984117681377080201143282074726582016,
    6770533279919793970758942604392210135904222508377677896182462187595042808076404705887810859177330946181758254623707848779873731184508096328327451019398270953804364613168896,
    8906569989280443568368022246931151224253594049686399503609952060310216616860453205972916946114556386779622662064868789395139413781527136882042763835762625942455238388761856,
    10869911278572907463657165384947412592818482773287893165002822169694460952616745402155048344017280534562532511423320374748342885594540480297656375123458033407076309429798656,
    12612599484318451170876121012754517774129797759312850060146773261104383636864781434854640732597889124102912066227270820170101562140981672254881163464784955476627274873846016,
    14718973473907402405592146416625002836211491334423141459150811222903655356241603400043679064259629563035768005500248256692234033807410986292082755992084140966425164030428416,
    16462039071987328409628264558265482212217714698750333772010305109725841872919969199661258662614938830315547473944225079125916324182699960444985627614270029905522458451133696,
    18500450755184625046384832754198502412283391495686045937360640073219804588097602293157507608822195328174926981850139416590910585920543459711298975379106645980019142789048576,
    20424906119959428344687108647762537721689807374812289042738757729256022664703910033274160217242066980130482796620228749470134365055470460689874894817635606859309728656926976,
    22266513749626449510001435219312694542402511321285935187017339406115328281388949532097953543917123037538333276028858966816287525876178564294671612938550606845796903256077056,
    24251615344264049402793423172570474992378275217333681876079792374923495829617123812900179712975717280885078775813672720173307406750751771286785749276677740844567935345899776]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 72 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g33_37 (j : ℕ) (hj : j < 13) : GridPath 33 37 j := by
  let certs : List ℕ := [
    80634557549904631266898660460396326129896821188743273609654764764574352242821244759851236689097498451157868050991361445013861105345523822536561779015862769579304483951575058176,
    191999040223035559909493962206070608179519926436018903447699879522809904405803923677620793108604060614737302847420930404427943867360964698119592802007296524572572150569720494336,
    332446139362464554698713103729875316795250344534706676989991034189880361766117537517163764819364417857537607554134298354424712630243460985666602694913846248793770972975522132736,
    451641851554930143584678740263466421556363464030105636788088888071238188847956467925889222935973081165271416013712706374401915679816772861625123062596572720222836681127795110656,
    585196546306115494759759966983000911266747064299992926486644998373845290288484658537773587370018535787884360610125076072040990950067574387913653907738598493789344441516315133696,
    703449448089424223751839425854087938895668076038606945639733605915706852079687124310286814916572537333787855232211276366774937924899756445390962079624963329419555352114264164096,
    839003716453068734969428867333615969629567298837578477060777222970175081977353325099537758974295471169124458179377482717382659993790174795464131695359205319986466083503060431616,
    953272468278377059283891178891470398766491520723683920707326659065647993739292375767359635811909938622421148553801282941363616821292442599506460581111546662556040761420313405696,
    1077393646229325513019854743743488033240953866777190256692590114266258254526508740284245253784776116194662143261153878600143327529064605978435754628955747364477535362414080837376,
    1210990519762488361335488578873021285343037628653186532030586004241774037731056337323978837893696264654632583708689981627684390069877612484183639294466089123744196535628739392256,
    1331164284359324630813060775195322807118176793053457842482854645631454289812080148337564519710214075059050265528499358401462049923828237495289182078871885852114590306878126172416,
    1464697506681034700632315955130918674895038587313500610833492913734803611876640783333532439080885199614336766019938961400975063747449683500539602976470793883500727865198602498816,
    1586438227672144503900497684755627177959976112576474475804322739180242801542561409734320361735789460173211805205916800244704887035475586682651425451959765886886680261704353986816]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 33) 74 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 33) (t ⟨j,hj⟩)

theorem allG33 (h j : ℕ) (lo : 15 ≤ h) (hi : h ≤ 37) (hj : j < 13) : GridPath 33 h j := by
  interval_cases h
  · exact g33_15 j hj
  · exact g33_16 j hj
  · exact g33_17 j hj
  · exact g33_18 j hj
  · exact g33_19 j hj
  · exact g33_20 j hj
  · exact g33_21 j hj
  · exact g33_22 j hj
  · exact g33_23 j hj
  · exact g33_24 j hj
  · exact g33_25 j hj
  · exact g33_26 j hj
  · exact g33_27 j hj
  · exact g33_28 j hj
  · exact g33_29 j hj
  · exact g33_30 j hj
  · exact g33_31 j hj
  · exact g33_32 j hj
  · exact g33_33 j hj
  · exact g33_34 j hj
  · exact g33_35 j hj
  · exact g33_36 j hj
  · exact g33_37 j hj
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_15 (j : ℕ) (hj : j < 13) : GridPath 35 15 j := by
  let certs : List ℕ := [
    7605131303232637326541519002165648090077572572876538428107381387953920,
    20813614462941255505856938165581081763012400985633497284155752074579200,
    34618794611854455676811089562346094370165152459895360659098013318644480,
    48854479070887762983170725592707101284371144098924967342371051950311680,
    62385634194420890837256669194908237061528708296070182077596617573013760,
    76352360130179050271313410493263996749849385587701052430346034210540800,
    90047811459544221057171908705972363538250959311453969833908816011723520,
    104175870021790665204548900198037378731722970669635475189848034214938880,
    117386039045886630763438159837935267906373933015154954111114150485428480,
    131350027655888999279996473914865525285487506293252789760201430712326400,
    145099175106176300218256534652829954254789646222545272902911436533799680,
    159173324486975106809015516105101814509216635532695935482553587137120000,
    172760497528481025969505346812697281563884398933999334615042385393880320]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 30 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_16 (j : ℕ) (hj : j < 13) : GridPath 35 16 j := by
  let certs : List ℕ := [
    494738153925935002629992566854165398144102404177945500241756647128699243776,
    1385325699032988108095705292544360787797872184714140581069775993562553257216,
    2265105001296556282427145768632342199694837230169598412705588407603390323456,
    3198207520838194533952464706726242448198856036735524245964516673944579476736,
    4088601871375461282385100724656242248648131619955403635965560004079364214016,
    5021386314506093270710487913576599615712191975628005459812391172976701872896,
    5926164174031190183048521643766333669475058970480181708180558173934072896256,
    6827242103771143847349478428512421423649355736016529563256092711885340544256,
    7717650743921051724989522827119927129893700119142891979760933299172019018496,
    8646970349693011621936461937590989030585253349788100432483627071372680502016,
    9509302524364867312493302705956782322487068086319146702726662943666012429056,
    10406943327553842686041552777128228720724908933557797014249864862376570657536,
    11360888852510730413553514171908283826186753940847045012343445344697039198976]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 32 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_17 (j : ℕ) (hj : j < 13) : GridPath 35 17 j := by
  let certs : List ℕ := [
    33350386915832116243131366999072036652847749543509784398104028965521615841139456,
    91714126581169978107603539550613895457368007529615321448956413502783883541486336,
    148445942732506098102522855808368660883414024166344482381047842708866915305922816,
    209592286071706728570674653159121926164773440783943356641853020562131408775946496,
    268869687104769128497565780708231380641025396807506251286050900317786203100160256,
    327705637808331254567198043873108042945743322085856819112904600068285414283942656,
    387679660672540700965682723203445032169799429771407270720191542156099509611666176,
    445800907728936443033939296542670152767495026206472127799294607232134263233846016,
    507635688947095187165427624671188005209562326741665849139021385231451432343575296,
    565300156592860448732875519832256745797543525425165743971920177150928651128937216,
    624596561776820994351939160304664054042683893354391132430697485726051014247588096,
    682017723828690018234457145749500037768324503740390048520270259235858819915325696,
    743387478119055665823649131287336805921521532010743657505907305467348440042969856]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 34 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_18 (j : ℕ) (hj : j < 13) : GridPath 35 18 j := by
  let certs : List ℕ := [
    2185650956940695678174479649174226738664353828577031930703992235953012714001129020160,
    5858809472520738348982248324660367714543506142124906618890002903070314460057836460800,
    9956388583138099124183152520803394808175066288438364315598760780454079060453225143040,
    13796310867482215858833703479538149121656054945219697402094035637568580193641459096320,
    17620821669821294335555513334253902694946162824495825443186956344065772130240741251840,
    21385576351522965925956302137088263411916271482313412301961760730338032399807667772160,
    25407504579604909906420223826542396281841930654606866492659002629646463808098744933120,
    29171426253019866730886277905338403669058159424334941273376487157525163149211584961280,
    33268234667760501698344032198090677221451314876791060794591044291460167136330584431360,
    37062628652371211143306316428650448211485258220989206888056282293681746516983846542080,
    41054206141887382380414855400891130461175862859080465222771985912278771294833225767680,
    44711890657745098197926925668423364045930187254558161667362346886413693310947171244800,
    48718880061649385154050479831928590275855176107435191275551948695502550312991852337920]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 36 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_19 (j : ℕ) (hj : j < 13) : GridPath 35 19 j := by
  let certs : List ℕ := [
    131365228490230052492199030734137864908737351302835711649082024761327286100915556240333568,
    386946785590567263624455641943893474154449585482832412622914439463640471079199265877399808,
    640589512424311564135486477794516638070360868637802490303366794392626649628625538404588288,
    906128886429372266230222780760251952596384908052262795539699552355559915255098416232405248,
    1147866832525208499815581671038640327783617086338312055592229678636880634109144321486231808,
    1401528820583289035910252210330415281369271801401552514114883051192021758120411862379797248,
    1671050862999071941384431414195066237531574816898513036635272707542909077308770016150034688,
    1926636076837672975854656468243664579869697772642873387274469682308294750839647350051052288,
    2180267057009068881429193198446942121813303344754185341297658341861899609573663594879260928,
    2433905823148931065105406660871158858224772480649152725194491832582870010952125737168279808,
    2679579602250251139590999097879515475332706212884824680096458269547185593224924689449360128,
    2929294329123865530921910608603059178503366918472247580919651340771541364855328339593534208,
    3183877049270655599176847798387787772273780016601305514008774214586906422860130991052954368]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 38 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_20 (j : ℕ) (hj : j < 13) : GridPath 35 20 j := by
  let certs : List ℕ := [
    8934316528192927083304716370501010040248213304553248946241837406570774143627159492042300332800,
    26208380542896995060510110594379592047921480527544085919305788201405340616063298692792106883840,
    41785086459559747590401227407001926330377645617293387888776723722289056691470463286960599735040,
    59058399547017058374547139767071066856861428110865114948053922466150853924069441421176316107520,
    76271356558179359474708605451670054798204482341972020164205076678515802877067978054122987723520,
    92697742111283105276557308438393101819642759323618255599238013892504699656525332943910341057280,
    109511194346782724462355283658097884659533372491943621098380124464837755346089506970541942905600,
    125547493563409250995715549357135370634813617764144043306442783188713313654350552013710150081280,
    142108356271364544896707345553325999147638655909939045907886073234732671073983756263815871077120,
    158791168694037350650013561155503262633630106335299244446561538211400881570108864578554840226560,
    175809082447508631469727408823157965497620067640982431711961949641734524360707725617676641114880,
    191971177529486250303325269987034475891953478235657001740088373052542583492848397573388628663040,
    208658566301001684875450119297521301328060314339262266135680818627938465484082518050242089982720]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 40 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_21 (j : ℕ) (hj : j < 13) : GridPath 35 21 j := by
  let certs : List ℕ := [
    628072039153506084120728294992947304393820768975632116446741825971891116695497052164122343518771456,
    1674855936746989606584845809359523359421971427405759768485127762500892609690652432013415947663841536,
    2819578112994905795145723472349220967788274916512350192222494801220211782667688489839006756243773696,
    3892043853062804808562970422981262514164072712582846357265585605668609360186781264613067015490637056,
    4929899865531640449449725093675204175419842328538880465305085168911549820394115433116325644942973696,
    6032036976890789966115593195137753665503791300541684363183876531025686261033668412308559280655178496,
    7159904811423786804072317581264202758945187917215520424293577425949390549692243292678868563475568896,
    8223742128208108934953208237753920190556514251132898705444547855847506907255800832085627038771714816,
    9377325897807631188951919075399184347708993588214335252264883693892605429521311094737711582086958336,
    10419603613128804028094369684320095390704722051160864624681812432114774143777573084288922248593677056,
    11556033195937183443574126234517460862708179174505542579929752759851022679326573536029117345939725056,
    12606855185305875091377248343617257501986085105454270088255984084192084187422160809567578730274757376,
    13751492950615320320552986546616452634158578375494710102676613418730135135071422733421465712238791936]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 42 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_22 (j : ℕ) (hj : j < 13) : GridPath 35 22 j := by
  let certs : List ℕ := [
    39203799333164652052890610071593532907037988416991318978323930465612646897851933563828506938111729472256,
    110890933328266847186706007865394930347832382652631746359783520053010246400004074138059835768003995374336,
    184800339840737920584149840959861969966905053059910370185302026100585190008343634861493669134410206548736,
    252538341287978175217970708515517779117459835996810915011923401486301830507603079571309697216728127378176,
    323105654157817065605295765929188957737513787028473861315823974846009286727796214947027986357824515085056,
    394495356012555346967650539719424261579121216589691637023152570957860681320820167429747117488888383542016,
    467567036986795232559824143287477474614691529683118558879692069695443145625629981038886650248915571315456,
    539225706867803319045496378303208837060665252416146038823840445554252978592627280800310994300964048868096,
    613713576883874185255775986925103086273146345292060890329679572684313272628985006195159835773977276715776,
    685945404626420224902585279850087347586522946834783057962846289162302048661726841883483161363988238699776,
    756479874576415097680486693042034592623817778585693869219452428343330399871688633490734928670883916813056,
    826477301499093883078443068832871550908870539826288372056478498073816471049135355009989301266970934776576,
    901794229302350439659382247770710422560176054747320040405368808848872655443030345767810059817892912960256]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 44 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_23 (j : ℕ) (hj : j < 13) : GridPath 35 23 j := by
  let certs : List ℕ := [
    2403841887592759870940846584812048052083244877487980214958608969225869913506978978117884657266491070045891840,
    7248928827997002573531843560301688538727164389235745587007011094648457013861721905374980739332154672064113920,
    12147627407379866226875137109638110874654223147536234081943649439100196008638769774149488591783310422487215360,
    16734695471308691220265818096787919514726702834858493060680563817494633243591160600916033790363859140937657600,
    21467185421553539580143397819388202014233712362245838961081582999622380094668333794727903630136980048759368960,
    25852355878837516429675780221430186972137417828960748311100718643346579150437020239933687021445949012525722880,
    30715431046962174449960338407667386669247485352012650011567369115264899208910561459912591029217374305076522240,
    35504041994605132994062607119870574818883568899262948244397710540567608587835218798353784747480012306072874240,
    39944683943099153500910884169381469546935843136456203650824408642513352976327115951796141281744951943619554560,
    45027221048756382082820460124278910357554017649954086987393122505325191121915979140651307113120128548002213120,
    49632570469117235690547578928245463908628002483612814170990922584758203531352187176464142076142509784742636800,
    54255258591313133717077914003825350041052066509070669539782380131706922181831111595011761199731354553223097600,
    59099124875229018555017746884253258784348365413460688156647853584050930856303686989441551147402717370864774400]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 46 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_24 (j : ℕ) (hj : j < 13) : GridPath 35 24 j := by
  let certs : List ℕ := [
    175636179164559099596293556727662414269307281211290752992834631525374034054838774581163754022131059454240663678208,
    482266302366125724178002736739345628670446649644148805652081637473898346222398710016296148012962282764400078236928,
    788906188120602122410195932863028089415177008268390339362924477182716780749852715996926614822236928242679670254848,
    1078641280353263302610844845656385142523755028741448800326753870663100186462782379036456455485396573129150269893888,
    1409367542262881088980543766659363768422859753391986472855711654113145856825660551741698018083904982921092657196288,
    1708689221618267327087486791792477441130192287101800706009345932534344019294017388825364094315679578294956338588928,
    2004554285279538043490493538043992187573738653171729420737738081910293630081748366780157987445200380867582506970368,
    2332828521372407060084583010178153757482519516771970893180727172268395614653904505011228154631512704242743814270208,
    2635781103038967680421977031309915321042526986297368536566166631993581232332895978709224478547564557779558928100608,
    2940110001753277111688041008677967648682815636382815628268710339197214865813983602917288365035689266613661433736448,
    3235904390179598970949682058203108438905374201396354417626637545456372250606724828807571849437602553069704316071168,
    3541243127874276661674515972632238410965381732465135537352066556884105106952763676882217812124197498155237489913088,
    3855153805110652556343740187242491995759518550213373145405328376758212029305198661085403159739993918793872183012608]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 48 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_25 (j : ℕ) (hj : j < 13) : GridPath 35 25 j := by
  let certs : List ℕ := [
    10167433587216137285828792915434638823910191268168883392721045040206380962139910922018913213455097609387409516316337920,
    30422840002732879513387997855909924724680267234248868861162509322470336920634603169318092513651535574606631163053093120,
    50751503562827645082129046437411664072316157799131970263541176194497048887501421578588483854865348115874176287252286720,
    71325176658147721025910902297877168722142405210021724153699915380048296868423338696198749291157471765406636334622713600,
    91497176128681503611149183985507526589193548967321956623044165776732675724885901691838344384137954157259580271567187200,
    111271420702404317130910746440723956584264637297700999534741200962259831176286069023090573927919715650695825795987285760,
    132391518889713753338840638973959416213688940110703684173289238821766145191311549130790631375793710736890923904085272320,
    151461794080840083024056173332413441033139047818243472404662967695147491976430111489183911844578546522011654359062949120,
    172346069471075559337290262435802756125573117563462596089862913082353700867935495880776807726262541374929150271219052800,
    191967370239214593943349172880793201340602681885758324898070853288698453991708610435036137551250372858162335507576006400,
    212929215905693024076745902559203140365522785094570188119171678108799098045821425952123392473234407926371625455072185600,
    233260046329739338248745579358607652811950260108087281684094121189448821521723877995913569653771717214691516689106873600,
    252492828271600059488967161608542294101603607481958170009951042269392399372154314781584624129548395469662147481539454720]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 50 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_26 (j : ℕ) (hj : j < 13) : GridPath 35 26 j := by
  let certs : List ℕ := [
    682188134183696419855362835673520420523437373722552287824842711821835950688123006103804276786281760353806210782426084943616,
    2091834463954065972535144383436698466564052234271643176903173259869677140095853823661554552667414185229765478309606382776576,
    3388285139432934313104785164062664692758220004306953357095097459980561138046264245959238774472219068269405873201667015060736,
    4710033944144226902483771333988378810954433623875059272545089662782206549871950766679190139887677983326018893868406330240256,
    6021857943694961852843422345048030429529723268794715723358246337190518485355540626879464980307283880984382491800032118845696,
    7276851795932602992354315968068207233667974947405115571640780122559867266067858332135106681875853757858670909877418690621696,
    8687062836764736943842549459642872360580268564798908416449346952016783978316395558054524732266369008472157024570872141719296,
    9962815234256015462784244772255152385118413519682425878237247276470748155780074401426193417926131043029747848101431719111936,
    11243369641004230364636867756977554848608107341678175756057700687730184590603996041420809292533177362116175430149695745961216,
    12580975551608059805228218169575128302029649065625162001308928113413941809852162112227399038151313793702601695685223859627776,
    13897800919549742434494817047650777881043821681311691965436813781271463013246035131330471164512877338153032253218291658404096,
    15287353095455838666542961917423677541687654457591971858955296806014683302625245491585769587095668264376008284099952526766336,
    16655683277234314093369248249899360344774976995658396412569474766153568913433556859634265633775317795959387468351713894213376]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 52 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_27 (j : ℕ) (hj : j < 13) : GridPath 35 27 j := by
  let certs : List ℕ := [
    47727662654056171643261533706610437907366991448042545319585521661842984011042837825276167046246199481821059413429340709896335616,
    134039096579465486465665228590534302718691353266411733278166799556201883989759369669336095622473987841505729703149331730983301376,
    225111429201819850368210796501257265369533007362081984702406436927303004651368966794948998497468196553150590655012664197772226816,
    308696616241315858191572679506431411379605955282241284649517737904432675146015528661113523601229928154380471654609000400624822016,
    392628362174900548743087800112511546895887083826676954416275401750090910896609772322748304969448059576793169537716221193543493376,
    476895789861429640224372430966475149604387022553587330021975422823453092748609977959482028876923612458246965109362133556031140096,
    570324069732724108802368973708005014889076915614426010673638870724746063896463200054731356132581011689384361121897703838231572736,
    653914617563874903943957493258372385525732832519730654255133179776465625585666907316916271556262331449682223100717879221862543616,
    739200190709207483577363399755432572122118234761834787333873489425198395365190827999732207006814627285039683297371946501985546496,
    825512832561824178672953837604327713407568350604207391336034177390900429681529951600355615245798039082367621802209740075255211776,
    911829657737417299831873904673515443225170222521304483742641624255008242511077925935336126663231068511419391798207257678199662336,
    1000154549097936152956804036438432237131645021263116489558133390230670897439084531695310339637084591902279168274349721703244902656,
    1084448439901066461219002087708265525396153830156664980497324767695395922280311881469517526045442963012526253725825962479239311616]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 54 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_28 (j : ℕ) (hj : j < 13) : GridPath 35 28 j := by
  let certs : List ℕ := [
    3195464600411732635824151577908453139826716423496633122937814404411921385343224198430092794669355086922268529941318179867053586919680,
    8761856263923519963041168894335924207146111289379421242884071284907723715736914914744883138393373426736209795337293773310129162824960,
    14551014244689404385642097935440975612621211734189208230545450414540544513181857708824483864884969982290807219562973071157384727504640,
    20207610728714105976756917091601080273360617623989310799958100569583341835143305073300226865503344461668398541586576382757319247013120,
    26151867965313643791919045703600889430146119485613293235569326701958885795629125944155645906149924614155071570363204279308296816569600,
    31544103652531130559329198961869874640673282482840995268109646526363187832779062247722872129211347101596130834213642307662504195534080,
    37066831163795959731585401423020350142330394138921043859837294294678593488240144903277069811211734563119016595527956136033357532768000,
    42833206698004122535805537743813618480328791457749012040326308604438457487886637909512833105371130856862773367740963520633058370266880,
    48291114224912462761476754343770966816744748006069697638813441368087420240526119762206124521907075372057702429732394097967330947769600,
    54101334953267928127342939987208980569967197751548541692272714463899114057514245165393071383780419136303818343189423707713327086972160,
    59934513494451610306706974900419239335879733710449336466160763177314510376017661548299641922961091025832792028421301445944881738950400,
    65790131591031416093760653304638472707719290139247814970508428318758262850116018226798277506115300341965190580695654770658501471776000,
    71204194266224366278391273910733133147737512948370106724068015216891126782922685394247343586253350982780438943979746846276430385002240]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 56 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_29 (j : ℕ) (hj : j < 13) : GridPath 35 29 j := by
  let certs : List ℕ := [
    187646767459505461292624324631607285598520638688799096929626390034979391692698215087443742680164209797726343239533919952864604881013581568,
    575744351862387445595685734507288307616171956351298257578291841867775852573186176529962821216310940034561304689073933728048078553062976768,
    946352583254166620100310778394108613666111137274799112275697085328391074795445570678138446145447813727895701047078185360687295432717643008,
    1325756695854367053612994862279576816524535842821620842553033766475379117782549260806570935089987238902501391052719375599975422293008592128,
    1708130805507127858615167347592914057113451353545556976358801626328664528002220770109497522838554638490155469534209651058499878072907085568,
    2052606909832578353724683240243121674957110870725372428839867231467551278874056889377877471345436429961909394763899185264102416481540777728,
    2458228456923747244309577743600339543162190859443965998579989929947547240365875761411780692909682897769697154923281698980402857511316240128,
    2826105384079888681580864400352542282712128299887105838459337582102710939016818345586699954623851152877194296886270324698123417110424333568,
    3190893071112132304155243262349690092103908522506521910439890646115644098337890150660243571405166575749606413390272662058349402250332613888,
    3576163020505237748671715853636871112685668976048918586057714807474083247270111534606372733630841106644467509103561647983593036647562880768,
    3920622247763192428422420963619394827665847403725049220457403261862365604653881319951765492975453557498714345058725480280103044623115758848,
    4281094638943039588358801487259637271399380924595905950831998617175321520183296377713113020568036771666490447239817646192261999841526687488,
    4682303847942083309474249230674408137978897859067302034287473392451208225669053468022445524144439341661735936350197503081764122603880331008]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 58 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_30 (j : ℕ) (hj : j < 13) : GridPath 35 30 j := by
  let certs : List ℕ := [
    14769380432923454696992481157766198568647897143230071815961688140797308603345654650506340120998361254652524282722355918264284677359478264968960,
    38589789739826301049483636506926385149313660329622926802398147100362514456967260473199821594462265197727363902961121221006509142473244738205440,
    62023882742813855817307660574211532235313652326783014108389287778244927901848782179426862833982394695800240143924791545323274037615510631888640,
    86600886188871263356508099170512942005667546151666363011455288978151850463320573980574073068583931117699722796246769978969841377028533576677120,
    109944912267411830539073409956385721510536007131875370698960571180506099889236547534964114267260998529994788446915892573297329524928542010914560,
    136906943826365380820427254955572903461726349394328193858943927386281735656369288325842422287629472349424135387700118720307843986999527447607040,
    159679004607547546556725956399378750995384246529730622901107442884537352851375234363027899639509260549826455650647987525950131394746587063924480,
    185393990234316614800990414654701430114471265579437546509614017372890430722092614235863394520671266140551326912815224500557043681870701962868480,
    209975420065277255409814548099756341206815507727221856732027951918427861743906293157462409645510899672490373878423229077302462123013235438401280,
    232360088912310102813542826103495875465401457246513085655520902447438437557334846560557177048849134107860805947522432379114920532196527922886400,
    257711515685870157878411658484051281405169209492054330019485111706602077070396135230921540718804266441949455148444527899238120722453003365922560,
    283144009610495823056486010853390607993188224798686419436244668369644011388716470795738878693556633794624667415413947060112269707128915907720960,
    306673780966138577878718451881843962714805430248270186885196119864045642129082032730840644886546659785702743821736662018885106701981656770819840]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 60 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_31 (j : ℕ) (hj : j < 13) : GridPath 35 31 j := by
  let certs : List ℕ := [
    912294533015193325242818466802954012539967011763746508831164035994448491360676492958629235987299841498344301170980223932708953494069081799314122496,
    2584917745337146313374673817299498042704741911324572422538926543602579390976640868848325767022840732777638257014494791445193650728479868017893191936,
    4095748014076102603235482100730433486253334289979282984192219409984608771924998280865580884416830574562195546911860550086847155366837461791617328896,
    5613648319436415057827953188376268495334797773831603636882464669208279497995591793755847244704093839496575751504199312900599871175336897797312489216,
    7305345662168003730065676922738830016007833456924667599219054873025187310112544294852501851085090946667561417043410587463160488763021371821506701056,
    8797392661035470936029831948190461724192133840056733166335582319758541259529460389417971899642704853728514773947383929215496250921190983368042885376,
    10408435261651347071896312545895920110603906998348544989401753706354087788686245184557852594254573023301938643866685444627918487794434280292251870976,
    12081618652856355464924011586823917606670020191597244029826959455179695885799435460345708659740677517358144995640655104120219589223923905733915195136,
    13760900257208473207157964943265058287280664207539947516294104186571533310519010921834964912218033456549655940765420894586659171840272705431907346176,
    15203295754634894681608915094402340048886603205513399786659539632356040437466466655178145463502455407224489696525637098946805601404872027556485673216,
    16820142295643084028053301536450046041095537124553756994658458458160339813076282891561015686660289197556573807784974452775861889303800229713018365696,
    18480836884805479508685336285085371487095816847002812693088155095629634678077464363424780747989679629711751636573696308357871338390581372270552819456,
    19985863126455049712922389323230893406571111106991190253352291807197953937418504584571215390724858124581982023920484507899335493371279734482824212736]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 62 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_32 (j : ℕ) (hj : j < 13) : GridPath 35 32 j := by
  let certs : List ℕ := [
    65107394180915747575902775686131737551100453470325321895490786225417767172293829782676505368342414009691952560177913757997367887789449477548882941191936,
    165759547671443223082508367823144040851741597823257144692221752957581135642891476233201937997737091791996070154085058421395799175700142336877068673492736,
    264760433903891973828180150338126282409935367469916191089168229283202776342784184763799575619918913806745252245109701311299258687132715453620303573952256,
    375262764759224258038087858121038809721893123734245558890487053286532736227850838736686090444906177780937102890979349162559116781916629604054209142597376,
    475075724268308734893536897641045699431119779558004280357944191865624050899136553593300184830118434248358661320873635042098986224690097065782358067259136,
    579013923572665199826625315706620108531985083604228932554286564654295857451739549900156800014480261517295911946070498839906469988628354591127978418647296,
    693555267426527804432204089366721653791988496678755641980454628896545730479285947086449128372937264294123337444686844217677467382442074787268169935890176,
    789321203167046376764347900671725814154129193751348708699317018818245064932251038046620361746648725612014283423283245645891881758618531434783570745894656,
    903095483135736929777666956761475092424738276619306339010171424082907439248703390709129897003216930400374812653471678639922542543963827963905533214208256,
    1006159256598587747918198192047280681099873741551796006582531606094802516297811586950328630179619278011804714665205744284556279464632351760444654453532416,
    1102363092711507740905594862884626121554546171816250545562038657644742765925760412035699766959230527762216145907037020321913762486322570160728898920263936,
    1205041829513524812136964649872808210069316009135644720869582074257141107243793078253685609205549054801840450662362325753985710726076928509796653828155136,
    1311856951381711768360173737909289579475312876947160982040499551876526048296330375655693791819844551647118866272418500805317208817421223991008168432906496]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 64 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_33 (j : ℕ) (hj : j < 13) : GridPath 35 33 j := by
  let certs : List ℕ := [
    3863072724426725094845019618756430902032211329859854661462961156709520458549729817098601718122996601498466481010382884930793631494725420813604475226198913280,
    10621665641801460694247942868225417136793521407981683419162180191127661000749616378130435604491760656451188267961046464970443682118657209252010131780558926080,
    17217366833167258561871184882202007131505213807491750462950205288174105918888238602925850436297874533707477537165532463372796380955429686525724872256419016960,
    24456103945630899726525417482503068440683165807196872159650205063434923448232450697184217516749389379173933703005155809651220962743287790817118688975447404800,
    31214477540946344760046699935419553389831581818308342888968553904060011667397197467568035361522708928473462070109502779161716291622388465590322234725607420160,
    37863914378379157646268195402190884281237908371169604502697820941995949454258482626793228993761952770277781227885940818985592602121728141621005683717112869120,
    45052070611754094688553175056910843673298928477755296611509754277212424870851564315053088250320601480908619456079357267232357590375020275276072549443248861440,
    51646928978449399634883862917619538935570406392890711687128440305418436873730111920110792488967370696074995999071731034352860046502080139138744401830455292160,
    58646331278304435370064725558408973075091883321693028658718407987472684415510969092509181293755888851515682541183411706791476936328808312853493659601208357120,
    65299017342606674141806906673394201346765151022146030590624532178617144044040113733451392104540849437141172169972442218382419255653566909947358022550802673920,
    72241648465132251083052549131365918478591323718530985419357320391214310385175679532613720507657193772420688603115666586639775283662782213406339907508178530560,
    79535379358031061574204876350682114987424388106736716690925907989893885312230047466050347054688382032892551125640780761244470556566778665513122717013577314560,
    85920331093484498834930506330461825829876816051143408420719718485061290109522609215685995199328049488577317252803479578406989877999408922341374670987687112960]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 66 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_34 (j : ℕ) (hj : j < 13) : GridPath 35 34 j := by
  let certs : List ℕ := [
    253122762843906325036491555518455268580648614687625421724261765421140411850088819568231684742697190703357031782780372658201982106159202407417508092166496383675648,
    704729885965205776924417455705573417819666030573583073899525070900102326323817591388818793598543211086568407543769152486131405464489235517751065486179797658775808,
    1181064467356642978549457443163594418836239092973150197975235436013214017550518170445678882015405754902126847118374694998726948824738445317198892279425824594867968,
    1579896312996289010345886926408728353200624707051396745717159932382373855402307785697786261245984312807531012518877500646114426256223204824905386205278550268588288,
    2056354402834001263641258545324326653379130541057664825710318703194386052634140718660637457730952549498501120355966956996365884213315791175107261993108923229417728,
    2529112101505569352576795346073836591472419281609670136146824406778751024161321218554297489596760023082796546536433330921134263876618976488101860595936603999972608,
    2978982540159524469291969063052963366374889306729718409432885571412944340958847432654625589348311161946403010870114202886452122249924687464759724207019838848251648,
    3404181133184647744678468120892457969610886336919174711453009614441471414947031904261311030223747592009278834193026004768350381841696960175068106428414718727171328,
    3825871978524529113154901818478822606553236520740008148353978171546330135908015265442803526437109194871116490692882337129224417031437032910738274672382166825577728,
    4281083658190890098914750099409088412849205632500704690263632410080030142537934784278986837900566560479086232376885591177890877524946013304912693782339638045453568,
    4760857475349387687850908035751976924856504801885623217420940384129594470082066220952961139332189486495807715406744322291151421437800820001498069875214503726820608,
    5186070174009193925656943028942601904206604518964414800868899834700406192383189224067090989918738399040472997999061583742924611552400146043642158555913818631583488,
    5630813033889450485557115980348969336455048845073571221084300047523587158012280558404620550203603148348902917784789583282359823300668401843362095439168956219666688]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 68 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_35 (j : ℕ) (hj : j < 13) : GridPath 35 35 j := by
  let certs : List ℕ := [
    18668469717070158873347867331325197119910924384220037265330580154183615658351010150297551653361634566409767331975704872201742477433007879438238494020945622894507869440,
    44586717140328185866849922907999157744155698808664232753127538678825182520054878575653490355241162909937349573740999748100936246567830992111358910433519492447795293440,
    74518922112824155576636127877055898152190264135762965773224042160710325414724461716088738038600982168236352417291663729443581433754052653756108745261176360399801304320,
    104691753827847050730625707596728897154466412118258015049951528011703754152412380652606451100151601563685292569668636443393197319566518595638101871725947853820831345920,
    136479305557176085751931181957540905536058436129417128470492116618585217119342371420920621431456309770681032580774831239207704259310135871305490771857573138384605687040,
    162636912986654105485264921691221115723865451066859763244507511881718941002639193763487323783091972955614358137362278754979269766877609527783155531536517747506377534720,
    195230599628813754392483183095987710059531787226076132022591446857604511342335111135859405114689673702142046516708561496860555795283783709305596046968779856009602417920,
    221823245199201705744726165872733554506798560094955586224893383369728875427037835181226778068405346019597560430707159833822348396661364712501871028808241779122606327040,
    252468021696105717093917370410263100238262723581105291205111575068825373314257642879120846702602739786530325316693043956467420234826974344580626064050269950009908276480,
    280561949211844534238504217901046704425432361724532049821904007856838825317250833081774546962206102084972568908213654932196129355495990873072983876730678427641166316800,
    312923977125600152708638788331420431500554352354706044504081810237647026893658144739329145620908972637335074084315957715194096588962758331485981805352097919596896339200,
    340910818390707965950934949621945010050548651053387268202902347897795690802214369004936637784170041432510102988524590893480348183561498417840459645807817189745168231680,
    369025439282940024565587859186417934013989113067702279647085246566715073123211527503997598483774185291619585877807857968042153039440375008286001871934724635965430580480]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 70 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_36 (j : ℕ) (hj : j < 13) : GridPath 35 36 j := by
  let certs : List ℕ := [
    997376342394150071266833298972359202282227879706385914774688746488523219067142602354670244088551769634479303660615289864660048658429693439771814857053263044053152085583616,
    3162713771405397084535184460424359723355771464419383204508982217077459495678796573461372303569378182930797900712612357413157843286574934410384081806607709760465416926802176,
    4884023466850899973628918414656579338579943377734764293718951509394098906906998642869235551200876466029682059821635218684559314696869044690377315454528708280493949818775296,
    6770652948735081144045979936716604631449575918259241821729284572274166641395347996651757292050110042615765422382618857859062191364142347547557119270535239036711953855032576,
    8944838475660051611787161489198774556354939227404855176808864587572621596802367589945110602966645606986416281795210766302126450947358578941389391741113761661888578447746816,
    10687909512002437616652490540425863501620963975501927333197635963823811734732537128054049535125715474613363402609615920443746352740058738825724218839283566437397501260083456,
    12681118978454576600588262119956041427857083600869410474304449284716966057472334101718576735087786210027766814353224540486603957496252163601548045172808125723390161134699776,
    14734304147550883373575596203111087153752738303299766023527863895522435528394186329468386996827793350795662443437850436944480682352246613386592219922186566003378928515297536,
    16455377280587643121112756301789265021284187844673747860356509687949470017543296515379349907014293769197516948376828631050421359309367392713362435720072018528927826580088576,
    18546210059509336928718923231491388565946206226384106403035452398428813300104887917893759025447175428587925433276624269318744946572681331366925203011201491303874147023070976,
    20508762079584376438099983642072074470306523493851433311761371819536954785680323276446280406815133417518200414498112522023762219593055367103817880474602703281494974672553216,
    22387602915985293988835276832178905963895174966270764005166342076569006478111512381525162444598659775865300889799375809725480625924922099457960390357740845247808618612802816,
    24320284454646604513704675081810620422645121232999465999017761649262529199232195702549561751673708663822628289737985497696406065388075819101411479306531378148850540006093056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 72 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g35_37 (j : ℕ) (hj : j < 13) : GridPath 35 37 j := by
  let certs : List ℕ := [
    64842154444908288497692321544176189692492472069224364290875651532453808524526118674189693891912521467024543454140525489817848800520727921525298116315583338059213241933188052736,
    198369692564088031374700504938071459475736589745269508049442155482223458032590035276325003734488494314543197351291831516390985510183499438937729059593030936668033459197261793536,
    331947469812820577468187409089212658138862618393603227278911333355502956442699167327413886722405383107637519272645016761114982664796472369592097788013961913885627364873521866496,
    458619167586172762588685055471704536780285115588048898540619213422832886362178943611210615029240786724973855885762525733051018128267199551059868681240536522423138265880247808256,
    586203138507540611974793058787921471194719779221088625177350853828508638477857123120269891587423160154617945762951930587325262084327173431558110086443058422094523653812793001216,
    713307738926987344957972745833515733194781529486606988256189816764349096793729686229059334093480706627702325426768567785831669575417662015120109118351932477687085006063449679616,
    824654854656819991990184475199965962299730558155536774626988340469545376037406788144829283487390472092566520198331601144359101876594525518317261888371470693256672763304927047936,
    954201701148229236323747956716560055533960154974023863390122030748052077213936420609810667187116587157139619560160449302839771207115140195685790349444458158800331182007616286976,
    1078361751442173496806071815806289758871473435348960437291599459653714901436298133329798743277231445722844820744652293756717519293937664732781615345360023999734402091920208176896,
    1204506030534491841519780817574850443262326499801293065134161830210938510576937781027811788295557796992749290326918525077119210453383428314683254414176617989905700831667614656256,
    1347457001810615562161300548041137532481389287653502975417866494447860752431256951989022484922980497468695503956541685221094305849701397764764535110170979955438897211667743516416,
    1456781061419434694110472607584884158445898070259985170356918234613168185338975087675567491446083138133210852357247156428391437900847520496805675434133300953918809743586339858176,
    1599734010484519135918693006475994307640841381147894004839380109102091959395564797491702977190979957892625999909841921360210812022926949722490335316486643182792470086667150443776]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 35) 74 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 35) (t ⟨j,hj⟩)

theorem allG35 (h j : ℕ) (lo : 15 ≤ h) (hi : h ≤ 37) (hj : j < 13) : GridPath 35 h j := by
  interval_cases h
  · exact g35_15 j hj
  · exact g35_16 j hj
  · exact g35_17 j hj
  · exact g35_18 j hj
  · exact g35_19 j hj
  · exact g35_20 j hj
  · exact g35_21 j hj
  · exact g35_22 j hj
  · exact g35_23 j hj
  · exact g35_24 j hj
  · exact g35_25 j hj
  · exact g35_26 j hj
  · exact g35_27 j hj
  · exact g35_28 j hj
  · exact g35_29 j hj
  · exact g35_30 j hj
  · exact g35_31 j hj
  · exact g35_32 j hj
  · exact g35_33 j hj
  · exact g35_34 j hj
  · exact g35_35 j hj
  · exact g35_36 j hj
  · exact g35_37 j hj
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_15 (j : ℕ) (hj : j < 13) : GridPath 37 15 j := by
  let certs : List ℕ := [
    7010959340896660785600930639607553104969567886922834784241012142900480,
    21299940885921132624608363408039759549880424865296585128267196162248960,
    35211902742726646056275916443181197387358045036788196203210406330374400,
    48959370126295269796361268355425253962276765977310520419430935581955840,
    62331718418037288445977990390875280150970411134987174295881317985419520,
    76461262903100229569013813647395348172261594995551198254135122277963520,
    89993890743357404604175199551911178469624133491676930289237072400881920,
    103580440096893668267109621261304772540115427904093010389933970928961280,
    117818024287824713139393848398859562314348151023930672604080555801975040,
    131565496620712345223338674992516285105232597893710280500238920663568640,
    145530745684004054317004085626671694637812385689968626509483574929660160,
    158795668849860837073498886301654142704913986982350221469473360716765440,
    173030941158323372820447767805888774080745225155638548037440339417104640]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 30 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_16 (j : ℕ) (hj : j < 13) : GridPath 37 16 j := by
  let certs : List ℕ := [
    459525605616133247502600545585017475743763133107796632937412822910627351296,
    1364151302782643527116629225612695929966121135422343716410339296138859650816,
    2297004766761546182011572606067040085889844721288501363470226630558047017216,
    3183865960886454506936978528957210284087033006758708898534090774048961994496,
    4109831263589440679694216363437101740477753942551499566325409174510817118976,
    5000295062528898945748847848071028758168938219390460768613155024546382487296,
    5922547604395350485768296963499067453813174841860881026181594457461657180416,
    6823570699495297031793617855120687197715200706890374899319188311627557112576,
    7699927222120220047552147359793026957096495609849576541401871566114941176576,
    8636438283288474951513783131252916932650631229529234173675032176994821086976,
    9502262635040742478323776281714071256580899742899258275686195721242483105536,
    10438719238804184869344722163792256835703302552808913661219671349106386542336,
    11346754722188689664986018711419900797872622329384705162149302165793412877056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 32 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_17 (j : ℕ) (hj : j < 13) : GridPath 37 17 j := by
  let certs : List ℕ := [
    31504985775499152044990353484296312197236841909809667760299025835105345212260096,
    89162205718310072855949158928653110897676070082276000921357591228122609409072896,
    151928723411008619426315883449555252627346710554548383734662666019620953527163136,
    210756532374002301307518968215337936524469533440253889346706728668524250411179776,
    267712670893036455387459886382641342287328472669804738356586862385289564037847296,
    327693004975886915414190665969972322820396248265170718792109664524345442529188096,
    385828796675475755701995341088853455131975306889100708356377000627058012815367936,
    448349234646073271995650010496765163056496199523922256065877038548750607446843136,
    504860329125130243539166943351212802072539308920895523456927685051525887197847296,
    565068568742981533919521768177545165868928752700253831015840733813026135704606976,
    622740273352379078722953921861462992952656108093548984836836667994857823722544896,
    684114614350708482164978457274929747901311095052404200983916486041926380991291136,
    742233214531679079628591631862431331240719339747788731931795527319677251028262656]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 34 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_18 (j : ℕ) (hj : j < 13) : GridPath 37 18 j := by
  let certs : List ℕ := [
    2110539868989920111839690284388079865237574192281798061557837409325243535075651098880,
    5980459701570772796646257675821074697768779537333818480406342051533855630096684816640,
    9729502090674374406771314096963257760992853339638422442916116020279328817609340360960,
    13721018441024084547098926598044606677835527180654308065344343245136437561262450940160,
    17499822641936480527179654599456286287821815719208708804511438538001257391896609429760,
    21476223724509443978359550187849346839211125264818558214353811435563825279379663755520,
    25286028253052887508185101942667152107222773091715150340877760579924303830064964573440,
    29383845439432358662647292183613833199225044639377103542337580815301257724764454918400,
    33131939269691865954308873244640464686203591376947022892305345466185051031587807566080,
    37002456124429581877547852970937225720424117853196441861571943870748106272925206452480,
    40918382932205535113747515580520829104801714197391171908849302262854542119110541318400,
    44696829334604391088640485926612575116189603099756402465332820065110767375054005868800,
    48642641403885155060270914309329495282598951770971313353504671790801290468562436760320]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 36 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_19 (j : ℕ) (hj : j < 13) : GridPath 37 19 j := by
  let certs : List ℕ := [
    132340463688602748223364778048985280661178024858610141581123427902091658535916349766375168,
    395898603905909251590274445997333955599092899000488810580904783987213590100959866888525568,
    652517378063205560875326618945196720707114221841978841625289004429883567572978687993977088,
    899162628204997237334933424421786543421867949696385950425401844550747122536408149080021248,
    1152816677750350163756145011559910518454988181357769106254143337623588538850456502902987008,
    1413445241800580288173934996433640205958411830877509081925930002222647138065948588195190528,
    1657083042896852034901347106498466502046722530429819649347711828444793255894289819890358528,
    1910756792018362020064273382429496684483958999678328997450585516211363841621476454314809088,
    2179342573914861964540117669610400381976614377281141897878141334278586685461731124074780928,
    2421966286973574003064266100425570067602752318542839809400253279035158343626352347925714688,
    2675659356069311228222719439451948770742114606815682607307528282729855290759920748007135488,
    2943230974159006755610621467955397106849743433838475099130112135782554033578857110230014208,
    3200774338595309153011581372535911366382011863541915407583169809746310521965667537080162048]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 38 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_20 (j : ℕ) (hj : j < 13) : GridPath 37 20 j := by
  let certs : List ℕ := [
    9521492152271563475428396395154642317921426133082377187670836047508262357163683902443590785280,
    26141678617736227473533538035014135483045169391404460042926117191884080514686700821656353511680,
    41785607588185825997960383617121259616450475312540677976021001939502474866587013247785310624000,
    59320398352623507511999795345458670242325197274361248560555613266592489615140730132573945862400,
    76007797129264229397677128755713824593245801203644802549684379039923287033890610255559727520000,
    92237386931138768944226066696382066892095712272612189756156868545761517536976295897896418679040,
    109581223430051212856323562617637852275609755188654760077528550884522113958402643746027694332160,
    125224371688314421656614259194475261075334549474014656432862393962090245018507297083724171188480,
    142104018691886988673152260762468014221211145976023191964585284965311273817276362439535559973120,
    159443263949199302157976300191251852997596856809169799052724049579013755523678753259157730760960,
    175677690705261043900800548457210825474558799208399530082184916686600109687061223671846214048000,
    193145516907875639537332063126423813780381235094061907497793972682566756031347031130581519571200,
    209506232873740746998373184804904167734128231793741538328802403661066657772992847237415714694400]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 40 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_21 (j : ℕ) (hj : j < 13) : GridPath 37 21 j := by
  let certs : List ℕ := [
    581047013998052346468494554099723132653264935190678905936836705887049528057059026502610014402644736,
    1726136899416491246441309788008249070312532635812692130727936114055142155907764570261104950067858176,
    2802690398784154589993064222283652204946792200929338780117179129809563096406637353817501181253130496,
    3836509362678808352289808209242843459293343328750980561972359344244682053402719841744083222160087296,
    4981431007021298536708566719094671420865368453661475470460511678637847621836021106777653655737866496,
    6083583960171488058040248001593418283661473026763213633971638641890168641790021514224224226476431616,
    7155882235748545068363121394864651194840934273778622014730305092645563726962445253169155706222418176,
    8223725827601535291699750105331650029787942208033929150597560448755945755767708603962130825023982336,
    9359903735388838749824864582649374792314705276463824908182067192627162208125330683066819446990968576,
    10462339910357419127607068565528008128869972006577272242523795028534636468218262690048064716409016576,
    11513212156478196146162393228003562124051484112698072350834004735765900021985139453034995369859225856,
    12641030651953823809548707604102755191340764938592143503491067311680155796370769033436040365352294656,
    13755932776448577532918540938854883502424181563088692878522855933152762579909569453226126459562104576]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 42 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_22 (j : ℕ) (hj : j < 13) : GridPath 37 22 j := by
  let certs : List ℕ := [
    40879178037095558334015730368052977968063880991423065062156690875976616775244921411358545130711638223616,
    111445418724295543444011963243460301734112001508890434241671203175969847364357899503564480998816240374016,
    181709733023387676684797361385915912205226991628802506883238207790141994201582728579155659288078566953216,
    255904545800777475978462414894841321683897945492849016592779778304168532731721865167046491997482884403456,
    327306234865148455905130839018911723058583086776265198728324566281018323261976392500823535517069052743936,
    397555315753689603968327621670317128764845333439723569560144066120970045741845087609100023563570686077696,
    466443866400957640698714205148677705475142706036230432517640231368459435739103390734354456734857671086336,
    541462140779627484938443528786442388123357213884190045301772328533259188333121265634376505983888010383616,
    610346389815932757576274844392432353294881162828404138798880122027746870629727985462368737728171743521536,
    681446217119811145456787050752009589060670936065320241408645956726573695710247668545276060447521265684736,
    753115895711067257110473898033399080449631342153955213303001078178868582357836390903500586302097379699456,
    827589574011749385979150969945168496695737327866081757212182496401209243553392185542136323829929612677376,
    898989114656191969468686860112188543682469004890202093710576125557714653508336775424396701545243125885696]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 44 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_23 (j : ℕ) (hj : j < 13) : GridPath 37 23 j := by
  let certs : List ℕ := [
    2550912480866419002992187691893673957199797974768090569556591155902850626933984986665990939451768494468770560,
    7304115017414422013989723359369818195188070370662858832127859535629466156756651571975086749024727158064556800,
    11761890453207430998042657919958773205903254901481659436359988932396988072027062756789457935858306408015604480,
    16697209707816547287779863418988486226220733826065728583100610524474841931117620152184402780157625385547344640,
    21486325438033116672496495603841449937446280223818765282063810825239150565489731036680712834703885760017345280,
    26128074053723012231570564092927475437164658951684200953108793397903703138303096286287361925246073642538904320,
    30642613587929669680214624350601840513292686971622167870129081032413648295678805722476119370058873636834650880,
    35301857161488065545787208144702115074306421857726917547555027011425512613268456608866392427469509990835956480,
    39999657065938363703556841343137687736209697606206618180118058235797292229076908341856116080869085277339134720,
    44934547705827442487853646244390362611598630086349493782357193229088853286389561333046533232073153304104938240,
    49449018921129768723407059125088197897522219305610690929566211497845048189506021583711688783846045949661162240,
    54145674041512526941325247599536753099853901656985076659531565791324918024422233701154838423677595684485344000,
    58823837578786928755986202408308217055911743171910288692929804887398944401808458305376769776977440460468529920]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 46 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_24 (j : ℕ) (hj : j < 13) : GridPath 37 24 j := by
  let certs : List ℕ := [
    168360064337702816321802101489157254889785364822704387258082483205719748419387827474578729078052202319324082089728,
    482186360967041295990086083404458545379987877365408916755748347236302547792628478036375424769784202129760786197248,
    770850573252850618658643401758977847030353477075286078988536803466503195901947512417132182715472958574786094705408,
    1095532035736801595600768924993859551109692453416203464976232255317261951963334442611701619313588305495346134134528,
    1394933564247392719626765629481680265310052145419417313164911217601132897702789011743713814737914352545375426719488,
    1712386009686667193576802494097781463845442408225450912357256472638017552405075968596030899549872127104536347290368,
    2021402381801892163404420645289260382312179863298168689819691348402977080779456508896867285367057513973254917335808,
    2318380672425954405730829685058678682300687337520801685250363668559923179800301159865529528710322192703484582308608,
    2628571077595967403534867684021239760307652380705143892372256017725521204833513497315870871070240361761127944433408,
    2941237377160329423292481424015093163066990471454430830290728402527511966067702130858562060927624533360666838052608,
    3251517300019017620826591613938705933631907309283839457662719475701380332286025436646668498886570739128381467275008,
    3558077388941543429792435328618370247435494531745360328200314447225659374972178386318881403148652704963135898660608,
    3869592736792013094592994743911700792999812018393632604959353468916555885241871616616736637697505945978998562238208]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 48 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_25 (j : ℕ) (hj : j < 13) : GridPath 37 25 j := by
  let certs : List ℕ := [
    10249621281452874014711884931293122622101866801499462936133037184522385326016667136970703777450642542564592324927038720,
    30423133349957137262586132527779840381744992273441844805543433532997735559714776806349913685471856861307240475047627520,
    51623257261750954789324034341042621113565987259889128235437463503394488397535788374855754842050102092541387775884921600,
    71241141990483490198916187795118162702297724418777691206804908011498557446987502905220108260515824361929805362650417920,
    90861492946939516971007353229251624842804349369303749974688051178981969126629809780326358494803943050928985883632741120,
    111431812435961610231398546223550687826625494329917744634827372499263693729073506472534325860351521700641008732945002240,
    131841747420238978431170658642302129432267759837556801707039050730972252581140035034139535931220291519064557480680367360,
    151622471932587176263387155383986137782446795038718316858850003831856242898058973940077073915959058812985801832559020800,
    171719655864471652848610343906715476014069390334782277296875234904282389887425712679444106041224816228907172825907464960,
    191812208052671578993662312623720785963510551301899744497898377522828954435532527310259792070945918362604752330709543680,
    213088359529797114344596259406674202553775735525116499395910257394647434454955801431421944017786456313976053781748386560,
    233497675217305187754694281813770735937050057806168430616971019208357723104243901409057916920507357881924563801085584640,
    253828504377818322315409526803950657250439616941358597806111407916687772018393846041041502326278346328263607272855571200]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 50 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_26 (j : ℕ) (hj : j < 13) : GridPath 37 26 j := by
  let certs : List ℕ := [
    738878162769494091559996865118266418837087252880682723801880678272304361164032456589399278229295131600807371425445824701696,
    2096878001069906525445313353543690786372611424216618230295313327625421420024225091312241349111102483950633434239688562977536,
    3310475398818052074972082819595210040132532616375529889144360657631841033257337205286830653804755778027889771635649156490496,
    4669162559850191786302232238369366552197694488140359378306376961763756899536619592529217194634911265988011938242078450921216,
    5954699348774162433965230489334482142372739731137071507747808691839067296888216160349339472246366937856288213221993530534656,
    7364748924201145863718783291130405619560698383818364584895835611291850779407795058523392545195655115455778293842399999306496,
    8681614956260101583887636758574275416345103641650711350756678154986576475487878151343582805310472644533055550861305948679936,
    10035117920240144097678402998050012646880965571697184085123395661968135316572379645578291727403237423044318870427965370411776,
    11274395803925744785560581834731474825533580593330682017628923439425565241217706601341058733258709761801605823916261111769856,
    12684486276766585010424847056171436907782968462474909614791544645763508775113654013253844971748361821461826911404509364495616,
    13923502303356159299065037321314409106116450807077708904158284706592542950122963861420809695445415398575544583539312218875136,
    15209967003056754684037417311777228390073908135766177711077005947433795982571136684509275705992072779056489745868498381319936,
    16599156994771969245846490432922385202945057396072384825691069342373515567154693920418713719636965139324551422410090158763776]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 52 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_27 (j : ℕ) (hj : j < 13) : GridPath 37 27 j := by
  let certs : List ℕ := [
    46064420336699527336016273825058464895840046918009265243099289107695886719242027921607510940608837688314176708420172561399424256,
    138457563364370195964947011799185273262294735738158475224576923816580221228593429323128229449062109855232879784853552087949913856,
    218662218835395104236169400655250795681731419967141098604857017166926724733546572479254184731058215527926244652373386872312573696,
    308029027280969232613871462418695857784623056625129794874904599410800653730917538776010787417348184038723473434167443903451246336,
    397372001479629985041693683547091447737347156243273223805647010853243609399259527834375909241208912888670274493504793477483341056,
    485025394211554609738310199934944147016597419281282130549445404991695797418297219871182805462442548358557284062517322238537508096,
    566255992992672533499997794633772499312685799328581456381931697999319906879254399610508844618013084988068437322118165878226562816,
    652584671020662308703170458146074155800904080044114711877992422952936877537147183368964668256611795422039003866897058747711762176,
    739541171319279365857677646396542565376528493097687352049612916021098916859441503817672497069341764314234383116911573700392002816,
    827879454486607022131807302473731183549180708942431948276906679241194375621662058047296546808839962981873687823587805706657735936,
    912494566364241845743121308447770359633860666446068407503801686585168038395998052668456316546736377946372658646528357161262395136,
    996768744413187405933781752116503187425156063137130713940338803890497911266735398455106901690353618249138967873855315410282360576,
    1091200507205701600767292006248200263916053254692827069961121955711565501904639336458652230918291721482717321209464171646541112576]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 54 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_28 (j : ℕ) (hj : j < 13) : GridPath 37 28 j := by
  let certs : List ℕ := [
    2907107962378641557272347587664523597946533040571810242958067107934028350407883302082960496231693433590067188255640293701401993030400,
    8562917521536011678604723454335457616569187974070503206986826756632076759535050703434052346013457416366085005472170933583038913066240,
    14729160982850404849154275978805085600688998284518793062218458704122943049215436582490977615390341907740956953375680622136821918606080,
    20474219212505620795720792168129984462664683831174217809953723418013978617892017138618788684948072676151750411702009595324084903097600,
    25797487787186053876757335859236099944019099211745869986084608385942721240781467924713456518673719921975751753203814083692426456738560,
    31631959934272429282070024204758397719729071670654845027736051896152462606598741611241424719022487591546937769308547232716469585063680,
    37111534700860466373761195130630471944415804503994444951031018051447734855809971947745270265590155295993205052587540708996411581408000,
    43166012669400061523875284106069908265902046454439410557746935710762901689405370875036472094887705977639076656355693341621420047082240,
    48468392830021135054979737392667109316013558512864910433923390670656288373365769276970694374524682575488611358252345866835157170136320,
    53990341851554806666024787388274387996108746822375001116567550347064895031258338360995971230337385667747391031222137645334697352766720,
    59736786442421209028021650377514882367609590241143246956516561883752800571529823485529616496432122374639347570591915856910577083493120,
    65568925208625283046279216462923611895433324011910199785950626864249180361016364212644474220405199666655492067574665647268486307393280,
    71557972971867620553199793317314809722646463476889960233849607422378632063736636080810689361397338862456055396238000070181819994481920]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 56 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_29 (j : ℕ) (hj : j < 13) : GridPath 37 29 j := by
  let certs : List ℕ := [
    202103932969549731553578815070448988940014226034330541866253160657937562961544634386545310228955177627844804368746445520432807275559660288,
    574239879099604425430751391881818145746888497218321186644801058601009481333221626865720156309939725570998887869187286172242755902610486528,
    953655016797393470413222406072771266736239616116326966135826172634036764405731197785428599517088300703140112935229054230493177318267303168,
    1319970711353606987983385662277556292005082099670696281287362542924898661673534709464923785467599075867294029290093561294995288051061893888,
    1693582984271228033957620704626704579374798076177718376321016264843860170581118569605000755788894449088869634936818940435468788052845274368,
    2056979431951647942809272388038809458325628741160073363320024689100337734511445979983907570768376704929333151238672169992696548027264279808,
    2456774755647219142651743625817732838693180666521970011876344294327430916205260760786366263027253124716100174868433997634425621304128318208,
    2802829486748012603047716009104786731910450474104440226159309355066380374240755337891803157274214437882067199504604464238770701114440819968,
    3177867288976223226314436203127219488018226853696255841887076521912577277138585284584948023975445854114301207880941544450543287064094713088,
    3555823425602829735661944274965881219672829341413143828836475410903597390626004561282232645091761532773388307669786125142686137837373371648,
    3910395354725793406550655856443494790410709868604157016200387646580148890930998232824156068595809731465240492018343489429018462330815785728,
    4289810691011012196001233943729015969293002250359360765814265654764431731522718680073135648197206745242809325795633487360255110618216277248,
    4685245228002016831464148919481254695301444508075623485758357059600543284538684234901093252841850755762455117485739009406281755297951263488]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 58 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_30 (j : ℕ) (hj : j < 13) : GridPath 37 30 j := by
  let certs : List ℕ := [
    14393883969349979579229337350638305178656360610762732674979382501329960922496775610017104948416631350922821358020518876934822958741605586187520,
    36684794777759713361816737494468172716093743742057993076292918161942638967022299639312135790314415780905189857008248343045203723527539913012480,
    61068604558396615769909782716979148880707637267722472524168342108084698680357090612368624708137679817668298253902718148856420263776970727240960,
    86507068776494960868070754004143461799389515628971019819251295365763231423244245715000329431207856814640851021934543221362438040392756234302720,
    112425237887016919256410139308382544648206517612053495944324079879917402075901998477226361459190805008476131568497565915870758780763100420650240,
    135090909756184767517040663826341477801066581138245271819106072154066447843271007573944877417793319674090904327379623253228349818361965987247360,
    161007177422445722102771045569332444517975076914932071045624214711902756487899068228897195103741973305435543687498504914441741296849448323790080,
    183875301445561036241409033012722831976247956659675441175934605291109586764813885139625665457096470651716741580469741864964239170129592023266560,
    207972543327933951964587725764778746611080836733770725219903864778344379757961410797837205628043884623970132796065743818570318222568179521434880,
    232454610001347060285259850982217060761683924603244966139858978323075855202904708350784958605996572160929179494963764787396340783125036979467520,
    256758451310380818702601637269709338415485733404167198844439734180478951514203889584153878077340858760002028416638895070019028139551294495929600,
    281425075373359193723905202612803215813548532274506028690650343820455827988813346294367202833188233721538447750416632920596110099489389392835840,
    306764180783386647901702260526598205151025861713831976044847850936390181048899512359276876216348537815159286731844736527769458628114599553414400]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 60 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_31 (j : ℕ) (hj : j < 13) : GridPath 37 31 j := by
  let certs : List ℕ := [
    812398954884140833894929744905645915268387956184599352797295048292507549743128331144472252111877662468971520155064723133463518659268816438087132416,
    2410003131150269425619112412453525399837297483569353416863931023723556752351691708312962992958418321598886381358047061694897903650041161118016089856,
    4183522511999321154842264720429323129824203213062327738585580093967822034517223650826732244889025484646062003207299340966367113402692966103165056256,
    5737957237021461895546810323164983683540271576527861063482808249762809335434733889520031487174561640716001423190071125881143305290493018916679726336,
    7242471311960328292304187171663030113078705595402848845245275402610921027795291456810995469851732943333785765720282162688101296181854447145509463296,
    8809955291488756680980613430937132981813325228130919880859659550977296805954775228972065444353018641035364129206238753149541267222154720705028042496,
    10402069069541286414546398482627990700938275631671954222894194920514732787520241986162068770859121227025663214349594505321982439383684586834263946496,
    12131714869231718056483943780793016799342992146527424993559396130252516019865903947314670194326862385901968840008850053370231502348138548700988974336,
    13680246293247854076672537428265284118232314846697390883174863420042061807532023149830137941977789180735208945094916958770102832349077568973210793216,
    15315359942483081591652996934624751018059482357701319619464810712045687795752437898356563828798663114109425777047132860039178023693968083742006195456,
    16907426927094632455817475997581009129579320472251827820771053589503865216633528617199639548125421550489629356403798342065718634477953626406429271296,
    18512713332704444685621079407827152306345912810878134190214420820393000828778738837768305666714515326066183759155475743203308264840843519808523742976,
    20017397561456361601745303602256034509539633042660733021736352329341988651760282815911220680002989608301127620087124327934588748670572763445275407616]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 62 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_32 (j : ℕ) (hj : j < 13) : GridPath 37 32 j := by
  let certs : List ℕ := [
    56887305964135371280061786922205560868329237759904560931161971682782908805601411328405138632529313079260686085085790004923471847698960517370901933860096,
    158771438961888413436637996924933490996985583663931602097952934122001976507080771798981013757330214591467780089832927306521180982893404067683141984202496,
    262287808868765656119707276068577656197013926890036802152265354371049259638245769116849902100911429330770586254300264414579271934553862758296675018616576,
    368716145995063244177096301650882440158462757862889288036669738543500467885177180576312256698224084204226435030041268037256201352562875750311402636846336,
    475905172297192222717326263247029287161117456682884750384475334535274509342770226979922674161009129931852197342092101494887366980265107081766479225433856,
    582699571977918306299125182694635871501591330451489593815325641708530975135390498270207832728690985557995536610570998531408006256094143413038773477322496,
    682945548715114279210179889656683989128582148788018494441847677399666918326702709339226780581135622635446732133500952395286335559203712313923013947172096,
    797530159419985405868442476195074254776996285087687900382009016302216190559142029476427262393890564904876467755693540590685665071706384366026018965038336,
    893249775457964077736650334183124339778310858377411664593809410667563537406387185693700084236819560192091535409949520396377557158865000888319609688827136,
    1007022351200119088438472862936205233165917743276667067285436508308775004205353605389724217826425513553953782563052491599199044022822356880911060173071616,
    1106429339407208217333402978941456519024644530227112886896433808858180231021538453236683678182913656235529762437608768162012849097465853398281301009641216,
    1210755909593616071367300465743005477590156022933671496373151458536282538573038162037821657963228223387467175032298130173260669856921546522855805109153536,
    1313869230718833714476372849322312417751913042210718089358575513755898086984864263336392195154609660266904738812024608621829742026903067593724979202893056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 64 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_33 (j : ℕ) (hj : j < 13) : GridPath 37 33 j := by
  let certs : List ℕ := [
    4130393746410643559271075027702048522327855140677555153250519970582124386335967765552341554515813653876824977992714873188308784013357381465168483816610082560,
    10325112810145875458639626451556061561273440397044498099097855784475209024129622904516754135664889937342676285118354909258323711105101922003540891310455402240,
    17726644639188764537897106976885258771306960860354375692457113601610676302466727063259015503060277459740139444097869745996641329428686725341433527527178776320,
    24884953324849036438464665563418784875433699344368228497541699328475515885429925200135224300122979697256858825587227439609878150282313471493998785854467485440,
    31725975111838987051337968563590095300892786244101557828453431872515370450923780719976280379879403709456282508885835750580848061255067840167610130735817568000,
    37944263844280091239737043031341847969436452344593216907424977446604861269347866019645334894252555547536837981044373000856128624051775544613955470684949589760,
    44917267917431682147220860333417530506340499893223173137929664726194924998214830783238790265918699046259501820418362107312618988895399858797366093605453704960,
    51515473271730036094086853810437658715797859356272801075430937248953286280506644807920040000731046999282016691086717739197998546403041942305777312519047622400,
    58460409647593327461690539085237700153991714233281112441994159219816811480472624291516742050040115188709677492479843973562096508237497690839420535766544428800,
    65913572711498360012325753857882968132840503258139073808739525314035755022889471418690399218132649102265003322619212700448154706186238180772635549581208989440,
    72297897154569679864261912231644029550173189245068052175564146817686035001119111888073963430249293634658275170647306841015777210326814127027822450048968830720,
    78973091481295765389554116707688448092192020437976272198629153458255919963691518027992761742825344617631500406994293105148816807266046506495951831443579088640,
    86107831318220880690561717713229494898397174403786628543563993507575255558917504642866634282651501849631167646177532864755395264872557306915997390943114243840]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 66 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_34 (j : ℕ) (hj : j < 13) : GridPath 37 34 j := by
  let certs : List ℕ := [
    230235850698923988954861371108219167074124340550220040430617292134526006543506134843744980555329755858315923216236010988607004776108239780341992610970676426192128,
    703158623791452250478966885245208096559548539329394747997568265236862574416494390599313050400436290987075665737578521962363656080408849613414825127510628589253888,
    1151092786437547768196714495100930119239403106979620815442525489972429647388323223555429705807934198738402904697009553713887950103934687064211310927783530672305408,
    1627345310385232940059708771223731232908849384342450705631121251049169228921461721626156679163444379293737244984079318144172284714551465451650637980066919252636928,
    2079041756309449550316963179051251062344327003694046871241565224289028130746884672630243513767012813610986714517742522724497214598770731498249924477013551843001088,
    2502593069599817837762807541810107009246401926746147173632882379615859210550216223591471184657802852002080585307023038683129358386335979213883274754820445669305088,
    2975289411639435042210159234863197203416783321775313119222107007941271467098992503997351918040678059054286808554624804908587446805329758930367161765699973179651328,
    3388248288087512388114664128806175811017226589461509870106297675042930418821296498416178666250873010984545918637276723980258455554621797548757140838148080869061888,
    3831117033274754527574593382556739392038133633755148257765484781437043828101002509583490773095639302567892984992301193543005722589098931329567057998910332322197248,
    4311082849516544526833571478033874171881438458425999661383499503136804185156341250649616391268773983725303170850891660060205378463842923109375693663787815852196608,
    4732671068879544946538693692503907695870683977715544130287940252000650184783061098421933679530204985022287629054547519174130512715863661640898177478277607983035648,
    5186063471362166131871349308214225674301812552595267646749964188517880823700967494164180439508622439403304783016445244104926634370393979512042824313997016265933568,
    5669406553533933650553588976148272341376746800386370870749732216054534444519548042757339077951710805070382891547333051524262155392099014502899433665472378011006208]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 68 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_35 (j : ℕ) (hj : j < 13) : GridPath 37 35 j := by
  let certs : List ℕ := [
    16012363747825901753903603523339150783835906872346225999899894882031853755365619799362016398102701161331958938319124489016001704261093818278758252822749358305026517760,
    44696961816114161073338641317274000289130653223841289936749804201394598430125694112064044706756169318909892138460304367853934894265740422782654487837055439094139595520,
    75905900461282435396739456879620391866210776987545909561518736902283844790497118653669786661366570466816711820821271278722939273687072130727515743801404396657487921920,
    106534978146882494085308121517865230088579649410502916322614426314221964734963872026951615762774058103961790896810201762699162718678978120043197167402365168072300440320,
    136604394800969819670246609266836131132722616227588237269879132797605596102011496456066053654301153504234156519718192753078357143190288800651315679054096692798026689280,
    164008621224224134909538762337045478125928013319054170713132386938768401304416138468827021159110751968191372059897252271562474855149457558670111103018037706824984052480,
    192352238633986289150609509910730915638582369764068644214874623327047975094108004326756448071375627639259176083288684102579599213169765765280112135427439511718117518080,
    221708086907143317222368087149269027984257004011581368282655360929318471696077113311767192772999905031680112375288389670278087018403878863705045513538756565556146481920,
    251076099910906724738666386671519912182739857753143900153291245678027115286729610644480851895486288780503751494176275784483026185440190247985438276697829314778331360000,
    283108775722589737666122481974400741820919060504943351302117838245023665392124609189211206327956911964351567529172951039999554570454785545668768954017376854594502542080,
    312473644601078476060411012781342159140054750431966382031438992913838010037394239739283072705285898533496619175778261311789021658457644448694905701305563257164076040960,
    341268037240345157420875794088993858089857363221140509341507688251623676615458806432527483453661134084040434335632866019123882597212400388982867833758231983338137076480,
    370164105398995923771863303731479646435604027944005622443591445284723041623224132132299103552552343457605581205268393101357193782264013653417917791038015316444690000640]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 70 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_36 (j : ℕ) (hj : j < 13) : GridPath 37 36 j := by
  let certs : List ℕ := [
    1193206624948090963353176597948764797278123905153618094749624800679946721693714165571743904867604243481512287767850724327038038192977216261375036316341335247473969282434816,
    2913957962886071016019920339283347468743022892970933594333037800088580726984529335567782184273270897246773175791820598687908019830926705375427777848592984032008603322959616,
    4951925304611295877428498006833787493157197885423474446440011371343884685748980601978862235001828153247034188632096322349362205333613459382255208240705741718499656183990016,
    6982494341843632049671435097259292969202296330688377495765329219779608638463252565668857361507229834259133942697146335556688853683861153266077785565789364303923542722496256,
    8937672244065882294256641459262655100046673260176693430991846604280289532740206415572218594023677502849225708964888461259537948216311962054247533516564063458208922240960256,
    10673047221163269079306305080438259840810238309516236859624643230090239924708807824981464282039702265909596376221512713073419222209633901681606150855222944598222096131704576,
    12710812333571027874519958018367560939401126191305858863519126318243382360602377088293490162759325899236573115456759224111721102190866607397490058395514592242415116944688896,
    14552416505840509244374721413127680297374114204754754472064673691744627867153094034701819481582572599252980124755963182507748323829527272788246742552163130924398670072399616,
    16613027982038159687215213036048376680370682545305577676253331735942348218952315116303079352397912004246156470639801716278723433329724785374488115175634208949734142030006016,
    18576079959249023365809663088690431764435498588237840531074693215750334464964258663659185800567543344409541502849574663870692410907308718963490631611851417694287355396114176,
    20326579017167058552703440481174736155983436758326028173889988583049779160546473125881706555408676488408748552084625704185082798828033612557945250279669781376955847161300736,
    22410187144765372079070712119368495675794433951911711902732127146723946898468084416678159833777816211050684140484953286670553900283685039039153573433520502481334617883952896,
    24349620885793969838063957847378046788245121233903551810015758963365944293793913766091047479520646780066501760480415187245383451860225210534166478388193699537276617137211136]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 72 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g37_37 (j : ℕ) (hj : j < 13) : GridPath 37 37 j := by
  let certs : List ℕ := [
    73715314601963125439928931153159718534846339250462195975018091034881026398077069741126234735512925151637292945417549779200730000913281582115137848292056431143775390786893788416,
    190994403791019083421787322575126718478037502398329659894113094884574604814880192453744887271590623807440883542688315245287836969611326038904143129441438816542144811818038610176,
    317138637710722017555838717419022605886405748433059970203972588708744954412154204132171252764638886308434766898841451146030679318564669666457858659013020567534368681117604528896,
    450671957541253474474082497413124971765438001497985039948991592200344098581504659453787611798490943329843551448123523913048853552070375087200658628736856060940556679631855826176,
    570358632403937248459307916463080337135591594282490954341719043913001986450765314609029488716078006440980603601820341985646196645588411489565992404547851200222819863516016036096,
    711873920087396094756741540882308632560967522501329468788162877876394850740720400428554866522871669788010778642080320676706767094574932555152443236291656207160815160900872061696,
    826142588796735557836190561432865780736547195783122448633885218284190224739746195957269673026158867838127911905299895374875667200448278625950733640879716416812878266724168123136,
    950271654948891287934612398258410033554214001216572192130507925679789612866350435288623267396940458915524191452708968912883985208530148846513142446120741644215258601258186450176,
    1091222833901141475130350785857025351493759983378593944261309210837814620004800838638177659347676911216648790018091200065639978757653405443391049708983797131540497272422025807616,
    1220885683920240156926611354294125942815627567064465320474439361077899372424265954375056648296457214483838419265523884634176697478805898018150043823424740023937097034040881858816,
    1333635648795310578939566247713689083220695562960400442385678040435142157614232875008744237845871777316369467142592636583628650721846508319075257559024421494634433708146257310976,
    1462218413496387183209239484854033438129803427233801568738809334363711535806285625987074683591833070567560743664708294694008378538338467290781020048464289901721521058216476554496,
    1592828157528196294307666475565436486041631042926505916659436735103238976461000653817455605826150983793458362682423953265229315207832550098981782220237944160662203698955012941056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 37) 74 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 37) (t ⟨j,hj⟩)

theorem allG37 (h j : ℕ) (lo : 15 ≤ h) (hi : h ≤ 37) (hj : j < 13) : GridPath 37 h j := by
  interval_cases h
  · exact g37_15 j hj
  · exact g37_16 j hj
  · exact g37_17 j hj
  · exact g37_18 j hj
  · exact g37_19 j hj
  · exact g37_20 j hj
  · exact g37_21 j hj
  · exact g37_22 j hj
  · exact g37_23 j hj
  · exact g37_24 j hj
  · exact g37_25 j hj
  · exact g37_26 j hj
  · exact g37_27 j hj
  · exact g37_28 j hj
  · exact g37_29 j hj
  · exact g37_30 j hj
  · exact g37_31 j hj
  · exact g37_32 j hj
  · exact g37_33 j hj
  · exact g37_34 j hj
  · exact g37_35 j hj
  · exact g37_36 j hj
  · exact g37_37 j hj
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_15 (j : ℕ) (hj : j < 13) : GridPath 39 15 j := by
  let certs : List ℕ := [
    7496245763090770318236659881922987599571668154755530663264055462206720,
    21406935693181511503478561523964836595617960291419605661583928021228800,
    34941471470211968813275049558467118796930960384877780039609882168270080,
    48746219693462276201435111361791438441697858267505051729420535820852480,
    62656291736604836916457631786679650391625884409830712343877308595313920,
    76029056295792613443496209908401796874971653673475816417924677553757440,
    90155861880438034003257075444396945785168382933276913670839085789748480,
    103744723967956672684887725223148057346586501720254437453355355046944000,
    117437644521067201473625224898230729324657347745005814343476987843452160,
    131835724660596108079980714920319632092704362179890367523357138608200960,
    145153733442398178226711562521704683814327958233226451990374035346955520,
    159011146029313607078928464764762412988104548910532165613152029020396800,
    172760708127390477169804629435483400242537676915753014615702055137189120]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 30 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_16 (j : ℕ) (hj : j < 13) : GridPath 39 16 j := by
  let certs : List ℕ := [
    466634351904540966894365127717262833050903264044967197034962482167151467776,
    1360562717574744807527282568265404409292908878748684564221125634049183718656,
    2314673560713938931901649188553277721705269782943765032884085081146341988096,
    3169855360622958583376119227787501870443591349599767594467026952971190410496,
    4095558939313999324586788921248859356400743761956687179845771904614120955136,
    4993200122887629736559327736495885527868589200167461183233401555563595827456,
    5894250875309809322739197832659235990511548552796962890841196430101000489216,
    6798876197143286384705934078256680493898847404558679339975335855082665940736,
    7696517540590925696432370245275317341776870920956824157424564768574566697216,
    8597526510151500341033519519079316207278937650725871058275017511915344502016,
    9502110796839961927901087441877428360633717675622213976134907555247104857856,
    10424418874503339753900865347814533048212530080632748191307715723958821985536,
    11315103096282625975134056448422663751123173991946835249493347605868149348096]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 32 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_17 (j : ℕ) (hj : j < 13) : GridPath 39 17 j := by
  let certs : List ℕ := [
    30578613752428084299817624945886675341255141488436521274553123615443633036859136,
    92634159129422304350569863171774877377055945637136047603606953202590627316242176,
    148685654408018122251723534510356966820644763336700319530901909928264344437921536,
    207739630395416311180447197691303790929653167251059873219852569013056114322183936,
    269101292650940713479229090770602436142709497342306361620355671144888612970962176,
    327237045410175084583038947247933805470413526127443982240692054671551084892134656,
    386282911528999443029284962965578801867579965793786029063912795283765125255142656,
    446263199715561693157099937496493349180967450758792278157974759714365641173376256,
    507175234674987614133910698680265437566462548548132927932840544511383840277010176,
    565760603908762163960451653368901408956908899444712931995774734506259728975009536,
    622731248408590510484768965354689892193337761707600726180000243428039924191206656,
    685029191067769772105397644069548885093331630821777225826194721659107722480983296,
    742001623381685770000718162051037194936615623868005909169409601725570081419302656]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 34 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_18 (j : ℕ) (hj : j < 13) : GridPath 39 18 j := by
  let certs : List ℕ := [
    2185770918456700698195197184926312237491700225694480073222576074647732888134233757440,
    5843395227799089237086217352614694415275264214449919481038317744839549555472829126400,
    9789793654646859433285644636863822202803555983254464829695001567409095089531735381760,
    13660013384233487071321711907607918670321387490708530587224050786073415002428980729600,
    17635883684933409052808219238239761083310673558259845597649464200624564797102695520000,
    21628408810579094517639110838167647996044757249984335478854765240547830066292616206080,
    25406555766557405669903471421308133923558011576206744230317253889675584643930973935360,
    29292724938209422584544799404689413572819196955463323448015315417180875075397659006720,
    33284301280617833952331785586475257855801707122671842963131949087833278764820056119040,
    37033164418977068936767992961392786606855059415307158961242985321086619202573305255680,
    40857140727767196147027887137145123049413362224965588910295677464310330310104744072960,
    44894784021156775327883145075950972133039274603278833144970092093035817263940719092480,
    48628055529476731748560879332768200056831608663978543185052922938390089305659425560320]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 36 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_19 (j : ℕ) (hj : j < 13) : GridPath 39 19 j := by
  let certs : List ℕ := [
    131342160243608529182437365922913065596263827880145759858167084825234092298501621525517568,
    397895515046078432283736817793929797515615931345634986269139165164963132221089075848287488,
    641595572967300563947862273895246361164114984778584593495241384446632163410305759517742848,
    898202842643015143645809298959908647099150212993493456750158480770604834524569519096469248,
    1155781387307460208360156200058356736831038528142298068206529173088273062311903225365796608,
    1417373197710146417044163976889370078231186766851466041662987676809504058694698430674376448,
    1663116972002758848671568250957945078761213319540266392171508033119554345609483926613005568,
    1916755692791475046581679633771408227817194575470736709780856660584342163588962395513951488,
    2178336256430373994784560337015560007918885168309920296556822331970931312246420398522504448,
    2421029752786881751917911357499105342839067211157443221093386044361112754883661746697672448,
    2685613515826343655799500025828217793016293895899986802098993020953143101537000091634243328,
    2942236312328685143186336229479430999392508782760135846011995262658435546243926954228585728,
    3195828409063306726370022653975231863692130675154426893575054066924207561557593428243912448]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 38 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_20 (j : ℕ) (hj : j < 13) : GridPath 39 20 j := by
  let certs : List ℕ := [
    9390106257442872371639109316929516868739734679358210813872357745523517980673059424516746909440,
    26010788126922432088407821899211486236221623317861651045239722324941630855992058981398319077120,
    41852827782028504819188181610732938072786000435855764940605194056762560718725739127492901738240,
    59517244923494375472356367304490751407099844894129993946026147759386802544396399790657794348800,
    75554317858789922943427939806424845760660998606638030705622725278959206919981142834176842929920,
    92760388897439518301789894947444351777159088645062961806665771745685041430705343504502343735040,
    109515256529600826529464881819360977961971384765135077033219182378347855652232635414253783095040,
    126007116718263737164107968141876254679577677762953541721660918351017649140502526615851814229760,
    141977220091064887820821871822175760720539134090248234542199622941891172323317368351217578284800,
    159573645192567663007997086382089647109573108321616353405380485389299331670271249619392423663360,
    175483156741894734018551800803297129514225361506761628283768526248406483031797391506357974603520,
    192817815703898805812035959666422763483966250512663165307252281745799453072759775085637665432320,
    208857952150195350034056686070475897702086962662728905128311993085937244710321446329831226218240]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 40 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_21 (j : ℕ) (hj : j < 13) : GridPath 39 21 j := by
  let certs : List ℕ := [
    555565487291633258110866228749940443967744321496155969506442690541847325311070106706874140122941696,
    1683267295488115139452908539032060137063789318426262136448304946005835275230994945141785676091102976,
    2785502382687840546249999465375957147543478453462666576265199957331182886061875017200860580524206336,
    3900320805373312687180645811740143433927958693708088488945121038649304554866643795732114354847877376,
    4946972053467717717474493598889828193470179381890441865075333467706343104577706917132436689681651456,
    6036342064256576793407377320191610321891590659102576729749322780102725636527176313748060128717051136,
    7113113411108587887089393676491887888332942385956906226158104889350933184744822365020242282363622656,
    8266361940869509936259297869187987634906427576576483882002019568045851022550508935523654581701842176,
    9368781364780999297304781698374474705968837159525186451258753340401618294454398000093704974425917696,
    10393938653880044323829854658864099672488203609923523302544239957500690697327398985907283537908992256,
    11513196646728911634375159206679692866476644073488545383729903431313372438108266266346268359332728576,
    12623692643820940640281184119079711805134412433395487113287139731425367128185347467868461748288230656,
    13743199377877611086089602733102259546471031360386705654013055338916481897853677151365035772917191936]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 42 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_22 (j : ℕ) (hj : j < 13) : GridPath 39 22 j := by
  let certs : List ℕ := [
    36412863104170065351392628407539651556266945559465686163182183220607103257591517104376278548367711014656,
    107804709639552950215214435011659071939229005268421786252792937658425705166590976370509598695765815201536,
    184231620459292901742742590615331507192445977357542332634347800683256671311486501992692328076422658526976,
    251149505228557105579883751798614723282755029873185209835220972775961696202961462687847293471331198308096,
    325344318106203198202751695766048158229059659156270197313492557359265877451560170995767618149620947364096,
    397278611248927705707840464653447188315018276835239955562279578681620043652341242451035373698347342899456,
    467004905039822279956074703300207892069827230463523486827212503372698610246856476924554052987663009065216,
    538678872693107631876603808334801160125345849089607589546534742447077179651680859771532124035530925680896,
    613137300096680811505622434785316042764468525977158995199490357833424856591989102878146942098778389614336,
    682862478700725468489266429023207226760639547388002053695934716184863539464969612871379515194520046807296,
    753677937712835340950742858608005598141983068556697656371676909974545788976361470306184374317123976571136,
    828169178465978275087768289381428535844884469527943946319284913081295364598459760118008250913178504407296,
    901224442178088257921834052398804584624084599728394173938648053124808879980645905834147583217423364656896]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 44 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_23 (j : ℕ) (hj : j < 13) : GridPath 39 23 j := by
  let certs : List ℕ := [
    2606742333448393337367721497190651649470332732765498714528128000647687884539669194572683701124448330720226560,
    7340736805942665859240642895108760411848146659892864839984888428715837036308245335074433441675746187280001280,
    12000911248303388003314197552847700313986711828498360936991626900763485285002533779729356976660334615712247040,
    16789377730321345896738115051504825727913306868892542096271723215023387382534099996081533852961965253784643840,
    21431637314023019643649511267573524608986963870410446770525055211592790693381102827081166111177674908420942080,
    26202043877786395033340933250549533638100634459642961141880743642979219713162449865875308456334062095002512640,
    30623908376072810595559527971574653222051569264577190341609067270568061350605254701444189426506435795069185280,
    35356611623778994591109579388684873483364663208337941671801161378850290046101868894834801075157591183699093760,
    40237179478231208306361832875600038541333419912390684120381455136608395543536700696463783337906972903231596800,
    45026504339157900761131588227135278383167156853564592601109380343686201721447004524170169746158315232773679360,
    49668472191749393348280978621029463353352318239295675519644500963984752989878102362638685189836646100016835840,
    54384554018057760185153035572658509040851521195114861123964890201564105107390580207494945092938232074620120320,
    59080923321639208176623557034707620457780847010814189692420624374817061903867777214435875887342622977534209280]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 46 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_24 (j : ℕ) (hj : j < 13) : GridPath 39 24 j := by
  let certs : List ℕ := [
    165969174883725167240612899108753203785183927147892889833651751992948863464740330372597516338192494215770797648128,
    463022455890909726664963493542362878700088263323650244180712609361724508623177182395046263199251610521294840016128,
    772043596548409688434233109557388426993790103559750125475866091647835894950916697460860321600991975658068363717888,
    1078702121927003892408080259873773822761958693380957573033975033473114153462517451593653296131233503117501365102848,
    1410541776714960716065186883151811855102014918939178634544954978560724223289629685297332359048346088870974348470528,
    1711127174019136704448934129637565430654861679412491940546286963018591100613240282264097326067862388307565050734848,
    2017804670074344768357605187548122126250323627798782898867477212488371842003451017112403776318144755565991440428288,
    2319545404197360079373169510148176372616995023948628384991610916469704866214588938114113142999331273330132272295168,
    2633460797149109236196226355460777522762262355664266173747132053958949554468672432814044016342911446010786654989568,
    2950838089224892749072714104773798207014934944019152896438120066564403967687652864657532084781517874273310885947648,
    3233476125584373386416361500176245016363771675319594736452949505216440620600010546897417003377429927132336485051648,
    3547245818021726911649462498038399534791351821221439057196507086964855615953249127679698195877840681051122756626688,
    3852692807486503934717766683943333997258352749792336563391461922030014156919171567586463915247770719409161997397248]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 48 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_25 (j : ℕ) (hj : j < 13) : GridPath 39 25 j := by
  let certs : List ℕ := [
    11664707403644146042013235223363764782478185038819511257435309922238462450512317477010747352254480920454186983376554240,
    31055414935484199704601851439864383843733416472819830593675811792595069307838149930099366567898228434942940587951663360,
    51537986509356027105641280888543801072088066626303253579042509969131773740144136867367515280396355813906672820118882560,
    71477241426976422059245355695272551465616739257622303960909132983469271045689077712530857457871619685481806874866100480,
    91813305986906891079446104338850494867540808430337583467342246231919932671470440543989090573783181021516816008147380480,
    112142593667734611109496862505950937501924228577741499889767773485141125431612007498520977974005258021238979505026238720,
    131211917703389137635079483794314433494420923965549837584812117347051476548346179200312853721106830873312856461148171520,
    151856414139049553723534587497676772990243557413918471401750304269733714222706450414598958521489152844192637348830260480,
    172587415077732940144213468310689235008978545829971977876860692574328206592023730946456493436772871091910939522362256640,
    192203164261999948965815078091858421129235620456192976401619631013707594116681051410603115717073526291501740184199768320,
    213559973902511392800929230068930440536789229221882189531912006490335022865262752455903003188145854619898929742028483840,
    232871568377313871468912866156082162677757534985282325552312196511830663969799333684770841605599409551833292881578174720,
    252806211772073488340583364289300428041256392034316686564890578788422851019204768718265705058982183508393685151966831360]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 50 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_26 (j : ℕ) (hj : j < 13) : GridPath 39 26 j := by
  let certs : List ℕ := [
    713096329321691932733795373367205943590496443546592937245811667052088347042499320597342816518273602588548356194054499870976,
    1988343360970573478175059795232379651855791117102182283947547808044698639458900086917916292550925822509257431440505994358016,
    3424316148245358114699721215181058948030827333871713003087990484760258508876582480619050688179535700757181640714741445437696,
    4694923751882263934853049547069778055145049892982381030301377654569042462294908535099444640481403912661628634531023634442496,
    6032570240690499577824349609375047374099199876916163922496633888205886563588024782157142025265103423393709847845322506250496,
    7333803378105284306190868326666644565494744175075291521189866395726365971257758459560159307910792915560892862058829730949376,
    8723334981235381697632901356410715389056062672227753271735092780353394378324053530612093063877122164716210099241177528151296,
    9931606802283212947454826126497014971525757281674277177585835946254938824936259371763902173532564871583308556823654373140736,
    11346679578464457112494567444216069506429849496829475242849143271786450979575802778642814828653753658379962770176486337159936,
    12689609719017909150816406606936316386472027899608423761264242362728958173691974847286954284183157752076890949432976962365696,
    13980432052803725141573427580157695880739861813279438776941453886251808295475344192446550927264228476391498654040306442317056,
    15261290172083050939578315692389156294817201856126130514030844753983690865986176173506217411841504181138273309518908933417216,
    16578197494383231737896692658092452226983711314144428952476797609425391563632923623041461908575011518270176298588285270500096]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 52 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_27 (j : ℕ) (hj : j < 13) : GridPath 39 27 j := by
  let certs : List ℕ := [
    46709677860232247988688305926991962089714844211247768815193912435755104929886405012611296915458875924929094239618691626499842816,
    133363481541172620497584428117104840614515669158857808194719383659646904330949971441926518580901369357601916711057956652874214656,
    219354902140242098291445330836149802118209136998637649522539712162661035289614595016446713525624440585680262041490749683562324736,
    304623189524436049827766092900365583418173517688583106263160515322814753530575578396705875613986734232880065955605479698309849856,
    394316632244769640116015519999656902788987804602909742637842348957307477680293098190321139382810397322372682936300652607070937856,
    485385029356209015336534322176973225787120110259355392535794374003262980840461273891958481333167918629164337268826060758274286336,
    571002338838383836236120345512252141594067684774170423575985521937827340659417026620357143938800992617589401039410839397056916736,
    658331824372937714683035277950745889351869419116995508265338541304567410338615085236600133843435562636659531399590053237292802816,
    745321444931343125732674926993862115202883099925228431063801438887410641116838100462322167745483020659003453873159860856799636736,
    828557702976028920146930911001912626367657176222759589876524158498461588254924509352780174617267018994355600412203556750685383936,
    917240974040924316590451649232930275777253928877182577769826336901227004980254415297543059459514736583462859782340278120425464576,
    1000163912233462974347638968133254085299083348071093767180476061148836540714423148043817867746304231305356983410246500843448967936,
    1084786998762811696153011099010843135151190385202823034411372718697234446952811758013729164462586611711835088368248288166621752576]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 54 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_28 (j : ℕ) (hj : j < 13) : GridPath 39 28 j := by
  let certs : List ℕ := [
    2928506123223406291304067187167723468704360179756733309707442661472535244123637574703739576197770921935779459650322569178785512825600,
    8739498551289724248309948421691004574240955155079942042025515285265857462434819112747681544742755384186389905862108549247945602118400,
    14375642870613808749097135065943555895642638288424268616088065094099315251233843353973271222110266792524726910658698264607722211385600,
    20030677016444244611764601004300932478437822399612184429768659366190601747403722789949762531308332889716971062013657233990158820583680,
    25820879482637509736391558118188442879251739736063657609591983046727380996523225149533938363654298140417933482500795544695559204512000,
    31499226462628126035823676782015062229415213522873945935193607682459404314084618112810164548590421378202068477898496407606663352428800,
    37220624958374918604638925254711598637941056767791508188562406924486459876549731077664344529491732056140822954326821198317112236061440,
    43144606721191815641737902395203765991150447125964650061907616126242987778772914512425467952826559118426945652932454892331527177511680,
    48446473417269617237443954684429400239736407489988126534443044653077272875847699934805367923224158693257840103972130503485025889296640,
    54123075998679568045686890213704667078881955633390996569138392621420445089735126945013166424205433511071083595958615967059431146136320,
    60178415349542395975849728235975293247837729729039962334126259705786026541741389626211359339697086592115200985966997442634453462821120,
    65813172662526098063605812735295658594384634353650522921620673661912893994157205752040065153471090888119284078602287766070157215279360,
    71069982775277521995485068140246361333953692332035402485794543216217742223114910728700571987989165348581825159395020451134983839688960]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 56 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_29 (j : ℕ) (hj : j < 13) : GridPath 39 29 j := by
  let certs : List ℕ := [
    200650632510278053457966789503849361143054186354246659038172930858907317063204967428395959058070103852796108332491323392701028781173125888,
    593143189075793151942183641211187717023657183725013647452276404382505459482491980348019707772161220392339358794541189448479677691104994048,
    943513591300284171265742892924619105656065246053513257463574689093413946191120995820584703530597297832828901015525200351311039812466911488,
    1304070846875381262163610582822512075248103232387808389031778994153855964781562854679525277413555321497183675425944799132041327637427139328,
    1689215939657271199037286510939017387079066354605596845559620800118763132880507128165195978663952628874912456981504057483504201280339190528,
    2086086897777423670743502885271364732414255814302766813197063849691487764221307903636532778898597643541203109983551816188352630120823010048,
    2430568813368451689481639824039292460321375331605451711267993448326559317875750738478881211239010748682076943943946391700252015470001664768,
    2827524946080010954224135219740273895695426368934514450000734375018139714104287666635783544771148757616003973164431780409422787146653246208,
    3171933176666797304631303439357135205566699545383268522502367289968623984944108886780168564955001570572805876292653936427602611213484565248,
    3567327854713721852165687148273954478728363680145582590757921370423595296514410143013987001671681793452565528882411881492586270159130601728,
    3917817102568090020207859778090567895836104080326806829344758204301566860305248313711400622439140516618273014805510192452679282037015980288,
    4305954638194977454053290771772415509793628940197501212772683059756307297948282523026709296042847609527175748341304891679396414529725540608,
    4666444286903536311966394075921539744831316535704177615363288579043174652027086908422260437799143206889850679521639667485957210694934733568]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 58 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_30 (j : ℕ) (hj : j < 13) : GridPath 39 30 j := by
  let certs : List ℕ := [
    12583405627575060537375645081306457518012265335535767379729047274578646634662631695013195704135357865784556120896774114937337407672668807770880,
    38113051831223496221740348575387653822816293494338915372462428431541073613829426078146310038939164766575600081009305555360338105722017653338880,
    63546716017059209006702912758116208245770412737300650631080239420332311200039757882631688002897539462658535844222749453132263814443860489286400,
    86984555163977450497193589812443049558863407228606159241293264662056527953681295362086425573274200168192168639372475647405233991424378884207360,
    110324519878316716657207191819229739292523302960633149613407684198301763535868927897054812276496766071372377603713159999542864465078318684844800,
    136052871972024026881555012241317371493217671893513297261721076501507538152407281061529614364722910520603332822228213657668199714088391841821440,
    158630686597521383456892942164934825871502541465828301847594753081430886708456175447910348912604658016783965928642007488004026545622422900847360,
    185016637521240331861112428223178467858736152451555524853034944501553179808112496062647147563345726638779961096824937326628239522923532147372800,
    207501822167470318171116064844472848697674981450321296982939012727517868227310087319094225750335662963627803260300296907425079092467365512098560,
    231789978473061548632596908585390988495789063693771228388602794298225849273861973273433680290633557175705659794046818909866091667429736126493440,
    257043857567841594168798431106170379506980634813476304169273174681412287377433740381521611320762750851141537043533538950028229589165019967271680,
    280951707043702715845216506901963671367617194289724946503715522462695555317782704000678639799018968572926492571344366259082400402383579116614400,
    305818197139591031362954734640882043758457998791384889877386374246118256521965935233700869568908102793522420813233038299802232480424687743415040]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 60 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_31 (j : ℕ) (hj : j < 13) : GridPath 39 31 j := by
  let certs : List ℕ := [
    899590323934919004887209256842437965197163856903788675288989771415557168520774598709072223725965864305902140534826423414246562957943333221076841216,
    2404491762387864191819281207243596090250017775037432909647585999779972162880814753301828252672799367435064136498706232704174483973635867410350482176,
    4008533301689884818950652431562732766478475110189900909000472975891530097044198841429289318580767576502424664247570303106530355213733603044559434496,
    5619162359028818006267433855889624324687505594508319364397777994073638015350227491214638612403082620579589674377411568552168426420468024111744955136,
    7348608952573718181938933441369349193303898360976827186507241310935081477795515003552518015295690813757595727564932976031580841641348011084712258816,
    8915777599903072803023586581157506318714148238609511435859854533003804691402745035351408156674331578915603442283024319778775707648651195525943536896,
    10489454487242820256208099245347540750093585136967414303849611211347216703655219988845353413994578721058377755823954171936821635615560815000139604736,
    12143615010166393877001468970954267490269022066700028862787217100697824325968632890499853912901432405801265768624242259438603203654530826497280975616,
    13673711080434197491048144770468104656546031440898262781682315176630675764480892010862161015251610512370618670654891088329274116959394843004094131456,
    15265438445008781694702136732480766077571519642982057618496416221708917756972798413799586246013857799685883619977940505460347518221924430575347707136,
    16807506495860291895540989443186130235847454076554346499167325468379706247510064973523752543339299060797754371751978933632846181075765171623916743936,
    18525104105986387244123817681250476194471181608910040061497823095527140019270512794122605930072347996484942324440352074067130029687234550005597483776,
    20011153874193056116854546313849608047722067321332849953198444825494252847216522878357378414081330102279794944421331400332370490983902957237322132736]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 62 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_32 (j : ℕ) (hj : j < 13) : GridPath 39 32 j := by
  let certs : List ℕ := [
    55253788746739231672576449713351963276099909752851125246444503986391326481605726380686051735509678777039272345310452006771580569729352133856176797524736,
    157542506111564528631314130764844630623145365093890025624341669125950587402502693218150413798955516982570915369374673000408750896469117623792471433945856,
    274155310484708321459457259050769394657023505728656128711859344898551817824263630815509329073982655222109290013869905492752585507013777975690859037074176,
    379306709780253877007508412084170913433478532943351179204670147587986206993870888377604774304447583586914272206892731549202096444635119545943710114521856,
    476690005076707722911569399547431839331451115304245586202795840751804920209206673701663876162505656464118092727313577965180295297727351868619830731484416,
    584348985600508563126644798076897487399732255082314559364684549162161790014962984330526313823133160717056415962180532229063531699717026165470611746729216,
    693552039564433048587423129555665332678923850659185255249067590990205308769799525533287899857298214242843253171066613485159265621694008228468439945456896,
    788483582155727210755071155467201881712871147124400471753452208114858576752510451912908530053845306482256463223559759182378541431948229079822371783058176,
    902229173622012854217459050398292018866169959109635715536620877400116535315318065920331334514902604724758636622469622921894439193230879903416540489067776,
    999650897790014578267916689211118847223499511830231604327284231656944978288974865566242287058716635676220763736058564592906524462477922478532154539126016,
    1100270947391071039217477184808571140945888913784709004596467776382158901091573599177562334631895846663452607469372449129108243810308345894460874244500736,
    1215256721639563029590755238267459673233697594849217801577894638923747671244255098230639793862521428473415701059286426351352975613482175905804520286203136,
    1314687553394730158529068983631129331915432713878463015414721315892896562308299692302839949251432572369265168856599157142043785034703883864285013054989056]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 64 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_33 (j : ℕ) (hj : j < 13) : GridPath 39 33 j := by
  let certs : List ℕ := [
    4103470516236164806189504717843941527484135623753165347135873925053629861276747602755968044810765795178315237735659225444031615611253393295045186603501497600,
    10459298513293570922642935673058067406679276194657118894852086334127463613043599658446997583464950230131584616864391154439258226141531689824682005785570192640,
    17969553534164798639020913612567499052335265724088623523768448636635332764971863016737745397123950710126124380820778473298306843370971560296403766833964657920,
    24055337458981433890997314389984202001781107048453105868940412599979620725730456997894831445025130452831114646622445846997337379899672998920739261241034026240,
    31055260275842579331955890945606014723354910397235167617581802682163777914116532354157085212877213980967516358775135522414976910221410966141386995920272108800,
    38293695397018981954435996098832557643550248671360158026103186573678848472334927546976060544807450671723969832267396343209366051323528817624687346805289790720,
    44651207107696287137947077692612524645402350472190588955180988829098763041007004864137321912216982472815319452245992636267896802659629357000604281731378064640,
    52210592523254629021717836041527413025574530709294853550724610960607465805529694700063747858675736439840943059090127530386556228113015161919630906916118211840,
    59129009907066279378699702109564667622304729457906676124489003535770710338699089946079859087229388908209129925668765868769974018014612736169581231157415783680,
    65352851522939751297994772136587371785912813789676324975925497339203559178440527550911096698117544436624043642231199702028975237580339428432226915914705808640,
    72107559304518293292758620204287798955256808885723945632283197578849743566243966963912543909201935327080645566970562160226681619863897052483274192756983737600,
    79644321467295812577176927852367540350463545519144819122701288969992753544237331647050315739362334275729768068526678285334147334668501728663661505191680421120,
    85866495698354312742782291575785226057102354309721249240242999657474611103276677332446053379427383313422978007700591755142331937066545702209539156084427336960]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 66 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_34 (j : ℕ) (hj : j < 13) : GridPath 39 34 j := by
  let certs : List ℕ := [
    244445174987486502673150741231596640963976181116399909950631554299448089268626561186776791701393865910447088296294534533166387012770034943343703855056163362056448,
    676618859648192786211342402329316731167002189545674773697304455583368096692963560326707639261484166048684999528777884268326248566716204215120196627529672589192448,
    1159982670714920633018911584457782508649585566820730854945369429864821877257557901907051601913398425606109392116308411729637489029284155890757349038483999919450368,
    1620370649977122178344240294389614310920130657554287889403872927266725244119924203420167168424872956145399699548309999695602808359408269509698861444456831718667008,
    2052838984422290154530326630417396087330628643201680621250019000524952614410890197320221180369541632385259533852172200435360855553959910436757372051438757673577728,
    2483207229505865251439198820903032990686686295890779021578646807709694824060959436686862921751794232867261627042056830987957087797427538617946455435856577856942848,
    2926054897836354124468674064357325159093988144650041386350678080880678918268999721550154109446730642419034273145996171203370767078971280670386997270970481584517888,
    3386675952568959315013261507416086898512213320726147006514250951276611919890416844398769002914940467766086400542081383763477166299269588497860916195002397057232128,
    3848787342873492404798843131244981613212518842226656514578925530690380470745780203712146836602052624949130416785629709946274044973915008414876497813337458905721088,
    4302316583977823111586615899658033350220372177919914690537558934231234791731689939725081668905859180085172759529866365774063242703128680939050100765764474730463488,
    4762546081813253109410651478182766704867917382157100933411905185505747913717687638229924587973989109242589736549517886228436317667937037534432189416569643923423488,
    5198399216643640800235187449436623655417170340061892559371198456867187781388170157498981552124650364640621232788993818675469368877185255798646498729105889226146048,
    5641247366177300219716964211843163412332682377675210718700348887882344992491837202312363210187949601236834465173655519794767238612858845953207464595538967497818368]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 68 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_35 (j : ℕ) (hj : j < 13) : GridPath 39 35 j := by
  let certs : List ℕ := [
    18327457227501642176152694399763367459341825974576813596230736750327503305100015445031435107675717824686030630239379045226401730226302028394659103521597165529086306560,
    46081700922170742489699479639321453486251813646315766657820378774520032670853315488651329317020967465246995761129500828059535316353069157687919960168315235836190009600,
    77395940703651872030149073919869437946116341304495445921738398924616700081104007345813390427962546132878151711819774484792352877533013835436423354836509635780782598400,
    106764867548772495870678779738553404312427783552143431040674177215713652517757092917044010741780777923048195333210650943438014208895974650495564332887928677219449324800,
    135557913890361960358183813980575508344430108430857923400726150304600572162908283649413921874836887969312801561154410749529846181831560093530126695962740373149900089600,
    165861683409837091497374468128243880372607259666615246571805667386162027520506865779671175680212643739149216973347121962006158136467510374791536395849056636935333889280,
    191765994881849188187060593159444207835443031567172019415800823280649846223679196107042021542663875637591799518227641089415125855390201550681838358518094288733642696960,
    222629891436351011125968651346499382993691243102645561070409690840851753264702793939276746137402084594774518765415333774364072156534455183391246179473901370829236225280,
    253044796469240299686074654722843548054909292669458605418596382433293390110030582849007281682007593572520108361929809718013056936534267026306712178938165664527097800960,
    280226796170288547648201853833470418558169692465000741416617785602578451247172322211486845332182540732159454673842119393514342573248422373972260880286303837902192257280,
    310396072687719776518805604282364875342643296997616781191592528392369856624463703054326257661725485450708502032340171654069699400956463777410459194358414517575336864000,
    340116345266222505116342463004426610209875514488984606570504550280894056465109738859363564673776964789322715341367342397536961670061546355544584101421106940966104613120,
    370753071229104656306008333211745166559527183993794783508045319762831655262206782136619091091903324728073568752345866647619686621055914801466951201248013170562641839360]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 70 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_36 (j : ℕ) (hj : j < 13) : GridPath 39 36 j := by
  let certs : List ℕ := [
    1071911872180679810155534498291191498116159745748627964936624610997908314350440628712175703847489290434093512281491399402258854133528761548921964780598166749934374596265216,
    3019184804098140158992742348826807443909653823757925766835729758384389546597959015387239165562509157294167443970455945871893045761428199642964750365508424973190051140093696,
    4891777779323274083615014558711345354553280433085117937711862569296990307424264936057385609930063071658817326162172530354055411365887678430957887867871357429683930135938816,
    6891273827654165849347449721357131466336642513113682923159713528460502494766649811757368841489371416683885023232998583581462260270685178528670742639514797647627236000548096,
    8816171456328887643215806554046469011624647310807144768760005465554509842439642179104717703706143724185683870904434674370679755656781197563654614855194415530286806355822336,
    10847268886058601127158222323459982904144443525223354829502233708301337014498597925180393635896206986241766162755711121283421130799024946961068871384955836811716436095813376,
    12793749211016358479950761035301308402809978243363865502940298628842920411070018997905320386756852755579111103034476603157993148864483666479619745760589508900037682815977216,
    14515679913556483586057808817689783648847049610505528203059078531656228264050128114007377432664284141205715513123429558516818820184300815403457473582999016773132798094886656,
    16644075170610952437603669380664899654656809712053800296152324837179070367613003549046855496440070540923802865624646181493073566695552889982133233525627436535925277374694656,
    18523449727075444264278377629945993466768633205408632511632382951997535974031667114383899802041845901115067676910486751365920246963886411882386634964142978368749914160514816,
    20341760779530261118053094893105457057356844009677990030498834354289820203572486538201238474720869657690610031548455205254841813163179980158952661111293642987305172342031616,
    22485344147732139283036629482368584178734147253545821948109869497592707312795579450587246367545596487852896726988721581632246290853443930991626266777156840968241415884784896,
    24410004179298958038007889185644258796919111721827594140706435305674376288248150359998739849652851644446020705754431005050747275055022681268791011906417501953323656370603776]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 72 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem g39_37 (j : ℕ) (hj : j < 13) : GridPath 39 37 j := by
  let certs : List ℕ := [
    74217529935334544706571341000485526225743120782094359945799091633123796309492417933446671937797518680821767245137873538388381070912852516298694772586915612747166933361929766656,
    205314198501377856278187807186431809175870256421089074792573618034903201388007362867746691052159577256050631326742853004592346927861052677623413101688956368825276619119703239936,
    320597217617599861489895617784893168199419925149654651100263974975293939845441048033578000948401197973149301722054878567146958884459238245125541291352042493139132933277225600256,
    447226647037124284784376625424260662216026253356329005808587373106009965232572831355015944903037695571793230004421495583373925359592721906609113414745215452273913561236935815936,
    573367061442769349635607990890710635918663434422086199033223811257327084591579163880282981692286382474466789059957423148530416775634415332629998394939614813164916893318080120576,
    710828797588816721272949758564518206152982964979667879760891669536734745832322369295971423535770283313625754480732998248854859791934284218902590786210650782868497169072127493376,
    831031146175103877875667256517780452677673814110867217343897548322113485364652323085903721692384132270488941593829378973223363996289192083738294728082306968769003360785650560256,
    953212462537497691637817691706251156837306826810981729565552118273188191029483129772021363188475800500907991446559122658936871825883127771311653335481782383295608096711560545536,
    1083314117833902781139803567229897772348731411426174070106795426383051304105173896165506923204237342285099063127967727064743448063272014023760874114482354042970856065663376834816,
    1206507656999027239230754003208866779151431382527127152856062207826483471848007617153165936766792308665846671303285008374719141468218098222861566869617440921212122752006060516096,
    1339053564256092778376787552075836599784285390813186120135665549553036985443541406533490775104952196302993766619082864514049588215549695238954660154835252242878847842203765714176,
    1473636159505814539609875004511065161193561449150477167176925501873568396740120839605690562389186620175391647931687205028131333756145696716064214029283178289849241978827058721536,
    1585392855855254678058990515105881439477825248598863968127705393056382407600589237723699321202798452853262042809873827962990994749811350742947655562369043183490764487191160827136]
  have t : ∀ k : Fin 13, checkWalk (gridCheck 39) 74 0 (2*k.val+1) (certs.getD k.val 0) = true := by
    unfold certs
    decide +kernel
  exact checkWalk_spec (gridCheck_spec 39) (t ⟨j,hj⟩)

theorem allG39 (h j : ℕ) (lo : 15 ≤ h) (hi : h ≤ 37) (hj : j < 13) : GridPath 39 h j := by
  interval_cases h
  · exact g39_15 j hj
  · exact g39_16 j hj
  · exact g39_17 j hj
  · exact g39_18 j hj
  · exact g39_19 j hj
  · exact g39_20 j hj
  · exact g39_21 j hj
  · exact g39_22 j hj
  · exact g39_23 j hj
  · exact g39_24 j hj
  · exact g39_25 j hj
  · exact g39_26 j hj
  · exact g39_27 j hj
  · exact g39_28 j hj
  · exact g39_29 j hj
  · exact g39_30 j hj
  · exact g39_31 j hj
  · exact g39_32 j hj
  · exact g39_33 j hj
  · exact g39_34 j hj
  · exact g39_35 j hj
  · exact g39_36 j hj
  · exact g39_37 j hj

theorem grids (c h j : ℕ) (hc : 32 < c) (hd : c < 40) (ho : c%2 = 1)
    (lo : 15 ≤ h) (hi : h ≤ 37) (hj : j < 13) : GridPath c h j := by
  obtain rfl | rfl | rfl | rfl : c = 33 ∨ c = 35 ∨ c = 37 ∨ c = 39 := by omega
  · exact allG33 h j lo hi hj
  · exact allG35 h j lo hi hj
  · exact allG37 h j lo hi hj
  · exact allG39 h j lo hi hj

end SumRing


namespace SumRing

def baseCheck (alt : Bool) (R i j : ℕ) : Bool :=
  scheck (R+1+i+(R+1+j)) && (!alt || (R+1+i)%2 != (R+1+j)%2)

def baseEdge (alt : Bool) : ℕ → ℕ → Prop := if alt then Alt else Edge

theorem baseCheck_spec {alt : Bool} {R i j : ℕ} (h : baseCheck alt R i j) :
    baseEdge alt (R+1+i) (R+1+j) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  cases alt
  · exact scheck_spec h₁
  · exact show Alt _ _ from ⟨scheck_spec h₁,by simpa using h₂⟩

theorem small_walk {alt : Bool} {R N a b k : ℕ}
    (h : checkWalk (baseCheck alt R) (N-R) a b k) :
    ∃ s, Block R N s ∧ Walk (baseEdge alt) (R+1+a) (R+1+b) s := by
  obtain ⟨l,hl,hm,w⟩ := checkWalk_spec
    (E := fun x y => baseEdge alt (R+1+x) (R+1+y)) (fun _ _ e => baseCheck_spec e) h
  refine ⟨_,⟨?_,?_⟩,walk_map (fun i => R+1+i) (fun _ _ e => e) w⟩
  · simpa using hl
  · intro z
    simp only [List.mem_map,hm]
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · intro hz
      exact ⟨z-(R+1),by omega,by omega⟩

theorem path_of_data {N a b k : ℕ} (h : checkWalk (baseCheck false 0) N (a-1) (b-1) k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Path N a b := by
  obtain ⟨l,hl,w⟩ := small_walk (N := N) h
  rw [show 0+1+(a-1) = a by omega,show 0+1+(b-1) = b by omega] at w
  exact ⟨l,hl,w⟩

theorem ring_of_data {alt : Bool} {R N : ℕ} (a b k : ℕ)
    (h : checkWalk (baseCheck alt R) (N-R) a b k && baseCheck alt R b a) :
    Ring (baseEdge alt) R N := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨l,hl,w⟩ := small_walk (N := N) h₁
  exact ⟨_,_,_,hl,w,baseCheck_spec h₂⟩

theorem hooks_checked (R N : ℕ)
    (h : ∀ z : Fin (N+1), R < z.val → ∃ a : Fin (R+1), R < 2*a.val ∧
      z.val%2 ≠ a.val%2 ∧ scheck (z.val+a.val) = true) : Hooks R N := by
  intro z hz hn
  obtain ⟨a,ha,hb,hc⟩ := h ⟨z,by omega⟩ hz
  exact ⟨a.val,⟨ha,by omega⟩,scheck_spec hc,hb⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem h24 : Hooks 24 62 := by
  apply hooks_checked
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem h32 : Hooks 32 136 := by
  apply hooks_checked
  decide +kernel

end SumRing


namespace SumRing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem base24 : HighPaths 24 := by
  let w : List ℕ := [
    296254662812832447551296949510503185629031906225947084301,
    344914765030451001839344171941236119860340003901543679501,
    392612583873342121315813269726280014340391007093412464141,
    442703050339525550906191686468077399419046846831861892621,
    492032840404689529848108679921575172325698202158194165261,
    540306077184852847202963950732754194149359406698091120141,
    294241781965200738560869804708057382215763698712387851791,
    344909532769133772052513302222095018462094162471472928271,
    392995694565282585726636606532395540022387786485366068751,
    441933786046771915834151909081351842898675767165961442831,
    491643753541322365608638741886410465868051042271987570191,
    539541337678044696354178277214217956841744549765361961231,
    296059001432035823165691972185139285254880875149605144081,
    345481982602347781156207870703615853273421779967836358161,
    394331387224154493204316514919980383280681131266451899921,
    442701542137897260115565910709675858418918272945971725841,
    491548335073627518942842796226729235506214777160651441681,
    540397019141207588651587464290737551769298732064059098641,
    296254671655568889400915572972916718364307802180051866131,
    344908423597682493917052578957246006204163978389560036371,
    392704997544718333880417258460062253445285088327111935251,
    442607643535187249339935308710253816028650354348393761811,
    490403453100029693768805564396896171226707892314397020691,
    540878161516571809370845758610119418061643356480748196371,
    295293140879945847375051299907475963345861132458247065621,
    345105208907491218301690293600116232707093458754748026901,
    394235978947319500556919863728240837035162658700287153941,
    442701919091207559595894924680576535317664127597740231701,
    492027995429797788655919811915778272665132844508512783381,
    539538329902122176997313840819036056624294793779654301461,
    294246271629722124805451479882438722241750050802251467031,
    344914412722966490742687602207047824517848197774445971991,
    392703134010353690419497151952955553173971543300342614551,
    442801814292336695979753827308860939763981560864486197271,
    491932587163824484259772430847531945981954689409904940311,
    539538329902367491659794804590218217996289720434865867031]
  have h : ∀ i j : Fin 6, checkWalk (baseCheck false 0) 24
      (13+2*i.val) (12+2*j.val) (w.getD (i.val*6+j.val) 0) = true := by
    unfold w
    decide +kernel
  apply from_even
  intro a b ha hb ea eb
  unfold Hi at ha hb
  have t := h ⟨(a-14)/2,by omega⟩ ⟨(b-13)/2,by omega⟩
  dsimp only at t
  rw [show 13+2*((a-14)/2) = a-1 by omega,
    show 12+2*((b-13)/2) = b-1 by omega] at t
  exact path_of_data t (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem base32 : HighPaths 32 := by
  let w : List ℕ := [
    7291791803488846590794848191268594264192861111316335836832694943743993057041,
    8196493906310437200362282356148319203909734653009893795185874026131139464721,
    9046340441032195486920853640969021070917213190773161992161204510850053836561,
    10005827633473491666544951715086325512259493999256956139585630718643393204241,
    10855722671361951553903372320239692752841075090785480671504189927015360106001,
    11813181370983466577110453529495676880524975011755263745006808670366407331601,
    12709062393660751867485550202998564260267963144235881227119921813273642536721,
    13581926578912608231228754980619194209607344934994769174688058454358611070481,
    7272508511032258852663621159043023271246071975018127178300221038126312000531,
    8192973501216490731700557496056446576919031630283285540286671921460914752531,
    9088744797336563418638149176791440555619333919391408668818883135223729884691,
    10005662315498120525139720057145087645790357006120163339223604261245257587731,
    10867876649207762885971193859715619837103449696905836360498847581294862605331,
    11770860212968783225766845505447009006477067176788656165267725775871420664851,
    12671848637780921469983533688104904948756583066606763779009900352436120981011,
    13599470601507009417265659422169176953286532683433442889875654251735726492691,
    7291819435655795010902444187543819739678995918939307537094010867465902033941,
    8152411994171919211159590106281806606764829859159191415308902384400562396181,
    9046346885627756989121150628505021333560445065834685905236469992090294225941,
    9998615930512223279488925683471570395375869810863036703717999156756357777941,
    10867966854545011203977753802782622961994915127150821993762136331131968819221,
    11770784134316959167249961106596208060870109680091293073454273601927912627221,
    12709062393759098082121640586029044335732121062496701027668590656538075467541,
    13581926579030642688787280846420636246233642638949063893147200436521055685141,
    7272508349264728939146329919294413982180406928077130856979712042832509931031,
    8143439723927673622422933868043484603198753741995280221561174234724339419671,
    9067459784328452079630486414240291007430258075935506737734993987261696709911,
    9995268447368913308646885467690755365649053028734133761760438785096918111511,
    10878525691336543866049319126073481842699545896347613222631948894247754274071,
    11770942253759975927711109109220416888623370540117581798321524117774473169431,
    12708986799224171749934047581073959668508470238588124541255939167774932535831,
    13574803518793119729624852875481951906131582872958195751979167223366397070871,
    7291868208187879131830141014095045913939222111238226405955517057406834710041,
    8192973474261482040640043403334347565227755612586434262834754366968848649241,
    9094162101225657703020119463602443500211199958951113208004639876967226349081,
    9954630480753928745572084944298189590802233274127442114207395128435740773401,
    10906961371661820026108311150541551132994533825058453151368904346043535399961,
    11813187950888483927302155366769849121161374789925069666637234136634998721561,
    12693050128564928661527859649899000248209135127129224353737691577191506843161,
    13603073259488655192475676243626304365798347937031050267243719022438733515801,
    7249457002592910625807250686470672079346219413282805015994517410367691889691,
    8143612238836879867831701197547463108568778829699964306693985777762059951131,
    9046340440402793169492619620881605949323952409802909576681620996733232879131,
    9995267962726694737006791697689892993301144530457627548591023673696806575131,
    10899893847868663568412947348010849820136604231315346161089507240529669789211,
    11770942389304269512859501099686614238860469955233666760189914169593218599451,
    12698357462395110510585456976267213342716092777421501308200238550152509786651,
    13613605272388764413424725658671806436096374853560934599374027712359294175771,
    7272508350523548129572469338134579197217131052821397708378259482508774412061,
    8152446662251031489105341937368243850581146083036679206506047822114322648861,
    9076335133473505663413971395446651741380908988157691485745461391226766102301,
    10005661993981742818426614039203866955777768402955245513308665469338866945821,
    10910370510205934523680052388385206849996694741641315800264908076338713202461,
    11770784134936490145432712555669221942424867384422889496244079450884886499101,
    12709062396181242224595520728643866195203389613502911604094507224355917139741,
    13603128419644417865002479497973258708052434800389119412984355445480449445661,
    7249374048517088798650610486468900807700991000920559921971113861047216903711,
    8175291092698758426896984719359098378663462007919402376309684842781417018911,
    9088661625901132256004312997626803448258503968826263257328061537505979799071,
    9954623578907598301180778263376094050566032087041615360173343636507568967711,
    10868056550294129121178370047216042552923085781017892713677421603583557570591,
    11779625270120561293418170537212023719189282131578787904791402491616845107231,
    12679067406558090471377730022545967882524496246494487584286798751417792532511,
    13580159272378106263550448464541520747775905354751040950661177660065823068191]
  have h : ∀ i j : Fin 8, checkWalk (baseCheck false 0) 32
      (17+2*i.val) (16+2*j.val) (w.getD (i.val*8+j.val) 0) = true := by
    unfold w
    decide +kernel
  apply from_even
  intro a b ha hb ea eb
  unfold Hi at ha hb
  have t := h ⟨(a-18)/2,by omega⟩ ⟨(b-17)/2,by omega⟩
  dsimp only at t
  rw [show 17+2*((a-18)/2) = a-1 by omega,
    show 16+2*((b-17)/2) = b-1 by omega] at t
  exact path_of_data t (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle8 : Ring Edge 0 8 := by
  exact ring_of_data (alt := false) (R := 0) (N := 8) 0 7
    504691238985991168 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle10 : Ring Edge 0 10 := by
  exact ring_of_data (alt := false) (R := 0) (N := 10) 0 7
    33075445038186001336320 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle12 : Ring Edge 0 12 := by
  exact ring_of_data (alt := false) (R := 0) (N := 12) 0 2
    631073537678098561713309696 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle14 : Ring Edge 0 14 := by
  exact ring_of_data (alt := false) (R := 0) (N := 14) 0 13
    264226238733284819006301823108096 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle16 : Ring Edge 0 16 := by
  exact ring_of_data (alt := false) (R := 0) (N := 16) 0 8
    10660090006417702671699249016720723200 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle18 : Ring Edge 0 18 := by
  exact ring_of_data (alt := false) (R := 0) (N := 18) 0 4
    351191424220340561169427713165025608338688 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle20 : Ring Edge 0 20 := by
  exact ring_of_data (alt := false) (R := 0) (N := 20) 0 2
    11531055349179152759744501061699318466659159040 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle22 : Ring Edge 0 22 := by
  exact ring_of_data (alt := false) (R := 0) (N := 22) 0 2
    755699243363804955262615621579526535044168938162176 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle24 : Ring Edge 0 24 := by
  exact ring_of_data (alt := false) (R := 0) (N := 24) 0 2
    49525505613090321548090777379854344017288959493983966976 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle26 : Ring Edge 0 26 := by
  exact ring_of_data (alt := false) (R := 0) (N := 26) 0 7
    11324482406458784917431235067682504261223707292380433206215680 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle28 : Ring Edge 0 28 := by
  exact ring_of_data (alt := false) (R := 0) (N := 28) 0 19
    2003013032544788406375543948088754024539362801569097412810160805888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle30 : Ring Edge 0 30 := by
  exact ring_of_data (alt := false) (R := 0) (N := 30) 0 4
    27688824564449866413611213320351558493796531054264725202574877988034560 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle32 : Ring Edge 0 32 := by
  exact ring_of_data (alt := false) (R := 0) (N := 32) 0 2
    915344301127861356688520498755684129040741500818329294441968827918389349376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle34 : Ring Edge 0 34 := by
  exact ring_of_data (alt := false) (R := 0) (N := 34) 0 7
    207617952973358123043676609621050308753805062830858378610080731629140720104120576 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle36 : Ring Edge 0 36 := by
  exact ring_of_data (alt := false) (R := 0) (N := 36) 0 31
    60230504151178041770194295568597355356806876828863487491944342206765751603790851744000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle38 : Ring Edge 0 38 := by
  exact ring_of_data (alt := false) (R := 0) (N := 38) 0 2
    257646515842196482046894106327492334514899424621714974286152414872508617607150794354926848 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle40 : Ring Edge 0 40 := by
  exact ring_of_data (alt := false) (R := 0) (N := 40) 0 4
    33474626139734971573976847284022272581922492611081063501890652399378888549803184232372489299200 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle42 : Ring Edge 0 42 := by
  exact ring_of_data (alt := false) (R := 0) (N := 42) 0 4
    2193793100353768880422580636533221156406416187982194842683010199109035420874800134285300017773552896 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle44 : Ring Edge 0 44 := by
  exact ring_of_data (alt := false) (R := 0) (N := 44) 0 2
    72381660875971185995855117653356736108311735940341992847735977591388819910742014231841521007366964192256 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle46 : Ring Edge 0 46 := by
  exact ring_of_data (alt := false) (R := 0) (N := 46) 0 8
    18835214468864724501136910951997862643264805543756024916159027314491616919935416452596624888692291293216646400 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle48 : Ring Alt 24 48 := by
  exact ring_of_data (alt := true) (R := 24) (N := 48) 0 1
    25099498849188296375902664276825766939963026298567657216 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle50 : Ring Alt 24 50 := by
  exact ring_of_data (alt := true) (R := 24) (N := 50) 0 1
    1644920756551151276762448280645085455277044287328037676517120 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle52 : Ring Alt 24 52 := by
  exact ring_of_data (alt := true) (R := 24) (N := 52) 0 1
    106994881713226679216893915165828776047816060458703134828410701568 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle54 : Ring Alt 24 54 := by
  exact ring_of_data (alt := true) (R := 24) (N := 54) 0 1
    7281407052311469983857412588879519260195054469506974361294759904413440 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle56 : Ring Alt 24 56 := by
  exact ring_of_data (alt := true) (R := 24) (N := 56) 0 1
    498382492527333098068140283038703146169609786294479636460569161717290375936 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle58 : Ring Alt 24 58 := by
  exact ring_of_data (alt := true) (R := 24) (N := 58) 0 1
    31276991858301443412649096927785653964631954811786133820041282801758004855703296 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle60 : Ring Alt 24 60 := by
  exact ring_of_data (alt := true) (R := 24) (N := 60) 0 1
    2049768938429025846848407783191493992741222883683660982278569989284337042658147439360 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle62 : Ring Alt 24 62 := by
  exact ring_of_data (alt := true) (R := 24) (N := 62) 0 1
    145290295114014431283514710671667383322771904746902676792266785847441901087090494357771008 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle64 : Ring Alt 32 64 := by
  exact ring_of_data (alt := true) (R := 32) (N := 64) 0 3
    1403063512138781717185498787348405995342131588781256322920382474047825648896 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle66 : Ring Alt 32 66 := by
  exact ring_of_data (alt := true) (R := 32) (N := 66) 0 3
    91013084111499793180816115041541216977128298358075990615283513955907329512573696 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle68 : Ring Alt 32 68 := by
  exact ring_of_data (alt := true) (R := 32) (N := 68) 0 3
    5965640400211651601369056375020164234345967733617414182856261635491416189282025347840 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle70 : Ring Alt 32 70 := by
  exact ring_of_data (alt := true) (R := 32) (N := 70) 0 3
    389911313677607627803826096675670782834999182484199911210217648129926872505472119600712448 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle72 : Ring Alt 32 72 := by
  exact ring_of_data (alt := true) (R := 32) (N := 72) 0 3
    25817275677171089103889231036593643376936182716120586326871276327747937603713568960624621395200 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle74 : Ring Alt 32 74 := by
  exact ring_of_data (alt := true) (R := 32) (N := 74) 0 3
    1674705879257682381871397076290645687680964872527208336790825440433177734696226755187689854542290176 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle76 : Ring Alt 32 76 := by
  exact ring_of_data (alt := true) (R := 32) (N := 76) 0 3
    113393131269254479716751648703295422911890928231443994763079798288236239544224496764796252638532742159616 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle78 : Ring Alt 32 78 := by
  exact ring_of_data (alt := true) (R := 32) (N := 78) 0 3
    7192811754462998474403619677951276310188298636460365842697361567310809689658239749813874801748761407137783040 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle80 : Ring Alt 32 80 := by
  exact ring_of_data (alt := true) (R := 32) (N := 80) 0 3
    472637571559603465273197321623462790334584293711518902178088823628836430031749482868166074534019739760710278454528 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle82 : Ring Alt 32 82 := by
  exact ring_of_data (alt := true) (R := 32) (N := 82) 0 3
    30892582164472129867670086808164403116363237269390585748032884040184953730188976147834965898140645031090920204812819200 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle84 : Ring Alt 32 84 := by
  exact ring_of_data (alt := true) (R := 32) (N := 84) 0 3
    2091733674526484395820971006578574691027380486592317597892522654766555739169432854055949588321499713112089134703289594419456 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle86 : Ring Alt 32 86 := by
  exact ring_of_data (alt := true) (R := 32) (N := 86) 0 3
    138465506646713387472797289560625957800795164881650041423722473555910708337463401664027477625213065042616831333924196663469020416 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle88 : Ring Alt 32 88 := by
  exact ring_of_data (alt := true) (R := 32) (N := 88) 0 3
    9117108283715276833792809441824986481830201746907605488989206396218749237276651515811497364409984083983313705619658848288909409007360 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle90 : Ring Alt 32 90 := by
  exact ring_of_data (alt := true) (R := 32) (N := 90) 0 3
    574217056824823448556023199138696129112383490865659023911260113071567533546733975953731015303837663099977016511284173323135147643278211328 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle92 : Ring Alt 32 92 := by
  exact ring_of_data (alt := true) (R := 32) (N := 92) 0 3
    36970960024824486752154491532851074266050928562404930152747480097678873390309310995198297203441466173004783084392358444436733802210946436839680 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle94 : Ring Alt 32 94 := by
  exact ring_of_data (alt := true) (R := 32) (N := 94) 0 3
    2528702554875815382923139422838818410221278215128078538631958552205289117330257931272563314867122304581204808266680271572761124974238779959949015296 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle96 : Ring Alt 32 96 := by
  exact ring_of_data (alt := true) (R := 32) (N := 96) 0 3
    165727574771568225284043780853050780901610386297349989425126649101993887018656619451991045109542621883263453775974187641644614670378749166618221829954816 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle98 : Ring Alt 32 98 := by
  exact ring_of_data (alt := true) (R := 32) (N := 98) 0 3
    11023262812055004449745350228910624030872758103279125554707637589542940093915653143367715955109426483365848350318715739179633254731264104202695892116992311040 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle100 : Ring Alt 32 100 := by
  exact ring_of_data (alt := true) (R := 32) (N := 100) 0 3
    689037627846845343373269195551253390656653022948088036788839862296785220116082203591768314122177211632888168745175897839799168209854833800550581678984745702277888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle102 : Ring Alt 32 102 := by
  exact ring_of_data (alt := true) (R := 32) (N := 102) 0 3
    46884808094619101156667682960338955521148069766274171057816442883842057033108864027149437125143057669524877488058117659686716112335545824075740032897237914609059644160 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle104 : Ring Alt 32 104 := by
  exact ring_of_data (alt := true) (R := 32) (N := 104) 0 3
    2966500431124402461966259884759292865788233166001556433812068404832128453594548969453730250021040944763534098445048810251856115384161692860261199320677710169304069217861376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle106 : Ring Alt 32 106 := by
  exact ring_of_data (alt := true) (R := 32) (N := 106) 0 3
    191997259474131103844028692016888577404736493043477500261372031469794425088727879344769200652317438382860201109944524620696464685552735411031395833194012501913438934808403917056 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle108 : Ring Alt 32 108 := by
  exact ring_of_data (alt := true) (R := 32) (N := 108) 0 3
    13617566284494928657098794254985562414804612579955061549368805351396323586787601528127100386795433982251464852197529535991949780451002028008448339707585727212676017063505539899603200 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle110 : Ring Alt 32 110 := by
  exact ring_of_data (alt := true) (R := 32) (N := 110) 0 3
    892624276354859720018576394983599548139690540155908115123523028190994468886297142484308424450859449947439237417565527728638935872081085654331470474284073041518031863104253258289031166208 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle112 : Ring Alt 32 112 := by
  exact ring_of_data (alt := true) (R := 32) (N := 112) 0 3
    57238810539008008310796665101723570939432338077109676496728914360263529141408792495438314709255228172052584768512537213701706478037532008635435022346734891830483923235606773366240153912352000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle114 : Ring Alt 32 114 := by
  exact ring_of_data (alt := true) (R := 32) (N := 114) 0 3
    3850934513138930825147936317247086203164280747586924643444869097272138441248669759627740995361614240931463938158580695231371456666815823409630422335081949777614734824601875395743002721045861637376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle116 : Ring Alt 32 116 := by
  exact ring_of_data (alt := true) (R := 32) (N := 116) 0 3
    251260440509598678048790396938005696405408095509970838254364668751091956153255074321207470866569323259067241327078069789354845793197686423311531503330313372778219284644419513036813938528569549794450176 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle118 : Ring Alt 32 118 := by
  exact ring_of_data (alt := true) (R := 32) (N := 118) 0 3
    16231000370409499695425957161767038666667391324908393811913052329622997432962078618484917391621339914303058146702620797552025951709151071264617720275446877184840606757848666914686365971117124435709976648960 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle120 : Ring Alt 32 120 := by
  exact ring_of_data (alt := true) (R := 32) (N := 120) 0 3
    1097135179447592642705783742453479031013183981353703178335302654106842610834176350635624160544503077039302101964013212317965487610120857361327695020898412598012504981474224879856049628465398628899860685256400128 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle122 : Ring Alt 32 122 := by
  exact ring_of_data (alt := true) (R := 32) (N := 122) 0 3
    69040339668591536900742434248110412549844502721581109944706190880721859848740651399970494395662254609011546286234056357537381224588716166740488294600892956557758911461080165944919365378170587906008986913194305527040 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle124 : Ring Alt 32 124 := by
  exact ring_of_data (alt := true) (R := 32) (N := 124) 0 3
    4534924086456599133485618564566377528145662319763695319533717374190077621152410405872119057054623760536127724543347890083248562193055164784376782747241226476861821565912309756391872960440315222420220950545016126393948416 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle126 : Ring Alt 32 126 := by
  exact ring_of_data (alt := true) (R := 32) (N := 126) 0 3
    294365685243471646319223245531403850642983510307152699725533833521172359650667377289559078707960405170058620097258020993669557269615616757071088612961094236210163882869278619167675912211933004333806497380456930646056218270976 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle128 : Ring Alt 32 128 := by
  exact ring_of_data (alt := true) (R := 32) (N := 128) 0 3
    18578276512661473950448007703282266155976280987111135249051490698061867578740875766332372989702484121591684090743781192205474946713057258999097370162780327193774496278755524779844571672604853945202500183632941163412515051284993280 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle130 : Ring Alt 32 130 := by
  exact ring_of_data (alt := true) (R := 32) (N := 130) 0 3
    1220444770070684106264585928835190138894269922685504471078427891711765879275090491165942557804956032407476310066880622729946769329357615008181743465677951168087395265958624763788247541510389652483191923664160976664811232827800260058368 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle132 : Ring Alt 32 132 := by
  exact ring_of_data (alt := true) (R := 32) (N := 132) 0 3
    85493206351806702542598618189052365874747602458974119445246555628872772190460530045811613544714028592080272608508954983094550417781149491974303603301349827789045919012867143765023013919666412625521449517276404707180113229681328336828243200 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle134 : Ring Alt 32 134 := by
  exact ring_of_data (alt := true) (R := 32) (N := 134) 0 3
    5696656423005794159153871169048134196457346818765343803561398451982097940002061953452203280011903440010628900165549018228966472769833111398105930989321608800886321645195163169374268969177764548755102119971795327535228653149722562236788747934976 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cycle136 : Ring Alt 32 136 := by
  exact ring_of_data (alt := true) (R := 32) (N := 136) 0 3
    358484461027386682965652683312206424196119325786615785609453533444507979665396446873070421013264598681827618389861180436621439874612642252490068184279454804125721970336781003332083575263203198452598054395233091365735578128811534393627512624272645376 (by decide +kernel)

theorem cycles24 (k : ℕ) (hk : 24 ≤ k) (hl : k ≤ 31) : Ring Alt 24 (2*k) := by
  interval_cases k
  · exact cycle48
  · exact cycle50
  · exact cycle52
  · exact cycle54
  · exact cycle56
  · exact cycle58
  · exact cycle60
  · exact cycle62
theorem cycles32 (k : ℕ) (hk : 32 ≤ k) (hl : k ≤ 68) : Ring Alt 32 (2*k) := by
  interval_cases k
  · exact cycle64
  · exact cycle66
  · exact cycle68
  · exact cycle70
  · exact cycle72
  · exact cycle74
  · exact cycle76
  · exact cycle78
  · exact cycle80
  · exact cycle82
  · exact cycle84
  · exact cycle86
  · exact cycle88
  · exact cycle90
  · exact cycle92
  · exact cycle94
  · exact cycle96
  · exact cycle98
  · exact cycle100
  · exact cycle102
  · exact cycle104
  · exact cycle106
  · exact cycle108
  · exact cycle110
  · exact cycle112
  · exact cycle114
  · exact cycle116
  · exact cycle118
  · exact cycle120
  · exact cycle122
  · exact cycle124
  · exact cycle126
  · exact cycle128
  · exact cycle130
  · exact cycle132
  · exact cycle134
  · exact cycle136
end SumRing


namespace SumRing

theorem scale {N : ℕ} (hn : 138 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 46*p ≤ N ∧ N < 92*p := by
  by_cases h : N < 184
  · exact ⟨3, by decide, by decide, by omega, by omega⟩
  obtain ⟨p,hp,h1,h2⟩ := Nat.bertrand (N/92) (by omega)
  exact ⟨p,hp,by omega,by omega,by omega⟩

theorem layer {p a b : ℕ} (hp : 0 < p) (hab : a ≤ b) :
    ∃ u k : ℕ, a ≤ u ∧ u < a + 2*p ∧ b = u + 2*k*p := by
  refine ⟨a+(b-a)%(2*p), (b-a)/(2*p), by omega, ?_, ?_⟩
  · have := Nat.mod_lt (b-a) (show 0 < 2*p by omega)
    omega
  · rw [show 2*((b-a)/(2*p))*p = 2*p*((b-a)/(2*p)) by ring]
    have := Nat.mod_add_div (b-a) (2*p)
    omega

theorem dimensions {N p : ℕ} (hp : 2 < p) (lo : 46*p ≤ N) (hi : N < 92*p)
    (he : N%2 = 0) :
    ∃ R h : ℕ, 16*p ≤ R ∧ R < 18*p ∧ N = R + 2*h*p ∧ R%2 = 0 ∧ 15 ≤ h ∧ h ≤ 37 := by
  obtain ⟨R,h,hR,hR',e⟩ := layer (a := 16*p) (b := N) (show 0 < p by omega) (by omega)
  refine ⟨R,h,hR,by omega,e,?_,?_,?_⟩
  · rw [Nat.mul_assoc] at e
    omega
  · by_contra! h'
    have := Nat.mul_le_mul_right p (show 2*h ≤ 28 by omega)
    omega
  · by_contra! h'
    have := Nat.mul_le_mul_right p (show 76 ≤ 2*h by omega)
    omega

theorem smallGap :
    ∀ d : Fin 101, ∃ i : Fin 8, (d.val+i.val+1).Prime ∧ (d.val+i.val+1)%2 = 1 := by
  decide +kernel

theorem hooks_large {N R p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (hi : N < 92*p) (lo : 16*p ≤ R) (hr : R < 18*p) : Hooks R N := by
  intro z hz zn
  obtain ⟨u,d,hu,hb,he⟩ := layer (a := 0) (b := 2*z+R) hp.pos (by omega)
  have hd : d < 101 := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show 202 ≤ 2*d by omega)
    omega
  obtain ⟨i,ht,hodd⟩ := smallGap ⟨d,hd⟩
  let t := d+i.val+1
  change t.Prime at ht
  change t%2 = 1 at hodd
  have hl : 2*z+R < 2*(p*t) := by
    have h : 2*d*p+2*p ≤ 2*(p*t) := by
      rw [show 2*d*p+2*p = (2*d+2)*p by ring,show 2*(p*t) = (2*t)*p by ring]
      exact Nat.mul_le_mul_right p (by unfold t; omega)
    omega
  have hh : 2*(p*t) ≤ 2*z+2*R := by
    have h : 2*(p*t) ≤ 2*d*p+16*p := by
      rw [show 2*d*p+16*p = (2*d+16)*p by ring,show 2*(p*t) = (2*t)*p by ring]
      exact Nat.mul_le_mul_right p (by unfold t; omega)
    omega
  refine ⟨p*t-z, ⟨by omega,by omega⟩, edge_mul hp ht (by omega), ?_⟩
  have h : (p*t)%2=1 := by rw [Nat.mul_mod, hp.eq_two_or_odd.resolve_left (by omega), hodd]
  omega

theorem connector {p : ℕ} (hp : p.Prime) (hp' : 2 < p) :
    ∃ T, 38*p ≤ T ∧ T ≤ 58*p ∧ T%2 = 1 ∧ p.Coprime T ∧
      ∀ x y, x+y = T → Alt x y := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.bertrand p hp.ne_zero
  have aux : ∃ t : ℕ, t.Prime ∧ 2 < t ∧ p ≠ t ∧ 38*p ≤ t*q ∧ t*q ≤ 58*p := by
    by_cases h : p = 29 ∨ p = 41
    · by_cases h1 : 38*p ≤ 23*q
      · exact ⟨23,by decide,by decide,by omega, h1, by omega⟩
      by_cases h2 : 38*p ≤ 31*q
      · exact ⟨31,by decide,by decide,by omega,h2,by omega⟩
      exact ⟨43,by decide,by decide,by omega,by omega,by omega⟩
    by_cases h1 : 38*p ≤ 29*q
    · exact ⟨29,by decide,by decide,by omega,h1,by omega⟩
    exact ⟨41,by decide,by decide,by omega,by omega,by omega⟩
  obtain ⟨t,ht,ht',hne,hl,hh⟩ := aux
  have ho : (t*q)%2 = 1 := by
    rw [Nat.mul_mod, ht.eq_two_or_odd.resolve_left (by omega), hq.eq_two_or_odd.resolve_left (by omega)]
  refine ⟨t*q, hl, hh, ho, ((Nat.coprime_primes hp ht).mpr hne).mul_right
    ((Nat.coprime_primes hp hq).mpr (by omega)), ?_⟩
  intro x y he
  exact ⟨edge_mul ht hq he, by omega⟩

end SumRing


namespace SumRing

/-
The first vertex of path i is the unique even number in (R,R+2p]
whose residue is R+2+i*T modulo p. In particular the residues are
all different and the next first vertex has residue increased by T.
-/
theorem starts {R p T : ℕ} (hp : p.Prime) (hp' : 2 < p) (hr : R%2 = 0)
    (ht : T%2 = 1) (hcop : p.Coprime T) :
    ∃ X : ℕ → ℕ, X p = X 0 ∧
      (∀ i, R < X i ∧ X i ≤ R+2*p ∧ X i%2 = 0) ∧
      (∀ i, X i + T ≡ X (i+1) [MOD p]) ∧
      ∀ z, ∃ i < p, X i ≡ z [MOD p] := by
  let d := (T+p)/2
  have hd : 2*d = T+p := by
    have := hp.eq_two_or_odd
    unfold d
    omega
  let X := fun i => R+2+2*((i*d)%p)
  have mx (i : ℕ) : X i ≡ R+2+i*T [MOD p] := by
    calc
      X i ≡ R+2+2*(i*d) [MOD p] :=
        ((Nat.mod_modEq (i*d) p).mul_left 2).add_left (R+2)
      _ = R+2+i*T+i*p := by rw [show 2*(i*d) = i*(2*d) by ring,hd]; ring
      _ ≡ R+2+i*T [MOD p] := by simp [Nat.ModEq]
  refine ⟨X, by simp [X], ?_, ?_, ?_⟩
  · intro i
    have := Nat.mod_lt (i*d) hp.pos
    unfold X
    omega
  · intro i
    exact ((mx i).add_right T).trans (by
      rw [show R+2+i*T+T = R+2+(i+1)*T by ring]
      exact (mx (i+1)).symm)
  · let f : Fin p → Fin p := fun i => ⟨X i.val % p,Nat.mod_lt _ hp.pos⟩
    have inj : Function.Injective f := by
      intro i j he
      have hij : X i.val ≡ X j.val [MOD p] := congrArg Fin.val he
      have ha := (mx i.val).symm.trans (hij.trans (mx j.val))
      have hb := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (R+2)) ha
      exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hcop hb).eq_of_lt_of_lt i.isLt j.isLt)
    intro z
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨z%p,Nat.mod_lt z hp.pos⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

theorem unique_base {R p x y : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (xa : R < x) (xb : x ≤ R+2*p) (ya : R < y) (yb : y ≤ R+2*p)
    (hm : x ≡ y [MOD p]) (ho : x%2 = y%2) : x = y := by
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have aux (a b : ℕ) (h : a ≤ b) (hle : b < a+2*p)
      (h1 : a ≡ b [MOD p]) (h2 : a ≡ b [MOD 2]) : a = b := by
    have hd := cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp h2)
      ((Nat.modEq_iff_dvd' h).mp h1)
    by_contra he
    have := Nat.le_of_dvd (by omega) hd
    omega
  rcases le_total x y with h|h
  · exact aux x y h (by omega) hm ho
  · exact (aux y x h (by omega) hm.symm ho.symm).symm

theorem ends {R p T X X' : ℕ} (hp : p.Prime)
    (lo : 16*p ≤ R) (hi : R < 18*p) (tl : 38*p ≤ T) (th : T ≤ 58*p)
    (ht : T%2 = 1) (hx : R < X) (hu : X ≤ R+2*p) (he : X%2 = 0)
    (hx' : R < X') (hu' : X' ≤ R+2*p) (he' : X'%2 = 0)
    (hm : X+T ≡ X' [MOD p]) :
    ∃ Y j c : ℕ, R < Y ∧ Y ≤ R+2*p ∧ Y%2 = 1 ∧
      T-X' = Y+2*j*p ∧ j < 13 ∧ X+Y = p*c ∧ 32 < c ∧ c < 40 ∧ c%2 = 1 := by
  obtain ⟨Y,j,ya,yb,hy⟩ := layer (a := R+1) (b := T-X') hp.pos (by omega)
  have yodd : Y%2 = 1 := by rw [Nat.mul_assoc] at hy; omega
  have hj : j < 13 := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show 26 ≤ 2*j by omega)
    omega
  have hd : p ∣ X+Y := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left p (2*j))).mpr
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (Nat.ModEq.refl X') (by
      rw [show X+Y+2*j*p+X' = X+T by omega, zero_add]
      exact hm))
  obtain ⟨c,hc⟩ := hd
  refine ⟨Y,j,c,by omega,by omega,yodd,hy,hj,hc,?_,?_,?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 32] at this
    omega
  · by_contra! h
    have := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 40] at this
    omega
  · have h : (p*c)%2 = 1 := by omega
    rw [Nat.mul_mod] at h
    by_contra hn
    rw [show c%2 = 0 by omega, mul_zero] at h
    contradiction

end SumRing


namespace SumRing

def liftNode (X Y p i : ℕ) := (if i%2 = 0 then X else Y) + 2*(i/2)*p

theorem liftPath {X Y p c h j : ℕ} (hp : p.Prime) (he : X%2=0) (ho : Y%2=1)
    (hs : X+Y = p*c) (w : GridPath c h j) :
    ∃ l : List ℕ, l.length = 2*h ∧ Walk Alt X (Y+2*j*p) l ∧
      ∀ z, z ∈ l ↔ ∃ k < h, z = X+2*k*p ∨ z = Y+2*k*p := by
  obtain ⟨s,hl,hm,hw⟩ := w
  have adj (a b : ℕ) (hg : grid c a b) : Alt (liftNode X Y p a) (liftNode X Y p b) := by
    obtain ⟨hne,hq⟩ := hg
    constructor
    · apply edge_mul hp hq
      unfold liftNode
      rw [show p*(c+2*(a/2+b/2)) = p*c+2*(a/2)*p+2*(b/2)*p by ring, ← hs]
      split_ifs <;> omega
    · unfold liftNode
      rw [Nat.mul_assoc, Nat.mul_assoc 2 (b/2)]
      split_ifs <;> omega
  have hx : liftNode X Y p 0 = X := by simp [liftNode]
  have hy : liftNode X Y p (2*j+1) = Y+2*j*p := by
    simp only [liftNode,if_neg (show (2*j+1)%2 ≠ 0 by omega),show (2*j+1)/2=j by omega]
  refine ⟨s.map (liftNode X Y p),by simpa using hl,?_,?_⟩
  · simpa only [hx,hy] using walk_map _ adj hw
  · intro z
    simp only [List.mem_map,hm]
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨a/2,by omega,?_⟩
      unfold liftNode
      split <;> simp
    · rintro ⟨k,hk,rfl|rfl⟩
      · exact ⟨2*k,by omega,by simp [liftNode]⟩
      · exact ⟨2*k+1,by omega,by
          simp only [liftNode,if_neg (show (2*k+1)%2 ≠ 0 by omega),show (2*k+1)/2=k by omega]⟩

theorem sequence_paths {X Z : ℕ → ℕ} {l : ℕ → List ℕ} {h : ℕ}
    (hl : ∀ i, (l i).length = 2*h) (hw : ∀ i, Walk Alt (X i) (Z i) (l i))
    (he : ∀ i, Alt (Z i) (X (i+1))) (k : ℕ) (hk : 0 < k) :
    ∃ s : List ℕ, s.length = k*(2*h) ∧ Walk Alt (X 0) (Z (k-1)) s ∧
      ∀ z, z ∈ s ↔ ∃ i < k, z ∈ l i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      exact ⟨l 0,by simp [hl],hw 0,fun z => by simp⟩
    obtain ⟨s,hs,ws,ms⟩ := ih (by omega)
    have e : Alt (Z (k-1)) (X k) := by simpa only [show k-1+1=k by omega] using he (k-1)
    refine ⟨s++l k,by rw [List.length_append,hs,hl,Nat.succ_mul k],ws.join (hw k) e,?_⟩
    intro z
    rw [List.mem_append,ms]
    constructor
    · rintro (⟨i,hi,hm⟩|hm)
      · exact ⟨i,by omega,hm⟩
      · exact ⟨k,by omega,hm⟩
    · rintro ⟨i,hi,hm⟩
      by_cases e' : i = k
      · exact .inr (e' ▸ hm)
      · exact .inl ⟨i,by omega,hm⟩

theorem covers {X Y : ℕ → ℕ} {R p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (bx : ∀ i, R < X i ∧ X i ≤ R+2*p ∧ X i%2 = 0)
    (by' : ∀ i, R < Y i ∧ Y i ≤ R+2*p ∧ Y i%2 = 1)
    (hd : ∀ i, p ∣ X i + Y i)
    (sur : ∀ z, ∃ i < p, X i ≡ z [MOD p])
    (z : ℕ) (hz : R < z) (hz' : z ≤ R+2*p) :
    ∃ i < p, z = X i ∨ z = Y i := by
  by_cases he : z%2 = 0
  · obtain ⟨i,hi,hm⟩ := sur z
    obtain ⟨ha,hb,hc⟩ := bx i
    exact ⟨i,hi,.inl (unique_base hp hp' hz hz' ha hb hm.symm (by omega))⟩
  · obtain ⟨i,hi,hm⟩ := sur (p-z%p)
    obtain ⟨ha,hb,hc⟩ := by' i
    have hd' : X i + z ≡ 0 [MOD p] := by
      have hm' := hm.add (Nat.mod_modEq z p).symm
      have := Nat.mod_lt z hp.pos
      rw [show p-z%p+z%p=p by omega] at hm'
      exact hm'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
    have hh := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (X i))
      (hd'.trans (Nat.modEq_zero_iff_dvd.mpr (hd i)).symm)
    exact ⟨i,hi,.inr (unique_base hp hp' hz hz' ha hb hh (by omega))⟩

end SumRing


namespace SumRing

/-
Each path uses h pairs of vertices. Consecutive vertices inside a path
have sum p times a prime, and the sum at every join is T.
-/
theorem outer_cycle {R N p h : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (lo : 16*p ≤ R) (hi : R < 18*p) (hn : N = R + 2*h*p) (hr : R%2 = 0)
    (hlo : 15 ≤ h) (hhi : h ≤ 37) : Ring Alt R N := by
  obtain ⟨T,tl,th,ht,hcop,alt⟩ := connector hp hp'
  obtain ⟨X,xe,bx,mx,sur⟩ := starts hp hp' hr ht hcop
  have paths (i : ℕ) :
      ∃ (Y : ℕ) (l : List ℕ), (R < Y ∧ Y ≤ R+2*p ∧ Y%2=1) ∧ p ∣ X i + Y ∧
        l.length = 2*h ∧ Walk Alt (X i) (T-X (i+1)) l ∧
        ∀ z, z ∈ l ↔ ∃ k < h, z = X i+2*k*p ∨ z = Y+2*k*p := by
    obtain ⟨a,b,e⟩ := bx i
    obtain ⟨a',b',e'⟩ := bx (i+1)
    obtain ⟨Y,j,c,ya,yb,ye,hy,hj,hs,cl,ch,co⟩ :=
      ends hp lo hi tl th ht a b e a' b' e' (mx i)
    obtain ⟨l,hl,hw,hm⟩ := liftPath hp e ye hs (grids c h j cl ch co hlo hhi hj)
    rw [hy]
    exact ⟨Y,l,⟨ya,yb,ye⟩,⟨c,hs⟩,hl,hw,hm⟩
  choose Y l by' hd hl hw hm using paths
  have link (i : ℕ) : Alt (T-X (i+1)) (X (i+1)) := by
    have := bx (i+1)
    exact alt _ _ (by omega)
  obtain ⟨s,hs,ws,ms⟩ := sequence_paths hl hw link p hp.pos
  have wrap := link (p-1)
  rw [show p-1+1=p by omega,xe] at wrap ws
  refine ⟨_,_,s,⟨?_,?_⟩,ws,wrap⟩
  · rw [hs,hn,Nat.add_sub_cancel_left,Nat.mul_comm]
  · intro z
    rw [ms]
    constructor
    · rintro ⟨i,_,hz⟩
      obtain ⟨k,hk,hz'⟩ := (hm i z).mp hz
      have hx := bx i
      have hy := by' i
      have hb := Nat.mul_le_mul_right p (show 2*k+2 ≤ 2*h by omega)
      rw [Nat.add_mul] at hb
      omega
    · rintro ⟨hz,hz'⟩
      obtain ⟨u,k,ua,ub,he⟩ := layer (a := R+1) (b := z) hp.pos hz
      have hk : k < h := by
        by_contra! h'
        have := Nat.mul_le_mul_right p (show 2*h ≤ 2*k by omega)
        omega
      obtain ⟨i,hi',hu⟩ := covers hp hp' bx by' hd sur u (by omega) (by omega)
      exact ⟨i,hi',(hm i z).mpr ⟨k,hk,by omega⟩⟩

theorem induction_step {R N : ℕ} (hr : 2*R ≤ N) (outer : Ring Alt R N)
    (h : Hooks R N) (ih : HighPaths R) : HighPaths N ∧ Ring Edge 0 N :=
  ⟨extend_paths hr outer h ih,merge (by omega) outer h ih⟩

theorem build_all (k : ℕ) (hk : 24 ≤ k) : HighPaths (2*k) ∧ Ring Edge 0 (2*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : k ≤ 31
    · exact induction_step (by omega) (cycles24 k hk hs)
        (fun z hz h => h24 z hz (by omega)) base24
    by_cases hm : k ≤ 68
    · exact induction_step (by omega) (cycles32 k (by omega) hm)
        (fun z hz h => h32 z hz (by omega)) base32
    obtain ⟨p,hp,hp',hl,hu⟩ := scale (N := 2*k) (by omega)
    obtain ⟨R,h,lo,hi,hn,hr,hlo,hhi⟩ := dimensions hp' hl hu (by omega)
    have sub := (ih (R/2) (by omega) (by omega)).1
    rw [show 2*(R/2) = R by omega] at sub
    exact induction_step (by omega) (outer_cycle hp hp' lo hi hn hr hlo hhi)
      (hooks_large hp hp' hu lo hi) sub

end SumRing


theorem result1 : OMA.R_oeis_a253202_R1.H1 := by
  intro n hn he _
  apply SumRing.extract (by omega)
  by_cases h : 24 ≤ n
  · exact (SumRing.build_all n h).2
  have cases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SumRing.cycle8
  · exact SumRing.cycle12
  · exact SumRing.cycle16
  · exact SumRing.cycle20
  · exact SumRing.cycle24
  · exact SumRing.cycle28
  · exact SumRing.cycle32
  · exact SumRing.cycle36
  · exact SumRing.cycle40
  · exact SumRing.cycle44

theorem result2 : OMA.R_oeis_a253202_R1.H2 := by
  intro n hn he _
  apply SumRing.extract (by omega)
  by_cases h : 24 ≤ n
  · exact (SumRing.build_all n h).2
  have cases : n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SumRing.cycle10
  · exact SumRing.cycle14
  · exact SumRing.cycle18
  · exact SumRing.cycle22
  · exact SumRing.cycle26
  · exact SumRing.cycle30
  · exact SumRing.cycle34
  · exact SumRing.cycle38
  · exact SumRing.cycle42
  · exact SumRing.cycle46

theorem OMA.solution : type_of% @OMA.S_oeis_a253202.main := OMA.R_oeis_a253202_R1.main result1 result2
