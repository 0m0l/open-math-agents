import OMAStatements.S_wp_unfriendly_partition_conjecture
import Mathlib

/-!
# Unfriendly partition conjecture: a countable graph with no unfriendly partition

Source: https://github.com/junlegoh/unfriendly-partition-lean/tree/3818498efd6816c3efdb544faa61a55d79fced04
by Jun Le Goh (using OpenAI Codex), Palomar Registry entry PALOMAR-2026-12-05-000063.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).

This file was modified from the source. The eleven modules DirectTest/Unfriendly, Graph, Regions,
Charts, Structure, Counts, Controls, Terminal, Switch, Cells and Final are concatenated in dependency
order; the module and public-import syntax is removed; the local tactic macros bank_simp, check_chart
and sizes are expanded inline; the local propDecidable attribute line is dropped (open Classical
stays); ite_eq_left and ite_eq_right are renamed to if_pos and if_neg for the pinned Mathlib; a short
bridge at the end shows that the vertex type is infinite and applies the counterexample to the
statement below.

Construction (from the source README): a triangular array of finite gadgets. Column i has a test
whose answer is forced by any unfriendly colouring; row i has finitely many terminal vertices of
infinite degree joined to the test and to every cell of the row. Under an unfriendly colouring,
column i answers yes exactly when every later column answers no, and no Boolean sequence obeys that
rule.
-/

-- ===== from DirectTest/Unfriendly.lean =====
section

/-! Local unfriendly inequalities on an ordinary simple graph. A chart
transports the actual cardinal inequality to a finite majority calculation. -/
namespace DirectTest

open scoped BigOperators

def UnfriendlyAt {V : Type} (G : SimpleGraph V) (c : V → Bool) (v : V) : Prop :=
  Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
    Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}

def tally {I : Type} [Fintype I] (f : I → Bool) (b : Bool) : Nat :=
  ∑ i, if f i = b then 1 else 0

theorem chart_minority {V I : Type} [Fintype I] (G : SimpleGraph V)
    (c : V → Bool) (v : V) (f : I → V)
    (hinj : Function.Injective f) (covers : ∀ w, G.Adj v w ↔ ∃ i, f i = w)
    (h : UnfriendlyAt G c v) :
    tally (fun i => c (f i)) (c v) ≤ tally (fun i => c (f i)) (!(c v)) := by
  classical
  have card (b : Bool) : Cardinal.mk {w : V // G.Adj v w ∧ c w = b} =
      (tally (fun i => c (f i)) b : Cardinal) := by
    let e : {i : I // c (f i) = b} → {w : V // G.Adj v w ∧ c w = b} :=
      fun i => ⟨f i.val, (covers _).2 ⟨_,rfl⟩, i.property⟩
    have hbij : Function.Bijective e := by
      constructor
      · intro i j eq; exact Subtype.ext (hinj (congrArg Subtype.val eq))
      · rintro ⟨w,hw,hc⟩
        obtain ⟨i,rfl⟩ := (covers w).1 hw
        exact ⟨⟨i,hc⟩, rfl⟩
    rw [← Cardinal.mk_congr (Equiv.ofBijective e hbij), Cardinal.mk_fintype]
    congr 1
    simp [Fintype.card_subtype, tally, Finset.sum_boole]
  have neq (x y : Bool) : (x ≠ y) = (x = !y) := by cases x <;> cases y <;> decide
  unfold UnfriendlyAt at h
  simp only [neq, card, Nat.cast_le] at h
  exact h

end DirectTest

end

-- ===== from DirectTest/Graph.lean =====
section

/-! The direct terminal test with two matched test halves. Column and row
indices start at zero. The Boolean on a reference or a test means primed;
the Boolean on a voter distinguishes V from U. The other Boolean on a test
distinguishes B from A. -/
namespace DirectTest
open scoped BigOperators

structure Shape where
  outputs : Nat
  leaves : Nat
  deriving DecidableEq

def Shape.size (c : Shape) := c.outputs * (c.leaves+1)
def scaleOf (k : Nat) (cells : Nat → Shape) := (∑ i ∈ Finset.range k, (cells i).size) + 1

def column : Nat → Nat → Shape
  | 0 => fun _ => ⟨0,0⟩
  | k+1 => fun i =>
    if i = k then
      let m := scaleOf k (column k)
      ⟨5*m, 6*m+1⟩
    else if i < k then
      let d := ((column k) i).size
      ⟨d+1, 2*d+1⟩
    else ⟨0,0⟩

def m (k : Nat) := scaleOf k (column k)
abbrev cell (i k : Nat) := column k i
abbrev d (i k : Nat) := (cell i k).size

@[simp] theorem first (i : Nat) : cell i (i+1) = ⟨5*m i,6*m i+1⟩ := by simp [cell,column,m]
theorem next {i k} (h : i < k) : cell i (k+1) = ⟨d i k+1,2*d i k+1⟩ := by
  simp [cell,column,Nat.ne_of_lt h,h,d]
theorem scale_pos (k) : 0 < m k := Nat.zero_lt_succ _
theorem total_voters (k) : (∑ i ∈ Finset.range k, d i k) + 1 = m k := rfl

/-- A star is split into its singleton centre and its own independent set of
leaves. Every edge rule below is consequently an ordinary complete join. -/
inductive Bank
  | terminal (k : Nat)
  | ref (k : Nat) (prime : Bool)
  | test (k : Nat) (prime half : Bool)
  | voter (i k : Nat) (prime : Bool)
  | star (i k p : Nat) (leaf : Bool)
  deriving DecidableEq

def size : Bank → Nat
  | .terminal k => 8*m k
  | .ref k prime => (if prime then 6 else 4)*m k
  | .test k prime _ => (if prime then 3 else 2)*m k
  | .voter i k _ => if i < k then d i k else 0
  | .star i k p leaf =>
    if i < k ∧ p < (cell i k).outputs then (if leaf then (cell i k).leaves else 1) else 0

abbrev Vertex := Σ g : Bank, Fin (size g)

/-- Each edge is specified in just one direction. The star index p is used
on the output--reader join, and ignored on complete joins to whole cells. -/
def link : Bank → Bank → Prop
  | .terminal i, .test k false _ => i = k
  | .terminal i, .star j _ _ true => i = j
  | .ref i true, .ref k false => i = k
  | .ref i false, .test k false _ => i = k
  | .test i false a, .test k true b => i = k ∧ a = b
  | .voter _ k a, .ref j b => k = j ∧ a = b
  | .voter _ k a, .test j b _ => k = j ∧ a = b
  | .ref j true, .star i k _ false => i = j ∧ k = j+1
  | .voter i k _, .star j l _ leaf => i = j ∧ (k = l ∨ (l = k+1 ∧ leaf = false))
  | .star i k p false, .star j l q true => i = j ∧ k = l ∧ p = q
  | _, _ => False

def near (a b : Bank) := link a b ∨ link b a

theorem no_self (g : Bank) : ¬ link g g := by
  cases g with
  | ref k b => cases b <;> exact id
  | test k b j => cases b <;> exact id
  | star i k p b => cases b <;> exact id
  | terminal => exact id
  | voter => exact id

def graph : SimpleGraph Vertex where
  Adj v w := near v.1 w.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v h => h.elim (no_self v.1) (no_self v.1)⟩

instance : Countable Bank := by
  let f : Nat ⊕ (Nat × Bool) ⊕ (Nat × Bool × Bool) ⊕
      (Nat × Nat × Bool) ⊕ (Nat × Nat × Nat × Bool) → Bank
    | .inl k => .terminal k
    | .inr (.inl (k,b)) => .ref k b
    | .inr (.inr (.inl (k,b,j))) => .test k b j
    | .inr (.inr (.inr (.inl (i,k,b)))) => .voter i k b
    | .inr (.inr (.inr (.inr (i,k,p,b)))) => .star i k p b
  have onto : Function.Surjective f := by
    intro g
    cases g with
    | terminal k => exact ⟨.inl k,rfl⟩
    | ref k b => exact ⟨.inr (.inl (k,b)),rfl⟩
    | test k b j => exact ⟨.inr (.inr (.inl (k,b,j))),rfl⟩
    | voter i k b => exact ⟨.inr (.inr (.inr (.inl (i,k,b)))),rfl⟩
    | star i k p b => exact ⟨.inr (.inr (.inr (.inr (i,k,p,b)))),rfl⟩
  exact onto.countable

theorem countable_vertices : Countable Vertex := inferInstance

/-- The numerical labels in columns 0, 1, 2 of the three-column diagram. -/
example : m 0 = 1 ∧ m 1 = 41 ∧ m 2 = 54203 := by decide

end DirectTest

end

-- ===== from DirectTest/Regions.lean =====
section
namespace DirectTest
open scoped BigOperators
noncomputable section
open Classical

abbrev Bag := Multiset Vertex

/-- All vertices of a finite collection of banks, with no repetitions. -/
def fibre (g : Bank) : Finset Vertex :=
  Finset.univ.map ⟨Sigma.mk g, fun _ _ h => by cases h; rfl⟩
@[simp] theorem mem_fibre (v : Vertex) (g) : v ∈ fibre g ↔ v.1 = g := by
  rcases v with ⟨a,j⟩
  constructor
  · intro h; obtain ⟨i,_,e⟩ := Finset.mem_map.mp h; exact (congrArg Sigma.fst e).symm
  · rintro rfl; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
@[simp] theorem card_fibre (g) : (fibre g).card = size g := by simp [fibre]

def collect (s : Finset Bank) : Finset Vertex := s.biUnion fibre
@[simp] theorem mem_collect (v : Vertex) (s) : v ∈ collect s ↔ v.1 ∈ s := by
  simp [collect]
@[simp] theorem card_collect (s : Finset Bank) :
    (collect s).card = ∑ g ∈ s, size g := by
  unfold collect
  rw [Finset.card_biUnion]
  · simp
  · intro a _ b _ ne
    exact Finset.disjoint_left.mpr fun v h j => ne ((mem_fibre v a).mp h |>.symm.trans ((mem_fibre v b).mp j))

def one (g : Bank) : Bag := (fibre g).val
def rowBanks (k : Nat) (b : Bool) :=
  (Finset.range k).image (fun i => Bank.voter i k b)
def starBanks (i k : Nat) (b : Bool) :=
  (Finset.range (cell i k).outputs).image (fun p => Bank.star i k p b)
def users (k : Nat) (b : Bool) : Bag := (collect (rowBanks k b)).val
def stars (i k : Nat) (b : Bool) : Bag := (collect (starBanks i k b)).val
def whole (i k : Nat) : Bag := stars i k false + stars i k true
def tests (k : Nat) (prime : Bool) : Bag :=
  one (.test k prime false) + one (.test k prime true)
def switches (i k : Nat) : Bag := one (.voter i k false) + one (.voter i k true)

@[simp] theorem card_one (g) : Multiset.card (one g) = size g := card_fibre g
@[simp] theorem card_users (k b) : Multiset.card (users k b) + 1 = m k := by
  change (collect _).card + 1 = _
  rw [card_collect, rowBanks, Finset.sum_image]
  · apply Eq.trans _ (total_voters k)
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [size,Finset.mem_range.mp hi]
  · intro a _ b _ h; injection h
@[simp] theorem card_stars {i k} (h : i < k) (b : Bool) :
    Multiset.card (stars i k b) = (cell i k).outputs * (if b then (cell i k).leaves else 1) := by
  change (collect _).card = _
  rw [card_collect, starBanks, Finset.sum_image]
  · calc
      _ = ∑ _p ∈ Finset.range (cell i k).outputs, (if b then (cell i k).leaves else 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [size,h,Finset.mem_range.mp hp]
      _ = _ := by simp
  · intro a _ b _ h; injection h

@[simp] theorem card_whole {i k} (h : i < k) : Multiset.card (whole i k) = d i k := by
  simp [whole,card_stars h,d,Shape.size,Nat.mul_add,Nat.add_comm]

def Mono (c : Vertex → Bool) (n : Bag) (b : Bool) := ∀ v ∈ n, c v = b
theorem mono_add {c X Y b} : Mono c (X+Y) b ↔ Mono c X b ∧ Mono c Y b := by
  simp [Mono, or_imp, forall_and]

/-- Unfriendly at every vertex of the actual countable graph. -/
abbrev Good (c : Vertex → Bool) := ∀ v, UnfriendlyAt graph c v

/-- An exact neighbourhood multiset for every vertex of a bank. -/
structure Chart (g : Bank) (n : Bag) : Prop where
  nodup : n.Nodup
  mem : ∀ v : Vertex, v ∈ n ↔ near g v.1

def votes (c : Vertex → Bool) (b : Bool) (s : Bag) : Nat :=
  Multiset.card (s.filter (fun v => c v = b))

def margin (c : Vertex → Bool) (b : Bool) (n : Bag) : Int :=
  (votes c b n : Int) - votes c (!b) n

theorem votes_total (c b s) : votes c b s + votes c (!b) s = Multiset.card s := by
  have hn : (fun v => c v = !b) = (fun v => ¬c v = b) := by
    funext v; apply propext; cases b <;> cases c v <;> decide
  unfold votes
  simp_rw [hn]
  rw [← Multiset.card_add, Multiset.filter_add_not]
@[simp] theorem margin_add (c b X Y) :
    margin c b (X+Y) = margin c b X + margin c b Y := by
  simp [margin,votes,Multiset.filter_add]; ring
@[simp] theorem margin_neg (c b n) : margin c (!b) n = -margin c b n := by
  simp [margin]
theorem margin_bounds (c b n) : -(Multiset.card n : Int) ≤ margin c b n ∧ margin c b n ≤ Multiset.card n := by
  have t : (votes c b n : Int) + votes c (!b) n = Multiset.card n := by exact_mod_cast votes_total c b n
  unfold margin; constructor <;> linarith [Int.natCast_nonneg (votes c b n), Int.natCast_nonneg (votes c (!b) n)]
theorem margin_mono {c b n} (h : Mono c n b) : margin c b n = Multiset.card n := by
  have eq : n.filter (fun v => c v = b) = n := Multiset.filter_eq_self.mpr h
  have z := votes_total c b n
  have p : votes c b n = Multiset.card n := congrArg Multiset.card eq
  rw [p] at z
  have hz : votes c (!b) n = 0 := by linarith
  simp [margin,p,hz]

theorem Chart.minority {g n} (h : Chart g n) {c} (good : Good c)
    (v : Vertex) (hv : v.1 = g) : margin c (c v) n ≤ 0 := by
  let s : Finset Vertex := ⟨n,h.nodup⟩
  have cover : ∀ w, graph.Adj v w ↔ ∃ j : ↥s, j.val = w := by
    intro w
    rw [show graph.Adj v w ↔ near g w.1 from hv ▸ Iff.rfl, ← h.mem]
    exact ⟨fun hw => ⟨⟨w,hw⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.property⟩
  have hm := chart_minority graph c v (fun j : ↥s => j.val) Subtype.coe_injective cover (good v)
  have count (b : Bool) : tally (fun j : ↥s => c j.val) b = votes c b n := by
    change _ = (s.filter (fun w => c w = b)).card
    unfold tally
    calc
      _ = ∑ w ∈ s, (if c w = b then 1 else 0 : Nat) := Finset.sum_attach s _
      _ = _ := by simp [Finset.sum_boole]
  rw [count,count] at hm
  unfold margin; exact sub_nonpos.mpr (by exact_mod_cast hm)

theorem Chart.force {g n c b} (h : Chart g n) (good : Good c)
    (pos : 0 < margin c b n) : Mono c (one g) (!b) := by
  intro v hv
  have hh := h.minority good v ((mem_fibre v g).1 hv)
  by_contra ne
  have eq : c v = b := by cases b <;> cases he : c v <;> simp_all
  rw [eq] at hh; exact (not_lt_of_ge hh) pos

theorem Chart.odd {g n c} (h : Chart g n) (good : Good c) (q : Nat)
    (hn : Multiset.card n = q+q+1) : ∃ b, Mono c (one g) b := by
  have z := votes_total c true n
  have ne : votes c true n ≠ votes c false n := by
    intro eq
    change votes c true n + votes c false n = _ at z
    rw [eq,hn] at z
    omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨_,h.force (b:=false) good (by unfold margin; apply sub_pos.mpr; exact_mod_cast lt)⟩
  · exact ⟨_,h.force (b:=true) good (by unfold margin; apply sub_pos.mpr; exact_mod_cast gt)⟩

end
end DirectTest

end

-- ===== from DirectTest/Charts.lean =====
section
namespace DirectTest
noncomputable section
open Classical

private theorem memOne (v : Vertex) (g) : v ∈ one g ↔ v.1 = g := mem_fibre v g
private theorem memUsers (v : Vertex) (k b) :
    v ∈ users k b ↔ ∃ i < k, Bank.voter i k b = v.1 := by
  change v ∈ collect _ ↔ _
  simp [rowBanks]
private theorem memStars (v : Vertex) (i k b) :
    v ∈ stars i k b ↔ ∃ p < (cell i k).outputs, Bank.star i k p b = v.1 := by
  change v ∈ collect _ ↔ _
  simp [starBanks]
private theorem ndOne (g) : (one g).Nodup := (fibre g).nodup
private theorem ndUsers (k b) : (users k b).Nodup := (collect _).nodup
private theorem ndStars (i k b) : (stars i k b).Nodup := (collect _).nodup

/-- Empty banks have no representatives in the vertex type. -/
private def Valid : Bank → Prop
  | .voter i k _ => i < k
  | .star i k p _ => i < k ∧ p < (cell i k).outputs
  | _ => True
private theorem valid (v : Vertex) : Valid v.1 := by
  obtain ⟨g,j⟩ := v
  cases g with
  | voter i k b =>
    change i < k
    by_contra h
    exact Nat.not_lt_zero j.val (by simpa [size,h] using j.isLt)
  | star i k p b =>
    change i < k ∧ p < (cell i k).outputs
    by_contra h
    exact Nat.not_lt_zero j.val (by simpa [size,h] using j.isLt)
  | _ => trivial

-- All bank neighbourhoods below are disjoint unions. The checks reduce to
-- comparing constructors, column numbers, the half bit, and the owner index.

theorem refPrimeChart (k) : Chart (.ref k true)
    (stars k (k+1) false + one (.ref k false) + users k true) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem refChart (k) : Chart (.ref k false)
    (one (.ref k true) + tests k false + users k false) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem testChart (k b) : Chart (.test k false b)
    (one (.terminal k) + one (.ref k false) + one (.test k true b) + users k false) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem partnerChart (k b) : Chart (.test k true b)
    (one (.test k false b) + users k true) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem voterChart {i k} (hi : i < k) (b) : Chart (.voter i k b)
    (whole i k + stars i (k+1) false + one (.ref k b) + tests k b) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem readerChart {i k p} (_hi : i < k) : Chart (.star i k p true)
    (one (.terminal i) + one (.star i k p false) + switches i k) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem firstOutputChart (i p) : Chart (.star i (i+1) p false)
    (one (.ref i true) + one (.star i (i+1) p true) + switches i (i+1)) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

theorem nextOutputChart {i k} (hi : i < k) (p) : Chart (.star i (k+1) p false)
    (switches i k + one (.star i (k+1) p true) + switches i (k+1)) := by
  constructor
  · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
      true_and,and_true,Multiset.disjoint_left]
    repeat' apply And.intro
    all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))
  · intro v; have ok := valid v
    rcases v with ⟨g,j⟩; cases g <;>
      simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
      (repeat' cases_type Bool) <;> (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith))

end
end DirectTest

end

-- ===== from DirectTest/Structure.lean =====
section

/-! The countable direct-test construction. The finite neighbourhoods are
listed in DirectTest.Charts. Terminals are shared by the entire row. -/
namespace DirectTest

theorem terminal_neighbours (i : Nat) (v : Vertex) :
    near (.terminal i) v.1 ↔
      (∃ b, v.1 = .test i false b) ∨
      (∃ k p, i < k ∧ p < (cell i k).outputs ∧ v.1 = .star i k p true) := by
  obtain ⟨g,j⟩ := v
  cases g with
  | star r k p b =>
    have ok : r < k ∧ p < (cell r k).outputs := by
      by_contra bad
      exact Nat.not_lt_zero j.val (by simpa [size,bad] using j.isLt)
    cases b <;> simp_all [near,link,eq_comm]
    aesop
  | terminal k => simp [near,link]
  | ref k b => cases b <;> simp [near,link]
  | test k a b => cases a <;> simp [near,link,eq_comm]
  | voter r k b => simp [near,link]

theorem cell_nonempty {i k : Nat} (h : i < k) :
    0 < (cell i k).outputs ∧ 0 < (cell i k).leaves := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · rw [next hi]; exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
    · rw [first]; exact ⟨Nat.mul_pos (by decide) (scale_pos _), Nat.zero_lt_succ _⟩

/-- The first reader of the first star in each later column gives a
different neighbour of every terminal in the row. -/
theorem terminal_infinite {i : Nat} (v : Vertex) (hv : v.1 = .terminal i) :
    Infinite {w : Vertex // graph.Adj v w} := by
  let reader (n : Nat) : Vertex := ⟨.star i (i+n+1) 0 true,⟨0,by
    have hk : i < i+n+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    simpa [size,hk,(cell_nonempty hk).1] using (cell_nonempty hk).2⟩⟩
  let f (n : Nat) : {w : Vertex // graph.Adj v w} := ⟨reader n,by
    change near v.1 (.star i (i+n+1) 0 true)
    rw [hv]; exact Or.inl rfl⟩
  apply Infinite.of_injective f
  intro a b eq
  have cols := congrArg (fun w : {w : Vertex // graph.Adj v w} =>
    match w.val.1 with
    | .star _ k _ _ => k
    | _ => 0) eq
  change i+a+1 = i+b+1 at cols
  exact Nat.add_left_cancel (Nat.succ.inj cols)

/-- Every vertex outside the terminal banks has a finite neighbourhood. -/
theorem nonterminal_finite (v : Vertex) (hv : ∀ i, v.1 ≠ .terminal i) :
    Finite {w : Vertex // graph.Adj v w} := by
  classical
  suffices cover : ∃ n, Chart v.1 n by
    obtain ⟨n,h⟩ := cover
    let s : Finset Vertex := ⟨n,h.nodup⟩
    exact Finite.of_injective
      (fun w : {w : Vertex // graph.Adj v w} => (⟨w.val,(h.mem w.val).2 w.property⟩ : ↥s))
      (fun _ _ eq => Subtype.ext (congrArg (fun z : ↥s => (z : Vertex)) eq))
  obtain ⟨g,j⟩ := v
  change ∃ n, Chart g n
  cases g with
  | terminal i => exact False.elim (hv i rfl)
  | ref k b => cases b
               exact ⟨_,refChart k⟩
               exact ⟨_,refPrimeChart k⟩
  | test k b a => cases b
                  exact ⟨_,testChart k a⟩
                  exact ⟨_,partnerChart k a⟩
  | voter i k b =>
    have hi : i < k := by
      by_contra bad
      exact Nat.not_lt_zero j.val (by simpa [size,bad] using j.isLt)
    exact ⟨_,voterChart hi b⟩
  | star i k p b =>
    have ok : i < k ∧ p < (cell i k).outputs := by
      by_contra bad
      exact Nat.not_lt_zero j.val (by simpa [size,bad] using j.isLt)
    cases b with
    | true => exact ⟨_,readerChart ok.1⟩
    | false =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ ok.1)
      | succ k =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ok.1) with hi|rfl
        · exact ⟨_,nextOutputChart hi p⟩
        · exact ⟨_,firstOutputChart i p⟩

end DirectTest

end

-- ===== from DirectTest/Counts.lean =====
section
namespace DirectTest
open scoped BigOperators
noncomputable section

theorem d_lt_scale {i k} (h : i < k) : d i k < m k := by
  have le : d i k ≤ ∑ j ∈ Finset.range k, d j k :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (d j k)) (Finset.mem_range.mpr h)
  exact Nat.lt_succ_of_le le

theorem terminals_small {i k} (h : i < k) : 8*m i + 1 < d i k := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · have z := ih hi
      change _ < (cell i (k+1)).size
      rw [next hi]; simp only [Shape.size]
      exact lt_of_lt_of_le (Nat.lt_succ_of_lt z) (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
    · change _ < (cell i (i+1)).size
      rw [first]; simp only [Shape.size]
      have pos := scale_pos i
      nlinarith only [pos, Nat.mul_self_le_mul_self pos.le]

theorem leaves_small {i k} (h : i < k) : (cell i k).leaves + 1 ≤ d i k := by
  exact Nat.le_mul_of_pos_left _ (cell_nonempty h).1

theorem mono_opposite {c b n} (h : Mono c n (!b)) : margin c b n = -(Multiset.card n : Int) := by
  have eq := margin_mono h
  rw [margin_neg] at eq
  linarith

theorem pos_odd (c b n) (q : Nat) (h : Multiset.card n = q+q+1) : margin c b n ≠ 0 := by
  intro z
  have eq : votes c b n = votes c (!b) n := by
    have eq := sub_eq_zero.mp z
    exact_mod_cast eq
  have t := votes_total c b n
  rw [eq,h] at t
  omega

theorem chooseMajority (c : Vertex → Bool) (n : Bag) (q : Nat) (h : Multiset.card n = q+q+1) : ∃ b, 0 < margin c b n := by
  rcases lt_or_gt_of_ne (pos_odd c true n q h) with lt|gt
  · exact ⟨!true,by rw [margin_neg]; linarith⟩
  · exact ⟨true,gt⟩

theorem margin_strict {g c n b} (h : Chart g n) (good : Good c) (mono : Mono c (one g) b)
    (pos : 0 < size g) (q) (odd : Multiset.card n = q+q+1) : margin c b n < 0 := by
  let v : Vertex := ⟨g,⟨0,pos⟩⟩
  have eq : c v = b := mono v ((mem_fibre v g).2 rfl)
  have le := h.minority good v rfl
  rw [eq] at le
  exact lt_of_le_of_ne le (pos_odd c b n q odd)

theorem mono_unique {c g a b} (p : 0 < size g) (ha : Mono c (one g) a)
    (hb : Mono c (one g) b) : a = b := by
  let v : Vertex := ⟨g,⟨0,p⟩⟩
  have hv : v ∈ one g := (mem_fibre v g).2 rfl
  exact (ha v hv).symm.trans (hb v hv)

theorem opposite_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by cases x <;> cases y <;> first | rfl | exact False.elim (h rfl)
theorem users_count (k b) : (Multiset.card (users k b) : Int) + 1 = m k := by exact_mod_cast card_users k b

end
end DirectTest

end

-- ===== from DirectTest/Controls.lean =====
section

namespace DirectTest
noncomputable section

/-- The colours forced at the reference pair and the two matched test halves. -/
structure Signals (c : Vertex → Bool) (k : Nat) where
  s : Bool
  bit : Bool → Bool
  ref : Mono c (one (.ref k false)) s
  inv : Mono c (one (.ref k true)) (!s)
  test : ∀ j, Mono c (one (.test k false j)) (bit j)
  partner : ∀ j, Mono c (one (.test k true j)) (!(bit j))

def Signals.Yes {c k} (x : Signals c k) := ∃ j, x.bit j = x.s


theorem first_card (k) : Multiset.card (stars k (k+1) false) = 5*m k := by
  rw [card_stars (Nat.lt_succ_self k),first]; simp

theorem signals_exist {c} (good : Good c) (k : Nat) : Nonempty (Signals c k) := by
  have f := card_users k false
  have t := card_users k true
  obtain ⟨a,ha⟩ := (refPrimeChart k).odd good (4*m k + Multiset.card (users k true))
    (by rw [Multiset.card_add,Multiset.card_add,first_card]; simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith)
  have hf := (refChart k).force (b:=a) good (by
    rw [margin_add,margin_add,margin_mono ha]
    have b := (margin_bounds c a (tests k false)).1
    have u := (margin_bounds c a (users k false)).1
    have f' := users_count k false
    simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith)
  have th (j : Bool) : ∃ b, Mono c (one (.test k false j)) b :=
    (testChart k j).odd good (7*m k + Multiset.card (users k false)) (by simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith)
  choose b hb using th
  refine ⟨⟨!a,b,hf,by simpa using ha,hb,?_⟩⟩
  intro j
  apply (partnerChart k j).force good
  rw [margin_add,margin_mono (hb j)]
  have u := (margin_bounds c (b j) (users k true)).1
  have t' := users_count k true
  simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith

noncomputable def signals {c} (good : Good c) (k) : Signals c k := (signals_exist good k).some

/-- The two reversals recover any unanimous first output colour. -/
theorem Signals.fidelity {c k} (x : Signals c k) (good : Good c) {b}
    (h : Mono c (stars k (k+1) false) b) : b = x.s := by
  have forced := (refPrimeChart k).force (b:=b) good (by
    rw [margin_add,margin_add,margin_mono h,first_card]
    have r := (margin_bounds c b (one (.ref k false))).1
    have u := (margin_bounds c b (users k true)).1
    have t := users_count k true
    simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith)
  have eq := mono_unique (g:=.ref k true) (by exact Nat.mul_pos (by decide) (scale_pos _)) forced x.inv
  simpa using congrArg (fun b : Bool => !b) eq

theorem Signals.of_terminals {c k} (x : Signals c k) (good : Good c)
    (h : Mono c (one (.terminal k)) (!x.s)) : x.Yes := by
  refine ⟨false,?_⟩
  have z := (testChart k false).force (b:=!x.s) good (by
    simp only [margin_add,margin_mono h]
    have r := (margin_bounds c (!x.s) (one (.ref k false))).1
    have p := (margin_bounds c (!x.s) (one (.test k true false))).1
    have u := (margin_bounds c (!x.s) (users k false)).1
    have f := users_count k false
    simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith)
  exact mono_unique (g:=.test k false false) (by exact Nat.mul_pos (by decide) (scale_pos _))
    (x.test false) (by simpa using z)

/-- One agreeing half suffices to force a terminal margin of at least two. -/
theorem Signals.certifies {c k} (x : Signals c k) (good : Good c) (yes : x.Yes) :
    2 ≤ margin c (!x.s) (one (.terminal k)) := by
  obtain ⟨j,hj⟩ := yes
  have t := card_users k false
  have win := margin_strict (testChart k j) good (hj ▸ x.test j)
    (by exact Nat.mul_pos (by decide) (scale_pos _))
    (7*m k + Multiset.card (users k false)) (by simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith)
  have p := (margin_bounds c x.s (one (.test k true j))).1
  have u := (margin_bounds c x.s (users k false)).1
  have f := users_count k false
  simp only [margin_add,margin_mono x.ref] at win
  rw [margin_neg]
  simp only [Multiset.card_add, tests, card_one, size, if_neg Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *; linarith

end
end DirectTest

end

-- ===== from DirectTest/Terminal.lean =====
section

namespace DirectTest
noncomputable section

theorem star_member {i k p b} (hp : p < (cell i k).outputs) {v : Vertex}
    (hv : v ∈ one (.star i k p b)) : v ∈ stars i k b := by
  apply (mem_collect _ _).2
  rw [(mem_fibre _ _).1 hv]
  exact Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr hp,rfl⟩

theorem mono_stars {c i k b a}
    (h : ∀ p < (cell i k).outputs, Mono c (one (.star i k p b)) a) :
    Mono c (stars i k b) a := by
  intro v hv
  obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ((mem_collect _ _).1 hv)
  exact h p (Finset.mem_range.mp hp) v ((mem_fibre _ _).2 eq.symm)

theorem star_valid {i k p b} (j : Fin (size (.star i k p b))) :
    i < k ∧ p < (cell i k).outputs := by
  by_contra h
  exact Nat.not_lt_zero j.val (by simpa [size,h] using j.isLt)

/-- Infinitely many actual readers, and only finitely many test neighbours:
the infinite-degree step is an inequality of cardinals. -/
theorem row_terminals {c} (good : Good c) (i b)
    (all : ∀ k, i < k → Mono c (stars i k true) b) :
    Mono c (one (.terminal i)) (!b) := by
  classical
  intro v hv
  have vt := (mem_fibre _ _).1 hv
  apply opposite_of_ne
  intro same
  let Opp := {w : Vertex // graph.Adj v w ∧ c w ≠ c v}
  let Same := {w : Vertex // graph.Adj v w ∧ c w = c v}
  let exceptions := (tests i false).toFinset
  have exceptional (w : Opp) : w.val ∈ exceptions := by
    obtain ⟨⟨g,j⟩,adj,opp⟩ := w
    change near v.1 g at adj
    rw [vt] at adj
    change (⟨g,j⟩ : Vertex) ∈ (tests i false).toFinset
    simp only [Multiset.mem_toFinset,tests,Multiset.mem_add]
    cases g with
    | test k prime half =>
      cases prime <;> simp [near,link] at adj
      subst k
      cases half
      · exact Or.inl ((mem_fibre _ _).2 rfl)
      · exact Or.inr ((mem_fibre _ _).2 rfl)
    | star r k p leaf =>
      cases leaf <;> simp [near,link] at adj
      subst r
      have ok := star_valid j
      exact False.elim (opp ((all k ok.1 ⟨.star i k p true,j⟩ (star_member ok.2 ((mem_fibre _ _).2 rfl))).trans same.symm))
    | terminal => simp [near,link] at adj
    | ref k prime => cases prime <;> simp [near,link] at adj
    | voter k r prime => simp [near,link] at adj
  have : Finite Opp := Finite.of_injective
    (fun w : Opp => (⟨w.val,exceptional w⟩ : ↥exceptions))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥exceptions => (z : Vertex)) h))
  let reader (n : Nat) : Vertex := ⟨.star i (i+n+1) 0 true,⟨0,by
    have hk : i < i+n+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    simpa [size,hk,(cell_nonempty hk).1] using (cell_nonempty hk).2⟩⟩
  have belongs (n) : reader n ∈ stars i (i+n+1) true :=
    star_member (cell_nonempty (Nat.lt_succ_of_le (Nat.le_add_right i n))).1 ((mem_fibre _ _).2 rfl)
  let f (n : Nat) : Same := ⟨reader n,by
    change near v.1 (.star i (i+n+1) 0 true)
    rw [vt]; exact Or.inl rfl,
    (all _ (Nat.lt_succ_of_le (Nat.le_add_right _ _)) _ (belongs n)).trans same.symm⟩
  have : Infinite Same := Infinite.of_injective f (by
    intro a b h
    have eq : Bank.star i (i+a+1) 0 true = Bank.star i (i+b+1) 0 true :=
      congrArg (fun x : Same => x.val.1) h
    have cols := congrArg (fun g => match g with | Bank.star _ k _ _ => k | _ => 0) eq
    exact Nat.add_left_cancel (Nat.succ.inj cols))
  have impossible : Finite Same := Cardinal.lt_aleph0_iff_finite.mp
    (lt_of_le_of_lt (good v) (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite Opp)))
  exact @not_finite Same inferInstance impossible

end
end DirectTest

end

-- ===== from DirectTest/Switch.lean =====
section
namespace DirectTest
noncomputable section

/-- The shared residual input after the control contributions cancel. -/
def input (i k : Nat) := whole i k + stars i (k+1) false

theorem input_card {i k} (h : i < k) : Multiset.card (input i k) = d i k + d i k + 1 := by
  rw [input,Multiset.card_add,card_whole h,card_stars (Nat.lt_succ_of_lt h),next h]
  simp [Nat.add_assoc]

private theorem control_no {c k} (x : Signals c k) (no : ¬x.Yes) (v b : Bool) :
    margin c b (one (.ref k v)) + margin c b (tests k v) = 0 := by
  have ht (j) := opposite_of_ne (show x.bit j ≠ x.s from fun e => no ⟨j,e⟩)
  have hm (j) : Mono c (one (.test k true j)) x.s := by simpa [ht] using x.partner j
  have hn (j) : Mono c (one (.test k false j)) (!x.s) := ht j ▸ x.test j
  have base : margin c x.s (one (.ref k v)) + margin c x.s (tests k v) = 0 := by
    cases v <;> simp [tests,margin_mono x.ref,mono_opposite x.inv,mono_opposite (hn _),
      margin_mono (hm _),size] <;> ring
  by_cases eq : b = x.s
  · simpa [eq] using base
  · rw [opposite_of_ne eq,margin_neg,margin_neg]; linarith

theorem no_voters {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (no : ¬x.Yes) {b} (pos : 0 < margin c b (input i k)) :
    Mono c (switches i k) (!b) := by
  have both (v) : Mono c (one (.voter i k v)) (!b) := by
    apply (voterChart h v).force good
    change 0 < margin c b (input i k + one (.ref k v) + tests k v)
    simp only [margin_add]
    linarith [control_no x no v b]
  exact mono_add.2 ⟨both false,both true⟩

/-- An agreeing half contributes a margin of 4m at U and 6m at V.
Enumerating the two half bits also covers the mixed case. -/
private theorem reinforced {c k} (x : Signals c k) (yes : x.Yes) :
    4*(m k : Int) ≤ margin c x.s (one (.ref k false)) + margin c x.s (tests k false) ∧
    6*(m k : Int) ≤ margin c (!x.s) (one (.ref k true)) + margin c (!x.s) (tests k true) := by
  have half (j) : margin c x.s (one (.test k false j)) =
      (if x.bit j = x.s then 2*(m k : Int) else -(2*(m k : Int))) ∧
      margin c (!x.s) (one (.test k true j)) =
      (if x.bit j = x.s then 3*(m k : Int) else -(3*(m k : Int))) := by
    by_cases eq : x.bit j = x.s
    · have t := x.test j; have p := x.partner j; rw [eq] at t p
      rw [if_pos eq,if_pos eq,margin_mono t,margin_mono p]; simp [size]
    · have t := x.test j; have p := x.partner j
      rw [opposite_of_ne eq] at t p
      simp only [Bool.not_not] at p
      have pp : Mono c (one (.test k true j)) (!(!x.s)) := by simpa using p
      rw [if_neg eq,if_neg eq,mono_opposite t,mono_opposite pp]; simp [size]
  obtain ⟨j,hj⟩ := yes
  simp only [tests,margin_add,margin_mono x.ref,margin_mono x.inv,
    (half false).1,(half false).2,(half true).1,(half true).2,card_one,size]
  cases j <;> simp [hj] <;> split_ifs <;> constructor <;> linarith [Int.natCast_nonneg (m k)]

theorem yes_voters {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (yes : x.Yes) :
    Mono c (one (.voter i k false)) (!x.s) ∧ Mono c (one (.voter i k true)) x.s := by
  have force (v b) (limit : 2*(m k : Int) ≤ margin c b (one (.ref k v)) + margin c b (tests k v)) :
      Mono c (one (.voter i k v)) (!b) := by
    apply (voterChart h v).force good
    have low := (margin_bounds c b (input i k)).1
    rw [input_card h] at low
    have sm : (d i k : Int) + 1 ≤ m k := by exact_mod_cast Nat.succ_le_of_lt (d_lt_scale h)
    change 0 < margin c b (input i k + one (.ref k v) + tests k v)
    rw [margin_add,margin_add]
    push_cast at low
    linarith
  have re := reinforced x yes
  exact ⟨force false x.s (by linarith [re.1,Int.natCast_nonneg (m k)]),
    by simpa using force true (!x.s) (by linarith [re.2,Int.natCast_nonneg (m k)])⟩

theorem yes_cancel {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (yes : x.Yes) (b) : margin c b (switches i k) = 0 := by
  have hv := yes_voters h good x yes
  have base : margin c x.s (switches i k) = 0 := by
    simp [switches,mono_opposite hv.1,margin_mono hv.2,size,h]
  by_cases e : b = x.s
  · simpa [e] using base
  · rw [opposite_of_ne e,margin_neg,base,neg_zero]

end
end DirectTest

end

-- ===== from DirectTest/Cells.lean =====
section
namespace DirectTest
noncomputable section

def leftSide (i : Nat) : Nat → Bag
  | 0 => 0
  | k+1 => if i=k then one (.ref i true) else switches i k

theorem output_chart {i k} (h : i < k) (p) : Chart (.star i k p false)
    (leftSide i k + one (.star i k p true) + switches i k) := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · simpa [leftSide,Nat.ne_of_lt hi] using nextOutputChart hi p
    · simpa [leftSide] using firstOutputChart i p

theorem leaves_count {i k} (h : i < k) : Multiset.card (leftSide i k) + 1 = (cell i k).leaves := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · simp [leftSide,Nat.ne_of_lt hi,switches,size,hi,next hi,two_mul]
    · simp [leftSide,size]

private theorem other_small {i k} (h : i < k) {p} (hp : p < (cell i k).outputs) (leaf : Bool) :
    Multiset.card (if leaf then one (.terminal i) + one (.star i k p false)
      else leftSide i k + one (.star i k p true)) < 2*d i k := by
  have l := leaves_count h
  have s := leaves_small h
  have t := terminals_small h
  cases leaf
  · simp [size,h,hp,two_mul]
    have small : Multiset.card (leftSide i k) < d i k := by
      apply lt_of_lt_of_le (Nat.lt_succ_self _)
      change Multiset.card (leftSide i k) + 1 ≤ d i k
      rw [l]
      exact Nat.le_of_lt s
    exact Nat.add_lt_add small s
  · simp [size,h,hp]; exact lt_of_lt_of_le t (Nat.le_mul_of_pos_left _ (show 0 < (2 : Nat) by decide))

theorem agree_forces_cell {c i k b} (h : i < k) (good : Good c)
    (agree : Mono c (switches i k) (!b)) : Mono c (whole i k) b := by
  have per (leaf : Bool) : Mono c (stars i k leaf) b := by
    apply mono_stars
    intro p hp
    let other := if leaf then one (.terminal i) + one (.star i k p false)
      else leftSide i k + one (.star i k p true)
    have chart : Chart (.star i k p leaf) (other + switches i k) := by
      cases leaf
      · exact output_chart h p
      · exact readerChart h
    have bound : (Multiset.card other : Int) < 2*(d i k : Int) := by exact_mod_cast other_small h hp leaf
    have forced := chart.force (b:=!b) good (by
      rw [margin_add,margin_mono agree]
      have a := (margin_bounds c (!b) other).1
      have card : (Multiset.card (switches i k) : Int) = 2*(d i k : Int) := by simp [switches,size,h,two_mul]
      rw [card]; linarith only [a,bound])
    simpa using forced
  exact mono_add.2 ⟨per false,per true⟩

/-- At a no column, the two voter groups agree even when the next outputs split. -/
theorem no_mono {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (no : ¬x.Yes) : ∃ a, Mono c (whole i k) a := by
  obtain ⟨a,ha⟩ := chooseMajority c _ _ (input_card h)
  exact ⟨a,agree_forces_cell h good (no_voters h good x no ha)⟩

theorem no_copy {c i k a} (h : i < k) (good : Good c) (x : Signals c k)
    (no : ¬x.Yes) (tail : Mono c (stars i (k+1) false) a) : Mono c (whole i k) a := by
  apply agree_forces_cell h good
  apply no_voters h good x no
  rw [input,margin_add,margin_mono tail,card_stars (Nat.lt_succ_of_lt h),next h]
  have bd := (margin_bounds c a (whole i k)).1
  rw [card_whole h] at bd
  simp; linarith

/-- At a yes column the switch contributions cancel, so a margin of two
at the terminals reaches each output through its own readers. -/
theorem yes_output {c i k a} (h : i < k) (good : Good c) (x : Signals c k)
    (yes : x.Yes) (major : 2 ≤ margin c a (one (.terminal i))) :
    Mono c (stars i k false) a := by
  apply mono_stars
  intro p hp
  have r := (readerChart (p:=p) h).force (b:=a) good (by
    simp only [margin_add,yes_cancel h good x yes,add_zero]
    have bd := (margin_bounds c a (one (.star i k p false))).1
    simp [size,h,hp] at bd
    linarith)
  have forced := (output_chart h p).force (b:=!a) good (by
    simp only [margin_add,yes_cancel h good x yes,add_zero,margin_mono r,card_one]
    have bd := (margin_bounds c (!a) (leftSide i k)).1
    have eq : (Multiset.card (leftSide i k) : Int) + 1 = (cell i k).leaves := by exact_mod_cast leaves_count h
    rw [show size (.star i k p true) = (cell i k).leaves by simp [size,h,hp]]
    linarith only [bd,eq])
  simpa using forced

end
end DirectTest

end

-- ===== from DirectTest/Final.lean =====
section
namespace DirectTest
noncomputable section

private theorem output_unique {i k a b c} (h : i < k)
    (ha : Mono c (stars i k false) a) (hb : Mono c (stars i k false) b) : a = b := by
  have hp := (cell_nonempty h).1
  have pos : 0 < size (.star i k 0 false) := by simp [size,h,hp]
  apply mono_unique pos
  · intro v hv; exact ha v (star_member hp hv)
  · intro v hv; exact hb v (star_member hp hv)

/-- With only no answers ahead, successive monochromatic cells in row i
agree. Their common reader colour determines the terminals of row i. -/
theorem yes_of_no_later {c} (good : Good c) (i : Nat)
    (none : ∀ k, i < k → ¬ (signals good k).Yes) : (signals good i).Yes := by
  have start := Nat.lt_succ_self i
  obtain ⟨b,hb⟩ := no_mono start good _ (none _ start)
  have row (n : Nat) : Mono c (whole i (i+1+n)) b := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      have hk : i < i+1+n := Nat.lt_of_lt_of_le start (Nat.le_add_right _ _)
      have ht := Nat.lt_succ_of_lt hk
      obtain ⟨a,ha⟩ := no_mono ht good _ (none _ ht)
      have copied := no_copy hk good _ (none _ hk) (mono_add.1 ha).1
      have eq := output_unique hk (mono_add.1 copied).1 (mono_add.1 ih).1
      exact eq ▸ ha
  have ref := (signals good i).fidelity good (mono_add.1 hb).1
  apply (signals good i).of_terminals good
  rw [← ref]
  apply row_terminals good
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  exact (mono_add.1 (row n)).2

/-- Any later yes would send the opposite of the reference colour back
to the first outputs in an already-yes row. -/
theorem no_later_of_yes {c} (good : Good c) {i : Nat} (yes : (signals good i).Yes)
    {j : Nat} (ij : i < j) : ¬ (signals good j).Yes := by
  intro later
  have major := (signals good i).certifies good yes
  have back (n k : Nat) (hk : i < k) (last : (signals good (k+n)).Yes) :
      Mono c (stars i k false) (!(signals good i).s) := by
    induction n generalizing k with
    | zero => exact yes_output hk good _ last major
    | succ n ih =>
      by_cases y : (signals good k).Yes
      · exact yes_output hk good _ y major
      · have tail := ih (k+1) (Nat.lt_succ_of_lt hk)
            (by rwa [show k+1+n = k+Nat.succ n by linarith])
        exact (mono_add.1 (no_copy hk good _ y tail)).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ij)
  have bad := (signals good i).fidelity good (back n (i+1) (Nat.lt_succ_self i) later)
  have impossible (b : Bool) : (!b) ≠ b := by cases b <;> decide
  exact impossible _ bad

/-- A column answers yes exactly when every later column answers no. -/
theorem yes_iff_no_later {c} (good : Good c) (i : Nat) :
    (signals good i).Yes ↔ ∀ j, i < j → ¬ (signals good j).Yes :=
  ⟨fun y _ h => no_later_of_yes good y h, yes_of_no_later good i⟩

private theorem no_unfriendly_colouring :
    ¬ ∃ c : Vertex → Bool, ∀ v, UnfriendlyAt graph c v := by
  rintro ⟨c,good⟩
  by_cases ex : ∃ i, (signals good i).Yes
  · obtain ⟨i,hi⟩ := ex
    have step := Nat.lt_succ_self i
    have later := (yes_iff_no_later good i).mp hi
    exact later (i+1) step ((yes_iff_no_later good (i+1)).mpr
      (fun j hk => later j (lt_trans step hk)))
  · exact ex ⟨0,yes_of_no_later good 0 (fun k _ y => ex ⟨k,y⟩)⟩

theorem exists_countable_graph_no_unfriendly_colouring :
    ∃ (V : Type) (G : SimpleGraph V), Countable V ∧
      ¬ ∃ c : V → Bool, ∀ v, UnfriendlyAt G c v :=
  ⟨Vertex, graph, countable_vertices, no_unfriendly_colouring⟩

end
end DirectTest

end

-- ===== bridge to the LTS statement =====
namespace DirectTest

/-- One vertex of the terminal bank of row k. -/
def terminalVertex (k : Nat) : Vertex :=
  ⟨Bank.terminal k, ⟨0, Nat.mul_pos (by decide) (scale_pos k)⟩⟩

theorem terminalVertex_injective : Function.Injective terminalVertex := by
  intro a b h
  have e := congrArg Sigma.fst h
  simpa [terminalVertex] using e

instance vertex_infinite : Infinite Vertex := Infinite.of_injective _ terminalVertex_injective

instance vertex_countable : Countable Vertex := countable_vertices

theorem no_unfriendly :
    ¬ ∃ c : Vertex → Bool, ∀ v, UnfriendlyAt graph c v := no_unfriendly_colouring

end DirectTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_unfriendly_partition_conjecture.main) := by
  intro h
  obtain ⟨c, hc⟩ := h DirectTest.Vertex DirectTest.graph
  exact DirectTest.no_unfriendly ⟨c, hc⟩
