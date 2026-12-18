import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic

/-! Even-order q99 decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def q8 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem q69 [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem q57 [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem q103 [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : q8 G m) (b : q8 H r) : q8 K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, q69, q69,
      q57 A hA, q57 B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def q41 (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def q93 (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def q58 (n : ℕ) (a : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    q8 (completeGraph (Fin n) \ J.spanningCoe) a

def q53 (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (q93 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    q8 ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (q93 w)) b

end TwoHams
end

/- BHPSwitch_PolygonSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

def q15 (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ q15 x xs b

theorem q42 (a b c : V) (xs ys : List V) :
    q15 a (xs ++ b :: ys) c = q15 a xs b + q15 b ys c := by
  induction xs generalizing a with
  | nil => simp [q15]
  | cons x xs ih => simp [q15, ih]

theorem q72 (a b : V) (xs : List V) :
    q15 a xs.reverse b = q15 b xs a := by
  induction xs generalizing a b with
  | nil => simp [q15, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, q42, ih, q15, q15, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem q84 (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem q45 (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      q15 a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [q84]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

theorem q33 (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = q15 u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, q45]

theorem q75 [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = q15 u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, q45]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

theorem q59 (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then q15 v A u else q15 u A v) +
        (if j then q15 u B v else q15 v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := q33 u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, q42]
  cases i <;> cases j <;> simp [orient, q72]

end OMA.AlspachSwitch
end

/- BHPSwitch_PinList -/
section
namespace OMA.AlspachSwitch

def q54 {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchArcs -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def q2 (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (q2 u v x) := inferInstanceAs (Decidable (_ ∧ _))

def q0 (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if q2 u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem q6 (u v x : V) (E F : Multiset (Sym2 V)) :
    q0 u v x (E + F) = q0 u v x E + q0 u v x F := by
  by_cases h : q2 u v x <;> simp [q0, h]
  omega

private theorem q34 {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : q2 u v x) (t : V) :
    q0 u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold q2 at hx <;>
    simp [q0, q2, count_singleton, hne, Ne.symm hne] <;> grind

private theorem q40 {u v a b : V}
    (h : (q2 u v a ∧ q2 u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    q0 u v t {s(a,b)} = 0 := by
  simp [q0, q2, count_singleton]
  unfold q2 at h
  grind

private def q60 (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ q60 y ys

omit [DecidableEq V] in
private theorem q49 (a b x : V) (ys : List V) :
    q15 a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + q60 x ys := by
  induction ys generalizing a x with
  | nil => simp [q15, q60, Sym2.eq_swap]
  | cons y ys ih =>
    rw [q15, ih x y]
    simp [q60, add_comm]

structure q46 (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((q2 u v a ∧ q2 u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → q2 u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → q2 u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem q61 {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : q46 u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, q2 u v t) :
    (q60 x ys).map f = q60 x ys := by
  induction ys generalizing x with
  | nil => simp [q60]
  | cons y ys ih =>
    simp only [q60, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem q62 {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, q2 u v k) : q0 u v t (q60 x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [q60, q0]
  | cons y ys ih =>
    rw [q60, ← singleton_add, q6,
      q40 (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def q38 (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

theorem q63 {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, q2 u v t) :
    ∃ ps : List (V × V),
      (∀ t, (q54 ps).count t = q0 u v t (q15 a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), q46 u v S f → q38 S ps →
        ∃ i : Bool, (q15 a xs b).map f =
          if i then q15 (Equiv.swap u v a) xs (Equiv.swap u v b) else q15 a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [q15, q54, q40 (Or.inr ⟨ha, hb⟩)]
    · simp [q15, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [q49, q6, q6, q34 hne ha hx,
        q34 hne hb hy, q62 t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [q54, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, q49, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          q61 rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, q49, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          q61 rule ys outside]

def q70 (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (q54 ps).count t = q0 u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), q46 u v S f → q38 S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem q21 {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, q70 u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := q75 C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, q2 u v t := by
      simp [List.nodup_append] at nd
      unfold q2
      grind
    have extB : ∀ t ∈ B, q2 u v t := by
      simp [List.nodup_append] at nd
      unfold q2
      grind
    obtain ⟨ps, hp, sp⟩ := q63 hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := q63 hne b a pb pa B extB
    rw [q42] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, q6, ← hp, ← hq]
      simp [q54]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := q59 a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, q2 u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold q2
      grind
    obtain ⟨ps, hp, sp⟩ := q63 hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := q33 b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem q79 {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, q70 u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact q21 hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact q21 hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : q2 u v a ∧ q2 u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold q2
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [q54, q0, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchEndpoints -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem q43 (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem q55 (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let q92 : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := q43 C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) q92 ((deg q92).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp q92.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch
end

/- BHPSwitch_PackingSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

private def q23 {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

theorem q76 {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := q23 label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, q23]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, q23, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := q55 G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def q94 {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem q85 {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => q94 pairs d = v)).card = (q54 pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [q54]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if q94 (p :: ps) (x, y) = v then 1 else 0)]
    simp only [q94, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [q54, h₁, h₂] <;> omega

theorem q28 {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (q54 pairs).count x ≤ 2) (w : V) (hw : (q54 pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (q54 pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (q54 pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := q76 (q94 pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (q85 pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)

open Multiset

variable {V : Type*} [DecidableEq V]

abbrev q10 (V : Type*) := Multiset (Cycle (completeGraph V))

def q1 (P : q10 V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

theorem q52 {u v : V} (hne : u ≠ v) (P : q10 V) :
    ∃ ps : List (V × V), (∀ x, (q54 ps).count x = q0 u v x (q1 P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), q46 u v S f → q38 S ps →
        ∃ P' : q10 V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          q1 P' = (q1 P).map f ∧
          P.Rel (fun C D => D.length = C.length ∧
            (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f) P' := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [q54, q0, q1], fun _ _ _ _ => ⟨0, by simp, by simp [q1], .zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := q79 hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [q1, cons_bind, q6, ← hc, show q0 u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (q54 qs).count x from (hp x).symm]
      simp [q54]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP', related⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [q1, cons_bind, Multiset.map_add] at *
        rw [eC', eP'], .cons ⟨hC',eC'⟩ related⟩

noncomputable def q3 (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, q2 u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem q7 (u v : V) (S : Set V) : q46 u v S (q3 u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [q3, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [q3, q2]
  · intro a x ha hx hs
    rw [q3, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [q3, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [q2] at ht'
    · exact hs st

theorem q13 (u v : V) (S : Set V) :
    Function.Involutive (q3 u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : q2 u v (g x) ↔ q2 u v x := by
    by_cases e : x = u
    · simp [g, e, q2]
    by_cases e' : x = v
    · simp [g, e', q2]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, q2 u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : q3 u v S e = e.map g := if_pos h
    rw [step, q3, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : q3 u v S e = e := if_neg h
    rw [step, step]

theorem q35 {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (q3 u v S)).count e = E.count (q3 u v S e) := by
  let f := q3 u v S
  have inv := q13 u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

theorem q29 {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, q0 u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (q3 u v S) = E.map (q3 u v T) := by
  classical
  let rS := q7 u v S
  let rT := q7 u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : q2 u v x) :
      E.count (q3 u v S s(a,x)) = E.count (q3 u v T s(a,x)) := by
    by_cases e : q0 u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [q0, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [q35, q35]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : q2 u v a <;> by_cases hb : q2 u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold q2 at hb; tauto) ha
    · exact cross a b (by unfold q2 at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold q2 at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

theorem q31 [Fintype V] {u v : V} (hne : u ≠ v) (P : q10 V)
    (pack : (q1 P).Nodup) (w : V) (hw : q0 u v w (q1 P) = 1) :
    ∃ z, z ≠ w ∧ q0 u v z (q1 P) = 1 ∧
      ∃ P' : q10 V, (q1 P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        q1 P' = (q1 P).map (q3 u v {w,z}) ∧
        ∃ S : Set V, P.Rel (fun C D => D.length = C.length ∧
          (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (q3 u v S)) P' := by
  obtain ⟨ps, hc, hp⟩ := q52 hne P
  have bound (x : V) : (q54 ps).count x ≤ 2 := by
    rw [hc, q0]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := q28 ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he, related⟩ := hp S _ (q7 u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_, S, related⟩
  · rw [he, nodup_map_iff_of_injective (q13 u v S).injective]
    exact pack
  · apply q29 _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

end OMA.AlspachSwitch
end

/- BHPSwitch_LeaveSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev q5 (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

theorem q20 (a b : V) :
    (q5 V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [q5, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

theorem q86 (u v : V) (S : Set V) : (q5 V).map (q3 u v S) = q5 V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [q35]
  induction e using Sym2.ind with
  | h a b =>
    rw [q3]
    split
    · simp [Sym2.map_mk, q20]
    · rfl

end OMA.AlspachSwitch
end

/- SwitchEquivalence -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

def q47 {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop :=
  C.length = D.length ∧
  (∀ x ∈ U, x ∈ C.walk.support ↔ x ∈ D.walk.support) ∧
  (∀ x ∈ U, ∀ y ∈ U, s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)

private theorem q30 {V : Type*} [DecidableEq V] {u v x : V}
    (hx : q2 u v x) (S : Set V) (e : Sym2 V) : x ∈ q3 u v S e ↔ x ∈ e := by
  classical
  rw [q3]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl

theorem q36 {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (q3 u v S)) :
    q47 {t | q2 u v t} C D := by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Multiset (Sym2 V)), x ∈ e) ↔ ∃ e ∈ (D.edges : Multiset (Sym2 V)), x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(q30 hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp em
      exact ⟨i,hi,(q30 hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Multiset (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Multiset (Sym2 V))
    rw [he]
    have fix := (q7 u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩ := mem_map.mp h
      exact (q13 u v S).injective (eq.trans fix.symm) ▸ he'

def q16 {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)) :=
  q47 {t | q2 u v t} C D ∧
  ∀ e ∈ D.edges, e ∈ C.edges ∨ e.map (Equiv.swap u v) ∈ C.edges

theorem q18 {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (q3 u v S)) :
    q16 u v C D := by
  classical
  refine ⟨q36 S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Multiset (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  rw [q3]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha

theorem q24 {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : q10 V) (pack : (q1 P).Nodup) (w : V)
    (hw : q0 u v w (q1 P) = 1) :
    ∃ z, z ≠ w ∧ q0 u v z (q1 P) = 1 ∧ ∃ Q : q10 V,
      (q1 Q).Nodup ∧ q1 Q = (q1 P).map (q3 u v {w,z}) ∧
      P.Rel (q16 u v) Q := by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩ := q31 hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => q18 S _ _ step.1 step.2)

end BHP
end

/- MatchingSwitch -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

private theorem q67 (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (q54 ps).count t = q0 u v t M) ∧
      ∀ S, q38 S ps →
        M.map (q3 u v S) = M ∨ M.map (q3 u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨fun h => h ▸ inv u, fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,q54,q0,edge,symm.mp h,q2]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : q2 u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,q54,q0,ht,edge,hu,hv,ht.2]
      · unfold q2 at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,q54,q0,q2,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : q2 u v x) (hm : s(a,x) ∈ M) :
        q3 u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [q2]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(q7 u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(q7 u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (q3 u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : q2 u v a <;> by_cases hb : q2 u v b
        · rw [(q7 ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold q2 at hb; tauto) ha hm
        · exact cross a b (by unfold q2 at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold q2 at ha; tauto
          have bb : b = u ∨ b = v := by unfold q2 at hb; tauto
          rw [(q7 ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)

theorem q19 [Fintype V] {u v : V} (hne : u ≠ v) (P : q10 V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (q1 P + M).Nodup) (w : V) (hw : q0 u v w (q1 P + M) = 1) :
    ∃ z, z ≠ w ∧ q0 u v z (q1 P + M) = 1 ∧ ∃ Q N,
      P.Rel (q16 u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      q1 Q + N = (q1 P + M).map (q3 u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := q52 hne P
  obtain ⟨ms,hm,changeM⟩ := q67 u v M mate inv free edge
  have counts (t) : (q54 (cs ++ ms)).count t = q0 u v t (q1 P + M) := by
    rw [q6, ← hc, ← hm]
    simp [q54]
  have bound (t) : (q54 (cs ++ ms)).count t ≤ 2 := by
    rw [counts,q0]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := q28 _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩ := changeC S _ (q7 ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (q3 u v S),
    rel.mono (fun _ _ _ _ h => q18 S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply q29 _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

end BHP
end

/- MixedLeaveSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def MatchingOrEmpty (M : Multiset (Sym2 V)) : Prop :=
  M = 0 ∨ ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

theorem q48 [Fintype V] {u v : V} (hne : u ≠ v) (P : q10 V)
    (M E : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (q81 : (q1 P + M) + E = q5 V) (w : V) (hw : q0 u v w E = 1) :
    ∃ z, z ≠ w ∧ q0 u v z E = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      P.Rel (q16 u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      (q1 Q + N) + E.map (q3 u v {w,z}) = q5 V := by
  have nd : (q1 P + M).Nodup :=
    nodup_of_le (show q1 P + M ≤ q5 V by rw [← q81]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : q0 u v x E = 1 ↔ q0 u v x (q1 P + M) = 1 := by
    by_cases hx : q2 u v x
    · have h := congrArg (q0 u v x) q81
      rw [q6] at h
      have ht : q0 u v x (q5 V) = 2 := by
        simp [q0,hx,q20,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [q0,hx]
  have chooseSwitch : ∃ z, z ≠ w ∧ q0 u v z (q1 P + M) = 1 ∧ ∃ Q N,
      P.Rel (q16 u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      q1 Q + N = (q1 P + M).map (q3 u v {w,z}) := by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩ := q24 hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact q19 hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩ := chooseSwitch
  have lengths {A B : q10 V} (h : A.Rel (q16 u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length := by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,q81,q86]⟩

end BHP
end

/- BHPSwitch_PairMap -/
section
namespace OMA.AlspachSwitch

open Multiset

def q17 {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem q56 {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (q17 (f u) (f v) (f w) (f z)) =
      (E.map (q17 u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, q17, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end OMA.AlspachSwitch
end

/- BHPSwitch_EmbeddedSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem q64 (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    q0 (f u) (f v) (f x) (E.map (Sym2.map f)) = q0 u v x E := by
  have out : q2 (f u) (f v) (f x) ↔ q2 u v x := by
    simp [q2]
  unfold q0
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem q32 (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    q0 (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [q0, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem q73 {u v w z : V} (hw : q2 u v w) (hz : q2 u v z) :
    q3 u v {w,z} = q17 u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [q3, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      q17, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

end OMA.AlspachSwitch
end

/- EmbeddedMatchingSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem embedded_mixed_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : q0 u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, q0 (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (q3 (f u) (f v) S) = D)
    (P : q10 W) (M : Multiset (Sym2 W)) (hm : MatchingOrEmpty M)
    (q81 : (q1 P + M) + (E.map (Sym2.map f) + D) = q5 W) :
    ∃ z, z ≠ w ∧ q0 u v z E = 1 ∧ ∃ (P' : q10 W) (N : Multiset (Sym2 W)),
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) ∧
      P.Rel (q16 (f u) (f v)) P' ∧
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (q1 P' + N) + ((E.map (q17 u v w z)).map (Sym2.map f) + D) = q5 W := by
  have h (t : V) : q0 (f u) (f v) (f t) (E.map (Sym2.map f) + D) = q0 u v t E := by
    rw [q6, clear, q64, Nat.add_zero]
  obtain ⟨x, hne', hx, P', N, hl, rel, hN, hf⟩ := q48 (fun e => hne (f.injective e)) P M _ hm q81 (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [q6, clear, q32 f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : q0 u v t E = 1) : q2 (f u) (f v) (f t) := by
    have base : q2 u v t := by
      by_contra bad
      simp [q0, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', N, hN, rel, hl, ?_⟩
  rwa [Multiset.map_add, fixed, q73 (out w hw) (out z hz), q56] at hf

end BHP
end

/- RestoreMatching -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem restore_matching {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Multiset (Sym2 V)) (C : q10 V) (hn : N = M ∨ N = M.map (Sym2.map g))
    (q81 : q1 C + N = q5 V) :
    ∃ D : q10 V, q1 D + M = q5 V ∧
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
  rcases hn with rfl|rfl
  · exact ⟨C,q81,rfl⟩
  let f : completeGraph V →g completeGraph V := ⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f := g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V) :=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : q10 V) : q1 (P.map lift) =
      (q1 P).map (Sym2.map g.symm) := by
    induction P using Multiset.induction_on with
    | empty => simp [q1]
    | cons c P ih =>
      rw [map_cons,show q1 (lift c ::ₘ _) = _ from cons_bind ..,
        show q1 (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + q1 (P.map lift) = _ + (q1 P).map _
      rw [← ih]
      exact congrArg (· + q1 (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Multiset (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M := by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,q81]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b) := by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,q20,q20]
    simp

end BHP
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def q9 (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem q11 [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, q9 C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem q74 (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    q9 (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + q9 C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [q9, h, Nat.add_comm]

end BHP
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def q44 (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def q27 (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem q80 {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : q27 p d = q27 q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem q22 (short : q44 n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = q27 p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [q27]⟩
      · exact ⟨_,hba,a,by simp [q27]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

end TwoHams
end

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem q77 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : q8 G m) :
    q8 (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def q96 (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (q96 v b vs).map (.cons h) else none

def q99? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← q96 G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (q99? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (q9 : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : q8 G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact q9 x y (mem_edgeFinset.mp he)
  unfold q8
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- JGraph -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def q97 (n : ℕ) [NeZero n] (o : ℕ → ℕ) (i d : ℕ) :=
  q27 ((i + o d : ℕ) : Fin n) d

def q39 (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (a t : ℕ) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = q97 n o i d}

theorem q26 (hs : q44 n S) (o : ℕ → ℕ) (a t : ℕ) (e) :
    e ∈ (q39 n S o a t).edgeSet ↔
    ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = q97 n o i d := by
  rw [q39,edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨i,d,_,_,hd,rfl⟩ := h
  have he := (q22 hs (q97 n o i d)).mpr ⟨d,hd,_,rfl⟩
  exact (Circulant n S).not_isDiag_of_mem_edgeSet he

theorem q81 (hs : q44 n S) (o : ℕ → ℕ) :
    q39 n S o 0 n = Circulant n S := by
  apply edgeSet_inj.mp
  ext e
  rw [q26 hs,q22 hs]
  constructor
  · rintro ⟨i,d,_,_,hd,rfl⟩
    exact ⟨d,hd,_,rfl⟩
  · rintro ⟨d,hd,p,rfl⟩
    let i := p - (o d : Fin n)
    refine ⟨i.val,d,Nat.zero_le _,by simp,hd,?_⟩
    simp [q97,i]

theorem q65 (hs : q44 n S) (o : ℕ → ℕ) {a t u : ℕ} (room : a+t+u ≤ n) :
    q39 n S o a (t+u) = q39 n S o a t ⊔ q39 n S o (a+t) u ∧
    Disjoint (q39 n S o a t).edgeSet (q39 n S o (a+t) u).edgeSet := by
  constructor
  · apply edgeSet_inj.mp
    ext e
    simp only [edgeSet_sup,Set.mem_union,q26 hs]
    constructor
    · rintro ⟨i,d,lo,hi,hd,h⟩
      by_cases c : i < a+t
      · exact Or.inl ⟨i,d,lo,c,hd,h⟩
      · exact Or.inr ⟨i,d,by omega,by omega,hd,h⟩
    · rintro (⟨i,d,lo,hi,hd,h⟩|⟨i,d,lo,hi,hd,h⟩) <;>
        exact ⟨i,d,by omega,by omega,hd,h⟩
  · apply Set.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,f,jl,jh,hf,eq'⟩ := (q26 hs o a t e).mp h₁
    obtain ⟨i,d,il,ih,hd,eq⟩ := (q26 hs o (a+t) u e).mp h₂
    obtain ⟨p,rfl⟩ := q80 (hs _ hd) (hs _ hf) (eq.symm.trans eq')
    push_cast at p
    have v := congrArg Fin.val (add_right_cancel p)
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i<n by omega),
      Nat.mod_eq_of_lt (show j<n by omega)] at v
    omega

theorem q100 (hs : q44 n S) (o : ℕ → ℕ) {a t u : ℕ}
    (room : a+t+u ≤ n) {m r : Multiset ℕ}
    (left : q8 (q39 n S o a t) m)
    (right : q8 (q39 n S o (a+t) u) r) :
    q8 (q39 n S o a (t+u)) (m+r) := by
  obtain ⟨eq,dis⟩ := q65 hs o room
  rw [eq]
  apply q103 le_sup_left le_sup_right _ left right
  intro e he
  rw [edgeSet_sup,Set.mem_union] at he
  exact ⟨fun h₂ h₁ => Set.disjoint_left.mp dis h₁ h₂,he.resolve_left⟩

def q50 (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Prop :=
  x < y ∧ y-x ∈ S ∧ o (y-x) ≤ x ∧ x < t+o (y-x)

instance (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Decidable (q50 S o t x y) := by
  unfold q50; infer_instance

def window (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : SimpleGraph (Fin k) where
  Adj x y := q50 S o t x.val y.val ∨ q50 S o t y.val x.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact (lt_irrefl _ h.1)⟩

instance (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : DecidableRel (window k S o t).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def q14 {k n : ℕ} [NeZero n] (a : ℕ) (hk : k≤n) : Fin k ↪ Fin n := {
    toFun x := (a : Fin n) + (x.val : Fin n)
    inj' := by
      intro x y eq
      have v := congrArg Fin.val (add_left_cancel eq)
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le hk),
        Nat.mod_eq_of_lt (y.isLt.trans_le hk),Fin.val_inj] using v }

theorem q71 (hs : q44 n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) :
    (window k S o t).map (q14 a hk) = q39 n S o a t := by
  let f := q14 a hk
  change (window k S o t).map f = _
  apply edgeSet_inj.mp
  ext e
  rw [edgeSet_map,Set.mem_image,q26 hs]
  have next (x y : Fin k) (d : ℕ) (eq : x.val+d=y.val) :
      s(f x,f y) = q27 (f x) d := by
    change s((a:Fin n)+(x.val:Fin n),(a:Fin n)+(y.val:Fin n)) = s((a:Fin n)+(x.val:Fin n),((a:Fin n)+(x.val:Fin n))+(d:Fin n))
    rw [←eq,Nat.cast_add,add_assoc]
  have fwd (x y : Fin k) (hxy : q50 S o t x.val y.val) :
      ∃ i d, a ≤ i ∧ i<a+t ∧ d∈S ∧ s(f x,f y) = q97 n o i d := by
    let d := y.val-x.val
    obtain ⟨lt,hd,lo,hi⟩ := hxy
    refine ⟨a+(x.val-o d),d,by omega,by dsimp [d]; omega,hd,?_⟩
    rw [next x y d (by dsimp [d]; omega)]
    unfold q97
    congr 1
    change (a:Fin n)+(x.val:Fin n) = _
    rw [← Nat.cast_add]
    congr 1
    dsimp [d]
    omega
  constructor
  · rintro ⟨q,hq,rfl⟩
    induction q using Sym2.ind with
    | h x y =>
      rcases hq with hxy|hyx
      · exact fwd x y hxy
      · obtain ⟨i,d,lo,hi,hd,eq⟩ := fwd y x hyx
        exact ⟨i,d,lo,hi,hd,Sym2.eq_swap.trans eq⟩
  · rintro ⟨i,d,lo,hi,hd,rfl⟩
    have lim := bound d hd
    have pos := (hs d hd).1
    let x : Fin k := ⟨i-a+o d,by omega⟩
    let y : Fin k := ⟨x.val+d,by dsimp [x]; omega⟩
    refine ⟨s(x,y),Or.inl ?_,?_⟩
    · dsimp [q50,x,y]
      simpa only [Nat.add_sub_cancel_left] using
        (show i-a+o d < i-a+o d+d ∧ d∈S ∧ o d ≤ i-a+o d ∧ i-a+o d<t+o d from
          ⟨by omega,hd,by omega,by omega⟩)
    · change s(f x,f y) = _
      rw [next x y d rfl]
      unfold q97
      congr 1
      change (a:Fin n)+((i-a+o d : ℕ):Fin n) = _
      rw [← Nat.cast_add]
      congr 1
      omega

theorem q102 (hs : q44 n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) {m : Multiset ℕ}
    (h : q8 (window k S o t) m) : q8 (q39 n S o a t) m := by
  exact q71 hs o hk bound a ▸ q77 (q14 a hk) h

end TwoHams.JGraph
end

/- JGraphPacking -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

def q82 (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (m : Multiset ℕ) :=
  ∀ a, a+t ≤ n → q8 (q39 n S o a t) m

theorem q87 (hs : q44 n S) : q82 n S o 0 0 := by
  classical
  intro a _
  refine ⟨0,?_,rfl⟩
  intro e he
  have h := (q26 hs o a 0 e).mp (mem_edgeFinset.mp he)
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

theorem q82.add {t u : ℕ} {m r : Multiset ℕ} (h : q82 n S o t m)
    (g : q82 n S o u r) (hs : q44 n S) : q82 n S o (t+u) (m+r) := by
  intro a room
  exact q100 hs o (by omega) (h a (by omega)) (g (a+t) (by omega))

theorem q88 (x y z i j k : ℕ) :
    q41 (x+i) (y+j) (z+k) = q41 x y z + q41 i j k := by
  simp only [q41,rep,Multiset.replicate_add]
  ac_rfl

theorem q89 {t x y z b i j k : ℕ} (hs : q44 n S)
    (tile : q82 n S o b (q41 i j k))
    (bg : b ≤ t) (ix : i ≤ x) (jy : j ≤ y) (kz : k ≤ z)
    (rest : q82 n S o (t-b) (q41 (x-i) (y-j) (z-k))) :
    q82 n S o t (q41 x y z) := by
  simpa only [←q88,Nat.sub_add_cancel bg,Nat.sub_add_cancel ix,
    Nat.sub_add_cancel jy,Nat.sub_add_cancel kz] using rest.add tile hs

structure q4 where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : List (List ℕ)
  deriving DecidableEq

def q4.vertices (p : q4) (k : ℕ) [NeZero k] : List (List (Fin k)) :=
  p.rows.map (List.map fun v : ℕ => (v : Fin k))

def q4.CheckedWith (p : q4) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let k := p.cells+pad+1
  let G := window k S o p.cells
  let C := Table.cycles G (p.vertices k)
  (∀ i j, G.Adj i j → (C.filter fun c => decide (s(i,j) ∈ c.edges)).length = 1) ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = q41 p.x p.y p.z + extra ∧
    0 < p.cells ∧ 3*p.x+4*p.y+5*p.z+extra.sum=w*p.cells

instance (p : q4) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedWith extra w pad S o) := by unfold q4.CheckedWith; infer_instance

abbrev q4.Checked (p : q4) := p.CheckedWith 0

theorem q4.packWith {p : q4} {extra : Multiset ℕ} {w pad : ℕ} (hs : q44 n S)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1) (room : p.cells+pad+1 ≤ n)
    (h : p.CheckedWith extra w pad S o) : q82 n S o p.cells (q41 p.x p.y p.z + extra) := by
  intro a _
  apply q102 hs o room (fun d hd => by have := bound d hd; omega)
  exact Table.realizes _ (p.vertices _) _ h.1 h.2.1

def q4.Usable (p : q4) (P : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z ∧ P (x-p.x) (y-p.y) (z-p.z)

instance (p : q4) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] (x y z : ℕ) :
    Decidable (p.Usable P x y z) := by unfold q4.Usable; infer_instance

theorem q68 (hs : q44 n S) {w pad : ℕ} (positive : 0 < w)
    (B : List q4) (P : ℕ → ℕ → ℕ → Prop)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (available : ∀ p ∈ B, q82 n S o p.cells (q41 p.x p.y p.z))
    (q101 : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    q82 n S o t (q41 x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases zero : x+y+z=0
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      have ht : t=0 := by simpa [Nat.ne_of_gt positive] using total.symm
      subst t
      simpa [q41,rep] using (q87 (o := o) hs)
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := q101 x y z ok (by omega) (by simp [total])
    have check := tables p hp
    have eq : 3*p.x+4*p.y+5*p.z = w*p.cells := by simpa using check.2.2.2
    have lower : p.cells ≤ t := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt positive
      omega
    apply q89 (i := p.x) (j := p.y) (k := p.z) (b := p.cells) hs (available p hp) lower hx hy hz
    apply ih _ (by have hc : 0 < p.cells := check.2.2.1; omega) _ _ _ _ hP
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega

theorem q83 (hs : q44 n S) {w pad : ℕ} (positive : 0 < w)
    (B : List q4) (P : ℕ → ℕ → ℕ → Prop)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (room : ∀ p ∈ B, p.cells+pad+1 ≤ n)
    (q101 : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    q82 n S o t (q41 x y z) := by
  apply q68 hs positive B P tables _ q101 t x y z total ok
  intro p hp
  simpa using q4.packWith hs bound (room p hp) (tables p hp)

end TwoHams.JGraph
end

/- JGraph5 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width5

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3,4,6}
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | _ => 0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def q78 : List q4 := [
  ⟨1,0,0,1,
    [[0,6,3,2,4]]⟩,
  ⟨3,1,3,0,
    [[0,6,2,4], [1,7,4,5], [2,8,5,3], [3,4,6]]⟩,
  ⟨3,2,1,1,
    [[0,6,4], [1,7,4,3,5], [3,2,6], [2,8,5,4]]⟩,
  ⟨4,0,5,0,
    [[0,6,2,4], [1,7,4,5], [2,8,5,3], [3,7,5,6], [3,9,6,4]]⟩,
  ⟨4,4,2,0,
    [[0,6,2,4], [1,7,5], [2,8,5,3], [4,3,7], [3,9,6], [4,6,5]]⟩,
  ⟨5,3,4,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [4,10,7], [5,7,6,8]]⟩,
  ⟨5,5,0,2,
    [[0,6,7,3,4], [2,8,6,9,3], [2,6,4], [5,4,8], [1,7,5], [3,5,6], [4,10,7]]⟩,
  ⟨5,7,1,0,
    [[0,6,4], [3,9,6,5], [4,10,7], [1,7,5], [3,7,6], [2,4,3], [5,4,8], [2,8,6]]⟩,
  ⟨6,2,6,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,10,7,6], [5,6,8], [4,5,9,7], [5,11,8,7]]⟩,
  ⟨6,6,3,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [4,10,7], [5,9,7], [5,11,8], [6,8,7]]⟩,
  ⟨6,10,0,0,
    [[0,6,4], [1,7,5], [2,8,4], [3,2,6], [3,9,7], [3,5,4], [4,10,7], [5,11,8], [6,5,9], [6,8,7]]⟩,
  ⟨7,5,5,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [5,9,7], [5,11,8], [6,12,9,8], [7,6,10], [4,10,8,7]]⟩,
  ⟨7,9,2,0,
    [[0,6,2,4], [1,7,5], [2,8,4,3], [3,7,6], [4,6,5], [5,11,8], [3,9,5], [6,12,9], [6,10,8], [4,10,7], [7,9,8]]⟩,
  ⟨8,12,1,0,
    [[0,6,7,4], [2,8,4], [3,2,6], [3,9,7], [3,5,4], [4,10,6], [5,6,8], [5,11,9], [1,7,5], [6,12,9], [7,13,10], [8,7,11], [8,10,9]]⟩]

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev q90 (x y z : ℕ) : Prop :=
  (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0) ∧ (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z)

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem q98 : ∀ p ∈ q78, p.Checked 5 5 S o := by decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem q101 (x y z : ℕ) (ok : q90 x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%5=0) : ∃ p ∈ q78, p.Usable q90 x y z := by
  by_cases large : 13 ≤ x
  · refine ⟨q78[10],by decide,?_⟩
    change 10 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ q90 (x-10) (y-0) (z-0)
    unfold q90 at *
    omega
  by_cases large : 7 ≤ y
  · refine ⟨q78[3],by decide,?_⟩
    change 0 ≤ x ∧ 5 ≤ y ∧ 0 ≤ z ∧ q90 (x-0) (y-5) (z-0)
    unfold q90 at *
    omega
  by_cases large : 3 ≤ z
  · refine ⟨q78[0],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ z ∧ q90 (x-0) (y-0) (z-1)
    unfold q90 at *
    omega
  have finite : ∀ i : Fin 13, ∀ j : Fin 7, ∀ k : Fin 3, q90 i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%5=0 →
      ∃ p ∈ q78, p.Usable q90 i j k := by decide +kernel
  exact finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pack345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=5*t) (ok : (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0) ∧ (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z)) : q82 n S o t (q41 x y z) := by
  have hs : q44 n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ q78, p.cells+5+1 ≤ 15 := by decide
  exact q83 hs (by decide) q78 q90 (by decide) q98
    (fun p hp => (fits p hp).trans hn) q101 t x y z total ok

end TwoHams.JGraph.Width5
end

/- EvenFiveSwitch -/
section
open SimpleGraph AlspachConjecture OMA.AlspachSwitch Multiset
namespace TwoHams.FiveSwitch

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev W := Fin 10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev headGraph := JGraph.window 10 JGraph.Width5.S JGraph.Width5.o 4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev headEdges := headGraph.edgeFinset.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def rows (z : W) : List (List W) :=
  if z=5 then [[0,2,8,5,4],[0,5,6],[1,5,7],[2,4,6],[3,4,7],[3,6,9]]
  else if z=7 then [[0,2,8,5,6],[0,4,7],[1,5,7],[2,4,6],[3,4,5],[3,6,9]]
  else [[0,2,8,5,4],[0,6,9],[1,5,7],[2,4,6],[3,4,7],[3,5,6]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def q91 (z : W) : q10 W := Table.cycles (completeGraph W) (rows z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem q92 : q0 (0 : W) 3 2 headEdges = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem q95 : ∀ z : W, z≠2 → q0 0 3 z headEdges=1 →
    q1 (q91 z) = headEdges.map (q17 0 3 2 z) ∧
    lengths (q91 z) = rep 5 3 + {5} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem repair {n : ℕ} (f : W ↪ Fin n) (P : q10 (Fin n))
    (M : Multiset (Sym2 (Fin n))) (hm : BHP.MatchingOrEmpty M)
    (q81 : q1 P + M + headEdges.map (Sym2.map f) = q5 (Fin n)) :
    ∃ Q : q10 (Fin n), q1 Q + M = q5 (Fin n) ∧
      lengths Q = (rep 5 3 + {5}) + lengths P := by
  classical
  obtain ⟨z,ne,inc,R,N,matching,_,len,cover⟩ := BHP.embedded_mixed_switch f 0 3 2
    (by decide) headEdges q92 0 (by simp [q0]) (by simp) P M hm (by simpa using q81)
  obtain ⟨cert,size⟩ := q95 z ne inc
  let g : completeGraph W →g completeGraph (Fin n) := ⟨f,fun h => f.injective.ne h⟩
  let lift := BHP.liftCycle g f.injective
  have transport (C : q10 W) : q1 (C.map lift) = (q1 C).map (Sym2.map f) := by
    induction C using Multiset.induction_on with
    | empty => rfl
    | cons c C ih =>
      rw [map_cons,show q1 (lift c ::ₘ _) = ((lift c).edges : Multiset _) + q1 (C.map lift) from cons_bind ..,
        show q1 (c ::ₘ C) = (c.edges : Multiset _) + q1 C from cons_bind .., Multiset.map_add,ih]
      congr 1
      exact congrArg (fun L : List (Sym2 (Fin n)) => (L : Multiset (Sym2 (Fin n)))) (c.walk.edges_map g)
  let F := (q91 z).map lift
  have done : q1 (F+R) + N = q5 (Fin n) := by
    rw [show q1 (F+R)=q1 F+q1 R from add_bind .., add_assoc,add_comm (q1 F)]
    simpa [F,transport,cert] using cover
  obtain ⟨Q,hQ,lQ⟩ := BHP.restore_matching _ M N (F+R) matching done
  refine ⟨Q,hQ,?_⟩
  change lengths Q = lengths (F+R) at lQ
  change lengths R = lengths P at len
  rw [lQ, lengths, Multiset.map_add]
  exact congrArg₂ (·+·) ((BHP.lengths_lift g f.injective _).trans size) len

end TwoHams.FiveSwitch
end

/- Packing -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

theorem q37 (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, q9 D e = q9 C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer .. 
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold q9
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem q25 {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < q9 C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem q66 [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, q9 C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < q9 C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := q37 C hs
  refine ⟨D,(q11 _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

end BHP
end

/- MatchingEdgeModel -/
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    MatchingOrEmpty I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine Or.inr ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
theorem q12 (C : q10 V) (e : Sym2 V) :
    (q1 C).count e = q9 C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [q1,q9]
  | cons c C ih =>
    rw [show q1 (c ::ₘ C) = (c.edges : Multiset _) + q1 C from cons_bind ..,
      count_add, ih,q74]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
theorem realizes_off_matching (I : (completeGraph V).Subgraph) (P : q10 V)
    (q81 : q1 P + I.spanningCoe.edgeFinset.val = q5 V) :
    ∃ D : Multiset (SimpleGraph.Cycle (completeGraph V \ I.spanningCoe)),
      IsCycleDecomposition _ D ∧ lengths D = lengths P := by
  classical
  apply q66 P
  intro e
  have h := congrArg (count e) q81
  rw [count_add,q12] at h
  induction e using Sym2.ind with
  | h a b =>
    rw [q20] at h
    by_cases hi : I.Adj a b
    · have one := nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
        (mem_edgeFinset.mpr hi : s(a,b) ∈ I.spanningCoe.edgeFinset)
      change q9 P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [if_neg (fun hh => hh.2 hi)]
      rw [one,if_neg (I.adj_sub hi)] at h
      omega
    · have zero := count_eq_zero_of_notMem (show s(a,b) ∉ I.spanningCoe.edgeFinset.val from
        fun hm => hi (mem_edgeFinset.mp hm))
      change q9 P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [zero,add_zero] at h
      by_cases eq : a = b <;> simpa [eq,hi] using h

open Classical in
theorem matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = q5 V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,q20]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := fun h => I.adj_sub h
    split_ifs <;> grind

open Classical in
theorem packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (model : G.edgeFinset.val + M = q5 V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : q10 V, lengths P = lengths D ∧ q1 P + M = q5 V := by
  classical
  obtain ⟨P,lp,cov⟩ := q37 (H := completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : q1 P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [q12,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((q11 _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (q25 (by omega : 0 < q9 D e)))

end BHP
end

/- EvenFive -/
section
open SimpleGraph AlspachConjecture OMA.AlspachSwitch
namespace TwoHams
open JGraph

theorem q51 {n x : ℕ} [NeZero n] (hn : 16 ≤ n) (mod : n%6=4)
    (wt : 3*x+5=5*n) {b : Multiset ℕ} (bulkPart : q53 n 5 b) :
    q58 n ((rep x 3 + {5}) + b) := by
  classical
  obtain ⟨J,hJ,sub,bulkCycles⟩ := bulkPart
  let K := completeGraph (Fin n) \ J.spanningCoe
  let S := Width5.S
  let o := Width5.o
  let H := q39 n S o 0 4
  let T := q39 n S o 4 (n-4)
  let f := q14 (n:=n) 0 (by omega : 10 ≤ n)
  have short : q44 n S := by
    intro j hj
    simp only [S,Width5.S,Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  have split : Circulant n (q93 5) = H ⊔ T ∧ Disjoint H.edgeSet T.edgeSet := by
    have split := q65 short o (a:=0) (t:=4) (u:=n-4) (by omega)
    simpa only [Nat.zero_add,show 4+(n-4)=n by omega,q81 short o,show q93 5=S by decide] using split
  have head : FiveSwitch.headGraph.map f = H :=
    q71 short o (by omega) (by decide) 0
  have cycles : q8 T (rep (10*(n/6)) 3) := by
    have t := Width5.pack345 (n:=n) (by omega) (n-4) (10*(n/6)) 0 0 (by omega)
      (by constructor <;> omega)
    simpa [T,q41,rep] using t 4 (by omega)
  have hH : H ≤ K := le_sup_left.trans (split.1 ▸ sub)
  have hT : T ≤ K := le_sup_right.trans (split.1 ▸ sub)
  have off : q8 (K \ H) (rep (10*(n/6)) 3 + b) := by
    rw [split.1] at bulkCycles
    apply q103 (G:=T) (H:=K \ (H ⊔ T)) _ _ _ cycles bulkCycles
    · intro u v ht
      exact ⟨hT ht,fun hh => (Set.disjoint_left.mp split.2 : ∀ ⦃e⦄, e∈H.edgeSet → e∈T.edgeSet → False) (show s(u,v)∈H.edgeSet from hh) ht⟩
    · intro u v ht
      exact ⟨ht.1,fun hh => ht.2 (Or.inl hh)⟩
    · intro e he
      induction e using Sym2.ind with
      | h u v =>
        change K.Adj u v ∧ ¬H.Adj u v at he
        change (K.Adj u v ∧ ¬(H.Adj u v ∨ T.Adj u v)) ↔ ¬T.Adj u v
        tauto
  obtain ⟨C,cov,sizes⟩ := off
  let M := J.spanningCoe.edgeFinset.val
  have headEdges : H.edgeFinset.val = FiveSwitch.headEdges.map (Sym2.map f) := by
    apply (Multiset.Nodup.ext H.edgeFinset.nodup (Multiset.Nodup.map (Sym2.map.injective f.injective)
      (show FiveSwitch.headEdges.Nodup from Finset.nodup _))).mpr
    intro e
    simp only [Multiset.mem_map,Finset.mem_val,mem_edgeFinset,←head,edgeSet_map,Set.mem_image]
    rfl
  have model : (K \ H).edgeFinset.val + (M + FiveSwitch.headEdges.map (Sym2.map f)) = q5 (Fin n) := by
    rw [←headEdges,add_comm M H.edgeFinset.val,←add_assoc]
    have subE : H.edgeFinset ⊆ K.edgeFinset := fun _ h => mem_edgeFinset.mpr
      (edgeSet_mono hH (mem_edgeFinset.mp h))
    rw [edgeFinset_sdiff]
    change (K.edgeFinset.val-H.edgeFinset.val+H.edgeFinset.val)+M = _
    rw [tsub_add_cancel_of_le (Finset.val_le_iff.mpr subE)]
    exact BHP.matching_complement_edges J
  obtain ⟨P,len,cover⟩ := BHP.packing_from_decomposition (G:=K \ H) (M + FiveSwitch.headEdges.map (Sym2.map f))
    (by convert model using 2; congr!) (BHP.change_decomposition_instances cov)
  obtain ⟨Q,done,lQ⟩ := FiveSwitch.repair f P M (BHP.perfect_matching_edges J hJ) (by
    simpa only [add_assoc] using cover)
  obtain ⟨F,hF,fSize⟩ := BHP.realizes_off_matching J Q done
  refine ⟨J,hJ,F,BHP.change_decomposition_instances hF,?_⟩
  rw [fSize,lQ,len,sizes,show x=5+10*(n/6) by omega]
  simp only [rep,Multiset.replicate_add]
  abel

end TwoHams
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H2_R1.H3]
  intro n ev hn inst x b mod wt bulk
  exact q51 hn mod wt bulk
