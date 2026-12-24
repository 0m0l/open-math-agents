import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib


/- Standalone replay of the UniqueTwo/triple dodecagon-chain scout.
All new source declarations retain their explicit cubic, girth, and uniqueness assumptions. -/


-- Source: girth12-q2/CleanDodecagonChain.lean

namespace CleanDodecagonChain
open SimpleGraph Function

abbrev Region := Fin 12 ⊕ (Fin 10 ⊕ Fin 10)

def inner (i : Fin 10) : Fin 12 := ⟨i.val + 2, by omega⟩
lemma inner_injective : Injective inner := by decide
lemma inner_ne_attachment : ∀ i, inner i ≠ 0 ∧ inner i ≠ 1 := by decide

def vertex {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G) : Region → V
  | .inl i => c i
  | .inr (.inl i) => a (inner i)
  | .inr (.inr i) => b (inner i)

lemma vertex_injective {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : Injective (vertex c a b) := by
  intro r s h
  cases r with
  | inl i =>
    cases s with
    | inl j => exact congrArg Sum.inl (c.injective h)
    | inr s =>
      cases s with
      | inl j =>
        exfalso
        rcases hac _ _ h.symm with hj | hj
        · exact (inner_ne_attachment j).1 hj
        · exact (inner_ne_attachment j).2 hj
      | inr j =>
        exfalso
        rcases hbc _ _ h.symm with hj | hj
        · exact (inner_ne_attachment j).1 hj
        · exact (inner_ne_attachment j).2 hj
  | inr r =>
    cases r with
    | inl i =>
      cases s with
      | inl j =>
        exfalso
        rcases hac _ _ h with hi | hi
        · exact (inner_ne_attachment i).1 hi
        · exact (inner_ne_attachment i).2 hi
      | inr s =>
        cases s with
        | inl j =>
          exact congrArg (fun k => Sum.inr (Sum.inl k))
            (inner_injective (a.injective h))
        | inr j => exact False.elim (hab _ _ h)
    | inr i =>
      cases s with
      | inl j =>
        exfalso
        rcases hbc _ _ h with hi | hi
        · exact (inner_ne_attachment i).1 hi
        · exact (inner_ne_attachment i).2 hi
      | inr s =>
        cases s with
        | inl j => exact False.elim (hab _ _ h.symm)
        | inr j =>
          exact congrArg (fun k => Sum.inr (Sum.inr k))
            (inner_injective (b.injective h))

-- Central cycle vertices 0,1 are the first shared edge, and 2,3 the second.
-- The outside faces are traversed in reverse along their other eleven edges.
def order : Fin 32 → Region :=
  ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6),
    .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1),
    .inr (.inl 0), .inl 1, .inl 2, .inr (.inr 9), .inr (.inr 8), .inr (.inr 7),
    .inr (.inr 6), .inr (.inr 5), .inr (.inr 4), .inr (.inr 3), .inr (.inr 2),
    .inr (.inr 1), .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7,
    .inl 8, .inl 9, .inl 10, .inl 11]

set_option maxRecDepth 100000 in
lemma order_injective : Injective order := by decide

/-- Three dodecagons forming a clean chain give a C32. No girth, transitivity,
or coloring hypothesis is needed once these exact intersection data are known. -/
theorem cycle32_of_clean_chain {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : cycleGraph 32 ⊑ G := by
  let f : Fin 32 → V := fun i => vertex c a b (order i)
  have hinj : Injective f := (vertex_injective c a b hac hbc hab).comp order_injective
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (1 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 0)
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := hinj
  }⟩
  intro i j hij
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

end CleanDodecagonChain


-- Source: girth12-q2/ShortDetourCycle.lean

namespace ShortDetourCycle
open SimpleGraph

/-- A detour avoiding an edge gives a cycle through that edge, without adding
vertices or increasing the detour length. -/
theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)

/-- In a bipartite graph of girth at least twelve, a detour of at most twelve
edges forces a dodecagon through the avoided edge. -/
theorem cycle12_through_edge_of_short_detour {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (hlen : p.length ≤ 12) (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length = 12 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  obtain ⟨q, hq, hlenq, he, hs⟩ := cycle_through_edge_of_detour hxy p havoid
  have hlo := hmin x q hq
  have hp := two_colorable_iff_forall_loop_even.mp hbip x q
  obtain ⟨n, hn⟩ := hp
  exact ⟨q, hq, by omega, he, hs⟩

end ShortDetourCycle


-- Source: girth12-q2/DodecagonArcs.lean

namespace DodecagonArcs
open SimpleGraph
open Fin.NatCast

lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

/-- Every two vertices on a dodecagon admit a walk of at most six edges
which remains inside that dodecagon. -/
theorem exists_short_walk {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩

end DodecagonArcs


-- Source: girth12-q2/DodecagonSupport.lean

namespace DodecagonSupport
open SimpleGraph

/-- A closed dodecagon walk gives a graph copy with exactly the same support. -/
theorem exists_copy_of_cycle12 {V : Type*} {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) (hp : p.IsCycle) (hlen : p.length = 12) :
    ∃ c : (cycleGraph 12).Copy G, Set.range c = {v | v ∈ p.support} := by
  let f : Fin 12 → V := fun i => p.getVert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  have hadj : ∀ i : Fin 12, G.Adj (f i) (f (i + 1)) := by
    intro i
    dsimp [f]
    by_cases hsmall : i.val + 1 < 12
    · rw [Fin.val_add_one_of_lt' hsmall]
      exact p.adj_getVert_succ (by omega)
    · have hlast : i.val = 11 := by omega
      have hzero : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one, hlast]
      rw [hzero]
      have he := p.adj_getVert_succ (by omega : i.val < p.length)
      have hend : p.getVert (i.val + 1) = p.getVert 0 := by
        rw [show i.val + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
      rwa [hend] at he
  let c : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := f
      map_rel' := by
        intro i j hij
        rw [cycleGraph_adj] at hij
        rcases hij with hij | hij
        · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
          rw [heq]
          exact (hadj j).symm
        · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
          rw [heq]
          exact hadj i
    }
    injective' := hinj
  }
  refine ⟨c, ?_⟩
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hv
    obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hilast : i = 12
    · refine ⟨0, ?_⟩
      change p.getVert 0 = v
      rw [hilast, ← hlen, Walk.getVert_length] at hi
      simpa only [Walk.getVert_zero] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

end DodecagonSupport


-- Source: girth12-q2/OuterDodecagons.lean

namespace OuterDodecagons
open SimpleGraph

/-- If every dodecagon through a connector edge must contain z, two outer
 dodecagons avoiding z and the opposite connector endpoints cannot meet. -/
theorem disjoint_of_forced_vertex {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (a b : (cycleGraph 12).Copy G) {x y z : V}
    (hx : x ∈ Set.range a) (hy : y ∈ Set.range b) (hxy : G.Adj x y)
    (hyNotA : y ∉ Set.range a) (hxNotB : x ∉ Set.range b)
    (hzNotA : z ∉ Set.range a) (hzNotB : z ∉ Set.range b)
    (hforced : ∀ q : G.Walk x x, q.IsCycle → q.length = 12 →
      s(x,y) ∈ q.edges → z ∈ q.support) :
    Disjoint (Set.range a) (Set.range b) := by
  classical
  apply Set.disjoint_left.mpr
  intro w hwa hwb
  obtain ⟨pa, hpaLen, hpaS⟩ := DodecagonArcs.exists_short_walk a hx hwa
  obtain ⟨pb, hpbLen, hpbS⟩ := DodecagonArcs.exists_short_walk b hy hwb
  have hpaAvoid : s(x,y) ∉ pa.edges := by
    intro he
    exact hyNotA (hpaS y (pa.snd_mem_support_of_mem_edges he))
  have hpbAvoid : s(x,y) ∉ pb.edges := by
    intro he
    exact hxNotB (hpbS x (pb.fst_mem_support_of_mem_edges he))
  let p : G.Walk y x := pb.append pa.reverse
  have hpLen : p.length ≤ 12 := by
    simp only [p, Walk.length_append, Walk.length_reverse]
    omega
  have hpAvoid : s(x,y) ∉ p.edges := by
    simp only [p, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    exact not_or.mpr ⟨hpbAvoid, hpaAvoid⟩
  have hpS : ∀ v ∈ p.support, v ∈ Set.range a ∨ v ∈ Set.range b := by
    intro v hv
    simp only [p, Walk.support_append, Walk.support_reverse, List.mem_append] at hv
    rcases hv with hv | hv
    · exact Or.inr (hpbS v hv)
    · exact Or.inl (hpaS v (List.mem_reverse.mp (List.mem_of_mem_tail hv)))
  obtain ⟨q, hq, hqLen, hqEdge, hqS⟩ :=
    ShortDetourCycle.cycle12_through_edge_of_short_detour hbip hmin hxy p hpLen hpAvoid
  have hz := hqS z (hforced q hq hqLen hqEdge)
  simp only [List.mem_cons] at hz
  rcases hz with hz | hz
  · exact hzNotA (hz ▸ hx)
  · rcases hpS z hz with hz | hz
    · exact hzNotA hz
    · exact hzNotB hz

end OuterDodecagons


-- Source: girth12-q2/LocalDodecagonChain.lean

namespace LocalDodecagonChain
open SimpleGraph

lemma not_mem_other_cycle {V : Type*} {G : SimpleGraph V}
    (c a : (cycleGraph 12).Copy G) (p q j : Fin 12)
    (ha0 : a 0 = c p) (ha1 : a 1 = c q)
    (hac : ∀ i k, a i = c k → i = 0 ∨ i = 1) (hjp : j ≠ p) (hjq : j ≠ q) :
    c j ∉ Set.range a := by
  rintro ⟨i, hi⟩
  rcases hac i j hi with rfl | rfl
  · exact hjp (c.injective (ha0.symm.trans hi)).symm
  · exact hjq (c.injective (ha1.symm.trans hi)).symm

/-- Local dodecagon-chain criterion. Outer-face disjointness follows from
uniqueness of the central connector's dodecagon support, expressed here by
one forced central vertex. This statement assumes no global edge coloring. -/
theorem cycle32_of_local_unique_edge {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c a b : (cycleGraph 12).Copy G)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hforced : ∀ q : G.Walk (c 1) (c 1), q.IsCycle → q.length = 12 →
      s(c 1,c 2) ∈ q.edges → c 4 ∈ q.support) : cycleGraph 32 ⊑ G := by
  have hx : c 1 ∈ Set.range a := ⟨1, ha1⟩
  have hy : c 2 ∈ Set.range b := ⟨0, hb0⟩
  have hxy : G.Adj (c 1) (c 2) := c.toHom.map_rel' (by decide)
  have hnA2 := not_mem_other_cycle c a 0 1 2 ha0 ha1 hac (by decide) (by decide)
  have hnB1 := not_mem_other_cycle c b 2 3 1 hb0 hb1 hbc (by decide) (by decide)
  have hnA4 := not_mem_other_cycle c a 0 1 4 ha0 ha1 hac (by decide) (by decide)
  have hnB4 := not_mem_other_cycle c b 2 3 4 hb0 hb1 hbc (by decide) (by decide)
  have hd := OuterDodecagons.disjoint_of_forced_vertex hbip hmin a b hx hy hxy
    hnA2 hnB1 hnA4 hnB4 hforced
  apply CleanDodecagonChain.cycle32_of_clean_chain c a b ha0 ha1 hb0 hb1 hac hbc
  intro i j heq
  apply Set.disjoint_left.mp hd (show a i ∈ Set.range a from ⟨i, rfl⟩)
  exact ⟨j, heq.symm⟩


/-- The connector-uniqueness premise follows from having only the two displayed
cycle supports through its first endpoint. The outer cycles need not be
assumed disjoint. -/
theorem cycle32_of_two_supports_at_connector {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c a b : (cycleGraph 12).Copy G)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hcover : ∀ d : (cycleGraph 12).Copy G, c 1 ∈ Set.range d →
      Set.range d = Set.range a ∨ Set.range d = Set.range c) : cycleGraph 32 ⊑ G := by
  apply cycle32_of_local_unique_edge hbip hmin c a b ha0 ha1 hb0 hb1 hac hbc
  intro q hq hlen he
  obtain ⟨d, hd⟩ := DodecagonSupport.exists_copy_of_cycle12 q hq hlen
  have hx : c 1 ∈ Set.range d := by
    rw [hd]
    exact q.start_mem_support
  rcases hcover d hx with ha | hc
  · have hy : c 2 ∈ Set.range d := by
      rw [hd]
      exact q.snd_mem_support_of_mem_edges he
    have hn := not_mem_other_cycle c a 0 1 2 ha0 ha1 hac (by decide) (by decide)
    exact False.elim (hn (ha ▸ hy))
  · have hz : c 4 ∈ Set.range d := by
      rw [hc]
      exact ⟨4, rfl⟩
    rwa [hd] at hz

end LocalDodecagonChain


-- Source: girth12-q2/LocalPairPropagation.lean

namespace LocalPairPropagation
open SimpleGraph

/-- The two neighbors used by a displayed cycle at a vertex. -/
def Port {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (v w : V) : Prop :=
  ∃ i j : Fin 12, c i = v ∧ c j = w ∧ (cycleGraph 12).Adj i j

/-- If two dodecagons agree on their used neighbors at every common vertex,
then one common vertex forces their whole supports to agree. This is the
propagation step excluding the uniform local (0,2,2) configuration. -/
theorem ranges_eq_of_local_agreement {V : Type*} {G : SimpleGraph V}
    (c d : (cycleGraph 12).Copy G)
    (hstart : ∃ v, v ∈ Set.range c ∧ v ∈ Set.range d)
    (hagree : ∀ v, v ∈ Set.range c → v ∈ Set.range d →
      ∀ w, Port c v w → Port d v w) : Set.range c = Set.range d := by
  have hwalk : ∀ {i j : Fin 12} (p : (cycleGraph 12).Walk i j),
      c i ∈ Set.range d → c j ∈ Set.range d := by
    intro i j p
    induction p with
    | nil => exact id
    | @cons i k j hik p ih =>
      intro hi
      apply ih
      obtain ⟨r, s, _, hs, _⟩ := hagree (c i) ⟨i, rfl⟩ hi (c k) ⟨i, k, rfl, rfl, hik⟩
      exact ⟨s, hs⟩
  have hsub : Set.range c ⊆ Set.range d := by
    obtain ⟨v, ⟨i, hi⟩, hdi⟩ := hstart
    rintro _ ⟨j, rfl⟩
    obtain ⟨p⟩ := (cycleGraph_connected (n := 11)).preconnected i j
    exact hwalk p (hi ▸ hdi)
  apply Set.eq_of_subset_of_ncard_le hsub
  have hc : (Set.range c).ncard = 12 := by
    simpa using Set.ncard_range_of_injective c.injective
  have hd : (Set.range d).ncard = 12 := by
    simpa using Set.ncard_range_of_injective d.injective
  rw [hc, hd]

end LocalPairPropagation


-- Source: girth12-q2/InducedDodecagon.lean

namespace InducedDodecagon
open SimpleGraph LocalPairPropagation

/-- A shortest dodecagon has no chord. -/
theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := DodecagonArcs.exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      ShortDetourCycle.cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'

lemma port_iff_adj_mem {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) {v w : V} (hv : v ∈ Set.range c) :
    Port c v w ↔ G.Adj v w ∧ w ∈ Set.range c := by
  constructor
  · rintro ⟨i, j, rfl, rfl, hij⟩
    exact ⟨c.toHom.map_rel' hij, ⟨j, rfl⟩⟩
  · rintro ⟨hvw, hw⟩
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, rfl⟩ := hw
    exact ⟨i, j, rfl, rfl, (copy_adj_iff hmin c i j).mp hvw⟩

lemma port_iff_of_range_eq {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c d : (cycleGraph 12).Copy G) (heq : Set.range c = Set.range d)
    {v w : V} (hv : v ∈ Set.range c) : Port c v w ↔ Port d v w := by
  rw [port_iff_adj_mem hmin c hv, port_iff_adj_mem hmin d (heq ▸ hv), heq]

end InducedDodecagon


-- Source: girth12-q2/UniformTwoSupports.lean

namespace UniformTwoSupports
open SimpleGraph LocalPairPropagation

/-- Exactly two distinct vertex supports of dodecagons through each vertex. -/
def TwoSupports {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ c d : (cycleGraph 12).Copy G,
    v ∈ Set.range c ∧ v ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
    ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
      Set.range e = Set.range c ∨ Set.range e = Set.range d

def LocalAgree {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ c d : (cycleGraph 12).Copy G, v ∈ Set.range c → v ∈ Set.range d →
    ∀ w, Port c v w → Port d v w

def transport {V : Type*} {G : SimpleGraph V} (e : G ≃g G)
    (c : (cycleGraph 12).Copy G) : (cycleGraph 12).Copy G := e.toCopy.comp c

lemma port_transport {V : Type*} {G : SimpleGraph V} (e : G ≃g G)
    (c : (cycleGraph 12).Copy G) (v w : V) :
    Port (transport e c) (e v) (e w) ↔ Port c v w := by
  constructor
  · rintro ⟨i, j, hi, hj, hij⟩
    exact ⟨i, j, e.injective hi, e.injective hj, hij⟩
  · rintro ⟨i, j, hi, hj, hij⟩
    exact ⟨i, j, congrArg e hi, congrArg e hj, hij⟩

lemma localAgree_transport {V : Type*} {G : SimpleGraph V} (e : G ≃g G)
    {v : V} (hv : LocalAgree G v) : LocalAgree G (e v) := by
  intro c d hc hd w hport
  let c' := transport e.symm c
  let d' := transport e.symm d
  have hc' : v ∈ Set.range c' := by
    obtain ⟨i, hi⟩ := hc
    refine ⟨i, ?_⟩
    change e.symm (c i) = v
    rw [hi, e.symm_apply_apply]
  have hd' : v ∈ Set.range d' := by
    obtain ⟨i, hi⟩ := hd
    refine ⟨i, ?_⟩
    change e.symm (d i) = v
    rw [hi, e.symm_apply_apply]
  have hp' : Port c' v (e.symm w) := by
    have he := (port_transport e.symm c (e v) w).mpr hport
    simpa [c'] using he
  have hdport := hv c' d' hc' hd' (e.symm w) hp'
  apply (port_transport e.symm d (e v) w).mp
  simpa [d'] using hdport

lemma cover_of_two_distinct {V : Type*} {G : SimpleGraph V}
    (htwo : TwoSupports G) {v : V} (c d : (cycleGraph 12).Copy G)
    (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
    ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
      Set.range e = Set.range c ∨ Set.range e = Set.range d := by
  obtain ⟨a, b, _, _, _, hcover⟩ := htwo v
  intro e he
  rcases hcover c hc with hca | hcb <;>
    rcases hcover d hd with hda | hdb <;>
    rcases hcover e he with hea | heb <;> aesop

/-- Vertex transitivity and exactly two dodecagon supports exclude the case
where the two supports use the same pair of neighbors at a vertex. -/
theorem not_same_pair {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G)
    (c d : (cycleGraph 12).Copy G) {v : V}
    (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
    ¬ (∀ w, Port c v w ↔ Port d v w) := by
  intro hsame
  have hcover := cover_of_two_distinct htwo c d hc hd hne
  have hrepr : ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
      ∀ w, Port e v w ↔ Port c v w := by
    intro e he w
    rcases hcover e he with hec | hed
    · exact InducedDodecagon.port_iff_of_range_eq hmin e c hec he
    · exact (InducedDodecagon.port_iff_of_range_eq hmin e d hed he).trans (hsame w).symm
  have hv : LocalAgree G v := by
    intro e f he hf w hp
    exact (hrepr f hf w).mpr ((hrepr e he w).mp hp)
  have hall : ∀ u, LocalAgree G u := by
    intro u
    obtain ⟨e, he⟩ := hvt v u
    exact he ▸ localAgree_transport e hv
  apply hne
  exact ranges_eq_of_local_agreement c d ⟨v, hc, hd⟩
    (fun u huc hud w hp => hall u c d huc hud w hp)

end UniformTwoSupports


-- Source: girth12-q2/CanonicalMatching.lean

namespace CanonicalMatching
open SimpleGraph LocalPairPropagation UniformTwoSupports

private lemma adj_iff : ∀ i j : Fin 12,
    (cycleGraph 12).Adj i j ↔ j = i + 1 ∨ j = i + 11 := by decide
private lemma step_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

private def ports {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 12).Copy G) (i : Fin 12) : Finset V := {c (i + 1), c (i + 11)}

private lemma port_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 12).Copy G) (i : Fin 12) (w : V) :
    Port c (c i) w ↔ w ∈ ports c i := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, k, hj, hk, hAdj⟩
    have hji := c.injective hj
    subst j
    rcases (adj_iff i k).mp hAdj with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  · rintro (rfl | rfl)
    · exact ⟨i, i + 1, rfl, rfl, (adj_iff _ _).mpr (Or.inl rfl)⟩
    · exact ⟨i, i + 11, rfl, rfl, (adj_iff _ _).mpr (Or.inr rfl)⟩

private lemma ports_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 12).Copy G) (i : Fin 12) : (ports c i).card = 2 := by
  have hn : c (i + 1) ≠ c (i + 11) := fun he => step_ne i (c.injective he)
  simp [ports, hn]

lemma port_adj {V : Type*} {G : SimpleGraph V} {c : (cycleGraph 12).Copy G}
    {v w : V} (h : Port c v w) : G.Adj v w := by
  obtain ⟨i, j, rfl, rfl, hij⟩ := h
  exact c.toHom.map_rel' hij

lemma port_symm {V : Type*} {G : SimpleGraph V} {c : (cycleGraph 12).Copy G}
    {v w : V} (h : Port c v w) : Port c w v := by
  obtain ⟨i, j, rfl, rfl, hij⟩ := h
  exact ⟨j, i, rfl, rfl, hij.symm⟩

private lemma inter_card_one {V : Type*} [DecidableEq V] (A B N : Finset V)
    (hA : A.card = 2) (hB : B.card = 2) (hN : N.card = 3)
    (hAN : A ⊆ N) (hBN : B ⊆ N) (hne : A ≠ B) : (A ∩ B).card = 1 := by
  have hu : (A ∪ B).card ≤ 3 := by
    simpa only [hN] using Finset.card_le_card (Finset.union_subset hAN hBN)
  have hi : (A ∩ B).card ≤ 2 := by
    simpa only [hA] using Finset.card_le_card (show A ∩ B ⊆ A from Finset.inter_subset_left)
  have he := Finset.card_inter_add_card_union A B
  have hn2 : (A ∩ B).card ≠ 2 := by
    intro htwo
    have ha : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hb : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (ha.symm.trans hb)
  omega

/-- A neighbor used by every dodecagon through v. In the uniform two-support
case this is the unique common edge of those two local cycle pairs. -/
def CommonPort {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  ∀ c : (cycleGraph 12).Copy G, v ∈ Set.range c → Port c v w

lemma common_iff_two {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (htwo : TwoSupports G) {v w : V} (c d : (cycleGraph 12).Copy G)
    (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
    CommonPort G v w ↔ Port c v w ∧ Port d v w := by
  constructor
  · intro h; exact ⟨h c hc, h d hd⟩
  · rintro ⟨hpc, hpd⟩ e he
    rcases cover_of_two_distinct htwo c d hc hd hne e he with hec | hed
    · exact (InducedDodecagon.port_iff_of_range_eq hmin e c hec he).mpr hpc
    · exact (InducedDodecagon.port_iff_of_range_eq hmin e d hed he).mpr hpd

/-- The common edges form a canonical matching: each vertex has one common
neighbor. This is derived from q2, vertex transitivity, and cubic degree. -/
theorem existsUnique_common {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G) (v : V) :
    ∃! w, CommonPort G v w := by
  classical
  obtain ⟨c, d, hc, hd, hne, _⟩ := htwo v
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, hj⟩ := hd
  let A := ports c i
  let B := ports d j
  have hA : ∀ w, Port c (c i) w ↔ w ∈ A := port_mem c i
  have hB : ∀ w, Port d (c i) w ↔ w ∈ B := by
    intro w; rw [← hj]; exact port_mem d j w
  have hAN : A ⊆ G.neighborFinset (c i) := by
    intro w hw; exact (G.mem_neighborFinset (c i) w).mpr (port_adj ((hA w).mpr hw))
  have hBN : B ⊆ G.neighborFinset (c i) := by
    intro w hw; exact (G.mem_neighborFinset (c i) w).mpr (port_adj ((hB w).mpr hw))
  have hAB : A ≠ B := by
    intro heq
    apply not_same_pair hmin hvt htwo c d ⟨i, rfl⟩ ⟨j, hj⟩ hne
    intro w
    rw [hA w, hB w, heq]
  have hcard : (A ∩ B).card = 1 := inter_card_one A B (G.neighborFinset (c i))
    (ports_card c i) (ports_card d j) (by simpa using hdeg (c i)) hAN hBN hAB
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hiff : ∀ z, CommonPort G (c i) z ↔ z ∈ A ∩ B := by
    intro z
    rw [common_iff_two hmin htwo c d ⟨i, rfl⟩ ⟨j, hj⟩ hne, hA, hB, Finset.mem_inter]
  refine ⟨w, (hiff w).mpr (by rw [hw]; simp), ?_⟩
  intro z hz
  have hz' := (hiff z).mp hz
  rwa [hw, Finset.mem_singleton] at hz'

lemma common_symm {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (htwo : TwoSupports G) {v w : V} (hvw : CommonPort G v w) : CommonPort G w v := by
  obtain ⟨c, d, hc, hd, hne, _⟩ := htwo v
  have hpc := hvw c hc
  have hpd := hvw d hd
  obtain ⟨_, i, _, hi, _⟩ := hpc
  obtain ⟨_, j, _, hj, _⟩ := hpd
  apply (common_iff_two hmin htwo c d ⟨i, hi⟩ ⟨j, hj⟩ hne).mpr
  exact ⟨port_symm (hvw c hc), port_symm (hvw d hd)⟩

noncomputable def partner {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G) (v : V) : V :=
  (existsUnique_common hdeg hmin hvt htwo v).exists.choose

lemma partner_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G) (v : V) :
    CommonPort G v (partner hdeg hmin hvt htwo v) :=
  (existsUnique_common hdeg hmin hvt htwo v).exists.choose_spec

lemma partner_involutive {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G) :
    Function.Involutive (partner hdeg hmin hvt htwo) := by
  intro v
  exact (existsUnique_common hdeg hmin hvt htwo _).unique
    (partner_spec hdeg hmin hvt htwo _) (common_symm hmin htwo (partner_spec hdeg hmin hvt htwo v))

end CanonicalMatching


-- Source: girth12-q2/TwoCycleIntersection.lean

namespace TwoCycleIntersection
open SimpleGraph LocalPairPropagation UniformTwoSupports CanonicalMatching

private lemma adj_iff : ∀ i j : Fin 12,
    (cycleGraph 12).Adj i j ↔ j = i + 1 ∨ j = i + 11 := by decide
private lemma next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

private lemma port_neighbors {V : Type*} {G : SimpleGraph V}
    (c : (cycleGraph 12).Copy G) (i : Fin 12) (w : V) :
    Port c (c i) w ↔ w = c (i + 1) ∨ w = c (i + 11) := by
  constructor
  · rintro ⟨j, k, hj, hk, hAdj⟩
    have hji := c.injective hj
    subst j
    rcases (adj_iff i k).mp hAdj with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  · rintro (rfl | rfl)
    · exact ⟨i, i + 1, rfl, rfl, (adj_iff _ _).mpr (Or.inl rfl)⟩
    · exact ⟨i, i + 11, rfl, rfl, (adj_iff _ _).mpr (Or.inr rfl)⟩

lemma shared_neighbor_xor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G)
    (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
    (i : Fin 12) (hi : c i ∈ Set.range a) :
    (c (i + 1) ∈ Set.range a ∧ c (i + 11) ∉ Set.range a) ∨
      (c (i + 11) ∈ Set.range a ∧ c (i + 1) ∉ Set.range a) := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_common hdeg hmin hvt htwo (c i)
  have hwc := hw c ⟨i, rfl⟩
  have hwa := hw a hi
  obtain ⟨_, j, _, hj, _⟩ := hwa
  have hwMem : w ∈ Set.range a := ⟨j, hj⟩
  have hnext : Port c (c i) (c (i + 1)) := (port_neighbors _ _ _).mpr (Or.inl rfl)
  have hprev : Port c (c i) (c (i + 11)) := (port_neighbors _ _ _).mpr (Or.inr rfl)
  rcases (port_neighbors c i w).mp hwc with rfl | rfl
  · refine Or.inl ⟨hwMem, ?_⟩
    intro hp
    have hpa := (InducedDodecagon.port_iff_adj_mem hmin a hi).mpr ⟨port_adj hprev, hp⟩
    have hcommon := (common_iff_two hmin htwo c a ⟨i, rfl⟩ hi hne).mpr ⟨hprev, hpa⟩
    have heq := c.injective (huniq _ hcommon)
    exact next_prev_ne i heq.symm
  · refine Or.inr ⟨hwMem, ?_⟩
    intro hp
    have hpa := (InducedDodecagon.port_iff_adj_mem hmin a hi).mpr ⟨port_adj hnext, hp⟩
    have hcommon := (common_iff_two hmin htwo c a ⟨i, rfl⟩ hi hne).mpr ⟨hnext, hpa⟩
    have heq := c.injective (huniq _ hcommon)
    exact next_prev_ne i heq

def MatchingPattern (p : Fin 12 → Bool) : Prop :=
  ∀ i : Fin 12, p i = true → (p (i + 1) = true ∧ p (i + 11) = false) ∨
    (p (i + 11) = true ∧ p (i + 1) = false)

instance (p : Fin 12 → Bool) : Decidable (MatchingPattern p) := by
  unfold MatchingPattern
  infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
lemma matching_pattern_gap : ∀ p : Fin 12 → Bool,
    MatchingPattern p → p 0 = true → p 1 = true →
    (∃ k : Fin 12, k ≠ 0 ∧ k ≠ 1 ∧ p k = true) →
    ∃ i : Fin 12, p i = true ∧ p (i + 1) = false ∧ (p (i + 3) = true ∨ p (i + 5) = true) := by decide

private lemma step0 : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
private lemma step1 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 1) (i + 2) := by decide
private lemma step2 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 2) (i + 3) := by decide
private lemma step3 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 3) (i + 4) := by decide
private lemma step4 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 4) (i + 5) := by decide

private def walk3 {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Walk (c i) (c (i + 3)) :=
  .cons (c.toHom.map_rel' (step0 i)) (.cons (c.toHom.map_rel' (step1 i))
    (.cons (c.toHom.map_rel' (step2 i)) .nil))

private def walk5 {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Walk (c i) (c (i + 5)) :=
  .cons (c.toHom.map_rel' (step0 i)) (.cons (c.toHom.map_rel' (step1 i))
    (.cons (c.toHom.map_rel' (step2 i)) (.cons (c.toHom.map_rel' (step3 i))
      (.cons (c.toHom.map_rel' (step4 i)) .nil))))

private lemma walk3_path {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    (walk3 c i).IsPath := by
  have hn : ∀ i : Fin 12, ([i, i+1, i+2, i+3] : List (Fin 12)).Nodup := by decide
  simpa [Walk.isPath_def, walk3] using (hn i).map c.injective

private lemma walk5_path {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    (walk5 c i).IsPath := by
  have hn : ∀ i : Fin 12, ([i, i+1, i+2, i+3, i+4, i+5] : List (Fin 12)).Nodup := by decide
  simpa [Walk.isPath_def, walk5] using (hn i).map c.injective

/-- In the uniform-q2 cubic case, two dodecagons sharing a displayed edge
have no other common vertex. The finite matching-pattern check replaces
an unformalized general symmetric-difference argument. -/
theorem shared_edge_only {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G)
    (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1) :
    ∀ j, c j ∈ Set.range a → j = 0 ∨ j = 1 := by
  classical
  let p : Fin 12 → Bool := fun i => decide (c i ∈ Set.range a)
  have hpat : MatchingPattern p := by
    intro i hi
    have hm : c i ∈ Set.range a := of_decide_eq_true hi
    simpa only [p, decide_eq_true_eq, decide_eq_false_iff_not] using
      shared_neighbor_xor hdeg hmin hvt htwo c a hne i hm
  have hp0 : p 0 = true := by simp only [p, decide_eq_true_eq]; exact ⟨0, ha0⟩
  have hp1 : p 1 = true := by simp only [p, decide_eq_true_eq]; exact ⟨1, ha1⟩
  intro j hj
  by_contra hn
  have hj0 : j ≠ 0 := fun he => hn (Or.inl he)
  have hj1 : j ≠ 1 := fun he => hn (Or.inr he)
  obtain ⟨i, hi, hnxt, hend⟩ := matching_pattern_gap p hpat hp0 hp1
    ⟨j, hj0, hj1, by simpa [p] using hj⟩
  have hiA : c i ∈ Set.range a := of_decide_eq_true hi
  have hnA : c (i+1) ∉ Set.range a := of_decide_eq_false hnxt
  rcases hend with he3 | he5
  · have heA : c (i+3) ∈ Set.range a := of_decide_eq_true he3
    obtain ⟨q, hqLen, hqS⟩ := DodecagonArcs.exists_short_walk a hiA heA
    have hneWalk : walk3 c i ≠ q.bypass := by
      intro he
      have hv : (walk3 c i).getVert 1 ∈ Set.range a := by
        rw [he]
        exact hqS _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
      exact hnA hv
    obtain ⟨v, _, _, r, hr, hrLen⟩ := (walk3_path c i).exists_isCycle_length_le_add_of_ne q.bypass_isPath hneWalk
    have hlo := hmin v r hr
    have hqB := q.length_bypass_le_length
    have hcLen : (walk3 c i).length = 3 := rfl
    omega
  · have heA : c (i+5) ∈ Set.range a := of_decide_eq_true he5
    obtain ⟨q, hqLen, hqS⟩ := DodecagonArcs.exists_short_walk a hiA heA
    have hneWalk : walk5 c i ≠ q.bypass := by
      intro he
      have hv : (walk5 c i).getVert 1 ∈ Set.range a := by
        rw [he]
        exact hqS _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
      exact hnA hv
    obtain ⟨v, _, _, r, hr, hrLen⟩ := (walk5_path c i).exists_isCycle_length_le_add_of_ne q.bypass_isPath hneWalk
    have hlo := hmin v r hr
    have hqB := q.length_bypass_le_length
    have hcLen : (walk5 c i).length = 5 := rfl
    omega


lemma outer_indices_only {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G)
    (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1) :
    ∀ i j, a i = c j → i = 0 ∨ i = 1 := by
  intro i j he
  rcases shared_edge_only hdeg hmin hvt htwo c a hne ha0 ha1 j ⟨i, he⟩ with rfl | rfl
  · exact Or.inl (a.injective (he.trans ha0.symm))
  · exact Or.inr (a.injective (he.trans ha1.symm))

end TwoCycleIntersection


-- Source: girth12-q2/DodecagonAlignment.lean

namespace DodecagonAlignment
open SimpleGraph LocalPairPropagation

def reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
  if flip then i - j else i + j

private lemma reindex_inj : ∀ i flip, Function.Injective (reindex i flip) := by decide
private lemma reindex_surj : ∀ i flip, Function.Surjective (reindex i flip) := by decide
private lemma reindex_adj : ∀ i flip j k,
    (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (reindex i flip j) (reindex i flip k) := by decide

def reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
  toHom := {
    toFun := fun j => c (reindex i flip j)
    map_rel' := fun {_ _} h => c.toHom.map_rel' (reindex_adj i flip _ _ h)
  }
  injective' := c.injective.comp (reindex_inj i flip)
}

lemma range_reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : Set.range (reparam c i flip) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨reindex i flip j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := reindex_surj i flip j
    exact ⟨k, congrArg c hk⟩

/-- Align either orientation of a used edge at positions zero and one. -/
theorem align_edge {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    {x y : V} (hport : Port c x y) :
    ∃ d : (cycleGraph 12).Copy G, d 0 = x ∧ d 1 = y ∧ Set.range d = Set.range c := by
  obtain ⟨i, j, hi, hj, hij⟩ := hport
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i + 1 ∨ j = i + 11 := by decide
  rcases ha i j hij with rfl | rfl
  · refine ⟨reparam c i false, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam, reindex] using hi
    · simpa [reparam, reindex] using hj
  · refine ⟨reparam c i true, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam, reindex] using hi
    · have he : ∀ i : Fin 12, i - 1 = i + 11 := by decide
      simpa [reparam, reindex, he] using hj

end DodecagonAlignment


-- Source: girth12-q2/UniformQ2Cycle32.lean

namespace UniformQ2Cycle32
open SimpleGraph LocalPairPropagation UniformTwoSupports CanonicalMatching DodecagonAlignment

lemma exists_other_support {V : Type*} {G : SimpleGraph V} (htwo : TwoSupports G)
    (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    ∃ a : (cycleGraph 12).Copy G, c i ∈ Set.range a ∧ Set.range a ≠ Set.range c := by
  obtain ⟨a, b, ha, hb, hne, _⟩ := htwo (c i)
  by_cases heq : Set.range a = Set.range c
  · exact ⟨b, hb, fun he => hne (heq.trans he.symm)⟩
  · exact ⟨a, ha, heq⟩

lemma next_common_edge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : TwoSupports G)
    (c : (cycleGraph 12).Copy G) (h01 : CommonPort G (c 0) (c 1)) :
    CommonPort G (c 2) (c 3) := by
  obtain ⟨w, hw, _⟩ := existsUnique_common hdeg hmin hvt htwo (c 2)
  have hpc := hw c ⟨2, rfl⟩
  obtain ⟨r, s, hr, hs, hrs⟩ := hpc
  have hr2 : r = 2 := c.injective hr
  subst r
  have hop : ∀ s : Fin 12, (cycleGraph 12).Adj 2 s → s = 1 ∨ s = 3 := by decide
  rcases hop s hrs with rfl | rfl
  · have hw1 : w = c 1 := hs.symm
    subst w
    have h10 := common_symm hmin htwo h01
    have h12 := common_symm hmin htwo hw
    have he : c 0 = c 2 := (existsUnique_common hdeg hmin hvt htwo (c 1)).unique h10 h12
    have hf := c.injective he
    exact False.elim ((by decide : (0 : Fin 12) ≠ 2) hf)
  · simpa only [hs] using hw

/-- A nonempty finite cubic vertex-transitive bipartite graph of girth at
least twelve, with exactly two dodecagon supports through every vertex,
contains a C32. No edge-coloring or no-C16 assumption is required. -/
theorem cycle32_of_uniform_two_supports {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (hbip : G.IsBipartite)
    (htwo : TwoSupports G) (v : V) : cycleGraph 32 ⊑ G := by
  obtain ⟨c0, a0, hc0, ha0, hne0, _⟩ := htwo v
  obtain ⟨w, hcommon, _⟩ := existsUnique_common hdeg hmin hvt htwo v
  obtain ⟨c, hc0v, hc1w, hcRange⟩ := align_edge c0 (hcommon c0 hc0)
  obtain ⟨a, ha0v, ha1w, haRange⟩ := align_edge a0 (hcommon a0 ha0)
  have ha0c : a 0 = c 0 := ha0v.trans hc0v.symm
  have ha1c : a 1 = c 1 := ha1w.trans hc1w.symm
  have hCa : Set.range c ≠ Set.range a := by
    intro he
    exact hne0 (hcRange.symm.trans (he.trans haRange))
  have h01 : CommonPort G (c 0) (c 1) := by
    rw [hc0v, hc1w]
    exact hcommon
  have h23 := next_common_edge hdeg hmin hvt htwo c h01
  obtain ⟨b0, hbMem, hbNe⟩ := exists_other_support htwo c 2
  obtain ⟨b, hb0c, hb1c, hbRange⟩ := align_edge b0 (h23 b0 hbMem)
  have hCb : Set.range c ≠ Set.range b := by
    intro he
    exact hbNe (hbRange.symm.trans he.symm)
  have hac := TwoCycleIntersection.outer_indices_only hdeg hmin hvt htwo c a hCa ha0c ha1c
  let cr := reparam c 2 false
  have hcrRange : Set.range cr = Set.range c := range_reparam c 2 false
  have hcr0 : cr 0 = c 2 := by simp [cr, reparam, reindex]
  have hcr1 : cr 1 = c 3 := by rfl
  have hcrb : Set.range cr ≠ Set.range b := fun he => hCb (hcrRange.symm.trans he)
  have hbc' := TwoCycleIntersection.outer_indices_only hdeg hmin hvt htwo cr b hcrb
    (hb0c.trans hcr0.symm) (hb1c.trans hcr1.symm)
  have hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1 := by
    intro i j he
    have hj : c j ∈ Set.range cr := by rw [hcrRange]; exact ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hj
    exact hbc' i k (he.trans hk.symm)
  apply LocalDodecagonChain.cycle32_of_two_supports_at_connector hbip hmin c a b
    ha0c ha1c hb0c hb1c hac hbc
  exact cover_of_two_distinct htwo a c ⟨1, ha1c⟩ ⟨1, rfl⟩ hCa.symm

end UniformQ2Cycle32


-- Source: girth12-q2/UniformQ2Girth.lean

namespace UniformQ2Girth
open SimpleGraph UniformTwoSupports

lemma cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  have heven := two_colorable_iff_forall_loop_even.mp hbip v q
  obtain ⟨n, hn⟩ := heven
  by_contra hlt
  have hcases : q.length = 4 ∨ q.length = 6 ∨ q.length = 8 ∨ q.length = 10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v, q, hq, hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v, q, hq, hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v, q, hq, hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v, q, hq, hL⟩)

/-- Uniform q2 closure for the actual bipartite girth-twelve graph hypotheses.
The absence of C16, finiteness bounds and global edge colors are unnecessary. -/
theorem cycle32_of_cubic_vt_q2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hvt : ∀ x y, ∃ e : G ≃g G, e x = y)
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (htwo : TwoSupports G) (v : V) : cycleGraph 32 ⊑ G :=
  UniformQ2Cycle32.cycle32_of_uniform_two_supports G hdeg
    (cycle_length_ge_twelve hbip h4 h6 h8 h10) hvt hbip htwo v

end UniformQ2Girth


-- Source: girth12-unique-two/UniqueTwoPorts.lean

namespace UniqueTwoScout
open SimpleGraph LocalPairPropagation DodecagonAlignment

def UniqueTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C D : (cycleGraph 12).Copy G, C 0 = D 0 → C 1 = D 1 → C 2 = D 2 →
    Set.range C = Set.range D

lemma align_two_path {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {v x y : V} (hxy : x ≠ y)
    (hx : Port C v x) (hy : Port C v y) :
    ∃ D : (cycleGraph 12).Copy G, D 0 = x ∧ D 1 = v ∧ D 2 = y ∧ Set.range D = Set.range C := by
  obtain ⟨D, h0, h1, hR⟩ := align_edge C (CanonicalMatching.port_symm hx)
  have hvD : v ∈ Set.range D := ⟨1, h1⟩
  have hyD := (InducedDodecagon.port_iff_of_range_eq hmin D C hR hvD).mpr hy
  obtain ⟨i, j, hi, hj, hij⟩ := hyD
  have hi1 : i = 1 := D.injective (hi.trans h1.symm)
  subst i
  have hop : ∀ j : Fin 12, (cycleGraph 12).Adj 1 j → j = 0 ∨ j = 2 := by decide
  rcases hop j hij with rfl | rfl
  · exact False.elim (hxy (h0.symm.trans hj))
  · exact ⟨D, h0, h1, hj, hR⟩

lemma same_support_of_ports {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G) (C D : (cycleGraph 12).Copy G) {v x y : V} (hxy : x ≠ y)
    (hCx : Port C v x) (hCy : Port C v y) (hDx : Port D v x) (hDy : Port D v y) :
    Set.range C = Set.range D := by
  obtain ⟨C', hC0, hC1, hC2, hCR⟩ := align_two_path hmin C hxy hCx hCy
  obtain ⟨D', hD0, hD1, hD2, hDR⟩ := align_two_path hmin D hxy hDx hDy
  have he := hu C' D' (hC0.trans hD0.symm) (hC1.trans hD1.symm) (hC2.trans hD2.symm)
  exact hCR.symm.trans (he.trans hDR)

private lemma adj_iff : ∀ i j : Fin 12,
    (cycleGraph 12).Adj i j ↔ j = i + 1 ∨ j = i + 11 := by decide
private lemma step_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

lemma port_neighbors {V : Type*} {G : SimpleGraph V} (C : (cycleGraph 12).Copy G)
    (i : Fin 12) (w : V) : Port C (C i) w ↔ w = C (i+1) ∨ w = C (i+11) := by
  constructor
  · rintro ⟨j, k, hj, hk, hAdj⟩
    have hji := C.injective hj
    subst j
    rcases (adj_iff i k).mp hAdj with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  · rintro (rfl | rfl)
    · exact ⟨i, i+1, rfl, rfl, (adj_iff _ _).mpr (Or.inl rfl)⟩
    · exact ⟨i, i+11, rfl, rfl, (adj_iff _ _).mpr (Or.inr rfl)⟩

private def ports {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : (cycleGraph 12).Copy G) (i : Fin 12) : Finset V := {C (i+1), C (i+11)}

private lemma port_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : (cycleGraph 12).Copy G) (i : Fin 12) (w : V) : Port C (C i) w ↔ w ∈ ports C i := by
  rw [port_neighbors]
  simp [ports]

private lemma ports_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : (cycleGraph 12).Copy G) (i : Fin 12) : (ports C i).card = 2 := by
  have hn : C (i+1) ≠ C (i+11) := fun he => step_ne i (C.injective he)
  simp [ports, hn]

private lemma inter_card_one {V : Type*} [DecidableEq V] (A B N : Finset V)
    (hA : A.card = 2) (hB : B.card = 2) (hN : N.card = 3)
    (hAN : A ⊆ N) (hBN : B ⊆ N) (hne : A ≠ B) : (A ∩ B).card = 1 := by
  have hU : (A ∪ B).card ≤ 3 := by simpa only [hN] using Finset.card_le_card (Finset.union_subset hAN hBN)
  have hI : (A ∩ B).card ≤ 2 := by
    simpa only [hA] using Finset.card_le_card (show A ∩ B ⊆ A from Finset.inter_subset_left)
  have hEq := Finset.card_inter_add_card_union A B
  have hNotTwo : (A ∩ B).card ≠ 2 := by
    intro hTwo
    have ha : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hb : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (ha.symm.trans hb)
  omega

lemma existsUnique_shared_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G) (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    {v : V} (hc : v ∈ Set.range C) (hd : v ∈ Set.range D) :
    ∃! w, Port C v w ∧ Port D v w := by
  classical
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, hj⟩ := hd
  let A := ports C i
  let B := ports D j
  have hA : ∀ w, Port C (C i) w ↔ w ∈ A := port_mem C i
  have hB : ∀ w, Port D (C i) w ↔ w ∈ B := by intro w; rw [← hj]; exact port_mem D j w
  have hAN : A ⊆ G.neighborFinset (C i) := by
    intro w hw; exact (G.mem_neighborFinset (C i) w).mpr (CanonicalMatching.port_adj ((hA w).mpr hw))
  have hBN : B ⊆ G.neighborFinset (C i) := by
    intro w hw; exact (G.mem_neighborFinset (C i) w).mpr (CanonicalMatching.port_adj ((hB w).mpr hw))
  have hAB : A ≠ B := by
    intro he
    apply hne
    have hNext : Port C (C i) (C (i+1)) := (port_neighbors _ _ _).mpr (Or.inl rfl)
    have hPrev : Port C (C i) (C (i+11)) := (port_neighbors _ _ _).mpr (Or.inr rfl)
    have hDNext : Port D (C i) (C (i+1)) := (hB _).mpr (he ▸ (hA _).mp hNext)
    have hDPrev : Port D (C i) (C (i+11)) := (hB _).mpr (he ▸ (hA _).mp hPrev)
    exact same_support_of_ports hmin hu C D
      (fun eq => step_ne i (C.injective eq)) hNext hPrev hDNext hDPrev
  have hcard := inter_card_one A B (G.neighborFinset (C i))
    (ports_card C i) (ports_card D j) (by simpa using hdeg (C i)) hAN hBN hAB
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hiff : ∀ z, (Port C (C i) z ∧ Port D (C i) z) ↔ z ∈ A ∩ B := by
    intro z; rw [hA, hB, Finset.mem_inter]
  refine ⟨w, (hiff w).mpr (by rw [hw]; simp), ?_⟩
  intro z hz
  have hz' := (hiff z).mp hz
  rwa [hw, Finset.mem_singleton] at hz'

lemma shared_neighbor_xor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G) (C A : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range A)
    (i : Fin 12) (hi : C i ∈ Set.range A) :
    (C (i+1) ∈ Set.range A ∧ C (i+11) ∉ Set.range A) ∨
      (C (i+11) ∈ Set.range A ∧ C (i+1) ∉ Set.range A) := by
  obtain ⟨w, ⟨hwC, hwA⟩, huniq⟩ := existsUnique_shared_neighbor hdeg hmin hu C A hne ⟨i,rfl⟩ hi
  obtain ⟨_,j,_,hj,_⟩ := hwA
  have hwMem : w ∈ Set.range A := ⟨j,hj⟩
  have hNext : Port C (C i) (C (i+1)) := (port_neighbors _ _ _).mpr (Or.inl rfl)
  have hPrev : Port C (C i) (C (i+11)) := (port_neighbors _ _ _).mpr (Or.inr rfl)
  rcases (port_neighbors C i w).mp hwC with rfl | rfl
  · refine Or.inl ⟨hwMem, ?_⟩
    intro hp
    have hpA := (InducedDodecagon.port_iff_adj_mem hmin A hi).mpr ⟨CanonicalMatching.port_adj hPrev,hp⟩
    exact step_ne i (C.injective (huniq _ ⟨hPrev,hpA⟩)).symm
  · refine Or.inr ⟨hwMem, ?_⟩
    intro hp
    have hpA := (InducedDodecagon.port_iff_adj_mem hmin A hi).mpr ⟨CanonicalMatching.port_adj hNext,hp⟩
    exact step_ne i (C.injective (huniq _ ⟨hNext,hpA⟩))


lemma same_support_of_avoiding_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G) (C D : (cycleGraph 12).Copy G) {v w : V}
    (hc : v ∈ Set.range C) (hd : v ∈ Set.range D) (hvw : G.Adj v w)
    (hcNot : ¬ Port C v w) (hdNot : ¬ Port D v w) : Set.range C = Set.range D := by
  classical
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, hj⟩ := hd
  let A := ports C i
  let B := ports D j
  let N := G.neighborFinset (C i)
  have hA : ∀ z, Port C (C i) z ↔ z ∈ A := port_mem C i
  have hB : ∀ z, Port D (C i) z ↔ z ∈ B := by intro z; rw [← hj]; exact port_mem D j z
  have hwA : w ∉ A := fun hw => hcNot ((hA _).mpr hw)
  have hwB : w ∉ B := fun hw => hdNot ((hB _).mpr hw)
  have hAN : A ⊆ N.erase w := by
    intro z hz
    apply Finset.mem_erase.mpr
    exact ⟨fun he => hwA (he ▸ hz), (G.mem_neighborFinset _ _).mpr (CanonicalMatching.port_adj ((hA _).mpr hz))⟩
  have hBN : B ⊆ N.erase w := by
    intro z hz
    apply Finset.mem_erase.mpr
    exact ⟨fun he => hwB (he ▸ hz), (G.mem_neighborFinset _ _).mpr (CanonicalMatching.port_adj ((hB _).mpr hz))⟩
  have hN : (N.erase w).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvw)]
    rw [G.card_neighborFinset_eq_degree, hdeg]
  have hAE : A = N.erase w := Finset.eq_of_subset_of_card_le hAN (by rw [hN]; exact (ports_card C i).symm.le)
  have hBE : B = N.erase w := Finset.eq_of_subset_of_card_le hBN (by rw [hN]; exact (ports_card D j).symm.le)
  have hAB : A = B := hAE.trans hBE.symm
  have hNext : Port C (C i) (C (i+1)) := (port_neighbors _ _ _).mpr (Or.inl rfl)
  have hPrev : Port C (C i) (C (i+11)) := (port_neighbors _ _ _).mpr (Or.inr rfl)
  apply same_support_of_ports hmin hu C D (fun he => step_ne i (C.injective he)) hNext hPrev
  · exact (hB _).mpr (hAB ▸ (hA _).mp hNext)
  · exact (hB _).mpr (hAB ▸ (hA _).mp hPrev)

end UniqueTwoScout


-- Source: girth12-unique-two/UniqueTwoIntersection.lean

namespace UniqueTwoScout
open SimpleGraph LocalPairPropagation DodecagonAlignment

private lemma step0 : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
private lemma step1 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 1) (i + 2) := by decide
private lemma step2 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 2) (i + 3) := by decide
private lemma step3 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 3) (i + 4) := by decide
private lemma step4 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 4) (i + 5) := by decide

private def walk3 {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Walk (c i) (c (i + 3)) :=
  .cons (c.toHom.map_rel' (step0 i)) (.cons (c.toHom.map_rel' (step1 i))
    (.cons (c.toHom.map_rel' (step2 i)) .nil))

private def walk5 {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Walk (c i) (c (i + 5)) :=
  .cons (c.toHom.map_rel' (step0 i)) (.cons (c.toHom.map_rel' (step1 i))
    (.cons (c.toHom.map_rel' (step2 i)) (.cons (c.toHom.map_rel' (step3 i))
      (.cons (c.toHom.map_rel' (step4 i)) .nil))))

private lemma walk3_path {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    (walk3 c i).IsPath := by
  have hn : ∀ i : Fin 12, ([i, i+1, i+2, i+3] : List (Fin 12)).Nodup := by decide
  simpa [Walk.isPath_def, walk3] using (hn i).map c.injective

private lemma walk5_path {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    (walk5 c i).IsPath := by
  have hn : ∀ i : Fin 12, ([i, i+1, i+2, i+3, i+4, i+5] : List (Fin 12)).Nodup := by decide
  simpa [Walk.isPath_def, walk5] using (hn i).map c.injective

/-- Under UniqueTwo in the cubic case, two dodecagons sharing a displayed edge
have no other common vertex. The finite matching-pattern check replaces
an unformalized general symmetric-difference argument. -/
theorem shared_edge_only {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G)
    (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1) :
    ∀ j, c j ∈ Set.range a → j = 0 ∨ j = 1 := by
  classical
  let p : Fin 12 → Bool := fun i => decide (c i ∈ Set.range a)
  have hpat : TwoCycleIntersection.MatchingPattern p := by
    intro i hi
    have hm : c i ∈ Set.range a := of_decide_eq_true hi
    simpa only [p, decide_eq_true_eq, decide_eq_false_iff_not] using
      shared_neighbor_xor hdeg hmin hu c a hne i hm
  have hp0 : p 0 = true := by simp only [p, decide_eq_true_eq]; exact ⟨0, ha0⟩
  have hp1 : p 1 = true := by simp only [p, decide_eq_true_eq]; exact ⟨1, ha1⟩
  intro j hj
  by_contra hn
  have hj0 : j ≠ 0 := fun he => hn (Or.inl he)
  have hj1 : j ≠ 1 := fun he => hn (Or.inr he)
  obtain ⟨i, hi, hnxt, hend⟩ := TwoCycleIntersection.matching_pattern_gap p hpat hp0 hp1
    ⟨j, hj0, hj1, by simpa [p] using hj⟩
  have hiA : c i ∈ Set.range a := of_decide_eq_true hi
  have hnA : c (i+1) ∉ Set.range a := of_decide_eq_false hnxt
  rcases hend with he3 | he5
  · have heA : c (i+3) ∈ Set.range a := of_decide_eq_true he3
    obtain ⟨q, hqLen, hqS⟩ := DodecagonArcs.exists_short_walk a hiA heA
    have hneWalk : walk3 c i ≠ q.bypass := by
      intro he
      have hv : (walk3 c i).getVert 1 ∈ Set.range a := by
        rw [he]
        exact hqS _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
      exact hnA hv
    obtain ⟨v, _, _, r, hr, hrLen⟩ := (walk3_path c i).exists_isCycle_length_le_add_of_ne q.bypass_isPath hneWalk
    have hlo := hmin v r hr
    have hqB := q.length_bypass_le_length
    have hcLen : (walk3 c i).length = 3 := rfl
    omega
  · have heA : c (i+5) ∈ Set.range a := of_decide_eq_true he5
    obtain ⟨q, hqLen, hqS⟩ := DodecagonArcs.exists_short_walk a hiA heA
    have hneWalk : walk5 c i ≠ q.bypass := by
      intro he
      have hv : (walk5 c i).getVert 1 ∈ Set.range a := by
        rw [he]
        exact hqS _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
      exact hnA hv
    obtain ⟨v, _, _, r, hr, hrLen⟩ := (walk5_path c i).exists_isCycle_length_le_add_of_ne q.bypass_isPath hneWalk
    have hlo := hmin v r hr
    have hqB := q.length_bypass_le_length
    have hcLen : (walk5 c i).length = 5 := rfl
    omega


lemma outer_indices_only {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G)
    (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1) :
    ∀ i j, a i = c j → i = 0 ∨ i = 1 := by
  intro i j he
  rcases shared_edge_only hdeg hmin hu c a hne ha0 ha1 j ⟨i, he⟩ with rfl | rfl
  · exact Or.inl (a.injective (he.trans ha0.symm))
  · exact Or.inr (a.injective (he.trans ha1.symm))


/-- Any two distinct dodecagon supports through x have at most two common vertices. -/
theorem intersection_two_vertices {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G) (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    {x : V} (hxC : x ∈ Set.range C) (hxD : x ∈ Set.range D) :
    ∃ y, ∀ v, v ∈ Set.range C → v ∈ Set.range D → v = x ∨ v = y := by
  obtain ⟨y, ⟨hyC, hyD⟩, _⟩ := existsUnique_shared_neighbor hdeg hmin hu C D hne hxC hxD
  obtain ⟨C', hC0, hC1, hCR⟩ := align_edge C hyC
  obtain ⟨D', hD0, hD1, hDR⟩ := align_edge D hyD
  have hne' : Set.range C' ≠ Set.range D' := by
    intro he
    exact hne (hCR.symm.trans (he.trans hDR))
  have hshared := shared_edge_only hdeg hmin hu C' D' hne'
    (hD0.trans hC0.symm) (hD1.trans hC1.symm)
  refine ⟨y, ?_⟩
  intro v hvC hvD
  have hvC' : v ∈ Set.range C' := hCR.symm ▸ hvC
  have hvD' : v ∈ Set.range D' := hDR.symm ▸ hvD
  obtain ⟨i, hi⟩ := hvC'
  have hiD : C' i ∈ Set.range D' := hi.symm ▸ hvD'
  rcases hshared i hiD with rfl | rfl
  · exact Or.inl (hi.symm.trans hC0)
  · exact Or.inr (hi.symm.trans hC1)

end UniqueTwoScout


-- Source: girth12-unique-two/UniqueTwoOuter.lean

namespace UniqueTwoScout
open SimpleGraph

/-- Two shortest-cycle supports joined by an external connector cannot meet
when two-edge paths determine their dodecagon support. -/
theorem outer_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hbip : G.IsBipartite) (hu : UniqueTwo G)
    (a b : (cycleGraph 12).Copy G) {x y : V}
    (hx : x ∈ Set.range a) (hy : y ∈ Set.range b) (hxy : G.Adj x y)
    (hyNotA : y ∉ Set.range a) (hxNotB : x ∉ Set.range b) :
    Disjoint (Set.range a) (Set.range b) := by
  classical
  apply Set.disjoint_left.mpr
  intro w hwa hwb
  obtain ⟨pa, hpaLen, hpaS⟩ := DodecagonArcs.exists_short_walk a hx hwa
  obtain ⟨pb, hpbLen, hpbS⟩ := DodecagonArcs.exists_short_walk b hy hwb
  have hpaAvoid : s(x,y) ∉ pa.edges := by
    intro he
    exact hyNotA (hpaS y (pa.snd_mem_support_of_mem_edges he))
  have hpbAvoid : s(x,y) ∉ pb.edges := by
    intro he
    exact hxNotB (hpbS x (pb.fst_mem_support_of_mem_edges he))
  let p : G.Walk y x := pb.append pa.reverse
  have hpLen : p.length ≤ 12 := by
    simp only [p, Walk.length_append, Walk.length_reverse]
    omega
  have hpAvoid : s(x,y) ∉ p.edges := by
    simp only [p, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    exact not_or.mpr ⟨hpbAvoid, hpaAvoid⟩
  have hpS : ∀ v ∈ p.support, v ∈ Set.range a ∨ v ∈ Set.range b := by
    intro v hv
    simp only [p, Walk.support_append, Walk.support_reverse, List.mem_append] at hv
    rcases hv with hv | hv
    · exact Or.inr (hpbS v hv)
    · exact Or.inl (hpaS v (List.mem_reverse.mp (List.mem_of_mem_tail hv)))
  obtain ⟨q, hq, hqLen, hqEdge, hqS⟩ :=
    ShortDetourCycle.cycle12_through_edge_of_short_detour hbip hmin hxy p hpLen hpAvoid
  obtain ⟨Q, hQRange⟩ := DodecagonSupport.exists_copy_of_cycle12 q hq hqLen
  have hxQ : x ∈ Set.range Q := by rw [hQRange]; exact q.start_mem_support
  have hyQ : y ∈ Set.range Q := by rw [hQRange]; exact q.snd_mem_support_of_mem_edges hqEdge
  have hQA : Set.range Q ≠ Set.range a := by intro he; exact hyNotA (he ▸ hyQ)
  have hQB : Set.range Q ≠ Set.range b := by intro he; exact hxNotB (he ▸ hxQ)
  obtain ⟨u, hQA2⟩ := intersection_two_vertices hdeg hmin hu Q a hQA hxQ hx
  obtain ⟨v, hQB2⟩ := intersection_two_vertices hdeg hmin hu Q b hQB hyQ hy
  have hCover : ∀ z, z ∈ Set.range Q → z ∈ Set.range a ∨ z ∈ Set.range b := by
    intro z hz
    have hzS : z ∈ q.support := by rwa [hQRange] at hz
    have hh := hqS z hzS
    simp only [List.mem_cons] at hh
    rcases hh with hzEq | hzP
    · exact Or.inl (by simpa only [hzEq] using hx)
    · exact hpS z hzP
  have hSub : Finset.univ.image Q ⊆ ({x,u,y,v} : Finset V) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    have hiQ : Q i ∈ Set.range Q := ⟨i,rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hCover (Q i) hiQ with hiA | hiB
    · rcases hQA2 (Q i) hiQ hiA with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
    · rcases hQB2 (Q i) hiQ hiB with hi | hi
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
  have hCard : (Finset.univ.image Q).card = 12 := by
    change (Finset.univ.image Q.toHom).card = 12
    rw [Finset.card_image_of_injective _ Q.injective, Finset.card_univ, Fintype.card_fin]
  have hFour : ({x,u,y,v} : Finset V).card ≤ 4 := by
    calc
      _ ≤ ({u,y,v} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({y,v} : Finset V).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ((({v} : Finset V).card + 1) + 1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hLe := Finset.card_le_card hSub
  omega

end UniqueTwoScout


-- Source: girth12-unique-two/TripleCoverage.lean

namespace UniqueTwoScout
open SimpleGraph LocalPairPropagation UniformTwoSupports

def TripleAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ C D E : (cycleGraph 12).Copy G,
    v ∈ Set.range C ∧ v ∈ Set.range D ∧ v ∈ Set.range E ∧
    Set.range C ≠ Set.range D ∧ Set.range C ≠ Set.range E ∧ Set.range D ≠ Set.range E

private lemma transported_ne {V : Type*} {G : SimpleGraph V} (e : G ≃g G)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D) :
    Set.range (transport e C) ≠ Set.range (transport e D) := by
  intro he
  apply hne
  ext v
  constructor
  · rintro ⟨i, hi⟩
    have hv : e v ∈ Set.range (transport e C) := ⟨i, congrArg e hi⟩
    obtain ⟨j, hj⟩ := he ▸ hv
    exact ⟨j, e.injective hj⟩
  · rintro ⟨i, hi⟩
    have hv : e v ∈ Set.range (transport e D) := ⟨i, congrArg e hi⟩
    obtain ⟨j, hj⟩ := he.symm ▸ hv
    exact ⟨j, e.injective hj⟩

lemma triple_transport {V : Type*} {G : SimpleGraph V} (e : G ≃g G) {v : V}
    (htriple : TripleAt G v) : TripleAt G (e v) := by
  obtain ⟨C,D,E,hC,hD,hE,hCD,hCE,hDE⟩ := htriple
  have mem (A : (cycleGraph 12).Copy G) (hv : v ∈ Set.range A) :
      e v ∈ Set.range (transport e A) := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, congrArg e hi⟩
  exact ⟨transport e C, transport e D, transport e E,
    mem C hC, mem D hD, mem E hE, transported_ne e C D hCD,
    transported_ne e C E hCE, transported_ne e D E hDE⟩

lemma triple_everywhere {V : Type*} {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htriple : ∃ v, TripleAt G v) :
    ∀ v, TripleAt G v := by
  obtain ⟨x,hx⟩ := htriple
  intro v
  obtain ⟨e, he⟩ := hvt x v
  exact he ▸ triple_transport e hx

private lemma two_distinct_other_supports {V : Type*} {G : SimpleGraph V} {v : V}
    (htriple : TripleAt G v) (C : (cycleGraph 12).Copy G) :
    ∃ A B : (cycleGraph 12).Copy G, v ∈ Set.range A ∧ v ∈ Set.range B ∧
      Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C := by
  obtain ⟨A,B,D,hA,hB,hD,hAB,hAD,hBD⟩ := htriple
  by_cases hAC : Set.range A = Set.range C
  · exact ⟨B,D,hB,hD,hBD, fun hBC => hAB (hAC.trans hBC.symm),
      fun hDC => hAD (hAC.trans hDC.symm)⟩
  · by_cases hBC : Set.range B = Set.range C
    · exact ⟨A,D,hA,hD,hAD,hAC,fun hDC => hBD (hBC.trans hDC.symm)⟩
    · exact ⟨A,B,hA,hB,hAB,hAC,hBC⟩

/-- Three supports at v cover every local neighbor-pair type under UniqueTwo:
every used edge of any displayed support has another support using it. -/
theorem exists_other_on_edge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hu : UniqueTwo G) {v w : V} (htriple : TripleAt G v)
    (C : (cycleGraph 12).Copy G) (hC : Port C v w) :
    ∃ D : (cycleGraph 12).Copy G, Port D v w ∧ Set.range D ≠ Set.range C := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨A,B,hA,hB,hAB,hAC,hBC⟩ := two_distinct_other_supports htriple C
  have hNotA : ¬ Port A v w := fun hp => hAC (hn A hp)
  have hNotB : ¬ Port B v w := fun hp => hBC (hn B hp)
  exact hAB (same_support_of_avoiding_neighbor hdeg hmin hu A B hA hB
    (CanonicalMatching.port_adj hC) hNotA hNotB)

end UniqueTwoScout


-- Source: girth12-unique-two/UniqueTwoChain.lean

namespace UniqueTwoScout
open SimpleGraph DodecagonAlignment

/-- Two distinct side supports at adjacent central edges form a clean chain
under UniqueTwo. Neither side support may have extra central contacts. -/
theorem cycle32_of_side_supports {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hbip : G.IsBipartite) (hu : UniqueTwo G)
    (c a b : (cycleGraph 12).Copy G)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
    (hca : Set.range c ≠ Set.range a) (hcb : Set.range c ≠ Set.range b) : cycleGraph 32 ⊑ G := by
  have hac := outer_indices_only hdeg hmin hu c a hca ha0 ha1
  let cr := reparam c 2 false
  have hcrRange : Set.range cr = Set.range c := range_reparam c 2 false
  have hcr0 : cr 0 = c 2 := by simp [cr,reparam,reindex]
  have hcr1 : cr 1 = c 3 := by rfl
  have hcrb : Set.range cr ≠ Set.range b := fun he => hcb (hcrRange.symm.trans he)
  have hbc' := outer_indices_only hdeg hmin hu cr b hcrb
    (hb0.trans hcr0.symm) (hb1.trans hcr1.symm)
  have hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1 := by
    intro i j he
    have hj : c j ∈ Set.range cr := by rw [hcrRange]; exact ⟨j,rfl⟩
    obtain ⟨k,hk⟩ := hj
    exact hbc' i k (he.trans hk.symm)
  have hx : c 1 ∈ Set.range a := ⟨1,ha1⟩
  have hy : c 2 ∈ Set.range b := ⟨0,hb0⟩
  have hxy : G.Adj (c 1) (c 2) := c.toHom.map_rel' (by decide)
  have hnA2 := LocalDodecagonChain.not_mem_other_cycle c a 0 1 2 ha0 ha1 hac (by decide) (by decide)
  have hnB1 := LocalDodecagonChain.not_mem_other_cycle c b 2 3 1 hb0 hb1 hbc (by decide) (by decide)
  have hd := outer_disjoint hdeg hmin hbip hu a b hx hy hxy hnA2 hnB1
  apply CleanDodecagonChain.cycle32_of_clean_chain c a b ha0 ha1 hb0 hb1 hac hbc
  intro i j he
  apply Set.disjoint_left.mp hd (show a i ∈ Set.range a from ⟨i,rfl⟩)
  exact ⟨j,he.symm⟩

end UniqueTwoScout


-- Source: girth12-unique-two/UniqueTwoTriple.lean

namespace UniqueTwoScout
open SimpleGraph LocalPairPropagation DodecagonAlignment

/-- In the triple-support case, UniqueTwo supplies the side faces needed by
the clean three-dodecagon chain. No global edge coloring is assumed. -/
theorem cycle32_of_uniqueTwo_triple {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hbip : G.IsBipartite) (hu : UniqueTwo G)
    (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htriple : ∃ v, TripleAt G v) :
    cycleGraph 32 ⊑ G := by
  have hEvery := triple_everywhere hvt htriple
  obtain ⟨v,hv⟩ := htriple
  obtain ⟨c,_,_,_,_,_,_,_,_⟩ := hv
  have hC01 : Port c (c 0) (c 1) := ⟨0,1,rfl,rfl,by decide⟩
  have hC23 : Port c (c 2) (c 3) := ⟨2,3,rfl,rfl,by decide⟩
  obtain ⟨A,hAPort,hANe⟩ := exists_other_on_edge hdeg hmin hu (hEvery (c 0)) c hC01
  obtain ⟨B,hBPort,hBNe⟩ := exists_other_on_edge hdeg hmin hu (hEvery (c 2)) c hC23
  obtain ⟨a,ha0,ha1,haR⟩ := align_edge A hAPort
  obtain ⟨b,hb0,hb1,hbR⟩ := align_edge B hBPort
  have hca : Set.range c ≠ Set.range a := by intro he; exact hANe (haR.symm.trans he.symm)
  have hcb : Set.range c ≠ Set.range b := by intro he; exact hBNe (hbR.symm.trans he.symm)
  exact cycle32_of_side_supports hdeg hmin hbip hu c a b ha0 ha1 hb0 hb1 hca hcb

/-- The same result with the actual bipartite short-cycle exclusions. -/
theorem cycle32_of_forbidden_uniqueTwo_triple {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (hu : UniqueTwo G) (hvt : ∀ x y, ∃ e : G ≃g G, e x = y)
    (htriple : ∃ v, TripleAt G v) : cycleGraph 32 ⊑ G :=
  cycle32_of_uniqueTwo_triple G hdeg
    (UniformQ2Girth.cycle_length_ge_twelve hbip h4 h6 h8 h10) hbip hu hvt htriple

end UniqueTwoScout

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H4 := by
  intro V G _ _ degree bip four six eight ten uniqueTwo vt triple
  exact UniqueTwoScout.cycle32_of_forbidden_uniqueTwo_triple G degree bip four six eight ten uniqueTwo vt triple
