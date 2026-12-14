import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1
import Mathlib
/-!
Choose three coordinates containing the directions of the matching. A fourth,
unused coordinate pairs the three-dimensional slices into four-dimensional blocks.
The finite certificates give a spanning path in each block with a prescribed
pair of endpoints and a second edge in the unused direction. In Gray order
of the remaining coordinates, replace that second edge by the spanning path
through the preceding blocks and its two connecting edges.
-/

namespace HC3

def smallAdj (u v : Fin 8) : Prop :=
  u.val ^^^ v.val = 1 ∨ u.val ^^^ v.val = 2 ∨ u.val ^^^ v.val = 4

def blockAdj (p q : Fin 8 × Bool) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (smallAdj p.1 q.1 ∧ p.2 = q.2)

def hit {α : Type*} (l : List α) (x y : α) : Prop :=
  [x, y] <:+: l ∨ [y, x] <:+: l

end HC3

namespace HC3

open SimpleGraph

private theorem edge_of_infix {V : Type*} {G : SimpleGraph V} {v w x y : V} (p : G.Walk v w)
    (h : G.Adj x y) (hw : [x,y] <:+: p.support) : s(x,y) ∈ p.edges :=
  List.mem_map_of_mem (f := SimpleGraph.Dart.edge) ((Walk.mem_darts_iff_infix_support h).mpr hw)

theorem cycleOfList {V : Type*} [DecidableEq V] {G : SimpleGraph V} (M : G.Subgraph)
    (l : List V) (hn : 3 ≤ l.length) (nd : l.Nodup) (cover : ∀ x, x ∈ l)
    (adj : (l ++ l.take 1).IsChain G.Adj)
    (hits : ∀ x y, M.Adj x y → ([x,y] <:+: (l ++ l.take 1)) ∨ ([y,x] <:+: (l ++ l.take 1))) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  cases l with
  | nil => simp at hn
  | cons a t =>
    have ch : (a :: (t ++ [a])).IsChain G.Adj := by simpa using adj
    let q := Walk.ofSupport (a :: (t ++ [a])) (by simp) ch
    let p : G.Walk a a := q.copy rfl (List.getLast_concat (l := a :: t))
    have supp : p.support = a :: (t ++ [a]) :=
      (Walk.support_copy q rfl (List.getLast_concat (l := a :: t))).trans
        (Walk.support_ofSupport _ ch)
    have len : 3 ≤ p.length := by
      have h := p.length_support
      rw [supp] at h
      simp only [List.length_cons, List.length_append] at hn h
      omega
    have np : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have nod : (t ++ [a]).Nodup := List.nodup_append_comm.mpr (by simpa using nd)
    have allm (x : V) : x ∈ t ++ [a] := by simpa [or_comm] using cover x
    refine ⟨a, p, Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨Walk.IsPath.mk' ?_, len⟩
      simpa [Walk.support_tail_of_not_nil p np, supp] using nod
    · intro x
      simpa [supp] using List.count_eq_one_of_mem nod (allm x)
    · intro e
      induction e using Sym2.ind with
      | _ x y =>
        intro h
        rcases hits x y h with h' | h'
        · exact edge_of_infix p (M.adj_sub h) (by simpa [supp] using h')
        · rw [Sym2.eq_swap]
          exact edge_of_infix p (M.adj_sub h).symm (by simpa [supp] using h')


theorem cycleOfListMapped {U V : Type*} [DecidableEq V] {G : SimpleGraph V} (M : G.Subgraph)
    (f : U ≃ V) (l : List U) (hn : 3 ≤ l.length) (nd : l.Nodup) (cover : ∀ x, x ∈ l)
    (adj : (l ++ l.take 1).IsChain (fun x y => G.Adj (f x) (f y)))
    (hits : ∀ x y, M.Adj (f x) (f y) → ([x,y] <:+: (l ++ l.take 1)) ∨ ([y,x] <:+: (l ++ l.take 1))) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  apply cycleOfList M (l.map f) (by simpa using hn) (nd.map f.injective)
  · intro x
    simpa using List.mem_map_of_mem (f := f) (cover (f.symm x))
  · simpa [List.map_take] using (List.isChain_map (R := G.Adj) f).mpr adj
  · intro x y
    obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    intro h
    exact (hits a b h).imp
      (fun h => by simpa [List.map_take] using h.map (⇑f))
      (fun h => by simpa [List.map_take] using h.map (⇑f))

end HC3

namespace HC3

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes

private def square : List (Fin 2 → Bool) :=
  [![false, false], ![true, false], ![true, true], ![false, true]]

theorem dimensionTwo (M : (hypercube 2).Subgraph) :
    ∃ (a : Fin 2 → Bool) (p : (hypercube 2).Walk a a), p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  apply cycleOfList M square (by decide) (by decide) (by decide)
  · unfold hypercube
    decide
  · have aux : ∀ x y, (hypercube 2).Adj x y →
        ([x,y] <:+: (square ++ square.take 1)) ∨ ([y,x] <:+: (square ++ square.take 1)) := by
      unfold hypercube
      decide
    exact fun x y h => aux x y (M.adj_sub h)

end HC3
namespace HC3

local instance (a b : Fin 8) : Decidable (smallAdj a b) := by unfold smallAdj; infer_instance
local instance (a b : Fin 8 × Bool) : Decidable (blockAdj a b) := by unfold blockAdj; infer_instance
local instance {α : Type*} [DecidableEq α] (l : List α) (x y : α) : Decidable (hit l x y) := by unfold hit; infer_instance

private def cubeEdges : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]

/-- The maximal matchings of the cube, with each edge oriented from its smaller end. -/
private def mx : Fin 17 → List (Fin 8 × Fin 8) := ![
  [(0, 4), (1, 5), (2, 6), (3, 7)],
  [(1, 3), (2, 6), (4, 5)],
  [(0, 2), (3, 7), (4, 5)],
  [(0, 1), (2, 6), (3, 7), (4, 5)],
  [(1, 5), (2, 3), (4, 6)],
  [(0, 1), (3, 7), (4, 6)],
  [(0, 2), (1, 5), (3, 7), (4, 6)],
  [(0, 4), (2, 3), (5, 7)],
  [(0, 1), (2, 6), (5, 7)],
  [(0, 4), (1, 3), (2, 6), (5, 7)],
  [(0, 2), (1, 3), (4, 6), (5, 7)],
  [(0, 1), (2, 3), (4, 6), (5, 7)],
  [(0, 4), (1, 3), (6, 7)],
  [(0, 2), (1, 5), (6, 7)],
  [(0, 4), (1, 5), (2, 3), (6, 7)],
  [(0, 2), (1, 3), (4, 5), (6, 7)],
  [(0, 1), (2, 3), (4, 5), (6, 7)]]

private theorem listEdges : ∀ (a b : Fin 8), smallAdj a b →
    (a,b) ∈ cubeEdges ∨ (b,a) ∈ cubeEdges := by decide

private def Compatible (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Bool) : Prop :=
  ¬ (s0 = true ∧ s1 = true) ∧
  ¬ (s0 = true ∧ s2 = true) ∧
  ¬ (s0 = true ∧ s3 = true) ∧
  ¬ (s0 = true ∧ s4 = true) ∧
  ¬ (s1 = true ∧ s2 = true) ∧
  ¬ (s1 = true ∧ s5 = true) ∧
  ¬ (s1 = true ∧ s6 = true) ∧
  ¬ (s2 = true ∧ s8 = true) ∧
  ¬ (s2 = true ∧ s9 = true) ∧
  ¬ (s3 = true ∧ s4 = true) ∧
  ¬ (s3 = true ∧ s5 = true) ∧
  ¬ (s3 = true ∧ s7 = true) ∧
  ¬ (s4 = true ∧ s8 = true) ∧
  ¬ (s4 = true ∧ s10 = true) ∧
  ¬ (s5 = true ∧ s6 = true) ∧
  ¬ (s5 = true ∧ s7 = true) ∧
  ¬ (s6 = true ∧ s9 = true) ∧
  ¬ (s6 = true ∧ s11 = true) ∧
  ¬ (s7 = true ∧ s10 = true) ∧
  ¬ (s7 = true ∧ s11 = true) ∧
  ¬ (s8 = true ∧ s9 = true) ∧
  ¬ (s8 = true ∧ s10 = true) ∧
  ¬ (s9 = true ∧ s11 = true) ∧
  ¬ (s10 = true ∧ s11 = true)

private def Covered (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Bool) : Prop :=
  (s0 = false ∧ s1 = false ∧ s3 = false ∧ s5 = false ∧ s8 = false ∧ s9 = false ∧ s10 = false ∧ s11 = false) ∨
  (s0 = false ∧ s1 = false ∧ s2 = false ∧ s4 = false ∧ s5 = false ∧ s7 = false ∧ s9 = false ∧ s10 = false ∧ s11 = false) ∨
  (s0 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false ∧ s5 = false ∧ s6 = false ∧ s9 = false ∧ s10 = false ∧ s11 = false) ∨
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false ∧ s5 = false ∧ s9 = false ∧ s10 = false ∧ s11 = false) ∨
  (s0 = false ∧ s1 = false ∧ s2 = false ∧ s3 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s10 = false ∧ s11 = false) ∨
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false ∧ s5 = false ∧ s6 = false ∧ s8 = false ∧ s10 = false ∧ s11 = false) ∨
  (s0 = false ∧ s2 = false ∧ s3 = false ∧ s5 = false ∧ s6 = false ∧ s8 = false ∧ s10 = false ∧ s11 = false) ∨
  (s0 = false ∧ s1 = false ∧ s3 = false ∧ s4 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s9 = false ∧ s11 = false) ∨
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false ∧ s5 = false ∧ s7 = false ∧ s8 = false ∧ s9 = false ∧ s11 = false) ∨
  (s0 = false ∧ s1 = false ∧ s4 = false ∧ s5 = false ∧ s7 = false ∧ s8 = false ∧ s9 = false ∧ s11 = false) ∨
  (s0 = false ∧ s2 = false ∧ s4 = false ∧ s5 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s11 = false) ∨
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s11 = false) ∨
  (s0 = false ∧ s1 = false ∧ s4 = false ∧ s5 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s9 = false ∧ s10 = false) ∨
  (s0 = false ∧ s2 = false ∧ s3 = false ∧ s5 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s9 = false ∧ s10 = false) ∨
  (s0 = false ∧ s1 = false ∧ s3 = false ∧ s6 = false ∧ s7 = false ∧ s8 = false ∧ s9 = false ∧ s10 = false) ∨
  (s0 = false ∧ s2 = false ∧ s4 = false ∧ s5 = false ∧ s6 = false ∧ s7 = false ∧ s9 = false ∧ s10 = false) ∨
  (s1 = false ∧ s2 = false ∧ s3 = false ∧ s4 = false ∧ s6 = false ∧ s7 = false ∧ s9 = false ∧ s10 = false)

/-- Branch on selected edges. Each leaf either has two edges at one vertex or
all surviving edges belong to one of the listed maximal matchings. -/
private theorem coverTable : ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Bool,
    Compatible s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 → Covered s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 := by
  intro s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hc
  cases s0
  · cases s5
    · cases s8
      · cases s11
        · cases s1
          · cases s3
            · cases s9
              · cases s10
                · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · cases s4
                  · cases s7
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · cases s2
                · cases s6
                  · cases s10
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))
                    · cases s4
                      · cases s7
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))
                        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · exact False.elim (hc.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
            · cases s4
              · cases s7
                · cases s9
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))
                  · cases s2
                    · cases s6
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · exact False.elim (hc.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
          · cases s2
            · cases s6
              · cases s3
                · cases s10
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))
                  · cases s4
                    · cases s7
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · cases s4
                  · cases s7
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · exact False.elim (hc.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
            · exact False.elim (hc.2.2.2.2.1 ⟨rfl, rfl⟩)
        · cases s6
          · cases s7
            · cases s9
              · cases s10
                · cases s1
                  · cases s3
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))
                    · cases s4
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · cases s2
                    · cases s3
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))
                      · cases s4
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))
                        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.1 ⟨rfl, rfl⟩)
                · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨rfl, rfl⟩)
              · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
            · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
          · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
      · cases s9
        · cases s10
          · cases s2
            · cases s4
              · cases s6
                · cases s7
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))
                  · cases s3
                    · cases s11
                      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · cases s11
                  · cases s1
                    · cases s3
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
                      · cases s7
                        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
            · exact False.elim (hc.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
          · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
    · cases s6
      · cases s7
        · cases s1
          · cases s3
            · cases s8
              · cases s9
                · cases s10
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))
                  · cases s4
                    · cases s11
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · cases s11
                  · cases s2
                    · cases s4
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))
                      · cases s10
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))
                        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · cases s9
                · cases s10
                  · cases s2
                    · cases s4
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
            · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
          · exact False.elim (hc.2.2.2.2.2.1 ⟨rfl, rfl⟩)
        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
  · cases s1
    · cases s3
      · cases s2
        · cases s4
          · cases s11
            · cases s5
              · cases s8
                · cases s6
                  · cases s7
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))
                    · cases s10
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · cases s9
                    · cases s7
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))
                      · cases s10
                        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
                        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · cases s9
                  · cases s10
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · cases s6
                · cases s7
                  · cases s8
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))
                    · cases s9
                      · cases s10
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))
                        · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                      · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
            · cases s6
              · cases s7
                · cases s9
                  · cases s10
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))
                    · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨rfl, rfl⟩)
                  · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
                · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
              · exact False.elim (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl⟩)
          · exact False.elim (hc.2.2.2.1 ⟨rfl, rfl⟩)
        · exact False.elim (hc.2.1 ⟨rfl, rfl⟩)
      · exact False.elim (hc.2.2.1 ⟨rfl, rfl⟩)
    · exact False.elim (hc.1 ⟨rfl, rfl⟩)

private theorem extendList (R : Fin 8 → Fin 8 → Prop)
    (hs : ∀ x y, R x y → R y x)
    (hu : ∀ x y z, R x y → R x z → y = z)
    (ha : ∀ x y, R x y → smallAdj x y) :
    ∃ i : Fin 17, ∀ x y, R x y → (x,y) ∈ mx i ∨ (y,x) ∈ mx i := by
  classical
  have incompatible {x y z : Fin 8} (hne : y ≠ z) : ¬ (R x y ∧ R x z) :=
    fun h => hne (hu x y z h.1 h.2)
  have hc : Compatible (decide (R 0 1)) (decide (R 0 2)) (decide (R 0 4)) (decide (R 1 3)) (decide (R 1 5)) (decide (R 2 3)) (decide (R 2 6)) (decide (R 3 7)) (decide (R 4 5)) (decide (R 4 6)) (decide (R 5 7)) (decide (R 6 7)) := by
    unfold Compatible
    simp only [decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 0) (y := 1) (z := 2) (by decide) ⟨h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 0) (y := 1) (z := 4) (by decide) ⟨h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 1) (y := 0) (z := 3) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 1) (y := 0) (z := 5) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 0) (y := 2) (z := 4) (by decide) ⟨h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 2) (y := 0) (z := 3) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 2) (y := 0) (z := 6) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 4) (y := 0) (z := 5) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 4) (y := 0) (z := 6) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 1) (y := 3) (z := 5) (by decide) ⟨h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 3) (y := 1) (z := 2) (by decide) ⟨hs _ _ h, hs _ _ h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 3) (y := 1) (z := 7) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 5) (y := 1) (z := 4) (by decide) ⟨hs _ _ h, hs _ _ h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 5) (y := 1) (z := 7) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 2) (y := 3) (z := 6) (by decide) ⟨h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 3) (y := 2) (z := 7) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 6) (y := 2) (z := 4) (by decide) ⟨hs _ _ h, hs _ _ h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 6) (y := 2) (z := 7) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 7) (y := 3) (z := 5) (by decide) ⟨hs _ _ h, hs _ _ h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 7) (y := 3) (z := 6) (by decide) ⟨hs _ _ h, hs _ _ h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 4) (y := 5) (z := 6) (by decide) ⟨h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 5) (y := 4) (z := 7) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 6) (y := 4) (z := 7) (by decide) ⟨hs _ _ h, h'⟩
    · rintro ⟨h,h'⟩; exact incompatible (x := 7) (y := 5) (z := 6) (by decide) ⟨hs _ _ h, hs _ _ h'⟩
  have hc' := coverTable (decide (R 0 1)) (decide (R 0 2)) (decide (R 0 4)) (decide (R 1 3)) (decide (R 1 5)) (decide (R 2 3)) (decide (R 2 6)) (decide (R 3 7)) (decide (R 4 5)) (decide (R 4 6)) (decide (R 5 7)) (decide (R 6 7)) hc
  unfold Covered at hc'
  simp only [decide_eq_false_iff_not] at hc'
  suffices h : ∃ i : Fin 17, ∀ e ∈ cubeEdges, R e.1 e.2 → e ∈ mx i by
    obtain ⟨i,hi⟩ := h
    refine ⟨i, fun x y hxy => ?_⟩
    rcases listEdges x y (ha x y hxy) with h | h
    · exact Or.inl (hi _ h hxy)
    · exact Or.inr (hi _ h (hs _ _ hxy))
  rcases hc' with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · refine ⟨0, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h0 with ⟨s0, s1, s3, s5, s8, s9, s10, s11⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun _ => by decide, fun h => (s3 h).elim, fun _ => by decide, fun h => (s5 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s8 h).elim, fun h => (s9 h).elim, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨1, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h1 with ⟨s0, s1, s2, s4, s5, s7, s9, s10, s11⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun h => (s2 h).elim, fun _ => by decide, fun h => (s4 h).elim, fun h => (s5 h).elim, fun _ => by decide, fun h => (s7 h).elim, fun _ => by decide, fun h => (s9 h).elim, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨2, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h2 with ⟨s0, s2, s3, s4, s5, s6, s9, s10, s11⟩
    exact ⟨fun h => (s0 h).elim, fun _ => by decide, fun h => (s2 h).elim, fun h => (s3 h).elim, fun h => (s4 h).elim, fun h => (s5 h).elim, fun h => (s6 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s9 h).elim, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨3, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h3 with ⟨s1, s2, s3, s4, s5, s9, s10, s11⟩
    exact ⟨fun _ => by decide, fun h => (s1 h).elim, fun h => (s2 h).elim, fun h => (s3 h).elim, fun h => (s4 h).elim, fun h => (s5 h).elim, fun _ => by decide, fun _ => by decide, fun _ => by decide, fun h => (s9 h).elim, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨4, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h4 with ⟨s0, s1, s2, s3, s6, s7, s8, s10, s11⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun h => (s2 h).elim, fun h => (s3 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun _ => by decide, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨5, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h5 with ⟨s1, s2, s3, s4, s5, s6, s8, s10, s11⟩
    exact ⟨fun _ => by decide, fun h => (s1 h).elim, fun h => (s2 h).elim, fun h => (s3 h).elim, fun h => (s4 h).elim, fun h => (s5 h).elim, fun h => (s6 h).elim, fun _ => by decide, fun h => (s8 h).elim, fun _ => by decide, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨6, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h6 with ⟨s0, s2, s3, s5, s6, s8, s10, s11⟩
    exact ⟨fun h => (s0 h).elim, fun _ => by decide, fun h => (s2 h).elim, fun h => (s3 h).elim, fun _ => by decide, fun h => (s5 h).elim, fun h => (s6 h).elim, fun _ => by decide, fun h => (s8 h).elim, fun _ => by decide, fun h => (s10 h).elim, fun h => (s11 h).elim⟩
  · refine ⟨7, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h7 with ⟨s0, s1, s3, s4, s6, s7, s8, s9, s11⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun _ => by decide, fun h => (s3 h).elim, fun h => (s4 h).elim, fun _ => by decide, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun h => (s9 h).elim, fun _ => by decide, fun h => (s11 h).elim⟩
  · refine ⟨8, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h8 with ⟨s1, s2, s3, s4, s5, s7, s8, s9, s11⟩
    exact ⟨fun _ => by decide, fun h => (s1 h).elim, fun h => (s2 h).elim, fun h => (s3 h).elim, fun h => (s4 h).elim, fun h => (s5 h).elim, fun _ => by decide, fun h => (s7 h).elim, fun h => (s8 h).elim, fun h => (s9 h).elim, fun _ => by decide, fun h => (s11 h).elim⟩
  · refine ⟨9, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h9 with ⟨s0, s1, s4, s5, s7, s8, s9, s11⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s4 h).elim, fun h => (s5 h).elim, fun _ => by decide, fun h => (s7 h).elim, fun h => (s8 h).elim, fun h => (s9 h).elim, fun _ => by decide, fun h => (s11 h).elim⟩
  · refine ⟨10, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h10 with ⟨s0, s2, s4, s5, s6, s7, s8, s11⟩
    exact ⟨fun h => (s0 h).elim, fun _ => by decide, fun h => (s2 h).elim, fun _ => by decide, fun h => (s4 h).elim, fun h => (s5 h).elim, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s11 h).elim⟩
  · refine ⟨11, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h11 with ⟨s1, s2, s3, s4, s6, s7, s8, s11⟩
    exact ⟨fun _ => by decide, fun h => (s1 h).elim, fun h => (s2 h).elim, fun h => (s3 h).elim, fun h => (s4 h).elim, fun _ => by decide, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s11 h).elim⟩
  · refine ⟨12, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h12 with ⟨s0, s1, s4, s5, s6, s7, s8, s9, s10⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s4 h).elim, fun h => (s5 h).elim, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun h => (s9 h).elim, fun h => (s10 h).elim, fun _ => by decide⟩
  · refine ⟨13, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h13 with ⟨s0, s2, s3, s5, s6, s7, s8, s9, s10⟩
    exact ⟨fun h => (s0 h).elim, fun _ => by decide, fun h => (s2 h).elim, fun h => (s3 h).elim, fun _ => by decide, fun h => (s5 h).elim, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun h => (s9 h).elim, fun h => (s10 h).elim, fun _ => by decide⟩
  · refine ⟨14, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h14 with ⟨s0, s1, s3, s6, s7, s8, s9, s10⟩
    exact ⟨fun h => (s0 h).elim, fun h => (s1 h).elim, fun _ => by decide, fun h => (s3 h).elim, fun _ => by decide, fun _ => by decide, fun h => (s6 h).elim, fun h => (s7 h).elim, fun h => (s8 h).elim, fun h => (s9 h).elim, fun h => (s10 h).elim, fun _ => by decide⟩
  · refine ⟨15, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h15 with ⟨s0, s2, s4, s5, s6, s7, s9, s10⟩
    exact ⟨fun h => (s0 h).elim, fun _ => by decide, fun h => (s2 h).elim, fun _ => by decide, fun h => (s4 h).elim, fun h => (s5 h).elim, fun h => (s6 h).elim, fun h => (s7 h).elim, fun _ => by decide, fun h => (s9 h).elim, fun h => (s10 h).elim, fun _ => by decide⟩
  · refine ⟨16, ?_⟩
    simp only [cubeEdges, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    rcases h16 with ⟨s1, s2, s3, s4, s6, s7, s9, s10⟩
    exact ⟨fun _ => by decide, fun h => (s1 h).elim, fun h => (s2 h).elim, fun h => (s3 h).elim, fun h => (s4 h).elim, fun _ => by decide, fun h => (s6 h).elim, fun h => (s7 h).elim, fun _ => by decide, fun h => (s9 h).elim, fun h => (s10 h).elim, fun _ => by decide⟩


private def baseC : Fin 17 → List (Fin 8) :=
  ![[0, 1, 5, 7, 3, 2, 6, 4],
    [0, 1, 3, 2, 6, 7, 5, 4],
    [0, 1, 3, 7, 5, 4, 6, 2],
    [0, 1, 3, 7, 5, 4, 6, 2],
    [0, 1, 5, 4, 6, 7, 3, 2],
    [0, 1, 3, 7, 5, 4, 6, 2],
    [0, 1, 5, 4, 6, 7, 3, 2],
    [0, 1, 3, 2, 6, 7, 5, 4],
    [0, 1, 3, 2, 6, 7, 5, 4],
    [0, 1, 3, 2, 6, 7, 5, 4],
    [0, 1, 3, 7, 5, 4, 6, 2],
    [0, 1, 5, 7, 3, 2, 6, 4],
    [0, 1, 3, 2, 6, 7, 5, 4],
    [0, 1, 5, 4, 6, 7, 3, 2],
    [0, 2, 3, 1, 5, 7, 6, 4],
    [0, 2, 6, 7, 3, 1, 5, 4],
    [0, 1, 3, 2, 6, 7, 5, 4]]

private theorem symHit {α : Type*} {l : List α} {x y : α} (h : hit l x y) : hit l y x := Or.symm h

set_option maxHeartbeats 3500000 in
private theorem cycleInBase : ∀ k, let l := baseC k
    3 ≤ l.length ∧ l.Nodup ∧ (∀ x, x ∈ l) ∧ (l ++ l.take 1).IsChain smallAdj ∧
      (∀ e ∈ mx k, hit (l ++ l.take 1) e.1 e.2) := by
  intro k
  fin_cases k <;> decide

theorem finiteThree (R : Fin 8 → Fin 8 → Prop) (hs : ∀ x y, R x y → R y x)
    (hu : ∀ x y z, R x y → R x z → y = z) (ha : ∀ x y, R x y → smallAdj x y) :
    ∃ l : List (Fin 8), 3 ≤ l.length ∧ l.Nodup ∧ (∀ x, x ∈ l) ∧
      (l ++ l.take 1).IsChain smallAdj ∧ (∀ x y, R x y → hit (l ++ l.take 1) x y) := by
  obtain ⟨i,h⟩ := extendList R hs hu ha
  obtain ⟨hl, hn, hc, ht, he⟩ := cycleInBase i
  refine ⟨_, hl, hn, hc, ht, fun x y hxy => ?_⟩
  rcases h x y hxy with h | h
  · exact he _ h
  · exact symHit (he _ h)

/-- Hamilton paths in the four-cube from the bottom copy of zero to its top
copy. Each contains another edge between the two layers. -/
private def pathMenu : Fin 81 → List (Fin 8 × Bool) :=
  ![[(0, false), (1, false), (3, false), (7, false), (5, false), (4, false), (6, false), (2, false), (2, true), (3, true), (1, true), (5, true), (7, true), (6, true), (4, true), (0, true)],
    [(0, false), (1, false), (3, false), (7, false), (5, false), (4, false), (6, false), (2, false), (2, true), (6, true), (4, true), (5, true), (7, true), (3, true), (1, true), (0, true)],
    [(0, false), (2, false), (3, false), (7, false), (6, false), (4, false), (5, false), (1, false), (1, true), (3, true), (2, true), (6, true), (7, true), (5, true), (4, true), (0, true)],
    [(0, false), (2, false), (3, false), (7, false), (6, false), (4, false), (5, false), (1, false), (1, true), (5, true), (4, true), (6, true), (7, true), (3, true), (2, true), (0, true)],
    [(0, false), (4, false), (5, false), (7, false), (6, false), (2, false), (3, false), (1, false), (1, true), (5, true), (4, true), (6, true), (7, true), (3, true), (2, true), (0, true)],
    [(0, false), (4, false), (6, false), (7, false), (5, false), (1, false), (3, false), (2, false), (2, true), (6, true), (4, true), (5, true), (7, true), (3, true), (1, true), (0, true)],
    [(0, false), (1, false), (5, false), (7, false), (3, false), (2, false), (6, false), (4, false), (4, true), (5, true), (1, true), (3, true), (7, true), (6, true), (2, true), (0, true)],
    [(0, false), (2, false), (6, false), (7, false), (3, false), (1, false), (5, false), (4, false), (4, true), (6, true), (2, true), (3, true), (7, true), (5, true), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (7, false), (6, false), (2, false), (3, false), (1, false), (1, true), (3, true), (2, true), (6, true), (7, true), (5, true), (4, true), (0, true)],
    [(0, false), (1, false), (5, false), (7, false), (3, false), (2, false), (6, false), (4, false), (4, true), (6, true), (2, true), (3, true), (7, true), (5, true), (1, true), (0, true)],
    [(0, false), (2, false), (6, false), (7, false), (3, false), (1, false), (5, false), (4, false), (4, true), (5, true), (1, true), (3, true), (7, true), (6, true), (2, true), (0, true)],
    [(0, false), (4, false), (6, false), (7, false), (5, false), (1, false), (3, false), (2, false), (2, true), (3, true), (1, true), (5, true), (7, true), (6, true), (4, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (7, false), (5, false), (4, false), (4, true), (5, true), (7, true), (6, true), (2, true), (3, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (7, false), (5, false), (4, false), (4, true), (6, true), (7, true), (5, true), (1, true), (3, true), (2, true), (0, true)],
    [(0, false), (1, false), (1, true), (3, true), (2, true), (6, true), (7, true), (5, true), (5, false), (7, false), (3, false), (2, false), (6, false), (4, false), (4, true), (0, true)],
    [(0, false), (1, false), (1, true), (5, true), (4, true), (6, true), (7, true), (3, true), (3, false), (7, false), (5, false), (4, false), (6, false), (2, false), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (7, false), (6, false), (4, false), (4, true), (5, true), (7, true), (6, true), (2, true), (3, true), (1, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (7, false), (6, false), (4, false), (4, true), (6, true), (7, true), (5, true), (1, true), (3, true), (2, true), (0, true)],
    [(0, false), (2, false), (2, true), (3, true), (1, true), (5, true), (7, true), (6, true), (6, false), (7, false), (3, false), (1, false), (5, false), (4, false), (4, true), (0, true)],
    [(0, false), (2, false), (2, true), (6, true), (4, true), (5, true), (7, true), (3, true), (3, false), (7, false), (6, false), (4, false), (5, false), (1, false), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (7, false), (6, false), (2, false), (2, true), (6, true), (7, true), (3, true), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (4, false), (4, true), (5, true), (1, true), (3, true), (7, true), (6, true), (6, false), (7, false), (5, false), (1, false), (3, false), (2, false), (2, true), (0, true)],
    [(0, false), (4, false), (4, true), (6, true), (2, true), (3, true), (7, true), (5, true), (5, false), (7, false), (6, false), (2, false), (3, false), (1, false), (1, true), (0, true)],
    [(0, false), (1, false), (5, false), (4, false), (6, false), (7, false), (3, false), (2, false), (2, true), (6, true), (7, true), (3, true), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (7, false), (6, false), (2, false), (2, true), (3, true), (7, true), (6, true), (4, true), (5, true), (1, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (1, true), (3, true), (2, true), (6, true), (7, true), (5, true), (5, false), (7, false), (6, false), (4, false), (4, true), (0, true)],
    [(0, false), (2, false), (3, false), (7, false), (6, false), (4, false), (5, false), (1, false), (1, true), (5, true), (7, true), (3, true), (2, true), (6, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (7, false), (6, false), (2, false), (3, false), (1, false), (1, true), (3, true), (7, true), (5, true), (4, true), (6, true), (2, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (1, true), (5, true), (4, true), (6, true), (7, true), (3, true), (3, false), (7, false), (6, false), (2, false), (2, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (7, false), (5, false), (4, false), (4, true), (5, true), (1, true), (3, true), (7, true), (6, true), (2, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (7, false), (5, false), (4, false), (4, true), (6, true), (2, true), (3, true), (7, true), (5, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (2, true), (3, true), (1, true), (5, true), (7, true), (6, true), (6, false), (7, false), (5, false), (4, false), (4, true), (0, true)],
    [(0, false), (1, false), (3, false), (7, false), (5, false), (4, false), (6, false), (2, false), (2, true), (3, true), (7, true), (6, true), (4, true), (5, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (7, false), (5, false), (4, false), (6, false), (2, false), (2, true), (6, true), (7, true), (3, true), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (1, false), (5, false), (7, false), (3, false), (2, false), (6, false), (4, false), (4, true), (6, true), (7, true), (5, true), (1, true), (3, true), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (7, false), (6, false), (4, false), (4, true), (5, true), (1, true), (3, true), (7, true), (6, true), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (7, false), (6, false), (4, false), (4, true), (6, true), (2, true), (3, true), (7, true), (5, true), (1, true), (0, true)],
    [(0, false), (2, false), (3, false), (7, false), (6, false), (4, false), (5, false), (1, false), (1, true), (3, true), (7, true), (5, true), (4, true), (6, true), (2, true), (0, true)],
    [(0, false), (2, false), (6, false), (7, false), (3, false), (1, false), (5, false), (4, false), (4, true), (5, true), (7, true), (6, true), (2, true), (3, true), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (7, false), (6, false), (2, false), (3, false), (1, false), (1, true), (5, true), (7, true), (3, true), (2, true), (6, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (7, false), (6, false), (2, false), (2, true), (3, true), (1, true), (5, true), (7, true), (6, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (7, false), (6, false), (2, false), (2, true), (6, true), (4, true), (5, true), (7, true), (3, true), (1, true), (0, true)],
    [(0, false), (4, false), (6, false), (7, false), (5, false), (1, false), (3, false), (2, false), (2, true), (3, true), (7, true), (6, true), (4, true), (5, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (7, false), (7, true), (3, true), (1, true), (5, true), (5, false), (4, false), (4, true), (6, true), (2, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (4, false), (5, false), (7, false), (7, true), (6, true), (2, true), (3, true), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (4, false), (5, false), (7, false), (7, true), (3, true), (2, true), (6, true), (4, true), (5, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (4, false), (5, false), (7, false), (7, true), (3, true), (1, true), (5, true), (4, true), (6, true), (2, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (6, false), (4, false), (4, true), (5, true), (5, false), (7, false), (7, true), (6, true), (2, true), (3, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (2, true), (6, true), (7, true), (3, true), (1, true), (5, true), (5, false), (7, false), (6, false), (4, false), (4, true), (0, true)],
    [(0, false), (1, false), (3, false), (2, false), (2, true), (6, true), (4, true), (5, true), (5, false), (4, false), (6, false), (7, false), (7, true), (3, true), (1, true), (0, true)],
    [(0, false), (1, false), (3, false), (7, false), (5, false), (4, false), (4, true), (5, true), (1, true), (3, true), (7, true), (6, true), (6, false), (2, false), (2, true), (0, true)],
    [(0, false), (1, false), (3, false), (7, false), (5, false), (4, false), (4, true), (6, true), (6, false), (2, false), (2, true), (3, true), (7, true), (5, true), (1, true), (0, true)],
    [(0, false), (1, false), (5, false), (4, false), (6, false), (7, false), (7, true), (5, true), (1, true), (3, true), (3, false), (2, false), (2, true), (6, true), (4, true), (0, true)],
    [(0, false), (1, false), (5, false), (4, false), (6, false), (2, false), (3, false), (7, false), (7, true), (5, true), (1, true), (3, true), (2, true), (6, true), (4, true), (0, true)],
    [(0, false), (1, false), (5, false), (4, false), (4, true), (6, true), (7, true), (5, true), (1, true), (3, true), (3, false), (7, false), (6, false), (2, false), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (4, false), (6, false), (7, false), (7, true), (5, true), (1, true), (3, true), (2, true), (6, true), (4, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (4, false), (6, false), (7, false), (7, true), (3, true), (2, true), (6, true), (4, true), (5, true), (1, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (4, false), (6, false), (7, false), (7, true), (3, true), (1, true), (5, true), (4, true), (6, true), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (4, false), (4, true), (6, true), (6, false), (7, false), (7, true), (5, true), (1, true), (3, true), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (5, false), (7, false), (7, true), (3, true), (2, true), (6, true), (6, false), (4, false), (4, true), (5, true), (1, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (1, true), (5, true), (4, true), (6, true), (6, false), (4, false), (5, false), (7, false), (7, true), (3, true), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (1, true), (5, true), (7, true), (3, true), (2, true), (6, true), (6, false), (7, false), (5, false), (4, false), (4, true), (0, true)],
    [(0, false), (2, false), (3, false), (1, false), (1, true), (5, true), (5, false), (7, false), (7, true), (3, true), (2, true), (6, true), (6, false), (4, false), (4, true), (0, true)],
    [(0, false), (2, false), (3, false), (7, false), (6, false), (4, false), (4, true), (5, true), (5, false), (1, false), (1, true), (3, true), (7, true), (6, true), (2, true), (0, true)],
    [(0, false), (2, false), (3, false), (7, false), (6, false), (4, false), (4, true), (6, true), (2, true), (3, true), (7, true), (5, true), (5, false), (1, false), (1, true), (0, true)],
    [(0, false), (2, false), (6, false), (4, false), (5, false), (7, false), (7, true), (6, true), (2, true), (3, true), (3, false), (1, false), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (2, false), (6, false), (4, false), (5, false), (1, false), (3, false), (7, false), (7, true), (6, true), (2, true), (3, true), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (2, false), (6, false), (4, false), (4, true), (5, true), (7, true), (6, true), (2, true), (3, true), (3, false), (7, false), (5, false), (1, false), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (7, false), (6, false), (2, false), (2, true), (3, true), (3, false), (1, false), (1, true), (5, true), (7, true), (6, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (7, false), (6, false), (2, false), (2, true), (6, true), (4, true), (5, true), (7, true), (3, true), (3, false), (1, false), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (2, false), (6, false), (7, false), (7, true), (5, true), (4, true), (6, true), (2, true), (3, true), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (2, false), (6, false), (7, false), (7, true), (5, true), (1, true), (3, true), (2, true), (6, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (2, false), (6, false), (7, false), (7, true), (3, true), (1, true), (5, true), (4, true), (6, true), (2, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (2, false), (2, true), (6, true), (6, false), (7, false), (7, true), (3, true), (1, true), (5, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (3, false), (7, false), (7, true), (5, true), (4, true), (6, true), (6, false), (2, false), (2, true), (3, true), (1, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (1, true), (3, true), (2, true), (6, true), (6, false), (2, false), (3, false), (7, false), (7, true), (5, true), (4, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (1, true), (3, true), (7, true), (5, true), (4, true), (6, true), (6, false), (7, false), (3, false), (2, false), (2, true), (0, true)],
    [(0, false), (4, false), (5, false), (1, false), (1, true), (3, true), (3, false), (7, false), (7, true), (5, true), (4, true), (6, true), (6, false), (2, false), (2, true), (0, true)],
    [(0, false), (4, false), (6, false), (2, false), (3, false), (1, false), (5, false), (7, false), (7, true), (6, true), (4, true), (5, true), (1, true), (3, true), (2, true), (0, true)],
    [(0, false), (4, false), (6, false), (2, false), (3, false), (7, false), (7, true), (6, true), (4, true), (5, true), (5, false), (1, false), (1, true), (3, true), (2, true), (0, true)],
    [(0, false), (4, false), (6, false), (2, false), (2, true), (3, true), (7, true), (6, true), (4, true), (5, true), (5, false), (7, false), (3, false), (1, false), (1, true), (0, true)]]

/-- A path index for each ordered pair of maximal layer matchings. -/
private def choices : Fin 17 → Fin 17 → Fin 81 :=
  ![![20, 20, 28, 41, 24, 24, 28, 40, 41, 75, 77, 74, 20, 28, 40, 79, 24],
    ![20, 1, 4, 1, 0, 1, 4, 0, 1, 8, 13, 7, 0, 4, 0, 10, 12],
    ![26, 2, 3, 19, 3, 7, 3, 2, 7, 2, 37, 7, 2, 3, 18, 10, 38],
    ![33, 1, 15, 1, 0, 1, 15, 0, 1, 53, 54, 51, 0, 15, 0, 50, 32],
    ![23, 2, 3, 5, 3, 5, 3, 2, 5, 2, 17, 9, 2, 3, 11, 6, 16],
    ![23, 1, 6, 1, 0, 1, 15, 0, 1, 14, 34, 9, 0, 6, 0, 6, 32],
    ![26, 2, 3, 19, 3, 19, 3, 2, 19, 2, 37, 64, 2, 3, 66, 63, 67],
    ![39, 5, 4, 5, 4, 5, 4, 8, 5, 8, 27, 22, 8, 4, 11, 21, 42],
    ![33, 1, 6, 1, 0, 1, 15, 0, 1, 14, 13, 9, 0, 6, 0, 6, 12],
    ![39, 8, 4, 69, 4, 22, 4, 8, 22, 8, 27, 22, 8, 4, 68, 78, 80],
    ![62, 16, 35, 59, 17, 36, 60, 25, 16, 25, 17, 36, 25, 17, 65, 35, 16],
    ![48, 6, 6, 45, 9, 9, 46, 14, 9, 14, 34, 9, 14, 6, 44, 6, 47],
    ![20, 5, 4, 5, 4, 5, 4, 8, 5, 8, 27, 22, 8, 4, 11, 21, 24],
    ![26, 2, 3, 19, 3, 7, 3, 2, 7, 2, 17, 7, 2, 3, 18, 10, 16],
    ![73, 5, 21, 5, 11, 5, 72, 11, 5, 71, 76, 70, 11, 21, 11, 21, 42],
    ![61, 10, 10, 56, 7, 7, 57, 18, 7, 55, 58, 7, 18, 10, 18, 10, 38],
    ![23, 12, 29, 49, 13, 30, 43, 31, 12, 52, 13, 30, 23, 13, 31, 29, 12]]

set_option maxHeartbeats 3500000 in
private theorem validPaths : ∀ k, let l := pathMenu k
    l.head? = some (0,false) ∧ l.getLast? = some (0,true) ∧ l.Nodup ∧
      (∀ x, x ∈ l) ∧ l.IsChain blockAdj ∧ ∃ v, hit l (v,false) (v,true) := by
  intro k
  fin_cases k <;> decide

private def testChoice (i j : Fin 17) : Bool :=
  let l := pathMenu (choices i j)
  (mx i).all (fun e => decide (hit l (e.1,false) (e.2,false))) &&
    (mx j).all (fun e => decide (hit l (e.1,true) (e.2,true)))

set_option maxHeartbeats 3500000 in
private theorem allChoices : ∀ i j, testChoice i j = true := by
  intro i
  fin_cases i <;> decide

private theorem validChoices : ∀ i j, let l := pathMenu (choices i j)
    (∀ e ∈ mx i, hit l (e.1,false) (e.2,false)) ∧
      (∀ e ∈ mx j, hit l (e.1,true) (e.2,true)) := by
  intro i j
  simpa only [testChoice, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using allChoices i j

private theorem blockZero (R : Bool → Fin 8 → Fin 8 → Prop)
    (hs : ∀ b x y, R b x y → R b y x)
    (hu : ∀ b x y z, R b x y → R b x z → y = z)
    (ha : ∀ b x y, R b x y → smallAdj x y) :
    ∃ l : List (Fin 8 × Bool), l.head? = some (0,false) ∧ l.getLast? = some (0,true) ∧
      l.Nodup ∧ (∀ x, x ∈ l) ∧ l.IsChain blockAdj ∧
      (∀ b x y, R b x y → hit l (x,b) (y,b)) ∧ ∃ v, hit l (v,false) (v,true) := by
  obtain ⟨i,hi⟩ := extendList (R false) (hs false) (hu false) (ha false)
  obtain ⟨j,hj⟩ := extendList (R true) (hs true) (hu true) (ha true)
  obtain ⟨hh,ht,hn,hc,ha',hv⟩ := validPaths (choices i j)
  obtain ⟨hI,hJ⟩ := validChoices i j
  refine ⟨_,hh,ht,hn,hc,ha',?_,hv⟩
  intro b x y hxy
  cases b
  · rcases hi x y hxy with h | h
    · exact hI _ h
    · exact symHit (hI _ h)
  · rcases hj x y hxy with h | h
    · exact hJ _ h
    · exact symHit (hJ _ h)

private theorem fmapHit {α β : Type*} (f : α → β) {l : List α} {x y : α}
    (h : hit l x y) : hit (l.map f) (f x) (f y) := by
  rcases h with h | h
  · exact Or.inl (List.IsInfix.map f h)
  · exact Or.inr (List.IsInfix.map f h)

private theorem xorInvol : ∀ u x : Fin 8, u ^^^ (u ^^^ x) = x := by decide
private theorem xorZero : ∀ u : Fin 8, u ^^^ 0 = u := by decide
private theorem xorAdj : ∀ u x y : Fin 8, smallAdj (u ^^^ x) (u ^^^ y) ↔ smallAdj x y := by decide

theorem finiteBlock (R : Bool → Fin 8 → Fin 8 → Prop)
    (hs : ∀ b x y, R b x y → R b y x)
    (hu : ∀ b x y z, R b x y → R b x z → y = z)
    (ha : ∀ b x y, R b x y → smallAdj x y) (u : Fin 8) :
    ∃ l : List (Fin 8 × Bool), l.head? = some (u,false) ∧ l.getLast? = some (u,true) ∧
      l.Nodup ∧ (∀ x, x ∈ l) ∧ l.IsChain blockAdj ∧
      (∀ b x y, R b x y → hit l (x,b) (y,b)) ∧ ∃ v, hit l (v,false) (v,true) := by
  let f : Fin 8 × Bool → Fin 8 × Bool := fun p => (u ^^^ p.1, p.2)
  have hf : Function.Involutive f := by
    intro p
    exact Prod.ext (xorInvol _ _) rfl
  obtain ⟨l,hh,ht,hn,hc,hchain,he,v,hv⟩ := blockZero
    (fun b x y => R b (u ^^^ x) (u ^^^ y))
    (fun b x y => hs b _ _)
    (fun b x y z h₁ h₂ => (show Function.Involutive (fun x : Fin 8 => u ^^^ x) from xorInvol u).injective (hu b _ _ _ h₁ h₂))
    (fun b x y h => (xorAdj u x y).mp (ha b _ _ h))
  refine ⟨l.map f, ?_, ?_, hn.map hf.injective, ?_, ?_, ?_, u ^^^ v, fmapHit f hv⟩
  · simp [hh, f]
  · simp [ht, f]
  · intro x; exact List.mem_map.mpr ⟨f x, hc _, hf _⟩
  · apply (List.isChain_map f).mpr
    apply hchain.imp
    rintro p q (⟨h,h'⟩|⟨h,h'⟩)
    · exact Or.inl ⟨congrArg (fun t => u ^^^ t) h, h'⟩
    · exact Or.inr ⟨(xorAdj u _ _).mpr h,h'⟩
  · intro b x y hxy
    have h := he b (u ^^^ x) (u ^^^ y) (by simpa only [xorInvol] using hxy)
    simpa only [f, xorInvol] using fmapHit f h

end HC3


namespace HC3

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes

private abbrev OneBit {α : Type*} (f g : α → Bool) := ∃! i, f i ≠ g i

private theorem ob_sym {α : Type*} {f g : α → Bool} (h : OneBit f g) : OneBit g f := by
  simpa only [OneBit, ne_comm] using h

private theorem ob_cons_tail {k : ℕ} (b : Bool) {f g : Fin k → Bool} (h : OneBit f g) :
    OneBit (Fin.cons b f) (Fin.cons b g) := by
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨i.succ, by simpa using hi, ?_⟩
  intro j hj
  cases j using Fin.cases with
  | zero => simp at hj
  | succ j => exact congrArg Fin.succ (hu j (by simpa using hj))

private theorem ob_cons_head {k : ℕ} {b c : Bool} (h : b ≠ c) (f : Fin k → Bool) :
    OneBit (Fin.cons b f) (Fin.cons c f) := by
  refine ⟨0, by simpa using h, ?_⟩
  intro j hj
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp at hj

private def reflectHalf (n : ℕ) : Fin (n + n) ≃ Bool × Fin n where
  toFun i := if h : i.val < n then (false, ⟨i.val, h⟩)
    else (true, ⟨n + n - 1 - i.val, by have := i.isLt; omega⟩)
  invFun p := if p.1 then ⟨n + n - 1 - p.2.val, by have := p.2.isLt; omega⟩
    else ⟨p.2.val, by have := p.2.isLt; omega⟩
  left_inv i := by
    have := i.isLt
    apply Fin.ext
    dsimp
    split <;> simp
    omega
  right_inv := by
    rintro ⟨b,i⟩
    have := i.isLt
    cases b <;> dsimp
    · split
      · rfl
      · omega
    · split
      · omega
      · congr 2
        omega

private def consEquiv (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k+1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := by rintro ⟨b,f⟩; simp
  right_inv := Fin.cons_self_tail

private theorem reflect_edges {n : ℕ} (i j : Fin (n+n)) (_hn : 0 < n)
    (hij : i.val + 1 = j.val ∨ (i.val + 1 = n+n ∧ j.val = 0)) :
    let p := reflectHalf n i
    let q := reflectHalf n j
    (p.1 ≠ q.1 ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ ((p.2.val + 1 = q.2.val) ∨ (q.2.val + 1 = p.2.val))) := by
  dsimp [reflectHalf]
  have := i.isLt
  have := j.isLt
  split <;> split <;> simp <;> omega

private theorem gray_enum (k : ℕ) :
    ∃ e : Fin (2^k) ≃ (Fin k → Bool), ∀ (i j : Fin (2^k)), 1 < 2^k →
      (i.val + 1 = j.val ∨ (i.val + 1 = 2^k ∧ j.val = 0)) → OneBit (e i) (e j) := by
  induction k with
  | zero =>
    exact ⟨Equiv.ofUnique (Fin 1) (Fin 0 → Bool), by simp⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := ih
    have hh : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    let h := (finCongr hh).trans (reflectHalf (2^k))
    let E := (h.trans ((Equiv.refl Bool).prodCongr e)).trans (consEquiv k)
    refine ⟨E, ?_⟩
    intro i j _ hij
    change OneBit (Fin.cons (h i).1 (e (h i).2)) (Fin.cons (h j).1 (e (h j).2))
    have hed := reflect_edges (finCongr hh i) (finCongr hh j) (by positivity) (by simpa [hh] using hij)
    change ((h i).1 ≠ (h j).1 ∧ (h i).2 = (h j).2) ∨
      ((h i).1 = (h j).1 ∧ ((h i).2.val + 1 = (h j).2.val ∨ (h j).2.val + 1 = (h i).2.val)) at hed
    rcases hed with ⟨hb,hv⟩ | ⟨hb,hv | hv⟩
    · rw [hv]
      exact ob_cons_head hb _
    · rw [hb]
      exact ob_cons_tail _ (he _ _ (by have := (h j).2.isLt; omega) (Or.inl hv))
    · rw [hb]
      exact ob_cons_tail _ (ob_sym (he _ _ (by have := (h i).2.isLt; omega) (Or.inl hv)))

def cubeThree : Fin 8 ≃ (Fin 3 → Bool) where
  toFun x i := x.val.testBit i.val
  invFun f := ⟨(f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat, by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩
  left_inv := by decide
  right_inv := by decide

private theorem bits_adj : ∀ u v : Fin 8, smallAdj u v ↔ OneBit (cubeThree u) (cubeThree v) := by
  unfold smallAdj OneBit ExistsUnique
  decide



private theorem adj_ob {d} (x y : Fin d → Bool) : (hypercube d).Adj x y ↔ OneBit x y := by
  have h : hammingDist x y = 1 ↔ OneBit x y := by
    simp [hammingDist, Finset.card_eq_one_iff_existsUnique, OneBit]
  rw [hypercube, SimpleGraph.fromRel_adj]
  change (x ≠ y ∧ (hammingDist x y = 1 ∨ hammingDist y x = 1)) ↔ _
  rw [hammingDist_comm y x, or_self, h]
  refine and_iff_right_of_imp ?_
  rintro ⟨i,hi,_⟩ rfl
  exact hi rfl

theorem cubeThree_adj (u v : Fin 8) :
    (hypercube 3).Adj (cubeThree u) (cubeThree v) ↔ smallAdj u v :=
  (adj_ob _ _).trans (bits_adj _ _).symm

private theorem ob_sum_left {A B : Type*} {f g : A → Bool} (h : B → Bool) :
    OneBit (Sum.elim f h) (Sum.elim g h) ↔ OneBit f g := by
  constructor
  · rintro ⟨i, hi, hu⟩
    cases i with
    | inr i => exact (hi rfl).elim
    | inl i =>
      exact ⟨i, hi, fun j hj => Sum.inl.inj (hu (.inl j) hj)⟩
  · rintro ⟨i,hi,hu⟩
    refine ⟨.inl i, hi, ?_⟩
    rintro (j|j) hj
    · exact congrArg Sum.inl (hu j hj)
    · exact (hj rfl).elim

private theorem ob_sum_right {A B : Type*} (f : A → Bool) {g h : B → Bool}
    (hh : OneBit g h) : OneBit (Sum.elim f g) (Sum.elim f h) := by
  obtain ⟨i,hi,hu⟩ := hh
  refine ⟨.inr i, hi, ?_⟩
  rintro (j|j) hj
  · exact (hj rfl).elim
  · exact congrArg Sum.inr (hu j hj)

private def reassoc {A B C : Type*} : ((A × B) × C) ≃ (A × (B × C)) :=
  Equiv.prodAssoc _ _ _

theorem coordinates {d : ℕ} (hd : 4 ≤ d) (M : (hypercube d).Subgraph) (S : Finset (Fin d))
    (hs : S.card ≤ 3) (hS : ∀ x y, M.Adj x y → ∀ i, x i ≠ y i → i ∈ S) :
    ∃ E : ((Fin 8 × Bool) × Fin (2^(d-4))) ≃ (Fin d → Bool),
      (∀ u v i, blockAdj u v → (hypercube d).Adj (E (u,i)) (E (v,i))) ∧
      (∀ u (i j : Fin (2^(d-4))), i.val+1=j.val → (hypercube d).Adj (E (u,i)) (E (u,j))) ∧
      ∀ u v i j, M.Adj (E (u,i)) (E (v,j)) → i=j ∧ u.2=v.2 ∧ smallAdj u.1 v.1 := by
  classical
  obtain ⟨T,hST,hT⟩ := Finset.exists_superset_card_eq hs (by simpa using (show 3 ≤ d by omega))
  let k := d-4
  have hK : Fintype.card {j : Fin d // j ∉ T} = k+1 := by
    rw [Fintype.card_subtype_compl (fun j => j ∈ T)]
    rw [Fintype.card_fin, Fintype.card_coe, hT]
    dsimp [k]
    omega
  let eL := T.equivFinOfCardEq hT
  let eR := Fintype.equivFinOfCardEq hK
  let C : (Fin 3 ⊕ Fin (k+1)) ≃ Fin d :=
    (eL.symm.sumCongr eR.symm).trans (Equiv.sumCompl (· ∈ T))
  obtain ⟨g,hg⟩ := gray_enum k
  let residual := ((Equiv.refl Bool).prodCongr g).trans (consEquiv k)
  let B := (reassoc.trans (cubeThree.prodCongr residual)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool).symm
  let E := B.trans (C.arrowCongr (Equiv.refl Bool))
  have val (u : Fin 8 × Bool) (i : Fin (2^k)) (j : Fin 3 ⊕ Fin (k+1)) :
      E (u,i) (C j) = Sum.elim (cubeThree u.1) (Fin.cons u.2 (g i)) j := by
    change Sum.elim _ _ (C.symm (C j)) = _
    rw [C.symm_apply_apply]
    rfl
  have adj (u v : Fin 8 × Bool) (i j : Fin (2^k)) :
      (hypercube d).Adj (E (u,i)) (E (v,j)) ↔
      OneBit (Sum.elim (cubeThree u.1) (Fin.cons u.2 (g i)))
        (Sum.elim (cubeThree v.1) (Fin.cons v.2 (g j))) := by
    rw [adj_ob, OneBit, OneBit]
    exact (C.existsUnique_congr (fun z => by rw [val,val])).symm
  refine ⟨E, ?_, ?_, ?_⟩
  · intro u v i h
    apply (adj _ _ _ _).2
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁]
      exact ob_sum_right _ (ob_cons_head h₂ _)
    · rw [h₂]
      exact (ob_sum_left _).2 ((bits_adj _ _).1 h₁)
  · intro u i j h
    apply (adj _ _ _ _).2
    apply ob_sum_right
    apply ob_cons_tail
    exact hg _ _ (by dsimp [k]; have := j.isLt; omega) (Or.inl h)
  · intro u v i j h
    have heq (z : Fin (k+1)) : Fin.cons (α := fun _ => Bool) u.2 (g i) z = Fin.cons (α := fun _ => Bool) v.2 (g j) z := by
      by_contra hh
      have hcard := hST (hS _ _ h (C (.inr z)) (by simpa only [val, Sum.elim_inr] using hh))
      exact (eR.symm z).property hcard
    have h₁ : i = j := g.injective (funext fun t => by simpa using heq t.succ)
    have h₂ : u.2 = v.2 := by simpa using heq 0
    subst j
    have hh := (adj _ _ _ _).1 (M.adj_sub h)
    rw [h₂] at hh
    exact ⟨rfl,h₂,(bits_adj _ _).2 ((ob_sum_left _).1 hh)⟩

end HC3

namespace HC3

variable {V : Type*}

theorem hit_map {U : Type*} (f : U → V) {l : List U} {x y} (h : hit l x y) :
    hit (l.map f) (f x) (f y) := by
  rcases h with h | h
  · exact Or.inl (by simpa using h.map f)
  · exact Or.inr (by simpa using h.map f)

theorem hit_extend {l l' : List V} {x y} (h : hit l x y) (hh : l <:+: l') :
    hit l' x y := h.imp (·.trans hh) (·.trans hh)

theorem hit_rev {l : List V} {x y} (h : hit l x y) : hit l.reverse x y := by
  rcases h with h | h
  · exact Or.inr (by simpa using List.reverse_infix.mpr h)
  · exact Or.inl (by simpa using List.reverse_infix.mpr h)

theorem directed_hit_rel {A : V → V → Prop} {l : List V} {x y}
    (hc : l.IsChain A) (h : [x,y] <:+: l) : A x y := by
  obtain ⟨p, q, rfl⟩ := h
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mp hc (l₁ := p) (l₂ := q)
  simp

theorem retainHit {p q m : List V} {a b x y : V}
    (hp : p.getLast? = some a) (hq : q.head? = some b)
    (h : hit (p ++ q) x y) (hne : ¬ ((x=a ∧ y=b) ∨ (x=b ∧ y=a))) :
    hit (p ++ m ++ q) x y := by
  let D (i j : V) := [i,j] <:+: p ∨ [i,j] <:+: q ∨ (i=a ∧ j=b)
  have hD : (p ++ q).IsChain D := by
    apply (List.isChain_isInfix p).imp (S := D) (fun _ _ ht => Or.inl ht) |>.append
      ((List.isChain_isInfix q).imp (fun _ _ ht => Or.inr (Or.inl ht)))
    simp [hp, hq, D]
  have go {i j : V} (hij : [i,j] <:+: p ++ q) (hh : ¬ (i=a ∧ j=b)) :
      [i,j] <:+: p ++ m ++ q := by
    rcases directed_hit_rel hD hij with hh' | hh' | hh'
    · exact List.infix_append_of_infix_left (List.infix_append_of_infix_left hh')
    · exact List.infix_append_of_infix_right hh'
    · exact False.elim (hh hh')
  exact h.imp (fun hx => go hx (fun he => hne (Or.inl he)))
    (fun hx => go hx (fun ⟨ha,hb⟩ => hne (Or.inr ⟨hb,ha⟩)))

structure Piece (A R : V → V → Prop) (s : V → Prop) (a b : V) (l : List V) : Prop where
  first : l.head? = some a
  last : l.getLast? = some b
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ s x
  chain : l.IsChain A
  keeps : ∀ x y, s x → R x y → hit l x y

theorem Piece.rev {A R : V → V → Prop} (hsym : ∀ ⦃x y⦄, A x y → A y x) {s a b l}
    (h : Piece A R s a b l) : Piece A R s b a l.reverse where
  first := by simpa using h.last
  last := by simpa using h.first
  nodup := by simpa using h.nodup
  mem x := by simpa using h.mem x
  chain := List.isChain_reverse.mpr (h.chain.imp (fun _ _ h' => hsym h'))
  keeps x y hx hr := hit_rev (h.keeps x y hx hr)

theorem splicePieces {A R : V → V → Prop} {s t : V → Prop} {i j a b c d : V}
    {p q m : List V} (H : Piece A R s i j (p ++ q)) (K : Piece A R t c d m)
    (hp : p.getLast? = some a) (hq : q.head? = some b)
    (dis : ∀ x, s x → ¬ t x) (hac : A a c) (hdb : A d b)
    (hab : ¬ R a b) (hba : ¬ R b a) :
    Piece A R (fun x => s x ∨ t x) i j (p ++ m ++ q) := by
  have pn : p ≠ [] := by rintro rfl; simp at hp
  have qn : q ≠ [] := by rintro rfl; simp at hq
  have dd : ∀ x ∈ p ++ q, ∀ y ∈ m, x ≠ y := by
    rintro x hx y hy rfl
    exact dis x ((H.mem x).mp hx) ((K.mem x).mp hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := H.first
    cases p with
    | nil => contradiction
    | cons x xs => simpa using he
  · have he := H.last
    simp only [List.getLast?_append_of_ne_nil _ qn] at he ⊢
    exact he
  · have hnd := List.nodup_append.mp H.nodup
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd.1, K.nodup, ?_⟩,hnd.2.1,?_⟩
    · intro x hx
      exact dd x (List.mem_append_left _ hx)
    · intro x hx y hy
      rcases List.mem_append.mp hx with h | h
      · exact hnd.2.2 x h y hy
      · exact (dd y (List.mem_append_right _ hy) x h).symm
  · intro x
    have h := H.mem x
    have k := K.mem x
    simp only [List.mem_append] at h ⊢
    tauto
  · have h := List.isChain_append.mp H.chain
    apply (h.1.append K.chain ?_).append h.2.1
    · simpa [List.getLast?_append, K.last, hq] using hdb
    · simpa [hp, K.first] using hac
  · intro x y hx hxy
    rcases hx with hx | hx
    · apply retainHit hp hq (H.keeps _ _ hx hxy)
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hab hxy
      · exact hba hxy
    · exact hit_extend (K.keeps _ _ hx hxy) <| List.infix_append _ _ _

end HC3

namespace HC3

abbrev Block := Fin 8 × Bool
abbrev Grid (N : ℕ) := Block × Fin N

theorem combineLayers {N : ℕ} (np : 0 < N) (A R : Grid N → Grid N → Prop)
    (hsym : ∀ ⦃x y⦄, A x y → A y x)
    (inside : ∀ u v i, blockAdj u v → A (u,i) (v,i))
    (cross : ∀ u (i j : Fin N), i.val + 1 = j.val → A (u,i) (u,j))
    (horiz : ∀ u v i j, R (u,i) (v,j) → i=j ∧ u.2=v.2 ∧ smallAdj u.1 v.1)
    (localPath : ∀ (i : Fin N) (u : Fin 8), ∃ l : List Block,
      l.head? = some (u,false) ∧ l.getLast? = some (u,true) ∧ l.Nodup ∧
      (∀ x, x ∈ l) ∧ l.IsChain blockAdj ∧
      (∀ b x y, R ((x,b),i) ((y,b),i) → hit l (x,b) (y,b)) ∧
      ∃ v : Fin 8, hit l (v,false) (v,true)) :
    ∃ l : List (Grid N), 3 ≤ l.length ∧ l.Nodup ∧ (∀ x, x ∈ l) ∧
      (l ++ l.take 1).IsChain A ∧ (∀ x y, R x y → hit (l ++ l.take 1) x y) := by
  have localPiece (i : Fin N) (u : Fin 8) :
      ∃ l : List (Grid N), Piece A R (fun x => x.2=i) ((u,false),i) ((u,true),i) l ∧
      ∃ v : Fin 8, hit l ((v,false),i) ((v,true),i) := by
    obtain ⟨l,hf,ht,hn,hall,hc,hr,v,hv⟩ := localPath i u
    let f : Block → Grid N := (·,i)
    refine ⟨l.map f, ⟨?_,?_,?_,?_,?_,?_⟩,v,hit_map f hv⟩
    · simp [List.head?_map, hf,f]
    · simp [List.getLast?_map, ht,f]
    · exact hn.map (fun _ _ h => congrArg Prod.fst h)
    · rintro ⟨x,j⟩
      simp [f,hall,eq_comm]
    · exact List.isChain_map_of_isChain f (fun x y h => inside x y i h) hc
    · rintro ⟨⟨x,b⟩,j⟩ ⟨⟨y,c⟩,k⟩ hji h
      change j = i at hji
      subst j
      obtain ⟨he,he',_⟩ := horiz _ _ _ _ h
      change i = k at he
      change b = c at he'
      subst k
      subst c
      exact hit_map f (hr b x y h)
  have aux (n : ℕ) (hn : n < N) (u : Fin 8) :
      ∃ l, Piece A R (fun x => x.2.val ≤ n) ((u,false),⟨n,hn⟩) ((u,true),⟨n,hn⟩) l := by
    induction n generalizing u with
    | zero =>
      obtain ⟨l,h,_⟩ := localPiece ⟨0,hn⟩ u
      refine ⟨l,?_⟩
      convert h using 2
      simp [Fin.ext_iff]
    | succ n ih =>
      let i : Fin N := ⟨n, by omega⟩
      let j : Fin N := ⟨n+1,hn⟩
      obtain ⟨l,H,v,hv⟩ := localPiece j u
      obtain ⟨old,K⟩ := ih i.isLt v
      have step (b : Bool) (hh : [((v,b),j),((v,!b),j)] <:+: l) :
          ∃ L, Piece A R (fun x => x.2.val ≤ n+1) ((u,false),j) ((u,true),j) L := by
        obtain ⟨p,q,he⟩ := hh
        let p' := p ++ [((v,b),j)]
        let q' := ((v,!b),j) :: q
        have heq : p' ++ q' = l := by simpa [p',q'] using he
        obtain ⟨m,K'⟩ : ∃ m, Piece A R (fun x => x.2.val ≤ n)
            ((v,b),i) ((v,!b),i) m := by
          cases b
          · exact ⟨old,K⟩
          · exact ⟨old.reverse,K.rev hsym⟩
        have hbj (b' : Bool) : ¬ R ((v,b'),j) ((v,!b'),j) := by
          intro h
          have h' := (horiz _ _ _ _ h).2.1
          cases b' <;> contradiction
        have W := splicePieces (heq.symm ▸ H) K'
          (a := ((v,b),j)) (b := ((v,!b),j))
          (by simp [p']) (by simp [q'])
          (by intro x hx; change x.2=j at hx; rw [hx]; simp [j])
          (hsym (cross (v,b) i j rfl)) (cross (v,!b) i j rfl) (hbj b)
          (by simpa using hbj (!b))
        refine ⟨p' ++ m ++ q',?_⟩
        convert W using 2
        rename_i x
        simp only [Fin.ext_iff]
        change x.2.val ≤ n+1 ↔ x.2.val = n+1 ∨ _
        omega
      rcases hv with h | h
      · exact step false h
      · exact step true h
  let j : Fin N := ⟨N-1,by omega⟩
  obtain ⟨l,H⟩ := aux j.val j.isLt 0
  have hall (x : Grid N) : x ∈ l := (H.mem x).mpr (by have := x.2.isLt; dsimp [j]; omega)
  have size : 3 ≤ l.length := by
    let f : Fin 8 → Grid N := fun u => ((u,false),j)
    have hsub : (Finset.univ.image f) ⊆ l.toFinset := fun x _ => List.mem_toFinset.mpr (hall x)
    have hinj : Function.Injective f := fun a b h => congrArg (fun w : Grid N => w.1.1) h
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h' := List.toFinset_card_le l
    omega
  refine ⟨l,size,H.nodup,hall,?_,?_⟩
  · have ht : l.take 1 = [((0,false),j)] := by
      have hh := H.first
      cases l with
      | nil => contradiction
      | cons a t => simp_all
    rw [ht]
    apply H.chain.append (.singleton _)
    have h := inside (0,true) (0,false) j (Or.inl ⟨rfl,by decide⟩)
    simpa [H.last] using h
  · intro x y h
    apply hit_extend (H.keeps x y ((H.mem x).mp (hall x)) h)
    exact List.infix_append_left

end HC3

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
open HC3

theorem OMA.solution : OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1.H1 := by
  intro d hd M hM hS
  classical
  by_cases h2 : d = 2
  · subst d
    exact dimensionTwo M
  by_cases h3 : d = 3
  · subst d
    let R := fun (x y : Fin 8) => M.Adj (cubeThree x) (cubeThree y)
    obtain ⟨l,hl,hn,hall,hc,hkeep⟩ := finiteThree R
      (fun _ _ h => M.symm.symm _ _ h)
      (fun _ _ _ h k => cubeThree.injective (hM.eq_of_adj_left h k))
      (fun x y h => (cubeThree_adj x y).mp (M.adj_sub h))
    apply cycleOfListMapped M cubeThree l hl hn hall _ hkeep
    exact hc.imp fun x y h => (cubeThree_adj x y).mpr h
  obtain ⟨S,hs,hu⟩ := hS
  obtain ⟨E,hl,hc,hr⟩ := coordinates (by omega) M S hs hu
  let A := fun x y => (hypercube d).Adj (E x) (E y)
  let R := fun x y => M.Adj (E x) (E y)
  obtain ⟨l,hlen,hn,hall,hchain,hkeep⟩ := combineLayers (N := 2^(d-4)) (by positivity) A R
    (fun _ _ h => (hypercube d).symm.symm _ _ h) hl hc hr (by
      intro i u
      apply finiteBlock (fun b x y => R ((x,b),i) ((y,b),i)) _ _ _ u
      · exact fun _ _ _ h => M.symm.symm _ _ h
      · intro b x y z h k
        have eq := E.injective (hM.eq_of_adj_left h k)
        exact congrArg (fun p => p.1.1) eq
      · exact fun b x y h => (hr _ _ _ _ h).2.2)
  exact cycleOfListMapped M E l hlen hn hall hchain hkeep
