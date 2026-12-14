import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1

/- The pure two-edge overlap is separated as the direct H2 graph theorem.
The old uniform-two theorem is proved locally. H1 and H4 retain their exact
statements; H3 retains every original global premise and the original goal,
with the remaining clean-three-or-five alternatives displayed explicitly. -/


namespace UniformQ2Finite
open SimpleGraph Function
open Fin.NatCast

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
lemma matching_gap : ∀ p : Fin 12 → Bool,
    (∀ i : Fin 12, p i = true →
      (p (i+1)=true ∧ p (i+11)=false) ∨
      (p (i+11)=true ∧ p (i+1)=false)) →
    p 0=true → p 1=true →
    (∃ k : Fin 12, k≠0 ∧ k≠1 ∧ p k=true) →
    ∃ i : Fin 12, p i=true ∧ p (i+1)=false ∧
      (p (i+3)=true ∨ p (i+5)=true) := by decide +kernel

end UniformQ2Finite


namespace UniformQ2Inline
open SimpleGraph Function
open Fin.NatCast

/- Exact old uniform-q2 statement; auxiliary definitions stay local. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma uniform_two_preserved :
∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (_v : V),
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ x : V, ∃ c d : (cycleGraph 12).Copy G,
      x ∈ Set.range c ∧ x ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, x ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d) →
    cycleGraph 32 ⊑ G := by
  classical

  let Q2_CleanDodecagonChain_Region : Type := Fin 12 ⊕ (Fin 10 ⊕ Fin 10)

  let Q2_CleanDodecagonChain_inner (i : Fin 10) : Fin 12 := ⟨i.val + 2, by omega⟩
  have Q2_CleanDodecagonChain_inner_injective : Injective Q2_CleanDodecagonChain_inner := by decide
  have Q2_CleanDodecagonChain_inner_ne_attachment : ∀ i, Q2_CleanDodecagonChain_inner i ≠ 0 ∧ Q2_CleanDodecagonChain_inner i ≠ 1 := by decide

  let Q2_CleanDodecagonChain_vertex {V : Type} {G : SimpleGraph V}
      (c a b : (cycleGraph 12).Copy G) : Q2_CleanDodecagonChain_Region → V
    | .inl i => c i
    | .inr (.inl i) => a (Q2_CleanDodecagonChain_inner i)
    | .inr (.inr i) => b (Q2_CleanDodecagonChain_inner i)

  have Q2_CleanDodecagonChain_vertex_injective {V : Type} {G : SimpleGraph V}
      (c a b : (cycleGraph 12).Copy G)
      (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
      (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
      (hab : ∀ i j, a i ≠ b j) : Injective (Q2_CleanDodecagonChain_vertex c a b) := by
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
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment j).1 hj
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment j).2 hj
        | inr j =>
          exfalso
          rcases hbc _ _ h.symm with hj | hj
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment j).1 hj
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment j).2 hj
    | inr r =>
      cases r with
      | inl i =>
        cases s with
        | inl j =>
          exfalso
          rcases hac _ _ h with hi | hi
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment i).1 hi
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment i).2 hi
        | inr s =>
          cases s with
          | inl j =>
            exact congrArg (fun k => Sum.inr (Sum.inl k))
              (Q2_CleanDodecagonChain_inner_injective (a.injective h))
          | inr j => exact False.elim (hab _ _ h)
      | inr i =>
        cases s with
        | inl j =>
          exfalso
          rcases hbc _ _ h with hi | hi
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment i).1 hi
          · exact (Q2_CleanDodecagonChain_inner_ne_attachment i).2 hi
        | inr s =>
          cases s with
          | inl j => exact False.elim (hab _ _ h.symm)
          | inr j =>
            exact congrArg (fun k => Sum.inr (Sum.inr k))
              (Q2_CleanDodecagonChain_inner_injective (b.injective h))

  -- Central cycle vertices 0,1 are the first shared edge, and 2,3 the second.
  -- The outside faces are traversed in reverse along their other eleven edges.
  let Q2_CleanDodecagonChain_order : Fin 32 → Q2_CleanDodecagonChain_Region :=
    ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6),
      .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1),
      .inr (.inl 0), .inl 1, .inl 2, .inr (.inr 9), .inr (.inr 8), .inr (.inr 7),
      .inr (.inr 6), .inr (.inr 5), .inr (.inr 4), .inr (.inr 3), .inr (.inr 2),
      .inr (.inr 1), .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7,
      .inl 8, .inl 9, .inl 10, .inl 11]

  set_option maxRecDepth 100000 in
  have Q2_CleanDodecagonChain_order_injective : Injective Q2_CleanDodecagonChain_order := by decide

  /- Three dodecagons forming a clean chain give a C32. No girth, transitivity,
  or coloring hypothesis is needed once these exact intersection data are known. -/
  have Q2_CleanDodecagonChain_cycle32_of_clean_chain {V : Type} {G : SimpleGraph V}
      (c a b : (cycleGraph 12).Copy G)
      (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
      (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
      (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
      (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
      (hab : ∀ i j, a i ≠ b j) : cycleGraph 32 ⊑ G := by
    let f : Fin 32 → V := fun i => Q2_CleanDodecagonChain_vertex c a b (Q2_CleanDodecagonChain_order i)
    have hinj : Injective f := (Q2_CleanDodecagonChain_vertex_injective c a b hac hbc hab).comp Q2_CleanDodecagonChain_order_injective
    have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
      intro i
      fin_cases i
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (1 : Fin 12) 2)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 4)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 5)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 6)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 7)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 8)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 9)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 10)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 11)
      · simpa [f, Q2_CleanDodecagonChain_order, Q2_CleanDodecagonChain_vertex, Q2_CleanDodecagonChain_inner, ha0, ha1, hb0, hb1] using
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

  /- A detour avoiding an edge gives a cycle through that edge, without adding
  vertices or increasing the detour length. -/
  have Q2_ShortDetourCycle_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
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

  /- In a bipartite graph of girth at least twelve, a detour of at most twelve
  edges forces a dodecagon through the avoided edge. -/
  have Q2_ShortDetourCycle_cycle12_through_edge_of_short_detour {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
      (hlen : p.length ≤ 12) (havoid : s(x,y) ∉ p.edges) :
      ∃ q : G.Walk x x, q.IsCycle ∧ q.length = 12 ∧
        s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
    obtain ⟨q, hq, hlenq, he, hs⟩ := Q2_ShortDetourCycle_cycle_through_edge_of_detour hxy p havoid
    have hlo := hmin x q hq
    have hp := two_colorable_iff_forall_loop_even.mp hbip x q
    obtain ⟨n, hn⟩ := hp
    exact ⟨q, hq, by omega, he, hs⟩

  have Q2_DodecagonArcs_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

  let Q2_DodecagonArcs_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
        (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have Q2_DodecagonArcs_forward_length (s : Fin 12) (d : Nat) : (Q2_DodecagonArcs_forward s d).length = d := by
    induction d with
    | zero => simp [Q2_DodecagonArcs_forward]
    | succ d ih => simp [Q2_DodecagonArcs_forward, ih]

  have Q2_DodecagonArcs_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have Q2_DodecagonArcs_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have Q2_DodecagonArcs_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases Q2_DodecagonArcs_short_direction i j with hf | hr
    · exact ⟨(Q2_DodecagonArcs_forward i (j - i).val).copy rfl (Q2_DodecagonArcs_arc_ends i j), by simpa [Q2_DodecagonArcs_forward_length] using hf⟩
    · exact ⟨((Q2_DodecagonArcs_forward j (i - j).val).copy rfl (Q2_DodecagonArcs_arc_ends j i)).reverse, by simpa [Q2_DodecagonArcs_forward_length] using hr⟩

  /- Every two vertices on a dodecagon admit a walk of at most six edges
  which remains inside that dodecagon. -/
  have Q2_DodecagonArcs_exists_short_walk {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
      ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, hp⟩ := Q2_DodecagonArcs_exists_short_base_walk i j
    refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
    intro v hv
    simp only [Walk.support_map, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

  /- A closed dodecagon walk gives a graph copy with exactly the same support. -/
  have Q2_DodecagonSupport_exists_copy_of_cycle12 {V : Type} {G : SimpleGraph V} {x : V}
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

  /- If every dodecagon through a connector edge must contain z, two outer
   dodecagons avoiding z and the opposite connector endpoints cannot meet. -/
  have Q2_OuterDodecagons_disjoint_of_forced_vertex {V : Type} {G : SimpleGraph V}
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
    obtain ⟨pa, hpaLen, hpaS⟩ := Q2_DodecagonArcs_exists_short_walk a hx hwa
    obtain ⟨pb, hpbLen, hpbS⟩ := Q2_DodecagonArcs_exists_short_walk b hy hwb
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
      Q2_ShortDetourCycle_cycle12_through_edge_of_short_detour hbip hmin hxy p hpLen hpAvoid
    have hz := hqS z (hforced q hq hqLen hqEdge)
    simp only [List.mem_cons] at hz
    rcases hz with hz | hz
    · exact hzNotA (hz ▸ hx)
    · rcases hpS z hz with hz | hz
      · exact hzNotA hz
      · exact hzNotB hz

  have Q2_LocalDodecagonChain_not_mem_other_cycle {V : Type} {G : SimpleGraph V}
      (c a : (cycleGraph 12).Copy G) (p q j : Fin 12)
      (ha0 : a 0 = c p) (ha1 : a 1 = c q)
      (hac : ∀ i k, a i = c k → i = 0 ∨ i = 1) (hjp : j ≠ p) (hjq : j ≠ q) :
      c j ∉ Set.range a := by
    rintro ⟨i, hi⟩
    rcases hac i j hi with rfl | rfl
    · exact hjp (c.injective (ha0.symm.trans hi)).symm
    · exact hjq (c.injective (ha1.symm.trans hi)).symm

  /- Local dodecagon-chain criterion. Outer-face disjointness follows from
  uniqueness of the central connector's dodecagon support, expressed here by
  one forced central vertex. This statement assumes no global edge coloring. -/
  have Q2_LocalDodecagonChain_cycle32_of_local_unique_edge {V : Type} {G : SimpleGraph V}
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
    have hnA2 := Q2_LocalDodecagonChain_not_mem_other_cycle c a 0 1 2 ha0 ha1 hac (by decide) (by decide)
    have hnB1 := Q2_LocalDodecagonChain_not_mem_other_cycle c b 2 3 1 hb0 hb1 hbc (by decide) (by decide)
    have hnA4 := Q2_LocalDodecagonChain_not_mem_other_cycle c a 0 1 4 ha0 ha1 hac (by decide) (by decide)
    have hnB4 := Q2_LocalDodecagonChain_not_mem_other_cycle c b 2 3 4 hb0 hb1 hbc (by decide) (by decide)
    have hd := Q2_OuterDodecagons_disjoint_of_forced_vertex hbip hmin a b hx hy hxy
      hnA2 hnB1 hnA4 hnB4 hforced
    apply Q2_CleanDodecagonChain_cycle32_of_clean_chain c a b ha0 ha1 hb0 hb1 hac hbc
    intro i j heq
    apply Set.disjoint_left.mp hd (show a i ∈ Set.range a from ⟨i, rfl⟩)
    exact ⟨j, heq.symm⟩


  /- The connector-uniqueness premise follows from having only the two displayed
  cycle supports through its first endpoint. The outer cycles need not be
  assumed disjoint. -/
  have Q2_LocalDodecagonChain_cycle32_of_two_supports_at_connector {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c a b : (cycleGraph 12).Copy G)
      (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
      (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
      (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
      (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
      (hcover : ∀ d : (cycleGraph 12).Copy G, c 1 ∈ Set.range d →
        Set.range d = Set.range a ∨ Set.range d = Set.range c) : cycleGraph 32 ⊑ G := by
    apply Q2_LocalDodecagonChain_cycle32_of_local_unique_edge hbip hmin c a b ha0 ha1 hb0 hb1 hac hbc
    intro q hq hlen he
    obtain ⟨d, hd⟩ := Q2_DodecagonSupport_exists_copy_of_cycle12 q hq hlen
    have hx : c 1 ∈ Set.range d := by
      rw [hd]
      exact q.start_mem_support
    rcases hcover d hx with ha | hc
    · have hy : c 2 ∈ Set.range d := by
        rw [hd]
        exact q.snd_mem_support_of_mem_edges he
      have hn := Q2_LocalDodecagonChain_not_mem_other_cycle c a 0 1 2 ha0 ha1 hac (by decide) (by decide)
      exact False.elim (hn (ha ▸ hy))
    · have hz : c 4 ∈ Set.range d := by
        rw [hc]
        exact ⟨4, rfl⟩
      rwa [hd] at hz

  /- The two neighbors used by a displayed cycle at a vertex. -/
  let Q2_LocalPairPropagation_Port {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (v w : V) : Prop :=
    ∃ i j : Fin 12, c i = v ∧ c j = w ∧ (cycleGraph 12).Adj i j

  /- If two dodecagons agree on their used neighbors at every common vertex,
  then one common vertex forces their whole supports to agree. This is the
  propagation step excluding the uniform local (0,2,2) configuration. -/
  have Q2_LocalPairPropagation_ranges_eq_of_local_agreement {V : Type} {G : SimpleGraph V}
      (c d : (cycleGraph 12).Copy G)
      (hstart : ∃ v, v ∈ Set.range c ∧ v ∈ Set.range d)
      (hagree : ∀ v, v ∈ Set.range c → v ∈ Set.range d →
        ∀ w, Q2_LocalPairPropagation_Port c v w → Q2_LocalPairPropagation_Port d v w) : Set.range c = Set.range d := by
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

  /- A shortest dodecagon has no chord. -/
  have Q2_InducedDodecagon_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := Q2_DodecagonArcs_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        Q2_ShortDetourCycle_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  have Q2_InducedDodecagon_port_iff_adj_mem {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) {v w : V} (hv : v ∈ Set.range c) :
      Q2_LocalPairPropagation_Port c v w ↔ G.Adj v w ∧ w ∈ Set.range c := by
    constructor
    · rintro ⟨i, j, rfl, rfl, hij⟩
      exact ⟨c.toHom.map_rel' hij, ⟨j, rfl⟩⟩
    · rintro ⟨hvw, hw⟩
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, rfl⟩ := hw
      exact ⟨i, j, rfl, rfl, (Q2_InducedDodecagon_copy_adj_iff hmin c i j).mp hvw⟩

  have Q2_InducedDodecagon_port_iff_of_range_eq {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c d : (cycleGraph 12).Copy G) (heq : Set.range c = Set.range d)
      {v w : V} (hv : v ∈ Set.range c) : Q2_LocalPairPropagation_Port c v w ↔ Q2_LocalPairPropagation_Port d v w := by
    rw [Q2_InducedDodecagon_port_iff_adj_mem hmin c hv, Q2_InducedDodecagon_port_iff_adj_mem hmin d (heq ▸ hv), heq]

  /- Exactly two distinct vertex supports of dodecagons through each vertex. -/
  let Q2_UniformTwoSupports_TwoSupports {V : Type} (G : SimpleGraph V) : Prop :=
    ∀ v, ∃ c d : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d

  let Q2_UniformTwoSupports_LocalAgree {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
    ∀ c d : (cycleGraph 12).Copy G, v ∈ Set.range c → v ∈ Set.range d →
      ∀ w, Q2_LocalPairPropagation_Port c v w → Q2_LocalPairPropagation_Port d v w

  let Q2_UniformTwoSupports_transport {V : Type} {G : SimpleGraph V} (e : G ≃g G)
      (c : (cycleGraph 12).Copy G) : (cycleGraph 12).Copy G := e.toCopy.comp c

  have Q2_UniformTwoSupports_port_transport {V : Type} {G : SimpleGraph V} (e : G ≃g G)
      (c : (cycleGraph 12).Copy G) (v w : V) :
      Q2_LocalPairPropagation_Port (Q2_UniformTwoSupports_transport e c) (e v) (e w) ↔ Q2_LocalPairPropagation_Port c v w := by
    constructor
    · rintro ⟨i, j, hi, hj, hij⟩
      exact ⟨i, j, e.injective hi, e.injective hj, hij⟩
    · rintro ⟨i, j, hi, hj, hij⟩
      exact ⟨i, j, congrArg e hi, congrArg e hj, hij⟩

  have Q2_UniformTwoSupports_localAgree_transport {V : Type} {G : SimpleGraph V} (e : G ≃g G)
      {v : V} (hv : Q2_UniformTwoSupports_LocalAgree G v) : Q2_UniformTwoSupports_LocalAgree G (e v) := by
    intro c d hc hd w hport
    let c' := Q2_UniformTwoSupports_transport e.symm c
    let d' := Q2_UniformTwoSupports_transport e.symm d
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
    have hp' : Q2_LocalPairPropagation_Port c' v (e.symm w) := by
      have he := (Q2_UniformTwoSupports_port_transport e.symm c (e v) w).mpr hport
      simpa [c'] using he
    have hdport := hv c' d' hc' hd' (e.symm w) hp'
    apply (Q2_UniformTwoSupports_port_transport e.symm d (e v) w).mp
    simpa [d'] using hdport

  have Q2_UniformTwoSupports_cover_of_two_distinct {V : Type} {G : SimpleGraph V}
      (htwo : Q2_UniformTwoSupports_TwoSupports G) {v : V} (c d : (cycleGraph 12).Copy G)
      (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
      ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d := by
    obtain ⟨a, b, _, _, _, hcover⟩ := htwo v
    intro e he
    rcases hcover c hc with hca | hcb
    · rcases hcover d hd with hda | hdb
      · exact False.elim (hne (hca.trans hda.symm))
      · rcases hcover e he with hea | heb
        · exact Or.inl (hea.trans hca.symm)
        · exact Or.inr (heb.trans hdb.symm)
    · rcases hcover d hd with hda | hdb
      · rcases hcover e he with hea | heb
        · exact Or.inr (hea.trans hda.symm)
        · exact Or.inl (heb.trans hcb.symm)
      · exact False.elim (hne (hcb.trans hdb.symm))

  /- Vertex transitivity and exactly two dodecagon supports exclude the case
  where the two supports use the same pair of neighbors at a vertex. -/
  have Q2_UniformTwoSupports_not_same_pair {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G)
      (c d : (cycleGraph 12).Copy G) {v : V}
      (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
      ¬ (∀ w, Q2_LocalPairPropagation_Port c v w ↔ Q2_LocalPairPropagation_Port d v w) := by
    intro hsame
    have hcover := Q2_UniformTwoSupports_cover_of_two_distinct htwo c d hc hd hne
    have hrepr : ∀ e : (cycleGraph 12).Copy G, v ∈ Set.range e →
        ∀ w, Q2_LocalPairPropagation_Port e v w ↔ Q2_LocalPairPropagation_Port c v w := by
      intro e he w
      rcases hcover e he with hec | hed
      · exact Q2_InducedDodecagon_port_iff_of_range_eq hmin e c hec he
      · exact (Q2_InducedDodecagon_port_iff_of_range_eq hmin e d hed he).trans (hsame w).symm
    have hv : Q2_UniformTwoSupports_LocalAgree G v := by
      intro e f he hf w hp
      exact (hrepr f hf w).mpr ((hrepr e he w).mp hp)
    have hall : ∀ u, Q2_UniformTwoSupports_LocalAgree G u := by
      intro u
      obtain ⟨e, he⟩ := hvt v u
      exact he ▸ Q2_UniformTwoSupports_localAgree_transport e hv
    apply hne
    exact Q2_LocalPairPropagation_ranges_eq_of_local_agreement c d ⟨v, hc, hd⟩
      (fun u huc hud w hp => hall u c d huc hud w hp)

  have Q2_CanonicalMatching_adj_iff : ∀ i j : Fin 12,
      (cycleGraph 12).Adj i j ↔ j = i + 1 ∨ j = i + 11 := by decide
  have Q2_CanonicalMatching_step_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

  let Q2_CanonicalMatching_ports {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (c : (cycleGraph 12).Copy G) (i : Fin 12) : Finset V := {c (i + 1), c (i + 11)}

  have Q2_CanonicalMatching_port_mem {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (c : (cycleGraph 12).Copy G) (i : Fin 12) (w : V) :
      Q2_LocalPairPropagation_Port c (c i) w ↔ w ∈ Q2_CanonicalMatching_ports c i := by
    simp only [Q2_CanonicalMatching_ports, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, k, hj, hk, hAdj⟩
      have hji := c.injective hj
      subst j
      rcases (Q2_CanonicalMatching_adj_iff i k).mp hAdj with rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
    · rintro (rfl | rfl)
      · exact ⟨i, i + 1, rfl, rfl, (Q2_CanonicalMatching_adj_iff _ _).mpr (Or.inl rfl)⟩
      · exact ⟨i, i + 11, rfl, rfl, (Q2_CanonicalMatching_adj_iff _ _).mpr (Or.inr rfl)⟩

  have Q2_CanonicalMatching_ports_card {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (c : (cycleGraph 12).Copy G) (i : Fin 12) : (Q2_CanonicalMatching_ports c i).card = 2 := by
    have hn : c (i + 1) ≠ c (i + 11) := fun he => Q2_CanonicalMatching_step_ne i (c.injective he)
    simp [Q2_CanonicalMatching_ports, hn]

  have Q2_CanonicalMatching_port_adj {V : Type} {G : SimpleGraph V} {c : (cycleGraph 12).Copy G}
      {v w : V} (h : Q2_LocalPairPropagation_Port c v w) : G.Adj v w := by
    obtain ⟨i, j, rfl, rfl, hij⟩ := h
    exact c.toHom.map_rel' hij

  have Q2_CanonicalMatching_port_symm {V : Type} {G : SimpleGraph V} {c : (cycleGraph 12).Copy G}
      {v w : V} (h : Q2_LocalPairPropagation_Port c v w) : Q2_LocalPairPropagation_Port c w v := by
    obtain ⟨i, j, rfl, rfl, hij⟩ := h
    exact ⟨j, i, rfl, rfl, hij.symm⟩

  have Q2_CanonicalMatching_inter_card_one {V : Type} [DecidableEq V] (A B N : Finset V)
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

  /- A neighbor used by every dodecagon through v. In the uniform two-support
  case this is the unique common edge of those two local cycle pairs. -/
  let Q2_CanonicalMatching_CommonPort {V : Type} (G : SimpleGraph V) (v w : V) : Prop :=
    ∀ c : (cycleGraph 12).Copy G, v ∈ Set.range c → Q2_LocalPairPropagation_Port c v w

  have Q2_CanonicalMatching_common_iff_two {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htwo : Q2_UniformTwoSupports_TwoSupports G) {v w : V} (c d : (cycleGraph 12).Copy G)
      (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
      Q2_CanonicalMatching_CommonPort G v w ↔ Q2_LocalPairPropagation_Port c v w ∧ Q2_LocalPairPropagation_Port d v w := by
    constructor
    · intro h; exact ⟨h c hc, h d hd⟩
    · rintro ⟨hpc, hpd⟩ e he
      rcases Q2_UniformTwoSupports_cover_of_two_distinct htwo c d hc hd hne e he with hec | hed
      · exact (Q2_InducedDodecagon_port_iff_of_range_eq hmin e c hec he).mpr hpc
      · exact (Q2_InducedDodecagon_port_iff_of_range_eq hmin e d hed he).mpr hpd

  /- The common edges form a canonical matching: each vertex has one common
  neighbor. This is derived from q2, vertex transitivity, and cubic degree. -/
  have Q2_CanonicalMatching_existsUnique_common {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G) (v : V) :
      ∃! w, Q2_CanonicalMatching_CommonPort G v w := by
    classical
    obtain ⟨c, d, hc, hd, hne, _⟩ := htwo v
    obtain ⟨i, rfl⟩ := hc
    obtain ⟨j, hj⟩ := hd
    let A := Q2_CanonicalMatching_ports c i
    let B := Q2_CanonicalMatching_ports d j
    have hA : ∀ w, Q2_LocalPairPropagation_Port c (c i) w ↔ w ∈ A := Q2_CanonicalMatching_port_mem c i
    have hB : ∀ w, Q2_LocalPairPropagation_Port d (c i) w ↔ w ∈ B := by
      intro w; rw [← hj]; exact Q2_CanonicalMatching_port_mem d j w
    have hAN : A ⊆ G.neighborFinset (c i) := by
      intro w hw; exact (G.mem_neighborFinset (c i) w).mpr (Q2_CanonicalMatching_port_adj ((hA w).mpr hw))
    have hBN : B ⊆ G.neighborFinset (c i) := by
      intro w hw; exact (G.mem_neighborFinset (c i) w).mpr (Q2_CanonicalMatching_port_adj ((hB w).mpr hw))
    have hAB : A ≠ B := by
      intro heq
      apply Q2_UniformTwoSupports_not_same_pair hmin hvt htwo c d ⟨i, rfl⟩ ⟨j, hj⟩ hne
      intro w
      rw [hA w, hB w, heq]
    have hcard : (A ∩ B).card = 1 := Q2_CanonicalMatching_inter_card_one A B (G.neighborFinset (c i))
      (Q2_CanonicalMatching_ports_card c i) (Q2_CanonicalMatching_ports_card d j) (by simpa using hdeg (c i)) hAN hBN hAB
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hiff : ∀ z, Q2_CanonicalMatching_CommonPort G (c i) z ↔ z ∈ A ∩ B := by
      intro z
      rw [Q2_CanonicalMatching_common_iff_two hmin htwo c d ⟨i, rfl⟩ ⟨j, hj⟩ hne, hA, hB, Finset.mem_inter]
    refine ⟨w, (hiff w).mpr (by rw [hw]; simp), ?_⟩
    intro z hz
    have hz' := (hiff z).mp hz
    rwa [hw, Finset.mem_singleton] at hz'

  have Q2_CanonicalMatching_common_symm {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htwo : Q2_UniformTwoSupports_TwoSupports G) {v w : V} (hvw : Q2_CanonicalMatching_CommonPort G v w) : Q2_CanonicalMatching_CommonPort G w v := by
    obtain ⟨c, d, hc, hd, hne, _⟩ := htwo v
    have hpc := hvw c hc
    have hpd := hvw d hd
    obtain ⟨_, i, _, hi, _⟩ := hpc
    obtain ⟨_, j, _, hj, _⟩ := hpd
    apply (Q2_CanonicalMatching_common_iff_two hmin htwo c d ⟨i, hi⟩ ⟨j, hj⟩ hne).mpr
    exact ⟨Q2_CanonicalMatching_port_symm (hvw c hc), Q2_CanonicalMatching_port_symm (hvw d hd)⟩

  let Q2_CanonicalMatching_partner {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G) (v : V) : V :=
    (Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo v).exists.choose

  have Q2_CanonicalMatching_partner_spec {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G) (v : V) :
      Q2_CanonicalMatching_CommonPort G v (Q2_CanonicalMatching_partner hdeg hmin hvt htwo v) :=
    (Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo v).exists.choose_spec

  have Q2_CanonicalMatching_partner_involutive {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G) :
      Function.Involutive (Q2_CanonicalMatching_partner hdeg hmin hvt htwo) := by
    intro v
    exact (Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo _).unique
      (Q2_CanonicalMatching_partner_spec hdeg hmin hvt htwo _) (Q2_CanonicalMatching_common_symm hmin htwo (Q2_CanonicalMatching_partner_spec hdeg hmin hvt htwo v))

  have Q2_TwoCycleIntersection_adj_iff : ∀ i j : Fin 12,
      (cycleGraph 12).Adj i j ↔ j = i + 1 ∨ j = i + 11 := by decide
  have Q2_TwoCycleIntersection_next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

  have Q2_TwoCycleIntersection_port_neighbors {V : Type} {G : SimpleGraph V}
      (c : (cycleGraph 12).Copy G) (i : Fin 12) (w : V) :
      Q2_LocalPairPropagation_Port c (c i) w ↔ w = c (i + 1) ∨ w = c (i + 11) := by
    constructor
    · rintro ⟨j, k, hj, hk, hAdj⟩
      have hji := c.injective hj
      subst j
      rcases (Q2_TwoCycleIntersection_adj_iff i k).mp hAdj with rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
    · rintro (rfl | rfl)
      · exact ⟨i, i + 1, rfl, rfl, (Q2_TwoCycleIntersection_adj_iff _ _).mpr (Or.inl rfl)⟩
      · exact ⟨i, i + 11, rfl, rfl, (Q2_TwoCycleIntersection_adj_iff _ _).mpr (Or.inr rfl)⟩

  have Q2_TwoCycleIntersection_shared_neighbor_xor {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G)
      (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
      (i : Fin 12) (hi : c i ∈ Set.range a) :
      (c (i + 1) ∈ Set.range a ∧ c (i + 11) ∉ Set.range a) ∨
        (c (i + 11) ∈ Set.range a ∧ c (i + 1) ∉ Set.range a) := by
    obtain ⟨w, hw, huniq⟩ := Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo (c i)
    have hwc := hw c ⟨i, rfl⟩
    have hwa := hw a hi
    obtain ⟨_, j, _, hj, _⟩ := hwa
    have hwMem : w ∈ Set.range a := ⟨j, hj⟩
    have hnext : Q2_LocalPairPropagation_Port c (c i) (c (i + 1)) := (Q2_TwoCycleIntersection_port_neighbors _ _ _).mpr (Or.inl rfl)
    have hprev : Q2_LocalPairPropagation_Port c (c i) (c (i + 11)) := (Q2_TwoCycleIntersection_port_neighbors _ _ _).mpr (Or.inr rfl)
    rcases (Q2_TwoCycleIntersection_port_neighbors c i w).mp hwc with rfl | rfl
    · refine Or.inl ⟨hwMem, ?_⟩
      intro hp
      have hpa := (Q2_InducedDodecagon_port_iff_adj_mem hmin a hi).mpr ⟨Q2_CanonicalMatching_port_adj hprev, hp⟩
      have hcommon := (Q2_CanonicalMatching_common_iff_two hmin htwo c a ⟨i, rfl⟩ hi hne).mpr ⟨hprev, hpa⟩
      have heq := c.injective (huniq _ hcommon)
      exact Q2_TwoCycleIntersection_next_prev_ne i heq.symm
    · refine Or.inr ⟨hwMem, ?_⟩
      intro hp
      have hpa := (Q2_InducedDodecagon_port_iff_adj_mem hmin a hi).mpr ⟨Q2_CanonicalMatching_port_adj hnext, hp⟩
      have hcommon := (Q2_CanonicalMatching_common_iff_two hmin htwo c a ⟨i, rfl⟩ hi hne).mpr ⟨hnext, hpa⟩
      have heq := c.injective (huniq _ hcommon)
      exact Q2_TwoCycleIntersection_next_prev_ne i heq

  let Q2_TwoCycleIntersection_MatchingPattern (p : Fin 12 → Bool) : Prop :=
    ∀ i : Fin 12, p i = true → (p (i + 1) = true ∧ p (i + 11) = false) ∨
      (p (i + 11) = true ∧ p (i + 1) = false)

  set_option maxRecDepth 1000000 in
  set_option maxHeartbeats 0 in
  set_option synthInstance.maxSize 2048 in
  have Q2_TwoCycleIntersection_matching_pattern_gap : ∀ p : Fin 12 → Bool,
      Q2_TwoCycleIntersection_MatchingPattern p → p 0 = true → p 1 = true →
      (∃ k : Fin 12, k ≠ 0 ∧ k ≠ 1 ∧ p k = true) →
      ∃ i : Fin 12, p i = true ∧ p (i + 1) = false ∧ (p (i + 3) = true ∨ p (i + 5) = true) := by exact UniformQ2Finite.matching_gap

  have Q2_TwoCycleIntersection_step0 : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
  have Q2_TwoCycleIntersection_step1 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 1) (i + 2) := by decide
  have Q2_TwoCycleIntersection_step2 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 2) (i + 3) := by decide
  have Q2_TwoCycleIntersection_step3 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 3) (i + 4) := by decide
  have Q2_TwoCycleIntersection_step4 : ∀ i : Fin 12, (cycleGraph 12).Adj (i + 4) (i + 5) := by decide

  let Q2_TwoCycleIntersection_walk3 {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
      G.Walk (c i) (c (i + 3)) :=
    .cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step0 i)) (.cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step1 i))
      (.cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step2 i)) .nil))

  let Q2_TwoCycleIntersection_walk5 {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
      G.Walk (c i) (c (i + 5)) :=
    .cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step0 i)) (.cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step1 i))
      (.cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step2 i)) (.cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step3 i))
        (.cons (c.toHom.map_rel' (Q2_TwoCycleIntersection_step4 i)) .nil))))

  have Q2_TwoCycleIntersection_walk3_path {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
      (Q2_TwoCycleIntersection_walk3 c i).IsPath := by
    have hn : ∀ i : Fin 12, ([i, i+1, i+2, i+3] : List (Fin 12)).Nodup := by decide
    simpa [Walk.isPath_def, Q2_TwoCycleIntersection_walk3] using (hn i).map c.injective

  have Q2_TwoCycleIntersection_walk5_path {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G) (i : Fin 12) :
      (Q2_TwoCycleIntersection_walk5 c i).IsPath := by
    have hn : ∀ i : Fin 12, ([i, i+1, i+2, i+3, i+4, i+5] : List (Fin 12)).Nodup := by decide
    simpa [Walk.isPath_def, Q2_TwoCycleIntersection_walk5] using (hn i).map c.injective

  /- In the uniform-q2 cubic case, two dodecagons sharing a displayed edge
  have no other common vertex. The finite matching-pattern check replaces
  an unformalized general symmetric-difference argument. -/
  have Q2_TwoCycleIntersection_shared_edge_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G)
      (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
      (ha0 : a 0 = c 0) (ha1 : a 1 = c 1) :
      ∀ j, c j ∈ Set.range a → j = 0 ∨ j = 1 := by
    classical
    let p : Fin 12 → Bool := fun i => decide (c i ∈ Set.range a)
    have hpat : Q2_TwoCycleIntersection_MatchingPattern p := by
      intro i hi
      have hm : c i ∈ Set.range a := of_decide_eq_true hi
      simpa only [p, decide_eq_true_eq, decide_eq_false_iff_not] using
        Q2_TwoCycleIntersection_shared_neighbor_xor hdeg hmin hvt htwo c a hne i hm
    have hp0 : p 0 = true := by simp only [p, decide_eq_true_eq]; exact ⟨0, ha0⟩
    have hp1 : p 1 = true := by simp only [p, decide_eq_true_eq]; exact ⟨1, ha1⟩
    intro j hj
    by_contra hn
    have hj0 : j ≠ 0 := fun he => hn (Or.inl he)
    have hj1 : j ≠ 1 := fun he => hn (Or.inr he)
    obtain ⟨i, hi, hnxt, hend⟩ := Q2_TwoCycleIntersection_matching_pattern_gap p hpat hp0 hp1
      ⟨j, hj0, hj1, by simpa [p] using hj⟩
    have hiA : c i ∈ Set.range a := of_decide_eq_true hi
    have hnA : c (i+1) ∉ Set.range a := of_decide_eq_false hnxt
    rcases hend with he3 | he5
    · have heA : c (i+3) ∈ Set.range a := of_decide_eq_true he3
      obtain ⟨q, hqLen, hqS⟩ := Q2_DodecagonArcs_exists_short_walk a hiA heA
      have hneWalk : Q2_TwoCycleIntersection_walk3 c i ≠ q.bypass := by
        intro he
        have hv : (Q2_TwoCycleIntersection_walk3 c i).getVert 1 ∈ Set.range a := by
          rw [he]
          exact hqS _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
        exact hnA hv
      obtain ⟨v, _, _, r, hr, hrLen⟩ := (Q2_TwoCycleIntersection_walk3_path c i).exists_isCycle_length_le_add_of_ne q.bypass_isPath hneWalk
      have hlo := hmin v r hr
      have hqB := q.length_bypass_le_length
      have hcLen : (Q2_TwoCycleIntersection_walk3 c i).length = 3 := rfl
      omega
    · have heA : c (i+5) ∈ Set.range a := of_decide_eq_true he5
      obtain ⟨q, hqLen, hqS⟩ := Q2_DodecagonArcs_exists_short_walk a hiA heA
      have hneWalk : Q2_TwoCycleIntersection_walk5 c i ≠ q.bypass := by
        intro he
        have hv : (Q2_TwoCycleIntersection_walk5 c i).getVert 1 ∈ Set.range a := by
          rw [he]
          exact hqS _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
        exact hnA hv
      obtain ⟨v, _, _, r, hr, hrLen⟩ := (Q2_TwoCycleIntersection_walk5_path c i).exists_isCycle_length_le_add_of_ne q.bypass_isPath hneWalk
      have hlo := hmin v r hr
      have hqB := q.length_bypass_le_length
      have hcLen : (Q2_TwoCycleIntersection_walk5 c i).length = 5 := rfl
      omega


  have Q2_TwoCycleIntersection_outer_indices_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G)
      (c a : (cycleGraph 12).Copy G) (hne : Set.range c ≠ Set.range a)
      (ha0 : a 0 = c 0) (ha1 : a 1 = c 1) :
      ∀ i j, a i = c j → i = 0 ∨ i = 1 := by
    intro i j he
    rcases Q2_TwoCycleIntersection_shared_edge_only hdeg hmin hvt htwo c a hne ha0 ha1 j ⟨i, he⟩ with rfl | rfl
    · exact Or.inl (a.injective (he.trans ha0.symm))
    · exact Or.inr (a.injective (he.trans ha1.symm))

  let Q2_DodecagonAlignment_reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
    if flip then i - j else i + j

  have Q2_DodecagonAlignment_reindex_inj : ∀ i flip, Function.Injective (Q2_DodecagonAlignment_reindex i flip) := by decide
  have Q2_DodecagonAlignment_reindex_surj : ∀ i flip, Function.Surjective (Q2_DodecagonAlignment_reindex i flip) := by decide
  have Q2_DodecagonAlignment_reindex_adj : ∀ i flip j k,
      (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (Q2_DodecagonAlignment_reindex i flip j) (Q2_DodecagonAlignment_reindex i flip k) := by decide

  let Q2_DodecagonAlignment_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := fun j => c (Q2_DodecagonAlignment_reindex i flip j)
      map_rel' := fun {_ _} h => c.toHom.map_rel' (Q2_DodecagonAlignment_reindex_adj i flip _ _ h)
    }
    injective' := c.injective.comp (Q2_DodecagonAlignment_reindex_inj i flip)
  }

  have Q2_DodecagonAlignment_range_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : Set.range (Q2_DodecagonAlignment_reparam c i flip) = Set.range c := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨Q2_DodecagonAlignment_reindex i flip j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := Q2_DodecagonAlignment_reindex_surj i flip j
      exact ⟨k, congrArg c hk⟩

  /- Align either orientation of a used edge at positions zero and one. -/
  have Q2_DodecagonAlignment_align_edge {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      {x y : V} (hport : Q2_LocalPairPropagation_Port c x y) :
      ∃ d : (cycleGraph 12).Copy G, d 0 = x ∧ d 1 = y ∧ Set.range d = Set.range c := by
    obtain ⟨i, j, hi, hj, hij⟩ := hport
    have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i + 1 ∨ j = i + 11 := by decide
    rcases ha i j hij with rfl | rfl
    · refine ⟨Q2_DodecagonAlignment_reparam c i false, ?_, ?_, Q2_DodecagonAlignment_range_reparam _ _ _⟩
      · simpa [Q2_DodecagonAlignment_reparam, Q2_DodecagonAlignment_reindex] using hi
      · simpa [Q2_DodecagonAlignment_reparam, Q2_DodecagonAlignment_reindex] using hj
    · refine ⟨Q2_DodecagonAlignment_reparam c i true, ?_, ?_, Q2_DodecagonAlignment_range_reparam _ _ _⟩
      · simpa [Q2_DodecagonAlignment_reparam, Q2_DodecagonAlignment_reindex] using hi
      · have he : ∀ i : Fin 12, i - 1 = i + 11 := by decide
        simpa [Q2_DodecagonAlignment_reparam, Q2_DodecagonAlignment_reindex, he] using hj

  have Q2_UniformQ2Cycle32_exists_other_support {V : Type} {G : SimpleGraph V} (htwo : Q2_UniformTwoSupports_TwoSupports G)
      (c : (cycleGraph 12).Copy G) (i : Fin 12) :
      ∃ a : (cycleGraph 12).Copy G, c i ∈ Set.range a ∧ Set.range a ≠ Set.range c := by
    obtain ⟨a, b, ha, hb, hne, _⟩ := htwo (c i)
    by_cases heq : Set.range a = Set.range c
    · exact ⟨b, hb, fun he => hne (heq.trans he.symm)⟩
    · exact ⟨a, ha, heq⟩

  have Q2_UniformQ2Cycle32_next_common_edge {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (htwo : Q2_UniformTwoSupports_TwoSupports G)
      (c : (cycleGraph 12).Copy G) (h01 : Q2_CanonicalMatching_CommonPort G (c 0) (c 1)) :
      Q2_CanonicalMatching_CommonPort G (c 2) (c 3) := by
    obtain ⟨w, hw, _⟩ := Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo (c 2)
    have hpc := hw c ⟨2, rfl⟩
    obtain ⟨r, s, hr, hs, hrs⟩ := hpc
    have hr2 : r = 2 := c.injective hr
    subst r
    have hop : ∀ s : Fin 12, (cycleGraph 12).Adj 2 s → s = 1 ∨ s = 3 := by decide
    rcases hop s hrs with rfl | rfl
    · have hw1 : w = c 1 := hs.symm
      subst w
      have h10 := Q2_CanonicalMatching_common_symm hmin htwo h01
      have h12 := Q2_CanonicalMatching_common_symm hmin htwo hw
      have he : c 0 = c 2 := (Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo (c 1)).unique h10 h12
      have hf := c.injective he
      exact False.elim ((by decide : (0 : Fin 12) ≠ 2) hf)
    · simpa only [hs] using hw

  /- A nonempty finite cubic vertex-transitive bipartite graph of girth at
  least twelve, with exactly two dodecagon supports through every vertex,
  contains a C32. No edge-coloring or no-C16 assumption is required. -/
  have Q2_UniformQ2Cycle32_cycle32_of_uniform_two_supports {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hvt : ∀ x y, ∃ e : G ≃g G, e x = y) (hbip : G.IsBipartite)
      (htwo : Q2_UniformTwoSupports_TwoSupports G) (v : V) : cycleGraph 32 ⊑ G := by
    obtain ⟨c0, a0, hc0, ha0, hne0, _⟩ := htwo v
    obtain ⟨w, hcommon, _⟩ := Q2_CanonicalMatching_existsUnique_common hdeg hmin hvt htwo v
    obtain ⟨c, hc0v, hc1w, hcRange⟩ := Q2_DodecagonAlignment_align_edge c0 (hcommon c0 hc0)
    obtain ⟨a, ha0v, ha1w, haRange⟩ := Q2_DodecagonAlignment_align_edge a0 (hcommon a0 ha0)
    have ha0c : a 0 = c 0 := ha0v.trans hc0v.symm
    have ha1c : a 1 = c 1 := ha1w.trans hc1w.symm
    have hCa : Set.range c ≠ Set.range a := by
      intro he
      exact hne0 (hcRange.symm.trans (he.trans haRange))
    have h01 : Q2_CanonicalMatching_CommonPort G (c 0) (c 1) := by
      rw [hc0v, hc1w]
      exact hcommon
    have h23 := Q2_UniformQ2Cycle32_next_common_edge hdeg hmin hvt htwo c h01
    obtain ⟨b0, hbMem, hbNe⟩ := Q2_UniformQ2Cycle32_exists_other_support htwo c 2
    obtain ⟨b, hb0c, hb1c, hbRange⟩ := Q2_DodecagonAlignment_align_edge b0 (h23 b0 hbMem)
    have hCb : Set.range c ≠ Set.range b := by
      intro he
      exact hbNe (hbRange.symm.trans he.symm)
    have hac := Q2_TwoCycleIntersection_outer_indices_only hdeg hmin hvt htwo c a hCa ha0c ha1c
    let cr := Q2_DodecagonAlignment_reparam c 2 false
    have hcrRange : Set.range cr = Set.range c := Q2_DodecagonAlignment_range_reparam c 2 false
    have hcr0 : cr 0 = c 2 := by simp [cr, Q2_DodecagonAlignment_reparam, Q2_DodecagonAlignment_reindex]
    have hcr1 : cr 1 = c 3 := by rfl
    have hcrb : Set.range cr ≠ Set.range b := fun he => hCb (hcrRange.symm.trans he)
    have hbc' := Q2_TwoCycleIntersection_outer_indices_only hdeg hmin hvt htwo cr b hcrb
      (hb0c.trans hcr0.symm) (hb1c.trans hcr1.symm)
    have hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1 := by
      intro i j he
      have hj : c j ∈ Set.range cr := by rw [hcrRange]; exact ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hj
      exact hbc' i k (he.trans hk.symm)
    apply Q2_LocalDodecagonChain_cycle32_of_two_supports_at_connector hbip hmin c a b
      ha0c ha1c hb0c hb1c hac hbc
    exact Q2_UniformTwoSupports_cover_of_two_distinct htwo a c ⟨1, ha1c⟩ ⟨1, rfl⟩ hCa.symm

  have Q2_UniformQ2Girth_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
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

  /- Uniform q2 closure for the actual bipartite girth-twelve graph hypotheses.
  The absence of C16, finiteness bounds and global edge colors are unnecessary. -/
  have Q2_UniformQ2Girth_cycle32_of_cubic_vt_q2 {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (hvt : ∀ x y, ∃ e : G ≃g G, e x = y)
      (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (htwo : Q2_UniformTwoSupports_TwoSupports G) (v : V) : cycleGraph 32 ⊑ G :=
    Q2_UniformQ2Cycle32_cycle32_of_uniform_two_supports G hdeg
      (Q2_UniformQ2Girth_cycle_length_ge_twelve hbip h4 h6 h8 h10) hvt hbip htwo v
  intro V G _ _ v hdeg hvt hbip h4 h6 h8 h10 htwo
  exact Q2_UniformQ2Girth_cycle32_of_cubic_vt_q2 G hdeg hvt hbip h4 h6 h8 h10 htwo v

end UniformQ2Inline



namespace ThetaThreeInline
open SimpleGraph Function
open Fin.NatCast

/- The C12 theta extraction with every auxiliary definition local to the proof. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
theorem theta_extract_three {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
        (∀ i : Fin 12, i.val ≤ l → A i = B i) := by

  /- Intersections of shortest dodecagons in graphs of maximum degree three.
  Only the finite cyclic-membership combinatorics are specialized to length 12.
  No two-path uniqueness or transitivity hypothesis is used. -/


  /- Distinct paths cannot have total length smaller than the girth. -/
  have CI_paths_eq_of_add_lt_girth {V : Type} {G : SimpleGraph V} {g : ℕ}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → g ≤ r.length)
      {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
      (hsmall : p.length + q.length < g) : p = q := by
    by_contra hne
    obtain ⟨v, _, _, r, hr, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
    have := hmin v r hr
    omega

  have CI_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
  have CI_prev_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
  have CI_next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

  let CI_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have CI_forward_length (s : Fin 12) (d : ℕ) : (CI_forward s d).length = d := by
    induction d with
    | zero => simp [CI_forward]
    | succ d ih => simp [CI_forward, ih]

  have CI_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have CI_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have CI_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases CI_short_direction i j with hf | hr
    · exact ⟨(CI_forward i (j - i).val).copy rfl (CI_arc_ends i j), by simpa [CI_forward_length] using hf⟩
    · exact ⟨((CI_forward j (i - j).val).copy rfl (CI_arc_ends j i)).reverse, by simpa [CI_forward_length] using hr⟩

  have CI_exists_short_walk {V : Type} {G : SimpleGraph V}
      (C : (cycleGraph 12).Copy G) {x y : V} (hx : x ∈ Set.range C) (hy : y ∈ Set.range C) :
      ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range C := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, hp⟩ := CI_exists_short_base_walk i j
    refine ⟨p.map C.toHom, by simpa [CI_forward_length] using hp, ?_⟩
    intro v hv
    simp only [Walk.support_map, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

  /- Cubic degree prevents an isolated common vertex of two displayed cycles. -/
  have CI_common_vertex_has_common_neighbor {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3) (C D : (cycleGraph 12).Copy G)
      (i : Fin 12) (hi : C i ∈ Set.range D) :
      C (i+1) ∈ Set.range D ∨ C (i+11) ∈ Set.range D := by
    classical
    by_contra hn
    push Not at hn
    obtain ⟨j, hj⟩ := hi
    have hc : C (i+1) ≠ C (i+11) := fun h => CI_next_prev_ne i (C.injective h)
    have hd : D (j+1) ≠ D (j+11) := fun h => CI_next_prev_ne j (D.injective h)
    have hcn : ∀ k, C (i+1) ≠ D k := by intro k h; exact hn.1 ⟨k, h.symm⟩
    have hcp : ∀ k, C (i+11) ≠ D k := by intro k h; exact hn.2 ⟨k, h.symm⟩
    let N : Finset V := {C (i+1), C (i+11), D (j+1), D (j+11)}
    have hN : N.card = 4 := by simp [N, hc, hd, hcn, hcp]
    have hsub : N ⊆ G.neighborFinset (C i) := by
      intro x hx
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (CI_step_adj i))
      · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (CI_prev_adj i))
      · rw [← hj]
        exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (CI_step_adj j))
      · rw [← hj]
        exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (CI_prev_adj j))
    have hc := Finset.card_le_card hsub
    have hb := hdeg (C i)
    change (G.neighborFinset (C i)).card ≤ 3 at hb
    omega

  /- The support intersection is exactly one consecutive interval with 1--6 edges. -/
  let CI_IntervalPattern (p : Fin 12 → Bool) : Prop :=
    ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
      p i = true ↔ (i-s).val ≤ l.val


  have CI_exists_boundary (p : Fin 12 → Bool)
      (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false) :
      ∃ s, p s = true ∧ p (s+11) = false := by
    by_contra hn
    push Not at hn
    have hclosed : ∀ i, p i = true → p (i+11) = true := by
      intro i hi
      exact Bool.eq_true_of_not_eq_false (hn i hi)
    obtain ⟨i, hi⟩ := hsome
    have hstep : ∀ i j : Fin 12, (i-j)+11 = i-(j+1) := by decide
    have hiter : ∀ n : ℕ, p (i-(n : Fin 12)) = true := by
      intro n
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have h := hclosed (i-(n : Fin 12)) ih
        rw [hstep] at h
        simpa only [Nat.cast_add, Nat.cast_one] using h
    have hend : ∀ i j : Fin 12, i-(((i-j).val : Fin 12)) = j := by decide
    obtain ⟨j, hj⟩ := hmissing
    have h := hiter (i-j).val
    rw [hend] at h
    simp_all

  have CI_normalized_interval (p : Fin 12 → Bool)
      (h0 : p 0 = true) (h11 : p 11 = false)
      (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
      (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
        p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
      ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12, p i = true ↔ i.val ≤ l.val := by
    have h10 : p 10 = false := by
      by_contra hn
      exact hgap 10 2 (by decide) (Bool.eq_true_of_not_eq_false hn) h11 h0
    have h9 : p 9 = false := by
      by_contra hn
      exact hgap 9 3 (by decide) (Bool.eq_true_of_not_eq_false hn) h10 h0
    have h8 : p 8 = false := by
      by_contra hn
      exact hgap 8 4 (by decide) (Bool.eq_true_of_not_eq_false hn) h9 h0
    have h7 : p 7 = false := by
      by_contra hn
      exact hgap 7 5 (by decide) (Bool.eq_true_of_not_eq_false hn) h8 h0
    have h1 : p 1 = true := by
      rcases hlocal 0 h0 with h | h
      · exact h
      · simp_all
    by_cases h2 : p 2 = true
    ·
      by_cases h3 : p 3 = true
      ·
        by_cases h4 : p 4 = true
        ·
          by_cases h5 : p 5 = true
          ·
            by_cases h6 : p 6 = true
            · refine ⟨6, by decide, ?_⟩
              intro i
              fin_cases i
              · change p 0 = true ↔ (0 : ℕ) ≤ 6
                rw [h0]
                decide
              · change p 1 = true ↔ (1 : ℕ) ≤ 6
                rw [h1]
                decide
              · change p 2 = true ↔ (2 : ℕ) ≤ 6
                rw [h2]
                decide
              · change p 3 = true ↔ (3 : ℕ) ≤ 6
                rw [h3]
                decide
              · change p 4 = true ↔ (4 : ℕ) ≤ 6
                rw [h4]
                decide
              · change p 5 = true ↔ (5 : ℕ) ≤ 6
                rw [h5]
                decide
              · change p 6 = true ↔ (6 : ℕ) ≤ 6
                rw [h6]
                decide
              · change p 7 = true ↔ (7 : ℕ) ≤ 6
                rw [h7]
                decide
              · change p 8 = true ↔ (8 : ℕ) ≤ 6
                rw [h8]
                decide
              · change p 9 = true ↔ (9 : ℕ) ≤ 6
                rw [h9]
                decide
              · change p 10 = true ↔ (10 : ℕ) ≤ 6
                rw [h10]
                decide
              · change p 11 = true ↔ (11 : ℕ) ≤ 6
                rw [h11]
                decide
            · have h6f : p 6 = false := Bool.eq_false_of_not_eq_true h6
              refine ⟨5, by decide, ?_⟩
              intro i
              fin_cases i
              · change p 0 = true ↔ (0 : ℕ) ≤ 5
                rw [h0]
                decide
              · change p 1 = true ↔ (1 : ℕ) ≤ 5
                rw [h1]
                decide
              · change p 2 = true ↔ (2 : ℕ) ≤ 5
                rw [h2]
                decide
              · change p 3 = true ↔ (3 : ℕ) ≤ 5
                rw [h3]
                decide
              · change p 4 = true ↔ (4 : ℕ) ≤ 5
                rw [h4]
                decide
              · change p 5 = true ↔ (5 : ℕ) ≤ 5
                rw [h5]
                decide
              · change p 6 = true ↔ (6 : ℕ) ≤ 5
                rw [h6f]
                decide
              · change p 7 = true ↔ (7 : ℕ) ≤ 5
                rw [h7]
                decide
              · change p 8 = true ↔ (8 : ℕ) ≤ 5
                rw [h8]
                decide
              · change p 9 = true ↔ (9 : ℕ) ≤ 5
                rw [h9]
                decide
              · change p 10 = true ↔ (10 : ℕ) ≤ 5
                rw [h10]
                decide
              · change p 11 = true ↔ (11 : ℕ) ≤ 5
                rw [h11]
                decide
          · have h5f : p 5 = false := Bool.eq_false_of_not_eq_true h5
            have h6f : p 6 = false := by
              by_contra hn
              exact hgap 4 2 (by decide) h4 h5f (Bool.eq_true_of_not_eq_false hn)
            refine ⟨4, by decide, ?_⟩
            intro i
            fin_cases i
            · change p 0 = true ↔ (0 : ℕ) ≤ 4
              rw [h0]
              decide
            · change p 1 = true ↔ (1 : ℕ) ≤ 4
              rw [h1]
              decide
            · change p 2 = true ↔ (2 : ℕ) ≤ 4
              rw [h2]
              decide
            · change p 3 = true ↔ (3 : ℕ) ≤ 4
              rw [h3]
              decide
            · change p 4 = true ↔ (4 : ℕ) ≤ 4
              rw [h4]
              decide
            · change p 5 = true ↔ (5 : ℕ) ≤ 4
              rw [h5f]
              decide
            · change p 6 = true ↔ (6 : ℕ) ≤ 4
              rw [h6f]
              decide
            · change p 7 = true ↔ (7 : ℕ) ≤ 4
              rw [h7]
              decide
            · change p 8 = true ↔ (8 : ℕ) ≤ 4
              rw [h8]
              decide
            · change p 9 = true ↔ (9 : ℕ) ≤ 4
              rw [h9]
              decide
            · change p 10 = true ↔ (10 : ℕ) ≤ 4
              rw [h10]
              decide
            · change p 11 = true ↔ (11 : ℕ) ≤ 4
              rw [h11]
              decide
        · have h4f : p 4 = false := Bool.eq_false_of_not_eq_true h4
          have h5f : p 5 = false := by
            by_contra hn
            exact hgap 3 2 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
          have h6f : p 6 = false := by
            by_contra hn
            exact hgap 3 3 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
          refine ⟨3, by decide, ?_⟩
          intro i
          fin_cases i
          · change p 0 = true ↔ (0 : ℕ) ≤ 3
            rw [h0]
            decide
          · change p 1 = true ↔ (1 : ℕ) ≤ 3
            rw [h1]
            decide
          · change p 2 = true ↔ (2 : ℕ) ≤ 3
            rw [h2]
            decide
          · change p 3 = true ↔ (3 : ℕ) ≤ 3
            rw [h3]
            decide
          · change p 4 = true ↔ (4 : ℕ) ≤ 3
            rw [h4f]
            decide
          · change p 5 = true ↔ (5 : ℕ) ≤ 3
            rw [h5f]
            decide
          · change p 6 = true ↔ (6 : ℕ) ≤ 3
            rw [h6f]
            decide
          · change p 7 = true ↔ (7 : ℕ) ≤ 3
            rw [h7]
            decide
          · change p 8 = true ↔ (8 : ℕ) ≤ 3
            rw [h8]
            decide
          · change p 9 = true ↔ (9 : ℕ) ≤ 3
            rw [h9]
            decide
          · change p 10 = true ↔ (10 : ℕ) ≤ 3
            rw [h10]
            decide
          · change p 11 = true ↔ (11 : ℕ) ≤ 3
            rw [h11]
            decide
      · have h3f : p 3 = false := Bool.eq_false_of_not_eq_true h3
        have h4f : p 4 = false := by
          by_contra hn
          exact hgap 2 2 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
        have h5f : p 5 = false := by
          by_contra hn
          exact hgap 2 3 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
        have h6f : p 6 = false := by
          by_contra hn
          exact hgap 2 4 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
        refine ⟨2, by decide, ?_⟩
        intro i
        fin_cases i
        · change p 0 = true ↔ (0 : ℕ) ≤ 2
          rw [h0]
          decide
        · change p 1 = true ↔ (1 : ℕ) ≤ 2
          rw [h1]
          decide
        · change p 2 = true ↔ (2 : ℕ) ≤ 2
          rw [h2]
          decide
        · change p 3 = true ↔ (3 : ℕ) ≤ 2
          rw [h3f]
          decide
        · change p 4 = true ↔ (4 : ℕ) ≤ 2
          rw [h4f]
          decide
        · change p 5 = true ↔ (5 : ℕ) ≤ 2
          rw [h5f]
          decide
        · change p 6 = true ↔ (6 : ℕ) ≤ 2
          rw [h6f]
          decide
        · change p 7 = true ↔ (7 : ℕ) ≤ 2
          rw [h7]
          decide
        · change p 8 = true ↔ (8 : ℕ) ≤ 2
          rw [h8]
          decide
        · change p 9 = true ↔ (9 : ℕ) ≤ 2
          rw [h9]
          decide
        · change p 10 = true ↔ (10 : ℕ) ≤ 2
          rw [h10]
          decide
        · change p 11 = true ↔ (11 : ℕ) ≤ 2
          rw [h11]
          decide
    · have h2f : p 2 = false := Bool.eq_false_of_not_eq_true h2
      have h3f : p 3 = false := by
        by_contra hn
        exact hgap 1 2 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      have h4f : p 4 = false := by
        by_contra hn
        exact hgap 1 3 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      have h5f : p 5 = false := by
        by_contra hn
        exact hgap 1 4 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      have h6f : p 6 = false := by
        by_contra hn
        exact hgap 1 5 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      refine ⟨1, by decide, ?_⟩
      intro i
      fin_cases i
      · change p 0 = true ↔ (0 : ℕ) ≤ 1
        rw [h0]
        decide
      · change p 1 = true ↔ (1 : ℕ) ≤ 1
        rw [h1]
        decide
      · change p 2 = true ↔ (2 : ℕ) ≤ 1
        rw [h2f]
        decide
      · change p 3 = true ↔ (3 : ℕ) ≤ 1
        rw [h3f]
        decide
      · change p 4 = true ↔ (4 : ℕ) ≤ 1
        rw [h4f]
        decide
      · change p 5 = true ↔ (5 : ℕ) ≤ 1
        rw [h5f]
        decide
      · change p 6 = true ↔ (6 : ℕ) ≤ 1
        rw [h6f]
        decide
      · change p 7 = true ↔ (7 : ℕ) ≤ 1
        rw [h7]
        decide
      · change p 8 = true ↔ (8 : ℕ) ≤ 1
        rw [h8]
        decide
      · change p 9 = true ↔ (9 : ℕ) ≤ 1
        rw [h9]
        decide
      · change p 10 = true ↔ (10 : ℕ) ≤ 1
        rw [h10]
        decide
      · change p 11 = true ↔ (11 : ℕ) ≤ 1
        rw [h11]
        decide

  have CI_interval_of_no_short_gap (p : Fin 12 → Bool)
      (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
      (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false)
      (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
        p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
      CI_IntervalPattern p := by
    obtain ⟨s, hs, hprev⟩ := CI_exists_boundary p hsome hmissing
    let q : Fin 12 → Bool := fun i => p (i+s)
    have hq0 : q 0 = true := by simpa [q] using hs
    have hq11 : q 11 = false := by simpa [q,add_comm] using hprev
    have hqlocal : ∀ i, q i = true → q (i+1) = true ∨ q (i+11) = true := by
      intro i hi
      simpa only [q,add_assoc,add_comm,add_left_comm] using hlocal (i+s) hi
    have hqgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
        q i = true → q (i+1) = false → q (i+(k.val : Fin 12)) = true → False := by
      intro i k hk hi hn he
      apply hgap (i+s) k hk hi
      · simpa only [q,add_assoc,add_comm,add_left_comm] using hn
      · simpa only [q,add_assoc,add_comm,add_left_comm] using he
    obtain ⟨l, hl, hpat⟩ := CI_normalized_interval q hq0 hq11 hqlocal hqgap
    refine ⟨s,l,hl,?_⟩
    intro i
    simpa only [q,sub_add_cancel] using hpat (i-s)


  have CI_forward_path : ∀ i : Fin 12, ∀ k : Fin 6,
      (CI_forward i k.val).IsPath := by
    have h : ∀ i : Fin 12, ∀ k : Fin 6, (CI_forward i k.val).support.Nodup := by decide
    exact fun i k => (Walk.isPath_def _).mpr (h i k)

  have CI_forward_first : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      (CI_forward i k.val).getVert 1 = i+1 := by decide

  /- A dodecagon cannot make an excursion of at most five edges between
  vertices of another shortest dodecagon. -/
  have CI_no_short_gap {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (C D : (cycleGraph 12).Copy G) (i : Fin 12) (k : Fin 6)
      (hk : 2 ≤ k.val) (hi : C i ∈ Set.range D)
      (hnext : C (i+1) ∉ Set.range D)
      (hend : C (i+(k.val : Fin 12)) ∈ Set.range D) : False := by
    classical
    let p := (CI_forward i k.val).map C.toHom
    have hp : p.IsPath := (CI_forward_path i k).map C.injective
    obtain ⟨q, hqLen, hqSupport⟩ := CI_exists_short_walk D hi hend
    have hlen : p.length = k.val := by simp [p, CI_forward_length]
    have he : p = q.bypass := CI_paths_eq_of_add_lt_girth hmin hp q.bypass_isPath (by
      have hb := q.length_bypass_le_length
      have hklt := k.isLt
      omega)
    have hv : p.getVert 1 ∈ Set.range D := by
      rw [he]
      exact hqSupport _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
    have hf : p.getVert 1 = C (i+1) := by
      simp only [p, Walk.getVert_map, CI_forward_first i k hk]
      rfl
    exact hnext (hf ▸ hv)

  /- Any two distinct meeting shortest C12 supports in a graph of maximum
  degree three intersect in one cyclic interval of 1--6 edges. -/
  have CI_intersection_interval {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
      (hmeet : ∃ i, C i ∈ Set.range D) :
      ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
        C i ∈ Set.range D ↔ (i-s).val ≤ l.val := by
    classical
    let p : Fin 12 → Bool := fun i => decide (C i ∈ Set.range D)
    have hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true := by
      intro i hi
      simpa only [p, decide_eq_true_eq] using
        CI_common_vertex_has_common_neighbor hdeg C D i (of_decide_eq_true hi)
    have hsome : ∃ i, p i = true := by
      obtain ⟨i, hi⟩ := hmeet
      exact ⟨i, by simpa only [p, decide_eq_true_eq] using hi⟩
    have hmissing : ∃ i, p i = false := by
      by_contra hn
      push Not at hn
      have hsub : Set.range C ⊆ Set.range D := by
        rintro _ ⟨i, rfl⟩
        have ht : p i = true := Bool.eq_true_of_not_eq_false (hn i)
        exact of_decide_eq_true ht
      apply hne
      apply Set.eq_of_subset_of_ncard_le hsub
      have hc : (Set.range C).ncard = 12 := by
        simpa using Set.ncard_range_of_injective C.injective
      have hd : (Set.range D).ncard = 12 := by
        simpa using Set.ncard_range_of_injective D.injective
      omega
    have hinterval : CI_IntervalPattern p := CI_interval_of_no_short_gap p hlocal hsome hmissing (by
      intro i k hk hi hn he
      exact CI_no_short_gap hmin C D i k hk
        (of_decide_eq_true hi) (of_decide_eq_false hn) (of_decide_eq_true he))
    obtain ⟨s, l, hl, hpat⟩ := hinterval
    exact ⟨s, l, hl, fun i => by simpa only [p, decide_eq_true_eq] using hpat i⟩

  /- A clean four-edge overlap of two dodecagons gives a C16.
  The circular-list constructor is reused from the checked ring-lift proof.
  This file assumes the displayed clean overlap explicitly; it does not assert
  that arbitrary shortest cycles have that intersection. -/


  /- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
  have FO_cycle_of_circular_list {V : Type} (G : SimpleGraph V) (l : List V)
      (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
      (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
      ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
    let : NeZero l.length := ⟨by omega⟩
    have pos : 1 < l.length := by omega
    have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
      have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
      by_cases inside : i.val + 1 < l.length
      · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
        simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
      · have last : i.val = l.length - 1 := by omega
        have start : (i + 1 : Fin l.length).val = 0 := by
          rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
        have h := close (List.length_pos_iff.mp (by omega))
        simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
          List.getLast_eq_getElem] using h
    have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
      intro i j adj
      have diff : i - j = 1 ∨ j - i = 1 := by
        simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
      rcases diff with h | h
      · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using (next j).symm
      · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using next i
    refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
    intro v
    change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
    exact List.mem_iff_get.symm


  /- Two C12 copies agreeing on positions 0--4, with precisely these common
  vertices, have an actual C16 formed by their two complementary arcs. -/
  have FO_cycle16_of_clean_four_overlap {V : Type} {G : SimpleGraph V}
      (C D : (cycleGraph 12).Copy G)
      (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
      (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) :
      cycleGraph 16 ⊑ G := by
    have hDoutside : ∀ j : Fin 12, 4 < j.val → D j ∉ Set.range C := by
      intro j hj hmem
      obtain ⟨i, hi⟩ := hmem
      have hi4 := hcommon i ⟨j, hi.symm⟩
      have hij : i = j := D.injective ((heq i hi4).symm.trans hi)
      subst j
      omega
    let A : List (Fin 12) := [4,5,6,7,8,9,10,11,0]
    let B : List (Fin 12) := [11,10,9,8,7,6,5]
    let l : List V := A.map C ++ B.map D
    have hA : A.Nodup := by decide
    have hB : B.Nodup := by decide
    have hdis : List.Disjoint (A.map C) (B.map D) := by
      apply List.disjoint_left.mpr
      intro v hvA hvB
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvA
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hvB
      exact hDoutside j (by
        have hb : ∀ j ∈ B, 4 < j.val := by decide
        exact hb j hj) ⟨i, he.symm⟩
    have hnodup : l.Nodup := List.nodup_append.mpr
      ⟨hA.map C.injective, hB.map D.injective, by
        intro a ha b hb he
        subst b
        exact List.disjoint_left.mp hdis ha hb⟩
    have hlen : l.length = 16 := by simp [l,A,B]
    have hpath : l.IsChain G.Adj := by
      dsimp only [l,A,B]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 4 5),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 5 6),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 7),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 0),
        by rw [heq 0 (by decide)]; exact D.toHom.map_rel' (by decide),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 5)⟩
    have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
      change G.Adj (D 5) (C 4)
      rw [heq 4 (by decide)]
      exact D.toHom.map_rel' (by decide)
    obtain ⟨E, _⟩ := FO_cycle_of_circular_list G l (by omega) hnodup hpath hclose
    rw [hlen] at E
    exact ⟨E⟩

  /- The no-C16 hypothesis rules out a maximal clean overlap of four edges. -/
  have FO_not_clean_four_overlap {V : Type} {G : SimpleGraph V}
      (h16 : ¬ cycleGraph 16 ⊑ G) (C D : (cycleGraph 12).Copy G)
      (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
      (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) : False :=
    h16 (FO_cycle16_of_clean_four_overlap C D heq hcommon)

  /- Repeated two-edge overlap of shortest dodecagons, displayed as a clean
  aligned theta patch. No vertex-transitivity or UniqueTwo premise is used.
  The arc and reparametrization helpers reuse the checked round-four arguments.
  -/


  have DT_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

  let DT_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have DT_forward_length (s : Fin 12) (d : Nat) : (DT_forward s d).length = d := by
    induction d with
    | zero => simp [DT_forward]
    | succ d ih => simp [DT_forward, ih]

  have DT_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have DT_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have DT_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases DT_short_direction i j with hf | hr
    · exact ⟨(DT_forward i (j - i).val).copy rfl (DT_arc_ends i j), by simpa [DT_forward_length] using hf⟩
    · exact ⟨((DT_forward j (i - j).val).copy rfl (DT_arc_ends j i)).reverse, by simpa [DT_forward_length] using hr⟩

  /- Every two vertices on a dodecagon admit a walk of at most six edges
  which remains inside that dodecagon. -/
  have DT_exists_short_walk {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
      ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, hp⟩ := DT_exists_short_base_walk i j
    refine ⟨p.map c.toHom, by simpa [DT_forward_length] using hp, ?_⟩
    intro v hv
    simp only [Walk.support_map, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

  /- A detour avoiding an edge gives a cycle through that edge, without adding
  vertices or increasing the detour length. -/
  have DT_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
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


  /- A shortest dodecagon has no chord. -/
  have DT_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := DT_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        DT_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  let DT_reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
    if flip then i - j else i + j

  have DT_reindex_inj : ∀ i flip, Function.Injective (DT_reindex i flip) := by decide
  have DT_reindex_surj : ∀ i flip, Function.Surjective (DT_reindex i flip) := by decide
  have DT_reindex_adj : ∀ i flip j k,
      (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (DT_reindex i flip j) (DT_reindex i flip k) := by decide

  let DT_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := fun j => c (DT_reindex i flip j)
      map_rel' := fun {_ _} h => c.toHom.map_rel' (DT_reindex_adj i flip _ _ h)
    }
    injective' := c.injective.comp (DT_reindex_inj i flip)
  }

  have DT_range_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : Set.range (DT_reparam c i flip) = Set.range c := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨DT_reindex i flip j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := DT_reindex_surj i flip j
      exact ⟨k, congrArg c hk⟩


  have DT_align_edge {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (D : (cycleGraph 12).Copy G) {x y : V}
      (hx : x ∈ Set.range D) (hy : y ∈ Set.range D) (hxy : G.Adj x y) :
      ∃ B : (cycleGraph 12).Copy G, B 0 = x ∧ B 1 = y ∧ Set.range B = Set.range D := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    have hij : (cycleGraph 12).Adj i j := (DT_copy_adj_iff hmin D i j).mp (by simpa [hi,hj] using hxy)
    have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i+1 ∨ j = i+11 := by decide
    rcases ha i j hij with rfl | rfl
    · refine ⟨DT_reparam D i false, ?_, ?_, DT_range_reparam _ _ _⟩
      · simpa [DT_reparam,DT_reindex] using hi
      · simpa [DT_reparam,DT_reindex] using hj
    · refine ⟨DT_reparam D i true, ?_, ?_, DT_range_reparam _ _ _⟩
      · simpa [DT_reparam,DT_reindex] using hi
      · have he : ∀ i : Fin 12, i-1 = i+11 := by decide
        simpa [DT_reparam,DT_reindex,he] using hj

  have DT_alignment_step {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (A B : (cycleGraph 12).Copy G) (i : Fin 12)
      (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
      (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
    obtain ⟨j, hj⟩ := h2
    have hadj : (cycleGraph 12).Adj (i+1) j := (DT_copy_adj_iff hmin B _ _).mp (by
      rw [← h1,hj]
      exact A.toHom.map_rel' (by
        have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
        exact he i))
    have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j=i ∨ j=i+2 := by decide
    rcases ha i j hadj with hji | hji
    · subst j
      have he := A.injective (h0.trans hj)
      have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
      exact False.elim (hn i he)
    · simpa only [hji] using hj.symm

  /- Reparametrize an interval overlap so both displayed cycles agree exactly
  on indices 0 through l, and have no other common vertices. -/
  have DT_align_interval {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (C D : (cycleGraph 12).Copy G) (s : Fin 12) (l : Fin 7) (hl : 1 ≤ l.val)
      (hpat : ∀ i : Fin 12, C i ∈ Set.range D ↔ (i-s).val ≤ l.val) :
      ∃ A B : (cycleGraph 12).Copy G,
        Set.range A = Set.range C ∧ Set.range B = Set.range D ∧
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l.val) ∧
        (∀ i : Fin 12, i.val ≤ l.val → A i = B i) := by
    let A := DT_reparam C s false
    have hAR : Set.range A = Set.range C := DT_range_reparam C s false
    have hmem : ∀ i : Fin 12, A i ∈ Set.range D ↔ i.val ≤ l.val := by
      intro i
      change C (s+i) ∈ Set.range D ↔ i.val ≤ l.val
      rw [hpat]
      have he : s+i-s = i := by abel
      rw [he]
    obtain ⟨B,hB0,hB1,hBR⟩ := DT_align_edge hmin D ((hmem 0).mpr (by omega))
      ((hmem 1).mpr (by simpa using hl)) (A.toHom.map_rel' (by decide))
    have hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B := by
      intro i hi
      rw [hBR]
      exact (hmem i).mpr hi
    have h0 : A 0 = B 0 := hB0.symm
    have h1 : A 1 = B 1 := hB1.symm
    have h2 (h : 2 ≤ l.val) : A 2 = B 2 :=
      DT_alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
    have h3 (h : 3 ≤ l.val) : A 3 = B 3 :=
      DT_alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
    have h4 (h : 4 ≤ l.val) : A 4 = B 4 :=
      DT_alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
    have h5 (h : 5 ≤ l.val) : A 5 = B 5 :=
      DT_alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
    have h6 (h : 6 ≤ l.val) : A 6 = B 6 :=
      DT_alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
    refine ⟨A,B,hAR,hBR,?_,?_⟩
    · intro i
      rw [hBR]
      exact hmem i
    · intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact h2 hi
      · exact h3 hi
      · exact h4 hi
      · exact h5 hi
      · exact h6 hi
      · change 7 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 8 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 9 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 10 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 11 ≤ l.val at hi
        have hlt := l.isLt
        omega

  /- The explicit data of a clean theta formed by two shortest dodecagons.
  The shared arm has l edges; the other two arms have 12-l edges each. -/
  let DT_CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
    ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
      (∀ i : Fin 12, i.val ≤ l → A i = B i)

  /- A repeated ordered two-edge path in distinct shortest C12 supports
  forces one of the four clean theta overlap lengths 2, 3, 5, 6. -/
  have DT_clean_theta_of_shared_two_path {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
      (h0 : C 0 = D 0) (h1 : C 1 = D 1) (h2 : C 2 = D 2) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ DT_CleanTheta G l := by
    obtain ⟨s,l,hl,hpat⟩ := CI_intersection_interval hdeg hmin C D hne ⟨0,0,h0.symm⟩
    have hsmall : ∀ s : Fin 12, ∀ l : Fin 7,
        (0-s).val ≤ l.val → (1-s).val ≤ l.val → (2-s).val ≤ l.val → 2 ≤ l.val := by decide
    have hl2 : 2 ≤ l.val := hsmall s l
      ((hpat 0).mp ⟨0,h0.symm⟩) ((hpat 1).mp ⟨1,h1.symm⟩) ((hpat 2).mp ⟨2,h2.symm⟩)
    obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
    have hn4 : l.val ≠ 4 := by
      intro he
      apply h16
      exact FO_cycle16_of_clean_four_overlap A B
        (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
    refine ⟨l.val,?_,A,B,hmem,heq⟩
    have hlt := l.isLt
    omega

  /- Failure of ordered two-path uniqueness supplies the same clean theta data. -/
  have DT_clean_theta_of_not_unique_two {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ DT_CleanTheta G l := by
    classical
    push Not at hfail
    obtain ⟨C,D,h0,h1,h2,hne⟩ := hfail
    exact DT_clean_theta_of_shared_two_path hdeg hmin h16 C D hne h0 h1 h2


  have DT_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
      ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n, hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)

  /- The clean theta alternatives from the actual girth-twelve parent premises.
  Connectedness, vertex transitivity, order bounds, and a triple are unnecessary
  for this structural extraction. -/
  have DT_clean_theta_of_forbidden_not_unique_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
      (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ DT_CleanTheta G l :=
    DT_clean_theta_of_not_unique_two (fun v => Nat.le_of_eq (hdeg v))
      (DT_cycle_length_ge_twelve hbip h4 h6 h8 h10) h16 hfail

  /- The same extraction with the clean theta displayed directly in the type. -/
  have DT_theta_data_of_forbidden_not_unique_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
      (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧
        ∃ A B : (cycleGraph 12).Copy G,
          (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
          (∀ i : Fin 12, i.val ≤ l → A i = B i) := by
    simpa only [DT_CleanTheta] using DT_clean_theta_of_forbidden_not_unique_two G
      hdeg hbip h4 h6 h8 h10 h16 hfail


  /- Every ordered two-edge path lies on a C12 in a finite cubic
  vertex-transitive graph containing a clean theta with three six-edge arms.
  No girth or forbidden-cycle premise is needed once the theta is displayed.
  -/


  /- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
  have SC_cycle_of_circular_list_indexed {V : Type} (G : SimpleGraph V) (l : List V)
      (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
      (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
      ∃ C : (cycleGraph l.length).Copy G, ∀ i, C i = l.get i := by
    let : NeZero l.length := ⟨by omega⟩
    have pos : 1 < l.length := by omega
    have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
      have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
      by_cases inside : i.val + 1 < l.length
      · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
        simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
      · have last : i.val = l.length - 1 := by omega
        have start : (i + 1 : Fin l.length).val = 0 := by
          rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
        have h := close (List.length_pos_iff.mp (by omega))
        simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
          List.getLast_eq_getElem] using h
    have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
      intro i j adj
      have diff : i - j = 1 ∨ j - i = 1 := by
        simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
      rcases diff with h | h
      · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using (next j).symm
      · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using next i
    exact ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, fun _ => rfl⟩


  /- The two complementary six-edge arms form the third displayed C12. -/
  have SC_third_cycle_coordinates {V : Type} {G : SimpleGraph V}
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∃ T : (cycleGraph 12).Copy G, ∀ i : Fin 12,
        T i = if i.val ≤ 6 then A (0-i) else B i := by
    have hBoutside : ∀ j : Fin 12, 6 < j.val → B j ∉ Set.range A := by
      intro j hj hmemB
      obtain ⟨i, hi⟩ := hmemB
      have hi6 := (hmem i).mp ⟨j,hi.symm⟩
      have hij : i=j := B.injective ((heq i hi6).symm.trans hi)
      subst j
      omega
    let X : List (Fin 12) := [0,11,10,9,8,7,6]
    let Y : List (Fin 12) := [7,8,9,10,11]
    let l : List V := X.map A ++ Y.map B
    have hX : X.Nodup := by decide
    have hY : Y.Nodup := by decide
    have hnodup : l.Nodup := List.nodup_append.mpr ⟨hX.map A.injective,hY.map B.injective,by
      intro a ha b hb he
      obtain ⟨i,_,hi⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,hbj⟩ := List.mem_map.mp hb
      apply hBoutside j (by
        have hY : ∀ j ∈ Y, 6 < j.val := by decide
        exact hY j hj)
      exact ⟨i,hi.trans (he.trans hbj.symm)⟩⟩
    have hlen : l.length = 12 := by simp [l,X,Y]
    have hpath : l.IsChain G.Adj := by
      dsimp only [l,X,Y]
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.IsChain.singleton,and_true]
      exact ⟨A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 0 11),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
        by rw [heq 6 (by decide)]; exact B.toHom.map_rel' (by decide),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11)⟩
    have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
      change G.Adj (B 11) (A 0)
      rw [heq 0 (by decide)]
      exact B.toHom.map_rel' (by decide)
    letI : NeZero l.length := ⟨by omega⟩
    obtain ⟨T,hget⟩ := SC_cycle_of_circular_list_indexed G l (by omega) hnodup hpath hclose
    refine ⟨T,?_⟩
    intro i
    fin_cases i <;> simp [l,X,Y] at hget ⊢ <;> exact hget _

  /- The third cycle with its branch-neighbor positions displayed. -/
  have SC_third_cycle {V : Type} {G : SimpleGraph V}
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∃ T : (cycleGraph 12).Copy G, T 0 = A 0 ∧ T 1 = A 11 ∧ T 11 = B 11 := by
    obtain ⟨T,hT⟩ := SC_third_cycle_coordinates A B hmem heq
    refine ⟨T,?_,?_,?_⟩
    · simpa using hT 0
    · have h := hT 1
      have hi : (0-(1 : Fin 12)) = 11 := by decide
      rw [if_pos (by decide),hi] at h
      exact h
    · simpa using hT 11

  /- A clean six-arm theta gives all ordered neighbor-pair types at a branch vertex. -/
  have SC_two_path_coverage_at_branch {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∀ u w, G.Adj u (A 0) → G.Adj (A 0) w → u ≠ w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=A 0 ∧ C 2=w := by
    classical
    obtain ⟨T,hT0,hT1,hT11⟩ := SC_third_cycle A B hmem heq
    have hA : A 1 ≠ A 11 := fun h => by have h' := A.injective h; exact (by decide : (1 : Fin 12) ≠ 11) h'
    have hB : A 1 ≠ B 11 := by
      rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12) ≠ 11) (B.injective h)
    have hAB : A 11 ≠ B 11 := by
      intro h
      have hcommon := (hmem 11).mp ⟨11,h.symm⟩
      omega
    have hN : G.neighborFinset (A 0) = {A 1,A 11,B 11} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
        · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
        · rw [heq 0 (by decide)]
          exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
      · have hc : ({A 1,A 11,B 11} : Finset V).card = 3 := by simp [hA,hB,hAB]
        rw [hc]
        change G.degree (A 0) ≤ 3
        exact (hdeg (A 0)).le
    intro u w hu hw hne
    have hu' : u=A 1 ∨ u=A 11 ∨ u=B 11 := by
      have h := (G.mem_neighborFinset _ _).mpr hu.symm
      rw [hN] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have hw' : w=A 1 ∨ w=A 11 ∨ w=B 11 := by
      have h := (G.mem_neighborFinset _ _).mpr hw
      rw [hN] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    rcases hu' with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨DT_reparam A 1 true, by rfl, by rfl, by rfl⟩
    · refine ⟨DT_reparam B 1 true,?_,?_,?_⟩
      · exact (heq 1 (by decide)).symm
      · exact (heq 0 (by decide)).symm
      · rfl
    · exact ⟨DT_reparam A 11 false, by rfl, by rfl, by rfl⟩
    · exact False.elim (hne rfl)
    · exact ⟨DT_reparam T 1 true,hT1,hT0,hT11⟩
    · refine ⟨DT_reparam B 11 false,?_,?_,?_⟩
      · rfl
      · exact (heq 0 (by decide)).symm
      · exact (heq 1 (by decide)).symm
    · exact ⟨DT_reparam T 11 false,hT11,hT0,hT1⟩
    · exact False.elim (hne rfl)

  /- CleanTheta6 in a finite cubic vertex-transitive graph implies that every
  ordered nonbacktracking two-edge path extends to a displayed C12. -/
  have SC_all_two_paths_of_clean_theta_six {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (htheta : DT_CleanTheta G 6) :
      ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w := by
    obtain ⟨A,B,hmem,heq⟩ := htheta
    intro u v w huv hvw hne
    obtain ⟨g,hg⟩ := hvt (A 0) v
    have hu : G.Adj (g.symm u) (A 0) := by
      have h := g.symm.map_rel_iff.mpr huv
      simpa only [← hg,g.symm_apply_apply] using h
    have hw : G.Adj (A 0) (g.symm w) := by
      have h := g.symm.map_rel_iff.mpr hvw
      simpa only [← hg,g.symm_apply_apply] using h
    have hne' : g.symm u ≠ g.symm w := fun h => hne (g.symm.injective h)
    obtain ⟨C,h0,h1,h2⟩ := SC_two_path_coverage_at_branch hdeg A B hmem heq _ _ hu hw hne'
    refine ⟨g.toCopy.comp C,?_,?_,?_⟩
    · change g (C 0)=u
      rw [h0,g.apply_symm_apply]
    · change g (C 1)=v
      rw [h1,hg]
    · change g (C 2)=w
      rw [h2,g.apply_symm_apply]

  /- Vertex transitivity produces a fourth C12 at a clean theta666 branch.
  The proof only uses the explicit three-cycle coordinates and cubic degree.
  -/

  /- At the branch vertex the three theta neighbors exhaust cubic degree. -/
  have SF_branch_neighbors {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      G.neighborFinset (A 0) = {A 1,A 11,B 11} := by
    classical
    have hA : A 1 ≠ A 11 := fun h => (by decide : (1 : Fin 12) ≠ 11) (A.injective h)
    have hB : A 1 ≠ B 11 := by
      rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12) ≠ 11) (B.injective h)
    have hAB : A 11 ≠ B 11 := by
      intro h
      have hc := (hmem 11).mp ⟨11,h.symm⟩
      omega
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · rw [heq 0 (by decide)]
        exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
    · have hc : ({A 1,A 11,B 11} : Finset V).card = 3 := by simp [hA,hB,hAB]
      rw [hc]
      change G.degree (A 0) ≤ 3
      exact (hdeg (A 0)).le

  /- Transport the repeated interior two-path to a branch. At most one of the
  three displayed cycles uses that pair, so one transported support is fourth. -/
  have SF_fourth_cycle_at_branch {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∃ T E : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, T i = if i.val ≤ 6 then A (0-i) else B i) ∧
        A 0 ∈ Set.range E ∧ Set.range E ≠ Set.range A ∧
        Set.range E ≠ Set.range B ∧ Set.range E ≠ Set.range T := by
    classical
    obtain ⟨T,hT⟩ := SC_third_cycle_coordinates A B hmem heq
    have hA11B : A 11 ∉ Set.range B := by
      intro h
      have hc := (hmem 11).mp h
      omega
    have hB11A : B 11 ∉ Set.range A := by
      rintro ⟨i,hi⟩
      have hi6 := (hmem i).mp ⟨11,hi.symm⟩
      have hidx : i=11 := B.injective ((heq i hi6).symm.trans hi)
      subst i
      omega
    have hA1T : A 1 ∉ Set.range T := by
      rintro ⟨i,hi⟩
      rw [hT] at hi
      split_ifs at hi with hi6
      · have hid := A.injective hi
        have hn : ∀ i : Fin 12, i.val ≤ 6 → 0-i ≠ 1 := by decide
        exact hn i hi6 hid
      · have hid : i=1 := B.injective (hi.trans (heq 1 (by decide)))
        subst i
        exact hi6 (by decide)
    have hN := SF_branch_neighbors hdeg A B hmem heq
    have hx : ∀ x, G.Adj (A 0) x → x=A 1 ∨ x=A 11 ∨ x=B 11 := by
      intro x hx
      have h := (G.mem_neighborFinset _ _).mpr hx
      rw [hN] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have hAB : ∀ x, G.Adj (A 0) x → x ∈ Set.range A → x ∈ Set.range B → x=A 1 := by
      intro x hxG hxA hxB
      rcases hx x hxG with rfl | rfl | rfl
      · rfl
      · exact False.elim (hA11B hxB)
      · exact False.elim (hB11A hxA)
    have hAT : ∀ x, G.Adj (A 0) x → x ∈ Set.range A → x ∈ Set.range T → x=A 11 := by
      intro x hxG hxA hxT
      rcases hx x hxG with rfl | rfl | rfl
      · exact False.elim (hA1T hxT)
      · rfl
      · exact False.elim (hB11A hxA)
    have hBT : ∀ x, G.Adj (A 0) x → x ∈ Set.range B → x ∈ Set.range T → x=B 11 := by
      intro x hxG hxB hxT
      rcases hx x hxG with rfl | rfl | rfl
      · exact False.elim (hA1T hxT)
      · exact False.elim (hA11B hxB)
      · rfl
    obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
    let C := g.toCopy.comp A
    let D := g.toCopy.comp B
    let u := g (A 0)
    let w := g (A 2)
    have huG : G.Adj (A 0) u := by
      rw [← hg]
      exact g.toHom.map_rel' (A.toHom.map_rel' (by decide))
    have hwG : G.Adj (A 0) w := by
      rw [← hg]
      exact g.toHom.map_rel' (A.toHom.map_rel' (by decide))
    have hne : u ≠ w := by
      intro h
      exact (by decide : (0 : Fin 12) ≠ 2) (A.injective (g.injective h))
    have huC : u ∈ Set.range C := ⟨0,rfl⟩
    have hwC : w ∈ Set.range C := ⟨2,rfl⟩
    have huD : u ∈ Set.range D := ⟨0,congrArg g (heq 0 (by decide)).symm⟩
    have hwD : w ∈ Set.range D := ⟨2,congrArg g (heq 2 (by decide)).symm⟩
    have hCbranch : A 0 ∈ Set.range C := ⟨1,hg⟩
    have hDbranch : A 0 ∈ Set.range D := ⟨1,(congrArg g (heq 1 (by decide)).symm).trans hg⟩
    have hCD : Set.range C ≠ Set.range D := by
      intro he
      have hm : g (A 11) ∈ Set.range C := ⟨11,rfl⟩
      rw [he] at hm
      obtain ⟨j,hj⟩ := hm
      exact hA11B ⟨j,g.injective hj⟩
    by_cases hC : Set.range C=Set.range A ∨ Set.range C=Set.range B ∨ Set.range C=Set.range T
    · by_cases hD : Set.range D=Set.range A ∨ Set.range D=Set.range B ∨ Set.range D=Set.range T
      · exfalso
        rcases hC with hCA | hCB | hCT <;> rcases hD with hDA | hDB | hDT
        · exact hCD (hCA.trans hDA.symm)
        · exact hne ((hAB u huG (hCA ▸ huC) (hDB ▸ huD)).trans
            (hAB w hwG (hCA ▸ hwC) (hDB ▸ hwD)).symm)
        · exact hne ((hAT u huG (hCA ▸ huC) (hDT ▸ huD)).trans
            (hAT w hwG (hCA ▸ hwC) (hDT ▸ hwD)).symm)
        · exact hne ((hAB u huG (hDA ▸ huD) (hCB ▸ huC)).trans
            (hAB w hwG (hDA ▸ hwD) (hCB ▸ hwC)).symm)
        · exact hCD (hCB.trans hDB.symm)
        · exact hne ((hBT u huG (hCB ▸ huC) (hDT ▸ huD)).trans
            (hBT w hwG (hCB ▸ hwC) (hDT ▸ hwD)).symm)
        · exact hne ((hAT u huG (hDA ▸ huD) (hCT ▸ huC)).trans
            (hAT w hwG (hDA ▸ hwD) (hCT ▸ hwC)).symm)
        · exact hne ((hBT u huG (hDB ▸ huD) (hCT ▸ huC)).trans
            (hBT w hwG (hDB ▸ hwD) (hCT ▸ hwC)).symm)
        · exact hCD (hCT.trans hDT.symm)
      · refine ⟨T,D,hT,hDbranch,?_,?_,?_⟩
        · intro h; exact hD (Or.inl h)
        · intro h; exact hD (Or.inr (Or.inl h))
        · intro h; exact hD (Or.inr (Or.inr h))
    · refine ⟨T,C,hT,hCbranch,?_,?_,?_⟩
      · intro h; exact hC (Or.inl h)
      · intro h; exact hC (Or.inr (Or.inl h))
      · intro h; exact hC (Or.inr (Or.inr h))

  /- A fourth shortest dodecagon through a six-arm theta endpoint forces
  an overlap of length two, three or five. The short-walk/chordlessness
  primitive follows the verified DodecagonTheta argument; finite NF_interval
  compatibility is independently checked here. -/

  have NF_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

  let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have NF_forward_length (s : Fin 12) (d : Nat) : (NF_forward s d).length = d := by
    induction d with
    | zero => simp [NF_forward]
    | succ d ih => simp [NF_forward, ih]

  have NF_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have NF_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have NF_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases NF_short_direction i j with hf | hr
    · exact ⟨(NF_forward i (j - i).val).copy rfl (NF_arc_ends i j), by simpa [NF_forward_length] using hf⟩
    · exact ⟨((NF_forward j (i - j).val).copy rfl (NF_arc_ends j i)).reverse, by simpa [NF_forward_length] using hr⟩

  have NF_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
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


  have NF_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := NF_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        NF_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  let NF_interval (s : Fin 12) (long : Bool) (i : Fin 12) : Prop :=
    (i-s).val ≤ if long then 6 else 1


  /- No three intervals of one or six edges have the required theta compatibility
  and use exactly two of the three branch neighbors. -/
  have NF_interval_obstruction : ∀ sA sB sT : Fin 12, ∀ a b t : Bool,
      NF_interval sA a 0 → NF_interval sB b 0 → NF_interval sT t 0 →
      (∀ i : Fin 12, i.val≤6 → (NF_interval sA a i ↔ NF_interval sB b i)) →
      (∀ i : Fin 12, NF_interval sT t i ↔
        if i.val≤6 then NF_interval sA a (0-i) else NF_interval sB b i) →
      ((NF_interval sA a 1 ∧ NF_interval sA a 11) ∨
        (NF_interval sA a 1 ∧ NF_interval sB b 11) ∨
        (NF_interval sA a 11 ∧ NF_interval sB b 11)) →
      ¬ (NF_interval sA a 1 ∧ NF_interval sA a 11 ∧ NF_interval sB b 11) → False := by
    decide

  have NF_small_or_interval {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v≤3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hn : ¬ ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
      (hmeet : ∃ v, v∈Set.range C ∧ v∈Set.range D) :
      ∃ s : Fin 12, ∃ long : Bool, ∀ i : Fin 12,
        C i∈Set.range D ↔ NF_interval s long i := by
    have hmeet' : ∃ i, C i∈Set.range D := by
      obtain ⟨v,⟨i,hi⟩,hd⟩ := hmeet
      exact ⟨i,hi.symm ▸ hd⟩
    obtain ⟨s,l,hl,hpat⟩ :=
      CI_intersection_interval hdeg hmin C D hne hmeet'
    have hsmall : l.val≠2 ∧ l.val≠3 ∧ l.val≠5 := by
      have hnot (h : l.val=2 ∨ l.val=3 ∨ l.val=5) : False := by
        obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
        exact hn ⟨l.val,h,A,B,hmem,heq⟩
      exact ⟨fun h => hnot (Or.inl h),fun h => hnot (Or.inr (Or.inl h)),
        fun h => hnot (Or.inr (Or.inr h))⟩
    have hfour : l.val≠4 := by
      intro h4
      obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
      apply h16
      exact FO_cycle16_of_clean_four_overlap A B
        (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
    have hlen : l.val=1 ∨ l.val=6 := by have hlt := l.isLt; omega
    rcases hlen with hlen | hlen
    · exact ⟨s,false,by simpa [NF_interval,hlen] using hpat⟩
    · exact ⟨s,true,by simpa [NF_interval,hlen] using hpat⟩

  /- The exact local fourth-cycle obstruction. No transitivity is assumed here. -/
  have NF_fourth_cycle_forces_smaller {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v≤3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (A B T : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤6)
      (heq : ∀ i : Fin 12, i.val≤6 → A i=B i)
      (hT : ∀ i : Fin 12, T i=if i.val≤6 then A (0-i) else B i)
      (E : (cycleGraph 12).Copy G) (hE0 : A 0∈Set.range E)
      (hEA : Set.range E≠Set.range A) (hEB : Set.range E≠Set.range B)
      (hET : Set.range E≠Set.range T) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l := by
    classical
    by_contra hn
    have hT0 : T 0=A 0 := by simpa using hT 0
    obtain ⟨sA,a,hA⟩ := NF_small_or_interval hdeg hmin h16 hn A E hEA.symm
      ⟨A 0,⟨0,rfl⟩,hE0⟩
    obtain ⟨sB,b,hB⟩ := NF_small_or_interval hdeg hmin h16 hn B E hEB.symm
      ⟨A 0,⟨0,(heq 0 (by decide)).symm⟩,hE0⟩
    obtain ⟨sT,t,hTs⟩ := NF_small_or_interval hdeg hmin h16 hn T E hET.symm
      ⟨A 0,⟨0,hT0⟩,hE0⟩
    have hcompatAB : ∀ i : Fin 12, i.val≤6 →
        (NF_interval sA a i ↔ NF_interval sB b i) := by
      intro i hi
      rw [←hA i,←hB i,heq i hi]
    have hcompatT : ∀ i : Fin 12, NF_interval sT t i ↔
        if i.val≤6 then NF_interval sA a (0-i) else NF_interval sB b i := by
      intro i
      rw [←hTs i,hT i]
      split_ifs with hi
      · exact hA (0-i)
      · exact hB i
    have hnA : A 1≠A 11 := fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    have hnB : A 1≠B 11 := by
      rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    have hnAB : A 11≠B 11 := by
      intro h
      have hh := (hmem 11).mp ⟨11,h.symm⟩
      omega
    have hNsub : ({A 1,A 11,B 11} : Finset V) ⊆ G.neighborFinset (A 0) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · rw [heq 0 (by decide)]
        exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
    have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      symm
      apply Finset.eq_of_subset_of_card_le hNsub
      have hc : ({A 1,A 11,B 11} : Finset V).card=3 := by simp [hnA,hnB,hnAB]
      rw [hc]
      exact hdeg (A 0)
    obtain ⟨k,hk⟩ := hE0
    have htwoNe : E (k+1)≠E (k+11) := by
      intro h
      have hf : ∀ k : Fin 12, k+1≠k+11 := by decide
      exact hf k (E.injective h)
    have hused (j : Fin 12) (hj : (cycleGraph 12).Adj k j) :
        E j=A 1 ∨ E j=A 11 ∨ E j=B 11 := by
      have hm : E j∈G.neighborFinset (A 0) :=
        (G.mem_neighborFinset _ _).mpr (by rw [←hk]; exact E.toHom.map_rel' hj)
      rw [hN] at hm
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
    have hnext : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+1) := by decide
    have hprev : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+11) := by decide
    have hx := hused (k+1) (hnext k)
    have hy := hused (k+11) (hprev k)
    have hsome : (A 1∈Set.range E ∧ A 11∈Set.range E) ∨
        (A 1∈Set.range E ∧ B 11∈Set.range E) ∨
        (A 11∈Set.range E ∧ B 11∈Set.range E) := by
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      all_goals first
        | exact False.elim (htwoNe (hx.trans hy.symm))
        | exact Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩
        | exact Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩
        | exact Or.inr (Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
        | exact Or.inr (Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
        | exact Or.inr (Or.inr ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
        | exact Or.inr (Or.inr ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
    have hnotall : ¬ (A 1∈Set.range E ∧ A 11∈Set.range E ∧ B 11∈Set.range E) := by
      rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩
      have hia : (cycleGraph 12).Adj k i := (NF_copy_adj_iff hmin E k i).mp
        (by rw [hk,hi]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
      have hja : (cycleGraph 12).Adj k j := (NF_copy_adj_iff hmin E k j).mp
        (by rw [hk,hj]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
      have hla : (cycleGraph 12).Adj k l := (NF_copy_adj_iff hmin E k l).mp
        (by rw [hk,hl]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
      have hfinite : ∀ k i j l : Fin 12, (cycleGraph 12).Adj k i →
          (cycleGraph 12).Adj k j → (cycleGraph 12).Adj k l → i=j ∨ i=l ∨ j=l := by decide
      rcases hfinite k i j l hia hja hla with hij | hil | hjl
      · exact hnA (hi.symm.trans (hij ▸ hj))
      · exact hnB (hi.symm.trans (hil ▸ hl))
      · exact hnAB (hj.symm.trans (hjl ▸ hl))
    apply NF_interval_obstruction sA sB sT a b t
      ((hA 0).mp ⟨k,hk⟩) ((hB 0).mp (by rw [←heq 0 (by decide)]; exact ⟨k,hk⟩))
      ((hTs 0).mp (by rw [hT0]; exact ⟨k,hk⟩)) hcompatAB hcompatT
    · simpa only [←hA 1,←hA 11,←hB 11] using hsome
    · simpa only [←hA 1,←hA 11,←hB 11] using hnotall


  /- A finite cubic vertex-transitive clean theta666 forces one of the smaller
  clean theta overlap types. This is a structural reduction only; none of the
  remaining types 2, 3, 5 is closed here. -/

  /- The theta666 alternative is redundant once the three smaller alternatives
  are available, using vertex transitivity to force a fourth cycle at a branch. -/
  have SE_clean_theta_six_forces_smaller {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (htheta : DT_CleanTheta G 6) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l := by
    obtain ⟨A,B,hmem,heq⟩ := htheta
    obtain ⟨T,E,hT,hE0,hEA,hEB,hET⟩ :=
      SF_fourth_cycle_at_branch G hdeg hvt A B hmem heq
    exact NF_fourth_cycle_forces_smaller
      (fun v => Nat.le_of_eq (hdeg v)) hmin h16 A B T hmem heq hT E hE0 hEA hEB hET

  have SE_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
      ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)

  /- The original forbidden-cycle hypotheses and repeated two-path overlap
  force precisely one of the three smaller clean theta types. -/
  have SE_theta_data_of_forbidden_not_unique_two_three {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (hbip : G.IsBipartite)
      (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧
        ∃ A B : (cycleGraph 12).Copy G,
          (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
          (∀ i : Fin 12, i.val ≤ l → A i = B i) := by
    have hsmall : ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l := by
      obtain ⟨l,hl,hclean⟩ := DT_clean_theta_of_forbidden_not_unique_two
        G hdeg hbip h4 h6 h8 h10 h16 hfail
      rcases hl with rfl | rfl | rfl | rfl
      · exact ⟨2,Or.inl rfl,hclean⟩
      · exact ⟨3,Or.inr (Or.inl rfl),hclean⟩
      · exact ⟨5,Or.inr (Or.inr rfl),hclean⟩
      · exact SE_clean_theta_six_forces_smaller G hdeg hvt
          (SE_cycle_length_ge_twelve hbip h4 h6 h8 h10) h16 hclean
    simpa only [DT_CleanTheta] using hsmall
  exact SE_theta_data_of_forbidden_not_unique_two_three G hdeg hvt hbip h4 h6 h8 h10 h16 hfail

end ThetaThreeInline



namespace ThetaTwoInline
open SimpleGraph Function
open Fin.NatCast

/- Theta2 rich data, with every auxiliary definition local to this proof. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma theta_two_rich_data {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y) ∧
    (∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D) := by
  classical
  let DT_reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
    if flip then i - j else i + j

  have DT_reindex_inj : ∀ i flip, Function.Injective (DT_reindex i flip) := by decide
  have DT_reindex_surj : ∀ i flip, Function.Surjective (DT_reindex i flip) := by decide
  have DT_reindex_adj : ∀ i flip j k,
      (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (DT_reindex i flip j) (DT_reindex i flip k) := by decide

  let DT_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := fun j => c (DT_reindex i flip j)
      map_rel' := fun {_ _} h => c.toHom.map_rel' (DT_reindex_adj i flip _ _ h)
    }
    injective' := c.injective.comp (DT_reindex_inj i flip)
  }

  have DT_range_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : Set.range (DT_reparam c i flip) = Set.range c := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨DT_reindex i flip j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := DT_reindex_surj i flip j
      exact ⟨k, congrArg c hk⟩


  let DT_CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
    ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
      (∀ i : Fin 12, i.val ≤ l → A i = B i)
  have NF_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

  let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
        (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have NF_forward_length (s : Fin 12) (d : Nat) : (NF_forward s d).length = d := by
    induction d with
    | zero => simp [NF_forward]
    | succ d ih => simp [NF_forward, ih]

  have NF_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have NF_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have NF_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases NF_short_direction i j with hf | hr
    · exact ⟨(NF_forward i (j - i).val).copy rfl (NF_arc_ends i j), by simpa [NF_forward_length] using hf⟩
    · exact ⟨((NF_forward j (i - j).val).copy rfl (NF_arc_ends j i)).reverse, by simpa [NF_forward_length] using hr⟩

  have NF_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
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


  have NF_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := NF_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        NF_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  /- Finite incidence gives C12 two-path coverage from a clean theta2. -/

  let TC_TurnSupport {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
    ∀ x y, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ C : (cycleGraph 12).Copy G,
        v ∈ Set.range C ∧ x ∈ Set.range C ∧ y ∈ Set.range C

  have TC_range_comp_iso {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
      g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

  have TC_turnSupport_map {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) {v : V} (h : TC_TurnSupport G v) : TC_TurnSupport G (g v) := by
    intro x y hx hy hxy
    have hx' : G.Adj v (g.symm x) := by simpa using g.symm.map_rel_iff.mpr hx
    have hy' : G.Adj v (g.symm y) := by simpa using g.symm.map_rel_iff.mpr hy
    obtain ⟨C,hv,hu,hw⟩ := h (g.symm x) (g.symm y) hx' hy'
      (fun he => hxy (g.symm.injective he))
    refine ⟨g.toCopy.comp C,(TC_range_comp_iso g C v).mpr hv,?_,?_⟩
    · simpa using (TC_range_comp_iso g C (g.symm x)).mpr hu
    · simpa using (TC_range_comp_iso g C (g.symm y)).mpr hw

  /- Align a shortest-cycle support along an actual ordered two-edge path. -/
  have TC_align_two_path {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {x v y : V}
      (hxv : G.Adj x v) (hvy : G.Adj v y) (hne : x ≠ y)
      (hx : x ∈ Set.range C) (hv : v ∈ Set.range C) (hy : y ∈ Set.range C) :
      ∃ D : (cycleGraph 12).Copy G, D 0=x ∧ D 1=v ∧ D 2=y ∧
        Set.range D = Set.range C := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    have hij : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
      (by simpa [hi,hj] using hxv.symm)
    have hik : (cycleGraph 12).Adj i k := (NF_copy_adj_iff hmin C i k).mp
      (by simpa [hi,hk] using hvy)
    have hjk : j≠k := by intro he; apply hne; exact hj.symm.trans ((congrArg C he).trans hk)
    have hfinite : ∀ i j k : Fin 12, (cycleGraph 12).Adj i j →
        (cycleGraph 12).Adj i k → j≠k → ∃ flip : Bool,
        DT_reindex j flip 0=j ∧ DT_reindex j flip 1=i ∧
        DT_reindex j flip 2=k := by decide
    obtain ⟨flip,h0,h1,h2⟩ := hfinite i j k hij hik hjk
    refine ⟨DT_reparam C j flip,?_,?_,?_,DT_range_reparam C j flip⟩
    · change C (DT_reindex j flip 0)=x; rw [h0,hj]
    · change C (DT_reindex j flip 1)=v; rw [h1,hi]
    · change C (DT_reindex j flip 2)=y; rw [h2,hk]

  let TC_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) : Finset ((cycleGraph 12).Copy G) := by
    classical
    exact Finset.univ.filter (fun C => v ∈ Set.range C)

  have TC_mem_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) (C : (cycleGraph 12).Copy G) : C∈TC_copiesAt G v ↔ v∈Set.range C := by
    classical
    simp [TC_copiesAt]

  let TC_copyEquiv {V : Type} {G : SimpleGraph V} (g : G ≃g G) :
      (cycleGraph 12).Copy G ≃ (cycleGraph 12).Copy G := {
    toFun C := g.toCopy.comp C
    invFun C := g.symm.toCopy.comp C
    left_inv C := by ext i; exact g.symm_apply_apply (C i)
    right_inv C := by ext i; exact g.apply_symm_apply (C i)
  }

  /- Vertex transitivity makes labelled C12 incidence cardinalities uniform. -/
  have TC_copiesAt_card_eq {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v w : V) :
      (TC_copiesAt G v).card = (TC_copiesAt G w).card := by
    classical
    obtain ⟨g,hg⟩ := hvt v w
    have heq : (TC_copiesAt G v).map (TC_copyEquiv g).toEmbedding = TC_copiesAt G w := by
      ext C
      simp only [Finset.mem_map_equiv, TC_mem_copiesAt]
      change v ∈ Set.range (g.symm.toCopy.comp C) ↔ w ∈ Set.range C
      rw [← hg]
      simpa using (TC_range_comp_iso g.symm C (g v))
    rw [← heq,Finset.card_map]

  /- In a finite vertex-transitive graph, universal C12 incidence is symmetric. -/
  have TC_incidence_reverse {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
      (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
      ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C := by
    classical
    have hsub : TC_copiesAt G v ⊆ TC_copiesAt G w := by
      intro C hC
      exact (TC_mem_copiesAt G w C).mpr (h C ((TC_mem_copiesAt G v C).mp hC))
    have heq := Finset.eq_of_subset_of_card_le hsub (TC_copiesAt_card_eq hvt v w).ge
    intro C hC
    exact (TC_mem_copiesAt G v C).mp (heq ▸ (TC_mem_copiesAt G w C).mpr hC)

  have TC_neighborFinset_of_three {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
      (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
      (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
      G.neighborFinset v = {p,q,r} := by
    classical
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hp
      · exact (G.mem_neighborFinset _ _).mpr hq
      · exact (G.mem_neighborFinset _ _).mpr hr
    · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
      rw [hc]
      exact (hdeg v).le

  have TC_turnSupport_of_three_pairs {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hqr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ q∈Set.range C ∧ r∈Set.range C) :
      TC_TurnSupport G v := by
    classical
    intro x y hx hy hxy
    have hx' : x=p ∨ x=q ∨ x=r := by
      have hh := (G.mem_neighborFinset v x).mpr hx
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hy' : y=p ∨ y=q ∨ y=r := by
      have hh := (G.mem_neighborFinset v y).mpr hy
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hpq
    · exact hpr
    · obtain ⟨C,hv,hp,hq⟩ := hpq; exact ⟨C,hv,hq,hp⟩
    · exact False.elim (hxy rfl)
    · exact hqr
    · obtain ⟨C,hv,hp,hr⟩ := hpr; exact ⟨C,hv,hr,hp⟩
    · obtain ⟨C,hv,hq,hr⟩ := hqr; exact ⟨C,hv,hr,hq⟩
    · exact False.elim (hxy rfl)

  have TC_common_neighbor_of_missing_turn {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hn : ¬ TC_TurnSupport G v) :
      ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → p∈Set.range C := by
    classical
    intro C hCv
    by_contra hp
    obtain ⟨i,hi⟩ := hCv
    have hneighbor (j : Fin 12) (hj : (cycleGraph 12).Adj i j) : C j=p ∨ C j=q ∨ C j=r := by
      have hh := (G.mem_neighborFinset v (C j)).mpr (by rw [← hi]; exact C.toHom.map_rel' hj)
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
    have hback : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
    have hnext := hneighbor (i+1) (hstep i)
    have hprev := hneighbor (i+11) (hback i)
    have hne : C (i+1)≠C (i+11) := by
      intro he
      have h : ∀ i : Fin 12, i+1≠i+11 := by decide
      exact h i (C.injective he)
    have hqr : q∈Set.range C ∧ r∈Set.range C := by
      rcases hnext with hnp | hnq | hnr <;> rcases hprev with hpp | hpq | hpr
      all_goals first
        | exact False.elim (hp ⟨i+1,hnp⟩)
        | exact False.elim (hp ⟨i+11,hpp⟩)
        | exact False.elim (hne (hnq.trans hpq.symm))
        | exact False.elim (hne (hnr.trans hpr.symm))
        | exact ⟨⟨i+1,hnq⟩,⟨i+11,hpr⟩⟩
        | exact ⟨⟨i+11,hpq⟩,⟨i+1,hnr⟩⟩
    exact hn (TC_turnSupport_of_three_pairs hN hpq hpr ⟨C,⟨i,hi⟩,hqr⟩)

  /- A clean theta2 gives all neighbor-pair types everywhere. -/
  have TC_turnSupport_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ v, TC_TurnSupport G v := by
    classical
    obtain ⟨A,B,hmem,heq⟩ := htheta
    intro z
    by_contra hz
    have hbad (v : V) : ¬ TC_TurnSupport G v := by
      intro hv
      obtain ⟨g,hg⟩ := hvt v z
      exact hz (by simpa only [hg] using TC_turnSupport_map g hv)
    have hN0 : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
      · intro h
        have hi := (hmem 11).mp ⟨11,h.symm⟩
        omega
    have hN2 : G.neighborFinset (A 2)={A 1,A 3,B 3} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 2 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠3) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠3) (B.injective h)
      · intro h
        have hi := (hmem 3).mp ⟨3,h.symm⟩
        omega
    have hf0 : ∀ C : (cycleGraph 12).Copy G,
        A 0∈Set.range C → A 1∈Set.range C :=
      TC_common_neighbor_of_missing_turn hN0
        ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
        ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩
        (hbad (A 0))
    have hf2 : ∀ C : (cycleGraph 12).Copy G,
        A 2∈Set.range C → A 1∈Set.range C :=
      TC_common_neighbor_of_missing_turn hN2
        ⟨A,⟨2,rfl⟩,⟨1,rfl⟩,⟨3,rfl⟩⟩
        ⟨B,⟨2,(heq 2 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨3,rfl⟩⟩
        (hbad (A 2))
    have hr0 := TC_incidence_reverse hvt hf0
    have hr2 := TC_incidence_reverse hvt hf2
    have hcommon (y : V) (hy : G.Adj (A 0) y)
        (hAy : y∈Set.range A) (hBy : y∈Set.range B) : y=A 1 := by
      obtain ⟨i,hi⟩ := hAy
      have hi2 : i.val≤2 := (hmem i).mp (by rw [hi]; exact hBy)
      have hadj : (cycleGraph 12).Adj 0 i := (NF_copy_adj_iff hmin A 0 i).mp
        (by simpa [hi] using hy)
      have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 0 i → i.val≤2 → i=1 := by decide
      exact hi.symm.trans (congrArg A (hfinite i hadj hi2))
    obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
    have hpre (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) :
        A 1∈Set.range (g.symm.toCopy.comp C) := by
      have hh := (TC_range_comp_iso g.symm C (A 0)).mpr hC
      simpa only [← hg,g.symm_apply_apply] using hh
    have htransport (x : V)
        (hx : ∀ C : (cycleGraph 12).Copy G, A 1∈Set.range C → x∈Set.range C)
        (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) : g x∈Set.range C := by
      obtain ⟨i,hi⟩ := hx (g.symm.toCopy.comp C) (hpre C hC)
      exact ⟨i,by simpa using congrArg g hi⟩
    have hG0 : G.Adj (A 0) (g (A 0)) := by
      have hh : G.Adj (g (A 1)) (g (A 0)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 0))
      simpa only [hg] using hh
    have hG2 : G.Adj (A 0) (g (A 2)) := by
      have hh : G.Adj (g (A 1)) (g (A 2)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 2))
      simpa only [hg] using hh
    have hzero : g (A 0)=A 1 := hcommon _ hG0
      (htransport _ hr0 A ⟨0,rfl⟩)
      (htransport _ hr0 B ⟨0,(heq 0 (by decide)).symm⟩)
    have htwo : g (A 2)=A 1 := hcommon _ hG2
      (htransport _ hr2 A ⟨0,rfl⟩)
      (htransport _ hr2 B ⟨0,(heq 0 (by decide)).symm⟩)
    exact (by decide : (0 : Fin 12)≠2) (A.injective (g.injective (hzero.trans htwo.symm)))

  /- Every ordered nonbacktracking two-edge path lies on a C12. -/
  have TC_all_two_paths_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
        ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y := by
    intro x v y hxv hvy hxy
    obtain ⟨C,hv,hx,hy⟩ := TC_turnSupport_of_clean_theta_two G hdeg hvt hmin htheta v
      x y hxv.symm hvy hxy
    obtain ⟨D,h0,h1,h2,_⟩ := TC_align_two_path hmin C hxv hvy hxy hx hv hy
    exact ⟨D,h0,h1,h2⟩

  /- Four distinct C12 supports at every vertex follow from theta2 coverage. -/

  have TC_third_neighbor_not_mem {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {w : V}
      (hw : G.Adj (C 1) w) (h0 : w≠C 0) (h2 : w≠C 2) : w∉Set.range C := by
    rintro ⟨i,hi⟩
    have hadj : (cycleGraph 12).Adj 1 i := (NF_copy_adj_iff hmin C 1 i).mp
      (by simpa [hi] using hw)
    have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i=0 ∨ i=2 := by decide
    rcases hfinite i hadj with rfl | rfl
    · exact h0 hi.symm
    · exact h2 hi.symm

  have TC_support_ne_map {V : Type} {G : SimpleGraph V} (g : G ≃g G)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
      Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
    intro he
    apply hne
    ext x
    constructor
    · rintro ⟨i,hi⟩
      have hgx : g x∈Set.range (g.toCopy.comp C) := ⟨i,congrArg g hi⟩
      rw [he] at hgx
      obtain ⟨j,hj⟩ := hgx
      exact ⟨j,g.injective hj⟩
    · rintro ⟨i,hi⟩
      have hgx : g x∈Set.range (g.toCopy.comp D) := ⟨i,congrArg g hi⟩
      rw [← he] at hgx
      obtain ⟨j,hj⟩ := hgx
      exact ⟨j,g.injective hj⟩

  /- There are at least four distinct C12 vertex supports through every vertex. -/
  have TC_four_supports_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
        v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
        Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
        Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D := by
    classical
    have hcover := TC_all_two_paths_of_clean_theta_two G hdeg hvt hmin htheta
    obtain ⟨A,B,hmem,heq⟩ := htheta
    have h02 : A 0≠A 2 := fun h => (by decide : (0 : Fin 12)≠2) (A.injective h)
    have hex : ∃ w, G.Adj (A 1) w ∧ w≠A 0 ∧ w≠A 2 := by
      by_contra hn
      have hsub : G.neighborFinset (A 1) ⊆ ({A 0,A 2} : Finset V) := by
        intro w hw
        have hw' : w=A 0 ∨ w=A 2 := by
          by_contra h
          have hh := not_or.mp h
          exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hw'
      have hle := Finset.card_le_card hsub
      have hc : (G.neighborFinset (A 1)).card=3 := hdeg (A 1)
      have hd : ({A 0,A 2} : Finset V).card=2 := by simp [h02]
      omega
    obtain ⟨w,hw,hw0,hw2⟩ := hex
    have hwA : w∉Set.range A := TC_third_neighbor_not_mem hmin A hw hw0 hw2
    have hwB : w∉Set.range B := TC_third_neighbor_not_mem hmin B
      (by rw [← heq 1 (by decide)]; exact hw)
      (by rw [← heq 0 (by decide)]; exact hw0)
      (by rw [← heq 2 (by decide)]; exact hw2)
    obtain ⟨C,hC0,hC1,hC2⟩ := hcover (A 0) (A 1) w (A.toHom.map_rel' (by decide)) hw hw0.symm
    obtain ⟨D,hD0,hD1,hD2⟩ := hcover (A 2) (A 1) w (A.toHom.map_rel' (by decide)) hw hw2.symm
    have h0D : A 0∉Set.range D := TC_third_neighbor_not_mem hmin D
      (by rw [hD1]; exact A.toHom.map_rel' (by decide))
      (by rw [hD0]; exact h02)
      (by rw [hD2]; exact hw0.symm)
    have hAB : Set.range A≠Set.range B := by
      intro he
      have hh : A 11∈Set.range B := he ▸ (show A 11∈Set.range A from ⟨11,rfl⟩)
      have hh' := (hmem 11).mp hh
      omega
    have hAC : Set.range A≠Set.range C := by intro he; exact hwA (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
    have hAD : Set.range A≠Set.range D := by intro he; exact hwA (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
    have hBC : Set.range B≠Set.range C := by intro he; exact hwB (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
    have hBD : Set.range B≠Set.range D := by intro he; exact hwB (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
    have hCD : Set.range C≠Set.range D := by
      intro he
      exact h0D (he ▸ (show A 0∈Set.range C from ⟨0,hC0⟩))
    intro v
    obtain ⟨g,hg⟩ := hvt (A 1) v
    refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,g.toCopy.comp D,
      ⟨1,hg⟩,⟨1,?_⟩,⟨1,?_⟩,⟨1,?_⟩,
      TC_support_ne_map g A B hAB,TC_support_ne_map g A C hAC,TC_support_ne_map g A D hAD,
      TC_support_ne_map g B C hBC,TC_support_ne_map g B D hBD,TC_support_ne_map g C D hCD⟩
    · change g (B 1)=v
      rw [← heq 1 (by decide),hg]
    · change g (C 1)=v
      rw [hC1,hg]
    · change g (D 1)=v
      rw [hD1,hg]
  have girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)
  exact ⟨TC_all_two_paths_of_clean_theta_two G hdeg hvt girth htheta,
    TC_four_supports_of_clean_theta_two G hdeg hvt girth htheta⟩

end ThetaTwoInline


namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2

open SimpleGraph Finset Function

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V),
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, v ∈ Set.range c) →
    (∀ (c d : (cycleGraph 12).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d) →
    (∀ v, G.degree v = 3) →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G


def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) → G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) →
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → A i=B i)) →
    cycleGraph 32 ⊑ G


def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬ ∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
    ((∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤3) ∧
        (∀ i : Fin 12, i.val≤3 → A i=B i)) ∨
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
        (∀ i : Fin 12, i.val≤5 → A i=B i)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G


def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    cycleGraph 32 ⊑ G


/-- Automorphism transport preserves membership in a displayed cycle support. -/
lemma mem_transport_iff {V : Type*} {G : SimpleGraph V} (g : G ≃g G)
    (c : (cycleGraph 12).Copy G) (v : V) :
    g v ∈ Set.range (g.toCopy.comp c) ↔ v ∈ Set.range c := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, g.injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- Two distinct supports at one vertex transport to two distinct supports everywhere. -/
lemma two_supports_everywhere {V : Type*} {G : SimpleGraph V}
    (transitive : ∀ x y, ∃ g : G ≃g G, g x = y)
    (v : V) (c d : (cycleGraph 12).Copy G)
    (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
    ∀ x : V, ∃ a b : (cycleGraph 12).Copy G,
      x ∈ Set.range a ∧ x ∈ Set.range b ∧ Set.range a ≠ Set.range b := by
  intro x
  obtain ⟨g, hg⟩ := transitive v x
  refine ⟨g.toCopy.comp c, g.toCopy.comp d, ?_, ?_, ?_⟩
  · rw [← hg]
    exact (mem_transport_iff g c v).mpr hc
  · rw [← hg]
    exact (mem_transport_iff g d v).mpr hd
  · intro he
    apply hne
    ext z
    rw [← mem_transport_iff g c z, ← mem_transport_iff g d z, he]



theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro hq1 htheta2 hthree hq4 V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
    hcover hcollar hoverlap heven hsize hpow hprime hinvol
  classical
  obtain ⟨x⟩ := hconn.nonempty
  have hcover' : ∀ v : V, ∃ c : (cycleGraph 12).Copy G, v ∈ Set.range c := by
    intro v
    obtain ⟨c, hc⟩ := hcover v
    exact ⟨c, 0, hc⟩
  by_cases hunique : ∀ (c d : (cycleGraph 12).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d
  · exact hq1 V G x hcover' hunique hdeg hodd h4 h6 h8 h10
  · push_neg at hunique
    obtain ⟨c, d, v, hc, hd, hne⟩ := hunique
    have hpairs := two_supports_everywhere htrans v c d hc hd hne
    by_cases htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
        v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
        Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e
    · by_cases hpath : ∀ c d : (cycleGraph 12).Copy G,
          c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d
      · have hc32 := hq4 V G hdeg hbip h4 h6 h8 h10 hpath htrans htriple
        exact ⟨5, by decide, by simpa using hc32⟩
      · have hfinish := hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath
        obtain ⟨l,hl,htheta⟩ := ThetaThreeInline.theta_extract_three G hdeg htrans
          hbip h4 h6 h8 h10 h16 hpath
        rcases hl with rfl | rfl | rfl
        · by_cases h3 : ∃ A B : (cycleGraph 12).Copy G,
              (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤3) ∧
              (∀ i : Fin 12, i.val≤3 → A i=B i)
          · exact hfinish (Or.inl h3)
          · by_cases h5 : ∃ A B : (cycleGraph 12).Copy G,
                (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
                (∀ i : Fin 12, i.val≤5 → A i=B i)
            · exact hfinish (Or.inr h5)
            · have hturn := (ThetaTwoInline.theta_two_rich_data G hdeg htrans hbip
                h4 h6 h8 h10 htheta).1
              have hc32 := htheta2 V G hdeg hbip h4 h6 h8 h10 h16 hturn htheta h3 h5
              exact ⟨5,by decide,by simpa using hc32⟩
        · exact hfinish (Or.inl htheta)
        · exact hfinish (Or.inr htheta)
    · have htwo : ∀ y : V, ∃ a b : (cycleGraph 12).Copy G,
          y ∈ Set.range a ∧ y ∈ Set.range b ∧ Set.range a ≠ Set.range b ∧
          ∀ e : (cycleGraph 12).Copy G, y ∈ Set.range e →
            Set.range e = Set.range a ∨ Set.range e = Set.range b := by
        intro y
        obtain ⟨a, b, ha, hb, hab⟩ := hpairs y
        refine ⟨a, b, ha, hb, hab, ?_⟩
        intro e he
        by_cases hea : Set.range e = Set.range a
        · exact Or.inl hea
        · right
          by_contra heb
          exact htriple ⟨y, a, b, e, ha, hb, he, hab,
            (fun h => hea h.symm), (fun h => heb h.symm)⟩
      have hc32 := UniformQ2Inline.uniform_two_preserved V G x hdeg htrans hbip h4 h6 h8 h10 htwo
      exact ⟨5, by decide, by simpa using hc32⟩


end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2

