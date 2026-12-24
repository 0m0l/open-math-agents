import OMAStatements.S_benzenoid_sombor_index_internal_vertices

-- Problem: Does packing hexagons more tightly always lower the Sombor index of a benzenoid?
-- Upstream: statements/benzenoid-sombor-index-internal-vertices.lean (declaration OMA.S_benzenoid_sombor_index_internal_vertices.main)
-- Credit: @SpicyTrading

/-!
The conjecture is false: a benzenoid system `H₁` with 8269 hexagons is a counterexample.

`8269 = 3 k ^ 2 + 3 k + 1` with `k = 52`, so the perfect hexagon `P` with 53 hexagons along each side has 8269 hexagons. It
has 16224 internal vertices, the largest possible number. `H₁` (`m1`) also has 8269 hexagons and has 16223 internal
vertices, one fewer. It is `P` with one more row of 52 hexagons along a side, and with small staircases cut off at the
six corners (10 + 10 + 10 + 10 + 6 + 6 = 52 hexagons). The staircases lower the number of edges between vertices of
degrees 2 and 3 from 624 to 582, and `SO(P) - SO(H₁) = 42 √13 - 107 √2 > 0` (about 0.11).

Proof outline.
1. The hexagons inside a cycle of the lattice form one connected piece (`inside_reachable`). An even number of the three
   edges at a vertex separates a set `K` of hexagons from its complement. So if `K` is finite, nonempty and cannot be
   left without crossing the cycle, then its boundary is the whole cycle (`Q_all`). Two disjoint such sets would have a
   union with an empty boundary.
2. A connected set of `h` hexagons that occupies `w₁`, `w₂`, `w₃` lines in the three directions has at most
   `2 h + 1 - (w₁ + w₂ + w₃)` internal vertices (`rows`, `lines`), and `12 h ≤ (w₁ + w₂ + w₃) ^ 2 + 3` (`area_arith`).
   For `h = 8269` and at least 16224 internal vertices both are equalities, and the set is a translate of `P` (`perfect`).
3. So the only candidate for `H₂` is `P`, and `SO(P) > SO(H₁)` (`SO_lt`). Both Sombor indices come from the numbers of
   edges of the types (2, 2), (2, 3), (3, 3), which the kernel counts (`SO_cells`, `cnt`): 6, 624, 24492 for `P` and
   28, 582, 24513 for `H₁`.
4. `H₁` is a benzenoid system: `codes` lists the 632 vertices of its boundary cycle (`exists_boundary`, `exists_H1`).
-/

namespace SomborBenzenoid

open OMA.S_benzenoid_sombor_index_internal_vertices

/-! ### The edges of the lattice and the two hexagons at each edge -/

/-- The three kinds of edges: from `(x, y, true)` to `(x, y, false)`, `(x - 1, y, false)`, `(x, y - 1, false)`. -/
def E (i : Fin 3) (x y : ℤ) : Sym2 Vertex :=
  match i with
  | 0 => s((x, y, true), (x, y, false))
  | 1 => s((x, y, true), (x - 1, y, false))
  | 2 => s((x, y, true), (x, y - 1, false))

/-- The first hexagon at an edge. -/
def cA (i : Fin 3) (x y : ℤ) : Hexagon :=
  match i with
  | 0 => (x + 1, y)
  | 1 => (x, y)
  | 2 => (x, y)

/-- The second hexagon at an edge. -/
def cB (i : Fin 3) (x y : ℤ) : Hexagon :=
  match i with
  | 0 => (x, y + 1)
  | 1 => (x, y + 1)
  | 2 => (x + 1, y)

lemma adj_ff (a b c d : ℤ) : ¬ lattice.Adj (a, b, false) (c, d, false) := by simp [lattice]

lemma adj_tt (a b c d : ℤ) : ¬ lattice.Adj (a, b, true) (c, d, true) := by simp [lattice]

lemma adj_tf (a b c d : ℤ) : lattice.Adj (a, b, true) (c, d, false) ↔
    ((c = a ∧ d = b) ∨ (c = a - 1 ∧ d = b) ∨ (c = a ∧ d = b - 1)) := by simp [lattice]

lemma E_mem (i : Fin 3) (x y : ℤ) : E i x y ∈ lattice.edgeSet := by
  fin_cases i <;> simp [E, adj_tf]

lemma exists_E {e : Sym2 Vertex} (he : e ∈ lattice.edgeSet) : ∃ i x y, e = E i x y := by
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨a, b, s⟩ := u
    obtain ⟨c, d, t⟩ := w
    rw [SimpleGraph.mem_edgeSet] at he
    cases s <;> cases t
    · exact absurd he (adj_ff _ _ _ _)
    · rcases (adj_tf _ _ _ _).1 he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, _, _, Sym2.eq_swap⟩
      · exact ⟨1, _, _, Sym2.eq_swap⟩
      · exact ⟨2, _, _, Sym2.eq_swap⟩
    · rcases (adj_tf _ _ _ _).1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, _, _, rfl⟩
      · exact ⟨1, _, _, rfl⟩
      · exact ⟨2, _, _, rfl⟩
    · exact absurd he (adj_tt _ _ _ _)

lemma E_inj {i j : Fin 3} {x y x' y' : ℤ} (h : E i x y = E j x' y') : i = j ∧ x = x' ∧ y = y' := by
  fin_cases i <;> fin_cases j <;> simp [E] at h ⊢ <;> omega

lemma mem_cornersT (a b x y : ℤ) : (a, b, true) ∈ corners (x, y) ↔
    ((a = x ∧ b = y) ∨ (a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y - 1)) := by simp [corners]

lemma mem_cornersF (a b x y : ℤ) : (a, b, false) ∈ corners (x, y) ↔
    ((a = x - 1 ∧ b = y) ∨ (a = x - 1 ∧ b = y - 1) ∨ (a = x ∧ b = y - 1)) := by simp [corners]

lemma E_mem_sides (i : Fin 3) (x y : ℤ) (c : Hexagon) : E i x y ∈ sides c ↔ c = cA i x y ∨ c = cB i x y := by
  obtain ⟨p, q⟩ := c
  have h : E i x y ∈ sides (p, q) ↔ ∀ v ∈ E i x y, v ∈ corners (p, q) :=
    ⟨fun h => h.2, fun h => ⟨E_mem i x y, h⟩⟩
  rw [h]
  fin_cases i <;>
    simp only [E, cA, cB, Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_cornersT, mem_cornersF, Prod.mk.injEq] <;>
    omega

lemma cA_ne_cB (i : Fin 3) (x y : ℤ) : cA i x y ≠ cB i x y := by
  fin_cases i <;> simp [cA, cB]

/-! ### The boundary of a set of hexagons -/

/-- `Q K e`: the edge `e` separates a hexagon in `K` from a hexagon outside `K`. -/
def Q (K : Set Hexagon) (e : Sym2 Vertex) : Prop := ∃ c ∈ K, ∃ d, d ∉ K ∧ e ∈ sides c ∧ e ∈ sides d

lemma Q_E (K : Set Hexagon) (i : Fin 3) (x y : ℤ) :
    Q K (E i x y) ↔ (cA i x y ∈ K ∧ cB i x y ∉ K) ∨ (cB i x y ∈ K ∧ cA i x y ∉ K) := by
  constructor
  · rintro ⟨c, hc, d, hd, h1, h2⟩
    rw [E_mem_sides] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> tauto
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, h1, _, h2, (E_mem_sides _ _ _ _).2 (.inl rfl), (E_mem_sides _ _ _ _).2 (.inr rfl)⟩
    · exact ⟨_, h1, _, h2, (E_mem_sides _ _ _ _).2 (.inr rfl), (E_mem_sides _ _ _ _).2 (.inl rfl)⟩

section cycle

variable {v₀ : Vertex} (C : lattice.Walk v₀ v₀)

/-- `K` is closed under steps that do not cross `C`. -/
def Closed (K : Set Hexagon) : Prop := ∀ c ∈ K, ∀ d, (step C).Adj c d → d ∈ K

variable {C}

lemma step_adj {c d : Hexagon} : (step C).Adj c d ↔ c ≠ d ∧ ∃ e, e ∈ sides c ∧ e ∈ sides d ∧ e ∉ C.edges := by
  unfold step
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩⟩
    · exact ⟨h, e, h1, h2, h3⟩
    · exact ⟨h, e, h2, h1, h3⟩
  · rintro ⟨h, e, h1, h2, h3⟩
    exact ⟨h, .inl ⟨e, h1, h2, h3⟩⟩

lemma Closed.edge {K : Set Hexagon} (hK : Closed C K) {e : Sym2 Vertex} (h : Q K e) : e ∈ C.edges := by
  obtain ⟨c, hc, d, hd, h1, h2⟩ := h
  by_contra h3
  exact hd (hK c hc d (step_adj.2 ⟨fun h => hd (h ▸ hc), e, h1, h2, h3⟩))

/-- A cycle has at most two edges at a vertex. -/
lemma not_three (hC : C.IsCycle) {v a b c : Vertex} (ha : s(v, a) ∈ C.edges) (hb : s(v, b) ∈ C.edges)
    (hc : s(v, c) ∈ C.edges) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hv : v ∈ C.support := C.fst_mem_support_of_mem_edges ha
  have h2 := hC.ncard_neighborSet_toSubgraph_eq_two hv
  have hsub : ({a, b, c} : Set Vertex) ⊆ C.toSubgraph.neighborSet v := by
    rintro w (rfl | rfl | rfl) <;>
      simpa [SimpleGraph.Subgraph.mem_neighborSet, ← SimpleGraph.Subgraph.mem_edgeSet] using by assumption
  have h3 := Set.ncard_le_ncard hsub (Set.finite_of_ncard_ne_zero (by omega))
  rw [Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h3
  omega

/-- Three hexagons meet at a vertex, so an even number of its three edges is on the boundary of `K`. -/
lemma parity {a b c q0 q1 q2 m0 m1 m2 : Prop} (e0 : q0 ↔ (b ∧ ¬ c) ∨ (c ∧ ¬ b)) (e1 : q1 ↔ (a ∧ ¬ c) ∨ (c ∧ ¬ a))
    (e2 : q2 ↔ (a ∧ ¬ b) ∨ (b ∧ ¬ a)) (n0 : q0 → m0) (n1 : q1 → m1) (n2 : q2 → m2) (n3 : m0 → m1 → m2 → False) :
    ((q0 → m1 → q1) ∧ (q0 → m2 → q2)) ∧ ((q1 → m0 → q0) ∧ (q1 → m2 → q2)) ∧ ((q2 → m0 → q0) ∧ (q2 → m1 → q1)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp only [ha, hb, hc, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or,
      and_self, or_self, iff_true, iff_false] at e0 e1 e2 <;> tauto

/-- At a vertex of the cycle, if one edge of the cycle is on the boundary of `K` then so is the other. -/
lemma Q_local (hC : C.IsCycle) {K : Set Hexagon} (hK : Closed C K) {v a b : Vertex} (ha : s(v, a) ∈ C.edges)
    (hb : s(v, b) ∈ C.edges) (h : Q K s(v, a)) : Q K s(v, b) := by
  obtain ⟨x, y, s⟩ := v
  cases s with
  | true =>
    have e0 := Q_E K 0 x y
    have e1 := Q_E K 1 x y
    have e2 := Q_E K 2 x y
    have key : ∀ w, s((x, y, true), w) ∈ C.edges → w = (x, y, false) ∨ w = (x - 1, y, false) ∨ w = (x, y - 1, false) := by
      rintro ⟨p, q, t⟩ hw
      have := C.adj_of_mem_edges hw
      cases t
      · rw [adj_tf] at this; simpa using this
      · exact absurd this (adj_tt _ _ _ _)
    have n0 : Q K s((x, y, true), (x, y, false)) → s((x, y, true), (x, y, false)) ∈ C.edges := hK.edge
    have n1 : Q K s((x, y, true), (x - 1, y, false)) → s((x, y, true), (x - 1, y, false)) ∈ C.edges := hK.edge
    have n2 : Q K s((x, y, true), (x, y - 1, false)) → s((x, y, true), (x, y - 1, false)) ∈ C.edges := hK.edge
    have n3 := @not_three _ _ hC (x, y, true) (x, y, false) (x - 1, y, false) (x, y - 1, false)
    simp only [E, cA, cB] at e0 e1 e2
    have d1 : ((x, y, false) : Vertex) ≠ (x - 1, y, false) := by simp only [ne_eq, Prod.mk.injEq]; omega
    have d2 : ((x, y, false) : Vertex) ≠ (x, y - 1, false) := by simp only [ne_eq, Prod.mk.injEq]; omega
    have d3 : ((x - 1, y, false) : Vertex) ≠ (x, y - 1, false) := by simp only [ne_eq, Prod.mk.injEq]; omega
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, ⟨p5, p6⟩⟩ := parity e0 e1 e2 n0 n1 n2 fun h1 h2 h3 => n3 h1 h2 h3 d1 d2 d3
    rcases key a ha with rfl | rfl | rfl <;> rcases key b hb with rfl | rfl | rfl
    · exact h
    · exact p1 h hb
    · exact p2 h hb
    · exact p3 h hb
    · exact h
    · exact p4 h hb
    · exact p5 h hb
    · exact p6 h hb
    · exact h
  | false =>
    have e0 := Q_E K 0 x y
    have e1 := Q_E K 1 (x + 1) y
    have e2 := Q_E K 2 x (y + 1)
    have key : ∀ w, s((x, y, false), w) ∈ C.edges → w = (x, y, true) ∨ w = (x + 1, y, true) ∨ w = (x, y + 1, true) := by
      rintro ⟨p, q, t⟩ hw
      have := C.adj_of_mem_edges hw
      cases t
      · exact absurd this (adj_ff _ _ _ _)
      · have := (adj_tf _ _ _ _).1 this.symm
        simp only [Prod.mk.injEq, and_true]
        omega
    simp only [E, cA, cB, add_sub_cancel_right] at e0 e1 e2
    rw [Sym2.eq_swap, or_comm] at e0 e1 e2
    have n0 : Q K s((x, y, false), (x, y, true)) → s((x, y, false), (x, y, true)) ∈ C.edges := hK.edge
    have n1 : Q K s((x, y, false), (x + 1, y, true)) → s((x, y, false), (x + 1, y, true)) ∈ C.edges := hK.edge
    have n2 : Q K s((x, y, false), (x, y + 1, true)) → s((x, y, false), (x, y + 1, true)) ∈ C.edges := hK.edge
    have n3 := @not_three _ _ hC (x, y, false) (x, y, true) (x + 1, y, true) (x, y + 1, true)
    have d1 : ((x, y, true) : Vertex) ≠ (x + 1, y, true) := by simp only [ne_eq, Prod.mk.injEq]; omega
    have d2 : ((x, y, true) : Vertex) ≠ (x, y + 1, true) := by simp only [ne_eq, Prod.mk.injEq]; omega
    have d3 : ((x + 1, y, true) : Vertex) ≠ (x, y + 1, true) := by simp only [ne_eq, Prod.mk.injEq]; omega
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, ⟨p5, p6⟩⟩ := parity e0 e1 e2 n0 n1 n2 fun h1 h2 h3 => n3 h1 h2 h3 d1 d2 d3
    rcases key a ha with rfl | rfl | rfl <;> rcases key b hb with rfl | rfl | rfl
    · exact h
    · exact p1 h hb
    · exact p2 h hb
    · exact p3 h hb
    · exact h
    · exact p4 h hb
    · exact p5 h hb
    · exact p6 h hb
    · exact h

/-- If a finite nonempty set of hexagons is closed under steps that do not cross the cycle, then every edge of the
cycle is on its boundary. -/
lemma Q_all (hC : C.IsCycle) {K : Set Hexagon} (hK : Closed C K) (hf : K.Finite) (hn : K.Nonempty) {e : Sym2 Vertex}
    (he : e ∈ C.edges) : Q K e := by
  -- some edge is on the boundary
  obtain ⟨m, hm, hmax⟩ := hf.exists_maximalFor Prod.fst K hn
  obtain ⟨p, q⟩ := m
  have h0 : Q K (E 2 p q) := by
    rw [Q_E]
    refine .inl ⟨hm, fun h => ?_⟩
    have := hmax h (by simp [cB])
    simp [cB] at this
  have h0C := hK.edge h0
  simp only [E] at h0 h0C
  -- propagate along the cycle
  have prop : ∀ {u w : Vertex} (W : lattice.Walk u w), (∀ e ∈ W.edges, e ∈ C.edges) →
      (∀ b, s(u, b) ∈ C.edges → Q K s(u, b)) → ∀ b, s(w, b) ∈ C.edges → Q K s(w, b) := by
    intro u w W
    induction W with
    | nil => exact fun _ h => h
    | cons hadj W' ih =>
      intro h1 h2
      refine ih (fun e he => h1 e (by simp [he])) fun b hb => ?_
      have h3 := h1 _ (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self)
      have h4 := h2 _ h3
      rw [Sym2.eq_swap] at h3 h4
      exact Q_local hC hK h3 hb h4
  induction e using Sym2.ind with
  | _ a b =>
    have hu : ((p, q, true) : Vertex) ∈ C.support := C.fst_mem_support_of_mem_edges h0C
    have ha : a ∈ C.support := C.fst_mem_support_of_mem_edges he
    have ha' : a ∈ (C.rotate _ hu).support := by
      rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact ha
    refine prop ((C.rotate _ hu).takeUntil a ha') (fun e he => ?_) (fun b hb => Q_local hC hK h0C hb h0) b he
    exact (C.rotate_edges _ hu).mem_iff.1 (SimpleGraph.Walk.edges_takeUntil_subset_edges _ _ he)

lemma closed_comp (a : Hexagon) : Closed C {d | (step C).Reachable a d} :=
  fun _ hc _ hd => SimpleGraph.Reachable.trans hc hd.reachable

/-- The hexagons inside a cycle form one connected piece. -/
lemma inside_reachable (hC : C.IsCycle) {a b : Hexagon} (ha : Inside C a) (hb : Inside C b) :
    (step C).Reachable a b := by
  by_contra hab
  have hne : C.edges ≠ [] := by
    have := hC.three_le_length
    rw [← C.length_edges] at this
    intro h; simp [h] at this
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 := Q_all hC (closed_comp a) ha ⟨a, SimpleGraph.Reachable.refl _⟩ he
  have h2 := Q_all hC (closed_comp b) hb ⟨b, SimpleGraph.Reachable.refl _⟩ he
  have h3 := Q_all hC (K := {d | (step C).Reachable a d} ∪ {d | (step C).Reachable b d})
    (fun c hc d hd => hc.imp (fun h => closed_comp a c h d hd) (fun h => closed_comp b c h d hd))
    (Set.Finite.union ha hb) ⟨a, .inl (SimpleGraph.Reachable.refl _)⟩ he
  obtain ⟨i, x, y, rfl⟩ := exists_E (C.edges_subset_edgeSet he)
  have hdis : ∀ d, (step C).Reachable a d → ¬ (step C).Reachable b d := fun d h1 h2 => hab (h1.trans h2.symm)
  have hA := hdis (cA i x y)
  have hB := hdis (cB i x y)
  rw [Q_E] at h1 h2 h3
  simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2 h3
  tauto

/-- The hexagons of the graph on or inside a cycle are the hexagons inside the cycle. -/
lemma hexagons_onOrInside : hexagons (onOrInside C) = {c | Inside C c} := by
  have hs : ∀ e : Sym2 Vertex, e ∈ (onOrInside C).edgeSet ↔ e ∈ C.edges ∨ ∃ c, Inside C c ∧ e ∈ sides c := by
    intro e
    induction e using Sym2.ind with
    | _ a b => rfl
  ext c
  constructor
  · intro h
    by_contra hc
    have hall : ∀ e ∈ sides c, e ∈ C.edges := by
      intro e he
      rcases (hs e).1 (h he) with h1 | ⟨d, hd, h1⟩
      · exact h1
      · by_contra h2
        apply hc
        by_cases hcd : d = c
        · exact hcd ▸ hd
        · have : (step C).Reachable d c := (step_adj.2 ⟨hcd, e, h1, he, h2⟩).reachable
          exact hd.subset fun x hx => this.trans hx
    apply hc
    refine (Set.finite_singleton c).subset ?_
    rintro d ⟨W⟩
    cases W with
    | nil => rfl
    | cons h' _ =>
      obtain ⟨_, e, he, _, h3⟩ := step_adj.1 h'
      exact absurd (hall e he) h3
  · intro hc e he
    exact (hs e).2 (.inr ⟨c, hc, he⟩)

end cycle

/-- Neighbouring hexagons. -/
def Nbr (c d : Hexagon) : Prop :=
  (d.1 = c.1 + 1 ∧ d.2 = c.2) ∨ (d.1 = c.1 - 1 ∧ d.2 = c.2) ∨ (d.1 = c.1 ∧ d.2 = c.2 + 1) ∨
  (d.1 = c.1 ∧ d.2 = c.2 - 1) ∨ (d.1 = c.1 + 1 ∧ d.2 = c.2 - 1) ∨ (d.1 = c.1 - 1 ∧ d.2 = c.2 + 1)

lemma nbr_of_sides {e : Sym2 Vertex} {c d : Hexagon} (hcd : c ≠ d) (hc : e ∈ sides c) (hd : e ∈ sides d) :
    Nbr c d := by
  obtain ⟨i, x, y, rfl⟩ := exists_E hc.1
  rw [E_mem_sides] at hc hd
  unfold Nbr
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd rfl hcd
  · fin_cases i <;> simp [cA, cB]
  · fin_cases i <;> simp [cA, cB]
  · exact absurd rfl hcd

/-- `S` cannot be cut into two nonempty parts without neighbouring hexagons in different parts. -/
def Conn (S : Set Hexagon) : Prop := ∀ p : Hexagon → Prop, (∃ a ∈ S, p a) → (∃ b ∈ S, ¬ p b) →
  ∃ a ∈ S, ∃ b ∈ S, p a ∧ ¬ p b ∧ Nbr a b

/-- A benzenoid system with at least one hexagon, described by its set of hexagons. -/
theorem benzenoid_hexagons {G : lattice.Subgraph} (hG : IsBenzenoid G) (hne : (hexagons G).Nonempty) :
    (hexagons G).Finite ∧ Conn (hexagons G) ∧ ∀ e, e ∈ G.edgeSet ↔ ∃ c ∈ hexagons G, e ∈ sides c := by
  obtain ⟨v, C, hC, rfl⟩ := hG
  rw [hexagons_onOrInside] at hne ⊢
  obtain ⟨a₀, ha₀⟩ := hne
  have hS : ∀ b, Inside C b → (step C).Reachable a₀ b := fun b hb => inside_reachable hC ha₀ hb
  have hS' : ∀ a b, Inside C a → (step C).Reachable a b → Inside C b := fun a b ha h => ha.subset fun x hx => h.trans hx
  refine ⟨ha₀.subset fun b hb => hS b hb, ?_, ?_⟩
  · rintro p ⟨a, ha, hpa⟩ ⟨b, hb, hpb⟩
    obtain ⟨W⟩ := inside_reachable hC ha hb
    clear hS ha₀ hC
    induction W with
    | nil => exact absurd hpa hpb
    | @cons u m w h W ih =>
      have hm : Inside C m := hS' u m ha h.reachable
      by_cases hpm : p m
      · exact ih hm hpm hb hpb
      · obtain ⟨h1, e, h2, h3, _⟩ := step_adj.1 h
        exact ⟨u, ha, m, hm, hpa, hpm, nbr_of_sides h1 h2 h3⟩
  · intro e
    constructor
    · intro he
      have : e ∈ C.edges ∨ ∃ c, Inside C c ∧ e ∈ sides c := by
        induction e using Sym2.ind with
        | _ a b => exact he
      rcases this with h | h
      · obtain ⟨c, hc, d, _, h1, _⟩ := Q_all hC (closed_comp a₀) ha₀ ⟨a₀, SimpleGraph.Reachable.refl _⟩ h
        exact ⟨c, hS' a₀ c ha₀ hc, h1⟩
      · exact h
    · rintro ⟨c, hc, h⟩
      induction e using Sym2.ind with
      | _ a b => exact .inr ⟨c, hc, h⟩

/-! ### The largest number of internal vertices is reached by the perfect hexagon only -/

section extremal

variable (S : Finset (ℤ × ℤ))

/-- The vertices `(x, y, true)` with three hexagons in `S`, named by the hexagon `(x, y)`. -/
def up : Finset (ℤ × ℤ) := S.filter fun c => (c.1 + 1, c.2) ∈ S ∧ (c.1, c.2 + 1) ∈ S

/-- The vertices `(x - 1, y, false)` with three hexagons in `S`, named by the hexagon `(x, y)`. -/
def dn : Finset (ℤ × ℤ) := S.filter fun c => (c.1 - 1, c.2 + 1) ∈ S ∧ (c.1, c.2 + 1) ∈ S

/-- The hexagons in `S` whose neighbour `(x, y + 1)` is in `S`. -/
def P2 : Finset (ℤ × ℤ) := S.filter fun c => (c.1, c.2 + 1) ∈ S

/-- The hexagons in `S` whose neighbour `(x - 1, y + 1)` is in `S`. -/
def P3 : Finset (ℤ × ℤ) := S.filter fun c => (c.1 - 1, c.2 + 1) ∈ S

variable {S}

lemma mem_up {c : ℤ × ℤ} : c ∈ up S ↔ c ∈ S ∧ (c.1 + 1, c.2) ∈ S ∧ (c.1, c.2 + 1) ∈ S := by simp [up]
lemma mem_dn {c : ℤ × ℤ} : c ∈ dn S ↔ c ∈ S ∧ (c.1 - 1, c.2 + 1) ∈ S ∧ (c.1, c.2 + 1) ∈ S := by simp [dn]
lemma mem_P2 {c : ℤ × ℤ} : c ∈ P2 S ↔ c ∈ S ∧ (c.1, c.2 + 1) ∈ S := by simp [P2]
lemma mem_P3 {c : ℤ × ℤ} : c ∈ P3 S ↔ c ∈ S ∧ (c.1 - 1, c.2 + 1) ∈ S := by simp [P3]

/-- Between two consecutive occupied rows the hexagons form a zigzag path, and a path with at least one pair has more
pairs than triples. -/
lemma rows (hS : Conn (S : Set (ℤ × ℤ))) {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    ((up S).card : ℤ) + (dn S).card + (b.2 - a.2) ≤ (P2 S).card + (P3 S).card := by
  have h1 : up S ⊆ P2 S := fun c hc => by rw [mem_up] at hc; rw [mem_P2]; exact ⟨hc.1, hc.2.2⟩
  have h2 : dn S ⊆ P3 S := fun c hc => by rw [mem_dn] at hc; rw [mem_P3]; exact ⟨hc.1, hc.2.1⟩
  have h3 : Finset.Ico a.2 b.2 ⊆ ((P2 S \ up S) ∪ (P3 S \ dn S)).image Prod.snd := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    obtain ⟨c, hc, d, hd, h4, h5, h6⟩ := hS (fun c => c.2 ≤ t) ⟨a, ha, ht.1⟩ ⟨b, hb, by simpa using ht.2⟩
    simp only [Finset.mem_coe] at hc hd
    have hne : ((P2 S ∪ P3 S).filter fun c => c.2 = t).Nonempty := by
      refine ⟨c, ?_⟩
      rw [Finset.mem_filter, Finset.mem_union, mem_P2, mem_P3]
      obtain ⟨d1, d2⟩ := d
      obtain ⟨c1, c2⟩ := c
      simp only [Nbr] at h4 h5 h6 ⊢
      rcases h6 with h | h | h | h | h | h
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨.inl ⟨hc, hd⟩, by omega⟩
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨.inr ⟨hc, hd⟩, by omega⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ Prod.fst hne
    rw [Finset.mem_filter] at hm
    obtain ⟨hm1, hm2⟩ := hm
    rw [Finset.mem_image]
    refine ⟨m, ?_, hm2⟩
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases h7 : m ∈ P2 S
    · refine .inl ⟨h7, fun h8 => ?_⟩
      rw [mem_up] at h8
      have := hmax (m.1 + 1, m.2) (by
        rw [Finset.mem_filter, Finset.mem_union, mem_P3]
        exact ⟨.inr ⟨h8.2.1, by simpa using h8.2.2⟩, hm2⟩)
      simp at this
    · refine .inr ⟨(Finset.mem_union.1 hm1).resolve_left h7, fun h8 => h7 ?_⟩
      rw [mem_dn] at h8
      exact mem_P2.2 ⟨h8.1, h8.2.2⟩
  have h4 := Finset.card_le_card h3
  have h5 := Finset.card_image_le (s := (P2 S \ up S) ∪ (P3 S \ dn S)) (f := Prod.snd)
  have h6 := Finset.card_union_le (P2 S \ up S) (P3 S \ dn S)
  have h7 := Finset.card_sdiff_add_card_eq_card h1
  have h8 := Finset.card_sdiff_add_card_eq_card h2
  rw [Int.card_Ico] at h4
  omega

/-- A function that changes by at most one between neighbours takes all values between two of its values. -/
lemma between (hS : Conn (S : Set (ℤ × ℤ))) (f : ℤ × ℤ → ℤ) (hf : ∀ c d, Nbr c d → f d ≤ f c + 1) {a b : ℤ × ℤ}
    (ha : a ∈ S) (hb : b ∈ S) {t : ℤ} (h1 : f a ≤ t) (h2 : t ≤ f b) : ∃ c ∈ S, f c = t := by
  by_contra h
  push Not at h
  obtain ⟨c, hc, d, hd, h3, h4, h5⟩ := hS (fun c => f c < t) ⟨a, ha, lt_of_le_of_ne h1 (h a ha)⟩ ⟨b, hb, by simpa using h2⟩
  have := hf c d h5
  have := h d hd
  omega

/-- Every occupied line ends with a hexagon whose next neighbour on the line is not in `S`. -/
lemma lines (hS : Conn (S : Set (ℤ × ℤ))) (f : ℤ × ℤ → ℤ) (hf : ∀ c d, Nbr c d → f d ≤ f c + 1) (e : ℤ)
    (hfe : ∀ c, f (c.1 + e, c.2 + 1) = f c) {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    ((S.filter fun c => (c.1 + e, c.2 + 1) ∈ S).card : ℤ) + (f b - f a + 1) ≤ S.card := by
  have h3 : Finset.Icc (f a) (f b) ⊆ (S.filter fun c => ¬ (c.1 + e, c.2 + 1) ∈ S).image f := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨c, hc, hct⟩ := between hS f hf ha hb ht.1 ht.2
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (S.filter fun c => f c = t) Prod.snd
      ⟨c, by rw [Finset.mem_filter]; exact ⟨hc, hct⟩⟩
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_image]
    refine ⟨m, ?_, hm.2⟩
    rw [Finset.mem_filter]
    refine ⟨hm.1, fun h => ?_⟩
    have := hmax _ (by rw [Finset.mem_filter]; exact ⟨h, by rw [hfe]; exact hm.2⟩)
    simp at this
  have h4 := (Finset.card_le_card h3).trans Finset.card_image_le
  have h5 := Finset.card_filter_add_card_filter_not (s := S) fun c => (c.1 + e, c.2 + 1) ∈ S
  rw [Int.card_Icc] at h4
  omega

/-- The triangle `i + j < n`. -/
def tri (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 + p.2 < n

lemma mem_tri {n : ℕ} {p : ℕ × ℕ} : p ∈ tri n ↔ p.1 + p.2 < n := by
  simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma card_tri (n : ℕ) : 2 * (tri n).card = n * (n + 1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have h : tri (n + 1) = tri n ∪ Finset.HasAntidiagonal.antidiagonal n := by
      ext p
      simp only [Finset.mem_union, mem_tri, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    have hd : Disjoint (tri n) (Finset.HasAntidiagonal.antidiagonal n) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [mem_tri] at h1
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h2
      omega
    rw [h, Finset.card_union_of_disjoint hd, Finset.Nat.card_antidiagonal, mul_add, ih]
    ring

/-- The area inequality: equality forces three equal widths and two equal corners. -/
lemma area_arith {a b c i j : ℤ} (s0 : 0 ≤ a + b + c) (s1 : a + b + c ≤ 315) (s2 : i + j = a + b - c - 1)
    (s3 : 2 * 8269 ≤ 2 * (a * b) - i * (i + 1) - j * (j + 1)) : a - b = 0 ∧ b - c = 0 ∧ i - j = 0 ∧ a = 105 := by
  obtain rfl : c = a + b - 1 - i - j := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = a + b + (a + b - 1 - i - j) := ⟨_, rfl⟩
  have s4 : 2 * (a - b) ^ 2 + 2 * (b - (a + b - 1 - i - j)) ^ 2 + 2 * ((a + b - 1 - i - j) - a) ^ 2 + 3 * (i - j) ^ 2 +
      99225 ≤ s ^ 2 := by
    rw [hs]; linarith
  rw [← hs] at s0 s1
  have s5 : s ^ 2 ≤ 99225 := by nlinarith
  have w1 := sq_nonneg (a - b)
  have w2 := sq_nonneg (b - (a + b - 1 - i - j))
  have w3 := sq_nonneg ((a + b - 1 - i - j) - a)
  have w4 := sq_nonneg (i - j)
  have t1 : a - b = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) w1)
  have t2 : b - (a + b - 1 - i - j) = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) w2)
  have t3 : i - j = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) w4)
  have h1 : 99225 ≤ s ^ 2 := by linarith
  have h2 : 315 ≤ s := by nlinarith
  exact ⟨t1, t2, t3, by omega⟩

/-- A set of 8269 hexagons, connected and with at least 16224 internal vertices, is a perfect hexagon. -/
theorem perfect (hS : Conn (S : Set (ℤ × ℤ))) (hh : S.card = 8269) (hn : 16224 ≤ (up S).card + (dn S).card) :
    ∃ x₀ y₀ : ℤ, ∀ c : ℤ × ℤ, c ∈ S ↔ (x₀ ≤ c.1 ∧ c.1 ≤ x₀ + 104) ∧ (y₀ ≤ c.2 ∧ c.2 ≤ y₀ + 104) ∧
      (x₀ + y₀ + 52 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ x₀ + y₀ + 156) := by
  have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨xm, hxm, hxm'⟩ := Finset.exists_min_image S Prod.fst hne
  obtain ⟨xM, hxM, hxM'⟩ := Finset.exists_max_image S Prod.fst hne
  obtain ⟨ym, hym, hym'⟩ := Finset.exists_min_image S Prod.snd hne
  obtain ⟨yM, hyM, hyM'⟩ := Finset.exists_max_image S Prod.snd hne
  obtain ⟨zm, hzm, hzm'⟩ := Finset.exists_min_image S (fun c => c.1 + c.2) hne
  obtain ⟨zM, hzM, hzM'⟩ := Finset.exists_max_image S (fun c => c.1 + c.2) hne
  have r1 := rows hS hym hyM
  have r2 := lines hS Prod.fst (by unfold Nbr; intro c d h; omega) 0 (by simp) hxm hxM
  have r3 := lines hS (fun c => c.1 + c.2) (by unfold Nbr; intro c d h; omega) (-1)
    (by intro c; simp only; ring) hzm hzM
  have e2 : (S.filter fun c => (c.1 + 0, c.2 + 1) ∈ S) = P2 S := by simp [P2]
  have e3 : (S.filter fun c => (c.1 + -1, c.2 + 1) ∈ S) = P3 S := by simp [P3, sub_eq_add_neg]
  rw [e2] at r2
  rw [e3] at r3
  -- the two corners cut off by the lines `x + y = const`
  obtain ⟨j1, hj1⟩ : ∃ j : ℕ, (j : ℤ) = zm.1 + zm.2 - xm.1 - ym.2 :=
    ⟨(zm.1 + zm.2 - xm.1 - ym.2).toNat, Int.toNat_of_nonneg (by have := hxm' zm hzm; have := hym' zm hzm; omega)⟩
  obtain ⟨j2, hj2⟩ : ∃ j : ℕ, (j : ℤ) = xM.1 + yM.2 - zM.1 - zM.2 :=
    ⟨(xM.1 + yM.2 - zM.1 - zM.2).toNat, Int.toNat_of_nonneg (by have := hxM' zM hzM; have := hyM' zM hzM; omega)⟩
  have f1 := hzm' xm hxm
  have f2 := hyM' xm hxm
  have f3 := hzm' ym hym
  have f4 := hxM' ym hym
  have f5 := hzM' xM hxM
  have f6 := hym' xM hxM
  have f7 := hzM' yM hyM
  have f8 := hxm' yM hyM
  have f9 := hzm' zM hzM
  let T1 : Finset (ℤ × ℤ) := (tri j1).image fun p => (xm.1 + p.1, ym.2 + p.2)
  let T2 : Finset (ℤ × ℤ) := (tri j2).image fun p => (xM.1 - p.1, yM.2 - p.2)
  let B : Finset (ℤ × ℤ) := Finset.Icc xm.1 xM.1 ×ˢ Finset.Icc ym.2 yM.2
  have mT1 : ∀ c, c ∈ T1 ↔ xm.1 ≤ c.1 ∧ ym.2 ≤ c.2 ∧ c.1 + c.2 < zm.1 + zm.2 := by
    rintro ⟨x, y⟩
    simp only [T1, Finset.mem_image, mem_tri, Prod.mk.injEq]
    constructor
    · rintro ⟨p, h, rfl, rfl⟩; omega
    · rintro ⟨h1, h2, h3⟩
      exact ⟨((x - xm.1).toNat, (y - ym.2).toNat), by omega, by omega, by omega⟩
  have mT2 : ∀ c, c ∈ T2 ↔ c.1 ≤ xM.1 ∧ c.2 ≤ yM.2 ∧ zM.1 + zM.2 < c.1 + c.2 := by
    rintro ⟨x, y⟩
    simp only [T2, Finset.mem_image, mem_tri, Prod.mk.injEq]
    constructor
    · rintro ⟨p, h, rfl, rfl⟩; omega
    · rintro ⟨h1, h2, h3⟩
      exact ⟨((xM.1 - x).toNat, (yM.2 - y).toNat), by omega, by omega, by omega⟩
  have mB : ∀ c, c ∈ B ↔ (xm.1 ≤ c.1 ∧ c.1 ≤ xM.1) ∧ (ym.2 ≤ c.2 ∧ c.2 ≤ yM.2) := by
    rintro ⟨x, y⟩
    simp [B]
  have c1 : T1.card = (tri j1).card := Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h)
  have c2 : T2.card = (tri j2).card := Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h)
  have cB : (B.card : ℤ) = (xM.1 - xm.1 + 1) * (yM.2 - ym.2 + 1) := by
    simp only [B, Finset.card_product, Int.card_Icc, Nat.cast_mul]
    rw [Int.toNat_of_nonneg (by have := hxm' xM hxM; omega), Int.toNat_of_nonneg (by have := hym' yM hyM; omega)]
    ring
  have hT : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [mT1] at h1
    rw [mT2] at h2
    omega
  have hTB : T1 ∪ T2 ⊆ B := by
    intro c hc
    rw [Finset.mem_union, mT1, mT2] at hc
    rw [mB]
    omega
  have hSB : S ⊆ B \ (T1 ∪ T2) := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_union, mT1, mT2, mB]
    have := hxm' c hc
    have := hxM' c hc
    have := hym' c hc
    have := hyM' c hc
    have := hzm' c hc
    have := hzM' c hc
    omega
  have k1 := Finset.card_le_card hSB
  have k2 := Finset.card_sdiff_add_card_eq_card hTB
  rw [Finset.card_union_of_disjoint hT, c1, c2] at k2
  have k3 := card_tri j1
  have k4 := card_tri j2
  zify at k1 k2 k3 k4 hh hn
  -- the area inequality
  obtain ⟨a, haa⟩ : ∃ a, a = xM.1 - xm.1 + 1 := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = yM.2 - ym.2 + 1 := ⟨_, rfl⟩
  obtain ⟨c, hcc⟩ : ∃ c, c = zM.1 + zM.2 - (zm.1 + zm.2) + 1 := ⟨_, rfl⟩
  have s1 : a + b + c ≤ 315 := by omega
  have s2 : (j1 : ℤ) + j2 = a + b - c - 1 := by omega
  have s3 : 2 * 8269 ≤ 2 * (a * b) - j1 * (j1 + 1) - j2 * (j2 + 1) := by
    rw [haa, hbb, ← cB]; linarith
  have s0 : 0 ≤ a + b + c := by
    have := hxm' xM hxM; have := hym' yM hyM; omega
  obtain ⟨t1, t2, t3, t4⟩ := area_arith s0 s1 s2 s3
  have t5 : (j1 : ℤ) = 52 := by omega
  have t6 : (j2 : ℤ) = 52 := by omega
  have hfull : S = B \ (T1 ∪ T2) := by
    refine Finset.eq_of_subset_of_card_le hSB ?_
    zify
    have : (B.card : ℤ) = 105 * 105 := by rw [cB, ← haa, ← hbb, t4, show b = 105 by omega]
    rw [t5] at k3
    rw [t6] at k4
    linarith
  refine ⟨xm.1, ym.2, fun c => ?_⟩
  rw [hfull, Finset.mem_sdiff, Finset.mem_union, mT1, mT2, mB]
  omega

end extremal

/-- `f 0 + … + f (n - 1)`, written so that the kernel evaluates it quickly. -/
def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k s => Nat.add s (f k)) n

lemma sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The hexagons of the counterexample. -/
def m1 (x y : ℕ) : Bool :=
  Nat.ble 1 x && (Nat.ble x 105 && (Nat.ble 1 y && (Nat.ble y 105 && (Nat.ble 54 (x + y) && (Nat.ble (x + y) 159 &&
  (Nat.ble x (y + 100) && (Nat.ble y (x + 100) && (Nat.ble 59 (2 * x + y) && (Nat.ble (2 * x + y) 260 &&
  (Nat.ble 58 (x + 2 * y) && Nat.ble (x + 2 * y) 261))))))))))

/-- The hexagons of the perfect hexagon. -/
def m0 (x y : ℕ) : Bool :=
  Nat.ble 1 x && (Nat.ble x 105 && (Nat.ble 1 y && (Nat.ble y 105 && (Nat.ble 54 (x + y) && Nat.ble (x + y) 158))))

def k22 (a b c d : Bool) : ℕ := bif a && b then 0 else bif a || b then (bif c || d then 0 else 1) else 0
def k23 (a b c d : Bool) : ℕ := bif a && b then 0 else bif a || b then (bif xor c d then 1 else 0) else 0
def k33 (a b c d : Bool) : ℕ := bif a && b then 1 else bif a || b then (bif c && d then 1 else 0) else 0

def cnt (m : ℕ → ℕ → Bool) (k : Bool → Bool → Bool → Bool → ℕ) : ℕ :=
  sumTo 107 fun x => sumTo 107 fun y =>
    Nat.add (Nat.add (k (m (x + 1) y) (m x (y + 1)) (m x y) (m (x + 1) (y + 1)))
      (k (m x y) (m x (y + 1)) (m (x + 1) y) (m (x - 1) (y + 1))))
      (k (m x y) (m (x + 1) y) (m x (y + 1)) (m (x + 1) (y - 1)))

set_option maxRecDepth 100000 in
theorem c1_card : (sumTo 107 fun x => sumTo 107 fun y => bif m1 x y then 1 else 0) = 8269 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1_22 : cnt m1 k22 = 28 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1_23 : cnt m1 k23 = 582 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1_33 : cnt m1 k33 = 24513 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c0_22 : cnt m0 k22 = 6 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c0_23 : cnt m0 k23 = 624 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c0_33 : cnt m0 k33 = 24492 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c1_int : (sumTo 107 fun x => sumTo 107 fun y => Nat.add (bif m1 x y && (m1 (x + 1) y && m1 x (y + 1)) then 1 else 0)
   (bif m1 x y && (m1 (x - 1) (y + 1) && m1 x (y + 1)) then 1 else 0)) = 16223 := by decide +kernel
/-! ### Internal vertices, degrees and the Sombor index in terms of the hexagons -/

lemma ncard_three {α : Type*} (S : Set α) {p q r : α} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    {c | c ∈ S ∧ (c = p ∨ c = q ∨ c = r)}.ncard = 3 ↔ p ∈ S ∧ q ∈ S ∧ r ∈ S := by
  have h : ({p, q, r} : Set α).ncard = 3 := Set.ncard_eq_three.2 ⟨p, q, r, h1, h2, h3, rfl⟩
  constructor
  · intro h4
    have h5 : {c | c ∈ S ∧ (c = p ∨ c = q ∨ c = r)} = {p, q, r} :=
      Set.eq_of_subset_of_ncard_le (fun c hc => hc.2) (by rw [h, h4]) (Set.toFinite _)
    have h6 : ∀ c ∈ ({p, q, r} : Set α), c ∈ S := fun c hc => by rw [← h5] at hc; exact hc.1
    exact ⟨h6 p (by simp), h6 q (by simp), h6 r (by simp)⟩
  · rintro ⟨hp, hq, hr⟩
    rw [← h]
    congr 1
    ext c
    constructor
    · exact fun hc => hc.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp, .inl rfl⟩
      · exact ⟨hq, .inr (.inl rfl)⟩
      · exact ⟨hr, .inr (.inr rfl)⟩

/-- The internal vertices, counted by hexagons. -/
lemma numInternal_eq (G : lattice.Subgraph) (S : Finset (ℤ × ℤ)) (hS : hexagons G = S) :
    numInternal G = (up S).card + (dn S).card := by
  have h : {v : Vertex | {c ∈ hexagons G | v ∈ corners c}.ncard = 3} =
      (((up S).image fun c => ((c.1, c.2, true) : Vertex)) ∪ ((dn S).image fun c => ((c.1 - 1, c.2, false) : Vertex)) :
        Finset Vertex) := by
    ext ⟨x, y, s⟩
    rw [Set.mem_ofPred_eq, hS]
    cases s with
    | true =>
      have e : {c : Hexagon | c ∈ (S : Set (ℤ × ℤ)) ∧ ((x, y, true) : Vertex) ∈ corners c} =
          {c | c ∈ (S : Set (ℤ × ℤ)) ∧ (c = (x, y) ∨ c = (x + 1, y) ∨ c = (x, y + 1))} := by
        ext ⟨p, q⟩
        simp only [Set.mem_ofPred_eq, mem_cornersT, Prod.mk.injEq]
        refine and_congr_right fun _ => ?_
        omega
      rw [e, ncard_three _ (by simp) (by simp) (by simp)]
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe, mem_up, mem_dn,
        Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact .inl ⟨x, y, ⟨h1, h2, h3⟩, by simp⟩
      · rintro (⟨a, b, ⟨h1, h2, h3⟩, rfl, rfl, _⟩ | ⟨a, b, _, _, _, h⟩)
        · exact ⟨h1, h2, h3⟩
        · exact absurd h (by simp)
    | false =>
      have e : {c : Hexagon | c ∈ (S : Set (ℤ × ℤ)) ∧ ((x, y, false) : Vertex) ∈ corners c} =
          {c | c ∈ (S : Set (ℤ × ℤ)) ∧ (c = (x + 1, y) ∨ c = (x, y + 1) ∨ c = (x + 1, y + 1))} := by
        ext ⟨p, q⟩
        simp only [Set.mem_ofPred_eq, mem_cornersF, Prod.mk.injEq]
        refine and_congr_right fun _ => ?_
        omega
      rw [e, ncard_three _ (by simp) (by simp) (by simp)]
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe, mem_up, mem_dn,
        Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact .inr ⟨x + 1, y, ⟨h1, by simpa using h2, h3⟩, by simp⟩
      · rintro (⟨a, b, _, _, _, h⟩ | ⟨a, b, ⟨h1, h2, h3⟩, h4, rfl, _⟩)
        · exact absurd h (by simp)
        · obtain rfl : a = x + 1 := by omega
          exact ⟨h1, by simpa using h2, h3⟩
  unfold numInternal
  rw [h, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective]
  · rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h
  · rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h
  · rw [Finset.disjoint_left]
    rintro v h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, h⟩ := h2
    simp at h

lemma ncard_cases {α : Type*} {p q r : α} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) (a b c : Prop) [Decidable a]
    [Decidable b] [Decidable c] : {w | (w = p ∧ a) ∨ (w = q ∧ b) ∨ (w = r ∧ c)}.ncard =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  have e3 : ({p, q, r} : Set α).ncard = 3 := Set.ncard_eq_three.2 ⟨p, q, r, h1, h2, h3, rfl⟩
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp only [ha, hb, hc, and_true, and_false, or_false,
    false_or, if_true, if_false]
  · exact e3
  · exact Set.ncard_pair h1
  · exact Set.ncard_pair h2
  · exact Set.ncard_singleton _
  · exact Set.ncard_pair h3
  · exact Set.ncard_singleton _
  · exact Set.ncard_singleton _
  · exact Set.ncard_empty _

open Classical in
/-- The degree of a vertex at which the hexagons `a`, `b`, `c` meet: each pair of them has a common side there. -/
noncomputable def dg (a b c : Prop) : ℕ :=
  (if b ∨ c then 1 else 0) + (if a ∨ c then 1 else 0) + (if a ∨ b then 1 else 0)

section
variable {G : lattice.Subgraph} {S : Set Hexagon}
  (hG : ∀ e, e ∈ G.edgeSet ↔ ∃ c ∈ S, e ∈ sides c)
include hG

lemma mem_G (i : Fin 3) (x y : ℤ) : E i x y ∈ G.edgeSet ↔ (cA i x y ∈ S ∨ cB i x y ∈ S) := by
  rw [hG]
  constructor
  · rintro ⟨c, hc, h⟩
    rcases (E_mem_sides _ _ _ _).1 h with rfl | rfl
    · exact .inl hc
    · exact .inr hc
  · rintro (h | h)
    · exact ⟨_, h, (E_mem_sides _ _ _ _).2 (.inl rfl)⟩
    · exact ⟨_, h, (E_mem_sides _ _ _ _).2 (.inr rfl)⟩

lemma deg_true (x y : ℤ) : deg G (x, y, true) = dg ((x, y) ∈ S) ((x + 1, y) ∈ S) ((x, y + 1) ∈ S) := by
  have h : G.neighborSet (x, y, true) = {w | (w = ((x, y, false) : Vertex) ∧ ((x + 1, y) ∈ S ∨ (x, y + 1) ∈ S)) ∨
      (w = ((x - 1, y, false) : Vertex) ∧ ((x, y) ∈ S ∨ (x, y + 1) ∈ S)) ∨
      (w = ((x, y - 1, false) : Vertex) ∧ ((x, y) ∈ S ∨ (x + 1, y) ∈ S))} := by
    have e0 := mem_G hG 0 x y
    have e1 := mem_G hG 1 x y
    have e2 := mem_G hG 2 x y
    simp only [E, cA, cB, SimpleGraph.Subgraph.mem_edgeSet] at e0 e1 e2
    ext ⟨a, b, s⟩
    rw [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_ofPred_eq, ← e0, ← e1, ← e2]
    constructor
    · intro h
      have h' := h.adj_sub
      cases s with
      | true => exact absurd h' (adj_tt _ _ _ _)
      | false =>
        rcases (adj_tf _ _ _ _).1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, h⟩
        · exact .inr (.inl ⟨rfl, h⟩)
        · exact .inr (.inr ⟨rfl, h⟩)
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h] <;> exact h'
  classical
  unfold deg dg
  rw [h, ncard_cases (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega)]

lemma deg_false (x y : ℤ) : deg G (x, y, false) = dg ((x + 1, y + 1) ∈ S) ((x, y + 1) ∈ S) ((x + 1, y) ∈ S) := by
  have h : G.neighborSet (x, y, false) = {w | (w = ((x, y, true) : Vertex) ∧ ((x, y + 1) ∈ S ∨ (x + 1, y) ∈ S)) ∨
      (w = ((x + 1, y, true) : Vertex) ∧ ((x + 1, y + 1) ∈ S ∨ (x + 1, y) ∈ S)) ∨
      (w = ((x, y + 1, true) : Vertex) ∧ ((x + 1, y + 1) ∈ S ∨ (x, y + 1) ∈ S))} := by
    have e0 := mem_G hG 0 x y
    have e1 := mem_G hG 1 (x + 1) y
    have e2 := mem_G hG 2 x (y + 1)
    simp only [E, cA, cB, add_sub_cancel_right] at e0 e1 e2
    rw [Sym2.eq_swap, SimpleGraph.Subgraph.mem_edgeSet, or_comm] at e0 e1 e2
    ext ⟨a, b, s⟩
    rw [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_ofPred_eq, ← e0, ← e1, ← e2]
    constructor
    · intro h
      have h' := h.adj_sub
      cases s with
      | false => exact absurd h' (adj_ff _ _ _ _)
      | true =>
        rcases (adj_tf _ _ _ _).1 h'.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, h⟩
        · exact .inr (.inl ⟨by simp, by simpa using h⟩)
        · exact .inr (.inr ⟨by simp, by simpa using h⟩)
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h] <;> exact h'
  classical
  unfold deg dg
  rw [h, ncard_cases (by simp) (by simp) (by simp)]

/-- The third hexagon at the end `(x, y, true)` of an edge. -/
def cC (i : Fin 3) (x y : ℤ) : Hexagon :=
  match i with
  | 0 => (x, y)
  | 1 => (x + 1, y)
  | 2 => (x, y + 1)

/-- The third hexagon at the other end of an edge. -/
def cD (i : Fin 3) (x y : ℤ) : Hexagon :=
  match i with
  | 0 => (x + 1, y + 1)
  | 1 => (x - 1, y + 1)
  | 2 => (x + 1, y - 1)

omit hG in
/-- The contribution of an edge to the Sombor index. -/
noncomputable def wt (S : Set Hexagon) (i : Fin 3) (x y : ℤ) : ℝ :=
  √((dg (cC i x y ∈ S) (cA i x y ∈ S) (cB i x y ∈ S) : ℝ) ^ 2 + (dg (cD i x y ∈ S) (cA i x y ∈ S) (cB i x y ∈ S) : ℝ) ^ 2)

omit hG in
lemma dg_swap (a b c : Prop) : dg a b c = dg b a c := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [dg, ha, hb, hc]

omit hG in
lemma dg_swap' (a b c : Prop) : dg a b c = dg a c b := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [dg, ha, hb, hc]

lemma lift_E (i : Fin 3) (x y : ℤ) :
    Sym2.lift ⟨fun u v => √((deg G u : ℝ) ^ 2 + (deg G v : ℝ) ^ 2), fun _ _ => congrArg Real.sqrt (add_comm _ _)⟩
      (E i x y) = wt S i x y := by
  fin_cases i
  · simp only [E, wt, cA, cB, cC, cD, Sym2.lift_mk, deg_true hG, deg_false hG]
    rw [dg_swap' ((x + 1, y + 1) ∈ S)]
  · simp only [E, wt, cA, cB, cC, cD, Sym2.lift_mk, deg_true hG, deg_false hG, sub_add_cancel]
    rw [dg_swap ((x, y) ∈ S) ((x + 1, y) ∈ S), dg_swap ((x, y + 1) ∈ S) ((x - 1, y + 1) ∈ S), dg_swap' ((x - 1, y + 1) ∈ S)]
  · simp only [E, wt, cA, cB, cC, cD, Sym2.lift_mk, deg_true hG, deg_false hG, sub_add_cancel]
    rw [dg_swap' ((x, y) ∈ S) ((x + 1, y) ∈ S), dg_swap ((x, y) ∈ S) ((x, y + 1) ∈ S),
      dg_swap' ((x + 1, y) ∈ S) ((x, y) ∈ S), dg_swap ((x + 1, y) ∈ S) ((x + 1, y - 1) ∈ S),
      dg_swap' ((x + 1, y - 1) ∈ S)]

omit hG in
/-- The Sombor index as a function of the set of hexagons. -/
noncomputable def SO (S : Set Hexagon) : ℝ :=
  ∑ᶠ q ∈ {q : Fin 3 × ℤ × ℤ | cA q.1 q.2.1 q.2.2 ∈ S ∨ cB q.1 q.2.1 q.2.2 ∈ S}, wt S q.1 q.2.1 q.2.2

lemma sombor_eq : sombor G = SO S := by
  symm
  refine finsum_mem_eq_of_bijOn (fun q => E q.1 q.2.1 q.2.2) ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨i, x, y⟩ h
    exact (mem_G hG i x y).2 h
  · rintro ⟨i, x, y⟩ _ ⟨j, x', y'⟩ _ h
    obtain ⟨rfl, rfl, rfl⟩ := E_inj h
    rfl
  · intro e he
    obtain ⟨i, x, y, rfl⟩ := exists_E (G.edgeSet_subset he)
    exact ⟨(i, x, y), (mem_G hG i x y).1 he, rfl⟩
  · rintro ⟨i, x, y⟩ _
    exact (lift_E hG i x y).symm

end

/-- The Sombor index does not change under translations. -/
lemma SO_shift (S T : Set Hexagon) (a b : ℤ) (h : ∀ x y, (x, y) ∈ S ↔ (x + a, y + b) ∈ T) : SO S = SO T := by
  have hA : ∀ i x y, cA i x y ∈ S ↔ cA i (x + a) (y + b) ∈ T := by
    intro i x y; fin_cases i <;> simp only [cA, h] <;> ring_nf
  have hB : ∀ i x y, cB i x y ∈ S ↔ cB i (x + a) (y + b) ∈ T := by
    intro i x y; fin_cases i <;> simp only [cB, h] <;> ring_nf
  have hC : ∀ i x y, cC i x y ∈ S ↔ cC i (x + a) (y + b) ∈ T := by
    intro i x y; fin_cases i <;> simp only [cC, h] <;> ring_nf
  have hD : ∀ i x y, cD i x y ∈ S ↔ cD i (x + a) (y + b) ∈ T := by
    intro i x y; fin_cases i <;> simp only [cD, h] <;> ring_nf
  refine finsum_mem_eq_of_bijOn (fun q => (q.1, q.2.1 + a, q.2.2 + b)) ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨i, x, y⟩ h'
    simpa only [Set.mem_ofPred_eq, hA, hB] using h'
  · rintro ⟨i, x, y⟩ _ ⟨j, x', y'⟩ _ h'
    simpa using h'
  · rintro ⟨i, x, y⟩ h'
    refine ⟨(i, x - a, y - b), ?_, by simp⟩
    simpa only [Set.mem_ofPred_eq, hA, hB, sub_add_cancel] using h'
  · rintro ⟨i, x, y⟩ _
    simp only [wt, hA, hB, hC, hD]

/-- The hexagons with natural coordinates selected by `m`. -/
def cells (m : ℕ → ℕ → Bool) : Set Hexagon := {c | 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ m c.1.toNat c.2.toNat = true}

section explicit

variable {m : ℕ → ℕ → Bool} (hm : ∀ x y, m x y = true → (1 ≤ x ∧ x ≤ 105) ∧ (1 ≤ y ∧ y ≤ 105))

lemma mem_cells (x y : ℕ) : ((x : ℤ), (y : ℤ)) ∈ cells m ↔ m x y = true := by simp [cells]
lemma mem_cells₁ (x y : ℕ) : ((x : ℤ) + 1, (y : ℤ)) ∈ cells m ↔ m (x + 1) y = true := by exact_mod_cast mem_cells (x + 1) y
lemma mem_cells₂ (x y : ℕ) : ((x : ℤ), (y : ℤ) + 1) ∈ cells m ↔ m x (y + 1) = true := by exact_mod_cast mem_cells x (y + 1)
lemma mem_cells₃ (x y : ℕ) : ((x : ℤ) + 1, (y : ℤ) + 1) ∈ cells m ↔ m (x + 1) (y + 1) = true := by
  exact_mod_cast mem_cells (x + 1) (y + 1)

include hm

lemma mem_cells₄ (x y : ℕ) : ((x : ℤ) - 1, (y : ℤ) + 1) ∈ cells m ↔ m (x - 1) (y + 1) = true := by
  cases x with
  | zero =>
    constructor
    · intro h; have := h.1; simp at this
    · intro h; have := hm _ _ h; omega
  | succ x => simpa using mem_cells₂ x y

lemma mem_cells₅ (x y : ℕ) : ((x : ℤ) + 1, (y : ℤ) - 1) ∈ cells m ↔ m (x + 1) (y - 1) = true := by
  cases y with
  | zero =>
    constructor
    · intro h; have := h.2.1; simp at this
    · intro h; have := hm _ _ h; omega
  | succ y => simpa using mem_cells₁ x y

omit hm in
lemma wval (A B C D : Bool) : (if A = true ∨ B = true then √((dg (C = true) (A = true) (B = true) : ℝ) ^ 2 +
    (dg (D = true) (A = true) (B = true) : ℝ) ^ 2) else 0) =
    2 * √2 * k22 A B C D + √13 * k23 A B C D + 3 * √2 * k33 A B C D := by
  have h8 : √((2 : ℝ) ^ 2 + 2 ^ 2) = 2 * √2 := by
    rw [show (2 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h18 : √((3 : ℝ) ^ 2 + 3 ^ 2) = 3 * √2 := by
    rw [show (3 : ℝ) ^ 2 + 3 ^ 2 = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h13 : √((2 : ℝ) ^ 2 + 3 ^ 2) = √13 := by norm_num
  have h13' : √((3 : ℝ) ^ 2 + 2 ^ 2) = √13 := by norm_num
  have c2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have c3 : ((1 + 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
  cases A <;> cases B <;> cases C <;> cases D <;>
    simp [dg, k22, k23, k33, c2, c3, h8, h18, h13, h13', -Nat.reduceAdd, -Nat.cast_add]

/-- The Sombor index from the numbers of edges of the types (2, 2), (2, 3) and (3, 3). -/
lemma SO_cells : SO (cells m) = 2 * √2 * cnt m k22 + √13 * cnt m k23 + 3 * √2 * cnt m k33 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = 107 := ⟨_, rfl⟩
  let B : Finset (Fin 3 × ℕ × ℕ) := Finset.univ ×ˢ (Finset.range N ×ˢ Finset.range N)
  let p : Fin 3 × ℕ × ℕ → Prop := fun q => cA q.1 q.2.1 q.2.2 ∈ cells m ∨ cB q.1 q.2.1 q.2.2 ∈ cells m
  have h1 : SO (cells m) = ∑ᶠ q ∈ ((B.filter p : Finset (Fin 3 × ℕ × ℕ)) : Set (Fin 3 × ℕ × ℕ)),
      wt (cells m) q.1 q.2.1 q.2.2 := by
    symm
    refine finsum_mem_eq_of_bijOn (fun q => (q.1, (q.2.1 : ℤ), (q.2.2 : ℤ))) ⟨?_, ?_, ?_⟩ ?_
    · rintro ⟨i, x, y⟩ h
      rw [Finset.mem_coe, Finset.mem_filter] at h
      exact h.2
    · rintro ⟨i, x, y⟩ _ ⟨j, x', y'⟩ _ h
      simpa using h
    · rintro ⟨i, x, y⟩ h
      have hr : (0 ≤ x ∧ x ≤ 105) ∧ (0 ≤ y ∧ y ≤ 105) := by
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> have h4 := hm _ _ h3 <;> fin_cases i <;>
          simp only [cA, cB] at h1 h2 h4 <;> omega
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1.1
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hr.2.1
      refine ⟨(i, a, b), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, h⟩
      simp only [B, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      omega
    · intro _ _; rfl
  rw [h1, finsum_mem_coe_finset, Finset.sum_filter, Finset.sum_product, Fin.sum_univ_three]
  simp only [Finset.sum_product]
  have hc : ∀ k, (cnt m k : ℝ) = ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
      ((k (m (x + 1) y) (m x (y + 1)) (m x y) (m (x + 1) (y + 1)) : ℝ) +
      k (m x y) (m x (y + 1)) (m (x + 1) y) (m (x - 1) (y + 1)) +
      k (m x y) (m (x + 1) y) (m x (y + 1)) (m (x + 1) (y - 1))) := by
    intro k
    rw [hN]
    simp only [cnt, sumTo_eq, Nat.cast_sum, Nat.add_eq, Nat.cast_add]
  rw [hc, hc, hc]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [wt, cA, cB, cC, cD]
  simp only [mem_cells, mem_cells₁, mem_cells₂, mem_cells₃, mem_cells₄ hm, mem_cells₅ hm]
  have w1 := wval (m (x + 1) y) (m x (y + 1)) (m x y) (m (x + 1) (y + 1))
  have w2 := wval (m x y) (m x (y + 1)) (m (x + 1) y) (m (x - 1) (y + 1))
  have w3 := wval (m x y) (m (x + 1) y) (m x (y + 1)) (m (x + 1) (y - 1))
  rw [w1, w2, w3]
  ring

end explicit

/-! ### The boundary cycle of the counterexample -/

/-- The vertex with a given code: `(x, y, false)` has the code `256 x + 2 y`, and `(x, y, true)` the next number. -/
def dec (n : ℕ) : Vertex := (((n / 256 : ℕ) : ℤ), ((n / 2 % 128 : ℕ) : ℤ), Nat.beq (n % 2) 1)

def codeT (x y : ℕ) : ℕ := (x * 128 + y) * 2 + 1
def codeF (x y : ℕ) : ℕ := (x * 128 + y) * 2

/-- The codes of the 632 vertices of the cycle, in cyclic order. -/
def codes : List ℕ :=
  [112, 115, 114, 117, 116, 119, 118, 121, 120, 123, 122, 125, 124, 127, 126, 129, 128, 131, 130, 133, 132, 135, 134,
   137, 136, 139, 138, 141, 140, 143, 142, 145, 144, 147, 146, 149, 148, 151, 150, 153, 152, 155, 154, 157, 156, 159,
   158, 161, 160, 163, 162, 165, 164, 167, 166, 169, 168, 171, 170, 173, 172, 175, 174, 177, 176, 179, 178, 181, 180,
   183, 182, 185, 184, 187, 186, 189, 188, 191, 190, 193, 192, 195, 194, 197, 196, 199, 198, 201, 200, 203, 202, 459,
   458, 461, 460, 717, 716, 719, 718, 975, 974, 977, 976, 1233, 1232, 1235, 1234, 1491, 1490, 1747, 1746, 2003, 2002,
   2259, 2258, 2515, 2514, 2771, 2770, 3027, 3026, 3283, 3282, 3539, 3538, 3795, 3794, 4051, 4050, 4307, 4306, 4563,
   4562, 4819, 4818, 5075, 5074, 5331, 5330, 5587, 5586, 5843, 5842, 6099, 6098, 6355, 6354, 6611, 6610, 6867, 6866,
   7123, 7122, 7379, 7378, 7635, 7634, 7891, 7890, 8147, 8146, 8403, 8402, 8659, 8658, 8915, 8914, 9171, 9170, 9427,
   9426, 9683, 9682, 9939, 9938, 10195, 10194, 10451, 10450, 10707, 10706, 10963, 10962, 11219, 11218, 11475, 11474,
   11731, 11730, 11987, 11986, 12243, 12242, 12499, 12498, 12755, 12754, 13011, 13010, 13267, 13264, 13521, 13520,
   13777, 13774, 14031, 14030, 14287, 14284, 14541, 14540, 14797, 14794, 15051, 15048, 15305, 15302, 15559, 15556,
   15813, 15810, 16067, 16064, 16321, 16318, 16575, 16572, 16829, 16826, 17083, 17080, 17337, 17334, 17591, 17588,
   17845, 17842, 18099, 18096, 18353, 18350, 18607, 18604, 18861, 18858, 19115, 19112, 19369, 19366, 19623, 19620,
   19877, 19874, 20131, 20128, 20385, 20382, 20639, 20636, 20893, 20890, 21147, 21144, 21401, 21398, 21655, 21652,
   21909, 21906, 22163, 22160, 22417, 22414, 22671, 22668, 22925, 22922, 23179, 23176, 23433, 23430, 23687, 23684,
   23941, 23938, 24195, 24192, 24449, 24446, 24703, 24700, 24957, 24954, 25211, 25208, 25465, 25462, 25719, 25716,
   25973, 25970, 25971, 25968, 26225, 26222, 26223, 26220, 26477, 26474, 26475, 26472, 26729, 26726, 26727, 26724,
   26981, 26978, 26979, 26976, 26977, 26974, 26975, 26972, 26973, 26970, 26971, 26968, 26969, 26966, 26967, 26964,
   26965, 26962, 26963, 26960, 26961, 26958, 26959, 26956, 26957, 26954, 26955, 26952, 26953, 26950, 26951, 26948,
   26949, 26946, 26947, 26944, 26945, 26942, 26943, 26940, 26941, 26938, 26939, 26936, 26937, 26934, 26935, 26932,
   26933, 26930, 26931, 26928, 26929, 26926, 26927, 26924, 26925, 26922, 26923, 26920, 26921, 26918, 26919, 26916,
   26917, 26914, 26915, 26912, 26913, 26910, 26911, 26908, 26909, 26906, 26907, 26904, 26905, 26902, 26903, 26900,
   26901, 26898, 26899, 26896, 26897, 26894, 26895, 26892, 26893, 26890, 26891, 26888, 26889, 26632, 26633, 26630,
   26631, 26374, 26375, 26372, 26373, 26116, 26117, 26114, 26115, 25858, 25859, 25856, 25857, 25600, 25601, 25344,
   25345, 25088, 25089, 24832, 24833, 24576, 24577, 24320, 24321, 24064, 24065, 23808, 23809, 23552, 23553, 23296,
   23297, 23040, 23041, 22784, 22785, 22528, 22529, 22272, 22273, 22016, 22017, 21760, 21761, 21504, 21505, 21248,
   21249, 20992, 20993, 20736, 20737, 20480, 20481, 20224, 20225, 19968, 19969, 19712, 19713, 19456, 19457, 19200,
   19201, 18944, 18945, 18688, 18689, 18432, 18433, 18176, 18177, 17920, 17921, 17664, 17665, 17408, 17409, 17152,
   17153, 16896, 16897, 16640, 16641, 16384, 16385, 16128, 16129, 15872, 15873, 15616, 15617, 15360, 15361, 15104,
   15105, 14848, 14849, 14592, 14593, 14336, 14337, 14080, 14083, 13826, 13827, 13570, 13573, 13316, 13317, 13060,
   13063, 12806, 12807, 12550, 12553, 12296, 12299, 12042, 12045, 11788, 11791, 11534, 11537, 11280, 11283, 11026,
   11029, 10772, 10775, 10518, 10521, 10264, 10267, 10010, 10013, 9756, 9759, 9502, 9505, 9248, 9251, 8994, 8997,
   8740, 8743, 8486, 8489, 8232, 8235, 7978, 7981, 7724, 7727, 7470, 7473, 7216, 7219, 6962, 6965, 6708, 6711, 6454,
   6457, 6200, 6203, 5946, 5949, 5692, 5695, 5438, 5441, 5184, 5187, 4930, 4933, 4676, 4679, 4422, 4425, 4168, 4171,
   3914, 3917, 3660, 3663, 3406, 3409, 3152, 3155, 2898, 2901, 2644, 2647, 2390, 2393, 2136, 2139, 1882, 1885, 1628,
   1631, 1374, 1377, 1120, 1123, 1122, 1125, 868, 871, 870, 873, 616, 619, 618, 621, 364, 367, 366, 369]

/-- `(x, y, true)` with the code `u` is joined to `(x', y', false)` with the code `d`. -/
def adjTF (u d : ℕ) : Bool := Nat.beq (u % 2) 1 && (Nat.beq (d % 2) 0 &&
  ((Nat.beq (d / 256) (u / 256) && Nat.beq (d / 2 % 128) (u / 2 % 128)) ||
  ((Nat.beq (d / 256 + 1) (u / 256) && Nat.beq (d / 2 % 128) (u / 2 % 128)) ||
  (Nat.beq (d / 256) (u / 256) && Nat.beq (d / 2 % 128 + 1) (u / 2 % 128)))))

def adjB (a b : ℕ) : Bool := adjTF a b || adjTF b a

def chainB (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun b _ ih a => adjB a b && ih b) l.tail l.head!

def elemB (a : ℕ) (l : List ℕ) : Bool := List.rec false (fun b _ ih => Nat.beq a b || ih) l

def nodupB (l : List ℕ) : Bool := List.rec true (fun b l' ih => !elemB b l' && ih) l

/-- `u` and `d` are consecutive in the list `a :: l`, in one order or the other. -/
def findB (u d : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun b _ ih a => ((Nat.beq a u && Nat.beq b d) || (Nat.beq a d && Nat.beq b u)) || ih b) l

def allTo (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k s => s && f k) n

lemma allTo_spec {n : ℕ} {f : ℕ → Bool} (h : allTo n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (allTo n f && f n) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
    · exact ih h'.1 k h1
    · exact h'.2

lemma dec_inj : Function.Injective dec := by
  intro a b h
  simp only [dec, Prod.mk.injEq, Nat.cast_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : a % 2 = 1 ↔ b % 2 = 1 := by
    rw [← Nat.beq_eq, ← Nat.beq_eq, h3]
  omega

lemma dec_codeT {x y : ℕ} (hy : y < 128) : dec (codeT x y) = ((x : ℤ), (y : ℤ), true) := by
  have h1 : codeT x y / 256 = x := by unfold codeT; omega
  have h2 : codeT x y / 2 % 128 = y := by unfold codeT; omega
  have h3 : codeT x y % 2 = 1 := by unfold codeT; omega
  simp only [dec, h1, h2, h3]; rfl

lemma dec_codeF {x y : ℕ} (hy : y < 128) : dec (codeF x y) = ((x : ℤ), (y : ℤ), false) := by
  have h1 : codeF x y / 256 = x := by unfold codeF; omega
  have h2 : codeF x y / 2 % 128 = y := by unfold codeF; omega
  have h3 : codeF x y % 2 = 0 := by unfold codeF; omega
  simp only [dec, h1, h2, h3]; rfl

lemma adjTF_spec {u d : ℕ} (h : adjTF u d = true) : lattice.Adj (dec u) (dec d) := by
  simp only [adjTF, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : dec u = (((u / 256 : ℕ) : ℤ), ((u / 2 % 128 : ℕ) : ℤ), true) := by simp only [dec, h1]; rfl
  have e2 : dec d = (((d / 256 : ℕ) : ℤ), ((d / 2 % 128 : ℕ) : ℤ), false) := by simp only [dec, h2]; rfl
  rw [e1, e2, adj_tf]
  omega

lemma adjB_spec {a b : ℕ} (h : adjB a b = true) : lattice.Adj (dec a) (dec b) := by
  rw [adjB, Bool.or_eq_true] at h
  exact h.elim adjTF_spec fun h => (adjTF_spec h).symm

lemma chainB_spec : ∀ (l : List ℕ) (a : ℕ), chainB (a :: l) = true → ((a :: l).map dec).IsChain lattice.Adj := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons b l ih =>
    intro a h
    have h' : (adjB a b && chainB (b :: l)) = true := h
    rw [Bool.and_eq_true] at h'
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨adjB_spec h'.1, by simpa using ih b h'.2⟩

lemma elemB_spec {a : ℕ} {l : List ℕ} (h : a ∈ l) : elemB a l = true := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    change (Nat.beq a b || elemB a l) = true
    rw [Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (Nat.beq_refl _)
    · exact .inr (ih h)

lemma nodupB_spec {l : List ℕ} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h' : (!elemB b l && nodupB l) = true := h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h'
    rw [List.nodup_cons]
    exact ⟨fun h1 => by rw [elemB_spec h1] at h'; simp at h', ih h'.2⟩

lemma findB_spec {u d : ℕ} : ∀ (l : List ℕ) (a : ℕ), findB u d l a = true →
    s(dec u, dec d) ∈ List.zipWith (s(·, ·)) ((a :: l).map dec) (l.map dec) := by
  intro l
  induction l with
  | nil => intro a h; exact absurd h (by simp [findB])
  | cons b l ih =>
    intro a h
    have h' : (((Nat.beq a u && Nat.beq b d) || (Nat.beq a d && Nat.beq b u)) || findB u d l b) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h'
    rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.mem_cons]
    rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
    · exact .inl rfl
    · exact .inl Sym2.eq_swap
    · exact .inr (ih b h')

/-- A closed list of vertices without repetitions gives a cycle. -/
lemma exists_cycle (a : Vertex) (l : List Vertex) (hc : (a :: l).IsChain lattice.Adj) (hn : (a :: l).Nodup)
    (hl : lattice.Adj ((a :: l).getLast (l.cons_ne_nil a)) a) (h2 : 2 ≤ l.length) :
    ∃ (v : Vertex) (C : lattice.Walk v v), C.IsCycle ∧ s((a :: l).getLast (l.cons_ne_nil a), a) ∈ C.edges ∧
      ∀ e ∈ List.zipWith (s(·, ·)) (a :: l) l, e ∈ C.edges := by
  let p : lattice.Walk a ((a :: l).getLast (l.cons_ne_nil a)) := SimpleGraph.Walk.ofSupport (a :: l) (l.cons_ne_nil a) hc
  have hp : p.support = a :: l := SimpleGraph.Walk.support_ofSupport _ _
  have hpath : p.IsPath := by rw [SimpleGraph.Walk.isPath_def, hp]; exact hn
  refine ⟨_, SimpleGraph.Walk.cons hl p, (SimpleGraph.Walk.cons_isCycle_iff p hl).2 ⟨hpath, fun h => ?_⟩, ?_, ?_⟩
  · rw [Sym2.eq_swap] at h
    have h3 := hpath.length_eq_one_of_mem_edges h
    have h4 := p.length_support
    rw [hp, List.length_cons] at h4
    omega
  · simp
  · intro e he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    refine .inr ?_
    rw [SimpleGraph.Walk.edges_eq_zipWith_support, hp]
    exact he

/-- The boundary edges of the counterexample are edges of the closed list. -/
def bdryB (l : List ℕ) (a z : ℕ) : Bool := allTo 107 fun x => allTo 107 fun y =>
  (bif xor (m1 (x + 1) y) (m1 x (y + 1)) then findB (codeT x y) (codeF x y) l a || (Nat.beq z (codeT x y) && Nat.beq a (codeF x y)) ||
    (Nat.beq a (codeT x y) && Nat.beq z (codeF x y)) else true) &&
  ((bif xor (m1 x y) (m1 x (y + 1)) then findB (codeT x y) (codeF (x - 1) y) l a || (Nat.beq z (codeT x y) && Nat.beq a (codeF (x - 1) y)) ||
    (Nat.beq a (codeT x y) && Nat.beq z (codeF (x - 1) y)) else true) &&
  (bif xor (m1 x y) (m1 (x + 1) y) then findB (codeT x y) (codeF x (y - 1)) l a || (Nat.beq z (codeT x y) && Nat.beq a (codeF x (y - 1))) ||
    (Nat.beq a (codeT x y) && Nat.beq z (codeF x (y - 1))) else true))

set_option maxRecDepth 100000 in
lemma codes_chain : chainB codes = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma codes_nodup : nodupB codes = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma codes_last : adjB (codes.getLast (by decide)) 112 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma codes_bdry : bdryB codes.tail 112 (codes.getLast (by decide)) = true := by decide +kernel

lemma m1_iff (x y : ℕ) : m1 x y = true ↔ (1 ≤ x ∧ x ≤ 105) ∧ (1 ≤ y ∧ y ≤ 105) ∧ (54 ≤ x + y ∧ x + y ≤ 159) ∧
    (x ≤ y + 100 ∧ y ≤ x + 100) ∧ (59 ≤ 2 * x + y ∧ 2 * x + y ≤ 260) ∧ (58 ≤ x + 2 * y ∧ x + 2 * y ≤ 261) := by
  simp only [m1, Bool.and_eq_true, Nat.ble_eq, and_assoc]

lemma m0_iff (x y : ℕ) : m0 x y = true ↔ (1 ≤ x ∧ x ≤ 105) ∧ (1 ≤ y ∧ y ≤ 105) ∧ (54 ≤ x + y ∧ x + y ≤ 158) := by
  simp only [m0, Bool.and_eq_true, Nat.ble_eq, and_assoc]

lemma hm1 : ∀ x y, m1 x y = true → (1 ≤ x ∧ x ≤ 105) ∧ (1 ≤ y ∧ y ≤ 105) := fun x y h => by
  rw [m1_iff] at h; exact ⟨h.1, h.2.1⟩

lemma hm0 : ∀ x y, m0 x y = true → (1 ≤ x ∧ x ≤ 105) ∧ (1 ≤ y ∧ y ≤ 105) := fun x y h => by
  rw [m0_iff] at h; exact ⟨h.1, h.2.1⟩

lemma cells1_iff (c : Hexagon) : c ∈ cells m1 ↔ (1 ≤ c.1 ∧ c.1 ≤ 105) ∧ (1 ≤ c.2 ∧ c.2 ≤ 105) ∧
    (54 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ 159) ∧ (c.1 ≤ c.2 + 100 ∧ c.2 ≤ c.1 + 100) ∧
    (59 ≤ 2 * c.1 + c.2 ∧ 2 * c.1 + c.2 ≤ 260) ∧ (58 ≤ c.1 + 2 * c.2 ∧ c.1 + 2 * c.2 ≤ 261) := by
  simp only [cells, Set.mem_ofPred_eq, m1_iff]
  omega

lemma cells0_iff (c : Hexagon) : c ∈ cells m0 ↔ (1 ≤ c.1 ∧ c.1 ≤ 105) ∧ (1 ≤ c.2 ∧ c.2 ≤ 105) ∧
    (54 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ 158) := by
  simp only [cells, Set.mem_ofPred_eq, m0_iff]
  omega

/-- The closed walk along the boundary of the counterexample. -/
lemma exists_boundary : ∃ (v : Vertex) (C : lattice.Walk v v), C.IsCycle ∧
    ∀ i x y, Q (cells m1) (E i x y) → E i x y ∈ C.edges := by
  have hcodes : codes = 112 :: codes.tail := rfl
  have hlast : codes.getLast (by decide) = (112 :: codes.tail).getLast (List.cons_ne_nil _ _) := rfl
  obtain ⟨z, hz⟩ : ∃ z, z = (112 :: codes.tail).getLast (List.cons_ne_nil _ _) := ⟨_, rfl⟩
  have k1 := chainB_spec _ _ (hcodes ▸ codes_chain)
  have k2 : ((112 :: codes.tail).map dec).Nodup := (nodupB_spec (hcodes ▸ codes_nodup)).map dec_inj
  have k3 := codes_last
  have k4 := codes_bdry
  have k5 : 2 ≤ codes.tail.length := by decide +kernel
  rw [hlast, ← hz] at k3 k4
  generalize codes.tail = l at *
  have hz' : (dec 112 :: l.map dec).getLast (List.cons_ne_nil _ _) = dec z := by
    rw [hz, ← List.getLast_map (f := dec) (by simp)]; rfl
  obtain ⟨v, C, hC, h1, h2⟩ := exists_cycle (dec 112) (l.map dec) k1 k2 (by rw [hz']; exact adjB_spec k3) (by simpa using k5)
  rw [hz'] at h1
  refine ⟨v, C, hC, ?_⟩
  -- membership from the check
  have key : ∀ u d, (findB u d l 112 || (Nat.beq z u && Nat.beq 112 d) || (Nat.beq 112 u && Nat.beq z d)) = true →
      s(dec u, dec d) ∈ C.edges := by
    intro u d h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact h2 _ (findB_spec l 112 h)
    · exact h1
    · rw [Sym2.eq_swap]; exact h1
  intro i x y hQ
  rw [Q_E] at hQ
  have hr : (0 ≤ x ∧ x ≤ 105) ∧ (0 ≤ y ∧ y ≤ 105) := by
    rcases hQ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [cells1_iff] at h <;> fin_cases i <;> simp only [cA, cB] at h <;> omega
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1.1
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hr.2.1
  have hb : b < 128 := by omega
  have k6 := allTo_spec (allTo_spec k4 a (by omega)) b (by omega)
  simp only [Bool.and_eq_true] at k6
  obtain ⟨q0, q1, q2⟩ := k6
  have hx : ∀ p q : Bool, (p = true ∧ ¬ q = true) ∨ (q = true ∧ ¬ p = true) → xor p q = true := by decide
  fin_cases i
  · simp only [cA, cB, mem_cells₁, mem_cells₂] at hQ
    rw [hx _ _ hQ] at q0
    have := key _ _ q0
    rwa [dec_codeT hb, dec_codeF hb] at this
  · simp only [cA, cB, mem_cells, mem_cells₂] at hQ
    rw [hx _ _ hQ] at q1
    have := key _ _ q1
    rw [dec_codeT hb, dec_codeF hb] at this
    have ha : 1 ≤ a := by rcases hQ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (hm1 _ _ h).1.1
    rwa [Nat.cast_sub ha, Nat.cast_one] at this
  · simp only [cA, cB, mem_cells, mem_cells₁] at hQ
    rw [hx _ _ hQ] at q2
    have := key _ _ q2
    rw [dec_codeT hb, dec_codeF (by omega)] at this
    have hb' : 1 ≤ b := by rcases hQ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (hm1 _ _ h).2.1
    rwa [Nat.cast_sub hb', Nat.cast_one] at this

lemma cells1_finite : (cells m1).Finite :=
  (Set.finite_Icc ((0 : ℤ), (0 : ℤ)) (105, 105)).subset fun c hc => by
    rw [cells1_iff] at hc
    rw [Set.mem_Icc, Prod.le_def, Prod.le_def]
    simp only
    omega

/-- The counterexample is a benzenoid system. -/
lemma exists_H1 : ∃ G : lattice.Subgraph, IsBenzenoid G ∧ hexagons G = cells m1 := by
  obtain ⟨v, C, hC, hb⟩ := exists_boundary
  refine ⟨onOrInside C, ⟨v, C, hC, rfl⟩, ?_⟩
  rw [hexagons_onOrInside]
  have hcl : Closed C (cells m1) := by
    intro c hc d hcd
    by_contra hd
    obtain ⟨_, e, h1, h2, h3⟩ := step_adj.1 hcd
    obtain ⟨i, x, y, rfl⟩ := exists_E h1.1
    exact h3 (hb i x y ⟨c, hc, d, hd, h1, h2⟩)
  have hne : (cells m1).Nonempty := ⟨(53, 53), by rw [cells1_iff]; simp⟩
  have hreach : ∀ {c d : Hexagon}, (step C).Reachable c d → c ∈ cells m1 → d ∈ cells m1 := by
    rintro c d ⟨W⟩ hc
    induction W with
    | nil => exact hc
    | cons h _ ih => exact ih (hcl _ hc _ h)
  ext c
  constructor
  · -- from a hexagon outside one can leave along its row
    intro hin
    by_contra hc
    have hstep : ∀ x y : ℤ, (x, y) ∉ cells m1 → (x + 1, y) ∉ cells m1 → (step C).Adj (x, y) (x + 1, y) := by
      intro x y h1 h2
      refine step_adj.2 ⟨by simp, E 2 x y, (E_mem_sides _ _ _ _).2 (.inl rfl), (E_mem_sides _ _ _ _).2 (.inr rfl), fun h => ?_⟩
      have := Q_all hC hcl cells1_finite hne h
      rw [Q_E] at this
      rcases this with ⟨h, _⟩ | ⟨h, _⟩
      · exact h1 h
      · exact h2 h
    obtain ⟨x, y⟩ := c
    have hray : (∀ t : ℕ, (x + t, y) ∉ cells m1) ∨ (∀ t : ℕ, (x - t, y) ∉ cells m1) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hcon
      apply hc
      rw [cells1_iff] at hs ht ⊢
      simp only at hs ht ⊢
      omega
    rcases hray with hray | hray
    · have hr : ∀ t : ℕ, (step C).Reachable (x, y) (x + t, y) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have := hstep (x + t) y (hray t) (by have := hray (t + 1); push_cast at this; rwa [← add_assoc] at this)
          push_cast
          rw [← add_assoc]
          exact ih.trans this.reachable
      refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => ((x + t, y) : Hexagon)) ?_ hr hin
      intro a b h
      simpa using h
    · have hr : ∀ t : ℕ, (step C).Reachable (x, y) (x - t, y) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have e : x - ((t + 1 : ℕ) : ℤ) + 1 = x - t := by push_cast; ring
          have := hstep (x - ((t + 1 : ℕ) : ℤ)) y (hray (t + 1)) (by rw [e]; exact hray t)
          rw [e] at this
          exact ih.trans this.symm.reachable
      refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => ((x - t, y) : Hexagon)) ?_ hr hin
      intro a b h
      simpa using h
  · intro hc
    exact cells1_finite.subset fun d hd => hreach hd hc

/-- A set of hexagons with natural coordinates below 107, counted. -/
lemma card_box (p : ℕ → ℕ → Bool) (T : Finset (ℤ × ℤ))
    (h : ∀ c, c ∈ T ↔ 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.1 < 107 ∧ c.2 < 107 ∧ p c.1.toNat c.2.toNat = true) :
    T.card = sumTo 107 fun x => sumTo 107 fun y => bif p x y then 1 else 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 107 := ⟨_, rfl⟩
  have e : T = ((Finset.range N ×ˢ Finset.range N).filter fun q => p q.1 q.2 = true).image
      fun q => ((q.1 : ℤ), (q.2 : ℤ)) := by
    ext ⟨x, y⟩
    rw [h, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨(x.toNat, y.toNat), ⟨⟨by omega, by omega⟩, h5⟩, by omega, by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, by simpa using h3⟩
  rw [e, Finset.card_image_of_injective _ (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h), Finset.card_filter,
    Finset.sum_product, ← hN]
  simp only [sumTo_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases p x y <;> simp

lemma sumTo_add (n : ℕ) (f g : ℕ → ℕ) : (sumTo n fun x => Nat.add (f x) (g x)) = sumTo n f + sumTo n g := by
  simp only [sumTo_eq, Nat.add_eq, Finset.sum_add_distrib]

/-- The counterexample has 8269 hexagons and 16223 internal vertices. -/
lemma counts1 (S : Finset (ℤ × ℤ)) (hS : (S : Set Hexagon) = cells m1) :
    S.card = 8269 ∧ (up S).card + (dn S).card = 16223 := by
  have hS' : ∀ c, c ∈ S ↔ c ∈ cells m1 := fun c => by rw [← hS]; rfl
  constructor
  · rw [card_box m1 S fun c => ?_]
    · exact c1_card
    · rw [hS', cells1_iff, m1_iff]; omega
  · rw [card_box (fun x y => m1 x y && (m1 (x + 1) y && m1 x (y + 1))) (up S) fun c => ?_,
      card_box (fun x y => m1 x y && (m1 (x - 1) (y + 1) && m1 x (y + 1))) (dn S) fun c => ?_, ← c1_int, ← sumTo_add]
    · congr 1
      funext x
      exact (sumTo_add _ _ _).symm
    · rw [mem_dn, hS', hS', hS', cells1_iff, cells1_iff, cells1_iff]
      simp only [Bool.and_eq_true, m1_iff]
      omega
    · rw [mem_up, hS', hS', hS', cells1_iff, cells1_iff, cells1_iff]
      simp only [Bool.and_eq_true, m1_iff]
      omega

/-- The perfect hexagon has the larger Sombor index. -/
lemma SO_lt : SO (cells m1) < SO (cells m0) := by
  rw [SO_cells hm1, SO_cells hm0, c1_22, c1_23, c1_33, c0_22, c0_23, c0_33]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h13 : (√13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h : 107 * √2 < 42 * √13 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, h2, h13]
    norm_num
  push_cast
  linarith

end SomborBenzenoid

theorem OMA.disproof : ¬ (type_of% @OMA.S_benzenoid_sombor_index_internal_vertices.main) := by
  open OMA.S_benzenoid_sombor_index_internal_vertices SomborBenzenoid in
  intro h
  obtain ⟨G, hG, hGc⟩ := exists_H1
  have hGn : (hexagons G).Nonempty := by rw [hGc]; exact ⟨(53, 53), by rw [cells1_iff]; simp⟩
  obtain ⟨hf, _, he⟩ := benzenoid_hexagons hG hGn
  have hS : ((hf.toFinset : Finset (ℤ × ℤ)) : Set Hexagon) = hexagons G := hf.coe_toFinset
  obtain ⟨n1, n2⟩ := counts1 _ (hS.trans hGc)
  have hh : numHexagons G = 8269 := (Set.ncard_eq_toFinset_card _ hf).trans n1
  have hi : numInternal G = 16223 := by rw [numInternal_eq G _ hS.symm, n2]
  have hsq : √(12 * ((8269 : ℕ) : ℝ) - 3) = ((315 : ℤ) : ℝ) := by
    rw [show 12 * ((8269 : ℕ) : ℝ) - 3 = (((315 : ℤ) : ℝ)) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨G', hG', k1, k2, k3⟩ := h G hG (by rw [hh, hi, hsq, Int.ceil_intCast]; norm_num)
  rw [hh] at k1
  rw [hi] at k2
  have hGn' : (hexagons G').Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [show (hexagons G').ncard = 8269 from k1]
    norm_num
  obtain ⟨hf', hc', he'⟩ := benzenoid_hexagons hG' hGn'
  have hS' : ((hf'.toFinset : Finset (ℤ × ℤ)) : Set Hexagon) = hexagons G' := hf'.coe_toFinset
  rw [numInternal_eq G' _ hS'.symm] at k2
  obtain ⟨x₀, y₀, hp⟩ := perfect (S := hf'.toFinset) (by rw [hS']; exact hc')
    ((Set.ncard_eq_toFinset_card _ hf').symm.trans k1) (by omega)
  have hshift : SO (hexagons G') = SO (cells m0) := by
    refine SO_shift _ _ (1 - x₀) (1 - y₀) fun x y => ?_
    rw [← hS', Finset.mem_coe, hp, cells0_iff]
    simp only
    omega
  rw [sombor_eq he, sombor_eq he', hshift, hGc] at k3
  exact lt_asymm k3 SO_lt
