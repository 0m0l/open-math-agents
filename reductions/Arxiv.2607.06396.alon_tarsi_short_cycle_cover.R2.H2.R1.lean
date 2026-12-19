import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2
-- Credit: @zepedroc

/-! Subdivision turns Fan's vertex-cover bound into his edge-cover bound. -/

open Finset SimpleGraph Arxiv.«2607.06396»

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1

noncomputable section

/-- Fan's vertex-cover theorem (J. Combin. Theory Ser. B 74 (1998), 353–367),
restricted to bipartite graphs and applied componentwise to components with edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.edgeFinset.Nonempty →
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
      ∃ C : Multiset (Cycle G),
        (∀ v, G.degree v ≠ 0 → ∃ c ∈ C, v ∈ c.walk.support) ∧
        totalLength C + 2 ≤ 2 * (univ.filter fun v => G.degree v ≠ 0).card

/-- Incidence-cycle correspondence, as used in Kang, Lu, Wu, and Zhang,
*Circuit Decompositions and Shortest Circuit Coverings of Hypergraphs*,
Graphs Combin. 34 (2018), Theorem 4.2. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph (V ⊕ ↥G.edgeFinset)),
    (∀ x y, B.Adj x y ↔ match x, y with
      | .inl v, .inr e | .inr e, .inl v => v ∈ (e : Sym2 V)
      | _, _ => False) →
    ∀ c : Cycle B, ∃ d : Cycle G, 2 * d.length = c.length ∧
      ∀ e : ↥G.edgeFinset, Sum.inr e ∈ c.walk.support → (e : Sym2 V) ∈ d.edges

/-- The incidence graph replaces each edge of `G` by a path of length two. -/
private def subdivision {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V ⊕ ↥G.edgeFinset) where
  Adj x y := match x, y with
    | .inl v, .inr e | .inr e, .inl v => v ∈ (e : Sym2 V)
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def edgeVertex {u v : V} (h : G.Adj u v) : ↥G.edgeFinset :=
  ⟨s(u, v), mem_edgeFinset.mpr h⟩

private def subdivideWalk {u v : V} : G.Walk u v →
    (subdivision G).Walk (Sum.inl u) (Sum.inl v)
  | .nil => .nil
  | @Walk.cons _ _ u w _ h p =>
      .cons (v := Sum.inr (edgeVertex h)) (Sym2.mem_mk_left u w)
        (.cons (v := Sum.inl w) (Sym2.mem_mk_right u w) (subdivideWalk p))

private theorem mem_edges_of_subdivideWalk {e : ↥G.edgeFinset} {u v : V} (p : G.Walk u v) :
    Sum.inr e ∈ (subdivideWalk p).support → (e : Sym2 V) ∈ p.edges := by
  induction p with
  | nil => simp [subdivideWalk]
  | @cons u w v h p ih =>
    intro he
    change Sum.inr e ∈ Sum.inl u :: Sum.inr (edgeVertex h) :: (subdivideWalk p).support at he
    simp only [List.mem_cons, Sum.inr_ne_inl, Sum.inr.injEq, false_or] at he
    rcases he with hEq | hIn
    · exact List.mem_cons.mpr (Or.inl (congrArg Subtype.val hEq))
    · exact List.mem_cons.mpr (Or.inr (ih hIn))

private theorem subdivision_isBridgeless (hG : G.IsBridgeless) : (subdivision G).IsBridgeless := by
  classical
  have leftRight (u : V) (e : ↥G.edgeFinset) (hu : u ∈ (e : Sym2 V)) :
      ¬ (subdivision G).IsBridge s(Sum.inl u, Sum.inr e) := by
    obtain ⟨v, h⟩ := Sym2.mem_iff_exists.mp hu
    have he := mem_edgeFinset.mp e.property
    rw [h] at he
    have huv : G.Adj u v := he
    have hb := hG _ he
    rw [isBridge_iff_forall_walk_mem_edges] at hb
    push Not at hb
    obtain ⟨p, hp⟩ := hb
    have hv : (subdivision G).Adj (Sum.inl v) (Sum.inr e) := by
      change v ∈ (e : Sym2 V)
      rw [h]
      exact Sym2.mem_mk_right u v
    intro hb'
    have hm := isBridge_iff_forall_walk_mem_edges.mp hb' ((subdivideWalk p).concat hv)
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · have hem := mem_edges_of_subdivideWalk p ((subdivideWalk p).snd_mem_support_of_mem_edges hm)
      rw [h] at hem
      exact hp hem
    · rw [Sym2.eq, Sym2.rel_iff'] at hm
      rcases hm with heq | heq
      · exact huv.ne (Sum.inl.inj (congrArg Prod.fst heq))
      · exact Sum.inl_ne_inr (congrArg Prod.fst heq)
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (subdivision G).Adj x y := he
    cases x <;> cases y
    · exact False.elim hxy
    · exact leftRight _ _ hxy
    · rw [Sym2.eq_swap]
      exact leftRight _ _ hxy
    · exact False.elim hxy

private theorem edgeVertex_degree_ne_zero [DecidableRel (subdivision G).Adj] (e : ↥G.edgeFinset) :
    (subdivision G).degree (Sum.inr e) ≠ 0 := by
  obtain ⟨⟨u, v⟩, h⟩ := Sym2.mk_surjective (e : Sym2 V)
  apply Nat.ne_of_gt
  refine ((subdivision G).degree_pos_iff_exists_adj _).mpr ⟨Sum.inl u, ?_⟩
  change u ∈ (e : Sym2 V)
  rw [← h]
  exact Sym2.mem_mk_left u v

private theorem vertex_degree_ne_zero [DecidableRel (subdivision G).Adj] (u : V) :
    (subdivision G).degree (Sum.inl u) ≠ 0 ↔ G.degree u ≠ 0 := by
  simp only [← Nat.pos_iff_ne_zero, degree_pos_iff_exists_adj]
  constructor
  · rintro ⟨x, hx⟩
    cases x with
    | inl v => exact hx.elim
    | inr e =>
      obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp (show u ∈ (e : Sym2 V) from hx)
      have he := mem_edgeFinset.mp e.property
      rw [hv] at he
      exact ⟨v, he⟩
  · rintro ⟨v, huv⟩
    exact ⟨Sum.inr (edgeVertex huv), Sym2.mem_mk_left u v⟩

private theorem subdivision_vertex_count [DecidableEq V] [DecidableRel (subdivision G).Adj] :
    (univ.filter fun x => (subdivision G).degree x ≠ 0).card =
      (univ.filter fun v => G.degree v ≠ 0).card + G.edgeFinset.card := by
  classical
  have h : (univ.filter fun x => (subdivision G).degree x ≠ 0) =
      (univ.filter fun v => G.degree v ≠ 0).disjSum (univ : Finset ↥G.edgeFinset) := by
    ext x
    cases x with
    | inl u => simp [vertex_degree_ne_zero]
    | inr e => simp [edgeVertex_degree_ne_zero]
  rw [h, card_disjSum, card_univ, Fintype.card_coe]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem totalLength_map_twice {U : Type} {A : SimpleGraph U} (f : Cycle A → Cycle G)
    (hf : ∀ c, 2 * (f c).length = c.length) (C : Multiset (Cycle A)) :
    2 * totalLength (C.map f) = totalLength C := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons c C ih =>
    simp only [totalLength, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [Nat.mul_add, hf, ih]

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2.H2 := by
  intro h1 h2 V _ _ G _ hG hE
  classical
  have hB : (subdivision G).edgeFinset.Nonempty := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      refine ⟨s(Sum.inl u, Sum.inr (edgeVertex huv)), mem_edgeFinset.mpr ?_⟩
      exact Sym2.mem_mk_left u v
  have hBip : ∃ side : (V ⊕ ↥G.edgeFinset) → Bool,
      ∀ x y, (subdivision G).Adj x y → side x ≠ side y := by
    refine ⟨Sum.isLeft, ?_⟩
    intro x y hxy
    cases x <;> cases y <;> first | exact hxy.elim | simp [Sum.isLeft]
  obtain ⟨C, hC, hlen⟩ := h1 _ (subdivision G) (subdivision_isBridgeless hG) hB hBip
  choose f hlen_f hcover_f using h2 V G (subdivision G) (fun _ _ => Iff.rfl)
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    let e' : ↥G.edgeFinset := ⟨e, he⟩
    obtain ⟨c, hc, hce⟩ := hC (Sum.inr e') (edgeVertex_degree_ne_zero e')
    exact ⟨f c, Multiset.mem_map_of_mem f hc, hcover_f c e' hce⟩
  · rw [subdivision_vertex_count, ← totalLength_map_twice f hlen_f C] at hlen
    omega

end

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1
