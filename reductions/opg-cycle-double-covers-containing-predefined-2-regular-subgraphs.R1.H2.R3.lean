import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1

/-!
Cycle double covers containing predefined 2-regular subgraphs, step R1.H2.R3.

What this file proves unconditionally (`core`): if the cubic graph `G` has a proper
3-edge-colouring, then every 2-regular subgraph `S` of `G` extends to a cycle double cover of
`G` containing every cycle of `S`. Neither 2-connectivity nor connectivity of `G - E(S)` is
needed for this case.

Proof. Let `A` (colours `0,1`) and `B` (colours `0,2`) be the two bicoloured 2-factors and let
`C = E(S)`. The four edge sets `C`, `A △ C`, `B △ C`, `A △ B △ C` are even, hence (the graph
being cubic) every vertex has degree `0` or `2` in each of them, and every edge lies in exactly
two of them. Take as cover all connected components with an edge of these four subgraphs.
Every component is a cycle. No cycle is a component of two different sets: the symmetric
difference of two of the sets is a union of two colour classes, so such a cycle would be
monochromatic, which a proper colouring forbids. Hence every edge lies in exactly two cycles of
the cover. Every cycle of `S` is a component of `C` (its neighbourhoods are saturated in `S`),
so it belongs to the cover.

Remaining split (graphs with no proper 3-edge-colouring, i.e. snarks):
* `H1`: `G` is triangle-free.
* `H2`: `G` contains a triangle.
-/

open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R3

/-- Triangle-free case without a proper 3-edge-colouring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V →
    Even (Fintype.card V) →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w)) →
    G.CliqueFree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

/-- Case with a triangle and without a proper 3-edge-colouring. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V →
    Even (Fintype.card V) →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w)) →
    ¬ G.CliqueFree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

section Basic

/-- Membership bit of an edge (with `S`-bit `s` and colour `col`) in the even set indexed by
`r`: `C`, `A △ C`, `B △ C` or `A △ B △ C`. -/
private def bit (s : Bool) (col : Fin 3) (r : Bool × Bool) : Bool :=
  s ^^ (r.1 && decide (col ≠ 2)) ^^ (r.2 && decide (col ≠ 1))

private theorem bit_two : ∀ (s : Bool) (col : Fin 3), ∃ p q : Bool × Bool, p ≠ q ∧
    bit s col p = true ∧ bit s col q = true ∧
    ∀ r, bit s col r = true → r = p ∨ r = q := by
  decide

private theorem bit_det : ∀ (s₁ s₂ : Bool) (c₁ c₂ : Fin 3) (p q : Bool × Bool), p ≠ q →
    bit s₁ c₁ p = true → bit s₁ c₁ q = true → bit s₂ c₂ p = true → bit s₂ c₂ q = true →
    c₁ = c₂ := by
  decide

private theorem bit_even : ∀ (s : Fin 3 → Bool) (r : Bool × Bool),
    ((Finset.univ.filter fun i => s i = true).card = 0 ∨
      (Finset.univ.filter fun i => s i = true).card = 2) →
    ((Finset.univ.filter fun i => bit (s i) i r = true).card = 0 ∨
      (Finset.univ.filter fun i => bit (s i) i r = true).card = 2) := by
  decide

private theorem bit_ff (s : Bool) (col : Fin 3) : bit s col (false, false) = s := by
  cases s <;> rfl

variable {V : Type} {G : SimpleGraph V}

open Classical in
/-- The `S`-bit of a pair of vertices. -/
private noncomputable def sb (S : G.Subgraph) (u v : V) : Bool := decide (S.Adj u v)

private theorem sb_iff (S : G.Subgraph) (u v : V) : sb S u v = true ↔ S.Adj u v := by
  unfold sb
  simp

private theorem sb_comm (S : G.Subgraph) (u v : V) : sb S u v = sb S v u := by
  unfold sb
  exact decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩

/-- The even subgraph indexed by `r`. -/
private def X (G : SimpleGraph V) (c : Sym2 V → Fin 3) (S : G.Subgraph) (r : Bool × Bool) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ bit (sb S u v) (c s(u, v)) r = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap, sb_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- The connected component of `u` in `X r`, as a subgraph of `G`. -/
private def comp (c : Sym2 V → Fin 3) (S : G.Subgraph) (r : Bool × Bool) (u : V) :
    G.Subgraph where
  verts := {x | (X G c S r).Reachable u x}
  Adj x y := (X G c S r).Adj x y ∧ (X G c S r).Reachable u x
  adj_sub h := h.1.1
  edge_vert h := h.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩

private theorem comp_connected (c : Sym2 V → Fin 3) (S : G.Subgraph) (r : Bool × Bool)
    (u : V) : (comp c S r u).Connected := by
  have hu : u ∈ (comp c S r u).verts := SimpleGraph.Reachable.refl u
  have key : ∀ (a b : V) (p : (X G c S r).Walk a b) (ha : a ∈ (comp c S r u).verts),
      (comp c S r u).coe.Reachable ⟨a, ha⟩ ⟨b, (show (X G c S r).Reachable u b from
        ha.trans p.reachable)⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact SimpleGraph.Reachable.refl _
    | cons h p ih =>
      intro ha
      have ha' : _ ∈ (comp c S r u).verts :=
        (show (X G c S r).Reachable u _ from ha.trans h.reachable)
      have hstep : (comp c S r u).coe.Adj ⟨_, ha⟩ ⟨_, ha'⟩ := ⟨h, ha⟩
      exact hstep.reachable.trans (ih ha')
  rw [SimpleGraph.Subgraph.connected_iff]
  refine ⟨?_, ⟨u, hu⟩⟩
  have hpre : (comp c S r u).coe.Preconnected := by
    intro x y
    obtain ⟨p⟩ := x.2
    obtain ⟨q⟩ := y.2
    exact (key u x.1 p hu).symm.trans (key u y.1 q hu)
  exact ⟨hpre⟩

/-- At each vertex of a properly 3-edge-coloured cubic graph the three colours appear on three
neighbours, and every neighbour is the one carrying its colour. -/
private theorem rainbow [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (c : Sym2 V → Fin 3)
    (hc : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) (w : V) :
    ∃ y : Fin 3 → V, (∀ i, G.Adj w (y i)) ∧ (∀ i, c s(w, y i) = i) ∧
      ∀ z, G.Adj w z → z = y (c s(w, z)) := by
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := G.neighborFinset w)
    (t := (Finset.univ : Finset (Fin 3))) (fun a _ => c s(w, a))
    (fun _ _ => Finset.mem_univ _)
    (by
      intro a₁ a₂ ha₁ ha₂ heq
      by_contra hne
      exact hc w a₁ a₂ ((G.mem_neighborFinset w a₁).mp ha₁)
        ((G.mem_neighborFinset w a₂).mp ha₂) hne heq)
    (by rw [G.card_neighborFinset_eq_degree, hreg w]; simp)
  have hsurj' : ∀ i : Fin 3, ∃ a, G.Adj w a ∧ c s(w, a) = i := by
    intro i
    obtain ⟨a, ha, h⟩ := hsurj i (Finset.mem_univ _)
    exact ⟨a, (G.mem_neighborFinset w a).mp ha, h.symm⟩
  choose y hy hyc using hsurj'
  refine ⟨y, hy, hyc, ?_⟩
  intro z hz
  by_contra hne
  exact hc w z (y (c s(w, z))) hz (hy _) hne (by rw [hyc])

/-- Every vertex has degree `0` or `2` in each of the four even subgraphs. -/
private theorem X_deg [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (c : Sym2 V → Fin 3)
    (hc : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (S : G.Subgraph) (hS : IsTwoRegular S) (r : Bool × Bool) (w : V)
    (hw : ∃ z, (X G c S r).Adj w z) : {z | (X G c S r).Adj w z}.ncard = 2 := by
  classical
  obtain ⟨y, hy, hyc, hyall⟩ := rainbow hreg c hc w
  have hyinj : Function.Injective y := by
    intro i j h
    rw [← hyc i, ← hyc j, h]
  have hset : {z | (X G c S r).Adj w z} =
      ↑((Finset.univ.filter fun i : Fin 3 => bit (sb S w (y i)) i r = true).image y) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hb⟩
      refine ⟨c s(w, z), ?_, (hyall z hz).symm⟩
      rw [← hyall z hz]
      exact hb
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hy i, ?_⟩
      rw [hyc i]
      exact hi
  have hP : (Finset.univ.filter fun i : Fin 3 => sb S w (y i) = true).card = 0 ∨
      (Finset.univ.filter fun i : Fin 3 => sb S w (y i) = true).card = 2 := by
    by_cases hwS : w ∈ S.verts
    · right
      have h2 := hS w hwS
      have hSset : S.neighborSet w =
          ↑((Finset.univ.filter fun i : Fin 3 => sb S w (y i) = true).image y) := by
        ext z
        simp only [SimpleGraph.Subgraph.mem_neighborSet, Finset.coe_image, Set.mem_image,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, sb_iff]
        constructor
        · intro hz
          have hzG := S.adj_sub hz
          refine ⟨c s(w, z), ?_, (hyall z hzG).symm⟩
          rw [← hyall z hzG]
          exact hz
        · rintro ⟨i, hi, rfl⟩
          exact hi
      rw [hSset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hyinj] at h2
      exact h2
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      rw [sb_iff] at hi
      exact hwS (S.edge_vert hi)
  have hE := bit_even (fun i => sb S w (y i)) r hP
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hyinj]
  rcases hE with h0 | h2
  · exfalso
    obtain ⟨z, hz⟩ := hw
    have hz' : z ∈ {z | (X G c S r).Adj w z} := hz
    rw [hset, Finset.mem_coe, Finset.mem_image] at hz'
    obtain ⟨i, hi, _⟩ := hz'
    exact Finset.card_ne_zero_of_mem hi h0
  · exact h2

/-- Two connected subgraphs whose neighbourhoods are saturated in the same graph `H` and
which share a vertex have the same vertices. -/
private theorem sat_sub {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K.verts ⊆ K'.verts := by
  intro x hx
  obtain ⟨⟨hpre⟩, _⟩ := SimpleGraph.Subgraph.connected_iff.mp hK
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨x, hx⟩
  have key : ∀ (a b : K.verts) (_ : K.coe.Walk a b), a.1 ∈ K'.verts → b.1 ∈ K'.verts := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      apply ih
      have h1 : H.Adj _ _ := (hsK _ (Subtype.prop _) _).mp h
      exact K'.edge_vert ((hsK' _ ha _).mpr h1).symm
  exact key _ _ p hu'

private theorem sat_eq {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hK' : K'.Connected) (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K = K' := by
  have hv : K.verts = K'.verts :=
    Set.Subset.antisymm (sat_sub hK hsK hsK' hu hu') (sat_sub hK' hsK' hsK hu' hu)
  refine SimpleGraph.Subgraph.ext hv ?_
  funext x y
  apply propext
  by_cases hx : x ∈ K.verts
  · rw [hsK x hx, hsK' x (hv ▸ hx)]
  · have hx' : x ∉ K'.verts := hv ▸ hx
    exact iff_of_false (fun h => hx (K.edge_vert h)) (fun h => hx' (K'.edge_vert h))

/-- **3-edge-colourable case.** A properly 3-edge-coloured cubic graph has, for every
2-regular subgraph `S`, a cycle double cover containing every cycle of `S`. -/
private theorem core [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (c : Sym2 V → Fin 3)
    (hc : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (S : G.Subgraph) (hS : IsTwoRegular S) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  classical
  let 𝒞 : Set G.Subgraph := {K | IsCycleSubgraph K ∧
    ∃ r, ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ (X G c S r).Adj x y}
  have hcomp : ∀ r u v, (X G c S r).Adj u v → comp c S r u ∈ 𝒞 := by
    intro r u v huv
    refine ⟨⟨comp_connected c S r u, ?_⟩, r, fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩⟩
    intro x hx
    have hn : (comp c S r u).neighborSet x = {z | (X G c S r).Adj x z} := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    rw [hn]
    apply X_deg hreg c hc S hS r x
    by_cases hxu : x = u
    · subst hxu
      exact ⟨v, huv⟩
    · obtain ⟨p⟩ := (show (X G c S r).Reachable u x from hx).symm
      cases p with
      | nil => exact absurd rfl hxu
      | cons h _ => exact ⟨_, h⟩
  refine ⟨𝒞, fun C hC => hC.1, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
    have huv : G.Adj u v := he
    obtain ⟨p, q, hpq, hp, hq, hall⟩ := bit_two (sb S u v) (c s(u, v))
    have hXp : (X G c S p).Adj u v := ⟨huv, hp⟩
    have hXq : (X G c S q).Adj u v := ⟨huv, hq⟩
    have hKp := hcomp p u v hXp
    have hKq := hcomp q u v hXq
    have hu_p : u ∈ (comp c S p u).verts := SimpleGraph.Reachable.refl u
    have hne : comp c S p u ≠ comp c S q u := by
      intro heq
      obtain ⟨y₁, y₂, hy12, hys⟩ := Set.ncard_eq_two.mp (hKp.1.2 u hu_p)
      have hy1 : (comp c S p u).Adj u y₁ := by
        have : y₁ ∈ (comp c S p u).neighborSet u := by rw [hys]; exact Set.mem_insert _ _
        exact this
      have hy2 : (comp c S p u).Adj u y₂ := by
        have : y₂ ∈ (comp c S p u).neighborSet u := by
          rw [hys]; exact Set.mem_insert_of_mem _ rfl
        exact this
      have hy1' : (comp c S q u).Adj u y₁ := heq ▸ hy1
      have hy2' : (comp c S q u).Adj u y₂ := heq ▸ hy2
      exact hc u y₁ y₂ hy1.1.1 hy2.1.1 hy12
        (bit_det _ _ _ _ p q hpq hy1.1.2 hy1'.1.2 hy2.1.2 hy2'.1.2)
    have hset : {C ∈ 𝒞 | s(u, v) ∈ C.edgeSet} = {comp c S p u, comp c S q u} := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hKc, r, hr⟩, hK⟩
        have hKuv : K.Adj u v := hK
        have huK : u ∈ K.verts := K.edge_vert hKuv
        have hXr : (X G c S r).Adj u v := (hr u huK v).mp hKuv
        rcases hall r hXr.2 with h | h
        · left
          subst h
          exact sat_eq hKc.1 (comp_connected c S _ u) hr
            (fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) huK (SimpleGraph.Reachable.refl u)
        · right
          subst h
          exact sat_eq hKc.1 (comp_connected c S _ u) hr
            (fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) huK (SimpleGraph.Reachable.refl u)
      · rintro (rfl | rfl)
        · exact ⟨hKp, ⟨hXp, SimpleGraph.Reachable.refl u⟩⟩
        · exact ⟨hKq, ⟨hXq, SimpleGraph.Reachable.refl u⟩⟩
    rw [hset, Set.ncard_pair hne]
  · intro C hCS hC
    refine ⟨hC, (false, false), ?_⟩
    intro x hx y
    show C.Adj x y ↔ G.Adj x y ∧ bit (sb S x y) (c s(x, y)) (false, false) = true
    rw [bit_ff, sb_iff]
    constructor
    · intro h
      exact ⟨C.adj_sub h, hCS.2 h⟩
    · rintro ⟨_, hxy⟩
      have hsub : C.neighborSet x ⊆ S.neighborSet x := fun _ h => hCS.2 h
      have heq : C.neighborSet x = S.neighborSet x :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hS x (hCS.1 hx), hC.2 x hx])
      have hy : y ∈ S.neighborSet x := hxy
      rw [← heq] at hy
      exact hy

end Basic

theorem main : H1 → H2 →
    OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1.H2 := by
  intro h1 h2 V _ G _ h6 hev hconn hreg S hSne hS hdel
  by_cases hcol : ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w)
  · obtain ⟨c, hc⟩ := hcol
    exact core hreg c hc S hS
  · by_cases htri : G.CliqueFree 3
    · exact h1 V G h6 hev hconn hreg hcol htri S hSne hS hdel
    · exact h2 V G h6 hev hconn hreg hcol htri S hSne hS hdel

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R3
