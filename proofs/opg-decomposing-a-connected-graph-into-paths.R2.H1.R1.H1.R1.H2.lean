import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1
import Mathlib

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

/-!
# Splicing two rooted path covers at a separating vertex

A path decomposition is recorded as a multiset of packed paths whose edge
multisets add up to the edge set without repetition. The cover of the second
side loses its pendant edge. If that leaves a trivial path, the count drops by
one directly. Otherwise the remaining piece starts at the separator, and a
parity count of edge ends there gives a second path with exactly one end at
the separator. The path of the first side through the separator is cut there,
and its two halves are extended by these two paths.
-/

namespace OMASplice

section Generic

variable {W : Type}

/-- Edge multiset of a packed walk. -/
abbrev E {F : SimpleGraph W} (p : Σ u v : W, F.Walk u v) : Multiset (Sym2 W) :=
  (p.2.2.edges : Multiset (Sym2 W))

/-- The family covers every edge exactly once. -/
def Ex (F : SimpleGraph W) (M : Multiset (Σ u v : W, F.Walk u v)) : Prop :=
  (M.bind E).Nodup ∧ ∀ e, e ∈ M.bind E ↔ e ∈ F.edgeSet

theorem hpd_to {F : SimpleGraph W} {m : ℕ} (h : HasPathDecomposition F m) :
    ∃ M : Multiset (Σ u v : W, F.Walk u v), M.card = m ∧ (∀ p ∈ M, p.2.2.IsPath) ∧ Ex F M := by
  classical
  obtain ⟨P, hP, hu⟩ := h
  have hT : (Finset.univ.val.map P).bind E = Finset.univ.val.bind (fun i => E (P i)) := by
    simp only [Multiset.bind, Multiset.map_map, Function.comp_def]
  refine ⟨Finset.univ.val.map P, by simp, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hp
    exact hP i
  · rw [hT, Multiset.nodup_bind]
    refine ⟨fun i _ => Multiset.coe_nodup.mpr (hP i).isTrail.edges_nodup, ?_⟩
    refine Multiset.Nodup.pairwise ?_ Finset.univ.nodup
    intro i _ j _ hij
    refine Multiset.disjoint_left.mpr fun {e} hi hj => hij ?_
    have hi' : e ∈ (P i).2.2.edges := Multiset.mem_coe.mp hi
    have hj' : e ∈ (P j).2.2.edges := Multiset.mem_coe.mp hj
    exact (hu e ((P i).2.2.edges_subset_edgeSet hi')).unique hi' hj'
  · intro e
    rw [hT, Multiset.mem_bind]
    constructor
    · rintro ⟨i, -, hi⟩
      exact (P i).2.2.edges_subset_edgeSet (Multiset.mem_coe.mp hi)
    · intro he
      obtain ⟨i, hi, -⟩ := hu e he
      exact ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), Multiset.mem_coe.mpr hi⟩

theorem hpd_of {F : SimpleGraph W} (M : Multiset (Σ u v : W, F.Walk u v))
    (hP : ∀ p ∈ M, p.2.2.IsPath) (hM : Ex F M) : HasPathDecomposition F M.card := by
  classical
  obtain ⟨hn, hmem⟩ := hM
  have hML : M = (M.toList : Multiset _) := (Multiset.coe_toList M).symm
  have hlen : M.toList.length = M.card := Multiset.length_toList M
  have hT : M.bind E = ((M.toList.flatMap fun p => p.2.2.edges : List _) : Multiset _) := by
    conv_lhs => rw [hML]
    rw [Multiset.coe_bind]
  have hnd : (M.toList.flatMap fun p => p.2.2.edges).Nodup := by
    rw [hT] at hn; exact Multiset.coe_nodup.mp hn
  rw [List.nodup_flatMap] at hnd
  have hpw := List.pairwise_iff_get.mp hnd.2
  refine ⟨fun i => M.toList.get (Fin.cast hlen.symm i), fun i => hP _ ?_, ?_⟩
  · exact Multiset.mem_toList.mp (List.get_mem _ _)
  · intro e he
    have heT := (hmem e).mpr he
    rw [hT, Multiset.mem_coe, List.mem_flatMap] at heT
    obtain ⟨p, hpL, hep⟩ := heT
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpL
    refine ⟨Fin.cast hlen i, by simpa using hep, ?_⟩
    intro j hj
    by_contra hne
    have hij : Fin.cast hlen.symm j ≠ i := fun h => hne (by rw [← h]; rfl)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpw _ _ h hj hep
    · exact hpw _ _ h hep hj

/-- A vertex without neighbours is never visited by a walk that starts elsewhere. -/
theorem avoid {F : SimpleGraph W} {z : W} (hz : ∀ w, ¬ F.Adj z w) :
    ∀ {a b : W} (p : F.Walk a b), a ≠ z → z ∉ p.support := by
  intro a b p
  induction p with
  | nil => intro h hm; simp at hm; exact h hm.symm
  | @cons a c b hac q ih =>
    intro h hm
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · exact h hm.symm
    · exact ih (fun hc => hz a (hc ▸ hac.symm)) hm

/-- Parity of the number of edges at `v` along a walk. -/
theorem walk_parity [DecidableEq W] {F : SimpleGraph W} (v : W) :
    ∀ {a b : W} (p : F.Walk a b),
      Even (p.edges.countP (fun e => v ∈ e) + (if a = v then 1 else 0) + (if b = v then 1 else 0)) := by
  intro a b p
  induction p with
  | nil => rename_i u; split_ifs <;> simp
  | @cons a c b hac q ih =>
    rw [Walk.edges_cons, List.countP_cons]
    have hne : a ≠ c := hac.ne
    have key : (if decide (v ∈ s(a, c)) = true then 1 else 0) =
        (if a = v then 1 else 0) + (if c = v then 1 else 0) := by
      by_cases h1 : a = v
      · subst h1
        have h2 : c ≠ a := hne.symm
        simp [h2]
      · by_cases h2 : c = v
        · subst h2
          simp [h1]
        · have h3 : ¬ (v = a ∨ v = c) := by
            rintro (h | h)
            · exact h1 h.symm
            · exact h2 h.symm
          simp [h1, h2, h3]
    rw [key]
    rw [Nat.even_iff] at ih ⊢
    split_ifs at ih ⊢ <;> omega

theorem append_path {F : SimpleGraph W} {x l y : W}
    (p : F.Walk x l) (q : F.Walk l y) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ v ∈ p.support, ∀ w ∈ q.support.tail, v ≠ w) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  have qr := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at qr
  refine ⟨hp.support_nodup, qr.2, ?_⟩
  intro v hv hqv
  exact meet v hv v hqv rfl

end Generic

section Star

variable {V : Type}

theorem adj_none {α : Type} (H : SimpleGraph α) (ρ : α) (i : Fin 1) (b : α) :
    (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) H ρ).Adj
      none (some (i, b)) ↔ b = ρ := Iff.rfl

theorem adj_some_none {α : Type} (H : SimpleGraph α) (ρ : α) (i : Fin 1) (b : α) :
    (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) H ρ).Adj
      (some (i, b)) none ↔ b = ρ := Iff.rfl

theorem adj_some {α : Type} (H : SimpleGraph α) (ρ : α) (i j : Fin 1) (a b : α) :
    (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) H ρ).Adj
      (some (i, a)) (some (j, b)) ↔ i = j ∧ H.Adj a b := Iff.rfl

theorem not_adj_nn {α : Type} (H : SimpleGraph α) (ρ : α) :
    ¬ (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) H ρ).Adj
      none none := id

theorem hub_nbr {α : Type} (H : SimpleGraph α) (ρ : α) (w : Option (Fin 1 × α))
    (h : (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) H ρ).Adj
      none w) : w = some (0, ρ) := by
  rcases w with _ | ⟨i, b⟩
  · exact (not_adj_nn H ρ h).elim
  · rw [(adj_none H ρ i b).mp h, Subsingleton.elim i 0]

/-- Vertices of a side, placed in the host star. -/
def fA (A : Set V) : Option (Fin 1 × A) → Option (Fin 1 × V) :=
  Option.map (Prod.map id Subtype.val)

theorem fA_inj (A : Set V) : Function.Injective (fA A) := by
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [fA, Option.map_some, Option.some.injEq, Prod.map, Prod.mk.injEq, id] at h
    rw [h.1, Subtype.ext h.2]

theorem fA_val (A : Set V) (z : Option (Fin 1 × A)) (i : Fin 1) (c : V)
    (h : fA A z = some (i, c)) : c ∈ A := by
  rcases z with _ | ⟨j, a⟩
  · cases h
  · simp only [fA, Option.map_some, Option.some.injEq, Prod.map, Prod.mk.injEq, id] at h
    rw [← h.2]
    exact a.property

/-- The first side maps into the host star. -/
def homA (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A) :
    OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      (G.induce A) (⟨r, hr⟩ : A) →g
    OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r where
  toFun := fA A
  map_rel' := by
    rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
    · exact (not_adj_nn _ _ h).elim
    · exact (adj_none G r j b.val).mpr (congrArg Subtype.val ((adj_none _ _ j b).mp h))
    · exact (adj_some_none G r i a.val).mpr
        (congrArg Subtype.val ((adj_some_none _ _ i a).mp h))
    · obtain ⟨hij, hab⟩ := (adj_some _ _ i j a b).mp h
      exact (adj_some G r i j a.val b.val).mpr ⟨hij, hab⟩

/-- The second side without its pendant edge maps into the host star. -/
def homB (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V) :
    (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))} →g
    OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r where
  toFun := fA B
  map_rel' := by
    rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
    · exact (not_adj_nn _ _ (deleteEdges_adj.mp h).1).elim
    · exfalso
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
      obtain rfl := (adj_none _ _ j b).mp h1
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact h2 (Set.mem_singleton _)
    · exfalso
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
      obtain rfl := (adj_some_none _ _ i a).mp h1
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h2 (by rw [Sym2.eq_swap]; exact Set.mem_singleton _)
    · obtain ⟨hij, hab⟩ := (adj_some _ _ i j a b).mp (deleteEdges_adj.mp h).1
      exact (adj_some G r i j a.val b.val).mpr ⟨hij, hab⟩

theorem none_isolated (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) :
    ∀ w, ¬ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))}).Adj none w := by
  intro w h
  obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
  obtain rfl := hub_nbr _ _ w h1
  exact h2 (Set.mem_singleton _)

/-- Edges of the host star come from exactly one side. -/
theorem host_edge (G : SimpleGraph V) (A B : Set V) (x r : V) (hr : r ∈ A) (hx : x ∈ B)
    (hE : ∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (e : Sym2 (Option (Fin 1 × V)))
    (he : e ∈ (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      G r).edgeSet) :
    (∃ e' ∈ (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      (G.induce A) (⟨r, hr⟩ : A)).edgeSet, Sym2.map (fA A) e' = e) ∨
    (∃ e' ∈ (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      (G.induce B) (⟨x, hx⟩ : B)).edgeSet,
        e' ≠ s(none, some (0, ⟨x, hx⟩)) ∧ Sym2.map (fA B) e' = e) := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with _ | ⟨i, u⟩ <;> rcases w with _ | ⟨j, w⟩
    · exact (not_adj_nn _ _ he).elim
    · have hw : w = r := (adj_none _ _ j w).mp he
      exact Or.inl ⟨s(none, some (j, ⟨r, hr⟩)), (adj_none (G.induce A) _ j _).mpr rfl, by rw [hw]; rfl⟩
    · have hu : u = r := (adj_some_none _ _ i u).mp he
      exact Or.inl ⟨s(some (i, ⟨r, hr⟩), none), (adj_some_none (G.induce A) _ i _).mpr rfl, by rw [hu]; rfl⟩
    · obtain ⟨hij, huw⟩ := (adj_some _ _ i j u w).mp he
      rcases hE u w huw with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · exact Or.inl ⟨s(some (i, ⟨u, hu⟩), some (j, ⟨w, hw⟩)),
          (adj_some (G.induce A) (⟨r, hr⟩ : A) i j _ _).mpr ⟨hij, huw⟩, rfl⟩
      · refine Or.inr ⟨s(some (i, ⟨u, hu⟩), some (j, ⟨w, hw⟩)),
          (adj_some (G.induce B) (⟨x, hx⟩ : B) i j _ _).mpr ⟨hij, huw⟩, ?_, rfl⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> cases h

theorem sides_disjoint (G : SimpleGraph V) (A B : Set V) (x : V) (hx : x ∈ B)
    (hI : A ∩ B = {x}) (e1 : Sym2 (Option (Fin 1 × A))) (e2 : Sym2 (Option (Fin 1 × B)))
    (h2 : e2 ∈ (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
      (G.induce B) (⟨x, hx⟩ : B)).edgeSet) (hne : e2 ≠ s(none, some (0, ⟨x, hx⟩)))
    (heq : Sym2.map (fA A) e1 = Sym2.map (fA B) e2) : False := by
  have inter : ∀ c, c ∈ A → c ∈ B → c = x := by
    intro c h1 h2
    have h : c ∈ A ∩ B := ⟨h1, h2⟩
    rw [hI] at h
    exact h
  induction e2 using Sym2.ind with
  | _ u w =>
    rw [SimpleGraph.mem_edgeSet] at h2
    rcases u with _ | ⟨i, u⟩ <;> rcases w with _ | ⟨j, w⟩
    · exact not_adj_nn _ _ h2
    · obtain rfl := (adj_none _ _ j w).mp h2
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact hne rfl
    · obtain rfl := (adj_some_none _ _ i u).mp h2
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hne Sym2.eq_swap
    · obtain ⟨-, huw⟩ := (adj_some _ _ i j u w).mp h2
      have mu : some (i, u.val) ∈ Sym2.map (fA A) e1 := by
        rw [heq, Sym2.map_mk]; exact Sym2.mem_mk_left _ _
      have mw : some (j, w.val) ∈ Sym2.map (fA A) e1 := by
        rw [heq, Sym2.map_mk]; exact Sym2.mem_mk_right _ _
      obtain ⟨z1, -, hz1⟩ := Sym2.mem_map.mp mu
      obtain ⟨z2, -, hz2⟩ := Sym2.mem_map.mp mw
      have hu := inter _ (fA_val A z1 i _ hz1) u.property
      have hw := inter _ (fA_val A z2 j _ hz2) w.property
      exact huw.ne (Subtype.ext (hu.trans hw.symm))

/-- Images of first-side vertices never meet second-side vertices other than the separator. -/
theorem sep (A B : Set V) (x : V) (hx : x ∈ B) (hI : A ∩ B = {x})
    (z0 : Option (Fin 1 × A)) (z1 : Option (Fin 1 × B))
    (h1 : z1 ≠ none) (h2 : z1 ≠ some (0, ⟨x, hx⟩)) : fA A z0 ≠ fA B z1 := by
  intro h
  rcases z1 with _ | ⟨i, b⟩
  · exact h1 rfl
  · have hb : b.val ∈ A := fA_val A z0 i b.val h
    have hbx : b.val = x := by
      have hm : b.val ∈ A ∩ B := ⟨hb, b.property⟩
      rw [hI] at hm
      exact hm
    apply h2
    have hb' : b = ⟨x, hx⟩ := Subtype.ext hbx
    rw [Subsingleton.elim i 0, hb']

end Star

/-- The pendant edge at a leaf begins the unique path through it. -/
theorem from_hub {W : Type} {F : SimpleGraph W} {z0 v0 : W}
    (nb : ∀ w, F.Adj z0 w → w = v0) {w : W} (q : F.Walk z0 w) (hq : q.IsPath) :
    q.edges = [] ∨ ∃ (y : W) (q' : F.Walk v0 y), q'.IsPath ∧ q.edges = s(z0, v0) :: q'.edges := by
  cases q with
  | nil => exact Or.inl rfl
  | @cons _ c _ h q' =>
    have hc := nb c h
    subst hc
    exact Or.inr ⟨_, q', ((Walk.cons_isPath_iff h q').mp hq).1, rfl⟩

theorem pend {W : Type} [DecidableEq W] {F : SimpleGraph W} {z0 v0 : W}
    (nb : ∀ w, F.Adj z0 w → w = v0) {u w : W} (p : F.Walk u w) (hp : p.IsPath)
    (hmem : s(z0, v0) ∈ p.edges) :
    ∃ (y : W) (q : F.Walk v0 y), q.IsPath ∧
      (p.edges : Multiset (Sym2 W)) = s(z0, v0) ::ₘ (q.edges : Multiset (Sym2 W)) := by
  have hz : z0 ∈ p.support := p.fst_mem_support_of_mem_edges hmem
  have hsplit : p.edges = (p.takeUntil z0 hz).edges ++ (p.dropUntil z0 hz).edges := by
    rw [← Walk.edges_append, Walk.take_spec]
  have h1 := from_hub nb (p.takeUntil z0 hz).reverse (hp.takeUntil hz).reverse
  have h2 := from_hub nb (p.dropUntil z0 hz) (hp.dropUntil hz)
  rw [Walk.edges_reverse] at h1
  rcases h1 with h1 | ⟨y1, q1, hq1, e1⟩ <;> rcases h2 with h2 | ⟨y2, q2, hq2, e2⟩
  · exfalso
    rw [hsplit, List.reverse_eq_nil_iff.mp h1, h2] at hmem
    simp at hmem
  · refine ⟨y2, q2, hq2, ?_⟩
    rw [hsplit, List.reverse_eq_nil_iff.mp h1, e2]
    rfl
  · refine ⟨y1, q1, hq1, ?_⟩
    have ht : (p.takeUntil z0 hz).edges = (s(z0, v0) :: q1.edges).reverse := by
      rw [← e1, List.reverse_reverse]
    rw [hsplit, ht, h2, List.append_nil, Multiset.coe_reverse]
    rfl
  · exfalso
    have ht : (p.takeUntil z0 hz).edges = (s(z0, v0) :: q1.edges).reverse := by
      rw [← e1, List.reverse_reverse]
    have left : s(z0, v0) ∈ (p.takeUntil z0 hz).edges := by rw [ht]; simp
    have right : s(z0, v0) ∈ (p.dropUntil z0 hz).edges := by rw [e2]; simp
    exact (hp.isTrail.disjoint_edges_takeUntil_dropUntil hz) left right

theorem odd_exists {X Y : Type} (P : Y → Prop) [DecidablePred P] (f : X → Multiset Y) :
    ∀ s : Multiset X, Odd ((s.bind f).countP P) → ∃ p ∈ s, Odd ((f p).countP P) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro h; simp at h
  | cons p s ih =>
    intro h
    rw [Multiset.cons_bind, Multiset.countP_add] at h
    by_cases hp : Odd ((f p).countP P)
    · exact ⟨p, Multiset.mem_cons_self _ _, hp⟩
    · have hs : Odd ((s.bind f).countP P) := by
        rw [Nat.not_odd_iff_even] at hp
        exact (Nat.odd_add'.mp h).mpr hp
      obtain ⟨q, hq, hq'⟩ := ih hs
      exact ⟨q, Multiset.mem_cons_of_mem hq, hq'⟩

section Main

variable {V : Type}

/-- Packed first-side paths, moved into the host star. -/
def liftA (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A)
    (p : Σ u v : Option (Fin 1 × A), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v) :
    Σ u v : Option (Fin 1 × V), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r).Walk u v :=
  ⟨_, _, p.2.2.map (homA G A r hr)⟩

theorem liftA_path (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A)
    (p : Σ u v : Option (Fin 1 × A), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v) (hp : p.2.2.IsPath) :
    (liftA G A r hr p).2.2.IsPath :=
  hp.map (fA_inj A)

theorem liftA_E (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A)
    (p : Σ u v : Option (Fin 1 × A), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v) :
    E (liftA G A r hr p) = (E p).map (Sym2.map (fA A)) := by
  show ((p.2.2.map (homA G A r hr)).edges : Multiset (Sym2 (Option (Fin 1 × V)))) = _
  rw [Walk.edges_map, ← Multiset.map_coe]
  rfl

/-- Packed second-side paths avoiding the pendant edge, moved into the host star. -/
noncomputable def liftB (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V)
    (p : Σ u v : Option (Fin 1 × B), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) :
    Σ u v : Option (Fin 1 × V), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r).Walk u v := by
  classical
  exact if h : ∀ e ∈ p.2.2.edges, e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))}).edgeSet then
    ⟨_, _, (p.2.2.transfer _ h).map (homB G B x hx r)⟩
  else ⟨none, none, Walk.nil⟩

theorem liftB_path (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V)
    (p : Σ u v : Option (Fin 1 × B), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) (hp : p.2.2.IsPath) :
    (liftB G B x hx r p).2.2.IsPath := by
  unfold liftB
  by_cases h : ∀ e ∈ p.2.2.edges, e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))}).edgeSet
  · rw [dif_pos h]
    exact Walk.IsPath.map (f := homB G B x hx r) (fA_inj B) (hp.transfer h)
  · rw [dif_neg h]
    exact Walk.IsPath.nil

theorem avoid_hub (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) {u v : Option (Fin 1 × B)}
    (p : (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) (h : (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ (p.edges : Multiset _)) :
    ∀ e ∈ p.edges, e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))}).edgeSet := by
  intro e he
  rw [edgeSet_deleteEdges]
  refine ⟨p.edges_subset_edgeSet he, fun h' => h ?_⟩
  rw [Set.mem_singleton_iff] at h'
  rw [← h']
  exact Multiset.mem_coe.mpr he

theorem liftB_E (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V)
    (p : Σ u v : Option (Fin 1 × B), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) (h : (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ E p) :
    E (liftB G B x hx r p) = (E p).map (Sym2.map (fA B)) := by
  have hc := avoid_hub G B x hx p.2.2 h
  unfold liftB
  rw [dif_pos hc]
  show (((p.2.2.transfer _ hc).map (homB G B x hx r)).edges : Multiset (Sym2 (Option (Fin 1 × V)))) = _
  rw [Walk.edges_map, Walk.edges_transfer, ← Multiset.map_coe]
  rfl

theorem bind_liftA (G : SimpleGraph V) (A : Set V) (r : V) (hr : r ∈ A)
    (s : Multiset (Σ u v : Option (Fin 1 × A), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v)) :
    (s.map (liftA G A r hr)).bind E = (s.bind E).map (Sym2.map (fA A)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.map_cons, Multiset.cons_bind, Multiset.cons_bind, Multiset.map_add, ih,
      liftA_E]

theorem bind_liftB (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B) (r : V)
    (s : Multiset (Σ u v : Option (Fin 1 × B), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v))
    (hs : ∀ p ∈ s, (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ E p) :
    (s.map (liftB G B x hx r)).bind E = (s.bind E).map (Sym2.map (fA B)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.map_cons, Multiset.cons_bind, Multiset.cons_bind, Multiset.map_add,
      ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)),
      liftB_E G B x hx r p (hs p (Multiset.mem_cons_self _ _))]

/-- Edge ends at the separator: the pendant edge plus the degree inside the second side. -/
theorem hub_count [DecidableEq V] [Finite V] (G : SimpleGraph V) (B : Set V) (x : V) (hx : x ∈ B)
    (MB : Multiset (Σ u v : Option (Fin 1 × B), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v)) (hMB : Ex (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)) MB) :
    (MB.bind E).countP (fun e => (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) ∈ e) = ((G.induce B).neighborSet ⟨x, hx⟩).ncard + 1 := by
  have hN : ((G.induce B).neighborSet ⟨x, hx⟩).Finite := Set.toFinite _
  have key : (MB.bind E).filter (fun e => (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) ∈ e) =
      (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ::ₘ hN.toFinset.val.map (fun b => s((some (0, ⟨x, hx⟩) : Option (Fin 1 × B)), some (0, b))) := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.filter _ hMB.1) ?_).mpr ?_
    · refine Multiset.nodup_cons.mpr ⟨?_, Multiset.Nodup.map ?_ hN.toFinset.nodup⟩
      · intro h
        obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
        have hn : (none : Option (Fin 1 × B)) ∈ s((some (0, ⟨x, hx⟩) : Option (Fin 1 × B)), some (0, b)) := by
          rw [hb]; exact Sym2.mem_mk_left _ _
        simp at hn
      · intro b b' h
        have := Sym2.congr_right.mp h
        simpa using this
    · intro e
      rw [Multiset.mem_filter, hMB.2 e, Multiset.mem_cons, Multiset.mem_map]
      constructor
      · rintro ⟨he, hv⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
        rw [SimpleGraph.mem_edgeSet] at he
        rcases w with _ | ⟨i, b⟩
        · exact Or.inl Sym2.eq_swap
        · obtain ⟨hi, hb⟩ := (adj_some _ _ 0 i _ b).mp he
          subst hi
          exact Or.inr ⟨b, Finset.mem_val.mpr ((Set.Finite.mem_toFinset hN).mpr hb), rfl⟩
      · rintro (rfl | ⟨b, hb, rfl⟩)
        · exact ⟨(adj_none (G.induce B) _ 0 _).mpr rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨(adj_some (G.induce B) (⟨x, hx⟩ : B) 0 0 _ b).mpr
            ⟨rfl, (Set.Finite.mem_toFinset hN).mp (Finset.mem_val.mp hb)⟩, Sym2.mem_mk_left _ _⟩
  rw [Multiset.countP_eq_card_filter, key, Multiset.card_cons, Multiset.card_map,
    Finset.card_val, Set.ncard_eq_toFinset_card _ hN]

theorem final_ex [DecidableEq V] (G : SimpleGraph V) (A B : Set V) (x r : V) (hr : r ∈ A)
    (hx : x ∈ B) (hE : ∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (hI : A ∩ B = {x})
    (MA : Multiset (Σ u v : Option (Fin 1 × A), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v))
    (MB : Multiset (Σ u v : Option (Fin 1 × B), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v))
    (hA : Ex (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)) MA) (hB : Ex (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)) MB)
    (M : Multiset (Σ u v : Option (Fin 1 × V), (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r).Walk u v))
    (hM : M.bind E = (MA.bind E).map (Sym2.map (fA A)) +
      ((MB.bind E).erase (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B)))).map (Sym2.map (fA B))) : Ex (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r) M := by
  refine ⟨?_, ?_⟩
  · rw [hM, Multiset.nodup_add]
    refine ⟨hA.1.map (Sym2.map.injective (fA_inj A)),
      (hB.1.erase _).map (Sym2.map.injective (fA_inj B)), ?_⟩
    refine Multiset.disjoint_left.mpr fun {e} h1 h2 => ?_
    obtain ⟨e1, -, rfl⟩ := Multiset.mem_map.mp h1
    obtain ⟨e2, he2, heq⟩ := Multiset.mem_map.mp h2
    rw [hB.1.mem_erase_iff] at he2
    exact sides_disjoint G A B x hx hI e1 e2 ((hB.2 e2).mp he2.2) he2.1 heq.symm
  · intro e
    rw [hM, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map]
    constructor
    · rintro (⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩)
      · exact (homA G A r hr).map_mem_edgeSet ((hA.2 e1).mp he1)
      · rw [hB.1.mem_erase_iff] at he2
        have h' : e2 ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))}).edgeSet := by
          rw [edgeSet_deleteEdges]
          exact ⟨(hB.2 e2).mp he2.2, he2.1⟩
        exact (homB G B x hx r).map_mem_edgeSet h'
    · intro he
      rcases host_edge G A B x r hr hx hE e he with ⟨e1, he1, rfl⟩ | ⟨e2, he2, hne, rfl⟩
      · exact Or.inl ⟨e1, (hA.2 e1).mpr he1, rfl⟩
      · exact Or.inr ⟨e2, hB.1.mem_erase_iff.mpr ⟨hne, (hB.2 e2).mpr he2⟩, rfl⟩

/-- Second-side path vertices after the separator never meet first-side vertices. -/
theorem tail_side (G : SimpleGraph V) (A B : Set V) (x r : V) (hx : x ∈ B) (hI : A ∩ B = {x})
    {y : Option (Fin 1 × B)} (P : (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) y) (hP : P.IsPath)
    (hav : ∀ e ∈ P.edges, e ∈ ((OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).deleteEdges {s(none, some (0, ⟨x, hx⟩))}).edgeSet) (z0 : Option (Fin 1 × A)) :
    ∀ w ∈ ((P.transfer _ hav).map (homB G B x hx r)).support.tail, fA A z0 ≠ w := by
  intro w hw
  rw [Walk.support_map, Walk.support_transfer, ← Walk.cons_tail_support, List.map_cons, List.tail_cons,
    List.mem_map] at hw
  obtain ⟨z1, hz1, rfl⟩ := hw
  have hnd := hP.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at hnd
  have hn : none ∉ P.support := by
    have h := avoid (none_isolated G B x hx) (P.transfer _ hav) (Option.some_ne_none _)
    rwa [Walk.support_transfer] at h
  exact sep A B x hx hI z0 z1 (fun h => hn (h ▸ List.mem_of_mem_tail hz1))
    (fun h => hnd.1 (h ▸ hz1))

end Main

theorem map_transfer_edges {W W' : Type} {F F' : SimpleGraph W} {H : SimpleGraph W'}
    (f : F' →g H) {u v : W} (p : F.Walk u v) (h : ∀ e ∈ p.edges, e ∈ F'.edgeSet) :
    ((p.transfer F' h).map f).edges = p.edges.map (Sym2.map f) := by
  rw [Walk.edges_map, Walk.edges_transfer]

/-- Cut a path at a vertex and extend both halves. -/
theorem splice_paths {W : Type} [DecidableEq W] {F : SimpleGraph W} {u w y t xg : W}
    (R : F.Walk u w) (hR : R.IsPath) (hx : xg ∈ R.support) (P : F.Walk xg y) (hP : P.IsPath)
    (Q : F.Walk xg t) (hQ : Q.IsPath)
    (hdP : ∀ v ∈ R.support, ∀ z ∈ P.support.tail, v ≠ z)
    (hdQ : ∀ v ∈ R.support, ∀ z ∈ Q.support.tail, v ≠ z) :
    ∃ N1 N2 : Σ a b : W, F.Walk a b, N1.2.2.IsPath ∧ N2.2.2.IsPath ∧
      E N1 + E N2 = (R.edges : Multiset (Sym2 W)) + (P.edges : Multiset (Sym2 W)) +
        (Q.edges : Multiset (Sym2 W)) := by
  refine ⟨⟨_, _, (R.takeUntil xg hx).append P⟩, ⟨_, _, (R.dropUntil xg hx).reverse.append Q⟩,
    ?_, ?_, ?_⟩
  · exact append_path _ _ (hR.takeUntil hx) hP
      (fun v hv z hz => hdP v (R.support_takeUntil_subset_support hx hv) z hz)
  · refine append_path _ _ (hR.dropUntil hx).reverse hQ (fun v hv z hz => hdQ v ?_ z hz)
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact R.support_dropUntil_subset_support hx hv
  · show (((R.takeUntil xg hx).append P).edges : Multiset (Sym2 W)) +
        (((R.dropUntil xg hx).reverse.append Q).edges : Multiset (Sym2 W)) = _
    have hR' : R.edges = (R.takeUntil xg hx).edges ++ (R.dropUntil xg hx).edges := by
      rw [← Walk.edges_append, Walk.take_spec]
    rw [Walk.edges_append, Walk.edges_append, Walk.edges_reverse, hR']
    simp only [← Multiset.coe_add, Multiset.coe_reverse]
    abel

end OMASplice

open OMASplice in
theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1.H2 := by
  intro V _ G A B x r hr hx _hU hI hE hxa hpar m k hA hB
  classical
  obtain ⟨a, haA, hxa⟩ := hxa
  have hxA : x ∈ A := by
    have h : x ∈ A ∩ B := by rw [hI]; rfl
    exact h.1
  obtain ⟨MA, hcA, hpA, hexA⟩ := hpd_to hA
  obtain ⟨MB, hcB, hpB, hexB⟩ := hpd_to hB
  have hubmem : (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∈ MB.bind E :=
    (hexB.2 _).mpr ((adj_none (G.induce B) _ 0 _).mpr rfl)
  obtain ⟨π, hπ, hubπ⟩ := Multiset.mem_bind.mp hubmem
  obtain ⟨y, P', hP', hEπ⟩ := pend (hub_nbr (G.induce B) ⟨x, hx⟩) π.2.2 (hpB π hπ)
    (Multiset.mem_coe.mp hubπ)
  have hsplitB : MB.bind E = E π + (MB.erase π).bind E := by
    conv_lhs => rw [← Multiset.cons_erase hπ]
    rw [Multiset.cons_bind]
  have hrest : ∀ p ∈ MB.erase π, (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ E p := by
    intro p hp hh
    have hnd := hexB.1
    rw [hsplitB, Multiset.nodup_add] at hnd
    exact Multiset.disjoint_left.mp hnd.2.2 hubπ (Multiset.mem_bind.mpr ⟨p, hp, hh⟩)
  have hP'hub : (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ (P'.edges : Multiset _) := by
    have hnd : (π.2.2.edges : Multiset (Sym2 (Option (Fin 1 × B)))).Nodup :=
      Multiset.coe_nodup.mpr (hpB π hπ).isTrail.edges_nodup
    rw [hEπ] at hnd
    exact (Multiset.nodup_cons.mp hnd).1
  have hEπ' : E π = (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ::ₘ (P'.edges : Multiset _) := hEπ
  have hk : 0 < k := hcB ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨π, hπ⟩
  by_cases hy : y = (some (0, ⟨x, hx⟩) : Option (Fin 1 × B))
  · -- The pendant path was a single edge: drop it.
    subst hy
    have hnil : P'.edges = [] := by
      rw [Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hP')]; rfl
    refine ⟨(MA.map (liftA G A r hr) + (MB.erase π).map (liftB G B x hx r)).card, ?_, ?_⟩
    · rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, Multiset.card_erase_of_mem hπ,
        hcA, hcB, Nat.pred_eq_sub_one]
      omega
    · apply hpd_of
      · intro p hp
        rcases Multiset.mem_add.mp hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
          exact liftA_path G A r hr q (hpA q hq)
        · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
          exact liftB_path G B x hx r q (hpB q (Multiset.mem_of_mem_erase hq))
      · apply final_ex G A B x r hr hx hE hI MA MB hexA hexB
        rw [Multiset.add_bind, bind_liftA, bind_liftB G B x hx r _ hrest, hsplitB, hEπ', hnil]
        rw [Multiset.coe_nil, Multiset.cons_add, zero_add, Multiset.erase_cons_head]
  · -- Parity gives a second path with one end at the separator.
    have hπc : Even ((E π).countP (fun e => (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) ∈ e)) := by
      have hw := walk_parity (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) P'
      rw [if_pos rfl, if_neg hy, Nat.add_zero] at hw
      rw [hEπ', Multiset.countP_cons, if_pos (Sym2.mem_mk_right _ _), Multiset.coe_countP]
      exact hw
    have hodd : Odd (((MB.erase π).bind E).countP (fun e => (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) ∈ e)) := by
      have h1 := hub_count G B x hx MB hexB
      rw [hsplitB, Multiset.countP_add] at h1
      obtain ⟨a1, ha1⟩ := hπc
      obtain ⟨a2, ha2⟩ := hpar
      exact ⟨a2 - a1, by omega⟩
    obtain ⟨σ, hσ, hσodd⟩ := odd_exists _ E (MB.erase π) hodd
    rcases σ with ⟨s0, t0, wσ⟩
    have hwσ : wσ.IsPath := hpB _ (Multiset.mem_of_mem_erase hσ)
    have hpar' := walk_parity (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) wσ
    have hσodd' : Odd (wσ.edges.countP (fun e => (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) ∈ e)) := by
      have h := hσodd
      rw [show E (⟨s0, t0, wσ⟩ : Σ u v, (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) = (wσ.edges : Multiset _) from rfl,
        Multiset.coe_countP] at h
      exact h
    obtain ⟨t', Q, hQ, hQt, hEQ⟩ : ∃ (t' : Option (Fin 1 × B)) (Q : (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) t'),
        Q.IsPath ∧ t' ≠ (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) ∧
          (Q.edges : Multiset (Sym2 (Option (Fin 1 × B)))) = (wσ.edges : Multiset (Sym2 (Option (Fin 1 × B)))) := by
      by_cases hs : s0 = (some (0, ⟨x, hx⟩) : Option (Fin 1 × B))
      · subst hs
        have ht : t0 ≠ (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) := by
          intro ht
          rw [if_pos rfl, if_pos ht, Nat.even_iff] at hpar'
          rw [Nat.odd_iff] at hσodd'
          omega
        exact ⟨t0, wσ, hwσ, ht, rfl⟩
      · have ht : t0 = (some (0, ⟨x, hx⟩) : Option (Fin 1 × B)) := by
          by_contra ht
          rw [if_neg hs, if_neg ht, Nat.even_iff] at hpar'
          rw [Nat.odd_iff] at hσodd'
          omega
        subst ht
        exact ⟨s0, wσ.reverse, hwσ.reverse, hs, by rw [Walk.edges_reverse, Multiset.coe_reverse]⟩
    have hQhub : (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ (Q.edges : Multiset _) := by
      rw [hEQ]; exact hrest _ hσ
    -- The first-side path through the separator.
    have heA : s(some (0, (⟨x, hxA⟩ : A)), some (0, (⟨a, haA⟩ : A))) ∈ MA.bind E :=
      (hexA.2 _).mpr ((adj_some (G.induce A) (⟨r, hr⟩ : A) 0 0 _ _).mpr ⟨rfl, hxa⟩)
    obtain ⟨ρ, hρ, heρ⟩ := Multiset.mem_bind.mp heA
    rcases ρ with ⟨u1, w1, pr⟩
    have hpr : pr.IsPath := hpA _ hρ
    have hxpr : some (0, (⟨x, hxA⟩ : A)) ∈ pr.support :=
      pr.fst_mem_support_of_mem_edges (Multiset.mem_coe.mp heρ)
    have hRp : (pr.map (homA G A r hr)).IsPath := hpr.map (fA_inj A)
    have hxR : (some (0, x) : Option (Fin 1 × V)) ∈ (pr.map (homA G A r hr)).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hxpr
    have hRv : ∀ v ∈ (pr.map (homA G A r hr)).support, ∃ z0, fA A z0 = v := by
      intro v hv
      rw [Walk.support_map, List.mem_map] at hv
      obtain ⟨z0, -, rfl⟩ := hv
      exact ⟨z0, rfl⟩
    have hP'av := avoid_hub G B x hx P' hP'hub
    have hQav := avoid_hub G B x hx Q hQhub
    obtain ⟨N1, N2, hN1, hN2, hEN⟩ := splice_paths (xg := (some (0, x) : Option (Fin 1 × V)))
      (pr.map (homA G A r hr)) hRp hxR
      ((P'.transfer _ hP'av).map (homB G B x hx r))
      ((hP'.transfer hP'av).map (fA_inj B))
      ((Q.transfer _ hQav).map (homB G B x hx r))
      ((hQ.transfer hQav).map (fA_inj B))
      (fun v hv z hz => by
        obtain ⟨z0, rfl⟩ := hRv v hv
        exact tail_side G A B x r hx hI P' hP' hP'av z0 z hz)
      (fun v hv z hz => by
        obtain ⟨z0, rfl⟩ := hRv v hv
        exact tail_side G A B x r hx hI Q hQ hQav z0 z hz)
    have eR : ((pr.map (homA G A r hr)).edges : Multiset _) =
        (E (⟨u1, w1, pr⟩ : Σ u v, (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v)).map (Sym2.map (fA A)) := by
      rw [Walk.edges_map, ← Multiset.map_coe]
      rfl
    have eP : ((@Walk.edges _ _ (some (0, x)) _ ((P'.transfer _ hP'av).map (homB G B x hx r))) :
        Multiset _) =
        (P'.edges : Multiset _).map (Sym2.map (fA B)) :=
      (congrArg Multiset.ofList
        (map_transfer_edges (homB G B x hx r) P' hP'av)).trans (Multiset.map_coe _ _).symm
    have eQ : ((@Walk.edges _ _ (some (0, x)) _ ((Q.transfer _ hQav).map (homB G B x hx r))) :
        Multiset _) =
        (Q.edges : Multiset _).map (Sym2.map (fA B)) :=
      (congrArg Multiset.ofList
        (map_transfer_edges (homB G B x hx r) Q hQav)).trans (Multiset.map_coe _ _).symm
    rw [eR, eP, eQ] at hEN
    have hrest2 : ∀ p ∈ (MB.erase π).erase ⟨s0, t0, wσ⟩, (s(none, some (0, ⟨x, hx⟩)) : Sym2 (Option (Fin 1 × B))) ∉ E p :=
      fun p hp => hrest p (Multiset.mem_of_mem_erase hp)
    have hm : 0 < m := hcA ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨_, hρ⟩
    have hk2 : 0 < (MB.erase π).card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hσ⟩
    refine ⟨(N1 ::ₘ N2 ::ₘ ((MA.erase ⟨u1, w1, pr⟩).map (liftA G A r hr) +
      ((MB.erase π).erase ⟨s0, t0, wσ⟩).map (liftB G B x hx r))).card, ?_, ?_⟩
    · rw [Multiset.card_erase_of_mem hπ, hcB, Nat.pred_eq_sub_one] at hk2
      rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_add, Multiset.card_map,
        Multiset.card_map, Multiset.card_erase_of_mem hρ, Multiset.card_erase_of_mem hσ,
        Multiset.card_erase_of_mem hπ, hcA, hcB, Nat.pred_eq_sub_one, Nat.pred_eq_sub_one,
        Nat.pred_eq_sub_one]
      omega
    · apply hpd_of
      · intro p hp
        rcases Multiset.mem_cons.mp hp with rfl | hp
        · exact hN1
        rcases Multiset.mem_cons.mp hp with rfl | hp
        · exact hN2
        rcases Multiset.mem_add.mp hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
          exact liftA_path G A r hr q (hpA q (Multiset.mem_of_mem_erase hq))
        · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
          exact liftB_path G B x hx r q
            (hpB q (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hq)))
      · apply final_ex G A B x r hr hx hE hI MA MB hexA hexB
        have hsA : MA.bind E = E (⟨u1, w1, pr⟩ : Σ u v, (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce A) (⟨r, hr⟩ : A)).Walk u v) +
            (MA.erase ⟨u1, w1, pr⟩).bind E := by
          conv_lhs => rw [← Multiset.cons_erase hρ]
          rw [Multiset.cons_bind]
        have hsB : (MB.erase π).bind E = E (⟨s0, t0, wσ⟩ : Σ u v, (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) +
            ((MB.erase π).erase ⟨s0, t0, wσ⟩).bind E := by
          conv_lhs => rw [← Multiset.cons_erase hσ]
          rw [Multiset.cons_bind]
        have hEσ : E (⟨s0, t0, wσ⟩ : Σ u v, (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) (G.induce B) (⟨x, hx⟩ : B)).Walk u v) = (Q.edges : Multiset _) := hEQ.symm
        rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.add_bind, bind_liftA,
          bind_liftB G B x hx r _ hrest2, hsA, hsplitB, hsB, hEσ, hEπ', Multiset.cons_add,
          Multiset.erase_cons_head, Multiset.map_add, Multiset.map_add, Multiset.map_add,
          ← add_assoc (E N1), hEN]
        abel
