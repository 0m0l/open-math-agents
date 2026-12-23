import OMAStatements.S_mo_143882
import Mathlib

namespace OMA.X_mo_143882

open OMA.S_mo_143882
open Function Finset SimpleGraph
open scoped BigOperators

abbrev CubicOn (V : Type*) := {G : SimpleGraph V // ∀ v, Nat.card (G.neighborSet v) = 3}

noncomputable def nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact univ.filter (G.Adj v)

@[simp]
theorem mem_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ nbrs G v ↔ G.Adj v w := by
  classical
  simp [nbrs]

theorem nbrs_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (nbrs G v).card = Nat.card (G.neighborSet v) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (nbrs G v)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => mem_nbrs)

theorem nbrs_cubic {V : Type*} [Fintype V] (G : CubicOn V) (v : V) :
    (nbrs G.val v).card = 3 := (nbrs_card _ _).trans (G.property v)

theorem nbrs_mono {V : Type*} [Fintype V] {F G : SimpleGraph V} (hFG : F ≤ G) (v : V) :
    nbrs F v ⊆ nbrs G v := fun _ hy => mem_nbrs.mpr (hFG (mem_nbrs.mp hy))

theorem nbrs_diff {V : Type*} [Fintype V] [DecidableEq V] (G F : SimpleGraph V) (v : V) :
    nbrs (G \ F) v = nbrs G v \ nbrs F v := by
  ext w
  simp

theorem nbrs_diff_card {V : Type*} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    (G : CubicOn V) (hF : F ≤ G.val) (v : V) :
    (nbrs (G.val \ F) v).card = 3 - (nbrs F v).card := by
  rw [nbrs_diff, card_sdiff_of_subset (nbrs_mono hF v), nbrs_cubic]

/-- A linear ordering along a simple path has at most two extensions after its first edge. -/
def Trace {V : Type*} (G : SimpleGraph V) (m : ℕ) :=
  {f : Fin (m + 2) → V // Injective f ∧ ∀ i : Fin (m + 1), G.Adj (f i.castSucc) (f i.succ)}

theorem trace_finite {V : Type*} [Finite V] (G : SimpleGraph V) (m : ℕ) : Finite (Trace G m) := by
  unfold Trace
  infer_instance

def shorten {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Trace G (m + 1)) : Trace G m :=
  ⟨fun i => f.val i.castSucc, f.property.1.comp (Fin.castSucc_injective _), fun i => f.property.2 i.castSucc⟩

def penultimate {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Trace G m) : V :=
  f.val (Fin.last m).castSucc

def terminal {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Trace G m) : V :=
  f.val (Fin.last m).succ

theorem trace_final_adj {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Trace G m) :
    G.Adj (penultimate f) (terminal f) := f.property.2 (Fin.last m)

theorem trace_tail_adj {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Trace G (m + 1)) :
    G.Adj (terminal (shorten f)) (terminal f) := trace_final_adj f

theorem trace_tail_ne {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Trace G (m + 1)) :
    terminal f ≠ penultimate (shorten f) := by
  intro h
  have heq : (Fin.last (m + 1)).succ = ((Fin.last m).castSucc).castSucc := f.property.1 h
  have hv := congrArg Fin.val heq
  change m + 1 + 1 = m at hv
  omega

theorem trace_card {V : Type*} [Fintype V] [DecidableEq V] (G : CubicOn V) (m : ℕ) :
    Nat.card (Trace G.val m) ≤ Fintype.card V * 3 * 2 ^ m := by
  classical
  let (j : ℕ) : Fintype (Trace G.val j) := @Fintype.ofFinite _ (trace_finite _ _)
  induction m with
  | zero =>
    let e : Trace G.val 0 → Σ x : V, nbrs G.val x :=
      fun f => ⟨f.val 0, ⟨f.val 1, mem_nbrs.mpr (f.property.2 0)⟩⟩
    have he : Injective e := by
      intro f g h
      apply Subtype.ext
      funext i
      fin_cases i
      · exact congrArg Sigma.fst h
      · exact congrArg (fun x : Σ v : V, nbrs G.val v => x.2.val) h
    have hcard := Fintype.card_le_of_injective e he
    simp only [Fintype.card_sigma, Fintype.card_coe, nbrs_cubic, sum_const, card_univ, smul_eq_mul] at hcard
    simpa only [Nat.card_eq_fintype_card, pow_zero, mul_one] using hcard
  | succ m ih =>
    let N (f : Trace G.val m) := (nbrs G.val (terminal f)).erase (penultimate f)
    have hc (f : Trace G.val m) : (N f).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_nbrs.mpr (trace_final_adj f).symm), nbrs_cubic]
    let e : Trace G.val (m + 1) → Σ f : Trace G.val m, N f :=
      fun f => ⟨shorten f, ⟨terminal f, mem_erase.mpr ⟨trace_tail_ne f,
        mem_nbrs.mpr (trace_tail_adj f)⟩⟩⟩
    have he : Injective e := by
      intro f g h
      have hfront : shorten f = shorten g := congrArg Sigma.fst h
      have hlast : terminal f = terminal g := congrArg (fun x : Σ a : Trace G.val m, N a => x.2.val) h
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast
      · exact congrArg (fun a : Trace G.val m => a.val j) hfront
    have hcard := Fintype.card_le_of_injective e he
    simp only [Fintype.card_sigma, Fintype.card_coe, hc, sum_const, card_univ, smul_eq_mul] at hcard
    rw [Nat.card_eq_fintype_card] at ih ⊢
    rw [pow_succ, ← mul_assoc]
    exact hcard.trans (Nat.mul_le_mul_right 2 ih)

theorem next_castSucc {m : ℕ} (i : Fin (m + 1)) :
    next i.castSucc = i.succ := by
  apply Fin.ext
  change (i.val + 1) % (m + 2) = i.val + 1
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem half_upper (k : ℕ) (hk : 3 ≤ k) (G : OMA.S_mo_143882.Cubic (2 * k)) :
    halfCycles k G ≤ 3 * 2 ^ (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let S := {f : Fin (m + 2) → Fin (2 * (m + 2)) //
    Injective f ∧ ∀ i, G.val.Adj (f i) (f (next i))}
  let f : S → Trace G.val m := fun g => ⟨g.val, g.property.1, fun i => by
    simpa only [next_castSucc] using g.property.2 i.castSucc⟩
  have hf : Injective f := fun _ _ h => Subtype.ext (congrArg (fun f : Trace G.val m => f.val) h)
  have : Finite (Trace G.val m) := trace_finite G.val m
  have hcount := (Nat.card_le_card_of_injective f hf).trans (trace_card G m)
  simp only [Fintype.card_fin] at hcount
  unfold halfCycles
  change Nat.card S / (2 * (m + 2)) ≤ 3 * 2 ^ (m + 2 - 2)
  apply Nat.div_le_of_le_mul
  rw [Nat.add_sub_cancel, ← mul_assoc]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hcount


noncomputable def edges {V : Type*} [Finite V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite G.edgeSet).toFinset

@[simp]
theorem mem_edges {V : Type*} [Finite V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edges G ↔ e ∈ G.edgeSet := Set.Finite.mem_toFinset _

theorem edges_inj {V : Type*} [Finite V] {G H : SimpleGraph V} (he : edges G = edges H) : G = H := by
  ext u v
  change s(u,v) ∈ G.edgeSet ↔ s(u,v) ∈ H.edgeSet
  rw [← mem_edges, ← mem_edges, he]

theorem edges_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : edges G ⊆ edges H :=
  fun _ he => mem_edges.mpr (edgeSet_mono h (mem_edges.mp he))

theorem le_of_edges_mono {V : Type*} [Finite V] {G H : SimpleGraph V}
    (h : edges G ⊆ edges H) : G ≤ H := by
  intro u v huv
  exact mem_edges.mp (h (mem_edges.mpr (show s(u,v) ∈ G.edgeSet from huv)))

theorem edges_diff {V : Type*} [Finite V] [DecidableEq V] (G H : SimpleGraph V) :
    edges (G \ H) = edges G \ edges H := by
  ext e
  simp [edgeSet_sdiff]

theorem edges_sup {V : Type*} [Finite V] [DecidableEq V] (G H : SimpleGraph V) :
    edges (G ⊔ H) = edges G ∪ edges H := by
  ext e
  simp [edgeSet_sup]

theorem edges_from {V : Type*} [Finite V] (E : Finset (Sym2 V))
    (h : ∀ e ∈ E, ¬ e.IsDiag) : edges (fromEdgeSet (E : Set (Sym2 V))) = E := by
  ext e
  simp only [mem_edges, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨And.left, fun he => ⟨he, h e he⟩⟩

noncomputable def edit {V : Type*} (G : SimpleGraph V) (P Q : Finset (Sym2 V)) : SimpleGraph V :=
  (G \ fromEdgeSet (P : Set (Sym2 V))) ⊔ fromEdgeSet (Q : Set (Sym2 V))

theorem edges_edit {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {P Q : Finset (Sym2 V)} (hP : ∀ e ∈ P, ¬ e.IsDiag) (hQ : ∀ e ∈ Q, ¬ e.IsDiag) :
    edges (edit G P Q) = (edges G \ P) ∪ Q := by
  rw [edit, edges_sup, edges_diff, edges_from _ hP, edges_from _ hQ]

noncomputable def incident {V : Type*} [DecidableEq V] (w : V) (E : Finset (Sym2 V)) :
    Finset (Sym2 V) := E.filter (w ∈ ·)

theorem incident_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) :
    (incident w (edges G)).card = (nbrs G w).card := by
  classical
  have hi : incident w (edges G) = G.incidenceFinset w := by
    rw [G.incidenceFinset_eq_filter]
    ext e
    simp [incident]
  rw [hi, card_incidenceFinset_eq_degree, nbrs_card, Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree]

theorem incident_sup {V : Type*} [DecidableEq V] (w : V) (P Q : Finset (Sym2 V)) :
    incident w (P ∪ Q) = incident w P ∪ incident w Q := by
  ext e
  simp only [incident, mem_filter, mem_union]
  tauto

theorem incident_diff {V : Type*} [DecidableEq V] (w : V) (P Q : Finset (Sym2 V)) :
    incident w (P \ Q) = incident w P \ incident w Q := by
  ext e
  simp only [incident, mem_filter, mem_sdiff]
  tauto

/-- A degree-preserving edge replacement that leaves the prescribed subgraph in place. -/
structure Move {V : Type*} [Finite V] [DecidableEq V] (F G : SimpleGraph V)
    (P Q : Finset (Sym2 V)) : Prop where
  remove : P ⊆ edges G \ edges F
  add : Disjoint Q (edges G)
  nondiag : ∀ e ∈ Q, ¬ e.IsDiag
  balance : ∀ w : V, (incident w P).card = (incident w Q).card

namespace Move

variable {V : Type*} [Fintype V] [DecidableEq V] {F G : SimpleGraph V} {P Q : Finset (Sym2 V)}

theorem P_nondiag (h : Move F G P Q) : ∀ e ∈ P, ¬ e.IsDiag :=
  fun _ he => not_isDiag_of_mem_edgeSet _ (mem_edges.mp (mem_sdiff.mp (h.remove he)).1)

theorem edges_after (h : Move F G P Q) :
    edges (edit G P Q) = (edges G \ P) ∪ Q := edges_edit G h.P_nondiag h.nondiag

theorem fixed (h : Move F G P Q) (hF : F ≤ G) : F ≤ edit G P Q := by
  apply le_of_edges_mono
  intro e he
  rw [h.edges_after]
  exact mem_union_left Q (mem_sdiff.mpr ⟨edges_mono hF he,
    fun hp => (mem_sdiff.mp (h.remove hp)).2 he⟩)

theorem degree_preserved (h : Move F G P Q) (w : V) :
    (nbrs (edit G P Q) w).card = (nbrs G w).card := by
  rw [← incident_card, ← incident_card, h.edges_after, incident_sup, incident_diff]
  have hsub : incident w P ⊆ incident w (edges G) := fun e he => by
    simp only [incident, mem_filter] at he ⊢
    exact ⟨(mem_sdiff.mp (h.remove he.1)).1, he.2⟩
  have hd : Disjoint (incident w (edges G) \ incident w P) (incident w Q) := by
    rw [Finset.disjoint_left]
    intro e ha hb
    exact Finset.disjoint_left.mp h.add (mem_filter.mp hb).1 (mem_filter.mp (mem_sdiff.mp ha).1).1
  rw [card_union_of_disjoint hd, card_sdiff_of_subset hsub, ← h.balance]
  exact Nat.sub_add_cancel (card_le_card hsub)

theorem inverse (h : Move F G P Q) (hF : F ≤ G) : Move F (edit G P Q) Q P := by
  refine ⟨?_, ?_, h.P_nondiag, fun w => (h.balance w).symm⟩
  · intro e he
    rw [h.edges_after]
    exact mem_sdiff.mpr ⟨mem_union_right _ he, fun hE =>
      Finset.disjoint_left.mp h.add he (edges_mono hF hE)⟩
  · rw [h.edges_after, Finset.disjoint_left]
    intro e hp he
    rcases mem_union.mp he with hg | hq
    · exact (mem_sdiff.mp hg).2 hp
    · exact Finset.disjoint_left.mp h.add hq (mem_sdiff.mp (h.remove hp)).1

theorem undo (h : Move F G P Q) (hF : F ≤ G) : edit (edit G P Q) Q P = G := by
  apply edges_inj
  rw [(h.inverse hF).edges_after, h.edges_after]
  ext e
  simp only [mem_union, mem_sdiff]
  have hP : e ∈ P → e ∈ edges G := fun he => (mem_sdiff.mp (h.remove he)).1
  have hQ : e ∈ Q → e ∉ edges G := fun he => Finset.disjoint_left.mp h.add he
  tauto

end Move


/-- A switch replaces uv, xy, zw by ux, yz, wv. The vertices x and w may coincide. -/
abbrev Choice (V : Type*) := (V × V) × (V × V)

def removedList {V : Type*} (u v : V) (t : Choice V) : List (Sym2 V) :=
  [s(u,v), s(t.1.1,t.1.2), s(t.2.1,t.2.2)]

def addedList {V : Type*} (u v : V) (t : Choice V) : List (Sym2 V) :=
  [s(u,t.1.1), s(t.1.2,t.2.1), s(t.2.2,v)]

def removed {V : Type*} [DecidableEq V] (u v : V) (t : Choice V) : Finset (Sym2 V) :=
  (removedList u v t).toFinset

def added {V : Type*} [DecidableEq V] (u v : V) (t : Choice V) : Finset (Sym2 V) :=
  (addedList u v t).toFinset

theorem incident_three {V : Type*} [DecidableEq V] (w : V) {a b c : Sym2 V}
    (hn : [a, b, c].Nodup) :
    (incident w [a, b, c].toFinset).card =
      (if w ∈ a then 1 else 0) + (if w ∈ b then 1 else 0) + (if w ∈ c then 1 else 0) := by
  rw [incident, List.filter_toFinset, List.toFinset_card_of_nodup (hn.filter _),
    ← List.countP_eq_length_filter]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  omega

theorem indicator_edge {V : Type*} [DecidableEq V] (w : V) {a b : V} (h : a ≠ b) :
    (if w ∈ s(a,b) then 1 else 0) = (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
  by_cases hw : w = a
  · subst w; simp [Sym2.mem_iff, h]
  · simp [Sym2.mem_iff, hw]

structure Valid {V : Type*} [DecidableEq V] (u v : V) (t : Choice V) : Prop where
  left_nondiag : ∀ e ∈ removed u v t, ¬ e.IsDiag
  right_nondiag : ∀ e ∈ added u v t, ¬ e.IsDiag
  balance : ∀ w, (incident w (removed u v t)).card = (incident w (added u v t)).card

theorem valid_of_vertices {V : Type*} [DecidableEq V] {u v x y z w : V}
    (huv : u ≠ v) (hx : x ∉ ({u,v} : Finset V)) (hy : y ∉ ({u,v} : Finset V))
    (hz : z ∉ ({u,v} : Finset V)) (hw : w ∉ ({u,v} : Finset V))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    Valid u v ((x,y),(z,w)) := by
  simp only [mem_insert, mem_singleton, not_or] at hx hy hz hw
  have hl : (removedList u v ((x,y),(z,w))).Nodup := by
    simp only [removedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_or, and_true, Sym2.eq_iff]
    grind
  have hr : (addedList u v ((x,y),(z,w))).Nodup := by
    simp only [addedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_or, and_true, Sym2.eq_iff]
    grind
  constructor
  · intro e he
    simp only [removed, removedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simpa only [Sym2.mk_isDiag_iff]
  · intro e he
    simp only [added, addedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact fun h => hx.1 ((Sym2.mk_isDiag_iff.mp h).symm)
    · exact fun h => hyz (Sym2.mk_isDiag_iff.mp h)
    · exact fun h => hw.2 (Sym2.mk_isDiag_iff.mp h)
  · intro a
    have hl' : [s(u,v),s(x,y),s(z,w)].Nodup := hl
    have hr' : [s(u,x),s(y,z),s(w,v)].Nodup := hr
    simp only [removed, removedList, added, addedList, incident_three a hl', incident_three a hr',
      indicator_edge a huv, indicator_edge a hxy, indicator_edge a hzw, indicator_edge a (Ne.symm hx.1),
      indicator_edge a hyz, indicator_edge a hw.2]
    omega

noncomputable def swForward {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) (u v : V) : Finset (Choice V) := by
  classical
  exact univ.filter fun t => Valid u v t ∧
    removed u v t ⊆ edges G \ edges F ∧ Disjoint (added u v t) (edges G)

noncomputable def swBackward {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) (u v : V) : Finset (Choice V) := by
  classical
  exact univ.filter fun t => Valid u v t ∧
    added u v t ⊆ edges G \ edges F ∧ Disjoint (removed u v t) (edges G)

theorem forward_mem_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {u v : V} {t : Choice V} :
    t ∈ swForward F G u v ↔ Valid u v t ∧ Move F G (removed u v t) (added u v t) := by
  classical
  simp only [swForward, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hv, hR, hA⟩ => ⟨hv, hR, hA, hv.right_nondiag, hv.balance⟩,
    fun ⟨hv, H⟩ => ⟨hv, H.remove, H.add⟩⟩

theorem backward_mem_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {u v : V} {t : Choice V} :
    t ∈ swBackward F G u v ↔ Valid u v t ∧ Move F G (added u v t) (removed u v t) := by
  classical
  simp only [swBackward, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hv, hR, hA⟩ => ⟨hv, hR, hA, hv.left_nondiag, fun w => (hv.balance w).symm⟩,
    fun ⟨hv, H⟩ => ⟨hv, H.remove, H.add⟩⟩

theorem forward_adj {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {u v : V} {t : Choice V} (ht : t ∈ swForward F G u v) :
    G.Adj u v := by
  have hm : s(u,v) ∈ removed u v t := by simp [removed, removedList]
  exact mem_edges.mp (mem_sdiff.mp ((forward_mem_iff.mp ht).2.remove hm)).1

theorem backward_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {u v : V} {t : Choice V} (ht : t ∈ swBackward F G u v) :
    ¬ G.Adj u v := by
  have hm : s(u,v) ∈ removed u v t := by simp [removed, removedList]
  exact fun he => Finset.disjoint_left.mp (backward_mem_iff.mp ht).2.add hm
    (mem_edges.mpr (show s(u,v) ∈ G.edgeSet from he))


noncomputable def oriented {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact univ.filter fun p : V × V => G.Adj p.1 p.2

@[simp]
theorem mem_oriented {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V × V} :
    p ∈ oriented G ↔ G.Adj p.1 p.2 := by
  classical
  simp [oriented]

theorem oriented_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (oriented G).card = 2 * (edges G).card := by
  classical
  let e : ↥(oriented G) ≃ G.Dart :=
    ⟨fun p => ⟨p.val, mem_oriented.mp p.property⟩,
      fun d => ⟨d.toProd, mem_oriented.mpr d.adj⟩, fun _ => rfl, fun _ => rfl⟩
  have he : edges G = G.edgeFinset := by ext e; simp
  rw [← Fintype.card_coe, Fintype.card_congr e, G.dart_card_eq_twice_card_edges, he]

theorem mem_residual {V : Type*} [Finite V] [DecidableEq V] {F G : SimpleGraph V} {u v : V} :
    s(u,v) ∈ edges G \ edges F ↔ (G \ F).Adj u v := by
  rw [← edges_diff]
  exact mem_edges

theorem forward_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {u v x y z w : V}
    (ht : Valid u v ((x,y),(z,w))) (huv : (G \ F).Adj u v)
    (hxy : (G \ F).Adj x y) (hzw : (G \ F).Adj z w)
    (hux : ¬ G.Adj u x) (hyz : ¬ G.Adj y z) (hwv : ¬ G.Adj w v) :
    ((x,y),(z,w)) ∈ swForward F G u v := by
  apply forward_mem_iff.mpr
  refine ⟨ht, ?_, ?_, ht.right_nondiag, ht.balance⟩
  · intro e he
    have he' := List.mem_toFinset.mp (show e ∈ (removedList u v ((x,y),(z,w))).toFinset from he)
    simp only [removedList, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact mem_residual.mpr huv
    · exact mem_residual.mpr hxy
    · exact mem_residual.mpr hzw
  · rw [Finset.disjoint_left]
    simp only [added, addedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_edges]
    rintro e (rfl | rfl | rfl)
    · exact hux
    · exact hyz
    · exact hwv

theorem backward_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {u v x y z w : V}
    (ht : Valid u v ((x,y),(z,w))) (hux : (G \ F).Adj u x)
    (hyz : (G \ F).Adj y z) (hwv : (G \ F).Adj w v)
    (huv : ¬ G.Adj u v) (hxy : ¬ G.Adj x y) (hzw : ¬ G.Adj z w) :
    ((x,y),(z,w)) ∈ swBackward F G u v := by
  apply backward_mem_iff.mpr
  refine ⟨ht, ?_, ?_, ht.left_nondiag, fun w => (ht.balance w).symm⟩
  · intro e he
    have he' := List.mem_toFinset.mp (show e ∈ (addedList u v ((x,y),(z,w))).toFinset from he)
    simp only [addedList, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact mem_residual.mpr hux
    · exact mem_residual.mpr hyz
    · exact mem_residual.mpr hwv
  · rw [Finset.disjoint_left]
    simp only [removed, removedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_edges]
    rintro e (rfl | rfl | rfl)
    · exact huv
    · exact hxy
    · exact hzw

noncomputable def avoidVertices {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    Finset (V × V) := by
  classical
  exact (oriented G).filter fun p => p.1 ∉ A ∧ p.2 ∉ B

theorem avoid_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {p : V × V} :
    p ∈ avoidVertices G A B ↔ G.Adj p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∉ B := by
  classical
  simp [avoidVertices]

/-- Excluding endpoints removes at most three darts for each vertex in either forbidden set. -/
theorem avoid_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (hdeg : ∀ v, (nbrs G v).card ≤ 3) :
    (oriented G).card - 3 * (A.card + B.card) ≤ (avoidVertices G A B).card := by
  classical
  let L (v : V) := ({v} : Finset V) ×ˢ nbrs G v
  let R (v : V) := nbrs G v ×ˢ ({v} : Finset V)
  have hL : (A.biUnion L).card ≤ A.card * 3 :=
    card_biUnion_le_card_mul A L 3 fun v _ => by simpa [L] using hdeg v
  have hR : (B.biUnion R).card ≤ B.card * 3 :=
    card_biUnion_le_card_mul B R 3 fun v _ => by simpa [R] using hdeg v
  have hsub : oriented G ⊆ (avoidVertices G A B ∪ A.biUnion L) ∪ B.biUnion R := by
    intro p hp
    by_cases ha : p.1 ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p.1, ha,
        mem_product.mpr ⟨mem_singleton_self _, mem_nbrs.mpr (mem_oriented.mp hp)⟩⟩))
    · by_cases hb : p.2 ∈ B
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p.2, hb,
          mem_product.mpr ⟨mem_nbrs.mpr (mem_oriented.mp hp).symm, mem_singleton_self _⟩⟩)
      · exact mem_union_left _ (mem_union_left _ (avoid_mem.mpr ⟨mem_oriented.mp hp, ha, hb⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have hh := card_union_le (avoidVertices G A B) (A.biUnion L)
  omega

theorem card_two {V : Type*} [DecidableEq V] (u v : V) :
    ({u,v} : Finset V).card ≤ 2 := by
  simpa using (card_insert_le u ({v} : Finset V))

theorem card_four {V : Type*} [DecidableEq V] (u v x y : V) :
    ({u,v,x,y} : Finset V).card ≤ 4 := by
  calc
    _ ≤ ({v,x,y} : Finset V).card + 1 := card_insert_le _ _
    _ ≤ ({x,y} : Finset V).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
    _ ≤ 4 := by have := card_two x y; omega

theorem avoid_two_lower {V : Type*} [Fintype V] [DecidableEq V] (G : CubicOn V)
    (F : SimpleGraph V) (u v : V) :
    (oriented (G.val \ F)).card - 42 ≤
      (avoidVertices (G.val \ F) ({u,v} ∪ nbrs G.val u) {u,v}).card := by
  have hdeg (w : V) : (nbrs (G.val \ F) w).card ≤ 3 :=
    (card_le_card (nbrs_mono sdiff_le w)).trans (nbrs_cubic G w).le
  refine le_trans ?_ (avoid_card _ _ _ hdeg)
  have hcard := card_union_le ({u,v} : Finset V) (nbrs G.val u)
  rw [nbrs_cubic] at hcard
  have := card_two u v
  omega

theorem avoid_four_lower {V : Type*} [Fintype V] [DecidableEq V] (G : CubicOn V)
    (F : SimpleGraph V) (u v x y a b : V) :
    (oriented (G.val \ F)).card - 42 ≤
      (avoidVertices (G.val \ F) ({u,v,x,y} ∪ nbrs G.val a) ({u,v,x,y} ∪ nbrs G.val b)).card := by
  have hdeg (w : V) : (nbrs (G.val \ F) w).card ≤ 3 :=
    (card_le_card (nbrs_mono sdiff_le w)).trans (nbrs_cubic G w).le
  refine le_trans ?_ (avoid_card _ _ _ hdeg)
  have ha := card_union_le ({u,v,x,y} : Finset V) (nbrs G.val a)
  have hb := card_union_le ({u,v,x,y} : Finset V) (nbrs G.val b)
  rw [nbrs_cubic] at ha hb
  have := card_four u v x y
  omega

theorem swForward_upper {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) (u v : V) :
    (swForward F G u v).card ≤ (oriented (G \ F)).card ^ 2 := by
  rw [pow_two, ← card_product]
  apply card_le_card
  intro t ht
  have H := (forward_mem_iff.mp ht).2.remove
  exact mem_product.mpr
    ⟨mem_oriented.mpr (mem_residual.mp (H (by simp [removed, removedList]))),
      mem_oriented.mpr (mem_residual.mp (H (by simp [removed, removedList])))⟩

theorem swBackward_upper {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) (u v : V) :
    (swBackward F G u v).card ≤
      (nbrs (G \ F) u).card * (nbrs (G \ F) v).card * (oriented (G \ F)).card := by
  rw [← card_product, ← card_product]
  let f : Choice V → Choice V := fun t => ((t.1.1,t.2.2),(t.1.2,t.2.1))
  refine card_le_card_of_injOn f ?_ (fun a _ b _ h => ?_)
  · intro t ht
    have H := (backward_mem_iff.mp ht).2.remove
    refine mem_product.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · change t.1.1 ∈ nbrs (G \ F) u
      exact mem_nbrs.mpr (mem_residual.mp (H (by simp [added, addedList])))
    · exact mem_nbrs.mpr ((mem_residual.mp (H (by simp [added, addedList])) :
        (G \ F).Adj t.2.2 v).symm)
    · change (t.1.2,t.2.1) ∈ oriented (G \ F)
      exact mem_oriented.mpr (mem_residual.mp (H (by simp [added, addedList])))
  · rcases a with ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩⟩
    rcases b with ⟨⟨b₁,b₂⟩,⟨b₃,b₄⟩⟩
    simp only [f, Prod.mk.injEq] at h ⊢
    tauto


theorem sigma_card_lower {A B : Type*} (S : Finset A) (T : A → Finset B)
    {a b : ℕ} (hS : a ≤ S.card) (hT : ∀ x ∈ S, b ≤ (T x).card) :
    a * b ≤ (S.sigma T).card := by
  rw [card_sigma]
  calc
    a * b ≤ S.card * b := Nat.mul_le_mul_right _ hS
    _ = ∑ _ ∈ S, b := by simp
    _ ≤ _ := sum_le_sum hT

theorem swForward_lower {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (G : CubicOn V) (u v : V) (huv : (G.val \ F).Adj u v) :
    ((oriented (G.val \ F)).card - 42) ^ 2 ≤ (swForward F G.val u v).card := by
  let H := G.val \ F
  let T₁ := avoidVertices H ({u,v} ∪ nbrs G.val u) {u,v}
  let T₂ (p : V × V) :=
    avoidVertices H ({u,v,p.1,p.2} ∪ nbrs G.val p.2) ({u,v,p.1,p.2} ∪ nbrs G.val v)
  have hc := sigma_card_lower T₁ T₂ (avoid_two_lower G F u v)
    (fun p _ => avoid_four_lower G F u v p.1 p.2 p.2 v)
  rw [← pow_two] at hc
  refine hc.trans (card_le_card_of_injOn (fun p : Σ _ : V × V, V × V => (p.1,p.2)) ?_ ?_)
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ hp
    obtain ⟨hp₁, hp₂⟩ := mem_sigma.mp hp
    obtain ⟨hxy, hx, hy⟩ := avoid_mem.mp hp₁
    obtain ⟨hzw, hz, hw⟩ := avoid_mem.mp hp₂
    simp only [mem_union, not_or, mem_insert, mem_singleton, mem_nbrs] at hx hy hz hw
    apply forward_of_adj ?_ huv hxy hzw hx.2 hz.2 (fun h => hw.2 h.symm)
    apply valid_of_vertices huv.ne
    · simpa only [mem_insert, mem_singleton, not_or] using hx.1
    · simpa only [mem_insert, mem_singleton, not_or] using hy
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hz.1.1, hz.1.2.1⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hw.1.1, hw.1.2.1⟩
    · exact hxy.ne
    · exact Ne.symm hz.1.2.2.1
    · exact Ne.symm hz.1.2.2.2
    · exact Ne.symm hw.1.2.2.2
    · exact hzw.ne
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    have h₁ : a = c := congrArg Prod.fst h
    have h₂ : b = d := congrArg Prod.snd h
    subst c
    subst d
    rfl

theorem swBackward_lower {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (G : CubicOn V) (u v : V) (huv : u ≠ v) (hno : ¬ G.val.Adj u v) :
    (nbrs (G.val \ F) u).card * (nbrs (G.val \ F) v).card * ((oriented (G.val \ F)).card - 42) ≤
      (swBackward F G.val u v).card := by
  let H := G.val \ F
  let T₁ := nbrs H u ×ˢ nbrs H v
  let T₂ (p : V × V) :=
    avoidVertices H ({u,v,p.1,p.2} ∪ nbrs G.val p.1) ({u,v,p.1,p.2} ∪ nbrs G.val p.2)
  have hc := sigma_card_lower T₁ T₂ (le_refl T₁.card)
    (fun p _ => avoid_four_lower G F u v p.1 p.2 p.1 p.2)
  simp only [T₁, H, card_product] at hc
  refine hc.trans (card_le_card_of_injOn
    (fun p : Σ _ : V × V, V × V => ((p.1.1,p.2.1),(p.2.2,p.1.2))) ?_ ?_)
  · rintro ⟨⟨x,w⟩,⟨y,z⟩⟩ hp
    obtain ⟨hp₁, hp₂⟩ := mem_sigma.mp hp
    obtain ⟨hux', hvw'⟩ := mem_product.mp hp₁
    have hux := mem_nbrs.mp hux'
    have hvw := mem_nbrs.mp hvw'
    obtain ⟨hyz, hy, hz⟩ := avoid_mem.mp hp₂
    simp only [mem_union, not_or, mem_insert, mem_singleton, mem_nbrs] at hy hz
    apply backward_of_adj ?_ hux hyz hvw.symm hno hy.2 (fun h => hz.2 h.symm)
    apply valid_of_vertices huv
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hux.ne, fun he => hno (he ▸ hux.1)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hy.1.1, hy.1.2.1⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hz.1.1, hz.1.2.1⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun he => hno (he ▸ hvw.1.symm), Ne.symm hvw.ne⟩
    · exact Ne.symm hy.1.2.2.1
    · exact Ne.symm hz.1.2.2.1
    · exact hyz.ne
    · exact hy.1.2.2.2
    · exact hz.1.2.2.2
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _ ⟨⟨e,f⟩,⟨g,h⟩⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    rfl

noncomputable def completions {V : Type*} [Finite V] (F : SimpleGraph V) : Finset (CubicOn V) :=
  (Set.toFinite {G : CubicOn V | F ≤ G.val}).toFinset

@[simp]
theorem mem_completions {V : Type*} [Finite V] {F : SimpleGraph V} {G : CubicOn V} :
    G ∈ completions F ↔ F ≤ G.val := Set.Finite.mem_toFinset _

noncomputable def yesGraphs {V : Type*} [Finite V] (F : SimpleGraph V) (u v : V) :
    Finset (CubicOn V) := by
  classical
  exact (completions F).filter fun G => G.val.Adj u v

noncomputable def noGraphs {V : Type*} [Finite V] (F : SimpleGraph V) (u v : V) :
    Finset (CubicOn V) := by
  classical
  exact (completions F).filter fun G => ¬ G.val.Adj u v

theorem yes_mem {V : Type*} [Finite V] {F : SimpleGraph V} {u v : V} {G : CubicOn V} :
    G ∈ yesGraphs F u v ↔ F ≤ G.val ∧ G.val.Adj u v := by
  classical
  simp [yesGraphs]

theorem no_mem {V : Type*} [Finite V] {F : SimpleGraph V} {u v : V} {G : CubicOn V} :
    G ∈ noGraphs F u v ↔ F ≤ G.val ∧ ¬ G.val.Adj u v := by
  classical
  simp [noGraphs]

theorem graph_partition {V : Type*} [Finite V] (F : SimpleGraph V) (u v : V) :
    (yesGraphs F u v).card + (noGraphs F u v).card = (completions F).card := by
  classical
  rw [← card_union_of_disjoint (show Disjoint (yesGraphs F u v) (noGraphs F u v) from
    Finset.disjoint_left.mpr fun _ hy hn => (no_mem.mp hn).2 (yes_mem.mp hy).2)]
  congr 1
  ext G
  simp only [mem_union, yes_mem, no_mem, mem_completions]
  tauto

noncomputable def moved {V : Type*} [Fintype V] [DecidableEq V] (G : CubicOn V)
    {F : SimpleGraph V} {P Q : Finset (Sym2 V)} (h : Move F G.val P Q) : CubicOn V :=
  ⟨edit G.val P Q, fun w => by rw [← nbrs_card, h.degree_preserved, nbrs_cubic]⟩

/-- The forward and backward switches are inverse on pairs of graphs and choices. -/
theorem switch_counts {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (u v : V) :
    ∑ G ∈ yesGraphs F u v, (swForward F G.val u v).card =
      ∑ G ∈ noGraphs F u v, (swBackward F G.val u v).card := by
  classical
  let A := (yesGraphs F u v).sigma fun G => swForward F G.val u v
  let B := (noGraphs F u v).sigma fun G => swBackward F G.val u v
  rw [← card_sigma, ← card_sigma]
  change A.card = B.card
  let mp (p : Σ _ : CubicOn V, Choice V) (hp : p ∈ A) : Σ _ : CubicOn V, Choice V :=
    ⟨moved p.1 (forward_mem_iff.mp (mem_sigma.mp hp).2).2, p.2⟩
  let mq (q : Σ _ : CubicOn V, Choice V) (hq : q ∈ B) : Σ _ : CubicOn V, Choice V :=
    ⟨moved q.1 (backward_mem_iff.mp (mem_sigma.mp hq).2).2, q.2⟩
  have hp (p) (h : p ∈ A) : mp p h ∈ B := by
    obtain ⟨hpG, hpT⟩ := mem_sigma.mp h
    obtain ⟨hv, hm⟩ := forward_mem_iff.mp hpT
    have hFG := (yes_mem.mp hpG).1
    have hT : p.2 ∈ swBackward F (mp p h).1.val u v :=
      backward_mem_iff.mpr ⟨hv, hm.inverse hFG⟩
    exact mem_sigma.mpr ⟨no_mem.mpr ⟨hm.fixed hFG, backward_not_adj hT⟩, hT⟩
  have hq (q) (h : q ∈ B) : mq q h ∈ A := by
    obtain ⟨hqG, hqT⟩ := mem_sigma.mp h
    obtain ⟨hv, hm⟩ := backward_mem_iff.mp hqT
    have hFG := (no_mem.mp hqG).1
    have hT : q.2 ∈ swForward F (mq q h).1.val u v :=
      forward_mem_iff.mpr ⟨hv, hm.inverse hFG⟩
    exact mem_sigma.mpr ⟨yes_mem.mpr ⟨hm.fixed hFG, forward_adj hT⟩, hT⟩
  refine card_bij' mp mq hp hq ?_ ?_
  · intro p h
    apply Sigma.ext
    · exact Subtype.ext ((forward_mem_iff.mp (mem_sigma.mp h).2).2.undo (yes_mem.mp (mem_sigma.mp h).1).1)
    · rfl
  · intro q h
    apply Sigma.ext
    · exact Subtype.ext ((backward_mem_iff.mp (mem_sigma.mp h).2).2.undo (no_mem.mp (mem_sigma.mp h).1).1)
    · rfl


theorem oriented_degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (oriented G).card = ∑ v : V, (nbrs G v).card := by
  classical
  let e : ↥(oriented G) ≃ G.Dart :=
    ⟨fun p => ⟨p.val, mem_oriented.mp p.property⟩,
      fun d => ⟨d.toProd, mem_oriented.mpr d.adj⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_coe, Fintype.card_congr e, G.dart_card_eq_sum_degrees]
  exact sum_congr rfl fun v _ => by rw [nbrs_card, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem oriented_cubic {V : Type*} [Fintype V] (G : CubicOn V) :
    (oriented G.val).card = 3 * Fintype.card V := by
  rw [oriented_degree_sum]
  simp only [nbrs_cubic, sum_const, card_univ, smul_eq_mul, mul_comm]

theorem residual_card {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} (G : CubicOn V) (hF : F ≤ G.val) :
    (oriented (G.val \ F)).card = 3 * Fintype.card V - 2 * (edges F).card := by
  rw [oriented_card, edges_diff, card_sdiff_of_subset (edges_mono hF), Nat.mul_sub,
    ← oriented_card, oriented_cubic]

theorem switch_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (u v : V) (huv : u ≠ v) (hF : ¬ F.Adj u v) :
    let M := 3 * Fintype.card V - 2 * (edges F).card
    let D := (3 - (nbrs F u).card) * (3 - (nbrs F v).card)
    let A := (yesGraphs F u v).card
    let B := (noGraphs F u v).card
    A * (M - 42) ^ 2 ≤ B * D * M ∧ B * D * (M - 42) ≤ A * M ^ 2 := by
  dsimp only
  let M := 3 * Fintype.card V - 2 * (edges F).card
  let D := (3 - (nbrs F u).card) * (3 - (nbrs F v).card)
  let S := yesGraphs F u v
  let T := noGraphs F u v
  change S.card * (M - 42) ^ 2 ≤ T.card * D * M ∧ T.card * D * (M - 42) ≤ S.card * M ^ 2
  have hfl (G : CubicOn V) (hG : G ∈ S) : (M - 42) ^ 2 ≤ (swForward F G.val u v).card := by
    have hG' := yes_mem.mp hG
    simpa only [M, residual_card G hG'.1] using
      swForward_lower F G u v (show (G.val \ F).Adj u v from ⟨hG'.2, hF⟩)
  have hfu (G : CubicOn V) (hG : G ∈ S) : (swForward F G.val u v).card ≤ M ^ 2 := by
    simpa only [M, residual_card G (yes_mem.mp hG).1] using swForward_upper F G.val u v
  have hbl (G : CubicOn V) (hG : G ∈ T) : D * (M - 42) ≤ (swBackward F G.val u v).card := by
    have hG' := no_mem.mp hG
    simpa only [M, D, residual_card G hG'.1, nbrs_diff_card G hG'.1] using
      swBackward_lower F G u v huv hG'.2
  have hbu (G : CubicOn V) (hG : G ∈ T) : (swBackward F G.val u v).card ≤ D * M := by
    have hG' := (no_mem.mp hG).1
    simpa only [M, D, residual_card G hG', nbrs_diff_card G hG'] using
      swBackward_upper F G.val u v
  constructor
  · calc
      _ = ∑ _ ∈ S, (M - 42) ^ 2 := by simp
      _ ≤ ∑ G ∈ S, (swForward F G.val u v).card := sum_le_sum hfl
      _ = ∑ G ∈ T, (swBackward F G.val u v).card := switch_counts F u v
      _ ≤ ∑ _ ∈ T, D * M := sum_le_sum hbu
      _ = _ := by simp [mul_assoc]
  · calc
      _ = ∑ _ ∈ T, D * (M - 42) := by simp [mul_assoc]
      _ ≤ ∑ G ∈ T, (swBackward F G.val u v).card := sum_le_sum hbl
      _ = ∑ G ∈ S, (swForward F G.val u v).card := (switch_counts F u v).symm
      _ ≤ ∑ _ ∈ S, M ^ 2 := sum_le_sum hfu
      _ = _ := by simp

noncomputable def correction (k : ℕ) : ℝ := 1 - 13 / (k : ℝ)

theorem correction_pos {k : ℕ} (hk : 64 ≤ k) : 0 < correction k := by
  have hkr : (64 : ℝ) ≤ k := by exact_mod_cast hk
  unfold correction
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by linarith : 0 < (k : ℝ)), one_mul]
  linarith

theorem correction_le_one (k : ℕ) : correction k ≤ 1 := sub_le_self _ (by positivity)

theorem real_switch_bounds {k M D A B : ℝ} (hk : 64 ≤ k) (hM : 4 * k ≤ M) (hD : 0 ≤ D)
    (hD9 : D ≤ 9) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : A * (M - 42) ^ 2 ≤ B * D * M) (hL : B * D * (M - 42) ≤ A * M ^ 2) :
    let δ := 1 - 13 / k
    (A + B) * (D / M * δ) ≤ A ∧ A ≤ (A + B) * (D / M / δ ^ 2) := by
  let δ : ℝ := 1 - 13 / k
  change (A + B) * (D / M * δ) ≤ A ∧ A ≤ (A + B) * (D / M / δ ^ 2)
  have hk0 : 0 < k := by linarith
  have hM0 : 0 < M := by linarith
  have hM42 : 0 < M - 42 := by linarith
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ hk0).mpr (by linarith))
  have hδ1 : δ ≤ 1 := sub_le_self _ (by positivity)
  have hδM : δ * M ≤ M - 52 := by
    have h := (le_div_iff₀ hk0).mpr (show 52 * k ≤ 13 * M by linarith)
    dsimp [δ]
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    linarith
  have hδ9 : δ * (M + 9) ≤ M - 42 := by
    rw [mul_add]
    linarith
  let T := M ^ 2 + D * (M - 42)
  have hT : 0 < T := by dsimp [T]; positivity
  have hDT : (A + B) * D * (M - 42) ≤ A * T := by dsimp [T]; linarith
  have hδT : δ * T ≤ M * (M - 42) := by
    calc
      _ ≤ δ * (M * (M + 9)) := by
        apply mul_le_mul_of_nonneg_left _ hδ.le
        dsimp [T]
        nlinarith [mul_le_mul_of_nonneg_right hD9 hM42.le]
      _ = M * (δ * (M + 9)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ9 hM0.le
  have hl : ((A + B) * D * δ) * T ≤ (A * M) * T := by
    calc
      _ = ((A + B) * D) * (δ * T) := by ring
      _ ≤ ((A + B) * D) * (M * (M - 42)) :=
        mul_le_mul_of_nonneg_left hδT (by positivity)
      _ = M * ((A + B) * D * (M - 42)) := by ring
      _ ≤ M * (A * T) := mul_le_mul_of_nonneg_left hDT hM0.le
      _ = _ := by ring
  constructor
  · have hh := le_of_mul_le_mul_right hl hT
    have hd : (A + B) * (D / M * δ) = ((A + B) * D * δ) / M := by ring
    rw [hd, div_le_iff₀ hM0]
    exact hh
  · have hsq : (δ * M) ^ 2 ≤ (M - 42) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hδM.trans (by linarith)) 2
    have hu := (mul_le_mul_of_nonneg_left hsq hA).trans hU
    have hlast := mul_le_mul_of_nonneg_right (show B ≤ A + B by linarith)
      (show 0 ≤ D * M by positivity)
    have hdone : (A * (M * δ ^ 2)) * M ≤ ((A + B) * D) * M := by
      nlinarith [hu, hlast]
    have hh := le_of_mul_le_mul_right hdone hM0
    have hd : (A + B) * (D / M / δ ^ 2) = ((A + B) * D) / (M * δ ^ 2) := by ring
    rw [hd, le_div_iff₀ (by positivity)]
    exact hh

/-- One more prescribed edge changes the completion count by its residual-degree factor, up to the uniform correction. -/
theorem relative_step {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 64 ≤ k) (F : SimpleGraph V) (u v : V) (huv : u ≠ v) (hF : ¬ F.Adj u v)
    (hm : 4 * k ≤ 3 * Fintype.card V - 2 * (edges F).card) :
    let M := 3 * Fintype.card V - 2 * (edges F).card
    let D := (3 - (nbrs F u).card) * (3 - (nbrs F v).card)
    let N := ((completions F).card : ℝ)
    let A := ((yesGraphs F u v).card : ℝ)
    N * ((D : ℝ) / M * correction k) ≤ A ∧
      A ≤ N * ((D : ℝ) / M / correction k ^ 2) := by
  dsimp only
  let M := 3 * Fintype.card V - 2 * (edges F).card
  let D := (3 - (nbrs F u).card) * (3 - (nbrs F v).card)
  have hM : (4 : ℝ) * k ≤ M := by exact_mod_cast hm
  have hK : (64 : ℝ) ≤ k := by exact_mod_cast hk
  have h42 : 42 ≤ M := by omega
  have hD : D ≤ 9 := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have H := switch_bounds F u v huv hF
  change (yesGraphs F u v).card * (M - 42) ^ 2 ≤ (noGraphs F u v).card * D * M ∧
    (noGraphs F u v).card * D * (M - 42) ≤ (yesGraphs F u v).card * M ^ 2 at H
  have hU : (↑(yesGraphs F u v).card : ℝ) * ((M : ℝ) - 42) ^ 2 ≤
      (noGraphs F u v).card * (D : ℝ) * (M : ℝ) := by exact_mod_cast H.1
  have hL : (↑(noGraphs F u v).card : ℝ) * (D : ℝ) * ((M : ℝ) - 42) ≤
      (yesGraphs F u v).card * (M : ℝ) ^ 2 := by exact_mod_cast H.2
  have h := real_switch_bounds hK hM (show 0 ≤ (D : ℝ) by positivity)
    (show (D : ℝ) ≤ 9 by exact_mod_cast hD) (by positivity) (by positivity) hU hL
  have hN : (↑(yesGraphs F u v).card : ℝ) + (noGraphs F u v).card = (completions F).card := by
    exact_mod_cast graph_partition F u v
  change ((completions F).card : ℝ) * ((D : ℝ) / M * correction k) ≤ (yesGraphs F u v).card ∧
    (yesGraphs F u v).card ≤ ((completions F).card : ℝ) * ((D : ℝ) / M / correction k ^ 2)
  simpa only [hN, correction] using h


abbrev Order (k : ℕ) := Fin k ↪ Fin (2 * k)

/-- Cycle positions are taken modulo the length, so the final edge returns to the first vertex. -/
def vertex {k : ℕ} (hk : 0 < k) (f : Order k) (j : ℕ) : Fin (2 * k) :=
  f ⟨j % k, Nat.mod_lt _ hk⟩

theorem vertex_eq_iff {k : ℕ} (hk : 0 < k) (f : Order k) (i j : ℕ) :
    vertex hk f i = vertex hk f j ↔ i % k = j % k :=
  ⟨fun h => congrArg Fin.val (f.injective h), fun h => congrArg f (Fin.ext h)⟩

theorem succ_mod {k i : ℕ} (hi : i < k) :
    (i + 1) % k = if i + 1 < k then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = k by omega, Nat.mod_self]

theorem vertex_succ_ne {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i < k) :
    vertex (by omega) f i ≠ vertex (by omega) f (i + 1) := by
  intro he
  have h := (vertex_eq_iff (by omega) f i (i+1)).mp he
  rw [Nat.mod_eq_of_lt hi, succ_mod hi] at h
  split at h <;> omega

def cycleEdge {k : ℕ} (hk : 0 < k) (f : Order k) (i : ℕ) : Sym2 (Fin (2 * k)) :=
  s(vertex hk f i, vertex hk f (i+1))

theorem cycleEdge_inj {k : ℕ} (hk : 3 ≤ k) (f : Order k) :
    (↑(range k) : Set ℕ).InjOn (cycleEdge (by omega) f) := by
  intro i hi j hj he
  have hi' : i < k := mem_range.mp hi
  have hj' : j < k := mem_range.mp hj
  rcases Sym2.eq_iff.mp he with h | h
  · have h₁ := (vertex_eq_iff (by omega) f i j).mp h.1
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h₁
  · have e₁ := (vertex_eq_iff (by omega) f i (j+1)).mp h.1
    have e₂ := (vertex_eq_iff (by omega) f (i+1) j).mp h.2
    rw [Nat.mod_eq_of_lt hi', succ_mod hj'] at e₁
    rw [Nat.mod_eq_of_lt hj', succ_mod hi'] at e₂
    split at e₁ <;> split at e₂ <;> omega

def prefixEdges {k : ℕ} (hk : 0 < k) (f : Order k) (i : ℕ) : Finset (Sym2 (Fin (2 * k))) :=
  (range i).image (cycleEdge hk f)

def prefixGraph {k : ℕ} (hk : 0 < k) (f : Order k) (i : ℕ) : SimpleGraph (Fin (2 * k)) :=
  fromEdgeSet (prefixEdges hk f i : Set (Sym2 (Fin (2 * k))))

theorem prefix_eq_edges {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i ≤ k) :
    edges (prefixGraph (by omega) f i) = prefixEdges (by omega) f i := by
  apply edges_from
  intro e he
  obtain ⟨j, hj, rfl⟩ := mem_image.mp he
  exact fun hn => vertex_succ_ne hk f ((mem_range.mp hj).trans_le hi) (Sym2.mk_isDiag_iff.mp hn)

theorem prefix_card {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i ≤ k) :
    (edges (prefixGraph (by omega) f i)).card = i := by
  rw [prefix_eq_edges hk f hi, prefixEdges, card_image_of_injOn, card_range]
  exact (cycleEdge_inj hk f).mono (by exact_mod_cast range_mono hi)

theorem prefix_incidence {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i m : ℕ}
    (hi : i < k) (hm : m < k) {e : Sym2 (Fin (2 * k))} :
    e ∈ incident (vertex (by omega) f m) (edges (prefixGraph (by omega) f i)) ↔
      ∃ j < i, e = cycleEdge (by omega) f j ∧ (m = j ∨ m = j + 1) := by
  rw [prefix_eq_edges hk f hi.le]
  constructor
  · intro he
    obtain ⟨hej, hv⟩ := mem_filter.mp he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hej
    have hj' := mem_range.mp hj
    refine ⟨j, hj', rfl, ?_⟩
    have hmem : vertex (by omega) f m ∈ s(vertex (by omega) f j, vertex (by omega) f (j + 1)) := hv
    rw [Sym2.mem_iff, vertex_eq_iff, vertex_eq_iff, Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (hj'.trans hi), Nat.mod_eq_of_lt (by omega : j + 1 < k)] at hmem
    exact hmem
  · rintro ⟨j, hj, rfl, hmj⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩, ?_⟩
    rcases hmj with rfl | rfl
    · exact Sym2.mem_iff.mpr (Or.inl rfl)
    · exact Sym2.mem_iff.mpr (Or.inr rfl)

theorem prefix_left_degree {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i < k) :
    (nbrs (prefixGraph (by omega) f i) (vertex (by omega) f i)).card = if i = 0 then 0 else 1 := by
  rw [← incident_card]
  by_cases h0 : i = 0
  · rw [if_pos h0]
    apply card_eq_zero.mpr
    ext e
    rw [prefix_incidence hk f hi hi]
    simp [h0]
  · rw [if_neg h0, card_eq_one]
    refine ⟨cycleEdge (by omega) f (i-1), ?_⟩
    ext e
    rw [prefix_incidence hk f hi hi, mem_singleton]
    constructor
    · rintro ⟨j,hj,rfl,hm⟩
      have hji : j = i - 1 := by omega
      rw [hji]
    · intro he
      exact ⟨i-1, by omega, he, Or.inr (by omega)⟩

theorem prefix_right_degree {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i < k) :
    (nbrs (prefixGraph (by omega) f i) (vertex (by omega) f (i+1))).card =
      if i + 1 = k then 1 else 0 := by
  rw [← incident_card]
  by_cases he : i + 1 = k
  · rw [if_pos he, card_eq_one]
    have heq : vertex (by omega) f (i + 1) = vertex (by omega) f 0 := by
      apply (vertex_eq_iff (by omega) f (i+1) 0).mpr
      simp [he]
    rw [heq]
    refine ⟨cycleEdge (by omega) f 0, ?_⟩
    ext e
    rw [prefix_incidence hk f hi (by omega), mem_singleton]
    constructor
    · rintro ⟨j,hj,rfl,hj'⟩
      have hj0 : j = 0 := by omega
      rw [hj0]
    · intro h
      exact ⟨0, by omega, h, Or.inl rfl⟩
  · rw [if_neg he]
    apply card_eq_zero.mpr
    ext e
    rw [prefix_incidence hk f hi (by omega)]
    constructor
    · rintro ⟨j,hj,_,hj'⟩; omega
    · exact fun he => (Finset.notMem_empty e he).elim

theorem prefix_not_edge {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i < k) :
    ¬ (prefixGraph (by omega) f i).Adj (vertex (by omega) f i) (vertex (by omega) f (i+1)) := by
  intro hadj
  have hm : cycleEdge (by omega) f i ∈ edges (prefixGraph (by omega) f i) :=
    mem_edges.mpr hadj
  rw [prefix_eq_edges hk f hi.le] at hm
  obtain ⟨j,hj,hji⟩ := mem_image.mp hm
  have : j = i := cycleEdge_inj hk f (mem_range.mpr ((mem_range.mp hj).trans hi)) (mem_range.mpr hi) hji
  subst j
  exact (lt_irrefl i) (mem_range.mp hj)

theorem prefix_completion_step {k : ℕ} (hk : 3 ≤ k) (f : Order k) {i : ℕ} (hi : i < k) :
    completions (prefixGraph (by omega) f (i+1)) =
      yesGraphs (prefixGraph (by omega) f i) (vertex (by omega) f i) (vertex (by omega) f (i+1)) := by
  ext G
  rw [mem_completions, yes_mem]
  have he : edges (prefixGraph (by omega) f (i+1)) =
      insert (cycleEdge (by omega) f i) (edges (prefixGraph (by omega) f i)) := by
    rw [prefix_eq_edges hk f (by omega : i+1 ≤ k), prefix_eq_edges hk f hi.le,
      prefixEdges, prefixEdges, range_add_one, image_insert]
  rw [← (show edges (prefixGraph (by omega) f (i+1)) ⊆ edges G.val ↔ prefixGraph (by omega) f (i+1) ≤ G.val from ⟨le_of_edges_mono, edges_mono⟩)]
  rw [he, insert_subset_iff]
  exact and_comm.trans (and_congr ⟨le_of_edges_mono, edges_mono⟩ mem_edges)

def rateNum (k i : ℕ) : ℕ :=
  (if i = 0 then 3 else 2) * (if i + 1 = k then 2 else 3)

def rateDen (k i : ℕ) : ℕ := 6 * k - 2 * i

noncomputable def rate (k i : ℕ) : ℝ := (rateNum k i : ℝ) / (rateDen k i : ℝ)

theorem rate_nonneg (k i : ℕ) : 0 ≤ rate k i := by unfold rate; positivity

theorem rateDen_pos {k i : ℕ} (hi : i < k) : 0 < rateDen k i := by unfold rateDen; omega

theorem prefix_step {k : ℕ} (hk : 64 ≤ k) (f : Order k) {i : ℕ} (hi : i < k) :
    let A := ((completions (prefixGraph (by omega) f (i+1))).card : ℝ)
    let B := ((completions (prefixGraph (by omega) f i)).card : ℝ)
    B * (rate k i * correction k) ≤ A ∧ A ≤ B * (rate k i / correction k ^ 2) := by
  let g := prefixGraph (by omega) f i
  let u := vertex (by omega) f i
  let v := vertex (by omega) f (i+1)
  have hM : 3 * Fintype.card (Fin (2*k)) - 2 * (edges g).card = rateDen k i := by
    rw [Fintype.card_fin, prefix_card (by omega) f hi.le, rateDen]
    omega
  have hD : (3 - (nbrs g u).card) * (3 - (nbrs g v).card) = rateNum k i := by
    dsimp [g,u,v,rateNum]
    rw [prefix_left_degree (by omega) f hi, prefix_right_degree (by omega) f hi]
    split <;> split <;> decide
  have hh := relative_step hk g u v (vertex_succ_ne (by omega) f hi) (prefix_not_edge (by omega) f hi)
    (by rw [hM, rateDen]; omega)
  dsimp only at hh ⊢
  rw [hM, hD, ← rate, ← prefix_completion_step (by omega) f hi] at hh
  exact hh


theorem completions_base {V : Type*} [Finite V] : (completions (⊥ : SimpleGraph V)).card =
    Nat.card (CubicOn V) := by
  classical
  let : Fintype (CubicOn V) := Fintype.ofFinite _
  have hAll : completions (⊥ : SimpleGraph V) = univ := by
    ext G; simp
  rw [hAll, card_univ, Nat.card_eq_fintype_card]

theorem prefix_zero {k : ℕ} (hk : 0 < k) (f : Order k) :
    prefixGraph hk f 0 = ⊥ := by
  simp [prefixGraph, prefixEdges]

/-- Multiplying the edge bounds telescopes the completion counts. -/
theorem completion_iterate {k : ℕ} (hk : 64 ≤ k) (f : Order k) :
    let N := (Nat.card (CubicOn (Fin (2*k))) : ℝ)
    let P := ∏ i ∈ range k, rate k i
    let A := ((completions (prefixGraph (by omega) f k)).card : ℝ)
    N * P * correction k ^ k ≤ A ∧ A ≤ N * P * ((correction k ^ 2)⁻¹) ^ k := by
  let N := (Nat.card (CubicOn (Fin (2*k))) : ℝ)
  let A (j : ℕ) := ((completions (prefixGraph (by omega) f j)).card : ℝ)
  let δ := correction k
  let τ := (δ ^ 2)⁻¹
  have hδ : 0 < δ := correction_pos hk
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have step (j : ℕ) (hj : j ≤ k) :
      N * (∏ i ∈ range j, rate k i) * δ ^ j ≤ A j ∧
      A j ≤ N * (∏ i ∈ range j, rate k i) * τ ^ j := by
    induction j with
    | zero =>
      simp only [A, N, prefix_zero, completions_base, range_zero, prod_empty, pow_zero, mul_one, le_refl,
        and_self]
    | succ j ih =>
      have hj' : j < k := by omega
      have hstep := prefix_step hk f hj'
      have hL : A j * (rate k j * δ) ≤ A (j+1) := hstep.1
      have hU : A (j+1) ≤ A j * (rate k j * τ) := by
        simpa only [τ, δ, div_eq_mul_inv] using hstep.2
      obtain ⟨hlo, hhi⟩ := ih hj'.le
      rw [prod_range_succ, pow_succ, pow_succ]
      constructor
      · refine le_trans ?_ hL
        calc
          _ = (N * (∏ i ∈ range j, rate k i) * δ ^ j) * (rate k j * δ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hlo (mul_nonneg (rate_nonneg _ _) hδ.le)
      · refine hU.trans ?_
        calc
          _ ≤ (N * (∏ i ∈ range j, rate k i) * τ ^ j) * (rate k j * τ) :=
            mul_le_mul_of_nonneg_right hhi (mul_nonneg (rate_nonneg _ _) hτ)
          _ = _ := by ring
  exact step k le_rfl

theorem correction_powers {k : ℕ} (hk : 64 ≤ k) :
    Real.exp (-26) ≤ correction k ^ k ∧ ((correction k ^ 2)⁻¹) ^ k ≤ Real.exp 52 := by
  let δ := correction k
  have hδ : 0 < δ := correction_pos hk
  have hkR : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hhalf : (1/2:ℝ) ≤ δ := by
    have h : (13 : ℝ) / k ≤ 1/2 := (div_le_iff₀ hk0).mpr (by linarith)
    dsimp [δ, correction]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
  rw [Real.log_inv] at hlog
  have hcancel : δ⁻¹ - 1 = (13 / (k : ℝ)) / δ := by
    have h : δ⁻¹ - 1 = (1 - δ) / δ := by field_simp
    rw [h]
    congr 1
    dsimp [δ, correction]
    ring
  have h26 : (13 / (k : ℝ)) / δ ≤ 26 / (k : ℝ) := by
    rw [div_le_iff₀ hδ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk0]
    linarith
  have hlog26 := hlog.trans (hcancel ▸ h26)
  have hlogk : -26 ≤ (k : ℝ) * Real.log δ := by
    have hh := (le_div_iff₀ hk0).mp hlog26
    linarith
  have hl : Real.exp (-26) ≤ δ ^ k := by
    rw [← Real.exp_log (pow_pos hδ _), Real.exp_le_exp, Real.log_pow]
    exact hlogk
  refine ⟨hl, ?_⟩
  change ((δ ^ 2)⁻¹) ^ k ≤ _
  rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hl 2
  have h := inv_le_inv₀ (pow_pos (pow_pos hδ k) 2) (pow_pos (Real.exp_pos (-26)) 2) |>.mpr hsq
  have hn : (Real.exp (-26) ^ 2)⁻¹ = Real.exp 52 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_neg]
    norm_num
  rw [hn] at h
  exact h

theorem rateNum_prod {k : ℕ} (hk : 0 < k) :
    ∏ i ∈ range k, (rateNum k i : ℝ) = 6 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  have hL : ∏ i ∈ range (m+1), (if i = 0 then (3:ℝ) else 2) = 3 * 2 ^ m := by
    rw [prod_range_succ']
    simp [mul_comm]
  have hR : ∏ i ∈ range (m+1), (if i+1=m+1 then (2:ℝ) else 3) = 3 ^ m * 2 := by
    rw [prod_range_succ]
    simp only [ite_true]
    congr 1
    calc
      _ = ∏ _ ∈ range m, (3 : ℝ) := prod_congr rfl fun i hi =>
        if_neg (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  simp only [rateNum, Nat.cast_mul, Nat.cast_ite, Nat.cast_ofNat, prod_mul_distrib]
  rw [hL, hR, pow_succ, show (6 : ℝ)^m = 2^m * 3^m by rw [← mul_pow]; norm_num]
  ring

theorem rateDen_prod (k : ℕ) :
    ∏ i ∈ range k, (rateDen k i : ℝ) = 2 ^ k * ((3*k).descFactorial k : ℝ) := by
  have h (i : ℕ) : (rateDen k i : ℝ) = 2 * ((3*k-i : ℕ) : ℝ) := by
    rw [rateDen, show 6*k = 2 * (3*k) by omega, ← Nat.mul_sub, Nat.cast_mul]
    norm_num
  simp only [h, prod_mul_distrib, prod_const, card_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]

noncomputable def model (k : ℕ) : ℝ :=
  (((2*k).factorial : ℝ) ^ 2 * (3 : ℝ) ^ k) / ((k.factorial : ℝ) * ((3*k).factorial : ℝ))

theorem descend_real {n k : ℕ} (h : k ≤ n) :
    (n.descFactorial k : ℝ) = (n.factorial : ℝ) / ((n-k).factorial : ℝ) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

theorem orders_mul_rate {k : ℕ} (hk : 0 < k) :
    (Fintype.card (Order k) : ℝ) * (∏ i ∈ range k, rate k i) = model k := by
  have hcard : Fintype.card (Order k) = (2*k).descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  unfold rate model
  rw [hcard, prod_div_distrib, rateNum_prod hk, rateDen_prod, descend_real (by omega : k ≤ 2*k),
    descend_real (by omega : k ≤ 3*k), show 2*k-k = k by omega, show 3*k-k = 2*k by omega]
  rw [show (6:ℝ)^k = 2^k * 3^k by rw [← mul_pow]; norm_num]
  have h₂ : ((2*k).factorial : ℝ) ≠ 0 := by positivity
  have h₃ : ((3*k).factorial : ℝ) ≠ 0 := by positivity
  have h₁ : (k.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ)^k ≠ 0 := by positivity
  field_simp


theorem exists_cubic {k : ℕ} (hk : 3 ≤ k) : Nonempty (CubicOn (Fin (2*k))) := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  let H := (completeGraph (Fin 2)).boxProd (cycleGraph (m+3))
  let e : Fin (2*(m+3)) ≃ Fin 2 × Fin (m+3) := finProdFinEquiv.symm
  refine ⟨⟨H.comap e, fun v => ?_⟩⟩
  rw [neighborSet_comap]
  let he : ↥(e ⁻¹' H.neighborSet (e v)) ≃ ↥(H.neighborSet (e v)) :=
    ⟨fun a => ⟨e a.val, a.property⟩,
      fun b => ⟨e.symm b.val, by simpa only [Set.mem_preimage, e.apply_symm_apply] using b.property⟩,
      fun a => Subtype.ext (e.symm_apply_apply a.val),
      fun b => Subtype.ext (e.apply_symm_apply b.val)⟩
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  change (SimpleGraph.boxProd (completeGraph (Fin 2)) (cycleGraph (m+3))).degree (e v) = 3
  rw [degree_boxProd, cycleGraph_degree_three_le, complete_graph_degree, Fintype.card_fin]

open Filter
open scoped Topology

theorem factorial_stirling_factor {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) = Stirling.stirlingSeq n *
      (Real.sqrt (2*(n:ℝ)) * ((n:ℝ) / Real.exp 1)^n) := by
  rw [Stirling.stirlingSeq]
  field_simp

/-- The exponential terms and square-root factors in the factorial ratio simplify separately. -/
theorem model_stirling {k : ℕ} (hk : 0 < k) :
    model k = (16/9:ℝ)^k * (2 / Real.sqrt 3 *
      ((Stirling.stirlingSeq (2*k))^2 / (Stirling.stirlingSeq k * Stirling.stirlingSeq (3*k)))) := by
  let x : ℝ := (k:ℝ) / Real.exp 1
  let S := Stirling.stirlingSeq
  have hx : 0 < x := by dsimp [x]; positivity
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hfac1 : (k.factorial : ℝ) = S k * (Real.sqrt (2*(k:ℝ)) * x^k) :=
    factorial_stirling_factor hk
  have hfac2 : ((2*k).factorial : ℝ) = S (2*k) * (Real.sqrt (4*(k:ℝ)) * (2*x)^(2*k)) := by
    rw [factorial_stirling_factor (by omega : 0 < 2*k)]
    push_cast
    congr 3 <;> (try dsimp [x]) <;> ring
  have hfac3 : ((3*k).factorial : ℝ) = S (3*k) * (Real.sqrt (6*(k:ℝ)) * (3*x)^(3*k)) := by
    rw [factorial_stirling_factor (by omega : 0 < 3*k)]
    push_cast
    congr 3 <;> (try dsimp [x]) <;> ring
  have hsqrt : Real.sqrt (2*(k:ℝ)) * Real.sqrt (6*(k:ℝ)) = 2 * Real.sqrt 3 * k := by
    calc
      _ = Real.sqrt ((2*(k:ℝ)) * (6*(k:ℝ))) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((4*3:ℝ) * (k:ℝ)^2) := by congr 1; ring
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4*3:ℝ)), Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),
          Real.sqrt_sq hkR.le]
        norm_num
  have hRad : (Real.sqrt (4*(k:ℝ)))^2 / (Real.sqrt (2*(k:ℝ)) * Real.sqrt (6*(k:ℝ))) =
      2 / Real.sqrt 3 := by
    rw [Real.sq_sqrt (by positivity), hsqrt]
    field_simp <;> ring
  have hA : ((2*x)^(2*k))^2 = (((2*x)^2)^2)^k := by
    rw [pow_mul]
    exact pow_right_comm _ _ _
  have hB : (3*x)^(3*k) = ((3*x)^3)^k := pow_mul _ _ _
  have hPow : (((2*x)^(2*k))^2 * 3^k)/(x^k*(3*x)^(3*k)) = (16/9:ℝ)^k := by
    rw [hA, hB, ← mul_pow, ← mul_pow, ← div_pow]
    congr 1
    field_simp <;> ring
  calc
    model k = (S (2*k)^2 / (S k * S (3*k))) *
      ((Real.sqrt (4*(k:ℝ)))^2 / (Real.sqrt (2*(k:ℝ)) * Real.sqrt (6*(k:ℝ)))) *
      ((((2*x)^(2*k))^2 * 3^k)/(x^k*(3*x)^(3*k))) := by
        unfold model
        rw [hfac1, hfac2, hfac3]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    _ = _ := by rw [hRad, hPow]; dsimp [S]; ring

theorem model_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      c * (16/9:ℝ)^k ≤ model k ∧ model k ≤ C * (16/9:ℝ)^k := by
  obtain ⟨a, ha, hS⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have h2 : Tendsto (fun k : ℕ => 2*k) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun k hk => by omega
  have h3 : Tendsto (fun k : ℕ => 3*k) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun k hk => by omega
  let c : ℝ := 2 / Real.sqrt 3
  let f : ℕ → ℝ := fun k => c *
    ((Stirling.stirlingSeq (2*k))^2 / (Stirling.stirlingSeq k * Stirling.stirlingSeq (3*k)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hF : Tendsto f atTop (𝓝 c) := by
    have h := tendsto_const_nhds (x := c) |>.mul
      (((hS.comp h2).pow 2).div (hS.mul (hS.comp h3)) (mul_ne_zero ha.ne' ha.ne'))
    simpa only [f, Function.comp_apply, Pi.div_apply, pow_two, div_self (mul_ne_zero ha.ne' ha.ne'), mul_one] using h
  refine ⟨c/2, 2*c, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_order.mp hF).1 (c/2) (by linarith),
    (tendsto_order.mp hF).2 (2*c) (by linarith)] with k hk hlo hhi
  have hmodel : model k = (16/9:ℝ)^k * f k := model_stirling (by omega)
  rw [hmodel]
  constructor
  · rw [mul_comm (c/2)]
    exact mul_le_mul_of_nonneg_left hlo.le (by positivity)
  · rw [mul_comm (2*c)]
    exact mul_le_mul_of_nonneg_left hhi.le (by positivity)


open scoped Classical

def follows {k : ℕ} (G : CubicOn (Fin (2*k))) (f : Order k) : Prop :=
  ∀ i : Fin k, G.val.Adj (f i) (f (next i))

theorem complete_iff_follows {k : ℕ} (hk : 3 ≤ k) (f : Order k) (G : CubicOn (Fin (2*k))) :
    G ∈ completions (prefixGraph (by omega) f k) ↔ follows G f := by
  have hv (i : Fin k) : vertex (by omega) f i.val = f i :=
    congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have hvn (i : Fin k) : vertex (by omega) f (i.val+1) = f (next i) := rfl
  rw [mem_completions]
  constructor
  · intro hl i
    have he : cycleEdge (by omega) f i.val ∈ edges G.val := edges_mono hl (by
      rw [prefix_eq_edges hk f le_rfl]
      exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, rfl⟩)
    change s(vertex (by omega) f i.val,vertex (by omega) f (i.val+1)) ∈ edges G.val at he
    rw [hv, hvn] at he
    exact mem_edges.mp he
  · intro h
    apply le_of_edges_mono
    intro e he
    rw [prefix_eq_edges hk f le_rfl] at he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    let j : Fin k := ⟨i, mem_range.mp hi⟩
    have ho : cycleEdge (by omega) f i = s(f j,f (next j)) := by
      change s(vertex (by omega) f j.val,vertex (by omega) f (j.val+1)) = _
      rw [hv, hvn]
    rw [ho]
    exact mem_edges.mpr (show s(f j,f (next j)) ∈ G.val.edgeSet from h j)

noncomputable def descriptions (k : ℕ) (G : CubicOn (Fin (2*k))) : ℕ :=
  Nat.card {f : Fin k → Fin (2*k) // Injective f ∧ ∀ i, G.val.Adj (f i) (f (next i))}

theorem descriptions_filter (k : ℕ) (G : CubicOn (Fin (2*k))) :
    descriptions k G = ((univ : Finset (Order k)).filter (follows G)).card := by
  classical
  let e : {f : Fin k → Fin (2*k) // Injective f ∧ ∀ i, G.val.Adj (f i) (f (next i))} ≃
      {f : Order k // follows G f} :=
    ⟨fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,
      fun f => ⟨f.val, f.val.injective, f.property⟩, fun _ => rfl, fun _ => rfl⟩
  unfold descriptions
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_descriptions {k : ℕ} (hk : 3 ≤ k) [Fintype (CubicOn (Fin (2*k)))] :
    ∑ G : CubicOn (Fin (2*k)), (descriptions k G : ℝ) =
      ∑ f : Order k, ((completions (prefixGraph (by omega) f k)).card : ℝ) := by
  classical
  have he (f : Order k) : completions (prefixGraph (by omega) f k) =
      (univ : Finset (CubicOn (Fin (2*k)))).filter (fun G => follows G f) := by
    ext G
    rw [complete_iff_follows hk]
    simp
  calc
    _ = ∑ G : CubicOn (Fin (2*k)), ∑ f : Order k, if follows G f then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro G _
      rw [descriptions_filter, sum_boole]
    _ = ∑ f : Order k, ∑ G : CubicOn (Fin (2*k)), if follows G f then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro f _
      rw [he, sum_boole]

/-- Rounding the per-graph description count changes its contribution to the average by at most one. -/
theorem floor_bounds {k : ℕ} (hk : 0 < k) (G : CubicOn (Fin (2*k))) :
    (descriptions k G : ℝ) / (2 * (k : ℝ)) - 1 ≤ (halfCycles k G : ℝ) ∧
      (halfCycles k G : ℝ) ≤ (descriptions k G : ℝ) / (2 * (k : ℝ)) := by
  let n := descriptions k G
  let d := 2*k
  have hd : 0 < d := by omega
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : n % d + d * (n / d) = n := Nat.mod_add_div n d
  have hr : n % d < d := Nat.mod_lt n hd
  have hf : halfCycles k G = n / d := rfl
  have hdcast : (d : ℝ) = 2 * (k : ℝ) := by dsimp [d]; push_cast; rfl
  rw [hf, ← hdcast]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hdr]
    have hm : n ≤ (n / d + 1) * d := by
      rw [Nat.add_mul, one_mul, mul_comm (n / d)]
      omega
    exact_mod_cast hm
  · rw [le_div_iff₀ hdr]
    exact_mod_cast Nat.div_mul_le_self n d

theorem average_model {k : ℕ} (hk : 64 ≤ k) :
    Real.exp (-26) * model k / (2 * (k : ℝ)) - 1 ≤ average k ∧
      average k ≤ Real.exp 52 * model k / (2 * (k : ℝ)) := by
  classical
  let : Fintype (CubicOn (Fin (2*k))) := Fintype.ofFinite _
  let N := (Nat.card (CubicOn (Fin (2*k))) : ℝ)
  let P := ∏ i ∈ range k, rate k i
  let S := ∑ G : CubicOn (Fin (2*k)), (descriptions k G : ℝ)
  let T := ∑ G : CubicOn (Fin (2*k)), (halfCycles k G : ℝ)
  let d : ℝ := 2 * (k : ℝ)
  have hnN : 0 < Nat.card (CubicOn (Fin (2*k))) :=
    Nat.card_pos_iff.mpr ⟨exists_cubic (by omega), inferInstance⟩
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hnN
  have hP : 0 ≤ P := prod_nonneg (fun i _ => rate_nonneg k i)
  have hd : 0 < d := by
    have hh : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    dsimp [d]
    positivity
  have hmodel : (Fintype.card (Order k) : ℝ) * P = model k := orders_mul_rate (by omega)
  have hScount : S = ∑ f : Order k, ((completions (prefixGraph (by omega) f k)).card : ℝ) :=
    sum_descriptions (by omega)
  obtain ⟨hδ, hτ⟩ := correction_powers hk
  have hsl : N * (Real.exp (-26) * model k) ≤ S := by
    rw [hScount, ← hmodel]
    calc
      _ = ∑ _ : Order k, N * P * Real.exp (-26) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := sum_le_sum fun f _ =>
        (mul_le_mul_of_nonneg_left hδ (mul_nonneg hN.le hP)).trans (completion_iterate hk f).1
  have hsu : S ≤ N * (Real.exp 52 * model k) := by
    rw [hScount, ← hmodel]
    calc
      _ ≤ ∑ _ : Order k, N * P * Real.exp 52 := sum_le_sum fun f _ =>
        (completion_iterate hk f).2.trans (mul_le_mul_of_nonneg_left hτ (mul_nonneg hN.le hP))
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  have hfL : S / d - N ≤ T := by
    have hsum := sum_le_sum (s := (univ : Finset (CubicOn (Fin (2*k)))))
      (fun G _ => (floor_bounds (show 0 < k by omega) G).1)
    simpa only [S, T, d, sum_sub_distrib, sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
      N, Nat.card_eq_fintype_card] using hsum
  have hfU : T ≤ S / d := by
    have hsum := sum_le_sum (s := (univ : Finset (CubicOn (Fin (2*k)))))
      (fun G _ => (floor_bounds (show 0 < k by omega) G).2)
    simpa only [S, T, d, sum_div] using hsum
  change Real.exp (-26) * model k / d - 1 ≤ T / N ∧ T / N ≤ Real.exp 52 * model k / d
  constructor
  · rw [le_div_iff₀ hN, sub_mul, one_mul]
    have hl := div_le_div_of_nonneg_right hsl hd.le
    rw [mul_div_assoc, mul_comm N] at hl
    linarith
  · rw [div_le_iff₀ hN]
    have hu := div_le_div_of_nonneg_right hsu hd.le
    rw [mul_div_assoc, mul_comm N] at hu
    exact hfU.trans hu

noncomputable def scale (k : ℕ) : ℝ := (16/9 : ℝ) ^ k / (2 * (k : ℝ))

theorem scale_tendsto : Tendsto scale atTop atTop := by
  let b := Real.log (16/9:ℝ)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hT : Tendsto (fun k : ℕ => b * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have h := ((Real.tendsto_exp_div_pow_atTop 1).comp hT).const_mul_atTop
    (show 0 < b / 2 from by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [Function.comp_apply, pow_one, scale]
  rw [mul_comm b, Real.exp_nat_mul, show Real.exp b = (16/9:ℝ) from Real.exp_log (by norm_num)]
  field_simp [hb.ne']

theorem average_asymptotic : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    c * scale k ≤ average k ∧ average k ≤ C * scale k := by
  obtain ⟨a,b,ha,hb,hab⟩ := model_bounds
  let c := Real.exp (-26) * a
  let C := Real.exp 52 * b
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hsc : ∀ᶠ k in atTop, 2 / c ≤ scale k := (tendsto_atTop.1 scale_tendsto) (2 / c)
  have H : ∀ᶠ k : ℕ in atTop, (c/2) * scale k ≤ average k ∧ average k ≤ C * scale k := by
    filter_upwards [eventually_ge_atTop (64 : ℕ), hab, hsc] with k hk hm hs
    have hd : 0 < 2 * (k : ℝ) := by
      have hh : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    obtain ⟨hl,hu⟩ := average_model hk
    have hl' : c * scale k - 1 ≤ average k := by
      apply le_trans _ hl
      apply sub_le_sub_right
      rw [scale, ← mul_div_assoc]
      dsimp only [c]
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.1 (Real.exp_pos _).le) hd.le
    have h2 : 2 ≤ c * scale k := by
      rw [mul_comm c]
      exact (div_le_iff₀ hc).mp hs
    constructor
    · linarith
    · refine hu.trans ?_
      rw [scale, ← mul_div_assoc]
      dsimp only [C]
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2 (Real.exp_pos _).le) hd.le
  exact ⟨c/2, C, by positivity, hC, eventually_atTop.mp H⟩

end OMA.X_mo_143882

theorem OMA.solution : type_of% @OMA.S_mo_143882.main := by
  refine ⟨OMA.X_mo_143882.half_upper, ?_⟩
  obtain ⟨c,C,hc,hC,K,hK⟩ := OMA.X_mo_143882.average_asymptotic
  refine ⟨c,C,hc,hC,K,fun k hk => ?_⟩
  simpa only [OMA.X_mo_143882.scale, pow_mul, show (4/3:ℝ)^2 = 16/9 by norm_num] using hK k hk
