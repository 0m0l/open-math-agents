import OMAReductions.R_arxiv_2502_10147_R1_H2_R1

-- Credit: @yxchen-leo
-- Source: https://arxiv.org/abs/2502.10147
-- Source: https://lefttosolve.com/p/arxiv-2502.10147.R1.H2.R1.H1

/-!
# Kempe equivalence at the regular boundary

This proves the regular-graph step of the reduction by @emirhanbakir. The
mathematical result follows from the stronger theorem of Bonamy, Bousquet,
Feghali and Johnson (arXiv:1510.06964, Theorem 1.1). We use their idea of
joining classes with prescribed monochromatic pairs of neighbours.
The clique bound in this step permits the following shorter route.

* Maximize a connected set separated from a nonempty remainder by at most
  two vertices. There is a vertex in the remainder missing a boundary
  vertex. Deleting two of its neighbours leaves the graph connected.
* Identify two nonadjacent neighbours of this vertex. The graph obtained
  is (k-1)-degenerate. Use the parent reduction's deletion lemmas and lift
  swaps along a homomorphism, one component at a time.
* Prove the needed degree-list colouring fact by moving a missing colour
  around cycles in a minimal obstruction. At a non-cut vertex with at
  least three neighbours they span a clique, contradicting the clique
  bound. Thus a proper partial colouring with at most two colours extends
  whenever at least three colours remain unused.
* The clique bound also prevents two vertices from meeting every nonedge
  of the chosen neighbourhood. This connects the pair classes using
  triples and disjoint pairs.

The proof uses the original single-component relation throughout. No
claim is made here about the open strict sub-degree case.
-/

open OMA.S_arxiv_2502_10147
open OMA.R_arxiv_2502_10147_R1_H2_R1
open Finset SimpleGraph

namespace RegularKempe

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}

/-- Reachability in an induced subgraph, expressed by propagation of predicates. -/
def Via (G : SimpleGraph V) (s : Finset V) (x y : V) : Prop :=
  ∀ P : V → Prop, P x → (∀ a ∈ s, ∀ b ∈ s, G.Adj a b → P a → P b) → P y

lemma Via.refl (G : SimpleGraph V) (s : Finset V) (x : V) : Via G s x x :=
  fun _ hx _ => hx

lemma Via.trans (a : Via G s x y) (b : Via G s y z) : Via G s x z :=
  fun P hp hs => b P (a P hp hs) hs

lemma Via.symm (a : Via G s x y) : Via G s y x := by
  intro P hp step
  by_contra nh
  exact (a (fun z => ¬ P z) nh (fun u hu v hv h hn pv => hn (step v hv u hu h.symm pv))) hp

lemma Via.edge (a : G.Adj x y) (hx : x ∈ s) (hy : y ∈ s) : Via G s x y :=
  fun _ hp step => step x hx y hy a hp

lemma Via.mono (a : Via G s x y) (h : s ⊆ t) : Via G t x y :=
  fun P hp step => a P hp (fun u hu v hv => step u (h hu) v (h hv))

def Linked (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Via G s x y

open scoped Classical in
noncomputable def region (G : SimpleGraph V) (s : Finset V) (x : V) : Finset V :=
  s.filter (Via G s x)

lemma mem_region : y ∈ region G s x ↔ y ∈ s ∧ Via G s x y := by
  classical
  exact mem_filter

lemma region_self (h : x ∈ s) : x ∈ region G s x := mem_region.mpr ⟨h, Via.refl _ _ _⟩

lemma region_sub : region G s x ⊆ s := fun _ h => (mem_region.mp h).1

lemma region_closed (hy : y ∈ region G s x) (hz : z ∈ s) (h : G.Adj y z) :
    z ∈ region G s x :=
  mem_region.mpr ⟨hz, (mem_region.mp hy).2.trans (.edge h (region_sub hy) hz)⟩

lemma region_linked (G : SimpleGraph V) (hx : x ∈ s) : Linked G (region G s x) := by
  have lift : ∀ y ∈ region G s x, Via G (region G s x) x y := by
    intro y hy P hp step
    exact ((mem_region.mp hy).2 (fun w => w ∈ region G s x ∧ P w)
      ⟨region_self hx, hp⟩ (by
        rintro a _ b hb h ⟨ha, pa⟩
        exact ⟨region_closed ha hb h, step a ha b (region_closed ha hb h) h pa⟩)).2
  exact fun a ha b hb => (lift a ha).symm.trans (lift b hb)

lemma boundary (h : Linked G s) (ht : t ⊆ s) (hne : t.Nonempty) (hm : ¬ s ⊆ t) :
    ∃ x ∈ t, ∃ y ∈ s, y ∉ t ∧ G.Adj x y := by
  obtain ⟨a, ha⟩ := hne
  by_contra no
  apply hm
  intro b hb
  exact h a (ht ha) b hb (fun z => z ∈ t) ha
    (fun u _ v hv e hu => Classical.byContradiction fun hn => no ⟨u, hu, v, hv, hn, e⟩)

variable [DecidableEq V]

lemma Linked.add (h : Linked G s) (hx : x ∈ s) (e : G.Adj x y) :
    Linked G (insert y s) := by
  have to_x (z : V) (hz : z ∈ insert y s) : Via G (insert y s) z x := by
    rcases mem_insert.mp hz with rfl | hz
    · exact .edge e.symm (mem_insert_self ..) (mem_insert_of_mem hx)
    · exact (h z hz x hx).mono (subset_insert ..)
  exact fun a ha b hb => (to_x a ha).trans (to_x b hb).symm

lemma exists_noncutter (h : Linked G s) (hs : s.Nonempty) :
    ∃ v ∈ s, Linked G (s.erase v) := by
  classical
  by_cases h1 : s.card ≤ 1
  · obtain ⟨v, hv⟩ := hs
    refine ⟨v, hv, ?_⟩
    have : s.erase v = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hv]; omega)
    rw [this]
    exact fun _ hv => False.elim (notMem_empty _ hv)
  let T := s.powerset.filter (fun u => u.Nonempty ∧ Linked G u ∧ ¬ s ⊆ u)
  have ne : T.Nonempty := by
    obtain ⟨a, ha⟩ := hs
    refine ⟨{a}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),
      singleton_nonempty a, ?_, ?_⟩⟩
    · intro x hx y hy
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
      exact .refl _ _ _
    · intro hle
      exact h1 (by simpa only [card_singleton] using card_le_card hle)
  obtain ⟨u, hu, mx⟩ := exists_max_image T card ne
  obtain ⟨sub, un, uc, us⟩ := mem_filter.mp hu
  replace sub := mem_powerset.mp sub
  obtain ⟨x, hx, y, hy, ny, e⟩ := boundary h sub un us
  have big : s ⊆ insert y u := by
    by_contra bad
    have hi := mx (insert y u) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),
      insert_nonempty .., uc.add hx e, bad⟩)
    rw [card_insert_of_notMem ny] at hi
    omega
  have eq : s.erase y = u := by
    ext z
    rw [mem_erase]
    exact ⟨fun hz => (mem_insert.mp (big hz.2)).resolve_left hz.1,
      fun hz => ⟨fun he => ny (he ▸ hz), sub hz⟩⟩
  exact ⟨y, hy, eq.symm ▸ uc⟩

omit [DecidableEq V] in
lemma linked_all [Fintype V] (h : G.Connected) : Linked G univ := by
  intro x hx y hy
  clear hx hy
  obtain ⟨w⟩ := h.preconnected x y
  clear h
  induction w with
  | nil => exact .refl _ _ _
  | cons e _ ih => exact (Via.edge e (mem_univ _) (mem_univ _)).trans ih

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  reg : ∀ v : V, G.degree v = k
  four : 4 ≤ k
  gap : G.cliqueNum + 2 ≤ k

omit [DecidableEq V] in
lemma Frame.small (h : Frame G k) (hs : G.IsClique ↑s) : s.card + 2 ≤ k :=
  (Nat.add_le_add_right (IsClique.card_le_cliqueNum (tc := hs)) 2).trans h.gap

omit [DecidableEq V] in
lemma Frame.no_clique (h : Frame G k) (hs : G.IsClique ↑s) (hb : k ≤ s.card + 1) : False := by
  have := h.small hs
  omega

omit [DecidableEq V] in
lemma Frame.degree (h : Frame G k) (u : V) : (G.neighborFinset u).card = k :=
  (G.card_neighborFinset_eq_degree u).trans (h.reg u)

/-- A connected part isolated by removing at most two vertices. -/
def Pocket (G : SimpleGraph V) (t : Finset V) : Prop :=
  t.Nonempty ∧ Linked G t ∧ ∃ d : Finset V, d.card ≤ 2 ∧ Disjoint t d ∧
    (∃ v, v ∉ t ∧ v ∉ d) ∧ ∀ a ∈ t, ∀ b, G.Adj a b → b ∈ t ∨ b ∈ d

omit [DecidableRel G.Adj] in
lemma pocket_of_disconnection (d : Finset V) (hd : d.card ≤ 2)
    (h : ¬ Linked G (univ \ d)) (hx : x ∉ d) :
    Pocket G (region G (univ \ d) x) := by
  have hr : x ∈ univ \ d := mem_sdiff.mpr ⟨mem_univ _, hx⟩
  refine ⟨⟨x, region_self hr⟩, region_linked _ hr, d, hd, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hv => (mem_sdiff.mp (region_sub hv)).2
  · by_contra no
    apply h
    have to_x : ∀ a ∈ univ \ d, Via G (univ \ d) x a := by
      intro a ha
      by_contra neg
      exact no ⟨a, fun hr' => neg (mem_region.mp hr').2, (mem_sdiff.mp ha).2⟩
    exact fun a ha b hb => (to_x a ha).symm.trans (to_x b hb)
  · intro a ha b e
    by_cases hb : b ∈ d
    · exact .inr hb
    · exact .inl (region_closed ha (mem_sdiff.mpr ⟨mem_univ _, hb⟩) e)

lemma Frame.outside (f : Frame G k) {d : Finset V} (hd : d.card ≤ 2)
    (hp : ∃ v, v ∉ t ∧ v ∉ d)
    (st : ∀ a ∈ t, ∀ b, G.Adj a b → b ∈ t ∨ b ∈ d)
    (hx : x ∈ t) (e : G.Adj x y) :
    ∃ u, u ∉ t ∧ u ∉ d ∧ ¬ G.Adj u y := by
  let a := univ \ (t ∪ d)
  have mem : ∀ u, u ∈ a ↔ u ∉ t ∧ u ∉ d := by simp [a]
  by_contra no
  have common (u) (hu : u ∈ a) : G.Adj u y := by
    obtain ⟨ut, ud⟩ := (mem u).mp hu
    exact Classical.byContradiction fun ng => no ⟨u, ut, ud, ng⟩
  have bound : a.card + 1 ≤ k := by
    have le : insert x a ⊆ G.neighborFinset y := by
      intro u hu
      rw [mem_neighborFinset]
      rcases mem_insert.mp hu with rfl | hu
      · exact e.symm
      · exact (common u hu).symm
    have xx : x ∉ a := fun h => ((mem x).mp h).1 hx
    simpa only [card_insert_of_notMem xx, f.degree] using card_le_card le
  have eq (u) (hu : u ∈ a) : G.neighborFinset u = a.erase u ∪ d := by
    have le : G.neighborFinset u ⊆ a.erase u ∪ d := by
      intro v hv
      replace hv := (G.mem_neighborFinset u v).mp hv
      by_cases vd : v ∈ d
      · exact mem_union.mpr (.inr vd)
      have vt : v ∉ t := by
        intro h
        obtain ⟨ut, ud⟩ := (mem u).mp hu
        exact (st v h u hv.symm).elim ut ud
      exact mem_union.mpr (.inl (mem_erase.mpr ⟨hv.ne.symm, (mem v).mpr ⟨vt, vd⟩⟩))
    refine eq_of_subset_of_card_le le ((card_union_le ..).trans ?_)
    rw [f.degree, card_erase_of_mem hu]
    have := card_pos.mpr (show a.Nonempty from ⟨u, hu⟩)
    omega
  have strong : G.IsClique ↑a := by
    intro u hu v hv he
    change u ∈ a at hu
    apply (G.mem_neighborFinset u v).mp
    rw [eq u hu]
    exact mem_union.mpr (.inl (mem_erase.mpr ⟨he.symm, hv⟩))
  obtain ⟨u, h1, h2⟩ := hp
  have hu := (mem u).mpr ⟨h1, h2⟩
  have debt := card_union_le (a.erase u) d
  rw [← eq u hu, f.degree, card_erase_of_mem hu] at debt
  have := card_pos.mpr (show a.Nonempty from ⟨u, hu⟩)
  exact f.no_clique strong (by omega)

/-- At this vertex every two neighbours can be deleted together without disconnecting
the rest. Maximize a separated connected part, keeping one boundary point in reserve. -/
theorem Frame.anchor (f : Frame G k) (hc : G.Connected) :
    ∃ u, ∀ a b, G.Adj u a → G.Adj u b → Linked G (univ \ {a, b}) := by
  classical
  by_cases havep : ∃ t, Pocket G t
  · let ms := (univ : Finset (Finset V)).filter (Pocket G)
    obtain ⟨t, ht, mx⟩ := exists_max_image ms card (by
      obtain ⟨t, ht⟩ := havep
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
    obtain ⟨hn, hl, d, hd, _, hp, st⟩ := (mem_filter.mp ht).2
    have hm : ¬ (univ : Finset V) ⊆ t := by
      obtain ⟨v, hv, _⟩ := hp
      exact fun h => hv (h (mem_univ v))
    obtain ⟨x, hx, y, _, hy, e⟩ := boundary (linked_all hc) (subset_univ t) hn hm
    obtain ⟨u, ut, ud, uy⟩ := f.outside hd hp st hx e
    have stay (v) (hv : G.Adj u v) : v ∉ t :=
      fun h => (st v h u hv.symm).elim ut ud
    refine ⟨u, ?_⟩
    intro a b ha hb
    by_contra bad
    have keep : insert y t ⊆ (univ \ {a, b}) := by
      intro v hv
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hv'
      have uv : G.Adj u v := by
        rcases mem_insert.mp hv' with rfl | h
        · exact ha
        · rwa [mem_singleton.mp h]
      exact (mem_insert.mp hv).elim (fun h => uy (h ▸ uv)) (stay v uv)
    have hx' := keep (mem_insert_of_mem hx)
    have hcard : ({a, b} : Finset V).card ≤ 2 := by
      simpa only [card_singleton] using card_insert_le a ({b} : Finset V)
    have big := pocket_of_disconnection _ hcard bad (mem_sdiff.mp hx').2
    have le : insert y t ⊆ region G (univ \ {a, b}) x :=
      fun v hv => mem_region.mpr ⟨keep hv,
        (hl.add hx e x (mem_insert_of_mem hx) v hv).mono keep⟩
    have bd := (card_le_card le).trans (mx _ (mem_filter.mpr ⟨mem_univ _, big⟩))
    rw [card_insert_of_notMem hy] at bd
    omega
  · obtain ⟨u⟩ := hc.nonempty
    refine ⟨u, ?_⟩
    intro a b ha hb
    by_contra fail
    have card : ({a,b} : Finset V).card ≤ 2 := by
      simpa only [card_singleton] using card_insert_le a ({b} : Finset V)
    have keep : u ∉ ({a,b} : Finset V) := by simp [ha.ne, hb.ne]
    exact havep ⟨_, pocket_of_disconnection _ card fail keep⟩

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}
variable {L : V → Finset (Fin k)} {c : V → Fin k} {v a b u : V}

/-- A colouring defined on the indicated set, with values elsewhere ignored. -/
structure Fits (G : SimpleGraph V) (L : V → Finset (Fin k)) (s : Finset V) (c : V → Fin k) : Prop where
  listed : ∀ x ∈ s, c x ∈ L x
  proper : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y

def Has (G : SimpleGraph V) (L : V → Finset (Fin k)) (s : Finset V) : Prop :=
  ∃ c, Fits G L s c

lemma Fits.mono (H : Fits G L s c) (h : t ⊆ s) : Fits G L t c :=
  ⟨fun x hx => H.listed x (h hx), fun x hx y hy => H.proper x (h hx) y (h hy)⟩

variable [DecidableEq V]

structure Critical (G : SimpleGraph V) (L : V → Finset (Fin k)) (s : Finset V) : Prop where
  nonempty : s.Nonempty
  stuck : ¬ Has G L s
  hole : ∀ v ∈ s, Has G L (s.erase v)

lemma critical_subset (hk : 0 < k) (no : ¬ Has G L s) :
    ∃ t ⊆ s, Critical G L t := by
  classical
  let ts := s.powerset.filter (fun t => ¬ Has G L t)
  obtain ⟨t, ht, mn⟩ := exists_min_image ts card (show ts.Nonempty from
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl s), no⟩⟩)
  obtain ⟨sub, bad⟩ := mem_filter.mp ht
  replace sub := mem_powerset.mp sub
  refine ⟨t, sub, ?_, bad, ?_⟩
  · by_contra hn
    exact bad ⟨fun _ => ⟨0,hk⟩, fun x hx => False.elim (hn ⟨x,hx⟩),
      fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  · intro v hv
    by_contra neg
    have small := mn (t.erase v) (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset ..) sub), neg⟩)
    exact (Nat.not_le_of_lt (card_erase_lt_of_mem hv)) small

lemma Critical.linked (h : Critical G L s) : Linked G s := by
  classical
  intro u hu v hv
  by_contra cut
  let r := region G s u
  have uin : u ∈ r := region_self hu
  have vout : v ∉ r := fun hx => cut (mem_region.mp hx).2
  obtain ⟨a, ha⟩ := h.hole v hv
  obtain ⟨b, hb⟩ := h.hole u hu
  have ra (w) (hw : w ∈ s) (hi : w ∈ r) : w ∈ s.erase v :=
    mem_erase.mpr ⟨fun e => vout (e ▸ hi), hw⟩
  have rb (w) (hw : w ∈ s) (hi : w ∉ r) : w ∈ s.erase u :=
    mem_erase.mpr ⟨fun e => hi (e.symm ▸ uin), hw⟩
  apply h.stuck
  refine ⟨fun w => if w ∈ r then a w else b w, ?_, ?_⟩
  · intro x hx
    split
    · exact ha.listed x (ra x hx (by assumption))
    · exact hb.listed x (rb x hx (by assumption))
  · intro x hx y hy e
    by_cases rx : x ∈ r
    · have ry : y ∈ r := region_closed rx hy e
      simpa only [if_pos rx, if_pos ry] using ha.proper x (ra x hx rx) y (ra y hy ry) e
    · have ry : y ∉ r := fun h => rx (region_closed h hx e.symm)
      simpa only [if_neg rx, if_neg ry] using hb.proper x (rb x hx rx) y (rb y hy ry) e

lemma Fits.fill (p : Fits G L (s.erase v) c) {i : Fin k} (hi : i ∈ L v)
    (free : ∀ w ∈ s, G.Adj v w → i ≠ c w) :
    Fits G L s (Function.update c v i) := by
  have other (w) (hw : w ∈ s) (nw : w ≠ v) := p.listed w (mem_erase.mpr ⟨nw, hw⟩)
  constructor
  · intro w hw
    by_cases e : w = v
    · subst w; simpa only [Function.update_self] using hi
    · simpa only [Function.update_of_ne e] using other w hw e
  · intro x hx y hy e
    by_cases h : x = v
    · subst x
      rw [Function.update_self, Function.update_of_ne e.ne.symm]
      exact free y hy e
    rw [Function.update_of_ne h]
    by_cases j : y = v
    · subst y
      rw [Function.update_self]
      exact (free x hx e.symm).symm
    rw [Function.update_of_ne j]
    exact p.proper _ (mem_erase.mpr ⟨h,hx⟩) _ (mem_erase.mpr ⟨j,hy⟩) e

variable [DecidableRel G.Adj]

def near (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : Finset V :=
  s.filter (G.Adj v)

omit [DecidableEq V] in
lemma mem_near : x ∈ near G s v ↔ x ∈ s ∧ G.Adj v x := mem_filter

def Enough (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset (Fin k)) (s : Finset V) : Prop :=
  ∀ v ∈ s, (near G s v).card ≤ (L v).card

omit [DecidableEq V] in
lemma Enough.mono (h : Enough G L s) (sub : t ⊆ s) : Enough G L t := by
  intro v hv
  exact (card_le_card (filter_subset_filter _ sub)).trans (h _ (sub hv))

/-- With one hole left, each available colour occurs exactly once around it. -/
lemma Critical.tight (h : Critical G L s) (en : Enough G L s)
    (hv : v ∈ s) (p : Fits G L (s.erase v) c) :
    (near G s v).image c = L v ∧ (near G s v).card = (L v).card ∧
    Set.InjOn c ↑(near G s v) := by
  have sub : L v ⊆ (near G s v).image c := by
    intro i hi
    by_contra hn
    apply h.stuck
    exact ⟨_, p.fill hi (fun w hw e he =>
      hn (mem_image.mpr ⟨w, mem_near.mpr ⟨hw,e⟩, he.symm⟩))⟩
  have e := eq_of_subset_of_card_le sub (card_image_le.trans (en v hv))
  have d := card_image_le (s := near G s v) (f := c)
  rw [← e] at d
  have q := le_antisymm (en v hv) d
  exact ⟨e.symm, q, card_image_iff.mp ((congrArg card e.symm).trans q.symm)⟩

/-- Move the hole one edge, leaving every other entry unchanged. -/
lemma Critical.shift (h : Critical G L s) (en : Enough G L s)
    (hv : v ∈ s) (p : Fits G L (s.erase v) c) (hx : x ∈ s) (e : G.Adj v x) :
    Fits G L (s.erase x) (Function.update c v (c x)) := by
  obtain ⟨eq, _, inj⟩ := h.tight en hv p
  have mem := mem_near.mpr ⟨hx,e⟩
  have rest : Fits G L ((s.erase x).erase v) c :=
    p.mono (fun z hz => by
      obtain ⟨h1,h2⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨h1,(mem_erase.mp h2).2⟩)
  refine rest.fill (eq ▸ mem_image_of_mem c mem) ?_
  intro w hw ew ce
  exact (mem_erase.mp hw).1 (inj (mem_near.mpr ⟨(mem_erase.mp hw).2,ew⟩) mem ce.symm)

/-- The hole can be moved over any reachable region while fixing the complement. -/
lemma Critical.move (h : Critical G L s) (en : Enough G L s)
    (sub : t ⊆ s) (path : Via G t x y) (p : Fits G L (s.erase x) c) :
    ∃ d, Fits G L (s.erase y) d ∧ ∀ z, z ∉ t → d z = c z := by
  refine path (fun w => ∃ d, Fits G L (s.erase w) d ∧ ∀ z, z ∉ t → d z = c z)
    ⟨c,p,fun _ _ => rfl⟩ ?_
  rintro a ha b hb e ⟨d, pd, out⟩
  refine ⟨_, h.shift en (sub ha) pd (sub hb) e, ?_⟩
  intro z hz
  rw [Function.update_of_ne (show z ≠ a from fun eq => hz (eq.symm ▸ ha))]
  exact out z hz

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}
variable {L : V → Finset (Fin k)} {c : V → Fin k} {v a b u : V}
variable [DecidableEq V] [DecidableRel G.Adj]

/-- Return a moving hole through y to v. The new colour at y is the old colour at v. -/
lemma Critical.back (h : Critical G L s) (en : Enough G L s)
    (hv : v ∈ s) (hy : y ∈ s) (ev : G.Adj v y) (p : Fits G L (s.erase u) c)
    (sub : t ⊆ s) (vn : v ∉ t) (path : Via G t u z) (hz : z ∈ t) (ey : G.Adj y z) :
    ∃ d, Fits G L (s.erase v) d ∧ d y = c v ∧ ∀ w, w ∉ t → w ≠ y → d w = c w := by
  obtain ⟨c', pc, outside⟩ := h.move en sub path p
  have p1 := h.shift en (sub hz) pc hy ey.symm
  have p2 := h.shift en hy p1 hv ev.symm
  have zv : v ≠ z := fun e => vn (e.symm ▸ hz)
  refine ⟨_, p2, ?_, ?_⟩
  · rw [Function.update_self, Function.update_of_ne zv, outside v vn]
  · intro w hw nw
    rw [Function.update_of_ne nw, Function.update_of_ne (show w ≠ z from
      fun e => hw (e.symm ▸ hz)), outside w hw]

/-- Rotating around a cycle through exactly two neighbours x,y of the initial hole
forces the first vertex past x to have the colour of y. -/
lemma Critical.forced (h : Critical G L s) (en : Enough G L s)
    (hv : v ∈ s) (p : Fits G L (s.erase v) c)
    (nx : x ∈ near G s v) (ny : y ∈ near G s v) (xy : x ≠ y)
    (sub : t ⊆ s) (vn : v ∉ t) (off : ∀ a ∈ t, ¬ G.Adj v a)
    (hu : u ∈ t) (ux : G.Adj x u) (hz : z ∈ t) (zy : G.Adj y z)
    (path : Via G t u z) : c u = c y := by
  obtain ⟨hx, vx⟩ := mem_near.mp nx
  obtain ⟨hy, vy⟩ := mem_near.mp ny
  have p1 := h.shift en hv p hx vx
  have p2 := h.shift en hx p1 (sub hu) ux
  obtain ⟨d, pd, _, keep⟩ := h.back en hv hy vy p2 sub vn path hz zy
  have uv : u ≠ v := fun e => vn (e ▸ hu)
  have dx : d x = c u := by
    rw [keep x (fun h => off x h vx) xy, Function.update_self, Function.update_of_ne uv]
  have eq := (h.tight en hv p).1.trans (h.tight en hv pd).1.symm
  obtain ⟨w, nw, ew⟩ := mem_image.mp (show d x ∈ (near G s v).image c by
    rw [eq]; exact mem_image_of_mem d nx)
  have wx : w ≠ x := by
    intro e
    subst w
    exact p.proper x (mem_erase.mpr ⟨vx.ne.symm,hx⟩) u (mem_erase.mpr ⟨uv,sub hu⟩) ux
      (ew.trans dx)
  by_cases wy : w = y
  · subst w; exact (ew.trans dx).symm
  have vw := (mem_near.mp nw).2
  have dw : d w = d x := by
    rw [keep w (fun h => off w h vw) wy, Function.update_of_ne wx,
      Function.update_of_ne vw.ne.symm]
    exact ew
  exact (wx ((h.tight en hv pd).2.2 nw nx dw)).elim

/-- If x and y in the neighbourhood of the hole have a common neighbour in
that neighbourhood, then they are adjacent or equal. -/
lemma Critical.triangle (h : Critical G L s) (en : Enough G L s) (hv : v ∈ s)
    (nx : x ∈ near G s v) (ny : y ∈ near G s v) (xy : x ≠ y)
    (nz : z ∈ near G s v) (xz : G.Adj x z) (zy : G.Adj z y) : G.Adj x y := by
  by_contra no
  obtain ⟨c,p⟩ := h.hole v hv
  obtain ⟨hx,vx⟩ := mem_near.mp nx
  obtain ⟨hy,vy⟩ := mem_near.mp ny
  obtain ⟨hz,vz⟩ := mem_near.mp nz
  have p1 := h.shift en hv p hx vx
  have eq := h.forced en hx p1 (mem_near.mpr ⟨hz,xz⟩) (mem_near.mpr ⟨hv,vx.symm⟩)
    vz.ne.symm (singleton_subset_iff.mpr hy)
    (by simpa only [mem_singleton] using xy)
    (fun _ he => (mem_singleton.mp he).symm ▸ no) (mem_singleton_self y) zy
    (mem_singleton_self y) vy (Via.refl _ _ _)
  rw [Function.update_of_ne vy.ne.symm, Function.update_self] at eq
  exact xy ((h.tight en hv p).2.2 nx ny eq.symm)

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}
variable {L : V → Finset (Fin k)} {c : V → Fin k} {v a b u : V}
variable [DecidableEq V] [DecidableRel G.Adj]

/-- A connected set outside the closed neighbourhood cannot see two distinct
neighbours of v if v is not a cut vertex and has at least three neighbours.
Moving the hole from a third neighbour would change one of two forced colours. -/
lemma Critical.bridge (h : Critical G L s) (en : Enough G L s)
    (hv : v ∈ s) (conn : Linked G (s.erase v)) (deg : 3 ≤ (near G s v).card)
    (nx : x ∈ near G s v) (ny : y ∈ near G s v) (xy : x ≠ y)
    (hu : u ∈ s.erase v) (nu : ¬ G.Adj v u) (ux : G.Adj x u)
    (hw : a ∈ s.erase v) (na : ¬ G.Adj v a) (ay : G.Adj y a)
    (path : Via G ((s.erase v).filter (fun w => ¬ G.Adj v w)) u a) : False := by
  let W := (s.erase v).filter (fun w => ¬ G.Adj v w)
  let t := region G W u
  have mu : u ∈ W := mem_filter.mpr ⟨hu, nu⟩
  have ut : u ∈ t := region_self mu
  have at' : a ∈ t := mem_region.mpr ⟨mem_filter.mpr ⟨hw,na⟩,path⟩
  have link : Linked G t := region_linked G mu
  have inn (w) (ht : w ∈ t) : w ∈ s.erase v ∧ ¬ G.Adj v w :=
    mem_filter.mp (region_sub ht : w ∈ W)
  have sub : t ⊆ s := fun w ht => (mem_erase.mp (inn _ ht).1).2
  have vn : v ∉ t := fun m => (mem_erase.mp (inn _ m).1).1 rfl
  have off (w) (ht : w ∈ t) := (inn w ht).2
  have room : ({x,y} : Finset V).card < (near G s v).card := by
    rw [card_pair xy]
    exact deg
  obtain ⟨z,nz,nxy⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨hz,vz⟩ := mem_near.mp nz
  obtain ⟨c,p⟩ := h.hole v hv
  have fix_y {d} (pd : Fits G L (s.erase v) d) : d u = d y :=
    h.forced en hv pd nx ny xy sub vn off ut ux at' ay (link _ ut _ at')
  have fix_x {d} (pd : Fits G L (s.erase v) d) : d a = d x :=
    h.forced en hv pd ny nx xy.symm sub vn off at' ay ut ux (link _ at' _ ut)
  let B := s.erase v \ {x,y}
  let D := region G B z
  have mD : z ∈ D :=
    region_self (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vz.ne.symm,hz⟩, nxy⟩)
  have ds : D ⊆ s.erase v := fun _ m => (mem_sdiff.mp (region_sub m : _ ∈ B)).1
  have vo : v ∉ D := fun hv' => (mem_erase.mp (ds hv')).1 rfl
  have miss (w) (wt : w ∈ t) : w ∉ D := by
    intro dw
    apply (mem_region.mp dw).2 (fun b => b ∉ t) (fun e => off _ e vz) _ wt
    intro b hb j _ bj bn jt
    obtain ⟨bs,bnxy⟩ := mem_sdiff.mp hb
    by_cases vb : G.Adj v b
    · have nb : b ∈ near G s v := mem_near.mpr ⟨(mem_erase.mp bs).2,vb⟩
      have bx : b ≠ x := fun he => bnxy (mem_insert.mpr (.inl he))
      have eb := h.forced en hv p nx nb bx.symm sub vn off ut ux jt bj (link _ ut _ jt)
      have by' : b = y := (h.tight en hv p).2.2 nb ny (eb.symm.trans (fix_y p))
      exact bnxy (mem_insert.mpr (.inr (mem_singleton.mpr by')))
    · exact bn (region_closed jt (mem_filter.mpr ⟨bs,vb⟩ : b ∈ W) bj.symm)
  obtain ⟨j,dj,r,rs,nr,jr⟩ := boundary conn ds ⟨z,mD⟩
    (fun all => miss _ ut (all hu))
  have rh : r ∈ ({x,y} : Finset V) := by
    by_contra ne
    exact nr (region_closed dj (mem_sdiff.mpr ⟨rs,ne⟩ : r ∈ B) jr)
  have rn : r ∈ near G s v := by
    rcases mem_insert.mp rh with e | e
    · exact e.symm ▸ nx
    · exact (mem_singleton.mp e).symm ▸ ny
  obtain ⟨hr,vr⟩ := mem_near.mp rn
  have subD : D ⊆ s := fun w m => (mem_erase.mp (ds m)).2
  have p1 := h.shift en hv p hz vz
  obtain ⟨d,pd,dr,stable⟩ := h.back en hv hr vr p1 subD vo
    (region_linked G (region_sub mD : z ∈ B) z mD j dj) dj jr.symm
  rw [Function.update_self] at dr
  have keep (w) (m : w ∈ t) : d w = c w := by
    rw [stable w (miss w m) (fun he => off w m (he.symm ▸ vr)),
        Function.update_of_ne (mem_erase.mp (inn _ m).1).1]
  have fixed : d r = c r := by
    rcases mem_insert.mp rh with e | e
    · rw [e, ← fix_x pd, ← fix_x p, keep a at']
    · rw [mem_singleton.mp e, ← fix_y pd, ← fix_y p, keep u ut]
  have zeq := (h.tight en hv p).2.2 nz rn (dr.symm.trans fixed)
  exact nxy (zeq.symm ▸ rh)

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}
variable {L : V → Finset (Fin k)} {c : V → Fin k} {v a b u : V}
variable [DecidableEq V] [DecidableRel G.Adj]

lemma Critical.around (h : Critical G L s) (en : Enough G L s)
    (hv : v ∈ s) (conn : Linked G (s.erase v)) (deg : 3 ≤ (near G s v).card) :
    G.IsClique ↑(near G s v) := by
  intro x nx y ny ne
  change x ∈ near G s v at nx
  change y ∈ near G s v at ny
  have rest (a) (ha : a ∈ near G s v) : a ∈ s.erase v :=
    mem_erase.mpr ⟨(mem_near.mp ha).2.ne.symm, (mem_near.mp ha).1⟩
  let W := (s.erase v).filter (fun w => ¬ G.Adj v w)
  let good := fun z => x = z ∨ G.Adj x z
  let P := fun w => (w ∈ near G s v ∧ good w) ∨
    ∃ z ∈ near G s v, good z ∧ ∃ u ∈ W, G.Adj z u ∧ w ∈ W ∧ Via G W u w
  have step : ∀ a ∈ s.erase v, ∀ b ∈ s.erase v, G.Adj a b → P a → P b := by
    rintro a ha b hb ab (⟨na,ga⟩ | ⟨z,nz,gz,u,uw,zu,aw,path⟩)
    · by_cases vb : G.Adj v b
      · have nb : b ∈ near G s v := mem_near.mpr ⟨(mem_erase.mp hb).2, vb⟩
        refine .inl ⟨nb, ?_⟩
        by_cases xb : x = b
        · exact .inl xb
        right
        rcases ga with e|e
        · exact e.symm ▸ ab
        · exact h.triangle en hv nx nb xb na e ab
      · have bw : b ∈ W := mem_filter.mpr ⟨hb,vb⟩
        exact .inr ⟨a,na,ga,b,bw,ab,bw,Via.refl _ _ _⟩
    · by_cases vb : G.Adj v b
      · have nb : b ∈ near G s v := mem_near.mpr ⟨(mem_erase.mp hb).2,vb⟩
        have eq : z = b := by
          by_contra zb
          exact h.bridge en hv conn deg nz nb zb (mem_filter.mp uw).1
            (mem_filter.mp uw).2 zu ha (mem_filter.mp aw).2 ab.symm path
        exact .inl ⟨nb, eq ▸ gz⟩
      · have bw : b ∈ W := mem_filter.mpr ⟨hb,vb⟩
        exact .inr ⟨z,nz,gz,u,uw,zu,bw,path.trans (.edge ab aw bw)⟩
  rcases conn x (rest x nx) y (rest y ny) P (.inl ⟨nx,.inl rfl⟩) step with
    ⟨_,gy⟩|⟨_,_,_,_,_,_,yw,_⟩
  · exact gy.resolve_left ne
  · exact ((mem_filter.mp yw).2 (mem_near.mp ny).2).elim

variable [Fintype V]

/-- A degree-list criterion tailored to a graph with clique number at most k-2. -/
lemma Frame.list_color (f : Frame G k) (en : Enough G L s)
    (large : ∀ v ∈ s, 3 ≤ (L v).card ∧ k ≤ (L v).card + 2) : Has G L s := by
  by_contra no
  obtain ⟨t,sub,h⟩ := critical_subset (lt_of_lt_of_le (by decide : 0 < 4) f.four) no
  obtain ⟨v,hv,conn⟩ := exists_noncutter h.linked h.nonempty
  obtain ⟨c,p⟩ := h.hole v hv
  have ok := en.mono sub
  have eq := (h.tight ok hv p).2.1
  obtain ⟨l,r⟩ := large v (sub hv)
  have cl := h.around ok hv conn (eq.symm ▸ l)
  have nv : v ∉ near G t v := fun m => (mem_near.mp m).2.ne rfl
  have clique : G.IsClique ↑(insert v (near G t v)) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with e|hy
    · exact (ne e.symm).elim
    · exact (mem_near.mp hy).2
    · rw [e]; exact (mem_near.mp hx).2.symm
    · exact cl hx hy ne
  apply f.no_clique clique
  rw [card_insert_of_notMem nv, eq]
  omega

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}
variable {L : V → Finset (Fin k)} {c : V → Fin k} {v a b u : V}
variable [DecidableEq V] [DecidableRel G.Adj]

variable [Fintype V]

/-- Any proper partial colouring using at most two colours, and leaving at least
three colours unused, extends to the full graph. -/
lemma Frame.pin (f : Frame G k)
    (pc : ∀ a ∈ t, ∀ b ∈ t, G.Adj a b → c a ≠ c b)
    (two : (t.image c).card ≤ 2) (left : (t.image c).card + 3 ≤ k) :
    ∃ d : G.Coloring (Fin k), ∀ x ∈ t, d x = c x := by
  let s := univ \ t
  let L : V → Finset (Fin k) := fun v => univ \ ((near G t v).image c)
  have size (v) : (L v).card = k - ((near G t v).image c).card := by
    rw [show L v = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]
  have en : Enough G L s := by
    intro v _
    have dis : Disjoint (near G s v) (near G t v) :=
      disjoint_left.mpr fun _ m m' =>
        (mem_sdiff.mp (mem_near.mp m).1).2 (mem_near.mp m').1
    have sub : near G s v ∪ near G t v ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      exact (mem_union.mp hw).elim (fun a => (mem_near.mp a).2) (fun a => (mem_near.mp a).2)
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis, f.degree] at bound
    rw [size]
    have := card_image_le (s := near G t v) (f := c)
    omega
  have many : ∀ v ∈ s, 3 ≤ (L v).card ∧ k ≤ (L v).card + 2 := by
    intro v _
    have sub : near G t v ⊆ t := filter_subset _ _
    have inc : (near G t v).image c ⊆ t.image c := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem c (sub hx)
    have le := card_le_card inc
    rw [size]
    omega
  obtain ⟨d, hd⟩ := f.list_color en many
  have comp (x) (hx : x ∉ t) := (show x ∈ s from mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  have diff (a) (ha : a ∉ t) (b) (hb : b ∈ t) (e : G.Adj a b) : d a ≠ c b := by
    intro eq
    exact (mem_sdiff.mp (hd.listed a (comp a ha))).2
      (mem_image.mpr ⟨b,mem_near.mpr ⟨hb,e⟩,eq.symm⟩)
  let w := fun a => if a ∈ t then c a else d a
  have good : ∀ ⦃x y⦄, G.Adj x y → w x ≠ w y := by
    intro a b e
    unfold w
    by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;> simp only [ha, hb, if_true, if_false]
    · exact pc _ ha _ hb e
    · exact (diff _ hb _ ha e.symm).symm
    · exact diff _ ha _ hb e
    · exact hd.proper _ (comp _ ha) _ (comp _ hb) e
  refine ⟨⟨w,fun e => good e⟩, ?_⟩
  intro x hx
  exact if_pos hx

lemma Frame.one (f : Frame G k) (indep : ∀ a ∈ t, ∀ b ∈ t, ¬ G.Adj a b) :
    ∃ d : G.Coloring (Fin k), ∀ a ∈ t, ∀ b ∈ t, d a = d b := by
  let i : Fin k := ⟨0,lt_of_lt_of_le (by decide : 0 < 4) f.four⟩
  let c : V → Fin k := fun _ => i
  have h : (t.image c).card ≤ 1 := by
    have sub : t.image c ⊆ {i} := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact mem_singleton_self _
    simpa only [card_singleton] using card_le_card sub
  have := f.four
  obtain ⟨d,p⟩ := f.pin (t := t) (c := c) (fun a ha b hb e => (indep a ha b hb e).elim)
    (by omega) (by omega)
  exact ⟨d,fun a ha b hb => (p a ha).trans (p b hb).symm⟩

lemma Frame.two (f : Frame G k) (hk : 5 ≤ k) (st : Disjoint s t)
    (is : ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b) (it : ∀ a ∈ t, ∀ b ∈ t, ¬ G.Adj a b) :
    ∃ d : G.Coloring (Fin k), (∀ a ∈ s, ∀ b ∈ s, d a = d b) ∧
      (∀ a ∈ t, ∀ b ∈ t, d a = d b) := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have ij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let c := fun a => if a ∈ s then i else j
  have first (x) (hx : x ∈ s) : c x = i := if_pos hx
  have last (x) (hx : x ∈ t) : c x = j :=
    if_neg (fun hs => disjoint_left.mp st hs hx)
  have pc : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, G.Adj a b → c a ≠ c b := by
    intro a ha b hb e
    rcases mem_union.mp ha with sa|ta <;> rcases mem_union.mp hb with sb|tb
    · exact (is _ sa _ sb e).elim
    · rw [first _ sa, last _ tb]; exact ij
    · rw [last _ ta, first _ sb]; exact ij.symm
    · exact (it _ ta _ tb e).elim
  have sub : (s ∪ t).image c ⊆ {i,j} := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp ha with q|q
    · rw [first a q]; exact mem_insert_self ..
    · rw [last a q]; exact mem_insert_of_mem (mem_singleton_self j)
  have le := card_le_card sub
  rw [card_pair ij] at le
  obtain ⟨d,p⟩ := f.pin pc le (by omega)
  refine ⟨d,?_,?_⟩
  · intro a ha b hb
    rw [p _ (mem_union_left _ ha), p _ (mem_union_left _ hb), first _ ha, first _ hb]
  · intro a ha b hb
    rw [p _ (mem_union_right _ ha), p _ (mem_union_right _ hb), last _ ha, last _ hb]

end

section

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {s t : Finset V} {x y z : V}

/-- The hereditary low-degree condition. Specifying arbitrary subsets of neighbours
lets us transport the condition without choosing decidability instances. -/
def Thin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ x ∈ s,
    ∀ t : Finset V, t ⊆ s → (∀ y ∈ t, G.Adj x y) → t.card < k

lemma Thin.pull {W : Type} (h : Thin G k) {f : W → V} (inj : Function.Injective f) :
    Thin (G.comap f) k := by
  classical
  intro s hs
  obtain ⟨z,hz,p⟩ := h (s.image f) (hs.image _)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine ⟨x,hx,?_⟩
  intro t ht adj
  rw [← card_image_of_injective t inj]
  refine p _ ?_ ?_
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (ht hy)
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact adj y hy

lemma Thin.recolor {n : ℕ} {H : SimpleGraph (Fin n)} (ht : Thin H k) :
    IsRecolorable H k := by
  classical
  induction n with
  | zero =>
    intro a b
    have e : a = b := by ext x; exact x.elim0
    rw [e]
  | succ n ih =>
    obtain ⟨v,_,sm⟩ := ht univ univ_nonempty
    have low : H.degree v < k := by
      rw [← H.card_neighborFinset_eq_degree v]
      exact sm _ (subset_univ _) (fun y hy => (H.mem_neighborFinset _ _).mp hy)
    let e := Equiv.swap v (Fin.last n)
    apply isRecolorable_of_equiv H e
    apply isRecolorable_of_erase_last_deg_lt
    · refine lt_of_le_of_lt (comap_deg_le H e.toEmbedding (Fin.last n)) ?_
      change H.degree (e (Fin.last n)) < k
      rw [show e (Fin.last n) = v from Equiv.swap_apply_right v (Fin.last n)]
      exact low
    · exact ih ((ht.pull e.injective).pull (Fin.castSucc_injective n))

variable [DecidableEq V]

/-- Merge y into x, retaining an isolated vertex at the old label y. -/
def mergeAt (x y w : V) : V := if w = y then x else w

lemma merge_proper {u : V} (ne : ¬ G.Adj x y) (e : G.Adj z u) : mergeAt x y z ≠ mergeAt x y u := by
  unfold mergeAt
  split <;> split
  · exact fun _ => e.ne (by subst_vars; rfl)
  · rintro rfl; subst_vars; exact ne e.symm
  · rintro rfl; subst_vars; exact ne e
  · exact e.ne

variable [Fintype V] [DecidableRel G.Adj]

/-- A subset with large minimum degree in the merged graph would contain the
entire connected remainder. A common neighbour then loses one degree. -/
lemma Frame.merged_thin {u : V} (f : Frame G k) (xy : x ≠ y)
    (ux : G.Adj u x) (uy : G.Adj u y)
    (conn : Linked G (univ \ {x,y})) : Thin (G.map (mergeAt x y)) k := by
  intro s sn
  let m := mergeAt x y
  let r := (univ \ {x,y} : Finset V)
  have ur : u ∈ r := by simp [r, ux.ne, uy.ne]
  have two : ({x,y} : Finset V).card < k := by rw [card_pair xy]; have := f.four; omega
  by_cases ss : s ⊆ {x,y}
  · obtain ⟨v,hv⟩ := sn
    exact ⟨v,hv,fun t sub _ => lt_of_le_of_lt (card_le_card (Subset.trans sub ss)) two⟩
  obtain ⟨w,ws,wr⟩ : ∃ w ∈ s, w ∈ r := by
    by_contra no
    exact ss (fun w hw => Classical.byContradiction fun hn =>
      no ⟨w,hw,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩)
  by_contra none
  have full (v : V) (rv : v ∈ r) (sv : v ∈ s) :
      (G.neighborFinset v).image m ⊆ s ∧ Set.InjOn m ↑(G.neighborFinset v) := by
    have vx : v ≠ x := fun eq => (mem_sdiff.mp rv).2 (mem_insert.mpr (.inl eq))
    have big : ∃ t : Finset V, t ⊆ s ∧
        (∀ z ∈ t, (G.map m).Adj v z) ∧ k ≤ t.card := by
      by_contra no
      exact none ⟨v,sv,fun t sub hadj => Nat.lt_of_not_ge fun hk => no ⟨t,sub,hadj,hk⟩⟩
    obtain ⟨t,sub,adj,le⟩ := big
    have inc : t ⊆ (G.neighborFinset v).image m := by
      intro a ha
      obtain ⟨_,b,z,bz,mb,mz⟩ := (map_adj' m G v a).mp (adj a ha)
      have eq : b = v := by
        change (if b = y then x else b) = v at mb
        split at mb
        · exact (vx mb.symm).elim
        · exact mb
      subst b
      exact mem_image.mpr ⟨z,(G.mem_neighborFinset _ _).mpr bz,mz⟩
    have back : (G.neighborFinset v).card ≤ t.card := (f.degree v).le.trans le
    have eq := eq_of_subset_of_card_le inc (card_image_le.trans back)
    refine ⟨eq ▸ sub, card_image_iff.mp ?_⟩
    exact le_antisymm card_image_le (back.trans (card_le_card inc))
  have su : u ∈ s := by
    refine conn w wr u ur (fun z => z ∈ s) ws ?_
    intro a ar b br ab sa
    have by' : b ≠ y := fun eq => (mem_sdiff.mp br).2
      (mem_insert.mpr (.inr (mem_singleton.mpr eq)))
    have hm := (full a ar sa).1 (mem_image_of_mem m ((G.mem_neighborFinset a b).mpr ab))
    simpa only [m, mergeAt, if_neg by'] using hm
  apply xy
  exact (full u ur su).2 ((G.mem_neighborFinset _ _).mpr ux)
    ((G.mem_neighborFinset _ _).mpr uy) (by simp [m, mergeAt, xy])

end

section

variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c d : G.Coloring (Fin k)} {a b : Fin k} {x y u : Fin n}

abbrev Moves {n k : ℕ} {G : SimpleGraph (Fin n)} (c d : G.Coloring (Fin k)) :=
  Relation.ReflTransGen (IsKempeChange G) c d

def Switch (a b : Fin k) (c d : G.Coloring (Fin k)) : Prop :=
  ∀ v, c v ≠ d v → (c v = a ∧ d v = b) ∨ (c v = b ∧ d v = a)

lemma Switch.next (p : Switch a b c d) (e : G.Adj x y)
    (diff : c x ≠ d x) (cy : c y = a ∨ c y = b) : c y ≠ d y := by
  intro same
  obtain ⟨ax,bx⟩ | ⟨bx,ax⟩ := p x diff
  · rcases cy with h | h
    · exact c.valid e (ax.trans h.symm)
    · exact d.valid e (bx.trans (h.symm.trans same))
  · rcases cy with h | h
    · exact d.valid e (ax.trans (h.symm.trans same))
    · exact c.valid e (bx.trans h.symm)

lemma Switch.component (p : Switch a b c d)
    {v w : {z | c z = a ∨ c z = b}} (dv : c v.val ≠ d v.val)
    (reach : (G.induce {z | c z = a ∨ c z = b}).Reachable v w) :
    c w.val ≠ d w.val := by
  obtain ⟨q⟩ := reach
  induction q with
  | nil => exact dv
  | @cons x y z e tail ih => exact ih (p.next e dv y.property)

/-- Two proper colourings differing by a swap on an arbitrary union of
bicoloured components can be connected by the single-component moves. -/
lemma Switch.moves (p : Switch a b c d) (ab : a ≠ b) : Moves c d := by
  classical
  let diff := fun q : G.Coloring (Fin k) => univ.filter (fun z => q z ≠ d z)
  suffices ∀ j, ∀ q, Switch a b q d → (diff q).card ≤ j → Moves q d from
    this _ c p le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro q sw le
    by_cases empty : ∀ x, q x = d x
    · have eq : q = d := by ext x; exact congrArg Fin.val (empty x)
      rw [eq]
    have witness : ∃ v, q v ≠ d v := not_forall.mp empty
    obtain ⟨v,hv⟩ := witness
    let S := {z | q z = a ∨ q z = b}
    have vS : v ∈ S := (sw v hv).elim (fun h => .inl h.1) (fun h => .inr h.1)
    let r : S := ⟨v,vS⟩
    let on := fun w => ∃ hw : w ∈ S, (G.induce S).Reachable r ⟨w,hw⟩
    obtain ⟨q',step,spec⟩ := exists_kempeStep G q a b ab r
    have right (w) (hw : on w) : q' w = d w := by
      rw [(spec w).1 hw]
      obtain ⟨ws,path⟩ := hw
      obtain ⟨h₁,h₂⟩|⟨h₁,h₂⟩ := sw w (sw.component hv path)
      · rw [h₁, h₂, Equiv.swap_apply_left]
      · rw [h₁, h₂, Equiv.swap_apply_right]
    have rem (w) (nw : q' w ≠ d w) : q' w = q w ∧ q w ≠ d w := by
      have e := (spec w).2 (fun hw => nw (right w hw))
      exact ⟨e, fun g => nw (e.trans g)⟩
    have next : Switch a b q' d := by
      intro w hw
      rw [(rem w hw).1]
      exact sw w (rem w hw).2
    have smaller : (diff q').card < (diff q).card := by
      apply card_lt_card
      refine ssubset_def.mpr ⟨?_,?_⟩
      · intro w hw
        exact mem_filter.mpr ⟨mem_univ _,(rem w (mem_filter.mp hw).2).2⟩
      · intro sub
        have h := sub (show v ∈ diff q from mem_filter.mpr ⟨mem_univ _,hv⟩)
        exact (mem_filter.mp h).2 (right v ⟨vS,SimpleGraph.Reachable.refl r⟩)
    exact (Relation.ReflTransGen.single step).trans
      (ih (diff q').card (lt_of_lt_of_le smaller le) q' next le_rfl)

lemma pull_one (morph : G →g H) {p q : H.Coloring (Fin k)} (step : IsKempeChange H p q) :
    Moves (p.comp morph) (q.comp morph) := by
  obtain ⟨a,b,ab,r,h⟩ := step
  apply Switch.moves (a := a) (b := b) _ ab
  intro v hv
  change p (morph v) ≠ q (morph v) at hv
  change (p (morph v) = a ∧ q (morph v) = b) ∨ (p (morph v) = b ∧ q (morph v) = a)
  have good := h (morph v)
  have on : ∃ hv : morph v ∈ {w | p w = a ∨ p w = b},
      (H.induce {w | p w = a ∨ p w = b}).Reachable r ⟨morph v,hv⟩ :=
    Classical.byContradiction fun hn => hv (good.2 hn).symm
  rw [good.1 on]
  obtain ⟨mem,_⟩ := on
  rcases mem with e|e
  · exact .inl ⟨e, by rw [e, Equiv.swap_apply_left]⟩
  · exact .inr ⟨e, by rw [e, Equiv.swap_apply_right]⟩

lemma Moves.pull (morph : G →g H) {p q : H.Coloring (Fin k)} (h : Moves p q) :
    Moves (p.comp morph) (q.comp morph) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (pull_one morph step)

end

section

variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c d : G.Coloring (Fin k)} {a b : Fin k} {x y u : Fin n}

/-- Any two colourings agreeing on the identification x=y are connected. -/
lemma Frame.fixed [DecidableRel G.Adj] (f : Frame G k) (xy : x ≠ y)
    (ux : G.Adj u x) (uy : G.Adj u y)
    (conn : Linked G (univ \ {x,y})) (hc : c x = c y) (hd : d x = d y) : Moves c d := by
  have ne : ¬ G.Adj x y := fun e => c.valid e hc
  let m := mergeAt x y
  let g : G →g G.map m := SimpleGraph.Hom.map m G (fun e => merge_proper ne e)
  have desc (p : G.Coloring (Fin k)) (hp : p x = p y) :
      ∃ q : (G.map m).Coloring (Fin k), q.comp g = p := by
    have good (w) : p (m w) = p w := by
      change p (if w = y then x else w) = p w
      split
      · subst w; exact hp
      · rfl
    have valid : ∀ ⦃a b⦄, (G.map m).Adj a b → p a ≠ p b := by
      intro a b e
      obtain ⟨_,r,s,rs,rfl,rfl⟩ := (map_adj' m G a b).mp e
      rw [good,good]
      exact p.valid rs
    refine ⟨⟨p,fun e => valid e⟩,?_⟩
    ext w
    exact congrArg Fin.val (good w)
  obtain ⟨c',cc⟩ := desc c hc
  obtain ⟨d',dd⟩ := desc d hd
  have move : Moves c' d' := (f.merged_thin xy ux uy conn).recolor c' d'
  rw [← cc, ← dd]
  exact move.pull g

def Fork (G : SimpleGraph (Fin n)) (u x y : Fin n) : Prop :=
  G.Adj u x ∧ G.Adj u y ∧ x ≠ y ∧ ¬ G.Adj x y

lemma Fork.rev (p : Fork G u x y) : Fork G u y x :=
  ⟨p.2.1,p.1,p.2.2.1.symm,fun e => p.2.2.2 e.symm⟩

def Hub (G : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∀ x y, G.Adj u x → G.Adj u y → Linked G (univ \ {x,y})

def Join (G : SimpleGraph (Fin n)) (k : ℕ) (x y z w : Fin n) : Prop :=
  ∀ c d : G.Coloring (Fin k), c x = c y → d z = d w → Moves c d

variable {z w l v : Fin n} [DecidableRel G.Adj]

lemma Frame.fork_of_color (f : Frame G k) (u : Fin n) (c : G.Coloring (Fin k)) :
    ∃ x y, Fork G u x y ∧ c x = c y := by
  let t := (univ : Finset (Fin k)).erase (c u)
  have le : t.card < (G.neighborFinset u).card := by
    dsimp [t]
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, f.reg]
    have := f.four
    omega
  have maps : Set.MapsTo c ↑(G.neighborFinset u) ↑t :=
    fun _ hx => mem_erase.mpr
      ⟨(c.valid ((G.mem_neighborFinset _ _).mp hx)).symm,mem_univ _⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to le maps
  exact ⟨x,y,⟨(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy,
    ne,fun e => c.valid e eq⟩,eq⟩

lemma Frame.same (f : Frame G k) (hub : Hub G u) (p : Fork G u x y) : Join G k x y x y :=
  fun _ _ => f.fixed p.2.2.1 p.1 p.2.1 (hub _ _ p.1 p.2.1)

omit [DecidableRel G.Adj] in
lemma Fork.indep (p : Fork G u x y) : ∀ i ∈ ({x,y} : Finset (Fin n)),
    ∀ j ∈ ({x,y} : Finset (Fin n)), ¬ G.Adj i j := by
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact G.loopless.irrefl _
  · exact p.2.2.2
  · exact p.rev.2.2.2
  · exact G.loopless.irrefl _

lemma Frame.chain (f : Frame G k) (p : Fork G u x y)
    (a : Join G k w l x y) (b : Join G k x y z v) : Join G k w l z v := by
  obtain ⟨e,he⟩ := f.one p.indep
  have eq : e x = e y := he _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self y))
  exact fun c d hc hd => (a c e hc eq).trans (b e d eq hd)

lemma Frame.triple (f : Frame G k) (hub : Hub G u)
    (p : Fork G u x y) (q : Fork G u x z) (no : ¬ G.Adj y z) : Join G k x y x z := by
  let t : Finset (Fin n) := {x,y,z}
  have indep : ∀ i ∈ t, ∀ j ∈ t, ¬ G.Adj i j := by
    have hxy := p.2.2.2
    have hxz := q.2.2.2
    have hyx := p.rev.2.2.2
    have hzx := q.rev.2.2.2
    have hzy : ¬ G.Adj z y := fun e => no e.symm
    intro i hi j hj
    simp only [t,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | assumption | exact G.loopless.irrefl _
  obtain ⟨e,he⟩ := f.one indep
  have eq : ∀ i ∈ t, e x = e i := he _ (mem_insert_self ..)
  intro c d hc hd
  exact (f.same hub p c e hc (eq _ (by simp [t]))).trans
    (f.same hub q e d (eq _ (by simp [t])) hd)

lemma Frame.apart (f : Frame G k) (hub : Hub G u)
    (p : Fork G u x y) (q : Fork G u z w) (hk : 5 ≤ k)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) :
    Join G k x y z w := by
  have dis : Disjoint ({x,y} : Finset (Fin n)) {z,w} := by
    simp [xz.symm,xw.symm,yz.symm,yw.symm]
  obtain ⟨e,pe,qe⟩ := f.two hk dis p.indep q.indep
  intro c d hc hd
  exact (f.same hub p c e hc (pe _ (by simp) _ (by simp))).trans
    (f.same hub q e d (qe _ (by simp) _ (by simp)) hd)

end

section

variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c d : G.Coloring (Fin k)} {a b : Fin k} {x y u : Fin n}
variable {z w v l : Fin n} [DecidableRel G.Adj]

lemma Frame.local_small (f : Frame G k) {s : Finset (Fin n)}
    (p : ∀ v ∈ s, G.Adj u v) (cl : G.IsClique ↑s) : s.card + 3 ≤ k := by
  have out : u ∉ s := fun h => (p _ h).ne rfl
  have big : G.IsClique ↑(insert u s) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with e|hy
    · exact (ne e.symm).elim
    · exact p _ hy
    · rw [e]; exact (p _ hx).symm
    · exact cl hx hy ne
  have := f.small big
  rw [card_insert_of_notMem out] at this
  omega

lemma Frame.five (f : Frame G k) (ux : G.Adj u x) (uy : G.Adj u y) (xy : G.Adj x y) :
    5 ≤ k := by
  have both : ∀ z ∈ ({x,y} : Finset (Fin n)), G.Adj u z := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ux
    · exact uy
  have cl : G.IsClique ↑({x,y} : Finset (Fin n)) := by
    intro i hi j hj ne
    change i ∈ ({x,y} : Finset (Fin n)) at hi
    change j ∈ ({x,y} : Finset (Fin n)) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (ne rfl).elim
    · exact xy
    · exact xy.symm
    · exact (ne rfl).elim
  have := f.local_small both cl
  rw [card_pair xy.ne] at this
  exact this

/-- No two vertices can cover all nonedges inside the chosen neighbourhood. -/
lemma Frame.avoid (f : Frame G k) (u x y : Fin n) :
    ∃ a b, Fork G u a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
  let B := G.neighborFinset u
  let t := B \ {x,y}
  have adj : ∀ a ∈ t, G.Adj u a :=
    fun a ha => (G.mem_neighborFinset u a).mp (mem_sdiff.mp ha).1
  by_contra no
  have cl : G.IsClique ↑t := by
    intro a ha b hb ne
    by_contra non
    have out (i) (hi : i ∈ t) : i ≠ x ∧ i ≠ y := by
      simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp hi).2
    exact no ⟨a,b,⟨adj _ ha,adj _ hb,ne,non⟩,(out _ ha).1,(out _ ha).2,
      (out _ hb).1,(out _ hb).2⟩
  have small := f.local_small adj cl
  have sub : B ⊆ t ∪ {x,y} := by
    intro a ha
    by_cases e : a ∈ ({x,y} : Finset (Fin n))
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,e⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have pair : ({x,y} : Finset (Fin n)).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le x ({y} : Finset (Fin n))
  have eq : B.card = k := f.degree u
  omega

omit [DecidableRel G.Adj] in
lemma Join.first (j : Join G k x y z w) : Join G k y x z w :=
  fun c d h => j c d h.symm

omit [DecidableRel G.Adj] in
lemma Join.last (j : Join G k x y z w) : Join G k x y w z :=
  fun c d h g => j c d h g.symm

/-- Two forks meeting in x can always be linked. If the other endpoints are
adjacent, use disjoint forks. Any obstruction to a three-link chain would force
a cover of the nonedges by x and one other vertex. -/
lemma Frame.meet (f : Frame G k) (hub : Hub G u)
    (p : Fork G u x y) (q : Fork G u x z) : Join G k x y x z := by
  by_cases yz : G.Adj y z
  case neg => exact f.triple hub p q yz
  have hk := f.five p.2.1 q.2.1 yz
  by_contra no
  obtain ⟨w,e,wx,wy⟩ : ∃ w, Fork G u z w ∧ w ≠ x ∧ w ≠ y := by
    obtain ⟨a,b,h,ax,ay,bx,by'⟩ := f.avoid u x y
    by_cases az : a = z
    · subst a; exact ⟨b,h,bx,by'⟩
    by_cases bz : b = z
    · subst b; exact ⟨a,h.rev,ax,ay⟩
    exact (no (f.chain h (f.apart hub p h hk ax.symm bx.symm (Ne.symm ay) (Ne.symm by'))
      (f.apart hub h q hk ax az bx bz))).elim
  have pe := f.apart hub p e hk q.2.2.1 wx.symm yz.ne wy.symm
  obtain ⟨v,r,vx,vz⟩ : ∃ v, Fork G u y v ∧ v ≠ x ∧ v ≠ z := by
    obtain ⟨a,b,h,ax,az,bx,bz⟩ := f.avoid u x z
    by_cases ay : a = y
    · subst a; exact ⟨b,h,bx,bz⟩
    by_cases by' : b = y
    · subst b; exact ⟨a,h.rev,ax,az⟩
    exact (no (f.chain h (f.apart hub p h hk ax.symm bx.symm (Ne.symm ay) (Ne.symm by'))
      (f.apart hub h q hk ax az bx bz))).elim
  have rq := f.apart hub r q hk p.2.2.1.symm yz.ne vx vz
  have eq : w = v := by
    by_contra wv
    exact no (f.chain e pe (f.chain r (f.apart hub e r hk yz.ne.symm vz.symm wy wv) rq))
  subst v
  obtain ⟨a,b,h,ax,aw,bx,bw⟩ := f.avoid u x w
  have yhit : a = y ∨ b = y := by
    by_contra neg
    have ⟨ay,by'⟩ := not_or.mp neg
    exact no (f.chain h (f.apart hub p h hk ax.symm bx.symm (Ne.symm ay) (Ne.symm by'))
      (f.chain r (f.apart hub h r hk ay aw by' bw) rq))
  have zhit : a = z ∨ b = z := by
    by_contra neg
    have ⟨az,bz⟩ := not_or.mp neg
    exact no (f.chain e pe (f.chain h (f.apart hub e h hk (Ne.symm az) (Ne.symm bz) aw.symm bw.symm)
      (f.apart hub h q hk ax az bx bz)))
  have e1 := h.2.2.2
  have e2 := h.rev.2.2.2
  rcases yhit with h1|h1 <;> rcases zhit with h2|h2
  · exact yz.ne (h1.symm.trans h2)
  · rw [h1,h2] at e1; exact e1 yz
  · rw [h1,h2] at e2; exact e2 yz
  · exact yz.ne (h1.symm.trans h2)

lemma Frame.all_forks (f : Frame G k) (hub : Hub G u)
    (p : Fork G u x y) (q : Fork G u z w) : Join G k x y z w := by
  by_cases xz : x = z
  · subst z; exact f.meet hub p q
  by_cases xw : x = w
  · subst w; exact (f.meet hub p q.rev).last
  by_cases yz : y = z
  · subst z; exact (f.meet hub p.rev q).first
  by_cases yw : y = w
  · subst w; exact (f.meet hub p.rev q.rev).first.last
  by_cases cross : G.Adj x z
  · exact f.apart hub p q (f.five p.1 q.1 cross) xz xw yz yw
  have r : Fork G u x z := ⟨p.1,q.1,xz,cross⟩
  exact f.chain r (f.meet hub p r) (f.meet hub r.rev q).first

theorem Frame.recolor (f : Frame G k) (h : G.Connected) : IsRecolorable G k := by
  obtain ⟨u,hub⟩ := f.anchor h
  intro c d
  obtain ⟨x,y,p,eq⟩ := f.fork_of_color u c
  obtain ⟨z,w,q,ef⟩ := f.fork_of_color u d
  exact f.all_forks hub p q c d eq ef

end

end RegularKempe

theorem OMA.solution : OMA.R_arxiv_2502_10147_R1_H2_R1.H1 := by
  classical
  intro n G conn reg deg gap
  have f : RegularKempe.Frame G G.maxDegree := ⟨reg,deg,gap⟩
  exact f.recolor conn
