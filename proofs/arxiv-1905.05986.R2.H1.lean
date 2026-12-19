import OMAReductions.R_arxiv_1905_05986_R2

namespace H1Proof

open SimpleGraph

section GraphBasics

noncomputable def degV {V : Type*} (T : SimpleGraph V) (v : V) : ℕ :=
  (T.neighborSet v).ncard

def IsCaterpillarV {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃ (u w : V) (p : T.Walk u w), p.IsPath ∧ ∀ v, 2 ≤ degV T v → v ∈ p.support

lemma degV_eq_degree {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (v : V) :
    degV T v = T.degree v := by
  have h : ((T.neighborFinset v : Finset V) : Set V).ncard = (T.neighborFinset v).card :=
    Set.ncard_coe_finset _
  rw [T.coe_neighborFinset v] at h
  exact h

lemma ncard_edgeSet_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  have h : ((G.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)).ncard = G.edgeFinset.card :=
    Set.ncard_coe_finset _
  rw [G.coe_edgeFinset] at h
  exact h

lemma degV_map {V W : Type*} (T : SimpleGraph V) (e : V ≃ W) (v : V) :
    degV (T.map e.toEmbedding) (e v) = degV T v := by
  dsimp only [degV]
  change ((T.map e.toEmbedding).neighborSet (e.toEmbedding v)).ncard = (T.neighborSet v).ncard
  rw [SimpleGraph.neighborSet_map]
  exact Set.ncard_image_of_injective _ e.injective

lemma degV_map_apply {V W : Type*} (T : SimpleGraph V) (e : V ≃ W) (w : W) :
    degV (T.map e.toEmbedding) w = degV T (e.symm w) := by
  simpa using degV_map T e (e.symm w)

lemma isTree_map_equiv {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} (htree : T.IsTree) (e : V ≃ W) :
    (T.map e.toEmbedding).IsTree := by
  classical
  let G := T.map e.toEmbedding
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨q⟩ := htree.connected (e.symm a) (e.symm b)
    let hom : T →g G := ⟨e, fun hadj => (SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, hadj, rfl, rfl⟩⟩
    have q' : G.Walk (e (e.symm a)) (e (e.symm b)) := q.map hom
    simpa using q'.reachable
  have hcard : Nat.card G.edgeSet + 1 = Nat.card W := by
    rw [Nat.card_coe_set_eq]
    have h1 : G.edgeSet.ncard = T.edgeSet.ncard := by
      simp only [G, SimpleGraph.edgeSet_map]
      exact Set.ncard_image_of_injective _ e.toEmbedding.sym2Map.injective
    have h2 : Nat.card W = Nat.card V := Nat.card_congr e.symm
    have ht := htree.card_edgeFinset
    rw [← ncard_edgeSet_eq_card] at ht
    rw [h1, h2, Nat.card_eq_fintype_card]
    exact ht
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

lemma isCaterpillarV_map {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} (hcat : IsCaterpillarV T) (e : V ≃ W) :
    IsCaterpillarV (T.map e.toEmbedding) := by
  obtain ⟨htree, u, w, p, hp, hcov⟩ := hcat
  let G := T.map e.toEmbedding
  let hom : T →g G := ⟨e, fun hadj => (SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, hadj, rfl, rfl⟩⟩
  refine ⟨isTree_map_equiv htree e, e u, e w, p.map hom, hp.map e.injective, fun z hz => ?_⟩
  rw [degV_map_apply] at hz
  have hz' := hcov (e.symm z) hz
  rw [Walk.support_map]
  exact List.mem_map.mpr ⟨e.symm z, hz', by simp [hom]⟩

lemma disjoint_edgeSet_map {V W : Type*} {G₁ G₂ : SimpleGraph V} (e : V ≃ W)
    (hd : Disjoint G₁.edgeSet G₂.edgeSet) :
    Disjoint (G₁.map e.toEmbedding).edgeSet (G₂.map e.toEmbedding).edgeSet := by
  simp only [SimpleGraph.edgeSet_map]
  exact Set.disjoint_image_of_injective e.toEmbedding.sym2Map.injective hd

lemma map_iso_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.map e.toEquiv.toEmbedding = H := by
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact e.map_rel_iff.mpr hab
  · intro hxy
    refine ⟨e.symm x, e.symm y, e.symm.map_rel_iff.mpr hxy, by simp, by simp⟩

lemma isCaterpillarV_of_iso {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hcat : IsCaterpillarV G) :
    IsCaterpillarV H := by
  rw [← map_iso_eq e]
  exact isCaterpillarV_map hcat e.toEquiv

lemma degV_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    degV H (e v) = degV G v := by
  have h : degV (G.map e.toEquiv.toEmbedding) (e v) = degV G v := degV_map G e.toEquiv v
  rwa [map_iso_eq e] at h

end GraphBasics

section StandardGraphs

def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

lemma pathGraph_adj_succ (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    (pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl

def pathGraphWalk (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n), (pathGraph n).Walk ⟨0, hn⟩ ⟨k, hk⟩
  | 0, _ => .nil
  | k + 1, hk =>
      (pathGraphWalk n hn k (by omega)).concat (pathGraph_adj_succ n k hk)

lemma pathGraphWalk_succ (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    pathGraphWalk n hn (k + 1) hk =
      (pathGraphWalk n hn k (by omega)).concat (pathGraph_adj_succ n k hk) := rfl

lemma pathGraphWalk_support_le (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n) (z : Fin n),
      z ∈ (pathGraphWalk n hn k hk).support → z.val ≤ k := by
  intro k
  induction k with
  | zero =>
    intro hk z hz
    simp only [pathGraphWalk, Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact Nat.zero_le _
  | succ k ih =>
    intro hk z hz
    rw [pathGraphWalk_succ, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · exact Nat.le_succ_of_le (ih (by omega) z hz')
    · exact Nat.le_refl _

lemma pathGraphWalk_isPath (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n), (pathGraphWalk n hn k hk).IsPath := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [pathGraphWalk]
  | succ k ih =>
    intro hk
    have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ (pathGraphWalk n hn k (by omega)).support := by
      intro hmem
      have hle := pathGraphWalk_support_le n hn k (by omega) ⟨k + 1, hk⟩ hmem
      dsimp at hle
      omega
    exact (ih (by omega)).concat hnot (Or.inl rfl)

lemma pathGraphWalk_mem_support (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n) (z : Fin n),
      z.val ≤ k → z ∈ (pathGraphWalk n hn k hk).support := by
  intro k
  induction k with
  | zero =>
    intro hk z hz
    have h0 : z = ⟨0, hn⟩ := Fin.ext (Nat.le_zero.mp hz)
    subst h0
    simp [pathGraphWalk]
  | succ k ih =>
    intro hk z hz
    rw [pathGraphWalk_succ, Walk.support_concat, List.mem_append, List.mem_singleton]
    by_cases hzk : z.val ≤ k
    · exact Or.inl (ih (by omega) z hzk)
    · exact Or.inr (Fin.ext (by dsimp; omega))

lemma pathGraph_connected (n : ℕ) (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have ha : (pathGraph n).Reachable ⟨0, hn⟩ a := ⟨pathGraphWalk n hn a.val a.isLt⟩
  have hb : (pathGraph n).Reachable ⟨0, hn⟩ b := ⟨pathGraphWalk n hn b.val b.isLt⟩
  exact ha.symm.trans hb

lemma pathGraph_isTree (n : ℕ) (hn : 1 ≤ n) : (pathGraph n).IsTree := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨pathGraph_connected n hn, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_eq_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  let f : Fin (n - 1) → Sym2 (Fin n) := fun t => s(⟨t.val, by omega⟩, ⟨t.val + 1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext h1
    · omega
  have himg : Finset.univ.image f = (pathGraph n).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset, mem_edgeSet]
    dsimp only [pathGraph]
    have ha_lt : a.val < n := a.isLt
    have hb_lt : b.val < n := b.isLt
    constructor
    · rintro ⟨t, ht⟩
      rw [Sym2.eq_iff] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · refine ⟨⟨a.val, by omega⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext (by dsimp; omega)⟩)
      · refine ⟨⟨b.val, by omega⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, Fin.ext (by dsimp; omega)⟩)
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  omega

lemma pathGraph_isCaterpillar (n : ℕ) (hn : 1 ≤ n) : IsCaterpillarV (pathGraph n) := by
  refine ⟨pathGraph_isTree n hn, ⟨0, hn⟩, ⟨n - 1, by omega⟩,
    pathGraphWalk n hn (n - 1) (by omega), pathGraphWalk_isPath n hn (n - 1) (by omega),
    fun v _ => pathGraphWalk_mem_support n hn (n - 1) (by omega) v (by omega)⟩

lemma pathGraph_deg_zero (n : ℕ) (hn : 2 ≤ n) :
    degV (pathGraph n) ⟨0, by omega⟩ = 1 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext z
    rw [mem_neighborFinset]
    simp only [pathGraph, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h, Finset.card_singleton]

lemma pathGraph_deg_last (n : ℕ) (hn : 2 ≤ n) :
    degV (pathGraph n) ⟨n - 1, by omega⟩ = 1 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext z
    rw [mem_neighborFinset]
    simp only [pathGraph, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h, Finset.card_singleton]

lemma pathGraph_deg_mid (n : ℕ) (i : Fin n) (h0 : 0 < i.val) (hl : i.val + 1 < n) :
    degV (pathGraph n) i = 2 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext z
    rw [mem_neighborFinset]
    simp only [pathGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  rw [h, Finset.card_pair hne]

lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (q : G.Walk u w) {a b : V},
      s(a, b) ∈ q.edges → ∃ k < q.length, s(a, b) = s(q.getVert k, q.getVert (k + 1)) := by
  intro u w q a b hmem
  induction q with
  | nil => simp at hmem
  | @cons x y z hadj tail ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with h | htail
    · refine ⟨0, by simp, ?_⟩
      simpa using h
    · obtain ⟨k, hk, heq⟩ := ih htail
      refine ⟨k + 1, by simp [hk], by simp [heq]⟩

lemma walk_getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (q : G.Walk u w), q.IsPath →
      ∀ {i j : ℕ}, i ≤ q.length → j ≤ q.length → q.getVert i = q.getVert j → i = j := by
  intro u w q hq
  induction q with
  | nil =>
    intro i j hi hj _
    simp only [Walk.length_nil] at hi hj
    omega
  | @cons x y z hadj tail ih =>
    intro i j hi hj heq
    have hx_not : x ∉ tail.support := ((Walk.cons_isPath_iff hadj tail).mp hq).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        change x = tail.getVert j' at heq
        exfalso
        exact hx_not (heq ▸ tail.getVert_mem_support j')
    | succ i' =>
      cases j with
      | zero =>
        change tail.getVert i' = x at heq
        exfalso
        exact hx_not (heq.symm ▸ tail.getVert_mem_support i')
      | succ j' =>
        simp only [Walk.length_cons] at hi hj
        change tail.getVert i' = tail.getVert j' at heq
        congr 1
        exact ih hq.of_cons (by omega) (by omega) heq

noncomputable def hamiltonianIso {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (hcard : Fintype.card V = N) (_hN : 1 ≤ N)
    {G : SimpleGraph V} {u w : V} (q : G.Walk u w) (hq : q.IsPath)
    (hlen : q.length + 1 = N) (hedges : ∀ a b, G.Adj a b → s(a, b) ∈ q.edges) :
    pathGraph N ≃g G :=
  let f : Fin N → V := fun i => q.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (walk_getVert_inj_of_isPath q hq (by omega) (by omega) hij)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard]⟩
  let eqv := Equiv.ofBijective f hf_bij
  { toEquiv := eqv
    map_rel_iff' := by
      intro i j
      change G.Adj (f i) (f j) ↔ (pathGraph N).Adj i j
      constructor
      · intro hadj
        obtain ⟨k, hk, heq⟩ := mem_edges_iff_exists_getVert q (hedges _ _ hadj)
        have h1 : i = ⟨k, by omega⟩ ∧ j = ⟨k + 1, by omega⟩ ∨
            i = ⟨k + 1, by omega⟩ ∧ j = ⟨k, by omega⟩ := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left
            exact ⟨hfinj ha, hfinj hb⟩
          · right
            exact ⟨hfinj ha, hfinj hb⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hij | hij)
        · have h1 : i.val < q.length := by omega
          change G.Adj (q.getVert i.val) (q.getVert j.val)
          rw [← hij]
          exact q.adj_getVert_succ h1
        · have h1 : j.val < q.length := by omega
          change G.Adj (q.getVert i.val) (q.getVert j.val)
          rw [← hij]
          exact (q.adj_getVert_succ h1).symm }

lemma hamiltonianIso_zero {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (hcard : Fintype.card V = N) (hN : 1 ≤ N)
    {G : SimpleGraph V} {u w : V} (q : G.Walk u w) (hq : q.IsPath)
    (hlen : q.length + 1 = N) (hedges : ∀ a b, G.Adj a b → s(a, b) ∈ q.edges) :
    hamiltonianIso hcard hN q hq hlen hedges ⟨0, hN⟩ = u := by
  simp [hamiltonianIso]

lemma hamiltonianIso_last {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (hcard : Fintype.card V = N) (hN : 1 ≤ N)
    {G : SimpleGraph V} {u w : V} (q : G.Walk u w) (hq : q.IsPath)
    (hlen : q.length + 1 = N) (hedges : ∀ a b, G.Adj a b → s(a, b) ∈ q.edges) :
    hamiltonianIso hcard hN q hq hlen hedges ⟨N - 1, by omega⟩ = w := by
  change q.getVert (N - 1) = w
  have heq : N - 1 = q.length := by omega
  rw [heq, Walk.getVert_length]

def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

lemma starGraph_isTree (n : ℕ) (hn : 1 ≤ n) : (starGraph n).IsTree := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · refine SimpleGraph.Connected.mk fun a b => ?_
    have h0 : ∀ x : Fin n, (starGraph n).Reachable ⟨0, hn⟩ x := fun x => by
      by_cases hx : x.val = 0
      · have : x = ⟨0, hn⟩ := Fin.ext hx
        rw [this]
      · exact SimpleGraph.Adj.reachable (show (starGraph n).Adj ⟨0, hn⟩ x from Or.inl ⟨rfl, hx⟩)
    exact (h0 a).symm.trans (h0 b)
  · rw [Nat.card_coe_set_eq, ncard_edgeSet_eq_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    let f : Fin (n - 1) → Sym2 (Fin n) := fun t => s(⟨0, hn⟩, ⟨t.val + 1, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro a b hab
      simp only [f, Sym2.eq_iff, Fin.ext_iff] at hab
      rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.ext (by omega)
      · omega
    have himg : Finset.univ.image f = (starGraph n).edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset, mem_edgeSet]
      dsimp only [starGraph]
      have ha_lt : a.val < n := a.isLt
      have hb_lt : b.val < n := b.isLt
      constructor
      · rintro ⟨t, ht⟩
        rw [Sym2.eq_iff] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, by simp⟩; exact Or.inr ⟨rfl, by simp⟩]
      · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
        · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
        · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega

lemma starGraph_deg_zero (n : ℕ) (hn : 1 ≤ n) :
    degV (starGraph n) ⟨0, hn⟩ = n - 1 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (starGraph n).neighborFinset ⟨0, hn⟩ = Finset.univ.erase ⟨0, hn⟩ := by
    ext z
    rw [mem_neighborFinset]
    simp only [starGraph, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
    constructor <;> intro h <;> simp_all
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma starGraph_deg_pos (n : ℕ) (hn : 1 ≤ n) (x : Fin n) (hx : x.val ≠ 0) :
    degV (starGraph n) x = 1 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (starGraph n).neighborFinset x = {⟨0, hn⟩} := by
    ext z
    rw [mem_neighborFinset]
    simp only [starGraph, Finset.mem_singleton, Fin.ext_iff]
    have hz := z.isLt
    have hx' := x.isLt
    omega
  rw [h, Finset.card_singleton]

lemma starGraph_isCaterpillar (n : ℕ) (hn : 1 ≤ n) : IsCaterpillarV (starGraph n) := by
  refine ⟨starGraph_isTree n hn, ⟨0, hn⟩, ⟨0, hn⟩, .nil, Walk.IsPath.nil, fun v hv => ?_⟩
  by_cases hv0 : v.val = 0
  · have : v = ⟨0, hn⟩ := Fin.ext hv0
    subst this; simp
  · rw [starGraph_deg_pos n hn v hv0] at hv
    omega

lemma pathGraphWalk_adj_mem_edges (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n) (a b : Fin n),
      (pathGraph n).Adj a b → a.val ≤ k → b.val ≤ k →
      s(a, b) ∈ (pathGraphWalk n hn k hk).edges := by
  intro k
  induction k with
  | zero =>
    intro hk a b hadj ha hb
    simp only [pathGraph] at hadj
    omega
  | succ k ih =>
    intro hk a b hadj ha hb
    rw [pathGraphWalk_succ, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    have hk_lt : k < n := by omega
    by_cases hak : a.val ≤ k <;> by_cases hbk : b.val ≤ k
    · exact Or.inl (ih hk_lt a b hadj hak hbk)
    · right
      have hb_eq : b = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
      have ha_eq : a = ⟨k, hk_lt⟩ := by
        dsimp only [pathGraph] at hadj
        exact Fin.ext (by dsimp; omega)
      rw [ha_eq, hb_eq]
    · right
      have ha_eq : a = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
      have hb_eq : b = ⟨k, hk_lt⟩ := by
        dsimp only [pathGraph] at hadj
        exact Fin.ext (by dsimp; omega)
      rw [ha_eq, hb_eq, Sym2.eq_swap]
    · dsimp only [pathGraph] at hadj
      omega

lemma subwalk_edge_split {V : Type*} {G : SimpleGraph V} :
    ∀ {u v x y : V} (p : G.Walk u v), p.IsPath → s(x, y) ∈ p.edges →
      ∃ (x' y' : V) (hxy : G.Adj x' y') (p₁ : G.Walk u x') (p₂ : G.Walk y' v),
        s(x', y') = s(x, y) ∧ p = (p₁.append hxy.toWalk).append p₂ ∧
        s(x', y') ∉ p₁.edges ∧ s(x', y') ∉ p₂.edges ∧
        p₁.support.Disjoint p₂.support ∧
        (∀ z, z ∈ p.support ↔ z ∈ p₁.support ∨ z ∈ p₂.support) := by
  intro u v x y p hp hedge
  have hadj : G.Adj x y := p.adj_of_mem_edges hedge
  have hsub := (Walk.isSubwalk_toWalk_iff_mem_edges hadj).mpr hedge
  rcases hsub with ⟨p₁, p₂, rfl⟩ | ⟨p₁, p₂, rfl⟩
  · have hed := hp.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_append] at hed
    have hnot1 : s(x, y) ∉ p₁.edges := by
      have hed1 := (List.nodup_append.mp hed).1
      have hdisj := List.disjoint_of_nodup_append hed1
      exact fun hm => hdisj hm (by simp)
    have hnot2 : s(x, y) ∉ p₂.edges := by
      have hdisj := List.disjoint_of_nodup_append hed
      exact fun hm => hdisj (by simp) hm
    have hsup_eq : ((p₁.append hadj.toWalk).append p₂).support = p₁.support ++ p₂.support := by
      rw [Walk.support_append, Walk.support_append]
      cases p₂ with
      | nil => simp
      | cons h2 t2 => simp
    have hsup_nodup : (p₁.support ++ p₂.support).Nodup := by
      rw [← hsup_eq]
      exact hp.support_nodup
    exact ⟨x, y, hadj, p₁, p₂, rfl, rfl, hnot1, hnot2,
      List.disjoint_of_nodup_append hsup_nodup,
      fun z => by rw [hsup_eq, List.mem_append]⟩
  · have hed := hp.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_append] at hed
    have hnot1 : s(y, x) ∉ p₁.edges := by
      have hed1 := (List.nodup_append.mp hed).1
      have hdisj := List.disjoint_of_nodup_append hed1
      exact fun hm => hdisj hm (by simp)
    have hnot2 : s(y, x) ∉ p₂.edges := by
      have hdisj := List.disjoint_of_nodup_append hed
      exact fun hm => hdisj (by simp) hm
    have hsup_eq : ((p₁.append hadj.symm.toWalk).append p₂).support = p₁.support ++ p₂.support := by
      rw [Walk.support_append, Walk.support_append]
      cases p₂ with
      | nil => simp
      | cons h2 t2 => simp
    have hsup_nodup : (p₁.support ++ p₂.support).Nodup := by
      rw [← hsup_eq]
      exact hp.support_nodup
    exact ⟨y, x, hadj.symm, p₁, p₂, Sym2.eq_swap, rfl, hnot1, hnot2,
      List.disjoint_of_nodup_append hsup_nodup,
      fun z => by rw [hsup_eq, List.mem_append]⟩

lemma walk_lift_avoiding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (e₀ : Sym2 V)
    (hf : ∀ u v, G.Adj u v → s(u, v) ≠ e₀ → H.Adj (f u) (f v)) :
    ∀ {a b : V} (q : G.Walk a b), e₀ ∉ q.edges →
      ∃ q' : H.Walk (f a) (f b),
        q'.support = q.support.map f ∧
        (∀ x y, s(x, y) ∈ q.edges → s(f x, f y) ∈ q'.edges) := by
  intro a b q hq
  induction q with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | @cons u v w hadj tail ih =>
    have hne : s(u, v) ≠ e₀ := fun h => hq (by simp [h])
    have htl : e₀ ∉ tail.edges := fun h => hq (by simp [h])
    obtain ⟨q', hq'_sup, hq'_edg⟩ := ih htl
    refine ⟨Walk.cons (hf u v hadj hne) q', by simp [hq'_sup], fun x y hxy => ?_⟩
    simp only [Walk.edges_cons, List.mem_cons] at hxy ⊢
    rcases hxy with h | h
    · left
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · exact Or.inr (hq'_edg x y h)

end StandardGraphs

section Combinatorics

noncomputable def equivExtendOfEmbs {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (f g : α ↪ V) : V ≃ V :=
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  have hcard : Fintype.card {x : V // x ∉ S} = Fintype.card {y : V // y ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe]
    have hS : S.card = Fintype.card α := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    have hT : T.card = Fintype.card α := by
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ]
    rw [hS, hT]
  let ψ := Fintype.equivOfCardEq hcard
  let φ : V → V := fun x =>
    if hx : x ∈ S then g (Classical.choose (Finset.mem_image.mp hx)) else (ψ ⟨x, hx⟩).1
  have hinj : Function.Injective φ := by
    intro x₁ x₂ heq
    dsimp only [φ] at heq
    split_ifs at heq with h1 h2 h2
    · have hga := g.injective heq
      have hf1 := (Classical.choose_spec (Finset.mem_image.mp h1)).2
      have hf2 := (Classical.choose_spec (Finset.mem_image.mp h2)).2
      rw [← hf1, ← hf2, hga]
    · exfalso
      have hmem : g (Classical.choose (Finset.mem_image.mp h1)) ∈ T :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [heq] at hmem
      exact (ψ ⟨x₂, h2⟩).2 hmem
    · exfalso
      have hmem : g (Classical.choose (Finset.mem_image.mp h2)) ∈ T :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [← heq] at hmem
      exact (ψ ⟨x₁, h1⟩).2 hmem
    · have hsub := ψ.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, rfl⟩)

lemma equivExtendOfEmbs_apply {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (f g : α ↪ V) (a : α) :
    equivExtendOfEmbs f g (f a) = g a := by
  change (if hx : f a ∈ Finset.univ.image f then
    g (Classical.choose (Finset.mem_image.mp hx)) else _) = g a
  split_ifs with hmem
  · congr 1
    exact f.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  · exact (hmem (Finset.mem_image_of_mem _ (Finset.mem_univ a))).elim

lemma leaf_card_eq {n : ℕ} (d : Fin n → ℕ) (hpos : ∀ j, 0 < d j)
    (hsum : ∑ j, d j + 2 = 2 * n) :
    (Finset.univ.filter fun j => d j = 1).card =
      2 + ∑ j ∈ Finset.univ.filter (fun j => 2 ≤ d j), (d j - 2) := by
  let L := Finset.univ.filter (fun j : Fin n => d j = 1)
  let I := Finset.univ.filter (fun j : Fin n => 2 ≤ d j)
  have hpart : L ∪ I = Finset.univ ∧ Disjoint L I := by
    refine ⟨?_, ?_⟩
    · ext j
      simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hpos j; omega
    · rw [Finset.disjoint_left]
      intro j hL hI
      simp only [L, I, Finset.mem_filter, Finset.mem_univ, true_and] at hL hI
      omega
  have hcard : L.card + I.card = n := by
    rw [← Finset.card_union_of_disjoint hpart.2, hpart.1, Finset.card_univ, Fintype.card_fin]
  have hsum_split : ∑ j, d j = ∑ j ∈ L, d j + ∑ j ∈ I, d j := by
    rw [← Finset.sum_union hpart.2, hpart.1]
  have hsumL : ∑ j ∈ L, d j = L.card := by
    calc ∑ j ∈ L, d j = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = L.card := by simp
  have hsumI : ∑ j ∈ I, d j = 2 * I.card + ∑ j ∈ I, (d j - 2) := by
    have h1 : ∀ j ∈ I, d j = 2 + (d j - 2) := fun j hj => by
      have := (Finset.mem_filter.mp hj).2; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  dsimp only [L, I] at *
  omega

lemma two_mul_k_le_n {n k : ℕ} (D : Fin k → Fin n → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * n)
    (hleaf : ∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) :
    2 * k ≤ n := by
  let L : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun j => D i j = 1
  have hL_ge2 : ∀ i, 2 ≤ (L i).card := fun i => by
    have := leaf_card_eq (D i) (hpos i) (hsum i)
    dsimp only [L]; omega
  have hL_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) L := by
    intro i _ l _ hil
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hl
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    exact hil (hleaf j i l hi hl)
  have hsumL_le : ∑ i : Fin k, (L i).card ≤ n := by
    rw [← Finset.card_biUnion hL_disj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  calc 2 * k = ∑ _ : Fin k, 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin k, (L i).card := Finset.sum_le_sum fun i _ => hL_ge2 i
    _ ≤ n := hsumL_le

lemma exists_two_leaves_of_le_two {n : ℕ} (d : Fin n → ℕ)
    (hpos : ∀ j, 0 < d j) (hsum : ∑ j, d j + 2 = 2 * n) (hle : ∀ j, d j ≤ 2) :
    ∃ a b : Fin n, a ≠ b ∧ d a = 1 ∧ d b = 1 ∧ ∀ j, j ≠ a → j ≠ b → d j = 2 := by
  have hcard : (Finset.univ.filter fun j => d j = 1).card = 2 := by
    have hc := leaf_card_eq d hpos hsum
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => 2 ≤ d j), (d j - 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by have := hle j; omega
    omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a, b, hab, ?_, ?_, ?_⟩
  · have ha : a ∈ Finset.univ.filter (fun j => d j = 1) := by rw [hset]; simp
    exact (Finset.mem_filter.mp ha).2
  · have hb : b ∈ Finset.univ.filter (fun j => d j = 1) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hb).2
  · intro j hja hjb
    have hnot : j ∉ Finset.univ.filter (fun x => d x = 1) := by
      rw [hset, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> contradiction
    rw [Finset.mem_filter] at hnot
    have hp := hpos j
    have hl := hle j
    have hne1 : d j ≠ 1 := fun h => hnot ⟨Finset.mem_univ j, h⟩
    omega

end Combinatorics

section BaseCases

lemma solve_k0 {n : ℕ} (D : Fin 0 → Fin n → ℕ) :
    ∃ T : Fin 0 → SimpleGraph (Fin n),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma solve_k1 {n : ℕ} (D : Fin 1 → Fin n → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * n)
    (hcase : (∀ i j, D i j ≤ 2) ∨ n ≤ 4) :
    ∃ T : Fin 1 → SimpleGraph (Fin n),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet := by
  have hn2 : 2 ≤ n := by
    have := two_mul_k_le_n D hpos hsum (fun _ i l _ _ => Subsingleton.elim i l)
    omega
  by_cases hle2 : ∀ j, D 0 j ≤ 2
  · obtain ⟨a, b, hab, hda, hdb, hmid⟩ := exists_two_leaves_of_le_two (D 0) (hpos 0) (hsum 0) hle2
    let f : Bool ↪ Fin n := ⟨fun c => if c then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩, by
      intro c₁ c₂ heq
      cases c₁ <;> cases c₂ <;> simp only [Fin.ext_iff] at heq <;> try rfl
      · dsimp at heq; omega
      · dsimp at heq; omega⟩
    let g : Bool ↪ Fin n := ⟨fun c => if c then a else b, by
      intro c₁ c₂ heq
      cases c₁ <;> cases c₂ <;> simp at heq <;> try rfl
      · exact (hab heq.symm).elim
      · exact (hab heq).elim⟩
    let σ := equivExtendOfEmbs f g
    have hσ0 : σ ⟨0, by omega⟩ = a := equivExtendOfEmbs_apply f g true
    have hσn : σ ⟨n - 1, by omega⟩ = b := equivExtendOfEmbs_apply f g false
    let T0 := (pathGraph n).map σ.toEmbedding
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hcat : OMA.S_arxiv_1905_05986.IsCaterpillar T0 :=
      isCaterpillarV_map (pathGraph_isCaterpillar n (by omega)) σ
    refine ⟨fun _ => T0, fun _ => hcat, fun i j => ?_, fun i l hil => (hil (Subsingleton.elim i l)).elim⟩
    rw [Subsingleton.elim i 0]
    change degV ((pathGraph n).map σ.toEmbedding) j = D 0 j
    rw [degV_map_apply]
    by_cases hja : j = a
    · rw [hja]
      have hpre : σ.symm a = ⟨0, by omega⟩ := σ.symm_apply_eq.mpr hσ0.symm
      rw [hpre, pathGraph_deg_zero n hn2, hda]
    · by_cases hjb : j = b
      · rw [hjb]
        have hpre : σ.symm b = ⟨n - 1, by omega⟩ := σ.symm_apply_eq.mpr hσn.symm
        rw [hpre, pathGraph_deg_last n hn2, hdb]
      · have hne0 : σ.symm j ≠ ⟨0, by omega⟩ := fun h => by
          apply hja
          rw [← Equiv.apply_symm_apply σ j, h, hσ0]
        have hnen : σ.symm j ≠ ⟨n - 1, by omega⟩ := fun h => by
          apply hjb
          rw [← Equiv.apply_symm_apply σ j, h, hσn]
        have h0 : 0 < (σ.symm j).val := by
          have : (σ.symm j).val ≠ 0 := fun h => hne0 (Fin.ext h)
          omega
        have hl : (σ.symm j).val + 1 < n := by
          have : (σ.symm j).val ≠ n - 1 := fun h => hnen (Fin.ext h)
          have := (σ.symm j).isLt
          omega
        rw [pathGraph_deg_mid n (σ.symm j) h0 hl, hmid j hja hjb]
  · have hn4 : n ≤ 4 := hcase.resolve_left fun h => hle2 fun j => h 0 j
    push Not at hle2
    obtain ⟨c, hc3⟩ := hle2
    set L := Finset.univ.filter fun j : Fin n => D 0 j = 1
    set I := Finset.univ.filter fun j : Fin n => 2 ≤ D 0 j
    have hcard_leaf : L.card = 2 + ∑ j ∈ I, (D 0 j - 2) := leaf_card_eq (D 0) (hpos 0) (hsum 0)
    have hpart : L.card + I.card = n := by
      have hdisj : Disjoint L I := by
        rw [Finset.disjoint_left]
        intro j hL hI
        simp only [L, I, Finset.mem_filter] at hL hI
        omega
      have hunion : L ∪ I = Finset.univ := by
        ext j
        simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hpos 0 j; omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcI : c ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
    have hsumI_ge : D 0 c - 2 ≤ ∑ j ∈ I, (D 0 j - 2) :=
      Finset.single_le_sum (f := fun j => D 0 j - 2) (fun _ _ => Nat.zero_le _) hcI
    have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨c, hcI⟩
    have hn_eq : n = 4 := by omega
    subst hn_eq
    have hI_card : I.card = 1 := by omega
    obtain ⟨x_only, hx_only⟩ := Finset.card_eq_one.mp hI_card
    have hcx : c = x_only := by
      have : c ∈ ({x_only} : Finset (Fin 4)) := hx_only ▸ hcI
      exact Finset.mem_singleton.mp this
    have hI_eq : I = {c} := hcx ▸ hx_only
    have hDc : D 0 c = 3 := by
      have hsumI_eq : ∑ j ∈ I, (D 0 j - 2) = D 0 c - 2 := by rw [hI_eq, Finset.sum_singleton]
      omega
    have hDj : ∀ j : Fin 4, j ≠ c → D 0 j = 1 := by
      intro j hjc
      have hj_not_I : j ∉ I := by rw [hI_eq, Finset.mem_singleton]; exact hjc
      rw [Finset.mem_filter] at hj_not_I
      have hp := hpos 0 j
      have : ¬ 2 ≤ D 0 j := fun h => hj_not_I ⟨Finset.mem_univ j, h⟩
      omega
    let σ : Equiv.Perm (Fin 4) := Equiv.swap ⟨0, by omega⟩ c
    let T0 := (starGraph 4).map σ.toEmbedding
    have : Nonempty (Fin 4) := ⟨0⟩
    have hcat : OMA.S_arxiv_1905_05986.IsCaterpillar T0 :=
      isCaterpillarV_map (starGraph_isCaterpillar 4 (by omega)) σ
    refine ⟨fun _ => T0, fun _ => hcat, fun i j => ?_, fun i l hil => (hil (Subsingleton.elim i l)).elim⟩
    rw [Subsingleton.elim i 0]
    change degV ((starGraph 4).map σ.toEmbedding) j = D 0 j
    rw [degV_map_apply]
    by_cases hjc : j = c
    · rw [hjc]
      have hsymm : σ.symm c = ⟨0, by omega⟩ := by simp [σ]
      rw [hsymm, starGraph_deg_zero 4 (by omega), hDc]
    · have hne0 : (σ.symm j).val ≠ 0 := by
        intro h0
        have h1 : σ.symm j = ⟨0, by omega⟩ := Fin.ext h0
        have h2 : j = σ ⟨0, by omega⟩ := by rw [← h1, Equiv.apply_symm_apply]
        simp only [σ, Equiv.swap_apply_left] at h2
        exact hjc h2
      rw [starGraph_deg_pos 4 (by omega) (σ.symm j) hne0, hDj j hjc]

end BaseCases

section WaleckiBase

lemma nat_mod_sub_of_lt {a b : ℕ} (h1 : b ≤ a) (h2 : a < 2 * b) : a % b = a - b := by
  have hsub : a - b < b := by omega
  have heq : a = (a - b) + b * 1 := by omega
  conv_lhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]

def waleckiColor (m x y : ℕ) : ℕ := ((x + y) % (2 * m)) / 2

lemma waleckiColor_lt {m : ℕ} (hm : 1 ≤ m) (x y : ℕ) : waleckiColor m x y < m := by
  have h := Nat.mod_lt (x + y) (by omega : 0 < 2 * m)
  dsimp only [waleckiColor]
  omega

lemma waleckiColor_symm (m x y : ℕ) : waleckiColor m x y = waleckiColor m y x := by
  simp only [waleckiColor, Nat.add_comm]

lemma waleckiColor_shift {m : ℕ} (hm : 1 ≤ m) (x y a : ℕ) :
    waleckiColor m ((x + a) % (2 * m)) ((y + a) % (2 * m)) = (waleckiColor m x y + a) % m := by
  dsimp only [waleckiColor]
  have hmod : ((x + a) % (2 * m) + (y + a) % (2 * m)) % (2 * m) = (x + y + 2 * a) % (2 * m) := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  rw [hmod]
  have hsplit : (x + y + 2 * a) % (2 * m) = ((x + y) % (2 * m) + 2 * a) % (2 * m) := by
    simp [Nat.add_mod]
  rw [hsplit]
  set s := (x + y) % (2 * m)
  set c := s / 2
  set e := s % 2
  have hs_eq : s = 2 * c + e := by omega
  have he_lt : e < 2 := Nat.mod_lt s (by omega)
  set q := (c + a) / m
  set r := (c + a) % m
  have hca_eq : c + a = m * q + r := (Nat.div_add_mod (c + a) m).symm
  have hr_lt : r < m := Nat.mod_lt (c + a) (by omega)
  have hnum : s + 2 * a = (2 * r + e) + (2 * m) * q := by
    rw [hs_eq]
    calc 2 * c + e + 2 * a = 2 * (c + a) + e := by ring
      _ = 2 * (m * q + r) + e := by rw [hca_eq]
      _ = (2 * r + e) + (2 * m) * q := by ring
  rw [hnum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

def waleckiQ (m : ℕ) (r : Fin m) : SimpleGraph (Fin (2 * m)) where
  Adj x y := x ≠ y ∧ waleckiColor m x.val y.val = r.val
  symm := ⟨fun _ _ ⟨hne, hc⟩ => ⟨hne.symm, by rw [waleckiColor_symm]; exact hc⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma waleckiQ_disjoint (m : ℕ) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) :
    Disjoint (waleckiQ m r₁).edgeSet (waleckiQ m r₂).edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with | _ x y =>
  simp only [mem_edgeSet, waleckiQ] at he1 he2
  exact hr (Fin.ext (he1.2.symm.trans he2.2))

def waleckiZ0 (m t : ℕ) : ℕ :=
  if t % 2 = 0 then (2 * m - t / 2) % (2 * m) else (t / 2 + 1) % (2 * m)

lemma waleckiZ0_lt {m : ℕ} (hm : 1 ≤ m) (t : ℕ) : waleckiZ0 m t < 2 * m := by
  dsimp only [waleckiZ0]
  split_ifs <;> exact Nat.mod_lt _ (by omega)

lemma waleckiZ0_inj {m : ℕ} (hm : 1 ≤ m) {t₁ t₂ : ℕ}
    (ht1 : t₁ < 2 * m) (ht2 : t₂ < 2 * m) (heq : waleckiZ0 m t₁ = waleckiZ0 m t₂) :
    t₁ = t₂ := by
  dsimp only [waleckiZ0] at heq
  by_cases h1 : t₁ % 2 = 0 <;> by_cases h2 : t₂ % 2 = 0
  · rw [if_pos h1, if_pos h2] at heq
    by_cases hz1 : t₁ / 2 = 0 <;> by_cases hz2 : t₂ / 2 = 0
    · omega
    · rw [hz1, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : 2 * m - t₂ / 2 < 2 * m)] at heq
      omega
    · rw [hz2, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : 2 * m - t₁ / 2 < 2 * m)] at heq
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t₁ / 2 < 2 * m),
        Nat.mod_eq_of_lt (by omega : 2 * m - t₂ / 2 < 2 * m)] at heq
      omega
  · rw [if_pos h1, if_neg h2] at heq
    rw [Nat.mod_eq_of_lt (by omega : t₂ / 2 + 1 < 2 * m)] at heq
    by_cases hz1 : t₁ / 2 = 0
    · rw [hz1, Nat.sub_zero, Nat.mod_self] at heq
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t₁ / 2 < 2 * m)] at heq
      omega
  · rw [if_neg h1, if_pos h2] at heq
    rw [Nat.mod_eq_of_lt (by omega : t₁ / 2 + 1 < 2 * m)] at heq
    by_cases hz2 : t₂ / 2 = 0
    · rw [hz2, Nat.sub_zero, Nat.mod_self] at heq
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t₂ / 2 < 2 * m)] at heq
      omega
  · rw [if_neg h1, if_neg h2,
      Nat.mod_eq_of_lt (by omega : t₁ / 2 + 1 < 2 * m),
      Nat.mod_eq_of_lt (by omega : t₂ / 2 + 1 < 2 * m)] at heq
    omega

def waleckiVert (m : ℕ) (hm : 1 ≤ m) (r : Fin m) (t : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(waleckiZ0 m t.val + r.val) % (2 * m), Nat.mod_lt _ (by omega)⟩

lemma waleckiVert_zero {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    waleckiVert m hm r ⟨0, by omega⟩ = ⟨r.val, by omega⟩ := by
  simp only [waleckiVert, waleckiZ0, Fin.ext_iff]
  have hr : r.val < 2 * m := by omega
  simp [Nat.mod_eq_of_lt hr]

lemma waleckiVert_last {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    waleckiVert m hm r ⟨2 * m - 1, by omega⟩ = ⟨r.val + m, by omega⟩ := by
  simp only [waleckiVert, waleckiZ0, Fin.ext_iff]
  have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m - 1) / 2 + 1 = m := by omega
  rw [if_neg hodd, hdiv, Nat.mod_eq_of_lt (by omega : m < 2 * m),
    Nat.mod_eq_of_lt (by omega : m + r.val < 2 * m)]
  omega

lemma waleckiVert_inj {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    Function.Injective (waleckiVert m hm r) := by
  intro t₁ t₂ heq
  simp only [waleckiVert, Fin.ext_iff] at heq
  have hz1 := waleckiZ0_lt hm t₁.val
  have hz2 := waleckiZ0_lt hm t₂.val
  have hr := r.isLt
  have hz_eq : waleckiZ0 m t₁.val = waleckiZ0 m t₂.val := by
    by_cases h1 : waleckiZ0 m t₁.val + r.val < 2 * m <;>
      by_cases h2 : waleckiZ0 m t₂.val + r.val < 2 * m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_of_lt h1, nat_mod_sub_of_lt (by omega) (by omega)] at heq; omega
    · rw [nat_mod_sub_of_lt (by omega) (by omega), Nat.mod_eq_of_lt h2] at heq; omega
    · rw [nat_mod_sub_of_lt (by omega) (by omega),
        nat_mod_sub_of_lt (by omega) (by omega)] at heq; omega
  exact Fin.ext (waleckiZ0_inj hm t₁.isLt t₂.isLt hz_eq)

lemma waleckiZ0_succ_color {m : ℕ} (hm : 1 ≤ m) {t : ℕ} (ht : t + 1 < 2 * m) :
    (waleckiZ0 m t + waleckiZ0 m (t + 1)) % (2 * m) = if t % 2 = 0 then 1 else 0 := by
  dsimp only [waleckiZ0]
  by_cases he : t % 2 = 0
  · have ho : (t + 1) % 2 ≠ 0 := by omega
    rw [if_pos he, if_pos he, if_neg ho]
    rw [Nat.mod_eq_of_lt (by omega : (t + 1) / 2 + 1 < 2 * m)]
    by_cases hz : t / 2 = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self]
      have h1 : (t + 1) / 2 + 1 = 1 := by omega
      rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t / 2 < 2 * m)]
      have hsum : 2 * m - t / 2 + ((t + 1) / 2 + 1) = 1 + (2 * m) * 1 := by omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have he2 : (t + 1) % 2 = 0 := by omega
    rw [if_neg he, if_neg he, if_pos he2]
    rw [Nat.mod_eq_of_lt (by omega : t / 2 + 1 < 2 * m)]
    have hz : (t + 1) / 2 ≠ 0 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 2 * m - (t + 1) / 2 < 2 * m)]
    have hsum : t / 2 + 1 + (2 * m - (t + 1) / 2) = 2 * m := by omega
    rw [hsum, Nat.mod_self]

lemma waleckiZ0_adj_back {m : ℕ} (hm : 1 ≤ m) {t₁ t₂ : ℕ}
    (ht1 : t₁ < 2 * m) (ht2 : t₂ < 2 * m) (hne : t₁ ≠ t₂)
    (hc : waleckiColor m (waleckiZ0 m t₁) (waleckiZ0 m t₂) = 0) :
    t₁ + 1 = t₂ ∨ t₂ + 1 = t₁ := by
  have hz1 := waleckiZ0_lt hm t₁
  have hz2 := waleckiZ0_lt hm t₂
  dsimp only [waleckiColor] at hc
  have hmod : (waleckiZ0 m t₁ + waleckiZ0 m t₂) % (2 * m) ≤ 1 := by omega
  have hsum_cases : waleckiZ0 m t₁ + waleckiZ0 m t₂ ≤ 1 ∨
      waleckiZ0 m t₁ + waleckiZ0 m t₂ = 2 * m ∨
      waleckiZ0 m t₁ + waleckiZ0 m t₂ = 2 * m + 1 := by
    have hlt : waleckiZ0 m t₁ + waleckiZ0 m t₂ < 4 * m := by omega
    by_cases hbig : waleckiZ0 m t₁ + waleckiZ0 m t₂ < 2 * m
    · left; rw [Nat.mod_eq_of_lt hbig] at hmod; exact hmod
    · right
      have hsub : waleckiZ0 m t₁ + waleckiZ0 m t₂ - 2 * m < 2 * m := by omega
      have heq := Nat.mod_eq_sub_mod (by omega : 2 * m ≤ waleckiZ0 m t₁ + waleckiZ0 m t₂)
      rw [Nat.mod_eq_of_lt hsub] at heq
      omega
  dsimp only [waleckiZ0] at hsum_cases
  by_cases h1 : t₁ % 2 = 0 <;> by_cases h2 : t₂ % 2 = 0
  · rw [if_pos h1, if_pos h2] at hsum_cases
    by_cases hz10 : t₁ / 2 = 0 <;> by_cases hz20 : t₂ / 2 = 0
    · omega
    · rw [hz10, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : 2 * m - t₂ / 2 < 2 * m)] at hsum_cases
      omega
    · rw [hz20, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : 2 * m - t₁ / 2 < 2 * m)] at hsum_cases
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t₁ / 2 < 2 * m),
        Nat.mod_eq_of_lt (by omega : 2 * m - t₂ / 2 < 2 * m)] at hsum_cases
      omega
  · rw [if_pos h1, if_neg h2, Nat.mod_eq_of_lt (by omega : t₂ / 2 + 1 < 2 * m)] at hsum_cases
    by_cases hz10 : t₁ / 2 = 0
    · rw [hz10, Nat.sub_zero, Nat.mod_self] at hsum_cases
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t₁ / 2 < 2 * m)] at hsum_cases
      omega
  · rw [if_neg h1, if_pos h2, Nat.mod_eq_of_lt (by omega : t₁ / 2 + 1 < 2 * m)] at hsum_cases
    by_cases hz20 : t₂ / 2 = 0
    · rw [hz20, Nat.sub_zero, Nat.mod_self] at hsum_cases
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - t₂ / 2 < 2 * m)] at hsum_cases
      omega
  · rw [if_neg h1, if_neg h2,
      Nat.mod_eq_of_lt (by omega : t₁ / 2 + 1 < 2 * m),
      Nat.mod_eq_of_lt (by omega : t₂ / 2 + 1 < 2 * m)] at hsum_cases
    omega

noncomputable def waleckiIso (m : ℕ) (hm : 1 ≤ m) (r : Fin m) :
    pathGraph (2 * m) ≃g waleckiQ m r :=
  let v := waleckiVert m hm r
  let eqv := Equiv.ofBijective v
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨waleckiVert_inj hm r, rfl⟩)
  { toEquiv := eqv
    map_rel_iff' := by
      intro t₁ t₂
      change (waleckiQ m r).Adj (v t₁) (v t₂) ↔ (pathGraph (2 * m)).Adj t₁ t₂
      constructor
      · rintro ⟨hne, hc⟩
        have hne_t : t₁.val ≠ t₂.val := fun h => hne (congrArg v (Fin.ext h))
        have hshift := waleckiColor_shift hm (waleckiZ0 m t₁.val) (waleckiZ0 m t₂.val) r.val
        have hce : waleckiColor m (v t₁).val (v t₂).val =
            (waleckiColor m (waleckiZ0 m t₁.val) (waleckiZ0 m t₂.val) + r.val) % m := hshift
        rw [hc] at hce
        have hlt := waleckiColor_lt hm (waleckiZ0 m t₁.val) (waleckiZ0 m t₂.val)
        have hc0 : waleckiColor m (waleckiZ0 m t₁.val) (waleckiZ0 m t₂.val) = 0 := by
          have hr_lt := r.isLt
          by_cases hsum : waleckiColor m (waleckiZ0 m t₁.val) (waleckiZ0 m t₂.val) + r.val < m
          · rw [Nat.mod_eq_of_lt hsum] at hce; omega
          · rw [nat_mod_sub_of_lt (by omega) (by omega)] at hce; omega
        exact show (pathGraph (2 * m)).Adj t₁ t₂ from
          waleckiZ0_adj_back hm t₁.isLt t₂.isLt hne_t hc0
      · intro hadj
        have hstep : ∀ a b : Fin (2 * m), a.val + 1 = b.val → (waleckiQ m r).Adj (v a) (v b) := by
          intro a b hab
          have hne_v : v a ≠ v b := fun h => by
            have := waleckiVert_inj hm r h
            rw [Fin.ext_iff] at this
            omega
          refine ⟨hne_v, ?_⟩
          have hshift := waleckiColor_shift hm (waleckiZ0 m a.val) (waleckiZ0 m b.val) r.val
          change waleckiColor m ((waleckiZ0 m a.val + r.val) % (2 * m))
              ((waleckiZ0 m b.val + r.val) % (2 * m)) = r.val
          rw [hshift]
          have ha_lt : a.val + 1 < 2 * m := by omega
          have hcol0 : waleckiColor m (waleckiZ0 m a.val) (waleckiZ0 m b.val) = 0 := by
            dsimp only [waleckiColor]
            rw [← hab, waleckiZ0_succ_color hm ha_lt]
            split_ifs <;> simp
          rw [hcol0, zero_add, Nat.mod_eq_of_lt r.isLt]
        dsimp only [pathGraph] at hadj
        rcases hadj with h | h
        · exact hstep t₁ t₂ h
        · exact (hstep t₂ t₁ h).symm }

lemma waleckiIso_zero {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    waleckiIso m hm r ⟨0, by omega⟩ = ⟨r.val, by omega⟩ :=
  waleckiVert_zero hm r

lemma waleckiIso_last {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    waleckiIso m hm r ⟨2 * m - 1, by omega⟩ = ⟨r.val + m, by omega⟩ :=
  waleckiVert_last hm r

lemma waleckiQ_isCaterpillar {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    IsCaterpillarV (waleckiQ m r) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  exact isCaterpillarV_of_iso (waleckiIso m hm r) (pathGraph_isCaterpillar (2 * m) (by omega))

lemma waleckiQ_deg_start {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    degV (waleckiQ m r) ⟨r.val, by omega⟩ = 1 := by
  rw [← waleckiIso_zero hm r, degV_of_iso, pathGraph_deg_zero (2 * m) (by omega)]

lemma waleckiQ_deg_end {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    degV (waleckiQ m r) ⟨r.val + m, by omega⟩ = 1 := by
  rw [← waleckiIso_last hm r, degV_of_iso, pathGraph_deg_last (2 * m) (by omega)]

lemma waleckiQ_deg_mid {m : ℕ} (hm : 1 ≤ m) (r : Fin m) (x : Fin (2 * m))
    (hx1 : x.val ≠ r.val) (hx2 : x.val ≠ r.val + m) :
    degV (waleckiQ m r) x = 2 := by
  set t := (waleckiIso m hm r).symm x
  have hxt : x = waleckiIso m hm r t := ((waleckiIso m hm r).apply_symm_apply x).symm
  rw [hxt, degV_of_iso]
  have ht_lt : t.val < 2 * m := t.isLt
  have ht0 : 0 < t.val := by
    by_contra h0
    have htv : t.val = 0 := Nat.eq_zero_of_not_pos h0
    have hteq : t = ⟨0, by omega⟩ := Fin.ext htv
    rw [hteq, waleckiIso_zero] at hxt
    exact hx1 (congrArg Fin.val hxt)
  have htl : t.val + 1 < 2 * m := by
    by_contra h0
    have htv : t.val = 2 * m - 1 := by
      have hge : 2 * m ≤ t.val + 1 := Nat.not_lt.mp h0
      omega
    have hteq : t = ⟨2 * m - 1, by omega⟩ := Fin.ext htv
    rw [hteq, waleckiIso_last] at hxt
    exact hx2 (congrArg Fin.val hxt)
  exact pathGraph_deg_mid (2 * m) t ht0 htl

def oddMatchIdx (m : ℕ) (r : Fin m) : ℕ := (r.val + (m + 1) / 2) % m

lemma oddMatchIdx_lt {m : ℕ} (hm : 1 ≤ m) (r : Fin m) : oddMatchIdx m r < m :=
  Nat.mod_lt _ (by omega)

lemma oddMatchIdx_inj {m : ℕ} (hm : 1 ≤ m) {r₁ r₂ : Fin m}
    (h : oddMatchIdx m r₁ = oddMatchIdx m r₂) : r₁ = r₂ := by
  dsimp only [oddMatchIdx] at h
  have hr1 := r₁.isLt
  have hr2 := r₂.isLt
  set s0 := (m + 1) / 2 % m
  have h1 : (r₁.val + (m + 1) / 2) % m = (r₁.val + s0) % m := by
    simp only [s0, Nat.add_mod, Nat.mod_mod]
  have h2 : (r₂.val + (m + 1) / 2) % m = (r₂.val + s0) % m := by
    simp only [s0, Nat.add_mod, Nat.mod_mod]
  rw [h1, h2] at h
  have hs0 : s0 < m := Nat.mod_lt _ (by omega)
  apply Fin.ext
  by_cases ha : r₁.val + s0 < m <;> by_cases hb : r₂.val + s0 < m
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
  · rw [Nat.mod_eq_of_lt ha, nat_mod_sub_of_lt (by omega) (by omega)] at h; omega
  · rw [nat_mod_sub_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hb] at h; omega
  · rw [nat_mod_sub_of_lt (by omega) (by omega),
      nat_mod_sub_of_lt (by omega) (by omega)] at h; omega

def oddMatchEdge (m : ℕ) (hm : 1 ≤ m) (r : Fin m) : Sym2 (Fin (2 * m)) :=
  s(⟨oddMatchIdx m r, by have := oddMatchIdx_lt hm r; omega⟩,
    ⟨oddMatchIdx m r + m, by have := oddMatchIdx_lt hm r; omega⟩)

lemma waleckiQ_adj_oddMatchEdge {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    (waleckiQ m r).Adj
      ⟨oddMatchIdx m r, by have := oddMatchIdx_lt hm r; omega⟩
      ⟨oddMatchIdx m r + m, by have := oddMatchIdx_lt hm r; omega⟩ := by
  refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
  dsimp only [waleckiColor, oddMatchIdx]
  set a := r.val + (m + 1) / 2
  have hmod : (a % m + (a % m + m)) % (2 * m) = (2 * a + m) % (2 * m) := by
    have hsplit : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
    have heq : 2 * a + m = (a % m + (a % m + m)) + (2 * m) * (a / m) := by
      calc 2 * a + m = 2 * (m * (a / m) + a % m) + m := by rw [← hsplit]
        _ = (a % m + (a % m + m)) + (2 * m) * (a / m) := by ring
    rw [heq, Nat.add_mul_mod_self_left]
  rw [hmod]
  by_cases hpar : m % 2 = 0
  · have h2 : 2 * ((m + 1) / 2) = m := by omega
    have heq : 2 * a + m = 2 * r.val + (2 * m) * 1 := by
      dsimp only [a]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2 : 2 * ((m + 1) / 2) = m + 1 := by omega
    have heq : 2 * a + m = (2 * r.val + 1) + (2 * m) * 1 := by
      dsimp only [a]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

def waleckiOddPath (m : ℕ) (hm : 1 ≤ m) (r : Fin m) : SimpleGraph (Fin (2 * m) ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => (waleckiQ m r).Adj x y ∧ s(x, y) ≠ oddMatchEdge m hm r
    | Sum.inl x, Sum.inr _ => x.val = r.val ∨ x.val = r.val + m
    | Sum.inr _, Sum.inl y => y.val = r.val ∨ y.val = r.val + m
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact (waleckiQ m r).loopless.irrefl _ h.1
    · exact h⟩

lemma waleckiOddPath_disjoint (m : ℕ) (hm : 1 ≤ m) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) :
    Disjoint (waleckiOddPath m hm r₁).edgeSet (waleckiOddPath m hm r₂).edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet] at he1 he2
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      exact (Set.disjoint_left.mp (waleckiQ_disjoint m hr))
        (show s(x, y) ∈ (waleckiQ m r₁).edgeSet from he1.1)
        (show s(x, y) ∈ (waleckiQ m r₂).edgeSet from he2.1)
    | inr u =>
      simp only [waleckiOddPath] at he1 he2
      have h1 := r₁.isLt
      have h2 := r₂.isLt
      have : r₁.val = r₂.val := by omega
      exact hr (Fin.ext this)
  | inr u =>
    cases b with
    | inl y =>
      simp only [waleckiOddPath] at he1 he2
      have h1 := r₁.isLt
      have h2 := r₂.isLt
      have : r₁.val = r₂.val := by omega
      exact hr (Fin.ext this)
    | inr v =>
      exact he1

def sumUnitEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last m)
  invFun i := if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr u => cases u; simp
  right_inv i := by
    by_cases h : i.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by simp only [Fin.val_last]; omega)

lemma waleckiOddIso (m : ℕ) (hm : 1 ≤ m) (r : Fin m) :
    ∃ x' y' : Fin (2 * m),
      s(x', y') = oddMatchEdge m hm r ∧
      ∃ e : pathGraph (2 * m + 1) ≃g waleckiOddPath m hm r,
        e ⟨0, by omega⟩ = Sum.inl x' ∧ e ⟨2 * m, by omega⟩ = Sum.inl y' := by
  let iso := waleckiIso m hm r
  let p0 := pathGraphWalk (2 * m) (by omega) (2 * m - 1) (by omega)
  let hom : pathGraph (2 * m) →g waleckiQ m r := iso.toHom
  let p : (waleckiQ m r).Walk ⟨r.val, by omega⟩ ⟨r.val + m, by omega⟩ :=
    (p0.map hom).copy (waleckiIso_zero hm r) (waleckiIso_last hm r)
  have hp_path : p.IsPath := by
    rw [Walk.isPath_copy]
    exact (pathGraphWalk_isPath (2 * m) (by omega) (2 * m - 1) (by omega)).map iso.injective
  have hadj_mem : ∀ a b : Fin (2 * m), (waleckiQ m r).Adj a b → s(a, b) ∈ p.edges := by
    intro a b hab
    let a0 := iso.symm a
    let b0 := iso.symm b
    have hab0 : (pathGraph (2 * m)).Adj a0 b0 := iso.symm.map_rel_iff.mpr hab
    have hm0 := pathGraphWalk_adj_mem_edges (2 * m) (by omega) (2 * m - 1) (by omega) a0 b0 hab0
      (by omega) (by omega)
    have hmap : s(hom a0, hom b0) ∈ (p0.map hom).edges := by
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(a0, b0), hm0, rfl⟩
    have ha0 : hom a0 = a := iso.apply_symm_apply a
    have hb0 : hom b0 = b := iso.apply_symm_apply b
    rw [ha0, hb0] at hmap
    simpa [p] using hmap
  have hsup_all : ∀ z : Fin (2 * m), z ∈ p.support := by
    intro z
    have hz0 : iso.symm z ∈ p0.support :=
      pathGraphWalk_mem_support (2 * m) (by omega) (2 * m - 1) (by omega) (iso.symm z) (by omega)
    have hz1 : hom (iso.symm z) ∈ (p0.map hom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨iso.symm z, hz0, rfl⟩
    have hhz : hom (iso.symm z) = z := iso.apply_symm_apply z
    rw [hhz] at hz1
    simpa [p] using hz1
  have hedge_in : oddMatchEdge m hm r ∈ p.edges :=
    hadj_mem _ _ (waleckiQ_adj_oddMatchEdge hm r)
  obtain ⟨x', y', hxy, p₁, p₂, hsym, hp_eq, hnot1, hnot2, hdisj_sup, hsup_iff⟩ :=
    subwalk_edge_split p hp_path hedge_in
  have h_lift_adj : ∀ u v : Fin (2 * m),
      (waleckiQ m r).Adj u v → s(u, v) ≠ oddMatchEdge m hm r →
      (waleckiOddPath m hm r).Adj (Sum.inl u) (Sum.inl v) := fun u v huv hne => ⟨huv, hne⟩
  have hnot1_rev : oddMatchEdge m hm r ∉ p₁.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse]; dsimp only [oddMatchEdge]; rw [← hsym]; exact hnot1
  have hnot2_rev : oddMatchEdge m hm r ∉ p₂.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse]; dsimp only [oddMatchEdge]; rw [← hsym]; exact hnot2
  obtain ⟨q₁, hq1_sup, hq1_edg⟩ := walk_lift_avoiding Sum.inl (oddMatchEdge m hm r) h_lift_adj p₁.reverse hnot1_rev
  obtain ⟨q₂, hq2_sup, hq2_edg⟩ := walk_lift_avoiding Sum.inl (oddMatchEdge m hm r) h_lift_adj p₂.reverse hnot2_rev
  have h_r_u : (waleckiOddPath m hm r).Adj (Sum.inl ⟨r.val, by omega⟩) (Sum.inr ()) := Or.inl rfl
  have h_u_rm : (waleckiOddPath m hm r).Adj (Sum.inr ()) (Sum.inl ⟨r.val + m, by omega⟩) := Or.inr rfl
  let q_mid : (waleckiOddPath m hm r).Walk (Sum.inl ⟨r.val, by omega⟩) (Sum.inl ⟨r.val + m, by omega⟩) :=
    Walk.cons h_r_u (Walk.cons h_u_rm .nil)
  let q : (waleckiOddPath m hm r).Walk (Sum.inl x') (Sum.inl y') :=
    q₁.append (q_mid.append q₂)
  have hp_nodup : (p₁.support ++ p₂.support).Nodup := by
    have := hp_path.support_nodup
    rw [hp_eq] at this
    have hsup_eq : ((p₁.append hxy.toWalk).append p₂).support = p₁.support ++ p₂.support := by
      rw [Walk.support_append, Walk.support_append]
      cases p₂ with | nil => simp | cons _ _ => simp
    rwa [hsup_eq] at this
  have hnodup1 : p₁.reverse.support.Nodup := by
    rw [Walk.support_reverse, List.nodup_reverse]
    exact (List.nodup_append.mp hp_nodup).1
  have hnodup2 : p₂.reverse.support.Nodup := by
    rw [Walk.support_reverse, List.nodup_reverse]
    exact (List.nodup_append.mp hp_nodup).2.1
  have hq_sup_eq : q.support =
      (p₁.reverse.support.map Sum.inl) ++ (Sum.inr () :: (p₂.reverse.support.map Sum.inl)) := by
    change (q₁.append (Walk.cons h_r_u (Walk.cons h_u_rm q₂))).support = _
    simp only [Walk.support_append, Walk.support_cons, List.tail_cons, hq1_sup, hq2_sup]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_sup_eq]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact hnodup1.map Sum.inl_injective
    · refine List.nodup_cons.mpr ⟨?_, hnodup2.map Sum.inl_injective⟩
      intro hmem
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
      cases ha
    · intro a ha b hb heq
      subst heq
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hb with h | hb'
      · cases h
      · obtain ⟨b', hb', hba⟩ := List.mem_map.mp hb'
        cases hba
        rw [Walk.support_reverse, List.mem_reverse] at ha' hb'
        exact hdisj_sup ha' hb'
  have hq_cov : ∀ v : Fin (2 * m) ⊕ Unit, v ∈ q.support := by
    intro v
    rw [hq_sup_eq, List.mem_append, List.mem_cons]
    cases v with
    | inr u => cases u; exact Or.inr (Or.inl rfl)
    | inl z =>
      have hz := (hsup_iff z).mp (hsup_all z)
      rcases hz with h1 | h2
      · left; exact List.mem_map.mpr ⟨z, by rw [Walk.support_reverse, List.mem_reverse]; exact h1, rfl⟩
      · right; right; exact List.mem_map.mpr ⟨z, by rw [Walk.support_reverse, List.mem_reverse]; exact h2, rfl⟩
  have hq_len : q.length + 1 = 2 * m + 1 := by
    have hcard_eq : q.support.toFinset = Finset.univ := by
      ext v; simp [hq_cov v]
    have hlen_sup : q.support.length = q.length + 1 := q.length_support
    have hnodup_card := List.toFinset_card_of_nodup hq_path.support_nodup
    rw [hcard_eq, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hnodup_card
    omega
  have hq_edges : ∀ a b : Fin (2 * m) ⊕ Unit, (waleckiOddPath m hm r).Adj a b → s(a, b) ∈ q.edges := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        obtain ⟨hQ, hne_e⟩ := hab
        have hmem_p := hadj_mem x y hQ
        rw [hp_eq, Walk.edges_append, Walk.edges_append] at hmem_p
        simp only [List.mem_append, SimpleGraph.Adj.toWalk, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hmem_p
        rcases hmem_p with (h1 | h_mid) | h2
        · have h1r : s(x, y) ∈ p₁.reverse.edges := by rw [Walk.edges_reverse, List.mem_reverse]; exact h1
          have hq1m := hq1_edg x y h1r
          simp only [q, Walk.edges_append, List.mem_append]
          exact Or.inl hq1m
        · exfalso
          rw [h_mid] at hne_e
          exact hne_e hsym
        · have h2r : s(x, y) ∈ p₂.reverse.edges := by rw [Walk.edges_reverse, List.mem_reverse]; exact h2
          have hq2m := hq2_edg x y h2r
          simp only [q, Walk.edges_append, List.mem_append]
          exact Or.inr (Or.inr hq2m)
      | inr u =>
        cases u
        simp only [waleckiOddPath] at hab
        simp only [q, q_mid, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
          List.mem_append, List.mem_cons]
        rcases hab with hx | hx
        · have hxeq : x = ⟨r.val, by omega⟩ := Fin.ext hx
          rw [hxeq]; right; left; left; rfl
        · have hxeq : x = ⟨r.val + m, by omega⟩ := Fin.ext hx
          rw [hxeq]; right; left; right; left; exact Sym2.eq_swap
    | inr u =>
      cases b with
      | inl y =>
        cases u
        simp only [waleckiOddPath] at hab
        simp only [q, q_mid, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
          List.mem_append, List.mem_cons]
        rcases hab with hy | hy
        · have hyeq : y = ⟨r.val, by omega⟩ := Fin.ext hy
          rw [hyeq]; right; left; left; exact Sym2.eq_swap
        · have hyeq : y = ⟨r.val + m, by omega⟩ := Fin.ext hy
          rw [hyeq]; right; left; right; left; rfl
      | inr v => exact hab.elim
  have hcard_V : Fintype.card (Fin (2 * m) ⊕ Unit) = 2 * m + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  refine ⟨x', y', hsym, hamiltonianIso hcard_V (by omega) q hq_path hq_len hq_edges,
    hamiltonianIso_zero hcard_V (by omega) q hq_path hq_len hq_edges,
    hamiltonianIso_last hcard_V (by omega) q hq_path hq_len hq_edges⟩

lemma lemma1_all_paths {n k : ℕ} (hk : 1 ≤ k) (D : Fin k → Fin n → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * n)
    (hleaf : ∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (hle : ∀ i j, D i j ≤ 2) :
    ∃ T : Fin k → SimpleGraph (Fin n),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet := by
  have hn2k : 2 * k ≤ n := two_mul_k_le_n D hpos hsum hleaf
  have hleaf_pair : ∀ i : Fin k, ∃ p : Fin n × Fin n,
      p.1 ≠ p.2 ∧ D i p.1 = 1 ∧ D i p.2 = 1 ∧ ∀ j, j ≠ p.1 → j ≠ p.2 → D i j = 2 := fun i => by
    obtain ⟨a, b, hab, ha, hb, hm⟩ := exists_two_leaves_of_le_two (D i) (hpos i) (hsum i) (hle i)
    exact ⟨(a, b), hab, ha, hb, hm⟩
  choose leafP hleaf_spec using hleaf_pair
  let targetEmb : Fin k × Bool ↪ Fin n :=
    ⟨fun p => if p.2 then (leafP p.1).1 else (leafP p.1).2, by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
      dsimp only at heq
      have h1 : D i₁ (if b₁ then (leafP i₁).1 else (leafP i₁).2) = 1 := by
        cases b₁ <;> [exact (hleaf_spec i₁).2.2.1; exact (hleaf_spec i₁).2.1]
      have h2 : D i₂ (if b₂ then (leafP i₂).1 else (leafP i₂).2) = 1 := by
        cases b₂ <;> [exact (hleaf_spec i₂).2.2.1; exact (hleaf_spec i₂).2.1]
      rw [heq] at h1
      have hi : i₁ = i₂ := hleaf _ i₁ i₂ h1 h2
      subst hi
      cases b₁ <;> cases b₂ <;> simp at heq ⊢
      · exact ((hleaf_spec i₁).1 heq.symm).elim
      · exact ((hleaf_spec i₁).1 heq).elim⟩
  by_cases heven : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm : 1 ≤ m := by omega
    have hmk : k ≤ m := by omega
    let srcEmb : Fin k × Bool ↪ Fin (2 * m) :=
      ⟨fun p => if p.2 then ⟨p.1.val, by have := p.1.isLt; omega⟩ else
          ⟨p.1.val + m, by have := p.1.isLt; omega⟩, by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
        have hi1 := i₁.isLt
        have hi2 := i₂.isLt
        cases b₁ <;> cases b₂
        · have hv : i₁.val + m = i₂.val + m := by simpa [Fin.ext_iff] using heq
          exact Prod.ext (Fin.ext (Nat.add_right_cancel hv)) rfl
        · have hv : i₁.val + m = i₂.val := by simpa [Fin.ext_iff] using heq
          omega
        · have hv : i₁.val = i₂.val + m := by simpa [Fin.ext_iff] using heq
          omega
        · have hv : i₁.val = i₂.val := by simpa [Fin.ext_iff] using heq
          exact Prod.ext (Fin.ext hv) rfl⟩
    let σ := equivExtendOfEmbs srcEmb targetEmb
    let T : Fin k → SimpleGraph (Fin (2 * m)) := fun i =>
      (waleckiQ m ⟨i.val, by omega⟩).map σ.toEmbedding
    have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    refine ⟨T, fun i => isCaterpillarV_map (waleckiQ_isCaterpillar hm ⟨i.val, by omega⟩) σ,
      fun i j => ?_, fun i l hil => ?_⟩
    · change degV ((waleckiQ m ⟨i.val, by omega⟩).map σ.toEmbedding) j = D i j
      rw [degV_map_apply]
      by_cases hj1 : j = (leafP i).1
      · rw [hj1]
        have hpre : σ.symm (leafP i).1 = ⟨i.val, by omega⟩ :=
          σ.symm_apply_eq.mpr (equivExtendOfEmbs_apply srcEmb targetEmb (i, true)).symm
        rw [hpre, waleckiQ_deg_start hm ⟨i.val, by omega⟩, (hleaf_spec i).2.1]
      · by_cases hj2 : j = (leafP i).2
        · rw [hj2]
          have hpre : σ.symm (leafP i).2 = ⟨i.val + m, by omega⟩ :=
            σ.symm_apply_eq.mpr (equivExtendOfEmbs_apply srcEmb targetEmb (i, false)).symm
          rw [hpre, waleckiQ_deg_end hm ⟨i.val, by omega⟩, (hleaf_spec i).2.2.1]
        · have hx1 : (σ.symm j).val ≠ i.val := by
            intro h
            have h1 : σ.symm j = ⟨i.val, by omega⟩ := Fin.ext h
            have h2 := equivExtendOfEmbs_apply srcEmb targetEmb (i, true)
            change σ ⟨i.val, by omega⟩ = (leafP i).1 at h2
            rw [← h1, Equiv.apply_symm_apply] at h2
            exact hj1 h2
          have hx2 : (σ.symm j).val ≠ i.val + m := by
            intro h
            have h1 : σ.symm j = ⟨i.val + m, by omega⟩ := Fin.ext h
            have h2 := equivExtendOfEmbs_apply srcEmb targetEmb (i, false)
            change σ ⟨i.val + m, by omega⟩ = (leafP i).2 at h2
            rw [← h1, Equiv.apply_symm_apply] at h2
            exact hj2 h2
          rw [waleckiQ_deg_mid hm ⟨i.val, by omega⟩ (σ.symm j) hx1 hx2,
            (hleaf_spec i).2.2.2 j hj1 hj2]
    · apply disjoint_edgeSet_map σ
      exact waleckiQ_disjoint m (fun heq => hil (Fin.ext (by simpa [Fin.ext_iff] using heq)))
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hm : 1 ≤ m := by omega
    have hmk : k ≤ m := by omega
    let oddIsoSpec := fun r : Fin m => waleckiOddIso m hm r
    choose xEnd yEnd hxy_edge isoOdd hiso0 hisol using oddIsoSpec
    let V' := Fin (2 * m) ⊕ Unit
    let srcEmb : Fin k × Bool ↪ V' :=
      ⟨fun p => if p.2 then Sum.inl (xEnd ⟨p.1.val, by omega⟩) else Sum.inl (yEnd ⟨p.1.val, by omega⟩), by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
        have hxe1 : (xEnd ⟨i₁.val, by omega⟩).val = oddMatchIdx m ⟨i₁.val, by omega⟩ ∨
            (xEnd ⟨i₁.val, by omega⟩).val = oddMatchIdx m ⟨i₁.val, by omega⟩ + m := by
          have hs := hxy_edge ⟨i₁.val, by omega⟩
          dsimp only [oddMatchEdge] at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact congrArg Fin.val h1
        have hxe2 : (xEnd ⟨i₂.val, by omega⟩).val = oddMatchIdx m ⟨i₂.val, by omega⟩ ∨
            (xEnd ⟨i₂.val, by omega⟩).val = oddMatchIdx m ⟨i₂.val, by omega⟩ + m := by
          have hs := hxy_edge ⟨i₂.val, by omega⟩
          dsimp only [oddMatchEdge] at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact congrArg Fin.val h1
        have hye1 : (yEnd ⟨i₁.val, by omega⟩).val = oddMatchIdx m ⟨i₁.val, by omega⟩ ∨
            (yEnd ⟨i₁.val, by omega⟩).val = oddMatchIdx m ⟨i₁.val, by omega⟩ + m := by
          have hs := hxy_edge ⟨i₁.val, by omega⟩
          dsimp only [oddMatchEdge] at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [right; left] <;> exact congrArg Fin.val h2
        have hye2 : (yEnd ⟨i₂.val, by omega⟩).val = oddMatchIdx m ⟨i₂.val, by omega⟩ ∨
            (yEnd ⟨i₂.val, by omega⟩).val = oddMatchIdx m ⟨i₂.val, by omega⟩ + m := by
          have hs := hxy_edge ⟨i₂.val, by omega⟩
          dsimp only [oddMatchEdge] at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [right; left] <;> exact congrArg Fin.val h2
        have hxy1 : xEnd ⟨i₁.val, by omega⟩ ≠ yEnd ⟨i₁.val, by omega⟩ := by
          intro h
          have hs := hxy_edge ⟨i₁.val, by omega⟩
          dsimp only [oddMatchEdge] at hs
          rw [h, Sym2.eq_iff] at hs
          rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            have := congrArg Fin.val (ha.symm.trans hb) <;> dsimp at this <;> omega
        cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt hm ⟨i₁.val, by omega⟩
          have h2 := oddMatchIdx_lt hm ⟨i₂.val, by omega⟩
          have hidx : oddMatchIdx m ⟨i₁.val, by omega⟩ = oddMatchIdx m ⟨i₂.val, by omega⟩ := by omega
          have hr := oddMatchIdx_inj hm hidx
          exact Prod.ext (Fin.ext (by simpa [Fin.ext_iff] using hr)) rfl
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt hm ⟨i₁.val, by omega⟩
          have h2 := oddMatchIdx_lt hm ⟨i₂.val, by omega⟩
          have hidx : oddMatchIdx m ⟨i₁.val, by omega⟩ = oddMatchIdx m ⟨i₂.val, by omega⟩ := by omega
          have hr := oddMatchIdx_inj hm hidx
          have hi : i₁ = i₂ := Fin.ext (by simpa [Fin.ext_iff] using hr)
          subst hi
          exact (hxy1 heq'.symm).elim
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt hm ⟨i₁.val, by omega⟩
          have h2 := oddMatchIdx_lt hm ⟨i₂.val, by omega⟩
          have hidx : oddMatchIdx m ⟨i₁.val, by omega⟩ = oddMatchIdx m ⟨i₂.val, by omega⟩ := by omega
          have hr := oddMatchIdx_inj hm hidx
          have hi : i₁ = i₂ := Fin.ext (by simpa [Fin.ext_iff] using hr)
          subst hi
          exact (hxy1 heq').elim
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt hm ⟨i₁.val, by omega⟩
          have h2 := oddMatchIdx_lt hm ⟨i₂.val, by omega⟩
          have hidx : oddMatchIdx m ⟨i₁.val, by omega⟩ = oddMatchIdx m ⟨i₂.val, by omega⟩ := by omega
          have hr := oddMatchIdx_inj hm hidx
          exact Prod.ext (Fin.ext (by simpa [Fin.ext_iff] using hr)) rfl⟩
    let vEquiv : V' ≃ Fin (2 * m + 1) := sumUnitEquiv (2 * m)
    have hcard_V' : Fintype.card V' = 2 * m + 1 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    let srcEmbFin : Fin k × Bool ↪ Fin (2 * m + 1) := Function.Embedding.trans srcEmb vEquiv.toEmbedding
    let σ := equivExtendOfEmbs srcEmbFin targetEmb
    let τ : V' ≃ Fin (2 * m + 1) := vEquiv.trans σ
    let T : Fin k → SimpleGraph (Fin (2 * m + 1)) := fun i =>
      (waleckiOddPath m hm ⟨i.val, by omega⟩).map τ.toEmbedding
    have : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, by omega⟩⟩
    have : Nonempty V' := ⟨Sum.inr ()⟩
    refine ⟨T, fun i => isCaterpillarV_map
        (isCaterpillarV_of_iso (isoOdd ⟨i.val, by omega⟩)
          (pathGraph_isCaterpillar (2 * m + 1) (by omega))) τ,
      fun i j => ?_, fun i l hil => ?_⟩
    · change degV ((waleckiOddPath m hm ⟨i.val, by omega⟩).map τ.toEmbedding) j = D i j
      rw [degV_map_apply]
      by_cases hj1 : j = (leafP i).1
      · rw [hj1]
        have hτ : τ (Sum.inl (xEnd ⟨i.val, by omega⟩)) = (leafP i).1 := by
          dsimp only [τ, Equiv.trans_apply]
          exact equivExtendOfEmbs_apply srcEmbFin targetEmb (i, true)
        have hpre : τ.symm (leafP i).1 = Sum.inl (xEnd ⟨i.val, by omega⟩) :=
          τ.symm_apply_eq.mpr hτ.symm
        rw [hpre, ← hiso0 ⟨i.val, by omega⟩, degV_of_iso,
          pathGraph_deg_zero (2 * m + 1) (by omega), (hleaf_spec i).2.1]
      · by_cases hj2 : j = (leafP i).2
        · rw [hj2]
          have hτ : τ (Sum.inl (yEnd ⟨i.val, by omega⟩)) = (leafP i).2 := by
            dsimp only [τ, Equiv.trans_apply]
            exact equivExtendOfEmbs_apply srcEmbFin targetEmb (i, false)
          have hpre : τ.symm (leafP i).2 = Sum.inl (yEnd ⟨i.val, by omega⟩) :=
            τ.symm_apply_eq.mpr hτ.symm
          have hlast : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m + 1 - 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [hpre, ← hisol ⟨i.val, by omega⟩, degV_of_iso, hlast,
            pathGraph_deg_last (2 * m + 1) (by omega), (hleaf_spec i).2.2.1]
        · let r : Fin m := ⟨i.val, by omega⟩
          set t := (isoOdd r).symm (τ.symm j)
          have hxt : τ.symm j = isoOdd r t := ((isoOdd r).apply_symm_apply (τ.symm j)).symm
          rw [hxt, degV_of_iso]
          have ht_lt : t.val < 2 * m + 1 := t.isLt
          have ht0 : 0 < t.val := by
            by_contra h0
            have htv : t.val = 0 := Nat.eq_zero_of_not_pos h0
            have hteq : t = ⟨0, by omega⟩ := Fin.ext htv
            rw [hteq, hiso0 r] at hxt
            have hτ : τ (Sum.inl (xEnd r)) = (leafP i).1 := by
              dsimp only [τ, Equiv.trans_apply]
              exact equivExtendOfEmbs_apply srcEmbFin targetEmb (i, true)
            have hj_eq : j = (leafP i).1 := by
              rw [← τ.apply_symm_apply j, hxt, hτ]
            exact hj1 hj_eq
          have htl : t.val + 1 < 2 * m + 1 := by
            by_contra h0
            have htv : t.val = 2 * m := by
              have hge : 2 * m + 1 ≤ t.val + 1 := Nat.not_lt.mp h0
              omega
            have hteq : t = ⟨2 * m, by omega⟩ := Fin.ext htv
            rw [hteq, hisol r] at hxt
            have hτ : τ (Sum.inl (yEnd r)) = (leafP i).2 := by
              dsimp only [τ, Equiv.trans_apply]
              exact equivExtendOfEmbs_apply srcEmbFin targetEmb (i, false)
            have hj_eq : j = (leafP i).2 := by
              rw [← τ.apply_symm_apply j, hxt, hτ]
            exact hj2 hj_eq
          rw [pathGraph_deg_mid (2 * m + 1) t ht0 htl, (hleaf_spec i).2.2.2 j hj1 hj2]
    · apply disjoint_edgeSet_map τ
      exact waleckiOddPath_disjoint m hm (fun heq => hil (Fin.ext (by simpa [Fin.ext_iff] using heq)))

end WaleckiBase

section SumLifting

def inlEmb {α β : Type*} : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩

lemma sym2Map_inl_ne_inr {V : Type*} (e : Sym2 V) (z : V ⊕ Unit) :
    inlEmb.sym2Map e ≠ s(Sum.inr (), z) := by
  intro heq
  have hmem : Sum.inr () ∈ inlEmb.sym2Map e := heq ▸ Sym2.mem_mk_left _ _
  simp only [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hmem
  obtain ⟨_, _, hc⟩ := hmem
  cases hc

lemma sym2Map_inl_ne_inr_unit {V : Type*} (e : Sym2 V) (u v : Unit) :
    inlEmb.sym2Map e ≠ s(Sum.inr u, Sum.inr v) := by
  intro heq
  have hmem : Sum.inr u ∈ inlEmb.sym2Map e := heq ▸ Sym2.mem_mk_left _ _
  simp only [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hmem
  obtain ⟨_, _, hc⟩ := hmem
  cases hc

lemma sym2_inl_ne_inr {V : Type*} (x y : V) (z : V ⊕ Unit) :
    s(Sum.inl x, Sum.inl y) ≠ s(Sum.inr (), z) :=
  sym2Map_inl_ne_inr s(x, y) z

def attachLeafSum {V : Type*} (T' : SimpleGraph V) (w : V) : SimpleGraph (V ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => T'.Adj x y
    | Sum.inl x, Sum.inr _ => x = w
    | Sum.inr _, Sum.inl y => y = w
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact T'.loopless.irrefl _ h
    · exact h⟩

lemma attachLeafSum_edgeSet {V : Type*} (T' : SimpleGraph V) (w : V) :
    (attachLeafSum T' w).edgeSet ⊆ (inlEmb.sym2Map '' T'.edgeSet) ∪ {s(Sum.inr (), Sum.inl w)} := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      left
      exact ⟨s(x, y), he, rfl⟩
    | inr u =>
      cases u
      right
      have hxw : x = w := he
      rw [hxw, Sym2.eq_swap]
      rfl
  | inr u =>
    cases b with
    | inl y =>
      cases u
      right
      have hyw : y = w := he
      rw [hyw]
      rfl
    | inr v => exact he.elim

lemma attachLeafSum_deg_inr {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) (w : V) :
    degV (attachLeafSum T' w) (Sum.inr ()) = 1 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (attachLeafSum T' w).neighborFinset (Sum.inr ()) = {Sum.inl w} := by
    ext z
    rw [mem_neighborFinset]
    cases z with
    | inl y => simp [attachLeafSum]
    | inr u => cases u; simp [attachLeafSum]
  rw [h, Finset.card_singleton]

lemma attachLeafSum_deg_inl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) (w : V) :
    degV (attachLeafSum T' w) (Sum.inl w) = degV T' w + 1 := by
  classical
  rw [degV_eq_degree, degV_eq_degree, SimpleGraph.degree, SimpleGraph.degree]
  have h : (attachLeafSum T' w).neighborFinset (Sum.inl w) =
      insert (Sum.inr ()) ((T'.neighborFinset w).image Sum.inl) := by
    ext z
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    cases z with
    | inl y =>
      simp only [attachLeafSum, mem_neighborFinset, Sum.inl.injEq, exists_eq_right, false_or,
        reduceCtorEq]
    | inr u =>
      cases u
      simp only [attachLeafSum, true_or, reduceCtorEq]
  have hnot : Sum.inr () ∉ (T'.neighborFinset w).image Sum.inl := by
    rw [Finset.mem_image]
    rintro ⟨y, _, hy⟩
    cases hy
  rw [h, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective]

lemma attachLeafSum_deg_inl_ne {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) (w x : V) (hxw : x ≠ w) :
    degV (attachLeafSum T' w) (Sum.inl x) = degV T' x := by
  classical
  rw [degV_eq_degree, degV_eq_degree, SimpleGraph.degree, SimpleGraph.degree]
  have h : (attachLeafSum T' w).neighborFinset (Sum.inl x) = (T'.neighborFinset x).image Sum.inl := by
    ext z
    rw [mem_neighborFinset, Finset.mem_image]
    cases z with
    | inl y => simp [attachLeafSum]
    | inr u => cases u; simp [attachLeafSum, hxw]
  rw [h, Finset.card_image_of_injective _ Sum.inl_injective]

lemma attachLeafSum_isCaterpillar {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) (hcat : IsCaterpillarV T') (w : V) (hw : 2 ≤ degV T' w) :
    IsCaterpillarV (attachLeafSum T' w) := by
  classical
  obtain ⟨htree, u₀, w₀, p₀, hp₀, hcov⟩ := hcat
  have : Nonempty V := ⟨w⟩
  have : Nonempty (V ⊕ Unit) := ⟨Sum.inr ()⟩
  let G := attachLeafSum T' w
  have hG_vw : G.Adj (Sum.inr ()) (Sum.inl w) := rfl
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach : ∀ z : V ⊕ Unit, G.Reachable z (Sum.inr ()) := by
      intro z
      cases z with
      | inr u => cases u; exact SimpleGraph.Reachable.refl _
      | inl x =>
        obtain ⟨q⟩ := htree.connected x w
        let hom : T' →g G := ⟨Sum.inl, fun hadj => hadj⟩
        exact (q.map hom).reachable.trans hG_vw.symm.reachable
    exact (hreach a).trans (hreach b).symm
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (V ⊕ Unit) := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_eq_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_unit]
    have himg : G.edgeFinset =
        insert s(Sum.inr (), Sum.inl w) (T'.edgeFinset.image inlEmb.sym2Map) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_image]
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          constructor
          · intro h; right; exact ⟨s(x, y), h, rfl⟩
          · rintro (heq | ⟨e', he', heq⟩)
            · exact (sym2_inl_ne_inr x y (Sum.inl w) heq).elim
            · induction e' using Sym2.ind with | _ x' y' =>
              change s(Sum.inl x', Sum.inl y') = s(Sum.inl x, Sum.inl y) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2]; exact he'
              · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2]; exact he'.symm
        | inr u =>
          cases u
          constructor
          · intro h; left; have : x = w := h; rw [this, Sym2.eq_swap]
          · rintro (heq | ⟨e', _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · cases h1
              · exact Sum.inl.inj h1
            · exact (sym2Map_inl_ne_inr e' (Sum.inl x) (heq.trans Sym2.eq_swap)).elim
      | inr u =>
        cases b with
        | inl y =>
          cases u
          constructor
          · intro h; left; have : y = w := h; rw [this]
          · rintro (heq | ⟨e', _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Sum.inl.inj h2
              · cases h1
            · exact (sym2Map_inl_ne_inr e' (Sum.inl y) heq).elim
        | inr v =>
          constructor
          · intro h; exact h.elim
          · rintro (heq | ⟨e', _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · cases h2
              · cases h1
            · exact (sym2Map_inl_ne_inr_unit e' u v heq).elim
    have hnot : s(Sum.inr (), Sum.inl w) ∉ T'.edgeFinset.image inlEmb.sym2Map := by
      rw [Finset.mem_image]
      rintro ⟨e', _, heq⟩
      exact sym2Map_inl_ne_inr e' (Sum.inl w) heq
    have ht := htree.card_edgeFinset
    rw [himg, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ inlEmb.sym2Map.injective]
    omega
  have htreeG : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  let hom : T' →g G := ⟨Sum.inl, fun hadj => hadj⟩
  refine ⟨htreeG, Sum.inl u₀, Sum.inl w₀, p₀.map hom, hp₀.map Sum.inl_injective, fun z hz => ?_⟩
  cases z with
  | inr u =>
    cases u
    rw [attachLeafSum_deg_inr] at hz
    omega
  | inl x =>
    have hx : 2 ≤ degV T' x := by
      by_cases hxw : x = w
      · rw [hxw]; exact hw
      · rwa [← attachLeafSum_deg_inl_ne T' w x hxw]
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨x, hcov x hx, rfl⟩

def subdivideEdgeSum {V : Type*} (T' : SimpleGraph V) (x₀ y₀ : V) : SimpleGraph (V ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => T'.Adj x y ∧ s(x, y) ≠ s(x₀, y₀)
    | Sum.inl x, Sum.inr _ => x = x₀ ∨ x = y₀
    | Sum.inr _, Sum.inl y => y = x₀ ∨ y = y₀
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact T'.loopless.irrefl _ h.1
    · exact h⟩

lemma subdivideEdgeSum_edgeSet {V : Type*} (T' : SimpleGraph V) (x₀ y₀ : V) :
    (subdivideEdgeSum T' x₀ y₀).edgeSet ⊆
      (inlEmb.sym2Map '' T'.edgeSet) ∪ {s(Sum.inr (), Sum.inl x₀), s(Sum.inr (), Sum.inl y₀)} := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      left
      exact ⟨s(x, y), he.1, rfl⟩
    | inr u =>
      cases u
      right
      rcases he with rfl | rfl
      · left; exact Sym2.eq_swap
      · right; exact Sym2.eq_swap
  | inr u =>
    cases b with
    | inl y =>
      cases u
      right
      rcases he with rfl | rfl
      · left; rfl
      · right; rfl
    | inr v => exact he.elim

lemma subdivideEdgeSum_deg_inr {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) {x₀ y₀ : V} (hne : x₀ ≠ y₀) :
    degV (subdivideEdgeSum T' x₀ y₀) (Sum.inr ()) = 2 := by
  classical
  rw [degV_eq_degree, SimpleGraph.degree]
  have h : (subdivideEdgeSum T' x₀ y₀).neighborFinset (Sum.inr ()) = {Sum.inl x₀, Sum.inl y₀} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases z with
    | inl y => simp [subdivideEdgeSum]
    | inr u => cases u; simp [subdivideEdgeSum]
  have hne' : (Sum.inl x₀ : V ⊕ Unit) ≠ Sum.inl y₀ := fun h => hne (Sum.inl.inj h)
  rw [h, Finset.card_pair hne']

lemma subdivideEdgeSum_deg_inl {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) {x₀ y₀ : V} (hadj : T'.Adj x₀ y₀) (z : V) :
    degV (subdivideEdgeSum T' x₀ y₀) (Sum.inl z) = degV T' z := by
  classical
  rw [degV_eq_degree, degV_eq_degree, SimpleGraph.degree, SimpleGraph.degree]
  have hxy : x₀ ≠ y₀ := hadj.ne
  by_cases hzx : z = x₀
  · rw [hzx]
    have h : (subdivideEdgeSum T' x₀ y₀).neighborFinset (Sum.inl x₀) =
        insert (Sum.inr ()) (((T'.neighborFinset x₀).erase y₀).image Sum.inl) := by
      ext u
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      cases u with
      | inl w =>
        simp only [subdivideEdgeSum, Finset.mem_erase, mem_neighborFinset, Sum.inl.injEq,
          reduceCtorEq, false_or]
        constructor
        · rintro ⟨hw, hne⟩
          refine ⟨w, ⟨fun hy => hne (by rw [hy]), hw⟩, rfl⟩
        · rintro ⟨w', ⟨hw', hwT⟩, rfl⟩
          refine ⟨hwT, fun heq => ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw' h2
          · exact hxy h1
      | inr u =>
        cases u
        simp [subdivideEdgeSum]
    have hnot : Sum.inr () ∉ ((T'.neighborFinset x₀).erase y₀).image Sum.inl := by
      rw [Finset.mem_image]
      rintro ⟨w, _, hw⟩
      cases hw
    have hy_in : y₀ ∈ T'.neighborFinset x₀ := (T'.mem_neighborFinset x₀ y₀).mpr hadj
    rw [h, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem hy_in]
    have hpos : 1 ≤ (T'.neighborFinset x₀).card := Finset.card_pos.mpr ⟨y₀, hy_in⟩
    omega
  · by_cases hzy : z = y₀
    · rw [hzy]
      have h : (subdivideEdgeSum T' x₀ y₀).neighborFinset (Sum.inl y₀) =
          insert (Sum.inr ()) (((T'.neighborFinset y₀).erase x₀).image Sum.inl) := by
        ext u
        rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
        cases u with
        | inl w =>
          simp only [subdivideEdgeSum, Finset.mem_erase, mem_neighborFinset, Sum.inl.injEq,
            reduceCtorEq, false_or]
          constructor
          · rintro ⟨hw, hne⟩
            refine ⟨w, ⟨fun hx => hne (by rw [hx, Sym2.eq_swap]), hw⟩, rfl⟩
          · rintro ⟨w', ⟨hw', hwT⟩, rfl⟩
            refine ⟨hwT, fun heq => ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hxy h1.symm
            · exact hw' h2
        | inr u =>
          cases u
          simp [subdivideEdgeSum]
      have hnot : Sum.inr () ∉ ((T'.neighborFinset y₀).erase x₀).image Sum.inl := by
        rw [Finset.mem_image]
        rintro ⟨w, _, hw⟩
        cases hw
      have hx_in : x₀ ∈ T'.neighborFinset y₀ := (T'.mem_neighborFinset y₀ x₀).mpr hadj.symm
      rw [h, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_erase_of_mem hx_in]
      have hpos : 1 ≤ (T'.neighborFinset y₀).card := Finset.card_pos.mpr ⟨x₀, hx_in⟩
      omega
    · have h : (subdivideEdgeSum T' x₀ y₀).neighborFinset (Sum.inl z) =
          (T'.neighborFinset z).image Sum.inl := by
        ext u
        rw [mem_neighborFinset, Finset.mem_image]
        cases u with
        | inl w =>
          simp only [subdivideEdgeSum, mem_neighborFinset, Sum.inl.injEq]
          constructor
          · rintro ⟨hw, _⟩; exact ⟨w, hw, rfl⟩
          · rintro ⟨w', hw', rfl⟩
            refine ⟨hw', fun heq => ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hzx h1; exact hzy h1]
        | inr u =>
          cases u
          simp [subdivideEdgeSum, hzx, hzy]
      rw [h, Finset.card_image_of_injective _ Sum.inl_injective]

lemma walk_reachable_subdivide_sum {V : Type*} {T' : SimpleGraph V} {x₀ y₀ : V} :
    ∀ {a b : V}, T'.Walk a b → b = x₀ →
      (subdivideEdgeSum T' x₀ y₀).Reachable (Sum.inl a) (Sum.inr ()) := by
  intro a b q hb
  let G := subdivideEdgeSum T' x₀ y₀
  have hgx : G.Adj (Sum.inl x₀) (Sum.inr ()) := Or.inl rfl
  have hgy : G.Adj (Sum.inl y₀) (Sum.inr ()) := Or.inr rfl
  induction q with
  | nil => subst hb; exact hgx.reachable
  | @cons a c _ hadj tail ih =>
    by_cases he : s(a, c) = s(x₀, y₀)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hgx.reachable
      · exact hgy.reachable
    · have hadjG : G.Adj (Sum.inl a) (Sum.inl c) := ⟨hadj, he⟩
      exact hadjG.reachable.trans (ih hb)

lemma caterpillar_subdivide_edge_sum {V : Type*} [Fintype V] [DecidableEq V]
    (T' : SimpleGraph V) (hcat : IsCaterpillarV T')
    {α β : V} (p : T'.Walk α β) (hp : p.IsPath)
    (hcov : ∀ z, 2 ≤ degV T' z → z ∈ p.support)
    {x₀ y₀ : V} (hedge : s(x₀, y₀) ∈ p.edges) :
    IsCaterpillarV (subdivideEdgeSum T' x₀ y₀) := by
  classical
  obtain ⟨htree, _, _, _, _, _⟩ := hcat
  have hadj_xy0 : T'.Adj x₀ y₀ := p.adj_of_mem_edges hedge
  have hne_xy0 : x₀ ≠ y₀ := hadj_xy0.ne
  obtain ⟨x, y, hxy, p₁, p₂, hsym, hp_eq, hnot1, hnot2, hdisj_sup, hsup_iff⟩ :=
    subwalk_edge_split p hp hedge
  let G := subdivideEdgeSum T' x₀ y₀
  have : Nonempty V := ⟨x₀⟩
  have : Nonempty (V ⊕ Unit) := ⟨Sum.inr ()⟩
  have hGx : G.Adj (Sum.inl x) (Sum.inr ()) := by
    change x = x₀ ∨ x = y₀
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hGy : G.Adj (Sum.inr ()) (Sum.inl y) := by
    change y = x₀ ∨ y = y₀
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach : ∀ z : V ⊕ Unit, G.Reachable z (Sum.inr ()) := by
      intro z
      cases z with
      | inr u => cases u; exact SimpleGraph.Reachable.refl _
      | inl z' =>
        obtain ⟨q⟩ := htree.connected z' x₀
        exact walk_reachable_subdivide_sum q rfl
    exact (hreach a).trans (hreach b).symm
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (V ⊕ Unit) := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_eq_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_unit]
    have himg : G.edgeFinset =
        insert s(Sum.inr (), Sum.inl x₀) (insert s(Sum.inr (), Sum.inl y₀)
          ((T'.edgeFinset.erase s(x₀, y₀)).image inlEmb.sym2Map)) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          constructor
          · intro ⟨hT, hne⟩
            right; right; exact ⟨s(u, v), ⟨hne, hT⟩, rfl⟩
          · rintro (heq | heq | ⟨e', ⟨hne, heT⟩, heq⟩)
            · exact (sym2_inl_ne_inr u v (Sum.inl x₀) heq).elim
            · exact (sym2_inl_ne_inr u v (Sum.inl y₀) heq).elim
            · induction e' using Sym2.ind with | _ u' v' =>
              change s(Sum.inl u', Sum.inl v') = s(Sum.inl u, Sum.inl v) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2]; exact ⟨heT, hne⟩
              · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2]; exact ⟨heT.symm, by rwa [Sym2.eq_swap]⟩
        | inr w =>
          cases w
          constructor
          · rintro (rfl | rfl)
            · left; exact Sym2.eq_swap
            · right; left; exact Sym2.eq_swap
          · rintro (heq | heq | ⟨e', _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · cases h1
              · exact Or.inl (Sum.inl.inj h1)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · cases h1
              · exact Or.inr (Sum.inl.inj h1)
            · exact (sym2Map_inl_ne_inr e' (Sum.inl u) (heq.trans Sym2.eq_swap)).elim
      | inr w =>
        cases b with
        | inl v =>
          cases w
          constructor
          · rintro (rfl | rfl)
            · left; rfl
            · right; left; rfl
          · rintro (heq | heq | ⟨e', _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inl (Sum.inl.inj h2)
              · cases h1
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inr (Sum.inl.inj h2)
              · cases h1
            · exact (sym2Map_inl_ne_inr e' (Sum.inl v) heq).elim
        | inr w' =>
          constructor
          · intro h; exact h.elim
          · rintro (heq | heq | ⟨e', _, heq⟩)
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
            · exact (sym2Map_inl_ne_inr_unit e' w w' heq).elim
    have hnot_y : s(Sum.inr (), Sum.inl y₀) ∉
        (T'.edgeFinset.erase s(x₀, y₀)).image inlEmb.sym2Map := by
      rw [Finset.mem_image]
      rintro ⟨e', _, heq⟩
      exact sym2Map_inl_ne_inr e' (Sum.inl y₀) heq
    have hnot_x : s(Sum.inr (), Sum.inl x₀) ∉
        insert s(Sum.inr (), Sum.inl y₀)
          ((T'.edgeFinset.erase s(x₀, y₀)).image inlEmb.sym2Map) := by
      rw [Finset.mem_insert]
      rintro (heq | hm)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne_xy0 (Sum.inl.inj h2)
        · cases h1
      · rw [Finset.mem_image] at hm
        obtain ⟨e', _, heq⟩ := hm
        exact sym2Map_inl_ne_inr e' (Sum.inl x₀) heq
    have hex_mem : s(x₀, y₀) ∈ T'.edgeFinset := T'.mem_edgeFinset.mpr hadj_xy0
    have ht := htree.card_edgeFinset
    have hcard_V2 : 2 ≤ Fintype.card V := by
      have : ({x₀, y₀} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [Finset.card_pair hne_xy0] at this
    rw [himg, Finset.card_insert_of_notMem hnot_x, Finset.card_insert_of_notMem hnot_y,
      Finset.card_image_of_injective _ inlEmb.sym2Map.injective,
      Finset.card_erase_of_mem hex_mem]
    omega
  have htreeG : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have h_lift_adj : ∀ u v : V, T'.Adj u v → s(u, v) ≠ s(x₀, y₀) →
      G.Adj (Sum.inl u) (Sum.inl v) := fun u v huv hne => ⟨huv, hne⟩
  have hnot1' : s(x₀, y₀) ∉ p₁.edges := by rwa [← hsym]
  have hnot2' : s(x₀, y₀) ∉ p₂.edges := by rwa [← hsym]
  obtain ⟨q₁, hq1_sup, _⟩ := walk_lift_avoiding Sum.inl s(x₀, y₀) h_lift_adj p₁ hnot1'
  obtain ⟨q₂, hq2_sup, _⟩ := walk_lift_avoiding Sum.inl s(x₀, y₀) h_lift_adj p₂ hnot2'
  let q : G.Walk (Sum.inl α) (Sum.inl β) := q₁.append (Walk.cons hGx (Walk.cons hGy q₂))
  have hp_nodup : (p₁.support ++ p₂.support).Nodup := by
    have := hp.support_nodup
    rw [hp_eq] at this
    have hsup_eq : ((p₁.append hxy.toWalk).append p₂).support = p₁.support ++ p₂.support := by
      rw [Walk.support_append, Walk.support_append]
      cases p₂ with | nil => simp | cons _ _ => simp
    rwa [hsup_eq] at this
  have hq_sup_eq : q.support =
      (p₁.support.map Sum.inl) ++ (Sum.inr () :: (p₂.support.map Sum.inl)) := by
    change (q₁.append (Walk.cons hGx (Walk.cons hGy q₂))).support = _
    simp only [Walk.support_append, Walk.support_cons, List.tail_cons, hq1_sup, hq2_sup]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_sup_eq]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact (List.nodup_append.mp hp_nodup).1.map Sum.inl_injective
    · refine List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hp_nodup).2.1.map Sum.inl_injective⟩
      intro hmem
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
      cases ha
    · intro a ha b hb heq
      subst heq
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hb with h | hb'
      · cases h
      · obtain ⟨b', hb', hba⟩ := List.mem_map.mp hb'
        cases hba
        exact hdisj_sup ha' hb'
  refine ⟨htreeG, Sum.inl α, Sum.inl β, q, hq_path, fun z hz => ?_⟩
  rw [hq_sup_eq, List.mem_append, List.mem_cons]
  cases z with
  | inr u => cases u; exact Or.inr (Or.inl rfl)
  | inl z' =>
    rw [subdivideEdgeSum_deg_inl T' hadj_xy0 z'] at hz
    rcases (hsup_iff z').mp (hcov z' hz) with h1 | h2
    · exact Or.inl (List.mem_map.mpr ⟨z', h1, rfl⟩)
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨z', h2, rfl⟩))

end SumLifting

section Canonical2k1

lemma waleckiQ_hamiltonian (m : ℕ) (hm : 1 ≤ m) (r : Fin m) :
    ∃ p : (waleckiQ m r).Walk ⟨r.val, by omega⟩ ⟨r.val + m, by omega⟩,
      p.IsPath ∧ (∀ z : Fin (2 * m), z ∈ p.support) ∧
      ∀ a b : Fin (2 * m), (waleckiQ m r).Adj a b → s(a, b) ∈ p.edges := by
  let iso := waleckiIso m hm r
  let p0 := pathGraphWalk (2 * m) (by omega) (2 * m - 1) (by omega)
  let hom : pathGraph (2 * m) →g waleckiQ m r := iso.toHom
  let p : (waleckiQ m r).Walk ⟨r.val, by omega⟩ ⟨r.val + m, by omega⟩ :=
    (p0.map hom).copy (waleckiIso_zero hm r) (waleckiIso_last hm r)
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [Walk.isPath_copy]
    exact (pathGraphWalk_isPath (2 * m) (by omega) (2 * m - 1) (by omega)).map iso.injective
  · intro z
    have hz0 : iso.symm z ∈ p0.support :=
      pathGraphWalk_mem_support (2 * m) (by omega) (2 * m - 1) (by omega) (iso.symm z) (by omega)
    have hz1 : hom (iso.symm z) ∈ (p0.map hom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨iso.symm z, hz0, rfl⟩
    have hhz : hom (iso.symm z) = z := iso.apply_symm_apply z
    rw [hhz] at hz1
    simpa [p] using hz1
  · intro a b hab
    let a0 := iso.symm a
    let b0 := iso.symm b
    have hab0 : (pathGraph (2 * m)).Adj a0 b0 := iso.symm.map_rel_iff.mpr hab
    have hm0 := pathGraphWalk_adj_mem_edges (2 * m) (by omega) (2 * m - 1) (by omega) a0 b0 hab0
      (by omega) (by omega)
    have hmap : s(hom a0, hom b0) ∈ (p0.map hom).edges := by
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(a0, b0), hm0, rfl⟩
    have ha0 : hom a0 = a := iso.apply_symm_apply a
    have hb0 : hom b0 = b := iso.apply_symm_apply b
    rw [ha0, hb0] at hmap
    simpa [p] using hmap

def type2Graph (k : ℕ) (hk : 2 ≤ k) (r : Fin k) : SimpleGraph (Fin (2 * k) ⊕ Unit) :=
  if r.val = 0 then
    attachLeafSum (waleckiQ k ⟨0, by omega⟩) ⟨(k + 1) / 2, by omega⟩
  else
    subdivideEdgeSum (waleckiQ k r)
      ⟨oddMatchIdx k r, by have := oddMatchIdx_lt (by omega : 1 ≤ k) r; omega⟩
      ⟨oddMatchIdx k r + k, by have := oddMatchIdx_lt (by omega : 1 ≤ k) r; omega⟩

def canonicalGraph (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (r : Fin k) :
    SimpleGraph (Fin (2 * k) ⊕ Unit) :=
  if isType2 then type2Graph k hk r else waleckiOddPath k (by omega) r

def canonicalBackbone (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (r : Fin k) :
    SimpleGraph (Fin (2 * k) ⊕ Unit) :=
  if isType2 then
    if r.val = 0 then (waleckiQ k ⟨0, by omega⟩).map inlEmb else type2Graph k hk r
  else waleckiOddPath k (by omega) r

lemma type2Graph_isCaterpillar (k : ℕ) (hk : 2 ≤ k) (r : Fin k) :
    IsCaterpillarV (type2Graph k hk r) := by
  dsimp only [type2Graph]
  split_ifs with hr
  · have hs1 : ((k + 1) / 2 : ℕ) ≠ (⟨0, by omega⟩ : Fin k).val := by dsimp; omega
    have hs2 : ((k + 1) / 2 : ℕ) ≠ (⟨0, by omega⟩ : Fin k).val + k := by dsimp; omega
    have hw : 2 ≤ degV (waleckiQ k ⟨0, by omega⟩) ⟨(k + 1) / 2, by omega⟩ := by
      rw [waleckiQ_deg_mid (by omega) ⟨0, by omega⟩ ⟨(k + 1) / 2, by omega⟩ hs1 hs2]
    exact attachLeafSum_isCaterpillar (waleckiQ k ⟨0, by omega⟩)
      (waleckiQ_isCaterpillar (by omega) ⟨0, by omega⟩) ⟨(k + 1) / 2, by omega⟩ hw
  · obtain ⟨p, hp_path, hp_cov, hp_edges⟩ := waleckiQ_hamiltonian k (by omega) r
    have hedge : oddMatchEdge k (by omega) r ∈ p.edges :=
      hp_edges _ _ (waleckiQ_adj_oddMatchEdge (by omega) r)
    exact caterpillar_subdivide_edge_sum (waleckiQ k r) (waleckiQ_isCaterpillar (by omega) r)
      p hp_path (fun z _ => hp_cov z) hedge

lemma type2Graph_disjoint (k : ℕ) (hk : 2 ≤ k) {r₁ r₂ : Fin k} (hr : r₁ ≠ r₂) :
    Disjoint (type2Graph k hk r₁).edgeSet (type2Graph k hk r₂).edgeSet := by
  have h01 : ∀ r : Fin k, r.val ≠ 0 →
      Disjoint (attachLeafSum (waleckiQ k ⟨0, by omega⟩) ⟨(k + 1) / 2, by omega⟩).edgeSet
        (subdivideEdgeSum (waleckiQ k r)
          ⟨oddMatchIdx k r, by have := oddMatchIdx_lt (by omega : 1 ≤ k) r; omega⟩
          ⟨oddMatchIdx k r + k, by have := oddMatchIdx_lt (by omega : 1 ≤ k) r; omega⟩).edgeSet := by
    intro r hr0
    have hne_0 : (⟨0, by omega⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    rw [Set.disjoint_left]
    intro e he1 he2
    have h1 := attachLeafSum_edgeSet _ _ he1
    have h2 := subdivideEdgeSum_edgeSet _ _ _ he2
    rcases h1 with ⟨e1, he1', rfl⟩ | hs1 <;> rcases h2 with ⟨e2, he2', heq2⟩ | hs2
    · have hinj : e2 = e1 := inlEmb.sym2Map.injective heq2
      exact (Set.disjoint_left.mp (waleckiQ_disjoint k hne_0)) he1' (hinj ▸ he2')
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
      rcases hs2 with h | h
      · exact sym2Map_inl_ne_inr e1 _ h
      · exact sym2Map_inl_ne_inr e1 _ h
    · rw [Set.mem_singleton_iff] at hs1
      rw [hs1] at heq2
      exact sym2Map_inl_ne_inr e2 _ heq2
    · rw [Set.mem_singleton_iff] at hs1
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
      rw [hs1] at hs2
      rcases hs2 with heq | heq
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val (Sum.inl.inj h2)
          dsimp at hv
          have h0_idx : oddMatchIdx k ⟨0, by omega⟩ = (k + 1) / 2 := by
            dsimp only [oddMatchIdx]
            have h0_lt : (⟨0, by omega⟩ : Fin k).val + (k + 1) / 2 < k := by dsimp; omega
            rw [Nat.mod_eq_of_lt h0_lt]
            simp
          have hidx_eq : oddMatchIdx k ⟨0, by omega⟩ = oddMatchIdx k r := h0_idx.trans hv
          exact hne_0 (oddMatchIdx_inj (by omega) hidx_eq)
        · cases h1
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val (Sum.inl.inj h2)
          dsimp at hv
          have hidx := oddMatchIdx_lt (by omega : 1 ≤ k) r
          omega
        · cases h1
  dsimp only [type2Graph]
  split_ifs with h1 h2 h2
  · exact (hr (Fin.ext (h1.trans h2.symm))).elim
  · exact h01 r₂ h2
  · exact (h01 r₁ h1).symm
  · rw [Set.disjoint_left]
    intro e he1 he2
    have hm1 := subdivideEdgeSum_edgeSet _ _ _ he1
    have hm2 := subdivideEdgeSum_edgeSet _ _ _ he2
    rcases hm1 with ⟨e1, he1', rfl⟩ | hs1 <;> rcases hm2 with ⟨e2, he2', heq2⟩ | hs2
    · have hinj : e2 = e1 := inlEmb.sym2Map.injective heq2
      exact (Set.disjoint_left.mp (waleckiQ_disjoint k hr)) he1' (hinj ▸ he2')
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
      rcases hs2 with h | h
      · exact sym2Map_inl_ne_inr e1 _ h
      · exact sym2Map_inl_ne_inr e1 _ h
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs1
      rcases hs1 with h | h <;> rw [h] at heq2
      · exact sym2Map_inl_ne_inr e2 _ heq2
      · exact sym2Map_inl_ne_inr e2 _ heq2
    · have hpair : ∀ a b : Fin (2 * k), s(Sum.inr (), Sum.inl a) = s(Sum.inr (), Sum.inl b) → a = b := by
        intro a b hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨_, h⟩ | ⟨h, _⟩
        · exact Sum.inl.inj h
        · cases h
      have hidx1 := oddMatchIdx_lt (by omega : 1 ≤ k) r₁
      have hidx2 := oddMatchIdx_lt (by omega : 1 ≤ k) r₂
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs1 hs2
      rcases hs1 with h | h <;> rcases hs2 with h' | h' <;> rw [h] at h' <;>
      · have hv := congrArg Fin.val (hpair _ _ h')
        dsimp at hv
        have heq_idx : oddMatchIdx k r₁ = oddMatchIdx k r₂ := by omega
        exact hr (oddMatchIdx_inj (by omega) heq_idx)

lemma type2Graph_deg_zero_inr (k : ℕ) (hk : 2 ≤ k) :
    degV (type2Graph k hk ⟨0, by omega⟩) (Sum.inr ()) = 1 := by
  simp only [type2Graph, ↓reduceIte]
  exact attachLeafSum_deg_inr _ _

lemma type2Graph_deg_zero_s0 (k : ℕ) (hk : 2 ≤ k) :
    degV (type2Graph k hk ⟨0, by omega⟩) (Sum.inl ⟨(k + 1) / 2, by omega⟩) = 3 := by
  simp only [type2Graph, ↓reduceIte]
  rw [attachLeafSum_deg_inl_eq]
  have hs1 : ((k + 1) / 2 : ℕ) ≠ (⟨0, by omega⟩ : Fin k).val := by dsimp; omega
  have hs2 : ((k + 1) / 2 : ℕ) ≠ (⟨0, by omega⟩ : Fin k).val + k := by dsimp; omega
  rw [waleckiQ_deg_mid (by omega) ⟨0, by omega⟩ ⟨(k + 1) / 2, by omega⟩ hs1 hs2]

lemma type2Graph_deg_zero_start (k : ℕ) (hk : 2 ≤ k) :
    degV (type2Graph k hk ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) = 1 := by
  simp only [type2Graph, ↓reduceIte]
  have hne : (⟨0, by omega⟩ : Fin (2 * k)) ≠ ⟨(k + 1) / 2, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  rw [attachLeafSum_deg_inl_ne _ _ _ hne]
  exact waleckiQ_deg_start (by omega) ⟨0, by omega⟩

lemma type2Graph_deg_zero_end (k : ℕ) (hk : 2 ≤ k) :
    degV (type2Graph k hk ⟨0, by omega⟩) (Sum.inl ⟨k, by omega⟩) = 1 := by
  simp only [type2Graph, ↓reduceIte]
  have hne : (⟨k, by omega⟩ : Fin (2 * k)) ≠ ⟨(k + 1) / 2, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  rw [attachLeafSum_deg_inl_ne _ _ _ hne]
  have h := waleckiQ_deg_end (m := k) (by omega) ⟨0, by omega⟩
  rwa [show (⟨(⟨0, by omega⟩ : Fin k).val + k, by omega⟩ : Fin (2 * k)) = ⟨k, by omega⟩ from Fin.ext (by simp)] at h

lemma type2Graph_deg_zero_mid (k : ℕ) (hk : 2 ≤ k) (x : Fin (2 * k))
    (hx0 : x.val ≠ 0) (hxk : x.val ≠ k) (hxs : x.val ≠ (k + 1) / 2) :
    degV (type2Graph k hk ⟨0, by omega⟩) (Sum.inl x) = 2 := by
  simp only [type2Graph, ↓reduceIte]
  have hne : x ≠ ⟨(k + 1) / 2, by omega⟩ := fun h => hxs (congrArg Fin.val h)
  rw [attachLeafSum_deg_inl_ne _ _ _ hne]
  exact waleckiQ_deg_mid (by omega) ⟨0, by omega⟩ x hx0 (by simpa using hxk)

lemma type2Graph_deg_pos_inr (k : ℕ) (hk : 2 ≤ k) (r : Fin k) (hr : r.val ≠ 0) :
    degV (type2Graph k hk r) (Sum.inr ()) = 2 := by
  simp only [type2Graph, if_neg hr]
  have hidx := oddMatchIdx_lt (by omega : 1 ≤ k) r
  exact subdivideEdgeSum_deg_inr _ (by simp only [ne_eq, Fin.ext_iff]; omega)

lemma type2Graph_deg_pos_start (k : ℕ) (hk : 2 ≤ k) (r : Fin k) (hr : r.val ≠ 0) :
    degV (type2Graph k hk r) (Sum.inl ⟨r.val, by omega⟩) = 1 := by
  simp only [type2Graph, if_neg hr]
  rw [subdivideEdgeSum_deg_inl _ (waleckiQ_adj_oddMatchEdge (by omega) r)]
  exact waleckiQ_deg_start (by omega) r

lemma type2Graph_deg_pos_end (k : ℕ) (hk : 2 ≤ k) (r : Fin k) (hr : r.val ≠ 0) :
    degV (type2Graph k hk r) (Sum.inl ⟨r.val + k, by omega⟩) = 1 := by
  simp only [type2Graph, if_neg hr]
  rw [subdivideEdgeSum_deg_inl _ (waleckiQ_adj_oddMatchEdge (by omega) r)]
  exact waleckiQ_deg_end (by omega) r

lemma type2Graph_deg_pos_mid (k : ℕ) (hk : 2 ≤ k) (r : Fin k) (hr : r.val ≠ 0)
    (x : Fin (2 * k)) (hx1 : x.val ≠ r.val) (hx2 : x.val ≠ r.val + k) :
    degV (type2Graph k hk r) (Sum.inl x) = 2 := by
  simp only [type2Graph, if_neg hr]
  rw [subdivideEdgeSum_deg_inl _ (waleckiQ_adj_oddMatchEdge (by omega) r)]
  exact waleckiQ_deg_mid (by omega) r x hx1 hx2

lemma canonicalGraph_isCaterpillar (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (r : Fin k) :
    IsCaterpillarV (canonicalGraph isType2 k hk r) := by
  cases isType2
  · dsimp only [canonicalGraph]
    obtain ⟨_, _, _, iso, _, _⟩ := waleckiOddIso k (by omega) r
    have : Nonempty (Fin (2 * k) ⊕ Unit) := ⟨Sum.inr ()⟩
    exact isCaterpillarV_of_iso iso (pathGraph_isCaterpillar (2 * k + 1) (by omega))
  · exact type2Graph_isCaterpillar k hk r

lemma canonicalGraph_disjoint (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) {r₁ r₂ : Fin k} (hr : r₁ ≠ r₂) :
    Disjoint (canonicalGraph isType2 k hk r₁).edgeSet (canonicalGraph isType2 k hk r₂).edgeSet := by
  cases isType2
  · exact waleckiOddPath_disjoint k (by omega) hr
  · exact type2Graph_disjoint k hk hr

lemma canonicalBackbone_spec (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (r : Fin k) :
    ∃ (α β : Fin (2 * k) ⊕ Unit) (p : (canonicalGraph isType2 k hk r).Walk α β),
      p.IsPath ∧
      (∀ z, 2 ≤ degV (canonicalGraph isType2 k hk r) z → z ∈ p.support) ∧
      ∀ a b, (canonicalBackbone isType2 k hk r).Adj a b → s(a, b) ∈ p.edges := by
  cases isType2
  · simp only [canonicalGraph, canonicalBackbone, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x', y', _, iso, hiso0, hisol⟩ := waleckiOddIso k (by omega) r
    let p0 := pathGraphWalk (2 * k + 1) (by omega) (2 * k) (by omega)
    let hom : pathGraph (2 * k + 1) →g waleckiOddPath k (by omega) r := iso.toHom
    let p := (p0.map hom).copy hiso0 hisol
    refine ⟨Sum.inl x', Sum.inl y', p, ?_, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact (pathGraphWalk_isPath (2 * k + 1) (by omega) (2 * k) (by omega)).map iso.injective
    · intro z _
      have hz0 : iso.symm z ∈ p0.support :=
        pathGraphWalk_mem_support (2 * k + 1) (by omega) (2 * k) (by omega) (iso.symm z) (by omega)
      have hz1 : hom (iso.symm z) ∈ (p0.map hom).support := by
        rw [Walk.support_map]
        exact List.mem_map.mpr ⟨iso.symm z, hz0, rfl⟩
      have hhz : hom (iso.symm z) = z := iso.apply_symm_apply z
      rw [hhz] at hz1
      dsimp only [p]
      rwa [Walk.support_copy]
    · intro a b hab
      let a0 := iso.symm a
      let b0 := iso.symm b
      have hab0 : (pathGraph (2 * k + 1)).Adj a0 b0 := iso.symm.map_rel_iff.mpr hab
      have hm0 := pathGraphWalk_adj_mem_edges (2 * k + 1) (by omega) (2 * k) (by omega) a0 b0 hab0
        (by omega) (by omega)
      have hmap : s(hom a0, hom b0) ∈ (p0.map hom).edges := by
        rw [Walk.edges_map]
        exact List.mem_map.mpr ⟨s(a0, b0), hm0, rfl⟩
      have ha0 : hom a0 = a := iso.apply_symm_apply a
      have hb0 : hom b0 = b := iso.apply_symm_apply b
      rw [ha0, hb0] at hmap
      dsimp only [p]
      rwa [Walk.edges_copy]
  · simp only [canonicalGraph, canonicalBackbone, ↓reduceIte, type2Graph]
    by_cases hr : r.val = 0
    · rw [if_pos hr, if_pos hr]
      obtain ⟨p0, hp0_path, hp0_cov, hp0_edges⟩ := waleckiQ_hamiltonian k (by omega) ⟨0, by omega⟩
      let hom : waleckiQ k ⟨0, by omega⟩ →g
          attachLeafSum (waleckiQ k ⟨0, by omega⟩) ⟨(k + 1) / 2, by omega⟩ :=
        ⟨Sum.inl, fun hadj => hadj⟩
      refine ⟨_, _, p0.map hom, hp0_path.map Sum.inl_injective, ?_, ?_⟩
      · intro z hz
        cases z with
        | inr u =>
          cases u
          rw [attachLeafSum_deg_inr] at hz
          omega
        | inl x =>
          rw [Walk.support_map]
          exact List.mem_map.mpr ⟨x, hp0_cov x, rfl⟩
      · intro a b hab
        rw [SimpleGraph.map_adj] at hab
        obtain ⟨a', b', hab', rfl, rfl⟩ := hab
        rw [Walk.edges_map]
        exact List.mem_map.mpr ⟨s(a', b'), hp0_edges a' b' hab', rfl⟩
    · rw [if_neg hr, if_neg hr]
      obtain ⟨p0, hp0_path, hp0_cov, hp0_edges⟩ := waleckiQ_hamiltonian k (by omega) r
      let x₀ : Fin (2 * k) := ⟨oddMatchIdx k r, by have := oddMatchIdx_lt (by omega : 1 ≤ k) r; omega⟩
      let y₀ : Fin (2 * k) := ⟨oddMatchIdx k r + k, by have := oddMatchIdx_lt (by omega : 1 ≤ k) r; omega⟩
      have hedge : s(x₀, y₀) ∈ p0.edges := hp0_edges _ _ (waleckiQ_adj_oddMatchEdge (by omega) r)
      obtain ⟨x, y, hxy, p₁, p₂, hsym, hp_eq, hnot1, hnot2, hdisj_sup, hsup_iff⟩ :=
        subwalk_edge_split p0 hp0_path hedge
      let G := subdivideEdgeSum (waleckiQ k r) x₀ y₀
      have hGx : G.Adj (Sum.inl x) (Sum.inr ()) := by
        change x = x₀ ∨ x = y₀
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hGy : G.Adj (Sum.inr ()) (Sum.inl y) := by
        change y = x₀ ∨ y = y₀
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
      have h_lift_adj : ∀ u v : Fin (2 * k), (waleckiQ k r).Adj u v → s(u, v) ≠ s(x₀, y₀) →
          G.Adj (Sum.inl u) (Sum.inl v) := fun u v huv hne => ⟨huv, hne⟩
      have hnot1' : s(x₀, y₀) ∉ p₁.edges := by rwa [← hsym]
      have hnot2' : s(x₀, y₀) ∉ p₂.edges := by rwa [← hsym]
      obtain ⟨q₁, hq1_sup, hq1_edg⟩ := walk_lift_avoiding Sum.inl s(x₀, y₀) h_lift_adj p₁ hnot1'
      obtain ⟨q₂, hq2_sup, hq2_edg⟩ := walk_lift_avoiding Sum.inl s(x₀, y₀) h_lift_adj p₂ hnot2'
      let q : G.Walk (Sum.inl ⟨r.val, by omega⟩) (Sum.inl ⟨r.val + k, by omega⟩) :=
        q₁.append (Walk.cons hGx (Walk.cons hGy q₂))
      have hp_nodup : (p₁.support ++ p₂.support).Nodup := by
        have := hp0_path.support_nodup
        rw [hp_eq] at this
        have hsup_eq : ((p₁.append hxy.toWalk).append p₂).support = p₁.support ++ p₂.support := by
          rw [Walk.support_append, Walk.support_append]
          cases p₂ with | nil => simp | cons _ _ => simp
        rwa [hsup_eq] at this
      have hq_sup_eq : q.support =
          (p₁.support.map Sum.inl) ++ (Sum.inr () :: (p₂.support.map Sum.inl)) := by
        change (q₁.append (Walk.cons hGx (Walk.cons hGy q₂))).support = _
        simp only [Walk.support_append, Walk.support_cons, List.tail_cons, hq1_sup, hq2_sup]
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def, hq_sup_eq]
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact (List.nodup_append.mp hp_nodup).1.map Sum.inl_injective
        · refine List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hp_nodup).2.1.map Sum.inl_injective⟩
          intro hmem
          obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
          cases ha
        · intro a ha b hb heq
          subst heq
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          rcases List.mem_cons.mp hb with h | hb'
          · cases h
          · obtain ⟨b', hb', hba⟩ := List.mem_map.mp hb'
            cases hba
            exact hdisj_sup ha' hb'
      refine ⟨_, _, q, hq_path, ?_, ?_⟩
      · intro z _
        rw [hq_sup_eq, List.mem_append, List.mem_cons]
        cases z with
        | inr u => cases u; exact Or.inr (Or.inl rfl)
        | inl z' =>
          rcases (hsup_iff z').mp (hp0_cov z') with h1 | h2
          · exact Or.inl (List.mem_map.mpr ⟨z', h1, rfl⟩)
          · exact Or.inr (Or.inr (List.mem_map.mpr ⟨z', h2, rfl⟩))
      · intro a b hab
        cases a with
        | inl u =>
          cases b with
          | inl v =>
            obtain ⟨hQ, hne_e⟩ := hab
            have hmem_p := hp0_edges u v hQ
            rw [hp_eq, Walk.edges_append, Walk.edges_append] at hmem_p
            simp only [List.mem_append, SimpleGraph.Adj.toWalk, Walk.edges_cons, Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hmem_p
            rcases hmem_p with (h1 | h_mid) | h2
            · simp only [q, Walk.edges_append, List.mem_append]
              exact Or.inl (hq1_edg u v h1)
            · exfalso; rw [h_mid] at hne_e; exact hne_e hsym
            · simp only [q, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
              exact Or.inr (Or.inr (Or.inr (hq2_edg u v h2)))
          | inr w =>
            cases w
            change u = x₀ ∨ u = y₀ at hab
            have hxy_s : s(x, y) = s(x₀, y₀) := hsym
            rw [Sym2.eq_iff] at hxy_s
            simp only [q, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
            rcases hab with rfl | rfl <;> rcases hxy_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; left; rfl
            · right; right; left; exact Sym2.eq_swap
            · right; right; left; exact Sym2.eq_swap
            · right; left; rfl
        | inr w =>
          cases b with
          | inl v =>
            cases w
            change v = x₀ ∨ v = y₀ at hab
            have hxy_s : s(x, y) = s(x₀, y₀) := hsym
            rw [Sym2.eq_iff] at hxy_s
            simp only [q, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
            rcases hab with rfl | rfl <;> rcases hxy_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; left; exact Sym2.eq_swap
            · right; right; left; rfl
            · right; right; left; rfl
            · right; left; exact Sym2.eq_swap
          | inr w' => exact hab.elim

lemma canonicalBackbone_adj_inl (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (r : Fin k)
    {x y : Fin (2 * k)} (hne : x ≠ y) (hdiff : (x.val + k) % (2 * k) ≠ y.val)
    (hcol : waleckiColor k x.val y.val = r.val) :
    (canonicalBackbone isType2 k hk r).Adj (Sum.inl x) (Sum.inl y) := by
  have hQ : (waleckiQ k r).Adj x y := ⟨hne, hcol⟩
  have hne_odd : s(x, y) ≠ oddMatchEdge k (by omega) r := by
    intro heq
    dsimp only [oddMatchEdge] at heq
    rw [Sym2.eq_iff] at heq
    have hidx := oddMatchIdx_lt (by omega : 1 ≤ k) r
    rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1 := congrArg Fin.val hx
      have h2 := congrArg Fin.val hy
      dsimp at h1 h2
      apply hdiff
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
    · have h1 := congrArg Fin.val hx
      have h2 := congrArg Fin.val hy
      dsimp at h1 h2
      apply hdiff
      have hsum : oddMatchIdx k r + k + k = oddMatchIdx k r + (2 * k) * 1 := by ring
      rw [h1, h2, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  cases isType2
  · exact ⟨hQ, hne_odd⟩
  · simp only [canonicalBackbone, ↓reduceIte, type2Graph]
    split_ifs with hr
    · rw [SimpleGraph.map_adj]
      have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
      refine ⟨x, y, hr0 ▸ hQ, rfl, rfl⟩
    · exact ⟨hQ, hne_odd⟩

lemma canonicalBackbone_adj_inr_type1 (k : ℕ) (hk : 2 ≤ k) (r : Fin k)
    {y : Fin (2 * k)} (hy : y.val % k = r.val) :
    (canonicalBackbone false k hk r).Adj (Sum.inr ()) (Sum.inl y) := by
  dsimp only [canonicalBackbone, waleckiOddPath]
  have hylt := y.isLt
  have hrlt := r.isLt
  by_cases hyk : y.val < k
  · left; rw [Nat.mod_eq_of_lt hyk] at hy; exact hy
  · right; rw [nat_mod_sub_of_lt (by omega) (by omega)] at hy; omega

lemma canonicalBackbone_adj_inr_type2 (k : ℕ) (hk : 2 ≤ k) (r : Fin k) (hr : r.val ≠ 0)
    {y : Fin (2 * k)} (hy : y.val % k = (r.val + (k + 1) / 2) % k) :
    (canonicalBackbone true k hk r).Adj (Sum.inr ()) (Sum.inl y) := by
  simp only [canonicalBackbone, ↓reduceIte, type2Graph, if_neg hr, subdivideEdgeSum, Fin.ext_iff]
  dsimp only [oddMatchIdx]
  have hylt := y.isLt
  have hmlt : (r.val + (k + 1) / 2) % k < k := Nat.mod_lt _ (by omega)
  by_cases hyk : y.val < k
  · left; rw [Nat.mod_eq_of_lt hyk] at hy; exact hy
  · right; rw [nat_mod_sub_of_lt (by omega) (by omega)] at hy; omega

lemma canonical_realize_2k_add_1 {k : ℕ} (hk : 2 ≤ k) (D : Fin k → Fin (2 * k + 1) → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * (2 * k + 1))
    (hleaf : ∀ (j : Fin (2 * k + 1)) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) :
    ∃ (isType2 : Bool) (ρ : Fin k ≃ Fin k) (σ : (Fin (2 * k) ⊕ Unit) ≃ Fin (2 * k + 1)),
      ∀ r x, degV (canonicalGraph isType2 k hk r) x = D (ρ r) (σ x) := by
  by_cases hle2 : ∀ i j, D i j ≤ 2
  · have hleaf_pair : ∀ i : Fin k, ∃ p : Fin (2 * k + 1) × Fin (2 * k + 1),
        p.1 ≠ p.2 ∧ D i p.1 = 1 ∧ D i p.2 = 1 ∧
        ∀ j, j ≠ p.1 → j ≠ p.2 → D i j = 2 := fun i => by
      obtain ⟨a, b, hab, ha, hb, hm⟩ := exists_two_leaves_of_le_two (D i) (hpos i) (hsum i) (hle2 i)
      exact ⟨(a, b), hab, ha, hb, hm⟩
    choose leafP hleaf_spec using hleaf_pair
    let oddIsoSpec := fun r : Fin k => waleckiOddIso k (by omega) r
    choose xEnd yEnd hxy_edge isoOdd hiso0 hisol using oddIsoSpec
    let V' := Fin (2 * k) ⊕ Unit
    let srcEmb : Fin k × Bool ↪ V' :=
      ⟨fun p => if p.2 then Sum.inl (xEnd p.1) else Sum.inl (yEnd p.1), by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
        have hxe : ∀ i : Fin k, (xEnd i).val = oddMatchIdx k i ∨ (xEnd i).val = oddMatchIdx k i + k := by
          intro i
          have hs := hxy_edge i
          dsimp only [oddMatchEdge] at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact congrArg Fin.val h1
        have hye : ∀ i : Fin k, (yEnd i).val = oddMatchIdx k i ∨ (yEnd i).val = oddMatchIdx k i + k := by
          intro i
          have hs := hxy_edge i
          dsimp only [oddMatchEdge] at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [right; left] <;> exact congrArg Fin.val h2
        have hxy1 : xEnd i₁ ≠ yEnd i₁ := by
          intro h
          have hs := hxy_edge i₁
          dsimp only [oddMatchEdge] at hs
          rw [h, Sym2.eq_iff] at hs
          rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            have := congrArg Fin.val (ha.symm.trans hb) <;> dsimp at this <;> omega
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt (by omega : 1 ≤ k) i₁
          have h2 := oddMatchIdx_lt (by omega : 1 ≤ k) i₂
          have hy1 := hye i₁; have hy2 := hye i₂
          have hidx : oddMatchIdx k i₁ = oddMatchIdx k i₂ := by omega
          exact Prod.ext (oddMatchIdx_inj (by omega) hidx) rfl
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt (by omega : 1 ≤ k) i₁
          have h2 := oddMatchIdx_lt (by omega : 1 ≤ k) i₂
          have hy1 := hye i₁; have hx2 := hxe i₂
          have hidx : oddMatchIdx k i₁ = oddMatchIdx k i₂ := by omega
          have hi := oddMatchIdx_inj (by omega) hidx
          subst hi
          exact (hxy1 heq'.symm).elim
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt (by omega : 1 ≤ k) i₁
          have h2 := oddMatchIdx_lt (by omega : 1 ≤ k) i₂
          have hx1 := hxe i₁; have hy2 := hye i₂
          have hidx : oddMatchIdx k i₁ = oddMatchIdx k i₂ := by omega
          have hi := oddMatchIdx_inj (by omega) hidx
          subst hi
          exact (hxy1 heq').elim
        · have heq' := Sum.inl.inj heq
          have hval := congrArg Fin.val heq'
          have h1 := oddMatchIdx_lt (by omega : 1 ≤ k) i₁
          have h2 := oddMatchIdx_lt (by omega : 1 ≤ k) i₂
          have hx1 := hxe i₁; have hx2 := hxe i₂
          have hidx : oddMatchIdx k i₁ = oddMatchIdx k i₂ := by omega
          exact Prod.ext (oddMatchIdx_inj (by omega) hidx) rfl⟩
    let targetEmb : Fin k × Bool ↪ Fin (2 * k + 1) :=
      ⟨fun p => if p.2 then (leafP p.1).1 else (leafP p.1).2, by
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
        dsimp only at heq
        have h1 : D i₁ (if b₁ then (leafP i₁).1 else (leafP i₁).2) = 1 := by
          cases b₁ <;> [exact (hleaf_spec i₁).2.2.1; exact (hleaf_spec i₁).2.1]
        have h2 : D i₂ (if b₂ then (leafP i₂).1 else (leafP i₂).2) = 1 := by
          cases b₂ <;> [exact (hleaf_spec i₂).2.2.1; exact (hleaf_spec i₂).2.1]
        rw [heq] at h1
        have hi : i₁ = i₂ := hleaf _ i₁ i₂ h1 h2
        subst hi
        cases b₁ <;> cases b₂ <;> simp at heq ⊢
        · exact ((hleaf_spec i₁).1 heq.symm).elim
        · exact ((hleaf_spec i₁).1 heq).elim⟩
    let vEquiv : V' ≃ Fin (2 * k + 1) := sumUnitEquiv (2 * k)
    let srcEmbFin : Fin k × Bool ↪ Fin (2 * k + 1) :=
      Function.Embedding.trans srcEmb vEquiv.toEmbedding
    let σ0 := equivExtendOfEmbs srcEmbFin targetEmb
    let σ : V' ≃ Fin (2 * k + 1) := vEquiv.trans σ0
    refine ⟨false, Equiv.refl (Fin k), σ, fun r x => ?_⟩
    dsimp only [canonicalGraph]
    by_cases hx1 : x = Sum.inl (xEnd r)
    · rw [hx1]
      have hσ : σ (Sum.inl (xEnd r)) = (leafP r).1 := by
        dsimp only [σ, Equiv.trans_apply]
        exact equivExtendOfEmbs_apply srcEmbFin targetEmb (r, true)
      rw [hσ, ← hiso0 r, degV_of_iso, pathGraph_deg_zero (2 * k + 1) (by omega),
        Equiv.refl_apply, (hleaf_spec r).2.1]
    · by_cases hx2 : x = Sum.inl (yEnd r)
      · rw [hx2]
        have hσ : σ (Sum.inl (yEnd r)) = (leafP r).2 := by
          dsimp only [σ, Equiv.trans_apply]
          exact equivExtendOfEmbs_apply srcEmbFin targetEmb (r, false)
        rw [hσ, ← hisol r, degV_of_iso]
        have hlast : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k + 1 - 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hlast, pathGraph_deg_last (2 * k + 1) (by omega),
          Equiv.refl_apply, (hleaf_spec r).2.2.1]
      · set t := (isoOdd r).symm x
        have hxt : x = isoOdd r t := ((isoOdd r).apply_symm_apply x).symm
        rw [hxt, degV_of_iso]
        have ht_lt : t.val < 2 * k + 1 := t.isLt
        have ht0 : 0 < t.val := by
          by_contra h0
          have htv : t.val = 0 := Nat.eq_zero_of_not_pos h0
          have hteq : t = ⟨0, by omega⟩ := Fin.ext htv
          rw [hteq, hiso0 r] at hxt
          exact hx1 hxt
        have htl : t.val + 1 < 2 * k + 1 := by
          by_contra h0
          have htv : t.val = 2 * k := by have hge : 2 * k + 1 ≤ t.val + 1 := Nat.not_lt.mp h0; omega
          have hteq : t = ⟨2 * k, by omega⟩ := Fin.ext htv
          rw [hteq, hisol r] at hxt
          exact hx2 hxt
        have hne1 : σ x ≠ (leafP r).1 := by
          intro heq
          have hσ : σ (Sum.inl (xEnd r)) = (leafP r).1 := by
            dsimp only [σ, Equiv.trans_apply]
            exact equivExtendOfEmbs_apply srcEmbFin targetEmb (r, true)
          exact hx1 (σ.injective (heq.trans hσ.symm))
        have hne2 : σ x ≠ (leafP r).2 := by
          intro heq
          have hσ : σ (Sum.inl (yEnd r)) = (leafP r).2 := by
            dsimp only [σ, Equiv.trans_apply]
            exact equivExtendOfEmbs_apply srcEmbFin targetEmb (r, false)
          exact hx2 (σ.injective (heq.trans hσ.symm))
        rw [pathGraph_deg_mid (2 * k + 1) t ht0 htl, Equiv.refl_apply,
          ← hxt, (hleaf_spec r).2.2.2 (σ x) hne1 hne2]
  · push Not at hle2
    obtain ⟨j₀, v₀, hv₀⟩ := hle2
    let L : Fin k → Finset (Fin (2 * k + 1)) := fun i => Finset.univ.filter fun j => D i j = 1
    let I : Fin k → Finset (Fin (2 * k + 1)) := fun i => Finset.univ.filter fun j => 2 ≤ D i j
    have hL_eq : ∀ i, (L i).card = 2 + ∑ j ∈ I i, (D i j - 2) := fun i =>
      leaf_card_eq (D i) (hpos i) (hsum i)
    have hL_ge2 : ∀ i, 2 ≤ (L i).card := fun i => by have := hL_eq i; omega
    have hv₀I : v₀ ∈ I j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩
    have hsum_j₀_ge : D j₀ v₀ - 2 ≤ ∑ j ∈ I j₀, (D j₀ j - 2) :=
      Finset.single_le_sum (f := fun j => D j₀ j - 2) (fun _ _ => Nat.zero_le _) hv₀I
    have hLj₀_ge3 : 3 ≤ (L j₀).card := by have := hL_eq j₀; omega
    have hL_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) L := by
      intro i _ l _ hil
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hi hl
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
      exact hil (hleaf j i l hi hl)
    have hsumL_le : ∑ i : Fin k, (L i).card ≤ 2 * k + 1 := by
      rw [← Finset.card_biUnion hL_disj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * k + 1))
    have hsum_erase : (L j₀).card + 2 * (k - 1) ≤ ∑ i : Fin k, (L i).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      refine Nat.add_le_add_left ?_ _
      calc 2 * (k - 1) = ∑ _ ∈ Finset.univ.erase j₀, 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Finset.univ.erase j₀, (L i).card := Finset.sum_le_sum fun i _ => hL_ge2 i
    have hLj₀_card : (L j₀).card = 3 := by omega
    have hsumL_eq : ∑ i : Fin k, (L i).card = 2 * k + 1 := by omega
    have hLi_card : ∀ i : Fin k, i ≠ j₀ → (L i).card = 2 := by
      intro i hij
      have hsub : (L j₀).card + (L i).card + 2 * (k - 2) ≤ ∑ l : Fin k, (L l).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hi_mem : i ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hi_mem]
        have hle_sum : 2 * (k - 2) ≤ ∑ l ∈ (Finset.univ.erase j₀).erase i, (L l).card := by
          have hcard_er : ((Finset.univ.erase j₀).erase i).card = k - 2 := by
            rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
            omega
          calc 2 * (k - 2) = ∑ _ ∈ (Finset.univ.erase j₀).erase i, 2 := by
                rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
            _ ≤ ∑ l ∈ (Finset.univ.erase j₀).erase i, (L l).card :=
                Finset.sum_le_sum fun l _ => hL_ge2 l
        omega
      have := hL_ge2 i
      omega
    have hbiU : Finset.univ.biUnion L = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion hL_disj, hsumL_eq, Fintype.card_fin]
    have hv₀_mem : ∃ i₀ : Fin k, v₀ ∈ L i₀ := by
      have : v₀ ∈ Finset.univ.biUnion L := hbiU ▸ Finset.mem_univ v₀
      exact Finset.mem_biUnion.mp this |>.imp fun i₀ h => h.2
    obtain ⟨i₀, hi₀v⟩ := hv₀_mem
    have hij₀ : i₀ ≠ j₀ := by
      intro heq
      subst heq
      have h1 : D i₀ v₀ = 1 := (Finset.mem_filter.mp hi₀v).2
      omega
    have hDj₀_v₀ : D j₀ v₀ = 3 := by have := hL_eq j₀; omega
    have hDj₀_other : ∀ v : Fin (2 * k + 1), v ∉ L j₀ → v ≠ v₀ → D j₀ v = 2 := by
      intro v hvL hvv₀
      have hv_ge2 : 2 ≤ D j₀ v := by
        have hv1 : D j₀ v ≠ 1 := fun h => hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        have := hpos j₀ v; omega
      have hvI : v ∈ I j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ge2⟩
      have hsum2 : (D j₀ v₀ - 2) + (D j₀ v - 2) ≤ ∑ j ∈ I j₀, (D j₀ j - 2) := by
        rw [← Finset.add_sum_erase _ _ hv₀I]
        refine Nat.add_le_add_left ?_ _
        exact Finset.single_le_sum (f := fun j => D j₀ j - 2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hvv₀, hvI⟩)
      have := hL_eq j₀
      omega
    have hLi_other : ∀ i : Fin k, i ≠ j₀ → ∀ v : Fin (2 * k + 1), v ∉ L i → D i v = 2 := by
      intro i hij v hvL
      have hv_ge2 : 2 ≤ D i v := by
        have hv1 : D i v ≠ 1 := fun h => hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        have := hpos i v; omega
      have hvI : v ∈ I i := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ge2⟩
      have hle1 : D i v - 2 ≤ ∑ j ∈ I i, (D i j - 2) :=
        Finset.single_le_sum (f := fun j => D i j - 2) (fun _ _ => Nat.zero_le _) hvI
      have := hL_eq i
      have := hLi_card i hij
      omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (L j₀).card)
    have herase_j₀ : ((L j₀).erase u₀).card = 2 := by
      rw [Finset.card_erase_of_mem hu₀, hLj₀_card]
    obtain ⟨a₀, b₀, hab₀, hLj₀_erase⟩ := Finset.card_eq_two.mp herase_j₀
    have ha₀_er : a₀ ∈ (L j₀).erase u₀ := by rw [hLj₀_erase]; simp
    have hb₀_er : b₀ ∈ (L j₀).erase u₀ := by rw [hLj₀_erase]; simp
    have ha₀_mem : a₀ ∈ L j₀ := (Finset.mem_erase.mp ha₀_er).2
    have hb₀_mem : b₀ ∈ L j₀ := (Finset.mem_erase.mp hb₀_er).2
    have ha₀_ne_u₀ : a₀ ≠ u₀ := (Finset.mem_erase.mp ha₀_er).1
    have hb₀_ne_u₀ : b₀ ≠ u₀ := (Finset.mem_erase.mp hb₀_er).1
    have herase_i₀ : ((L i₀).erase v₀).card = 1 := by
      rw [Finset.card_erase_of_mem hi₀v, hLi_card i₀ hij₀]
    obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp herase_i₀
    have hz₀_mem : z₀ ∈ L i₀ := (Finset.mem_erase.mp (hz₀_eq ▸ Finset.mem_singleton_self z₀)).2
    have hz₀_ne_v₀ : z₀ ≠ v₀ := (Finset.mem_erase.mp (hz₀_eq ▸ Finset.mem_singleton_self z₀)).1
    have hL_pair : ∀ i : Fin k, i ≠ j₀ → ∃ p : Fin (2 * k + 1) × Fin (2 * k + 1),
        p.1 ≠ p.2 ∧ L i = {p.1, p.2} := fun i hij => by
      obtain ⟨p1, p2, hp12, hset⟩ := Finset.card_eq_two.mp (hLi_card i hij)
      exact ⟨(p1, p2), hp12, hset⟩
    let s₀ : ℕ := (k + 1) / 2
    have hs₀_pos : 1 ≤ s₀ := by dsimp [s₀]; omega
    have hs₀_lt : s₀ < k := by dsimp [s₀]; omega
    let src_ρ : Bool ↪ Fin k :=
      ⟨fun b => if b then ⟨0, by omega⟩ else ⟨s₀, hs₀_lt⟩, by
        intro b₁ b₂ heq
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at heq ⊢
        · omega
        · omega⟩
    let tgt_ρ : Bool ↪ Fin k :=
      ⟨fun b => if b then j₀ else i₀, by
        intro b₁ b₂ heq
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
        · exact (hij₀ heq).elim
        · exact (hij₀ heq.symm).elim⟩
    let ρ : Fin k ≃ Fin k := equivExtendOfEmbs src_ρ tgt_ρ
    have hρ0 : ρ ⟨0, by omega⟩ = j₀ := equivExtendOfEmbs_apply src_ρ tgt_ρ true
    have hρs : ρ ⟨s₀, hs₀_lt⟩ = i₀ := equivExtendOfEmbs_apply src_ρ tgt_ρ false
    let pairOf : ∀ i : Fin k, Fin (2 * k + 1) × Fin (2 * k + 1) := fun i =>
      if h : i = j₀ then (a₀, b₀)
      else if i = i₀ then (v₀, z₀)
      else Classical.choose (hL_pair i h)
    have hpair_ne : ∀ i : Fin k, (pairOf i).1 ≠ (pairOf i).2 := by
      intro i
      dsimp only [pairOf]
      split_ifs with h1 h2
      · exact hab₀
      · exact hz₀_ne_v₀.symm
      · exact (Classical.choose_spec (hL_pair i h1)).1
    have hpair_mem1 : ∀ i : Fin k, (pairOf i).1 ∈ L i := by
      intro i
      dsimp only [pairOf]
      split_ifs with h1 h2
      · rw [h1]; exact ha₀_mem
      · rw [h2]; exact hi₀v
      · have hspec := (Classical.choose_spec (hL_pair i h1)).2
        have hmem : (Classical.choose (hL_pair i h1)).1 ∈
            ({(Classical.choose (hL_pair i h1)).1, (Classical.choose (hL_pair i h1)).2} :
              Finset (Fin (2 * k + 1))) := by simp
        rwa [← hspec] at hmem
    have hpair_mem2 : ∀ i : Fin k, (pairOf i).2 ∈ L i := by
      intro i
      dsimp only [pairOf]
      split_ifs with h1 h2
      · rw [h1]; exact hb₀_mem
      · rw [h2]; exact hz₀_mem
      · have hspec := (Classical.choose_spec (hL_pair i h1)).2
        have hmem : (Classical.choose (hL_pair i h1)).2 ∈
            ({(Classical.choose (hL_pair i h1)).1, (Classical.choose (hL_pair i h1)).2} :
              Finset (Fin (2 * k + 1))) := by simp
        rwa [← hspec] at hmem
    have hpair_ne_u₀ : ∀ i : Fin k, (pairOf i).1 ≠ u₀ ∧ (pairOf i).2 ≠ u₀ := by
      intro i
      by_cases hij : i = j₀
      · rw [hij]
        dsimp only [pairOf]
        rw [dif_pos rfl]
        exact ⟨ha₀_ne_u₀, hb₀_ne_u₀⟩
      · have hdisj := hL_disj (Finset.mem_univ i) (Finset.mem_univ j₀) hij
        dsimp only [Function.onFun] at hdisj
        rw [Finset.disjoint_left] at hdisj
        exact ⟨fun h => hdisj (h ▸ hpair_mem1 i) hu₀, fun h => hdisj (h ▸ hpair_mem2 i) hu₀⟩
    let srcFun : (Fin k × Bool) ⊕ Unit → Fin (2 * k) ⊕ Unit
      | Sum.inl (r, true) => Sum.inl ⟨r.val, by omega⟩
      | Sum.inl (r, false) => Sum.inl ⟨r.val + k, by omega⟩
      | Sum.inr () => Sum.inr ()
    have hsrc_inj : Function.Injective srcFun := by
      intro a b hab
      rcases a with ⟨r₁, b₁⟩ | u₁ <;> rcases b with ⟨r₂, b₂⟩ | u₂
      · have hr1 := r₁.isLt; have hr2 := r₂.isLt
        cases b₁ <;> cases b₂ <;> simp only [srcFun, Sum.inl.injEq, Fin.ext_iff] at hab
        · exact congrArg Sum.inl (Prod.ext (Fin.ext (Nat.add_right_cancel hab)) rfl)
        · omega
        · omega
        · exact congrArg Sum.inl (Prod.ext (Fin.ext hab) rfl)
      · cases b₁ <;> cases hab
      · cases b₂ <;> cases hab
      · rfl
    let tgtFun : (Fin k × Bool) ⊕ Unit → Fin (2 * k + 1)
      | Sum.inl (r, true) => (pairOf (ρ r)).1
      | Sum.inl (r, false) => (pairOf (ρ r)).2
      | Sum.inr () => u₀
    have htgt_inj : Function.Injective tgtFun := by
      intro a b hab
      rcases a with ⟨r₁, b₁⟩ | u₁ <;> rcases b with ⟨r₂, b₂⟩ | u₂
      · have hm1 : tgtFun (Sum.inl (r₁, b₁)) ∈ L (ρ r₁) := by
          cases b₁ <;> [exact hpair_mem2 (ρ r₁); exact hpair_mem1 (ρ r₁)]
        have hm2 : tgtFun (Sum.inl (r₂, b₂)) ∈ L (ρ r₂) := by
          cases b₂ <;> [exact hpair_mem2 (ρ r₂); exact hpair_mem1 (ρ r₂)]
        rw [hab] at hm1
        have hρ_eq : ρ r₁ = ρ r₂ := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hL_disj (Finset.mem_univ _) (Finset.mem_univ _) hne)) hm1 hm2
        have hr_eq : r₁ = r₂ := ρ.injective hρ_eq
        subst hr_eq
        cases b₁ <;> cases b₂ <;> simp only [tgtFun] at hab
        · rfl
        · exact ((hpair_ne (ρ r₁)) hab.symm).elim
        · exact ((hpair_ne (ρ r₁)) hab).elim
        · rfl
      · exfalso
        cases b₁ <;> simp only [tgtFun] at hab
        · exact (hpair_ne_u₀ (ρ r₁)).2 hab
        · exact (hpair_ne_u₀ (ρ r₁)).1 hab
      · exfalso
        cases b₂ <;> simp only [tgtFun] at hab
        · exact (hpair_ne_u₀ (ρ r₂)).2 hab.symm
        · exact (hpair_ne_u₀ (ρ r₂)).1 hab.symm
      · rfl
    have hcard_idx : Fintype.card ((Fin k × Bool) ⊕ Unit) = Fintype.card (Fin (2 * k) ⊕ Unit) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Fintype.card_unit, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      ring
    have hcard_tgt : Fintype.card ((Fin k × Bool) ⊕ Unit) = Fintype.card (Fin (2 * k + 1)) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Fintype.card_unit, Fintype.card_fin]
      ring
    let eSrc := Equiv.ofBijective srcFun ((Fintype.bijective_iff_injective_and_card srcFun).mpr ⟨hsrc_inj, hcard_idx⟩)
    let eTgt := Equiv.ofBijective tgtFun ((Fintype.bijective_iff_injective_and_card tgtFun).mpr ⟨htgt_inj, hcard_tgt⟩)
    let σ : (Fin (2 * k) ⊕ Unit) ≃ Fin (2 * k + 1) := eSrc.symm.trans eTgt
    have hσ_inr : σ (Sum.inr ()) = u₀ := by
      have hsrc : eSrc (Sum.inr ()) = Sum.inr () := rfl
      dsimp only [σ, Equiv.trans_apply]
      rw [← hsrc, Equiv.symm_apply_apply]
      rfl
    have hσ_inl_lt : ∀ (r : Fin k), σ (Sum.inl ⟨r.val, by omega⟩) = (pairOf (ρ r)).1 := by
      intro r
      have hsrc : eSrc (Sum.inl (r, true)) = Sum.inl ⟨r.val, by omega⟩ := rfl
      dsimp only [σ, Equiv.trans_apply]
      rw [← hsrc, Equiv.symm_apply_apply]
      rfl
    have hσ_inl_ge : ∀ (r : Fin k), σ (Sum.inl ⟨r.val + k, by omega⟩) = (pairOf (ρ r)).2 := by
      intro r
      have hsrc : eSrc (Sum.inl (r, false)) = Sum.inl ⟨r.val + k, by omega⟩ := rfl
      dsimp only [σ, Equiv.trans_apply]
      rw [← hsrc, Equiv.symm_apply_apply]
      rfl
    refine ⟨true, ρ, σ, fun r x => ?_⟩
    simp only [canonicalGraph, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq, hρ0]
      cases x with
      | inr u =>
        cases u
        rw [type2Graph_deg_zero_inr k hk, hσ_inr]
        exact ((Finset.mem_filter.mp hu₀).2).symm
      | inl y =>
        by_cases hy0 : y.val = 0
        · have hyeq : y = ⟨0, by omega⟩ := Fin.ext hy0
          rw [hyeq, type2Graph_deg_zero_start k hk, hσ_inl_lt ⟨0, by omega⟩, hρ0]
          dsimp only [pairOf]; rw [dif_pos rfl]
          exact ((Finset.mem_filter.mp ha₀_mem).2).symm
        · by_cases hyk : y.val = k
          · have hyeq : y = ⟨k, by omega⟩ := Fin.ext hyk
            have hk0 : (⟨k, by omega⟩ : Fin (2 * k)) =
                ⟨(⟨0, by omega⟩ : Fin k).val + k, by omega⟩ := Fin.ext (by simp)
            rw [hyeq, type2Graph_deg_zero_end k hk, hk0, hσ_inl_ge ⟨0, by omega⟩, hρ0]
            dsimp only [pairOf]; rw [dif_pos rfl]
            exact ((Finset.mem_filter.mp hb₀_mem).2).symm
          · by_cases hys : y.val = s₀
            · have hyeq : y = ⟨(k + 1) / 2, by omega⟩ := Fin.ext hys
              rw [hyeq, type2Graph_deg_zero_s0 k hk]
              have hσs : σ (Sum.inl ⟨s₀, by omega⟩) = v₀ := by
                have heq := hσ_inl_lt ⟨s₀, hs₀_lt⟩
                rw [hρs] at heq
                dsimp only [pairOf] at heq
                rw [dif_neg hij₀, if_pos rfl] at heq
                exact heq
              change 3 = D j₀ (σ (Sum.inl ⟨s₀, by omega⟩))
              rw [hσs, hDj₀_v₀]
            · rw [type2Graph_deg_zero_mid k hk y hy0 hyk hys]
              have hy_not_Lj₀ : σ (Sum.inl y) ∉ L j₀ := by
                intro hmem
                have hmem_erase : σ (Sum.inl y) = u₀ ∨ σ (Sum.inl y) ∈ (L j₀).erase u₀ := by
                  by_cases hu : σ (Sum.inl y) = u₀
                  · exact Or.inl hu
                  · exact Or.inr (Finset.mem_erase.mpr ⟨hu, hmem⟩)
                rcases hmem_erase with hu | he
                · have := σ.injective (hu.trans hσ_inr.symm)
                  cases this
                · rw [hLj₀_erase, Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with ha | hb
                  · have hσa : σ (Sum.inl ⟨0, by omega⟩) = a₀ := by
                      have heq := hσ_inl_lt ⟨0, by omega⟩
                      rw [hρ0] at heq
                      dsimp only [pairOf] at heq
                      rw [dif_pos rfl] at heq
                      exact heq
                    have hinj := Sum.inl.inj (σ.injective (ha.trans hσa.symm))
                    exact hy0 (congrArg Fin.val hinj)
                  · have hk0 : (⟨k, by omega⟩ : Fin (2 * k)) =
                        ⟨(⟨0, by omega⟩ : Fin k).val + k, by omega⟩ := Fin.ext (by simp)
                    have hσb : σ (Sum.inl ⟨k, by omega⟩) = b₀ := by
                      have heq := hσ_inl_ge ⟨0, by omega⟩
                      rw [hρ0] at heq
                      dsimp only [pairOf] at heq
                      rw [dif_pos rfl] at heq
                      rwa [hk0]
                    have hinj := Sum.inl.inj (σ.injective (hb.trans hσb.symm))
                    exact hyk (congrArg Fin.val hinj)
              have hy_ne_v₀ : σ (Sum.inl y) ≠ v₀ := by
                intro hv
                have hσv : σ (Sum.inl ⟨s₀, by omega⟩) = v₀ := by
                  have heq := hσ_inl_lt ⟨s₀, hs₀_lt⟩
                  rw [hρs] at heq
                  dsimp only [pairOf] at heq
                  rw [dif_neg hij₀, if_pos rfl] at heq
                  exact heq
                have hinj := Sum.inl.inj (σ.injective (hv.trans hσv.symm))
                exact hys (congrArg Fin.val hinj)
              exact (hDj₀_other (σ (Sum.inl y)) hy_not_Lj₀ hy_ne_v₀).symm
    · have hρr_ne : ρ r ≠ j₀ := by
        intro heq
        have : r = ⟨0, by omega⟩ := ρ.injective (heq.trans hρ0.symm)
        exact hr0 (congrArg Fin.val this)
      cases x with
      | inr u =>
        cases u
        rw [type2Graph_deg_pos_inr k hk r hr0]
        have hnotL : σ (Sum.inr ()) ∉ L (ρ r) := by
          rw [hσ_inr]
          have hdisj := hL_disj (Finset.mem_univ (ρ r)) (Finset.mem_univ j₀) hρr_ne
          exact fun h => (Finset.disjoint_left.mp hdisj) h hu₀
        exact (hLi_other (ρ r) hρr_ne (σ (Sum.inr ())) hnotL).symm
      | inl y =>
        by_cases hy1 : y.val = r.val
        · have hyeq : y = ⟨r.val, by omega⟩ := Fin.ext hy1
          rw [hyeq, type2Graph_deg_pos_start k hk r hr0, hσ_inl_lt r]
          exact ((Finset.mem_filter.mp (hpair_mem1 (ρ r))).2).symm
        · by_cases hy2 : y.val = r.val + k
          · have hyeq : y = ⟨r.val + k, by omega⟩ := Fin.ext hy2
            rw [hyeq, type2Graph_deg_pos_end k hk r hr0, hσ_inl_ge r]
            exact ((Finset.mem_filter.mp (hpair_mem2 (ρ r))).2).symm
          · rw [type2Graph_deg_pos_mid k hk r hr0 y hy1 hy2]
            have hy_notL : σ (Sum.inl y) ∉ L (ρ r) := by
              intro hmem
              have hL_set : L (ρ r) = {(pairOf (ρ r)).1, (pairOf (ρ r)).2} := by
                dsimp only [pairOf]
                split_ifs with h1 h2
                · exact (hρr_ne h1).elim
                · rw [h2]
                  ext z
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · intro hz
                    by_cases hzv : z = v₀
                    · exact Or.inl hzv
                    · right
                      have : z ∈ (L i₀).erase v₀ := Finset.mem_erase.mpr ⟨hzv, hz⟩
                      rw [hz₀_eq, Finset.mem_singleton] at this
                      exact this
                  · rintro (rfl | rfl) <;> [exact hi₀v; exact hz₀_mem]
                · exact (Classical.choose_spec (hL_pair (ρ r) h1)).2
              rw [hL_set, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · have hinj := Sum.inl.inj (σ.injective (h1.trans (hσ_inl_lt r).symm))
                exact hy1 (congrArg Fin.val hinj)
              · have hinj := Sum.inl.inj (σ.injective (h2.trans (hσ_inl_ge r).symm))
                exact hy2 (congrArg Fin.val hinj)
            exact (hLi_other (ρ r) hρr_ne (σ (Sum.inl y)) hy_notL).symm

end Canonical2k1

section Theorem3

private def inv2 (k x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (x + k) / 2

private lemma inv2_lt {k : ℕ} (_hk : 1 ≤ k) {x : ℕ} (hx : x < k) : inv2 k x < k := by
  dsimp only [inv2]; split_ifs <;> omega

private lemma inv2_mul {k : ℕ} (hk : k % 2 = 1) {x : ℕ} (hx : x < k) :
    (2 * inv2 k x) % k = x := by
  dsimp only [inv2]
  split_ifs with h
  · rw [show 2 * (x / 2) = x by omega, Nat.mod_eq_of_lt hx]
  · rw [show 2 * ((x + k) / 2) = x + k by omega]
    by_cases hx0 : x = 0
    · omega
    · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega

private lemma inv2_inj {k : ℕ} (hk : k % 2 = 1) {x y : ℕ} (hx : x < k) (hy : y < k)
    (h : inv2 k x = inv2 k y) : x = y := by
  rw [← inv2_mul hk hx, ← inv2_mul hk hy, h]

private lemma inv2_eq_zero_iff {k : ℕ} (_hk : 1 ≤ k) {x : ℕ} (hx : x < k) :
    inv2 k x = 0 ↔ x = 0 := by
  dsimp only [inv2]; split_ifs <;> omega

private lemma sub_mod_add_cancel {k : ℕ} (_hk : 1 ≤ k) {a b : ℕ} (ha : a < k) (hb : b < k) :
    ((a + k - b) % k + b) % k = a := by
  rw [Nat.add_mod ((a + k - b) % k) b k, Nat.mod_mod, ← Nat.add_mod,
    show a + k - b + b = a + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma sub_mod_add_cancel_gen {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (ha : a < k) (b : ℕ) :
    ((a + k - b % k) % k + b) % k = a := by
  rw [Nat.add_mod _ b k, Nat.mod_mod]
  exact sub_mod_add_cancel hk ha (Nat.mod_lt b (by omega))

private lemma mod_add_inj {m : ℕ} (hm : 0 < m) (a : ℕ) {x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (x + a) % m = (y + a) % m) : x = y := by
  set q := a / m
  set b := a % m
  have hb : b < m := Nat.mod_lt a hm
  have ha : a = m * q + b := (Nat.div_add_mod a m).symm
  have h1 : (x + a) % m = (x + b) % m := by
    rw [show x + a = (x + b) + m * q by omega, Nat.add_mul_mod_self_left]
  have h2 : (y + a) % m = (y + b) % m := by
    rw [show y + a = (y + b) + m * q by omega, Nat.add_mul_mod_self_left]
  rw [h1, h2] at h
  by_cases hxb : x + b < m <;> by_cases hyb : y + b < m
  · rw [Nat.mod_eq_of_lt hxb, Nat.mod_eq_of_lt hyb] at h; omega
  · rw [Nat.mod_eq_of_lt hxb, nat_mod_sub_of_lt (by omega) (by omega)] at h; omega
  · rw [nat_mod_sub_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hyb] at h; omega
  · rw [nat_mod_sub_of_lt (by omega) (by omega), nat_mod_sub_of_lt (by omega) (by omega)] at h
    omega

private lemma sub_mod_ne_of_ne {k : ℕ} (hk : 1 ≤ k) {a₁ a₂ : ℕ}
    (ha₁ : a₁ < k) (ha₂ : a₂ < k) (hne : a₁ ≠ a₂) (b : ℕ) :
    (a₁ + k - b % k) % k ≠ (a₂ + k - b % k) % k := by
  intro heq
  apply hne
  rw [← sub_mod_add_cancel hk ha₁ (Nat.mod_lt b (by omega)),
    ← sub_mod_add_cancel hk ha₂ (Nat.mod_lt b (by omega)), heq]

private lemma mod_2k_mod_k (k x : ℕ) (_hk : 1 ≤ k) : (x % (2 * k)) % k = x % k := by
  have hx := Nat.div_add_mod x (2 * k)
  conv_rhs =>
    rw [← hx, show 2 * k * (x / (2 * k)) + x % (2 * k) =
      x % (2 * k) + k * (2 * (x / (2 * k))) by ring, Nat.add_mul_mod_self_left]

private lemma mod_2k_mod_two (k z : ℕ) : (z % (2 * k)) % 2 = z % 2 := by
  conv_rhs =>
    rw [← Nat.div_add_mod z (2 * k),
      show 2 * k * (z / (2 * k)) + z % (2 * k) = z % (2 * k) + 2 * (k * (z / (2 * k))) by ring]
  omega

private lemma waleckiColor_pair_even_odd {k : ℕ} (hk : 1 ≤ k) (t s : ℕ) :
    waleckiColor k (2 * t) (2 * s + 1) = (t + s) % k := by
  dsimp only [waleckiColor]
  set q := (t + s) / k
  set m := (t + s) % k
  have hts : t + s = k * q + m := (Nat.div_add_mod (t + s) k).symm
  have hm : m < k := Nat.mod_lt (t + s) (by omega)
  have heq : 2 * t + (2 * s + 1) = (2 * m + 1) + (2 * k) * q := by
    rw [show 2 * t + (2 * s + 1) = 2 * (t + s) + 1 by ring, hts]; ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma waleckiColor_succ {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    waleckiColor k a (a + 1) = a % k := by
  dsimp only [waleckiColor]
  set q := a / k
  set m := a % k
  have ha : a = k * q + m := (Nat.div_add_mod a k).symm
  have hm : m < k := Nat.mod_lt a (by omega)
  have heq : a + (a + 1) = (2 * m + 1) + (2 * k) * q := by
    rw [show a + (a + 1) = 2 * a + 1 by ring, ha]; ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma waleckiColor_pred_even {k : ℕ} (_hk : 1 ≤ k) {t r : ℕ} (ht : 1 ≤ t)
    (hr : r + 1 < k) (hmod : (2 * t) % k = r + 1) :
    waleckiColor k (2 * t - 1) (2 * t) = r := by
  dsimp only [waleckiColor]
  have h2t : 2 * t = k * ((2 * t) / k) + (r + 1) := by
    have := Nat.div_add_mod (2 * t) k; rw [hmod] at this; exact this.symm
  have hdouble : 2 * (2 * t) = (2 * r + 1) + (2 * k) * ((2 * t) / k) + 1 := by
    conv_lhs => rw [h2t]
    ring
  have heq : (2 * t - 1) + 2 * t = (2 * r + 1) + (2 * k) * ((2 * t) / k) := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma waleckiColor_mod_right (k x y : ℕ) :
    waleckiColor k x (y % (2 * k)) = waleckiColor k x y := by
  dsimp only [waleckiColor]
  rw [Nat.add_mod x (y % (2 * k)) (2 * k), Nat.mod_mod, ← Nat.add_mod]

private lemma shift_adj_inl (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (r : Fin k)
    (a u₀ v₀ : ℕ) (hu : u₀ < 2 * k) (hv : v₀ < 2 * k)
    (hne : u₀ ≠ v₀) (hdiff : (u₀ + k) % (2 * k) ≠ v₀)
    (hcol : (waleckiColor k u₀ v₀ + a) % k = r.val) :
    (canonicalBackbone isType2 k hk r).Adj
      (Sum.inl ⟨(u₀ + a) % (2 * k), Nat.mod_lt _ (by omega)⟩)
      (Sum.inl ⟨(v₀ + a) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
  apply canonicalBackbone_adj_inl
  · intro heq
    exact hne (mod_add_inj (by omega) a hu hv (congrArg Fin.val heq))
  · intro heq
    have hval : ((u₀ + a) % (2 * k) + k) % (2 * k) = (v₀ + a) % (2 * k) := heq
    have hL : ((u₀ + a) % (2 * k) + k) % (2 * k) = ((u₀ + k) % (2 * k) + a) % (2 * k) := by
      rw [Nat.add_mod ((u₀ + a) % (2 * k)) k (2 * k), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((u₀ + k) % (2 * k)) a (2 * k), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_right_comm]
    rw [hL] at hval
    exact hdiff (mod_add_inj (by omega) a (Nat.mod_lt _ (by omega)) hv hval)
  · dsimp
    rw [waleckiColor_shift (by omega) u₀ v₀ a]
    exact hcol

private lemma theorem3_case1 (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (j : Fin k) :
    ∃ (u v : Fin k → Fin (2 * k) ⊕ Unit),
      (∀ r, r ≠ j → (canonicalBackbone isType2 k hk r).Adj (u r) (v r)) ∧
      (∀ r, r ≠ j → u r ≠ Sum.inr () ∧ v r ≠ Sum.inr ()) ∧
      (∀ r₁ r₂, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ →
        u r₁ ≠ u r₂ ∧ u r₁ ≠ v r₂ ∧ v r₁ ≠ u r₂ ∧ v r₁ ≠ v r₂) := by
  by_cases heven : k % 2 = 0
  · let c : ℕ := (j.val + 1) % k
    let r' : Fin k → ℕ := fun r => (r.val + k - c) % k
    let u₀ : Fin k → ℕ := fun r => if r' r % 2 = 0 then r' r else k + r' r
    let v₀ : Fin k → ℕ := fun r => u₀ r + 1
    let u : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
      Sum.inl ⟨(u₀ r + c) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let v : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
      Sum.inl ⟨(v₀ r + c) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hr'_lt : ∀ r : Fin k, r ≠ j → r' r < k - 1 := by
      intro r hrj
      have hlt : r' r < k := Nat.mod_lt _ (by omega)
      have hne : r' r ≠ k - 1 := by
        intro heq
        apply hrj
        apply Fin.ext
        have h1 : (r' r + c) % k = r.val := sub_mod_add_cancel (by omega) r.isLt (Nat.mod_lt _ (by omega))
        rw [heq] at h1
        have h2 : (k - 1 + (j.val + 1) % k) % k = j.val := by
          rw [Nat.add_mod (k - 1) ((j.val + 1) % k) k, Nat.mod_mod, ← Nat.add_mod,
            show k - 1 + (j.val + 1) = j.val + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt]
        exact h1.symm.trans h2
      omega
    have hu_lt : ∀ r : Fin k, r ≠ j → u₀ r < 2 * k := fun r hrj => by
      have := hr'_lt r hrj; dsimp only [u₀]; split_ifs <;> omega
    have hv_lt : ∀ r : Fin k, r ≠ j → v₀ r < 2 * k := fun r hrj => by
      have := hr'_lt r hrj; dsimp only [v₀, u₀]; split_ifs <;> omega
    have hr'_inj : ∀ {r₁ r₂ : Fin k}, r' r₁ = r' r₂ → r₁ = r₂ := by
      intro r₁ r₂ heq
      apply Fin.ext
      have h1 := sub_mod_add_cancel (by omega) r₁.isLt (Nat.mod_lt (j.val + 1) (by omega) : c < k)
      have h2 := sub_mod_add_cancel (by omega) r₂.isLt (Nat.mod_lt (j.val + 1) (by omega) : c < k)
      change (r' r₁ + c) % k = r₁.val at h1
      change (r' r₂ + c) % k = r₂.val at h2
      rw [← h1, ← h2, heq]
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro r hrj
      apply shift_adj_inl isType2 k hk r c (u₀ r) (v₀ r) (hu_lt r hrj) (hv_lt r hrj)
      · dsimp only [v₀]; omega
      · have hlt := hr'_lt r hrj
        dsimp only [u₀, v₀]
        split_ifs with hp
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega
      · have hcol_u : waleckiColor k (u₀ r) (v₀ r) = r' r := by
          dsimp only [v₀]
          rw [waleckiColor_succ (by omega)]
          dsimp only [u₀]
          split_ifs with hp
          · exact Nat.mod_eq_of_lt (by have := hr'_lt r hrj; omega)
          · rw [Nat.add_comm k (r' r), Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by have := hr'_lt r hrj; omega)
        rw [hcol_u]
        exact sub_mod_add_cancel (by omega) r.isLt (Nat.mod_lt _ (by omega))
    · intro r _
      exact ⟨by simp [u], by simp [v]⟩
    · intro r₁ r₂ hr₁ hr₂ hr12
      have hr'_ne : r' r₁ ≠ r' r₂ := fun h => hr12 (hr'_inj h)
      have h1 := hr'_lt r₁ hr₁
      have h2 := hr'_lt r₂ hr₂
      have hu1 := hu_lt r₁ hr₁
      have hu2 := hu_lt r₂ hr₂
      have hv1 := hv_lt r₁ hr₁
      have hv2 := hv_lt r₂ hr₂
      have hdisj : u₀ r₁ ≠ u₀ r₂ ∧ u₀ r₁ ≠ v₀ r₂ ∧ v₀ r₁ ≠ u₀ r₂ ∧ v₀ r₁ ≠ v₀ r₂ := by
        dsimp only [v₀, u₀]
        split_ifs with hp1 hp2 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq
        exact hdisj.1 (mod_add_inj (by omega) c hu1 hu2 (congrArg Fin.val (Sum.inl.inj heq)))
      · intro heq
        exact hdisj.2.1 (mod_add_inj (by omega) c hu1 hv2 (congrArg Fin.val (Sum.inl.inj heq)))
      · intro heq
        exact hdisj.2.2.1 (mod_add_inj (by omega) c hv1 hu2 (congrArg Fin.val (Sum.inl.inj heq)))
      · intro heq
        exact hdisj.2.2.2 (mod_add_inj (by omega) c hv1 hv2 (congrArg Fin.val (Sum.inl.inj heq)))
  · have hodd : k % 2 = 1 := by omega
    have hk3 : 3 ≤ k := by omega
    let t : Fin k → ℕ := fun r => inv2 k r.val
    have ht_lt : ∀ r : Fin k, t r < k := fun r => inv2_lt (by omega) r.isLt
    let u : Fin k → Fin (2 * k) ⊕ Unit := fun r => Sum.inl ⟨2 * t r, by have := ht_lt r; omega⟩
    let v : Fin k → Fin (2 * k) ⊕ Unit := fun r => Sum.inl ⟨2 * t r + 1, by have := ht_lt r; omega⟩
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro r _
      apply canonicalBackbone_adj_inl
      · simp only [ne_eq, Fin.ext_iff]; omega
      · have htr := ht_lt r
        dsimp
        by_cases hlt : 2 * t r + k < 2 * k
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega
      · dsimp
        rw [waleckiColor_succ (by omega)]
        exact inv2_mul hodd r.isLt
    · intro r _
      exact ⟨by simp [u], by simp [v]⟩
    · intro r₁ r₂ _ _ hr12
      have ht_ne : t r₁ ≠ t r₂ := fun h => hr12 (Fin.ext (inv2_inj hodd r₁.isLt r₂.isLt h))
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · intro heq
          have hval := congrArg Fin.val (Sum.inl.inj heq)
          dsimp at hval
          omega

private lemma theorem3_case2_even (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0)
    (j : Fin k) (w₀ : Fin (2 * k)) :
    ∃ (u v : Fin k → Fin (2 * k) ⊕ Unit),
      (∀ r, r ≠ j → (canonicalBackbone isType2 k hk r).Adj (u r) (v r)) ∧
      (∀ r, r ≠ j → u r ≠ Sum.inl w₀ ∧ v r ≠ Sum.inl w₀) ∧
      (∀ r₁ r₂, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ →
        u r₁ ≠ u r₂ ∧ u r₁ ≠ v r₂ ∧ v r₁ ≠ u r₂ ∧ v r₁ ≠ v r₂) := by
  let w_mod : ℕ := w₀.val % k
  have hw_mod : w_mod < k := Nat.mod_lt _ (by omega)
  let j_tilde : ℕ := (j.val + k - w_mod) % k
  have hj_tilde : j_tilde < k := Nat.mod_lt _ (by omega)
  let c_shift : ℕ := (j_tilde + 1) % k
  have hc_shift : c_shift < k := Nat.mod_lt _ (by omega)
  let r_tilde : Fin k → ℕ := fun r => (r.val + k - w_mod) % k
  let c_tilde : Fin k → ℕ := fun r => (r_tilde r + k - c_shift) % k
  let t : Fin k → ℕ := fun r => if c_tilde r % 2 = 1 then (c_tilde r + 1) / 2 else (c_tilde r + k) / 2
  let s₀ : Fin k → ℕ := fun r => if c_tilde r % 2 = 1 then (c_tilde r - 1) / 2 else (c_tilde r + k) / 2
  let s : Fin k → ℕ := fun r => (s₀ r + c_shift) % k
  let u₀ : Fin k → ℕ := fun r => 2 * t r
  let v₀ : Fin k → ℕ := fun r => 2 * s r + 1
  let u : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
    Sum.inl ⟨(u₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let v : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
    Sum.inl ⟨(v₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hr_tilde_lt : ∀ r : Fin k, r_tilde r < k := fun _ => Nat.mod_lt _ (by omega)
  have hr_tilde_ne : ∀ r : Fin k, r ≠ j → r_tilde r ≠ j_tilde :=
    fun r hrj => sub_mod_ne_of_ne (by omega) r.isLt j.isLt (fun h => hrj (Fin.ext h)) w₀.val
  have hc_tilde_lt : ∀ r : Fin k, r ≠ j → c_tilde r < k - 1 := by
    intro r hrj
    have hlt : c_tilde r < k := Nat.mod_lt _ (by omega)
    have hne : c_tilde r ≠ k - 1 := by
      intro heq
      apply hr_tilde_ne r hrj
      have h1 : (c_tilde r + c_shift) % k = r_tilde r :=
        sub_mod_add_cancel (by omega) (hr_tilde_lt r) hc_shift
      rw [heq] at h1
      have h2 : (k - 1 + (j_tilde + 1) % k) % k = j_tilde := by
        rw [Nat.add_mod (k - 1) ((j_tilde + 1) % k) k, Nat.mod_mod, ← Nat.add_mod,
          show k - 1 + (j_tilde + 1) = j_tilde + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj_tilde]
      exact h1.symm.trans h2
    omega
  have ht_pos : ∀ r : Fin k, r ≠ j → 1 ≤ t r := fun r hrj => by
    have := hc_tilde_lt r hrj; dsimp only [t]; split_ifs <;> omega
  have ht_lt : ∀ r : Fin k, r ≠ j → t r < k := fun r hrj => by
    have := hc_tilde_lt r hrj; dsimp only [t]; split_ifs <;> omega
  have hs₀_lt : ∀ r : Fin k, r ≠ j → s₀ r < k := fun r hrj => by
    have := hc_tilde_lt r hrj; dsimp only [s₀]; split_ifs <;> omega
  have hu₀_lt : ∀ r : Fin k, r ≠ j → u₀ r < 2 * k := fun r hrj => by
    have := ht_lt r hrj; dsimp only [u₀]; omega
  have hv₀_lt : ∀ r : Fin k, r ≠ j → v₀ r < 2 * k := fun r hrj => by
    have : s r < k := Nat.mod_lt _ (by omega); dsimp only [v₀]; omega
  have hts₀_mod : ∀ r : Fin k, r ≠ j → (t r + s₀ r) % k = c_tilde r := by
    intro r hrj
    have hlt := hc_tilde_lt r hrj
    dsimp only [t, s₀]
    split_ifs with hp
    · rw [show (c_tilde r + 1) / 2 + (c_tilde r - 1) / 2 = c_tilde r by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show (c_tilde r + k) / 2 + (c_tilde r + k) / 2 = c_tilde r + k by omega,
        Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hc_tilde_inj : ∀ {r₁ r₂ : Fin k}, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ → c_tilde r₁ ≠ c_tilde r₂ := by
    intro r₁ r₂ _ _ hr12
    apply sub_mod_ne_of_ne (by omega) (hr_tilde_lt r₁) (hr_tilde_lt r₂)
    exact sub_mod_ne_of_ne (by omega) r₁.isLt r₂.isLt (fun h => hr12 (Fin.ext h)) w₀.val
  have ht_inj : ∀ {r₁ r₂ : Fin k}, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ → t r₁ ≠ t r₂ := by
    intro r₁ r₂ hr₁ hr₂ hr12
    have hc := hc_tilde_inj hr₁ hr₂ hr12
    have h1 := hc_tilde_lt r₁ hr₁
    have h2 := hc_tilde_lt r₂ hr₂
    dsimp only [t]
    split_ifs with hp1 hp2 <;> omega
  have hs_inj : ∀ {r₁ r₂ : Fin k}, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ → s r₁ ≠ s r₂ := by
    intro r₁ r₂ hr₁ hr₂ hr12 heq
    have hc := hc_tilde_inj hr₁ hr₂ hr12
    have h1 := hc_tilde_lt r₁ hr₁
    have h2 := hc_tilde_lt r₂ hr₂
    have hs₀_eq : s₀ r₁ = s₀ r₂ :=
      mod_add_inj (by omega) c_shift (hs₀_lt r₁ hr₁) (hs₀_lt r₂ hr₂) heq
    dsimp only [s₀] at hs₀_eq
    split_ifs at hs₀_eq with hp1 hp2 <;> omega
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro r hrj
    apply shift_adj_inl isType2 k hk r w₀.val (u₀ r) (v₀ r) (hu₀_lt r hrj) (hv₀_lt r hrj)
    · dsimp only [u₀, v₀]; omega
    · have htk := ht_lt r hrj
      have hsk : s r < k := Nat.mod_lt _ (by omega)
      dsimp only [u₀, v₀]
      by_cases hlt : 2 * t r + k < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega
    · have hcol : waleckiColor k (u₀ r) (v₀ r) = r_tilde r := by
        dsimp only [u₀, v₀]
        rw [waleckiColor_pair_even_odd (by omega)]
        dsimp only [s]
        rw [Nat.add_mod (t r) ((s₀ r + c_shift) % k) k, Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc, Nat.add_mod (t r + s₀ r) c_shift k, hts₀_mod r hrj,
          Nat.mod_eq_of_lt hc_shift]
        exact sub_mod_add_cancel (by omega) (hr_tilde_lt r) hc_shift
      rw [hcol]
      exact sub_mod_add_cancel_gen (by omega) r.isLt w₀.val
  · intro r hrj
    have hu_pos := ht_pos r hrj
    have hu_lt := hu₀_lt r hrj
    have hv_lt := hv₀_lt r hrj
    have hw_eq : (0 + w₀.val) % (2 * k) = w₀.val := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt w₀.isLt
    refine ⟨?_, ?_⟩
    · intro heq
      have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
      have := mod_add_inj (by omega) w₀.val hu_lt (by omega : 0 < 2 * k) hval
      dsimp only [u₀] at this; omega
    · intro heq
      have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
      have := mod_add_inj (by omega) w₀.val hv_lt (by omega : 0 < 2 * k) hval
      dsimp only [v₀] at this; omega
  · intro r₁ r₂ hr₁ hr₂ hr12
    have hu1 := hu₀_lt r₁ hr₁
    have hu2 := hu₀_lt r₂ hr₂
    have hv1 := hv₀_lt r₁ hr₁
    have hv2 := hv₀_lt r₂ hr₂
    have htne := ht_inj hr₁ hr₂ hr12
    have hsne := hs_inj hr₁ hr₂ hr12
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have := mod_add_inj (by omega) w₀.val hu1 hu2 (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [u₀] at this; omega
    · intro heq
      have := mod_add_inj (by omega) w₀.val hu1 hv2 (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [u₀, v₀] at this; omega
    · intro heq
      have := mod_add_inj (by omega) w₀.val hv1 hu2 (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [u₀, v₀] at this; omega
    · intro heq
      have := mod_add_inj (by omega) w₀.val hv1 hv2 (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [v₀] at this; omega

private lemma theorem3_case2_odd_ne (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (j : Fin k) (w₀ : Fin (2 * k))
    (hj : (j.val + k - w₀.val % k) % k ≠ (k - 1) / 2) :
    ∃ (u v : Fin k → Fin (2 * k) ⊕ Unit),
      (∀ r, r ≠ j → (canonicalBackbone isType2 k hk r).Adj (u r) (v r)) ∧
      (∀ r, r ≠ j → u r ≠ Sum.inl w₀ ∧ v r ≠ Sum.inl w₀) ∧
      (∀ r₁ r₂, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ →
        u r₁ ≠ u r₂ ∧ u r₁ ≠ v r₂ ∧ v r₁ ≠ u r₂ ∧ v r₁ ≠ v r₂) := by
  have hk3 : 3 ≤ k := by omega
  let w_mod : ℕ := w₀.val % k
  let j_tilde : ℕ := (j.val + k - w_mod) % k
  have hj_lt : j_tilde < k := Nat.mod_lt _ (by omega)
  let r_tilde : Fin k → ℕ := fun r => (r.val + k - w_mod) % k
  have hr_lt : ∀ r : Fin k, r_tilde r < k := fun _ => Nat.mod_lt _ (by omega)
  let arg : Fin k → ℕ := fun r => (r_tilde r + k - j_tilde) % k
  let t : Fin k → ℕ := fun r => inv2 k (arg r)
  let d : ℕ := 2 * j_tilde + 1
  have hd_lt : d < 2 * k := by dsimp only [d]; omega
  have hd_ne_k : d ≠ k := by
    change j_tilde ≠ (k - 1) / 2 at hj
    dsimp only [d]; omega
  let u₀ : Fin k → ℕ := fun r => 2 * t r
  let v₀ : Fin k → ℕ := fun r => (2 * t r + d) % (2 * k)
  let u : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
    Sum.inl ⟨(u₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let v : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
    Sum.inl ⟨(v₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have harg_ne : ∀ r : Fin k, r ≠ j → arg r ≠ 0 := by
    intro r hrj heq
    apply hrj
    apply Fin.ext
    have h1 := sub_mod_add_cancel (by omega) (hr_lt r) hj_lt
    change (arg r + j_tilde) % k = r_tilde r at h1
    rw [heq, Nat.zero_add, Nat.mod_eq_of_lt hj_lt] at h1
    have h2 := sub_mod_add_cancel (by omega) r.isLt (Nat.mod_lt w₀.val (by omega) : w_mod < k)
    have h3 := sub_mod_add_cancel (by omega) j.isLt (Nat.mod_lt w₀.val (by omega) : w_mod < k)
    change (r_tilde r + w_mod) % k = r.val at h2
    change (j_tilde + w_mod) % k = j.val at h3
    rw [← h2, ← h3, h1]
  have ht_pos : ∀ r : Fin k, r ≠ j → 1 ≤ t r := by
    intro r hrj
    have hne := harg_ne r hrj
    have h0 := (inv2_eq_zero_iff (by omega) (Nat.mod_lt _ (by omega))).not.mpr hne
    change t r ≠ 0 at h0
    omega
  have ht_lt : ∀ r : Fin k, t r < k := fun r => inv2_lt (by omega) (Nat.mod_lt _ (by omega))
  have hu₀_lt : ∀ r : Fin k, u₀ r < 2 * k := fun r => by have := ht_lt r; dsimp only [u₀]; omega
  have hv₀_lt : ∀ r : Fin k, v₀ r < 2 * k := fun r => Nat.mod_lt _ (by omega)
  have hv₀_odd : ∀ r : Fin k, v₀ r % 2 = 1 := fun r => by
    dsimp only [v₀, d]
    rw [mod_2k_mod_two]
    omega
  have ht_inj : ∀ {r₁ r₂ : Fin k}, r₁ ≠ r₂ → t r₁ ≠ t r₂ := by
    intro r₁ r₂ hr12 heq
    have harg_eq := inv2_inj hodd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    have hr_ne := sub_mod_ne_of_ne (by omega) r₁.isLt r₂.isLt (fun h => hr12 (Fin.ext h)) w₀.val
    change r_tilde r₁ ≠ r_tilde r₂ at hr_ne
    have harg_mod : (r_tilde r₁ + k - j_tilde % k) % k = (r_tilde r₂ + k - j_tilde % k) % k := by
      rw [Nat.mod_eq_of_lt hj_lt]; exact harg_eq
    exact sub_mod_ne_of_ne (by omega) (hr_lt r₁) (hr_lt r₂) hr_ne j_tilde harg_mod
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro r hrj
    apply shift_adj_inl isType2 k hk r w₀.val (u₀ r) (v₀ r) (hu₀_lt r) (hv₀_lt r)
    · have := hv₀_odd r; dsimp only [u₀]; omega
    · intro heq
      have h1 : (u₀ r + k) % (2 * k) = (k + 2 * t r) % (2 * k) := by
        dsimp only [u₀]; rw [Nat.add_comm]
      have h2 : v₀ r = (d + 2 * t r) % (2 * k) := by
        dsimp only [v₀]; rw [Nat.add_comm]
      rw [h1, h2] at heq
      exact hd_ne_k (mod_add_inj (by omega) (2 * t r) (by omega) hd_lt heq).symm
    · have hcol : waleckiColor k (u₀ r) (v₀ r) = r_tilde r := by
        dsimp only [u₀, v₀, d]
        rw [waleckiColor_mod_right,
          show 2 * t r + (2 * j_tilde + 1) = 2 * (t r + j_tilde) + 1 by ring,
          waleckiColor_pair_even_odd (by omega),
          show t r + (t r + j_tilde) = 2 * t r + j_tilde by ring,
          Nat.add_mod (2 * t r) j_tilde k]
        dsimp only [t]
        rw [inv2_mul hodd (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt hj_lt]
        exact sub_mod_add_cancel (by omega) (hr_lt r) hj_lt
      rw [hcol]
      exact sub_mod_add_cancel_gen (by omega) r.isLt w₀.val
  · intro r hrj
    have hpos := ht_pos r hrj
    have hodd_v := hv₀_odd r
    have hw_eq : (0 + w₀.val) % (2 * k) = w₀.val := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt w₀.isLt
    refine ⟨?_, ?_⟩
    · intro heq
      have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
      have := mod_add_inj (by omega) w₀.val (hu₀_lt r) (by omega : 0 < 2 * k) hval
      dsimp only [u₀] at this; omega
    · intro heq
      have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
      have := mod_add_inj (by omega) w₀.val (hv₀_lt r) (by omega : 0 < 2 * k) hval
      omega
  · intro r₁ r₂ _ _ hr12
    have htne := ht_inj hr12
    have hodd1 := hv₀_odd r₁
    have hodd2 := hv₀_odd r₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have := mod_add_inj (by omega) w₀.val (hu₀_lt r₁) (hu₀_lt r₂)
        (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [u₀] at this; omega
    · intro heq
      have := mod_add_inj (by omega) w₀.val (hu₀_lt r₁) (hv₀_lt r₂)
        (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [u₀] at this; omega
    · intro heq
      have := mod_add_inj (by omega) w₀.val (hv₀_lt r₁) (hu₀_lt r₂)
        (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [u₀] at this; omega
    · intro heq
      have hval := mod_add_inj (by omega) w₀.val (hv₀_lt r₁) (hv₀_lt r₂)
        (congrArg Fin.val (Sum.inl.inj heq))
      dsimp only [v₀] at hval
      have := mod_add_inj (by omega) d (hu₀_lt r₁) (hu₀_lt r₂) hval
      dsimp only [u₀] at this
      omega

private lemma theorem3_case2_odd_eq (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (j : Fin k) (w₀ : Fin (2 * k))
    (hj : (j.val + k - w₀.val % k) % k = (k - 1) / 2) :
    ∃ (u v : Fin k → Fin (2 * k) ⊕ Unit),
      (∀ r, r ≠ j → (canonicalBackbone isType2 k hk r).Adj (u r) (v r)) ∧
      (∀ r, r ≠ j → u r ≠ Sum.inl w₀ ∧ v r ≠ Sum.inl w₀) ∧
      (∀ r₁ r₂, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ →
        u r₁ ≠ u r₂ ∧ u r₁ ≠ v r₂ ∧ v r₁ ≠ u r₂ ∧ v r₁ ≠ v r₂) := by
  have hk3 : 3 ≤ k := by omega
  let w_mod : ℕ := w₀.val % k
  let j_tilde : ℕ := (j.val + k - w_mod) % k
  let r_tilde : Fin k → ℕ := fun r => (r.val + k - w_mod) % k
  have hr_lt : ∀ r : Fin k, r_tilde r < k := fun _ => Nat.mod_lt _ (by omega)
  have hr_ne_j : ∀ r : Fin k, r ≠ j → r_tilde r ≠ (k - 1) / 2 := by
    intro r hrj
    rw [← hj]
    exact sub_mod_ne_of_ne (by omega) r.isLt j.isLt (fun h => hrj (Fin.ext h)) w₀.val
  have hw_eq : (0 + w₀.val) % (2 * k) = w₀.val := by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt w₀.isLt
  cases isType2
  · let t : Fin k → ℕ := fun r => inv2 k ((r_tilde r + 1) % k)
    let u₀ : Fin k → ℕ := fun r => if r_tilde r = k - 1 then 0 else 2 * t r - 1
    let v₀ : Fin k → ℕ := fun r => if r_tilde r = k - 1 then 2 * k - 1 else 2 * t r
    let u : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
      if r_tilde r = k - 1 then Sum.inr ()
      else Sum.inl ⟨(u₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let v : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
      Sum.inl ⟨(v₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have ht_pos : ∀ r : Fin k, r_tilde r ≠ k - 1 → 1 ≤ t r := by
      intro r hne
      have hlt := hr_lt r
      have harg_ne : (r_tilde r + 1) % k ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h0 := (inv2_eq_zero_iff (by omega) (Nat.mod_lt _ (by omega))).not.mpr harg_ne
      change t r ≠ 0 at h0; omega
    have ht_lt : ∀ r : Fin k, t r < k := fun r => inv2_lt (by omega) (Nat.mod_lt _ (by omega))
    have hu₀_lt : ∀ r : Fin k, u₀ r < 2 * k := fun r => by
      dsimp only [u₀]
      split_ifs
      · omega
      · have := ht_lt r; omega
    have hv₀_lt : ∀ r : Fin k, v₀ r < 2 * k := fun r => by
      dsimp only [v₀]
      split_ifs
      · omega
      · have := ht_lt r; omega
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro r hrj
      dsimp only [u, v]
      by_cases htop : r_tilde r = k - 1
      · simp only [htop, ↓reduceIte]
        apply canonicalBackbone_adj_inr_type1
        dsimp only [v₀]
        simp only [htop, ↓reduceIte]
        rw [mod_2k_mod_k k (2 * k - 1 + w₀.val) (by omega)]
        have hsum : 2 * k - 1 + w₀.val = ((r_tilde r + w_mod) + (w₀.val - w_mod)) + k := by
          have := Nat.mod_le w₀.val k; omega
        rw [hsum, Nat.add_mod_right]
        have hw_div : k ∣ w₀.val - w_mod := by
          have := Nat.div_add_mod w₀.val k; refine ⟨w₀.val / k, by omega⟩
        obtain ⟨q, hq⟩ := hw_div
        rw [hq, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
          sub_mod_add_cancel (by omega) r.isLt (Nat.mod_lt w₀.val (by omega))]
      · simp only [htop, ↓reduceIte]
        have hpos := ht_pos r htop
        have hlt_r := hr_lt r
        apply shift_adj_inl false k hk r w₀.val (u₀ r) (v₀ r) (hu₀_lt r) (hv₀_lt r)
        · dsimp only [u₀, v₀]; simp only [htop, ↓reduceIte]; omega
        · have ht_k := ht_lt r
          dsimp only [u₀, v₀]; simp only [htop, ↓reduceIte]
          by_cases hsum : 2 * t r - 1 + k < 2 * k
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega
        · have hcol : waleckiColor k (u₀ r) (v₀ r) = r_tilde r := by
            dsimp only [u₀, v₀]; simp only [htop, ↓reduceIte]
            apply waleckiColor_pred_even (by omega) hpos (by omega)
            dsimp only [t]
            rw [inv2_mul hodd (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt (by omega)]
          rw [hcol]
          exact sub_mod_add_cancel_gen (by omega) r.isLt w₀.val
    · intro r _
      dsimp only [u, v]
      split_ifs with htop
      · refine ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
        intro heq
        have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
        have := mod_add_inj (by omega) w₀.val (hv₀_lt r) (by omega : 0 < 2 * k) hval
        dsimp only [v₀] at this; simp only [htop, ↓reduceIte] at this; omega
      · have hpos := ht_pos r htop
        refine ⟨?_, ?_⟩ <;>
        · intro heq
          have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
          have := mod_add_inj (by omega) w₀.val (by first | exact hu₀_lt r | exact hv₀_lt r)
            (by omega : 0 < 2 * k) hval
          dsimp only [u₀, v₀] at this; simp only [htop, ↓reduceIte] at this; omega
    · intro r₁ r₂ _ _ hr12
      have hr_ne := sub_mod_ne_of_ne (by omega) r₁.isLt r₂.isLt (fun h => hr12 (Fin.ext h)) w₀.val
      change r_tilde r₁ ≠ r_tilde r₂ at hr_ne
      dsimp only [u, v]
      by_cases h1 : r_tilde r₁ = k - 1 <;> by_cases h2 : r_tilde r₂ = k - 1
      · exact (hr_ne (h1.trans h2.symm)).elim
      · have hpos2 := ht_pos r₂ h2
        have htk2 := ht_lt r₂
        refine ⟨by simp [h1, h2], by simp [h1], ?_, ?_⟩ <;>
        · intro heq
          try simp only [h2, ↓reduceIte] at heq
          have hval := mod_add_inj (by omega) w₀.val (hv₀_lt r₁)
            (by first | exact hu₀_lt r₂ | exact hv₀_lt r₂)
            (congrArg Fin.val (Sum.inl.inj heq))
          dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
      · have hpos1 := ht_pos r₁ h1
        have htk1 := ht_lt r₁
        refine ⟨by simp [h1, h2], ?_, by simp [h2], ?_⟩ <;>
        · intro heq
          try simp only [h1, ↓reduceIte] at heq
          have hval := mod_add_inj (by omega) w₀.val
            (by first | exact hu₀_lt r₁ | exact hv₀_lt r₁) (hv₀_lt r₂)
            (congrArg Fin.val (Sum.inl.inj heq))
          dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
      · have htne : t r₁ ≠ t r₂ := by
          intro heq
          have harg_eq := inv2_inj hodd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
          have hlt1 := hr_lt r₁
          have hlt2 := hr_lt r₂
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at harg_eq
          exact hr_ne (by omega)
        simp only [h1, h2, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · intro heq
          have hval := mod_add_inj (by omega) w₀.val
            (by first | exact hu₀_lt r₁ | exact hv₀_lt r₁)
            (by first | exact hu₀_lt r₂ | exact hv₀_lt r₂)
            (congrArg Fin.val (Sum.inl.inj heq))
          dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
  · by_cases hw0 : w₀.val % k = 0
    · let t_star : ℕ := inv2 k ((k + 1) / 2)
      have ht_star_lt : t_star < k := inv2_lt (by omega) (by omega)
      have ht_star_pos : 1 ≤ t_star := by
        have h0 := (inv2_eq_zero_iff (by omega) (by omega : (k + 1) / 2 < k)).not.mpr (by omega)
        change t_star ≠ 0 at h0; omega
      have ht_star_mul : (2 * t_star) % k = (k + 1) / 2 := inv2_mul hodd (by omega)
      let t : Fin k → ℕ := fun r => inv2 k ((r_tilde r + 1) % k)
      let u₀ : Fin k → ℕ := fun r => if r_tilde r = k - 1 then 0 else 2 * t r - 1
      let v₀ : Fin k → ℕ := fun r => if r_tilde r = k - 1 then 2 * t_star - 1 else 2 * t r
      let u : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
        if r_tilde r = k - 1 then Sum.inr ()
        else Sum.inl ⟨(u₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let v : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
        Sum.inl ⟨(v₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have ht_pos : ∀ r : Fin k, r_tilde r ≠ k - 1 → 1 ≤ t r := by
        intro r hne
        have hlt := hr_lt r
        have harg_ne : (r_tilde r + 1) % k ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h0 := (inv2_eq_zero_iff (by omega) (Nat.mod_lt _ (by omega))).not.mpr harg_ne
        change t r ≠ 0 at h0; omega
      have ht_lt : ∀ r : Fin k, t r < k := fun r => inv2_lt (by omega) (Nat.mod_lt _ (by omega))
      have ht_ne_star : ∀ r : Fin k, r ≠ j → r_tilde r ≠ k - 1 → t r ≠ t_star := by
        intro r hrj htop heq
        have harg_eq := inv2_inj hodd (Nat.mod_lt _ (by omega)) (by omega : (k + 1) / 2 < k) heq
        have hlt := hr_lt r
        rw [Nat.mod_eq_of_lt (by omega)] at harg_eq
        exact hr_ne_j r hrj (by omega)
      have hu₀_lt : ∀ r : Fin k, u₀ r < 2 * k := fun r => by
        dsimp only [u₀]
        split_ifs
        · omega
        · have := ht_lt r; omega
      have hv₀_lt : ∀ r : Fin k, v₀ r < 2 * k := fun r => by
        dsimp only [v₀]
        split_ifs
        · omega
        · have := ht_lt r; omega
      refine ⟨u, v, ?_, ?_, ?_⟩
      · intro r hrj
        dsimp only [u, v]
        by_cases htop : r_tilde r = k - 1
        · have hr_val : r.val = k - 1 := by
            have h1 := sub_mod_add_cancel (by omega) r.isLt (Nat.mod_lt w₀.val (by omega) : w_mod < k)
            change (r_tilde r + w₀.val % k) % k = r.val at h1
            rw [htop, hw0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h1
            exact h1.symm
          have hr_ne0 : r.val ≠ 0 := by omega
          simp only [htop, ↓reduceIte]
          apply canonicalBackbone_adj_inr_type2 k hk r hr_ne0
          dsimp only [v₀]; simp only [htop, ↓reduceIte]
          rw [mod_2k_mod_k k (2 * t_star - 1 + w₀.val) (by omega),
            Nat.add_mod (2 * t_star - 1) w₀.val k, hw0, Nat.add_zero, Nat.mod_mod]
          have h2ts : 2 * t_star = k * ((2 * t_star) / k) + (k + 1) / 2 := by
            have := Nat.div_add_mod (2 * t_star) k; rw [ht_star_mul] at this; exact this.symm
          have hsum_ts : 2 * t_star - 1 = (k - 1) / 2 + k * ((2 * t_star) / k) := by omega
          have hL : (2 * t_star - 1) % k = (k - 1) / 2 := by
            rw [hsum_ts, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hR : (r.val + (k + 1) / 2) % k = (k - 1) / 2 := by
            rw [hr_val, show k - 1 + (k + 1) / 2 = (k - 1) / 2 + k * 1 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          exact hL.trans hR.symm
        · simp only [htop, ↓reduceIte]
          have hpos := ht_pos r htop
          have hlt_r := hr_lt r
          apply shift_adj_inl true k hk r w₀.val (u₀ r) (v₀ r) (hu₀_lt r) (hv₀_lt r)
          · dsimp only [u₀, v₀]; simp only [htop, ↓reduceIte]; omega
          · have ht_k := ht_lt r
            dsimp only [u₀, v₀]; simp only [htop, ↓reduceIte]
            by_cases hsum : 2 * t r - 1 + k < 2 * k
            · rw [Nat.mod_eq_of_lt hsum]; omega
            · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega
          · have hcol : waleckiColor k (u₀ r) (v₀ r) = r_tilde r := by
              dsimp only [u₀, v₀]; simp only [htop, ↓reduceIte]
              apply waleckiColor_pred_even (by omega) hpos (by omega)
              dsimp only [t]
              rw [inv2_mul hodd (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt (by omega)]
            rw [hcol]
            exact sub_mod_add_cancel_gen (by omega) r.isLt w₀.val
      · intro r _
        dsimp only [u, v]
        split_ifs with htop
        · refine ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
          intro heq
          have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
          have := mod_add_inj (by omega) w₀.val (hv₀_lt r) (by omega : 0 < 2 * k) hval
          dsimp only [v₀] at this; simp only [htop, ↓reduceIte] at this; omega
        · have hpos := ht_pos r htop
          refine ⟨?_, ?_⟩ <;>
          · intro heq
            have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
            have := mod_add_inj (by omega) w₀.val
              (by first | exact hu₀_lt r | exact hv₀_lt r) (by omega : 0 < 2 * k) hval
            dsimp only [u₀, v₀] at this; simp only [htop, ↓reduceIte] at this; omega
      · intro r₁ r₂ hr₁ hr₂ hr12
        have hr_ne := sub_mod_ne_of_ne (by omega) r₁.isLt r₂.isLt (fun h => hr12 (Fin.ext h)) w₀.val
        change r_tilde r₁ ≠ r_tilde r₂ at hr_ne
        dsimp only [u, v]
        by_cases h1 : r_tilde r₁ = k - 1 <;> by_cases h2 : r_tilde r₂ = k - 1
        · exact (hr_ne (h1.trans h2.symm)).elim
        · have htne := ht_ne_star r₂ hr₂ h2
          refine ⟨by simp [h1, h2], by simp [h1], ?_, ?_⟩ <;>
          · intro heq
            try simp only [h2, ↓reduceIte] at heq
            have hval := mod_add_inj (by omega) w₀.val (hv₀_lt r₁)
              (by first | exact hu₀_lt r₂ | exact hv₀_lt r₂)
              (congrArg Fin.val (Sum.inl.inj heq))
            dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
        · have htne := ht_ne_star r₁ hr₁ h1
          refine ⟨by simp [h1, h2], ?_, by simp [h2], ?_⟩ <;>
          · intro heq
            try simp only [h1, ↓reduceIte] at heq
            have hval := mod_add_inj (by omega) w₀.val
              (by first | exact hu₀_lt r₁ | exact hv₀_lt r₁) (hv₀_lt r₂)
              (congrArg Fin.val (Sum.inl.inj heq))
            dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
        · have htne : t r₁ ≠ t r₂ := by
            intro heq
            have harg_eq := inv2_inj hodd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
            have hlt1 := hr_lt r₁
            have hlt2 := hr_lt r₂
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at harg_eq
            exact hr_ne (by omega)
          simp only [h1, h2, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          · intro heq
            have hval := mod_add_inj (by omega) w₀.val
              (by first | exact hu₀_lt r₁ | exact hv₀_lt r₁)
              (by first | exact hu₀_lt r₂ | exact hv₀_lt r₂)
              (congrArg Fin.val (Sum.inl.inj heq))
            dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
    · let t_star : ℕ := inv2 k ((k - 1) / 2)
      have ht_star_lt : t_star < k := inv2_lt (by omega) (by omega)
      have ht_star_pos : 1 ≤ t_star := by
        have h0 := (inv2_eq_zero_iff (by omega) (by omega : (k - 1) / 2 < k)).not.mpr (by omega)
        change t_star ≠ 0 at h0; omega
      have ht_star_mul : (2 * t_star) % k = (k - 1) / 2 := inv2_mul hodd (by omega)
      let t : Fin k → ℕ := fun r => inv2 k (r_tilde r)
      let u₀ : Fin k → ℕ := fun r => if r_tilde r = 0 then 0 else 2 * t r
      let v₀ : Fin k → ℕ := fun r => if r_tilde r = 0 then 2 * t_star + 1 else 2 * t r + 1
      let u : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
        if r_tilde r = 0 then Sum.inr ()
        else Sum.inl ⟨(u₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let v : Fin k → Fin (2 * k) ⊕ Unit := fun r =>
        Sum.inl ⟨(v₀ r + w₀.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have ht_pos : ∀ r : Fin k, r_tilde r ≠ 0 → 1 ≤ t r := by
        intro r hne
        have h0 := (inv2_eq_zero_iff (by omega) (hr_lt r)).not.mpr hne
        change t r ≠ 0 at h0; omega
      have ht_lt : ∀ r : Fin k, t r < k := fun r => inv2_lt (by omega) (hr_lt r)
      have ht_ne_star : ∀ r : Fin k, r ≠ j → r_tilde r ≠ 0 → t r ≠ t_star := by
        intro r hrj _ heq
        have harg_eq := inv2_inj hodd (hr_lt r) (by omega : (k - 1) / 2 < k) heq
        exact hr_ne_j r hrj harg_eq
      have hu₀_lt : ∀ r : Fin k, u₀ r < 2 * k := fun r => by
        dsimp only [u₀]
        split_ifs
        · omega
        · have := ht_lt r; omega
      have hv₀_lt : ∀ r : Fin k, v₀ r < 2 * k := fun r => by
        dsimp only [v₀]
        split_ifs
        · omega
        · have := ht_lt r; omega
      refine ⟨u, v, ?_, ?_, ?_⟩
      · intro r hrj
        dsimp only [u, v]
        by_cases hz : r_tilde r = 0
        · have hr_val : r.val = w₀.val % k := by
            have h1 := sub_mod_add_cancel_gen (by omega) r.isLt w₀.val
            change (r_tilde r + w₀.val) % k = r.val at h1
            rw [hz, Nat.zero_add] at h1
            exact h1.symm
          have hr_ne0 : r.val ≠ 0 := fun h => hw0 (hr_val.symm.trans h)
          simp only [hz, ↓reduceIte]
          apply canonicalBackbone_adj_inr_type2 k hk r hr_ne0
          dsimp only [v₀]; simp only [hz, ↓reduceIte]
          rw [mod_2k_mod_k k (2 * t_star + 1 + w₀.val) (by omega),
            show 2 * t_star + 1 + w₀.val = (1 + w₀.val) + 2 * t_star by ring,
            Nat.add_mod (1 + w₀.val) (2 * t_star) k, ht_star_mul,
            Nat.add_mod ((1 + w₀.val) % k) ((k - 1) / 2) k, Nat.mod_mod, ← Nat.add_mod,
            hr_val, Nat.add_mod (w₀.val % k) ((k + 1) / 2) k, Nat.mod_mod, ← Nat.add_mod,
            show 1 + w₀.val + (k - 1) / 2 = w₀.val + (k + 1) / 2 by omega]
        · simp only [hz, ↓reduceIte]
          have hpos := ht_pos r hz
          apply shift_adj_inl true k hk r w₀.val (u₀ r) (v₀ r) (hu₀_lt r) (hv₀_lt r)
          · dsimp only [u₀, v₀]; simp only [hz, ↓reduceIte]; omega
          · have ht_k := ht_lt r
            dsimp only [u₀, v₀]; simp only [hz, ↓reduceIte]
            by_cases hsum : 2 * t r + k < 2 * k
            · rw [Nat.mod_eq_of_lt hsum]; omega
            · rw [nat_mod_sub_of_lt (by omega) (by omega)]; omega
          · have hcol : waleckiColor k (u₀ r) (v₀ r) = r_tilde r := by
              dsimp only [u₀, v₀]; simp only [hz, ↓reduceIte]
              rw [waleckiColor_succ (by omega)]
              exact inv2_mul hodd (hr_lt r)
            rw [hcol]
            exact sub_mod_add_cancel_gen (by omega) r.isLt w₀.val
      · intro r _
        dsimp only [u, v]
        split_ifs with hz
        · refine ⟨by simp only [ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
          intro heq
          have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
          have := mod_add_inj (by omega) w₀.val (hv₀_lt r) (by omega : 0 < 2 * k) hval
          dsimp only [v₀] at this; simp only [hz, ↓reduceIte] at this; omega
        · have hpos := ht_pos r hz
          refine ⟨?_, ?_⟩ <;>
          · intro heq
            have hval := (congrArg Fin.val (Sum.inl.inj heq)).trans hw_eq.symm
            have := mod_add_inj (by omega) w₀.val
              (by first | exact hu₀_lt r | exact hv₀_lt r) (by omega : 0 < 2 * k) hval
            dsimp only [u₀, v₀] at this; simp only [hz, ↓reduceIte] at this; omega
      · intro r₁ r₂ hr₁ hr₂ hr12
        have hr_ne := sub_mod_ne_of_ne (by omega) r₁.isLt r₂.isLt (fun h => hr12 (Fin.ext h)) w₀.val
        change r_tilde r₁ ≠ r_tilde r₂ at hr_ne
        dsimp only [u, v]
        by_cases h1 : r_tilde r₁ = 0 <;> by_cases h2 : r_tilde r₂ = 0
        · exact (hr_ne (h1.trans h2.symm)).elim
        · have htne := ht_ne_star r₂ hr₂ h2
          refine ⟨by simp [h1, h2], by simp [h1], ?_, ?_⟩ <;>
          · intro heq
            try simp only [h2, ↓reduceIte] at heq
            have hval := mod_add_inj (by omega) w₀.val (hv₀_lt r₁)
              (by first | exact hu₀_lt r₂ | exact hv₀_lt r₂)
              (congrArg Fin.val (Sum.inl.inj heq))
            dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
        · have htne := ht_ne_star r₁ hr₁ h1
          refine ⟨by simp [h1, h2], ?_, by simp [h2], ?_⟩ <;>
          · intro heq
            try simp only [h1, ↓reduceIte] at heq
            have hval := mod_add_inj (by omega) w₀.val
              (by first | exact hu₀_lt r₁ | exact hv₀_lt r₁) (hv₀_lt r₂)
              (congrArg Fin.val (Sum.inl.inj heq))
            dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega
        · have htne : t r₁ ≠ t r₂ :=
            fun heq => hr_ne (inv2_inj hodd (hr_lt r₁) (hr_lt r₂) heq)
          simp only [h1, h2, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          · intro heq
            have hval := mod_add_inj (by omega) w₀.val
              (by first | exact hu₀_lt r₁ | exact hv₀_lt r₁)
              (by first | exact hu₀_lt r₂ | exact hv₀_lt r₂)
              (congrArg Fin.val (Sum.inl.inj heq))
            dsimp only [u₀, v₀] at hval; simp only [h1, h2, ↓reduceIte] at hval; omega

lemma theorem3_rainbow_matching (isType2 : Bool) (k : ℕ) (hk : 2 ≤ k)
    (j : Fin k) (w : Fin (2 * k) ⊕ Unit) :
    ∃ (u v : Fin k → Fin (2 * k) ⊕ Unit),
      (∀ r, r ≠ j → (canonicalBackbone isType2 k hk r).Adj (u r) (v r)) ∧
      (∀ r, r ≠ j → u r ≠ w ∧ v r ≠ w) ∧
      (∀ r₁ r₂, r₁ ≠ j → r₂ ≠ j → r₁ ≠ r₂ →
        u r₁ ≠ u r₂ ∧ u r₁ ≠ v r₂ ∧ v r₁ ≠ u r₂ ∧ v r₁ ≠ v r₂) := by
  cases w with
  | inr unit_w =>
    cases unit_w
    exact theorem3_case1 isType2 k hk j
  | inl w₀ =>
    by_cases heven : k % 2 = 0
    · exact theorem3_case2_even isType2 k hk heven j w₀
    · have hodd : k % 2 = 1 := by omega
      by_cases hj : (j.val + k - w₀.val % k) % k = (k - 1) / 2
      · exact theorem3_case2_odd_eq isType2 k hk hodd j w₀ hj
      · exact theorem3_case2_odd_ne isType2 k hk hodd j w₀ hj

end Theorem3

section Corollary3AAndMain

private def peelIdx {m : ℕ} (v y : Fin (m + 1)) (hy : y ≠ v) : Fin m :=
  if hlt : y.val < v.val then ⟨y.val, by have := v.isLt; omega⟩
  else ⟨y.val - 1, by have := y.isLt; have := Fin.val_ne_of_ne hy; omega⟩

private lemma succAbove_peelIdx {m : ℕ} (v y : Fin (m + 1)) (hy : y ≠ v) :
    v.succAbove (peelIdx v y hy) = y := by
  dsimp only [peelIdx, Fin.succAbove]
  by_cases hlt : y.val < v.val
  · simp only [hlt, ↓reduceDIte]
    rw [if_pos (by change y.val < v.val; exact hlt)]
    exact Fin.ext rfl
  · simp only [hlt, ↓reduceDIte]
    rw [if_neg (by change ¬ (y.val - 1 < v.val); have := Fin.val_ne_of_ne hy; omega)]
    apply Fin.ext
    dsimp [Fin.succ]
    have := Fin.val_ne_of_ne hy; omega

private lemma peelIdx_succAbove {m : ℕ} (v : Fin (m + 1)) (x : Fin m) :
    peelIdx v (v.succAbove x) (Fin.succAbove_ne v x) = x :=
  Fin.succAbove_right_injective (succAbove_peelIdx v (v.succAbove x) (Fin.succAbove_ne v x))

private lemma sum_fin_erase_succAbove {m : ℕ} (v : Fin (m + 1)) (f : Fin (m + 1) → ℕ) :
    ∑ j ∈ Finset.univ.erase v, f j = ∑ x : Fin m, f (v.succAbove x) := by
  have himg : Finset.univ.erase v = Finset.univ.image v.succAbove := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · intro hy
      exact ⟨peelIdx v y hy, succAbove_peelIdx v y hy⟩
    · rintro ⟨x, rfl⟩
      exact Fin.succAbove_ne v x
  rw [himg, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.succAbove_right_injective hab

private lemma le_two_of_n_eq_two_mul_k {k : ℕ} (D : Fin k → Fin (2 * k) → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * (2 * k))
    (hleaf : ∀ (j : Fin (2 * k)) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) :
    ∀ i j, D i j ≤ 2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, w₀, hw3⟩ := hnot
  let L : Fin k → Finset (Fin (2 * k)) := fun i => Finset.univ.filter fun j => D i j = 1
  have hL_ge2 : ∀ i, 2 ≤ (L i).card := fun i => by
    dsimp only [L]
    rw [leaf_card_eq (D i) (hpos i) (hsum i)]
    omega
  have hL0_ge3 : 3 ≤ (L i₀).card := by
    have hleaf_eq := leaf_card_eq (D i₀) (hpos i₀) (hsum i₀)
    have hw_mem : w₀ ∈ Finset.univ.filter (fun j => 2 ≤ D i₀ j) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
    have hsum_ge1 : 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => 2 ≤ D i₀ j), (D i₀ j - 2) :=
      le_trans (by omega : 1 ≤ D i₀ w₀ - 2)
        (Finset.single_le_sum (f := fun j => D i₀ j - 2) (fun _ _ => Nat.zero_le _) hw_mem)
    dsimp only [L]; omega
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) L := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter] at hv1 hv2
    exact hne (hleaf v i₁ i₂ hv1.2 hv2.2)
  have hbiU_le : (Finset.univ.biUnion L).card ≤ 2 * k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion L)
  rw [Finset.card_biUnion hdisj] at hbiU_le
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact Fin.elim0 i₀
  have hsum_ge : 2 * k + 1 ≤ ∑ i : Fin k, (L i).card := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
      (fun i => (L i).card) (Finset.mem_univ i₀)
    have herase : 2 * (k - 1) ≤ ∑ i ∈ Finset.univ.erase i₀, (L i).card := by
      calc 2 * (k - 1) = ∑ _ ∈ Finset.univ.erase i₀, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (L i).card := Finset.sum_le_sum fun i _ => hL_ge2 i
    omega
  omega

private lemma lemma3_clean_leaf {n k : ℕ} (D : Fin k → Fin n → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * n)
    (hleaf : ∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l)
    (hnot : ¬ ∀ i j, D i j ≤ 2) :
    ∃ (i₀ : Fin k) (v w : Fin n),
      v ≠ w ∧ D i₀ v = 1 ∧ (∀ i, i ≠ i₀ → D i v = 2) ∧ 3 ≤ D i₀ w := by
  push Not at hnot
  obtain ⟨i_ex, w_ex, hw_ex⟩ := hnot
  let L : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun j => D i j = 1
  let exc : Fin k → Fin n → ℕ := fun i j => D i j - 2
  have hex_sum : ∀ i : Fin k, (L i).card = 2 + ∑ j : Fin n, exc i j := fun i => by
    have hlc := leaf_card_eq (D i) (hpos i) (hsum i)
    have hsub : ∑ j ∈ Finset.univ.filter (fun j => 2 ≤ D i j), (D i j - 2) =
        ∑ j : Fin n, exc i j := by
      change ∑ j ∈ Finset.univ.filter (fun j => 2 ≤ D i j), exc i j = ∑ j : Fin n, exc i j
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj_not
      rw [Finset.mem_filter, not_and] at hj_not
      have hlt : D i j < 2 := Nat.lt_of_not_le (hj_not (Finset.mem_univ j))
      dsimp only [exc]; omega
    dsimp only [L]; omega
  let R₃ : Finset (Fin k) := Finset.univ.filter fun i => ∃ w : Fin n, 3 ≤ D i w
  have hR₃_ne : R₃.Nonempty := ⟨i_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w_ex, hw_ex⟩⟩
  have hR₃_ge1 : 1 ≤ R₃.card := Finset.Nonempty.card_pos hR₃_ne
  let A : Finset (Fin n) := R₃.biUnion L
  have hdisj : Set.PairwiseDisjoint (R₃ : Set (Fin k)) L := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter] at hv1 hv2
    exact hne (hleaf v i₁ i₂ hv1.2 hv2.2)
  let E : ℕ := ∑ i : Fin k, ∑ j : Fin n, exc i j
  have hER₃ : ∑ i ∈ R₃, ∑ j : Fin n, exc i j = E := by
    dsimp only [E, R₃]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi_not
    rw [Finset.mem_filter, not_and] at hi_not
    have hle2 : ∀ w : Fin n, D i w ≤ 2 := fun w => by
      by_contra hw
      exact hi_not (Finset.mem_univ _) ⟨w, by omega⟩
    exact Finset.sum_eq_zero fun w _ => by dsimp only [exc]; have := hle2 w; omega
  have hA_card : A.card = 2 * R₃.card + E := by
    rw [Finset.card_biUnion hdisj]
    have hsum_L : ∑ i ∈ R₃, (L i).card = ∑ i ∈ R₃, (2 + ∑ j : Fin n, exc i j) :=
      Finset.sum_congr rfl fun i _ => hex_sum i
    rw [hsum_L, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, hER₃]
  by_contra hnone
  push Not at hnone
  have hA_exc : ∀ v ∈ A, 1 ≤ ∑ i : Fin k, exc i v := by
    intro v hvA
    rw [Finset.mem_biUnion] at hvA
    obtain ⟨i₀, hi₀R, hvL⟩ := hvA
    rw [Finset.mem_filter] at hi₀R hvL
    obtain ⟨w, hw3⟩ := hi₀R.2
    have hne_vw : v ≠ w := by intro heq; rw [heq] at hvL; omega
    have hnot_all : ¬ (∀ l, l ≠ i₀ → D l v = 2) := fun h_all => by
      have hlt3 := hnone i₀ v w hne_vw hvL.2 h_all
      omega
    push Not at hnot_all
    obtain ⟨l, hl_ne, hl_ne2⟩ := hnot_all
    have hl_pos := hpos l v
    have hl_ne1 : D l v ≠ 1 := fun h => hl_ne (hleaf v l i₀ h hvL.2)
    have hl3 : 3 ≤ D l v := by omega
    exact le_trans (by dsimp only [exc]; omega : 1 ≤ exc l v)
      (Finset.single_le_sum (f := fun i => exc i v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hA_le : A.card ≤ E := by
    calc A.card = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ v ∈ A, ∑ i : Fin k, exc i v := Finset.sum_le_sum fun v hv => hA_exc v hv
      _ ≤ ∑ v : Fin n, ∑ i : Fin k, exc i v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => Nat.zero_le _
      _ = ∑ i : Fin k, ∑ v : Fin n, exc i v := Finset.sum_comm
      _ = E := rfl
  omega

private lemma solve_2k_add_2 {k : ℕ} (hk : 2 ≤ k) (D : Fin k → Fin (2 * k + 2) → ℕ)
    (hpos : ∀ i j, 0 < D i j) (hsum : ∀ i, ∑ j, D i j + 2 = 2 * (2 * k + 2))
    (hleaf : ∀ (j : Fin (2 * k + 2)) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) :
    ∃ T : Fin k → SimpleGraph (Fin (2 * k + 2)),
      (∀ i, OMA.S_arxiv_1905_05986.IsCaterpillar (T i)) ∧
      (∀ i j, OMA.S_arxiv_1905_05986.deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet := by
  by_cases hle2 : ∀ i j, D i j ≤ 2
  · exact lemma1_all_paths (by omega) D hpos hsum hleaf hle2
  obtain ⟨i₀, v, w, hne_vw, hv1, hv_other, hw3⟩ := lemma3_clean_leaf D hpos hsum hleaf hle2
  let w_small : Fin (2 * k + 1) := peelIdx v w hne_vw.symm
  have hw_eq : v.succAbove w_small = w := succAbove_peelIdx v w hne_vw.symm
  let D' : Fin k → Fin (2 * k + 1) → ℕ := fun i x =>
    if i = i₀ ∧ x = w_small then D i (v.succAbove x) - 1 else D i (v.succAbove x)
  have hpos' : ∀ i x, 0 < D' i x := fun i x => by
    dsimp only [D']
    split_ifs with h
    · rw [h.1, h.2, hw_eq]; omega
    · exact hpos i (v.succAbove x)
  have hsum' : ∀ i, ∑ x, D' i x + 2 = 2 * (2 * k + 1) := fun i => by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * k + 2)))
      (fun j => D i j) (Finset.mem_univ v)
    have h_erase : ∑ j ∈ Finset.univ.erase v, D i j = ∑ x : Fin (2 * k + 1), D i (v.succAbove x) :=
      sum_fin_erase_succAbove v (fun j => D i j)
    have hsum_i := hsum i
    by_cases hi : i = i₀
    · have hD'_eq : ∑ x : Fin (2 * k + 1), D' i x + 1 =
          ∑ x : Fin (2 * k + 1), D i (v.succAbove x) := by
        have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * k + 1)))
          (fun x => D' i x) (Finset.mem_univ w_small)
        have hs2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * k + 1)))
          (fun x => D i (v.succAbove x)) (Finset.mem_univ w_small)
        have hcongr : ∑ x ∈ Finset.univ.erase w_small, D' i x =
            ∑ x ∈ Finset.univ.erase w_small, D i (v.succAbove x) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxw : x ≠ w_small := (Finset.mem_erase.mp hx).1
          dsimp only [D']; simp [hxw]
        have hDw : D' i w_small = D i (v.succAbove w_small) - 1 := by
          dsimp only [D']; simp [hi]
        have h3 : 3 ≤ D i (v.succAbove w_small) := by rw [hi, hw_eq]; exact hw3
        omega
      have hDv : D i v = 1 := by rw [hi]; exact hv1
      omega
    · have hD'_eq : ∑ x : Fin (2 * k + 1), D' i x =
          ∑ x : Fin (2 * k + 1), D i (v.succAbove x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [D']; simp [hi]
      have hDv : D i v = 2 := hv_other i hi
      omega
  have hleaf' : ∀ (x : Fin (2 * k + 1)) (i l : Fin k), D' i x = 1 → D' l x = 1 → i = l := by
    intro x i l h1 h2
    have hd1 : D i (v.succAbove x) = 1 := by
      dsimp only [D'] at h1
      split_ifs at h1 with h
      · have : 3 ≤ D i (v.succAbove x) := by rw [h.1, h.2, hw_eq]; exact hw3
        omega
      · exact h1
    have hd2 : D l (v.succAbove x) = 1 := by
      dsimp only [D'] at h2
      split_ifs at h2 with h
      · have : 3 ≤ D l (v.succAbove x) := by rw [h.1, h.2, hw_eq]; exact hw3
        omega
      · exact h2
    exact hleaf (v.succAbove x) i l hd1 hd2
  obtain ⟨isType2, ρ, σ, hdeg'⟩ := canonical_realize_2k_add_1 hk D' hpos' hsum' hleaf'
  let V' := Fin (2 * k) ⊕ Unit
  let j_can : Fin k := ρ.symm i₀
  let w' : V' := σ.symm w_small
  have hρj : ρ j_can = i₀ := ρ.apply_symm_apply i₀
  have hσw : σ w' = w_small := σ.apply_symm_apply w_small
  obtain ⟨u, v_end, hadj_bb, havoid_w, hdisj_end⟩ := theorem3_rainbow_matching isType2 k hk j_can w'
  have hspec : ∀ r : Fin k, r ≠ j_can →
      ∃ (α β : V') (p : (canonicalGraph isType2 k hk r).Walk α β),
        p.IsPath ∧ (∀ z, 2 ≤ degV (canonicalGraph isType2 k hk r) z → z ∈ p.support) ∧
        s(u r, v_end r) ∈ p.edges := fun r hrj => by
    obtain ⟨α, β, p, hp_path, hcov, hp_edges⟩ := canonicalBackbone_spec isType2 k hk r
    exact ⟨α, β, p, hp_path, hcov, hp_edges _ _ (hadj_bb r hrj)⟩
  let G_lift : Fin k → SimpleGraph (V' ⊕ Unit) := fun r =>
    if r = j_can then attachLeafSum (canonicalGraph isType2 k hk r) w'
    else subdivideEdgeSum (canonicalGraph isType2 k hk r) (u r) (v_end r)
  let τ : (V' ⊕ Unit) ≃ Fin (2 * k + 2) :=
    { toFun := fun z => match z with
        | Sum.inl x => v.succAbove (σ x)
        | Sum.inr () => v
      invFun := fun y =>
        if hy : y = v then Sum.inr ()
        else Sum.inl (σ.symm (peelIdx v y hy))
      left_inv := fun z => by
        cases z with
        | inl x =>
          have hne : v.succAbove (σ x) ≠ v := Fin.succAbove_ne v (σ x)
          dsimp
          rw [dif_neg hne, peelIdx_succAbove, σ.symm_apply_apply]
        | inr u => cases u; simp
      right_inv := fun y => by
        by_cases hy : y = v
        · simp [hy]
        · dsimp
          rw [dif_neg hy]
          dsimp
          rw [σ.apply_symm_apply, succAbove_peelIdx] }
  let T : Fin k → SimpleGraph (Fin (2 * k + 2)) := fun i =>
    (G_lift (ρ.symm i)).map τ.toEmbedding
  have : Nonempty (Fin (2 * k + 2)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (V' ⊕ Unit) := ⟨Sum.inr ()⟩
  refine ⟨T, fun i => ?_, fun i y => ?_, fun i l hil => ?_⟩
  · apply isCaterpillarV_map _ τ
    dsimp only [G_lift]
    set r := ρ.symm i
    by_cases hr : r = j_can
    · simp only [hr, ↓reduceIte]
      have hw_deg : 2 ≤ degV (canonicalGraph isType2 k hk j_can) w' := by
        rw [hdeg' j_can w', hρj, hσw]
        dsimp only [D']
        rw [if_pos ⟨rfl, rfl⟩, hw_eq]
        omega
      exact attachLeafSum_isCaterpillar (canonicalGraph isType2 k hk j_can)
        (canonicalGraph_isCaterpillar isType2 k hk j_can) w' hw_deg
    · simp only [hr, ↓reduceIte]
      obtain ⟨α, β, p, hp_path, hcov, hedge⟩ := hspec r hr
      exact caterpillar_subdivide_edge_sum (canonicalGraph isType2 k hk r)
        (canonicalGraph_isCaterpillar isType2 k hk r) p hp_path hcov hedge
  · change degV ((G_lift (ρ.symm i)).map τ.toEmbedding) y = D i y
    rw [degV_map_apply]
    set r := ρ.symm i
    have hρr : ρ r = i := ρ.apply_symm_apply i
    have hzy : y = τ (τ.symm y) := (τ.apply_symm_apply y).symm
    cases hz : τ.symm y with
    | inl x =>
      rw [hzy, hz]
      change degV (G_lift r) (Sum.inl x) = D i (v.succAbove (σ x))
      dsimp only [G_lift]
      by_cases hr : r = j_can
      · simp only [hr, ↓reduceIte]
        have hi0 : i = i₀ := by rw [← hρr, hr, hρj]
        by_cases hxw : x = w'
        · rw [hxw, attachLeafSum_deg_inl_eq, hdeg' j_can w', hρj, hσw]
          dsimp only [D']
          rw [if_pos ⟨rfl, rfl⟩, hw_eq, hi0]
          omega
        · rw [attachLeafSum_deg_inl_ne _ _ _ hxw, hdeg' j_can x, hρj]
          have hσ_ne : σ x ≠ w_small := fun h => hxw (σ.injective (h.trans hσw.symm))
          dsimp only [D']
          rw [if_neg (fun h => hσ_ne h.2), hi0]
      · simp only [hr, ↓reduceIte]
        obtain ⟨α, β, p, _, _, hedge⟩ := hspec r hr
        rw [subdivideEdgeSum_deg_inl _ (p.adj_of_mem_edges hedge) x, hdeg' r x, hρr]
        have hi_ne : i ≠ i₀ := fun h => hr (ρ.injective (hρr.trans (h.trans hρj.symm)))
        dsimp only [D']
        rw [if_neg (fun h => hi_ne h.1)]
    | inr u_unit =>
      cases u_unit
      rw [hzy, hz]
      change degV (G_lift r) (Sum.inr ()) = D i v
      dsimp only [G_lift]
      by_cases hr : r = j_can
      · simp only [hr, ↓reduceIte, attachLeafSum_deg_inr]
        have hi0 : i = i₀ := by rw [← hρr, hr, hρj]
        rw [hi0, hv1]
      · simp only [hr, ↓reduceIte]
        obtain ⟨α, β, p, _, _, hedge⟩ := hspec r hr
        rw [subdivideEdgeSum_deg_inr _ (p.adj_of_mem_edges hedge).ne]
        have hi_ne : i ≠ i₀ := fun h => hr (ρ.injective (hρr.trans (h.trans hρj.symm)))
        exact (hv_other i hi_ne).symm
  · apply disjoint_edgeSet_map τ
    have hr12 : ρ.symm i ≠ ρ.symm l := fun h => hil (ρ.symm.injective h)
    set r₁ := ρ.symm i
    set r₂ := ρ.symm l
    rw [Set.disjoint_left]
    intro e he1 he2
    have hmem_case : ∀ r : Fin k, e ∈ (G_lift r).edgeSet →
        (∃ e', e' ∈ (canonicalGraph isType2 k hk r).edgeSet ∧ inlEmb.sym2Map e' = e) ∨
        ((r = j_can ∧ e = s(Sum.inr (), Sum.inl w')) ∨
          (r ≠ j_can ∧ (e = s(Sum.inr (), Sum.inl (u r)) ∨ e = s(Sum.inr (), Sum.inl (v_end r))))) := by
      intro r he
      dsimp only [G_lift] at he
      by_cases hr : r = j_can
      · simp only [hr, ↓reduceIte] at he
        have hsub := attachLeafSum_edgeSet (canonicalGraph isType2 k hk j_can) w' he
        rcases hsub with ⟨e', he', rfl⟩ | heq
        · exact Or.inl ⟨e', hr ▸ he', rfl⟩
        · exact Or.inr (Or.inl ⟨hr, heq⟩)
      · simp only [hr, ↓reduceIte] at he
        have hsub := subdivideEdgeSum_edgeSet (canonicalGraph isType2 k hk r) (u r) (v_end r) he
        rcases hsub with ⟨e', he', rfl⟩ | heq
        · exact Or.inl ⟨e', he', rfl⟩
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at heq
          exact Or.inr (Or.inr ⟨hr, heq⟩)
    rcases hmem_case r₁ he1 with ⟨e1, he1', rfl⟩ | hnew1 <;>
        rcases hmem_case r₂ he2 with ⟨e2, he2', heq2⟩ | hnew2
    · have hinj : e2 = e1 := inlEmb.sym2Map.injective heq2
      rw [hinj] at he2'
      exact Set.disjoint_left.mp (canonicalGraph_disjoint isType2 k hk hr12) he1' he2'
    · rcases hnew2 with ⟨_, heq⟩ | ⟨_, heq | heq⟩ <;>
        exact sym2Map_inl_ne_inr e1 _ heq
    · rcases hnew1 with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;>
        exact sym2Map_inl_ne_inr e2 _ heq2
    · have sym_eq_inl : ∀ {a b : V'}, s(Sum.inr (), Sum.inl a) = s(Sum.inr (), Sum.inl b) → a = b := by
        intro a b heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h2
        · cases h1
      rcases hnew1 with ⟨hr1_eq, rfl⟩ | ⟨hr1j, rfl | rfl⟩ <;>
          rcases hnew2 with ⟨hr2_eq, heq⟩ | ⟨hr2j, heq | heq⟩
      · exact hr12 (hr1_eq.trans hr2_eq.symm)
      · exact (havoid_w r₂ hr2j).1 (sym_eq_inl heq).symm
      · exact (havoid_w r₂ hr2j).2 (sym_eq_inl heq).symm
      · exact (havoid_w r₁ hr1j).1 (sym_eq_inl heq)
      · exact (hdisj_end r₁ r₂ hr1j hr2j hr12).1 (sym_eq_inl heq)
      · exact (hdisj_end r₁ r₂ hr1j hr2j hr12).2.1 (sym_eq_inl heq)
      · exact (havoid_w r₁ hr1j).2 (sym_eq_inl heq)
      · exact (hdisj_end r₁ r₂ hr1j hr2j hr12).2.2.1 (sym_eq_inl heq)
      · exact (hdisj_end r₁ r₂ hr1j hr2j hr12).2.2.2 (sym_eq_inl heq)

end Corollary3AAndMain

end H1Proof

theorem OMA.solution : OMA.R_arxiv_1905_05986_R2.H1 := by
  intro n k D hpos hsum hleaf hcase
  by_cases hk0 : k = 0
  · subst hk0
    exact H1Proof.solve_k0 D
  · by_cases hk1 : k = 1
    · subst hk1
      have h4 : (∀ i j, D i j ≤ 2) ∨ n ≤ 4 := by
        rcases hcase with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      exact H1Proof.solve_k1 D hpos hsum h4
    · have hk2 : 2 ≤ k := by omega
      by_cases hle2 : ∀ i j, D i j ≤ 2
      · exact H1Proof.lemma1_all_paths (by omega) D hpos hsum hleaf hle2
      · have hn_le : n ≤ 2 * k + 2 := hcase.resolve_left hle2
        have hn_ge : 2 * k ≤ n := H1Proof.two_mul_k_le_n D hpos hsum hleaf
        have hn_ne : n ≠ 2 * k := by
          intro hneq
          subst hneq
          exact hle2 (H1Proof.le_two_of_n_eq_two_mul_k D hpos hsum hleaf)
        by_cases hn1 : n = 2 * k + 1
        · subst hn1
          obtain ⟨isType2, ρ, σ, hdeg⟩ := H1Proof.canonical_realize_2k_add_1 hk2 D hpos hsum hleaf
          let T : Fin k → SimpleGraph (Fin (2 * k + 1)) := fun i =>
            (H1Proof.canonicalGraph isType2 k hk2 (ρ.symm i)).map σ.toEmbedding
          have : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
          have : Nonempty (Fin (2 * k) ⊕ Unit) := ⟨Sum.inr ()⟩
          refine ⟨T, fun i => ?_, fun i y => ?_, fun i l hil => ?_⟩
          · exact H1Proof.isCaterpillarV_map
              (H1Proof.canonicalGraph_isCaterpillar isType2 k hk2 (ρ.symm i)) σ
          · change H1Proof.degV ((H1Proof.canonicalGraph isType2 k hk2 (ρ.symm i)).map σ.toEmbedding) y = D i y
            rw [H1Proof.degV_map_apply, hdeg (ρ.symm i) (σ.symm y),
              ρ.apply_symm_apply i, σ.apply_symm_apply y]
          · apply H1Proof.disjoint_edgeSet_map σ
            exact H1Proof.canonicalGraph_disjoint isType2 k hk2 (fun h => hil (ρ.symm.injective h))
        · have hn2 : n = 2 * k + 2 := by omega
          subst hn2
          exact H1Proof.solve_2k_add_2 hk2 D hpos hsum hleaf
