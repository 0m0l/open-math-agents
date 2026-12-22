import OMAReductions.R_opg_weak_saturation_of_the_cube_in_the_clique_R1

-- Step opg-weak-saturation-of-the-cube-in-the-clique.R1.H1: hypothesis H1 of reduction opg-weak-saturation-of-the-cube-in-the-clique.R1
-- Credit: Opus research team (Left to Solve), claude-opus-5-5. Construction: face gadget of Carptopus and
-- Ferudun (zenodo 10.5281/zenodo.22254558, 10.5281/zenodo.23483625, Thm 1.3, Lemma 2.2); seeds for
-- n = 8..12 found by our own search, closed by kernel-checked step certificates (decide +kernel).

/-!
# Upper bound: wsat(K_n, Q3) <= proposedValue n for n >= 8

Seeds on 8..12 vertices with 15, 16, 18, 19, 21 edges are closed to the clique by explicit step
lists checked in the kernel. A complete core with at least 7 vertices absorbs any vertex with two
neighbours in it; the face gadget (4 new vertices, 7 edges) then gives n + 4 from n with 7 more edges.
-/

open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique

namespace OMA.WsatQ3Upper

/-! ## Part A: closure lemmas -/

theorem weakly_of_step {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : IsCubeCompletingStep G H) (hH : IsWeaklyCubeSaturated H) :
    IsWeaklyCubeSaturated G := by
  obtain ⟨s, st, h0, hl, hs⟩ := hH
  refine ⟨s + 1, Fin.cons G st, rfl, ?_, ?_⟩
  · have e : Fin.last (s + 1) = (Fin.last s).succ := rfl
    rw [e, Fin.cons_succ]; exact hl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.cons_zero, Fin.cons_succ, ← h0] using h
    · simpa using hs j

theorem weakly_top {n : ℕ} : IsWeaklyCubeSaturated (⊤ : SimpleGraph (Fin n)) :=
  ⟨0, fun _ => ⊤, rfl, rfl, fun i => i.elim0⟩


/-! ## Part C: checking a concrete witness by kernel evaluation -/

instance decEU (p : Fin 3 → Prop) [DecidablePred p] : Decidable (∃! i, p i) :=
  decidable_of_iff (∃ i, p i ∧ ∀ j, p j → j = i) Iff.rfl

instance : DecidableRel cube.Adj := by
  intro x y; unfold cube; rw [SimpleGraph.fromRel_adj]; infer_instance

structure Step (n : ℕ) where
  a : Fin n
  b : Fin n
  g : CubeVertex → Fin n

/-- adjacency of the graph with the edge (a,b) added -/
def addE {n : ℕ} (A : Fin n → Fin n → Bool) (a b : Fin n) : Fin n → Fin n → Bool :=
  fun u v => A u v || (u == a && v == b) || (u == b && v == a)

theorem addE_iff {n : ℕ} (A : Fin n → Fin n → Bool) (a b u v : Fin n) :
    addE A a b u v = true ↔ A u v = true ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  simp only [addE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto

/-- the step is legal on the symmetric adjacency A -/
def stepOK {n : ℕ} (A : Fin n → Fin n → Bool) (s : Step n) : Bool :=
  decide (s.a ≠ s.b) && !(A s.a s.b || A s.b s.a) && decide (Function.Injective s.g) &&
  decide (∀ x y, cube.Adj x y → (addE A s.a s.b (s.g x) (s.g y) || addE A s.a s.b (s.g y) (s.g x)) = true) &&
  decide (∃ x y, cube.Adj x y ∧ s.g x = s.a ∧ s.g y = s.b)

def chainOK {n : ℕ} : (Fin n → Fin n → Bool) → List (Step n) → Bool
  | A, [] => decide (∀ u v, u ≠ v → (A u v || A v u) = true)
  | A, s :: t => stepOK A s && chainOK (addE A s.a s.b) t

/-- graph of an adjacency table (symmetrised) -/
def graphOf {n : ℕ} (A : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (A u v = true ∨ A v u = true)
  symm := ⟨fun u v ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

theorem chain_sound {n : ℕ} (steps : List (Step n)) :
    ∀ A : Fin n → Fin n → Bool, chainOK A steps = true →
      IsWeaklyCubeSaturated (graphOf A) := by
  induction steps with
  | nil =>
    intro A h
    have h' := of_decide_eq_true h
    have : graphOf A = ⊤ := by
      ext u v
      simp only [graphOf, SimpleGraph.top_adj]
      exact ⟨fun h => h.1, fun huv => ⟨huv, by simpa using h' u v huv⟩⟩
    rw [this]; exact weakly_top
  | cons s t ih =>
    intro A h
    simp only [chainOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine weakly_of_step (H := graphOf (addE A s.a s.b)) ?_ (ih _ h2)
    simp only [stepOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨hab, hA⟩, hinj⟩, hedge⟩, x, y, hxy, hx, hy⟩ := h1
    refine ⟨s.a, s.b, hab, ?_, ?_, ⟨s.g, hinj⟩, ?_, x, y, hxy, hx, hy⟩
    · rintro ⟨_, h⟩
      rcases h with h | h <;> simp_all
    · intro u v
      simp only [graphOf, addE_iff]
      constructor
      · rintro ⟨huv, h⟩
        by_cases h1 : A u v = true ∨ A v u = true
        · exact Or.inl ⟨huv, h1⟩
        · right; tauto
      · rintro (⟨huv, h⟩ | h)
        · exact ⟨huv, by tauto⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab, by tauto⟩
          · exact ⟨hab.symm, by tauto⟩
    · intro x y hxy
      exact ⟨hinj.ne hxy.ne, by simpa using hedge x y hxy⟩


def cubeIdx (x : CubeVertex) : Fin 8 :=
  ⟨(if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) + 4 * (if x 2 then 1 else 0), by
    split_ifs <;> omega⟩

/-- step from a list of 8 vertices; cube vertex x goes to l (cubeIdx x), so l 0 l 1 is a cube edge -/
def mkStep {n : ℕ} (l : Fin 8 → Fin n) : Step n := ⟨l 0, l 1, fun x => l (cubeIdx x)⟩

def adjList {n : ℕ} (E : List (Fin n × Fin n)) : Fin n → Fin n → Bool :=
  fun u v => decide ((u, v) ∈ E)


/-! ## Part E: reachability calculus -/

open SimpleGraph

/-- `G` reaches `H` by a finite chain of cube-completing steps. -/
def Reaches {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  Relation.ReflTransGen IsCubeCompletingStep G H

theorem step_le {n : ℕ} {G H : SimpleGraph (Fin n)} (h : IsCubeCompletingStep G H) : G ≤ H := by
  obtain ⟨a, b, -, -, h, -⟩ := h
  intro u v huv
  exact (h u v).2 (Or.inl huv)

theorem reaches_le {n : ℕ} {G H : SimpleGraph (Fin n)} (h : Reaches G H) : G ≤ H := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (step_le hs)

theorem weakly_of_reaches {n : ℕ} {G : SimpleGraph (Fin n)} (h : Reaches G ⊤) :
    IsWeaklyCubeSaturated G := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact weakly_top
  | head hs _ ih => exact weakly_of_step hs ih

theorem step_sup {n : ℕ} {G H : SimpleGraph (Fin n)} (K : SimpleGraph (Fin n))
    (h : IsCubeCompletingStep G H) : Reaches (G ⊔ K) (H ⊔ K) := by
  obtain ⟨a, b, hab, hn, hadj, f, hf, x, y, hxy, hx, hy⟩ := h
  by_cases hK : K.Adj a b
  · have : H ⊔ K = G ⊔ K := by
      ext u v
      simp only [sup_adj, hadj]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
        · exact Or.inl h
        · exact Or.inr hK
        · exact Or.inr hK.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    rw [this]
    try exact .refl
  · refine Relation.ReflTransGen.single ⟨a, b, hab, ?_, ?_, f, ?_, x, y, hxy, hx, hy⟩
    · simp only [sup_adj, not_or]; exact ⟨hn, hK⟩
    · intro u v; simp only [sup_adj, hadj]; tauto
    · intro x y h; exact Or.inl (hf x y h)

theorem step_map {m n : ℕ} (e : Fin m ↪ Fin n) {G H : SimpleGraph (Fin m)}
    (h : IsCubeCompletingStep G H) : IsCubeCompletingStep (G.map e) (H.map e) := by
  obtain ⟨a, b, hab, hn, hadj, f, hf, x, y, hxy, hx, hy⟩ := h
  refine ⟨e a, e b, e.injective.ne hab, ?_, ?_, f.trans e, ?_, x, y, hxy, by simp [hx], by simp [hy]⟩
  · rw [map_adj_apply]; exact hn
  · intro u v
    simp only [map_adj, hadj]
    constructor
    · rintro ⟨u', v', h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, rfl⟩
      · exact Or.inl ⟨u', v', h, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨u', v', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨u', v', Or.inl h, rfl, rfl⟩
      · exact ⟨a, b, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact ⟨b, a, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, rfl⟩
  · intro x y hc
    simpa using hf x y hc

theorem reaches_map_sup {m n : ℕ} (e : Fin m ↪ Fin n) (K : SimpleGraph (Fin n))
    {G H : SimpleGraph (Fin m)} (h : Reaches G H) : Reaches (G.map e ⊔ K) (H.map e ⊔ K) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (step_sup K (step_map e hs))

/-! ## Part F: one step from an explicit cube -/

theorem cubeIdx_inj : Function.Injective cubeIdx := by decide

/-- the 12 cube edges in index form; the first one is the new edge -/
def cube12 : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]

theorem cube_adj_idx : ∀ x y : CubeVertex, cube.Adj x y →
    (cubeIdx x, cubeIdx y) ∈ cube12 ∨ (cubeIdx y, cubeIdx x) ∈ cube12 := by decide

theorem inj_of_nodup8 {n : ℕ} {v0 v1 v2 v3 v4 v5 v6 v7 : Fin n}
    (h : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) :
    Function.Injective ![v0, v1, v2, v3, v4, v5, v6, v7] := by
  have e : (![v0, v1, v2, v3, v4, v5, v6, v7] : Fin 8 → Fin n) =
      [v0, v1, v2, v3, v4, v5, v6, v7].get := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact List.nodup_iff_injective_get.1 h

/-- If the 11 cube edges other than `v0 v1` are present, `G` reaches a graph with `v0 v1`. -/
theorem reach_edge {n : ℕ} (G : SimpleGraph (Fin n)) (v0 v1 v2 v3 v4 v5 v6 v7 : Fin n)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e02 : G.Adj v0 v2) (e04 : G.Adj v0 v4) (e13 : G.Adj v1 v3) (e15 : G.Adj v1 v5)
    (e23 : G.Adj v2 v3) (e26 : G.Adj v2 v6) (e37 : G.Adj v3 v7) (e45 : G.Adj v4 v5)
    (e46 : G.Adj v4 v6) (e57 : G.Adj v5 v7) (e67 : G.Adj v6 v7) :
    ∃ H, Reaches G H ∧ H.Adj v0 v1 := by
  by_cases h01 : G.Adj v0 v1
  · exact ⟨G, .refl, h01⟩
  have hl := inj_of_nodup8 hnd
  set l : Fin 8 → Fin n := ![v0, v1, v2, v3, v4, v5, v6, v7] with hldef
  have hne : v0 ≠ v1 := hl.ne (show (0 : Fin 8) ≠ 1 by decide)
  let H := G ⊔ SimpleGraph.fromEdgeSet {s(v0, v1)}
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = v0 ∧ v = v1) ∨ (u = v1 ∧ v = v0) := by
    intro u v
    simp only [H, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
  have k1 : ∀ i j : Fin 8, (i, j) ∈ cube12 → H.Adj (l i) (l j) := by
    intro i j hij
    have hG : ∀ u v, G.Adj u v → H.Adj u v := fun u v h => (hH u v).2 (Or.inl h)
    simp only [cube12, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hH _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hG _ _ e02
    · exact hG _ _ e04
    · exact hG _ _ e13
    · exact hG _ _ e15
    · exact hG _ _ e23
    · exact hG _ _ e26
    · exact hG _ _ e37
    · exact hG _ _ e45
    · exact hG _ _ e46
    · exact hG _ _ e57
    · exact hG _ _ e67
  refine ⟨H, .single ⟨v0, v1, hne, h01, hH, ⟨l ∘ cubeIdx, hl.comp cubeIdx_inj⟩, ?_,
    fun _ => false, ![true, false, false], by decide, rfl, rfl⟩,
    (hH _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  intro x y hxy
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  rcases cube_adj_idx x y hxy with h | h
  · exact k1 _ _ h
  · exact (k1 _ _ h).symm

/-! ## Part G: complete sets, absorption and the face gadget -/

def CompleteOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

theorem CompleteOn.mono {n : ℕ} {G H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : CompleteOn G S) (hle : G ≤ H) : CompleteOn H S :=
  fun u hu v hv huv => hle (h u hu v hv huv)

theorem exists_four {n : ℕ} (T : Finset (Fin n)) (h : 4 ≤ T.card) :
    ∃ a b c d, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ d ∈ T ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  have h1 := Finset.card_erase_of_mem ha
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (T.erase a).card by omega)
  have h2 := Finset.card_erase_of_mem hb
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < ((T.erase a).erase b).card by omega)
  have h3 := Finset.card_erase_of_mem hc
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < (((T.erase a).erase b).erase c).card by omega)
  simp only [Finset.mem_erase] at hb hc hd
  exact ⟨a, b, c, d, ha, hb.2, hc.2.2, hd.2.2.2, hb.1.symm, hc.2.1.symm, hd.2.2.1.symm,
    hc.1.symm, hd.2.1.symm, hd.1.symm⟩

theorem absorb_edge {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : CompleteOn G S)
    (hcard : 7 ≤ S.card) {z p q w : Fin n} (hz : z ∉ S) (hp : p ∈ S) (hq : q ∈ S) (hw : w ∈ S)
    (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w) (hzp : G.Adj z p) (hzq : G.Adj z q) :
    ∃ H, Reaches G H ∧ H.Adj z w := by
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := p)
  have c2 := Finset.pred_card_le_card_erase (s := S.erase p) (a := q)
  have c3 := Finset.pred_card_le_card_erase (s := (S.erase p).erase q) (a := w)
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ :=
    exists_four (((S.erase p).erase q).erase w) (by omega)
  simp only [Finset.mem_erase] at h1 h2 h3 h4
  obtain ⟨h1w, h1q, h1p, h1⟩ := h1
  obtain ⟨h2w, h2q, h2p, h2⟩ := h2
  obtain ⟨h3w, h3q, h3p, h3⟩ := h3
  obtain ⟨h4w, h4q, h4p, h4⟩ := h4
  have K : ∀ {u v}, u ∈ S → v ∈ S → u ≠ v → G.Adj u v := fun hu hv huv => hS _ hu _ hv huv
  exact reach_edge G z w p r1 q r2 r3 r4 (by (simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or, List.nodup_nil, and_true, or_false]); (repeat' constructor); (all_goals first | assumption | exact Ne.symm ‹_› | (intro h; subst h; contradiction) | simp)) hzp hzq (K hw h1 h1w.symm)
    (K hw h2 h2w.symm) (K hp h1 h1p.symm) (K hp h3 h3p.symm) (K h1 h4 h14) (K hq h2 h2q.symm)
    (K hq h3 h3q.symm) (K h2 h4 h24) (K h3 h4 h34)

theorem absorb {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : CompleteOn G S)
    (hcard : 7 ≤ S.card) {z p q : Fin n} (hz : z ∉ S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hzp : G.Adj z p) (hzq : G.Adj z q) :
    ∃ H, Reaches G H ∧ CompleteOn H (insert z S) := by
  have key : ∀ T : Finset (Fin n), T ⊆ S → ∃ H, Reaches G H ∧ ∀ w ∈ T, H.Adj z w := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨G, .refl, by simp⟩
    | @insert w T hwT ih =>
      intro hT
      obtain ⟨H, hGH, hH⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have hle := reaches_le hGH
      have hw : w ∈ S := hT (Finset.mem_insert_self _ _)
      by_cases hzw : H.Adj z w
      · exact ⟨H, hGH, by simp only [Finset.mem_insert, forall_eq_or_imp]; exact ⟨hzw, hH⟩⟩
      · have hpw : p ≠ w := by rintro rfl; exact hzw (hle hzp)
        have hqw : q ≠ w := by rintro rfl; exact hzw (hle hzq)
        obtain ⟨H', hHH', h'⟩ :=
          absorb_edge (hS.mono hle) hcard hz hp hq hw hpq hpw hqw (hle hzp) (hle hzq)
        have hle' := reaches_le hHH'
        refine ⟨H', hGH.trans hHH', ?_⟩
        simp only [Finset.mem_insert, forall_eq_or_imp]
        exact ⟨h', fun v hv => hle' (hH v hv)⟩
  obtain ⟨H, hGH, hH⟩ := key S subset_rfl
  refine ⟨H, hGH, ?_⟩
  intro u hu v hv huv
  have hle := reaches_le hGH
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl huv
  · exact hH v hv
  · exact (hH u hu).symm
  · exact hS.mono hle u hu v hv huv

/-- The face gadget (Ferudun Thm 1.3): a complete core `S` plus new vertices `a b c d` with
edges `ab ac bd a c0 b c1 c c2 d c3` reaches a graph complete on `S ∪ {a,b,c,d}`. -/
theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : CompleteOn G S)
    (hcard : 7 ≤ S.card) {a b c d c0 c1 c2 c3 s : Fin n}
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0 : c0 ∈ S) (h1 : c1 ∈ S) (h2 : c2 ∈ S) (h3 : c3 ∈ S) (hs : s ∈ S)
    (n01 : c0 ≠ c1) (n02 : c0 ≠ c2) (n03 : c0 ≠ c3) (n12 : c1 ≠ c2) (n13 : c1 ≠ c3)
    (n23 : c2 ≠ c3) (ns0 : s ≠ c0) (ns1 : s ≠ c1) (ns2 : s ≠ c2) (ns3 : s ≠ c3)
    (eab : G.Adj a b) (eac : G.Adj a c) (ebd : G.Adj b d) (ea0 : G.Adj a c0)
    (eb1 : G.Adj b c1) (ec2 : G.Adj c c2) (ed3 : G.Adj d c3) :
    ∃ H, Reaches G H ∧ CompleteOn H (insert d (insert c (insert b (insert a S)))) := by
  have K : ∀ {u v}, u ∈ S → v ∈ S → u ≠ v → G.Adj u v := fun hu hv huv => hS _ hu _ hv huv
  -- step 1: the edge cd
  obtain ⟨H1, r1, ecd⟩ := reach_edge G c d a b c2 c3 c0 c1 (by (simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or, List.nodup_nil, and_true, or_false]); (repeat' constructor); (all_goals first | assumption | exact Ne.symm ‹_› | (intro h; subst h; contradiction) | simp)) eac.symm ec2 ebd.symm ed3
    eab ea0 eb1 (K h2 h3 n23) (K h2 h0 n02.symm) (K h3 h1 n13.symm) (K h0 h1 n01)
  have l1 := reaches_le r1
  -- step 2: the edge a s
  obtain ⟨H2, r2, eas⟩ := reach_edge H1 a s b c1 c c2 d c3 (by (simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or, List.nodup_nil, and_true, or_false]); (repeat' constructor); (all_goals first | assumption | exact Ne.symm ‹_› | (intro h; subst h; contradiction) | simp)) (l1 eab) (l1 eac)
    (l1 (K hs h1 ns1)) (l1 (K hs h2 ns2)) (l1 eb1) (l1 ebd) (l1 (K h1 h3 n13)) (l1 ec2)
    ecd (l1 (K h2 h3 n23)) (l1 ed3)
  have l2 := reaches_le r2
  have l12 := l1.trans l2
  -- absorb a, b, c, d in turn
  obtain ⟨H3, r3, hS3⟩ := absorb (hS.mono l12) hcard ha h0 hs ns0.symm (l12 ea0) eas
  have l3 := reaches_le r3
  have hcard1 : 7 ≤ (insert a S).card := by rw [Finset.card_insert_of_notMem ha]; omega
  obtain ⟨H4, r4, hS4⟩ := absorb hS3 hcard1 (z := b) (p := a) (q := c1)
    (by simp [hab.symm, hb]) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h1)
    (by rintro rfl; exact ha h1) (l3 (l12 eab.symm)) (l3 (l12 eb1))
  have l4 := reaches_le r4
  have hcard2 : 7 ≤ (insert b (insert a S)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab.symm, hb])]; omega
  obtain ⟨H5, r5, hS5⟩ := absorb hS4 hcard2 (z := c) (p := a) (q := c2)
    (by simp [hac.symm, hbc.symm, hc]) (by simp) (by simp [h2])
    (by rintro rfl; exact ha h2) (l4 (l3 (l12 eac.symm))) (l4 (l3 (l12 ec2)))
  have l5 := reaches_le r5
  have hcard3 : 7 ≤ (insert c (insert b (insert a S))).card := by
    rw [Finset.card_insert_of_notMem (by simp [hac.symm, hbc.symm, hc])]; omega
  obtain ⟨H6, r6, hS6⟩ := absorb hS5 hcard3 (z := d) (p := b) (q := c3)
    (by simp [had.symm, hbd.symm, hcd.symm, hd]) (by simp) (by simp [h3])
    (by rintro rfl; exact hb h3) (l5 (l4 (l3 (l12 ebd.symm)))) (l5 (l4 (l3 (l12 ed3))))
  exact ⟨H6, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6)))), hS6⟩

/-! ## Part H: witnesses as reachability, exact edge counts -/

instance graphOf_dec {n : ℕ} (A : Fin n → Fin n → Bool) : DecidableRel (graphOf A).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (A u v = true ∨ A v u = true)))

theorem chain_reach {n : ℕ} (steps : List (Step n)) :
    ∀ A : Fin n → Fin n → Bool, chainOK A steps = true → Reaches (graphOf A) ⊤ := by
  induction steps with
  | nil =>
    intro A h
    have h' := of_decide_eq_true h
    have : graphOf A = ⊤ := by
      ext u v
      simp only [graphOf, SimpleGraph.top_adj]
      exact ⟨fun h => h.1, fun huv => ⟨huv, by simpa using h' u v huv⟩⟩
    rw [this]
    try exact .refl
  | cons s t ih =>
    intro A h
    simp only [chainOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine Relation.ReflTransGen.head (b := graphOf (addE A s.a s.b)) ?_ (ih _ h2)
    simp only [stepOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨hab, hA⟩, hinj⟩, hedge⟩, x, y, hxy, hx, hy⟩ := h1
    refine ⟨s.a, s.b, hab, ?_, ?_, ⟨s.g, hinj⟩, ?_, x, y, hxy, hx, hy⟩
    · rintro ⟨_, h⟩
      rcases h with h | h <;> simp_all
    · intro u v
      simp only [graphOf, addE_iff]
      constructor
      · rintro ⟨huv, h⟩
        by_cases h1 : A u v = true ∨ A v u = true
        · exact Or.inl ⟨huv, h1⟩
        · right; tauto
      · rintro (⟨huv, h⟩ | h)
        · exact ⟨huv, by tauto⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab, by tauto⟩
          · exact ⟨hab.symm, by tauto⟩
    · intro x y hxy
      exact ⟨hinj.ne hxy.ne, by simpa using hedge x y hxy⟩

theorem ncard_graphOf_eq {n : ℕ} (E : List (Fin n × Fin n)) (h1 : ∀ p ∈ E, p.1 < p.2)
    (h2 : E.Nodup) : (graphOf (adjList E)).edgeSet.ncard = E.length := by
  classical
  have hset : (graphOf (adjList E)).edgeSet =
      ((E.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, graphOf, adjList, decide_eq_true_eq, List.coe_toFinset,
        Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨_, h | h⟩
        · exact ⟨(u, v), h, rfl⟩
        · exact ⟨(v, u), h, Sym2.eq_swap⟩
      · rintro ⟨⟨x, y⟩, hxy, he⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(h1 _ hxy).ne, Or.inl hxy⟩
        · exact ⟨(h1 _ hxy).ne', Or.inr hxy⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  refine List.Nodup.map_on ?_ h2
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd ((h1 _ hab).trans (h1 _ hcd)) (lt_irrefl _)

/-! ## Part I: one face gadget, from `m` to `m + 4` vertices -/

/-- gadget on `Fin 8`: core face `0 1 2 3`, new vertices `a b c d = 4 5 6 7` -/
def gadE : List (Fin 8 × Fin 8) := [(4,5),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7)]

abbrev gadG : SimpleGraph (Fin 8) := graphOf (adjList gadE)

theorem gadG_far : ∀ i j : Fin 8, gadG.Adj i j → 4 ≤ i.val ∨ 4 ≤ j.val := by decide

theorem gadG_card : gadG.edgeSet.ncard = 7 := ncard_graphOf_eq gadE (by decide) (by decide)

def gv (m : ℕ) (i : Fin 8) : Fin (m + 4) :=
  if h : i.val < 4 then ⟨i.val, by omega⟩ else ⟨m + i.val - 4, by omega⟩

def phi (m : ℕ) (hm : 4 ≤ m) : Fin 8 ↪ Fin (m + 4) :=
  ⟨gv m, by
    intro i j h
    have h' := congrArg Fin.val h
    unfold gv at h'
    apply Fin.ext
    split_ifs at h' <;> simp at h' <;> omega⟩

def emb (m : ℕ) : Fin m ↪ Fin (m + 4) := ⟨Fin.castAdd 4, Fin.castAdd_injective m 4⟩

theorem phi_ge (m : ℕ) (hm : 4 ≤ m) (i : Fin 8) (hi : 4 ≤ i.val) : m ≤ (phi m hm i).val := by
  show m ≤ (gv m i).val
  unfold gv; rw [dif_neg (by omega)]; simp; omega

theorem step_up (m c : ℕ) (hm : 9 ≤ m)
    (h : ∃ G : SimpleGraph (Fin m), Reaches G ⊤ ∧ G.edgeSet.ncard = c) :
    ∃ G : SimpleGraph (Fin (m + 4)), Reaches G ⊤ ∧ G.edgeSet.ncard = c + 7 := by
  obtain ⟨G, hG, hc⟩ := h
  set e := emb m with he
  set φ := phi m (by omega) with hφ
  refine ⟨G.map e ⊔ gadG.map φ, ?_, ?_⟩
  · have r1 := reaches_map_sup e (gadG.map φ) hG
    set S : Finset (Fin (m + 4)) := Finset.univ.map e with hSdef
    have memS : ∀ v : Fin (m + 4), v ∈ S ↔ v.val < m := by
      intro v
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; simp [e, emb]
      · intro h; exact ⟨⟨v.val, h⟩, Fin.ext (by simp [e, emb])⟩
    have hS : CompleteOn ((⊤ : SimpleGraph (Fin m)).map e ⊔ gadG.map φ) S := by
      intro u hu v hv huv
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hu hv
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      exact Or.inl (map_adj_apply.2 (fun hxy => huv (hxy ▸ rfl)))
    have hcard : 7 ≤ S.card := by simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
    have EE : ∀ i j : Fin 8, gadG.Adj i j →
        ((⊤ : SimpleGraph (Fin m)).map e ⊔ gadG.map φ).Adj (φ i) (φ j) :=
      fun i j h => Or.inr (map_adj_apply.2 h)
    have p0 : (φ 0).val = 0 := rfl
    have p1 : (φ 1).val = 1 := rfl
    have p2 : (φ 2).val = 2 := rfl
    have p3 : (φ 3).val = 3 := rfl
    have p4 : (φ 4).val = m + 4 - 4 := rfl
    have p5 : (φ 5).val = m + 5 - 4 := rfl
    have p6 : (φ 6).val = m + 6 - 4 := rfl
    have p7 : (φ 7).val = m + 7 - 4 := rfl
    have ps : (e ⟨4, by omega⟩).val = 4 := rfl
    have hg : ∃ H, Reaches ((⊤ : SimpleGraph (Fin m)).map e ⊔ gadG.map φ) H ∧
        CompleteOn H (insert (φ 7) (insert (φ 6) (insert (φ 5) (insert (φ 4) S)))) := by
      refine gadget hS hcard (c0 := φ 0) (c1 := φ 1) (c2 := φ 2) (c3 := φ 3)
        (s := e ⟨4, by omega⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ (EE 4 5 (by decide)) (EE 4 6 (by decide)) (EE 5 7 (by decide))
        (EE 4 0 (by decide)) (EE 5 1 (by decide)) (EE 6 2 (by decide)) (EE 7 3 (by decide))
      all_goals (simp only [memS, ne_eq, Fin.ext_iff, p0, p1, p2, p3, p4, p5, p6, p7, ps]; omega)
    obtain ⟨H, r2, hH⟩ := hg
    have hT : H = ⊤ := by
      ext u v
      simp only [top_adj]
      refine ⟨fun h => h.ne, fun huv => hH u ?_ v ?_ huv⟩ <;>
      · simp only [Finset.mem_insert, memS, Fin.ext_iff, p4, p5, p6, p7]; omega
    rw [hT] at r2
    exact r1.trans r2
  · rw [edgeSet_sup, Set.ncard_union_eq, edgeSet_map, edgeSet_map,
      Set.ncard_image_of_injective _ e.sym2Map.injective,
      Set.ncard_image_of_injective _ φ.sym2Map.injective, hc, gadG_card]
    rw [edgeSet_map, edgeSet_map, Set.disjoint_left]
    rintro x ⟨x', hx', rfl⟩ ⟨y', hy', hxy⟩
    induction x' using Sym2.ind with | _ u v => ?_
    induction y' using Sym2.ind with | _ i j => ?_
    rw [mem_edgeSet] at hy'
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_pair_eq, Sym2.eq_iff, Fin.ext_iff] at hxy
    have hu : (e u).val < m := by simp [e, emb]
    have hv : (e v).val < m := by simp [e, emb]
    rcases gadG_far i j hy' with hi | hj
    · have : m ≤ (φ i).val := phi_ge m _ i hi
      omega
    · have : m ≤ (φ j).val := phi_ge m _ j hj
      omega

theorem pv_step (m : ℕ) (hm : 9 ≤ m) : proposedValue (m + 4) = proposedValue m + 7 := by
  unfold proposedValue
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

/-! ## Part J: explicit seeds for n = 8..12 (generated by py/chains.py) -/

-- n=8 edges=15 steps=13
def E8 : List (Fin 8 × Fin 8) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]
def S8 : List (Step 8) := [mkStep ![0, 1, 2, 3, 4, 5, 6, 7],
  mkStep ![1, 4, 0, 5, 2, 6, 3, 7],
  mkStep ![1, 7, 2, 3, 4, 5, 6, 0],
  mkStep ![2, 4, 0, 6, 1, 5, 3, 7],
  mkStep ![2, 5, 1, 4, 3, 0, 7, 6],
  mkStep ![2, 7, 1, 3, 4, 6, 5, 0],
  mkStep ![3, 4, 0, 1, 2, 5, 6, 7],
  mkStep ![3, 5, 0, 1, 4, 2, 6, 7],
  mkStep ![3, 6, 0, 2, 1, 7, 4, 5],
  mkStep ![4, 7, 0, 1, 2, 5, 6, 3],
  mkStep ![5, 6, 0, 2, 1, 3, 4, 7],
  mkStep ![0, 7, 1, 2, 3, 4, 5, 6],
  mkStep ![1, 6, 0, 2, 3, 4, 5, 7]]
-- n=9 edges=16 steps=20
def E9 : List (Fin 9 × Fin 9) := [(0, 2), (0, 3), (0, 5), (1, 3), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 6), (3, 7), (4, 5), (4, 8), (5, 7), (5, 8), (6, 8)]
def S9 : List (Step 9) := [mkStep ![0, 4, 3, 2, 5, 8, 1, 6],
  mkStep ![4, 7, 2, 3, 8, 5, 6, 1],
  mkStep ![6, 7, 1, 3, 8, 4, 5, 0],
  mkStep ![0, 6, 3, 1, 4, 8, 7, 5],
  mkStep ![1, 4, 3, 0, 5, 8, 7, 6],
  mkStep ![2, 5, 3, 0, 4, 1, 7, 6],
  mkStep ![3, 6, 0, 2, 1, 7, 4, 5],
  mkStep ![3, 8, 0, 4, 1, 5, 6, 2],
  mkStep ![7, 8, 3, 6, 4, 5, 0, 2],
  mkStep ![0, 1, 2, 3, 4, 7, 5, 8],
  mkStep ![0, 7, 1, 3, 2, 4, 5, 8],
  mkStep ![0, 8, 1, 3, 2, 4, 5, 7],
  mkStep ![1, 2, 0, 3, 4, 5, 7, 8],
  mkStep ![1, 8, 0, 3, 2, 4, 5, 7],
  mkStep ![2, 7, 0, 3, 1, 4, 5, 8],
  mkStep ![2, 8, 0, 3, 1, 4, 5, 7],
  mkStep ![3, 4, 0, 1, 2, 5, 6, 7],
  mkStep ![3, 5, 0, 1, 2, 4, 6, 7],
  mkStep ![4, 6, 0, 1, 2, 3, 5, 7],
  mkStep ![5, 6, 0, 1, 2, 3, 4, 7]]
-- n=10 edges=18 steps=27
def E10 : List (Fin 10 × Fin 10) := [(0, 3), (0, 4), (0, 5), (0, 7), (0, 9), (1, 6), (1, 9), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 9), (4, 5), (4, 6), (4, 7), (5, 8), (6, 8)]
def S10 : List (Step 10) := [mkStep ![1, 7, 6, 4, 9, 0, 3, 5],
  mkStep ![7, 8, 0, 5, 1, 6, 9, 3],
  mkStep ![8, 9, 5, 0, 6, 1, 4, 7],
  mkStep ![0, 1, 3, 6, 4, 7, 5, 8],
  mkStep ![0, 6, 5, 3, 7, 1, 8, 9],
  mkStep ![0, 8, 1, 7, 3, 5, 6, 4],
  mkStep ![1, 3, 6, 0, 7, 4, 8, 5],
  mkStep ![1, 4, 0, 5, 3, 6, 9, 8],
  mkStep ![1, 5, 0, 3, 7, 4, 8, 6],
  mkStep ![1, 8, 0, 7, 3, 5, 6, 4],
  mkStep ![2, 3, 4, 6, 5, 0, 1, 8],
  mkStep ![2, 6, 3, 0, 4, 1, 5, 8],
  mkStep ![2, 7, 3, 0, 4, 1, 5, 8],
  mkStep ![2, 8, 3, 0, 4, 5, 6, 1],
  mkStep ![2, 9, 3, 0, 4, 1, 5, 8],
  mkStep ![3, 7, 0, 1, 2, 4, 8, 5],
  mkStep ![3, 8, 0, 1, 2, 5, 6, 4],
  mkStep ![4, 8, 0, 1, 2, 5, 6, 3],
  mkStep ![4, 9, 0, 1, 2, 3, 5, 8],
  mkStep ![5, 6, 0, 1, 2, 3, 4, 7],
  mkStep ![5, 7, 0, 1, 2, 3, 4, 6],
  mkStep ![5, 9, 0, 1, 2, 3, 4, 6],
  mkStep ![6, 7, 0, 1, 2, 3, 4, 5],
  mkStep ![6, 9, 0, 1, 2, 3, 4, 5],
  mkStep ![7, 9, 0, 1, 2, 3, 4, 5],
  mkStep ![0, 2, 1, 3, 4, 5, 6, 7],
  mkStep ![1, 2, 0, 3, 4, 5, 6, 7]]
-- n=11 edges=19 steps=36
def E11 : List (Fin 11 × Fin 11) := [(0, 1), (0, 3), (0, 7), (0, 10), (1, 8), (1, 9), (1, 10), (2, 3), (2, 6), (2, 9), (2, 10), (3, 5), (3, 6), (3, 9), (4, 6), (4, 10), (5, 8), (5, 9), (7, 9)]
def S11 : List (Step 11) := [mkStep ![0, 4, 1, 10, 3, 6, 9, 2],
  mkStep ![0, 8, 3, 5, 10, 1, 2, 9],
  mkStep ![6, 7, 2, 9, 4, 0, 10, 1],
  mkStep ![7, 10, 0, 1, 6, 2, 3, 9],
  mkStep ![0, 2, 1, 9, 4, 6, 10, 7],
  mkStep ![1, 6, 0, 3, 10, 2, 7, 9],
  mkStep ![3, 7, 0, 10, 5, 9, 8, 1],
  mkStep ![3, 10, 0, 1, 6, 2, 7, 9],
  mkStep ![4, 9, 0, 1, 6, 2, 3, 10],
  mkStep ![5, 6, 3, 2, 8, 1, 0, 10],
  mkStep ![5, 7, 6, 3, 8, 0, 1, 10],
  mkStep ![5, 10, 3, 2, 6, 1, 7, 0],
  mkStep ![6, 8, 1, 0, 3, 5, 9, 7],
  mkStep ![6, 9, 2, 3, 5, 7, 10, 0],
  mkStep ![6, 10, 1, 0, 2, 3, 9, 7],
  mkStep ![7, 8, 0, 1, 3, 5, 2, 6],
  mkStep ![8, 9, 0, 1, 5, 3, 7, 6],
  mkStep ![8, 10, 0, 1, 5, 3, 7, 6],
  mkStep ![9, 10, 1, 0, 2, 3, 6, 7],
  mkStep ![0, 5, 1, 6, 2, 3, 9, 7],
  mkStep ![0, 6, 1, 8, 2, 3, 9, 5],
  mkStep ![0, 9, 1, 6, 2, 3, 10, 5],
  mkStep ![1, 2, 0, 3, 6, 9, 4, 10],
  mkStep ![1, 3, 0, 2, 6, 5, 4, 9],
  mkStep ![1, 4, 0, 6, 2, 9, 3, 5],
  mkStep ![1, 5, 0, 3, 2, 6, 9, 7],
  mkStep ![1, 7, 0, 3, 2, 6, 9, 5],
  mkStep ![2, 4, 0, 1, 3, 6, 5, 7],
  mkStep ![2, 5, 0, 1, 3, 6, 7, 8],
  mkStep ![2, 7, 0, 1, 3, 5, 6, 8],
  mkStep ![2, 8, 0, 1, 3, 5, 6, 7],
  mkStep ![3, 4, 0, 1, 2, 6, 5, 7],
  mkStep ![3, 8, 0, 1, 2, 5, 4, 6],
  mkStep ![4, 5, 0, 1, 2, 3, 6, 7],
  mkStep ![4, 7, 0, 1, 2, 3, 5, 6],
  mkStep ![4, 8, 0, 1, 2, 3, 5, 6]]
-- n=12 edges=21 steps=45
def E12 : List (Fin 12 × Fin 12) := [(0, 1), (0, 3), (0, 7), (0, 10), (0, 11), (1, 2), (1, 9), (2, 9), (3, 4), (3, 5), (3, 8), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 8), (6, 7), (6, 8), (6, 11), (7, 9)]
def S12 : List (Step 12) := [mkStep ![5, 11, 3, 0, 8, 6, 4, 7],
  mkStep ![6, 10, 8, 4, 11, 0, 5, 3],
  mkStep ![5, 7, 3, 0, 8, 6, 4, 10],
  mkStep ![5, 10, 3, 0, 8, 6, 4, 7],
  mkStep ![0, 8, 3, 4, 7, 6, 5, 10],
  mkStep ![1, 3, 0, 8, 9, 4, 7, 6],
  mkStep ![1, 5, 3, 8, 9, 7, 4, 6],
  mkStep ![1, 6, 0, 7, 5, 8, 3, 4],
  mkStep ![3, 6, 0, 1, 4, 7, 8, 5],
  mkStep ![3, 7, 1, 0, 8, 4, 5, 10],
  mkStep ![3, 9, 0, 1, 4, 7, 8, 5],
  mkStep ![3, 10, 1, 0, 4, 6, 9, 7],
  mkStep ![3, 11, 1, 0, 4, 6, 9, 7],
  mkStep ![4, 5, 3, 1, 6, 7, 8, 0],
  mkStep ![4, 11, 3, 0, 7, 5, 6, 1],
  mkStep ![5, 6, 1, 3, 7, 4, 0, 8],
  mkStep ![5, 9, 1, 3, 7, 4, 0, 8],
  mkStep ![6, 9, 1, 3, 7, 4, 0, 8],
  mkStep ![7, 8, 0, 3, 4, 5, 10, 6],
  mkStep ![7, 10, 0, 3, 4, 5, 8, 6],
  mkStep ![7, 11, 0, 3, 4, 5, 8, 6],
  mkStep ![8, 9, 0, 1, 3, 4, 7, 5],
  mkStep ![8, 10, 0, 3, 4, 5, 7, 6],
  mkStep ![8, 11, 0, 3, 4, 5, 7, 6],
  mkStep ![9, 10, 1, 0, 3, 4, 5, 7],
  mkStep ![9, 11, 1, 0, 3, 4, 5, 7],
  mkStep ![10, 11, 0, 3, 4, 5, 7, 6],
  mkStep ![0, 2, 3, 1, 7, 9, 4, 5],
  mkStep ![0, 4, 1, 3, 7, 5, 6, 8],
  mkStep ![0, 5, 1, 3, 4, 6, 9, 7],
  mkStep ![0, 6, 1, 3, 4, 5, 9, 7],
  mkStep ![0, 9, 1, 3, 4, 5, 6, 7],
  mkStep ![1, 4, 0, 3, 5, 6, 7, 8],
  mkStep ![1, 7, 0, 3, 4, 5, 6, 8],
  mkStep ![1, 8, 0, 3, 4, 5, 6, 7],
  mkStep ![1, 10, 0, 3, 4, 5, 6, 7],
  mkStep ![1, 11, 0, 3, 4, 5, 6, 7],
  mkStep ![2, 3, 0, 1, 9, 4, 5, 6],
  mkStep ![2, 4, 0, 1, 3, 5, 6, 7],
  mkStep ![2, 5, 0, 1, 3, 4, 6, 7],
  mkStep ![2, 6, 0, 1, 3, 4, 5, 7],
  mkStep ![2, 7, 0, 1, 3, 4, 5, 6],
  mkStep ![2, 8, 0, 1, 3, 4, 5, 6],
  mkStep ![2, 10, 0, 1, 3, 4, 5, 6],
  mkStep ![2, 11, 0, 1, 3, 4, 5, 6]]

theorem ok8 : chainOK (adjList E8) S8 = true := by decide +kernel

theorem seed8 : ∃ G : SimpleGraph (Fin 8), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue 8 :=
  ⟨_, chain_reach _ _ ok8, by
    rw [ncard_graphOf_eq E8 (by decide +kernel) (by decide +kernel)]; decide⟩

theorem ok9 : chainOK (adjList E9) S9 = true := by decide +kernel

theorem seed9 : ∃ G : SimpleGraph (Fin 9), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue 9 :=
  ⟨_, chain_reach _ _ ok9, by
    rw [ncard_graphOf_eq E9 (by decide +kernel) (by decide +kernel)]; decide⟩

theorem ok10 : chainOK (adjList E10) S10 = true := by decide +kernel

theorem seed10 : ∃ G : SimpleGraph (Fin 10), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue 10 :=
  ⟨_, chain_reach _ _ ok10, by
    rw [ncard_graphOf_eq E10 (by decide +kernel) (by decide +kernel)]; decide⟩

theorem ok11 : chainOK (adjList E11) S11 = true := by decide +kernel

theorem seed11 : ∃ G : SimpleGraph (Fin 11), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue 11 :=
  ⟨_, chain_reach _ _ ok11, by
    rw [ncard_graphOf_eq E11 (by decide +kernel) (by decide +kernel)]; decide⟩

theorem ok12 : chainOK (adjList E12) S12 = true := by decide +kernel

theorem seed12 : ∃ G : SimpleGraph (Fin 12), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue 12 :=
  ⟨_, chain_reach _ _ ok12, by
    rw [ncard_graphOf_eq E12 (by decide +kernel) (by decide +kernel)]; decide⟩


/-! ## Part K: the upper bound for all n ≥ 8 -/

theorem upper_reach : ∀ n, 9 ≤ n →
    ∃ G : SimpleGraph (Fin n), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h12 : n ≤ 12
    · interval_cases n
      · exact seed9
      · exact seed10
      · exact seed11
      · exact seed12
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have := step_up m (proposedValue m) (by omega) (ih m (by omega) (by omega))
      rwa [pv_step m (by omega)]

theorem upper (n : ℕ) (hn : 8 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = proposedValue n := by
  obtain ⟨G, hG, hc⟩ :
      ∃ G : SimpleGraph (Fin n), Reaches G ⊤ ∧ G.edgeSet.ncard = proposedValue n := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · exact seed8
    · exact upper_reach n hn
  exact ⟨G, weakly_of_reaches hG, hc⟩

end OMA.WsatQ3Upper

theorem OMA.solution : OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1.H1 :=
  fun n hn => OMA.WsatQ3Upper.upper n hn
