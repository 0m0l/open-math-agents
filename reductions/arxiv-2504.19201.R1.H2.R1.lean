import OMAReductions.R_arxiv_2504_19201_R1

/-!
# Large even subgraphs in 5-cycle double covers: reduction to parity covers

Source: G. Mazzuoccolo and V. Mkrtchyan, *Expanding vertices to triangles in cubic graphs*,
arXiv:2504.19201, Theorem 5, Theorem 6, Conjecture 8 and Conjecture 11.

The target `OMA.R_arxiv_2504_19201_R1.H2` says: a connected bridgeless cubic multigraph `G`
with no proper 3-edge-colouring that has a 5-cycle double cover has one whose first even
subgraph `C 0` misses at most `|V(G)| / 10` vertices.

## What this file proves with no hypothesis

`cdc_of_cover` is the converse of Theorem 5 of the paper, for one cubic graph. Let
`J 0, …, J 3` be parity subgraphs (every vertex has odd degree in each) such that every edge
is in one or two of them. Put

* `C 0` = the edges that are in exactly one `J i`,
* `C (i + 1)` = the edges `e` with `e ∈ C 0 ↔ e ∈ J i`.

Then `C 0, …, C 4` are even subgraphs, every edge is in exactly two of them, and a vertex that
`C 0` misses has degree three in some `J i`. The proof is a count at one vertex. The three
edges at a vertex have four to six memberships in total, an even number, so either one edge is
in two of the `J i` (then `C 0` has the other two edges) or all three are (then some `J i` has
all three edges and `C 0` has none).

With `cover_of_cdc` of the parent reduction this gives, for a cubic graph and each `k`: there
are four parity subgraphs that cover every edge once or twice with at most `k` vertices of
degree three, if and only if there is a 5-cycle double cover whose first even subgraph misses
at most `k` vertices. So the target is Conjecture 8 of the paper for the graphs that have a
5-cycle double cover.

## The two hypotheses

Both are about graphs that are loopless, cubic, bridgeless, connected, not 3-edge-colourable
and have a 5-cycle double cover. Both ask for four parity subgraphs that cover every edge once
or twice, with at most `|V(G)| / 10` vertices of degree three in one of them. A Petersen
colouring is written as in the reduction `arxiv-2504.19201.R2`: a map from the edges to the
edges of the Kneser graph `KG(5, 2)` that sends the three edges at each vertex bijectively to
the three edges at one vertex of `KG(5, 2)`.

* `H1`: the graphs that have a Petersen colouring. This is a known theorem (Theorem 6 and
  Corollary 2 of the paper). Step `H1` of `arxiv-2504.19201.R2` is the same statement without
  the three extra assumptions, and it has a proof by @bigdegenenergy.
* `H2`: the graphs that have no Petersen colouring. The Petersen Colouring Conjecture says
  that there is no such graph.
-/

namespace OMA.R_arxiv_2504_19201_R1_H2_R1

/-- Conjecture 8 of the paper for the graphs of the target that have a Petersen colouring. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    (∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (OMA.S_arxiv_2504_19201.degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    (∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
        u.card = 2 ∧
        Set.BijOn φ (G.incidenceSet v)
          {c : Sym2 (Finset (Fin 5)) |
            ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

/-- Conjecture 8 of the paper for the graphs of the target that have no Petersen colouring. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    (∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (OMA.S_arxiv_2504_19201.degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    (¬ ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
        u.card = 2 ∧
        Set.BijOn φ (G.incidenceSet v)
          {c : Sym2 (Finset (Fin 5)) |
            ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

/-! ### Facts about indicators -/

/-- An indicator is at most one. -/
theorem ite_le_one (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) ≤ 1 := by
  split_ifs <;> omega

/-- The indicator of `q = 1` for a number `q` that is one or two. -/
theorem ite_eq_one (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 2) : (if q = 1 then (1 : ℕ) else 0) = 2 - q := by
  split_ifs <;> omega

/-- The indicator of an equivalence has the parity of one plus the two indicators. -/
theorem iff_parity (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ↔ q)] :
    ((if (p ↔ q) then (1 : ℕ) else 0) + (if p then 1 else 0) + (if q then 1 else 0)) % 2 = 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- An edge in one or two of four sets is in exactly two of the five sets built from them:
the set of the edges in exactly one, and for each of the four sets the edges on which it agrees
with that set. -/
theorem count_five (p0 p1 p2 p3 : Prop) [Decidable p0] [Decidable p1] [Decidable p2]
    [Decidable p3] (q : ℕ)
    [Decidable (q = 1 ↔ p0)] [Decidable (q = 1 ↔ p1)] [Decidable (q = 1 ↔ p2)]
    [Decidable (q = 1 ↔ p3)]
    (hq : q = (if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0) +
      (if p3 then 1 else 0))
    (h1 : 1 ≤ q) (h2 : q ≤ 2) :
    (if q = 1 then (1 : ℕ) else 0) + ((if (q = 1 ↔ p0) then 1 else 0) +
      (if (q = 1 ↔ p1) then 1 else 0) + (if (q = 1 ↔ p2) then 1 else 0) +
      (if (q = 1 ↔ p3) then 1 else 0)) = 2 := by
  by_cases h0 : p0 <;> by_cases h1' : p1 <;> by_cases h2' : p2 <;> by_cases h3 : p3 <;>
    simp only [h0, h1', h2', h3, if_true, if_false, iff_true, iff_false] at hq ⊢ <;>
    first
      | omega
      | (subst hq; simp)

/-! ### Counts at one vertex, as facts about numbers -/

/-- The edges at a vertex that are in exactly one of the four sets: their number is even. -/
theorem vertex_even (qa qb qd t0 t1 t2 t3 : ℕ) (hS : qa + qb + qd = t0 + t1 + t2 + t3)
    (o0 : t0 % 2 = 1) (o1 : t1 % 2 = 1) (o2 : t2 % 2 = 1) (o3 : t3 % 2 = 1)
    (ua : qa ≤ 2) (ub : qb ≤ 2) (ud : qd ≤ 2) :
    ((2 - qa) + (2 - qb) + (2 - qd)) % 2 = 0 := by
  omega

/-- If no edge at a vertex is in exactly one of the four sets, one set has all three edges. -/
theorem vertex_zero (qa qb qd t0 t1 t2 t3 : ℕ) (hS : qa + qb + qd = t0 + t1 + t2 + t3)
    (o0 : t0 % 2 = 1) (o1 : t1 % 2 = 1) (o2 : t2 % 2 = 1) (o3 : t3 % 2 = 1)
    (ua : qa ≤ 2) (ub : qb ≤ 2) (ud : qd ≤ 2)
    (h0 : (2 - qa) + (2 - qb) + (2 - qd) = 0) :
    t0 = 3 ∨ t1 = 3 ∨ t2 = 3 ∨ t3 = 3 := by
  omega

/-- Parity of the number of edges at a vertex on which two sets agree. -/
theorem vertex_succ (za zb zd ya yb yd xa xb xd : ℕ)
    (pa : (za + ya + xa) % 2 = 1) (pb : (zb + yb + xb) % 2 = 1) (pd : (zd + yd + xd) % 2 = 1)
    (hy : (ya + yb + yd) % 2 = 0) (hx : (xa + xb + xd) % 2 = 1) :
    (za + zb + zd) % 2 = 0 := by
  omega

/-! ### The converse of Theorem 5 of the paper -/

/-- The converse of Theorem 5 of the paper for one cubic graph: four parity subgraphs that
cover every edge once or twice give five even subgraphs that cover every edge exactly twice,
and every vertex that `C 0` misses has degree three in one of the parity subgraphs. -/
theorem cdc_of_cover {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hcub : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (J : Fin 4 → Set (Fin m))
    (hodd : ∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v))
    (hcov : ∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) :
    ∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (OMA.S_arxiv_2504_19201.degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2) ∧
      (∀ v ∈ G.vertexSet, OMA.S_arxiv_2504_19201.degreeIn G (C 0) v = 0 →
        ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3) := by
  classical
  have hq : ∀ e : Fin m, {i : Fin 4 | e ∈ J i}.ncard =
      (if e ∈ J 0 then 1 else 0) + (if e ∈ J 1 then 1 else 0) + (if e ∈ J 2 then 1 else 0) +
        (if e ∈ J 3 then 1 else 0) := by
    intro e
    rw [OMA.R_arxiv_2504_19201_R1.ncard_setOf_fin, Fin.sum_univ_four]
  have hlow : ∀ e ∈ G.edgeSet, 1 ≤ {i : Fin 4 | e ∈ J i}.ncard := by
    intro e he
    obtain ⟨i, hi⟩ := (hcov e he).1
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hi⟩
  obtain ⟨C, hC0, hCs⟩ : ∃ C : Fin 5 → Set (Fin m),
      (∀ e, e ∈ C 0 ↔ (e ∈ G.edgeSet ∧ {i : Fin 4 | e ∈ J i}.ncard = 1)) ∧
      (∀ (i : Fin 4) (e : Fin m), e ∈ C i.succ ↔
        (e ∈ G.edgeSet ∧ ({i : Fin 4 | e ∈ J i}.ncard = 1 ↔ e ∈ J i))) :=
    ⟨Fin.cases {e | e ∈ G.edgeSet ∧ {i : Fin 4 | e ∈ J i}.ncard = 1}
      (fun i => {e | e ∈ G.edgeSet ∧ ({i : Fin 4 | e ∈ J i}.ncard = 1 ↔ e ∈ J i)}),
      fun e => Iff.rfl, fun i e => Iff.rfl⟩
  -- the data at one vertex
  have key : ∀ v ∈ G.vertexSet, ∃ a b d : Fin m, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      G.incidenceSet v = {a, b, d} ∧ a ∈ G.edgeSet ∧ b ∈ G.edgeSet ∧ d ∈ G.edgeSet := by
    intro v hv
    obtain ⟨a, b, d, hab, had, hbd, hABC⟩ := Set.ncard_eq_three.mp (hcub v hv)
    exact ⟨a, b, d, hab, had, hbd, hABC,
      G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp),
      G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp),
      G.incidenceSet_subset_edgeSet v (by rw [hABC]; simp)⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun e he => ((hC0 e).mp he).1
    · exact fun e he => ((hCs j e).mp he).1
  · intro i v hv
    obtain ⟨a, b, d, hab, had, hbd, hABC, haE, hbE, hdE⟩ := key v hv
    have o0 := Nat.odd_iff.mp (hodd 0 v hv)
    have o1 := Nat.odd_iff.mp (hodd 1 v hv)
    have o2 := Nat.odd_iff.mp (hodd 2 v hv)
    have o3 := Nat.odd_iff.mp (hodd 3 v hv)
    rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC] at o0 o1 o2 o3
    have hS : {i : Fin 4 | a ∈ J i}.ncard + {i : Fin 4 | b ∈ J i}.ncard +
        {i : Fin 4 | d ∈ J i}.ncard =
        ((if a ∈ J 0 then 1 else 0) + (if b ∈ J 0 then 1 else 0) + (if d ∈ J 0 then 1 else 0)) +
        ((if a ∈ J 1 then 1 else 0) + (if b ∈ J 1 then 1 else 0) + (if d ∈ J 1 then 1 else 0)) +
        ((if a ∈ J 2 then 1 else 0) + (if b ∈ J 2 then 1 else 0) + (if d ∈ J 2 then 1 else 0)) +
        ((if a ∈ J 3 then 1 else 0) + (if b ∈ J 3 then 1 else 0) + (if d ∈ J 3 then 1 else 0)) := by
      rw [hq a, hq b, hq d]
      ring
    have ua := (hcov a haE).2
    have ub := (hcov b hbE).2
    have ud := (hcov d hdE).2
    have ya := ite_eq_one _ (hlow a haE) ua
    have yb := ite_eq_one _ (hlow b hbE) ub
    have yd := ite_eq_one _ (hlow d hdE) ud
    have hev : ((if {i : Fin 4 | a ∈ J i}.ncard = 1 then 1 else 0) +
        (if {i : Fin 4 | b ∈ J i}.ncard = 1 then 1 else 0) +
        (if {i : Fin 4 | d ∈ J i}.ncard = 1 then 1 else 0)) % 2 = 0 := by
      rw [ya, yb, yd]
      exact vertex_even _ _ _ _ _ _ _ hS o0 o1 o2 o3 ua ub ud
    rw [Nat.even_iff, OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hC0, haE, hbE, hdE, true_and]
      exact hev
    · have oj := Nat.odd_iff.mp (hodd j v hv)
      rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC] at oj
      simp only [hCs, haE, hbE, hdE, true_and]
      exact vertex_succ _ _ _ _ _ _ _ _ _
        (iff_parity ({i : Fin 4 | a ∈ J i}.ncard = 1) (a ∈ J j))
        (iff_parity ({i : Fin 4 | b ∈ J i}.ncard = 1) (b ∈ J j))
        (iff_parity ({i : Fin 4 | d ∈ J i}.ncard = 1) (d ∈ J j)) hev oj
  · intro e he
    rw [OMA.R_arxiv_2504_19201_R1.ncard_setOf_fin, Fin.sum_univ_succ, Fin.sum_univ_four]
    simp only [hC0, hCs, he, true_and]
    exact count_five _ _ _ _ _ (hq e) (hlow e he) (hcov e he).2
  · intro v hv h0
    obtain ⟨a, b, d, hab, had, hbd, hABC, haE, hbE, hdE⟩ := key v hv
    have o0 := Nat.odd_iff.mp (hodd 0 v hv)
    have o1 := Nat.odd_iff.mp (hodd 1 v hv)
    have o2 := Nat.odd_iff.mp (hodd 2 v hv)
    have o3 := Nat.odd_iff.mp (hodd 3 v hv)
    rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC] at o0 o1 o2 o3 h0
    simp only [hC0, haE, hbE, hdE, true_and] at h0
    have hS : {i : Fin 4 | a ∈ J i}.ncard + {i : Fin 4 | b ∈ J i}.ncard +
        {i : Fin 4 | d ∈ J i}.ncard =
        ((if a ∈ J 0 then 1 else 0) + (if b ∈ J 0 then 1 else 0) + (if d ∈ J 0 then 1 else 0)) +
        ((if a ∈ J 1 then 1 else 0) + (if b ∈ J 1 then 1 else 0) + (if d ∈ J 1 then 1 else 0)) +
        ((if a ∈ J 2 then 1 else 0) + (if b ∈ J 2 then 1 else 0) + (if d ∈ J 2 then 1 else 0)) +
        ((if a ∈ J 3 then 1 else 0) + (if b ∈ J 3 then 1 else 0) + (if d ∈ J 3 then 1 else 0)) := by
      rw [hq a, hq b, hq d]
      ring
    have ua := (hcov a haE).2
    have ub := (hcov b hbE).2
    have ud := (hcov d hdE).2
    rw [ite_eq_one _ (hlow a haE) ua, ite_eq_one _ (hlow b hbE) ub,
      ite_eq_one _ (hlow d hdE) ud] at h0
    rcases vertex_zero _ _ _ _ _ _ _ hS o0 o1 o2 o3 ua ub ud h0 with h | h | h | h
    · exact ⟨0, by rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC]; exact h⟩
    · exact ⟨1, by rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC]; exact h⟩
    · exact ⟨2, by rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC]; exact h⟩
    · exact ⟨3, by rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq G v a b d hab had hbd hABC]; exact h⟩

/-- The step `H2` of the reduction `arxiv-2504.19201.R1` from Conjecture 8 of the paper for
the graphs that have a 5-cycle double cover, with and without a Petersen colouring. -/
theorem main : H1 → H2 → OMA.R_arxiv_2504_19201_R1.H2 := by
  intro h1 h2 n m G hloop hcub hbr hconn h3 hcdc
  have hJ : ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard := by
    by_cases hφ : ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
        ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
          u.card = 2 ∧
          Set.BijOn φ (G.incidenceSet v)
            {c : Sym2 (Finset (Fin 5)) |
              ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}
    · exact h1 n m G hloop hcub hbr hconn h3 hcdc hφ
    · exact h2 n m G hloop hcub hbr hconn h3 hcdc hφ
  obtain ⟨J, -, hJodd, hJcov, hJbad⟩ := hJ
  obtain ⟨C, hCE, hCeven, hCdbl, hCmiss⟩ := cdc_of_cover G hcub J hJodd hJcov
  refine ⟨C, hCE, hCeven, hCdbl, ?_⟩
  have hsub : {v : Fin n | v ∈ G.vertexSet ∧ OMA.S_arxiv_2504_19201.degreeIn G (C 0) v = 0} ⊆
      {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3} :=
    fun v hv => hCmiss v hv.1 hv.2
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end OMA.R_arxiv_2504_19201_R1_H2_R1
