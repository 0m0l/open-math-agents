import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @shtorin
-- Credit: @pankajarm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/165526
/-
# An alternating path between odd circuits

For the no-crossing case in @MBimrose #293995. The four cycle lemmas
and the componentwise partner construction are from @shtorin's joined
case #165526, building on #118897 and @LordMike #16798.

Choose one vertex on each odd circuit of G minus N. Pair all remaining
vertices along their circuits. Pair the two chosen vertices with an
auxiliary edge in the complete graph, giving a perfect matching M.
The symmetric difference of M and N consists of alternating cycles.
Deleting the auxiliary edge leaves its two ends connected inside G.
Both end edges of a simple path between them must belong to N.
-/

open SimpleGraph
open scoped symmDiff

namespace FanRaspaudOddPath

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every vertex of a cycle sits at a position below its length. -/
lemma cycle_index {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle) {v : V}
    (hv : v ∈ p.support) : ∃ i, i < p.length ∧ p.getVert i = v := by
  obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rcases Nat.lt_or_ge n p.length with h | h
  · exact ⟨n, h, hn⟩
  · refine ⟨0, by have := hp.three_le_length; omega, ?_⟩
    have : n = p.length := by omega
    rw [Walk.getVert_zero, ← hn, this, Walk.getVert_length]

/-- A map on positions of a cycle descends to a map on its vertices. -/
lemma cycle_partner_of_index {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle)
    (D : ℕ → Prop) (j : ℕ → ℕ) (hD : ∀ i, D i → i < p.length) :
    ∃ g : V → V, ∀ i, D i → g (p.getVert i) = p.getVert (j i) := by
  classical
  refine ⟨fun v => if h : ∃ i, D i ∧ p.getVert i = v then p.getVert (j (Nat.find h)) else v,
    fun i hi => ?_⟩
  have h : ∃ k, D k ∧ p.getVert k = p.getVert i := ⟨i, hi, rfl⟩
  have hk : Nat.find h = i := by
    have hs := Nat.find_spec h
    have h1 := hD _ hs.1
    have h2 := hD i hi
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hs.2
  simp only [dif_pos h, hk]

/-- An even cycle has a perfect matching, given as a fixed-point-free involution. -/
lemma even_cycle_partner {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle)
    (he : Even p.length) :
    ∃ g : V → V, ∀ v ∈ p.support, g v ∈ p.support ∧ g (g v) = v ∧ G.Adj v (g v) := by
  let j : ℕ → ℕ := fun i => if Even i then i + 1 else i - 1
  obtain ⟨g, hg⟩ := cycle_partner_of_index hp (fun i => i < p.length) j (fun i h => h)
  have hjlt : ∀ i, i < p.length → j i < p.length := by
    intro i hi
    simp only [j]
    split_ifs with h
    · rcases he with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
    · omega
  have hjj : ∀ i, i < p.length → j (j i) = i := by
    intro i hi
    simp only [j]
    rcases Nat.even_or_odd i with h | h
    · rw [if_pos h, if_neg (Nat.not_even_iff_odd.mpr h.add_one)]; omega
    · rcases h with ⟨m, hm⟩
      rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, hm⟩), if_pos ⟨m, by omega⟩]; omega
  have hadj : ∀ i, i < p.length → G.Adj (p.getVert i) (p.getVert (j i)) := by
    intro i hi
    simp only [j]
    split_ifs with h
    · exact p.adj_getVert_succ (by rcases he with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega)
    · have h1 : 1 ≤ i := by rcases Nat.not_even_iff_odd.mp h with ⟨m, hm⟩; omega
      have := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [Nat.sub_add_cancel h1] at this
      exact this.symm
  refine ⟨g, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := cycle_index hp hv
  rw [hg i hi]
  refine ⟨p.getVert_mem_support _, ?_, hadj i hi⟩
  rw [hg (j i) (hjlt i hi), hjj i hi]

/-- An odd cycle based at `r` minus `r` has a perfect matching, given as an involution. -/
lemma odd_cycle_partner {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle)
    (ho : Odd p.length) :
    ∃ g : V → V, ∀ v ∈ p.support, v ≠ r →
      g v ∈ p.support ∧ g v ≠ r ∧ g (g v) = v ∧ G.Adj v (g v) := by
  let j : ℕ → ℕ := fun i => if Odd i then i + 1 else i - 1
  let D : ℕ → Prop := fun i => 1 ≤ i ∧ i < p.length
  obtain ⟨g, hg⟩ := cycle_partner_of_index hp D j (fun i h => h.2)
  have hjD : ∀ i, D i → D (j i) := by
    intro i hi
    simp only [j, D] at hi ⊢
    split_ifs with h
    · rcases ho with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
    · rcases Nat.not_odd_iff_even.mp h with ⟨m, hm⟩; omega
  have hjj : ∀ i, D i → j (j i) = i := by
    intro i hi
    simp only [j]
    rcases Nat.even_or_odd i with h | h
    · rcases h with ⟨m, hm⟩
      have : 1 ≤ i := hi.1
      rw [if_neg (Nat.not_odd_iff_even.mpr ⟨m, hm⟩), if_pos ⟨m - 1, by omega⟩]; omega
    · rw [if_pos h, if_neg (Nat.not_odd_iff_even.mpr h.add_one)]; omega
  have hadj : ∀ i, D i → G.Adj (p.getVert i) (p.getVert (j i)) := by
    intro i hi
    simp only [j]
    split_ifs with h
    · exact p.adj_getVert_succ (by rcases ho with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; have := hi.2; omega)
    · have h1 : 1 ≤ i := hi.1
      have := p.adj_getVert_succ (i := i - 1) (by have := hi.2; omega)
      rw [Nat.sub_add_cancel h1] at this
      exact this.symm
  refine ⟨g, fun v hv hvr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := cycle_index hp hv
  have hi0 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact absurd (Walk.getVert_zero p) hvr
    · exact h
  have hDi : D i := ⟨hi0, hi⟩
  rw [hg i hDi]
  refine ⟨p.getVert_mem_support _, fun h => ?_, ?_, hadj i hDi⟩
  · have h0 := hjD i hDi
    have h' : p.getVert (j i) = p.getVert 0 := h.trans (Walk.getVert_zero p).symm
    have := hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := h0.2; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h'
    have := h0.1
    omega
  · rw [hg (j i) (hjD i hDi), hjj i hDi]

omit [DecidableEq V] in
private theorem aux_graph {G : SimpleGraph V} {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {x y : V} (hn : ¬ N.Adj x y) {M : (⊤ : SimpleGraph V).Subgraph}
    (hM : M.IsPerfectMatching) (hxy : M.Adj x y)
    (hsub : ∀ v w, M.Adj v w → v ≠ x → v ≠ y → G.Adj v w) :
    ∃ A : SimpleGraph V, A ≤ G ∧ A.Reachable x y ∧ A.IsAlternating N.spanningCoe ∧
      (∀ v, A.Adj x v → N.Adj x v) ∧ (∀ v, A.Adj y v → N.Adj y v) := by
  let C := N.spanningCoe ∆ M.spanningCoe
  let A := C.deleteEdges {s(x,y)}
  have hC : C.Adj x y := by simp [C, symmDiff_def, hn, hxy]
  have hle : A ≤ C := C.deleteEdges_le _
  have edge_cases {v w : V} (h : A.Adj v w) :
      N.Adj v w ∨ (M.Adj v w ∧ v ≠ x ∧ v ≠ y) := by
    have hsup : C ≤ N.spanningCoe ⊔ M.spanningCoe := symmDiff_le_sup
    have hne : s(v,w) ∉ ({s(x,y)} : Set (Sym2 V)) := (deleteEdges_adj.mp h).2
    have hsplit : N.Adj v w ∨ M.Adj v w := hsup (hle h)
    rcases hsplit with hN' | hM'
    · exact Or.inl hN'
    · refine Or.inr ⟨hM', ?_, ?_⟩
      · rintro rfl
        apply hne
        rw [hM.1.eq_of_adj_left hM' hxy]
        exact Set.mem_singleton _
      · rintro rfl
        apply hne
        rw [hM.1.eq_of_adj_left hM' hxy.symm, Sym2.eq_swap]
        exact Set.mem_singleton _
  refine ⟨A, ?_, (hN.symmDiff_isCycles hM).reachable_deleteEdges hC,
    (hN.isAlternating_symmDiff_left hM).mono hle, ?_, ?_⟩
  · intro v w hw
    rcases edge_cases hw with h | ⟨h, hvx, hvy⟩
    · exact h.adj_sub
    · exact hsub v w h hvx hvy
  · exact fun _ h => (edge_cases h).resolve_right fun he => he.2.1 rfl
  · exact fun _ h => (edge_cases h).resolve_right fun he => he.2.2 rfl

private theorem path_parity {G N : SimpleGraph V} {x y : V} (hn : x ≠ y)
    (halt : G.IsAlternating N) (hx : ∀ v, G.Adj x v → N.Adj x v)
    (hy : ∀ v, G.Adj y v → N.Adj y v) (Q : G.Walk x y) (hp : Q.IsPath) :
    (∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val)) ∧ Odd Q.length := by
  have step : ∀ i : ℕ, i < Q.length → (N.Adj (Q.getVert i) (Q.getVert (i+1)) ↔ Even i) := by
    intro i
    induction i with
    | zero =>
      intro h
      have h0 := Q.adj_getVert_succ h
      rw [Q.getVert_zero] at h0 ⊢
      exact iff_of_true (hx _ h0) (by simp)
    | succ i ih =>
      intro h
      have h' : i < Q.length := by omega
      have diff : Q.getVert i ≠ Q.getVert (i+1+1) := by
        intro he
        have := hp.getVert_injOn (show i ≤ Q.length by omega)
          (show i+1+1 ≤ Q.length by omega) he
        omega
      have alt := halt diff.symm (Q.adj_getVert_succ h) (Q.adj_getVert_succ h').symm
      rw [N.adj_comm (Q.getVert (i+1)) (Q.getVert i), ih h'] at alt
      exact alt.trans Nat.even_add_one.symm
  constructor
  · intro i
    have hi : i.val < Q.length := by simpa using i.isLt
    rw [List.get_eq_getElem, Walk.getElem_edges i.isLt, mem_edgeSet]
    exact step _ hi
  · have hpos : Q.length ≠ 0 := by
      intro he
      have hv := Q.getVert_length
      rw [he, Q.getVert_zero] at hv
      exact hn hv
    let k := Q.length - 1
    have hk : k < Q.length := by omega
    have he : k + 1 = Q.length := by omega
    have hadj := Q.adj_getVert_succ hk
    rw [he, Q.getVert_length] at hadj
    have ev : Even k := (step k hk).mp (by
      rw [he, Q.getVert_length]
      exact (hy _ hadj.symm).symm)
    rw [← he]
    exact ev.add_one

theorem odd_path : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H3 := by
  intro V _ _ G _ hcub _ N hN h2 hno
  classical
  set F := G.deleteEdges N.edgeSet with hF
  obtain ⟨c,d,hcd,hboth⟩ := Set.ncard_eq_two.mp h2
  obtain ⟨x,rfl⟩ := c.exists_rep
  obtain ⟨y,rfl⟩ := d.exists_rep
  have hox : Odd (F.connectedComponentMk x).supp.ncard := by
    change F.connectedComponentMk x ∈ {c : F.ConnectedComponent | Odd c.supp.ncard}
    rw [hboth]
    exact Or.inl rfl
  have hoy : Odd (F.connectedComponentMk y).supp.ncard := by
    change F.connectedComponentMk y ∈ {c : F.ConnectedComponent | Odd c.supp.ncard}
    rw [hboth]
    exact Or.inr rfl
  have hne : F.connectedComponentMk x ≠ F.connectedComponentMk y := hcd
  have hxy_ne : x ≠ y := fun e => hne (congrArg F.connectedComponentMk e)
  have hxy : ¬ N.Adj x y := fun h => hno ⟨x, y, h, hox, hoy, hne⟩
  have hdeg : ∀ v, F.degree v = 2 :=
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1.degree_deleteEdges_eq_two
      hcub hN
  have hcyc : F.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree, hdeg]
  have hnb : ∀ v, (F.neighborSet v).Nonempty := by
    intro v
    obtain ⟨w, hw⟩ : (F.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree, hdeg]; omega
    exact ⟨w, (mem_neighborFinset _ _ _).mp hw⟩
  set cx := F.connectedComponentMk x
  set cy := F.connectedComponentMk y
  have hodd_only : ∀ c : F.ConnectedComponent, Odd c.supp.ncard → c = cx ∨ c = cy := by
    intro c hc
    have hm : c ∈ {d : F.ConnectedComponent | Odd d.supp.ncard} := hc
    rw [hboth] at hm
    exact hm
  have hmem : ∀ v, v ∈ (F.connectedComponentMk v).supp :=
    fun v => (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hpart : ∀ c : F.ConnectedComponent, ∃ g : V → V, ∀ v ∈ c.supp, v ≠ x → v ≠ y →
      g v ∈ c.supp ∧ g v ≠ x ∧ g v ≠ y ∧ g (g v) = v ∧ F.Adj v (g v) := by
    intro c
    -- `r` is the base of the cycle of `c`: `x` or `y` on the odd circuits
    have hcase : ∃ r ∈ c.supp, (Odd c.supp.ncard → (r = x ∨ r = y)) := by
      by_cases hcx : c = cx
      · exact ⟨x, hcx ▸ hmem x, fun _ => Or.inl rfl⟩
      · by_cases hcy : c = cy
        · exact ⟨y, hcy ▸ hmem y, fun _ => Or.inr rfl⟩
        · obtain ⟨r, hr⟩ := c.nonempty_supp
          exact ⟨r, hr, fun ho => ((hodd_only c ho).elim hcx hcy).elim⟩
    obtain ⟨r, hr, hrodd⟩ := hcase
    obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hr (hnb r)
    have hlen : p.length = c.supp.ncard := by
      rw [← OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1.IsCycle_ncard_verts hp,
        hverts]
    have hsupp : ∀ v, v ∈ p.support ↔ v ∈ c.supp := by
      intro v; rw [← Walk.mem_verts_toSubgraph, hverts]
    -- the other special vertex is not in `c`
    have hcomp : ∀ v ∈ c.supp, F.connectedComponentMk v = c :=
      fun v hv => (ConnectedComponent.mem_supp_iff _ _).mp hv
    rcases Nat.even_or_odd c.supp.ncard with he | ho
    · obtain ⟨g, hg⟩ := even_cycle_partner hp (hlen ▸ he)
      refine ⟨g, fun v hv hvx hvy => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hg v ((hsupp v).mpr hv)
      have hgc := (hsupp _).mp h1
      refine ⟨hgc, fun h => ?_, fun h => ?_, h2, h3⟩
      · have := hcomp _ hgc; rw [h] at this
        have hc : Odd c.supp.ncard := this ▸ hox
        exact (Nat.not_even_iff_odd.mpr hc) he
      · have := hcomp _ hgc; rw [h] at this
        have hc : Odd c.supp.ncard := this ▸ hoy
        exact (Nat.not_even_iff_odd.mpr hc) he
    · obtain ⟨g, hg⟩ := odd_cycle_partner hp (hlen ▸ ho)
      rcases hrodd ho with rfl | rfl
      · refine ⟨g, fun v hv hvx hvy => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hg v ((hsupp v).mpr hv) hvx
        have hgc := (hsupp _).mp h1
        refine ⟨hgc, h2, fun h => hne ?_, h3, h4⟩
        show F.connectedComponentMk r = F.connectedComponentMk y
        rw [hcomp _ hr, ← h, hcomp _ hgc]
      · refine ⟨g, fun v hv hvx hvy => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hg v ((hsupp v).mpr hv) hvy
        have hgc := (hsupp _).mp h1
        refine ⟨hgc, fun h => hne ?_, h2, h3, h4⟩
        show F.connectedComponentMk x = F.connectedComponentMk r
        rw [hcomp _ hr, ← h, hcomp _ hgc]
  choose g hg using hpart
  let f : V → V := fun v => if v = x then y else if v = y then x else g (F.connectedComponentMk v) v
  have fx : f x = y := by simp [f]
  have fy : f y = x := by simp [f, hxy_ne.symm]
  have hf : ∀ v, f (f v) = v ∧ v ≠ f v ∧ (v ≠ x → v ≠ y → F.Adj v (f v)) := by
    intro v
    by_cases hvx : v = x
    · rw [hvx, fx, fy]
      exact ⟨rfl, hxy_ne, fun h => absurd rfl h⟩
    · by_cases hvy : v = y
      · rw [hvy, fy, fx]
        exact ⟨rfl, hxy_ne.symm, fun _ h => absurd rfl h⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hg _ v (hmem v) hvx hvy
        have hc : F.connectedComponentMk (g (F.connectedComponentMk v) v) = F.connectedComponentMk v :=
          (ConnectedComponent.mem_supp_iff _ _).mp h1
        have fv : f v = g (F.connectedComponentMk v) v := by simp [f, hvx, hvy]
        have fgv : f (g (F.connectedComponentMk v) v) = v := by simp [f, h2, h3, hc, h4]
        rw [fv, fgv]
        exact ⟨rfl, h5.ne, fun _ _ => h5⟩
  let M₁ : (⊤ : SimpleGraph V).Subgraph :=
    { verts := Set.univ
      Adj := fun v w => w = f v
      adj_sub := fun h => h ▸ (SimpleGraph.top_adj _ _).mpr (hf _).2.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w h => by rw [h, (hf v).1]⟩ }
  have hM₁ : M₁.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    exact ⟨f v, rfl, fun w h => h⟩
  have hsub : ∀ v w, M₁.Adj v w → v ≠ x → v ≠ y → G.Adj v w := by
    intro v w hw hvx hvy
    change w = f v at hw
    rw [hw]
    exact (deleteEdges_adj.mp ((hf v).2.2 hvx hvy)).1
  have haux : M₁.Adj x y := fx.symm
  obtain ⟨A,hle,hr,halt,hx,hy⟩ := aux_graph hN hxy hM₁ haux hsub
  obtain ⟨Q,hQ⟩ := hr.exists_isPath
  obtain ⟨hpar,hodd⟩ := path_parity hxy_ne halt hx hy Q hQ
  refine ⟨x, y, Q.mapLe hle, hxy_ne, (Walk.isPath_mapLe hle).mpr hQ, hox, hoy, hne, ?_, ?_⟩
  · rw [Subgraph.edgeSet_spanningCoe] at hpar
    exact (congrArg (fun l : List (Sym2 V) =>
      ∀ i : Fin l.length, l.get i ∈ N.edgeSet ↔ Even i.val)
      (Walk.edges_mapLe_eq_edges hle Q)).mpr hpar
  · simpa only [Walk.length_mapLe] using hodd

end FanRaspaudOddPath

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H3 :=
  FanRaspaudOddPath.odd_path
