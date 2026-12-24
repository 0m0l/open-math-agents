import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

-- Reduction opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R5
-- of step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2
-- Credit: @sbkoth (building on R1 by @kaitsbox37-pixel; strictly strengthens R2 2*d < n bound)
--
-- Proves unconditionally that every finite connected vertex-transitive graph on n >= 3 vertices
-- with degree d satisfying either d <= 2 or 2*d + 2 >= n has a Hamiltonian path.
-- In particular, for composite n, this eliminates:
--   * all graphs with d <= 2 (disconnected for d <= 1, single cycle for d = 2),
--   * all graphs with 2*d + 2 >= n (Dirac/Posa splice + twin-class divisibility for 2*d = n - 2),
--   * hence all even composite orders n < 10 (i.e. n = 4, 6, 8) and
--     all odd composite orders n < 15 (i.e. n = 9, since handshaking forces even d >= 4).

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R5

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

/-- Even composite order >= 10 with degree d satisfying 3 <= d and 2*d + 2 < n. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    10 ≤ Fintype.card V → ¬ (Fintype.card V).Prime → Even (Fintype.card V) →
    G.Connected → IsVertexTransitive G →
    (∀ v : V, 3 ≤ (G.neighborSet v).ncard ∧ 2 * (G.neighborSet v).ncard + 2 < Fintype.card V) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Odd composite order >= 15 with even degree d satisfying 4 <= d and 2*d + 2 < n. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    15 ≤ Fintype.card V → ¬ (Fintype.card V).Prime → Odd (Fintype.card V) →
    G.Connected → IsVertexTransitive G →
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard ∧ Even (G.neighborSet v).ncard ∧
      2 * (G.neighborSet v).ncard + 2 < Fintype.card V) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Convert a nonempty list of adjacent vertices into a walk whose support is that list. -/
private def walkOfChain : ∀ (l : List V) (h : l ≠ []) (_ : l.IsChain G.Adj),
    { p : G.Walk (l.head h) (l.getLast h) // p.support = l }
  | [_], _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: rest, _, hc =>
    have hxy : G.Adj x y := (List.isChain_cons_cons.mp hc).1
    have hrest : (y :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    let r := walkOfChain (y :: rest) (List.cons_ne_nil y rest) hrest
    ⟨SimpleGraph.Walk.cons hxy r.1, congrArg (x :: ·) r.2⟩

/-- A Hamiltonian path follows from a duplicate-free adjacent list of length `Fintype.card V`. -/
private lemma hamiltonian_of_list (l : List V) (hne : l ≠ []) (hc : l.IsChain G.Adj)
    (hnd : l.Nodup) (hlen : l.length = Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  let ⟨p, hp⟩ := walkOfChain l hne hc
  have hmem : ∀ a : V, a ∈ l := by
    have huniv : l.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen]
    intro a
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ a)
  refine ⟨l.head hne, l.getLast hne, p, fun a => ?_⟩
  rw [hp]
  exact le_antisymm (List.nodup_iff_count_le_one.mp hnd a) (List.count_pos_iff.mpr (hmem a))

/-- A vertex-transitive graph is regular of degree `d = (G.neighborSet u₀).ncard`. -/
private lemma isRegular_of_vt [DecidableRel G.Adj] (hvt : IsVertexTransitive G) (u₀ : V) :
    G.IsRegularOfDegree (G.neighborSet u₀).ncard := by
  intro v
  obtain ⟨f, hf⟩ := hvt u₀ v
  have himg : f '' G.neighborSet u₀ = G.neighborSet v := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hx ⊢
      rw [← hf]
      exact f.map_rel_iff.mpr hx
    · intro hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborSet] at hw ⊢
      exact f.map_rel_iff.mp (by rwa [hf, f.apply_symm_apply])
  have hcard : (G.neighborSet v).ncard = (G.neighborSet u₀).ncard := by
    rw [← himg]
    exact Set.ncard_image_of_injective _ f.injective
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  exact hcard

/-- Helper: `IsChain G.Adj` is preserved by reversing a list (since `G.Adj` is symmetric). -/
private lemma isChain_reverse {l : List V} (hc : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hc.imp (fun _ _ h => h.symm)

/-- Helper: `IsChain G.Adj` for appending two nonempty chains linked at their boundary. -/
private lemma isChain_append {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (hca : a.IsChain G.Adj) (hcb : b.IsChain G.Adj) (hlink : G.Adj (a.getLast ha) (b.head hb)) :
    (a ++ b).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hca, hcb, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast ha, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hb, Option.mem_some_iff] at hy
  rwa [← hx, ← hy]

/-- Helper: `l.take m` is a chain if `l` is. -/
private lemma isChain_take {l : List V} (hc : l.IsChain G.Adj) (m : ℕ) :
    (l.take m).IsChain G.Adj :=
  hc.take m

/-- Helper: `l.drop m` is a chain if `l` is. -/
private lemma isChain_drop {l : List V} (hc : l.IsChain G.Adj) (m : ℕ) :
    (l.drop m).IsChain G.Adj :=
  hc.drop m

/-- Exists a simple path of maximum length. -/
private lemma exists_longest_path (hne_v : Nonempty V) :
    ∃ l : List V, l ≠ [] ∧ l.IsChain G.Adj ∧ l.Nodup ∧
      ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ l : List V, l.length = m ∧ l.IsChain G.Adj ∧ l.Nodup
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne_v
  obtain ⟨v₀⟩ := hne_v
  have h1 : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨[v₀], rfl, List.isChain_singleton v₀, List.nodup_singleton v₀⟩
  let M := S.max' ⟨1, h1⟩
  have hM : M ∈ S := Finset.max'_mem S ⟨1, h1⟩
  have hMge : 1 ≤ M := Finset.le_max' S 1 h1
  obtain ⟨l, hlen, hc, hnd⟩ := (Finset.mem_filter.mp hM).2
  have hne : l ≠ [] := fun e => by simp [e] at hlen; omega
  refine ⟨l, hne, hc, hnd, fun l' hc' hnd' => ?_⟩
  have hle : l'.length ≤ Fintype.card V := hnd'.length_le_card
  have hmem : l'.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨l', rfl, hc', hnd'⟩⟩
  rw [hlen]
  exact Finset.le_max' S l'.length hmem

/-- Every neighbor of an endpoint of a longest simple path lies on the path. -/
private lemma adj_head_mem_of_longest {l : List V} (hne : l ≠ [])
    (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length)
    {w : V} (hw : G.Adj w (l.head hne)) : w ∈ l := by
  by_contra hnot
  have hc' : (w :: l).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hy
      rwa [← hy], hc⟩
  have hnd' : (w :: l).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hle := hmax (w :: l) hc' hnd'
  simp at hle

/-- In a connected graph, any nonempty proper subset of vertices has an edge crossing out. -/
private lemma exists_cross_edge (hconn : G.Connected) {s : List V} (hs : s ≠ [])
    (hlt : s.length < Fintype.card V) (hnd : s.Nodup) :
    ∃ w ∈ (Finset.univ : Finset V), w ∉ s ∧ ∃ x ∈ s, G.Adj w x := by
  have hne_univ : s.toFinset ≠ Finset.univ := by
    intro h
    have hc : s.toFinset.card = Fintype.card V := by rw [h, Finset.card_univ]
    rw [List.toFinset_card_of_nodup hnd] at hc
    omega
  obtain ⟨u, hu⟩ : ∃ u : V, u ∉ s := by
    by_contra! hall
    apply hne_univ
    ext x
    simp [hall x]
  let a : V := s.head hs
  obtain ⟨p⟩ := hconn.preconnected u a
  have aux : ∀ {x y : V} (q : G.Walk x y), x ∉ s → y ∈ s → ∃ w, w ∉ s ∧ ∃ z ∈ s, G.Adj w z := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hy hx
    | @cons x z y hxz q' ih =>
      intro hx hy
      by_cases hz : z ∈ s
      · exact ⟨x, hx, z, hz, hxz⟩
      · exact ih hz hy
  obtain ⟨w, hw, z, hz, hadj⟩ := aux p hu (List.head_mem hs)
  exact ⟨w, Finset.mem_univ w, hw, z, hz, hadj⟩

/-- A cycle `c` (adjacent chain with `c.getLast ~ c.head`) cannot be strictly shorter
    than `Fintype.card V` if it has maximum path length in a connected graph. -/
private lemma cycle_length_eq_card (hconn : G.Connected) {c : List V} (hcne : c ≠ [])
    (hcc : c.IsChain G.Adj) (hnd : c.Nodup) (hclose : G.Adj (c.getLast hcne) (c.head hcne))
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ c.length) :
    c.length = Fintype.card V := by
  by_contra hne_len
  have hlt : c.length < Fintype.card V := lt_of_le_of_ne hnd.length_le_card hne_len
  obtain ⟨w, _, hw_not, x, hx_mem, hwx⟩ := exists_cross_edge hconn hcne hlt hnd
  obtain ⟨r, hr, hxr⟩ := List.getElem_of_mem hx_mem
  have hwx' : G.Adj w (c.get ⟨r, hr⟩) := by simpa [hxr] using hwx
  let a := c.drop r
  let b := c.take r
  have ha_len : a.length = c.length - r := by simp [a]
  have ha_ne : a ≠ [] := fun e => by have := congrArg List.length e; simp [ha_len] at this; omega
  have ha_head : a.head ha_ne = c.get ⟨r, hr⟩ := by
    rw [List.head_eq_getElem_zero]
    simp [a]
  let rot := a ++ b
  have hrot_perm : rot.Perm c :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hrot_nd : rot.Nodup := hrot_perm.nodup_iff.mpr hnd
  have hrot_len : rot.length = c.length := hrot_perm.length_eq
  have hrot_ne : rot ≠ [] := fun e => by simp [e] at hrot_len; exact hcne (List.eq_nil_of_length_eq_zero hrot_len.symm)
  have hrot_head : rot.head hrot_ne = c.get ⟨r, hr⟩ := by
    exact (List.head_append_of_ne_nil ha_ne).trans ha_head
  have hrot_chain : rot.IsChain G.Adj := by
    by_cases hr0 : r = 0
    · simp [rot, a, b, hr0, hcc]
    · have hb_len : b.length = r := by simp [b]; omega
      have hb_ne : b ≠ [] := fun e => by have := congrArg List.length e; simp [hb_len] at this; omega
      have ha_last : a.getLast ha_ne = c.getLast hcne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp [a, ha_len]; congr 1; omega
      have hb_head : b.head hb_ne = c.head hcne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        simp [b]
      exact isChain_append ha_ne hb_ne (isChain_drop hcc r) (isChain_take hcc r)
        (by rw [ha_last, hb_head]; exact hclose)
  have hw_not_rot : w ∉ rot := fun h => hw_not (hrot_perm.subset h)
  have hc' : (w :: rot).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hrot_ne, Option.mem_some_iff] at hy
      rw [← hy, hrot_head]; exact hwx', hrot_chain⟩
  have hle := hmax (w :: rot) hc' (List.nodup_cons.mpr ⟨hw_not_rot, hrot_nd⟩)
  simp [hrot_len] at hle

/-- Posa splice: if `l[0] ~ l[i+1]` and `l[k] ~ l[i]`, then `l` can be rearranged into
    a cycle of the same vertex set. -/
private lemma posa_cycle {l : List V} (hne : l ≠ []) (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (i : ℕ) (hi : i + 1 < l.length)
    (h1 : G.Adj (l[0]'(by omega)) (l[i + 1]'hi))
    (h2 : G.Adj (l[l.length - 1]'(by omega)) (l[i]'(by omega))) :
    ∃ c : List V, ∃ hce : c ≠ [], c.length = l.length ∧ c.IsChain G.Adj ∧ c.Nodup ∧
      G.Adj (c.getLast hce) (c.head hce) := by
  let a := l.take (i + 1)
  let b := (l.drop (i + 1)).reverse
  have ha_len : a.length = i + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hb_len : b.length = l.length - (i + 1) := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_head : a.head ha_ne = l[0]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [a]
  have ha_last : a.getLast ha_ne = l[i]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [a, ha_len]
  have hb_head : b.head hb_ne = l[l.length - 1]'(by omega) := by
    rw [List.head_eq_getElem_zero]
    simp [b, List.getElem_reverse]
    congr 1; omega
  have hb_last : b.getLast hb_ne = l[i + 1]'hi := by
    rw [List.getLast_eq_getElem]
    simp [b, List.getElem_reverse, hb_len]
  let c := a ++ b
  have hc_perm : c.Perm l :=
    (List.Perm.append_left a (List.reverse_perm _)).trans (by rw [List.take_append_drop])
  have hce : c ≠ [] := fun e => by
    have : c.length = 0 := by simp [e]
    rw [hc_perm.length_eq] at this; omega
  refine ⟨c, hce, hc_perm.length_eq, ?_, hc_perm.nodup_iff.mpr hnd, ?_⟩
  · exact isChain_append ha_ne hb_ne (isChain_take hc (i + 1))
      (isChain_reverse (isChain_drop hc (i + 1))) (by rw [ha_last, hb_head]; exact h2.symm)
  · have hgl : c.getLast hce = b.getLast hb_ne := List.getLast_append_of_ne_nil (l := a) (l' := b) hce hb_ne
    have hhd : c.head hce = a.head ha_ne := List.head_append_of_ne_nil ha_ne
    rw [hgl, hhd, hb_last, ha_head]
    exact h1.symm

/-- Splice an outside vertex `w` into a path `l` when `w ~ l[j]` and `l[0] ~ l[j+1]`. -/
private lemma splice_outside_left {l : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    {w : V} (hw_not : w ∉ l) (j : ℕ) (hj : j + 1 < l.length)
    (hwj : G.Adj w (l[j]'(by omega)))
    (h0j : G.Adj (l[0]'(by omega)) (l[j + 1]'hj)) :
    ∃ l' : List V, l'.length = l.length + 1 ∧ l'.IsChain G.Adj ∧ l'.Nodup := by
  let a := (l.take (j + 1)).reverse
  let b := l.drop (j + 1)
  have ha_len : a.length = j + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hb_len : b.length = l.length - (j + 1) := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_head : a.head ha_ne = l[j]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [a, List.getElem_reverse]
    congr 1; omega
  have ha_last : a.getLast ha_ne = l[0]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [a, List.getElem_reverse, ha_len]
  have hb_head : b.head hb_ne = l[j + 1]'hj := by
    rw [List.head_eq_getElem_zero]; simp [b]
  let m := a ++ b
  have hm_perm : m.Perm l :=
    (List.Perm.append_right b (List.reverse_perm _)).trans (by rw [List.take_append_drop])
  have hm_ne : m ≠ [] := fun e => by
    have : m.length = 0 := by simp [e]
    rw [hm_perm.length_eq] at this; omega
  have hm_chain : m.IsChain G.Adj :=
    isChain_append ha_ne hb_ne (isChain_reverse (isChain_take hc (j + 1)))
      (isChain_drop hc (j + 1)) (by rw [ha_last, hb_head]; exact h0j)
  have hm_head : m.head hm_ne = l[j]'(by omega) := by
    exact (List.head_append_of_ne_nil (l := a) (l' := b) ha_ne).trans ha_head
  refine ⟨w :: m, by simp [hm_perm.length_eq], ?_,
    List.nodup_cons.mpr ⟨fun h => hw_not (hm_perm.subset h), hm_perm.nodup_iff.mpr hnd⟩⟩
  rw [List.isChain_cons]
  exact ⟨fun y hy => by
    rw [List.head?_eq_some_head hm_ne, Option.mem_some_iff] at hy
    rw [← hy, hm_head]; exact hwj, hm_chain⟩

/-- Connected 2-regular graphs on >= 3 vertices have a Hamiltonian path. -/
private lemma ham_of_deg_two [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2)
    (hn3 : 3 ≤ Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  obtain ⟨l, hne, hc, hnd, hmax⟩ := exists_longest_path (G := G) hconn.nonempty
  have hlen_ge2 : 2 ≤ l.length := by
    have hd : (G.neighborFinset (l.head hne)).card = 2 := hreg _
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset (l.head hne)).card)
    have hmem := adj_head_mem_of_longest hne hc hnd hmax ((G.mem_neighborFinset _ _).mp hw).symm
    have hne_w : w ≠ l.head hne := ((G.mem_neighborFinset _ _).mp hw).ne'
    by_contra hlt2
    have h1 : l.length = 1 := by
      have : 0 < l.length := List.length_pos_of_ne_nil hne
      omega
    cases l with
    | nil => exact hne rfl
    | cons x rest =>
      have : rest = [] := by simpa using h1
      subst this
      simp at hmem hne_w
      exact hne_w hmem
  have hhead_nbrs : ∀ w, G.Adj (l.head hne) w → w ∈ l :=
    fun w hw => adj_head_mem_of_longest hne hc hnd hmax hw.symm
  have hd0 : (G.neighborFinset (l.head hne)).card = 2 := hreg _
  have h1_mem : l[1]'(by omega) ∈ G.neighborFinset (l.head hne) := by
    rw [G.mem_neighborFinset]
    have h0 : l.head hne = l[0]'(by omega) := List.head_eq_getElem_zero hne
    rw [h0]
    exact List.isChain_iff_getElem.mp hc 0 (by omega)
  have herase_pos : 0 < ((G.neighborFinset (l.head hne)).erase (l[1]'(by omega))).card := by
    rw [Finset.card_erase_of_mem h1_mem, hd0]; omega
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp herase_pos
  have hz_ne1 : z ≠ l[1]'(by omega) := (Finset.mem_erase.mp hz_mem).1
  have hz_adj : G.Adj (l.head hne) z := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz_mem).2
  have hz_in : z ∈ l := hhead_nbrs z hz_adj
  obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hz_in
  have hm_ne0 : m ≠ 0 := by
    intro h0; subst h0
    exact hz_adj.ne (List.head_eq_getElem_zero hne)
  have hm_ne1 : m ≠ 1 := by
    intro h1; subst h1; exact hz_ne1 rfl
  have hm_last : m = l.length - 1 := by
    by_contra hne_last
    have hm_gt1 : 1 < m := by omega
    have hm_lt_last : m + 1 < l.length := by omega
    have hadj_prev : G.Adj l[m] l[m - 1] := by
      have := List.isChain_iff_getElem.mp hc (m - 1) (by omega)
      have heq : m - 1 + 1 = m := by omega
      exact (by simpa [heq] using this : G.Adj l[m - 1] l[m]).symm
    have hadj_next : G.Adj l[m] l[m + 1] := List.isChain_iff_getElem.mp hc m hm_lt_last
    have hadj_head : G.Adj l[m] (l[0]'(by omega)) := by
      have h0 : l.head hne = l[0]'(by omega) := List.head_eq_getElem_zero hne
      rw [← h0]; exact hz_adj.symm
    have hsub : ({l[0]'(by omega), l[m - 1], l[m + 1]} : Finset V) ⊆ G.neighborFinset l[m] := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact hadj_head
      · exact hadj_prev
      · exact hadj_next
    have hcard3 : ({l[0]'(by omega), l[m - 1], l[m + 1]} : Finset V).card = 3 := by
      have hnodup := List.nodup_iff_injective_getElem.mp hnd
      have h01 : l[0]'(by omega) ≠ l[m - 1] := fun e => by
        have := congrArg Fin.val (hnodup (a₁ := ⟨0, by omega⟩) (a₂ := ⟨m - 1, by omega⟩) e)
        simp at this; omega
      have h02 : l[0]'(by omega) ≠ l[m + 1] := fun e => by
        have := congrArg Fin.val (hnodup (a₁ := ⟨0, by omega⟩) (a₂ := ⟨m + 1, by omega⟩) e)
        simp at this
      have h12 : l[m - 1] ≠ l[m + 1] := fun e => by
        have := congrArg Fin.val (hnodup (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨m + 1, by omega⟩) e)
        simp at this
      simp [Finset.card_insert_of_notMem, h01, h02, h12]
    have hle := Finset.card_le_card hsub
    rw [hcard3, show (G.neighborFinset l[m]).card = G.degree l[m] from rfl, hreg l[m]] at hle
    omega
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    rw [List.getLast_eq_getElem]
    have : l[l.length - 1] = l[m] := by congr 1; exact hm_last.symm
    rw [this]; exact hz_adj.symm
  have hfull := cycle_length_eq_card hconn hne hc hnd hclose hmax
  exact hamiltonian_of_list l hne hc hnd hfull

/-- Twin-class divisibility: in a vertex-transitive d-regular graph, if three pairwise
    distinct vertices share the exact same neighborhood, then `3 <= t` with `t | n` and `t | d`,
    contradicting `n = 2*d + 2`. -/
private lemma no_three_twins [DecidableRel G.Adj] (hvt : IsVertexTransitive G) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcard : Fintype.card V = 2 * d + 2)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNb : G.neighborFinset b = G.neighborFinset a)
    (hNc : G.neighborFinset c = G.neighborFinset a) : False := by
  let tc (x : V) : Finset V := Finset.univ.filter fun y => G.neighborFinset y = G.neighborFinset x
  have htc_eq : ∀ x y, G.neighborFinset y = G.neighborFinset x → tc y = tc x := by
    intro x y hxy; ext z; simp [tc, hxy]
  have htc_card : ∀ x y, (tc x).card = (tc y).card := by
    intro x y
    obtain ⟨f, hf⟩ := hvt x y
    refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
    · intro z hz
      simp only [tc, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      ext w
      simp only [SimpleGraph.mem_neighborFinset]
      have h1 : G.Adj (f z) w ↔ G.Adj z (f.symm w) := by
        simpa [f.apply_symm_apply] using (f.map_rel_iff (a := z) (b := f.symm w))
      have h2 : G.Adj (f x) w ↔ G.Adj x (f.symm w) := by
        simpa [f.apply_symm_apply] using (f.map_rel_iff (a := x) (b := f.symm w))
      rw [← hf, h1, h2]
      have := Finset.ext_iff.mp hz (f.symm w)
      simpa only [SimpleGraph.mem_neighborFinset] using this
    · intro z₁ _ z₂ _ h; exact f.injective h
    · intro w hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      simp only [tc, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      ext u
      simp only [SimpleGraph.mem_neighborFinset]
      have h1 : G.Adj (f.symm w) u ↔ G.Adj w (f u) := by
        simpa [f.apply_symm_apply] using (f.symm.map_rel_iff (a := w) (b := f u))
      have h2 : G.Adj x u ↔ G.Adj (f x) (f u) := (f.map_rel_iff).symm
      rw [h1, h2, hf]
      have := Finset.ext_iff.mp hw (f u)
      simpa only [SimpleGraph.mem_neighborFinset] using this
  let t := (tc a).card
  have ht_ge3 : 3 ≤ t := by
    have hsub : ({a, b, c} : Finset V) ⊆ tc a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [tc, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact hNb
      · exact hNc
    have h3 : ({a, b, c} : Finset V).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    exact h3 ▸ Finset.card_le_card hsub
  have hdvd_of_closed : ∀ S : Finset V,
      (∀ x ∈ S, ∀ y, G.neighborFinset y = G.neighborFinset x → y ∈ S) → t ∣ S.card := by
    intro S hclosed
    let P : Finset (Finset V) := S.image tc
    have hunion : S = P.biUnion id := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_biUnion.mpr ⟨tc x, Finset.mem_image_of_mem tc hx,
          by simp [tc]⟩
      · intro hx
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hC
        simp only [id, tc, Finset.mem_filter, Finset.mem_univ, true_and] at hxC
        exact hclosed z hzS x hxC
    have hdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hC₂
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
      simp only [id, tc, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      rw [← htc_eq x₁ z hz₁, htc_eq x₂ z hz₂]
    have hScard : S.card = P.card * t := by
      rw [hunion, Finset.card_biUnion hdisj]
      have : ∀ C ∈ P, C.card = t := by
        intro C hC
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
        exact htc_card x a
      simp only [id_eq]
      rw [Finset.sum_congr rfl (fun C hC => this C hC), Finset.sum_const, smul_eq_mul]
    exact ⟨P.card, by rw [hScard, mul_comm]⟩
  have htdvd_n : t ∣ Fintype.card V := by
    simpa [Finset.card_univ] using hdvd_of_closed Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have htdvd_d : t ∣ d := by
    have h := hdvd_of_closed (G.neighborFinset a) (by
      intro x hx y hxy
      rw [G.mem_neighborFinset] at hx ⊢
      have := Finset.ext_iff.mp hxy a
      simp only [SimpleGraph.mem_neighborFinset] at this
      exact (this.mpr hx.symm).symm)
    have ha_deg : (G.neighborFinset a).card = d := hreg a
    rwa [ha_deg] at h
  have htdvd_2 : t ∣ 2 := by
    have h1 : t ∣ 2 * d + 2 := hcard ▸ htdvd_n
    have h2 : t ∣ 2 * d := dvd_mul_of_dvd_right htdvd_d 2
    exact (Nat.dvd_add_right h2).mp h1
  have : t ≤ 2 := Nat.le_of_dvd (by decide) htdvd_2
  omega

/-- Main new theorem: every finite connected d-regular vertex-transitive graph on n >= 3
    vertices with `2 * d + 2 >= n` has a Hamiltonian path. -/
private lemma ham_of_two_mul_deg_ge_sub_two [DecidableRel G.Adj] (hconn : G.Connected) (hvt : IsVertexTransitive G)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hn3 : 3 ≤ Fintype.card V)
    (hd : Fintype.card V ≤ 2 * d + 2) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  obtain ⟨l, hne, hc, hnd, hmax⟩ := exists_longest_path (G := G) hconn.nonempty
  set n := Fintype.card V
  by_cases hfull : l.length = n
  · exact hamiltonian_of_list l hne hc hnd hfull
  have hlt : l.length < n := lt_of_le_of_ne hnd.length_le_card hfull
  have hlen_ge2 : 2 ≤ l.length := by
    have hd_pos : 0 < d := by omega
    have h0 : 0 < (G.neighborFinset (l.head hne)).card := by change 0 < G.degree (l.head hne); rw [hreg]; exact hd_pos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
    have hwa := ((G.mem_neighborFinset _ _).mp hw).symm
    have hw_in := adj_head_mem_of_longest hne hc hnd hmax hwa
    by_contra hlt2
    have h1 : l.length = 1 := by
      have := List.length_pos_of_ne_nil hne; omega
    cases l with
    | nil => exact hne rfl
    | cons x rest =>
      have : rest = [] := by simpa using h1
      subst this
      simp at hw_in
      exact hwa.ne hw_in
  have hhead : l.head hne = l[0]'(by omega) := List.head_eq_getElem_zero hne
  have hlast : l.getLast hne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem hne
  -- A direct edge between endpoints gives a cycle of length l.length < n, contradiction.
  have hno_close : ¬ G.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)) := by
    intro hcl
    have := cycle_length_eq_card hconn hne hc hnd (by rwa [hlast, hhead]) hmax
    omega
  -- Define index sets A = {i < k : l[0] ~ l[i+1]} and B = {i < k : l[k] ~ l[i]} where k = l.length - 1.
  set k := l.length - 1 with hk_def
  let A : Finset ℕ := (Finset.range k).filter fun i =>
    if hi : i + 1 < l.length then G.Adj (l[0]'(by omega)) (l[i + 1]'hi) else False
  let B : Finset ℕ := (Finset.range k).filter fun i =>
    if hi : i < l.length then G.Adj (l[k]'(by omega)) (l[i]'hi) else False
  -- A and B are disjoint: an intersection triggers a Posa splice cycle, contradicting l.length < n.
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun i hiA hiB => ?_
    have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
    have h1 : G.Adj (l[0]'(by omega)) (l[i + 1]'(by omega)) := by
      simpa [show i + 1 < l.length by omega] using (Finset.mem_filter.mp hiA).2
    have h2 : G.Adj (l[k]'(by omega)) (l[i]'(by omega)) := by
      simpa [show i < l.length by omega] using (Finset.mem_filter.mp hiB).2
    obtain ⟨c, hce, hclen, hcc, hcnd, hclose⟩ := posa_cycle hne hc hnd i (by omega) h1 h2
    have hce_max : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ c.length :=
      fun l' hc' hnd' => hclen.symm ▸ hmax l' hc' hnd'
    have := cycle_length_eq_card hconn hce hcc hcnd hclose hce_max
    omega
  -- |A| = d via bijection i ↦ l[i+1] onto neighborFinset l[0].
  have hA_card : A.card = d := by
    have hd_l0 : (G.neighborFinset (l[0]'(by omega))).card = d := hreg _
    rw [← hd_l0]
    refine Finset.card_bij (fun i hi => l[i + 1]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [G.mem_neighborFinset]
      simpa [show i + 1 < l.length by omega] using (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ + 1 < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ + 1 < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨i₁ + 1, h1⟩) (a₂ := ⟨i₂ + 1, h2⟩) heq)
      simp at this; omega
    · intro w hw
      have hwa : G.Adj w (l.head hne) := by
        rw [hhead]; exact ((G.mem_neighborFinset _ _).mp hw).symm
      have hw_in := adj_head_mem_of_longest hne hc hnd hmax hwa
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hw_in
      have hj_ne0 : j ≠ 0 := by
        intro h0; subst h0; exact hwa.ne (by simp [hhead])
      refine ⟨j - 1, ?_, by congr 1; omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [show j - 1 + 1 < l.length by omega, dite_true]
      have : j - 1 + 1 = j := by omega
      simpa [this, hhead] using hwa.symm
  -- |B| = d via bijection i ↦ l[i] onto neighborFinset l[k].
  have hB_card : B.card = d := by
    have hd_lk : (G.neighborFinset (l[k]'(by omega))).card = d := hreg _
    rw [← hd_lk]
    refine Finset.card_bij (fun i hi => l[i]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [G.mem_neighborFinset]
      simpa [show i < l.length by omega] using (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq)
      simpa using this
    · intro w hw
      have hwa : G.Adj w (l.reverse.head (List.reverse_ne_nil_iff.mpr hne)) := by
        rw [List.head_reverse, hlast]
        exact ((G.mem_neighborFinset _ _).mp hw).symm
      have hw_in : w ∈ l.reverse := adj_head_mem_of_longest
        (List.reverse_ne_nil_iff.mpr hne) (isChain_reverse hc) (List.nodup_reverse.mpr hnd)
        (fun l' hc' hnd' => by rw [List.length_reverse]; exact hmax l' hc' hnd') hwa
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hw_in)
      have hj_nek : j ≠ k := by
        intro hk0; subst hk0
        exact ((G.mem_neighborFinset _ _).mp hw).ne rfl
      refine ⟨j, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [show j < l.length by omega, dite_true]
      exact (G.mem_neighborFinset _ _).mp hw
  -- Pigeonhole: 2*d = |A| + |B| = |A ∪ B| <= k <= n - 2.
  have hsub_union : A ∪ B ⊆ Finset.range k :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2d_le_k : 2 * d ≤ k := by
    calc 2 * d = A.card + B.card := by rw [hA_card, hB_card]; ring
      _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub_union
      _ = k := Finset.card_range k
  -- Since n <= 2*d + 2 and l.length = k + 1 < n, we are forced into n = 2*d + 2, k = 2*d,
  -- and A ∪ B = range k.
  have hn_eq : n = 2 * d + 2 := by omega
  have hk_eq : k = 2 * d := by omega
  have hunion_eq : A ∪ B = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le hsub_union
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Finset.card_range, hk_eq]
    omega
  -- Pick the unique vertex w outside l.
  obtain ⟨w, _, hw_not, _, _, _⟩ := exists_cross_edge hconn hne hlt hnd
  have hNw_sub_l : ∀ z ∈ G.neighborFinset w, z ∈ l := by
    intro z hz
    have hzw : G.Adj w z := (G.mem_neighborFinset _ _).mp hz
    by_contra hz_not
    have hlen_l : l.length = n - 1 := by omega
    have hpair : ({w, z} : Finset V) ⊆ Finset.univ \ l.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and]
      rcases hx with rfl | rfl <;> assumption
    have hcard_sdiff : (Finset.univ \ l.toFinset).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hnd, hlen_l]
      omega
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hzw.ne, hcard_sdiff] at this
    omega
  -- w is not adjacent to l[0] or l[k] (else extend l).
  have hNw_not0 : l[0]'(by omega) ∉ G.neighborFinset w := fun h =>
    hw_not (adj_head_mem_of_longest hne hc hnd hmax (by rw [hhead]; exact (G.mem_neighborFinset _ _).mp h))
  have hNw_notk : l[k]'(by omega) ∉ G.neighborFinset w := fun h =>
    hw_not (List.mem_reverse.mp (adj_head_mem_of_longest
      (List.reverse_ne_nil_iff.mpr hne) (isChain_reverse hc) (List.nodup_reverse.mpr hnd)
      (fun l' hc' hnd' => by rw [List.length_reverse]; exact hmax l' hc' hnd')
      (by rw [List.head_reverse, hlast]; exact (G.mem_neighborFinset _ _).mp h)))
  -- For every neighbor l[j] of w (1 <= j <= k-1):
  --   * j ∉ A (else splice_outside_left gives a longer path), so j ∈ B, hence l[k] ~ l[j].
  --   * j-1 ∉ B (else splice_outside_left on l.reverse gives a longer path), so j-1 ∈ A, hence l[0] ~ l[j].
  have hNw_sub_0 : G.neighborFinset w ⊆ G.neighborFinset (l[0]'(by omega)) := by
    intro z hz
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (hNw_sub_l z hz)
    have hj_ne0 : j ≠ 0 := by intro h0; subst h0; exact hNw_not0 hz
    have hj_nek : j ≠ k := by intro hk0; subst hk0; exact hNw_notk hz
    have hjm1_notB : j - 1 ∉ B := by
      intro hB
      have hkj : G.Adj (l[k]'(by omega)) (l[j - 1]'(by omega)) := by
        simpa [show j - 1 < l.length by omega] using (Finset.mem_filter.mp hB).2
      have hrev_len : l.reverse.length = l.length := List.length_reverse
      let j' := k - j
      have hj'_lt : j' + 1 < l.reverse.length := by rw [hrev_len]; omega
      have hrev_j : l.reverse[j']'(by omega) = l[j]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      have hrev_j1 : l.reverse[j' + 1]'hj'_lt = l[j - 1]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      have hrev_0 : l.reverse[0]'(by omega) = l[k]'(by omega) := by
        rw [List.getElem_reverse]; simp [hk_def]
      obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_outside_left
        (isChain_reverse hc) (List.nodup_reverse.mpr hnd)
        (fun h => hw_not (List.mem_reverse.mp h)) j' hj'_lt
        (by rw [hrev_j]; exact (G.mem_neighborFinset _ _).mp hz)
        (by rw [hrev_0, hrev_j1]; exact hkj)
      have := hmax l' hl'c hl'nd
      rw [hrev_len] at hl'len
      omega
    have hjm1_A : j - 1 ∈ A := by
      have hm : j - 1 ∈ A ∪ B := hunion_eq ▸ Finset.mem_range.mpr (by omega)
      exact (Finset.mem_union.mp hm).resolve_right hjm1_notB
    rw [G.mem_neighborFinset]
    have h0j : G.Adj (l[0]'(by omega)) (l[j - 1 + 1]'(by omega)) := by
      simpa [show j - 1 + 1 < l.length by omega] using (Finset.mem_filter.mp hjm1_A).2
    have heq : j - 1 + 1 = j := by omega
    simpa [heq] using h0j
  have hNw_sub_k : G.neighborFinset w ⊆ G.neighborFinset (l[k]'(by omega)) := by
    intro z hz
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (hNw_sub_l z hz)
    have hj_ne0 : j ≠ 0 := by intro h0; subst h0; exact hNw_not0 hz
    have hj_nek : j ≠ k := by intro hk0; subst hk0; exact hNw_notk hz
    have hj_notA : j ∉ A := by
      intro hA
      have h0j1 : G.Adj (l[0]'(by omega)) (l[j + 1]'(by omega)) := by
        simpa [show j + 1 < l.length by omega] using (Finset.mem_filter.mp hA).2
      obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_outside_left hc hnd hw_not j (by omega)
        ((G.mem_neighborFinset _ _).mp hz) h0j1
      have := hmax l' hl'c hl'nd
      omega
    have hj_B : j ∈ B := by
      have hm : j ∈ A ∪ B := hunion_eq ▸ Finset.mem_range.mpr (by omega)
      exact (Finset.mem_union.mp hm).resolve_left hj_notA
    rw [G.mem_neighborFinset]
    simpa [show j < l.length by omega] using (Finset.mem_filter.mp hj_B).2
  have hN0 : G.neighborFinset (l[0]'(by omega)) = G.neighborFinset w :=
    (Finset.eq_of_subset_of_card_le hNw_sub_0 (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])).symm
  have hNk : G.neighborFinset (l[k]'(by omega)) = G.neighborFinset w :=
    (Finset.eq_of_subset_of_card_le hNw_sub_k (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])).symm
  have hw0 : w ≠ l[0]'(by omega) := fun e => hw_not (e ▸ List.getElem_mem (by omega))
  have hwk : w ≠ l[k]'(by omega) := fun e => hw_not (e ▸ List.getElem_mem (by omega))
  have h0k : l[0]'(by omega) ≠ l[k]'(by omega) := fun e => by
    have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k, by omega⟩) e)
    simp at this; omega
  exact False.elim (no_three_twins hvt hreg hn_eq hw0 hwk h0k hN0 hNk)

/-- A connected graph on >= 3 vertices has degree >= 2 at every vertex. -/
private lemma deg_ge_two_of_connected [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hn3 : 3 ≤ Fintype.card V) : 2 ≤ d := by
  obtain ⟨u⟩ := hconn.nonempty
  by_contra hlt2
  interval_cases d
  · have hne : ∃ v : V, v ≠ u := by
      by_contra! hall
      have : Fintype.card V ≤ 1 := by
        calc Fintype.card V = (Finset.univ : Finset V).card := rfl
          _ ≤ ({u} : Finset V).card := Finset.card_le_card (fun x _ => by simp [hall x])
          _ = 1 := Finset.card_singleton u
      omega
    obtain ⟨v, hvu⟩ := hne
    obtain ⟨p⟩ := hconn.preconnected u v
    cases p with
    | nil => exact hvu rfl
    | cons hadj _ =>
      have : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
      have : G.degree u = 0 := hreg u; change (G.neighborFinset u).card = 0 at this; omega
  · have hu1 : (G.neighborFinset u).card = 1 := hreg u
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hu1
    have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp (hv ▸ Finset.mem_singleton_self v)
    have hv1 : (G.neighborFinset v).card = 1 := hreg v
    have hvu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr huv.symm
    have hv_eq : G.neighborFinset v = {u} := by
      apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvu_mem) (by simp [hv1])).symm
    have hreach : ∀ {x y : V} (_ : G.Walk x y), (x = u ∨ x = v) → (y = u ∨ y = v) := by
      intro x y p hx
      induction p with
      | nil => exact hx
      | @cons a b c hab _ ih =>
        apply ih
        rcases hx with rfl | rfl
        · right
          have : b ∈ ({v} : Finset V) := hv ▸ (G.mem_neighborFinset _ _).mpr hab
          exact Finset.mem_singleton.mp this
        · left
          have : b ∈ ({u} : Finset V) := hv_eq ▸ (G.mem_neighborFinset _ _).mpr hab
          exact Finset.mem_singleton.mp this
    have hle2 : Fintype.card V ≤ 2 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ ({u, v} : Finset V).card := Finset.card_le_card fun w _ => by
          obtain ⟨p⟩ := hconn.preconnected u w
          rcases hreach p (Or.inl rfl) with rfl | rfl <;> simp
        _ ≤ 2 := Finset.card_le_two
    omega

end Helpers

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H2 := by
  intro hEven hOdd V _ _ G hn3 hnp hconn hvt
  classical
  obtain ⟨u₀⟩ := hconn.nonempty
  set d := (G.neighborSet u₀).ncard
  have hreg : G.IsRegularOfDegree d := isRegular_of_vt hvt u₀
  have hdeg_eq : ∀ v : V, (G.neighborSet v).ncard = d := fun v => by
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    exact hreg v
  have hd_ge2 : 2 ≤ d := deg_ge_two_of_connected hconn hreg hn3
  by_cases hd2 : d = 2
  · exact ham_of_deg_two hconn (hd2 ▸ hreg) hn3
  have hd_ge3 : 3 ≤ d := by omega
  by_cases hdense : Fintype.card V ≤ 2 * d + 2
  · exact ham_of_two_mul_deg_ge_sub_two hconn hvt hreg hn3 hdense
  have hsparse : 2 * d + 2 < Fintype.card V := by omega
  rcases Nat.even_or_odd (Fintype.card V) with he | ho
  · have hn10 : 10 ≤ Fintype.card V := by obtain ⟨m, hm⟩ := he; omega
    exact hEven V G hn10 hnp he hconn hvt (fun v => by rw [hdeg_eq v]; exact ⟨hd_ge3, hsparse⟩)
  · have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hnd : Fintype.card V * d = 2 * G.edgeFinset.card := by
      simpa [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul] using hsum
    have hd_even : Even d := by
      have : Even (Fintype.card V * d) := ⟨G.edgeFinset.card, by omega⟩
      exact (Nat.even_mul.mp this).resolve_left (Nat.not_even_iff_odd.mpr ho)
    have hd_ge4 : 4 ≤ d := by
      obtain ⟨m, hm⟩ := hd_even; omega
    have hn15 : 15 ≤ Fintype.card V := by
      by_contra hlt15
      obtain ⟨k, hk⟩ := ho
      have hcases : Fintype.card V = 11 ∨ Fintype.card V = 13 := by omega
      rcases hcases with h11 | h13
      · exact hnp (h11 ▸ by decide)
      · exact hnp (h13 ▸ by decide)
    exact hOdd V G hn15 hnp ho hconn hvt (fun v => by rw [hdeg_eq v]; exact ⟨hd_ge4, hd_even, hsparse⟩)

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R5
