import OMAStatements.S_smith_longest_cycles_conjecture

/-!
The support sizes settle the case where their sum is at least the graph order
plus the connectivity. The proof also rules out exactly one common vertex.
Deleting it supplies a shortest connector with no other contacts with either
cycle. Together with the longer arcs to its endpoints, the connector makes a
strictly longer cycle. This is part of the classical small-connectivity picture
for Smith's conjecture; see A. Shabbir, C. T. Zamfirescu and T. I. Zamfirescu,
*Intersecting longest paths and longest cycles: A survey*, section 3.
-/

namespace OMA.R_smith_longest_cycles_conjecture_R2

open SimpleGraph OMA.S_smith_longest_cycles_conjecture

private theorem start_not_mem_tail {V : Type} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

private theorem path_append {V : Type} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t, t ∈ p.support → t ∈ q.support → t = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro t ht hs
  have he := h t ht (List.mem_of_mem_tail hs)
  exact start_not_mem_tail hq (he ▸ hs)

private theorem cycle_vertex_ne {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u x : V} (c : G.Walk u u) (hc : c.IsCycle) (hx : x ∈ c.support) :
    ∃ a ∈ c.support, a ≠ x := by
  let r := c.rotate x hx
  have hr : r.IsCycle := hc.rotate hx
  exact ⟨r.snd, (Walk.mem_support_rotate_iff c x hx).mp (r.getVert_mem_support 1),
    (r.adj_snd hr.not_nil).ne.symm⟩

private theorem longer_arc {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u x a : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hx : x ∈ c.support) (ha : a ∈ c.support) (hax : a ≠ x) :
    ∃ p : G.Walk x a, p.IsPath ∧ p.support ⊆ c.support ∧ c.length ≤ 2 * p.length := by
  let r := c.rotate x hx
  have hr : r.IsCycle := hc.rotate hx
  have har : a ∈ r.support := (Walk.mem_support_rotate_iff c x hx).mpr ha
  let p := r.takeUntil a har
  let q := r.dropUntil a har
  have combined : p.append q = r := r.take_spec har
  have lens : p.length + q.length = c.length := by
    rw [← Walk.length_append, combined]
    exact Walk.length_rotate c x hx
  by_cases chooseFirst : q.length ≤ p.length
  · refine ⟨p, hr.isPath_takeUntil har, ?_, by omega⟩
    intro w hw
    exact (Walk.mem_support_rotate_iff c x hx).mp (r.support_takeUntil_subset_support har hw)
  · have cy : (p.append q).IsCycle := combined.symm ▸ hr
    have hq : q.IsPath := cy.isPath_of_append_right (p.not_nil_of_ne hax.symm)
    refine ⟨q.reverse, hq.reverse, ?_, ?_⟩
    · intro w hw
      rw [Walk.support_reverse] at hw
      exact (Walk.mem_support_rotate_iff c x hx).mp
        (r.support_dropUntil_subset_support har (List.mem_reverse.mp hw))
    · rw [Walk.length_reverse]
      omega

private theorem has_path_avoiding {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKConnected G k)
    (hk : 2 ≤ k) {a b x : Fin n} (ha : a ≠ x) (hb : b ≠ x) :
    ∃ r : G.Walk a b, r.IsPath ∧ x ∉ r.support := by
  classical
  let S : Finset (Fin n) := {x}
  let U := (S : Set (Fin n))ᶜ
  have connected : (G.induce U).Connected :=
    hG.2 S (by simpa [S] using (show 1 < k by omega))
  let a' : U := ⟨a, by simpa [U, S] using ha⟩
  let b' : U := ⟨b, by simpa [U, S] using hb⟩
  obtain ⟨q, hq⟩ := connected.exists_isPath a' b'
  let incl := Embedding.induce (G := G) U
  let r : G.Walk a b := q.map incl.toHom
  refine ⟨r, (Walk.isPath_map_iff_of_injective incl.injective).mpr hq, ?_⟩
  intro hx
  change x ∈ (q.map incl.toHom).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨w, _, he⟩ := List.mem_map.mp hx
  have hw : w.val ∈ U := w.property
  have hxU : x ∈ U := by
    change w.val = x at he
    exact he ▸ hw
  simpa [U, S] using hxU

private theorem cannot_meet_once {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKConnected G k)
    (hk : 2 ≤ k) {u v : Fin n} {c : G.Walk u u} {d : G.Walk v v}
    (hc : IsLongestCycle G c) (hd : IsLongestCycle G d) :
    (c.support.toFinset ∩ d.support.toFinset).card ≠ 1 := by
  classical
  intro hcard
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hBoth : x ∈ c.support ∧ x ∈ d.support := by
    have hin : x ∈ c.support.toFinset ∩ d.support.toFinset := by simp [hx]
    simpa only [Finset.mem_inter, List.mem_toFinset] using hin
  have only (w : Fin n) (hwc : w ∈ c.support) (hwd : w ∈ d.support) : w = x := by
    have hw : w ∈ c.support.toFinset ∩ d.support.toFinset := by
      simpa only [Finset.mem_inter, List.mem_toFinset] using And.intro hwc hwd
    rwa [hx, Finset.mem_singleton] at hw
  let Bridge (m : ℕ) := ∃ a ∈ c.support, a ≠ x ∧ ∃ b ∈ d.support, b ≠ x ∧
    ∃ r : G.Walk a b, r.IsPath ∧ x ∉ r.support ∧ r.length = m
  have existsBridge : ∃ m, Bridge m := by
    obtain ⟨a, ha, hax⟩ := cycle_vertex_ne c hc.1 hBoth.1
    obtain ⟨b, hb, hbx⟩ := cycle_vertex_ne d hd.1 hBoth.2
    obtain ⟨r, hr, hav⟩ := has_path_avoiding hG hk hax hbx
    exact ⟨r.length, a, ha, hax, b, hb, hbx, r, hr, hav, rfl⟩
  obtain ⟨a, ha, hax, b, hb, hbx, r, hr, hav, hlen⟩ := Nat.find_spec existsBridge
  have first (w : Fin n) (hw : w ∈ r.support) (hwc : w ∈ c.support) : w = a := by
    by_contra hne
    have hnx : w ≠ x := fun h => hav (h ▸ hw)
    have short : Bridge (r.dropUntil w hw).length :=
      ⟨w, hwc, hnx, b, hb, hbx, _, hr.dropUntil hw,
        fun hm => hav (r.support_dropUntil_subset_support hw hm), rfl⟩
    have minLen := Nat.find_min' existsBridge short
    rw [← hlen] at minLen
    exact (not_lt_of_ge minLen) (Walk.length_dropUntil_lt_length hw hne)
  have last (w : Fin n) (hw : w ∈ r.support) (hwd : w ∈ d.support) : w = b := by
    by_contra hne
    have hnx : w ≠ x := fun h => hav (h ▸ hw)
    have short : Bridge (r.takeUntil w hw).length :=
      ⟨a, ha, hax, w, hwd, hnx, _, hr.takeUntil hw,
        fun hm => hav (r.support_takeUntil_subset_support hw hm), rfl⟩
    have minLen := Nat.find_min' existsBridge short
    rw [← hlen] at minLen
    exact (not_lt_of_ge minLen) (Walk.length_takeUntil_lt_length hw hne)
  obtain ⟨p, hp, hpc, hplen⟩ := longer_arc c hc.1 hBoth.1 ha hax
  obtain ⟨q, hq, hqd, hqlen⟩ := longer_arc d hd.1 hBoth.2 hb hbx
  have joined : (p.append r).IsPath := path_append hp hr (fun w hwp hwr => first w hwr (hpc hwp))
  have noOverlap : (p.append r).support.tail.Disjoint q.reverse.support.tail := by
    apply List.disjoint_left.mpr
    intro w hwJoined hwRev
    have hwq : w ∈ q.support := by
      have hh := List.mem_of_mem_tail hwRev
      rw [Walk.support_reverse] at hh
      exact List.mem_reverse.mp hh
    rcases (Walk.mem_support_append_iff p r).mp (List.mem_of_mem_tail hwJoined) with hwp | hwr
    · have hEq := only w (hpc hwp) (hqd hwq)
      exact start_not_mem_tail joined (hEq ▸ hwJoined)
    · have hEq := last w hwr (hqd hwq)
      exact start_not_mem_tail hq.reverse (hEq ▸ hwRev)
  have hab : a ≠ b := fun he => hax (only a ha (he.symm ▸ hb))
  have hPosP : 0 < p.length := Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne hax.symm)
  have hPosR : 0 < r.length := Walk.not_nil_iff_lt_length.mp (r.not_nil_of_ne hab)
  have hLong : 1 < (p.append r).length := by rw [Walk.length_append]; omega
  have newCycle := joined.isCycle_append hq.reverse noOverlap (Or.inl hLong)
  have bound := hc.2 x _ newCycle
  have sameLen : c.length = d.length := le_antisymm (hd.2 u c hc.1) (hc.2 v d hd.1)
  simp only [Walk.length_append, Walk.length_reverse] at bound
  omega

private theorem dense_supports {n k : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (c : G.Walk u u) (d : G.Walk v v)
    (h : n + k ≤ c.support.toFinset.card + d.support.toFinset.card) :
    k ≤ (c.support.toFinset ∩ d.support.toFinset).card := by
  have hcount := Finset.card_union_add_card_inter c.support.toFinset d.support.toFinset
  have hu : (c.support.toFinset ∪ d.support.toFinset).card ≤ n := by
    simpa using Finset.card_le_univ (c.support.toFinset ∪ d.support.toFinset)
  omega

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsKConnected G 2 →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c → IsLongestCycle G d →
      0 < (c.support.toFinset ∩ d.support.toFinset).card

def H2 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c → IsLongestCycle G d →
      c.support.toFinset.card + d.support.toFinset.card < n + k →
      2 ≤ (c.support.toFinset ∩ d.support.toFinset).card →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

theorem main : H1 → H2 → type_of% @OMA.S_smith_longest_cycles_conjecture.main := by
  intro nonempty_overlap large_overlap n k hk G hG u v c d hc hd
  by_cases dense : n + k ≤ c.support.toFinset.card + d.support.toFinset.card
  · exact dense_supports c d dense
  have connTwo : IsKConnected G 2 :=
    ⟨hk.trans_lt hG.1, fun S hs => hG.2 S (hs.trans_le hk)⟩
  have pos := nonempty_overlap n G connTwo u v c d hc hd
  have notOne := cannot_meet_once hG hk hc hd
  have two : 2 ≤ (c.support.toFinset ∩ d.support.toFinset).card := by omega
  by_cases hk' : k = 2
  · simpa only [hk'] using two
  · exact large_overlap n k (by omega) G hG u v c d hc hd (by omega) two

end OMA.R_smith_longest_cycles_conjecture_R2
