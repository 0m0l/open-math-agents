import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The new graph lives on `S × Bool`. A cycle that uses a joining edge is cut open there, and the path
that remains is split at its next joining edges. A third and a fourth one would need four deficient
vertices. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329 Finset

variable {V : Type}

/-- Cut a cycle open at one of its edges. -/
theorem cut_open {W : Type} [DecidableEq W] {J : SimpleGraph W} {a c u : W} (w : J.Walk u u)
    (hw : w.IsCycle) (he : s(a, c) ∈ w.edges) :
    ∃ q : J.Walk a c, q.IsPath ∧ s(a, c) ∉ q.edges ∧ q.length + 1 = w.length ∧
      ∀ e ∈ q.edges, e ∈ w.edges := by
  have ha : a ∈ w.support := w.fst_mem_support_of_mem_edges he
  have hw' := hw.rotate ha
  have he' : s(a, c) ∈ (w.rotate a ha).edges := (w.rotate_edges a ha).perm.mem_iff.mpr he
  have hl : (w.rotate a ha).length = w.length := SimpleGraph.Walk.length_rotate _ _ _
  have hsub : ∀ e ∈ (w.rotate a ha).edges, e ∈ w.edges := fun e h =>
    (w.rotate_edges a ha).perm.mem_iff.mp h
  generalize w.rotate a ha = d at hw' he' hl hsub
  cases d with
  | nil => simp at he'
  | @cons _ v _ hv p =>
    obtain ⟨hp, hvp⟩ := (SimpleGraph.Walk.cons_isCycle_iff p hv).mp hw'
    rw [SimpleGraph.Walk.length_cons] at hl
    by_cases hvc : v = c
    · subst hvc
      exact ⟨p.reverse, hp.reverse, by simpa using hvp, by simpa using hl, fun e h => hsub e (by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ (by simpa using h))⟩
    · have hep : s(a, c) ∈ p.edges := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
        rcases he' with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hvc
          · exact absurd h hv.ne
        · exact h
      have hr : p.reverse.IsPath := hp.reverse
      have hrl : p.reverse.length = p.length := p.length_reverse
      have hre : s(a, c) ∈ p.reverse.edges := by simpa using hep
      have hrs : ∀ e ∈ p.reverse.edges, e ∈ p.edges := fun e h => by simpa using h
      generalize p.reverse = r at hr hrl hre hrs
      cases r with
      | nil => simp at hre
      | @cons _ x _ hx r =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hr
        have har : s(a, c) ∉ r.edges := fun h => hr.2 (r.fst_mem_support_of_mem_edges h)
        obtain rfl : c = x := by
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hre
          rcases hre with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hx.ne
          · exact absurd h har
        refine ⟨.cons hv r.reverse, ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨hr.1.reverse, by simpa using hr.2⟩
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨fun h => ?_, by simpa using har⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvc h.symm
          · exact hv.ne h
        · rw [SimpleGraph.Walk.length_cons] at hrl ⊢
          rw [SimpleGraph.Walk.length_reverse]
          omega
        · intro e h
          apply hsub
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h ⊢
          refine h.imp_right fun h => hrs e ?_
          rw [SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_of_mem _ (by simpa using h)

/-- Two copies of `G[S]`, joined at the vertices of `D`. -/
def dbl (G : SimpleGraph V) (S D : Finset V) : SimpleGraph (S × Bool) where
  Adj x y := (x.2 = y.2 ∧ G.Adj x.1.1 y.1.1) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1 ∧ x.1.1 ∈ D)
  symm := ⟨by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h2 ▸ h3⟩⟩
  loopless := ⟨by
    rintro x (⟨_, h⟩ | ⟨h, _⟩)
    · exact h.ne rfl
    · exact h rfl⟩

/-- A path of the double stays in its copy, or runs in it up to a first joining edge. -/
theorem seg (G : SimpleGraph V) (S D : Finset V) {x y : S × Bool} (p : (dbl G S D).Walk x y)
    (hp : p.IsPath) :
    (x.2 = y.2 ∧ ∃ q : G.Walk x.1.1 y.1.1, q.IsPath ∧ q.length = p.length ∧
      ∀ z ∈ q.support, ∃ h : z ∈ S, ((⟨z, h⟩, x.2) : S × Bool) ∈ p.support) ∨
    ∃ (c : S) (j : Bool) (q : G.Walk x.1.1 c.1) (r : (dbl G S D).Walk (c, j) y), j ≠ x.2 ∧
      c.1 ∈ D ∧ s(((c, false) : S × Bool), (c, true)) ∈ p.edges ∧ q.IsPath ∧ r.IsPath ∧
      q.length + 1 + r.length = p.length ∧
      (∀ z ∈ q.support, ∃ h : z ∈ S, ((⟨z, h⟩, x.2) : S × Bool) ∈ p.support ∧
        ((⟨z, h⟩, x.2) : S × Bool) ∉ r.support) ∧ ∀ w ∈ r.support, w ∈ p.support := by
  induction p with
  | @nil x =>
    refine Or.inl ⟨rfl, .nil, .nil, rfl, ?_⟩
    intro z hz
    obtain rfl : z = x.1.1 := by simpa using hz
    exact ⟨x.1.2, by simp⟩
  | @cons x t y h p ih =>
    obtain ⟨hp', hx⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := t
    have h0 : (i = j ∧ G.Adj a.1 b.1) ∨ (i ≠ j ∧ a = b ∧ a.1 ∈ D) := h
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · subst h1
      rcases ih hp' with ⟨h4, q, hq, hl, hs⟩ | ⟨c, j, q, r, hj, hc, he, hq, hr, hl, hs, hrs⟩
      · refine Or.inl ⟨h4, .cons h2 q, ?_, ?_, ?_⟩
        · refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, fun h' => ?_⟩
          obtain ⟨_, h'⟩ := hs _ h'
          exact hx h'
        · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hl]
        · intro z hz
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨a.2, by simp⟩
          · obtain ⟨h5, h6⟩ := hs z hz
            exact ⟨h5, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h6⟩
      · refine Or.inr ⟨c, j, .cons h2 q, r, hj, hc, ?_, ?_, hr, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_of_mem _ he
        · refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, fun h' => ?_⟩
          obtain ⟨_, h', _⟩ := hs _ h'
          exact hx h'
        · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
          omega
        · intro z hz
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨a.2, by simp, fun h' => hx (hrs _ h')⟩
          · obtain ⟨h5, h6, h7⟩ := hs z hz
            exact ⟨h5, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h6, h7⟩
        · intro w hw
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (hrs w hw)
    · subst h2
      refine Or.inr ⟨a, j, .nil, p, h1.symm, h3, ?_, .nil, hp', ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        left
        cases i <;> cases j
        · exact absurd rfl h1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl h1
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        omega
      · intro z hz
        obtain rfl : z = a.1 := by simpa using hz
        exact ⟨a.2, by simp, hx⟩
      · intro w hw
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hw

/-- A path of length at least two closes to a cycle along an edge. -/
theorem close (G : SimpleGraph V) {x y : V} (q : G.Walk x y) (hq : q.IsPath) (h : G.Adj y x)
    (hl : 2 ≤ q.length) : (SimpleGraph.Walk.cons h q).IsCycle := by
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨by simpa using hq, ?_⟩
  rw [SimpleGraph.Walk.length_cons]
  omega

/-- A path of the double between the two copies of a vertex gives two paths of `G[S]`. -/
theorem two (G : SimpleGraph V) (S D : Finset V) (hD : #D ≤ 3) (a : S) (haD : a.1 ∈ D)
    (p : (dbl G S D).Walk (a, false) (a, true)) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    ∃ a c, a ≠ c ∧ ∃ (r q : G.Walk a c), r.IsPath ∧ q.IsPath ∧
      r.length + q.length + 1 = p.length ∧ ∀ z, z ∈ r.support ∨ z ∈ q.support → z ∈ S := by
  classical
  rcases seg G S D p hp with ⟨h, _⟩ | ⟨c, j, q1, r1, hj, hc, _, hq1, hr1, hl1, hs1, hrs1⟩
  · exact absurd h (by simp)
  obtain rfl : j = true := by simpa using hj
  have hac : a ≠ c := by
    rintro rfl
    have e1 := SimpleGraph.Walk.isPath_iff_nil.mp hq1
    have e2 := SimpleGraph.Walk.isPath_iff_nil.mp hr1
    have e3 := SimpleGraph.Walk.length_eq_zero_iff.mpr e1
    have e4 := SimpleGraph.Walk.length_eq_zero_iff.mpr e2
    omega
  rcases seg G S D r1 hr1 with ⟨_, q2, hq2, hl2, hs2⟩ |
    ⟨d, j, q2, r2, hj, hd, _, hq2, hr2, hl2, hs2, hrs2⟩
  · refine ⟨a.1, c.1, fun h => hac (Subtype.ext h), q1, q2.reverse, hq1, hq2.reverse, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_reverse]
      omega
    · rintro z (hz | hz)
      · exact (hs1 z hz).1
      · exact (hs2 z (by simpa using hz)).1
  exfalso
  obtain rfl : j = false := by simpa using hj
  rcases seg G S D r2 hr2 with ⟨h, _⟩ | ⟨e, j, q3, r3, hj, he, _, hq3, hr3, hl3, hs3, hrs3⟩
  · exact absurd h (by simp)
  obtain rfl : j = true := by simpa using hj
  have a1 : ((a, false) : S × Bool) ∉ r1.support := (hs1 a.1 q1.start_mem_support).2.2
  have c1 : ((c, false) : S × Bool) ∉ r1.support := (hs1 c.1 q1.end_mem_support).2.2
  have c2 : ((c, true) : S × Bool) ∉ r2.support := (hs2 c.1 q2.start_mem_support).2.2
  have d2 : ((d, true) : S × Bool) ∉ r2.support := (hs2 d.1 q2.end_mem_support).2.2
  have d3 : ((d, false) : S × Bool) ∈ r1.support := hrs2 _ r2.start_mem_support
  have e3 : ((e, true) : S × Bool) ∈ r2.support := hrs3 _ r3.start_mem_support
  have e4 : ((e, false) : S × Bool) ∈ r1.support := hrs2 _ (hs3 e.1 q3.end_mem_support).2.1
  have had : a ≠ d := by rintro rfl; exact a1 d3
  have hcd : c ≠ d := by rintro rfl; exact c1 d3
  have hae : a ≠ e := by rintro rfl; exact a1 e4
  have hce : c ≠ e := by rintro rfl; exact c2 e3
  have hde : d ≠ e := by rintro rfl; exact d2 e3
  have hsub : ({a.1, c.1, d.1, e.1} : Finset V) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : #({a.1, c.1, d.1, e.1} : Finset V) = 4 := by
    have n : ∀ {x y : S}, x ≠ y → x.1 ≠ y.1 := fun h h' => h (Subtype.ext h')
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (n hde)]
    · simp [n hcd, n hce]
    · simp [n hac, n had, n hae]
  have := Finset.card_le_card hsub
  omega

theorem key [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty) (h2 : ∀ u ∈ S, 2 ≤ #(G.neighborFinset u ∩ S))
    (h3 : #{u ∈ S | #(G.neighborFinset u ∩ S) = 2} ≤ 3) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U = 2 * #S ∧ (∀ x, 3 ≤ J.degree x) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G ∨
    ∃ a c, a ≠ c ∧ ∃ (p q : G.Walk a c) (k : ℕ), p.IsPath ∧ q.IsPath ∧
      p.length + q.length + 2 = 2 ^ k ∧ ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ S) := by
  classical
  set D : Finset V := {u ∈ S | #(G.neighborFinset u ∩ S) = 2} with hDdef
  obtain ⟨s0, hs0⟩ := hS
  refine ⟨S × Bool, inferInstance, inferInstance, ⟨(⟨s0, hs0⟩, true)⟩, dbl G S D,
    Classical.decRel _, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  · rintro ⟨u, i⟩
    let _ : DecidableRel (dbl G S D).Adj := Classical.decRel _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let T : Finset (S × Bool) := ((dbl G S D).neighborFinset (u, i)).filter fun x => x.2 = i
    have hT : #(G.neighborFinset u.1 ∩ S) ≤ #T := by
      refine (Finset.card_le_card (t := T.image fun x => x.1.1) fun z hz => ?_).trans
        Finset.card_image_le
      obtain ⟨z1, z2⟩ := Finset.mem_inter.mp hz
      refine Finset.mem_image.mpr ⟨(⟨z, z2⟩, i), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      exact ((dbl G S D).mem_neighborFinset _ _).mpr
        (Or.inl ⟨rfl, (G.mem_neighborFinset _ _).mp z1⟩)
    have hTN : T ⊆ (dbl G S D).neighborFinset (u, i) := Finset.filter_subset _ _
    have hu := h2 u.1 u.2
    by_cases hd : #(G.neighborFinset u.1 ∩ S) = 2
    · have huD : u.1 ∈ D := Finset.mem_filter.mpr ⟨u.2, hd⟩
      have hn : ((u, !i) : S × Bool) ∉ T := by
        intro h
        have := (Finset.mem_filter.mp h).2
        simp at this
      have hsub : insert ((u, !i) : S × Bool) T ⊆ (dbl G S D).neighborFinset (u, i) := by
        refine Finset.insert_subset ?_ hTN
        exact ((dbl G S D).mem_neighborFinset _ _).mpr (Or.inr ⟨by simp, rfl, huD⟩)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    · have := Finset.card_le_card hTN
      omega
  · rintro ⟨u, w, k, hw, hk⟩
    have h3l := hw.three_le_length
    by_cases hc : ∃ a : S, s(((a, false) : S × Bool), (a, true)) ∈ w.edges
    · right
      obtain ⟨a, ha⟩ := hc
      have haD : a.1 ∈ D := by
        rcases w.adj_of_mem_edges ha with ⟨h, _⟩ | ⟨_, _, h⟩
        · exact absurd h (by simp)
        · exact h
      obtain ⟨p, hp, _, hl, _⟩ := cut_open w hw ha
      obtain ⟨a, c, hac, r, q, hr, hq, hrq, hs⟩ := two G S D h3 a haD p hp (by omega)
      exact ⟨a, c, hac, r, q, k, hr, hq, by omega, hs⟩
    · left
      have hex : ∃ x y, s(x, y) ∈ w.edges := by
        cases w with
        | nil => simp at h3l
        | @cons _ y _ h p => exact ⟨u, y, by simp⟩
      obtain ⟨x, y, hxy⟩ := hex
      obtain ⟨p, hp, _, hl, hsub⟩ := cut_open w hw hxy
      rcases seg G S D p hp with ⟨h, q, hq, hlq, _⟩ | ⟨c, _, _, _, _, _, he, _⟩
      · rcases w.adj_of_mem_edges hxy with ⟨_, h'⟩ | ⟨h', _⟩
        · refine ⟨y.1.1, .cons h'.symm q, k, close G q hq h'.symm (by omega), ?_⟩
          rw [SimpleGraph.Walk.length_cons]
          omega
        · exact absurd h h'
      · exact absurd ⟨c, hsub _ he⟩ hc

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S hS h2 h3
  exact OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.key G S hS h2 h3
