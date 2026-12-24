import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329

variable {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]

/-- The vertices of degree at least three, with an edge for each suppressed vertex. -/
def J : SimpleGraph {v : V // 3 ≤ K.degree v} where
  Adj a b := K.Adj a.1 b.1 ∨ (a ≠ b ∧ ∃ x, K.degree x = 2 ∧ K.Adj x a.1 ∧ K.Adj x b.1)
  symm := ⟨by
    rintro a b (h | ⟨h, x, h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, x, h1, h3, h2⟩⟩
  loopless := ⟨by
    rintro a (h | ⟨h, _⟩)
    · exact h.ne rfl
    · exact h rfl⟩

/-- A vertex of degree two has no third neighbour. -/
theorem two {x a b c : V} (hx : K.degree x = 2) (ha : K.Adj x a) (hb : K.Adj x b) (hab : a ≠ b)
    (hc : K.Adj x c) : c = a ∨ c = b := by
  by_contra h
  push Not at h
  have hs : ({a, b, c} : Finset V) ⊆ K.neighborFinset x := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [SimpleGraph.mem_neighborFinset]
    rcases ht with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hs
  rw [SimpleGraph.card_neighborFinset_eq_degree, hx, Finset.card_eq_three.mpr
    ⟨a, b, c, hab, h.1.symm, h.2.symm, rfl⟩] at this
  omega

/-- Number of vertices of degree two in a list. -/
def cnt (l : List V) : ℕ := (l.toFinset.filter fun v => K.degree v = 2).card

theorem cnt_old {a : V} (l : List V) (h : 3 ≤ K.degree a) : cnt K (a :: l) = cnt K l := by
  unfold cnt
  rw [List.toFinset_cons, Finset.filter_insert, if_neg (by omega)]

theorem cnt_new {x : V} (l : List V) (h : K.degree x = 2) (hx : x ∉ l) :
    cnt K (x :: l) = cnt K l + 1 := by
  unfold cnt
  rw [List.toFinset_cons, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
  intro h'
  exact hx (List.mem_toFinset.mp (Finset.mem_filter.mp h').1)

/-- A path of the suppressed graph expands to a path of `K`. -/
theorem expand {a b : {v : V // 3 ≤ K.degree v}} (p : (J K).Walk a b) (hp : p.IsPath) :
    ∃ q : K.Walk a.1 b.1, q.IsPath ∧ q.length = p.length + cnt K q.support ∧
      ∀ w ∈ q.support, (∃ h, (⟨w, h⟩ : {v : V // 3 ≤ K.degree v}) ∈ p.support) ∨
        (K.degree w = 2 ∧ ∃ y z, s(y, z) ∈ p.edges ∧ K.Adj w y.1 ∧ K.Adj w z.1) := by
  induction p with
  | @nil a =>
    refine ⟨.nil, .nil, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_nil, cnt_old K _ a.2]
      rfl
    · intro w hw
      obtain rfl : w = a.1 := by simpa using hw
      exact Or.inl ⟨a.2, by simp⟩
  | @cons a c b h p ih =>
    obtain ⟨hp, hap⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    obtain ⟨q, hq, hl, hs⟩ := ih hp
    have haq : a.1 ∉ q.support := by
      intro h'
      rcases hs _ h' with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hap h'
      · have := a.2
        omega
    have hs' : ∀ w ∈ q.support, (∃ h', (⟨w, h'⟩ : {v : V // 3 ≤ K.degree v}) ∈
        (SimpleGraph.Walk.cons h p).support) ∨ (K.degree w = 2 ∧ ∃ y z,
          s(y, z) ∈ (SimpleGraph.Walk.cons h p).edges ∧ K.Adj w y.1 ∧ K.Adj w z.1) := by
      intro w hw
      rcases hs w hw with ⟨h1, h2⟩ | ⟨h1, y, z, h2, h3⟩
      · exact Or.inl ⟨h1, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h2⟩
      · exact Or.inr ⟨h1, y, z, by
          rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ h2, h3⟩
    have ha' : ∃ h', (⟨a.1, h'⟩ : {v : V // 3 ≤ K.degree v}) ∈
        (SimpleGraph.Walk.cons h p).support := ⟨a.2, SimpleGraph.Walk.start_mem_support _⟩
    rcases id h with h0 | ⟨hac, x, hx, hxa, hxc⟩
    · refine ⟨.cons h0 q, (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, haq⟩, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons,
          cnt_old K _ a.2, hl]
        omega
      · intro w hw
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Or.inl ha'
        · exact hs' w hw
    · have hxq : x ∉ q.support := by
        intro h'
        rcases hs _ h' with ⟨h', _⟩ | ⟨_, y, z, he, hy, hz⟩
        · omega
        · have hyz : y.1 ≠ z.1 := fun h => (p.adj_of_mem_edges he).ne (Subtype.ext h)
          rcases two K hx hy hz hyz hxa with h | h
          · exact hap (Subtype.ext h ▸ p.fst_mem_support_of_mem_edges he)
          · exact hap (Subtype.ext h ▸ p.snd_mem_support_of_mem_edges he)
      refine ⟨.cons hxa.symm (.cons hxc q), ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
          SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨⟨hq, hxq⟩, hxa.ne.symm, haq⟩
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, cnt_old K _ a.2,
          cnt_new K _ hx hxq, hl]
        omega
      · intro w hw
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.mem_cons,
          List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · exact Or.inl ha'
        · exact Or.inr ⟨hx, a, c, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self,
            hxa, hxc⟩
        · exact hs' w hw

/-- A cycle of the suppressed graph expands to a cycle of `K`. -/
theorem cyc {u : {v : V // 3 ≤ K.degree v}} (p : (J K).Walk u u) (hp : p.IsCycle) :
    ∃ q : K.Walk u.1 u.1, q.IsCycle ∧ q.length = p.length + cnt K q.support := by
  have h3 := hp.three_le_length
  cases p with
  | nil => simp at h3
  | @cons _ c _ h p =>
    obtain ⟨hp, he⟩ := (SimpleGraph.Walk.cons_isCycle_iff p h).mp hp
    obtain ⟨q, hq, hl, hs⟩ := expand K p hp
    rw [SimpleGraph.Walk.length_cons] at h3
    rcases id h with h0 | ⟨hac, x, hx, hxa, hxc⟩
    · refine ⟨.cons h0 q, ?_, ?_⟩
      · refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hq, ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        omega
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons,
          cnt_old K _ u.2, hl]
        omega
    · have hxq : x ∉ q.support := by
        intro h'
        rcases hs _ h' with ⟨h', _⟩ | ⟨_, y, z, hyz, hy, hz⟩
        · omega
        · have hne : u.1 ≠ c.1 := fun h => hac (Subtype.ext h)
          have hne' := (p.adj_of_mem_edges hyz).ne
          rcases two K hx hxa hxc hne hy with h1 | h1 <;> rcases two K hx hxa hxc hne hz with h2 | h2
          · exact hne' (Subtype.ext (h1.trans h2.symm))
          · rw [Subtype.ext h1, Subtype.ext h2] at hyz
            exact he hyz
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap] at hyz
            exact he hyz
          · exact hne' (Subtype.ext (h1.trans h2.symm))
      refine ⟨.cons hxa.symm (.cons hxc q), ?_, ?_⟩
      · refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩
        · have : (SimpleGraph.Walk.cons hxc q).IsPath :=
            (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, hxq⟩
          simpa using this
        · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
          omega
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, cnt_old K _ u.2,
          cnt_new K _ hx hxq, hl]
        omega

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ K _ hK3 hK1 hK2 hcod
  classical
  obtain ⟨v0, hv0⟩ := hK3
  refine ⟨{v : V // 3 ≤ K.degree v}, inferInstance, inferInstance, ⟨⟨v0, hv0⟩⟩, J K,
    Classical.decRel _, Fintype.card_subtype _, ?_, ?_⟩
  · intro y
    refine y.2.trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_forall_subsingleton
      (fun t z => t = z.1 ∨ (K.degree t = 2 ∧ K.Adj t z.1)) ?_ ?_
    · intro t ht
      have hyt := (K.mem_neighborFinset _ _).mp ht
      by_cases h3 : 3 ≤ K.degree t
      · exact ⟨⟨t, h3⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl hyt), Or.inl rfl⟩
      · have h1 := hK1 t
        have h0 : 0 < K.degree t := (K.degree_pos_iff_exists_adj t).mpr ⟨_, hyt.symm⟩
        have h2 : K.degree t = 2 := by omega
        obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne
          (s := K.neighborFinset t) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega) y.1
        have htz := (K.mem_neighborFinset _ _).mp hz
        exact ⟨⟨z, (hK2 t z z h2 htz).1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (Or.inr ⟨fun h => hzy (congrArg Subtype.val h).symm, t, h2, hyt.symm, htz⟩),
          Or.inr ⟨h2, htz⟩⟩
    · intro z hz t ht t' ht'
      have hyz : y ≠ z := ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).ne
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨ht1', ht2'⟩ := ht'
      have a1 := (K.mem_neighborFinset _ _).mp ht1
      have a2 := (K.mem_neighborFinset _ _).mp ht1'
      rcases ht2 with h | ⟨h, h'⟩ <;> rcases ht2' with g | ⟨g, g'⟩
      · exact h.trans g.symm
      · exact absurd (h ▸ a1) ((hK2 t' y.1 z.1 g a2.symm).2 g')
      · exact absurd (g ▸ a2) ((hK2 t y.1 z.1 h a1.symm).2 h')
      · by_contra hne
        have := hcod y.1 z.1 (fun h => hyz (Subtype.ext h))
        have h2 : 1 < (K.neighborFinset y.1 ∩ K.neighborFinset z.1).card :=
          Finset.one_lt_card.mpr ⟨t, by simp [a1, h'.symm], t', by simp [a2, g'.symm], hne⟩
        omega
  · rintro ⟨u, p, k, hp, hk⟩
    obtain ⟨q, hq, hl⟩ := cyc K p hp
    refine ⟨u.1, q, k, hq, ?_, by rw [hl, hk]; rfl⟩
    have h3 := hp.three_le_length
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
