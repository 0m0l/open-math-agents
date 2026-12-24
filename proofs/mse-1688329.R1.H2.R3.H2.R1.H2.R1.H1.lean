import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The collapsed graph lives on `Option {u // u ∉ S}`; `none` is the image of `S`. A walk that
avoids `none` is a walk of `G` outside `S`. A cycle through `none` is rotated to start there. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H1
open OMA.S_mse_1688329

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)

/-- `G` with `S` collapsed to `none`. -/
def J : SimpleGraph (Option {u // u ∉ S}) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a.1 b.1
    | none, some b => ∃ s ∈ S, G.Adj s b.1
    | some a, none => ∃ s ∈ S, G.Adj s a.1
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact (show G.Adj a.1 b.1 from h).symm⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.loopless.irrefl _ h⟩

omit [DecidableEq V] in
/-- A path of the collapsed graph that avoids `none` is a path of `G` outside `S`. -/
theorem lift {x y : Option {u // u ∉ S}} (p : (J G S).Walk x y) :
    none ∉ p.support → p.IsPath → ∀ a b, x = some a → y = some b →
    ∃ q : G.Walk a.1 b.1, q.IsPath ∧ q.length = p.length ∧
      ∀ z ∈ q.support, ∃ hz : z ∉ S, some ⟨z, hz⟩ ∈ p.support := by
  induction p with
  | nil =>
    intro _ _ a b ha hb
    obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
    refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
    intro z hz
    obtain rfl : z = a.1 := by simpa using hz
    exact ⟨a.2, by simp [ha]⟩
  | @cons u v w h p ih =>
    intro hn hp a b ha hb
    subst ha
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hn
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rcases v with _ | c
    · exact absurd p.start_mem_support hn.2
    · obtain ⟨q, hq, hl, hs⟩ := ih hn.2 hp.1 c b rfl hb
      have hac : G.Adj a.1 c.1 := h
      refine ⟨.cons hac q, ?_, by simp [hl], ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨hq, fun ha' => ?_⟩
        obtain ⟨_, h'⟩ := hs _ ha'
        exact hp.2 h'
      · intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨a.2, by simp⟩
        · obtain ⟨hz', h'⟩ := hs z hz
          exact ⟨hz', by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h'⟩

theorem two_le {k n : ℕ} (h : 3 ≤ n) (hk : n = 2 ^ k) : 2 ≤ k := by
  by_contra hc
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> simp at hk <;> omega

omit [DecidableEq V] in
/-- Close a path of `G` by one edge. -/
theorem close {a b : V} (h : G.Adj a b) (q : G.Walk b a) (hq : q.IsPath) (hl : 3 ≤ q.length + 1) :
    (SimpleGraph.Walk.cons h q).IsCycle := by
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨by simpa using hq, by simpa using hl⟩

theorem cycles (h : HasPowerOfTwoCycle (J G S)) : HasPowerOfTwoCycle G ∨
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧
      2 ≤ k ∧ ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y := by
  obtain ⟨u, c, k, hc, hk⟩ := h
  by_cases hn : none ∈ c.support
  · -- rotate to start at `none`
    have hc' := hc.rotate hn
    have hk' : (c.rotate none hn).length = 2 ^ k := by rw [SimpleGraph.Walk.length_rotate, hk]
    generalize c.rotate none hn = d at hc' hk'
    have h3 := hc'.three_le_length
    have hk2 := two_le h3 hk'
    cases d with
    | nil => simp at h3
    | @cons _ v _ hv p =>
      have hp : p.IsPath := by
        simpa using (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc').1
      rcases v with _ | b
      · exact hv.elim
      rw [SimpleGraph.Walk.length_cons] at h3 hk'
      obtain ⟨s, hs, hsb⟩ := hv
      have hr : p.reverse.IsPath := hp.reverse
      have hrl : p.reverse.length = p.length := p.length_reverse
      generalize p.reverse = r at hr hrl
      cases r with
      | @cons _ w _ hw r =>
        rcases w with _ | a
        · exact hw.elim
        rw [SimpleGraph.Walk.length_cons] at hrl
        rw [SimpleGraph.Walk.cons_isPath_iff] at hr
        obtain ⟨t, ht, hta⟩ := hw
        obtain ⟨q, hq, hql, hqs⟩ := lift G S r hr.2 hr.1 a b rfl rfl
        have hsq : ∀ z ∈ S, z ∉ q.support := fun z hz hz' => (hqs z hz').1 hz
        -- the path from `t` to `b`
        have hq' : (SimpleGraph.Walk.cons hta q).IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, hsq t ht⟩
        by_cases hst : s = t
        · subst hst
          refine Or.inl ⟨b.1, .cons hsb.symm (.cons hta q), k, close G _ _ hq' ?_, ?_⟩
          · rw [SimpleGraph.Walk.length_cons]; omega
          · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega
        · refine Or.inr ⟨s, hs, t, ht, hst, .cons hsb (SimpleGraph.Walk.cons hta q).reverse, k,
            ?_, ?_, hk2, ?_⟩
          · rw [SimpleGraph.Walk.cons_isPath_iff]
            refine ⟨hq'.reverse, ?_⟩
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons,
              List.mem_cons, not_or]
            exact ⟨hst, hsq s hs⟩
          · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse,
              SimpleGraph.Walk.length_cons]
            omega
          · intro z hz hzS
            rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_reverse,
              List.mem_reverse, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with hz | hz | hz
            · exact Or.inl hz
            · exact Or.inr hz
            · exact absurd hz (hsq z hzS)
  · -- the cycle avoids `S`
    left
    have h3 := hc.three_le_length
    cases c with
    | nil => simp at h3
    | @cons _ v _ hv p =>
      have hp : p.IsPath := by
        simpa using (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).1
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hn
      rcases v with _ | b
      · exact absurd p.start_mem_support hn.2
      rcases u with _ | a
      · exact absurd rfl hn.1
      obtain ⟨q, hq, hql, -⟩ := lift G S p hn.2 hp b a rfl rfl
      have hab : G.Adj a.1 b.1 := hv
      rw [SimpleGraph.Walk.length_cons] at h3 hk
      exact ⟨a.1, .cons hab q, k, close G _ _ hq (by omega),
        by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- Neighbours outside `S` and the vertex `none` bound the degree of an outside vertex. -/
theorem deg_some [Fintype V] [DecidableRel G.Adj] [DecidableRel (J G S).Adj] (u : {u // u ∉ S}) :
    (G.neighborFinset u.1 \ S).card + min 1 (G.neighborFinset u.1 ∩ S).card ≤
      (J G S).degree (some u) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : (G.neighborFinset u.1 \ S).card =
      (((J G S).neighborFinset (some u)).erase none).card := by
    refine Finset.card_bij (fun z hz => some ⟨z, (Finset.mem_sdiff.mp hz).2⟩) ?_ ?_ ?_
    · intro z hz
      refine Finset.mem_erase.mpr ⟨by simp, ((J G S).mem_neighborFinset _ _).mpr ?_⟩
      exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz).1
    · intro a _ b _ hab
      exact congrArg Subtype.val (Option.some.inj hab)
    · intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_erase.mp hz
      rcases z with _ | z
      · exact absurd rfl hz1
      · refine ⟨z.1, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, z.2⟩, rfl⟩
        exact ((J G S).mem_neighborFinset _ _).mp hz2
  rw [h1]
  by_cases h : (G.neighborFinset u.1 ∩ S).Nonempty
  · obtain ⟨s, hs⟩ := h
    obtain ⟨hs1, hs2⟩ := Finset.mem_inter.mp hs
    have h2 : none ∈ (J G S).neighborFinset (some u) :=
      ((J G S).mem_neighborFinset _ _).mpr ⟨s, hs2, ((G.mem_neighborFinset _ _).mp hs1).symm⟩
    have := Finset.card_erase_add_one h2
    have := Nat.min_le_left 1 (G.neighborFinset u.1 ∩ S).card
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using Finset.card_le_card (Finset.erase_subset none ((J G S).neighborFinset (some u)))

theorem deg_none [Fintype V] [DecidableRel G.Adj] [DecidableRel (J G S).Adj] :
    (Finset.univ.filter fun u => u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty).card ≤
      (J G S).degree none := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn
    (fun z => if hz : z ∉ S then some ⟨z, hz⟩ else none) ?_ ?_
  · intro z hz
    obtain ⟨-, hz1, s, hs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    obtain ⟨hs1, hs2⟩ := Finset.mem_inter.mp hs
    simp only [dif_pos hz1]
    exact Finset.mem_coe.mpr (((J G S).mem_neighborFinset _ _).mpr
      ⟨s, hs2, ((G.mem_neighborFinset _ _).mp hs1).symm⟩)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    simp only [dif_pos ha', dif_pos hb'] at hab
    exact congrArg Subtype.val (Option.some.inj hab)

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ S hout hnbr
  refine ⟨Option {u // u ∉ S}, inferInstance, inferInstance, ⟨none⟩, J G S, Classical.decRel _,
    ?_, ?_, cycles G S⟩
  · have h1 : Fintype.card {u // u ∉ S} = Fintype.card V - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have h2 := Finset.card_le_univ S
    rw [Fintype.card_option, h1]
    omega
  · rintro (_ | u)
    · exact hnbr.trans (deg_none G S)
    · exact (hout u.1 u.2).trans (deg_some G S u)
