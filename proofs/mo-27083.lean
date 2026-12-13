import OMAStatements.S_mo_27083
import Mathlib

theorem mo27083_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (v : V) :
    ∀ n : ℕ, ∀ w : G.Walk v v, (∀ e, w.edges.count e = 0 ∨ w.edges.count e = 2) →
      Set.ncard {e : Sym2 V | e ∈ G.edgeSet ∧ w.edges.count e = 0} = n →
      ∃ w' : G.Walk v v, ∀ e : Sym2 V, e ∈ G.edgeSet → w'.edges.count e = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hn
    by_cases h0 : ∃ e ∈ G.edgeSet, w.edges.count e = 0
    · obtain ⟨e0, he0, hc0⟩ := h0
      have claim : ∃ a ∈ w.support, ∃ b, G.Adj a b ∧ w.edges.count s(a, b) = 0 := by
        by_contra hcon
        push Not at hcon
        have hclosed : ∀ a ∈ w.support, ∀ b, G.Adj a b → b ∈ w.support := by
          intro a ha b hab
          have h1 : s(a, b) ∈ w.edges :=
            List.count_pos_iff.mp (Nat.pos_of_ne_zero (hcon a ha b hab))
          exact w.snd_mem_support_of_mem_edges h1
        have hall : ∀ x : V, x ∈ w.support := by
          intro x
          obtain ⟨p⟩ := hG.preconnected v x
          have : ∀ (a x : V) (p : G.Walk a x), a ∈ w.support → x ∈ w.support := by
            intro a x p
            induction p with
            | nil => exact id
            | cons h p ih => exact fun ha => ih (hclosed _ ha _ h)
          exact this v x p w.start_mem_support
        induction e0 using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := by simpa using he0
          exact hcon x (hall x) y hxy hc0
      obtain ⟨a, ha, b, hab, hcab⟩ := claim
      let p := w.takeUntil a ha
      let q := w.dropUntil a ha
      have hspec : p.append q = w := w.take_spec ha
      let w' : G.Walk v v := p.append (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hab.symm q))
      have hedges : w'.edges = p.edges ++ (s(a, b) :: s(b, a) :: q.edges) := by
        simp [w', SimpleGraph.Walk.edges_append]
      have hwedges : w.edges = p.edges ++ q.edges := by
        rw [← hspec]; simp [SimpleGraph.Walk.edges_append]
      have hcount : ∀ e, w'.edges.count e = w.edges.count e + (if e = s(a, b) then 2 else 0) := by
        intro e
        rw [hedges, hwedges]
        have hs : (s(b, a) : Sym2 V) = s(a, b) := Sym2.eq_swap
        rw [hs]
        simp only [List.count_append, List.count_cons]
        by_cases h : e = s(a, b)
        · subst h; simp; omega
        · have h2 : ¬ (s(a, b) = e) := fun h3 => h h3.symm
          simp [h, h2]
      have hw' : ∀ e, w'.edges.count e = 0 ∨ w'.edges.count e = 2 := by
        intro e
        rw [hcount e]
        by_cases h : e = s(a, b)
        · subst h; simp [hcab]
        · simpa [h] using hw e
      have hsub : {e : Sym2 V | e ∈ G.edgeSet ∧ w'.edges.count e = 0} ⊂
          {e : Sym2 V | e ∈ G.edgeSet ∧ w.edges.count e = 0} := by
        refine ⟨?_, ?_⟩
        · rintro e ⟨he, hc⟩
          refine ⟨he, ?_⟩
          rw [hcount e] at hc
          omega
        · intro hsup
          have hmem : s(a, b) ∈ {e : Sym2 V | e ∈ G.edgeSet ∧ w.edges.count e = 0} :=
            ⟨by simpa using hab, hcab⟩
          have := hsup hmem
          have h2 := this.2
          rw [hcount] at h2
          simp at h2
      have hlt : Set.ncard {e : Sym2 V | e ∈ G.edgeSet ∧ w'.edges.count e = 0} < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      exact ih _ hlt w' hw' rfl
    · push Not at h0
      refine ⟨w, fun e he => ?_⟩
      rcases hw e with h | h
      · exact absurd h (h0 e he)
      · exact h

theorem OMA.solution : type_of% @OMA.S_mo_27083.main := by
  intro V _ _ G v hG
  exact mo27083_aux G hG v _ SimpleGraph.Walk.nil
    (fun e => by left; simp) rfl
