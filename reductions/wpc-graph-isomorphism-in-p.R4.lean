import OMAStatements.S_wpc_graph_isomorphism_in_p

namespace OMA.R_wpc_graph_isomorphism_in_p_R4

open OMA.S_wpc_graph_isomorphism_in_p

private lemma isIsomorphic_of_ne {g h : FiniteGraph} (hne : g.n ≠ h.n) :
    isIsomorphic (g, h) = false := by
  classical
  simp only [isIsomorphic, decide_eq_false_iff_not]
  rintro ⟨e⟩
  have hcard : Fintype.card (Fin g.n) = Fintype.card (Fin h.n) := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at hcard
  exact hne hcard

private lemma isIsomorphic_of_le_one {g h : FiniteGraph} (hgn : g.n = h.n) (hle : g.n ≤ 1) :
    isIsomorphic (g, h) = true := by
  classical
  simp only [isIsomorphic, decide_eq_true_eq]
  refine ⟨{
    toFun := fun x => ⟨x.val, hgn ▸ x.isLt⟩
    invFun := fun y => ⟨y.val, hgn.symm ▸ y.isLt⟩
    left_inv := fun x => Fin.ext rfl
    right_inv := fun y => Fin.ext rfl
    map_rel_iff' := fun {a b} => by
      have hab : a = b := Fin.ext (by omega)
      subst hab
      simp
  }⟩

private lemma isIsomorphic_of_two {g h : FiniteGraph} (hg : g.n = 2) (hh : h.n = 2) :
    isIsomorphic (g, h) =
      @decide (g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
        h.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [isIsomorphic, decide_eq_true_eq]
  constructor
  · rintro ⟨e⟩
    have h01 : (⟨0, by omega⟩ : Fin g.n) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; norm_num at hv
    have hene : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := e.injective.ne h01
    have hval : (e ⟨0, by omega⟩).val = 0 ∧ (e ⟨1, by omega⟩).val = 1 ∨
        (e ⟨0, by omega⟩).val = 1 ∧ (e ⟨1, by omega⟩).val = 0 := by
      have h1 := (e ⟨0, by omega⟩).isLt
      have h2 := (e ⟨1, by omega⟩).isLt
      have hne' : (e ⟨0, by omega⟩).val ≠ (e ⟨1, by omega⟩).val := fun hv => hene (Fin.ext hv)
      omega
    rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : e ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext ha
      have hb' : e ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hb
      simpa [ha', hb'] using (e.map_rel_iff' (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)).symm
    · have ha' : e ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext ha
      have hb' : e ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hb
      have hiff : g.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
          h.graph.Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) :=
        (e.map_rel_iff' (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)).symm
      rw [ha', hb'] at hiff
      exact hiff.trans (h.graph.adj_comm _ _)
  · intro hiff
    refine ⟨{
      toFun := fun x => ⟨x.val, by omega⟩
      invFun := fun y => ⟨y.val, by omega⟩
      left_inv := fun x => Fin.ext rfl
      right_inv := fun y => Fin.ext rfl
      map_rel_iff' := fun {a b} => by
        dsimp only [Equiv.coe_fn_mk]
        have ha := a.isLt
        have hb := b.isLt
        by_cases hab : a.val = b.val
        · have heq : a = b := Fin.ext hab
          rw [heq]
          simp
        · have hcases : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by omega
          rcases hcases with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
          · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
            have hb' : b = ⟨1, by omega⟩ := Fin.ext hb1
            simp only [ha', hb']
            exact hiff.symm
          · have ha' : a = ⟨1, by omega⟩ := Fin.ext ha1
            have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
            simp only [ha', hb']
            exact (h.graph.adj_comm _ _).trans (hiff.symm.trans (g.graph.adj_comm _ _))
    }⟩

/-- Polynomial-time wrapper that directly decides unequal-order pairs and graphs of order `≤ 2`
before delegating equal-order pairs of size `≥ 3` to a core solver `b`. -/
def H1 : Prop :=
  ∀ b : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool b) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
      (fun p : FiniteGraph × FiniteGraph =>
        if hneq : p.1.n = p.2.n then
          if p.1.n ≤ 1 then true
          else if h2 : p.1.n = 2 then
            @decide (p.1.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
              p.2.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _)
          else b p
        else false))

/-- Polynomial-time graph isomorphism solver on pairs of graphs of equal order `g.n = h.n ≥ 3`. -/
def H2 : Prop :=
  ∃ b : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool b) ∧
    ∀ g h : FiniteGraph, g.n = h.n → 3 ≤ g.n → b (g, h) = isIsomorphic (g, h)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  intro hwrap hcore
  obtain ⟨b, hbpoly, hbcorr⟩ := hcore
  have hpoly := hwrap b hbpoly
  have heq :
      (fun p : FiniteGraph × FiniteGraph =>
        if hneq : p.1.n = p.2.n then
          if p.1.n ≤ 1 then true
          else if h2 : p.1.n = 2 then
            @decide (p.1.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
              p.2.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (Classical.propDecidable _)
          else b p
        else false) = isIsomorphic := by
    funext ⟨g, h⟩
    by_cases hneq : g.n = h.n
    · simp only [hneq, ↓reduceDIte]
      by_cases h1 : h.n ≤ 1
      · simp only [h1, ↓reduceIte]
        exact (isIsomorphic_of_le_one hneq (by omega)).symm
      · simp only [h1, ↓reduceIte]
        by_cases h2 : h.n = 2
        · simp only [h2, ↓reduceDIte]
          exact (isIsomorphic_of_two (hneq.trans h2) h2).symm
        · simp only [h2, ↓reduceDIte]
          exact hbcorr g h hneq (by omega)
    · simp only [hneq, ↓reduceDIte]
      exact (isIsomorphic_of_ne hneq).symm
  simpa only [heq] using hpoly

end OMA.R_wpc_graph_isomorphism_in_p_R4
