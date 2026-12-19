import OMAStatements.S_mo_327708
import Mathlib

theorem OMA.hasse_cliqueFree (V : Type*) [PartialOrder V] :
    (SimpleGraph.hasse V).CliqueFree 3 := by
  classical
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
  simp only [SimpleGraph.hasse_adj] at hab hac hbc
  rcases hab with h1 | h1 <;> rcases hac with h2 | h2 <;> rcases hbc with h3 | h3
  · exact h2.2 h1.1 h3.1
  · exact h1.2 h2.1 h3.1
  · exact lt_asymm (h1.1.trans h3.1) h2.1
  · exact h3.2 h2.1 h1.1
  · exact h3.2 h1.1 h2.1
  · exact lt_asymm (h1.1.trans h2.1) h3.1
  · exact h1.2 h3.1 h2.1
  · exact h2.2 h3.1 h1.1

theorem OMA.mantel_nat (n m : ℕ) (h : m ≤ (n^2 - (n%2)^2) * (2-1) / (2*2) + (n%2).choose 2) :
    m ≤ n^2/4 := by
  have : (n % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [this] at h
  simp at h
  exact h.trans (Nat.div_le_div_right (Nat.sub_le _ _))

theorem OMA.part1 (V : Type*) [Fintype V] [PartialOrder V] :
    (SimpleGraph.hasse V).edgeSet.ncard ≤ Fintype.card V ^ 2 / 4 := by
  classical
  have h := (OMA.hasse_cliqueFree V).card_edgeFinset_le
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact OMA.mantel_nat _ _ h

theorem OMA.part3 (V : Type*) [Fintype V] [PartialOrder V] (h : SimpleGraph.hasse V = ⊤) :
    Fintype.card V ≤ 2 := by
  by_contra hc
  have := (OMA.hasse_cliqueFree V).mono (n := Fintype.card V) (by omega)
  rw [h] at this
  exact (SimpleGraph.IsContained.refl (⊤ : SimpleGraph V)).not_cliqueFree_card this

theorem OMA.part2 (V : Type*) [PartialOrder V] (h : ComplementedLattice (LowerSet V)) :
    SimpleGraph.hasse V = ⊥ := by
  ext a b
  simp only [SimpleGraph.hasse_adj, SimpleGraph.bot_adj, iff_false]
  have key : ∀ x y : V, ¬ x ⋖ y := by
    intro x y hxy
    obtain ⟨L, hL⟩ := exists_isCompl (LowerSet.Iic x)
    have hcod := hL.codisjoint
    have hdis := hL.disjoint
    rw [codisjoint_iff] at hcod
    rw [disjoint_iff] at hdis
    have hy : y ∈ (LowerSet.Iic x ⊔ L : LowerSet V) := by rw [hcod]; trivial
    rw [← SetLike.mem_coe, LowerSet.coe_sup] at hy
    rcases hy with hy | hy
    · exact lt_irrefl _ (hxy.1.trans_le (show y ≤ x from hy))
    · have hx : x ∈ L := L.lower hxy.1.le hy
      have : x ∈ (LowerSet.Iic x ⊓ L : LowerSet V) := by
        rw [← SetLike.mem_coe, LowerSet.coe_inf]; exact ⟨le_refl x, hx⟩
      rw [hdis] at this
      exact this
  rintro (h1 | h1)
  · exact key _ _ h1
  · exact key _ _ h1

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ e
  refine ⟨OMA.part1 V, ?_, OMA.part3 V⟩
  intro hss
  apply OMA.part2 V
  exact (OrderIso.complementedLattice_iff e).mpr inferInstance
