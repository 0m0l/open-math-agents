import OMAStatements.S_arxiv_2609_20153

-- Problem: On the Mext groups of sVec_R and sVec_H
-- Upstream: formal-conjectures statements/arxiv-2609.20153.lean:0 (declaration OMA.S_arxiv_2609_20153.main)
-- Credit: @TataSatyaPratheek (shortest-proof replacement; first solve: @yhay81)
-- Every quantifier over ZMod 2 x ZMod 2 is expanded to its four cases, the ZMod 2 arithmetic is rewritten
-- away first, and norm_num settles the remaining identities among 1, -1, i, -i in C.

open OMA.S_arxiv_2609_20153 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20153.main := by
  have F : ∀ P : ZMod 2 → Prop, (∀ x, P x) ↔ P 0 ∧ P 1 :=
    fun P => ⟨fun h => ⟨h 0, h 1⟩, fun h x => by fin_cases x; exacts [h.1, h.2]⟩
  have E : ∀ P : ZMod 2 → Prop, (∃ x, P x) ↔ P 0 ∨ P 1 :=
    fun P => ⟨fun ⟨x, h⟩ => by fin_cases x; exacts [.inl h, .inr h], fun h => h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  have u : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  have n : -(1 : ZMod 2) = 1 := by decide
  simp only [IsNondegQuadratic, counts, Finset.card_filter, u, Prod.forall, Prod.exists, F, E, bil, qTC,
    qDS, qTF, Prod.mk_add_mk, Prod.neg_mk, h, n, add_zero, zero_add, neg_zero, Prod.mk.injEq,
    Prod.zero_eq_mk, one_ne_zero, zero_ne_one]
  norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Complex.ext_iff]
