import OMAReductions.R_arxiv_1812_06288_R2
import Mathlib

-- Step arxiv-1812.06288.R2.H2: Every line of the deleted space is the restriction of a line of V, so the restriction image contains it; the two cardinality bounds squeeze all counts equal, which gives injectivity and image equality
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_arxiv_1812_06288_R2.H2 := by
  show ∀ (V : Type) [MetricSpace V] [Fintype V] (p : V), (OMA.S_arxiv_1812_06288.lines V).ncard < Fintype.card V → Fintype.card V - 1 ≤ (OMA.S_arxiv_1812_06288.lines {x : V // x ≠ p}).ncard → (OMA.S_arxiv_1812_06288.lines V).ncard + 1 = Fintype.card V ∧ Set.BijOn (fun L : Set V => (Subtype.val : {x : V // x ≠ p} → V) ⁻¹' L) (OMA.S_arxiv_1812_06288.lines V) (OMA.S_arxiv_1812_06288.lines {x : V // x ≠ p})
  have gen : ∀ {α β : Type} (f : α → β) (s : Set α) (t : Set β) (N : ℕ), s.Finite → t ⊆ f '' s →
      s.ncard < N → N - 1 ≤ t.ncard → s.ncard + 1 = N ∧ Set.BijOn f s t := by
    intro α β f s t N hfin hsub hlt hge
    have h1 : t.ncard ≤ (f '' s).ncard := Set.ncard_le_ncard hsub (hfin.image f)
    have h2 : (f '' s).ncard ≤ s.ncard := Set.ncard_image_le hfin
    have heq : (f '' s).ncard = s.ncard := by omega
    have himg : t = f '' s := Set.eq_of_subset_of_ncard_le hsub (by omega) (hfin.image f)
    refine ⟨by omega, Set.BijOn.mk ?_ (Set.injOn_of_ncard_image_eq heq hfin) hsub⟩
    intro a ha
    rw [himg]
    exact Set.mem_image_of_mem f ha
  intro V _ _ p hlt hge
  refine gen (fun L : Set V => (Subtype.val : {x : V // x ≠ p} → V) ⁻¹' L) (OMA.S_arxiv_1812_06288.lines V) (OMA.S_arxiv_1812_06288.lines {x : V // x ≠ p}) (Fintype.card V) (Set.toFinite _) ?_ hlt hge
  rintro L ⟨x, y, hxy, rfl⟩
  refine ⟨OMA.S_arxiv_1812_06288.line x.val y.val, ⟨x.val, y.val, fun h => hxy (Subtype.ext h), rfl⟩, ?_⟩
  ext z
  exact Iff.rfl
