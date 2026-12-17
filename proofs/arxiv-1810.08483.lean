import OMAStatements.S_arxiv_1810_08483
import Mathlib

open MeasureTheory

theorem OMA.vanish_1810 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (φ : E → ℝ) (h1 : ContDiff ℝ ⊤ φ) (h2 : HasCompactSupport φ) : φ = 0 := by
  have hne : tsupport φ ≠ Set.univ := h2.isCompact.ne_univ
  obtain ⟨x, hx⟩ : ∃ x, x ∉ tsupport φ := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  have ha : AnalyticOnNhd ℝ φ Set.univ := h1.analyticOnNhd
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) hx (Set.mem_univ y)

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08483.main := by
  intro m hm s _ _ f _ u _ _ _ _ φ hφ1 hφ2
  have : Nonempty (Fin m ⊕ Fin m) := by
    rcases hm with h | h | h <;> subst h <;> exact ⟨Sum.inl 0⟩
  have h0 : φ = 0 := OMA.vanish_1810 φ hφ1 hφ2
  subst h0
  simp [OMA.S_arxiv_1810_08483.energy]
