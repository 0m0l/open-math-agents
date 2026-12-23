import OMAStatements.S_arxiv_1812_03714

-- Problem: Interval Structures, Hecke Algebras, and Krammer's Representations for the Complex Braid Groups B(e,e,n)
-- Upstream: formal-conjectures statements/arxiv-1812.03714.lean:0 (declaration OMA.S_arxiv_1812_03714.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

def OMA.po : PartialOrder (Fin 2) where
  le a b := a = b
  lt a b := a = b ∧ ¬ b = a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have h2 := (@h (Fin 2) inferInstance OMA.po).mpr (by
    intro f g
    by_cases hfg : f = g
    · left
      subst hfg
      refine ⟨f, ?_⟩
      refine ⟨fun a ha => ?_, fun b hb => hb (by simp)⟩
      have : a = f := by simpa using ha
      exact this
    · right
      ext x
      simp only [upperBounds, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 : f = x := hx (by simp)
      have h2 : g = x := hx (by simp)
      exact hfg (h1.trans h2.symm))
  obtain ⟨m, hm⟩ := h2 0 1
  have h1 : m = 0 := hm.1 (by simp)
  have h3 : m = 1 := hm.1 (by simp)
  rw [h1] at h3
  exact absurd h3 (by decide)
