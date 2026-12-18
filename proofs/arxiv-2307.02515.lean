import OMAStatements.S_arxiv_2307_02515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hb hx hy hz ε hε
  have hδ : 0 < ε / (3 * C) := by positivity
  have h := I.sup_mem (I.sup_mem (hx _ hδ) (hy _ hδ)) (hz _ hδ)
  refine I.lower ?_ h
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  simp only [Set.sup_eq_union, Set.mem_union, Set.mem_setOf_eq]
  by_contra hc
  push_neg at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have := hb n
  have e : C * (ε / (3 * C) + ε / (3 * C) + ε / (3 * C)) = ε := by field_simp; ring
  nlinarith
