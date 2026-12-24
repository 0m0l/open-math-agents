import OMAStatements.S_mo_56683
import Mathlib

open OMA.S_mo_56683 in
theorem OMA.solution : type_of% @OMA.S_mo_56683.main := by
  refine ⟨⟨[[0], [1, 1]], by simp, by simp, by norm_num [mean]⟩, ?_⟩
  intro A _ s
  have hdef : ∀ L : List (A × ℝ), avg s L = ((L.map Prod.fst).sum,
      (L.map (fun p => s p.1 * p.2)).sum / s (L.map Prod.fst).sum) := fun L => rfl
  refine ⟨fun p hp => ?_, fun xss hxss => ?_⟩
  · rw [hdef]
    ext
    · simp
    · simp; field_simp
  · have hw : ∀ L : List (List (A × ℝ)), ((L.map (avg s)).map Prod.fst).sum = (L.flatten.map Prod.fst).sum := by
      intro L
      induction L with
      | nil => simp
      | cons xs L ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append, ih, hdef]
    have hv : ∀ L : List (List (A × ℝ)), (∀ xs ∈ L, s (xs.map Prod.fst).sum ≠ 0) →
        ((L.map (avg s)).map (fun p => s p.1 * p.2)).sum = (L.flatten.map (fun p => s p.1 * p.2)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons xs L ih =>
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
        rw [ih (fun ys hys => hL ys (List.mem_cons_of_mem _ hys)), hdef]
        congr 1
        exact mul_div_cancel₀ _ (hL xs List.mem_cons_self)
    rw [hdef (xss.map (avg s)), hdef xss.flatten, hw, hv xss hxss]
