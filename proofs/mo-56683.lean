import OMAStatements.S_mo_56683

open OMA.S_mo_56683

namespace OMA.P_mo_56683

theorem avg_def {A : Type*} [AddCommMonoid A] (s : A →+ ℝ) (xs : List (A × ℝ)) :
    avg s xs = ((xs.map Prod.fst).sum,
      (xs.map (fun p => s p.1 * p.2)).sum / s (xs.map Prod.fst).sum) := rfl

theorem L1 {A : Type*} [AddCommMonoid A] (s : A →+ ℝ) (xss : List (List (A × ℝ))) :
    ((xss.map (avg s)).map Prod.fst).sum = (xss.flatten.map Prod.fst).sum := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, ih, avg_def]

theorem L2 {A : Type*} [AddCommMonoid A] (s : A →+ ℝ) (xss : List (List (A × ℝ)))
    (h : ∀ xs ∈ xss, s (xs.map Prod.fst).sum ≠ 0) :
    ((xss.map (avg s)).map (fun p => s p.1 * p.2)).sum =
      (xss.flatten.map (fun p => s p.1 * p.2)).sum := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append]
    rw [ih (fun ys hys => h ys (List.mem_cons_of_mem _ hys))]
    congr 1
    have hne : s (xs.map Prod.fst).sum ≠ 0 := h xs (by simp)
    rw [avg_def]
    field_simp

end OMA.P_mo_56683

theorem OMA.solution : type_of% @OMA.S_mo_56683.main := by
  refine ⟨⟨[[0], [0, 2]], by simp, by simp, ?_⟩, ?_⟩
  · simp [mean]
    norm_num
  · intro A _ s
    refine ⟨fun p hp => ?_, fun xss h => ?_⟩
    · rw [OMA.P_mo_56683.avg_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ext
      · rfl
      · field_simp
    · rw [OMA.P_mo_56683.avg_def, OMA.P_mo_56683.avg_def (xs := xss.flatten),
        OMA.P_mo_56683.L1, OMA.P_mo_56683.L2 s xss h]
