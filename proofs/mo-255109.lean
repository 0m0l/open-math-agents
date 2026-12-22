import OMAStatements.S_mo_255109

open OMA.S_mo_255109

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255109.main) := by
  classical
  intro h
  let points := (Finset.range 3).map
    ⟨fun n : ℕ => some (n : ℂ), by intro a b h; simpa using h⟩
  let D : Divisor := Finsupp.indicator points (fun _ _ => 3/4)
  have coeff (p : Option ℂ) : 0 ≤ D p ∧ D p < 1 := by
    by_cases hp : p ∈ points <;> norm_num [D, hp]
  have deg : degree D = 9/4 := by
    rw [degree, Finsupp.sum_of_support_subset D (Finsupp.support_indicator_subset points _)
      (fun _ c => c) (fun _ _ => rfl)]
    calc
      ∑ p ∈ points, D p = ∑ _p ∈ points, (3/4 : ℚ) :=
        Finset.sum_congr rfl fun _ hp => Finsupp.indicator_of_mem hp _
      _ = _ := by norm_num [points]
  have add : degree (canonical+D) = degree canonical + degree D :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hc : degree canonical = -2 := Finsupp.sum_single_index rfl
  have hn := h D coeff (by rw [add, hc, deg]; norm_num)
  norm_num [hc] at hn
