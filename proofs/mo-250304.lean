import OMAStatements.S_mo_250304

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖inner ℝ (u i) (v j)‖ ^ 2) ≤ ∑ _j : Fin k, (1:ℝ) :=
        Finset.sum_le_sum (fun j _ => by
          have := hu.sum_inner_products_le (x := v j) (s := Finset.univ)
          rwa [hv.1 j, one_pow] at this)
    _ = k := by simp
