import OMAStatements.S_oeis_a301517

open Finset OMA.S_oeis_a301517 Nat

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301517.main) := by
  intro h
  let w : ℕ := 19773000
  have hf : w.primeFactorsList = [2,2,2,3,3,5,5,5,13,13,13] := by simp [w, primeFactorsList_ofNat]
  have hs : squarefreeSum w = 1008 := by
    rw [squarefreeSum, sum_divisors_filter_squarefree (by decide), factors_eq]
    calc
      _ = ∏ p ∈ w.primeFactors, (1+p) := by
        rw [prod_one_add]
        exact sum_congr rfl fun s _ ↦ prod_val s
      _ = _ := by rw [← toFinset_factors, hf]; decide
  have ht : ∑ d ∈ w.divisors, d = 72399600 := by
    rw [sum_divisors (by decide)]
    simp only [← primeFactorsList_count_eq, ← toFinset_factors, hf]
    decide
  have sp : squarefreeSum w + nonsquarefreeSum w = ∑ d ∈ w.divisors, d :=
    sum_filter_add_sum_filter_not _ _ _
  apply (by norm_num : ¬ Nat.Prime 268)
  apply h w 268 (by decide) (by decide)
  omega

