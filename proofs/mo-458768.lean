import OMAStatements.S_mo_458768
open OMA.S_mo_458768
private lemma geom (r : ℝ) (m : ℕ) : geometric r m = ∑ j ∈ Finset.range m, r ^ j := by
  by_cases h : r = 1
  · simp [geometric,h]
  · simp only [geometric, if_neg h]
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).2
    exact (geom_sum_mul_neg r m).symm

theorem OMA.solution : type_of% @OMA.S_mo_458768.main := by
  intro H β hH hβ hβ'
  have ht (n : ℕ) : 0 ≤ term H β n := Real.rpow_nonneg (by positivity) _
  have hr (n : ℕ) : 0 ≤ ratio H β n := Real.rpow_nonneg (by positivity) _
  have rat : Antitone (ratio H β) := by
    intro i j hij
    apply Real.rpow_le_rpow (by positivity) _ hβ.le

    gcongr
  have hs (n : ℕ) : term H β (n+1) = term H β n * ratio H β n := by
    unfold term ratio
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    rw [mul_div_mul_comm]
    ring
  have upper (n j : ℕ) : term H β (n+j) ≤ term H β n * ratio H β n ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + (j+1) = (n+j)+1 by omega, hs, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (rat (by omega)) (hr _) (mul_nonneg (ht _) (pow_nonneg (hr _) _))
  have lower (n m j : ℕ) (hj : j ≤ m) :
      term H β n * ratio H β (n+m) ^ j ≤ term H β (n+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + (j+1) = (n+j)+1 by omega, hs, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih (by omega)) (rat (by omega)) (hr _) (ht _)
  have small (n : ℕ) (h : H < (n:ℝ)+1) : ratio H β n < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).2 h) hβ
  have st (n : ℕ) (h : H < (n:ℝ)+1) : Summable (fun j => term H β (n+j)) :=
    Summable.of_nonneg_of_le (fun j => ht _) (upper n)
      ((summable_geometric_of_lt_one (hr _) (small n h)).mul_left _)
  obtain ⟨k, hk⟩ := exists_nat_gt H
  have all : Summable (term H β) :=
    (summable_nat_add_iff k).mp (by simpa [Nat.add_comm] using st k (by linarith))
  refine ⟨all, ?_, ?_⟩
  · intro n m
    simp only [geom, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun j hj => lower n m j (Finset.mem_range.mp hj).le),
      Finset.sum_le_sum (fun j _ => upper n j)⟩
  · intro n hn
    have htail : (∑' k, term H β k) - ∑ j ∈ Finset.range n, term H β j =
        ∑' j, term H β (n+j) := by
      have h := all.sum_add_tsum_nat_add n
      rw [← h]
      simp [Nat.add_comm]
    rw [htail]
    refine ⟨tsum_nonneg (fun j => ht _), ?_⟩
    calc
      _ ≤ ∑' j, term H β n * ratio H β n ^ j :=
        (st n hn).tsum_le_tsum (upper n) ((summable_geometric_of_lt_one (hr _) (small n hn)).mul_left _)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (hr _) (small n hn), div_eq_mul_inv]

