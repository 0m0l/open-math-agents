import OMAStatements.S_mo_158121

open OMA.S_mo_158121
open scoped BigOperators NNReal

theorem OMA.solution : type_of% @OMA.S_mo_158121.main := by
  intro m
  let x : Fin m → ℝ≥0 := fun k => k.val
  let M : Matrix (Fin m) (Fin 3) ℝ≥0 := fun k => ![1, x k, x k ^ 2]
  refine ⟨M, ?_, ⟨M, 1, by simp⟩⟩
  intro i a w ha hi h
  have h0 := congrArg (fun z : ℝ≥0 => (z : ℝ)) (h 0)
  have h1 := congrArg (fun z : ℝ≥0 => (z : ℝ)) (h 1)
  have h2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) (h 2)
  simp [M, NNReal.coe_sum] at h0 h1 h2
  have hz : ∑ k : Fin m, (w k : ℝ) * ((x k : ℝ) - (x i : ℝ)) ^ 2 = 0 := by
    calc
      _ = ∑ k : Fin m, ((w k : ℝ) * (x k : ℝ)^2 -
          ((w k : ℝ) * (x k : ℝ)) * (2 * (x i : ℝ)) +
          (w k : ℝ) * (x i : ℝ)^2) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [← h0, ← h1, ← h2]
        ring
  have hw : ∀ k : Fin m, (w k : ℝ) = 0 := by
    intro k
    by_cases hk : k = i
    · simp [hk, hi]
    · have hh := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (NNReal.coe_nonneg (w j)) (sq_nonneg ((x j : ℝ) - (x i : ℝ))))).mp hz k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hh with hzero | hzero
      · exact hzero
      · have he : (x k : ℝ) = (x i : ℝ) := by nlinarith [sq_nonneg ((x k : ℝ) - (x i : ℝ))]
        have hv : k.val = i.val := by
          simpa [x] using he
        exact (hk (Fin.ext hv)).elim
  exact ha (by
    apply NNReal.coe_injective
    simpa [hw] using h0)
