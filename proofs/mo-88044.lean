import OMAStatements.S_mo_88044

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_88044.main := by
  intro μ N w φ c f hf hint horth n hn
  have hfun : (fun x => φ n x * f x) =
      fun x => ∑ k ∈ Finset.range N, c k * (φ n x * φ k x * w x) := by
    ext x
    rw [hf x, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfun]
  rw [MeasureTheory.integral_finset_sum]
  · rw [Finset.sum_eq_single n]
    · rw [MeasureTheory.integral_const_mul, horth n n hn hn]
      simp
    · intro k hk hkn
      rw [MeasureTheory.integral_const_mul, horth n k hn (Finset.mem_range.mp hk)]
      simp [Ne.symm hkn]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hn) hmem
  · intro k hk
    exact (hint n k hn (Finset.mem_range.mp hk)).const_mul (c k)
