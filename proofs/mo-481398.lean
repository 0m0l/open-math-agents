import OMAStatements.S_mo_481398
open OMA.S_mo_481398 PowerSeries

-- Power series over Q form a DVR, so I = span {X^n}; n = 0 contradicts coeff 0, and n at least 2 contradicts the binomial condition at i = 1, j = n-1.
theorem OMA.solution : type_of% @OMA.S_mo_481398.main := by
  refine ⟨fun I hI => or_iff_not_imp_left.2 fun h => ?_, fun H => H.non_abelian ⟨fun x y => sub_eq_zero.2 (mul_comm x y)⟩⟩
  obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h X_irreducible
  rcases n with _ | _ | n
  · simpa using hI.1 1 (by simp)
  · simp
  obtain ⟨m, g, h, u, v, mem, eq⟩ := hI.2 _ (Ideal.mem_span_singleton_self _) (n + 2)
  simp only [Ideal.mem_span_singleton, X_pow_dvd_iff] at mem
  have := eq 1 (by omega) (n + 1) (by omega)
  rw [Finset.sum_eq_zero fun k _ => by
    rw [Finset.sum_eq_zero fun a ha => by simp [(mem k).1 a (by simp at ha; omega)],
      Finset.sum_eq_zero fun b hb => by simp [(mem k).2 b (by simp at hb; omega)], add_zero]] at this
  simp [coeff_X_pow, add_comm] at this
  linarith
