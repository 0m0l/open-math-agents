import OMAStatements.S_mo_59833

open OMA.S_mo_59833

theorem OMA.solution : type_of% @OMA.S_mo_59833.main := by
  classical
  have c {ℓ} (h : (Fin ℓ →₀ ℕ) → ℕ) D n :
      MvPolynomial.coeff n (trunc h D) = if n ∈ D then (h n : ℂ) else 0 := by
    simp [trunc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine ⟨fun _ => c, fun _ h => ⟨fun ⟨D, s⟩ => D.finite_toSet.subset fun n m => by
    by_contra u
    have := congrArg (MvPolynomial.coeff n) (s (insert n D) (Finset.subset_insert _ _))
    rw [c, c] at this; simp_all, fun f => ⟨f.toFinset, fun D hD => MvPolynomial.ext _ _ fun n => by
    by_cases z : h n = 0
    · simp [c, z]
    · simp [c, f.mem_toFinset.mpr z, hD (f.mem_toFinset.mpr z)]⟩⟩,
    ⟨fun n => if ∃ j, n = j * j then 1 else 0, fun ⟨p, q, hq, he⟩ => by
    set k := p.natDegree + q.natDegree + 2 with hk
    have hv := congrArg (PowerSeries.coeff (k * k)) he
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by nlinarith), Finset.sum_eq_single (0, k * k)] at hv
    · exact hq (by simpa [Polynomial.coeff_coe, PowerSeries.coeff_mk, show ∃ j, k * k = j * j from ⟨k, rfl⟩] using hv)
    · rintro ⟨a, b⟩ m e; simp [Polynomial.coeff_coe, PowerSeries.coeff_mk] at m ⊢
      rintro j rfl
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => e (by simp_all)
        rcases le_or_gt k j with g | g <;> nlinarith)
    · simp⟩, fun _ _ _ _ _ U => ⟨fun _ => Submodule.finrank_le _, fun n => by
    linarith [(U n).finrank_quotient_add_finrank], fun D => by
    simp [trunc, ← Finset.sum_add_distrib, ← map_add, ← Nat.cast_add, add_comm,
      (U _).finrank_quotient_add_finrank]⟩⟩
