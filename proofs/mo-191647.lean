import OMAStatements.S_mo_191647

open OMA.S_mo_191647 MvPolynomial

namespace OMA.P_mo_191647

theorem reduce_surjective : Function.Surjective reduceCoeffs := by
  apply MvPolynomial.map_surjective
  intro c
  exact ⟨⟨c, 0⟩, rfl⟩

theorem eps_dvd_of_reduce_zero (p : P D) (h : reduceCoeffs p = 0) :
    C (σ := Fin 2) (DualNumber.eps : D) ∣ p := by
  have hc (m : Fin 2 →₀ ℕ) : (coeff m p).fst = 0 := by
    have hh := congrArg (coeff m) h
    change coeff m (MvPolynomial.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom p) =
      coeff m 0 at hh
    rw [coeff_map, coeff_zero] at hh
    exact hh
  refine ⟨∑ m ∈ p.support, monomial m (TrivSqZeroExt.inl (M := ℂ) (coeff m p).snd), ?_⟩
  calc
    p = ∑ m ∈ p.support, monomial m (coeff m p) := p.as_sum
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [C_mul_monomial]
      congr 1
      apply TrivSqZeroExt.ext
      · exact (hc m).trans (zero_mul _).symm
      · simp

end OMA.P_mo_191647

open OMA.P_mo_191647

theorem OMA.solution : type_of% @OMA.S_mo_191647.main := by
  refine ⟨Module.Flat.trans D (P D) B, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨r, hr⟩ := reduce_surjective a.re
    obtain ⟨i, hi⟩ := reduce_surjective a.im
    exact ⟨⟨r, i⟩, QuadraticAlgebra.ext hr hi⟩
  · apply le_antisymm
    · intro b hb
      have h := RingHom.mem_ker.mp hb
      have hr : reduceCoeffs b.re = 0 := congrArg QuadraticAlgebra.re h
      have hi : reduceCoeffs b.im = 0 := congrArg QuadraticAlgebra.im h
      apply Ideal.mem_span_singleton.mpr
      change algebraMap (P D) B (C DualNumber.eps) ∣ b
      exact QuadraticAlgebra.algebraMap_dvd_iff.mpr
        ⟨eps_dvd_of_reduce_zero _ hr, eps_dvd_of_reduce_zero _ hi⟩
    · apply Ideal.span_le.mpr
      intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      apply RingHom.mem_ker.mpr
      apply QuadraticAlgebra.ext
      · change reduceCoeffs (C DualNumber.eps) = 0
        change MvPolynomial.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
          (C DualNumber.eps) = 0
        rw [map_C]
        exact map_zero C
      · exact map_zero reduceCoeffs
  · simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    have hs := congrArg (fun t : D => t.snd) h
    rw [pow_two] at hs
    simpa [hx, hy, hz] using hs
