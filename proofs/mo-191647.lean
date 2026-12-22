import OMAStatements.S_mo_191647

namespace P191647

open OMA.S_mo_191647 MvPolynomial

theorem red_inl (p : P ℂ) :
    reduceCoeffs (MvPolynomial.map (TrivSqZeroExt.inlHom ℂ ℂ) p) = p := by
  unfold reduceCoeffs
  rw [MvPolynomial.map_map]
  have : ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom).comp (TrivSqZeroExt.inlHom ℂ ℂ) =
      RingHom.id ℂ := by
    ext x; simp
  rw [this, MvPolynomial.map_id]

theorem coeff_red (p : P D) (m : Fin 2 →₀ ℕ) :
    coeff m (reduceCoeffs p) = (coeff m p).fst := by
  unfold reduceCoeffs
  rw [MvPolynomial.coeff_map]
  rfl

theorem eps_factor (p : P D) (hp : reduceCoeffs p = 0) :
    ∃ q : P D, p = C DualNumber.eps * q := by
  have hc : ∀ m, coeff m p = DualNumber.eps * (TrivSqZeroExt.inl (coeff m p).snd : D) := by
    intro m
    have h0 : (coeff m p).fst = 0 := by rw [← coeff_red, hp, coeff_zero]
    apply TrivSqZeroExt.ext
    · simp [h0]
    · simp
  refine ⟨∑ m ∈ p.support, monomial m (TrivSqZeroExt.inl (coeff m p).snd : D), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.C_mul_monomial, ← hc m]

theorem main' : type_of% @OMA.S_mo_191647.main := by
  refine ⟨Module.Flat.trans D (P D) B, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨⟨MvPolynomial.map (TrivSqZeroExt.inlHom ℂ ℂ) z.re,
      MvPolynomial.map (TrivSqZeroExt.inlHom ℂ ℂ) z.im⟩, ?_⟩
    show (⟨reduceCoeffs _, reduceCoeffs _⟩ : A) = z
    rw [red_inl, red_inl]
  · apply le_antisymm
    · intro z hz
      rw [RingHom.mem_ker] at hz
      have hre : reduceCoeffs z.re = 0 := congrArg QuadraticAlgebra.re hz
      have him : reduceCoeffs z.im = 0 := congrArg QuadraticAlgebra.im hz
      obtain ⟨q1, hq1⟩ := eps_factor z.re hre
      obtain ⟨q2, hq2⟩ := eps_factor z.im him
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨q1, q2⟩, ?_⟩
      apply QuadraticAlgebra.ext
      · show q1 * C DualNumber.eps + parameter * q2 * 0 = z.re
        rw [hq1]; ring
      · show q1 * 0 + q2 * C DualNumber.eps + 0 * q2 * 0 = z.im
        rw [hq2]; ring
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      apply QuadraticAlgebra.ext
      · show reduceCoeffs (C DualNumber.eps) = 0
        unfold reduceCoeffs
        rw [MvPolynomial.map_C]
        simp
      · show reduceCoeffs 0 = 0
        exact map_zero _
  · rw [pow_two]
    apply QuadraticAlgebra.ext
    · show (0 : P D) * 0 + parameter * 1 * 1 = parameter
      ring
    · show (0 : P D) * 1 + 1 * 0 + 0 * 1 * 1 = 0
      ring
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    have := congrArg TrivSqZeroExt.snd h
    simp [pow_two, TrivSqZeroExt.snd_mul, hx, hy, hz] at this

end P191647

theorem OMA.solution : type_of% @OMA.S_mo_191647.main := P191647.main'
