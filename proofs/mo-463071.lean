import OMAStatements.S_mo_463071

namespace OMA.S_mo_463071

theorem result : type_of% @OMA.S_mo_463071.main := by
  intro k _ p _ _
  classical
  have : CharP (TwoVariables k) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) k) p
  let e : ℕ → firstDeRhamBGa k := fun n =>
    ⟨Polynomial.X ^ (p ^ (n + 1)), by
      refine ⟨?_, ?_⟩
      · change cechDifferential k (Polynomial.X ^ (p ^ (n + 1))) = 0
        simp only [cechDifferential, LinearMap.add_apply, LinearMap.sub_apply,
          AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X]
        rw [add_pow_char_pow _ _ p (n + 1)]
        abel
      · change Polynomial.derivative (Polynomial.X ^ (p ^ (n + 1))) = 0
        have hp : (p : k) = 0 := CharP.cast_eq_zero k p
        have hcast : ((p ^ (n + 1) : ℕ) : k) = 0 := by
          rw [Nat.cast_pow, hp, zero_pow (Nat.succ_ne_zero n)]
        simp [Polynomial.derivative_X_pow, hcast]⟩
  have hinj : Function.Injective (fun n : ℕ => p ^ (n + 1)) := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    exact (pow_right_strictMono₀ hp).injective.comp Nat.succ_injective
  have hli := (Polynomial.basisMonomials k).linearIndependent.comp _ hinj
  have he : LinearIndependent k e := by
    apply LinearIndependent.of_comp (firstDeRhamBGa k).subtype
    simpa [Function.comp_def, e, Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial] using hli
  intro h
  have : FiniteDimensional k (firstDeRhamBGa k) := h
  have : Finite ℕ := he.finite
  exact not_finite ℕ

end OMA.S_mo_463071

theorem OMA.solution : type_of% @OMA.S_mo_463071.main := OMA.S_mo_463071.result
