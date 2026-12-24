import OMAReductions.R_mo_458162_R1

-- Credit: @bigdegenenergy

namespace OMA.H1Aux_mo_458162

open MvPolynomial

/-- Pointwise scaling of exponents by `d`. -/
noncomputable def dil {n : ℕ} (d : Fin n → ℕ) (k : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => k i * d i)

lemma dil_apply {n : ℕ} (d : Fin n → ℕ) (k : Fin n →₀ ℕ) (i : Fin n) :
    dil d k i = k i * d i := by
  simp [dil]

lemma dil_injective {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    Function.Injective (dil d) := by
  intro k l h
  ext i
  have := congrArg (fun f : Fin n →₀ ℕ => f i) h
  simp only [dil_apply] at this
  exact Nat.eq_of_mul_eq_mul_right (hd i) this

lemma scale_monomial {n : ℕ} (c : Fin n → ℂ) (m : Fin n →₀ ℕ) (a : ℂ) :
    aeval (fun j => C (c j) * X j) (monomial m a : MvPolynomial (Fin n) ℂ) =
      monomial m (a * ∏ j, c j ^ m j) := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    MvPolynomial.algebraMap_eq]
  ring

lemma coeff_scale {n : ℕ} (c : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ)
    (m : Fin n →₀ ℕ) :
    coeff m (aeval (fun j => C (c j) * X j) q) = coeff m q * ∏ j, c j ^ m j := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [scale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, add_mul]

lemma expand_monomial {n : ℕ} (d : Fin n → ℕ) (u : Fin n →₀ ℕ) (a : ℂ) :
    aeval (fun i => X i ^ d i) (monomial u a : MvPolynomial (Fin n) ℂ) =
      monomial (dil d u) a := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [dil_apply, MvPolynomial.algebraMap_eq, ← pow_mul, mul_comm (d _)]

lemma coeff_expand {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (q : MvPolynomial (Fin n) ℂ) (k : Fin n →₀ ℕ) :
    coeff (dil d k) (aeval (fun i => X i ^ d i) q) = coeff k q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [expand_monomial, coeff_monomial, coeff_monomial]
    by_cases h : u = k
    · subst h; simp
    · have h' : dil d u ≠ dil d k := fun h2 => h (dil_injective d hd h2)
      simp [h, h']
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq]

end OMA.H1Aux_mo_458162

open MvPolynomial OMA.H1Aux_mo_458162 in
theorem OMA.solution : OMA.R_mo_458162_R1.H1 := by
  intro n G ⟨e, d, ζ, hdζ, hall, hgen⟩
  classical
  have hd : ∀ i, 0 < d i := fun i => (hdζ i).1
  let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun i => X i ^ d i
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    (e : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).comp ψ
  have hinj : Function.Injective φ := by
    intro p q hpq
    have h2 : ψ p = ψ q := e.injective hpq
    ext k
    rw [← coeff_expand d hd p k, ← coeff_expand d hd q k]
    exact congrArg (coeff (dil d k)) h2
  have hrange : φ.range = OMA.S_mo_458162.invariants n G := by
    ext p
    constructor
    · rintro ⟨r, rfl⟩
      change ∀ g ∈ G, g (φ r) = φ r
      intro g hg
      obtain ⟨a, ha⟩ := hall g hg
      have key : (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).comp φ = φ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [φ, ψ, AlgHom.comp_apply, aeval_X, map_pow]
        show g (e (X i)) ^ d i = e (X i) ^ d i
        have hz : (ζ i ^ a i) ^ d i = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, (hdζ i).2.pow_eq_one, one_pow]
        rw [ha i, mul_pow, ← map_pow, hz, map_one, one_mul]
      exact AlgHom.congr_fun key r
    · intro hp
      change ∀ g ∈ G, g p = p at hp
      have hq : ∀ i, ∀ m ∈ (e.symm p).support, d i ∣ m i := by
        intro i m hm
        obtain ⟨g, hg, hgi⟩ := hgen i
        have hfix : aeval (fun j => C (if j = i then ζ i else 1) * X j) (e.symm p) = e.symm p := by
          have hh : (e.symm : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).comp
              ((g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).comp
                (e : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)) =
              aeval (fun j => C (if j = i then ζ i else 1) * X j) := by
            apply MvPolynomial.algHom_ext
            intro j
            simp only [AlgHom.comp_apply, aeval_X]
            show e.symm (g (e (X j))) = _
            rw [hgi j, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
              AlgEquiv.symm_apply_apply]
          rw [← hh]
          simp [hp g hg]
        have hc := coeff_scale (fun j => if j = i then ζ i else 1) (e.symm p) m
        rw [hfix] at hc
        have hne : coeff m (e.symm p) ≠ 0 := mem_support_iff.mp hm
        have h1 : ∏ j, (if j = i then ζ i else 1) ^ m j = 1 := by
          have := mul_left_cancel₀ hne (hc.symm.trans (mul_one _).symm)
          exact this
        have h3 : ζ i ^ m i = 1 := by
          rw [← h1]
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        exact (hdζ i).2.dvd_of_pow_eq_one _ h3
      have hmem : e.symm p ∈ ψ.range := by
        simp only [ψ]
        rw [aeval_range]
        rw [(e.symm p).as_sum]
        refine Subalgebra.sum_mem _ fun m hm => ?_
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
        refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun i _ => ?_)
        · rw [← MvPolynomial.algebraMap_eq]
          exact Subalgebra.algebraMap_mem _ _
        · obtain ⟨k, hk⟩ := hq i m hm
          rw [hk, pow_mul]
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
      obtain ⟨r, hr⟩ := hmem
      refine ⟨r, ?_⟩
      change e (ψ r) = p
      have hr' : ψ r = e.symm p := hr
      rw [hr', AlgEquiv.apply_symm_apply]
  exact ⟨((AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)).symm⟩
