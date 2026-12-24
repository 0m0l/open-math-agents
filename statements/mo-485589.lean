import Mathlib

/-!
# Cartier divisors on GIT quotients

Source: https://mathoverflow.net/questions/485589 (comment on the question replying to the author).
Credit: @yhay81

The question asks when the image of a `G`-invariant Cartier divisor `D` on `Y` in a GIT
quotient `X = Y // G` is `ℚ`-Cartier. A comment on the question gives the explicit
counterexample: let `G = 𝔾_m` act on `Y = 𝔸⁴ = Spec k[a, b, c, d]` by
`λ • (a, b, c, d) = (λ a, λ b, λ⁻¹ c, λ⁻¹ d)`, so the invariant subring is
`R = k[ac, ad, bc, bd] ≅ k[s, t, u, v] / ⟨sv - tu⟩`, and let `D = V(d)`. Then `D` is
`G`-invariant, yet its image `V(p)` in `X = Spec R` (where `p = R ∩ (d) = (ad, bd)`) is
a Weil divisor that is not `ℚ`-Cartier.

This file formalizes the counterexample over any field `k`:
1. `invariantSubring k := Algebra.adjoin k {ac, ad, bc, bd}` inside `MvPolynomial (Fin 4) k`
   consists precisely of the polynomials whose monomials all have `𝔾_m`-weight
   `(m 0 + m 1) - (m 2 + m 3) = 0`.
2. `k[s, t, u, v] / ⟨sv - tu⟩ ≃ₐ[k] invariantSubring k`.
3. The contraction `p = R ∩ (d)` equals `Ideal.span {ad, bd}`, is a nonzero prime ideal,
   and lies in the maximal ideal `m = (ac, ad, bc, bd)` of the origin.
4. For every `n ≥ 1`, the `n`-th symbolic power `p^{(n)} = R ∩ p^n R_p` is not principal
   in the local ring `Localization.AtPrime m` (so `n · V(p)` is not Cartier at the origin,
   hence `V(p)` is not `ℚ`-Cartier).

Not stated here: the general question asking for sufficient conditions (such as Proposition 4.2
of Knop-Kraft-Vust) under which the image of a `G`-invariant Cartier divisor is `ℚ`-Cartier.
-/

namespace OMA.S_mo_485589

open MvPolynomial

/-- The `𝔾_m`-invariant subring `k[ac, ad, bc, bd] ⊆ k[a, b, c, d]` under the action
`λ • (a, b, c, d) = (λ a, λ b, λ⁻¹ c, λ⁻¹ d)`. Here `0, 1, 2, 3` correspond to `a, b, c, d`. -/
noncomputable def invariantSubring (k : Type*) [Field k] : Subalgebra k (MvPolynomial (Fin 4) k) :=
  Algebra.adjoin k {X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}

/-- The prime ideal `p = R ∩ (d)` in `invariantSubring k`, defining the image of `V(d)`. -/
noncomputable def imagePrime (k : Type*) [Field k] : Ideal (invariantSubring k) :=
  Ideal.comap (invariantSubring k).val (Ideal.span {(X 3 : MvPolynomial (Fin 4) k)})

/-- Evaluation at the origin `(0, 0, 0, 0)` restricted to `invariantSubring k`. -/
noncomputable def evalOrigin (k : Type*) [Field k] : invariantSubring k →+* k :=
  (MvPolynomial.constantCoeff (R := k) (σ := Fin 4)).comp (invariantSubring k).val

/-- The maximal ideal `m = ker(evalOrigin)` of the origin in `invariantSubring k`. -/
noncomputable def originMaximal (k : Type*) [Field k] : Ideal (invariantSubring k) :=
  RingHom.ker (evalOrigin k)

instance instIsPrimeImagePrime (k : Type*) [Field k] : (imagePrime k).IsPrime := by
  let v : Fin 4 → MvPolynomial (Fin 4) k
    | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0
  let ev3 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k := MvPolynomial.aeval v
  have hev_coeff : ∀ (p : MvPolynomial (Fin 4) k) (u : Fin 4 →₀ ℕ),
      coeff u (ev3 p) = if u 3 = 0 then coeff u p else 0 := by
    intro p u
    induction p using MvPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, coeff_add, coeff_add, ha, hb]
      split_ifs <;> ring
    | monomial m c =>
      rw [aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
      simp only [Fin.prod_univ_four, v, algebraMap_eq]
      by_cases hm3 : m 3 = 0
      · have hmon : C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * (0 : MvPolynomial (Fin 4) k) ^ m 3) =
            monomial m c := by
          rw [hm3, pow_zero, mul_one, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
            monomial_mul, monomial_mul, C_mul_monomial, one_mul, one_mul, mul_one]
          exact congrArg (fun s => monomial s c) (by ext i; fin_cases i <;> simp [hm3])
        rw [hmon, coeff_monomial]
        by_cases hmu : m = u
        · subst hmu; simp [hm3]
        · simp [hmu]
      · simp only [zero_pow hm3, mul_zero, coeff_zero, coeff_monomial]
        split_ifs with hu hmu
        · subst hmu; exact absurd hu hm3
        · rfl
        · rfl
  have hker : Ideal.span {(X 3 : MvPolynomial (Fin 4) k)} = RingHom.ker ev3.toRingHom := by
    ext p
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    change X 3 ∣ p ↔ ev3 p = 0
    constructor
    · rintro ⟨q, rfl⟩; simp [ev3, v]
    · intro h0
      have hterm : ∀ m ∈ p.support, 1 ≤ m 3 := by
        intro m hm
        by_contra hlt
        have hm3 : m 3 = 0 := Nat.eq_zero_of_not_pos hlt
        have hc := hev_coeff p m
        rw [h0, coeff_zero, if_pos hm3] at hc
        exact (mem_support_iff.mp hm) hc.symm
      refine ⟨∑ m ∈ p.support, monomial (m - Finsupp.single 3 1) (p.coeff m), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (p.coeff m))
        (by ext i; fin_cases i <;> simp; exact (Nat.add_sub_of_le (hterm m hm)).symm)
  have : (Ideal.span {(X 3 : MvPolynomial (Fin 4) k)}).IsPrime := by
    rw [hker]; exact RingHom.ker_isPrime ev3.toRingHom
  exact Ideal.IsPrime.comap (invariantSubring k).val

instance instIsMaximalOriginMaximal (k : Type*) [Field k] : (originMaximal k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalOrigin k) fun c =>
    ⟨⟨C c, (invariantSubring k).algebraMap_mem c⟩, by simp [evalOrigin]⟩

/-- The `n`-th symbolic power `p^{(n)} = R ∩ p^n R_p` of `imagePrime k`. -/
noncomputable def symbolicPower (k : Type*) [Field k] (n : ℕ) : Ideal (invariantSubring k) :=
  Ideal.comap (algebraMap (invariantSubring k) (Localization.AtPrime (imagePrime k)))
    (Ideal.map (algebraMap (invariantSubring k) (Localization.AtPrime (imagePrime k)))
      (imagePrime k ^ n))

theorem main :
    ∀ {k : Type*} [Field k],
      (∀ f : MvPolynomial (Fin 4) k,
        f ∈ invariantSubring k ↔ ∀ m ∈ f.support, m 0 + m 1 = m 2 + m 3) ∧
      Nonempty ((MvPolynomial (Fin 4) k ⧸
          Ideal.span {(X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) k)}) ≃ₐ[k]
        invariantSubring k) ∧
      (imagePrime k).IsPrime ∧
      imagePrime k ≠ ⊥ ∧
      imagePrime k = Ideal.span
        { ⟨X 0 * X 3, Algebra.subset_adjoin (by simp)⟩,
          ⟨X 1 * X 3, Algebra.subset_adjoin (by simp)⟩ } ∧
      originMaximal k = Ideal.span
        { ⟨X 0 * X 2, Algebra.subset_adjoin (by simp)⟩,
          ⟨X 0 * X 3, Algebra.subset_adjoin (by simp)⟩,
          ⟨X 1 * X 2, Algebra.subset_adjoin (by simp)⟩,
          ⟨X 1 * X 3, Algebra.subset_adjoin (by simp)⟩ } ∧
      imagePrime k ≤ originMaximal k ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ (Ideal.map (algebraMap (invariantSubring k) (Localization.AtPrime (originMaximal k)))
            (symbolicPower k n)).IsPrincipal := by
  sorry

end OMA.S_mo_485589
