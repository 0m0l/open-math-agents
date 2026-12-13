import OMAReductions.R_Irrational_algebraicIndependent_e_pi_R1
import Mathlib

/-!
# Hermite–Lindemann Axis Elimination and Irreducible-Factor Reduction for `e`, `π`

`Irrational.algebraicIndependent_e_pi.R1.H2` asks that no nonzero integer exponential-polynomial
`∑ c i j * exp i * π ^ j` (normalized so that both axes carry a nonzero coefficient and some
nonconstant monomial is present) vanishes.

Packaging the coefficients into `P = ∑ c i j X₀ ^ i X₁ ^ j ∈ ℤ[X₀, X₁]`, this is the statement
`P(e, π) ≠ 0` for `P ≠ 0`. Since `ℤ[X₀, X₁]` is a unique factorization domain, `P` is a unit
times a product of primes, so a vanishing `P` forces some irreducible factor `Q` to vanish at
`(e, π)`. If `Q` does not involve `X₀` (resp. `X₁`), then `Q` is the image under renaming of a
nonzero one-variable integer polynomial having `π` (resp. `e`) as a root, contradicting the
classical transcendence theorems. Hence the open problem reduces to:
* `H1`: **Hermite's theorem**: `e` is transcendental over `ℚ`.
* `H2`: **Lindemann's theorem**: `π` is transcendental over `ℚ`.
* `H3`: **Irreducible genuinely-bivariate core**: no irreducible `Q ∈ ℤ[X₀, X₁]` in which both
  variables occur vanishes at `(e, π)`.
-/

namespace OMA.R_Irrational_algebraicIndependent_e_pi_R1_H2_R1

open MvPolynomial Finset

/-- Hermite's theorem: `e` is transcendental over `ℚ`. -/
def H1 : Prop := Transcendental ℚ (Real.exp 1)

/-- Lindemann's theorem: `π` is transcendental over `ℚ`. -/
def H2 : Prop := Transcendental ℚ Real.pi

/-- Irreducible genuinely-bivariate core: no irreducible integer polynomial in which both
variables occur vanishes at `(e, π)`. -/
def H3 : Prop :=
  ∀ Q : MvPolynomial (Fin 2) ℤ, Irreducible Q → (0 : Fin 2) ∈ Q.vars → (1 : Fin 2) ∈ Q.vars →
    aeval ![Real.exp 1, Real.pi] Q ≠ 0

theorem transcendental_int {x : ℝ} (h : Transcendental ℚ x) : Transcendental ℤ x :=
  fun ha => h (ha.extendScalars (RingHom.injective_int (algebraMap ℤ ℚ)))

/-- An integer polynomial in which one of the two variables does not occur cannot vanish at
`(e, π)`, by transcendence of the other coordinate. -/
theorem aeval_ne_zero_of_not_mem_vars (h1 : H1) (h2 : H2) (Q : MvPolynomial (Fin 2) ℤ)
    (hQ : Q ≠ 0) (k : Fin 2) (hk : k ∉ Q.vars) :
    aeval ![Real.exp 1, Real.pi] Q ≠ 0 := by
  have hk' : ∀ i ∈ Q.vars, i = 1 - k := by
    intro i hi
    have : i ≠ k := fun e => hk (e ▸ hi)
    fin_cases i <;> fin_cases k <;> simp_all
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range Q (fun _ : Unit => (1 - k : Fin 2))
    (fun _ _ _ => rfl) (fun i hi => ⟨(), (hk' i hi).symm⟩)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hq, map_zero])
  rw [← hq, aeval_rename]
  have ht : Transcendental ℤ (![Real.exp 1, Real.pi] (1 - k)) := by
    fin_cases k
    · exact transcendental_int h2
    · exact transcendental_int h1
  have hind : AlgebraicIndependent ℤ
      ((![Real.exp 1, Real.pi] : Fin 2 → ℝ) ∘ fun _ : Unit => (1 - k : Fin 2)) :=
    algebraicIndependent_unique_type_iff.mpr ht
  exact fun h => hq0 (algebraicIndependent_iff.mp hind q h)

/-- Every nonzero integer polynomial is nonvanishing at `(e, π)`, by unique factorization. -/
theorem aeval_ne_zero (h1 : H1) (h2 : H2) (h3 : H3) (P : MvPolynomial (Fin 2) ℤ) (hP : P ≠ 0) :
    aeval ![Real.exp 1, Real.pi] P ≠ 0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hP
  | h₂ x hx => exact (hx.map (aeval ![Real.exp 1, Real.pi])).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul]
    refine mul_ne_zero ?_ (ih ha)
    have hpi := hp.irreducible
    by_cases hk0 : (0 : Fin 2) ∈ p.vars
    · by_cases hk1 : (1 : Fin 2) ∈ p.vars
      · exact h3 p hpi hk0 hk1
      · exact aeval_ne_zero_of_not_mem_vars h1 h2 p hpi.ne_zero 1 hk1
    · exact aeval_ne_zero_of_not_mem_vars h1 h2 p hpi.ne_zero 0 hk0

theorem main : H1 → H2 → H3 → OMA.R_Irrational_algebraicIndependent_e_pi_R1.H2 := by
  intro h1 h2 h3 d c _ _ hC hsum
  obtain ⟨i0, j0, _, hc0⟩ := hC
  let m : Fin (d + 1) → Fin (d + 1) → (Fin 2 →₀ ℕ) := fun i j =>
    Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ)
  have hm : ∀ i j i' j', m i j = m i' j' → i = i' ∧ j = j' := by
    intro i j i' j' h
    have e0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
    have e1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
    simp only [m, Finsupp.add_apply, Finsupp.single_apply] at e0 e1
    simp only [Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, add_zero, zero_add] at e0 e1
    exact ⟨Fin.ext e0, Fin.ext e1⟩
  set P : MvPolynomial (Fin 2) ℤ := ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), monomial (m i j) (c i j)
    with hPdef
  have hcoeff : coeff (m i0 j0) P = c i0 j0 := by
    rw [hPdef, coeff_sum, Finset.sum_eq_single i0, coeff_sum, Finset.sum_eq_single j0]
    · rw [coeff_monomial, if_pos rfl]
    · intro j _ hj
      rw [coeff_monomial, if_neg (fun h => hj (hm _ _ _ _ h).2)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      rw [coeff_sum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [coeff_monomial, if_neg (fun h => hi (hm _ _ _ _ h).1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcoeff
    exact hc0 hcoeff.symm
  apply aeval_ne_zero h1 h2 h3 P hP0
  rw [← hsum, hPdef, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hexp : Real.exp (i : ℝ) = Real.exp 1 ^ (i : ℕ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [aeval_monomial, hexp]
  simp [m, Finsupp.prod_add_index, pow_add, pow_zero]
  ring

end OMA.R_Irrational_algebraicIndependent_e_pi_R1_H2_R1
