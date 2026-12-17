import OMAStatements.S_mo_339869
import Mathlib

open MvPolynomial in
theorem OMA.S_mo_339869.noncomm (k : Type) [Field k] (p : ℕ) (hp2 : 2 ≤ p) :
    (X 0 + X 1 + C DualNumber.eps * X 0 * X 1 ^ p : MvPolynomial (Fin 3) (DualNumber k)) ≠
      X 1 + X 0 + C DualNumber.eps * X 1 * X 0 ^ p := by
  intro h
  have h2 := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 p)) h
  simp only [coeff_add, mul_assoc, coeff_C_mul, X_pow_eq_monomial, coeff_X'] at h2
  rw [show (X 0 : MvPolynomial (Fin 3) (DualNumber k)) = monomial (Finsupp.single 0 1) 1 from rfl,
    show (X 1 : MvPolynomial (Fin 3) (DualNumber k)) = monomial (Finsupp.single 1 1) 1 from rfl,
    monomial_mul, monomial_mul, coeff_monomial, coeff_monomial] at h2
  have hne1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 p := by
    intro h'; have := congrArg (fun f => f 1) h'; simp at this; omega
  have hne2 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 p := by
    intro h'; have := congrArg (fun f => f 0) h'; simp at this
  have hne3 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 p ≠
      Finsupp.single 0 1 + Finsupp.single 1 p := by
    intro h'; have := congrArg (fun f => f 0) h'; simp at this; omega
  simp [hne1, hne2, hne3] at h2
  simpa using congrArg TrivSqZeroExt.snd h2

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p _ _
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  haveI : CharP (DualNumber k) p :=
    charP_of_injective_algebraMap (algebraMap k (DualNumber k)).injective p
  haveI : CharP (MvPolynomial (Fin 3) (DualNumber k)) p := inferInstance
  have hee : (C DualNumber.eps : MvPolynomial (Fin 3) (DualNumber k)) * C DualNumber.eps = 0 := by
    rw [← C_mul, DualNumber.eps_mul_eps, C_0]
  have hep : (C DualNumber.eps : MvPolynomial (Fin 3) (DualNumber k)) ^ p = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [pow_add, sq, hee, mul_zero]
  have hp0 : (0 : MvPolynomial (Fin 3) (DualNumber k)) ^ p = 0 := zero_pow (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show X 0 + X 1 + C DualNumber.eps * X 0 * X 1 ^ p + X 2 +
        C DualNumber.eps * (X 0 + X 1 + C DualNumber.eps * X 0 * X 1 ^ p) * X 2 ^ p =
      X 0 + (X 1 + X 2 + C DualNumber.eps * X 1 * X 2 ^ p) +
        C DualNumber.eps * X 0 * (X 1 + X 2 + C DualNumber.eps * X 1 * X 2 ^ p) ^ p
    rw [add_pow_char, add_pow_char, mul_pow, mul_pow, hep]
    linear_combination (X 0 * X 1 ^ p * X 2 ^ p) * hee
  · show X 0 + 0 + C DualNumber.eps * X 0 * 0 ^ p = (X 0 : MvPolynomial (Fin 3) (DualNumber k))
    rw [hp0]; ring
  · show 0 + X 0 + C DualNumber.eps * 0 * X 0 ^ p = (X 0 : MvPolynomial (Fin 3) (DualNumber k))
    ring
  · exact OMA.S_mo_339869.noncomm k p hp2
