import OMAStatements.S_mo_445016
import Mathlib

open MvPolynomial OMA.S_mo_445016 Finset

theorem pair (i j : Fin 5) (h : i < j) :
    (X i + X j) * (euler i m22 - euler j m22) =
      (X i - X j) * (2 * ((X i + X j) ^ 2 * (∑ k : Fin 5, X k ^ 2 - X i ^ 2 - X j ^ 2) : R)) := by
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | (simp [m22, euler, Fin.sum_univ_five, Finset.sum_filter, pderiv_X, Pi.single_apply]; ring)

theorem pd2 (i : Fin 5) : pderiv i (2 : R) = 0 := by
  simpa using (pderiv i).map_natCast 2

theorem sq4 : ∑ i : Fin 5, euler i (euler i m22) = 8 * m22 := by
  simp [m22, euler, Fin.sum_univ_five, Finset.sum_filter, pderiv_X, pd2]
  ring

noncomputable def Q : R := ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
  (X i + X j) ^ 2 * (∑ k : Fin 5, X k ^ 2 - X i ^ 2 - X j ^ 2)

theorem ham (α : ℚ) : hamiltonian α m22 = algebraMap R K (C (4 * α) * m22 + Q) := by
  have key : ∀ i j : Fin 5, i < j →
      algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) / algebraMap R K (X i - X j)
        = algebraMap R K (2 * ((X i + X j) ^ 2 * (∑ k : Fin 5, X k ^ 2 - X i ^ 2 - X j ^ 2) : R)) := by
    intro i j h
    have hne : algebraMap R K (X i - X j) ≠ 0 := by
      intro h0
      have := (IsFractionRing.injective R K) (by simpa using h0 : algebraMap R K (X i - X j) = algebraMap R K 0)
      have h2 := congrArg (MvPolynomial.eval (fun k => if k = i then (1 : ℚ) else 0)) this
      simp [h.ne'] at h2
    rw [pair i j h, map_mul, mul_div_cancel_left₀ _ hne]
  unfold hamiltonian
  rw [sq4]
  have e2 : ∀ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
        algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) / algebraMap R K (X i - X j)
      = ∑ j ∈ univ.filter (fun j => i < j),
        algebraMap R K (2 * ((X i + X j) ^ 2 * (∑ k : Fin 5, X k ^ 2 - X i ^ 2 - X j ^ 2) : R)) := by
    intro i
    apply Finset.sum_congr rfl
    intro j hj
    exact key i j (by simpa using hj)
  simp only [e2]
  have h1 : ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
        algebraMap R K (2 * ((X i + X j) ^ 2 * (∑ k : Fin 5, X k ^ 2 - X i ^ 2 - X j ^ 2) : R))
      = algebraMap R K (2 * Q) := by
    simp only [Q, ← map_sum, Finset.mul_sum]
  have hR : (C (α / 2) : R) * (8 * m22) + C (1 / 2) * (2 * Q) = C (4 * α) * m22 + Q := by
    have a1 : (C (α / 2) : R) * 8 = C (4 * α) := by
      rw [← map_ofNat C 8, ← C_mul]; congr 1; ring
    have a2 : (C (1 / 2 : ℚ) : R) * 2 = 1 := by
      rw [(map_ofNat C 2).symm, ← C_mul]; norm_num
    calc (C (α / 2) : R) * (8 * m22) + C (1 / 2) * (2 * Q) = ((C (α / 2) : R) * 8) * m22 + ((C (1 / 2 : ℚ) : R) * 2) * Q := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [h1, ← map_mul, ← map_add, hR]


noncomputable abbrev ev (a b c d e : ℕ) : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c, d, e]

theorem e211 : exponent211 = ev 2 1 1 0 0 := by
  ext i; fin_cases i <;> simp [exponent211, ev]

theorem hQ : Q = monomial (ev 0 0 0 2 2) (6 : ℚ) +
    monomial (ev 0 0 1 1 2) (2 : ℚ) +
    monomial (ev 0 0 1 2 1) (2 : ℚ) +
    monomial (ev 0 0 2 0 2) (6 : ℚ) +
    monomial (ev 0 0 2 1 1) (2 : ℚ) +
    monomial (ev 0 0 2 2 0) (6 : ℚ) +
    monomial (ev 0 1 0 1 2) (2 : ℚ) +
    monomial (ev 0 1 0 2 1) (2 : ℚ) +
    monomial (ev 0 1 1 0 2) (2 : ℚ) +
    monomial (ev 0 1 1 2 0) (2 : ℚ) +
    monomial (ev 0 1 2 0 1) (2 : ℚ) +
    monomial (ev 0 1 2 1 0) (2 : ℚ) +
    monomial (ev 0 2 0 0 2) (6 : ℚ) +
    monomial (ev 0 2 0 1 1) (2 : ℚ) +
    monomial (ev 0 2 0 2 0) (6 : ℚ) +
    monomial (ev 0 2 1 0 1) (2 : ℚ) +
    monomial (ev 0 2 1 1 0) (2 : ℚ) +
    monomial (ev 0 2 2 0 0) (6 : ℚ) +
    monomial (ev 1 0 0 1 2) (2 : ℚ) +
    monomial (ev 1 0 0 2 1) (2 : ℚ) +
    monomial (ev 1 0 1 0 2) (2 : ℚ) +
    monomial (ev 1 0 1 2 0) (2 : ℚ) +
    monomial (ev 1 0 2 0 1) (2 : ℚ) +
    monomial (ev 1 0 2 1 0) (2 : ℚ) +
    monomial (ev 1 1 0 0 2) (2 : ℚ) +
    monomial (ev 1 1 0 2 0) (2 : ℚ) +
    monomial (ev 1 1 2 0 0) (2 : ℚ) +
    monomial (ev 1 2 0 0 1) (2 : ℚ) +
    monomial (ev 1 2 0 1 0) (2 : ℚ) +
    monomial (ev 1 2 1 0 0) (2 : ℚ) +
    monomial (ev 2 0 0 0 2) (6 : ℚ) +
    monomial (ev 2 0 0 1 1) (2 : ℚ) +
    monomial (ev 2 0 0 2 0) (6 : ℚ) +
    monomial (ev 2 0 1 0 1) (2 : ℚ) +
    monomial (ev 2 0 1 1 0) (2 : ℚ) +
    monomial (ev 2 0 2 0 0) (6 : ℚ) +
    monomial (ev 2 1 0 0 1) (2 : ℚ) +
    monomial (ev 2 1 0 1 0) (2 : ℚ) +
    monomial (ev 2 1 1 0 0) (2 : ℚ) +
    monomial (ev 2 2 0 0 0) (6 : ℚ) := by
  simp [Q, Fin.sum_univ_five, Finset.sum_filter, monomial_eq, ev, Finsupp.prod_fintype, Fin.prod_univ_five]
  simp only [map_ofNat]
  ring

theorem hM : m22 = monomial (ev 0 0 0 2 2) (1 : ℚ) +
    monomial (ev 0 0 2 0 2) (1 : ℚ) +
    monomial (ev 0 0 2 2 0) (1 : ℚ) +
    monomial (ev 0 2 0 0 2) (1 : ℚ) +
    monomial (ev 0 2 0 2 0) (1 : ℚ) +
    monomial (ev 0 2 2 0 0) (1 : ℚ) +
    monomial (ev 2 0 0 0 2) (1 : ℚ) +
    monomial (ev 2 0 0 2 0) (1 : ℚ) +
    monomial (ev 2 0 2 0 0) (1 : ℚ) +
    monomial (ev 2 2 0 0 0) (1 : ℚ) := by
  simp [m22, Fin.sum_univ_five, Finset.sum_filter, monomial_eq, ev, Finsupp.prod_fintype, Fin.prod_univ_five]
  ring

theorem main_proof : ∀ α : ℚ, ∃ p : R, hamiltonian α m22 = algebraMap R K p ∧
    p.coeff exponent211 = 2 := by
  intro α
  refine ⟨C (4 * α) * m22 + Q, ham α, ?_⟩
  rw [hQ, hM, e211, coeff_add, coeff_C_mul]
  simp [coeff_add, coeff_monomial, ev, Finsupp.equivFunOnFinite.symm.injective.eq_iff]

theorem OMA.solution : type_of% @OMA.S_mo_445016.main := main_proof
