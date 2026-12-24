import OMAReductions.R_mo_490214_R1

-- Reduction mo-490214.R1.H1.R3 of step mo-490214.R1.H1
-- Credit: @Falcury

namespace OMA.R_mo_490214_R1_H1_R3

open Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1

/- A one-index test, after halving the degree. Only the smaller
polynomial in the triangular variable needs to be irreducible.
Substitution need not preserve irreducibility. -/

lemma at_nat (k : ℕ) (hk : 0 < k) (t : ℕ) :
    (faulhaber k).eval (t : ℚ) = ∑ i ∈ Finset.range (t+1), (i : ℚ)^k := by
  unfold faulhaber
  rw [eval_mul, eval_C, eval_sub, eval_C, eval_comp, eval_add, eval_X, eval_one,
    ← Nat.cast_succ, Polynomial.bernoulli_succ_eval,
    Polynomial.bernoulli_eval_one, ← OMA.R_mo_490214_R1.bernoulli_eq_bernoulli'_of_ne_one (by omega : k+1 ≠ 1)]
  rw [Nat.cast_succ, add_sub_cancel_left, inv_mul_cancel_left₀ (by positivity)]

lemma cube_nonzero : faulhaber 3 ≠ 0 := by
  rw [faulhaber_three]
  exact mul_ne_zero (by simp) (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (by intro h; simpa using congrArg (eval (0 : ℚ)) h)))

lemma small_formula (k : ℕ) (hk : 3 ≤ k) (odd : k % 2 = 1)
    (a : ℕ) (P : ℚ[X])
    (step : ∀ x : ℚ, (a : ℚ) * (x+1)^k =
      ((x+1)^2 * (x+2)^2 * P.eval (x+1) - x^2 * (x+1)^2 * P.eval x) / 4) :
    (a : ℚ[X]) * (faulhaber k / faulhaber 3) = P := by
  apply mul_left_cancel₀ cube_nonzero
  rw [mul_left_comm, EuclideanDomain.mul_div_cancel' cube_nonzero
    (faulhaber_three_dvd_of_odd hk odd)]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨t,rfl⟩
  change eval (t : ℚ) _ = eval (t : ℚ) _
  rw [eval_mul, eval_natCast, at_nat k (by omega), faulhaber_three]
  simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C]
  induction t with
  | zero => simp [zero_pow (show k ≠ 0 by omega)]
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linear_combination ih + step (t : ℚ)

lemma low (m n : ℕ) (hm : 3 < m) (hlt : m < n) (ho : m%2 = 1) (hn : n%2 = 1)
    (cap : n ≤ 9) :
    IsCoprime (faulhaber m / faulhaber 3) (faulhaber n / faulhaber 3) := by
  let T : ℚ[X] := X * (X+1)
  have f5 := small_formula 5 (by decide) (by decide) 3 (2*T-1)
    (fun x => by simp [T]; ring)
  have f7 := small_formula 7 (by decide) (by decide) 6 (3*T^2-4*T+2)
    (fun x => by simp [T]; ring)
  have f9 := small_formula 9 (by decide) (by decide) 5 ((T-1)*(2*T^2-3*T+3))
    (fun x => by simp [T]; ring)
  have bez (P Q A B : ℚ[X]) (d : ℕ) (hd : 0 < d) (eq : A*P+B*Q = d) :
      IsCoprime P Q := by
    refine ⟨C (d : ℚ)⁻¹ * A, C (d : ℚ)⁻¹ * B, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, eq, ← map_natCast C, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  rcases (show (m = 5 ∧ n = 7) ∨ (m = 5 ∧ n = 9) ∨ (m = 7 ∧ n = 9) by omega)
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply IsCoprime.of_mul_left_right (x := ((3 : ℕ) : ℚ[X]))
    apply IsCoprime.of_mul_right_right (y := ((6 : ℕ) : ℚ[X]))
    rw [f5, f7]
    exact bez _ _ (5-6*T) 4 3 (by decide) (by norm_num; ring)
  · apply IsCoprime.of_mul_left_right (x := ((3 : ℕ) : ℚ[X]))
    apply IsCoprime.of_mul_right_right (y := ((5 : ℕ) : ℚ[X]))
    rw [f5, f9]
    exact bez _ _ (2-2*T+T^2) (-1) 1 (by decide) (by norm_num; ring)
  · apply IsCoprime.of_mul_left_right (x := ((6 : ℕ) : ℚ[X]))
    apply IsCoprime.of_mul_right_right (y := ((5 : ℕ) : ℚ[X]))
    rw [f7, f9]
    exact bez _ _ (35-44*T+28*T^2) (17-42*T) 19 (by decide) (by norm_num; ring)

/-- Classical compression with the exact degree in the new variable. -/
def H1 : Prop := ∀ k : ℕ, 3 < k → k % 2 = 1 → ∃ Q : ℚ[X],
    Q.natDegree = (k-3)/2 ∧
    faulhaber k = faulhaber 3 * Q.comp (X * (X+1))

/-- A finite interpolation table for each single odd index. No pair
of indices or coprimality test occurs in this input. -/
def H2 : Prop := ∀ k : ℕ, 11 ≤ k → k % 2 = 1 → ∀ Q : ℚ[X],
    Q.natDegree = (k-3)/2 →
    (∀ t : ℕ, 1 ≤ t → t ≤ (k-3)/2+1 →
      (t : ℚ)^2 * (t+1 : ℚ)^2 * Q.eval ((t : ℚ)*(t+1)) =
        4 * ∑ i ∈ Finset.range (t+1), (i : ℚ)^k) →
    Irreducible Q

theorem main : H1 → H2 → OMA.R_mo_490214_R1.H1 := by
  intro compress test m n hm hlt ho hn
  by_cases cap : n ≤ 9
  · exact low m n hm hlt ho hn cap
  obtain ⟨P, dp, hp⟩ := compress m hm ho
  obtain ⟨Q, dq, hq⟩ := compress n (by omega) hn
  have ir : Irreducible Q := by
    apply test n (by omega) hn Q dq
    intro t _ _
    rw [← at_nat n (by omega), hq, faulhaber_three]
    simp only [eval_mul, eval_comp, eval_C, eval_pow, eval_X, eval_add, eval_one]
    ring
  have pn : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at dp
    omega
  have cop : IsCoprime P Q := by
    rcases ir.isCoprime_or_dvd P with h | h
    · exact h.symm
    · have := natDegree_le_of_dvd h pn
      omega
  have quotient (r A : ℚ[X]) (hr : r = faulhaber 3 * A) : r / faulhaber 3 = A := by
    apply mul_left_cancel₀ cube_nonzero
    rw [EuclideanDomain.mul_div_cancel' cube_nonzero (show faulhaber 3 ∣ r from ⟨A,hr⟩)]
    exact hr
  rw [quotient _ _ hp, quotient _ _ hq]
  obtain ⟨U,V,eq⟩ := cop
  refine ⟨U.comp (X*(X+1)), V.comp (X*(X+1)), ?_⟩
  rw [← mul_comp, ← mul_comp, ← add_comp, eq, one_comp]

end OMA.R_mo_490214_R1_H1_R3
