import OMAStatements.S_oeis_a005726

/-! Proof. `a n` is the coefficient of `y^(2n+1)` in `P^n`, `P = 1+y+y²+y³ = (1+y)(1+y²)`.
The coefficients `T m k` of `P^m` satisfy the Pascal-type rule from `P^(m+1) = P·P^m` and the
first-order relation from `P·(P^m)' = m·P'·P^m`. The recurrence is a fixed polynomial combination
of these (Zeilberger-style certificate), after clearing a nonzero factor. -/

namespace OMA.S_oeis_a005726
open Polynomial Finset

noncomputable def P : ℤ[X] := 1 + X + X^2 + X^3
noncomputable def T (m k : ℕ) : ℤ := (P^m).coeff k

lemma pas (m k : ℕ) : T (m+1) (k+3) = T m (k+3) + T m (k+2) + T m (k+1) + T m k := by
  unfold T
  rw [pow_succ', P]
  simp only [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_X_pow_mul]

lemma Rr (m k : ℕ) : ((k:ℤ)+4) * T m (k+4) + ((k:ℤ)+3) * T m (k+3) + ((k:ℤ)+2) * T m (k+2)
    + ((k:ℤ)+1) * T m (k+1) = (m:ℤ) * (T m (k+3) + 2 * T m (k+2) + 3 * T m (k+1)) := by
  have hd : P * derivative (P^m) = (m:ℤ[X]) * (derivative P * P^m) := by
    rcases m with _ | m
    · simp
    · rw [derivative_pow, Nat.add_sub_cancel, ← C_eq_natCast]; ring
  have hP : derivative P = 1 + 2 * X + 3 * X^2 := by
    simp [P]
  have h := congrArg (fun q => q.coeff (k+3)) hd
  rw [hP, ← C_eq_natCast, coeff_C_mul] at h
  unfold T
  have e1 : ∀ q : ℤ[X], (P * q).coeff (k+3) = q.coeff (k+3) + q.coeff (k+2) + q.coeff (k+1) + q.coeff k := by
    intro q
    rw [P]; simp only [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_X_pow_mul]
  have e2 : ∀ q : ℤ[X], ((1 + 2*X + 3*X^2) * q).coeff (k+3) = q.coeff (k+3) + 2 * q.coeff (k+2) + 3 * q.coeff (k+1) := by
    intro q
    simp only [add_mul, one_mul, coeff_add, mul_assoc]
    rw [show (2:ℤ[X]) = C 2 by simp, show (3:ℤ[X]) = C 3 by simp, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      show X^2 * q = q * X^2 by ring, show k + 3 = (k+1)+2 by ring, coeff_mul_X_pow]
  rw [e1, e2] at h
  simp only [coeff_derivative] at h
  push_cast at h
  linear_combination h

lemma aT (n : ℕ) : a n = T n (2*n+1) := by
  have hP : P^n = (1+X)^n * ∑ k ∈ range (n+1), (n.choose k : ℤ[X]) * X^(2*k) := by
    rw [show P = (1+X : ℤ[X])*(X^2+1) by unfold P; ring, mul_pow, add_pow (X^2 : ℤ[X]) 1 n]
    congr 1; exact Finset.sum_congr rfl (fun k _ => by rw [one_pow, mul_one, ← pow_mul]; ring)
  unfold T a
  rw [hP, mul_sum]
  simp only [finsetSum_coeff]
  have : ∀ k ∈ range (n+1), ((1+X)^n * ((n.choose k : ℤ[X]) * X^(2*k))).coeff (2*n+1)
      = ((n.choose (n-k) * n.choose (2*(n-k)+1) : ℕ) : ℤ) := by
    intro k hk
    have hk : k ≤ n := by simp at hk; omega
    rw [← C_eq_natCast, show (1+X)^n * (C (n.choose k : ℤ) * X^(2*k)) = C (n.choose k : ℤ) * ((1+X)^n * X^(2*k)) by ring,
      coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), coeff_one_add_X_pow, Nat.choose_symm hk,
      show 2*n+1-2*k = 2*(n-k)+1 by omega]
    push_cast; ring
  have hr := sum_range_reflect (fun j => ((n.choose j * n.choose (2*j+1) : ℕ) : ℤ)) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [sum_congr rfl this, hr]
  apply sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x _ hx
    simp at hx
    rw [Nat.choose_eq_zero_of_lt (n := n) (k := 2*x+1) (by omega)]; simp


end OMA.S_oeis_a005726

open OMA.S_oeis_a005726 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005726.main := by
  intro n hn
  intro m
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with h | h | h
  · subst h; simp only [m]; norm_num [a, Finset.sum_range_succ, Nat.choose]
  · subst h; simp only [m]; norm_num [a, Finset.sum_range_succ, Nat.choose]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  simp only [m, show N + 6 - 1 = N + 5 by omega, show N + 6 - 2 = N + 4 by omega,
    show N + 6 - 3 = N + 3 by omega, aT]
  have hD : (32*(N:ℤ)^4 + 560*(N:ℤ)^3 + 3640*(N:ℤ)^2 + 10420*(N:ℤ) + 11088 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp (?_ : (32*(N:ℤ)^4 + 560*(N:ℤ)^3 + 3640*(N:ℤ)^2 + 10420*(N:ℤ) + 11088 : ℤ) * _ = 0)).resolve_left hD
  have h0 := Rr (N+3) (2*N+0)
  have h1 := Rr (N+3) (2*N+1)
  have h2 := Rr (N+3) (2*N+2)
  have h3 := Rr (N+3) (2*N+3)
  have h4 := Rr (N+4) (2*N+0)
  have h5 := Rr (N+4) (2*N+1)
  have h6 := Rr (N+4) (2*N+2)
  have h7 := Rr (N+4) (2*N+3)
  have h8 := Rr (N+4) (2*N+4)
  have h9 := Rr (N+4) (2*N+5)
  have h10 := Rr (N+5) (2*N+0)
  have h11 := Rr (N+5) (2*N+1)
  have h12 := Rr (N+5) (2*N+2)
  have h13 := Rr (N+5) (2*N+3)
  have h14 := Rr (N+5) (2*N+4)
  have h15 := Rr (N+5) (2*N+5)
  have h16 := Rr (N+5) (2*N+6)
  have h17 := Rr (N+5) (2*N+7)
  have h18 := Rr (N+6) (2*N+3)
  have h19 := Rr (N+6) (2*N+4)
  have h20 := Rr (N+6) (2*N+5)
  have h21 := Rr (N+6) (2*N+6)
  have h22 := Rr (N+6) (2*N+7)
  have h23 := Rr (N+6) (2*N+8)
  have h24 := Rr (N+6) (2*N+9)
  have h25 := pas (N+3) (2*N+1)
  have h26 := pas (N+3) (2*N+2)
  have h27 := pas (N+3) (2*N+3)
  have h28 := pas (N+4) (2*N+1)
  have h29 := pas (N+4) (2*N+2)
  have h30 := pas (N+4) (2*N+3)
  have h31 := pas (N+5) (2*N+1)
  have h32 := pas (N+5) (2*N+2)
  have h33 := pas (N+5) (2*N+3)
  push_cast at *
  ring_nf at *
  linear_combination
    -16 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 11) * (13 * (N : ℤ) + 77) *
      (h0 + h1 - 3 * h26)
    - 32 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 11) * (13 * (N : ℤ) + 77) * h2
    - 64 * ((N : ℤ) + 4) * ((N : ℤ) + 4) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 11) * (13 * (N : ℤ) + 77) * h3
    - 24 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 11) * (26 * (N : ℤ) ^ 4 + 557 * (N : ℤ) ^ 3 + 4430 * (N : ℤ) ^ 2 + 15504 *
      (N : ℤ) + 20154) * h4
    - 4 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 11) * (104 * (N : ℤ) ^ 4 + 2306 * (N : ℤ) ^ 3 + 18929 * (N : ℤ) ^ 2 + 68247 *
      (N : ℤ) + 91314) * h5
    - 4 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 11) * (338 * (N : ℤ) ^ 3 + 5147 * (N : ℤ) ^ 2 + 25931 * (N : ℤ) + 43266) * h6
    - 8 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 11) * (26 * (N : ℤ) ^ 2 + 271 * (N : ℤ) + 699) * h7
    + 8 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 7) * (2 * (N : ℤ) + 11) * (26 * (N : ℤ) ^ 2 + 271 * (N : ℤ) + 699) *
      (h8 - 2 * h9)
    - ((N : ℤ) + 5) * ((N : ℤ) + 7) * (13 * (N : ℤ) + 64) * ((N : ℤ) ^ 3 + 33 * (N : ℤ) ^ 2 + 374 * (N : ℤ) + 1152) * (h10 - h18)
    - (13 * (N : ℤ) + 64) * (23 * (N : ℤ) ^ 5 + 650 * (N : ℤ) ^ 4 + 7323 * (N : ℤ) ^ 3 + 41296 * (N : ℤ) ^ 2 + 116764 *
      (N : ℤ) + 132384) * h11
    + ((N : ℤ) + 6) * (13 * (N : ℤ) + 64) * (5 * (N : ℤ) ^ 4 + 10 * (N : ℤ) ^ 3 - 755 * (N : ℤ) ^ 2 - 5644 * (N : ℤ) - 11256) * h12
    + (1001 * (N : ℤ) ^ 6 + 30096 * (N : ℤ) ^ 5 + 372539 * (N : ℤ) ^ 4 + 2427672 * (N : ℤ) ^ 3 + 8771972 *
      (N : ℤ) ^ 2 + 16632816 * (N : ℤ) + 12896064) * h13
    - 3 * ((N : ℤ) + 5) * ((N : ℤ) + 6) * (2 * (N : ℤ) + 7) * (143 * (N : ℤ) ^ 3 + 2277 * (N : ℤ) ^ 2 + 12028 *
      (N : ℤ) + 21072) * h14
    - 2 * ((N : ℤ) + 4) * ((N : ℤ) + 6) * (2 * (N : ℤ) + 7) * (143 * (N : ℤ) ^ 3 + 2277 * (N : ℤ) ^ 2 + 12028 *
      (N : ℤ) + 21072) * h15
    + 2 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 7) * (2 * (N : ℤ) + 9) * (143 * (N : ℤ) ^ 3 + 2277 * (N : ℤ) ^ 2 + 12028 *
      (N : ℤ) + 21072) * (h16 - 2 * h17)
    + (2 * (N : ℤ) + 7) * (13 * (N : ℤ) + 64) * (11 * (N : ℤ) ^ 4 + 264 * (N : ℤ) ^ 3 + 2335 * (N : ℤ) ^ 2 + 9078 *
      (N : ℤ) + 13152) * h19
    - 2 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 7) * (13 * (N : ℤ) + 64) * (7 * (N : ℤ) ^ 3 + 120 * (N : ℤ) ^ 2 + 659 *
      (N : ℤ) + 1158) * h20
    + 6 * ((N : ℤ) + 4) * ((N : ℤ) + 6) * ((N : ℤ) + 7) * (2 * (N : ℤ) + 7) * (2 * (N : ℤ) + 9) * (13 * (N : ℤ) + 64) * h21
    + 4 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 7) * (2 * (N : ℤ) + 7) * (2 * (N : ℤ) + 9) * (13 * (N : ℤ) + 64) * h22
    - 4 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 7) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 11) * (13 * (N : ℤ) + 64) *
      (h23 - 2 * h24)
    + 16 * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 8) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 11) * (13 *
      (N : ℤ) + 77) * h25
    - 64 * ((N : ℤ) + 3) * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 5) * (2 * (N : ℤ) + 9) * (2 * (N : ℤ) + 11) * (13 *
      (N : ℤ) + 77) * h27
    + 24 * ((N : ℤ) + 4) * ((N : ℤ) + 11) * (2 * (N : ℤ) + 11) * (26 * (N : ℤ) ^ 4 + 557 * (N : ℤ) ^ 3 + 4430 *
      (N : ℤ) ^ 2 + 15504 * (N : ℤ) + 20154) * h28
    - 4 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 11) * (52 * (N : ℤ) ^ 5 + 776 * (N : ℤ) ^ 4 + 1301 * (N : ℤ) ^ 3 - 31613 *
      (N : ℤ) ^ 2 - 187740 * (N : ℤ) - 308520) * h29
    - 8 * ((N : ℤ) + 4) * (2 * (N : ℤ) + 11) * (130 * (N : ℤ) ^ 5 + 3305 * (N : ℤ) ^ 4 + 32780 * (N : ℤ) ^ 3 + 158281 *
      (N : ℤ) ^ 2 + 370974 * (N : ℤ) + 335898) * h30
    + ((N : ℤ) + 5) * ((N : ℤ) + 7) * ((N : ℤ) + 14) * (13 * (N : ℤ) + 64) * ((N : ℤ) ^ 3 + 33 * (N : ℤ) ^ 2 + 374 *
      (N : ℤ) + 1152) * h31
    + 2 * (13 * (N : ℤ) + 64) * (11 * (N : ℤ) ^ 6 + 449 * (N : ℤ) ^ 5 + 7349 * (N : ℤ) ^ 4 + 62435 * (N : ℤ) ^ 3 + 292964 *
      (N : ℤ) ^ 2 + 724256 * (N : ℤ) + 739536) * h32
    - ((N : ℤ) + 6) * ((N : ℤ) + 7) * (13 * (N : ℤ) + 64) * (29 * (N : ℤ) ^ 4 + 562 * (N : ℤ) ^ 3 + 3559 *
      (N : ℤ) ^ 2 + 8474 * (N : ℤ) + 5376) * h33
