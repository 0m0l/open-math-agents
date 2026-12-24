import OMAStatements.S_oeis_a249056

/-!
With `m = ⌊n/2⌋`, telescoping gives `a(n) (2n-m-1)! (2n)! = (2n-1)! (2n+m)!`. So `a` is
hypergeometric on each parity class:
* `2(3j+2) a(2j+2) = 5(2j+1)(5j+4)(5j+3) a(2j+1)`;
* `3(3j+4)(2j+3) a(2j+3) = 2(5j+7)(5j+6) a(2j+2)`.

Chaining three consecutive ratios expresses `a(n), …, a(n-1)` through `a(n-3)`. The recurrence then
reduces to a polynomial identity, checked by `linear_combination`. The case `n = 3` is a direct
computation.
-/

namespace OMA.P249056

open OMA.S_oeis_a249056 Finset

lemma prod_sub (N : ℕ) : ∀ k, k < N →
    (∏ i ∈ Icc 1 k, (N - i)) * (N - k - 1).factorial = (N - 1).factorial
  | 0, _ => by simp
  | k + 1, h => by
    rw [prod_Icc_succ_top (by omega), mul_assoc]
    have e : (N - (k + 1)) * (N - (k + 1) - 1).factorial = (N - k - 1).factorial := by
      rw [show N - (k + 1) - 1 = N - k - 2 by omega,
        show N - (k + 1) = N - k - 2 + 1 by omega,
        show N - k - 1 = N - k - 2 + 1 by omega, Nat.factorial_succ]
    rw [e]
    exact prod_sub N k (by omega)

lemma prod_add (N : ℕ) : ∀ k, (∏ i ∈ Icc 1 k, (N + i)) * N.factorial = (N + k).factorial
  | 0 => by simp
  | k + 1 => by
    rw [prod_Icc_succ_top (by omega), mul_right_comm, prod_add N k, ← add_assoc,
      Nat.factorial_succ]
    ring

lemma a_fact (n : ℕ) (hn : 1 ≤ n) :
    a n * ((2 * n - n / 2 - 1).factorial * (2 * n).factorial) =
      (2 * n - 1).factorial * (2 * n + n / 2).factorial := by
  unfold a
  rw [prod_mul_distrib]
  rw [mul_mul_mul_comm, prod_sub (2 * n) (n / 2) (by omega), prod_add]

lemma f_odd (j : ℕ) : (a (2 * j + 1) : ℤ) * ((3 * j + 1).factorial * (4 * j + 2).factorial) =
    (4 * j + 1).factorial * (5 * j + 2).factorial := by
  have h := a_fact (2 * j + 1) (by omega)
  rw [show 2 * (2 * j + 1) - (2 * j + 1) / 2 - 1 = 3 * j + 1 by omega,
    show 2 * (2 * j + 1) = 4 * j + 2 by omega, show 4 * j + 2 - 1 = 4 * j + 1 by omega,
    show 4 * j + 2 + (2 * j + 1) / 2 = 5 * j + 2 by omega] at h
  exact_mod_cast h

lemma f_even (j : ℕ) : (a (2 * j + 2) : ℤ) * ((3 * j + 2).factorial * (4 * j + 4).factorial) =
    (4 * j + 3).factorial * (5 * j + 5).factorial := by
  have h := a_fact (2 * j + 2) (by omega)
  rw [show 2 * (2 * j + 2) - (2 * j + 2) / 2 - 1 = 3 * j + 2 by omega,
    show 2 * (2 * j + 2) = 4 * j + 4 by omega, show 4 * j + 4 - 1 = 4 * j + 3 by omega,
    show 4 * j + 4 + (2 * j + 2) / 2 = 5 * j + 5 by omega] at h
  exact_mod_cast h

lemma fac1 (n : ℕ) : ((n + 1).factorial : ℤ) = ((n : ℤ) + 1) * n.factorial := by
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma fac2 (n : ℕ) : ((n + 2).factorial : ℤ) = ((n : ℤ) + 2) * ((n : ℤ) + 1) * n.factorial := by
  rw [show n + 2 = (n + 1) + 1 by ring, fac1, fac1]
  push_cast
  ring

lemma fac3 (n : ℕ) : ((n + 3).factorial : ℤ) =
    ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) * n.factorial := by
  rw [show n + 3 = (n + 2) + 1 by ring, fac1, fac2]
  push_cast
  ring

lemma R1 (j : ℕ) : 2 * (3 * (j : ℤ) + 2) * a (2 * j + 2) =
    5 * (2 * (j : ℤ) + 1) * (5 * j + 4) * (5 * j + 3) * a (2 * j + 1) := by
  have Fe := f_even j
  have Fo := f_odd j
  have e1 : ((3 * j + 2).factorial : ℤ) = (3 * (j : ℤ) + 2) * (3 * j + 1).factorial := by
    have := fac1 (3 * j + 1)
    rw [show 3 * j + 1 + 1 = 3 * j + 2 by ring] at this
    rw [this]; push_cast; ring
  have e2 : ((4 * j + 4).factorial : ℤ) = (4 * (j : ℤ) + 4) * (4 * j + 3) * (4 * j + 2).factorial := by
    have := fac2 (4 * j + 2)
    rw [show 4 * j + 2 + 2 = 4 * j + 4 by ring] at this
    rw [this]; push_cast; ring
  have e3 : ((4 * j + 3).factorial : ℤ) = (4 * (j : ℤ) + 3) * (4 * j + 2) * (4 * j + 1).factorial := by
    have := fac2 (4 * j + 1)
    rw [show 4 * j + 1 + 2 = 4 * j + 3 by ring] at this
    rw [this]; push_cast; ring
  have e4 : ((5 * j + 5).factorial : ℤ) =
      (5 * (j : ℤ) + 5) * (5 * j + 4) * (5 * j + 3) * (5 * j + 2).factorial := by
    have := fac3 (5 * j + 2)
    rw [show 5 * j + 2 + 3 = 5 * j + 5 by ring] at this
    rw [this]; push_cast; ring
  rw [e1, e2, e3, e4] at Fe
  have hX : (0 : ℤ) < 2 * (j + 1) * (4 * j + 3) * ((3 * j + 1).factorial * (4 * j + 2).factorial) := by
    positivity
  have h : (2 * (3 * (j : ℤ) + 2) * a (2 * j + 2) -
      5 * (2 * (j : ℤ) + 1) * (5 * j + 4) * (5 * j + 3) * a (2 * j + 1)) *
      (2 * (j + 1) * (4 * j + 3) * ((3 * j + 1).factorial * (4 * j + 2).factorial)) = 0 := by
    linear_combination Fe - (5 * (2 * (j : ℤ) + 1) * (5 * j + 4) * (5 * j + 3) * (2 * (j + 1)) *
      (4 * j + 3)) * Fo
  have := (mul_eq_zero.mp h).resolve_right hX.ne'
  linarith

lemma R2 (j : ℕ) : 3 * (3 * (j : ℤ) + 4) * (2 * j + 3) * a (2 * j + 3) =
    2 * (5 * (j : ℤ) + 7) * (5 * j + 6) * a (2 * j + 2) := by
  have Fo := f_odd (j + 1)
  have Fe := f_even j
  rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, show 3 * (j + 1) + 1 = 3 * j + 4 by ring,
    show 4 * (j + 1) + 2 = 4 * j + 6 by ring, show 4 * (j + 1) + 1 = 4 * j + 5 by ring,
    show 5 * (j + 1) + 2 = 5 * j + 7 by ring] at Fo
  have e1 : ((3 * j + 4).factorial : ℤ) = (3 * (j : ℤ) + 4) * (3 * j + 3) * (3 * j + 2).factorial := by
    have := fac2 (3 * j + 2)
    rw [show 3 * j + 2 + 2 = 3 * j + 4 by ring] at this
    rw [this]; push_cast; ring
  have e2 : ((4 * j + 6).factorial : ℤ) = (4 * (j : ℤ) + 6) * (4 * j + 5) * (4 * j + 4).factorial := by
    have := fac2 (4 * j + 4)
    rw [show 4 * j + 4 + 2 = 4 * j + 6 by ring] at this
    rw [this]; push_cast; ring
  have e3 : ((4 * j + 5).factorial : ℤ) = (4 * (j : ℤ) + 5) * (4 * j + 4) * (4 * j + 3).factorial := by
    have := fac2 (4 * j + 3)
    rw [show 4 * j + 3 + 2 = 4 * j + 5 by ring] at this
    rw [this]; push_cast; ring
  have e4 : ((5 * j + 7).factorial : ℤ) = (5 * (j : ℤ) + 7) * (5 * j + 6) * (5 * j + 5).factorial := by
    have := fac2 (5 * j + 5)
    rw [show 5 * j + 5 + 2 = 5 * j + 7 by ring] at this
    rw [this]; push_cast; ring
  rw [e1, e2, e3, e4] at Fo
  have hX : (0 : ℤ) < 2 * (j + 1) * (4 * j + 5) * ((3 * j + 2).factorial * (4 * j + 4).factorial) := by
    positivity
  have h : (3 * (3 * (j : ℤ) + 4) * (2 * j + 3) * a (2 * j + 3) -
      2 * (5 * (j : ℤ) + 7) * (5 * j + 6) * a (2 * j + 2)) *
      (2 * (j + 1) * (4 * j + 5) * ((3 * j + 2).factorial * (4 * j + 4).factorial)) = 0 := by
    linear_combination Fo - (2 * (5 * (j : ℤ) + 7) * (5 * j + 6) * (2 * (j + 1)) * (4 * j + 5)) * Fe
  have := (mul_eq_zero.mp h).resolve_right hX.ne'
  linarith

/-- The coefficients of the recurrence. -/
def C0 (N : ℤ) : ℤ := 36 * N * (3 * N - 1) * (3 * N - 2) *
  (879441252621897 * N ^ 2 - 3487718196355549 * N + 3398030540730836)
def C1 (N : ℤ) : ℤ := -(12 * (N - 1) *
  (17789803949566350 * N ^ 4 - 310811840802783855 * N ^ 3 + 977412572410742017 * N ^ 2
    - 1228202974684130738 * N + 638585163822021576))
def C2 (N : ℤ) : ℤ := -(15 * (N - 2) *
  (549650782888685625 * N ^ 6 - 2729474655610903750 * N ^ 5 + 4816600358041763875 * N ^ 4
    - 3395195710682405750 * N ^ 3 + 230889009555801948 * N ^ 2 + 1176562067066757228 * N
    - 715918902620114592))
def C3 (N : ℤ) : ℤ := 5 * (5 * N - 11) * (N - 3) * (5 * N - 14) * (5 * N - 13) * (5 * N - 12) *
  (1976644883285150 * N ^ 2 - 4064135701440945 * N + 2004921500186538)

lemma lhs_eq (n : ℕ) : recurrenceLHS n =
    C0 n * a n + C1 n * a (n - 1) + C2 n * a (n - 2) + C3 n * a (n - 3) := by
  unfold recurrenceLHS C0 C1 C2 C3
  ring

lemma combine (c₀ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ x₁ x₂ x₃ x₄ : ℤ)
    (hp : p₁ * p₂ * p₃ ≠ 0) (e₁ : p₁*x₁ = q₁*x₂) (e₂ : p₂*x₂ = q₂*x₃)
    (e₃ : p₃*x₃ = q₃*x₄)
    (h : c₀*q₁*q₂*q₃ + c₁*p₁*q₂*q₃ + c₂*p₁*p₂*q₃ + c₃*p₁*p₂*p₃ = 0) :
    c₀*x₁ + c₁*x₂ + c₂*x₃ + c₃*x₄ = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_right hp
  linear_combination (c₀*p₂*p₃)*e₁ + ((c₁*p₁+c₀*q₁)*p₃)*e₂
    + (c₂*p₁*p₂+(c₁*p₁+c₀*q₁)*q₂)*e₃ + x₄*h

lemma even_case (j : ℕ) : recurrenceLHS (2 * j + 4) = 0 := by
  rw [lhs_eq, show 2 * j + 4 - 1 = 2 * (j + 1) + 1 by omega,
    show 2 * j + 4 - 2 = 2 * j + 2 by omega, show 2 * j + 4 - 3 = 2 * j + 1 by omega,
    show 2 * j + 4 = 2 * (j + 1) + 2 by omega]
  have E1 := R1 (j + 1)
  have E2 := R2 j
  have E3 := R1 j
  rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at E1 ⊢
  push_cast at E1 E2 E3 ⊢
  set N : ℤ := 2 * ((j : ℤ) + 1) + 2
  set p1 : ℤ := 2 * (3 * ((j : ℤ) + 1) + 2)
  set q1 : ℤ := 5 * (2 * ((j : ℤ) + 1) + 1) * (5 * ((j : ℤ) + 1) + 4) * (5 * ((j : ℤ) + 1) + 3)
  set p2 : ℤ := 3 * (3 * (j : ℤ) + 4) * (2 * j + 3)
  set q2 : ℤ := 2 * (5 * (j : ℤ) + 7) * (5 * j + 6)
  set p3 : ℤ := 2 * (3 * (j : ℤ) + 2)
  set q3 : ℤ := 5 * (2 * (j : ℤ) + 1) * (5 * j + 4) * (5 * j + 3)
  have hp : p1 * p2 * p3 ≠ 0 := by positivity
  have poly : C0 N * q1 * q2 * q3 + C1 N * p1 * q2 * q3 + C2 N * p1 * p2 * q3 +
      C3 N * p1 * p2 * p3 = 0 := by
    simp only [C0, C1, C2, C3, N, p1, p2, p3, q1, q2, q3]
    ring
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp E1 E2 E3 poly

lemma odd_case (j : ℕ) : recurrenceLHS (2 * j + 5) = 0 := by
  rw [lhs_eq, show 2 * j + 5 - 1 = 2 * (j + 1) + 2 by omega,
    show 2 * j + 5 - 2 = 2 * j + 3 by omega, show 2 * j + 5 - 3 = 2 * j + 2 by omega,
    show 2 * j + 5 = 2 * (j + 1) + 3 by omega]
  have E1 := R2 (j + 1)
  have E2 := R1 (j + 1)
  have E3 := R2 j
  rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at E2
  push_cast at E1 E2 E3 ⊢
  set N : ℤ := 2 * ((j : ℤ) + 1) + 3
  set p1 : ℤ := 3 * (3 * ((j : ℤ) + 1) + 4) * (2 * ((j : ℤ) + 1) + 3)
  set q1 : ℤ := 2 * (5 * ((j : ℤ) + 1) + 7) * (5 * ((j : ℤ) + 1) + 6)
  set p2 : ℤ := 2 * (3 * ((j : ℤ) + 1) + 2)
  set q2 : ℤ := 5 * (2 * ((j : ℤ) + 1) + 1) * (5 * ((j : ℤ) + 1) + 4) * (5 * ((j : ℤ) + 1) + 3)
  set p3 : ℤ := 3 * (3 * (j : ℤ) + 4) * (2 * j + 3)
  set q3 : ℤ := 2 * (5 * (j : ℤ) + 7) * (5 * j + 6)
  have hp : p1 * p2 * p3 ≠ 0 := by positivity
  have poly : C0 N * q1 * q2 * q3 + C1 N * p1 * q2 * q3 + C2 N * p1 * p2 * q3 +
      C3 N * p1 * p2 * p3 = 0 := by
    simp only [C0, C1, C2, C3, N, p1, p2, p3, q1, q2, q3]
    ring
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp E1 E2 E3 poly

lemma base : recurrenceLHS 3 = 0 := by
  decide

end OMA.P249056

theorem OMA.solution : type_of% @OMA.S_oeis_a249056.main := by
  intro n hn
  obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, n = 3 ∨ n = 2 * j + 4 ∨ n = 2 * j + 5 :=
    ⟨(n - 4) / 2, by omega⟩
  · exact OMA.P249056.base
  · exact OMA.P249056.even_case j
  · exact OMA.P249056.odd_case j
