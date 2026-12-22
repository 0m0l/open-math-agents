import OMAReductions.R_oeis_a384955_R1_H1_R1

open Nat List Finsupp
-- Step oeis-a384955.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a384955.R1.H1.R1
-- Credit: @ajghergich
-- H2 := ∀ m : ℕ, (a m).factorization 2 +       (digits 2 (digits 10 m).sum).sum =     ((digits 10 m).map (fun d => (digits 2 d).sum)).sum

/-!
Kummer's digit-sum formula for the multinomial `(Σ dᵢ)! / Π dᵢ!`: by Legendre's formula
`(p - 1) v_p(n!) = n - s_p(n)` (Mathlib `sub_one_mul_padicValNat_factorial`) applied to the sum and,
by induction on the list, to the product of factorials, together with `v_p(S!) = v_p(Q) + v_p(Π dᵢ!)`.
-/

namespace KummerList

/-- Legendre's formula, rearranged: `(p - 1) v_p(n!) + s_p(n) = n`. -/
theorem legendre (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p - 1) * (n.factorial).factorization p + (p.digits n).sum = n := by
  have := Fact.mk hp
  rw [factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  have := digit_sum_le p n
  omega

theorem prod_ne_zero (ds : List ℕ) : (ds.map factorial).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [map_cons, prod_cons]
    exact mul_ne_zero (factorial_ne_zero d) ih

theorem prod_dvd (ds : List ℕ) : (ds.map factorial).prod ∣ (ds.sum).factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [map_cons, prod_cons, List.sum_cons]
    exact (mul_dvd_mul_left _ ih).trans (factorial_mul_factorial_dvd_factorial_add d _)

/-- The list version of Legendre's formula for the product of factorials. -/
theorem pl (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p - 1) * ((ds.map factorial).prod).factorization p
      + (ds.map (fun d => (p.digits d).sum)).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [map_cons, prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (factorial_ne_zero d) (prod_ne_zero ds), Finsupp.add_apply,
      mul_add]
    have h := legendre p hp d
    omega

/-- Kummer's digit-sum formula for the multinomial `(Σ dᵢ)! / Π dᵢ!`. -/
theorem kummer (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p - 1) * ((ds.sum).factorial / (ds.map factorial).prod).factorization p
      + (p.digits ds.sum).sum = (ds.map (fun d => (p.digits d).sum)).sum := by
  have hP := prod_ne_zero ds
  have hdvd := prod_dvd ds
  have hQ : (ds.sum).factorial / (ds.map factorial).prod ≠ 0 :=
    (div_pos (le_of_dvd (factorial_pos _) hdvd) (pos_of_ne_zero hP)).ne'
  have hmul : (ds.sum).factorial
      = (ds.sum).factorial / (ds.map factorial).prod * (ds.map factorial).prod :=
    (Nat.div_mul_cancel hdvd).symm
  have h1 := legendre p hp ds.sum
  have h2 := pl p hp ds
  rw [hmul, Nat.factorization_mul hQ hP, Finsupp.add_apply, mul_add] at h1
  omega

end KummerList

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1.H2 := by
  intro m
  have h := KummerList.kummer 2 prime_two (digits 10 m)
  simpa [OMA.S_oeis_a384955.a] using h
