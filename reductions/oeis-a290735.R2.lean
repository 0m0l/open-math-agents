import OMAStatements.S_oeis_a290735

-- Credit: @a458312
-- Source: https://oeis.org/A290735
-- Source: https://oeis.org/A291316
-- Source: https://georgeandrews1.github.io/pdf/320.pdf (Andrews, (1.5) and Theorem 2)
/-!
Reduction to two finite q-series identities and an integer counting problem.
There are proofs of the two identities by finite interpolation and by a
finite Gaussian-binomial identity, respectively. Neither needs analytic
convergence. The remaining estimate compares a signed count of subsets of
odd integers with the count of ordered triples of triangular numbers.
The coefficient extraction and the comparison with the original statement
are proved below. This reduction does not assert the remaining estimate.
-/

namespace OMA.R_oeis_a290735_R2
open PowerSeries Finset

/-- A coefficient form of the Bhargava-Adiga summation (two series). -/
def H1 : Prop :=
  ∀ n : ℕ, coeff n (((∏ i ∈ range (n+1), (1-(X : PowerSeries ℚ)^(2*i+2))) *
     (∏ i ∈ range (n+1), (1-(X : PowerSeries ℚ)^(2*i+1)))⁻¹) ^ 3) =
    coeff n (∑ j ∈ range (n+1), OMA.S_oeis_a290735.term j) +
    coeff n (∑ j ∈ range (n+1), ((X : PowerSeries ℚ)^(3*j+1) *
      (∏ i ∈ range j, (1-X^(2*i+1))) * (1-(X : PowerSeries ℚ)^(2*j+1))⁻¹))

/-- The finite-precision version of Gauss's triangular series. -/
def H2 : Prop :=
  ∀ n : ℕ, (X : PowerSeries ℚ)^(n+2) ∣
    ((∏ i ∈ range (n+1), (1-(X : PowerSeries ℚ)^(2*i+2))) *
     (∏ i ∈ range (n+1), (1-(X : PowerSeries ℚ)^(2*i+1)))⁻¹) - (∑ i ∈ range (n+2), (X : PowerSeries ℚ)^(i*(i+1)/2))

/-- An integer inequality. A subset contributes its parity sign if its odd
sum leaves a nonnegative multiple of 2j+1 after the shift by 3j+1. -/
def H3 : Prop :=
  ∀ n : ℕ, (∑ j ∈ range (n+1), ∑ S ∈ (range j).powerset,
      if 3*j+1 + (∑ i ∈ S, (2*i+1)) ≤ n ∧
        2*j+1 ∣ n - (3*j+1 + (∑ i ∈ S, (2*i+1))) then (-1:ℤ)^S.card else 0) <
    ((((range (n+2)) ×ˢ ((range (n+2)) ×ˢ (range (n+2)))).filter fun p =>
      n = p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2).card : ℤ)

lemma geometric_coeff {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n ((1 - (X : PowerSeries ℚ)^d)⁻¹) = if d ∣ n then 1 else 0 := by
  let f : PowerSeries ℚ := (1-X^d)⁻¹
  have he : f = 1 + X^d * f := by
    have hu : constantCoeff (1 - (X : PowerSeries ℚ)^d) ≠ 0 := by simp [hd.ne']
    have hh := PowerSeries.mul_inv_cancel _ hu
    change (1-X^d) * f = 1 at hh
    rwa [sub_mul,one_mul,sub_eq_iff_eq_add] at hh
  change coeff n f = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [he,map_add,coeff_one,coeff_X_pow_mul']
    by_cases hn : d ≤ n
    · have hiff : d ∣ n-d ↔ d ∣ n := by
        simpa only [Nat.sub_add_cancel hn] using (Nat.dvd_add_self_right (m := d) (n := n-d)).symm
      rw [if_pos hn,if_neg (by omega : n ≠ 0),zero_add,ih (n-d) (by omega)]
      simp only [hiff]
    · rw [if_neg hn,add_zero]
      by_cases h0 : n = 0
      · simp [h0]
      · simp [h0,Nat.not_dvd_of_pos_of_lt (by omega : 0 < n) (by omega : n < d)]

lemma expand_signed (j : ℕ) :
    (∏ i ∈ range j, (1 - (X : PowerSeries ℚ)^(2*i+1))) =
      ∑ S ∈ (range j).powerset, C ((-1 : ℚ)^S.card) * X^(∑ i ∈ S, (2*i+1)) := by
  simp only [sub_eq_add_neg,prod_one_add]
  apply sum_congr rfl
  intro S _
  simp only [map_pow,map_neg,map_one,← neg_one_mul (X^(_ : ℕ) : PowerSeries ℚ)]
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

lemma correction_coeff (n j : ℕ) :
    coeff (R := ℚ) n ((X : PowerSeries ℚ)^(3*j+1) *
      (∏ i ∈ range j, (1-X^(2*i+1))) * (1-(X : PowerSeries ℚ)^(2*j+1))⁻¹) =
      (((∑ S ∈ (range j).powerset,
        if 3*j+1 + (∑ i ∈ S, (2*i+1)) ≤ n ∧
          2*j+1 ∣ n - (3*j+1 + (∑ i ∈ S, (2*i+1))) then (-1:ℤ)^S.card else 0) : ℤ) : ℚ) := by
  rw [expand_signed,mul_sum,sum_mul,map_sum,Int.cast_sum]
  apply sum_congr rfl
  intro S _
  rw [mul_left_comm,← pow_add,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  simp only [geometric_coeff (by omega : 0 < 2*j+1),apply_ite Int.cast, Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero]
  split_ifs <;> simp_all

lemma cube_count (n : ℕ) :
    coeff n ((∑ i ∈ range (n+2), (X : PowerSeries ℚ)^(i*(i+1)/2))^3) =
      ((((range (n+2)) ×ˢ ((range (n+2)) ×ˢ (range (n+2)))).filter fun p =>
        n = p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2).card : ℚ) := by
  let r := range (n+2)
  let t (i : ℕ) := i*(i+1)/2
  have h : (∑ i ∈ r, (X : PowerSeries ℚ)^t i)^3 =
      ∑ p ∈ r ×ˢ (r ×ˢ r), X^(t p.1 + t p.2.1 + t p.2.2) := by
    rw [pow_succ,sq,sum_product]
    simp only [sum_mul, mul_sum, sum_product, pow_add]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    ring
  change coeff n ((∑ i ∈ r, (X : PowerSeries ℚ)^t i)^3) = _
  rw [h, map_sum]
  simp only [coeff_X_pow, sum_boole, r, t]
lemma formula (h1 : H1) (h2 : H2) (n : ℕ) :
    OMA.S_oeis_a290735.a n + (((∑ j ∈ range (n+1), ∑ S ∈ (range j).powerset,
      if 3*j+1 + (∑ i ∈ S, (2*i+1)) ≤ n ∧
        2*j+1 ∣ n - (3*j+1 + (∑ i ∈ S, (2*i+1))) then (-1:ℤ)^S.card else 0) : ℤ) : ℚ) = (((((range (n+2)) ×ˢ ((range (n+2)) ×ˢ (range (n+2)))).filter fun p =>
      n = p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2).card : ℤ) : ℚ) := by
  let R := ((∏ i ∈ range (n+1), (1-(X : PowerSeries ℚ)^(2*i+2))) *
     (∏ i ∈ range (n+1), (1-(X : PowerSeries ℚ)^(2*i+1)))⁻¹)
  let T := (∑ i ∈ range (n+2), (X : PowerSeries ℚ)^(i*(i+1)/2))
  have hh : (X : PowerSeries ℚ)^(n+2) ∣ R^3 - T^3 := by
    rw [show (3:ℕ)=2+1 by rfl, pow_succ R, pow_succ T,sq,sq]
    exact dvd_mul_sub_mul (dvd_mul_sub_mul (h2 n) (h2 n)) (h2 n)
  have he := X_pow_dvd_iff.mp hh n (by omega)
  rw [map_sub,sub_eq_zero] at he
  have ht := (h1 n).symm.trans (he.trans (cube_count n))
  rw [map_sum (coeff n) (fun j => ((X : PowerSeries ℚ)^(3*j+1) *
      (∏ i ∈ range j, (1-X^(2*i+1))) * (1-(X : PowerSeries ℚ)^(2*j+1))⁻¹))] at ht
  simp only [correction_coeff] at ht
  rw [Int.cast_sum, Int.cast_natCast]
  exact ht

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290735.main := by
  intro h1 h2 h3 n
  have h := formula h1 h2 n
  rw [eq_sub_iff_add_eq.mpr h]
  exact sub_pos.mpr (by exact_mod_cast h3 n)

end OMA.R_oeis_a290735_R2
