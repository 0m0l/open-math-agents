import OMAReductions.R_oeis_a174989_R1_H2_R1
import Mathlib

namespace OeisA174989H1Proof

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### 1. Exact finite Euler product for the Moebius-lcm double sum -/

private lemma primes64_eq :
    (Icc 1 64).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} := by
  decide

private lemma primes66_eq :
    (Icc 1 66).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} := by
  decide

private lemma coprime_prod_of_prime_not_mem {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ r ∈ S, r.Prime) (hpS : p ∉ S) :
    p.Coprime (∏ r ∈ S, r) := by
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  rw [hp.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨r, hrS, hpr⟩ := hdvd
  have hr : r.Prime := hS r hrS
  rcases (Nat.dvd_prime hr).mp hpr with h1 | hEq
  · exact hp.ne_one h1
  · exact hpS (hEq ▸ hrS)

private lemma divisors_prime_mul {p Q : ℕ} (hp : p.Prime) (hQ : Q ≠ 0) :
    (p * Q).divisors = Q.divisors ∪ Q.divisors.image (p * ·) := by
  have hpQ : p * Q ≠ 0 := mul_ne_zero hp.ne_zero hQ
  ext x
  simp only [Nat.mem_divisors, mem_union, mem_image, hpQ, hQ, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro hx
    by_cases hpx : p ∣ x
    · right
      obtain ⟨d, rfl⟩ := hpx
      exact ⟨d, (mul_dvd_mul_iff_left hp.ne_zero).mp hx, rfl⟩
    · left
      have hcopx : x.Coprime p := (hp.coprime_iff_not_dvd.mpr hpx).symm
      exact hcopx.dvd_of_dvd_mul_left hx
  · rintro (hx | ⟨d, hd, rfl⟩)
    · exact dvd_mul_of_dvd_right hx p
    · exact mul_dvd_mul_left p hd

private lemma disjoint_divisors_image_mul {p Q : ℕ} (hp : p.Prime)
    (hcop : p.Coprime Q) :
    Disjoint Q.divisors (Q.divisors.image (p * ·)) := by
  rw [disjoint_left]
  intro x hxQ hxIm
  obtain ⟨d, _, rfl⟩ := mem_image.mp hxIm
  have hpdQ : p ∣ Q := dvd_trans (dvd_mul_right p d) (Nat.mem_divisors.mp hxQ).1
  exact (hp.coprime_iff_not_dvd.mp hcop) hpdQ

private lemma lcm_mul_left_of_coprime {p d e : ℕ} (hd : p.Coprime d) (he : p.Coprime e) :
    Nat.lcm (p * d) e = p * Nat.lcm d e := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (mul_dvd_mul_left p (Nat.dvd_lcm_left d e))
      (dvd_mul_of_dvd_right (Nat.dvd_lcm_right d e) p)
  · have hcop : p.Coprime (Nat.lcm d e) :=
      (hd.mul_right he).coprime_dvd_right (Nat.lcm_dvd_mul d e)
    refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · exact dvd_trans (dvd_mul_right p d) (Nat.dvd_lcm_left (p * d) e)
    · exact Nat.lcm_dvd (dvd_trans (dvd_mul_left d p) (Nat.dvd_lcm_left (p * d) e))
        (Nat.dvd_lcm_right (p * d) e)

private lemma lcm_mul_right_of_coprime {p d e : ℕ} (hd : p.Coprime d) (he : p.Coprime e) :
    Nat.lcm d (p * e) = p * Nat.lcm d e := by
  rw [Nat.lcm_comm, lcm_mul_left_of_coprime he hd, Nat.lcm_comm]

private lemma lcm_mul_both (p d e : ℕ) :
    Nat.lcm (p * d) (p * e) = p * Nat.lcm d e := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (mul_dvd_mul_left p (Nat.dvd_lcm_left d e))
      (mul_dvd_mul_left p (Nat.dvd_lcm_right d e))
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have h1 : p ∣ Nat.lcm (p * d) (p * e) :=
        dvd_trans (dvd_mul_right p d) (Nat.dvd_lcm_left (p * d) (p * e))
      obtain ⟨m, hm⟩ := h1
      rw [hm]
      apply mul_dvd_mul_left p
      refine Nat.lcm_dvd ?_ ?_
      · exact (mul_dvd_mul_iff_left hp).mp (hm ▸ Nat.dvd_lcm_left (p * d) (p * e))
      · exact (mul_dvd_mul_iff_left hp).mp (hm ▸ Nat.dvd_lcm_right (p * d) (p * e))

private lemma euler_product_moebius_lcm (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) :
    (∑ d ∈ (∏ r ∈ S, r).divisors, ∑ e ∈ (∏ r ∈ S, r).divisors,
      (μ d : ℝ) * (μ e : ℝ) / (Nat.lcm d e : ℝ)) =
    ∏ r ∈ S, (1 - 1 / (r : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    let Q := ∏ r ∈ S, r
    have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (hS' r hr).ne_zero
    have hcopQ : p.Coprime Q := coprime_prod_of_prime_not_mem hp hS' hpS
    have hdiv : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (p * ·) :=
      divisors_prime_mul hp hQ
    have hdisj : Disjoint Q.divisors (Q.divisors.image (p * ·)) :=
      disjoint_divisors_image_mul hp hcopQ
    have hinj : Function.Injective (fun d : ℕ => p * d) := mul_right_injective₀ hp.ne_zero
    have hcop_div : ∀ d ∈ Q.divisors, p.Coprime d := fun d hd =>
      hcopQ.coprime_dvd_right (Nat.mem_divisors.mp hd).1
    have hmu_mul : ∀ d ∈ Q.divisors, (μ (p * d) : ℝ) = -(μ d : ℝ) := by
      intro d hd
      have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_div d hd)
      rw [hm, ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let F : ℕ → ℕ → ℝ := fun d e => (μ d : ℝ) * (μ e : ℝ) / (Nat.lcm d e : ℝ)
    have hblock_inner : ∀ d : ℕ, (∑ e ∈ (p * Q).divisors, F d e) =
        (∑ e ∈ Q.divisors, F d e) + (∑ e ∈ Q.divisors, F d (p * e)) := by
      intro d
      rw [hdiv, sum_union hdisj, sum_image (fun _ _ _ _ h => hinj h)]
    have hsplit : (∑ d ∈ (p * Q).divisors, ∑ e ∈ (p * Q).divisors, F d e) =
        (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F d e) +
        (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F d (p * e)) +
        (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F (p * d) e) +
        (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F (p * d) (p * e)) := by
      simp_rw [hblock_inner, sum_add_distrib]
      simp_rw [hdiv, sum_union hdisj, sum_image (fun _ _ _ _ h => hinj h)]
      ring
    have hB1 : (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F d (p * e)) =
        -(1 / (p : ℝ)) * (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F d e) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      dsimp only [F]
      rw [hmu_mul e he, lcm_mul_right_of_coprime (hcop_div d hd) (hcop_div e he)]
      push_cast
      field_simp [hpR]
    have hB2 : (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F (p * d) e) =
        -(1 / (p : ℝ)) * (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F d e) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      dsimp only [F]
      rw [hmu_mul d hd, lcm_mul_left_of_coprime (hcop_div d hd) (hcop_div e he)]
      push_cast
      field_simp [hpR]
    have hB3 : (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F (p * d) (p * e)) =
        (1 / (p : ℝ)) * (∑ d ∈ Q.divisors, ∑ e ∈ Q.divisors, F d e) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      dsimp only [F]
      rw [hmu_mul d hd, hmu_mul e he, lcm_mul_both]
      push_cast
      field_simp [hpR]
    rw [prod_insert hpS, prod_insert hpS]
    change (∑ d ∈ (p * Q).divisors, ∑ e ∈ (p * Q).divisors, F d e) =
      (1 - 1 / (p : ℝ)) * ∏ r ∈ S, (1 - 1 / (r : ℝ))
    rw [hsplit, hB1, hB2, hB3, ← ih hS']
    ring

/-! ### 2. Elementary log and exp bounds -/

private lemma poly8_le_exp {u : ℝ} (hu : 0 ≤ u) :
    (1 + u / 8 + (u / 8) ^ 2 / 2 + (u / 8) ^ 3 / 6) ^ 8 ≤ Real.exp u := by
  have hy : 0 ≤ u / 8 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hy 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, div_one, pow_one, zero_add] at hsum
  have hterm : 1 + u / 8 + (u / 8) ^ 2 / 2 + (u / 8) ^ 3 / 6 ≤ Real.exp (u / 8) := by
    have h6 : (1 : ℝ) * 1 * 2 * 3 = 6 := by norm_num
    have h2 : (1 : ℝ) * 1 * 2 = 2 := by norm_num
    linarith
  have hbase : 0 ≤ 1 + u / 8 + (u / 8) ^ 2 / 2 + (u / 8) ^ 3 / 6 := by positivity
  calc
    (1 + u / 8 + (u / 8) ^ 2 / 2 + (u / 8) ^ 3 / 6) ^ 8 ≤ (Real.exp (u / 8)) ^ 8 :=
      pow_le_pow_left₀ hbase hterm 8
    _ = Real.exp ((8 : ℕ) * (u / 8)) := (Real.exp_nat_mul (u / 8) 8).symm
    _ = Real.exp u := by congr 1; ring

private lemma log_le_of_poly8 {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (h : x ≤ (1 + u / 8 + (u / 8) ^ 2 / 2 + (u / 8) ^ 3 / 6) ^ 8) :
    Real.log x ≤ u :=
  (Real.log_le_iff_le_exp hx).mpr (h.trans (poly8_le_exp hu))

private lemma exp_le_inv_pow8 {x : ℝ} (hx : x < 8) :
    Real.exp x ≤ ((1 - x / 8)⁻¹) ^ 8 := by
  have hpos : 0 < 1 - x / 8 := by linarith
  have h1 : 1 - x / 8 ≤ Real.exp (-(x / 8)) := by
    have := Real.add_one_le_exp (-(x / 8))
    linarith
  have h2 : Real.exp (x / 8) ≤ (1 - x / 8)⁻¹ := by
    have hinv := inv_anti₀ hpos h1
    rw [Real.exp_neg, inv_inv] at hinv
    exact hinv
  calc
    Real.exp x = Real.exp ((8 : ℕ) * (x / 8)) := by congr 1; ring
    _ = (Real.exp (x / 8)) ^ 8 := Real.exp_nat_mul (x / 8) 8
    _ ≤ ((1 - x / 8)⁻¹) ^ 8 := pow_le_pow_left₀ (Real.exp_nonneg _) h2 8

private lemma log_le_three_fifths_sqrt {m : ℕ} (hm : 64 ≤ m) :
    Real.log (m : ℝ) ≤ (3 / 5 : ℝ) * Real.sqrt (m : ℝ) := by
  have hmR : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqpos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hsq8 : (8 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]
    exact Real.sqrt_le_sqrt hmR
  have hlogm : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
    rw [show (2 : ℝ) * Real.log (Real.sqrt (m : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (m : ℝ)) by
      norm_num, ← Real.log_pow, Real.sq_sqrt hmpos.le]
  have hsplit : Real.log (Real.sqrt (m : ℝ)) =
      Real.log (Real.sqrt (m : ℝ) / 4) + 2 * Real.log 2 := by
    rw [Real.log_div hsqpos.ne' (by norm_num)]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.sqrt (m : ℝ) / 4 by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

/-! ### 3. Prime-power tail bound sum_{p <= n} log(p)/(p*(p-1)) <= 8161/10000 -/

private lemma odd_sqrt_step {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ) / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ) + 1)) ≤
      1 / Real.sqrt (2 * (j : ℝ) - 1) - 1 / Real.sqrt (2 * (j : ℝ) + 1) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have ha_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hb_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
  have hsa : 0 < Real.sqrt (2 * (j : ℝ) - 1) := Real.sqrt_pos.mpr ha_pos
  have hsb : 0 < Real.sqrt (2 * (j : ℝ) + 1) := Real.sqrt_pos.mpr hb_pos
  have hprod_sq : Real.sqrt (2 * (j : ℝ) - 1) * Real.sqrt (2 * (j : ℝ) + 1) ≤ 2 * (j : ℝ) := by
    rw [← Real.sqrt_mul ha_pos.le]
    have hle : (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1) ≤ (2 * (j : ℝ)) ^ 2 := by nlinarith
    calc
      Real.sqrt ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))
          ≤ Real.sqrt ((2 * (j : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * (j : ℝ) := Real.sqrt_sq (by linarith)
  have hden : Real.sqrt (2 * (j : ℝ) - 1) *
      (Real.sqrt (2 * (j : ℝ) - 1) + Real.sqrt (2 * (j : ℝ) + 1)) ≤ 4 * (j : ℝ) := by
    have hsq : Real.sqrt (2 * (j : ℝ) - 1) * Real.sqrt (2 * (j : ℝ) - 1) = 2 * (j : ℝ) - 1 :=
      Real.mul_self_sqrt ha_pos.le
    nlinarith
  have hdiff : 1 / Real.sqrt (2 * (j : ℝ) - 1) - 1 / Real.sqrt (2 * (j : ℝ) + 1) =
      2 / (Real.sqrt (2 * (j : ℝ) - 1) * Real.sqrt (2 * (j : ℝ) + 1) *
        (Real.sqrt (2 * (j : ℝ) - 1) + Real.sqrt (2 * (j : ℝ) + 1))) := by
    have hsqa : Real.sqrt (2 * (j : ℝ) - 1) ^ 2 = 2 * (j : ℝ) - 1 := Real.sq_sqrt ha_pos.le
    have hsqb : Real.sqrt (2 * (j : ℝ) + 1) ^ 2 = 2 * (j : ℝ) + 1 := Real.sq_sqrt hb_pos.le
    have hsum_pos : 0 < Real.sqrt (2 * (j : ℝ) - 1) + Real.sqrt (2 * (j : ℝ) + 1) := by positivity
    field_simp [hsa.ne', hsb.ne', hsum_pos.ne']
    nlinarith
  rw [hdiff]
  have hdenom_pos : 0 < Real.sqrt (2 * (j : ℝ) - 1) * Real.sqrt (2 * (j : ℝ) + 1) *
      (Real.sqrt (2 * (j : ℝ) - 1) + Real.sqrt (2 * (j : ℝ) + 1)) := by positivity
  rw [div_le_div_iff₀ (by positivity) hdenom_pos]
  nlinarith [hsb]

private lemma sum_Ico_odd_sqrt_le (M : ℕ) (hM : 33 ≤ M) :
    (∑ j ∈ Ico 33 M, (1 : ℝ) / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ) + 1))) ≤ 1 / 8 := by
  have htel : ∀ N : ℕ, 33 ≤ N →
      (∑ j ∈ Ico 33 N, (1 / Real.sqrt (2 * (j : ℝ) - 1) - 1 / Real.sqrt (2 * (j : ℝ) + 1))) =
        1 / Real.sqrt 65 - 1 / Real.sqrt (2 * (N : ℝ) - 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty]
      norm_num
    | succ N hN ih =>
      rw [sum_Ico_succ_top hN, ih]
      have hcast : 2 * ((N + 1 : ℕ) : ℝ) - 1 = 2 * (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      ring
  calc
    (∑ j ∈ Ico 33 M, (1 : ℝ) / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ) + 1)))
        ≤ ∑ j ∈ Ico 33 M,
            (1 / Real.sqrt (2 * (j : ℝ) - 1) - 1 / Real.sqrt (2 * (j : ℝ) + 1)) := by
          refine sum_le_sum fun j hj => odd_sqrt_step (by have := (mem_Ico.mp hj).1; omega)
    _ = 1 / Real.sqrt 65 - 1 / Real.sqrt (2 * (M : ℝ) - 1) := htel M hM
    _ ≤ 1 / Real.sqrt 65 := by
          have : 0 ≤ 1 / Real.sqrt (2 * (M : ℝ) - 1) := by positivity
          linarith
    _ ≤ 1 / 8 := by
          have h8 : (8 : ℝ) ≤ Real.sqrt 65 := by
            rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]
            exact Real.sqrt_le_sqrt (by norm_num)
          exact one_div_le_one_div_of_le (by norm_num) h8

private lemma log_p2 : Real.log 2 ≤ 347 / 500 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p3 : Real.log 3 ≤ 1099 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p5 : Real.log 5 ≤ 161 / 100 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p7 : Real.log 7 ≤ 1947 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p11 : Real.log 11 ≤ 2401 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p13 : Real.log 13 ≤ 321 / 125 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p17 : Real.log 17 ≤ 1419 / 500 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p19 : Real.log 19 ≤ 59 / 20 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p23 : Real.log 23 ≤ 1571 / 500 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p29 : Real.log 29 ≤ 27 / 8 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p31 : Real.log 31 ≤ 3443 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p37 : Real.log 37 ≤ 3621 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p41 : Real.log 41 ≤ 149 / 40 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p43 : Real.log 43 ≤ 3773 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p47 : Real.log 47 ≤ 3863 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p53 : Real.log 53 ≤ 797 / 200 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p59 : Real.log 59 ≤ 4093 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_p61 : Real.log 61 ≤ 4127 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)
private lemma log_three_halves : Real.log (3 / 2 : ℝ) ≤ 406 / 1000 :=
  log_le_of_poly8 (by norm_num) (by norm_num) (by norm_num)

private lemma head_cpp_le :
    (∑ p ∈ (Icc 1 66).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 7411 / 10000 := by
  rw [primes66_eq]
  norm_num [sum_insert, sum_singleton]
  linarith [log_p2, log_p3, log_p5, log_p7, log_p11, log_p13, log_p17, log_p19, log_p23,
    log_p29, log_p31, log_p37, log_p41, log_p43, log_p47, log_p53, log_p59, log_p61]

private lemma S64_le :
    (∑ p ∈ (Icc 1 64).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤ 29865 / 10000 := by
  rw [primes64_eq]
  norm_num [sum_insert, sum_singleton]
  linarith [log_p2, log_p3, log_p5, log_p7, log_p11, log_p13, log_p17, log_p19, log_p23,
    log_p29, log_p31, log_p37, log_p41, log_p43, log_p47, log_p53, log_p59, log_p61]

private lemma prod64_eq :
    (∏ p ∈ (Icc 1 64).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ 1316 / 10000 := by
  rw [primes64_eq]
  norm_num [prod_insert, prod_singleton]

private lemma sum_log_div_p_pred_le (n : ℕ) :
    (∑ p ∈ (Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8161 / 10000 := by
  let g : ℕ → ℝ := fun p => Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  have hg_nonneg : ∀ p, 2 ≤ p → 0 ≤ g p := by
    intro p hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog (by nlinarith)
  let P := (Icc 1 n).filter Nat.Prime
  let P1 := P.filter (· ≤ 66)
  let P2 := P.filter (fun p => ¬ p ≤ 66)
  have hsplit : ∑ p ∈ P, g p = (∑ p ∈ P1, g p) + (∑ p ∈ P2, g p) :=
    (sum_filter_add_sum_filter_not P (· ≤ 66) g).symm
  have hP1 : ∑ p ∈ P1, g p ≤ 7411 / 10000 := by
    calc
      ∑ p ∈ P1, g p ≤ ∑ p ∈ (Icc 1 66).filter Nat.Prime, g p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          simp only [P1, P, mem_filter, mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
        · intro p hp _
          exact hg_nonneg p (mem_filter.mp hp).2.two_le
      _ ≤ 7411 / 10000 := head_cpp_le
  have hP2 : ∑ p ∈ P2, g p ≤ 3 / 40 := by
    let M := max 33 (n + 1)
    have hsub : P2 ⊆ (Ico 33 M).image (fun j => 2 * j + 1) := by
      intro p hp
      simp only [P2, P, mem_filter, mem_Icc, not_le] at hp
      have hpPrime : p.Prime := hp.1.2
      have hpOdd : Odd p := hpPrime.odd_of_ne_two (by omega)
      obtain ⟨j, rfl⟩ := hpOdd
      refine mem_image.mpr ⟨j, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    calc
      ∑ p ∈ P2, g p ≤ ∑ p ∈ (Ico 33 M).image (fun j => 2 * j + 1), g p := by
        refine sum_le_sum_of_subset_of_nonneg hsub ?_
        intro p hp _
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
        have hj33 := (mem_Ico.mp hj).1
        exact hg_nonneg (2 * j + 1) (by omega)
      _ = ∑ j ∈ Ico 33 M, g (2 * j + 1) := by
        rw [sum_image (fun a _ b _ h => by omega)]
      _ ≤ ∑ j ∈ Ico 33 M,
            ((3 / 5 : ℝ) * (1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ) + 1)))) := by
        refine sum_le_sum fun j hj => ?_
        have hj33 : 33 ≤ j := (mem_Ico.mp hj).1
        have hm64 : 64 ≤ 2 * j + 1 := by omega
        have hlog := log_le_three_fifths_sqrt hm64
        have hjR : (33 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj33
        have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
        have hsqpos : (0 : ℝ) < Real.sqrt (2 * (j : ℝ) + 1) := Real.sqrt_pos.mpr hpos
        have hden : ((2 * j + 1 : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) - 1) =
            (2 * (j : ℝ) + 1) * (2 * (j : ℝ)) := by push_cast; ring
        have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
        dsimp only [g]
        rw [hden]
        calc
          Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ)))
              ≤ ((3 / 5 : ℝ) * Real.sqrt ((2 * j + 1 : ℕ) : ℝ)) /
                  ((2 * (j : ℝ) + 1) * (2 * (j : ℝ))) := by
                exact div_le_div_of_nonneg_right hlog (by positivity)
          _ = (3 / 5 : ℝ) * (1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ) + 1))) := by
                rw [hcast]
                have hsq2 : Real.sqrt (2 * (j : ℝ) + 1) ^ 2 = 2 * (j : ℝ) + 1 :=
                  Real.sq_sqrt hpos.le
                field_simp [hsqpos.ne', (show (2 * (j : ℝ)) ≠ 0 by linarith)]
                nlinarith
      _ = (3 / 5 : ℝ) * ∑ j ∈ Ico 33 M, (1 : ℝ) / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ) + 1)) := by
        rw [← mul_sum]
      _ ≤ (3 / 5 : ℝ) * (1 / 8) :=
        mul_le_mul_of_nonneg_left (sum_Ico_odd_sqrt_le M (le_max_left _ _)) (by norm_num)
      _ = 3 / 40 := by norm_num
  rw [hsplit]
  linarith

/-! ### 4. Elementary Mertens first theorem -/

private noncomputable def S (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ n hn ih =>
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hstep : Real.log (((n + 1).factorial : ℕ) : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hfac.ne']
    rw [hstep]
    have hlog_ratio : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
      have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [(show (n : ℝ) ≠ 0 by linarith)]; ring
      linarith
    have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
      rw [← Real.log_div (by positivity) (by linarith)]
      calc
        (n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ratio (by linarith)
        _ = 1 := by field_simp [(show (n : ℝ) ≠ 0 by linarith)]
    push_cast at hmul ⊢
    linarith

private lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hle : (n.factorial : ℝ) ≤ ((n : ℝ) ^ n) := by
    exact_mod_cast Nat.factorial_le_pow n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac hle
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma primeFactors_factorial (n : ℕ) :
    n.factorial.primeFactors = (Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true,
    mem_filter, mem_Icc]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hpn⟩

private lemma log_factorial_eq_sum_padicVal (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, (p : ℝ) ^ (n.factorial.factorization p) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm
  rw [hprod, Real.log_prod]
  · rw [primeFactors_factorial]
    refine sum_congr rfl fun p hp => ?_
    have hpPrime : p.Prime := (mem_filter.mp hp).2
    rw [Real.log_pow, Nat.factorization_def _ hpPrime]
  · intro p hp
    have hpPrime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpPrime.ne_zero)

private lemma geom_tail_le {p b : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ Ico 2 b, (1 : ℝ) / (p : ℝ) ^ i) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hb : 2 ≤ b
  · have hmul : ((p : ℝ) - 1) * (∑ i ∈ Ico 2 b, (1 : ℝ) / (p : ℝ) ^ i) =
        1 / (p : ℝ) - 1 / (p : ℝ) ^ (b - 1) := by
      induction b, hb using Nat.le_induction with
      | base =>
        simp
      | succ b hb ih =>
        rw [sum_Ico_succ_top hb, mul_add, ih]
        have hb1 : b - 1 + 1 = b := by omega
        have hpow : (p : ℝ) ^ b = (p : ℝ) ^ (b - 1) * (p : ℝ) := by
          rw [← pow_succ, hb1]
        have hne : (p : ℝ) ^ (b - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
        rw [show b + 1 - 1 = b by omega, hpow]
        field_simp [hp_pos.ne', hne]
        ring
    have hnonneg : 0 ≤ 1 / (p : ℝ) ^ (b - 1) := by positivity
    have hle : ((p : ℝ) - 1) * (∑ i ∈ Ico 2 b, (1 : ℝ) / (p : ℝ) ^ i) ≤ 1 / (p : ℝ) := by
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h2 : (∑ i ∈ Ico 2 b, (1 : ℝ) / (p : ℝ) ^ i) * ((p : ℝ) * ((p : ℝ) - 1)) =
        (p : ℝ) * (((p : ℝ) - 1) * (∑ i ∈ Ico 2 b, (1 : ℝ) / (p : ℝ) ^ i)) := by ring
    rw [h2]
    calc
      (p : ℝ) * (((p : ℝ) - 1) * (∑ i ∈ Ico 2 b, (1 : ℝ) / (p : ℝ) ^ i))
          ≤ (p : ℝ) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hle hp_pos.le
      _ = 1 := by field_simp [hp_pos.ne']
  · have hemp : Ico 2 b = ∅ := Ico_eq_empty (by omega)
    rw [hemp, sum_empty]
    positivity

private lemma mertens1_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 18161 / 10000 ≤ S n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) ≤
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hpPrime : p.Prime := (mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hpPrime⟩
    have hpad := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1)
      (Nat.lt_succ_self (Nat.log p n))
    have hp_le_n : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hlog_pos : 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hpPrime.one_lt (by simpa using hp_le_n)
    have hcast : (padicValNat p n.factorial : ℝ) =
        ∑ i ∈ Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) := by
      rw [hpad]; push_cast; rfl
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
    have hdiv_le : ∀ i : ℕ, ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ i := by
      intro i
      have hpos : (0 : ℝ) < (p : ℝ) ^ i := by positivity
      rw [le_div_iff₀ hpos]
      exact_mod_cast Nat.div_mul_le_self n (p ^ i)
    have hpad_le : (padicValNat p n.factorial : ℝ) ≤
        (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hcast]
      calc
        ∑ i ∈ Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)
            ≤ ∑ i ∈ Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i :=
              sum_le_sum fun i _ => hdiv_le i
        _ = (n : ℝ) / (p : ℝ) ^ 1 +
              ∑ i ∈ Ico 2 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i := by
              rw [sum_eq_sum_Ico_succ_bot (by omega)]
        _ = (n : ℝ) / (p : ℝ) +
              (n : ℝ) * ∑ i ∈ Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i := by
              rw [pow_one, mul_sum]
              congr 1
              refine sum_congr rfl fun i _ => by ring
        _ ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              gcongr
              exact geom_tail_le hpPrime.two_le
        _ = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpPrime.one_le)
    calc
      (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hpad_le hlogp
      _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
  have hsum : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * S n + (n : ℝ) * (8161 / 10000) := by
    rw [log_factorial_eq_sum_padicVal]
    calc
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ (Icc 1 n).filter Nat.Prime,
              ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
                (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
            sum_le_sum hterm
      _ = (n : ℝ) * S n + (n : ℝ) *
            ∑ p ∈ (Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
      _ ≤ (n : ℝ) * S n + (n : ℝ) * (8161 / 10000) := by
            gcongr
            exact sum_log_div_p_pred_le n
  have hlow := log_factorial_ge n hn
  have hcomb : (n : ℝ) * (Real.log (n : ℝ) - 18161 / 10000) ≤ (n : ℝ) * S n := by
    linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma mertens1_upper (n : ℕ) (hn : 1 ≤ n) :
    S n ≤ Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) ≤
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpPrime : p.Prime := (mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hpPrime⟩
    have hp_le_n : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hlog_pos : 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hpPrime.one_lt (by simpa using hp_le_n)
    have hpad := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1)
      (Nat.lt_succ_self (Nat.log p n))
    have h1le : n / p ≤ padicValNat p n.factorial := by
      rw [hpad]
      have hmem : 1 ∈ Ico 1 (Nat.log p n + 1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
      have hlt : n < (n / p + 1) * p := by
        have hdm := Nat.div_add_mod n p
        have hmod := Nat.mod_lt n hpPrime.pos
        nlinarith
      have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      have hdiv_lt : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hpR).mpr hltR
      linarith
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpPrime.one_le)
    have h1leR : ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) := by exact_mod_cast h1le
    calc
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
          = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (hdiv_ge.trans h1leR) hlogp
  have htheta_eq : (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hle, hp⟩
    · rintro ⟨hle, hp⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩
  have htheta_le : Chebyshev.theta (n : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    have h4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    nlinarith
  have hsum : (n : ℝ) * S n - Chebyshev.theta (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_padicVal, ← htheta_eq]
    calc
      (n : ℝ) * S n - ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
          = ∑ p ∈ (Icc 1 n).filter Nat.Prime,
              ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) := by
            rw [sum_sub_distrib, ← mul_sum]; rfl
      _ ≤ ∑ p ∈ (Icc 1 n).filter Nat.Prime,
            (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := sum_le_sum hterm
  have hup := log_factorial_le n
  have hcomb : (n : ℝ) * S n ≤ (n : ℝ) * (Real.log (n : ℝ) + 2) := by linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

/-! ### 5. Discrete Abel summation and Mertens 2nd / 3rd bounds -/

private lemma S_succ (n : ℕ) :
    S (n + 1) = S n + if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold S
  have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hnot : n + 1 ∉ Icc 1 n := by simp
  rw [hIcc, filter_insert]
  split_ifs with hp
  · rw [sum_insert (fun h => hnot (mem_filter.mp h).1)]
    ring
  · ring

private lemma sum_inv_primes_Ioc_eq (A B : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      S B / Real.log (B : ℝ) - S A / Real.log (A : ℝ) +
        ∑ n ∈ Ico A B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ B hAB ih =>
    have hB2 : 2 ≤ B := le_trans hA hAB
    have hlogB1 : 0 < Real.log ((B + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < B + 1 by omega))
    have hIoc : Ioc A (B + 1) = insert (B + 1) (Ioc A B) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : B + 1 ∉ Ioc A B := by simp
    have hterm : (∑ p ∈ (Ioc A (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          if (B + 1).Prime then 1 / ((B + 1 : ℕ) : ℝ) else 0 := by
      rw [hIoc, filter_insert]
      split_ifs with hp
      · rw [sum_insert (fun h => hnot (mem_filter.mp h).1)]; ring
      · ring
    rw [hterm, ih, sum_Ico_succ_top hAB, S_succ B]
    have hadd : (if (B + 1).Prime then Real.log ((B + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) else 0) /
        Real.log ((B + 1 : ℕ) : ℝ) =
        if (B + 1).Prime then 1 / ((B + 1 : ℕ) : ℝ) else 0 := by
      split_ifs with hp
      · field_simp [hlogB1.ne']
      · simp
    rw [add_div, hadd]
    ring

private lemma log_step_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
  have h1 := Real.log_le_sub_one_of_pos (div_pos hln hln1)
  rw [Real.log_div hln.ne' hln1.ne'] at h1
  have h2 : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
    field_simp [hln.ne', hln1.ne']
  linarith

private lemma log_step_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log ((n + 2 : ℕ) : ℝ)) - Real.log (Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have hln2 : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hln2 hln1)
  rw [Real.log_div hln2.ne' hln1.ne'] at h1
  have hconc : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    push_cast
    nlinarith
  have h2 : Real.log ((n + 2 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) - 1 =
      (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
    field_simp [hln1.ne']
  have h3 : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
    field_simp [hln.ne', hln1.ne']
  have h4 : (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hconc hln1.le
  linarith

private lemma sum_Ico_telescope (f : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    (∑ n ∈ Ico A B, (f (n + 1) - f n)) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [sum_Ico_succ_top hAB, ih]
    ring

private lemma inv_log_step_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast Nat.le_succ n)
  have := one_div_le_one_div_of_le hln hle
  linarith

private lemma sum_inv_primes_Ioc_le (A B : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 4 / Real.log (A : ℝ) := by
  have hB2 : 2 ≤ B := le_trans hA hAB
  have hlA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  rw [sum_inv_primes_Ioc_eq A B hA hAB]
  have hSB : S B / Real.log (B : ℝ) ≤ 1 + 2 / Real.log (B : ℝ) := by
    have h := mertens1_upper B (by omega)
    have hdiv := div_le_div_of_nonneg_right h hlB.le
    rw [add_div, div_self hlB.ne'] at hdiv
    exact hdiv
  have hSA : 1 - 2 / Real.log (A : ℝ) ≤ S A / Real.log (A : ℝ) := by
    have h := mertens1_lower A (by omega)
    have h2 : Real.log (A : ℝ) - 2 ≤ S A := by linarith
    have hdiv := div_le_div_of_nonneg_right h2 hlA.le
    rw [sub_div, div_self hlA.ne'] at hdiv
    exact hdiv
  have hsum : (∑ n ∈ Ico A B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) +
        2 * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by
    calc
      ∑ n ∈ Ico A B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          ≤ ∑ n ∈ Ico A B,
              (Real.log (n : ℝ) + 2) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := le_trans hA (mem_Ico.mp hn).1
            exact mul_le_mul_of_nonneg_right (mertens1_upper n (by omega)) (inv_log_step_nonneg hn2)
      _ = (∑ n ∈ Ico A B, Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
            2 * ∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun n _ => by ring
      _ ≤ (∑ n ∈ Ico A B, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
            2 * ∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            gcongr with n hn
            exact log_step_le (le_trans hA (mem_Ico.mp hn).1)
      _ = (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) +
            2 * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by
            rw [sum_Ico_telescope (fun n => Real.log (Real.log (n : ℝ))) A B hAB]
            have htel2 : (∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
                1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
              have h := sum_Ico_telescope (fun n => -(1 / Real.log (n : ℝ))) A B hAB
              have hcongr : (∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
                  ∑ n ∈ Ico A B, (-(1 / Real.log ((n + 1 : ℕ) : ℝ)) - -(1 / Real.log (n : ℝ))) :=
                sum_congr rfl fun _ _ => by ring
              rw [hcongr, h]; ring
            rw [htel2]
  rw [Real.log_div hlB.ne' hlA.ne']
  have halg : 2 * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) =
      2 / Real.log (A : ℝ) - 2 / Real.log (B : ℝ) := by ring
  have h4 : (2 : ℝ) / Real.log (A : ℝ) + 2 / Real.log (A : ℝ) = 4 / Real.log (A : ℝ) := by ring
  linarith

private lemma sum_inv_primes_Ioc_ge (A B : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log (B : ℝ)) +
        (1 - (S A + 18161 / 10000) / Real.log (A : ℝ) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) ≤
      ∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hB2 : 2 ≤ B := le_trans hA hAB
  have hlA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlB1 : Real.log (B : ℝ) ≤ Real.log ((B + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < B by omega)) (by exact_mod_cast Nat.le_succ B)
  have hllB : Real.log (Real.log (B : ℝ)) ≤ Real.log (Real.log ((B + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hlB hlB1
  rw [sum_inv_primes_Ioc_eq A B hA hAB]
  have hSB : 1 - (18161 / 10000 : ℝ) / Real.log (B : ℝ) ≤ S B / Real.log (B : ℝ) := by
    have h := mertens1_lower B (by omega)
    have hdiv := div_le_div_of_nonneg_right h hlB.le
    rw [sub_div, div_self hlB.ne'] at hdiv
    exact hdiv
  have hsum : (Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) -
        (18161 / 10000 : ℝ) * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) ≤
      ∑ n ∈ Ico A B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have htel1 : (∑ n ∈ Ico A B,
        (Real.log (Real.log ((n + 2 : ℕ) : ℝ)) - Real.log (Real.log ((n + 1 : ℕ) : ℝ)))) =
        Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) := by
      exact sum_Ico_telescope (fun n => Real.log (Real.log ((n + 1 : ℕ) : ℝ))) A B hAB
    have htel2 : (∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
        1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
      have h := sum_Ico_telescope (fun n => -(1 / Real.log (n : ℝ))) A B hAB
      have hcongr : (∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
          ∑ n ∈ Ico A B, (-(1 / Real.log ((n + 1 : ℕ) : ℝ)) - -(1 / Real.log (n : ℝ))) :=
        sum_congr rfl fun _ _ => by ring
      rw [hcongr, h]; ring
    calc
      (Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) -
          (18161 / 10000 : ℝ) * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ))
          = (∑ n ∈ Ico A B,
              (Real.log (Real.log ((n + 2 : ℕ) : ℝ)) - Real.log (Real.log ((n + 1 : ℕ) : ℝ)))) -
            (18161 / 10000 : ℝ) * ∑ n ∈ Ico A B,
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [htel1, htel2]
      _ ≤ (∑ n ∈ Ico A B,
              Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
            (18161 / 10000 : ℝ) * ∑ n ∈ Ico A B,
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            gcongr with n hn
            exact log_step_ge (le_trans hA (mem_Ico.mp hn).1)
      _ = ∑ n ∈ Ico A B,
            (Real.log (n : ℝ) - 18161 / 10000) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun n _ => by ring
      _ ≤ ∑ n ∈ Ico A B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := le_trans hA (mem_Ico.mp hn).1
            exact mul_le_mul_of_nonneg_right (mertens1_lower n (by omega)) (inv_log_step_nonneg hn2)
  have halg : (S A + 18161 / 10000) / Real.log (A : ℝ) =
      S A / Real.log (A : ℝ) + (18161 / 10000 : ℝ) * (1 / Real.log (A : ℝ)) := by ring
  have halgB : (18161 / 10000 : ℝ) * (1 / Real.log (B : ℝ)) =
      (18161 / 10000 : ℝ) / Real.log (B : ℝ) := by ring
  linarith

private lemma prod_one_sub_inv_le (N : ℕ) (hN : 64 < N) (hNnp : ¬ N.Prime) :
    (∏ r ∈ (range N).filter Nat.Prime, (1 - 1 / (r : ℝ))) ≤
      (6425 / 10000 : ℝ) / Real.log (N : ℝ) := by
  have hsplit : (range N).filter Nat.Prime =
      (Icc 1 64).filter Nat.Prime ∪ (Ioc 64 N).filter Nat.Prime := by
    ext r
    simp only [mem_filter, mem_range, mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨hrN, hrp⟩
      have hr1 : 1 ≤ r := hrp.one_le
      by_cases h64 : r ≤ 64
      · left; exact ⟨⟨hr1, h64⟩, hrp⟩
      · right; exact ⟨⟨by omega, le_of_lt hrN⟩, hrp⟩
    · rintro (⟨⟨_, h64⟩, hrp⟩ | ⟨⟨_, hrN⟩, hrp⟩)
      · exact ⟨by omega, hrp⟩
      · refine ⟨?_, hrp⟩
        rcases eq_or_lt_of_le hrN with rfl | hlt
        · exact absurd hrp hNnp
        · exact hlt
  have hdisj : Disjoint ((Icc 1 64).filter Nat.Prime) ((Ioc 64 N).filter Nat.Prime) := by
    rw [disjoint_left]
    intro r h1 h2
    have a := (mem_Icc.mp (mem_filter.mp h1).1).2
    have b := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  rw [hsplit, prod_union hdisj]
  have htail_exp : (∏ r ∈ (Ioc 64 N).filter Nat.Prime, (1 - 1 / (r : ℝ))) ≤
      Real.exp (-(∑ r ∈ (Ioc 64 N).filter Nat.Prime, (1 : ℝ) / (r : ℝ))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod (fun r hr => ?_) (fun r _ => ?_)
    · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.two_le
      have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have := Real.add_one_le_exp (-(1 / (r : ℝ)))
      linarith
  have hsum_ge := sum_inv_primes_Ioc_ge 64 N (by omega) (by omega)
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog64_lb : (4158882 / 1000000 : ℝ) ≤ Real.log (64 : ℝ) := by
    rw [hlog64]; linarith [Real.log_two_gt_d9]
  have hlog65_ub : Real.log (65 : ℝ) ≤ 417452 / 100000 := by
    have hstep : Real.log ((65 : ℝ) / 64) ≤ 1 / 64 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (65 : ℝ) / 64 by norm_num)
      linarith
    rw [Real.log_div (by norm_num) (by norm_num), hlog64] at hstep
    linarith [Real.log_two_lt_d9]
  have hlog65_pos : 0 < Real.log (65 : ℝ) := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hS64 : S 64 ≤ 29865 / 10000 := S64_le
  have hdiv_ub : (S 64 + 18161 / 10000) / Real.log (64 : ℝ) ≤ 11548 / 10000 := by
    have hnum : S 64 + 18161 / 10000 ≤ 48026 / 10000 := by linarith
    have h1 : (S 64 + 18161 / 10000) / Real.log (64 : ℝ) ≤
        (48026 / 10000 : ℝ) / (4158882 / 1000000) := by
      calc
        (S 64 + 18161 / 10000) / Real.log (64 : ℝ)
            ≤ (48026 / 10000) / Real.log (64 : ℝ) :=
              div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (48026 / 10000) / (4158882 / 1000000) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog64_lb
    linarith
  have hexp_tail : Real.exp (-(∑ r ∈ (Ioc 64 N).filter Nat.Prime, (1 : ℝ) / (r : ℝ))) ≤
      Real.exp (1548 / 10000) * Real.log (65 : ℝ) / Real.log (N : ℝ) := by
    have hneg : -(∑ r ∈ (Ioc 64 N).filter Nat.Prime, (1 : ℝ) / (r : ℝ)) ≤
        (1548 / 10000 : ℝ) + Real.log (Real.log (65 : ℝ)) - Real.log (Real.log (N : ℝ)) := by
      have hcast64 : ((64 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
      have hcast65 : ((64 + 1 : ℕ) : ℝ) = (65 : ℝ) := by norm_num
      rw [hcast64, hcast65] at hsum_ge
      linarith
    calc
      Real.exp (-(∑ r ∈ (Ioc 64 N).filter Nat.Prime, (1 : ℝ) / (r : ℝ)))
          ≤ Real.exp ((1548 / 10000 : ℝ) + Real.log (Real.log (65 : ℝ)) -
              Real.log (Real.log (N : ℝ))) := Real.exp_le_exp.mpr hneg
      _ = Real.exp (1548 / 10000) * Real.exp (Real.log (Real.log (65 : ℝ))) /
            Real.exp (Real.log (Real.log (N : ℝ))) := by
          rw [Real.exp_sub, Real.exp_add]
      _ = Real.exp (1548 / 10000) * Real.log (65 : ℝ) / Real.log (N : ℝ) := by
          rw [Real.exp_log hlog65_pos, Real.exp_log hlogN_pos]
  have hexp_num : Real.exp (1548 / 10000 : ℝ) ≤ 11693 / 10000 := by
    have h1 := exp_le_inv_pow8 (x := 1548 / 10000) (by norm_num)
    have h2 : ((1 - (1548 / 10000 : ℝ) / 8)⁻¹) ^ 8 ≤ 11693 / 10000 := by norm_num
    linarith
  have hhead_nonneg : 0 ≤ ∏ r ∈ (Icc 1 64).filter Nat.Prime, (1 - 1 / (r : ℝ)) := by
    refine prod_nonneg fun r hr => ?_
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.two_le
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have htail_nonneg : 0 ≤ ∏ r ∈ (Ioc 64 N).filter Nat.Prime, (1 - 1 / (r : ℝ)) := by
    refine prod_nonneg fun r hr => ?_
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.two_le
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hprod_le : (∏ r ∈ (Icc 1 64).filter Nat.Prime, (1 - 1 / (r : ℝ))) *
      (∏ r ∈ (Ioc 64 N).filter Nat.Prime, (1 - 1 / (r : ℝ))) ≤
      (1316 / 10000 : ℝ) * ((11693 / 10000 : ℝ) * (417452 / 100000) / Real.log (N : ℝ)) := by
    have hcomb_tail : (∏ r ∈ (Ioc 64 N).filter Nat.Prime, (1 - 1 / (r : ℝ))) ≤
        (11693 / 10000 : ℝ) * (417452 / 100000) / Real.log (N : ℝ) := by
      calc
        (∏ r ∈ (Ioc 64 N).filter Nat.Prime, (1 - 1 / (r : ℝ)))
            ≤ Real.exp (1548 / 10000) * Real.log (65 : ℝ) / Real.log (N : ℝ) :=
              htail_exp.trans hexp_tail
        _ ≤ (11693 / 10000 : ℝ) * (417452 / 100000) / Real.log (N : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hlogN_pos.le
              exact mul_le_mul hexp_num hlog65_ub hlog65_pos.le (by norm_num)
    exact mul_le_mul prod64_eq hcomb_tail htail_nonneg (by norm_num)
  calc
    (∏ r ∈ (Icc 1 64).filter Nat.Prime, (1 - 1 / (r : ℝ))) *
        (∏ r ∈ (Ioc 64 N).filter Nat.Prime, (1 - 1 / (r : ℝ)))
        ≤ (1316 / 10000 : ℝ) * ((11693 / 10000 : ℝ) * (417452 / 100000) / Real.log (N : ℝ)) :=
          hprod_le
    _ = ((1316 / 10000 : ℝ) * (11693 / 10000) * (417452 / 100000)) / Real.log (N : ℝ) := by ring
    _ ≤ (6425 / 10000 : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le

private lemma two_pow_not_prime {m : ℕ} (hm : 2 ≤ m) : ¬ (2 ^ m).Prime := by
  intro hp
  have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rcases (Nat.dvd_prime hp).mp h2dvd with h1 | hEq
  · omega
  · have h4 : 4 ≤ 2 ^ m := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega

end OeisA174989H1Proof

theorem OMA.solution : OMA.R_oeis_a174989_R1_H2_R1.H1 := by
  refine ⟨2000, fun k hk => ?_⟩
  dsimp only
  set t : ℕ := 2 ^ k
  set ps : Finset ℕ := (Finset.Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
  set ps_small : Finset ℕ := (Finset.range (t ^ 2)).filter Nat.Prime
  set Ds : Finset ℕ := (∏ r ∈ ps_small, r).divisors
  have hfactor :
      (∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
          ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))) =
      (t ^ 3 : ℝ) * (∑ p ∈ ps, (1 : ℝ) / (p : ℝ)) *
        (∏ r ∈ ps_small, (1 - 1 / (r : ℝ))) := by
    have hinner : ∀ p ∈ ps,
        (∑ d ∈ Ds, ∑ e ∈ Ds,
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
            ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))) =
        ((t ^ 3 : ℝ) * (1 / (p : ℝ))) * (∏ r ∈ ps_small, (1 - 1 / (r : ℝ))) := by
      intro p _
      rw [← OeisA174989H1Proof.euler_product_moebius_lcm ps_small (fun r hr => (Finset.mem_filter.mp hr).2)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfactor]
  have ht2_eq : t ^ 2 = 2 ^ (2 * k) := by
    dsimp [t]; rw [← pow_mul]; ring_nf
  have ht3_eq : t ^ 3 = 2 ^ (3 * k) := by
    dsimp [t]; rw [← pow_mul]; ring_nf
  have ht2_np : ¬ (t ^ 2).Prime := by
    rw [ht2_eq]; exact OeisA174989H1Proof.two_pow_not_prime (by omega)
  have ht3_np : ¬ (t ^ 3).Prime := by
    rw [ht3_eq]; exact OeisA174989H1Proof.two_pow_not_prime (by omega)
  have hps_eq : ps = (Finset.Ioc (t ^ 2) (t ^ 3)).filter Nat.Prime := by
    ext p
    simp only [ps, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hne : t ^ 2 ≠ p := fun h => ht2_np (h ▸ hp)
      exact ⟨⟨lt_of_le_of_ne h1 hne, le_of_lt h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hne : p ≠ t ^ 3 := fun h => ht3_np (h ▸ hp)
      exact ⟨⟨le_of_lt h1, lt_of_le_of_ne h2 hne⟩, hp⟩
  have ht2_gt64 : 64 < t ^ 2 := by
    rw [ht2_eq]
    calc
      64 = 2 ^ 6 := by norm_num
      _ < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have ht2_le_t3 : t ^ 2 ≤ t ^ 3 := by
    rw [ht2_eq, ht3_eq]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlog_t2 : Real.log ((t ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) * Real.log 2 := by
    rw [ht2_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast; ring
  have hlog_t3 : Real.log ((t ^ 3 : ℕ) : ℝ) = 3 * (k : ℝ) * Real.log 2 := by
    rw [ht3_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2000 : (2000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lb : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_t2_pos : 0 < Real.log ((t ^ 2 : ℕ) : ℝ) := by rw [hlog_t2]; positivity
  have hsum_ub : (∑ p ∈ ps, (1 : ℝ) / (p : ℝ)) ≤ 409 / 1000 := by
    rw [hps_eq]
    have h1 := OeisA174989H1Proof.sum_inv_primes_Ioc_le (t ^ 2) (t ^ 3) (by omega) ht2_le_t3
    rw [hlog_t2, hlog_t3] at h1
    have hratio : (3 * (k : ℝ) * Real.log 2) / (2 * (k : ℝ) * Real.log 2) = 3 / 2 := by
      field_simp [hk_pos.ne', hlog2_pos.ne']
    rw [hratio] at h1
    have herr : 4 / (2 * (k : ℝ) * Real.log 2) ≤ 3 / 1000 := by
      have hden : 2 * (2000 : ℝ) * (693147 / 1000000) ≤ 2 * (k : ℝ) * Real.log 2 := by
        nlinarith
      calc
        4 / (2 * (k : ℝ) * Real.log 2) ≤ 4 / (2 * (2000 : ℝ) * (693147 / 1000000)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ ≤ 3 / 1000 := by norm_num
    linarith [OeisA174989H1Proof.log_three_halves]
  have hprod_ub : (∏ r ∈ ps_small, (1 - 1 / (r : ℝ))) ≤
      (6425 / 10000 : ℝ) / (2 * (k : ℝ) * Real.log 2) := by
    have h := OeisA174989H1Proof.prod_one_sub_inv_le (t ^ 2) ht2_gt64 ht2_np
    rw [hlog_t2] at h
    exact h
  have hsum_nonneg : 0 ≤ ∑ p ∈ ps, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  have hprod_nonneg : 0 ≤ ∏ r ∈ ps_small, (1 - 1 / (r : ℝ)) := by
    refine Finset.prod_nonneg fun r hr => ?_
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.two_le
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hconst : (409 / 1000 : ℝ) * ((6425 / 10000 : ℝ) / (2 * (k : ℝ) * Real.log 2)) ≤
      (1 / 5 - 1 / 100 : ℝ) / (k : ℝ) := by
    have h1 : (409 / 1000 : ℝ) * ((6425 / 10000 : ℝ) / (2 * (k : ℝ) * Real.log 2)) =
        ((409 / 1000 : ℝ) * (6425 / 10000) / (2 * Real.log 2)) / (k : ℝ) := by ring
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    calc
      (409 / 1000 : ℝ) * (6425 / 10000) / (2 * Real.log 2)
          ≤ (409 / 1000 : ℝ) * (6425 / 10000) / (2 * (693147 / 1000000)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ ≤ 1 / 5 - 1 / 100 := by norm_num
  have ht3_nonneg : (0 : ℝ) ≤ (t ^ 3 : ℝ) := by positivity
  have hmul_le : (∑ p ∈ ps, (1 : ℝ) / (p : ℝ)) * (∏ r ∈ ps_small, (1 - 1 / (r : ℝ))) ≤
      (1 / 5 - 1 / 100 : ℝ) / (k : ℝ) :=
    (mul_le_mul hsum_ub hprod_ub hprod_nonneg (by norm_num)).trans hconst
  calc
    (t ^ 3 : ℝ) * (∑ p ∈ ps, (1 : ℝ) / (p : ℝ)) * (∏ r ∈ ps_small, (1 - 1 / (r : ℝ)))
        = (t ^ 3 : ℝ) * ((∑ p ∈ ps, (1 : ℝ) / (p : ℝ)) * (∏ r ∈ ps_small, (1 - 1 / (r : ℝ)))) := by
          ring
    _ ≤ (t ^ 3 : ℝ) * ((1 / 5 - 1 / 100 : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_le ht3_nonneg
    _ = (1 / 5 - 1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) := by ring
