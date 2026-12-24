import OMAStatements.S_arxiv_2404_19439
import Mathlib

open Polynomial

lemma OMA.P2404.coeffD (r : ℂ[X]) (k : ℕ) : (X * derivative r).coeff k = (k : ℂ) * r.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma OMA.P2404.natDegD (r : ℂ[X]) : (X * derivative r).natDegree ≤ r.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [OMA.P2404.coeffD, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

lemma OMA.P2404.Dpow (a : ℕ) (g : ℂ[X]) :
    X * derivative (X ^ a * g) = C (a : ℂ) * X ^ a * g + X ^ a * (X * derivative g) := by
  rw [derivative_mul, derivative_X_pow]
  rcases a with _ | a
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; ring

lemma OMA.P2404.decomp (p : ℂ[X]) (hp : p ≠ 0) : ∃ a : ℕ, ∃ g : ℂ[X], p = X ^ a * g ∧ g.eval 0 ≠ 0 := by
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, g, by simpa using hg, ?_⟩
  simp only [map_zero, sub_zero, X_dvd_iff] at hnd
  rwa [← coeff_zero_eq_eval_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19439.main := by
  intro A B
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    have E : X * ((X * derivative p) * q - p * (X * derivative q)) = (C A + C B * X) * p * q := by
      rw [← h]; ring
    have hA : A = 0 := by
      obtain ⟨a, p1, rfl, hp1⟩ := OMA.P2404.decomp p hp
      obtain ⟨b, q1, rfl, hq1⟩ := OMA.P2404.decomp q hq
      rw [OMA.P2404.Dpow, OMA.P2404.Dpow] at E
      have E2 : X ^ (a + b) * (X * ((C (a : ℂ) - C (b : ℂ)) * p1 * q1 + (X * derivative p1) * q1
          - p1 * (X * derivative q1))) = X ^ (a + b) * ((C A + C B * X) * p1 * q1) := by
        rw [pow_add]; linear_combination E
      have E3 := mul_left_cancel₀ (pow_ne_zero (a + b) X_ne_zero) E2
      have E4 := congrArg (eval 0) E3
      simp at E4
      rcases E4 with (h | h) | h
      · exact h
      · exact absurd h hp1
      · exact absurd h hq1
    subst hA
    refine ⟨rfl, ?_⟩
    have E2 : X * ((X * derivative p) * q - p * (X * derivative q)) = X * (C B * p * q) := by
      rw [E]; simp only [map_zero, zero_add]; ring
    have E3 := mul_left_cancel₀ X_ne_zero E2
    have E4 := congrArg (fun r => r.coeff (p.natDegree + q.natDegree)) E3
    simp only [coeff_sub] at E4
    rw [coeff_mul_add_eq_of_natDegree_le (OMA.P2404.natDegD p) le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl (OMA.P2404.natDegD q), mul_assoc,
      coeff_C_mul, coeff_mul_degree_add_degree, OMA.P2404.coeffD, OMA.P2404.coeffD] at E4
    have hlp : p.coeff p.natDegree ≠ 0 := by simpa using hp
    have hlq : q.coeff q.natDegree ≠ 0 := by simpa using hq
    refine ⟨(p.natDegree : ℤ) - q.natDegree, ?_⟩
    have : ((p.natDegree : ℂ) - q.natDegree - B) * (p.coeff p.natDegree * q.coeff q.natDegree) = 0 := by
      simp only [leadingCoeff] at E4
      linear_combination E4
    rcases mul_eq_zero.1 this with h | h
    · push_cast; linear_combination -h
    · exact absurd h (mul_ne_zero hlp hlq)
  · rintro ⟨rfl, k, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ⟨X ^ n, 1, pow_ne_zero _ X_ne_zero, one_ne_zero, ?_⟩
      rw [derivative_X_pow]
      rcases n with _ | n
      · simp
      · simp only [derivative_one, Nat.add_sub_cancel, pow_succ]; push_cast; simp only [map_zero, map_add, map_one, map_natCast]; ring
    · refine ⟨1, X ^ n, one_ne_zero, pow_ne_zero _ X_ne_zero, ?_⟩
      rw [derivative_X_pow]
      rcases n with _ | n
      · simp
      · simp only [derivative_one, Nat.add_sub_cancel, pow_succ]; push_cast; simp only [map_zero, map_add, map_neg, map_one, map_natCast]; ring
