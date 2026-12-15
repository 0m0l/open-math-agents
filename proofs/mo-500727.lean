import OMAStatements.S_mo_500727
import Mathlib

open OMA.S_mo_500727
open Finset

private lemma t {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) : wt w (a+b) = wt w a + wt w b := by
  simp [wt, mul_add, sum_add_distrib]

private lemma s {n : ℕ} (w : Fin n → ℕ) (k : ℕ) (m : Fin n → ℤ) : wt w (k • m) = k * wt w m := by
  simp only [wt, Pi.smul_apply, nsmul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_500727.main := by
  constructor
  · intro n _ w hw i m
    have hi : (0 : ℤ) < w i := by exact_mod_cast hw i
    constructor
    · rintro ⟨u, d⟩
      let a : Fin n → ℤ := fun j => if i = j then wt w m else 0
      refine ⟨w i, hw i, a, w i • m - a, by abel, ?_, ?_, ?_⟩
      · intro j
        dsimp [a]
        split <;> omega
      · intro j h
        simp [a, Ne.symm h, nsmul_eq_mul]
        exact mul_nonneg hi.le (u j h)
      · have b : wt w a = w i * wt w m := by classical simp [wt, a, mul_ite]
        have h := t w a (w i • m - a)
        rw [show a + (w i • m - a) = w i • m by abel, s, b] at h
        omega
    · rintro ⟨k, g, a, b, e, ha, hb, hz⟩
      have p : (0 : ℤ) < k := by exact_mod_cast g
      constructor
      · intro j hj
        have h := congrFun e j
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at h
        exact nonneg_of_mul_nonneg_right (h ▸ add_nonneg (ha j) (hb j hj)) p
      · have h := congrArg (wt w) e
        rw [s, t, hz, add_zero] at h
        have q : 0 ≤ wt w a := sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (ha j)
        exact nonneg_of_mul_nonneg_right (h ▸ q) p
  · dsimp only
    intro e
    have u : ![-1,1] ∈ toricChart (![2,3] : Fin 2 → ℕ) 0 := by
      constructor
      · intro j hj
        fin_cases j <;> simp_all
      · norm_num [wt, Fin.sum_univ_two]
    rw [← e] at u
    obtain ⟨a,b,e,f,c,z⟩ := u
    have h0 := congrFun e 0
    have h1 := congrFun e 1
    norm_num [wt, Fin.sum_univ_two] at z h0 h1
    have := f 0
    have := f 1
    have := c 1 (by decide)
    omega

