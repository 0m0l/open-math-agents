import OMAStatements.S_arxiv_1812_06588
import Mathlib

open OMA.S_arxiv_1812_06588

theorem OMA.P1812.diag (N p : ℝ) (hN : 1 < N) (hp : 1 < p) :
    F N p p = 0 ↔ p = strauss N := by
  have hpp : p * p - 1 ≠ 0 := by nlinarith
  have hp0 : p ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  have hD : 0 ≤ N ^ 2 + 10 * N - 7 := by nlinarith
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (N ^ 2 + 10 * N - 7)
  set s := Real.sqrt (N ^ 2 + 10 * N - 7)
  have hsN : N + 1 < s := by nlinarith
  have key : F N p p = 0 ↔ (N - 1) * p ^ 2 - (N + 1) * p - 2 = 0 := by
    unfold F
    rw [sub_eq_zero, div_eq_div_iff hpp (by norm_num)]
    constructor
    · intro h
      field_simp at h
      nlinarith [h]
    · intro h
      field_simp
      nlinarith [h]
  rw [key]
  unfold strauss
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h
    have h2 : (p * (2 * (N - 1)) - (N + 1)) ^ 2 = s ^ 2 := by rw [hs]; nlinarith
    have h4 : (p * (2 * (N - 1)) - (N + 1) - s) * (p * (2 * (N - 1)) - (N + 1) + s) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h4 with h3 | h3
    · linarith
    · nlinarith
  · intro h
    have : p * (2 * (N - 1)) - (N + 1) = s := by linarith
    nlinarith

theorem OMA.P1812.main : type_of% @OMA.S_arxiv_1812_06588.main := by
  intro N p q hN hp hq
  constructor
  · rintro ⟨h1, h2⟩
    have hpq : p = q := by
      have hden : p * q - 1 ≠ 0 := by nlinarith
      have e : F N p q - F N q p = 0 := by rw [h1, h2]; ring
      unfold F at e
      have hp0 : p ≠ 0 := by linarith
      have hq0 : q ≠ 0 := by linarith
      rw [mul_comm q p] at e
      field_simp at e
      have : (p - q) * (p * q + 1) = 0 := by linear_combination e / 2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · nlinarith
    subst hpq
    have := (OMA.P1812.diag N p hN hp).mp h1
    exact ⟨this, this⟩
  · rintro ⟨h1, h2⟩
    have hpq : p = q := h1.trans h2.symm
    subst hpq
    have := (OMA.P1812.diag N p hN hp).mpr h1
    exact ⟨this, this⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06588.main := OMA.P1812.main
