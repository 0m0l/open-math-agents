import OMAStatements.S_arxiv_1810_10450
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1810_10450

lemma six (n : ℕ) : ∃ a : ℤ, ((n:ℤ)-1)*n*(n+1) = 6*a := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k:ℤ)
    refine ⟨a + t, ?_⟩
    push_cast
    linear_combination ha + 3 * ht

lemma key (ds : List ℕ) (h : ∀ d ∈ ds, 1 ≤ d) :
    let S := completeIntersection ds
    let n : ℚ := (ds.length : ℚ)
    let s : ℚ := (ds.sum : ℚ)
    let p : ℚ := (ds.prod : ℚ)
    S.c1Coeff = n + 3 - s ∧ S.H2 = p ∧ S.sigma = (1 / 3 : ℚ) * (n + 3 - sumSq ds) * p ∧ S.chi = ((n + 2) * (n + 3) / 2 - (n + 3) * s + sumSq ds + elem2 ds) * p ∧ (∃ c H χ m : ℤ, S.c1Coeff = c ∧ S.H2 = H ∧ S.c1Coeff ^ 2 * S.H2 + S.chi = 12 * (χ : ℚ) ∧ H * (c+1) = 2 * m) := by
  induction ds with
  | nil =>
    intro S n s p
    have e : completeIntersection [] = ⟨3, 1, 3, 1⟩ := rfl
    simp only [S, n, s, p, e]
    refine ⟨?_, ?_, ?_, ?_, 3, 1, 1, 2, ?_, ?_, ?_, ?_⟩ <;> norm_num [sumSq, elem2]
  | cons d ds ih =>
    obtain ⟨h1, h2, h3, h4, c, H, χ, m, hc, hH, hχ, hm⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd : (d:ℚ) ≠ 0 := by
      have := h d List.mem_cons_self
      exact_mod_cast (by omega : d ≠ 0)
    have e1 : (completeIntersection (d :: ds)).c1Coeff = (completeIntersection ds).c1Coeff - ((d:ℚ) - 1) := by
      simp only [completeIntersection, PolSurface.branchedCover]
      rw [div_mul_cancel₀ _ hd]
    have e2 : (completeIntersection (d :: ds)).H2 = (d:ℚ) * (completeIntersection ds).H2 := rfl
    have e3 : (completeIntersection (d :: ds)).sigma = (d:ℚ) * (completeIntersection ds).sigma - ((d:ℚ)-1) * ((d:ℚ)+1) * d * (completeIntersection ds).H2 / 3 := by
      simp only [completeIntersection, PolSurface.branchedCover]
      field_simp
      ring
    have e4 : (completeIntersection (d :: ds)).chi = (d:ℚ) * (completeIntersection ds).chi + ((d:ℚ)-1) * d * ((d:ℚ) - (completeIntersection ds).c1Coeff) * (completeIntersection ds).H2 := by
      simp only [completeIntersection, PolSurface.branchedCover]
      ring
    intro S n s p
    simp only [S, n, s, p]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, h1]; simp; ring
    · rw [e2, h2]; simp
    · rw [e3, h3, h2]; simp [sumSq]; ring
    · rw [e4, h4, h1, h2]; simp [sumSq, elem2]; ring
    · obtain ⟨a, ha⟩ := six d
      obtain ⟨b, hb⟩ := Int.even_mul_succ_self ((d:ℤ)-1)
      refine ⟨c - ((d:ℤ)-1), d * H, d*χ + a * H - b * m, d * m - b * H, ?_, ?_, ?_, ?_⟩
      · rw [e1, hc]; push_cast; ring
      · rw [e2, hH]; push_cast; ring
      · have haq : ((d:ℚ)-1)*d*(d+1) = 6*a := by exact_mod_cast ha
        have hbq : ((d:ℚ)-1)*((d:ℚ)-1+1) = b+b := by exact_mod_cast hb
        have hmq : (H:ℚ) * (c+1) = 2 * m := by exact_mod_cast hm
        rw [e1, e2, e4]
        rw [hc, hH] at hχ ⊢
        push_cast
        linear_combination (d:ℚ) * hχ + 2 * (H:ℚ) * haq - 6 * (m:ℚ) * hbq - 3 * (d:ℚ) * ((d:ℚ)-1) * hmq
      · linear_combination (d:ℤ) * hm - (H:ℤ) * hb
end OMA_H_S

open OMA.S_arxiv_1810_10450 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_10450.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ds h
    obtain ⟨h1, h2, h3, h4, c, H, χ, m, hc, hH, hχ, hm⟩ := OMA_H_S.key ds h
    intro S n s p
    refine ⟨h1, h2, ?_, h3, h4, ?_, χ, hχ⟩
    · simp only [S, n, s, p]; rw [h1, h2]
    · simp only [S]; rw [h3, h4, h1, h2]
      have : ∀ l : List ℕ, (l.sum : ℚ)^2 = sumSq l + 2 * elem2 l := by
        intro l
        induction l with
        | nil => simp [sumSq, elem2]
        | cons a l ih =>
          simp only [List.sum_cons, sumSq, elem2, Nat.cast_add]
          linear_combination ih
      linear_combination (-(ds.prod : ℚ)) * this ds
  · intro p q n hn
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine ⟨?_, ?_, ?_⟩
    · simp only [branchedP1P1Chi]; ring
    · simp only [branchedP1P1Sigma]; field_simp; ring
    · simp only [branchedP1P1Chi]
      constructor
      · intro h
        have : ((n:ℚ) - 4) * (((p : ℚ) - 1) * ((q : ℚ) - 1) - 1) = 0 := by linear_combination h / 2
        rcases mul_eq_zero.1 this with h' | h'
        · left; exact_mod_cast (by linarith : (n:ℚ) = 4)
        · right; linarith
      · rintro (h | h)
        · subst h; push_cast; ring
        · linear_combination (2 * (n:ℚ) - 8) * h
  · intro q _
    simp only [branchedP1P1C1Sq, branchedP1P1Chi, branchedP1P1Sigma]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · norm_num [completeIntersection, cp2, PolSurface.branchedCover]
