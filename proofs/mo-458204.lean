import OMAStatements.S_mo_458204
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx
  set M := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x with hM
  set s := ∑ i, x i with hs
  set q := ∑ i, x i ^ 2 with hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∀ i, x i ≤ M := fun i => le_sup' x (mem_univ i)
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin n))) ⟨⟨0, hn⟩, mem_univ _⟩ x
  rw [← hM] at hi0
  -- s ≤ n M
  have h1 : s ≤ n * M := by
    have := sum_le_sum (s := univ) fun i (_ : i ∈ univ) => hle i
    simpa [hs] using this
  -- M ≤ s
  have h2 : M ≤ s := by
    rw [hi0]
    exact single_le_sum (f := x) (fun i _ => (hx i).le) (mem_univ i0)
  -- Samuelson: (n M - s)^2 ≤ (n-1)(n q - s^2)
  have hcs : (s - M) ^ 2 ≤ ((n : ℝ) - 1) * (q - M ^ 2) := by
    have e1 : s - M = ∑ i ∈ univ.erase i0, x i := by
      rw [hs, ← add_sum_erase _ _ (mem_univ i0), hi0]; ring
    have e2 : q - M ^ 2 = ∑ i ∈ univ.erase i0, x i ^ 2 := by
      rw [hq, ← add_sum_erase _ _ (mem_univ i0), hi0]; ring
    have hc : ((univ.erase i0).card : ℝ) = n - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [Nat.cast_sub (by omega)]; simp
    rw [e1, e2, ← hc]
    exact sq_sum_le_card_mul_sum_sq
  have hup : (n * M - s) ^ 2 ≤ ((n : ℝ) - 1) * (n * q - s ^ 2) := by nlinarith
  -- lower: (n M - s)^2 ≥ n M^2 - 2 M s + q
  have hlow : n * M ^ 2 - 2 * M * s + q ≤ (n * M - s) ^ 2 := by
    have hA : ∀ i, 0 ≤ (M - x i) * (n * M - s - (M - x i)) := by
      intro i
      apply mul_nonneg (by linarith [hle i])
      have : M - x i ≤ ∑ j, (M - x j) :=
        single_le_sum (f := fun j => M - x j) (fun j _ => by linarith [hle j]) (mem_univ i)
      have e : ∑ j, (M - x j) = n * M - s := by
        rw [sum_sub_distrib]; simp [hs]
      linarith
    have hsum := sum_nonneg fun i (_ : i ∈ univ) => hA i
    have e : ∑ i, (M - x i) * (n * M - s - (M - x i)) =
        (n * M - s) ^ 2 - (n * M ^ 2 - 2 * M * s + q) := by
      have : ∀ i, (M - x i) * (n * M - s - (M - x i)) =
          (n * M - s) * M - (n * M - s) * x i - M ^ 2 + 2 * M * x i - x i ^ 2 := fun i => by ring
      simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← hs, ← hq]
      ring
    linarith
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [div_le_iff₀ hnr]; linarith
  · rw [le_div_iff₀ hnr]
    have := Real.abs_le_sqrt hup
    linarith [le_abs_self (n * M - s)]
  · rw [div_le_iff₀ hnr]
    have hk : √((n * q - s ^ 2) / ((n : ℝ) - 1)) ≤ n * M - s := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      rcases eq_or_lt_of_le (show (1 : ℝ) ≤ n by exact_mod_cast hn) with h | h
      · rw [← h, sub_self, div_zero]; positivity
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
    linarith
