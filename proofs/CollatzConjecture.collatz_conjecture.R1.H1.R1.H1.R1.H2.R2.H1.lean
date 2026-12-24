import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-! Telescoping: an even step changes `log` by exactly `-log 2`; an odd step `x ↦ 3x + 1`
changes it by `log 3 + log (1 + 1/(3x)) ≤ log 3 + 1/(3x)`.  The `k` visited values are
distinct and `≥ n`, so `∑ 1/x_i ≤ ∑_{j<k} 1/(n+j)` (remove the largest value, which is
`≥ n + (k - 1)`, and induct). -/

namespace CollatzRecipAux

open Finset CollatzConjecture

theorem recip_sum (n : ℕ) (hn : 0 < n) (s : Finset ℕ) :
    (∀ x ∈ s, n ≤ x) →
      ∑ x ∈ s, (1 : ℝ) / (x : ℝ) ≤ ∑ j ∈ range s.card, (1 : ℝ) / ((n + j : ℕ) : ℝ) := by
  refine Finset.induction_on_max s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hall
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert has, card_insert_of_notMem has, sum_range_succ]
    have hs : ∀ x ∈ s, n ≤ x := fun x hx => hall x (mem_insert_of_mem hx)
    have h1 := ih hs
    have hsub : s ⊆ Ico n a := fun x hx => mem_Ico.2 ⟨hs x hx, ha x hx⟩
    have hcard : s.card ≤ a - n := by
      have := card_le_card hsub
      rwa [Nat.card_Ico] at this
    have hna : n ≤ a := hall a (mem_insert_self a s)
    have hle : n + s.card ≤ a := by omega
    have h2 : (1 : ℝ) / (a : ℝ) ≤ 1 / ((n + s.card : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n + s.card by omega)
      · exact_mod_cast hle
    linarith

theorem step_bound (x : ℕ) (hx : 0 < x) :
    Real.log (collatzStep x : ℝ) - Real.log (x : ℝ) ≤
      (if x % 2 = 0 then -Real.log 2 else Real.log 3) + 1 / (3 * (x : ℝ)) := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hpos : 0 < 1 / (3 * (x : ℝ)) := by positivity
  by_cases he : x % 2 = 0
  · rw [if_pos he]
    have hev : Even x := Nat.even_iff.2 he
    have hstep : collatzStep x = x / 2 := by
      unfold collatzStep
      rw [if_pos hev]
    rw [hstep, Nat.cast_div (Nat.dvd_of_mod_eq_zero he) (by norm_num)]
    rw [Real.log_div (ne_of_gt hxr) (by norm_num)]
    push_cast
    linarith
  · rw [if_neg he]
    have hodd : ¬ Even x := fun h => he (Nat.even_iff.1 h)
    have hstep : collatzStep x = 3 * x + 1 := by
      unfold collatzStep
      rw [if_neg hodd]
    rw [hstep]
    push_cast
    have h3x : (0 : ℝ) < 3 * x := by positivity
    have hq : (0 : ℝ) < (3 * x + 1) / (3 * x) := by positivity
    have hl := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (by positivity) (ne_of_gt h3x), Real.log_mul (by norm_num) (ne_of_gt hxr)]
      at hl
    have hfrac : (3 * (x : ℝ) + 1) / (3 * x) - 1 = 1 / (3 * x) := by
      rw [div_sub_one (ne_of_gt h3x)]
      congr 1
      ring
    linarith

end CollatzRecipAux

open CollatzConjecture in
theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro n k hn hge hinj
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ i < k, 0 < collatzStep^[i] n := fun i hi => lt_of_lt_of_le hn (hge i hi)
  -- telescoping
  have htel : Real.log (collatzStep^[k] n : ℝ) - Real.log (n : ℝ) =
      ∑ i ∈ Finset.range k, (Real.log (collatzStep^[i + 1] n : ℝ) -
        Real.log (collatzStep^[i] n : ℝ)) := by
    rw [Finset.sum_range_sub (fun i => Real.log (collatzStep^[i] n : ℝ))]
    simp
  have hterm : ∀ i ∈ Finset.range k,
      Real.log (collatzStep^[i + 1] n : ℝ) - Real.log (collatzStep^[i] n : ℝ) ≤
        (if collatzStep^[i] n % 2 = 0 then -Real.log 2 else Real.log 3) +
          1 / (3 * (collatzStep^[i] n : ℝ)) := by
    intro i hi
    rw [Function.iterate_succ_apply']
    exact CollatzRecipAux.step_bound _ (hpos i (Finset.mem_range.1 hi))
  -- reciprocal sum
  have hinjOn : Set.InjOn (fun i => collatzStep^[i] n) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    exact hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij
  have hrec : ∑ i ∈ Finset.range k, (1 : ℝ) / (collatzStep^[i] n : ℝ) ≤
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((n + j : ℕ) : ℝ) := by
    have himg := Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) hinjOn
    have hcard := Finset.card_image_of_injOn hinjOn
    rw [Finset.card_range] at hcard
    rw [← himg]
    have := CollatzRecipAux.recip_sum n hn ((Finset.range k).image (fun i => collatzStep^[i] n))
      (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact hge i (Finset.mem_range.1 hi))
    rw [hcard] at this
    exact this
  rw [htel]
  calc ∑ i ∈ Finset.range k, (Real.log (collatzStep^[i + 1] n : ℝ) -
          Real.log (collatzStep^[i] n : ℝ))
      ≤ ∑ i ∈ Finset.range k, ((if collatzStep^[i] n % 2 = 0 then -Real.log 2 else Real.log 3) +
          1 / (3 * (collatzStep^[i] n : ℝ))) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range k, if collatzStep^[i] n % 2 = 0 then -Real.log 2 else Real.log 3) +
          (∑ i ∈ Finset.range k, (1 : ℝ) / (collatzStep^[i] n : ℝ)) / 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ (∑ i ∈ Finset.range k, if collatzStep^[i] n % 2 = 0 then -Real.log 2 else Real.log 3) +
          (∑ j ∈ Finset.range k, 1 / ((n + j : ℕ) : ℝ)) / 3 := by
        linarith
