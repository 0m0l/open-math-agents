import OMAStatements.S_arxiv_2305_18058
import Mathlib

namespace OMA.P_arxiv_2305_18058
open Finset

theorem sumA (n : ℕ) : ∑ t ∈ range (n + 1), ((n.choose t : ℕ) : ℚ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

theorem sumB (n : ℕ) : ∑ t ∈ range (n + 1), (t : ℚ) * (n.choose t : ℕ) = n * 2 ^ (n - 1) := by
  exact_mod_cast Nat.sum_range_mul_choose n

theorem sumC (m : ℕ) :
    ∑ t ∈ range (m + 3), t.choose 2 * (m + 2).choose t = (m + 2).choose 2 * 2 ^ m := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [show Nat.choose 1 2 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl]
  simp only [zero_mul, add_zero]
  rw [← Nat.sum_range_choose m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := Nat.choose_mul (n := m + 2) (k := i + 1 + 1) (s := 2) (by omega)
  have e1 : m + 2 - 2 = m := by omega
  have e2 : i + 1 + 1 - 2 = i := by omega
  rw [e1, e2] at h
  rw [mul_comm]
  exact h

theorem sumC' (m : ℕ) :
    ∑ t ∈ range (m + 3), ((t.choose 2 : ℕ) : ℚ) * ((m + 2).choose t : ℕ) =
      ((m + 2).choose 2 : ℕ) * 2 ^ m := by
  exact_mod_cast sumC m

theorem FG (g t : ℕ) :
    (((g + 1 - t).choose 2 : ℕ) : ℚ) + (((t - g).choose 2 : ℕ) : ℚ) =
      ((t.choose 2 : ℕ) : ℚ) - g * t + g * (g + 1) / 2 := by
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
  rcases le_or_gt t g with h | h
  · have e1 : ((g + 1 - t : ℕ) : ℚ) = g + 1 - t := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : t - g = 0 := by omega
    rw [e1, e2]
    push_cast
    ring
  · have e1 : g + 1 - t = 0 := by omega
    have e2 : ((t - g : ℕ) : ℚ) = t - g := by
      rw [Nat.cast_sub (by omega)]
    rcases Nat.lt_or_ge (g + 1) t with h2 | h2
    · rw [e1, e2]; push_cast; ring
    · have e3 : t = g + 1 := by omega
      subst e3
      rw [e2]; simp; ring

theorem key (g : ℕ) :
    2 * ∑ t ∈ range (g + 1), (((g + 1 + 1 - t).choose 2 : ℕ) : ℚ) * ((2 * (g + 1) + 1).choose t : ℕ) =
      2 * ((g + 1 : ℕ) * 4 ^ g) := by
  set n := 2 * (g + 1) + 1 with hn
  set F : ℕ → ℚ := fun t => (((g + 1 + 1 - t).choose 2 : ℕ) : ℚ) with hF
  set G : ℕ → ℚ := fun t => (((t - (g + 1)).choose 2 : ℕ) : ℚ) with hG
  set Cn : ℕ → ℚ := fun t => ((n.choose t : ℕ) : ℚ) with hCn
  have stepA : ∑ t ∈ range (g + 1), F t * Cn t = ∑ t ∈ range (n + 1), F t * Cn t := by
    rw [← Finset.sum_range_add_sum_Ico _ (show g + 1 ≤ n + 1 by omega)]
    rw [Finset.sum_eq_zero (s := Ico (g + 1) (n + 1)), add_zero]
    intro t ht
    rw [Finset.mem_Ico] at ht
    simp only [hF]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have stepB : ∑ t ∈ range (n + 1), G t * Cn t = ∑ t ∈ range (n + 1), F t * Cn t := by
    rw [← Finset.sum_range_reflect (fun t => F t * Cn t) (n + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [hF, hG, hCn]
    have e1 : g + 1 + 1 - (n + 1 - 1 - j) = j - (g + 1) := by omega
    have e2 : n + 1 - 1 - j = n - j := by omega
    rw [e1, e2, Nat.choose_symm (by omega)]
  have stepC : ∀ t ∈ range (n + 1), (F t + G t) * Cn t =
      ((t.choose 2 : ℕ) : ℚ) * Cn t - ((g + 1 : ℕ) : ℚ) * ((t : ℚ) * Cn t) +
        ((g + 1 : ℕ) : ℚ) * ((g + 1 : ℕ) + 1) / 2 * Cn t := by
    intro t _
    simp only [hF, hG]
    rw [FG (g + 1) t]
    ring
  have h2 : 2 * ∑ t ∈ range (n + 1), F t * Cn t = ∑ t ∈ range (n + 1), (F t + G t) * Cn t := by
    rw [two_mul]
    nth_rewrite 2 [← stepB]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [stepA, h2, Finset.sum_congr rfl stepC, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hA := sumA n
  have hB := sumB n
  have hC := sumC' (2 * g + 1)
  have en : 2 * g + 1 + 3 = n + 1 := by omega
  have en2 : 2 * g + 1 + 2 = n := by omega
  rw [en, en2] at hC
  simp only [hCn]
  rw [hA, hB, hC, Nat.cast_choose_two]
  have e3 : n - 1 = 2 * g + 2 := by omega
  rw [e3, hn]
  push_cast
  have p1 : (2 : ℚ) ^ (2 * (g + 1) + 1) = 8 * 4 ^ g := by
    rw [show 2 * (g + 1) + 1 = 2 * g + 3 by ring, pow_add, pow_mul]; norm_num; ring
  have p2 : (2 : ℚ) ^ (2 * g + 2) = 4 * 4 ^ g := by
    rw [pow_add, pow_mul]; norm_num; ring
  have p3 : (2 : ℚ) ^ (2 * g + 1) = 2 * 4 ^ g := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [p1, p2, p3]
  ring

end OMA.P_arxiv_2305_18058

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  have k := OMA.P_arxiv_2305_18058.key h
  have k2 : ∑ t ∈ Finset.range (h + 1), (((h + 1 + 1 - t).choose 2 : ℕ) : ℚ) *
      ((2 * (h + 1) + 1).choose t : ℕ) = ((h + 1 : ℕ) * 4 ^ h : ℚ) := by linarith
  have e : h + 1 - 1 = h := by omega
  rw [e]
  exact_mod_cast k2
