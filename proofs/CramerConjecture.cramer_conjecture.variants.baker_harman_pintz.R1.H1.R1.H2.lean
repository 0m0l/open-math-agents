import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_baker_harman_pintz_R1_H1_R1
import Mathlib
-- Step CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.H2: hypothesis H2 of reduction CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1
-- Credit: @ivillar
/-!
# A second difference of the integrated Chebyshev sum dominates the central mass
With `F n = ∑_{k < n} Λ k * (n - k)`, the second difference `F (a + 2h) - 2 F (a + h) + F a` equals
`∑_{k < a + 2h} Λ k * (w k)`, where `w k = (a + 2h - k)⁺ - 2 (a + h - k)⁺ + (a - k)⁺` is the tent
function of height `h` centred at `a + h`. The weight `w` is nonnegative and at least `h / 2` on the
central window, and `Λ` is nonnegative.
-/
namespace CramerTentStep
open Real Filter ArithmeticFunction Finset
lemma extend_sum (g : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    ∑ k ∈ range n, g k * ((n : ℝ) - k) = ∑ k ∈ range N, g k * max ((n : ℝ) - k) 0 := by
  calc ∑ k ∈ range n, g k * ((n : ℝ) - k)
      = ∑ k ∈ range n, g k * max ((n : ℝ) - k) 0 := sum_congr rfl fun k hk => by
        rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hk).le))]
    _ = _ := sum_subset (range_subset_range.mpr hn) fun k _ hk => by
      rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr
        (not_lt.mp fun h => hk (mem_range.mpr h)))), mul_zero]
theorem tent_general (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (a h : ℕ) :
    (h : ℝ) / 2 * (∑ k ∈ Ico (a + h - h / 2) (a + h + h / 2), g k) ≤
      (∑ k ∈ range (a + 2 * h), g k * (((a + 2 * h : ℕ) : ℝ) - k)) -
        2 * (∑ k ∈ range (a + h), g k * (((a + h : ℕ) : ℝ) - k)) +
        ∑ k ∈ range a, g k * ((a : ℝ) - k) := by
  have hH : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hm1 : 2 * ((h / 2 : ℕ) : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast Nat.mul_div_le h 2
  set w : ℕ → ℝ := fun k => max (((a + 2 * h : ℕ) : ℝ) - k) 0 - 2 * max (((a + h : ℕ) : ℝ) - k) 0 +
      max ((a : ℝ) - k) 0 with hw
  rw [extend_sum g (le_refl (a + 2 * h)), extend_sum g (show a + h ≤ a + 2 * h by omega),
    extend_sum g (show a ≤ a + 2 * h by omega), mul_sum (a := (2 : ℝ)), ← sum_sub_distrib,
    ← sum_add_distrib, sum_congr rfl (f := fun k => g k * max (((a + 2 * h : ℕ) : ℝ) - k) 0 -
      2 * (g k * max (((a + h : ℕ) : ℝ) - k) 0) + g k * max ((a : ℝ) - k) 0)
      (g := fun k => g k * w k) (fun k _ => by simp only [hw]; ring)]
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    simp only [hw]
    push_cast
    simp only [max_def]
    split_ifs <;> linarith
  have hsub : Ico (a + h - h / 2) (a + h + h / 2) ⊆ range (a + 2 * h) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_range]
    have := Nat.div_le_self h 2
    omega
  calc (h : ℝ) / 2 * (∑ k ∈ Ico (a + h - h / 2) (a + h + h / 2), g k)
      = ∑ k ∈ Ico (a + h - h / 2) (a + h + h / 2), g k * ((h : ℝ) / 2) := by
        rw [mul_sum]
        exact sum_congr rfl (fun k _ => by ring)
    _ ≤ ∑ k ∈ Ico (a + h - h / 2) (a + h + h / 2), g k * w k := by
        refine sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left ?_ (hg k))
        rw [mem_Ico] at hk
        have hx1 : (a : ℝ) + h - ((h / 2 : ℕ) : ℝ) ≤ k := by
          have h2 : (a : ℝ) + h ≤ (k : ℝ) + ((h / 2 : ℕ) : ℝ) := by
            exact_mod_cast (show a + h ≤ k + h / 2 by omega)
          linarith
        have hx2 : (k : ℝ) + 1 ≤ (a : ℝ) + h + ((h / 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_iff_add_one_le.mp hk.2
        simp only [hw]
        push_cast
        simp only [max_def]
        split_ifs <;> linarith
    _ ≤ ∑ k ∈ range (a + 2 * h), g k * w k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (hg k) (hw0 k))
theorem tent :
  let F (n : ℕ) := ∑ k ∈ range n, (Λ k : ℝ) * ((n : ℝ) - k)
  ∀ a h : ℕ, (h : ℝ)/2 * (∑ k ∈ Ico (a+h-h/2) (a+h+h/2), (Λ k : ℝ)) ≤
    F (a+2*h) - 2*F (a+h) + F a := by
  intro F a h
  exact tent_general (fun k => (Λ k : ℝ)) (fun k => vonMangoldt_nonneg) a h
end CramerTentStep
theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_baker_harman_pintz_R1_H1_R1.H2 :=
  CramerTentStep.tent
