import OMAReductions.R_OeisA238568_conjecture_1_R1

/-!
# A von Mangoldt criterion for Sun's conjecture

Use the image of the sampling map, so repeated prime counts never give
a proper prime power extra weight. The first estimate concerns this sparse
sample. The second is independent of the sampling map and concerns all
proper prime powers in the enclosing interval. The transfer below bounds
the excess mass by the actual number of successful indices times log (n²).
-/

namespace OMA.R_OeisA238568_conjecture_1_R1_H2_R2

open Finset ArithmeticFunction

/-- Lower bound for the sampled von Mangoldt mass. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 < n →
    (n : ℝ) / 4 <
      ∑ m ∈ (Ico 1 n).image (fun k => n ^ 2 - Nat.primeCounting (k * n)), vonMangoldt m

/-- Upper bound for the contribution of higher prime powers in the full interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n →
    (∑ m ∈ Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2) with ¬ m.Prime,
      vonMangoldt m) ≤ (n : ℝ) / 4

lemma candidate_in_interval {n k : ℕ} (hk : k ∈ Ico 1 n) :
    n ^ 2 - Nat.primeCounting (k * n) ∈ Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2) := by
  have hkn : k * n ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right n (mem_Ico.mp hk).2.le
  exact mem_Icc.mpr ⟨Nat.sub_le_sub_left (Nat.monotone_primeCounting hkn) _, Nat.sub_le _ _⟩

lemma sample_bound (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ (Ico 1 n).image (fun k => n ^ 2 - Nat.primeCounting (k * n)), vonMangoldt m) ≤
      OeisA238568.a n * Real.log (↑(n ^ 2 : ℕ) : ℝ) +
        ∑ m ∈ Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2) with ¬ m.Prime, vonMangoldt m := by
  let s := (Ico 1 n).image (fun k => n ^ 2 - Nat.primeCounting (k * n))
  have hsub : s ⊆ Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2) := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    exact candidate_in_interval hk
  have hcard : (s.filter Nat.Prime).card ≤ OeisA238568.a n := by
    unfold s OeisA238568.a
    rw [filter_image]
    exact card_image_le
  have hlog : 0 ≤ Real.log (↑(n ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (one_le_pow₀ hn : 1 ≤ n ^ 2))
  rw [← sum_filter_add_sum_filter_not s Nat.Prime (fun m => vonMangoldt m)]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ (Real.log (↑(n ^ 2 : ℕ) : ℝ)) ?_).trans ?_
    · intro m hm
      obtain ⟨hms, hp⟩ := mem_filter.mp hm
      rw [vonMangoldt_apply_prime hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos)
        (Nat.cast_le.mpr (mem_Icc.mp (hsub hms)).2)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlog
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
      (fun _ _ _ => vonMangoldt_nonneg)

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1.H2 := by
  intro h₁ h₂ n hn
  have h := (h₁ n hn).trans_le (sample_bound n (by omega))
  by_contra! ha
  rw [Nat.eq_zero_of_le_zero ha, Nat.cast_zero, zero_mul, zero_add] at h
  exact h.not_ge (h₂ n hn)

end OMA.R_OeisA238568_conjecture_1_R1_H2_R2
