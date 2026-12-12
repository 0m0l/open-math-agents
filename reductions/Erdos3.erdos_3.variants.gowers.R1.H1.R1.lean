import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1
open Erdos3 Filter Real Asymptotics

/-- One density increment by a factor of e, with polynomial cost in log-log length.
The new set may be obtained by rescaling a dense subprogression. -/
def H1 : Prop := ∀ l : ℕ, 5 ≤ l → ∃ d : ℕ, ∀ n N : ℕ, 0 < n →
  (n : ℝ) ^ d ≤ log (log N) →
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree l →
  (N : ℝ) * exp (-(n : ℝ)) < A.card →
  ∃ M : ℕ, ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree l ∧
    log (log N) - (n : ℝ) ^ d ≤ log (log M) ∧
    (M : ℝ) * exp (1 - (n : ℝ)) < B.card

/-- Choose an integer number of increments whose total cost fits in x. -/
def H2 : Prop := ∀ d : ℕ, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
  ∃ n : ℕ, x ^ c ≤ (n : ℝ) ∧ (n : ℝ) * (n : ℝ) ^ d ≤ x

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R1.H1 := by
  intro inc budget l hl
  obtain ⟨d, step⟩ := inc l hl
  have bound : ∀ n N : ℕ, (n : ℝ) * (n : ℝ) ^ d ≤ log (log N) →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree l →
        (A.card : ℝ) ≤ (N : ℝ) * exp (-(n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro N _ A hA _
      simpa using (show (A.card : ℝ) ≤ (N : ℝ) by
        exact_mod_cast (A.card_mono hA).trans_eq (Nat.card_Icc _ _))
    | succ n ih =>
      intro N h A hA free
      by_contra! dense
      rw [Nat.cast_succ, add_mul, one_mul] at h
      have cost : ((n.succ : ℕ) : ℝ) ^ d ≤ log (log N) := by
        rw [Nat.cast_succ]
        exact le_trans (le_add_of_nonneg_left (by positivity)) h
      obtain ⟨M, B, sub, hf, size, gain⟩ :=
        step _ N (Nat.succ_pos n) cost A hA free dense
      rw [Nat.cast_succ] at size gain
      rw [show 1 - ((n : ℝ) + 1) = -(n : ℝ) by ring] at gain
      apply (not_lt_of_ge (ih M _ B sub hf)) gain
      refine le_trans ?_ size
      apply le_sub_iff_add_le.mpr
      refine le_trans (add_le_add_left ?_ _) h
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)
  obtain ⟨c, hc, fit⟩ := budget d
  refine ⟨c, hc, IsBigO.of_bound' ?_⟩
  have tend : Tendsto (fun N : ℕ ↦ log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tend.eventually fit] with N h
  obtain ⟨n, hn, cost⟩ := h
  simp only [Real.norm_natCast, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hn))
    (Nat.cast_nonneg N))
  rw [abs_of_nonneg (Nat.cast_nonneg _), ← Nat.le_floor_iff (by positivity)]
  apply csSup_le'
  rintro _ ⟨A, sub, free, rfl⟩
  exact (Nat.le_floor_iff (by positivity)).mpr (bound n N cost A sub free)

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1
