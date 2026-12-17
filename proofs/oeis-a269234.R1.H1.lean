import OMAReductions.R_oeis_a269234_R1

-- Step oeis-a269234.R1.H1: hypothesis H1 of reduction oeis-a269234.R1
-- Nat.log 3 x is at most Real.log x, so the integer property implies the real one pointwise,
-- and a property implied by a density-one property has density one (squeeze between the counts and N).

namespace OMAHelp_a269234

lemma natlog_le (x : ℕ) : (Nat.log 3 x : ℝ) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have h3 : 3 ^ Nat.log 3 x ≤ x := Nat.pow_log_le_self 3 hx.ne'
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3r : ((3 : ℝ) ^ Nat.log 3 x) ≤ (x : ℝ) := by exact_mod_cast h3
  have hlog := Real.log_le_log (by positivity) h3r
  rw [Real.log_pow] at hlog
  have hL : (0 : ℝ) ≤ Nat.log 3 x := Nat.cast_nonneg _
  nlinarith

lemma dens (Q Q' : ℕ → Prop) (hQ : ∀ n, Q n → Q' n)
    (h : Filter.Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / N)
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} : ℝ) / N)
      Filter.atTop (nhds 1) := by
  have sub : ∀ N : ℕ, {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} ⊆ ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) := by
    intro N n hn
    simp only [Set.mem_setOf_eq] at hn
    simp [hn.1, hn.2.1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hs : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} :=
      fun n hn => ⟨hn.1, hn.2.1, hQ n hn.2.2⟩
    exact Nat.cast_le.mpr (Set.ncard_le_ncard hs ((Finset.finite_toSet _).subset (sub N)))
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    have := Set.ncard_le_ncard (sub N) (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Nat.card_Icc] at this
    exact Nat.cast_le.mpr (by omega)

end OMAHelp_a269234

open OMA.S_oeis_a269234 OMAHelp_a269234 in
theorem OMA.solution : OMA.R_oeis_a269234_R1.H1 := by
  intro h
  refine dens _ _ (fun n hn => ?_) h
  have h1 := natlog_le (e n)
  have h0 : (0 : ℝ) ≤ Nat.log 3 (e n) := Nat.cast_nonneg _
  have hn' : (a n : ℝ) < 4 * (Nat.log 3 (e n) : ℝ) ^ 2 := by exact_mod_cast hn
  nlinarith
