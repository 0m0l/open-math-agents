import OMAReductions.R_mo_206188_R3_H3_R1
import Mathlib

-- Step: hypothesis H3 of the reduction. Split A into k-th powers r^k (r >= 2) and powers b^e
-- (e >= 1). The first part is at most the sum of 1/r^2 over r >= 2, which telescopes against
-- 2/(2r-1) - 2/(2r+1) to at most 2/3. The second part is at most the sum of 6^(-e), at most 1/5.
-- Since 2/3 + 1/5 < 100/101, the bound follows.

theorem OMA.solution : OMA.R_mo_206188_R3_H3_R1.H3 := by
  unfold OMA.R_mo_206188_R3_H3_R1.H3
  intro b k hb hk A hA
  classical
  obtain ⟨N, hdN⟩ : ∃ N, ∀ d ∈ A, d ≤ N := ⟨A.sup id, fun d hd => Finset.le_sup (f := id) hd⟩
  have sq : ∀ M : ℕ, 1 ≤ M →
      ∑ r ∈ Finset.Icc 2 M, (1 : ℚ) / (r : ℚ) ^ 2 ≤ 2 / 3 - 2 / (2 * (M : ℚ) + 1) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty]
      norm_num
    | succ M hM ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), Nat.cast_succ]
      have hx : (0 : ℚ) ≤ M := Nat.cast_nonneg M
      have key : 1 / ((M : ℚ) + 1) ^ 2 ≤ 2 / (2 * (M : ℚ) + 1) - 2 / (2 * ((M : ℚ) + 1) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have geo : ∀ M : ℕ,
      ∑ e ∈ Finset.Icc 1 M, ((1 : ℚ) / 6) ^ e ≤ 1 / 5 - (1 / 5) * ((1 : ℚ) / 6) ^ M := by
    intro M
    induction M with
    | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty]
      norm_num
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), pow_succ]
      linarith
  have hpow : ∀ e : ℕ, e ≤ b ^ e := by
    intro e
    induction e with
    | zero => exact Nat.zero_le _
    | succ e ih =>
      have h0 : 0 < b ^ e := by positivity
      rw [pow_succ]
      nlinarith
  have h1 : ∑ d ∈ A.filter (fun d => ∃ r, 2 ≤ r ∧ d = r ^ k), (1 : ℚ) / (d : ℚ) ≤ 2 / 3 := by
    have hsub : A.filter (fun d => ∃ r, 2 ≤ r ∧ d = r ^ k) ⊆
        ((Finset.Icc 2 (N + 1)).filter (fun r => r ^ k ∈ A)).image (fun r : ℕ => (r ^ k : ℕ)) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdA, r, hr, rfl⟩ := hd
      rw [Finset.mem_image]
      refine ⟨r, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hrk : r ≤ r ^ k := le_self_pow (by omega) (by omega)
      have := hdN _ hdA
      exact ⟨⟨hr, by omega⟩, hdA⟩
    calc ∑ d ∈ A.filter (fun d => ∃ r, 2 ≤ r ∧ d = r ^ k), (1 : ℚ) / (d : ℚ)
        ≤ ∑ d ∈ ((Finset.Icc 2 (N + 1)).filter (fun r => r ^ k ∈ A)).image (fun r : ℕ => (r ^ k : ℕ)),
            (1 : ℚ) / (d : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ r ∈ (Finset.Icc 2 (N + 1)).filter (fun r => r ^ k ∈ A),
            (1 : ℚ) / ((r ^ k : ℕ) : ℚ) :=
          Finset.sum_image (fun x _ y _ h => Nat.pow_left_injective (by omega : k ≠ 0) h)
      _ ≤ ∑ r ∈ (Finset.Icc 2 (N + 1)).filter (fun r => r ^ k ∈ A), (1 : ℚ) / (r : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          have h0 : (0 : ℚ) < (r : ℚ) ^ 2 := by positivity
          have hle : (r : ℚ) ^ 2 ≤ ((r ^ k : ℕ) : ℚ) := by
            push_cast
            exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) hk
          exact one_div_le_one_div_of_le h0 hle
      _ ≤ ∑ r ∈ Finset.Icc 2 (N + 1), (1 : ℚ) / (r : ℚ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ 2 / 3 := by
          have h := sq (N + 1) (by omega)
          have hp : (0 : ℚ) < 2 / (2 * ((N + 1 : ℕ) : ℚ) + 1) := by positivity
          linarith
  have h2 : ∑ d ∈ A.filter (fun d => ¬ ∃ r, 2 ≤ r ∧ d = r ^ k), (1 : ℚ) / (d : ℚ) ≤ 1 / 5 := by
    have hsub : A.filter (fun d => ¬ ∃ r, 2 ≤ r ∧ d = r ^ k) ⊆
        ((Finset.Icc 1 N).filter (fun e => b ^ e ∈ A)).image (fun e : ℕ => (b ^ e : ℕ)) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdA, hnot⟩ := hd
      rcases hA d hdA with h | ⟨e, he, rfl⟩
      · exact absurd h hnot
      · rw [Finset.mem_image]
        refine ⟨e, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        have := hpow e
        have := hdN _ hdA
        exact ⟨⟨he, by omega⟩, hdA⟩
    calc ∑ d ∈ A.filter (fun d => ¬ ∃ r, 2 ≤ r ∧ d = r ^ k), (1 : ℚ) / (d : ℚ)
        ≤ ∑ d ∈ ((Finset.Icc 1 N).filter (fun e => b ^ e ∈ A)).image (fun e : ℕ => (b ^ e : ℕ)),
            (1 : ℚ) / (d : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ e ∈ (Finset.Icc 1 N).filter (fun e => b ^ e ∈ A), (1 : ℚ) / ((b ^ e : ℕ) : ℚ) :=
          Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective (by omega : 2 ≤ b) h)
      _ ≤ ∑ e ∈ (Finset.Icc 1 N).filter (fun e => b ^ e ∈ A), ((1 : ℚ) / 6) ^ e := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [one_div_pow]
          push_cast
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) e)
      _ ≤ ∑ e ∈ Finset.Icc 1 N, ((1 : ℚ) / 6) ^ e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ 1 / 5 := by
          have h := geo N
          have hp : (0 : ℚ) ≤ (1 / 5) * ((1 : ℚ) / 6) ^ N := by positivity
          linarith
  calc ∑ d ∈ A, (1 : ℚ) / (d : ℚ)
      = ∑ d ∈ A.filter (fun d => ∃ r, 2 ≤ r ∧ d = r ^ k), (1 : ℚ) / (d : ℚ) +
          ∑ d ∈ A.filter (fun d => ¬ ∃ r, 2 ≤ r ∧ d = r ^ k), (1 : ℚ) / (d : ℚ) :=
        (Finset.sum_filter_add_sum_filter_not A (fun d => ∃ r, 2 ≤ r ∧ d = r ^ k) _).symm
    _ ≤ 2 / 3 + 1 / 5 := add_le_add h1 h2
    _ < 100 / 101 := by norm_num
