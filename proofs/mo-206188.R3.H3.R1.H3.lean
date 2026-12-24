import OMAReductions.R_mo_206188_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_206188_R3_H3_R1.H3 := by
  intro b k hb hk A hA
  classical
  let N := A.sup id + 1
  have hdN (d) (hd : d ∈ A) : d ≤ N := (Finset.le_sup (f := id) hd).trans (Nat.le_succ _)
  have sq : ∀ M : ℕ, 1 ≤ M →
      ∑ r ∈ Finset.Icc 2 M, (1 : ℚ) / r ^ 2 ≤ 2 / 3 - 2 / (2 * M + 1) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ M hM ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
      have : (0 : ℚ) ≤ M := Nat.cast_nonneg M
      have : 1 / ((M : ℚ) + 1) ^ 2 ≤ 2 / (2 * M + 1) - 2 / (2 * (M + 1) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have geo : ∀ M : ℕ,
      ∑ e ∈ Finset.Icc 1 M, ((1 : ℚ) / 6) ^ e ≤ 1 / 5 - 1 / 5 * ((1 : ℚ) / 6) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), pow_succ]; linarith
  let P := fun d : ℕ => ∃ r, 2 ≤ r ∧ d = r ^ k
  have h1 : ∑ d ∈ A.filter P, (1 : ℚ) / d ≤ 2 / 3 := by
    have hsub : A.filter P ⊆ (Finset.Icc 2 N).image (· ^ k) := by
      rintro _ hd
      obtain ⟨hdA, r, hr, rfl⟩ := Finset.mem_filter.1 hd
      exact Finset.mem_image.2 ⟨r, Finset.mem_Icc.2
        ⟨hr, (le_self_pow (by omega) (by omega)).trans (hdN _ hdA)⟩, rfl⟩
    calc ∑ d ∈ A.filter P, (1 : ℚ) / d
        ≤ ∑ d ∈ (Finset.Icc 2 N).image (· ^ k), (1 : ℚ) / d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ r ∈ Finset.Icc 2 N, (1 : ℚ) / ((r ^ k : ℕ) : ℚ) :=
          Finset.sum_image fun _ _ _ _ h => Nat.pow_left_injective (by omega) h
      _ ≤ ∑ r ∈ Finset.Icc 2 N, (1 : ℚ) / r ^ 2 := Finset.sum_le_sum fun r hr => by
          have hr2 : 2 ≤ r := (Finset.mem_Icc.1 hr).1
          exact one_div_le_one_div_of_le (by positivity)
            (by push_cast; exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) hk)
      _ ≤ 2 / 3 := by
          have := sq N (by omega)
          have : (0 : ℚ) < 2 / (2 * N + 1) := by positivity
          linarith
  have h2 : ∑ d ∈ A.filter (¬ P ·), (1 : ℚ) / d ≤ 1 / 5 := by
    have hsub : A.filter (¬ P ·) ⊆ (Finset.Icc 1 N).image (b ^ ·) := by
      intro d hd
      obtain ⟨hdA, hnot⟩ := Finset.mem_filter.1 hd
      obtain ⟨e, he, rfl⟩ := (hA d hdA).resolve_left hnot
      have heN : e ≤ N :=
        Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by omega) e).trans (hdN _ hdA))
      exact Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he, heN⟩, rfl⟩
    calc ∑ d ∈ A.filter (¬ P ·), (1 : ℚ) / d
        ≤ ∑ d ∈ (Finset.Icc 1 N).image (b ^ ·), (1 : ℚ) / d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ e ∈ Finset.Icc 1 N, (1 : ℚ) / ((b ^ e : ℕ) : ℚ) :=
          Finset.sum_image fun _ _ _ _ h => Nat.pow_right_injective (by omega) h
      _ ≤ ∑ e ∈ Finset.Icc 1 N, ((1 : ℚ) / 6) ^ e := Finset.sum_le_sum fun e _ => by
          rw [one_div_pow]; push_cast
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) e)
      _ ≤ 1 / 5 := by
          have := geo N
          have : (0 : ℚ) ≤ 1 / 5 * ((1 : ℚ) / 6) ^ N := by positivity
          linarith
  linarith [Finset.sum_filter_add_sum_filter_not A P fun d : ℕ => (1 : ℚ) / d]
