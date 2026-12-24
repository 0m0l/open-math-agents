import OMAReductions.R_oeis_a007497_R1_H2_R1_H2_R1
import Mathlib

/-!
Prove `oeis-a007497.R1.H2.R1.H2.R1.H1`:
`∀ n : ℕ, 55 < n → Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n`.

We prove this for all `n ≥ 2` by induction using the elementary harmonic bound
`sigma 1 m ≤ m * (1 + Real.log m)` and `1 + 2 * n * Real.log n ≤ n ^ 2`.
-/

namespace A007497Growth

open OMA.S_oeis_a007497 ArithmeticFunction

private lemma harmonic_le_one_add_log : ∀ m : ℕ, 1 ≤ m →
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
        have h2 : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma sigma_le_mul_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    (sigma 1 m : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [sigma_one_apply]
  have hdiv : (∑ d ∈ m.divisors, (d : ℝ)) = (m : ℝ) * ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : ∑ d ∈ m.divisors, (m : ℝ) * (1 / (d : ℝ)) =
        ∑ d ∈ m.divisors, ((m / d : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdvd (by omega)).ne'
      rw [Nat.cast_div hdvd hd0]
      ring
    rw [hbij]
    have hswap := Nat.sum_div_divisors (f := fun x : ℕ => (x : ℝ)) m
    exact hswap.symm
  have hcast : ((∑ d ∈ m.divisors, d : ℕ) : ℝ) = ∑ d ∈ m.divisors, (d : ℝ) := by
    push_cast; rfl
  rw [hcast, hdiv]
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩
  have hle : ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact mul_le_mul_of_nonneg_left (hle.trans (harmonic_le_one_add_log m hm)) hm_pos.le

private lemma one_add_two_mul_log_le_sq {n : ℕ} (hn : 2 ≤ n) :
    1 + 2 * (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ)) ^ 2 := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) / 2 - 3 / 10 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by linarith)
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
    have h2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  have hmul : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) / 2 - 3 / 10) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  nlinarith

private lemma a_ge_two : ∀ n : ℕ, 2 ≤ a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_ge_two (n + 1)
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hself : a (n + 1) ∈ (a (n + 1)).divisors := Nat.mem_divisors_self _ (by omega)
    have hne : (1 : ℕ) ≠ a (n + 1) := by omega
    have hsub : ({1, a (n + 1)} : Finset ℕ) ⊆ (a (n + 1)).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1
      · exact hself
    have hsum : 1 + a (n + 1) ≤ sigma 1 (a (n + 1)) := by
      rw [sigma_one_apply]
      calc 1 + a (n + 1) = ∑ d ∈ ({1, a (n + 1)} : Finset ℕ), d := by rw [Finset.sum_pair hne]
        _ ≤ ∑ d ∈ (a (n + 1)).divisors, d := Finset.sum_le_sum_of_subset hsub
    simpa [a] using le_trans (by omega : 2 ≤ 1 + a (n + 1)) hsum

private lemma log_a_le : ∀ n : ℕ, 2 ≤ n → Real.log (a n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        -- n = 2, a 2 = 3
        have ha2 : a 2 = 3 := by decide
        rw [ha2]
        have h1 : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ 4) := by
          apply Real.log_le_log (by norm_num)
          norm_num
        rw [Real.log_pow] at h1
        push_cast at h1 ⊢
        linarith
      | succ k =>
        -- step from m = k + 2 to m + 1 = k + 3
        set m := k + 2 with hm_def
        have hm2 : 2 ≤ m := by omega
        have hih := ih hm2
        have ham : 2 ≤ a m := a_ge_two m
        have ham_pos : (0 : ℝ) < (a m : ℝ) := by positivity
        have hlog_am_nn : 0 ≤ Real.log (a m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ a m by omega))
        have ha_succ : a (m + 1) = sigma 1 (a m) := by
          rw [hm_def]; rfl
        have hsig_le : (a (m + 1) : ℝ) ≤ (a m : ℝ) * (1 + Real.log (a m : ℝ)) := by
          rw [ha_succ]
          exact sigma_le_mul_one_add_log (by omega)
        have ha_succ_pos : (0 : ℝ) < (a (m + 1) : ℝ) := by
          have := a_ge_two (m + 1); positivity
        have hstep1 : Real.log (a (m + 1) : ℝ) ≤
            Real.log (a m : ℝ) + Real.log (1 + Real.log (a m : ℝ)) := by
          calc Real.log (a (m + 1) : ℝ)
              ≤ Real.log ((a m : ℝ) * (1 + Real.log (a m : ℝ))) :=
                Real.log_le_log ha_succ_pos hsig_le
            _ = Real.log (a m : ℝ) + Real.log (1 + Real.log (a m : ℝ)) :=
                Real.log_mul ham_pos.ne' (by linarith)
        have hstep2 : Real.log (1 + Real.log (a m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
          have h1 : 1 + Real.log (a m : ℝ) ≤ ((m : ℝ)) ^ 2 := by
            linarith [hih, one_add_two_mul_log_le_sq hm2]
          have h2 : Real.log (1 + Real.log (a m : ℝ)) ≤ Real.log (((m : ℝ)) ^ 2) :=
            Real.log_le_log (by linarith) h1
          rw [Real.log_pow] at h2
          simpa using h2
        have hlog_mono : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ m))
        have hcomb : Real.log (a (m + 1) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
          push_cast
          linarith
        have hfin : 2 * ((m + 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
            2 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        exact hcomb.trans hfin

end A007497Growth

theorem OMA.solution : OMA.R_oeis_a007497_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact A007497Growth.log_a_le n (by omega)
