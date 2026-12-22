import OMAReductions.R_oeis_a120934_R2
import Mathlib

-- Step oeis-a120934.R2.H2: hypothesis H2 of reduction oeis-a120934.R2

/-!
Chebyshev-type bound `π(x) log x ≤ (3/2) x` for large `x`, from Mathlib's
`θ(x) ≤ log 4 · x`. Split the primes up to `x` at `y = x^(19/20)`: at most `y`
lie below `y`, and each one above has `log p ≥ (19/20) log x`. Hence
`π(x) log x ≤ y log x + (20/19) log 4 · x`, and `y log x ≤ x / 25` eventually
because `log x = o(x^(1/20))`. Finally `(20/19) log 4 + 1/25 < 3/2`.
-/

namespace O10Cheb
open Real Filter

/-- Primes up to `n`: those at most `y` number at most `y`, the others have `log p ≥ log y`. -/
lemma pi_mul_log_le (n : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (Nat.primeCounting n : ℝ) * Real.log y ≤ y * Real.log y + Chebyshev.theta n := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting, Chebyshev.theta_eq_sum_primesLE_log]
  set S := Nat.primesLE n
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p : ℕ => (p : ℝ) ≤ y)
  have hA : ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have h1 : (S.filter (fun p : ℕ => (p : ℝ) ≤ y)) ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp : p.Prime := Nat.prime_of_mem_primesLE hp.1
      rw [Finset.mem_Icc]
      exact ⟨hpp.one_lt.le, Nat.le_floor hp.2⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    calc ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
          exact_mod_cast (by omega : (S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card ≤ ⌊y⌋₊)
      _ ≤ y := Nat.floor_le (by linarith)
  have hB : ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y ≤
      ∑ p ∈ S, Real.log p := by
    calc ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y
        = ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log y := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Real.log_le_log (by linarith) (by linarith [not_le.mp hp.2])
      _ ≤ ∑ p ∈ S, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact Real.log_natCast_nonneg p
  have hc : (S.card : ℝ) = ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
      ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hc, add_mul]
  nlinarith [mul_le_mul_of_nonneg_right hA hly]

lemma log_four_lt : Real.log 4 < 1.3862943617 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_lt_d9]

/-- Eventually `π(x) log x ≤ (3/2) x`. -/
lemma pi_log_le : ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    (Nat.primeCounting x : ℝ) * Real.log x ≤ 3 / 2 * x := by
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).bound
    (show (0 : ℝ) < 1 / 25 by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ ‖Real.log x‖ ≤ 1 / 25 * ‖x ^ (1 / 20 : ℝ)‖ :=
    (eventually_ge_atTop 2).and hlo
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨X0, fun x hx => ?_⟩
  obtain ⟨hx2, hlog⟩ := hX0 x hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ (x : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_nonneg hxpos.le _
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg hr0] at hlog
  set y : ℝ := (x : ℝ) ^ (19 / 20 : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogy : Real.log y = 19 / 20 * Real.log x := by
    rw [hy, Real.log_rpow hxpos]
  have hmain := pi_mul_log_le x y hy1
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (x : ℝ)) hxpos.le
  have hyx : y * (x : ℝ) ^ (1 / 20 : ℝ) = x := by
    rw [hy, ← Real.rpow_add hxpos]; norm_num
  have hy0 : 0 ≤ y := by linarith
  have h4 := log_four_lt
  rw [hlogy] at hmain
  -- π log x ≤ y log x + (20/19) θ
  have hA : (Nat.primeCounting x : ℝ) * Real.log x ≤ y * Real.log x + 20 / 19 * (Real.log 4 * x) := by
    nlinarith
  have hB : y * Real.log x ≤ x / 25 := by
    calc y * Real.log x ≤ y * (1 / 25 * (x : ℝ) ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hy0
      _ = (y * (x : ℝ) ^ (1 / 20 : ℝ)) / 25 := by ring
      _ = x / 25 := by rw [hyx]
  nlinarith

end O10Cheb

theorem OMA.solution : OMA.R_oeis_a120934_R2.H2 := O10Cheb.pi_log_le
