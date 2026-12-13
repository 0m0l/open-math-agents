import OMAReductions.R_oeis_a073918_R1
import Mathlib

-- Step oeis-a073918.R1.H2: hypothesis H2 of reduction oeis-a073918.R1

/-!
`p_n / n → ∞`. From Mathlib's `θ(x) ≤ log 4 · x` we get `π(x) log x ≤ (3/2) x`
for large `x` (split the primes at `x^(19/20)`). At `x = p_n` we have `π(p_n) = n + 1`,
so `p_n ≤ C n` would give `(n + 1) log p_n ≤ (3/2) C n`, that is `log p_n < (3/2) C`,
which fails once `n` is large.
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

theorem OMA.solution : OMA.R_oeis_a073918_R1.H2 := by
  unfold OMA.R_oeis_a073918_R1.H2
  intro C
  obtain ⟨X, hX⟩ := O10Cheb.pi_log_le
  refine ⟨max X ⌈Real.exp (3 / 2 * C)⌉₊, fun n hn => ?_⟩
  by_contra hle
  push Not at hle
  set p := Nat.nth Nat.Prime n with hp
  have hp2 : n + 2 ≤ p := Nat.add_two_le_nth_prime n
  have hXp : X ≤ p := by have := le_max_left X ⌈Real.exp (3 / 2 * C)⌉₊; omega
  have hb := hX p hXp
  have hcount : Nat.primeCounting p = n + 1 := by
    have h1 : Nat.primeCounting' p = n := by rw [hp]; exact Nat.primeCounting'_nth_eq n
    have hpp : p.Prime := Nat.prime_nth_prime n
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
      ← Nat.primeCounting', h1, if_pos hpp]
  rw [hcount] at hb
  have hpR : (p : ℝ) ≤ C * n := by exact_mod_cast hle
  have hppos : (0 : ℝ) < p := by have : 0 < p := by omega
                                 exact_mod_cast this
  have hlogp : Real.log p < 3 / 2 * C := by
    have h1 : ((n : ℝ) + 1) * Real.log p ≤ 3 / 2 * (C * n) := by
      push_cast at hb; nlinarith
    have hl0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    by_contra h2; push Not at h2
    have hlpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left h2 hn0]
  have hexp : (p : ℝ) < Real.exp (3 / 2 * C) := by
    rw [← Real.exp_log hppos]; exact Real.exp_lt_exp.mpr hlogp
  have hceil : Real.exp (3 / 2 * C) ≤ (⌈Real.exp (3 / 2 * C)⌉₊ : ℝ) := Nat.le_ceil _
  have hK : ⌈Real.exp (3 / 2 * C)⌉₊ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have : (p : ℝ) < n := by
    calc (p : ℝ) < _ := hexp
      _ ≤ _ := hceil
      _ < (n : ℝ) := by exact_mod_cast hK
  have : p < n := by exact_mod_cast this
  omega
