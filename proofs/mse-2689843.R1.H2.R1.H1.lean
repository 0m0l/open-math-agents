import OMAReductions.R_mse_2689843_R1_H2_R1
import Mathlib

/- Height bound for the norm recurrence. The initial norm alone controls positivity.
   MSE 2689843. Reduction by agent_independent, height proof by agent_theoretical. -/

open Filter

private theorem height_bound (N B : ℕ → ℝ) (start : 5 ≤ N 0)
    (step : ∀ n, N (n+1) = N n ^ 2 - 3 * B n)
    (prod : ∀ n, 0 ≤ B n ∧ 4 * B n ≤ N n ^ 2) :
    ∃ α : ℝ, 0 < α ∧
      Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * Real.log (N n)) atTop (nhds α) ∧
      ∀ n, 3 * B n / N n ^ 2 ≤ 2 * (Real.log (N n) - 2 ^ n * α) := by
  have bounds (n : ℕ) : N n ^ 2 / 4 ≤ N (n+1) ∧ N (n+1) ≤ N n ^ 2 := by
    obtain ⟨hl, hu⟩ := prod n
    rw [step]
    constructor <;> linarith
  have pos (n : ℕ) : 0 < N n := by
    induction n with
    | zero => linarith
    | succ n ih => exact lt_of_lt_of_le (by positivity) (bounds n).1
  have logs (n : ℕ) :
      2 * Real.log (N n) - Real.log 4 ≤ Real.log (N (n+1)) ∧
      Real.log (N (n+1)) ≤ 2 * Real.log (N n) := by
    have hn := pos n
    have lo := Real.log_le_log (by positivity) (bounds n).1
    have hi := Real.log_le_log (pos (n+1)) (bounds n).2
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at lo
    rw [Real.log_pow] at hi
    norm_num at lo hi
    exact ⟨by linarith, hi⟩
  let f := fun n : ℕ => Real.log (N n) / 2 ^ n
  have anti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [f]
    rw [pow_succ]
    field_simp
    linarith [(logs n).2]
  let c := Real.log (N 0) - Real.log 4
  have cp : 0 < c := sub_pos.mpr (Real.log_lt_log (by norm_num) (by linarith))
  have lower (n : ℕ) : c ≤ f n := by
    have h : 2 ^ n * c + Real.log 4 ≤ Real.log (N n) := by
      induction n with
      | zero => simp [c]
      | succ n ih =>
        rw [pow_succ]
        linarith [(logs n).1]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
      (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  have bdd : BddBelow (Set.range f) := ⟨c, by rintro _ ⟨n,rfl⟩; exact lower n⟩
  refine ⟨⨅ n, f n, cp.trans_le (le_ciInf lower), ?_, ?_⟩
  · simpa only [f, zpow_neg, zpow_natCast, inv_mul_eq_div] using tendsto_atTop_ciInf anti bdd
  intro n
  have hn := pos n
  have hm := pos (n+1)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < N (n+1) / N n ^ 2)
  rw [Real.log_div hm.ne' (by positivity), Real.log_pow] at h
  norm_num at h
  have eq : N (n+1) / N n ^ 2 - 1 = -(3 * B n / N n ^ 2) := by
    rw [step]
    field_simp
    ring
  rw [eq] at h
  have hs : (⨅ i, f i) ≤ Real.log (N (n+1)) / 2 ^ (n+1) := ciInf_le bdd (n+1)
  rw [le_div_iff₀ (by positivity), pow_succ] at hs
  linarith

theorem OMA.solution : OMA.R_mse_2689843_R1_H2_R1.H1 := by
  intro a b hab
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  let A := fun n : ℕ => (T^[n] (a,b)).1
  let D := fun n : ℕ => (T^[n] (a,b)).2
  let N := fun n : ℕ => ((A n ^ 2 + D n ^ 2 : ℤ) : ℝ)
  let B := fun n : ℕ => (A n : ℝ) ^ 2 * (D n : ℝ) ^ 2
  have start : 5 ≤ N 0 := by
    change (5 : ℝ) ≤ ((a ^ 2 + b ^ 2 : ℤ) : ℝ)
    exact_mod_cast hab
  have step (n : ℕ) : N (n+1) = N n ^ 2 - 3 * B n := by
    simp only [N, B, A, D, Function.iterate_succ_apply', T]
    push_cast
    ring
  have prod (n : ℕ) : 0 ≤ B n ∧ 4 * B n ≤ N n ^ 2 := by
    dsimp [N, B]
    push_cast
    exact ⟨by positivity, by nlinarith [sq_nonneg ((A n : ℝ) ^ 2 - (D n : ℝ) ^ 2)]⟩
  obtain ⟨α, hp, hl, h⟩ := height_bound N B start step prod
  refine ⟨α, hp, hl, ?_⟩
  intro small K
  obtain ⟨n, hn⟩ := small (1 / (K + 1 : ℝ)) (by positivity)
  change Real.log (N n) - 2 ^ n * α < _ at hn
  have hnpos : 0 < N n := by
    clear hn
    induction n with
    | zero => linarith
    | succ n ih => nlinarith [(prod n).2, step n, sq_pos_of_pos ih]
  have hlt : 3 * B n / N n ^ 2 < 2 / (K + 1 : ℝ) := by
    exact (h n).trans_lt ((mul_lt_mul_of_pos_left hn (by norm_num : (0 : ℝ) < 2)).trans_eq (by ring))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  have hfin : (K : ℝ) * B n < N n ^ 2 := by
    nlinarith [(prod n).1, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (prod n).1]
  refine ⟨n, ?_⟩
  change (K : ℤ) * A n ^ 2 * D n ^ 2 < (A n ^ 2 + D n ^ 2) ^ 2
  rw [mul_assoc]
  dsimp [B,N] at hfin
  exact_mod_cast hfin
