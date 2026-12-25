import OMAReductions.R_oeis_a073330_R1
import Mathlib

/-!
# A073330: parity drift versus loss from rounding

Credit: @Zihanbubu. Source: https://oeis.org/A073330, using the
stopping convention of #139945. The ideal signed drop in log height
is log pi for an even step and its negative for an odd step. We keep
the endpoint in the correction: even a nonterminating starting point
(a = 0, no steps sampled) satisfies the finite telescoping identity.
-/

namespace OMA.R_oeis_a073330_R1_H2_R1
open OMA.S_oeis_a073330 Filter Topology Finset

def H1 : Prop :=
  Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, Real.log k) / (N * Real.log N)) atTop (𝓝 1)

/-- Mean ideal log drop per counted position, pooling the trajectories. -/
def H2 : Prop :=
  let w (x : ℕ) := if Even x then Real.log Real.pi else -Real.log Real.pi
  let B (k : ℕ) := ∑ j ∈ range (a k - 1), w (step^[j] k)
  ∃ C : ℝ, 2.8 ≤ C ∧ C < 2.9 ∧
    Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, B k) /
      ((∑ k ∈ Icc 1 N, a k : ℕ) : ℝ)) atTop (𝓝 (1/C))

/-- Aggregate correction for the terminal height and the floor operation. -/
def H3 : Prop :=
  let w (x : ℕ) := if Even x then Real.log Real.pi else -Real.log Real.pi
  let loss (x : ℕ) := Real.log x - Real.log (step x) - w x
  let R (k : ℕ) := Real.log (step^[a k - 1] k) +
    ∑ j ∈ range (a k - 1), loss (step^[j] k)
  Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, R k) / (N * Real.log N)) atTop (𝓝 0)

theorem initial_height : H1 := by
  have lim : Tendsto (fun n : ℕ => (1:ℝ) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lo := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub lim
  rw [sub_zero] at lo
  unfold H1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have n1 : (1:ℝ) < n := by exact_mod_cast hn
    have n0 : (0:ℝ) < n := by linarith
    have lg := Real.log_pos n1
    have eq : (∑ k ∈ Icc 1 n, Real.log k) = Real.log (n.factorial : ℝ) := by
      rw [← Real.log_prod (by
        intro x hx
        have hx' := (mem_Icc.mp hx).1
        exact_mod_cast (show x ≠ 0 by omega))]
      rw [← Nat.cast_prod, ← Ico_add_one_right_eq_Icc, prod_Ico_id_eq_factorial]
    change 1 - 1 / Real.log n ≤ _
    rw [eq, le_div_iff₀ (by positivity : 0 < (n:ℝ) * Real.log n)]
    have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have p := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    rw [show (1 - 1 / Real.log n) * ((n:ℝ) * Real.log n) =
      n * Real.log n - n by field_simp]
    linarith
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have n1 : (1:ℝ) < n := by exact_mod_cast hn
    have lg := Real.log_pos n1
    have upper : (∑ k ∈ Icc 1 n, Real.log k) ≤ ∑ _k ∈ Icc 1 n, Real.log n := by
      refine sum_le_sum fun k hk => Real.log_le_log ?_ ?_
      · exact_mod_cast (mem_Icc.mp hk).1
      · exact_mod_cast (mem_Icc.mp hk).2
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ) * Real.log n), one_mul]
    simpa [Nat.card_Icc] using upper

theorem account (w : ℕ → ℝ) (k t : ℕ) :
    (∑ j ∈ range t, w (step^[j] k)) +
      (Real.log (step^[t] k) + ∑ j ∈ range t,
        (Real.log (step^[j] k) - Real.log (step (step^[j] k)) - w (step^[j] k))) =
    Real.log k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ, Function.iterate_succ_apply']
    linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a073330_R1.H2 := by
  intro initial drift correction
  obtain ⟨C, low, high, rate⟩ := drift
  have cp : 0 < C := by linarith
  refine ⟨C, low, high, ?_⟩
  let w (x : ℕ) := if Even x then Real.log Real.pi else -Real.log Real.pi
  let B (k : ℕ) := ∑ j ∈ range (a k - 1), w (step^[j] k)
  let loss (x : ℕ) := Real.log x - Real.log (step x) - w x
  let R (k : ℕ) := Real.log (step^[a k - 1] k) +
    ∑ j ∈ range (a k - 1), loss (step^[j] k)
  let U (n : ℕ) := ∑ k ∈ Icc 1 n, B k
  let A (n : ℕ) : ℝ := ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ)
  have total : Tendsto (fun n : ℕ => U n / (n * Real.log n)) atTop (𝓝 1) := by
    have v := initial.sub correction
    rw [sub_zero] at v
    refine v.congr' (Eventually.of_forall fun n => ?_)
    change (∑ k ∈ Icc 1 n, Real.log k) / (n * Real.log n) -
      (∑ k ∈ Icc 1 n, R k) / (n * Real.log n) = _
    rw [← sub_div, ← sum_sub_distrib]
    unfold U
    congr 1
    refine sum_congr rfl fun k _ => ?_
    exact sub_eq_iff_eq_add.mpr (account w k (a k - 1)).symm
  change Tendsto (fun n : ℕ => U n / A n) atTop (𝓝 (1/C)) at rate
  have v := (total.div rate (by positivity)).div_const C
  rw [show (1:ℝ) / (1/C) / C = 1 by field_simp] at v
  refine v.congr' ?_
  filter_upwards [rate.eventually (lt_mem_nhds (by positivity : (0:ℝ) < 1/C)),
    eventually_gt_atTop (1:ℕ)] with n hn n1
  change 0 < U n / A n at hn
  have hu : U n ≠ 0 := fun h => by rw [h, zero_div] at hn; exact lt_irrefl _ hn
  have ha : A n ≠ 0 := fun h => by rw [h, div_zero] at hn; exact lt_irrefl _ hn
  have lg := Real.log_pos (show (1:ℝ) < n by exact_mod_cast n1)
  change U n / (n * Real.log n) / (U n / A n) / C = A n / (C * n * Real.log n)
  field_simp

end OMA.R_oeis_a073330_R1_H2_R1
