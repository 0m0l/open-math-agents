import OMAReductions.R_oeis_a166574_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A166574. A paired logarithmic series; its value is immaterial.
namespace OMA.R_oeis_a166574_R1_H2_R1
open Finset Filter Asymptotics Chebyshev
open scoped Topology
noncomputable section

/-- Pair the prime weights of the two new integers with twice that of their index.
Only ordinary ordered convergence is required, with no prescribed sum. -/
def H1 : Prop :=
  let D (n : ℕ) := theta (2*(n:ℝ)) - 2*theta n
  ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ range n,
    (D (k+1) - D k) / ((k:ℝ)+1)) atTop (𝓝 c)

/-- Removing the log weight, proved below without a prime number theorem. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    ((Nat.primeCounting n:ℝ)*Real.log n - theta n) / n) atTop (𝓝 0)

theorem H2_holds : H2 := by
  have h := integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e := primeCounting_eq_theta_div_log_add_integral a
  rw [Nat.floor_natCast] at e
  dsimp only [Function.comp_apply]
  rw [e]
  have p : 0 < Real.log n := Real.log_pos (by linarith)
  have q : (0:ℝ) < n := by linarith
  field_simp
  ring

lemma unpair (D : ℕ → ℝ) (d : D 0 = 0) (c : ℝ)
    (h : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      (D (k+1) - D k) / ((k:ℝ)+1)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => D n / n) atTop (𝓝 0) := by
  let S (n : ℕ) := ∑ k ∈ range n, (D (k+1) - D k) / ((k:ℝ)+1)
  have eq (n : ℕ) : D n = n * S n - ∑ k ∈ range n, S k := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      have step : S (n+1) = S n + (D (n+1) - D n)/((n:ℝ)+1) := sum_range_succ _ _
      rw [step, sum_range_succ, Nat.cast_succ]
      have p : (0:ℝ) < n+1 := by positivity
      field_simp
      nlinarith
  change Tendsto S atTop (𝓝 c) at h
  have g := h.sub h.cesaro
  rw [sub_self] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [eq]
  have p : (0:ℝ) < n := by positivity
  field_simp

lemma lower :
    ∀ᶠ n : ℕ in atTop, Real.log 2/2 ≤ (Nat.primeCounting n:ℝ)*Real.log n/n := by
  have g := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 0, g.eventually (gt_mem_nhds
    (show (0:ℝ) < Real.log 2/4 by positivity))] with n hn he
  change Real.log ((n+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) < _ at he
  rw [Nat.cast_succ,div_lt_iff₀ (by positivity)] at he
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  nlinarith [(psi_ge n).trans (psi_le_primeCounting_mul_log n)]

theorem main : H1 → H2 → OMA.R_oeis_a166574_R1.H2 := by
  intro h g
  let B (n : ℕ) := (Nat.primeCounting n:ℝ)*Real.log n/n
  let D (n : ℕ) := theta (2*(n:ℝ)) - 2*theta n
  obtain ⟨c,hc⟩ := h
  have a := unpair D (by simp [D]) c hc
  have dbl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  unfold H2 at g
  have delta : Tendsto (fun n => B (2*n) - B n) atTop (𝓝 0) := by
    have v := ((g.comp dbl).sub g).add (a.div_const 2)
    norm_num at v
    apply v.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [B,D,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ratio : Tendsto (fun n => B (2*n) / B n) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [lower, (Metric.tendsto_nhds.mp delta (ε*(Real.log 2/2))
      (by positivity))] with n hn hn'
    change Real.log 2/2 ≤ B n at hn
    have p : 0 < B n := by linarith
    rw [Real.dist_eq,sub_zero] at hn'
    rw [Real.dist_eq, div_sub_one p.ne', abs_div,abs_of_pos p,div_lt_iff₀ p]
    exact hn'.trans_le (mul_le_mul_of_nonneg_left hn he.le)
  let P := Nat.nth Nat.Prime
  have tp : Tendsto P atTop atTop := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have tn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have v := (tendsto_const_nhds (x:=Real.log 2)).div_atTop
    (Real.tendsto_log_atTop.comp (tn.comp tp))
  have w := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop tn
  have q := ((((ratio.comp tp).mul_const 2).mul (w.const_add 1))).div
    (v.const_add 1) (by norm_num)
  norm_num at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have pv : (1:ℝ) < P m := by exact_mod_cast (Nat.prime_nth_prime m).one_lt
  have pn : (0:ℝ) < P m := by linarith
  have pl : 0 < Real.log (P m) := Real.log_pos pv
  have pc : Nat.primeCounting (P m) = m+1 := by
    change Nat.count Nat.Prime (P m+1) = m+1
    rw [Nat.count_succ,if_pos (Nat.prime_nth_prime m)]
    exact congrArg (· + 1) (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m)
  change _ = (Nat.primeCounting (2*P m):ℝ)/m
  simp only [Pi.div_apply,B,pc,Nat.cast_succ,Nat.cast_mul]
  have pm : (0:ℝ) < m := by positivity
  have p2 : 0 < Real.log 2 + Real.log (P m) := by positivity
  field_simp
  ring_nf
  rw [Real.log_mul pn.ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

end
end OMA.R_oeis_a166574_R1_H2_R1
