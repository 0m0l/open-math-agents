import OMAReductions.R_oeis_a000170_R1
import Mathlib

/-!
Credit: @Zihanbubu
OEIS A000170, Cloitre's strong versus weak asymptotics.
Neither of the two local tests contains the unknown exponential base.
-/
namespace OMA.R_oeis_a000170_R1_H2_R1
open OMA.S_oeis_a000170 Filter Topology Real

/-- The normalized count at size 2n+1 is asymptotically multiplicative
at the adjacent sizes n and n+1, in logarithms. -/
def H1 : Prop :=
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  Tendsto (fun n : ℕ => F (2*n+1) - F (n+1) - F n) atTop (𝓝 0)

/-- The one-step normalized log increments at 2n and n agree to o(1). -/
def H2 : Prop :=
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  Tendsto (fun n : ℕ => F (2*n+1) - F (2*n) - (F (n+1) - F n)) atTop (𝓝 0)

lemma dyadic (f : ℕ → ℝ)
    (rate : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0))
    (drift : Tendsto (fun n => f (2*n) - 2*f n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp drift (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn'
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let δ := (ε/2) / n
  have dp : 0 < δ := by unfold δ; positivity
  have big (k : ℕ) : ∃ m ≥ k, n ≤ m ∧ (m:ℝ)*δ + ε/2 ≤ |f m| := by
    induction k with
    | zero =>
      refine ⟨n,by omega,le_rfl,?_⟩
      rw [show (n:ℝ)*δ = ε/2 by unfold δ; field_simp]
      linarith
    | succ k ih =>
      obtain ⟨m,hm,hnm,hb⟩ := ih
      refine ⟨2*m,by omega,by omega,?_⟩
      have hu := hN m (by omega)
      rw [Real.dist_eq,sub_zero] at hu
      have ht' := abs_add_le (f (2*m)) (2*f m - f (2*m))
      rw [show f (2*m) + (2*f m - f (2*m)) = 2*f m by ring,abs_sub_comm (2*f m),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht'
      push_cast
      linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp rate δ dp)
  obtain ⟨m,hm,hnm,hb⟩ := big M
  have hc := hM m hm
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos mp,div_lt_iff₀ mp] at hc
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a000170_R1.H2 := by
  intro h₁ h₂ c hc root
  have cp : 0 < c := by linarith
  let p := fun n : ℕ => (a n : ℝ) / (n.factorial : ℝ)
  let F := fun n => log (p n)
  let f := fun n : ℕ => F n + n * log c
  have ev := root.eventually (Ioi_mem_nhds (by positivity : 0 < c⁻¹))
  have pos : ∀ᶠ n in atTop, 0 < p n := by
    filter_upwards [ev,eventually_gt_atTop 0] with n he hn
    change 0 < p n ^ ((1:ℝ) / n) at he
    by_contra! hz
    have ez := le_antisymm hz (show 0 ≤ p n by unfold p; positivity)
    rw [ez,Real.zero_rpow (by positivity)] at he
    exact lt_irrefl _ he
  have rate : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
    have hlog := root.log (by positivity : (c:ℝ)⁻¹ ≠ 0)
    have hh := hlog.add_const (log c)
    rw [log_inv,neg_add_cancel] at hh
    apply hh.congr'
    filter_upwards [pos,eventually_gt_atTop 0] with n pn hn
    have np : (n : ℝ) ≠ 0 := by positivity
    change log (p n ^ ((1:ℝ)/n)) + log c = (log (p n) + (n:ℝ)*log c)/n
    rw [Real.log_rpow pn]
    field_simp
  have d : Tendsto (fun n => f (2*n) - 2*f n) atTop (𝓝 0) := by
    change Tendsto (fun n => F (2*n+1) - F (n+1) - F n) atTop (𝓝 0) at h₁
    change Tendsto (fun n => F (2*n+1) - F (2*n) - (F (n+1)-F n)) atTop (𝓝 0) at h₂
    have h := h₁.sub h₂
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    unfold f F p
    push_cast
    ring
  have lim := (dyadic f rate d).rexp
  rw [Real.exp_zero] at lim
  apply lim.congr'
  filter_upwards [pos] with n pp
  change exp (log (p n) + (n:ℝ)*log c) = (a n : ℝ) / ((n.factorial : ℝ) / c^n)
  rw [exp_add,exp_log pp,exp_nat_mul,exp_log cp]
  unfold p
  rw [div_div_eq_mul_div,div_mul_eq_mul_div]

end OMA.R_oeis_a000170_R1_H2_R1
