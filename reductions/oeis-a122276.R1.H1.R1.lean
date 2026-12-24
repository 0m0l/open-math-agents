import OMAReductions.R_oeis_a122276_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A122276. Binary columns of the individual residues.
namespace OMA.R_oeis_a122276_R1_H1_R1
open OMA.S_oeis_a122276 Finset Filter
open scoped Topology
noncomputable section

/-- Only marginal half-interval tests after a fixed number of doublings.
No frequencies of joint blocks are specified. -/
def H1 : Prop :=
  ∀ j : ℕ, Tendsto (fun n : ℕ => (∑ i ∈ range n,
    if i+1 ≤ 2 * ((2^j * b i) % (i+1)) then (1:ℝ) else 0) / n) atTop (𝓝 (1/2))

/-- Exact binary extraction, also for even moduli and threshold ties. -/
def H2 : Prop :=
  ∀ a d j : ℕ, 0 < d →
    2 * ((((2^j * a) % d : ℕ):ℝ) / d) =
      (((2^(j+1) * a) % d : ℕ):ℝ) / d +
      if d ≤ 2*((2^j * a) % d) then 1 else 0

theorem H2_holds : H2 := by
  intro a d j hd
  have e : 2^(j+1)*a % d = (2*((2^j*a)%d))%d := by
    rw [show 2^(j+1)*a = 2*(2^j*a) by ring, Nat.mul_mod_mod]
  rw [e]
  have h := Nat.mod_lt (2^j*a) hd
  have p : (0:ℝ) < d := by positivity
  split
  next ht =>
    have v : 2*(2^j*a%d) % d = 2*(2^j*a%d) - d := by
      rw [Nat.mod_eq_sub_mod ht]
      exact Nat.mod_eq_of_lt (by omega)
    rw [v,Nat.cast_sub ht]
    push_cast
    field_simp
    ring
  next ht =>
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge ht)]
    push_cast
    ring

lemma collapse (A B : ℕ → ℕ → ℝ)
    (bd : ∀ j n, 0 ≤ A j n ∧ A j n ≤ 1)
    (recn : ∀ j n, 2 * A j n = A (j+1) n + B j n)
    (h : ∀ j, Tendsto (B j) atTop (𝓝 (1/2))) :
    Tendsto (A 0) atTop (𝓝 (1/2)) := by
  have tail (j : ℕ) : Tendsto (fun n => A 0 n - 1/2 -
      (1/2:ℝ)^j * (A j n - 1/2)) atTop (𝓝 0) := by
    induction j with
    | zero => simp only [pow_zero,one_mul,sub_self]; exact tendsto_const_nhds
    | succ j ih =>
      have b := ((h j).sub_const (1/2)).const_mul ((1/2:ℝ)^(j+1))
      rw [sub_self,mul_zero] at b
      have g := ih.add b
      rw [add_zero] at g
      apply g.congr'
      filter_upwards with n
      rw [pow_succ]
      linear_combination -((1/2:ℝ)^j / 2) * recn j n
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨j,hj⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds he) |>.exists
  filter_upwards [(Metric.tendsto_nhds.mp (tail j)) (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  rw [Real.dist_eq,abs_lt]
  have p : 0 < (1/2:ℝ)^j := by positivity
  have lo := mul_nonneg p.le (bd j n).1
  have hi := mul_le_mul_of_nonneg_left (bd j n).2 p.le
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a122276_R1.H1 := by
  intro h g
  let r (j i : ℕ) := ((2^j * b i) % (i+1) : ℕ)
  let x (j i : ℕ) := (r j i:ℝ) / ((i:ℝ)+1)
  let y (j i : ℕ) : ℝ := if i+1 ≤ 2*r j i then 1 else 0
  let A (j n : ℕ) := (∑ i ∈ range n, x j i) / (n:ℝ)
  let B (j n : ℕ) := (∑ i ∈ range n, y j i) / (n:ℝ)
  have bd (j n : ℕ) : 0 ≤ A j n ∧ A j n ≤ 1 := by
    have u (i : ℕ) : x j i ≤ 1 := by
      rw [show x j i = (r j i:ℝ)/((i:ℝ)+1) from rfl,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (Nat.mod_lt (2^j*b i) (Nat.succ_pos i)).le
    constructor
    · unfold A x
      positivity
    by_cases z : n = 0
    · simp [A,z]
    unfold A
    rw [div_le_iff₀ (by positivity),one_mul]
    calc
      _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => u i
      _ = _ := by simp
  have eq (j n : ℕ) : 2*A j n = A (j+1) n + B j n := by
    unfold A B
    rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
    refine congrArg (fun t : ℝ => t/n) (sum_congr rfl ?_)
    intro i _
    simpa only [Nat.cast_succ] using g (b i) (i+1) j (Nat.succ_pos i)
  have t := collapse A B bd eq h
  have init (i : ℕ) : (b i:ℝ)/((i:ℝ)+1) = x 0 i + if i=0 then 1 else 0 := by
    by_cases z : i=0
    · simp [z,x,r,b]
    have hi : b i < i+1 := by
      match i with
      | 0 => contradiction
      | 1 => decide
      | i+2 => rw [b]; exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    simp [x,r,z,Nat.mod_eq_of_lt hi]
  have a := t.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold A
  simp_rw [init]
  rw [sum_add_distrib,add_div]
  simp [hn]

end
end OMA.R_oeis_a122276_R1_H1_R1
