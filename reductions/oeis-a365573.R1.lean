import OMAStatements.S_oeis_a365573
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A365573. A Poisson balance criterion for the prime-indexed windows.
namespace OMA.R_oeis_a365573_R1
open OMA.S_oeis_a365573 Finset Filter
open scoped Topology Classical
noncomputable section

/-- At each fixed occupancy, asymptotic balance between unmarked windows
and windows at the next level with one marked interior prime. -/
def H1 : Prop :=
  let p (k N : ℕ) := (((Icc 1 N).filter fun n => a n = k).card : ℝ) / N
  ∀ k : ℕ, Tendsto (fun N : ℕ => ((k:ℝ)+1)*p (k+1) N - p k N)
    atTop (𝓝 0)

/-- A bounded average number of interior primes suffices for tightness. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, (a n:ℝ)) ≤ C*N

lemma weights (p : ℕ → ℕ → ℝ)
    (h : ∀ k : ℕ, Tendsto (fun n => ((k:ℝ)+1)*p (k+1) n - p k n) atTop (𝓝 0))
    (K : ℕ) : Tendsto (fun n => (∑ k ∈ range K, p k n) -
      p 0 n * (∑ k ∈ range K, (1:ℝ) / k.factorial)) atTop (𝓝 0) := by
  have row (k : ℕ) : Tendsto (fun n => p k n - p 0 n * (1/(k.factorial:ℝ))) atTop (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := ((h k).add ih).div_const ((k:ℝ)+1)
      rw [add_zero,zero_div] at t
      apply t.congr'
      filter_upwards with n
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
  induction K with
  | zero => simp
  | succ K ih =>
    have t := ih.add (row K)
    rw [add_zero] at t
    apply t.congr'
    filter_upwards with n
    simp only [sum_range_succ]
    ring

lemma trunc (a : ℕ → ℕ) (K N : ℕ) (hn : 0 < N) :
    let s := ∑ k ∈ range K, ((((Icc 1 N).filter fun n => a n = k).card:ℝ) / N)
    s ≤ 1 ∧ (K:ℝ)*(1-s) ≤ (∑ n ∈ Icc 1 N, (a n:ℝ))/N := by
  let z (n : ℕ) := if a n < K then (1:ℝ) else 0
  have expand : (∑ k ∈ range K, (((Icc 1 N).filter fun n => a n = k).card:ℝ)) =
      ∑ n ∈ Icc 1 N, z n := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp [z]
  have sz : (∑ _n ∈ Icc 1 N, (1:ℝ)) = N := by simp
  have pos : 0 < (N:ℝ) := by positivity
  dsimp only
  rw [← sum_div,expand]
  constructor
  · rw [div_le_one pos]
    exact le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun n _ => by unfold z; split <;> norm_num) sz.le
  · have comp : ∑ n ∈ Icc 1 N, (K:ℝ)*(1-z n) ≤ ∑ n ∈ Icc 1 N, (a n:ℝ) := by
      apply sum_le_sum
      intro n _
      unfold z
      split
      · simp
      · rename_i h
        simpa using (Nat.cast_le (α:=ℝ)).mpr (not_lt.mp h)
    rw [← mul_sum,sum_sub_distrib,sz] at comp
    rw [le_div_iff₀ pos,mul_assoc,sub_mul,div_mul_cancel₀ _ pos.ne',one_mul]
    exact comp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365573.main := by
  intro h g
  obtain ⟨C,hC,avg⟩ := g
  let p (k N : ℕ) := (((Icc 1 N).filter fun n => a n = k).card : ℝ) / N
  let Z (K : ℕ) := ∑ k ∈ range K, (1:ℝ) / k.factorial
  have ez : Tendsto Z atTop (𝓝 (Real.exp 1)) := by
    simpa only [Real.exp_eq_exp_ℝ,one_pow] using
      (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).tendsto_sum_nat
  have lim : Tendsto (fun N : ℕ => p 0 N * Real.exp 1) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨K,hh,hk⟩ := ((Metric.tendsto_nhds.mp ez (e/3) (by positivity)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/(e/3))))).exists
    rw [Real.dist_eq,abs_lt] at hh
    change C/(e/3) < (K:ℝ) at hk
    have hk' : C < (K:ℝ)*(e/3) := (div_lt_iff₀ (by positivity)).mp hk
    filter_upwards [avg,eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp (weights p h K) (e/3) (by positivity)] with N ha hn hw
    let S := ∑ k ∈ range K, p k N
    have nonneg : 0 ≤ p 0 N := by unfold p; positivity
    have bound : p 0 N ≤ 1 := by simpa [p] using (trunc a 1 N hn).1
    have left : S ≤ 1 := (trunc a K N hn).1
    have right : (K:ℝ)*(1-S) ≤ C :=
      (trunc a K N hn).2.trans ((div_le_iff₀ (by positivity)).mpr ha)
    have tight : 1-S < e/3 := lt_of_mul_lt_mul_left (right.trans_lt hk') (by positivity)
    rw [Real.dist_eq,abs_lt] at hw ⊢
    rw [sub_zero] at hw
    change -(e/3) < S-p 0 N*Z K ∧ S-p 0 N*Z K < e/3 at hw
    have hi := mul_le_mul_of_nonneg_left hh.2.le nonneg
    have lo := mul_le_mul_of_nonneg_left hh.1.le nonneg
    have pe := mul_le_mul_of_nonneg_right bound he.le
    constructor <;> linarith only [hw.1,hw.2,left,tight,hi,lo,pe,he]
  have out := lim.div_const (Real.exp 1)
  rw [Real.exp_neg,← one_div]
  apply out.congr'
  filter_upwards with N
  exact mul_div_cancel_right₀ _ (Real.exp_pos 1).ne'

end
end OMA.R_oeis_a365573_R1
