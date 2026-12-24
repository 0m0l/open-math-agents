import OMAStatements.S_oeis_a319906
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A319906. Keep the first order character sum in its natural order.
namespace OMA.R_oeis_a319906_R1
open OMA.S_oeis_a319906 Filter Finset
open scoped Topology Classical
noncomputable section

/-- Ordinary (ordered) convergence, not absolute summability. -/
def H1 : Prop :=
  ∃ B : ℝ, Tendsto (fun N : ℕ =>
    ∑ p ∈ (Icc 3 N).filter Nat.Prime, (jacobiSym (-163) p:ℝ) / (p-1:ℝ))
    atTop (𝓝 B)

/-- A shell estimate with a moving finite product, without an unknown
limit constant. The numerator counts values in one decimal decade. -/
def H2 : Prop :=
  let T (n : ℕ) := (Real.sqrt 10)^n/((n:ℝ)*Real.log 10)
  Tendsto (fun n : ℕ =>
    ((a (n+1):ℝ)-a n)/(T (n+1)-T n) - 2*partialC n) atTop (𝓝 0)

/-- A summable bound for the nonlinear part of the local factors.
Proved below. -/
def H3 : Prop :=
  ∀ p : ℕ, 3 ≤ p →
    let u := (jacobiSym (-163) p:ℝ)/(p-1:ℝ)
    0 < 1-u ∧ 0 ≤ -u-Real.log (1-u) ∧ -u-Real.log (1-u) ≤ 8/(p:ℝ)^2

theorem H3_holds : H3 := by
  intro p hp u
  have l : (3:ℝ) ≤ p := by exact_mod_cast hp
  have a : 0 < (p:ℝ)-1 := by linarith
  have abs : |u| ≤ 2/(p:ℝ) := by
    unfold u
    rw [abs_div,abs_of_pos a]
    have q : |(jacobiSym (-163) p:ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (-163) p with e|e|e <;> rw [e] <;> norm_num
    rw [div_le_div_iff₀ a (by linarith)]
    nlinarith
  have small : u ≤ 1/2 := by
    have q : (jacobiSym (-163) p:ℝ) ≤ 1 := by
      rcases jacobiSym.trichotomy (-163) p with e|e|e <;> rw [e] <;> norm_num
    exact (div_le_iff₀ a).mpr (by linarith)
  have pos : 0 < 1-u := by linarith
  refine ⟨pos,by linarith [Real.log_le_sub_one_of_pos pos],?_⟩
  calc
    _ ≤ -u - (1-(1-u)⁻¹) := by linarith [Real.one_sub_inv_le_log_of_pos pos]
    _ = u^2 / (1-u) := by field_simp;ring
    _ ≤ 2*|u|^2 := by
      rw [sq_abs,div_le_iff₀ pos]
      nlinarith only [mul_le_mul_of_nonneg_left small (sq_nonneg u)]
    _ ≤ 2*(2/(p:ℝ))^2 := by gcongr
    _ = _ := by rw [div_pow,← mul_div_assoc];norm_num

lemma product (h : H1) (bounds : H3) :
    ∃ C : ℝ, 0 < C ∧ Tendsto partialC atTop (𝓝 C) := by
  let u (p : ℕ) := (jacobiSym (-163) p:ℝ)/(p-1:ℝ)
  let R (p : ℕ) := -u p - Real.log (1-u p)
  let f (p : ℕ) := if 3 ≤ p ∧ p.Prime then R p else 0
  have sf : Summable f := by
    have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 8
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) s
    · unfold f
      split
      next q => exact (bounds p q.1).2.1
      · exact le_rfl
    · unfold f
      rw [← mul_div_assoc,mul_one]
      split
      next q => exact (bounds p q.1).2.2
      · positivity
  obtain ⟨B,b⟩ := h
  have s := (tendsto_add_atTop_iff_nat 1).mpr sf.hasSum.tendsto_sum_nat
  refine ⟨Real.exp (-B-∑' p, f p),Real.exp_pos _,?_⟩
  apply (b.neg.sub s).rexp.congr'
  filter_upwards with n
  have e : (∑ p ∈ range (n+1), f p) = ∑ p ∈ (Icc 3 n).filter Nat.Prime, R p := by
    have seteq : (range (n+1)).filter (fun p => 3 ≤ p ∧ Nat.Prime p) =
        (Icc 3 n).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc]
      tauto
    rw [← seteq,sum_filter]
  let P := (Icc 3 n).filter Nat.Prime
  have pos (p : ℕ) (hp : p ∈ P) : 0 < 1-u p := (bounds p (mem_Icc.mp (mem_filter.mp hp).1).1).1
  change Real.exp (-(∑ p ∈ P, u p) - ∑ p ∈ range (n+1), f p) = ∏ p ∈ P, (1-u p)
  rw [e]
  change Real.exp (-(∑ p ∈ P, u p) - ∑ p ∈ P, R p) = _
  rw [← sum_neg_distrib,← sum_sub_distrib,Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  unfold R
  rw [sub_sub_cancel,Real.exp_log (pos p hp)]

lemma ratios (A T : ℕ → ℝ) (C : ℝ)
    (rise : ∀ n : ℕ, 1 ≤ n → T n < T (n+1))
    (top : Tendsto T atTop atTop)
    (slope : Tendsto (fun n => (A (n+1)-A n)/(T (n+1)-T n)) atTop (𝓝 C)) :
    Tendsto (fun n => A n/T n) atTop (𝓝 C) := by
  rw [Metric.tendsto_nhds] at slope ⊢
  intro ε he
  obtain ⟨m,hs⟩ := eventually_atTop.1 ((slope (ε/2) (half_pos he)).and (eventually_ge_atTop 1))
  let D (n : ℕ) := A n-C*T n
  have all (n : ℕ) (hn : m ≤ n) : |D n-D m| ≤ ε/2*(T n-T m) := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      have pos := sub_pos.mpr (rise n (hs n le).2)
      have eq : D (n+1)-D n =
          ((A (n+1)-A n)/(T (n+1)-T n)-C)*(T (n+1)-T n) := by
        rw [sub_mul,div_mul_cancel₀ _ pos.ne']
        unfold D
        ring
      have bd := (hs n le).1
      rw [Real.dist_eq] at bd
      have step : |D (n+1)-D n| ≤ ε/2*(T (n+1)-T n) := by
        rw [eq,abs_mul,abs_of_pos pos]
        exact mul_le_mul_of_nonneg_right bd.le pos.le
      exact (abs_sub_le _ (D n) _).trans (by linarith)
  have vanish := top.const_div_atTop (|D m| - ε/2*T m)
  filter_upwards [eventually_ge_atTop m,top.eventually (eventually_gt_atTop 0),
    vanish.eventually_lt_const (half_pos he)] with n hn hp small
  rw [Real.dist_eq,show A n/T n - C = (A n-C*T n)/T n by rw [sub_div,mul_div_cancel_right₀ _ hp.ne'],abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  rw [div_lt_iff₀ hp] at small
  have u : |D n| ≤ |D n-D m| + |D m| := by
    simpa using abs_sub_le (D n) (D m) 0
  change |D n| < _
  linarith [all n hn]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a319906.main := by
  intro bias shells bounds
  obtain ⟨C,hc,h⟩ := product bias bounds
  refine ⟨C,h,?_⟩
  let T (n : ℕ) := Real.sqrt 10 ^ n / ((n:ℝ)*Real.log 10)
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have tp (n : ℕ) (hn : 1 ≤ n) : 0 < T n := by unfold T;positivity
  have step (n : ℕ) (hn : 1 ≤ n) : 3/2 * T n ≤ T (n+1) := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    have sq : (3:ℝ) ≤ Real.sqrt 10 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),Real.sqrt_nonneg 10]
    unfold T
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith
  have rise (n : ℕ) (hn : 1 ≤ n) : T n < T (n+1) :=
    lt_of_lt_of_le (by linarith [tp n hn]) (step n hn)
  have top : Tendsto T atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have low (n : ℕ) : (3/2)^n*T 1 ≤ T (n+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3/2)).trans
          (step _ (by omega))
    exact tendsto_atTop_mono low
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2)).atTop_mul_const (tp 1 le_rfl))
  have diff : Tendsto (fun n : ℕ => ((a (n+1):ℝ)-a n)/(T (n+1)-T n))
      atTop (𝓝 (2*C)) := by
    have t := (show Tendsto (fun n : ℕ =>
      ((a (n+1):ℝ)-a n)/(T (n+1)-T n) - 2*partialC n) atTop (𝓝 0) from shells).add
        (h.const_mul 2)
    rw [zero_add] at t
    apply t.congr'
    filter_upwards with n
    exact sub_add_cancel _ _
  have out := (ratios (fun n => a n) T (2*C) rise top diff).div_const (2*C)
  rw [div_self (by positivity : 2*C ≠ 0)] at out
  apply out.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show (n:ℝ)/2=1/2*(n:ℝ) by ring,Real.rpow_mul_natCast (by norm_num),← Real.sqrt_eq_rpow]
  unfold T
  field_simp

end
end OMA.R_oeis_a319906_R1
