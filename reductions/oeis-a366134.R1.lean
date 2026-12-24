import OMAStatements.S_oeis_a366134
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A366134. Thinning on the right half marked by a void on the left.
namespace OMA.R_oeis_a366134_R1
open OMA.S_oeis_a366134 Finset Filter
open scoped Topology Classical
noncomputable section

/-- Marginal law for the first log unit only. -/
def H1 : Prop :=
  let L (n : ℕ) := ∀ q : ℕ, pr n < q → q.Prime → (pr n:ℝ) + Real.log (pr n) ≤ q
  Tendsto (fun N : ℕ => (((Icc 1 N).filter L).card:ℝ) / N)
    atTop (𝓝 (Real.exp (-1)))

/-- At strictly positive dyadic parameters the marked generating average
has the indicated attenuation when the parameter is halved. -/
def H2 : Prop :=
  let L (n : ℕ) := ∀ q : ℕ, pr n < q → q.Prime → (pr n:ℝ) + Real.log (pr n) ≤ q
  let R (n : ℕ) := ((Ioo (pr n) (3 * pr n)).filter fun (q : ℕ) =>
    q.Prime ∧ (pr n:ℝ) + Real.log (pr n) ≤ q ∧
      (q:ℝ) < (pr n:ℝ) + 2 * Real.log (pr n)).card
  let F (t : ℝ) (N : ℕ) :=
    (∑ n ∈ Icc 1 N, if L n then t ^ R n else 0) / N
  ∀ k : ℕ, let t := (1/2:ℝ)^k;
    Tendsto (fun N : ℕ => F (t/2) N - Real.exp (-(t/2))*F t N) atTop (𝓝 0)

lemma toZero (F : ℝ → ℕ → ℝ) (G : ℕ → ℝ)
    (first : Tendsto (F 1) atTop (𝓝 (Real.exp (-1))))
    (thin : ∀ k : ℕ, let t := (1/2:ℝ)^k;
      Tendsto (fun N : ℕ => F (t/2) N - Real.exp (-(t/2))*F t N) atTop (𝓝 0))
    (err : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ N : ℕ, 0 < N → |F t N - G N| ≤ t) :
    Tendsto G atTop (𝓝 (1 / Real.exp 2)) := by
  let t (k : ℕ) := (1/2:ℝ)^k
  have law (k : ℕ) : Tendsto (F (t k)) atTop (𝓝 (Real.exp (t k - 2))) := by
    induction k with
    | zero => norm_num [t]; exact first
    | succ k ih =>
      have a := (thin k).add (ih.const_mul (Real.exp (-(t k/2))))
      rw [zero_add,← Real.exp_add,show -(t k/2)+(t k-2) = t (k+1)-2 by
        unfold t;rw [pow_succ]; ring] at a
      have eq : t (k+1) = t k/2 := by unfold t;rw [pow_succ];ring
      apply a.congr'
      filter_upwards with N
      change F (t k/2) N - Real.exp (-(t k/2))*F (t k) N +
          Real.exp (-(t k/2))*F (t k) N = F (t (k+1)) N
      rw [eq,sub_add_cancel]
  have tz : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ez : Tendsto (fun k => Real.exp (t k - 2)) atTop (𝓝 (1/Real.exp 2)) := by
    rw [one_div,← Real.exp_neg,← zero_sub]
    exact Real.continuous_exp.continuousAt.tendsto.comp (tz.sub_const 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have p : 0 < ε/3 := by positivity
  obtain ⟨k,hk,he⟩ := ((tz.eventually (gt_mem_nhds p)).and
    (Metric.tendsto_nhds.mp ez (ε/3) p)).exists
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp (law k) _ p] with N hN w
  have b : dist (G N) (F (t k) N) ≤ t k := by
    rw [dist_comm,Real.dist_eq]
    exact err (t k) (by unfold t; positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) N hN
  exact lt_of_le_of_lt (dist_triangle (G N) (F (t k) N) _) (by
    linarith [dist_triangle (F (t k) N) (Real.exp (t k - 2)) (1/Real.exp 2)])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366134.main := by
  intro first thin
  let L (n : ℕ) := ∀ q : ℕ, pr n < q → q.Prime → (pr n:ℝ) + Real.log (pr n) ≤ q
  let R (n : ℕ) := ((Ioo (pr n) (3 * pr n)).filter fun (q : ℕ) =>
    q.Prime ∧ (pr n:ℝ) + Real.log (pr n) ≤ q ∧
      (q:ℝ) < (pr n:ℝ) + 2 * Real.log (pr n)).card
  let F (t : ℝ) (N : ℕ) :=
    (∑ n ∈ Icc 1 N, if L n then t ^ R n else 0) / N
  have void (n : ℕ) : a n = 0 ↔ L n ∧ R n = 0 := by
    have pos : 0 < (pr n:ℝ) := by
      exact_mod_cast (show (pr n).Prime from
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
    have lp : 0 ≤ Real.log (pr n) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ pr n from
        (show (pr n).Prime from Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos))
    have bound := Real.log_le_sub_one_of_pos pos
    unfold a R
    simp only [card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,mem_Ioo]
    constructor
    · intro empty
      constructor
      · intro q pq hq
        by_contra! e
        have u : q < 3 * pr n := by
          exact_mod_cast (show (q:ℝ) < 3 * (pr n:ℝ) by linarith)
        exact empty q ⟨⟨pq,u⟩,hq,by linarith⟩
      · rintro q ⟨v,hq,_,b⟩
        exact empty q ⟨v,hq,b⟩
    · rintro ⟨left,right⟩ q ⟨v,hq,b⟩
      exact right q ⟨v,hq,left q v.1 hq,b⟩
  refine toZero F (fun N : ℕ => (((Icc 1 N).filter (fun n => a n = 0)).card:ℝ) / N)
    ?_ thin ?_
  swap
  · intro t ht hu N hN
    have pos : 0 < (N:ℝ) := by positivity
    unfold F
    rw [← sum_boole,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,← sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ Icc 1 N, t := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro n _
        simp only [void n]
        by_cases h : L n
        · cases he : R n with
          | zero => simp [h,ht]
          | succ k =>
            simp only [h,true_and,Nat.succ_ne_zero,if_false,if_true,sub_zero,
              abs_of_nonneg (pow_nonneg ht (k+1))]
            rw [pow_succ]
            exact mul_le_of_le_one_left ht (pow_le_one₀ ht hu)
        · simp [h,ht]
      _ = t * N := by simp [sum_const,Nat.card_Icc,nsmul_eq_mul,mul_comm]
  · have e : F 1 = (fun N : ℕ => (((Icc 1 N).filter L).card:ℝ)/N) := by
      funext N
      unfold F
      simp only [one_pow]
      rw [sum_boole]
    rw [e]
    exact first

end
end OMA.R_oeis_a366134_R1
