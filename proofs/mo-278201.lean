import OMAStatements.S_mo_278201
import Mathlib.Analysis.SpecialFunctions.Exponential
-- Problem: Poisson subordination of a finite-state Markov chain (MathOverflow 278201, comment by Synia)
-- Upstream: lefttosolve statements/mo-278201.lean (declaration OMA.S_mo_278201.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Idea: t • (M - 1) = t • M + (-t) • 1 with commuting summands, so
-- exp (t • (M - 1)) = exp (t • M) * (Real.exp (-t) • 1) = ∑' k, (e^{-t} t^k / k!) • M ^ k.
-- Powers of a stochastic matrix are stochastic (entries in [0, 1]), which gives summability entrywise,
-- the vector form by continuity of `mulVec`, and stochasticity of the limit since the Poisson
-- weights are nonnegative and sum to 1.

namespace OMA.P_mo_278201

open OMA.S_mo_278201

theorem stoch_pow {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : IsStochastic M) : ∀ k : ℕ, IsStochastic (M ^ k)
  | 0 => by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := stoch_pow hM k
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (h1 i l) (hM.1 l j)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hM.2, mul_one]
      exact h2 i

theorem le_one {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : IsStochastic M) (i j : α) :
    M i j ≤ 1 :=
  hM.2 i ▸ Finset.single_le_sum (fun l _ => hM.1 i l) (Finset.mem_univ j)

theorem summable_weighted {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : IsStochastic M) (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w) :
    Summable (fun k => w k • M ^ k) := by
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hw
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hw0 k) ((stoch_pow hM k).1 i j)
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right (hw0 k) (le_one (stoch_pow hM k) i j)

theorem exp_eq {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : IsStochastic M) (t : ℝ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • (M - 1)) =
      ∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k) := by
  have hsplit : t • (M - 1) = t • M + (-t) • (1 : Matrix α α ℝ) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  have hcomm : Commute (t • M) ((-t) • (1 : Matrix α α ℝ)) := (Commute.one_right _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have h1 : NormedSpace.exp ((-t) • (1 : Matrix α α ℝ)) = Real.exp (-t) • (1 : Matrix α α ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [h1, Matrix.mul_smul, Matrix.mul_one, congrFun (NormedSpace.exp_eq_tsum ℝ) (t • M)]
  have h2 : (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • M) ^ n) =
      fun n => (t ^ n / (n.factorial : ℝ)) • M ^ n := by
    funext n
    rw [smul_pow, smul_smul, inv_mul_eq_div]
  have hw : Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial t
  rw [h2, ← (summable_weighted hM _ (fun n => by positivity) hw).tsum_const_smul]
  congr 1
  funext k
  rw [smul_smul, mul_div_assoc]

theorem main_proof {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ)
    (hM : IsStochastic M) (t : ℝ) (ht : 0 ≤ t) :
    (∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k) =
          NormedSpace.exp (t • (M - 1))) ∧
        (∀ f : α → ℝ,
          ∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (Matrix.mulVec (M ^ k) f) =
            Matrix.mulVec (NormedSpace.exp (t • (M - 1))) f) ∧
        IsStochastic (NormedSpace.exp (t • (M - 1))) := by
  have hc0 : ∀ k : ℕ, 0 ≤ Real.exp (-t) * t ^ k / (k.factorial : ℝ) := fun k => by positivity
  have hc : HasSum (fun k : ℕ => Real.exp (-t) * t ^ k / (k.factorial : ℝ)) 1 := by
    have := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa only [mul_div_assoc] using this
  have hsum := summable_weighted hM _ hc0 hc.summable
  have hexp := exp_eq hM t ht
  have hS : HasSum (fun k : ℕ => (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • M ^ k)
      (NormedSpace.exp (t • (M - 1))) := hexp ▸ hsum.hasSum
  refine ⟨hexp.symm, fun f => ?_, fun i j => ?_, fun i => ?_⟩
  · let F : Matrix α α ℝ →+ (α → ℝ) :=
      { toFun := fun A => Matrix.mulVec A f
        map_zero' := Matrix.zero_mulVec f
        map_add' := fun A B => Matrix.add_mulVec A B f }
    have hF : Continuous F := Continuous.matrix_mulVec continuous_id continuous_const
    refine HasSum.tsum_eq ?_
    convert hS.map F hF using 1
    all_goals first
      | rfl
      | (funext k; simp [F, Matrix.smul_mulVec])
  · have hij := Pi.hasSum.1 (Pi.hasSum.1 hS i) j
    refine hij.nonneg fun k => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc0 k) ((stoch_pow hM k).1 i j)
  · have := hasSum_sum (s := Finset.univ) (fun j _ => Pi.hasSum.1 (Pi.hasSum.1 hS i) j)
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, (stoch_pow hM _).2 i,
      mul_one] at this
    exact this.unique hc

end OMA.P_mo_278201

theorem OMA.solution : type_of% @OMA.S_mo_278201.main := by
  intro α _ _ M hM t ht
  exact OMA.P_mo_278201.main_proof M hM t ht
