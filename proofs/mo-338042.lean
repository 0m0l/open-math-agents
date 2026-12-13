import OMAStatements.S_mo_338042
import Mathlib

open Filter Topology Real

namespace OMA.P338042

theorem hab : (0 : ℝ) < 2 * π := by positivity

theorem RL (u : ℝ → ℂ) (hu : Continuous u) (hper : u 0 = u (2 * π)) :
    Tendsto (fun n : ℕ => ‖fourierCoeffOn hab u (n : ℤ)‖) atTop (𝓝 0) := by
  have : Fact (0 < 2 * π - 0) := ⟨by linarith [Real.pi_pos]⟩
  let F : C(AddCircle (2 * π - 0), ℂ) :=
    ⟨AddCircle.liftIoc (2 * π - 0) 0 u,
      AddCircle.liftIoc_continuous (by simpa using hper) hu.continuousOn⟩
  have hc : ∀ n : ℤ, fourierCoeffOn hab u n = fourierCoeff F n := fun n => rfl
  have hs := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F)
  simp_rw [fourierCoeff_toLp] at hs
  have h0 : Tendsto (fun i : ℤ => ‖fourierCoeff F i‖ ^ 2) cofinite (𝓝 0) :=
    hs.summable.tendsto_cofinite_zero
  have h1 : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact Nat.cast_injective.tendsto_cofinite
  have h3 := (h0.comp h1).sqrt
  simp only [Real.sqrt_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, hc]
  exact Real.sqrt_sq (norm_nonneg _)

theorem step (u u' : ℝ → ℂ) (hd : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u')
    (hper : u 0 = u (2 * π)) (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeffOn hab u n‖ * |(n : ℝ)| = ‖fourierCoeffOn hab u' n‖ := by
  have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [← hper, sub_self, mul_zero, zero_sub] at h
  simp only [Complex.ofReal_zero, sub_zero] at h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : fourierCoeffOn hab u n * (Complex.I * n) = fourierCoeffOn hab u' n := by
    rw [h]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    push_cast
    ring
  rw [← key, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

theorem periodic_iter (h : ℝ → ℂ) (hp : Function.Periodic h (2 * π)) (j : ℕ) :
    Function.Periodic (iteratedDeriv j h) (2 * π) := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    intro x
    rw [iteratedDeriv_succ, ← deriv_comp_add_const]
    congr 1
    funext y
    exact ih y

end OMA.P338042

open OMA.P338042 in
theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _ hg hf hgd
  set h : ℝ → ℂ := fun x => ((f (g x) : ℝ) : ℂ) with hh
  have hcd : ContDiff ℝ k h := Complex.ofRealCLM.contDiff.comp (hf.comp hgd)
  have hp : Function.Periodic h (2 * π) := by
    intro x; simp only [hh, hg x]
  have hcont : ∀ j ≤ k, Continuous (iteratedDeriv j h) := fun j hj =>
    hcd.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hder : ∀ j < k, ∀ x, HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h x) x := by
    intro j hj x
    rw [iteratedDeriv_succ]
    exact ((hcd.differentiable_iteratedDeriv j (by exact_mod_cast hj)) x).hasDerivAt
  have hper : ∀ j, iteratedDeriv j h 0 = iteratedDeriv j h (2 * π) := by
    intro j
    have := periodic_iter h hp j 0
    rw [zero_add] at this
    exact this.symm
  have hind : ∀ j ≤ k, ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeffOn hab h n‖ * |(n : ℝ)| ^ j = ‖fourierCoeffOn hab (iteratedDeriv j h) n‖ := by
    intro j
    induction j with
    | zero => intro _ n _; simp
    | succ j ih =>
      intro hj n hn
      rw [pow_succ, ← mul_assoc, ih (by omega) n hn]
      exact step _ _ (hder j (by omega)) (hcont (j + 1) hj) (hper j) n hn
  have hlim := RL (iteratedDeriv k h) (hcont k le_rfl) (hper k)
  unfold OMA.S_mo_338042.coeff
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← hind k le_rfl n hn0]
  push_cast
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
  ring
