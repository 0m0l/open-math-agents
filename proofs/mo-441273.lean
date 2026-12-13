import OMAStatements.S_mo_441273
import Mathlib

theorem YcsD : HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem YcsI (g : ℝ → ℝ) (hg : HasCompactSupport g) : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k g)
  | 0 => by simpa using hg
  | k + 1 => by rw [iteratedDeriv_succ]; exact (YcsI g hg k).deriv

theorem YB (n : ℕ) : ∃ M : ℝ, ∀ x, |iteratedDeriv n Real.smoothTransition x| ≤ M := by
  rcases n with _ | k
  · refine ⟨1, fun x => ?_⟩
    rw [iteratedDeriv_zero, abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg x], Real.smoothTransition.le_one x⟩
  · have hc : Continuous (iteratedDeriv (k + 1) Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)
    rw [iteratedDeriv_succ'] at hc ⊢
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (YcsI _ YcsD k)
    exact ⟨C, fun x => by simpa using hC x⟩

noncomputable def Yw : ℝ → ℝ → ℝ := fun v t => Real.smoothTransition (1 - (t - v))

open scoped ContDiff in
theorem Ycut : OMA.S_mo_441273.Cutoff 1 Yw := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  · intro t
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  · intro v t h1 h2
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro v t h
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro n
    obtain ⟨M, hM⟩ := YB n
    refine ⟨|M| + 1, by positivity, fun v t => ?_⟩
    have e : Yw v = fun t => Real.smoothTransition ((1 + v) - t) := by
      funext t; unfold Yw; congr 1; ring
    rw [e, iteratedDeriv_comp_const_sub, one_pow, div_one, norm_smul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Real.norm_eq_abs]
    linarith [hM ((1 + v) - t), le_abs_self M]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro H
  obtain ⟨C, hC, hb⟩ := H 1 one_pos Yw Ycut
  set t : ℝ := C + 3 with ht
  have hcont : Continuous (fun x => Yw x t) := by
    unfold Yw; exact Real.smoothTransition.continuous.comp (by fun_prop)
  have hdiff : Differentiable ℝ (fun x => Yw x t) := by
    unfold Yw
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).comp (by fun_prop)
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (fun x => Yw x t) (by linarith : t - 1 < t)
    hcont.continuousOn hdiff.differentiableOn
  have h0 : Yw (t - 1) t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : Yw t t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [h0, h1] at hdc
  have hc1 : 1 < c := by linarith [hc.1]
  have := hb c t hc1
  rw [hdc] at this
  norm_num at this
  rw [le_div_iff₀ (by linarith)] at this
  linarith [hc.1]
