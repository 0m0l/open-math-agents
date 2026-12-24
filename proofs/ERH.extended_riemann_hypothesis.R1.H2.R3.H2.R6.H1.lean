import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R6
import Mathlib

-- Credit: @pankajarm for local Taylor inversion in @zxcipo753's PR #288420.
-- The normalized Leibniz rule identifies the Cauchy product with the Taylor
-- coefficients of the germ W * (1/W), which is locally the constant one.
open NumberField Finset PowerSeries Filter Topology

-- Adapted from @deepqntm's dedekindZeta_two_ne_zero (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ERH.extended_riemann_hypothesis.R2.H3.R1.lean#L49-L70
-- The same abscissa bound also gives analyticity at any real center above one.
open scoped ComplexOrder in
private lemma regular (K : Type) [Field K] [NumberField K] (m : ℕ) :
    let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
    let W := fun z : ℂ => (z - 1) * dedekindZeta K z
    AnalyticAt ℂ W A ∧ W A ≠ 0 := by
  let x : ℝ := 2 + 2 ^ m
  have hx : 1 < x := by
    dsimp [x]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  let a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hres : ((dedekindZeta_residue K : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero K
  have hnear := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hres
  have hlt : ∀ᶠ y : ℝ in 𝓝[>] 1, y < x :=
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, hn⟩ := (hlt.and hnear).exists
  have hsum : LSeriesSummable a (y : ℂ) := by
    by_contra hf
    exact hn (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable a y hf))
  have hbound : LSeries.abscissaOfAbsConv a < (x : EReal) :=
    hsum.abscissaOfAbsConv_le.trans_lt (by exact_mod_cast hy)
  have ha : AnalyticAt ℂ (dedekindZeta K) (x : ℂ) :=
    LSeries_analyticOnNhd a (x : ℂ) hbound
  have hpos : 0 < a 1 := by simp [a, Ideal.absNorm_eq_one_iff]
  have hne : dedekindZeta K x ≠ 0 :=
    (LSeries.positive (a := a) (fun n => Nat.cast_nonneg _) hpos hbound).ne'
  have hsub : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne')
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - 1) (x : ℂ) :=
    analyticAt_id.sub analyticAt_const
  exact ⟨hlin.mul ha, mul_ne_zero hsub hne⟩

private lemma taylor_pair (f : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a) (hn : f a ≠ 0) :
    PowerSeries.mk (fun i => iteratedDeriv i f a / i.factorial) *
      PowerSeries.mk (fun i => iteratedDeriv i (fun z => (f z)⁻¹) a / i.factorial) = 1 := by
  let g := fun z => (f z)⁻¹
  have hg : AnalyticAt ℂ g a := hf.inv hn
  have germ : f * g =ᶠ[𝓝 a] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with z hz
    exact mul_inv_cancel₀ hz
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i _ * coeff j _)]
  simp only [coeff_mk]
  trans iteratedDeriv n (f * g) a / (n.factorial : ℂ)
  · rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
    change iteratedDeriv i f a / (i.factorial : ℂ) *
      (iteratedDeriv (n-i) g a / ((n-i).factorial : ℂ)) = _
    have nz (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos k).ne'
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (nz i) (nz (n-i))) (nz n), ← hc]
    ring
  · rw [germ.iteratedDeriv_eq n, iteratedDeriv_const, coeff_one]
    by_cases hn0 : n = 0 <;> simp [hn0]

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R6.H1 := by
  intro K _ _ m
  exact taylor_pair _ _ (regular K m).1 (regular K m).2
