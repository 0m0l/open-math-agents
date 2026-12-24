import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

/-!
A dyadic criterion for the open right half of the critical strip.

First construct the reciprocal series far to the right. The remaining estimate
asks for geometric decay of its finite dyadic blocks on bounded regions separated
from the critical line. No absolute convergence of the individual terms in the
strip is needed. The entire numerator of the original function allows continuation
of a product identity across the possible pole at one.
-/

namespace OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class
open Complex Filter Topology Set

def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∃ b : ℕ → ℂ, ∀ z : ℂ, 2 < z.re →
      LSeriesSummable b z ∧ F z * LSeries b z = 1

def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ b : ℕ → ℂ, (∀ z : ℂ, 2 < z.re →
      LSeriesSummable b z ∧ F z * LSeries b z = 1) →
    ∀ σ T : ℝ, 1 / 2 < σ → 0 < T →
      ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ∀ z : ℂ, σ < z.re → ‖z‖ < T →
        ‖∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), LSeries.term b z n‖ ≤ C * r ^ k

private lemma term_diff (b : ℕ → ℂ) (n : ℕ) :
    Differentiable ℂ (fun z => LSeries.term b z n) := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term_def, differentiable_const]
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term_def, if_neg hn]
  exact (differentiable_const _).div (differentiable_id.const_cpow (Or.inl h))
    (fun z => by simp [Complex.cpow_eq_zero_iff, h])

private lemma regroup (b : ℕ → ℂ) (z : ℂ) (hb : LSeriesSummable b z)
    (hs : Summable fun k : ℕ =>
      ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), LSeries.term b z n) :
    (∑' k : ℕ, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), LSeries.term b z n) =
      LSeries b z := by
  have ht : Summable (LSeries.term b z) := hb
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have he (K : ℕ) :
      (∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        LSeries.term b z n) = ∑ n ∈ Finset.range (2 ^ K), LSeries.term b z n := by
    have hle : ∀ k : ℕ, 2 ^ k ≤ (2 : ℕ) ^ (k + 1) :=
      fun k => Nat.pow_le_pow_right (by decide) (by omega)
    simp_rw [fun k => Finset.sum_Ico_eq_sub (LSeries.term b z) (hle k)]
    rw [Finset.sum_range_sub (fun k => ∑ n ∈ Finset.range (2 ^ k), LSeries.term b z n)]
    simp [LSeries.term_def]
  simp_rw [he]
  exact ht.hasSum.tendsto_sum_nat.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

theorem main : H1 → H2 → OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H2 := by
  intro h₁ h₂ a F ha s hs hs' hz
  obtain ⟨b, hb⟩ := h₁ a F ha
  let D (k : ℕ) (z : ℂ) := ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), LSeries.term b z n
  let B (z : ℂ) := ∑' k, D k z
  let U := {z : ℂ | 1 / 2 < z.re}
  have hB (w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ B w ∧ Summable (fun k => D k w) := by
    obtain ⟨σ, hσ, hσw⟩ := exists_between (show 1 / 2 < w.re from hw)
    obtain ⟨C, r, hr, hr', hbound⟩ :=
      h₂ a F ha b hb σ (‖w‖ + 1) hσ (by positivity)
    let V := {z : ℂ | σ < z.re} ∩ {z : ℂ | ‖z‖ < ‖w‖ + 1}
    have ho : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hwV : w ∈ V := ⟨hσw, by simp⟩
    have hsum := (summable_geometric_of_lt_one hr hr').mul_left C
    have hu : TendstoUniformlyOn (fun t z => ∑ k ∈ t, D k z) B atTop V :=
      tendstoUniformlyOn_tsum (f := D) hsum (fun k z hz => hbound k z hz.1 hz.2)
    have hd (k : ℕ) : Differentiable ℂ (D k) :=
      Differentiable.fun_sum (fun n _ => term_diff b n)
    have hdB : DifferentiableOn ℂ B V := hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun t =>
        (Differentiable.fun_sum (u := t) (fun k _ => hd k)).differentiableOn) ho
    exact ⟨hdB.analyticOnNhd ho w hwV,
      .of_norm_bounded hsum (fun k => hbound k w hwV.1 hwV.2)⟩
  obtain ⟨m, G, hG, hGF, _⟩ := ha.2.2.1
  have hprod : AnalyticOnNhd ℂ (G * B) U :=
    fun w hw => (hG.analyticAt w).mul (hB w hw).1
  have hp : AnalyticOnNhd ℂ (fun z => (z - 1) ^ m) U :=
    fun w _ => ((differentiable_id.sub (differentiable_const _)).pow m).analyticAt w
  have he : G * B =ᶠ[𝓝 (3 : ℂ)] fun z => (z - 1) ^ m := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num))] with z hz'
    have hz2 : 2 < z.re := hz'
    have hne : z ≠ 1 := by intro h; rw [h, one_re] at hz2; linarith
    have hzu : z ∈ U := show 1 / 2 < z.re by linarith
    have hBz : B z = LSeries b z := regroup b z (hb z hz2).1 (hB z hzu).2
    rw [Pi.mul_apply, hGF z hne, hBz, mul_assoc, (hb z hz2).2, mul_one]
  have h := hprod.eqOn_of_preconnected_of_eventuallyEq hp
    (convex_halfSpace_re_gt _).isPreconnected (show (3 : ℂ) ∈ U by norm_num [U]) he hs
  have hne : s ≠ 1 := by intro h; rw [h, one_re] at hs'; exact lt_irrefl _ hs'
  rw [Pi.mul_apply, hGF s hne, hz, mul_zero, zero_mul] at h
  exact pow_ne_zero m (sub_ne_zero.mpr hne) h.symm

end OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1
