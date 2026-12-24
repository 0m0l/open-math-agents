import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R2
import Mathlib

/-!
# Planar small values of finite Taylor sections

A zero of a differentiable function forces a disk of radius proportional to
ε inside the strict ε-sublevel set, even for a multiple zero. Pointwise
convergence suffices to transfer the resulting area obstruction to finite
sections along every cofinal set of indices. The sections below use only
derivatives in the half-plane of absolute convergence.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R3

open Complex NumberField NumberField.InfinitePlace MeasureTheory Filter Metric Set
open scoped Topology ENNReal

/-- Reflection for the completed function in the open strip. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * dedekindZeta K z) →
      let G := fun z : ℂ => z * Complex.exp (z * (Real.log (discr K).natAbs / 2 : ℝ)) *
        Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K
      ∀ z : ℂ, 0 < z.re → z.re < 1 → G z * Φ z = G (1-z) * Φ (1-z)

/-- Inside each bounded window strictly to the right of the line, the
area divided by ε² can be made arbitrarily small. The threshold may depend
on the requested ratio, and only a cofinal sequence of degrees is tested. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    let W := fun z : ℂ => (z - 1) * dedekindZeta K z
    let P := fun (n : ℕ) (z : ℂ) => ∑ k ∈ Finset.range n,
      (k.factorial : ℂ)⁻¹ * ((z - 2)^k * iteratedDeriv k W 2)
    ∀ B d c : ℝ, 0 < B → 0 < d → 0 < c →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ A : ℝ≥0∞, A < volume (ball (0 : ℂ) (c * ε)) ∧
        ∀ N : ℕ, ∃ n ≥ N,
          volume {z : ℂ | ‖z‖ < B ∧ 1/2 + d < z.re ∧ ‖P n z‖ < ε} ≤ A

/-- The points eventually in every section are exhausted by increasing
tail intersections. An area bound along any cofinal subsequence suffices. -/
lemma area_transfer (S : ℕ → Set ℂ) (D : Set ℂ) (A : ℝ≥0∞)
    (hD : ∀ z ∈ D, ∀ᶠ n in atTop, z ∈ S n)
    (hA : ∀ N : ℕ, ∃ n ≥ N, volume (S n) ≤ A) : volume D ≤ A := by
  let T := fun N : ℕ => {z : ℂ | ∀ n ≥ N, z ∈ S n}
  have mono : Monotone T := by
    intro i j hij z hz n hn
    exact hz n (hij.trans hn)
  have sub : D ⊆ ⋃ N, T N := by
    intro z hz
    exact mem_iUnion.mpr (eventually_atTop.mp (hD z hz))
  apply (measure_mono sub).trans
  apply le_of_tendsto (tendsto_measure_iUnion_atTop (μ := volume) mono)
  exact Eventually.of_forall fun N => by
    obtain ⟨n, hn, ha⟩ := hA N
    exact (measure_mono (show T N ⊆ S n from fun _ hz => hz n hn)).trans ha

lemma exclude_zero (F : ℂ → ℂ) (P : ℕ → ℂ → ℂ) (hF : Differentiable ℂ F)
    (hp : ∀ z, Tendsto (fun n => P n z) atTop (𝓝 (F z)))
    (hs : ∀ B d c : ℝ, 0 < B → 0 < d → 0 < c →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ A : ℝ≥0∞, A < volume (ball (0 : ℂ) (c * ε)) ∧
        ∀ N : ℕ, ∃ n ≥ N,
          volume {z : ℂ | ‖z‖ < B ∧ 1/2 + d < z.re ∧ ‖P n z‖ < ε} ≤ A)
    (x : ℂ) (hx : 1/2 < x.re) : F x ≠ 0 := by
  intro hzero
  let B := ‖x‖ + 1
  let d := (x.re - 1/2) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨L, hL, hbound⟩ := (hF x).hasDerivAt.isBigO_sub.exists_pos
  have hnear : ∀ᶠ z : ℂ in 𝓝 x, ‖z‖ < B ∧ 1/2 + d < z.re ∧ ‖F z‖ ≤ L * dist z x := by
    have h₁ : ‖x‖ < B := by dsimp [B]; linarith
    have h₂ : 1/2 + d < x.re := by dsimp [d]; linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₁),
      continuous_re.continuousAt.eventually (lt_mem_nhds h₂), hbound.bound] with z hz hr hv
    exact ⟨hz, hr, by simpa [hzero, dist_eq_norm] using hv⟩
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp hnear
  let c := min r (1/L)
  have hc : 0 < c := lt_min hr (by positivity)
  obtain ⟨ε, hε, hsmall, A, hA, htail⟩ := hs B d c (by unfold B; positivity) hd hc
  let S := fun n => {z : ℂ | ‖z‖ < B ∧ 1/2 + d < z.re ∧ ‖P n z‖ < ε}
  have inside : ∀ z ∈ ball x (c * ε), ∀ᶠ n in atTop, z ∈ S n := by
    intro z hz
    have hz' := mem_ball.mp hz
    have hdist : dist z x < r :=
      hz'.trans_le ((mul_le_of_le_one_right hc.le hsmall.le).trans (min_le_left _ _))
    obtain ⟨hb, hd', hv⟩ := hlocal hdist
    have hlt : ‖F z‖ < ε := calc
      _ ≤ L * dist z x := hv
      _ < L * (c * ε) := mul_lt_mul_of_pos_left hz' hL
      _ ≤ L * (1 / L * ε) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
    filter_upwards [(hp z).norm.eventually (gt_mem_nhds hlt)] with n hn
    exact ⟨hb, hd', hn⟩
  have hvol := area_transfer S _ A inside htail
  rw [Complex.volume_ball] at hA hvol
  exact (not_lt_of_ge hvol) hA

lemma bridge (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    ∃ t : ℝ, F (1/2 + (t : ℂ) * I) ≠ 0 := by
  by_contra! h
  have ht : Tendsto (fun t : ℝ => 1/2 + (t : ℂ) * I) (𝓝[>] 0) (𝓝[≠] (1/2 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => 1/2 + (t : ℂ) * I) := by fun_prop
      simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have tne : t ≠ 0 := ne_of_gt ht
      simp [tne]
  have hf : ∃ᶠ z in 𝓝[≠] (1/2 : ℂ), F z = 0 :=
    ht.frequently (Frequently.of_forall h)
  have ha : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  exact hn (ha.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const isPreconnected_univ (mem_univ _) hf (mem_univ 2))

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2.H2 := by
  intro reflect small K _ _ hdeg hcyc Φ hΦ hagree
  let W := fun z : ℂ => (z - 1) * dedekindZeta K z
  let P := fun (n : ℕ) (z : ℂ) => ∑ k ∈ Finset.range n,
    (k.factorial : ℂ)⁻¹ * ((z - 2)^k * iteratedDeriv k W 2)
  have germ : Φ =ᶠ[𝓝 (2 : ℂ)] W := by
    have htwo : 1 < (2 : ℂ).re := by norm_num
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds htwo)] with z hz
    exact hagree z hz
  have hlim (z : ℂ) : Tendsto (fun n => P n z) atTop (𝓝 (Φ z)) := by
    have hz : z ∈ ball (2 : ℂ) (dist z 2 + 1) := mem_ball.mpr (by linarith)
    have hs := Complex.hasSum_taylorSeries_on_ball hΦ.differentiableOn hz
    simpa only [P, smul_eq_mul, fun k => germ.iteratedDeriv_eq k] using hs.tendsto_sum_nat
  have right := exclude_zero Φ P hΦ hlim (small K hdeg hcyc)
  refine ⟨?_, bridge Φ hΦ (right 2 (by norm_num))⟩
  intro z hz hne
  rcases lt_or_gt_of_ne hne with hleft | hright
  · intro hzero
    have hr : 1/2 < (1-z).re := by rw [sub_re, one_re]; linarith
    have hp : 0 < (1-z).re := by linarith
    have hn : 1-z ≠ 0 := fun h => by rw [h, zero_re] at hp; exact lt_irrefl _ hp
    have hg : Gammaℂ (1-z) ≠ 0 := by
      unfold Gammaℂ
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))))) (Gamma_ne_zero_of_re_pos hp)
    have eq := reflect K hdeg hcyc Φ hΦ hagree z hz (by linarith)
    rw [hzero, mul_zero] at eq
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn (Complex.exp_ne_zero _))
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hp))) (pow_ne_zero _ hg))
      (right (1-z) hr)) eq.symm
  · exact right z hright

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R3
