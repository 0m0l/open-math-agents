import OMAStatements.S_mo_284024
import Mathlib

open MeasureTheory Set

namespace OMA_Helpers

lemma gamma_lower (s R : ℝ) (hs : 1 ≤ s) (hR : 0 < R) :
    R ^ (s - 1) * Real.exp (-R) ≤ Real.Gamma s := by
  have hs0 : 0 < s := by linarith
  have hint := Real.GammaIntegral_convergent hs0
  have hsub : Ioi R ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hR.le
  rw [Real.Gamma_eq_integral hs0]
  calc R ^ (s - 1) * Real.exp (-R) = ∫ x in Ioi R, R ^ (s - 1) * Real.exp (-x) := by
        rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ ∫ x in Ioi R, Real.exp (-x) * x ^ (s - 1) := by
        refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi R).const_mul _)
          (hint.mono_set hsub) measurableSet_Ioi ?_
        intro x hx
        rw [mul_comm]
        have hx' : R < x := hx
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR.le hx'.le (by linarith)) (Real.exp_pos _).le
    _ ≤ _ := by
        refine setIntegral_mono_set hint ?_ (HasSubset.Subset.eventuallyLE hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : (0:ℝ) < x := hx
        simp only [Pi.zero_apply]
        positivity

lemma summ (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β) (z : ℝ) :
    Summable (fun n : ℕ => z ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
  set c : ℝ := 2 * (|z| + 1) with hc
  have hc0 : 0 < c := by positivity
  set R : ℝ := c ^ (1 / α) with hRdef
  have hR : 0 < R := by positivity
  have hRα : R ^ α = c := by
    rw [hRdef, ← Real.rpow_mul hc0.le, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hq : |z| / c < 1 := by
    rw [div_lt_one hc0]; have := abs_nonneg z; linarith
  have hgeo : Summable (fun n : ℕ => (Real.exp R / R ^ (β - 1)) * (|z| / c) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hgeo ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / α)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ α * n + β := by
    have : 1 / α < n := by linarith
    rw [div_lt_iff₀ hα] at this
    nlinarith
  have hg := gamma_lower _ R h1 hR
  have hG : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by linarith)
  have e1 : R ^ (α * n + β - 1) = c ^ n * R ^ (β - 1) := by
    rw [show α * n + β - 1 = α * n + (β - 1) by ring, Real.rpow_add hR, Real.rpow_mul hR.le, hRα,
      Real.rpow_natCast]
  rw [e1, Real.exp_neg] at hg
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hG]
  calc |z| ^ n / Real.Gamma (α * n + β) ≤ |z| ^ n / (c ^ n * R ^ (β - 1) * (Real.exp R)⁻¹) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hg
    _ = _ := by
        have := Real.exp_pos R
        have : 0 < R ^ (β - 1) := by positivity
        rw [div_pow]
        field_simp

lemma geo (B X lam : ℝ) (hX : 0 < X) (hl : 0 < lam) (hlt : lam < X) :
    HasSum (fun n : ℕ => B⁻¹ * (-lam / X) ^ n) (B⁻¹ * (1 - -lam / X)⁻¹) := by
  have h : |-lam / X| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hl, abs_of_pos hX]
    exact (div_lt_one hX).2 hlt
  exact (hasSum_geometric_of_abs_lt_one h).mul_left B⁻¹

lemma laplace (α ξ lam β : ℝ) (hα : 0 < α) (hξ : 0 < ξ) (hl : 0 < lam) (hlt : lam < ξ ^ α)
    (hβ : 0 < β) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(ξ * t)) *
      (t ^ (β - 1) * ∑' n : ℕ, (-(lam * t ^ α)) ^ n / Real.Gamma (α * (n : ℝ) + β))) =
      ξ ^ (α - β) / (ξ ^ α + lam) := by
  have hX : 0 < ξ ^ α := by positivity
  have hB : 0 < ξ ^ β := by positivity
  let G : ℝ → ℕ → ℝ → ℝ := fun b n t =>
    (b ^ n / Real.Gamma (α * n + β)) * (t ^ (α * n + β - 1) * Real.exp (-(ξ * t)))
  have hs : ∀ n : ℕ, 0 < α * n + β := fun n => by positivity
  have hGp : ∀ n : ℕ, 0 < Real.Gamma (α * n + β) := fun n => Real.Gamma_pos_of_pos (hs n)
  have hI : ∀ b n, ∫ t in Ioi 0, G b n t = (ξ ^ β)⁻¹ * (b / ξ ^ α) ^ n := by
    intro b n
    have := hGp n
    simp only [G]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (hs n) hξ, one_div,
      Real.inv_rpow hξ.le, Real.rpow_add hξ, Real.rpow_mul hξ.le, Real.rpow_natCast, div_pow]
    field_simp
  have hInt : ∀ b n, IntegrableOn (G b n) (Ioi 0) := by
    intro b n
    refine Integrable.const_mul (Integrable.of_integral_ne_zero ?_) _
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (hs n) hξ]
    have := hGp n
    positivity
  have hN : ∀ n, ∫ t in Ioi 0, ‖G (-lam) n t‖ = ∫ t in Ioi 0, G lam n t := by
    intro n
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht' : (0:ℝ) < t := ht
    have := hGp n
    simp only [G]
    rw [norm_mul, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg hl.le,
      Real.norm_of_nonneg this.le, Real.norm_of_nonneg (by positivity)]
  have key := hasSum_integral_of_summable_integral_norm (hInt (-lam)) (by
    simp only [hN, hI]
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hX).2 hlt)).mul_left _)
  simp only [hI] at key
  have h2 := key.unique (geo (ξ ^ β) (ξ ^ α) lam hX hl hlt)
  have h3 : (ξ ^ β)⁻¹ * (1 - -lam / ξ ^ α)⁻¹ = ξ ^ (α - β) / (ξ ^ α + lam) := by
    rw [Real.rpow_sub hξ]
    have : 1 - -lam / ξ ^ α = (ξ ^ α + lam) / ξ ^ α := by field_simp; ring
    rw [this]
    field_simp
  rw [← h3, ← h2]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have ht' : (0:ℝ) < t := ht
  simp only [G]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [show α * n + β - 1 = α * n + (β - 1) by ring, Real.rpow_add ht', Real.rpow_mul ht'.le,
    Real.rpow_natCast, ← neg_mul lam, mul_pow]
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_284024.main := by
  intro α ξ hα hα1 hξ lam hlt E
  have hl : 0 < lam := div_pos hα (by linarith)
  have hX : 0 < ξ ^ α := by positivity
  have L1 : (∫ t : ℝ in Set.Ioi 0, Real.exp (-(ξ * t)) * E 1 (-(lam * t ^ α))) =
        ξ ^ (α - 1) / (ξ ^ α + lam) := by
    have := OMA_Helpers.laplace α ξ lam 1 hα hξ hl hlt one_pos
    simpa only [sub_self, Real.rpow_zero, one_mul] using this
  have L2 : (∫ t : ℝ in Set.Ioi 0, Real.exp (-(ξ * t)) * (t ^ (α - 1) * E α (-(lam * t ^ α)))) =
        1 / (ξ ^ α + lam) := by
    have := OMA_Helpers.laplace α ξ lam α hα hξ hl hlt hα
    simpa only [sub_self, Real.rpow_zero] using this
  have I2 : IntegrableOn
        (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (α - 1) * E α (-(lam * t ^ α))))
        (Set.Ioi 0) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [L2]; positivity
  refine ⟨fun β hβ z => OMA_Helpers.summ α hα β hβ z, ?_, L1, ?_, ?_, ?_, I2, L2, ?_⟩
  · refine Integrable.of_integral_ne_zero ?_
    rw [L1]; positivity
  · rw [L1, Real.rpow_sub_one hξ.ne']
    field_simp
  · rw [add_comm, div_eq_mul_inv]
  · field_simp
    ring
  · intro T hT
    have h := I2.mono_set (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0)
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at h ⊢
    have hc : ContinuousOn (fun t : ℝ => Real.exp (ξ * t)) (Icc 0 T) := by fun_prop
    refine (h.continuousOn_mul hc isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro t _
    simp only
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
