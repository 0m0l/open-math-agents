import OMAStatements.S_mo_386777
import Mathlib

/-!
# mo-386777: growth and mean square of the square-root weighted Möbius sum

Conjunct 1 (RH iff `Σ_{n≤x} μ(n)/√n = O(x^ε)`): wBR's proof (sections `Mertens`, `OMA.MO386777`).
Conjunct 2 (RH + simple zeros + negative-moment bound ⇒ bounded logarithmic mean square):
truncated explicit formula `Σ_{n≤x} μ(n)/√n = 1/ζ(1/2) + Σ_{|γ|<T} x^{iγ}/(iγ ζ'(ρ)) + left line + o(1)`
along good heights `T_k` (where `|1/ζ| ≪ T^{1/8}` from the RH bound on `Re s ≥ 1/2 + 10⁻¹²` and
Landau's local formula), a Gaussian-weighted mean value for exponential sums, zero counts in unit
windows, the negative-moment hypothesis (`θ < 2` suffices), and Fatou's lemma (section `OMA.P386777`).
-/


-- Copied (LTS wiki 392496/392497) from proofs/oeis-a070548.lean, credit @julianibarz; that file adapts
-- senamakel/erdos-985 and senamakel/lindelof-rh (sources cited inline below).
section

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Kernel.lean

/-!
# The Cesàro–Perron kernel via Mellin inversion

The Mellin transform of `t ↦ max 0 (1 - t)` is `1 / (s (s + 1))` for `0 < re s`, and Mellin
inversion then evaluates `(1/2π) ∫ y^(c+ti) / ((c+ti)(c+ti+1)) dt = max 0 (1 - 1/y)`.
-/

open Complex MeasureTheory Set

namespace Erdos985.Analytic.PerronKernel

/-- The function whose Mellin transform is `1 / (s (s + 1))`. -/
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_cesaro : Continuous cesaro := by
  unfold cesaro; fun_prop
lemma cesaro_eq_on_Ioi {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_right (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp
lemma hasMellin_cesaro {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [cesaro_eq_on_Ioi ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [cesaro_eq_on_Ioi ht]
lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero h0 h1
lemma norm_denom_ge (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs1 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hn1 : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs1
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases le_total (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
lemma continuous_inv_denom (c : ℝ) (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)
/-- The reciprocal of the denominator is integrable on the vertical line. -/
lemma integrable_inv_denom (c : ℝ) (hc : 0 < c) :
    Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (continuous_inv_denom c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_one]
  have h := norm_denom_ge c hc t
  have hpos : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le hpos h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, mul_inv]
theorem perron_cesaro_aux (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have hmel : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_cesaro (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have hconv : MellinConvergent cesaro (c : ℂ) := (hasMellin_cesaro (by simpa using hc)).1
  have hvert : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom c hc
  have hinv := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) hconv hvert
    continuous_cesaro.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  exact hinv
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Weighted.lean

/-!
# Perron's formula with the weight `(1 − n/N)`

`(1/2πi) ∫_{(c)} y^s / (s(s+1)) ds = max(0, 1 − 1/y)` for `y > 0`, `c > 0`, and the resulting
weighted Perron formula for an absolutely convergent Dirichlet series.
-/

open Complex MeasureTheory Set Filter

namespace Erdos985.Analytic.PerronKernel
theorem perron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := perron_cesaro_aux y c hy hc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one hy]; exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
/-- The kernel `y^s / (s(s+1))` on the line `re s = c`. -/
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))

lemma norm_K (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp
lemma integrable_K (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have hcont : Continuous (K c y) := by
    unfold K
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (y ^ c))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_K c y t hy]
lemma integral_norm_K (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [norm_K c y _ hy]
  rw [integral_const_mul]
lemma term_mul_eq (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (hN : 1 ≤ N) :
    LSeries.term a ((c : ℂ) + t * I) n * ((N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem perron_weighted (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hN0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_K c _ hc (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, integral_norm_K c _ (hpos n hn)]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left ((N : ℝ) ^ c * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = fun t => ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_eq a c t N n hN
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [perron_kernel _ c (hpos n hn) hc]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioo] at hn
    have hn0 : n ≠ 0 := by omega
    have hle : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hnN : N ≤ n := by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hn0)]
      · have hlt : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast h
        simp [hlt]
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Bounds.lean

/-!
# Pointwise and integral bounds for the rational Perron kernels on `Re s = c`
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronAux

lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable fun t : ℝ => (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v

end Erdos985.Analytic.PerronAux
section
open Filter Real
open scoped Nat Topology

namespace OMA.OeisA070548

private lemma zetaFractionalTailMeasurable : ∀ s : ℂ,
    MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  intro s
  have h1 : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.floor_mono.measurable))
  have h2 : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * -(s + 1))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-(s + 1)))
  have h_ae : (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * Complex.exp ((Real.log t : ℂ) * -(s + 1)))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))]
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log (le_of_lt ht0)]
  exact (h1.mul h2).aestronglyMeasurable.congr h_ae

private lemma zetaFractionalTailIntegrable : ∀ {s : ℂ}, 1 / 4 < s.re →
    MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  intro s hs
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-5 / 4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  refine h_dom.mono' (zetaFractionalTailMeasurable s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
  have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have h_re : (-(s + 1)).re ≤ -5 / 4 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
  calc ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
    _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
    _ ≤ 1 * t ^ (-5 / 4 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
    _ = t ^ (-5 / 4 : ℝ) := one_mul _

private lemma zetaEulerMaclaurinRight : ∀ {s : ℂ}, 1 < s.re →
    (s - 1) * riemannZeta s - s =
      -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  intro s hs
  have h_bigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
      Real.rpow_one, one_mul, le_refl]
  have h_ls := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) hs h_bigO (fun _ => by norm_num)
  have h_lhs : LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s = riemannZeta s := by
    have h_f1 : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by
      ext n
      simp
    rw [h_f1, LSeries_one_eq_riemannZeta hs]
  rw [h_lhs] at h_ls
  have h_t_pow : ∀ t ∈ Set.Ioi (1 : ℝ),
      (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht])
    calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ ht0).symm
      _ = (t : ℂ) ^ (-s) := by congr 1; ring
  have h_neg_s_re : (-s).re < -1 := by
    rw [Complex.neg_re]
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : (s - 1).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have h_int_t_val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_t_pow]
    rw [integral_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h_neg_eq : -s + 1 = -(s - 1) := by ring
    rw [h_neg_eq, neg_div_neg_eq]
  have h_int_t : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)).congr_fun
      (fun t ht => (h_t_pow t ht).symm) measurableSet_Ioi
  have h_int_frac : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    zetaFractionalTailIntegrable (by linarith)
  have h_fun_eq :
      (fun t : ℝ => (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    simp only [Complex.ofReal_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [h_fun_eq, MeasureTheory.integral_sub h_int_t h_int_frac, h_int_t_val] at h_ls
  have h_inv : (s - 1) * (1 / (s - 1)) = 1 := mul_one_div_cancel hs1
  calc (s - 1) * riemannZeta s - s
    _ = (s - 1) * (s * (1 / (s - 1) -
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) - s := by
      rw [h_ls]
    _ = s * ((s - 1) * (1 / (s - 1))) - s -
        s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      ring
    _ = -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [h_inv]
      ring

private lemma zetaFractionalMellinDifferentiable :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 1 / 4 < s.re} := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  let F : ℂ → ℝ → ℂ := fun s t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1))
  let bound : ℝ → ℝ := fun t => 8 * t ^ (-9 / 8 : ℝ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  intro s₀ hs₀
  have hU_nhds : U ∈ nhds s₀ := hU_open.mem_nhds hs₀
  have hF_meas : ∀ᶠ s in nhds s₀, MeasureTheory.AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall zetaFractionalTailMeasurable
  have hF_int : MeasureTheory.Integrable (F s₀) μ := zetaFractionalTailIntegrable hs₀
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ := by
    have h_log : Measurable (fun t : ℝ => (Real.log t : ℂ) * (-1 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-1 : ℂ)
    have h_ae : (fun t : ℝ => F s₀ t * ((Real.log t : ℂ) * (-1 : ℂ))) =ᵐ[μ] F' s₀ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp [F, F']
      rw [Complex.ofReal_log (le_of_lt ht0)]
      ring
    exact ((zetaFractionalTailMeasurable s₀).mul h_log.aestronglyMeasurable).congr h_ae
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖F' s t‖ ≤ bound t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -5 / 4 := by
        have : 1 / 4 < s.re := hs
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    have h_log_nonneg : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have h_log_bound : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
      have h_rpow_pos : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 (1 / 8)
      have h_log_rpow : Real.log (t ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log t :=
        Real.log_rpow ht0 (1 / 8)
      have h_log_le : Real.log (t ^ (1 / 8 : ℝ)) ≤ t ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos h_rpow_pos
      linarith
    have h_norm3 : ‖Complex.log (t : ℂ)‖ ≤ 8 * t ^ (1 / 8 : ℝ) := by
      rw [← Complex.ofReal_log (le_of_lt ht0), Complex.norm_real, Real.norm_of_nonneg h_log_nonneg]
      exact h_log_bound
    have h_prod : ‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ ≤
        t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ)) :=
      mul_le_mul h_norm2 h_norm3 (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht0) _)
    calc ‖F' s t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ * ‖(-1 : ℂ)‖) := by
        dsimp [F']
        rw [norm_mul, norm_mul, norm_mul]
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖) := by
        rw [norm_neg, norm_one, mul_one]
      _ ≤ 1 * (t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ))) :=
        mul_le_mul h_norm1 h_prod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = 8 * (t ^ (-5 / 4 : ℝ) * t ^ (1 / 8 : ℝ)) := by ring
      _ = 8 * t ^ (-9 / 8 : ℝ) := by
        rw [← Real.rpow_add ht0]
        norm_num
  have h_bound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 / 8 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 8
  have h_deriv : ∀ᵐ t ∂μ, ∀ s ∈ U, HasDerivAt (fun w => F w t) (F' s t) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s _hs
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    have hd1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hd2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      hd1.const_cpow (Or.inl ht_ne)
    exact hd2.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_nhds hF_meas hF_int hF'_meas h_bound h_bound_int h_deriv).2
  exact h_main.differentiableAt.differentiableWithinAt

private lemma zetaPoleRemovedDifferentiable :
    Differentiable ℂ (fun s : ℂ => if s = 1 then (1 : ℂ) else (s - 1) * riemannZeta s) := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem).mp
  constructor
  · intro s hs
    have hs1 : s ≠ 1 := hs.2
    have h_diff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have h_eq : (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) =ᶠ[nhds s]
        (fun w : ℂ => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact if_neg hw
    exact (h_eq.differentiableAt_iff.mpr h_diff).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self]
    have h_tendsto : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
      riemannZeta_residue_one
    have h_eq : (fun w : ℂ => (w - 1) * riemannZeta w) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg (Set.mem_compl_singleton_iff.mp hw)).symm
    have h1 : (if (1 : ℂ) = 1 then (1 : ℂ) else (1 - 1) * riemannZeta 1) = 1 := if_pos rfl
    rw [ContinuousWithinAt, h1]
    exact h_tendsto.congr' h_eq

private lemma zetaFractionalMellinBound : ∀ {s : ℂ}, 1 / 2 ≤ s.re →
    ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
  intro s hs
  let F : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have h_norm_int : ‖∫ t in Set.Ioi (1 : ℝ), F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ :=
    MeasureTheory.norm_integral_le_integral_norm F
  have h_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
      ‖F t‖ ≤ t ^ (-3 / 2 : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_frac_nonneg : 0 ≤ t - (⌊t⌋₊ : ℝ) := by linarith
    have h_frac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h_frac_nonneg]
      exact h_frac_le
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -3 / 2 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    calc ‖F t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
      _ ≤ 1 * t ^ (-3 / 2 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
      _ = t ^ (-3 / 2 : ℝ) := one_mul _
  have h_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  have h_mono : ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun t => norm_nonneg (F t))) h_int h_ae
  have h_eval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  linarith

theorem riemannZeta_norm_le_on_half_plane : ∀ {s : ℂ}, 1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 2 * ‖s‖ + 1 :=
by
  intro s hs_re hs1
  let U : Set ℂ := {w : ℂ | 1 / 4 < w.re}
  let J : ℂ → ℂ := fun w => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
  let h : ℂ → ℂ := fun w => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w
  let L : ℂ → ℂ := fun w => h w - w
  let R : ℂ → ℂ := fun w => -w * (w - 1) * J w
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear (1 / 4)
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hL_diff : Differentiable ℂ L := zetaPoleRemovedDifferentiable.sub differentiable_id
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.differentiableOn.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U :=
    ((differentiableOn_id.neg.mul (differentiableOn_id.sub (differentiableOn_const 1))).mul
      zetaFractionalMellinDifferentiable)
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    norm_num
  have h_ev : L =ᶠ[nhds (2 : ℂ)] R := by
    have hV_open : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_V : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hV_open.mem_nhds h2_V] with w hw
    have hw1 : w ≠ 1 := by
      intro h_eq
      rw [h_eq, Complex.one_re] at hw
      exact lt_irrefl 1 hw
    dsimp [L, R, h, J]
    rw [if_neg hw1]
    exact zetaEulerMaclaurinRight hw
  have h_eqOn : Set.EqOn L R U :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_pre h2_mem h_ev
  have hs_U : s ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    linarith
  have h_LR : L s = R s := h_eqOn hs_U
  dsimp [L, R, h] at h_LR
  rw [if_neg hs1] at h_LR
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h_zeta_eq : riemannZeta s = 1 / (s - 1) - s * J s + 1 := by
    apply mul_left_cancel₀ hs_sub
    calc (s - 1) * riemannZeta s
      _ = -s * (s - 1) * J s + s := eq_add_of_sub_eq h_LR
      _ = (s - 1) * (1 / (s - 1) - s * J s + 1) := by
        linear_combination -mul_one_div_cancel hs_sub
  have hJ_bound : ‖J s‖ ≤ 2 := zetaFractionalMellinBound hs_re
  have h_tri1 : ‖1 / (s - 1) - s * J s + 1‖ ≤ ‖1 / (s - 1) - s * J s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
  have h_tri2 : ‖1 / (s - 1) - s * J s‖ ≤ ‖1 / (s - 1)‖ + ‖s * J s‖ := norm_sub_le _ _
  rw [norm_div, norm_one, norm_mul] at h_tri2
  rw [norm_one] at h_tri1
  rw [h_zeta_eq]
  nlinarith [norm_nonneg s]

end OMA.OeisA070548
end

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/RH.lean

/-!
# Step 1: RH in usable forms

* `riemannZeta_ne_zero_of_RH`, `riemannZeta₁_ne_zero_of_RH`: no zeros right of the critical line.
* `xiZeta_zero_re_of_RH`: every zero of `ξ` lies on the critical line.
-/

namespace Lindelof

open Complex
/-- RH: `ζ` has no zeros with `Re s > 1/2` (other than the junk value at the pole). -/
theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have := hRH s h htriv hs1
  linarith
/-- RH: the entire function `ζ₁(s) = (s - 1) ζ(s)` has no zeros with `Re s > 1/2`. -/
theorem riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [riemannZeta₁_one]
  · intro h
    apply riemannZeta_ne_zero_of_RH hRH hs hs1
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
end Lindelof
-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/LogZeta.lean

/-!
# Step 5: a logarithm of `ζ₁(s) / (s + 1)` on `Re s > 1/2`
`ζ₁(s) / (s + 1) = ζ(s) (s - 1)/(s + 1)` is holomorphic and, under RH, nonvanishing on the
half-plane; the half-plane is simply connected, so it has a holomorphic logarithm. Normalized
against the Euler product, that logarithm is bounded on `2 ≤ σ ≤ 5`. (Dividing by `s + 1`
removes the `log (s - 1)` growth, which would otherwise spoil the three-lines step.)
-/

namespace Lindelof

open Complex Set Filter Topology ArithmeticFunction
/-- The half-plane `Re s > 1/2`. -/
def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

/-- The function whose logarithm we take: `ζ₁(s) / (s + 1)`. -/
noncomputable def zetaQ (s : ℂ) : ℂ := riemannZeta₁ s / (s + 1)
/-- Two distinct solutions of `exp z = 1` are at least `2π` apart. -/
lemma two_pi_le_norm_sub_of_exp_eq_one {z w : ℂ} (hz : exp z = 1) (hw : exp w = 1)
    (hne : z ≠ w) : 2 * Real.pi ≤ ‖z - w‖ := by
  have h : exp (z - w) = 1 := by rw [exp_sub, hz, hw, div_one]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by simpa using hn))
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, norm_mul, norm_intCast, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  nlinarith [Real.pi_pos]
/-- The solution set of `exp z = 1` is discrete. -/
lemma isDiscrete_exp_eq_one : IsDiscrete {z : ℂ | exp z = 1} :=
  ⟨DiscreteTopology.of_forall_le_dist (r := 2 * Real.pi) (by positivity) fun a b hab => by
    show 2 * Real.pi ≤ dist a b
    rw [Subtype.dist_eq, dist_eq_norm]
    exact two_pi_le_norm_sub_of_exp_eq_one a.2 b.2 (Subtype.coe_injective.ne hab)⟩
/-- Two continuous logarithms of the same function on a preconnected set differ by a
constant. -/
lemma sub_eq_sub_of_exp_eq {U : Set ℂ} (hU : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ s ∈ U, exp (f s) = exp (g s))
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x - g x = f y - g y :=
  hU.constant_of_mapsTo isDiscrete_exp_eq_one (hf.sub hg)
    (fun s hs => by simp [exp_sub, h s hs]) hx hy
/-- A continuous logarithm of a holomorphic function on an open set is holomorphic. -/
lemma differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {g M : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hM : ContinuousOn M U) (h : ∀ s ∈ U, exp (M s) = g s) :
    DifferentiableOn ℂ M U := by
  intro s₀ hs₀
  have hg0 : g s₀ ≠ 0 := by rw [← h s₀ hs₀]; exact exp_ne_zero _
  have hgd : ∀ s ∈ U, DifferentiableAt ℂ g s := fun s hs => hg.differentiableAt (hU.mem_nhds hs)
  have hcont : ContinuousAt (fun s => g s / g s₀) s₀ := (hgd s₀ hs₀).continuousAt.div_const _
  have hball : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (g s₀ / g s₀) := by
    rw [div_self hg0]; exact Metric.ball_mem_nhds _ one_pos
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ U ∧ g s / g s₀ ∈ Metric.ball (1 : ℂ) 1 :=
    (hU.eventually_mem hs₀).and (hcont.preimage_mem_nhds hball)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hslit : ∀ s ∈ Metric.ball s₀ ε, g s / g s₀ ∈ slitPlane := by
    intro s hs
    have h1 := (hB s hs).2
    rw [Metric.mem_ball, dist_eq_norm] at h1
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (abs_re_le_norm (g s / g s₀ - 1)).trans_lt h1
    rw [sub_re, one_re] at this
    linarith [neg_abs_le ((g s / g s₀).re - 1)]
  set L : ℂ → ℂ := fun s => log (g s / g s₀) + M s₀ with hL
  have hLd : ∀ s ∈ Metric.ball s₀ ε, DifferentiableAt ℂ L s := fun s hs =>
    (((hgd s (hB s hs).1).div_const _).clog (hslit s hs)).add_const _
  have hLc : ContinuousOn L (Metric.ball s₀ ε) := fun s hs =>
    (hLd s hs).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M (Metric.ball s₀ ε) :=
    hM.mono fun s hs => (hB s hs).1
  have hexp : ∀ s ∈ Metric.ball s₀ ε, exp (M s) = exp (L s) := by
    intro s hs
    rw [hL, exp_add, exp_log ((div_ne_zero_iff.mpr ⟨?_, hg0⟩)), h s (hB s hs).1, h s₀ hs₀,
      div_mul_cancel₀ _ hg0]
    rw [← h s (hB s hs).1]; exact exp_ne_zero _
  have hs₀B : s₀ ∈ Metric.ball s₀ ε := Metric.mem_ball_self hε
  have heq : ∀ s ∈ Metric.ball s₀ ε, M s = L s := by
    intro s hs
    have := sub_eq_sub_of_exp_eq (convex_ball s₀ ε).isPreconnected hMc hLc hexp hs hs₀B
    simp only [hL, div_self hg0, log_one, zero_add, sub_self] at this
    exact sub_eq_zero.mp this
  have hevEq : M =ᶠ[𝓝 s₀] L :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hε) heq
  exact ((hLd s₀ hs₀B).congr_of_eventuallyEq hevEq).differentiableWithinAt
/-- The coefficients `Λ(n) / log n` of `log ζ`. -/
noncomputable def logZetaCoeff : ℕ → ℂ := fun n ↦ Λ n / Real.log n

lemma norm_logZetaCoeff_le (n : ℕ) : ‖logZetaCoeff n‖ ≤ 1 := by
  simp only [logZetaCoeff, norm_div, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact div_le_one_of_le₀ vonMangoldt_le_log (Real.log_natCast_nonneg n)
lemma LSeriesSummable_logZetaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logZetaCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_logZetaCoeff_le n) hs
lemma continuousOn_LSeries_logZetaCoeff :
    ContinuousOn (LSeries logZetaCoeff) {s | 1 < s.re} := by
  refine (LSeries_differentiableOn logZetaCoeff).continuousOn.mono fun s (hs : 1 < s.re) => ?_
  show LSeries.abscissaOfAbsConv logZetaCoeff < s.re
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hs)
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_logZetaCoeff (by simpa using hy)
lemma norm_LSeries_logZetaCoeff_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LSeries logZetaCoeff s‖ ≤ ∑' n, ‖LSeries.term logZetaCoeff 2 n‖ := by
  have h2 : Summable (LSeries.term logZetaCoeff 2) :=
    LSeriesSummable_logZetaCoeff (by norm_num)
  have hs' : Summable (LSeries.term logZetaCoeff s) :=
    LSeriesSummable_logZetaCoeff (by linarith)
  have hpoint (n : ℕ) : ‖LSeries.term logZetaCoeff s n‖ ≤ ‖LSeries.term logZetaCoeff 2 n‖ :=
    LSeries.norm_term_le_of_re_le_re logZetaCoeff (s := 2) (s' := s) (by simpa using hs) n
  have hsum := hs'.norm.tsum_le_tsum hpoint h2.norm
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hs'.norm).trans hsum
/-- The logarithm of `(s - 1)/(s + 1)` used for normalization is bounded on `σ ≥ 2`. -/
lemma norm_log_sub_log_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖log (s - 1) - log (s + 1)‖ ≤ Real.log 3 + 2 * Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [sub_re, log_re, log_re]
    set a := ‖s - 1‖
    set b := ‖s + 1‖
    have ha : 1 ≤ a := by
      have := re_le_norm (s - 1); rw [sub_re, one_re] at this; linarith
    have hb : 1 ≤ b := by
      have := re_le_norm (s + 1); rw [add_re, one_re] at this; linarith
    have hab : b ≤ a + 2 := by
      have := norm_add_le (s - 1) 2; rw [show s - 1 + 2 = s + 1 by ring] at this
      simpa using this
    have hba : a ≤ b + 2 := by
      have := norm_sub_le (s + 1) 2; rw [show s + 1 - 2 = s - 1 by ring] at this
      simpa using this
    have h1 : Real.log b ≤ Real.log 3 + Real.log a := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log a ≤ Real.log 3 + Real.log b := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [sub_im, log_im, log_im]
    have := abs_arg_le_pi (s - 1)
    have := abs_arg_le_pi (s + 1)
    rw [abs_le] at *
    constructor <;> linarith
theorem exists_log_zetaQ (hRH : RiemannHypothesis) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M halfPlane ∧
      (∀ s ∈ halfPlane, exp (M s) = zetaQ s) ∧
      ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C := by
  have hne1 : ∀ s ∈ halfPlane, s + 1 ≠ 0 := by
    intro s (hs : 1 / 2 < s.re) h
    have := congrArg re h; simp at this; linarith
  have hzd : DifferentiableOn ℂ zetaQ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn.div
      (differentiableOn_id.add_const 1) hne1
  have hz0 : ∀ s ∈ halfPlane, zetaQ s ≠ 0 := fun s hs =>
    div_ne_zero (riemannZeta₁_ne_zero_of_RH hRH hs) (hne1 s hs)
  have hopen : IsOpen halfPlane := isOpen_lt continuous_const continuous_re
  have hsc : IsSimplyConnected halfPlane := by
    have : ContractibleSpace halfPlane := (convex_halfSpace_re_gt (1 / 2 : ℝ)).contractibleSpace
      ⟨2, show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨M₀, hM₀c, hM₀e⟩ := exists_continuousOn_eqOn_exp_comp hsc hopen hzd.continuousOn
    (by rintro ⟨s, hs, h0⟩; exact hz0 s hs h0)
  have hM₀e' : ∀ s ∈ halfPlane, exp (M₀ s) = zetaQ s := fun s hs => hM₀e hs
  -- the Euler-product logarithm on `σ > 1`
  set V : Set ℂ := {s | 1 < s.re} with hV
  let G : ℂ → ℂ := fun s => log (s - 1) - log (s + 1) + LSeries logZetaCoeff s
  have hVH : V ⊆ halfPlane := fun s (hs : 1 < s.re) =>
    show 1 / 2 < s.re by linarith
  have hGc : ContinuousOn G V := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_LSeries_logZetaCoeff
    · exact (continuousOn_id.sub continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    · exact (continuousOn_id.add continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hGe : ∀ s ∈ V, exp (M₀ s) = exp (G s) := by
    intro s (hs : 1 < s.re)
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hs2 : s + 1 ≠ 0 := hne1 s (hVH hs)
    rw [hM₀e' s (hVH hs)]
    simp only [G, exp_add, exp_sub, exp_log hs1', exp_log hs2]
    rw [show LSeries logZetaCoeff s = LSeries (fun n : ℕ ↦ (Λ n / Real.log n : ℂ)) s from rfl,
      riemannZeta_eq_exp_LSeries hs, riemannZeta_eq_inv_sub_mul hs1, zetaQ]
    field_simp
  have h2V : (2 : ℂ) ∈ V := show (1 : ℝ) < (2 : ℂ).re by norm_num
  set c := M₀ 2 - G 2 with hc
  have hconst : ∀ s ∈ V, M₀ s - G s = c := fun s hs =>
    sub_eq_sub_of_exp_eq (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
      (hM₀c.mono hVH) hGc hGe hs h2V
  have hc1 : exp c = 1 := by
    rw [hc, exp_sub, hGe 2 h2V, div_self (exp_ne_zero _)]
  refine ⟨fun s => M₀ s - c, ?_, ?_, ?_⟩
  · exact (differentiableOn_of_exp_eq hopen hzd hM₀c hM₀e').sub_const c
  · intro s hs
    simp only [exp_sub, hc1, div_one, hM₀e' s hs]
  · refine ⟨Real.log 3 + 2 * Real.pi + ∑' n, ‖LSeries.term logZetaCoeff 2 n‖, ?_⟩
    intro s hs _
    have hsV : s ∈ V := show 1 < s.re by linarith
    have : M₀ s - c = G s := by rw [← hconst s hsV]; ring
    show ‖M₀ s - c‖ ≤ _
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_log_sub_log_le hs)
      (norm_LSeries_logZetaCoeff_le hs))
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/BorelCaratheodory.lean

/-!
# Step 6: Borel–Carathéodory gives `‖M s‖ ≪_δ log (|t| + 2)` on `σ ≥ 1/2 + δ`

`Re M = log |zetaQ| ≤ C log (|t| + 2)` by `norm_zeta_le_poly`; apply
`Complex.borelCaratheodory` on discs centred at `5/2 + it` of radius `2 - δ/2`.
-/

namespace Lindelof

open Complex Metric
/-- `zetaQ` is continuous on `Re s > -1`. -/
theorem continuousOn_zetaQ : ContinuousOn zetaQ {s : ℂ | -1 < s.re} := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (differentiable_riemannZeta₁.continuous.continuousAt).div (by fun_prop)
  intro h
  have := congrArg Complex.re h
  simp at this
  simp only [Set.mem_ofPred_eq] at hs
  linarith
/-- For `Re s ≥ 0` and `s ≠ 1`, `‖zetaQ s‖ ≤ ‖ζ s‖`. -/
theorem norm_zetaQ_le_norm_zeta {s : ℂ} (hs : 0 ≤ s.re) (hs1 : s ≠ 1) :
    ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hadd : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp
  have hle : ‖s - 1‖ ≤ ‖s + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  have hpos : 0 < ‖s + 1‖ := norm_pos_iff.mpr hadd
  rw [zetaQ, h1, norm_div, norm_mul, div_le_iff₀ hpos]
  calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s + 1‖ * ‖riemannZeta s‖ := by gcongr
    _ = _ := by ring
/-- Under RH, `‖zetaQ s‖ ≤ K (|t| + 2)` on `1/2 ≤ σ ≤ 5`. -/
theorem norm_zetaQ_le :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2) := by
  have hC (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs5 : s.re ≤ 5) (ht : 1 ≤ |s.im|) :
      ‖riemannZeta s‖ ≤ (14 : ℝ) * |s.im| := by
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
    have hnorm : ‖s‖ ≤ 5 + |s.im| := by
      have h := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hden : 1 ≤ ‖s - 1‖ := by
      have h := abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h
      exact ht.trans h
    have hinv := (div_le_one (by positivity : 0 < ‖s - 1‖)).2 hden
    linarith [OMA.OeisA070548.riemannZeta_norm_le_on_half_plane hs hs1]
  let C : ℝ := 14
  have hcpt : IsCompact (closedBall (3 : ℂ) (7 / 2)) := isCompact_closedBall _ _
  have hcont : ContinuousOn zetaQ (closedBall (3 : ℂ) (7 / 2)) := by
    refine continuousOn_zetaQ.mono fun z hz => ?_
    have h1 := abs_re_le_norm (z - 3)
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [sub_re, Set.mem_ofPred_eq] at h1 ⊢
    norm_num at h1
    have := (abs_le.mp (h1.trans hz)).1
    linarith
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max 1 (max B C), le_max_left _ _, fun s hs1 hs5 => ?_⟩
  have hK : 0 ≤ max 1 (max B C) := le_trans zero_le_one (le_max_left _ _)
  have ht : 0 ≤ |s.im| := abs_nonneg _
  by_cases hsm : 1 ≤ |s.im|
  · have hne : s ≠ 1 := by rintro rfl; simp at hsm; linarith
    calc ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := norm_zetaQ_le_norm_zeta (by linarith) hne
      _ ≤ C * |s.im| := hC s hs1 hs5 hsm
      _ ≤ max 1 (max B C) * |s.im| := by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
  · push Not at hsm
    have hmem : s ∈ closedBall (3 : ℂ) (7 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im]
      norm_num
      have : |s.re - 3| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    calc ‖zetaQ s‖ ≤ B := hB s hmem
      _ ≤ max 1 (max B C) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
/-- Under RH, `Re M ≤ log K + log (|t| + 2)` on `1/2 < σ ≤ 5`. -/
theorem re_le_of_exp_eq {M : ℂ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2))
    (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s) {s : ℂ} (hs : 1 / 2 < s.re) (hs5 : s.re ≤ 5) :
    (M s).re ≤ Real.log K + Real.log (|s.im| + 2) := by
  have h := hKb s hs.le hs5
  rw [← hexp s hs, Complex.norm_exp] at h
  rw [← Real.log_mul (by positivity) (by positivity)]
  rw [← Real.log_exp (M s).re]
  exact Real.log_le_log (Real.exp_pos _) h
theorem norm_log_zetaQ_le {M : ℂ → ℂ}
    (hM : DifferentiableOn ℂ M halfPlane) (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s)
    (hbd : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖M s‖ ≤ C * Real.log (|s.im| + 2) := by
  intro δ hδ
  obtain ⟨K, hK1, hKb⟩ := norm_zetaQ_le
  obtain ⟨C₀, hC₀⟩ := hbd
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  set C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2), fun s hs hs2 => ?_⟩
  set t := s.im with ht
  set L := Real.log (|t| + 2) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [abs_nonneg t])
  have hL0 : 0 < L := hlog2.trans_le hL2
  set c : ℂ := (5 / 2 : ℝ) + t * I with hc
  have hcre : c.re = 5 / 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  set R : ℝ := 2 - d / 2 with hR
  set Mx : ℝ := Real.log K + Real.log (|t| + 4) with hMx
  have hlog4 : 0 < Real.log (|t| + 4) := Real.log_pos (by linarith [abs_nonneg t])
  have hMx0 : 0 < Mx := by positivity
  set f : ℂ → ℂ := fun z => M (c + z) with hf
  -- the disc `c + ball 0 R` lies in the strip `1/2 + d/2 < σ < 9/2`
  have hball : ∀ z ∈ ball (0 : ℂ) R, 1 / 2 < (c + z).re ∧ (c + z).re ≤ 5 ∧
      |(c + z).im| ≤ |t| + 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    have h2 := (abs_im_le_norm z).trans hz.le
    simp only [add_re, add_im, hcre, hcim]
    refine ⟨by linarith, by linarith, ?_⟩
    calc |t + z.im| ≤ |t| + |z.im| := abs_add_le _ _
      _ ≤ |t| + 2 := by linarith
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hmem : c + z ∈ halfPlane := (hball z hz).1
    have : DifferentiableAt ℂ M (c + z) :=
      hM.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hmem)
    exact (this.comp z (by fun_prop)).differentiableWithinAt
  have hfre : Set.MapsTo f (ball 0 R) {w | w.re ≤ Mx} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball z hz
    have := re_le_of_exp_eq hK1 hKb hexp h1 h2
    simp only [Set.mem_ofPred_eq, hf, hMx]
    refine this.trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  -- the point
  set z₀ := s - c with hz₀
  have hz₀n : ‖z₀‖ ≤ 2 - d := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [hz₀, sub_re, sub_im, hcre, hcim, ht, sub_self, abs_zero, add_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  have hz₀b : z₀ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hBC := Complex.borelCaratheodory hMx0 hfd hfre hR0 hz₀b
  have hfz : f z₀ = M s := by simp [hf, hz₀]
  have hf0 : ‖f 0‖ ≤ C₁ := by
    simp only [hf, add_zero]
    exact (hC₀ c (by rw [hcre]; norm_num) (by rw [hcre]; norm_num)).trans (le_max_left _ _)
  rw [hfz] at hBC
  set r := ‖z₀‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hRr : d / 2 ≤ R - r := by rw [hR]; linarith
  have hRr0 : 0 < R - r := by linarith
  have key : ‖M s‖ ≤ (2 * Mx * 2 + C₁ * 4) / (d / 2) := by
    refine hBC.trans ?_
    rw [← add_div]
    calc (2 * Mx * r + ‖f 0‖ * (R + r)) / (R - r) ≤ (2 * Mx * 2 + C₁ * 4) / (R - r) := by
          gcongr
          · linarith
          · linarith
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hRr
  -- convert to `log (|t| + 2)`
  have hlt4 : Real.log (|t| + 4) ≤ L + L := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_nonneg t]
  have hKL : Real.log K ≤ Real.log K / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hlogK
  have hCL : C₁ ≤ C₁ / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hC₁
  refine key.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : 8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2) * L * (d / 2)
      = 4 * (Real.log K / Real.log 2 * L + 2 * L + C₁ / Real.log 2 * L) := by
    field_simp
    norm_num
  rw [this]
  linarith
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/ThreeLines.lean

/-!
# Step 7: Hadamard three-lines with logarithmic growth

If `F` is holomorphic on the closed strip `a ≤ σ ≤ b`, `‖F‖ ≤ A log (|t| + 2)` on the strip and
`‖F‖ ≤ B` on the right edge, then `‖F(σ + it)‖ ≤ C log (|t| + 2)^{(b-σ)/(b-a)}`.

Proof: `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` applied to
`F(s) exp((s - i t₀)²)`, which is bounded on the strip and concentrated at height `t₀`.
-/

namespace Lindelof

open Complex
/-- `log (|t| + 2)` times a Gaussian centred at `t₀` is at most `5 log (|t₀| + 2)`. -/
lemma log_mul_exp_neg_sq_le (t t₀ : ℝ) :
    Real.log (|t| + 2) * Real.exp (-(t - t₀) ^ 2) ≤ 5 * Real.log (|t₀| + 2) := by
  set u := |t - t₀| with hu
  set L := Real.log (|t₀| + 2) with hL
  have hu0 : 0 ≤ u := abs_nonneg _
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t₀])
  have hlog2 := Real.log_two_gt_d9
  have h1 : Real.log (|t| + 2) ≤ L + Real.log (u + 2) := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have : |t| ≤ |t₀| + u := by
      have := abs_sub_abs_le_abs_sub t t₀; linarith
    nlinarith [abs_nonneg t₀]
  have h2 : Real.log (u + 2) ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by positivity); linarith
  have h3 : Real.log (|t| + 2) ≤ L * (2 * u + 3) := by nlinarith
  have hsq : (t - t₀) ^ 2 = u ^ 2 := (sq_abs _).symm
  rw [hsq]
  have he : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hpos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  have hmul : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : (2 * u + 3) * Real.exp (-u ^ 2) ≤ 5 := by
    have : 2 * u + 3 ≤ 5 * Real.exp (u ^ 2) := by nlinarith
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc Real.log (|t| + 2) * Real.exp (-u ^ 2) ≤ L * (2 * u + 3) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h3 hpos.le
    _ = L * ((2 * u + 3) * Real.exp (-u ^ 2)) := by ring
    _ ≤ L * 5 := mul_le_mul_of_nonneg_left h4 hL0
    _ = 5 * L := by ring
lemma norm_exp_shift_sq (s : ℂ) (t₀ : ℝ) :
    ‖exp ((s - t₀ * I) ^ 2)‖ = Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [pow_two]
theorem norm_le_log_rpow_of_strip {F : ℂ → ℂ} {a b A B : ℝ} (hab : a < b)
    (hF : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hA : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A * Real.log (|s.im| + 2))
    (hB : ∀ s : ℂ, s.re = b → ‖F s‖ ≤ B) :
    ∃ C : ℝ, ∀ σ t : ℝ, a ≤ σ → σ ≤ b →
      ‖F (σ + t * I)‖ ≤ C * Real.log (|t| + 2) ^ ((b - σ) / (b - a)) := by
  set A' := max A 1
  set B' := max B 1
  set K := max (a ^ 2) (b ^ 2)
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp (le_max_of_le_left (sq_nonneg a))
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  have hA' : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A' * Real.log (|s.im| + 2) := fun s h1 h2 =>
    (hA s h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlogpos _).le)
  have hsqK : ∀ σ : ℝ, a ≤ σ → σ ≤ b → σ ^ 2 ≤ K := fun σ h1 h2 => by
    rcases le_total 0 σ with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  refine ⟨5 * A' * Real.exp K * (B' * Real.exp K), fun σ t₀ hσa hσb => ?_⟩
  set G : ℂ → ℂ := fun s => F s * exp ((s - t₀ * I) ^ 2) with hG
  set L := Real.log (|t₀| + 2)
  have hL : 0 < L := hlogpos t₀
  have hGd : DifferentiableOn ℂ G {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    hF.mul (by fun_prop)
  -- bound on the whole closed strip
  have hGbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ ≤ 5 * A' * Real.exp K * L := by
    intro s h1 h2
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hexp : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) =
        Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hk : Real.exp (s.re ^ 2) ≤ Real.exp K := Real.exp_le_exp.mpr (hsqK _ h1 h2)
    have hg := log_mul_exp_neg_sq_le s.im t₀
    calc ‖F s‖ * (Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2))
        ≤ A' * Real.log (|s.im| + 2) * (Real.exp K * Real.exp (-(s.im - t₀) ^ 2)) := by
          have hsA := hA' s h1 h2
          gcongr
          exact (norm_nonneg _).trans hsA
      _ = A' * Real.exp K * (Real.log (|s.im| + 2) * Real.exp (-(s.im - t₀) ^ 2)) := by ring
      _ ≤ A' * Real.exp K * (5 * L) := by gcongr
      _ = 5 * A' * Real.exp K * L := by ring
  have hright : ∀ s ∈ re ⁻¹' {b}, ‖G s‖ ≤ B' * Real.exp K := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hk : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by nlinarith [hsqK s.re (by linarith) (by linarith)])
    gcongr
    exact (hB s hs).trans (le_max_left _ _)
  have hstrip : ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip a b,
      a ≤ s.re ∧ s.re ≤ b := fun s hs => hs
  have hdc : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip a b) := by
    apply DifferentiableOn.diffContOnCl
    refine hGd.mono (closure_minimal ?_ ?_)
    · intro s hs; exact ⟨hs.1.le, hs.2.le⟩
    · exact (isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_re continuous_const)
  have hbdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip a b) := by
    refine ⟨5 * A' * Real.exp K * L, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hGbd s (hstrip s hs).1 (hstrip s hs).2
  set z : ℂ := σ + t₀ * I
  have hzre : z.re = σ := by simp [z]
  have hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip a b := by
    show z.re ∈ Set.Icc a b; rw [hzre]; exact ⟨hσa, hσb⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab hz hdc hbdd
    (fun s hs => hGbd s (le_of_eq hs.symm) (by rw [show s.re = a from hs]; exact hab.le)) hright
  rw [hzre] at h3
  set θ := (σ - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hexpo : 1 - θ = (b - σ) / (b - a) := by
    simp only [θ]; field_simp; ring
  -- `‖F z‖ ≤ ‖G z‖`
  have hFG : ‖F z‖ ≤ ‖G z‖ := by
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have : z.im = t₀ := by simp [z]
    rw [this, sub_self]
    have : 1 ≤ Real.exp (z.re ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
    nlinarith [norm_nonneg (F z)]
  set P := 5 * A' * Real.exp K
  have hP1 : 1 ≤ P := by
    have : (1:ℝ) ≤ 5 * A' := by linarith
    simpa [P] using one_le_mul_of_one_le_of_one_le this hK1
  have hQ1 : 1 ≤ B' * Real.exp K := one_le_mul_of_one_le_of_one_le hB'1 hK1
  have hPpow : P ^ (1 - θ) ≤ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP1 (show 1 - θ ≤ 1 by linarith)
  have hQpow : (B' * Real.exp K) ^ θ ≤ B' * Real.exp K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hθ1
  have hP0 : 0 ≤ P := by linarith
  rw [Real.mul_rpow hP0 hL.le] at h3
  rw [← hexpo]
  have hLp : 0 ≤ L ^ (1 - θ) := Real.rpow_nonneg hL.le _
  calc ‖F z‖ ≤ ‖G z‖ := hFG
    _ ≤ P ^ (1 - θ) * L ^ (1 - θ) * (B' * Real.exp K) ^ θ := h3
    _ ≤ P * L ^ (1 - θ) * (B' * Real.exp K) := by
        gcongr
    _ = P * (B' * Real.exp K) * L ^ (1 - θ) := by ring
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Statement.lean

/-!
# Target statements (fixed once written; see the conjectures tracker, rule 3)

None of these statements has a formal-conjectures counterpart (checked against
google-deepmind/formal-conjectures `86a2f58`, 2026-11-24: no Mertens, Redheffer, Riesz or
Hardy–Littlewood entry), so they are fixed here.
* `mertens x = ∑_{n ≤ x} μ(n)`, the Mertens function.
* `MertensBound`: `M(x) = O(x^{1/2+ε})` for every `ε > 0` (Littlewood, C. R. Acad. Sci. Paris 154
  (1912) 263–266: this follows from RH; the converse also holds but is not in scope).
* `InvZetaBound`: `1/ζ(s) = O_{ε,δ}(|t|^ε)` uniformly on `Re s ≥ 1/2 + δ`, `|Im s| ≥ 1`
  (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2).
* `riesz`/`RieszBound`: the Riesz function `∑_{k ≥ 1} (-1)^{k+1} x^k / ((k-1)! ζ(2k))` is
  `O(x^{1/4+ε})` (M. Riesz, Acta Math. 40 (1916)).
* `hardyLittlewood`/`HardyLittlewoodBound`: `∑_n μ(n)/n · exp(-x/n²) = O(x^{-1/4+ε})`
  (Hardy–Littlewood, Acta Math. 41 (1916) 119–196).
* `redheffer`/`RedhefferBound`: Redheffer's matrix (`R_{ij} = 1` if `j = 1` or `i ∣ j`, else `0`),
  `det R_n = M(n)` (Redheffer 1977), hence `det R_n = O(n^{1/2+ε})`.
`RiemannHypothesis` is Mathlib's statement; it enters the main library only as a hypothesis.
-/

namespace Mertens

open Filter Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The Mertens function `M(x) = ∑_{1 ≤ n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μ n
/-- **Littlewood's bound**: `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
def MertensBound : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun x : ℝ => (mertens x : ℝ)) =O[atTop] fun x : ℝ => x ^ (1 / 2 + ε)

end Mertens

-- The following asymptotic estimate is from Lindelof/Main.lean in the Lindelof package.
namespace Lindelof

open Filter

theorem eventually_mul_log_rpow_le {α C c : ℝ} (hα : α < 1) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, C * Real.log (t + 2) ^ α ≤ c * Real.log (t + 2) := by
  have hlog : Tendsto (fun t : ℝ => Real.log (t + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have hdecay : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ |C| * x ^ (-(1 - α)) ≤ c := by
    refine (eventually_ge_atTop 1).and ?_
    have := (hdecay.const_mul |C|)
    simp only [mul_zero] at this
    exact (this.eventually (ge_mem_nhds hc))
  filter_upwards [hlog.eventually hev] with t ⟨h1, h2⟩
  set x := Real.log (t + 2)
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ α = x ^ (-(1 - α)) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  calc C * x ^ α ≤ |C| * x ^ α := by
        gcongr; exact le_abs_self C
    _ = (|C| * x ^ (-(1 - α))) * x := by rw [hsplit]; ring
    _ ≤ c * x := by gcongr
end Lindelof


-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/InvZeta.lean

/-!
# Step A: `1/ζ(s) ≪ |t|^ε` on `σ ≥ 1/2 + δ` under RH

lindelof-rh gives a holomorphic logarithm `M` of `zetaQ = ζ₁/(s+1)` on `σ > 1/2` with
`‖M(σ+it)‖ ≤ C log(|t|+2)^α`, `α < 1`, on `1/2 + δ ≤ σ ≤ 2` (Borel–Carathéodory, then
Hadamard three-lines). Then `1/ζ = (s-1)/((s+1) exp M)`, so `‖1/ζ‖ ≤ exp ‖M‖ ≤ C_ε (|t|+2)^ε`.
`invZ s = (s - 1)/ζ₁(s)` is the entire-on-`σ > 1/2` version of `1/ζ` (it is `0` at `s = 1`,
where Mathlib's `riemannZeta 1` is a junk value).
-/

namespace Mertens

open Complex Filter Lindelof
open scoped ArithmeticFunction.Moebius

/-- `(s - 1)/ζ₁(s)`, equal to `1/ζ(s)` for `s ≠ 1`. -/
noncomputable def invZ (s : ℂ) : ℂ := (s - 1) / riemannZeta₁ s
lemma invZ_eq {s : ℂ} (hs : s ≠ 1) : invZ s = (riemannZeta s)⁻¹ := by
  rw [riemannZeta_eq_inv_sub_mul hs, mul_inv, inv_inv]
  unfold invZ
  rw [div_eq_mul_inv]
theorem differentiableOn_invZ (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZ halfPlane := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => s - 1) halfPlane := by fun_prop
  have h2 : DifferentiableOn ℂ riemannZeta₁ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn
  exact h1.div h2 (fun s hs => riemannZeta₁_ne_zero_of_RH hRH hs)
lemma norm_sub_one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
  nlinarith
/-- `C L^α ≤ η L + K` for all `t`, where `L = log(|t| + 2)` and `0 ≤ α < 1`. -/
lemma exists_log_rpow_le {α C η : ℝ} (hα : α < 1) (hα0 : 0 ≤ α) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      C * Real.log (|t| + 2) ^ α ≤ η * Real.log (|t| + 2) + K := by
  obtain ⟨T, hT⟩ := (eventually_mul_log_rpow_le (C := C) hα hη).exists_forall_of_atTop
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  refine ⟨|C| * Real.log (|T| + 2) ^ α, by
    have := hlogpos T; positivity, fun t => ?_⟩
  have hK0 : 0 ≤ |C| * Real.log (|T| + 2) ^ α := by have := hlogpos T; positivity
  by_cases ht : T ≤ |t|
  · have := hT |t| ht
    linarith
  · push Not at ht
    have hL := hlogpos t
    have h1 : C * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|t| + 2) ^ α :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : Real.log (|t| + 2) ^ α ≤ Real.log (|T| + 2) ^ α := by
      apply Real.rpow_le_rpow hL.le _ hα0
      apply Real.log_le_log (by positivity)
      linarith [le_abs_self T]
    have h3 : |C| * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|T| + 2) ^ α :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    nlinarith
lemma rpow_le_one_add_rpow {L β α : ℝ} (hL : 0 < L) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    L ^ β ≤ 1 + L ^ α := by
  by_cases h : L ≤ 1
  · have := Real.rpow_le_one hL.le h hβ0
    have := Real.rpow_nonneg hL.le α
    linarith
  · push Not at h
    have := Real.rpow_le_rpow_of_exponent_le h.le hβα
    linarith
/-- **Step A**, strip version: under RH, for `0 < δ < 3/2` and `ε > 0`,
`‖invZ s‖ ≤ C (|t| + 2)^ε` on `1/2 + δ ≤ σ ≤ 2`, for all `t`. -/
theorem norm_invZ_le (hRH : RiemannHypothesis) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖invZ s‖ ≤ C * (|s.im| + 2) ^ ε := by
  obtain ⟨M, hMd, hexp, C₀, hC₀⟩ := exists_log_zetaQ hRH
  obtain ⟨C₂, hC₂⟩ := norm_log_zetaQ_le hMd hexp ⟨C₀, hC₀⟩ (δ / 2) (by positivity)
  set a : ℝ := 1 / 2 + δ / 2 with ha
  have hab : a < 2 := by linarith
  have hsub : {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs => by
    show 1 / 2 < s.re
    linarith [hs.1]
  obtain ⟨C₃, hC₃⟩ := norm_le_log_rpow_of_strip (B := C₀) hab (hMd.mono hsub)
    (fun s h1 h2 => hC₂ s h1 h2) (fun s h => hC₀ s (by linarith) (by linarith))
  set α : ℝ := (3 / 2 - δ) / (2 - a) with hα
  have h2a : 0 < 2 - a := by linarith
  have hα1 : α < 1 := by rw [hα, div_lt_one h2a]; linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) h2a.le
  obtain ⟨K, hK0, hK⟩ := exists_log_rpow_le (C := |C₃|) hα1 hα0 hε
  refine ⟨Real.exp (|C₃| + K), Real.exp_pos _, fun s h1 h2 => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := re_add_im s
  have hM := hC₃ s.re s.im (by linarith) h2
  rw [hs] at hM
  set L := Real.log (|s.im| + 2) with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith [abs_nonneg s.im])
  have hβ0 : 0 ≤ (2 - s.re) / (2 - a) := div_nonneg (by linarith) h2a.le
  have hβα : (2 - s.re) / (2 - a) ≤ α := div_le_div_of_nonneg_right (by linarith) h2a.le
  have hβ := rpow_le_one_add_rpow hL0 hβ0 hβα
  have hMb : ‖M s‖ ≤ |C₃| + ε * L + K := by
    have e1 : C₃ * L ^ ((2 - s.re) / (2 - a)) ≤ |C₃| * (1 + L ^ α) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₃) (Real.rpow_nonneg hL0.le _)).trans
        (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
    have e2 := hK s.im
    rw [← hLdef] at e2
    nlinarith
  have hsH : s ∈ halfPlane := show 1 / 2 < s.re by linarith
  have hplus : s + 1 ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have hζ : riemannZeta₁ s = (s + 1) * exp (M s) := by
    rw [hexp s hsH, zetaQ, mul_div_cancel₀ _ hplus]
  have hnorm : ‖invZ s‖ ≤ Real.exp ‖M s‖ := by
    rw [invZ, hζ, norm_div, norm_mul, Complex.norm_exp]
    have hp : 0 < ‖s + 1‖ := norm_pos_iff.mpr hplus
    have hle := norm_sub_one_le_norm_add_one (s := s) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : Real.exp ‖M s‖ * Real.exp (M s).re ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := neg_abs_le (M s).re
      have := abs_re_le_norm (M s)
      linarith
    nlinarith [norm_nonneg (s - 1)]
  calc ‖invZ s‖ ≤ Real.exp ‖M s‖ := hnorm
    _ ≤ Real.exp (|C₃| + K + ε * L) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (|C₃| + K) * (|s.im| + 2) ^ ε := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im]), hLdef, mul_comm ε]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Shift.lean

/-!
# Step B: moving a vertical line integral across a strip

If `f` is holomorphic on the closed strip `a ≤ σ ≤ b`, integrable on both edges, and tends to
`0` uniformly in `σ` as `|t| → ∞`, then `∫ f(a + it) dt = ∫ f(b + it) dt`.

Proof: Cauchy's theorem on the rectangle `[a, b] × [-T, T]`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`); the horizontal sides are at most
`η (b - a)` and the vertical sides converge to the line integrals.
-/

namespace Mertens
open Complex MeasureTheory Filter Set Topology
open scoped Interval
theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (ha : Integrable fun t : ℝ => f (a + t * I))
    (hb : Integrable fun t : ℝ => f (b + t * I))
    (hdec : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖f (σ + T * I)‖ ≤ η ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ η) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  set A := ∫ t : ℝ, f (a + t * I)
  set B := ∫ t : ℝ, f (b + t * I)
  set VA : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (a + t * I)
  set VB : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (b + t * I)
  set H : ℝ → ℂ := fun T =>
    (∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)) - ∫ x : ℝ in a..b, f (x + T * I)
  have hlimA : Tendsto VA atTop (𝓝 A) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlimB : Tendsto VB atTop (𝓝 B) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, H T + I • VB T - I • VA T = 0 := by
    intro T
    have hsub : [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).re, ((b : ℂ) + (T : ℂ) * I).re]] ×ℂ
        [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).im, ((b : ℂ) + (T : ℂ) * I).im]] ⊆
        {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
      intro s hs
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at hs
      rw [mem_reProdIm, uIcc_of_le hab] at hs
      exact hs.1
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f _ _ (hf.mono hsub)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h
    simpa [H, VA, VB] using h
  have hH : Tendsto H atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    set η := e / (2 * (b - a) + 2) with hη
    have hη0 : 0 < η := by rw [hη]; apply div_pos he; linarith
    filter_upwards [hdec η hη0] with T hT
    rw [dist_zero_right]
    have h1 : ‖∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).2
    have h2 : ‖∫ x : ℝ in a..b, f (x + T * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).1
    have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
    calc ‖H T‖ ≤ η * |b - a| + η * |b - a| := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * (b - a) * η := by rw [habs]; ring
      _ < e := by
        rw [hη, mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  have h1 : Tendsto (fun T => I • (VB T - VA T)) atTop (𝓝 (I • (B - A))) :=
    (hlimB.sub hlimA).const_smul I
  have h2 : (fun T => I • (VB T - VA T)) = fun T => -H T := by
    funext T
    have := hrect T
    rw [smul_sub]
    linear_combination this
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 (by simpa using hH.neg)
  have : B - A = 0 := by
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h I_ne_zero
    · exact h
  exact (sub_eq_zero.mp this).symm
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Perron.lean

/-!
# Step C: the Cesàro–Perron formula for `μ` on the line `σ₀ > 1/2`
erdos-985's `perron_weighted` gives, on the line `Re s = 2`,
`∑_{0<n<N} μ(n)(1 - n/N) = (1/2π) ∫ (1/ζ)(s) N^s / (s(s+1)) dt`. Under RH the integrand
`F_N(s) = invZ(s) N^s/(s(s+1))` is holomorphic on `σ > 1/2` and `O((1+|t|)^{-3/2})` uniformly on
`σ₀ ≤ σ ≤ 2` (Step A with `ε = 1/2`), so Step B moves the line to any `σ₀ ∈ (1/2, 2)`.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Lindelof
open scoped ArithmeticFunction.Moebius
/-- The Perron integrand `invZ(s) y^s / (s(s+1))`. -/
noncomputable def F (y : ℝ) (s : ℂ) : ℂ := invZ s * (y : ℂ) ^ s / (s * (s + 1))
lemma norm_ge_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    min s.re 1 * (1 + |s.im|) / 2 ≤ ‖s‖ := by
  have h1 : s.re ≤ ‖s‖ := le_trans (le_abs_self _) (abs_re_le_norm s)
  have h2 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have hm1 : min s.re 1 ≤ 1 := min_le_right _ _
  have hm2 : min s.re 1 ≤ s.re := min_le_left _ _
  have hm0 : 0 < min s.re 1 := lt_min hs one_pos
  nlinarith [abs_nonneg s.im]
lemma norm_add_one_ge {s : ℂ} (hs : 0 ≤ s.re) : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
  have h := norm_ge_of_re_pos (s := s + 1) (by simp; linarith)
  have : min (s + 1).re 1 = 1 := min_eq_right (by simp; linarith)
  rw [this, one_mul, add_im, one_im, add_zero] at h
  exact h

lemma ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl; simp at hs

lemma add_one_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith
/-- `1/‖s(s+1)‖ ≤ (4/m) (1 + |t|)^{-2}` for `Re s ≥ m`, `0 < m ≤ 1`. -/
lemma inv_norm_mul_le {s : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hs : m ≤ s.re) :
    1 / (‖s‖ * ‖s + 1‖) ≤ 4 / m * (1 + |s.im|) ^ (-2 : ℝ) := by
  have h1 := norm_ge_of_re_pos (s := s) (by linarith)
  have h2 := norm_add_one_ge (s := s) (by linarith)
  have hmm : m ≤ min s.re 1 := le_min hs hm1
  have hu : 0 < 1 + |s.im| := by positivity
  have hprod : m * (1 + |s.im|) ^ 2 / 4 ≤ ‖s‖ * ‖s + 1‖ := by
    have : m * (1 + |s.im|) / 2 ≤ ‖s‖ :=
      le_trans (by gcongr) h1
    calc m * (1 + |s.im|) ^ 2 / 4 = (m * (1 + |s.im|) / 2) * ((1 + |s.im|) / 2) := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := by
        apply mul_le_mul this h2 (by positivity) (norm_nonneg _)
  have hpos : 0 < m * (1 + |s.im|) ^ 2 / 4 := by positivity
  rw [Real.rpow_neg hu.le, Real.rpow_two]
  calc 1 / (‖s‖ * ‖s + 1‖) ≤ 1 / (m * (1 + |s.im|) ^ 2 / 4) :=
        one_div_le_one_div_of_le hpos hprod
    _ = 4 / m * ((1 + |s.im|) ^ 2)⁻¹ := by field_simp
/-- The strip `σ₀ ≤ σ ≤ 2` lies in `σ > 1/2`. -/
lemma strip_subset {σ₀ : ℝ} (h : 1 / 2 < σ₀) :
    {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs =>
  show 1 / 2 < s.re by linarith [hs.1]
theorem differentiableOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    DifferentiableOn ℂ (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} := by
  intro s hs
  have hre : 0 < s.re := by linarith [hs.1]
  have h1 : DifferentiableWithinAt ℂ invZ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} s :=
    ((differentiableOn_invZ hRH).mono (strip_subset h)) s hs
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.2 hy.ne'))
  have h3 : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  have h4 : s * (s + 1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos hre) (add_one_ne_zero_of_re_pos hre)
  exact (h1.mul h2.differentiableWithinAt).div h3.differentiableWithinAt h4
/-- Uniform bound on the strip: `‖F_y(s)‖ ≤ K y^σ (1 + |t|)^{-3/2}`. -/
theorem norm_F_le (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : ℝ), 0 < y → ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 →
      ‖F y s‖ ≤ K * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH (ε := 1 / 2) (δ := σ₀ - 1 / 2) (by norm_num)
    (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  refine ⟨C * 2 * (4 / m), by positivity, fun y hy s hs1 hs2 => ?_⟩
  have hre : 0 < s.re := by linarith
  have hu : 0 < 1 + |s.im| := by positivity
  have hinv := hC s (by linarith) hs2
  have hpow : (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    calc (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |s.im|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hu.le
      _ ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hden := inv_norm_mul_le hm0 hm1 (show m ≤ s.re from (min_le_left _ _).trans hs1)
  have hF : ‖F y s‖ = ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖)) := by
    rw [F, norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
    ring
  rw [hF]
  have hcomb : (1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ) =
      (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  have hy' : 0 < y ^ s.re := Real.rpow_pos_of_pos hy _
  calc ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖))
      ≤ (C * (2 * (1 + |s.im|) ^ (1 / 2 : ℝ))) * y ^ s.re *
          (4 / m * (1 + |s.im|) ^ (-2 : ℝ)) := by
        gcongr
        exact hinv.trans (by gcongr)
    _ = C * 2 * (4 / m) * y ^ s.re *
          ((1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ)) := by ring
    _ = C * 2 * (4 / m) * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by rw [hcomb]
lemma continuous_line (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

lemma line_re (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp
lemma line_im (c t : ℝ) : ((c : ℂ) + t * I).im = t := by simp
/-- A function continuous on the line and bounded by `K (1+|t|)^{-r}`, `r > 1`, is integrable. -/
lemma integrable_of_le_rpow {g : ℝ → ℂ} (hg : Continuous g) {K r : ℝ} (hr : 1 < r)
    (hb : ∀ t, ‖g t‖ ≤ K * (1 + |t|) ^ (-r)) : Integrable g := by
  have hi : Integrable fun t : ℝ => K * (1 + |t|) ^ (-r) := by
    have := (Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow hr 0).const_mul K
    simpa using this
  exact hi.mono' hg.aestronglyMeasurable (Eventually.of_forall hb)
theorem continuousOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    ContinuousOn (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} :=
  (differentiableOn_F hRH hy h).continuousOn

theorem continuous_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) : Continuous fun t : ℝ => F y ((c : ℂ) + t * I) :=
  (continuousOn_F hRH hy h).comp_continuous (continuous_line c) fun t => by
    simp only [mem_ofPred_eq, line_re]; exact ⟨hc1, hc2⟩
theorem integrable_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) :
    Integrable fun t : ℝ => F y ((c : ℂ) + t * I) := by
  obtain ⟨K, -, hK⟩ := norm_F_le hRH h h2
  refine integrable_of_le_rpow (continuous_F_line hRH hy h hc1 hc2) (r := 3 / 2) (K := K * y ^ c)
    (by norm_num) fun t => ?_
  have := hK y hy ((c : ℂ) + t * I) (by rw [line_re]; exact hc1) (by rw [line_re]; exact hc2)
  rwa [line_re, line_im] at this
/-- **Step C, shift**: under RH the Perron integral on `Re s = 2` equals the one on `σ₀`. -/
theorem integral_F_shift (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h1 : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) :
    ∫ t : ℝ, F y ((σ₀ : ℂ) + t * I) = ∫ t : ℝ, F y ((2 : ℝ) + t * I) := by
  obtain ⟨K, hK0, hK⟩ := norm_F_le hRH h1 h2
  refine integral_vertical_eq_of_strip h2.le (differentiableOn_F hRH hy h1)
    (integrable_F_line hRH hy h1 h2 le_rfl h2.le)
    (integrable_F_line hRH hy h1 h2 h2.le le_rfl) ?_
  intro η hη
  set K' := K * max (y ^ σ₀) (y ^ (2 : ℝ)) with hK'
  have hK'0 : 0 < K' := by
    have : 0 < y ^ σ₀ := Real.rpow_pos_of_pos hy _
    positivity
  filter_upwards [eventually_ge_atTop (K' / η), eventually_ge_atTop (0 : ℝ)] with T hT hT0
  intro σ hσ1 hσ2
  have hyσ : y ^ σ ≤ max (y ^ σ₀) (y ^ (2 : ℝ)) := by
    rcases le_or_gt 1 y with hy1 | hy1
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hy1 hσ2)
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hσ1)
  have hbound : ∀ u : ℝ, |u| = T → ‖F y ((σ : ℂ) + u * I)‖ ≤ η := by
    intro u hu
    have := hK y hy ((σ : ℂ) + u * I) (by rw [line_re]; exact hσ1) (by rw [line_re]; exact hσ2)
    rw [line_re, line_im, hu] at this
    have hT1 : (1 + T) ^ (-(3 / 2) : ℝ) ≤ (1 + T) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT2 : (1 + T) ^ (-1 : ℝ) = 1 / (1 + T) := by rw [Real.rpow_neg_one, one_div]
    have hT3 : K' * (1 / (1 + T)) ≤ η := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hη] at hT
      nlinarith
    calc ‖F y ((σ : ℂ) + u * I)‖ ≤ K * y ^ σ * (1 + T) ^ (-(3 / 2) : ℝ) := this
      _ ≤ K' * (1 + T) ^ (-1 : ℝ) := by
        rw [hK']
        apply mul_le_mul (mul_le_mul_of_nonneg_left hyσ hK0.le) hT1 (by positivity)
        positivity
      _ ≤ η := by rw [hT2]; exact hT3
  exact ⟨hbound T (abs_of_nonneg hT0), hbound (-T) (by rw [abs_neg, abs_of_nonneg hT0])⟩
lemma LSeries_moebius_eq_invZ {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)) s = invZ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [invZ_eq hs1]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs
/-- **Step C**: the Cesàro–Perron formula for `μ` on the line `σ₀ ∈ (1/2, 2)`, under RH. -/
theorem cesaro_moebius_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, F N ((σ₀ : ℂ) + t * I) := by
  have hsum : Summable fun n : ℕ => ‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 2))
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hP := Erdos985.Analytic.PerronKernel.perron_weighted (fun n => (μ n : ℂ)) 2 (by norm_num)
    hsum N hN
  rw [hP, integral_F_shift hRH (by exact_mod_cast hN) h1 h2]
  congr 2
  funext t
  have hre : 1 < (((2 : ℝ) : ℂ) + t * I).re := by simp
  rw [LSeries_moebius_eq_invZ hre, F]
  push_cast
  ring
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Littlewood.lean

/-!
# Steps D–E: Littlewood's bound `M(x) = O(x^{1/2+ε})` under RH

Let `A(N) = ∑_{0<n<N} μ(n)(N - n)`. Then `M(N) = A(N+1) - A(N)` exactly (Step D), and by Step C

    M(N) = (1/2π) ∫ invZ(s) ((N+1)^{s+1} - N^{s+1}) / (s(s+1)) dt,   s = σ₀ + it.
Step E bounds the integrand pointwise. The difference `d = (N+1)^{s+1} - N^{s+1}` satisfies both
`‖d‖ ≤ 2 (N+1)^{σ+1}` and (mean value theorem) `‖d‖ ≤ ‖s+1‖ (N+1)^σ`, hence
`‖d‖ ≤ 2^θ (N+1)^{σ+θ} ‖s+1‖^{1-θ}` for `θ ∈ [0,1]`. With `‖invZ‖ ≪ (1+|t|)^ε` (Step A) the
integrand is `≪ (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`; `θ = 2ε` makes it integrable, and
`σ₀ = 1/2 + ε` gives `M(N) ≪ (N+1)^{1/2+3ε}`.
So no sharp-cutoff Perron formula is needed: the difference of two Cesàro means at consecutive
integers *is* the sharp sum, and the interpolation between the two bounds on `d` recovers the
convergence that the sharp kernel `y^s/s` lacks.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
open scoped ArithmeticFunction.Moebius

/-- `A(N) = ∑_{0<n<N} μ(n)(N - n) = ∑_{m<N} M(m)`. -/
noncomputable def cesA (N : ℕ) : ℂ := ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * ((N : ℂ) - n)
lemma cesA_eq_Icc (N : ℕ) : cesA N = ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * ((N : ℂ) - n) := by
  unfold cesA
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioo, Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Ioo, Finset.mem_Icc, not_and, not_lt] at hn hn'
    have : n = N := by have := hn' (by omega); omega
    subst this
    simp
/-- **Step D**: `M(N) = A(N+1) - A(N)`. -/
theorem mertens_nat_eq (N : ℕ) : ((mertens N : ℤ) : ℂ) = cesA (N + 1) - cesA N := by
  have hI : Finset.Ioo 0 (N + 1) = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [cesA, hI, cesA_eq_Icc, ← Finset.sum_sub_distrib, mertens, Nat.floor_natCast]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  ring
theorem cesA_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    cesA N = (1 / (2 * Real.pi)) * ∫ t : ℝ, (N : ℂ) * F N ((σ₀ : ℂ) + t * I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have : cesA N = (N : ℂ) * ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N) := by
    rw [cesA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  rw [this, cesaro_moebius_eq hRH h1 h2 N hN, integral_const_mul]
  ring
/-- `min`-interpolation: `z ≤ X`, `z ≤ Y` give `z ≤ X^θ Y^{1-θ}`. -/
lemma le_rpow_mul_rpow {z X Y θ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hzX : z ≤ X) (hzY : z ≤ Y)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : z ≤ X ^ θ * Y ^ (1 - θ) := by
  have hsplit : ∀ W : ℝ, 0 ≤ W → W = W ^ θ * W ^ (1 - θ) := fun W hW => by
    rw [← Real.rpow_add' hW (by norm_num), add_sub_cancel, Real.rpow_one]
  rcases le_total X Y with h | h
  · calc z ≤ X := hzX
      _ = X ^ θ * X ^ (1 - θ) := hsplit X hX
      _ ≤ X ^ θ * Y ^ (1 - θ) := by
        gcongr
  · calc z ≤ Y := hzY
      _ = Y ^ θ * Y ^ (1 - θ) := hsplit Y hY
      _ ≤ X ^ θ * Y ^ (1 - θ) := by gcongr
/-- `(N+1)·(N+1)^s - N·N^s`, bounded by the mean value theorem. -/
lemma norm_diff_le_mvt {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (s + 1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : ∀ u ∈ Icc (N : ℝ) (N + 1), HasDerivWithinAt f ((s + 1) * (u : ℂ) ^ s) (Icc (N : ℝ) (N + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have := hasDerivAt_ofReal_cpow_const hu0 hs1
    rw [add_sub_cancel_right] at this
    exact this.hasDerivWithinAt
  have hb : ∀ u ∈ Ico (N : ℝ) (N + 1), ‖(s + 1) * (u : ℂ) ^ s‖ ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0]
    gcongr
    exact hu.2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf hb ((N : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have hfeq : ∀ u : ℝ, 0 < u → f u = (u : ℂ) * (u : ℂ) ^ s := fun u hu => by
    simp only [f]
    rw [cpow_add _ _ (ofReal_ne_zero.2 hu.ne'), cpow_one, mul_comm]
  rw [hfeq _ (by linarith), hfeq _ hN0] at this
  push_cast at this ⊢
  linarith
lemma norm_diff_le_triv {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ 2 * ((N : ℝ) + 1) ^ (s.re + 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ = ((N : ℝ) + 1) ^ (s.re + 1) := by
    rw [norm_mul, show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hN1, Complex.norm_real, Real.norm_of_nonneg hN1.le,
      Real.rpow_add hN1, Real.rpow_one, mul_comm]
  have h2 : ‖(N : ℂ) * (N : ℂ) ^ s‖ ≤ ((N : ℝ) + 1) ^ (s.re + 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast h
      rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos hN0, Complex.norm_real, Real.norm_of_nonneg hN0.le]
      calc (N : ℝ) * (N : ℝ) ^ s.re = (N : ℝ) ^ (s.re + 1) := by
            rw [Real.rpow_add hN0, Real.rpow_one, mul_comm]
        _ ≤ ((N : ℝ) + 1) ^ (s.re + 1) :=
            Real.rpow_le_rpow hN0.le (by linarith) (by linarith)
  calc _ ≤ ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ + ‖(N : ℂ) * (N : ℂ) ^ s‖ :=
        norm_sub_le _ _
    _ ≤ _ := by rw [h1]; linarith
/-- **Step E**, pointwise: the difference integrand is `≤ K (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`. -/
theorem norm_diff_F_le (hRH : RiemannHypothesis) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) - (N : ℂ) * F N ((σ₀ : ℂ) + t * I)‖
        ≤ K * ((N : ℝ) + 1) ^ (σ₀ + θ) * (1 + |t|) ^ (ε - θ - 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH hε (δ := σ₀ - 1 / 2) (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  refine ⟨2 * C * 2 * 2 * (2 / m), by positivity, fun N hN t => ?_⟩
  set s : ℂ := (σ₀ : ℂ) + t * I with hsdef
  have hsre : s.re = σ₀ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hre0 : 0 < s.re := by linarith
  set u := 1 + |t| with hu
  have hu0 : 0 < u := by positivity
  set P : ℝ := (N : ℝ) + 1 with hP
  have hP0 : 0 < P := by positivity
  have ha : m * u / 2 ≤ ‖s‖ := by
    have := norm_ge_of_re_pos hre0
    rw [hsre, hsim] at this
    exact this
  have hb : u / 2 ≤ ‖s + 1‖ := by
    have := norm_add_one_ge hre0.le
    rwa [hsim] at this
  have ha0 : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < ‖s + 1‖ := lt_of_lt_of_le (by positivity) hb
  -- the algebraic form of the difference
  set d : ℂ := ((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s with hd
  have hD : ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) s - (N : ℂ) * F N s = invZ s * d / (s * (s + 1)) := by
    simp only [F, hd]
    push_cast
    ring
  rw [hD, norm_div, norm_mul, norm_mul]
  -- bounds on the pieces
  have hinv : ‖invZ s‖ ≤ 2 * C * u ^ ε := by
    have := hC s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rw [hsim] at this
    refine this.trans ?_
    have : (|t| + 2) ^ ε ≤ 2 * u ^ ε := by
      calc (|t| + 2) ^ ε ≤ (2 * u) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hε.le
        _ = 2 ^ ε * u ^ ε := Real.mul_rpow (by norm_num) hu0.le
        _ ≤ 2 * u ^ ε := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) hε1
    nlinarith
  have hdX := norm_diff_le_triv hre0.le N
  have hdY := norm_diff_le_mvt hre0.le N hN
  rw [hsre] at hdX hdY
  have hdI := le_rpow_mul_rpow (by positivity) (by positivity) hdX hdY hθ0 hθ1
  have hPexp : P ^ ((σ₀ + 1) * θ) * P ^ (σ₀ * (1 - θ)) = P ^ (σ₀ + θ) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hθ1
  have hdI' : ‖d‖ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
    calc ‖d‖ ≤ (2 * P ^ (σ₀ + 1)) ^ θ * (‖s + 1‖ * P ^ σ₀) ^ (1 - θ) := hdI
      _ = 2 ^ θ * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← hPexp]
        ring
      _ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by gcongr
  have hbθ : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ ≤ 2 * u ^ (-θ) := by
    have e1 : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ = (‖s + 1‖ ^ θ)⁻¹ := by
      rw [Real.rpow_sub hb0, Real.rpow_one]
      have : 0 < ‖s + 1‖ ^ θ := Real.rpow_pos_of_pos hb0 θ
      field_simp
    have e2 : ((u / 2) ^ θ)⁻¹ = 2 ^ θ * u ^ (-θ) := by
      rw [Real.div_rpow hu0.le (by norm_num), Real.rpow_neg hu0.le]
      have : 0 < u ^ θ := Real.rpow_pos_of_pos hu0 θ
      have : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
      field_simp
    rw [e1]
    calc (‖s + 1‖ ^ θ)⁻¹ ≤ ((u / 2) ^ θ)⁻¹ := by
          apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) θ)
          exact Real.rpow_le_rpow (by positivity) hb hθ0
      _ = 2 ^ θ * u ^ (-θ) := e2
      _ ≤ 2 * u ^ (-θ) := by gcongr
  have ha' : 1 / ‖s‖ ≤ 2 / m * u ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    calc 1 / ‖s‖ ≤ 1 / (m * u / 2) := one_div_le_one_div_of_le (by positivity) ha
      _ = 2 / m * u⁻¹ := by field_simp
  have hinv0 : 0 ≤ 2 * C * u ^ ε := by positivity
  calc ‖invZ s‖ * ‖d‖ / (‖s‖ * ‖s + 1‖)
      = ‖invZ s‖ * ‖d‖ * (1 / ‖s‖) * (1 / ‖s + 1‖) := by field_simp
    _ ≤ (2 * C * u ^ ε) * (2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ))) * (1 / ‖s‖) *
          (1 / ‖s + 1‖) := by gcongr
    _ = (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (1 / ‖s‖) *
          (‖s + 1‖ ^ (1 - θ) / ‖s + 1‖) := by ring
    _ ≤ (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (2 / m * u ^ (-1 : ℝ)) *
          (2 * u ^ (-θ)) := by gcongr
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * (u ^ ε * u ^ (-1 : ℝ) * u ^ (-θ)) := by ring
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * u ^ (ε - θ - 1) := by
        rw [show ε - θ - 1 = ε + (-1) + (-θ) by ring, Real.rpow_add hu0, Real.rpow_add hu0]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Main.lean

/-!
# Step F: assembly of Littlewood's theorem `RH ⇒ M(x) = O(x^{1/2+ε})`
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
/-- Under RH, for `0 < ε ≤ 1/4`: `|M(N)| ≤ K (N+1)^{1/2+3ε}` for all `N ≥ 1`. -/
theorem abs_mertens_nat_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      |(mertens N : ℝ)| ≤ K * ((N : ℝ) + 1) ^ (1 / 2 + 3 * ε) := by
  set σ₀ : ℝ := 1 / 2 + ε with hσ₀
  have h1 : 1 / 2 < σ₀ := by linarith
  have h2 : σ₀ < 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := norm_diff_F_le hRH hε (by linarith) (θ := 2 * ε) (by linarith)
    (by linarith) h1 h2
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + ε)) with hJ
  have hint : Integrable fun t : ℝ => (1 + |t|) ^ (-(1 + ε)) := by
    simpa using Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow
      (show (1 : ℝ) < 1 + ε by linarith) 0
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * K * J + 1, by positivity, fun N hN => ?_⟩
  have hpos : ∀ M : ℕ, 1 ≤ M → (0 : ℝ) < M := fun M hM => by exact_mod_cast hM
  have e := mertens_nat_eq N
  have hi1 : Integrable fun t : ℝ =>
      ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ (by omega)) h1 h2 le_rfl h2.le).const_mul _
  have hi2 : Integrable fun t : ℝ => (N : ℂ) * F N ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ hN) h1 h2 le_rfl h2.le).const_mul _
  rw [cesA_eq hRH h1 h2 (N + 1) (by omega), cesA_eq hRH h1 h2 N hN, ← mul_sub,
    ← integral_sub hi1 hi2] at e
  have hnorm : |(mertens N : ℝ)| = ‖((mertens N : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
  set β : ℝ := 1 / 2 + 3 * ε
  have hβ : σ₀ + 2 * ε = β := by rw [hσ₀]; ring
  have hexp : ε - 2 * ε - 1 = -(1 + ε) := by ring
  have hbound : ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
      (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖ ≤ K * ((N : ℝ) + 1) ^ β * J := by
    rw [hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun t => ?_)
    have := hK N hN t
    rwa [hβ, hexp] at this
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, e, norm_mul, hpi]
  have hP : 0 ≤ ((N : ℝ) + 1) ^ β := by positivity
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
        (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖
      ≤ 1 / (2 * Real.pi) * (K * ((N : ℝ) + 1) ^ β * J) := by gcongr
    _ = (1 / (2 * Real.pi) * K * J) * ((N : ℝ) + 1) ^ β := by ring
    _ ≤ (1 / (2 * Real.pi) * K * J + 1) * ((N : ℝ) + 1) ^ β := by nlinarith
/-- **Littlewood (1912)**: under RH, `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
theorem mertens_of_RH (hRH : RiemannHypothesis) : MertensBound := by
  intro ε' hε'
  set ε := min (ε' / 3) (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε3 : 3 * ε ≤ ε' := by have := min_le_left (ε' / 3) (1 / 4); linarith
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K, hK0, hK⟩ := abs_mertens_nat_le hRH hε0 hε4
  refine IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm : mertens x = mertens (N : ℝ) := by
    rw [mertens, mertens, Nat.floor_natCast]
  set β : ℝ := 1 / 2 + 3 * ε with hβdef
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _), hm]
  have h1 := hK N hN
  have h2 : ((N : ℝ) + 1) ^ β ≤ (2 * x) ^ β :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h3 : (2 * x) ^ β = 2 ^ β * x ^ β := Real.mul_rpow (by norm_num) hx0.le
  have h4 : (2 : ℝ) ^ β ≤ 4 := by
    calc (2 : ℝ) ^ β ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hβdef]; linarith)
      _ = 4 := by norm_num
  have h5 : x ^ β ≤ x ^ (1 / 2 + ε') := Real.rpow_le_rpow_of_exponent_le hx (by rw [hβdef]; linarith)
  have hxβ : 0 ≤ x ^ β := by positivity
  calc |(mertens (N : ℝ) : ℝ)| ≤ K * ((N : ℝ) + 1) ^ β := h1
    _ ≤ K * (2 ^ β * x ^ β) := by rw [← h3]; gcongr
    _ ≤ K * (4 * x ^ (1 / 2 + ε')) := by gcongr
    _ = 4 * K * x ^ (1 / 2 + ε') := by ring
end Mertens

/-! ## mo-386777, first conjunct: RH iff the square-root weighted Möbius sums are `O(x^ε)`.

(⇒) Littlewood's bound `M(N) = O(N^{1/2+ε})` under RH (copied above) and Abel summation.
(⇐) The bound makes `∑ μ(n) n^{-1/2} n^{-w}` converge locally uniformly on `Re w > 0` (Abel
summation + Weierstrass M-test), so `1/ζ(w + 1/2)` continues holomorphically to `Re w > 0`;
the identity theorem for `ζ₁(w+1/2) F(w) - (w - 1/2)` then rules out zeros with `Re > 1/2`. -/

namespace OMA.MO386777

open Finset Filter Topology Complex

/-- The square-root weighted Möbius sum (same as `weightedSum` of the statement). -/
noncomputable def S (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / Real.sqrt (n : ℝ)

/-- Mertens function at naturals. -/
noncomputable def M (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)

lemma M_eq_mertens (n : ℕ) : M n = ((Mertens.mertens (n : ℝ) : ℤ) : ℝ) := by
  simp [M, Mertens.mertens, Nat.floor_natCast]

lemma S_nat (N : ℕ) :
    S N = ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / Real.sqrt n := by
  simp [S, Nat.floor_natCast]

lemma S_zero : S 0 = 0 := by simp [S]

/-- Abel summation for the square-root weights. -/
lemma abel (N : ℕ) (hN : 1 ≤ N) :
    S N = M N / Real.sqrt N +
      ∑ n ∈ Finset.Ico 1 N, M n * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => rw [S_nat]; simp [M]
  | succ N hN ih =>
    rw [S_nat] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hN]
    have hM : M (N + 1) = M N + (ArithmeticFunction.moebius (N + 1) : ℝ) := by
      simp only [M]
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hM]
    push_cast
    ring

lemma diff_bound (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ 1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) ∧
    1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) * Real.sqrt n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a := Real.sqrt (n : ℝ) with ha_def
  set b := Real.sqrt ((n : ℝ) + 1) with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr hn0
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = n := Real.sq_sqrt hn0.le
  have hb2 : b ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have key : (b - a) * (a + b) = 1 := by nlinarith [ha2, hb2]
  constructor
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  · rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← ha2]
    have h2 : a * (b - a) ≤ (a + b) * (b - a) := by nlinarith
    have h3 : a * (b - a) ≤ 1 := by nlinarith
    have h4 : a * (a * (a * (b - a))) ≤ a * (a * 1) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      exact mul_le_mul_of_nonneg_left h3 ha.le
    nlinarith

lemma sum_inv_le (N : ℕ) : ∑ n ∈ Finset.Ico 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
  have h1 : ∑ n ∈ Finset.Ico 1 N, (n : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
    · intro i _ _; positivity
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have h3 := harmonic_le_one_add_log N
  linarith

/-- (⇒): RH gives `|S x| ≤ C x^ε`. -/
theorem forward (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      -(C * x ^ ε) ≤ S x ∧ S x ≤ C * x ^ ε := by
  intro ε hε
  set δ : ℝ := min (ε / 6) (1 / 6) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4' : δ ≤ 1 / 6 := min_le_right _ _
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hδ6 : δ ≤ ε / 6 := min_le_left _ _
  obtain ⟨K, hK0, hK⟩ := Mertens.abs_mertens_nat_le hRH hδ0 hδ4
  set β : ℝ := 1 / 2 + 3 * δ with hβ
  set η : ℝ := ε / 2 with hη
  have hη0 : 0 < η := by linarith
  set C : ℝ := 4 * K + 2 * K / η with hC
  have hC0 : 0 < C := by positivity
  -- bound for |M n|
  have hMb : ∀ n : ℕ, 1 ≤ n → |M n| ≤ 2 * K * (n : ℝ) ^ β := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [M_eq_mertens]
    have h1 := hK n hn
    have h2 : ((n : ℝ) + 1) ^ β ≤ (2 * n) ^ β :=
      Real.rpow_le_rpow (by positivity) (by have h1n : (1 : ℝ) ≤ n := (by exact_mod_cast hn); linarith)
        (by positivity)
    have h3 : (2 * (n : ℝ)) ^ β = 2 ^ β * (n : ℝ) ^ β := Real.mul_rpow (by norm_num) hn0.le
    have h4 : (2 : ℝ) ^ β ≤ 2 := by
      calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hβ]; linarith)
        _ = 2 := by norm_num
    have h5 : 0 ≤ (n : ℝ) ^ β := by positivity
    calc |((Mertens.mertens (n : ℝ) : ℤ) : ℝ)| ≤ K * ((n : ℝ) + 1) ^ β := h1
      _ ≤ K * (2 ^ β * (n : ℝ) ^ β) := by rw [← h3]; gcongr
      _ ≤ K * (2 * (n : ℝ) ^ β) := by gcongr
      _ = 2 * K * (n : ℝ) ^ β := by ring
  -- n^β / √n = n^(3δ)
  have hpow : ∀ y : ℝ, 0 < y → y ^ β / Real.sqrt y = y ^ (3 * δ) := by
    intro y hy
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hy, hβ]
    ring_nf
  have hNbound : ∀ N : ℕ, 1 ≤ N → |S N| ≤ C * (N : ℝ) ^ ε := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [abel N hN]
    have hP : ∀ γ : ℝ, 0 ≤ γ → γ ≤ ε → (N : ℝ) ^ γ ≤ (N : ℝ) ^ ε := fun γ _ hγ =>
      Real.rpow_le_rpow_of_exponent_le hN1 hγ
    -- first term
    have hT1 : |M N / Real.sqrt N| ≤ 2 * K * (N : ℝ) ^ (3 * δ) := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hN0)]
      calc |M N| / Real.sqrt N ≤ 2 * K * (N : ℝ) ^ β / Real.sqrt N := by
            gcongr; exact hMb N hN
        _ = 2 * K * ((N : ℝ) ^ β / Real.sqrt N) := by ring
        _ = 2 * K * (N : ℝ) ^ (3 * δ) := by rw [hpow _ hN0]
    -- each summand
    have hterm : ∀ n ∈ Finset.Ico 1 N,
        |M n * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))| ≤
          2 * K * (N : ℝ) ^ (3 * δ) * (n : ℝ)⁻¹ := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Ico.mp hn).2.le
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      obtain ⟨hd0, hd1⟩ := diff_bound n hn1
      rw [abs_mul, abs_of_nonneg hd0]
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
      calc |M n| * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))
          ≤ 2 * K * (n : ℝ) ^ β * (1 / ((n : ℝ) * Real.sqrt n)) := by
            gcongr
            exact hMb n hn1
        _ = 2 * K * ((n : ℝ) ^ β / Real.sqrt n) * (n : ℝ)⁻¹ := by
            field_simp
        _ = 2 * K * (n : ℝ) ^ (3 * δ) * (n : ℝ)⁻¹ := by rw [hpow _ hn0]
        _ ≤ 2 * K * (N : ℝ) ^ (3 * δ) * (n : ℝ)⁻¹ := by
            gcongr
    have hT2 : |∑ n ∈ Finset.Ico 1 N, M n * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))| ≤
        2 * K * (N : ℝ) ^ (3 * δ) * (1 + (N : ℝ) ^ η / η) := by
      calc _ ≤ ∑ n ∈ Finset.Ico 1 N,
              |M n * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico 1 N, 2 * K * (N : ℝ) ^ (3 * δ) * (n : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm
        _ = 2 * K * (N : ℝ) ^ (3 * δ) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ 2 * K * (N : ℝ) ^ (3 * δ) * (1 + Real.log N) := by
            gcongr; exact sum_inv_le N
        _ ≤ 2 * K * (N : ℝ) ^ (3 * δ) * (1 + (N : ℝ) ^ η / η) := by
            gcongr; exact Real.log_le_rpow_div hN0.le hη0
    have hA : (N : ℝ) ^ (3 * δ) ≤ (N : ℝ) ^ ε := hP _ (by positivity) (by linarith)
    have hB : (N : ℝ) ^ (3 * δ) * (N : ℝ) ^ η ≤ (N : ℝ) ^ ε := by
      rw [← Real.rpow_add hN0]; exact hP _ (by positivity) (by linarith)
    have hNe : 0 ≤ (N : ℝ) ^ (3 * δ) := by positivity
    have hNη : 0 ≤ (N : ℝ) ^ η := by positivity
    calc |M N / Real.sqrt N + ∑ n ∈ Finset.Ico 1 N,
            M n * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))|
        ≤ |M N / Real.sqrt N| + |∑ n ∈ Finset.Ico 1 N,
            M n * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))| := abs_add_le _ _
      _ ≤ 2 * K * (N : ℝ) ^ (3 * δ) + 2 * K * (N : ℝ) ^ (3 * δ) * (1 + (N : ℝ) ^ η / η) :=
          add_le_add hT1 hT2
      _ = 4 * K * (N : ℝ) ^ (3 * δ) + 2 * K / η * ((N : ℝ) ^ (3 * δ) * (N : ℝ) ^ η) := by
          field_simp; ring
      _ ≤ 4 * K * (N : ℝ) ^ ε + 2 * K / η * (N : ℝ) ^ ε := by gcongr
      _ = C * (N : ℝ) ^ ε := by rw [hC]; ring
  refine ⟨C, hC0, fun x hx => ?_⟩
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hSx : S x = S N := by simp [S, hNdef, Nat.floor_natCast]
  have hb := hNbound N hN
  have hmono : C * (N : ℝ) ^ ε ≤ C * x ^ ε := by
    gcongr
  rw [hSx]
  constructor <;> [linarith [neg_abs_le (S N)]; linarith [le_abs_self (S N)]]

end OMA.MO386777

namespace OMA.MO386777

open Finset Filter Topology Complex

/-! ### Reflection: failure of RH gives a zero with `1/2 < Re ρ < 1`.
Copied (LTS wiki 779100) from
reductions/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean
(portions adapted there from Jonas Whidden, Robin1984, Apache-2.0). -/

theorem riemannZeta_one_sub_eq_zero_of_nontrivial_zero
    {s : Complex} (hz : riemannZeta s = 0)
    (hNontrivial : Not (Exists fun n : Nat => s = -2 * (n + 1)))
    (hOne : Not (s = 1)) :
    riemannZeta (1 - s) = 0 := by
  have hsZero : Not (s = 0) := by
    intro hs
    subst s
    norm_num [riemannZeta_zero] at hz
  have hCompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hsZero] at hz
    rcases div_eq_zero_iff.mp hz with hCompleted | hGammaFactor
    . exact hCompleted
    . change
        (Real.pi : Complex) ^ (-s / 2) * Complex.Gamma (s / 2) = 0 at hGammaFactor
      rcases mul_eq_zero.mp hGammaFactor with hPiPower | hGamma
      . have hPi : Not ((Real.pi : Complex) = 0) :=
          Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hPi) hPiPower).elim
      . choose m hm using (Complex.Gamma_eq_zero_iff (s / 2)).mp hGamma
        have hsEq : s = -2 * (m : Complex) := by
          calc
            s = 2 * (s / 2) := by ring
            _ = 2 * (-(m : Complex)) := by rw [hm]
            _ = -2 * (m : Complex) := by ring
        cases m with
        | zero => exact (hsZero (by simpa using hsEq)).elim
        | succ n =>
            exact (hNontrivial (Exists.intro n (by
              simpa [Nat.cast_add, Nat.cast_one] using hsEq))).elim
  have hMirrorCompleted : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact hCompleted
  have hMirrorNeZero : Not (1 - s = 0) :=
    sub_ne_zero.mpr (Ne.symm hOne)
  rw [riemannZeta_def_of_ne_zero hMirrorNeZero, hMirrorCompleted, zero_div]

theorem exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis
    (hNotRH : Not RiemannHypothesis) :
    Exists fun rho : Complex =>
      And (riemannZeta rho = 0)
        (And ((1 / 2 : Real) < rho.re) (rho.re < 1)) := by
  unfold RiemannHypothesis at hNotRH
  push Not at hNotRH
  choose z hz hNontrivial hzOne hzOff using hNotRH
  have hNontrivialExists :
      Not (Exists fun n : Nat => z = -2 * (n + 1)) := by
    intro hExists
    choose n hn using hExists
    exact hNontrivial n hn
  have hzLt : z.re < 1 := by
    by_contra hNotLt
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hNotLt) hz
  have hMirrorZero : riemannZeta (1 - z) = 0 :=
    riemannZeta_one_sub_eq_zero_of_nontrivial_zero hz hNontrivialExists hzOne
  have hzPos : 0 < z.re := by
    by_contra hNotPos
    have hMirrorRe : 1 <= (1 - z).re := by
      change 1 <= 1 - z.re
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hMirrorRe hMirrorZero
  by_cases hRight : (1 / 2 : Real) < z.re
  . exact Exists.intro z (And.intro hz (And.intro hRight hzLt))
  . have hzLeft : z.re < (1 / 2 : Real) :=
      lt_of_le_of_ne (le_of_not_gt hRight) hzOff
    refine Exists.intro (1 - z) (And.intro hMirrorZero (And.intro ?_ ?_))
    . change (1 / 2 : Real) < 1 - z.re
      linarith
    . change 1 - z.re < (1 : Real)
      linarith

/-! ### (⇐): the bound continues `1/ζ(w + 1/2)` to `Re w > 0`. -/

/-- The weights `μ(n) n^{-1/2}` as complex numbers. -/
noncomputable def c (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ))

lemma c_zero : c 0 = 0 := by simp [c]

lemma c_eq (n : ℕ) : c n = (((ArithmeticFunction.moebius n : ℝ) / Real.sqrt n : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [c]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n : ℂ) ^ (-(1 / 2 : ℂ))) = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, Complex.ofReal_cpow hn0.le]
    push_cast
    ring_nf
  rw [c, h1]
  push_cast
  ring

lemma S_eq_sum_c (n : ℕ) : ((S n : ℝ) : ℂ) = ∑ k ∈ Finset.range (n + 1), c k := by
  induction n with
  | zero => simp [S_zero, c_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, S_nat, S_nat, Finset.sum_Icc_succ_top (by omega), c_eq]
    push_cast
    ring

/-- Abel summation with partial sums `A n = ∑_{k ≤ n} c k`. -/
lemma abel_c (b : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), c n * b n =
      ((S N : ℝ) : ℂ) * b N + ∑ n ∈ Finset.range N, ((S n : ℝ) : ℂ) * (b n - b (n + 1)) := by
  induction N with
  | zero => simp [S_zero, c_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => ((S n : ℝ) : ℂ) * (b n - b (n + 1))),
      S_eq_sum_c (N + 1), S_eq_sum_c N, Finset.sum_range_succ (fun k => c k) (N + 1)]
    ring

/-- Mean-value bound `‖n^{-w} - (n+1)^{-w}‖ ≤ ‖w‖ n^{-Re w - 1}`. -/
lemma norm_cpow_sub_le (w : ℂ) (hw : 0 < w.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
  have hw0 : -w ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (-w)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt f ((-w) * (u : ℂ) ^ (-w - 1)) (Set.Icc (n : ℝ) (n + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact (hasDerivAt_ofReal_cpow_const hu0 hw0).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (n : ℝ) (n + 1),
      ‖(-w) * (u : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0]
    have hre : (-w - 1).re = -w.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn0 hu.1 (by linarith)) (norm_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf hb ((n : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have e1 : f ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℂ) ^ (-w) := by simp [f]
  have e2 : f (n : ℝ) = (n : ℂ) ^ (-w) := by simp [f]
  rw [e1, e2, show (n : ℝ) + 1 - n = 1 by ring, mul_one] at this
  rw [norm_sub_rev]
  exact this

/-- The terms of the Abel-summed series. -/
noncomputable def g (n : ℕ) (w : ℂ) : ℂ :=
  ((S n : ℝ) : ℂ) * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))

section Backward

variable (hS : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      -(C * x ^ ε) ≤ S x ∧ S x ≤ C * x ^ ε)
include hS

lemma S_abs_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |S n| ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := hS ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h n (by exact_mod_cast hn)
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- Uniform majorant of `g n` on `σ₀ < Re w`, `‖w‖ < R`. -/
lemma g_bound {σ₀ R : ℝ} (hσ : 0 < σ₀) (hR : 0 < R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ w : ℂ, σ₀ < w.re → ‖w‖ < R → ‖g n w‖ ≤ u n := by
  obtain ⟨C, hC, hSb⟩ := S_abs_le hS (half_pos hσ)
  refine ⟨fun n => C * R * (n : ℝ) ^ (-(σ₀ / 2) - 1), ?_, fun n w hw hwR => ?_⟩
  · apply Summable.mul_left
    exact Real.summable_nat_rpow.mpr (by linarith)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g, S_zero]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 < w.re := by linarith
  rw [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hSb n hn
  have h2 := norm_cpow_sub_le w hw0 n hn
  have h3 : (n : ℝ) ^ (-w.re - 1) ≤ (n : ℝ) ^ (-σ₀ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc |S n| * ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖
      ≤ (C * (n : ℝ) ^ (σ₀ / 2)) * (R * (n : ℝ) ^ (-σ₀ - 1)) := by
        apply mul_le_mul h1 _ (norm_nonneg _) (by positivity)
        calc _ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := h2
          _ ≤ R * (n : ℝ) ^ (-σ₀ - 1) := by gcongr
    _ = C * R * ((n : ℝ) ^ (σ₀ / 2) * (n : ℝ) ^ (-σ₀ - 1)) := by ring
    _ = C * R * (n : ℝ) ^ (-(σ₀ / 2) - 1) := by
        rw [← Real.rpow_add hn0]; ring_nf

/-- The continuation `F w = ∑' g n w`. -/
noncomputable def F (w : ℂ) : ℂ := ∑' n, g n w

lemma g_summable (w : ℂ) (hw : 0 < w.re) : Summable (fun n => g n w) := by
  obtain ⟨u, hu, hb⟩ := g_bound hS (half_pos hw) (show (0 : ℝ) < ‖w‖ + 1 by positivity)
  exact Summable.of_norm_bounded hu (fun n => hb n w (by linarith) (by linarith))

lemma F_differentiableOn : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
  intro w0 hw0
  have hw0' : 0 < w0.re := hw0
  set σ₀ := w0.re / 2 with hσdef
  set R := ‖w0‖ + 1
  have hσ : 0 < σ₀ := half_pos hw0'
  obtain ⟨u, hu, hb⟩ := g_bound hS hσ (show (0 : ℝ) < R by positivity)
  set V : Set ℂ := {w | σ₀ < w.re} ∩ Metric.ball 0 R
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hw0V : w0 ∈ V := by
    refine ⟨?_, ?_⟩
    · show σ₀ < w0.re; rw [hσdef]; linarith
    · rw [Metric.mem_ball, dist_zero_right]; linarith
  have hd : DifferentiableOn ℂ (fun w => ∑' n, g n w) V := by
    apply differentiableOn_tsum_of_summable_norm hu _ hVo
    · intro n w hw
      exact hb n w hw.1 (by simpa [Metric.mem_ball, dist_zero_right] using hw.2)
    · intro n w hw
      have hwre : 0 < w.re := by have := hw.1; simp only [Set.mem_setOf_eq] at this; linarith
      have hne : -w ≠ 0 := by intro h; have := congrArg re h; simp at this; linarith
      apply DifferentiableAt.differentiableWithinAt
      unfold g
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inr hne)
      · exact (differentiableAt_id.neg).const_cpow (Or.inr hne)
  exact ((hd w0 hw0V).differentiableAt (hVo.mem_nhds hw0V)).differentiableWithinAt

/-- Partial sums of the Dirichlet series of `μ` at `w + 1/2` converge to `F w` for `Re w > 0`. -/
lemma partial_tendsto_F (w : ℂ) (hw : 0 < w.re) :
    Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), c n * (n : ℂ) ^ (-w)) atTop (𝓝 (F w)) := by
  have heq : ∀ N, ∑ n ∈ Finset.range (N + 1), c n * (n : ℂ) ^ (-w) =
      ((S N : ℝ) : ℂ) * (N : ℂ) ^ (-w) + ∑ n ∈ Finset.range N, g n w := by
    intro N
    rw [abel_c]
    rfl
  simp_rw [heq]
  rw [show F w = 0 + F w by ring]
  apply Tendsto.add
  · -- tail: |S N| N^{-Re w} ≤ C N^{-Re w / 2}
    obtain ⟨C, hC, hSb⟩ := S_abs_le hS (half_pos hw)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(w.re / 2))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (half_pos hw)).comp tendsto_natCast_atTop_atTop
      simpa using this.const_mul C
    apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) _ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hN0]
    calc |S N| * (N : ℝ) ^ (-w).re ≤ C * (N : ℝ) ^ (w.re / 2) * (N : ℝ) ^ (-w).re := by
          gcongr; exact hSb N hN
      _ = C * ((N : ℝ) ^ (w.re / 2) * (N : ℝ) ^ (-w.re)) := by simp; ring
      _ = C * (N : ℝ) ^ (-(w.re / 2)) := by rw [← Real.rpow_add hN0]; ring_nf
  · exact (g_summable hS w hw).hasSum.tendsto_sum_nat

lemma F_eq_inv_zeta (w : ℂ) (hw : 1 / 2 < w.re) : F w = (riemannZeta (w + 1 / 2))⁻¹ := by
  have hs : 1 < (w + 1 / 2).re := by simp; linarith
  have hsum := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1),
      LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (w + 1 / 2) n) atTop
      (𝓝 (LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (w + 1 / 2))) :=
    (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hterm : ∀ n, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (w + 1 / 2) n =
      c n * (n : ℂ) ^ (-w) := by
    intro n
    rw [LSeries.term_def₀ (by simp)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [c, show -(w + 1 / 2) = -w + -(1 / 2 : ℂ) by ring, Complex.cpow_add _ _ hn0]
    ring
  simp_rw [hterm] at h1
  have h2 := tendsto_nhds_unique (partial_tendsto_F hS w (by linarith)) h1
  rw [h2, Mertens.LSeries_moebius_eq_invZ hs, Mertens.invZ_eq]
  intro h; have := congrArg re h; simp at this; linarith

theorem zeta_ne_zero_of_bound (ρ : ℂ) (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) : riemannZeta ρ ≠ 0 := by
  intro hρ
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  set h : ℂ → ℂ := fun w => riemannZeta₁ (w + 1 / 2) * F w - (w - 1 / 2)
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ h U := by
    apply DifferentiableOn.sub
    · apply DifferentiableOn.mul
      · exact (differentiable_riemannZeta₁.comp (differentiable_id.add_const _)).differentiableOn
      · exact F_differentiableOn hS
    · exact (differentiable_id.sub_const _).differentiableOn
  have han : AnalyticOnNhd ℂ h U := hd.analyticOnNhd hUo
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hev : h =ᶠ[𝓝 (1 : ℂ)] 0 := by
    have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} by norm_num)] with w hw
    have hs1 : w + 1 / 2 ≠ 1 := by
      intro e; have := congrArg re e; simp at this; linarith
    have hz : riemannZeta (w + 1 / 2) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have hz1 : riemannZeta₁ (w + 1 / 2) = (w + 1 / 2 - 1) * riemannZeta (w + 1 / 2) := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
    simp only [h, Pi.zero_apply]
    rw [F_eq_inv_zeta hS w hw, hz1, mul_assoc, mul_inv_cancel₀ hz]
    ring
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre h1U hev
  have hw0 : ρ - 1 / 2 ∈ U := by simp [U]; linarith
  have := hall hw0
  have hρ1 : ρ ≠ 1 := by intro e; rw [e] at h2; simp at h2
  have hz1 : riemannZeta₁ ρ = (ρ - 1) * riemannZeta ρ := by
    rw [riemannZeta_eq_inv_sub_mul hρ1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hρ1), one_mul]
  simp only [h, Pi.zero_apply, sub_add_cancel, hz1, hρ, mul_zero, zero_mul, zero_sub, neg_eq_zero] at this
  have := congrArg re this
  simp at this
  linarith

end Backward

theorem backward (hS : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      -(C * x ^ ε) ≤ S x ∧ S x ≤ C * x ^ ε) : RiemannHypothesis := by
  by_contra hRH
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis hRH
  exact zeta_ne_zero_of_bound hS ρ h1 h2 hρ

theorem conj1 : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      -(C * x ^ ε) ≤ S x ∧ S x ≤ C * x ^ ε :=
  ⟨forward, backward⟩

end OMA.MO386777

-- Rectangle machinery copied from proofs/mo-357739.lean (ours, wBU), which credits the LTS Wiki

namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/arxiv-2509.07792.R1.H2.R1.H1.lean#L8-L389 (via LTS Wiki)
noncomputable def bdry (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

def bset (a b c d : ℝ) : Set ℂ :=
  {s | s.re ∈ Icc a b ∧ (s.im = c ∨ s.im = d)} ∪ {s | s.im ∈ Icc c d ∧ (s.re = a ∨ s.re = b)}

def rect (a b c d : ℝ) : Set ℂ := {s | s.re ∈ Icc a b ∧ s.im ∈ Icc c d}

structure BI (F : ℂ → ℂ) (a b c d : ℝ) : Prop where
  h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b
  h2 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b
  h3 : IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d
  h4 : IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d

theorem ii_hor {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {a b c : ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ Icc a b, ((x : ℂ) + c * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.comp (by fun_prop : Continuous fun x : ℝ => ((x : ℂ) + c * I)).continuousOn
    (fun x hx => hS x hx)

theorem ii_ver {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c d e : ℝ} (hcd : c ≤ d)
    (hS : ∀ y ∈ Icc c d, ((e : ℂ) + y * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (e + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hF.comp (by fun_prop : Continuous fun y : ℝ => ((e : ℂ) + y * I)).continuousOn
    (fun y hy => hS y hy)

theorem BI_of_continuousOn {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (bset a b c d)) : BI F a b c d := by
  refine ⟨ii_hor hF hab ?_, ii_hor hF hab ?_, ii_ver hF hcd ?_, ii_ver hF hcd ?_⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inl (by simp)⟩

theorem bdry_add {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s + G s) a b c d = bdry F a b c d + bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_add hF.h1 hG.h1, intervalIntegral.integral_add hF.h2 hG.h2,
    intervalIntegral.integral_add hF.h3 hG.h3, intervalIntegral.integral_add hF.h4 hG.h4]
  ring

theorem bdry_const_mul (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    bdry (fun s => r * F s) a b c d = r * bdry F a b c d := by
  unfold bdry
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem bdry_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {a b c d : ℝ}
    (hF : ∀ i ∈ s, BI (F i) a b c d) :
    bdry (fun z => ∑ i ∈ s, F i z) a b c d = ∑ i ∈ s, bdry (F i) a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h1),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h2),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h3),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h4)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem bdry_congr {F G : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s ∈ bset a b c d, F s = G s) : bdry F a b c d = bdry G a b c d := by
  unfold bdry
  have e1 : ∫ x : ℝ in a..b, F (x + c * I) = ∫ x : ℝ in a..b, G (x + c * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  have e2 : ∫ x : ℝ in a..b, F (x + d * I) = ∫ x : ℝ in a..b, G (x + d * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have e3 : ∫ y : ℝ in c..d, F (b + y * I) = ∫ y : ℝ in c..d, G (b + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  have e4 : ∫ y : ℝ in c..d, F (a + y * I) = ∫ y : ℝ in c..d, G (a + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inl (by simp)⟩
  rw [e1, e2, e3, e4]

theorem bdry_cauchy {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (rect a b c d)) : bdry F a b c d = 0 := by
  have hsub : (uIcc ((a : ℂ) + c * I).re ((b : ℂ) + d * I).re ×ℂ
      uIcc ((a : ℂ) + c * I).im ((b : ℂ) + d * I).im) ⊆ rect a b c d := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hz.1
      simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      rwa [uIcc_of_le hab] at this
    · have := hz.2
      simp only [mem_preimage, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, zero_add, add_zero] at this
      rwa [uIcc_of_le hcd] at this
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
    (hF.mono hsub)
  simpa [bdry] using h

theorem log_sub_log_neg_of_im_pos {q : ℂ} (h : 0 < q.im) : log q - log (-q) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_sub_log_neg_of_im_neg {q : ℂ} (h : q.im < 0) : log q - log (-q) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem hor_int {ρ : ℂ} {e : ℝ} (he : e ≠ ρ.im) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I - ρ)⁻¹ = log (b + e * I - ρ) - log (a + e * I - ρ) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I - ρ) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, ne_eq]
    intro h
    exact he (by linarith)
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I - ρ))
      (((x : ℂ) + e * I - ρ)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I - ρ) 1 x := by
      have := (((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne x)
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))

theorem ver_int_pos {ρ : ℂ} {e : ℝ} (he : ρ.re < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (e + d * I - ρ) - log (e + c * I - ρ) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I - ρ) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I - ρ))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I - ρ) I y := by
      have := ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne y)
    simpa [div_eq_mul_inv] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))

theorem ver_int_neg {ρ : ℂ} {e : ℝ} (he : e < ρ.re) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (ρ - e - d * I) - log (ρ - e - c * I) := by
  have hne : ∀ y : ℝ, (ρ - e - y * I) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, sub_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (ρ - e - t * I))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => ρ - e - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (ρ - e)
      simpa using this
    have := h1.clog_real (hne y)
    have hz : ((e : ℂ) + y * I - ρ) ≠ 0 := by
      intro h0
      apply slitPlane_ne_zero (hne y)
      linear_combination -h0
    convert this using 1
    rw [show ρ - (e : ℂ) - y * I = -((e : ℂ) + y * I - ρ) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h0 => ?_))
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

theorem bdry_inv {ρ : ℂ} {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : bdry (fun s => (s - ρ)⁻¹) a b c d = 2 * π * I := by
  unfold bdry
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hor_int (ne_of_lt hc) a b, hor_int (ne_of_gt hd) a b, ver_int_pos hb c d, ver_int_neg ha c d]
  have h1 := log_sub_log_neg_of_im_pos (q := a + d * I - ρ) (by simp; linarith)
  have h0 := log_sub_log_neg_of_im_neg (q := a + c * I - ρ) (by simp; linarith)
  rw [show -((a : ℂ) + d * I - ρ) = ρ - a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I - ρ) = ρ - a - c * I by ring] at h0
  linear_combination h1 - h0


theorem bset_subset_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    bset a b c d ⊆ rect a b c d := by
  rintro s (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact ⟨h1, by rw [h2]; exact ⟨le_rfl, hcd⟩⟩
  · exact ⟨h1, by rw [h2]; exact ⟨hcd, le_rfl⟩⟩
  · exact ⟨by rw [h2]; exact ⟨le_rfl, hab⟩, h1⟩
  · exact ⟨by rw [h2]; exact ⟨hab, le_rfl⟩, h1⟩

theorem mem_bset_of_not_interior {u : ℂ} {a b c d : ℝ} (hu : u ∈ rect a b c d)
    (h : ¬ (a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d)) : u ∈ bset a b c d := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hu
  by_cases ha : u.re = a
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inl ha⟩
  by_cases hb : u.re = b
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inr hb⟩
  by_cases hc : u.im = c
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inl hc⟩
  by_cases hd : u.im = d
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inr hd⟩
  exfalso
  exact h ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb, lt_of_le_of_ne h3 (Ne.symm hc),
    lt_of_le_of_ne h4 hd⟩

theorem logDeriv_sub_const (i s : ℂ) : logDeriv (fun x : ℂ => x - i) s = 1 / (s - i) := by
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

theorem convex_thick (a b c d : ℝ) :
    Convex ℝ (Ioo a b ×ℂ Ioo c d) := by
  have h : (Ioo a b ×ℂ Ioo c d) =
      ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b}) ∩ ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d}) := by
    ext z
    simp [Complex.mem_reProdIm, Set.mem_Ioo]
  rw [h]
  exact Convex.inter (Convex.inter (convex_halfSpace_re_gt a) (convex_halfSpace_re_lt b))
    (Convex.inter (convex_halfSpace_im_gt c) (convex_halfSpace_im_lt d))


theorem BI_add' {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    BI (fun s => F s + G s) a b c d :=
  ⟨hF.h1.add hG.h1, hF.h2.add hG.h2, hF.h3.add hG.h3, hF.h4.add hG.h4⟩

theorem ne_of_mem_bset {a b c d : ℝ} {p : ℂ} (hp : a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) :
    ∀ s ∈ bset a b c d, s ≠ p := by
  intro s hs h
  rw [h] at hs
  rcases hs with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

theorem bdry_cauchy_formula {G : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U) (hG : DifferentiableOn ℂ G U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hRU : rect a b c d ⊆ U) {p : ℂ}
    (hp : a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) :
    bdry (fun s => G s / (s - p)) a b c d = 2 * π * I * G p := by
  have hpR : p ∈ rect a b c d := ⟨⟨hp.1.le, hp.2.1.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩
  have hpU : p ∈ U := hRU hpR
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  have hsp := ne_of_mem_bset hp
  have hdsl : DifferentiableOn ℂ (dslope G p) U :=
    (differentiableOn_dslope (hUo.mem_nhds hpU)).mpr hG
  have heq : ∀ s ∈ bset a b c d, G s / (s - p) = dslope G p s + G p * (s - p)⁻¹ := by
    intro s hs
    have h0 : s - p ≠ 0 := sub_ne_zero.mpr (hsp s hs)
    rw [dslope_of_ne _ (hsp s hs), slope_def_field]
    field_simp
    ring
  have hBI1 : BI (dslope G p) a b c d :=
    BI_of_continuousOn hab.le hcd.le ((hdsl.mono (hBR.trans hRU)).continuousOn)
  have hBI2 : BI (fun s => G p * (s - p)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsp s hs))
  rw [bdry_congr hab.le hcd.le heq, bdry_add hBI1 hBI2, bdry_cauchy hab.le hcd.le (hdsl.mono hRU),
    bdry_const_mul, bdry_inv hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  ring

/-- Weighted argument principle on a rectangle when the weight has one simple pole `p`
inside the rectangle at which `f` does not vanish. -/

theorem bdry_sub {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s - G s) a b c d = bdry F a b c d - bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_sub hF.h1 hG.h1, intervalIntegral.integral_sub hF.h2 hG.h2,
    intervalIntegral.integral_sub hF.h3 hG.h3, intervalIntegral.integral_sub hF.h4 hG.h4]
  ring

theorem BI_sub' {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    BI (fun s => F s - G s) a b c d :=
  ⟨hF.h1.sub hG.h1, hF.h2.sub hG.h2, hF.h3.sub hG.h3, hF.h4.sub hG.h4⟩



/-! ## Residue theorem on a rectangle for `h / f` with simple zeros of `f` (new, wBW) -/

theorem dslope_mul_eq {f : ℂ → ℂ} {p z : ℂ} (hfp : f p = 0) :
    f z = (z - p) * dslope f p z := by
  have := sub_smul_dslope f p z
  rw [hfp, sub_zero, smul_eq_mul] at this
  exact this.symm

theorem bdry_resid_simple {f h : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hh : DifferentiableOn ℂ h U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hRU : rect a b c d ⊆ U)
    (Z : Finset ℂ) (hZr : ∀ z ∈ rect a b c d, f z = 0 → z ∈ Z)
    (hZi : ∀ p ∈ Z, (a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) ∧ f p = 0 ∧ deriv f p ≠ 0) :
    bdry (fun s => h s / f s) a b c d = 2 * π * I * ∑ p ∈ Z, h p / deriv f p := by
  classical
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  set r : ℂ → ℂ := fun p => h p / deriv f p with hr
  set PP : ℂ → ℂ := fun s => ∑ p ∈ Z, r p * (s - p)⁻¹ with hPP
  set G : ℂ → ℂ := fun s => h s / f s - PP s with hG
  set L : ℂ → ℂ → ℂ := fun p s =>
    dslope (fun z => h z / dslope f p z) p s - ∑ p' ∈ Z.erase p, r p' * (s - p')⁻¹ with hL
  set g : ℂ → ℂ := fun s => if s ∈ Z then L s s else G s with hg
  -- points of `Z` are not on the boundary
  have hZb : ∀ s ∈ bset a b c d, s ∉ Z := by
    intro s hs hsZ
    exact ne_of_mem_bset (hZi s hsZ).1 s hs rfl
  have hfb : ∀ s ∈ bset a b c d, f s ≠ 0 := by
    intro s hs h0
    exact hZb s hs (hZr s (hBR hs) h0)
  have hZclosed : IsClosed (Z : Set ℂ) := Z.finite_toSet.isClosed
  -- differentiability of `g` on the rectangle
  have hdiff : ∀ s ∈ rect a b c d, DifferentiableAt ℂ g s := by
    intro s hs
    have hsU : s ∈ U := hRU hs
    by_cases hsZ : s ∈ Z
    · -- removable singularity at `s = p`
      set p := s with hpdef
      obtain ⟨⟨_, _, _, _⟩, hfp, hdp⟩ := hZi p hsZ
      have hqd : DifferentiableOn ℂ (dslope f p) U :=
        (differentiableOn_dslope (hUo.mem_nhds hsU)).mpr hf
      have hqp : dslope f p p = deriv f p := dslope_same f p
      have hqc : ContinuousAt (dslope f p) p :=
        (hqd.differentiableAt (hUo.mem_nhds hsU)).continuousAt
      have hqne : ∀ᶠ z in 𝓝 p, dslope f p z ≠ 0 := by
        apply hqc.eventually_ne
        rw [hqp]; exact hdp
      have hother : ∀ᶠ z in 𝓝 p, z ∉ (Z.erase p : Set ℂ) := by
        have hcl : IsClosed ((Z.erase p : Finset ℂ) : Set ℂ) := (Z.erase p).finite_toSet.isClosed
        have hpn : p ∉ ((Z.erase p : Finset ℂ) : Set ℂ) := by simp
        exact hcl.isOpen_compl.mem_nhds hpn
      obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.mp
        (Filter.inter_mem (Filter.inter_mem hqne hother) (hUo.mem_nhds hsU))
      have hWq : ∀ z ∈ W, dslope f p z ≠ 0 := fun z hz => (hWsub hz).1.1
      have hWZ : ∀ z ∈ W, z ∉ Z.erase p := fun z hz hm => (hWsub hz).1.2 (Finset.mem_coe.mpr hm)
      have hWU : W ⊆ U := fun z hz => (hWsub hz).2
      have hkd : DifferentiableOn ℂ (fun z => h z / dslope f p z) W :=
        (hh.mono hWU).div (hqd.mono hWU) hWq
      have hdsl : DifferentiableOn ℂ (dslope (fun z => h z / dslope f p z) p) W :=
        (differentiableOn_dslope (hWo.mem_nhds hpW)).mpr hkd
      have hLd : DifferentiableAt ℂ (L p) p := by
        have h1 : DifferentiableAt ℂ (dslope (fun z => h z / dslope f p z) p) p :=
          hdsl.differentiableAt (hWo.mem_nhds hpW)
        have h2 : DifferentiableAt ℂ (fun s => ∑ p' ∈ Z.erase p, r p' * (s - p')⁻¹) p := by
          apply DifferentiableAt.fun_sum
          intro p' hp'
          have hne : p - p' ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hp').symm
          exact (differentiableAt_const _).mul ((differentiableAt_id.sub_const _).inv hne)
        exact h1.sub h2
      have heq : g =ᶠ[𝓝 p] L p := by
        filter_upwards [hWo.mem_nhds hpW] with z hz
        by_cases hzp : z = p
        · rw [hzp]; simp [hg, hsZ]
        · have hzZ : z ∉ Z := by
            intro hzZ
            exact hWZ z hz (Finset.mem_erase.mpr ⟨hzp, hzZ⟩)
          have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
          have hq0 := hWq z hz
          have hfz : f z = (z - p) * dslope f p z := dslope_mul_eq hfp
          simp only [hg, hzZ, if_false, hG, hPP, hL]
          rw [dslope_of_ne _ hzp, slope_def_field, hqp, ← Finset.add_sum_erase Z _ hsZ, hfz]
          simp only [hr]
          field_simp
          ring
      exact hLd.congr_of_eventuallyEq heq
    · -- regular point
      have hfs : f s ≠ 0 := fun h0 => hsZ (hZr s hs h0)
      have hGd : DifferentiableAt ℂ G s := by
        have h1 : DifferentiableAt ℂ (fun s => h s / f s) s :=
          ((hh.differentiableAt (hUo.mem_nhds hsU)).div (hf.differentiableAt (hUo.mem_nhds hsU))
            hfs)
        have h2 : DifferentiableAt ℂ PP s := by
          apply DifferentiableAt.fun_sum
          intro p hp
          have hne : s - p ≠ 0 := sub_ne_zero.mpr (fun e => hsZ (by rw [e]; exact hp))
          exact (differentiableAt_const _).mul ((differentiableAt_id.sub_const _).inv hne)
        exact h1.sub h2
      have heq : g =ᶠ[𝓝 s] G := by
        filter_upwards [hZclosed.isOpen_compl.mem_nhds hsZ] with z hz
        have hz' : z ∉ Z := hz
        simp [hg, hz']
      exact hGd.congr_of_eventuallyEq heq
  have hgD : DifferentiableOn ℂ g (rect a b c d) := fun s hs => (hdiff s hs).differentiableWithinAt
  have h0 : bdry g a b c d = 0 := bdry_cauchy hab.le hcd.le hgD
  have hgG : ∀ s ∈ bset a b c d, g s = G s := by
    intro s hs
    simp [hg, hZb s hs]
  rw [bdry_congr hab.le hcd.le hgG] at h0
  -- integrability on the boundary
  have hcf : ContinuousOn (fun s => h s / f s) (bset a b c d) :=
    ((hh.mono (hBR.trans hRU)).continuousOn).div ((hf.mono (hBR.trans hRU)).continuousOn) hfb
  have hBIf : BI (fun s => h s / f s) a b c d := BI_of_continuousOn hab.le hcd.le hcf
  have hBIp : ∀ p ∈ Z, BI (fun s => r p * (s - p)⁻¹) a b c d := by
    intro p hp
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs h0 => hZb s hs (by
        have : s = p := by simpa [sub_eq_zero] using h0
        rw [this]; exact hp))
  have hBIP : BI PP a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    apply continuousOn_finset_sum
    intro p hp
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs h0 => hZb s hs (by
        have : s = p := by simpa [sub_eq_zero] using h0
        rw [this]; exact hp))
  have hsub : bdry G a b c d = bdry (fun s => h s / f s) a b c d - bdry PP a b c d :=
    bdry_sub hBIf hBIP
  have hPPv : bdry PP a b c d = 2 * π * I * ∑ p ∈ Z, r p := by
    have := bdry_sum Z (fun p s => r p * (s - p)⁻¹) hBIp
    simp only [hPP]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨⟨h1, h2, h3, h4⟩, _, _⟩ := hZi p hp
    rw [bdry_const_mul, bdry_inv h1 h2 h3 h4]
    ring
  rw [hsub, hPPv] at h0
  simp only [hr] at h0
  linear_combination h0

end OMA.P386777

namespace OMA.P386777
open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate
-- Copied from proofs/mo-357739.lean (ours, wBU)
theorem zero_re_pos {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re := by
  by_contra h
  replace h := not_lt.mp h
  have hsre : 1 ≤ (1 - ρ).re := by simp; linarith
  have hsim : (1 - ρ).im ≠ 0 := by simpa using him
  have hn : ∀ n : ℕ, (1 - ρ) ≠ -n := by
    intro n hc
    apply hsim
    rw [hc]
    simp
  have h1 : (1 - ρ) ≠ 1 := by
    intro hc
    apply hsim
    rw [hc]
    simp
  have key := riemannZeta_one_sub hn h1
  rw [sub_sub_cancel, hz] at key
  have hcos : Complex.cos (Real.pi * (1 - ρ) / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have him' := congrArg Complex.im hk
    simp at him'
    exact him him'
  have hG : Complex.Gamma (1 - ρ) ≠ 0 := Complex.Gamma_ne_zero hn
  have hζ : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    push Not
    intro h2
    exfalso
    have : (2 * (Real.pi : ℂ)) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      exact_mod_cast Real.pi_ne_zero
    exact this h2
  have : (2 : ℂ) * (2 * Real.pi) ^ (-(1 - ρ)) * Complex.Gamma (1 - ρ) *
      Complex.cos (Real.pi * (1 - ρ) / 2) * riemannZeta (1 - ρ) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hG) hcos) hζ
  exact this key.symm

/-! ## The entire function `(s - 1) ζ(s)` -/

noncomputable def zt (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem zt_of_ne {s : ℂ} (hs : s ≠ 1) : zt s = (s - 1) * riemannZeta s := by simp [zt, hs]

theorem zt_one : zt 1 = 1 := by simp [zt]

theorem zt_eventuallyEq {s : ℂ} (hs : s ≠ 1) : zt =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  exact zt_of_ne hz

theorem differentiableAt_zt_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zt s :=
  ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    (zt_eventuallyEq hs)

theorem differentiable_zt : Differentiable ℂ zt := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · have ht : Tendsto zt (𝓝[≠] 1) (𝓝 (zt 1)) := by
      rw [zt_one]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (zt_of_ne hz).symm
    have hc : ContinuousAt zt 1 := continuousWithinAt_compl_self.mp ht
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ zt z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact differentiableAt_zt_of_ne hz
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  · exact differentiableAt_zt_of_ne hs

theorem analyticOnNhd_zt (U : Set ℂ) : AnalyticOnNhd ℂ zt U :=
  fun z _ => differentiable_zt.analyticAt z

theorem zt_eq_zero_iff {s : ℂ} : zt s = 0 ↔ s ≠ 1 ∧ riemannZeta s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp [zt_one]
  · rw [zt_of_ne hs]
    simp [hs, sub_eq_zero]

theorem analyticOrderAt_zt {u : ℂ} (hu : u ≠ 1) :
    analyticOrderAt zt u = analyticOrderAt riemannZeta u := by
  rw [analyticOrderAt_congr (zt_eventuallyEq hu)]
  have h1 : AnalyticAt ℂ (fun z : ℂ => z - 1) u := by fun_prop
  have h2 : AnalyticAt ℂ riemannZeta u :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) u hu
  have e : (fun z => (z - 1) * riemannZeta z) = (fun z : ℂ => z - 1) * riemannZeta := rfl
  rw [e, analyticOrderAt_mul h1 h2]
  have h0 : analyticOrderAt (fun z : ℂ => z - 1) u = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr hu))
  rw [h0, zero_add]

theorem analyticOrderNatAt_zt {u : ℂ} (hu : u ≠ 1) :
    analyticOrderNatAt zt u = (analyticOrderAt riemannZeta u).toNat := by
  rw [analyticOrderNatAt, analyticOrderAt_zt hu]

theorem logDeriv_zt {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zt s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  rw [(logDeriv_congr_nhds (zt_eventuallyEq hs)).eq_of_nhds]
  have h1 : (s - 1) ≠ 0 := sub_ne_zero.mpr hs
  rw [logDeriv_mul (f := fun z : ℂ => z - 1) (g := riemannZeta) s h1 hz
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs)]
  congr 1
  rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]

theorem logDeriv_zeta_zero : logDeriv riemannZeta 0 = Real.log (2 * Real.pi) := by
  rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero, Complex.ofReal_log (by positivity)]
  push_cast
  ring

theorem logDeriv_zt_zero : logDeriv zt 0 = -1 + Real.log (2 * Real.pi) := by
  rw [logDeriv_zt (by norm_num) (by rw [riemannZeta_zero]; norm_num), logDeriv_zeta_zero]
  norm_num

theorem deriv_zeta_conj (s : ℂ) : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  have h : (conj ∘ riemannZeta ∘ conj) = riemannZeta := by
    funext z
    simp
  have := congrFun (deriv_conj_conj (f := riemannZeta)) (conj s)
  rw [h] at this
  simpa using this
end OMA.P386777

namespace OMA.P386777
-- Copied from proofs/mo-357739.lean (ours, wBU)
section DDPpart

open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.lean#L154-L433 and #L585-L1005 (via LTS Wiki)
noncomputable section

/- ========================================================================== -/
/- Section 1: Elementary rectangle boundary integrals                         -/
/- ========================================================================== -/

/-- Counterclockwise boundary integral of `f` around `[a, b] × [-T, T]`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = a - T * I` and
`w = b + T * I`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
  I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[-T, T]])) :
    rectIntegral f a b T = 0 := by
  have hz : ((a : ℂ) + (-T : ℝ) * I).re = a := by simp
  have hzi : ((a : ℂ) + (-T : ℝ) * I).im = -T := by simp
  have hw : ((b : ℂ) + (T : ℝ) * I).re = b := by simp
  have hwi : ((b : ℂ) + (T : ℝ) * I).im = T := by simp
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I) (by simpa [hz, hzi, hw, hwi] using H)
  simpa [rectIntegral, hz, hzi, hw, hwi, smul_eq_mul] using h0

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectIntegral (fun s => c * f s) a b T = c * rectIntegral f a b T := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s - g s) a b T =
      rectIntegral f a b T - rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_sub hf1 hg1,
      intervalIntegral.integral_sub hf2 hg2,
      intervalIntegral.integral_sub hf3 hg3,
      intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectIntegral_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s + g s) a b T =
      rectIntegral f a b T + rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add hf1 hg1,
      intervalIntegral.integral_add hf2 hg2,
      intervalIntegral.integral_add hf3 hg3,
      intervalIntegral.integral_add hf4 hg4]
  ring

lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x in u..v, c / (x ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_vertical_inv_sub {d T : ℝ} (hd : d ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      ((Real.arctan (T / d) - Real.arctan ((-T) / d) : ℝ) : ℂ) := by
  have hrew : ∀ y : ℝ, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hpos : (y ^ 2 + d ^ 2 : ℝ) ≠ 0 := by positivity
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_re]
      field_simp [hpos]
      ring
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_im]
      field_simp [hpos]
      ring
  simp_rw [hrew]
  have hcont1 : Continuous (fun y : ℝ => ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun y => by positivity))
  have hcont2 : Continuous (fun y : ℝ => ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp
      (continuous_neg.div (by fun_prop) (fun y => by positivity))).mul continuous_const
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hodd : ∫ y : ℝ in (-T)..T, ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    suffices ∫ y : ℝ in (-T)..T, -y / (y ^ 2 + d ^ 2) = 0 by simp [this]
    have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (y ^ 2 + d ^ 2))
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have heq : (fun y : ℝ => y / ((-y) ^ 2 + d ^ 2)) = fun y => -(-y / (y ^ 2 + d ^ 2)) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hd with hdlt | hdgt
  · have hpos : 0 < -d := by linarith
    have h := integral_div_sq_add_sq hpos (-T) T
    have h1 : ∀ y : ℝ, d / (y ^ 2 + d ^ 2) = -((-d) / (y ^ 2 + (-d) ^ 2)) := by
      intro y; ring
    simp_rw [h1, intervalIntegral.integral_neg, h]
    simp only [div_neg, Real.arctan_neg]
    ring
  · exact integral_div_sq_add_sq hdgt (-T) T

/-- Boundary integral of `(s - p)⁻¹` around `[a, b] × [-T, T]` for `a < p < b` and `0 < T`. -/
lemma rectIntegral_inv_sub {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => (s - (p : ℂ))⁻¹) a b T = 2 * (π : ℂ) * I := by
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) =
      2 * I * ((Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hdiff : ∀ x : ℝ,
        ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹ =
        2 * I * ((T / ((x - p) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 : (x : ℂ) + (-T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hprod : ((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) * ((x : ℂ) + (T : ℝ) * I - (p : ℂ)) =
          (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      have hden : (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (x - p) ^ 2 + T ^ 2 ≠ 0 by positivity)
      have hden' : ((x : ℂ) - (p : ℂ)) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
        simpa using hden
      rw [div_eq_iff hden']
      field_simp [hden']
      ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (u ^ 2 + T ^ 2)) p (a := a) (b := b)
    rw [hcomp, integral_div_sq_add_sq hT]
  have hright : ∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((2 * Real.arctan (T / (b - p)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hpb.ne')]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul]
  have hleft : ∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((-2 * Real.arctan (T / (p - a)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hap.ne)]
    have hneg : T / (a - p) = -(T / (p - a)) := by
      rw [← div_neg]; congr 1; ring
    have hneg2 : (-T) / (a - p) = T / (p - a) := by
      rw [show a - p = -(p - a) by ring, neg_div_neg_eq]
    rw [hneg, hneg2, Real.arctan_neg]
    congr 1; ring
  have h1 : Real.arctan ((b - p) / T) + Real.arctan (T / (b - p)) = π / 2 := by
    have hbp : 0 < (b - p) / T := div_pos (sub_pos.mpr hpb) hT
    have hinv := Real.arctan_inv_of_pos hbp
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan ((p - a) / T) + Real.arctan (T / (p - a)) = π / 2 := by
    have hpa : 0 < (p - a) / T := div_pos (sub_pos.mpr hap) hT
    have hinv := Real.arctan_inv_of_pos hpa
    rw [inv_div] at hinv
    linarith
  have ha_neg : Real.arctan ((a - p) / T) = -Real.arctan ((p - a) / T) := by
    rw [show (a - p) / T = -((p - a) / T) by ring, Real.arctan_neg]
  have hreal :
      2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
      2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a))) = 2 * π := by
    linarith [h1, h2, ha_neg]
  unfold rectIntegral
  rw [hhoriz, hright, hleft]
  calc 2 * I * ↑(Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
        I * ↑(2 * Real.arctan (T / (b - p))) - I * ↑(-2 * Real.arctan (T / (p - a)))
      = I * ↑(2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
          2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a)))) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
    _ = I * ↑(2 * π) := by rw [hreal]
    _ = 2 * (π : ℂ) * I := by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Boundary integral of `((s - p) ^ 2)⁻¹` around `[a, b] × [-T, T]` is zero when `a < p < b`
and `0 < T`. -/
lemma rectIntegral_inv_sub_sq {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => ((s - (p : ℂ)) ^ 2)⁻¹) a b T = 0 := by
  let F : ℂ → ℂ := fun s => -((s - (p : ℂ))⁻¹)
  have hderivF : ∀ s : ℂ, s ≠ (p : ℂ) → HasDerivAt F (((s - (p : ℂ)) ^ 2)⁻¹) s := by
    intro s hs
    have hne : s - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    have h1 := (((hasDerivAt_id s).sub_const (p : ℂ)).inv hne).neg
    refine h1.congr_deriv ?_
    simp [div_eq_mul_inv]
  have hbot : ∫ x : ℝ in a..b, (((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (-T : ℝ) * I) - F ((a : ℂ) + (-T : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((t : ℂ) + (-T : ℝ) * I)) (fun x _ => ?_) ?_
    · have hne : (x : ℂ) + (-T : ℝ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hc := ((hderivF _ hne).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((-T : ℝ) * I))).congr_deriv (mul_one _)
      exact hc.comp_ofReal
    · refine (Continuous.inv₀ (by fun_prop) (fun x h => ?_)).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.im this; simp at h'; linarith
  have htop : ∫ x : ℝ in a..b, (((x : ℂ) + (T : ℝ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (T : ℝ) * I) - F ((a : ℂ) + (T : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((t : ℂ) + (T : ℝ) * I)) (fun x _ => ?_) ?_
    · have hne : (x : ℂ) + (T : ℝ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hc := ((hderivF _ hne).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((T : ℝ) * I))).congr_deriv (mul_one _)
      exact hc.comp_ofReal
    · refine (Continuous.inv₀ (by fun_prop) (fun x h => ?_)).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.im this; simp at h'; linarith
  have hright : I * ∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (T : ℝ) * I) - F ((b : ℂ) + (-T : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((b : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have hne : (b : ℂ) + (y : ℂ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hpath : HasDerivAt (fun z : ℂ => (b : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (b : ℂ)
      have hc := ((hderivF _ hne).comp (y : ℂ) hpath).congr_deriv (mul_comm _ _)
      exact hc.comp_ofReal
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h => ?_))).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.re this; simp at h'; linarith
  have hleft : I * ∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((a : ℂ) + (T : ℝ) * I) - F ((a : ℂ) + (-T : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have hne : (a : ℂ) + (y : ℂ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hpath : HasDerivAt (fun z : ℂ => (a : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
      have hc := ((hderivF _ hne).comp (y : ℂ) hpath).congr_deriv (mul_comm _ _)
      exact hc.comp_ofReal
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h => ?_))).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.re this; simp at h'; linarith
  unfold rectIntegral
  rw [hbot, htop, hright, hleft]
  ring
/- Section 3: Effective Perron formula                                        -/
/- ========================================================================== -/

/-- Truncated Perron integral `(1 / (2 π)) ∫_{-T}^{T} y^{c + i t} / (c + i t) dt`. -/
def perronInt (y c T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ [[(0 : ℝ), θ]],
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (I * Complex.exp ((u : ℂ) * I)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * I))
        (Complex.exp ((u : ℂ) * I) * I) (u : ℂ) := by
      have := (Complex.hasDerivAt_exp ((u : ℂ) * I)).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).mul_const I)
      exact this.congr_deriv (by ring)
    exact (h1.congr_deriv (mul_comm _ _)).comp_ofReal
  have hcont : Continuous (fun u : ℝ => I * Complex.exp ((u : ℂ) * I)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖I * Complex.exp ((u : ℂ) * I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma perronInt_one {c T : ℝ} (hc : 0 < c) :
    perronInt 1 c T = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  unfold perronInt
  simp only [Complex.ofReal_one, Complex.one_cpow, one_div]
  rw [integral_vertical_inv_sub hc.ne']
  have hneg : Real.arctan ((-T) / c) = -Real.arctan (T / c) := by
    rw [neg_div, Real.arctan_neg]
  rw [hneg, sub_neg_eq_add, ← two_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp [hπ]

lemma norm_perronInt_sub_rpow_mul_one {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤
      y ^ c * T * |Real.log y| / π := by
  have hcont1 : Continuous (fun t : ℝ =>
      ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun t h => ?_)
    · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hy))
    · have := congrArg Complex.re h; simp at this; linarith
  have hcont2 : Continuous (fun t : ℝ =>
      ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun t h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hdiff : perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T =
      (1 / (2 * (π : ℂ))) * ((y ^ c : ℝ) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I) := by
    unfold perronInt
    have hstep1 :
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
        ((y ^ c : ℝ) : ℂ) * ((1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (π : ℂ))) *
          ((∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
           ((y ^ c : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) := by
      ring
    simp only [Complex.ofReal_one]
    rw [hstep1, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ),
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          ((hcont2.intervalIntegrable _ _).const_mul _),
        mul_assoc, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.one_cpow]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ((y ^ c : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_cpow hy.le,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
      congr 2
      push_cast
      ring
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hy.le c)]
  have hbound : ∀ t ∈ Set.uIoc (-T) T,
      ‖(Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        |Real.log y| := by
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [norm_div]
      have hnum : ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ ≤ |t| * |Real.log y| := by
        simpa [abs_mul] using norm_cexp_I_mul_sub_one_le (t * Real.log y)
      have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have htpos : 0 < |t| := abs_pos.mpr ht
      calc ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ (|t| * |Real.log y|) / |t| := by gcongr
        _ = |Real.log y| := mul_div_cancel_left₀ _ htpos.ne'
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at hint
  calc 1 / (2 * π) * y ^ c *
        ‖∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * π) * y ^ c * (|Real.log y| * (2 * T)) := by gcongr
    _ = y ^ c * T * |Real.log y| / π := by field_simp [Real.pi_pos.ne']

lemma integral_rpow_const {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (u v : ℝ) :
    ∫ σ : ℝ in u..v, y ^ σ = (y ^ v - y ^ u) / Real.log y := by
  have hlog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hderiv : ∀ σ ∈ [[u, v]],
      HasDerivAt (fun t : ℝ => y ^ t / Real.log y) (y ^ σ) σ := by
    intro σ _
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log y) / Real.log y) (y ^ σ) σ := by
      have ha : HasDerivAt (fun t : ℝ => t * Real.log y) (Real.log y) σ := by
        simpa using (hasDerivAt_id σ).mul_const (Real.log y)
      have hb := (Real.hasDerivAt_exp (σ * Real.log y)).comp σ ha
      have hc := hb.div_const (Real.log y)
      refine hc.congr_deriv ?_
      rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y) σ]
      field_simp [hlog]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hcont : Continuous (fun σ : ℝ => y ^ σ) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable u v)

/-- Perron bound for `y > 1`: `‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * log y)`. -/
lemma norm_perronInt_gt_one_sub_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hstep : ∀ R : ℝ, 0 < R →
      ‖perronInt y c T - 1‖ ≤ T / (π * R) + y ^ c / (π * T * Real.log y) := by
    intro R hR
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hfd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hgd.differentiableOn
    have hrect0 : rectIntegral (dslope g 0) (-R) c T = 0 :=
      rectIntegral_eq_zero_of_differentiableOn hfd.differentiableOn
    have hinv : rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T = 2 * (π : ℂ) * I :=
      rectIntegral_inv_sub (by linarith) hc hT
    have hrel : ∀ s : ℂ, s ≠ 0 → dslope g 0 s = g s / s - (s - (0 : ℂ))⁻¹ := by
      intro s hs
      rw [dslope_of_ne _ hs, slope_def_field]
      simp only [g, sub_zero, Complex.cpow_zero, sub_div, one_div]
    have hrect_eq : rectIntegral (dslope g 0) (-R) c T =
        rectIntegral (fun s => g s / s) (-R) c T - rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T := by
      have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_r : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_l : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hcongr : rectIntegral (dslope g 0) (-R) c T =
          rectIntegral (fun s => g s / s - (s - (0 : ℂ))⁻¹) (-R) c T := by
        unfold rectIntegral
        congr 1; congr 1; congr 1
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_bot σ)
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_top σ)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_r t)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_l t)
      rw [hcongr]
      refine rectIntegral_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_bot).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_bot σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_top).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_top σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_r).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_r t)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_l).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_l t)).intervalIntegrable _ _
    have hrectG : rectIntegral (fun s => g s / s) (-R) c T = 2 * (π : ℂ) * I := by
      linear_combination hrect_eq.symm + hrect0 + hinv
    set Ibot := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 2 * (π : ℂ) * I := hrectG
    have hsplit : perronInt y c T - 1 =
        (1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Ir - 1 = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination hrectG'
    rw [hsplit]
    have hnorm_l : ‖(1 / (2 * (π : ℂ))) * Il‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
        have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Il‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * Real.log y) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc (-R) c,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume (-R) c :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ c)
        (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy.ne'] at hi
      have hsub : (y ^ c - y ^ (-R)) / Real.log y / T ≤ y ^ c / (T * Real.log y) := by
        have hpos : 0 ≤ y ^ (-R) := Real.rpow_nonneg hy0.le (-R)
        rw [div_div, mul_comm (Real.log y) T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in (-R)..c,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * Real.log y)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * Real.log y) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_add_le ((1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_sub_le ((1 / (2 * (π : ℂ))) * Il) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * Real.log y) + y ^ c / (2 * π * T * Real.log y) =
        y ^ c / (π * T * Real.log y) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * Real.log y)) atTop
      (𝓝 (0 + y ^ c / (π * T * Real.log y))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun R hR => hstep R (by linarith)⟩)

/-- Perron bound for `0 < y < 1`: `‖perronInt y c T‖ ≤ y ^ c / (π * T * |log y|)`. -/
lemma norm_perronInt_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hstep : ∀ R : ℝ, c < R →
      ‖perronInt y c T‖ ≤ T / (π * R) + y ^ c / (π * T * |Real.log y|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hrectG : rectIntegral (fun s => g s / s) c R T = 0 := by
      refine rectIntegral_eq_zero_of_differentiableOn ?_
      refine hgd.differentiableOn.div differentiableOn_id (fun s hs h0 => ?_)
      have hre : s.re ∈ [[c, R]] := hs.1
      rw [uIcc_of_le hR.le] at hre
      rw [h0, zero_re] at hre
      linarith [hre.1]
    set Ibot := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 0 := hrectG
    have hsplit : perronInt y c T =
        (1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot - (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Il = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination -hrectG'
    rw [hsplit]
    have hnorm_r : ‖(1 / (2 * (π : ℂ))) * Ir‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ R ≤ 1 := Real.rpow_le_one hy0.le hy1.le hR0.le
        have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Ir‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR0.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in c..R, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * |Real.log y|) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc c R,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume c R :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le hR.le (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy1.ne] at hi
      have hsub : (y ^ R - y ^ c) / Real.log y / T ≤ y ^ c / (T * |Real.log y|) := by
        have hpos : 0 ≤ y ^ R := Real.rpow_nonneg hy0.le R
        have heq : (y ^ R - y ^ c) / Real.log y = (y ^ c - y ^ R) / |Real.log y| := by
          rw [habs_log, div_neg, ← neg_div, neg_sub]
        rw [heq, div_div, mul_comm |Real.log y| T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in c..R,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * |Real.log y|)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * |Real.log y|) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_sub_le ((1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_add_le ((1 / (2 * (π : ℂ))) * Ir) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * |Real.log y|) + y ^ c / (2 * π * T * |Real.log y|) =
        y ^ c / (π * T * |Real.log y|) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * |Real.log y|)) atTop
      (𝓝 (0 + y ^ c / (π * T * |Real.log y|))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨c + 1, fun R hR => hstep R (by linarith)⟩)

/-- Uniform bound on `perronInt y c T` when `1 / 2 ≤ y ≤ 2`, `0 < c ≤ 2`, `1 ≤ T`. -/
lemma norm_perronInt_near_one {y c T : ℝ}
    (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 2) (hc0 : 0 < c) (hc2 : c ≤ 2) (hT : 1 ≤ T) :
    ‖perronInt y c T‖ ≤ 4 := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hyc : y ^ c ≤ 4 := by
    calc y ^ c ≤ 2 ^ c := Real.rpow_le_rpow hy0.le hy2 hc0.le
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
      _ = 4 := by norm_num
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hsmall : T * |Real.log y| ≤ 1
  · have h1 := norm_perronInt_sub_rpow_mul_one hy0 hc0 hT0
    have h2 : ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤ y ^ c / 2 := by
      rw [perronInt_one hc0, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hy0.le c),
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      have harc : |Real.arctan (T / c)| ≤ π / 2 := by
        rw [abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hdiv : |Real.arctan (T / c)| / π ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      calc y ^ c * (|Real.arctan (T / c)| / π) ≤ y ^ c * (1 / 2) := by gcongr
        _ = y ^ c / 2 := by ring
    have h3 : y ^ c * T * |Real.log y| / π ≤ y ^ c / 3 := by
      have : y ^ c * T * |Real.log y| ≤ y ^ c := by
        calc y ^ c * T * |Real.log y| = y ^ c * (T * |Real.log y|) := by ring
          _ ≤ y ^ c * 1 := by gcongr
          _ = y ^ c := mul_one _
      calc y ^ c * T * |Real.log y| / π ≤ y ^ c / π := by gcongr
        _ ≤ y ^ c / 3 := by gcongr
    have htri : ‖perronInt y c T‖ ≤
        ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ := by
      simpa using norm_add_le (perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
        (((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
    linarith
  · push Not at hsmall
    have hne1 : y ≠ 1 := by
      intro h; rw [h, Real.log_one, abs_zero, mul_zero] at hsmall; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 := norm_perronInt_lt_one hy0 hlt hc0 hT0
      have hden : 3 ≤ π * T * |Real.log y| := by
        nlinarith [Real.pi_gt_three]
      calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := h1
        _ ≤ 4 / 3 := by gcongr
        _ ≤ 4 := by norm_num
    · have h1 := norm_perronInt_gt_one_sub_one hgt hc0 hT0
      have hlog : Real.log y = |Real.log y| := (abs_of_pos (Real.log_pos hgt)).symm
      have hden : 3 ≤ π * T * Real.log y := by
        rw [hlog]; nlinarith [Real.pi_gt_three]
      have htri : ‖perronInt y c T‖ ≤ ‖perronInt y c T - 1‖ + 1 := by
        simpa using norm_add_le (perronInt y c T - 1) 1
      have hq : y ^ c / (π * T * Real.log y) ≤ 4 / 3 := by gcongr
      linarith

/-! ### Perron limits for the von Mangoldt series (new) -/

def theta (y : ℝ) : ℂ := if 1 < y then 1 else if y = 1 then 1 / 2 else 0

lemma perronInt_tendsto {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Tendsto (fun T => perronInt y c T) atTop (𝓝 (theta y)) := by
  rcases lt_trichotomy y 1 with h | h | h
  · have hθ : theta y = 0 := by simp [theta, not_lt.mpr h.le, h.ne]
    rw [hθ, tendsto_zero_iff_norm_tendsto_zero]
    have hL : 0 < |Real.log y| := abs_pos.mpr (Real.log_neg hy h).ne
    have hlim : Tendsto (fun T : ℝ => (y ^ c / (π * |Real.log y|)) * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (y ^ c / (π * |Real.log y|))
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := norm_perronInt_lt_one hy h hc hT
      _ = (y ^ c / (π * |Real.log y|)) * T⁻¹ := by field_simp
  · subst h
    have hθ : theta 1 = 1 / 2 := by simp [theta]
    rw [hθ]
    have e : (fun T => perronInt 1 c T) = fun T => ((Real.arctan (T / c) / π : ℝ) : ℂ) :=
      funext fun T => perronInt_one hc
    rw [e]
    have h1 : Tendsto (fun T : ℝ => Real.arctan (T / c) / π) atTop (𝓝 ((π / 2) / π)) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hc)).div_const π
    have h2 : (π / 2) / π = (1 / 2 : ℝ) := by field_simp
    rw [h2] at h1
    have := (Complex.continuous_ofReal.tendsto _).comp h1
    have h3 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    rw [h3] at this
    exact this
  · have hθ : theta y = 1 := by simp [theta, h]
    rw [hθ, tendsto_iff_norm_sub_tendsto_zero]
    have hL : 0 < Real.log y := Real.log_pos h
    have hlim : Tendsto (fun T : ℝ => (y ^ c / (π * Real.log y)) * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (y ^ c / (π * Real.log y))
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    calc ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) :=
          norm_perronInt_gt_one_sub_one h hc hT
      _ = (y ^ c / (π * Real.log y)) * T⁻¹ := by field_simp

lemma norm_perronInt_le_two {y T : ℝ} (hy : 0 < y) (hT : 1 ≤ T) :
    ‖perronInt y 2 T‖ ≤ 16 * y ^ (2 : ℝ) := by
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hy2 : 0 ≤ y ^ (2 : ℝ) := Real.rpow_nonneg hy.le _
  rcases le_or_gt y (1 / 2) with h1 | h1
  · have hlt : y < 1 := by linarith
    have hb := norm_perronInt_lt_one (T := T) hy hlt (by norm_num : (0 : ℝ) < 2) (by linarith)
    have hL : Real.log 2 ≤ |Real.log y| := by
      rw [abs_of_neg (Real.log_neg hy hlt), ← Real.log_inv]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_inv_comm₀ (by norm_num) hy]
      linarith
    have hden : 1 ≤ π * T * |Real.log y| := by
      have hπ := Real.pi_gt_three
      have h3 : 3 * 1 * 0.69 ≤ π * T * |Real.log y| := by
        apply mul_le_mul (mul_le_mul hπ.le hT (by norm_num) (by positivity)) (by linarith)
          (by norm_num) (by positivity)
      linarith
    calc ‖perronInt y 2 T‖ ≤ y ^ (2 : ℝ) / (π * T * |Real.log y|) := hb
      _ ≤ y ^ (2 : ℝ) := div_le_self hy2 hden
      _ ≤ 16 * y ^ (2 : ℝ) := by linarith
  rcases le_or_gt y 2 with h2 | h2
  · have hb := norm_perronInt_near_one (y := y) (c := 2) (T := T) h1.le h2 (by norm_num) le_rfl hT
    have : (1 / 4 : ℝ) ≤ y ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    linarith
  · have hgt : 1 < y := by linarith
    have hb := norm_perronInt_gt_one_sub_one (T := T) hgt (by norm_num : (0 : ℝ) < 2) (by linarith)
    have hL : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) h2.le
    have hden : 1 ≤ π * T * Real.log y := by
      have hπ := Real.pi_gt_three
      have h3 : 3 * 1 * 0.69 ≤ π * T * Real.log y := by
        apply mul_le_mul (mul_le_mul hπ.le hT (by norm_num) (by positivity)) (by linarith)
          (by norm_num) (by positivity)
      linarith
    have hy1 : 1 ≤ y ^ (2 : ℝ) := Real.one_le_rpow hgt.le (by norm_num)
    have htri : ‖perronInt y 2 T‖ ≤ ‖perronInt y 2 T - 1‖ + 1 := by
      simpa using norm_add_le (perronInt y 2 T - 1) 1
    have hq : y ^ (2 : ℝ) / (π * T * Real.log y) ≤ y ^ (2 : ℝ) := div_le_self hy2 hden
    linarith

end

end DDPpart

end OMA.P386777

namespace OMA.P386777
-- Copied from proofs/mo-357739.lean (ours, wBU); `landau` now also exports
-- `ρ ∈ Z ↔ ρ ∈ closedBall c (19/8) ∧ f ρ = 0` and `analyticOrderNatAt f ρ ≠ 0` on `Z`.
section LandauPart

open Complex Filter Topology MeasureTheory Set Metric

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/arxiv-2509.07792.R1.H2.R1.H3.lean#L7-L1002 and #L1054-L1121 (via LTS Wiki)
noncomputable def zrem (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def zremI : ℝ → ℂ := Set.indicator (Ioi 1) zrem

theorem zrem_bound {u : ℝ} (hu : 0 ≤ u) : ‖zrem u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [zrem, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem zrem_measurable : Measurable zrem := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem zrem_integrableOn {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    zrem_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact zrem_bound (le_of_lt (lt_trans ha ht))

theorem zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem split_integrand (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, zrem]
  push_cast
  ring

theorem integral_split {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split_integrand s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem mellin_zremI (s : ℂ) :
    mellin zremI (-s) = ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • zremI t =
      Set.indicator (Ioi 1) (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [zremI, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [zremI, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem zremI_bound (t : ℝ) : ‖zremI t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [zremI, Set.indicator_of_mem ht]
    exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem mellin_zremI_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin zremI (-z)) s := by
  have hmeas : Measurable zremI := zrem_measurable.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn zremI (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => zremI_bound t)
  have h1 : zremI =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem zeta_eq_on {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (mellin_zremI_differentiableAt hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [zeta_eq_integral hz, integral_split hz, mellin_zremI]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [mellin_zremI]

theorem norm_integral_zrem_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  have hval : (-(s + 1)).re + 1 = -s.re := by simp
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s + 1)).re := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hre one_pos) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
        have h1 := zrem_bound ht0.le
        have hp : 0 ≤ t ^ (-(s + 1)).re := Real.rpow_nonneg ht0.le _
        calc ‖zrem t‖ * t ^ (-(s + 1)).re ≤ 1 * t ^ (-(s + 1)).re := by gcongr
          _ = _ := one_mul _
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt hre one_pos, Real.one_rpow, hval]
        field_simp

theorem norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rw [zeta_eq_on hs (by linarith), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_zrem_le hs))
  have him : (s - 1).im = s.im := by simp
  have h1 : 1 ≤ ‖s - 1‖ :=
    calc (1 : ℝ) ≤ s.im := hs'
      _ = |(s - 1).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  rw [norm_div, norm_one, div_le_one (by linarith)]
  exact h1

theorem norm_zeta_le' {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rcases le_abs'.mp hs' with h | h
  · have h2 := norm_zeta_le (s := (starRingEnd ℂ) s) (by simpa using hs) (by simp; linarith)
    have e : riemannZeta s = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) s)) := by
      rw [← riemannZeta_conj, Complex.conj_conj]
    rw [e, norm_conj]
    simpa using h2
  · exact norm_zeta_le hs h


noncomputable def Z3 : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ (3 / 2 : ℝ)

theorem Z3_nonneg : 0 ≤ Z3 := tsum_nonneg fun k => by positivity

theorem norm_zeta_le_Z3 {w : ℂ} (hw : 3 / 2 ≤ w.re) : ‖riemannZeta w‖ ≤ Z3 := by
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hw
    norm_num at hw
  have hle : ∀ k : ℕ, ‖1 / (k : ℂ) ^ w‖ ≤ 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [zero_cpow hw0]
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos hk]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le hk1 hw)
  have hsn : Summable (fun k : ℕ => ‖1 / (k : ℂ) ^ w‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [zeta_eq_tsum_one_div_nat_cpow (by linarith), Z3]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

theorem norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx0]
  simp

theorem Gamma_le_two {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have ha : 0 ≤ (2 - x) / (3 / 2) := by apply div_nonneg <;> linarith
  have hb : 0 ≤ (x - 1 / 2) / (3 / 2) := by apply div_nonneg <;> linarith
  have hc := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul] at hc
  have e : (2 - x) / (3 / 2) * (1 / 2 : ℝ) + (x - 1 / 2) / (3 / 2) * (2 : ℝ) = x := by
    ring
  rw [e] at hc
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  rw [Real.Gamma_one_half_eq, hG2] at hc
  calc Real.Gamma x ≤ (2 - x) / (3 / 2) * Real.sqrt Real.pi + (x - 1 / 2) / (3 / 2) * 1 := hc
    _ ≤ (2 - x) / (3 / 2) * 2 + (x - 1 / 2) / (3 / 2) * 2 := by gcongr; norm_num
    _ = 2 := by ring

theorem norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have h : Complex.cos z = (exp (z * I) + exp (-z * I)) / 2 := by rw [Complex.cos]
  have e1 : (z * I).re = -z.im := by simp
  have e2 : (-z * I).re = z.im := by simp
  rw [h, norm_div, Real.cosh_eq, show ‖(2 : ℂ)‖ = 2 by norm_num]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_exp, Complex.norm_exp, e1, e2, add_comm]

theorem cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  linarith

theorem normSq_Gamma_half (t : ℝ) :
    Complex.normSq (Complex.Gamma (1 / 2 + t * I)) = Real.pi / Real.cosh (Real.pi * t) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + t * I)
  have hc : (1 : ℂ) - (1 / 2 + t * I) = (starRingEnd ℂ) (1 / 2 + t * I) := by
    apply Complex.ext <;> norm_num
  rw [hc, Complex.Gamma_conj, Complex.mul_conj] at h
  have hs : Complex.sin (Real.pi * (1 / 2 + t * I)) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + t * I) = ((Real.pi * t : ℝ) : ℂ) * I + Real.pi / 2 by
      push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hs] at h
  exact_mod_cast h

theorem cosh_sq_le_cosh_two (u : ℝ) : Real.cosh u ^ 2 ≤ Real.cosh (2 * u) := by
  rw [Real.cosh_two_mul]
  have := Real.cosh_sq u
  have h1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
  nlinarith

theorem norm_two_pi_cpow_le {w : ℂ} (hw : 0 ≤ w.re) : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hpi]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
  simp
  linarith

theorem norm_zeta_left (t : ℝ) :
    ‖riemannZeta (-1 / 2 + t * I)‖ ≤ 4 * Z3 * (1 / 2 + |t|) := by
  set w : ℂ := 3 / 2 - t * I with hw
  have hwre : w.re = 3 / 2 := by simp [hw]
  have hn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    rw [hwre] at this
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : w ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hwre] at this
    norm_num at this
  have hfe := riemannZeta_one_sub hn h1
  have e1 : 1 - w = -1 / 2 + t * I := by rw [hw]; ring
  rw [e1] at hfe
  rw [hfe]
  set u : ℂ := 1 / 2 + (-t : ℝ) * I with hu
  have hu0 : u ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hu] at this
  have hwu : w = u + 1 := by rw [hw, hu]; push_cast; ring
  have hG : Complex.Gamma w = u * Complex.Gamma u := by rw [hwu, Complex.Gamma_add_one u hu0]
  have hGu : ‖Complex.Gamma u‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
    rw [← Complex.normSq_eq_norm_sq, hu, normSq_Gamma_half, mul_neg, Real.cosh_neg]
  have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.cosh (Real.pi * t / 2) := by
    refine (norm_cos_le_cosh _).trans (le_of_eq ?_)
    have : (Real.pi * w / 2 : ℂ).im = -(Real.pi * t / 2) := by
      rw [hw]
      simp
      ring
    rw [this, Real.cosh_neg]
  have hch : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hkey : ‖Complex.Gamma u‖ * Real.cosh (Real.pi * t / 2) ≤ 2 := by
    have hsq : (‖Complex.Gamma u‖ * Real.cosh (Real.pi * t / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, hGu]
      have h2 := cosh_sq_le_cosh_two (Real.pi * t / 2)
      rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at h2
      have h3 : Real.pi / Real.cosh (Real.pi * t) * Real.cosh (Real.pi * t / 2) ^ 2 ≤
          Real.pi := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hch]
        exact mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      linarith [Real.pi_lt_four]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hun : ‖u‖ ≤ 1 / 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
    norm_num
  have hzw := norm_zeta_le_Z3 (w := w) (by rw [hwre])
  have hp := norm_two_pi_cpow_le (w := w) (by rw [hwre]; norm_num)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hG, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hZ := Z3_nonneg
  have hGn := norm_nonneg (Complex.Gamma u)
  have hcn := norm_nonneg (Complex.cos (Real.pi * w / 2))
  calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * (‖u‖ * ‖Complex.Gamma u‖) *
        ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
      ≤ 2 * 1 * (‖u‖ * ‖Complex.Gamma u‖) * Real.cosh (Real.pi * t / 2) * Z3 := by gcongr
    _ = 2 * ‖u‖ * (‖Complex.Gamma u‖ * Real.cosh (Real.pi * t / 2)) * Z3 := by ring
    _ ≤ 2 * (1 / 2 + |t|) * 2 * Z3 := by gcongr
    _ = 4 * Z3 * (1 / 2 + |t|) := by ring


theorem norm_zeta_strip {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by
  have hexp : 1 ≤ Real.exp (Real.pi * |s.im| / 2) := Real.one_le_exp (by positivity)
  have hs0 := norm_nonneg s
  rcases le_or_gt (1 / 2) s.re with hre | hre
  · have h := norm_zeta_le' (s := s) (by linarith) ht
    have hinv : 1 / s.re ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := h
      _ ≤ ‖s‖ * 3 := by gcongr; linarith
      _ ≤ 12 * (‖s‖ + 1) * 1 := by nlinarith
      _ ≤ 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by gcongr
  · set w : ℂ := 1 - s with hw
    have hwre : w.re = 1 - s.re := by simp [hw]
    have hwim : w.im = -s.im := by simp [hw]
    have hn : ∀ n : ℕ, w ≠ -n := by
      intro n h
      have := congrArg Complex.re h
      rw [hwre] at this
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hw1 : w ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      rw [hwim] at this
      simp at this
      rw [this, abs_zero] at ht
      linarith
    have hfe := riemannZeta_one_sub hn hw1
    rw [show 1 - w = s by rw [hw]; ring] at hfe
    rw [hfe]
    have hp := norm_two_pi_cpow_le (w := w) (by rw [hwre]; linarith)
    have hG : ‖Complex.Gamma w‖ ≤ 2 :=
      (norm_Gamma_le (by rw [hwre]; linarith)).trans
        (Gamma_le_two (by rw [hwre]; linarith) (by rw [hwre]; linarith))
    have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
      refine (norm_cos_le_cosh _).trans ((cosh_le_exp_abs _).trans (le_of_eq ?_))
      congr 1
      have e : ((Real.pi : ℂ) * w / 2).im = Real.pi * w.im / 2 := by simp
      rw [e, hwim, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      norm_num
    have hzw : ‖riemannZeta w‖ ≤ 3 * (‖s‖ + 1) := by
      have h := norm_zeta_le' (s := w) (by rw [hwre]; linarith) (by rw [hwim, abs_neg]; exact ht)
      have hwre0 : 0 < w.re := by rw [hwre]; linarith
      have hinv : 1 / w.re ≤ 2 := by rw [div_le_iff₀ hwre0, hwre]; linarith
      have hwn : ‖w‖ ≤ 1 + ‖s‖ := by
        rw [hw]
        exact (norm_sub_le _ _).trans (by simp)
      calc ‖riemannZeta w‖ ≤ ‖w‖ * (1 + 1 / w.re) := h
        _ ≤ (1 + ‖s‖) * 3 := by gcongr; linarith
        _ = 3 * (‖s‖ + 1) := by ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
          ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
        ≤ 2 * 1 * 2 * Real.exp (Real.pi * |s.im| / 2) * (3 * (‖s‖ + 1)) := by gcongr
      _ = 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by ring

theorem re_sq_aux (z : ℂ) (T μ : ℝ) :
    ((z - T * I) ^ 2 + (μ : ℂ) * z).re = z.re ^ 2 - (z.im - T) ^ 2 + μ * z.re := by
  simp [sq]

theorem zeta_growth_aux {T : ℝ} (hT : 20 ≤ T) {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2)
    (h3 : |s.im - T| ≤ 4) :
    ‖riemannZeta s‖ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 *
      Real.exp ((3 / 4 - s.re / 2) * Real.log T) := by
  have hT0 : 0 < T := by linarith
  set L := Real.log T with hL
  have hTL : Real.exp L = T := Real.exp_log hT0
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hZ := Z3_nonneg
  set K := 12 * Real.exp (9 / 4) * (Z3 + 1) with hK
  have hnF : ∀ z, ‖riemannZeta z * cexp ((z - T * I) ^ 2 + ((L / 2 : ℝ) : ℂ) * z)‖ =
      ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re) := by
    intro z
    rw [norm_mul, Complex.norm_exp, re_sq_aux]
  have hab : (-1 / 2 : ℝ) < 3 / 2 := by norm_num
  have hTT : T / 2 < 3 * T / 2 := by linarith
  set U : Set ℂ := Ioo (-1 / 2 : ℝ) (3 / 2) ×ℂ Ioo (T / 2) (3 * T / 2) with hU
  have hcl : closure U = Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Icc (T / 2) (3 * T / 2) := by
    rw [hU, closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hTT.ne]
  have hfr : frontier U = Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ {T / 2, 3 * T / 2} ∪
      {-1 / 2, 3 / 2} ×ℂ Icc (T / 2) (3 * T / 2) := by
    rw [hU, frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo hTT.ne, frontier_Ioo hTT,
      frontier_Ioo hab]
  have hbd : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + 2 * T)).subset ?_
    intro z hz
    rw [hU, mem_reProdIm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im z
    have hr : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hi : |z.im| ≤ 2 * T := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    linarith
  have hd : DiffContOnCl ℂ
      (fun z => riemannZeta z * cexp ((z - T * I) ^ 2 + ((L / 2 : ℝ) : ℂ) * z)) U := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    intro z hz
    rw [mem_reProdIm] at hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp at hz
      linarith [hz.2.1]
    apply DifferentiableAt.differentiableWithinAt
    exact (differentiableAt_riemannZeta hz1).mul (by fun_prop)
  have hK1 : 12 * Real.exp (9 / 4) ≤ K := by
    rw [hK]
    have := Real.exp_pos (9 / 4)
    nlinarith
  have hK2 : Z3 * Real.exp (9 / 4) ≤ K := by
    rw [hK]
    have := Real.exp_pos (9 / 4)
    nlinarith
  have hK3 : 8 * Z3 * Real.exp (1 / 4) ≤ K := by
    rw [hK]
    have h14 : Real.exp (1 / 4) ≤ Real.exp (9 / 4) := Real.exp_le_exp.mpr (by norm_num)
    have := Real.exp_pos (1 / 4)
    nlinarith
  have hbound : ∀ z ∈ frontier U,
      ‖riemannZeta z * cexp ((z - T * I) ^ 2 + ((L / 2 : ℝ) : ℂ) * z)‖ ≤
        K * Real.exp (3 / 4 * L) := by
    intro z hz
    rw [hfr] at hz
    rw [hnF]
    rcases hz with hz | hz
    · rw [mem_reProdIm] at hz
      obtain ⟨⟨hr1, hr2⟩, him⟩ := hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at him
      have himT : (z.im - T) ^ 2 = T ^ 2 / 4 := by
        rcases him with h | h <;> rw [h] <;> ring
      have him1 : T / 2 ≤ z.im ∧ z.im ≤ 3 * T / 2 := by
        rcases him with h | h <;> rw [h] <;> constructor <;> linarith
      have habs : |z.im| = z.im := abs_of_pos (by linarith)
      have hz1 : 1 ≤ |z.im| := by rw [habs]; linarith
      have hzeta := norm_zeta_strip hr1 hr2 hz1
      have hzn : ‖z‖ + 1 ≤ Real.exp (2 * T) := by
        have := Complex.norm_le_abs_re_add_abs_im z
        have hr : |z.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := Real.add_one_le_exp (2 * T)
        linarith
      have hexp1 : Real.exp (Real.pi * |z.im| / 2) ≤ Real.exp (3 * T) := by
        apply Real.exp_le_exp.mpr
        rw [habs]
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hEz : z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re ≤ 9 / 4 - T ^ 2 / 4 + 3 / 4 * L := by
        rw [himT]
        nlinarith
      have hz2 : ‖riemannZeta z‖ ≤ 12 * Real.exp (2 * T) * Real.exp (3 * T) := by
        calc ‖riemannZeta z‖ ≤ 12 * (‖z‖ + 1) * Real.exp (Real.pi * |z.im| / 2) := hzeta
          _ ≤ 12 * Real.exp (2 * T) * Real.exp (3 * T) := by gcongr
      have hneg : Real.exp (5 * T - T ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re)
          ≤ 12 * Real.exp (2 * T) * Real.exp (3 * T) *
              Real.exp (9 / 4 - T ^ 2 / 4 + 3 / 4 * L) := by gcongr
        _ = 12 * Real.exp (9 / 4) * Real.exp (3 / 4 * L) * Real.exp (5 * T - T ^ 2 / 4) := by
          rw [mul_assoc 12, ← Real.exp_add, mul_assoc 12, ← Real.exp_add, mul_assoc 12,
            mul_assoc 12, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        _ ≤ 12 * Real.exp (9 / 4) * Real.exp (3 / 4 * L) * 1 := by gcongr
        _ ≤ K * Real.exp (3 / 4 * L) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
    · rw [mem_reProdIm] at hz
      obtain ⟨hre, him1, him2⟩ := hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
      have habs : |z.im| = z.im := abs_of_pos (by linarith)
      rcases hre with h | h
      · have hzeq : z = -1 / 2 + z.im * I := by
          apply Complex.ext <;> simp [h]
        have hzeta : ‖riemannZeta z‖ ≤ 8 * Z3 * Real.exp L := by
          rw [hzeq]
          refine (norm_zeta_left z.im).trans ?_
          rw [habs, hTL]
          nlinarith
        have hEz : z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re ≤ 1 / 4 - L / 4 := by
          rw [h]
          nlinarith
        calc ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re)
            ≤ 8 * Z3 * Real.exp L * Real.exp (1 / 4 - L / 4) := by gcongr
          _ = 8 * Z3 * Real.exp (1 / 4) * Real.exp (3 / 4 * L) := by
            rw [mul_assoc (8 * Z3), ← Real.exp_add, mul_assoc (8 * Z3), ← Real.exp_add]
            congr 2
            ring
          _ ≤ K * Real.exp (3 / 4 * L) :=
            mul_le_mul_of_nonneg_right hK3 (Real.exp_pos _).le
      · have hzeta : ‖riemannZeta z‖ ≤ Z3 := norm_zeta_le_Z3 (by rw [h])
        have hEz : z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re ≤ 9 / 4 + 3 / 4 * L := by
          rw [h]
          nlinarith
        calc ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re)
            ≤ Z3 * Real.exp (9 / 4 + 3 / 4 * L) := by gcongr
          _ = Z3 * Real.exp (9 / 4) * Real.exp (3 / 4 * L) := by
            rw [Real.exp_add]
            ring
          _ ≤ K * Real.exp (3 / 4 * L) :=
            mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le
  have hsU : s ∈ closure U := by
    rw [hcl, mem_reProdIm]
    have := abs_le.mp h3
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd hbound hsU
  rw [hnF] at hmax
  have hEs : -(s.re ^ 2 - (s.im - T) ^ 2 + L / 2 * s.re) ≤ 16 - L / 2 * s.re := by
    have := abs_le.mp h3
    nlinarith
  calc ‖riemannZeta s‖ = ‖riemannZeta s‖ * Real.exp (s.re ^ 2 - (s.im - T) ^ 2 + L / 2 * s.re) *
        Real.exp (-(s.re ^ 2 - (s.im - T) ^ 2 + L / 2 * s.re)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ K * Real.exp (3 / 4 * L) * Real.exp (16 - L / 2 * s.re) := by gcongr
    _ = K * Real.exp (3 / 4 * L + (16 - L / 2 * s.re)) := by rw [mul_assoc, Real.exp_add]
    _ = K * Real.exp 16 * Real.exp ((3 / 4 - s.re / 2) * L) := by
        rw [mul_assoc K, ← Real.exp_add]
        congr 2
        ring


theorem factor_one {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U) {a : ℂ}
    (ha : a ∈ U) {m : ℕ} (hm : analyticOrderAt g a = m) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ (∀ z ∈ U, g z = (z - a) ^ m * h z) ∧ h a ≠ 0 ∧
      (∀ z ∈ U, z ≠ a → analyticOrderAt h z = analyticOrderAt g z) := by
  classical
  obtain ⟨h₀, hh₀, hh₀a, hev⟩ := ((hg a ha).analyticOrderAt_eq_natCast).mp hm
  set h : ℂ → ℂ := fun z => if z = a then h₀ a else g z / (z - a) ^ m with hdef
  have hne : ∀ z, z ≠ a → h z = g z / (z - a) ^ m := fun z hz => by simp [hdef, hz]
  have hha : h =ᶠ[𝓝 a] h₀ := by
    filter_upwards [hev] with z hz
    by_cases hza : z = a
    · subst hza
      simp [hdef]
    · rw [hne z hza, hz, smul_eq_mul,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hgeq : ∀ z ∈ U, g z = (z - a) ^ m * h z := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      rw [hev.self_of_nhds, smul_eq_mul]
      simp [hdef]
    · rw [hne z hza, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hloc : ∀ z, z ≠ a → h =ᶠ[𝓝 z] fun w => g w / (w - a) ^ m := by
    intro z hza
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hza)]
      with w hw
    exact hne w (Set.mem_compl_singleton_iff.mp hw)
  have han : AnalyticOnNhd ℂ h U := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      exact hh₀.congr hha.symm
    · have : AnalyticAt ℂ (fun w => g w / (w - a) ^ m) z :=
        (hg z hz).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hza))
      exact this.congr (hloc z hza).symm
  refine ⟨h, han, hgeq, by simpa [hdef] using hh₀a, ?_⟩
  intro z hz hza
  have hev2 : g =ᶠ[𝓝 z] (fun w => (w - a) ^ m) * h := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hgeq w hw
  rw [analyticOrderAt_congr hev2, analyticOrderAt_mul (by fun_prop) (han z hz)]
  have h0 : analyticOrderAt (fun w => (w - a) ^ m) z = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)).mpr (pow_ne_zero _ (sub_ne_zero.mpr hza))
  rw [h0, zero_add]

theorem factor_finset {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ U) (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      (∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z) ∧
      (∀ ρ ∈ Z, g ρ ≠ 0) ∧ (∀ z ∈ U, z ∉ Z → analyticOrderAt g z = analyticOrderAt f z) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨f, hf, fun z _ => by simp, fun ρ h => absurd h (Finset.notMem_empty ρ),
      fun z _ _ => rfl⟩
  | insert a Z haZ ih =>
    obtain ⟨g, hg, hfg, hgZ, hgord⟩ := ih (fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hfin ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZ a (Finset.mem_insert_self a Z)
    have hord : analyticOrderAt g a = (analyticOrderNatAt f a : ℕ∞) := by
      rw [hgord a haU haZ, Nat.cast_analyticOrderNatAt (hfin a (Finset.mem_insert_self a Z))]
    obtain ⟨h, hh, hgh, hha, hhord⟩ := factor_one hU hg haU hord
    refine ⟨h, hh, ?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.prod_insert haZ, hfg z hz, hgh z hz]
      ring
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · exact hha
      · intro h0
        apply hgZ ρ hρ
        rw [hgh ρ (hZ ρ (Finset.mem_insert_of_mem hρ)), h0, mul_zero]
    · intro z hz hzZ
      have hza : z ≠ a := fun h => hzZ (h ▸ Finset.mem_insert_self a Z)
      have hzZ' : z ∉ Z := fun h => hzZ (Finset.mem_insert_of_mem h)
      rw [hhord z hz hza, hgord z hz hzZ']

theorem logDeriv_prod_pow {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} (hz : ∀ ρ ∈ Z, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
  rw [logDeriv_prod (f := fun ρ w => (w - ρ) ^ m ρ)
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz ρ hρ))) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply, deriv_sub_const, deriv_id'']
  ring


theorem norm_prod_pow_ge {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ρ ∈ Z, δ ≤ ‖z - ρ‖) :
    δ ^ (∑ ρ ∈ Z, m ρ) ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ m ρ‖ := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun ρ _ => pow_nonneg hδ _) fun ρ hρ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ hδ (h ρ hρ) _

theorem norm_prod_pow_le {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} {δ : ℝ}
    (h : ∀ ρ ∈ Z, ‖z - ρ‖ ≤ δ) :
    ‖∏ ρ ∈ Z, (z - ρ) ^ m ρ‖ ≤ δ ^ (∑ ρ ∈ Z, m ρ) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun ρ _ => norm_nonneg _) fun ρ hρ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h ρ hρ) _

theorem landau {f : ℂ → ℂ} {c : ℂ} {M : ℝ} (hf : DifferentiableOn ℂ f (ball c 3))
    (hc : f c ≠ 0) (hM1 : 1 ≤ M) (hM : ∀ z ∈ closedBall c (5 / 2), ‖f z‖ ≤ M) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall c (19 / 8) ∧ f ρ = 0) ∧
      (∀ ρ ∈ Z, analyticOrderNatAt f ρ ≠ 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log (M / ‖f c‖) / Real.log (20 / 19) ∧
      ∀ z ∈ closedBall c (9 / 4), f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
          1184 * (Real.log (M / ‖f c‖) +
            Real.log (M / ‖f c‖) / Real.log (20 / 19) * Real.log 19 + 1) := by
  classical
  have hA : AnalyticOnNhd ℂ f (ball c 3) := hf.analyticOnNhd isOpen_ball
  have hcU : c ∈ ball c 3 := mem_ball_self (by norm_num)
  have hordc : analyticOrderAt f c ≠ ⊤ := by
    rw [(hA c hcU).analyticOrderAt_eq_zero.mpr hc]
    exact ENat.zero_ne_top
  have hfinord : ∀ z ∈ ball c 3, analyticOrderAt f z ≠ ⊤ := fun z hz =>
    hA.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c 3).isPreconnected hcU hz hordc
  have hsub1 : closedBall c (19 / 8) ⊆ ball c 3 := closedBall_subset_ball (by norm_num)
  have hsub2 : closedBall c (5 / 2) ⊆ ball c 3 := closedBall_subset_ball (by norm_num)
  have hA1 : AnalyticOnNhd ℂ f (closedBall c (19 / 8)) := hA.mono hsub1
  set D := MeromorphicOn.divisor f (closedBall c (19 / 8)) with hD
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  set Z := hfin.toFinset with hZ
  have hDval : ∀ ρ ∈ closedBall c (19 / 8), D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    intro ρ hρ
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA1 hρ,
      ← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρ))]
    simp
  have hZmem : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall c (19 / 8) ∧ f ρ = 0 := by
    intro ρ
    rw [hZ, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro h
      have hρ : ρ ∈ closedBall c (19 / 8) := by
        by_contra hn
        exact h (D.apply_eq_zero_of_notMem hn)
      refine ⟨hρ, ?_⟩
      by_contra hne
      apply h
      rw [hDval ρ hρ]
      have h0 : analyticOrderAt f ρ = 0 := (hA ρ (hsub1 hρ)).analyticOrderAt_eq_zero.mpr hne
      have h1 : analyticOrderNatAt f ρ = 0 := by simp [analyticOrderNatAt, h0]
      rw [h1]
      rfl
    · rintro ⟨hρ, h0⟩
      rw [hDval ρ hρ]
      have h2 : analyticOrderAt f ρ ≠ 0 := fun h =>
        ((hA ρ (hsub1 hρ)).analyticOrderAt_eq_zero.mp h) h0
      rw [← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρ))] at h2
      have h3 : analyticOrderNatAt f ρ ≠ 0 := by
        intro h
        apply h2
        rw [h]
        rfl
      exact_mod_cast h3
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 19 / 8) (R := 5 / 2) (M := M)
    (by norm_num) (by norm_num) hM1
    (by rw [abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)]; exact hA.mono hsub2) hc
    (fun z hz => hM z (sphere_subset_closedBall
      (by rwa [abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)] at hz)))
  rw [abs_of_pos (show (0 : ℝ) < 19 / 8 by norm_num),
    show (5 / 2 : ℝ) / (19 / 8) = 20 / 19 by norm_num] at hJ
  have hsumZ : (∑ᶠ u, D u) = ∑ u ∈ Z, D u :=
    finsum_eq_sum_of_support_subset _ (by simp [hZ])
  have hN : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤
      Real.log (M / ‖f c‖) / Real.log (20 / 19) := by
    have e : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) = ((∑ᶠ u, D u : ℤ) : ℝ) := by
      rw [hsumZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [hDval ρ ((hZmem ρ).mp hρ).1]
      push_cast
      rfl
    rw [e]
    exact hJ
  obtain ⟨g, hg, hfg, hgZ, -⟩ := factor_finset isOpen_ball hA Z
    (fun ρ hρ => hsub1 ((hZmem ρ).mp hρ).1) (fun ρ hρ => hfinord ρ (hsub1 ((hZmem ρ).mp hρ).1))
  set N : ℕ := ∑ ρ ∈ Z, analyticOrderNatAt f ρ with hNdef
  have hgne : ∀ z ∈ closedBall c (19 / 8), g z ≠ 0 := by
    intro z hz h0
    by_cases hzZ : z ∈ Z
    · exact hgZ z hzZ h0
    · exact hzZ ((hZmem z).mpr ⟨hz, by rw [hfg z (hsub1 hz), h0, mul_zero]⟩)
  have hρc : ∀ ρ ∈ Z, ‖ρ - c‖ ≤ 19 / 8 := fun ρ hρ => by
    have := ((hZmem ρ).mp hρ).1
    rwa [mem_closedBall, dist_eq_norm] at this
  have hPc : ‖∏ ρ ∈ Z, (c - ρ) ^ analyticOrderNatAt f ρ‖ ≤ (19 / 8) ^ N :=
    norm_prod_pow_le (analyticOrderNatAt f) fun ρ hρ => by rw [norm_sub_rev]; exact hρc ρ hρ
  have hPs : ∀ z ∈ sphere c (5 / 2),
      (1 / 8 : ℝ) ^ N ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ‖ := by
    intro z hz
    apply norm_prod_pow_ge (analyticOrderNatAt f) (by norm_num)
    intro ρ hρ
    have h1 : ‖z - c‖ = 5 / 2 := by rwa [mem_sphere, dist_eq_norm] at hz
    have h2 := norm_sub_norm_le (z - c) (ρ - c)
    rw [sub_sub_sub_cancel_right] at h2
    linarith [hρc ρ hρ]
  have hgc : ‖f c‖ ≤ (19 / 8) ^ N * ‖g c‖ := by
    rw [hfg c hcU, norm_mul]
    exact mul_le_mul_of_nonneg_right hPc (norm_nonneg _)
  have hgM : ∀ z ∈ closedBall c (5 / 2), ‖g z‖ ≤ M * 8 ^ N := by
    have hbd : Bornology.IsBounded (ball c (5 / 2)) := isBounded_ball
    have hd : DiffContOnCl ℂ g (ball c (5 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c (by norm_num)]
      exact (hg.mono hsub2).differentiableOn
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd ?_
      (by rwa [closure_ball c (by norm_num)])
    intro w hw
    rw [frontier_ball c (by norm_num)] at hw
    have hfw := hM w (sphere_subset_closedBall hw)
    have hP := hPs w hw
    rw [hfg w (hsub2 (sphere_subset_closedBall hw)), norm_mul] at hfw
    have h8 : (8 : ℝ) ^ N * (1 / 8 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hle := mul_le_mul_of_nonneg_right hP (norm_nonneg (g w))
    calc ‖g w‖ = (8 : ℝ) ^ N * ((1 / 8 : ℝ) ^ N * ‖g w‖) := by rw [← mul_assoc, h8, one_mul]
      _ ≤ (8 : ℝ) ^ N * M := by gcongr; linarith
      _ = M * 8 ^ N := by ring
  have hsub3 : ball c (19 / 8) ⊆ ball c 3 := ball_subset_ball (by norm_num)
  have hφd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c (19 / 8)) := by
    intro z hz
    have hgz : AnalyticAt ℂ g z := hg z (hsub3 hz)
    exact (hgz.deriv.differentiableAt.div hgz.differentiableAt
      (hgne z (ball_subset_closedBall hz))).differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hφd.isExactOn_ball
  have hconst : ∀ z ∈ ball c (19 / 8), g z * cexp (-Φ z) = g c * cexp (-Φ c) := by
    have hderiv : ∀ w ∈ ball c (19 / 8), HasDerivAt (fun w => g w * cexp (-Φ w)) 0 w := by
      intro w hw
      have hgw : HasDerivAt g (deriv g w) w := (hg w (hsub3 hw)).differentiableAt.hasDerivAt
      have hn : HasDerivAt (fun w => -Φ w) (-(deriv g w / g w)) w := (hΦ w hw).neg
      have h1 : HasDerivAt (fun w => g w * cexp (-Φ w))
          (deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w / g w))) w :=
        hgw.mul hn.cexp
      have hgw0 := hgne w (ball_subset_closedBall hw)
      have e : deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w / g w)) = 0 := by
        rw [div_eq_mul_inv]
        calc deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w * (g w)⁻¹))
            = deriv g w * cexp (-Φ w) * (1 - g w * (g w)⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hgw0, sub_self, mul_zero]
      rw [e] at h1
      exact h1
    intro z hz
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => g w * cexp (-Φ w)) (C := 0)
      (fun w hw => (hderiv w hw).differentiableAt)
      (fun w hw => by rw [(hderiv w hw).deriv, norm_zero]) (convex_ball c (19 / 8))
      (mem_ball_self (by norm_num)) hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  have hgz : ∀ z ∈ ball c (19 / 8), ‖g z‖ = ‖g c‖ * Real.exp ((Φ z - Φ c).re) := by
    intro z hz
    have h := hconst z hz
    have e2 : g z = g c * cexp (Φ z - Φ c) := by
      have e : g z = g z * cexp (-Φ z) * cexp (Φ z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      rw [e, h, mul_assoc, ← Complex.exp_add, neg_add_eq_sub]
    rw [e2, norm_mul, Complex.norm_exp]
  set ℓ := Real.log (M / ‖f c‖) with hℓ
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hMfc : ‖f c‖ ≤ M := hM c (mem_closedBall_self (by norm_num))
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hfc0]; linarith)
  have hl19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  set A : ℝ := ℓ + N * Real.log 19 + 1 with hAdef
  have hApos : 0 < A := by positivity
  have hRe : ∀ z ∈ ball c (19 / 8), (Φ z - Φ c).re ≤ A := by
    intro z hz
    have h1 := hgz z hz
    have h2 := hgM z (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))
    have h3 : ‖f c‖ * Real.exp ((Φ z - Φ c).re) ≤ M * 19 ^ N := by
      calc ‖f c‖ * Real.exp ((Φ z - Φ c).re)
          ≤ (19 / 8) ^ N * ‖g c‖ * Real.exp ((Φ z - Φ c).re) := by gcongr
        _ = (19 / 8) ^ N * ‖g z‖ := by rw [h1]; ring
        _ ≤ (19 / 8) ^ N * (M * 8 ^ N) := by gcongr
        _ = M * ((19 / 8) * 8) ^ N := by rw [mul_pow]; ring
        _ = M * 19 ^ N := by norm_num
    have h4 : Real.exp ((Φ z - Φ c).re) ≤ M / ‖f c‖ * 19 ^ N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hfc0]
      linarith
    have h5 : (Φ z - Φ c).re ≤ Real.log (M / ‖f c‖ * 19 ^ N) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact h4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
    linarith
  have hBC : ∀ w : ℂ, ‖w‖ ≤ 37 / 16 → ‖Φ (c + w) - Φ c‖ ≤ 74 * A := by
    intro w hw
    have hmem : ∀ u ∈ ball (0 : ℂ) (19 / 8), c + u ∈ ball c (19 / 8) := by
      intro u hu
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [mem_ball_zero_iff] at hu
    have hd : DifferentiableOn ℂ (fun w => Φ (c + w) - Φ c) (ball 0 (19 / 8)) := by
      intro u hu
      have h1 : DifferentiableAt ℂ (fun w => c + w) u := by fun_prop
      exact (((hΦ (c + u) (hmem u hu)).differentiableAt.comp u h1).sub_const _
        ).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => Φ (c + w) - Φ c) (ball 0 (19 / 8)) {z | z.re ≤ A} :=
      fun u hu => hRe (c + u) (hmem u hu)
    have hw' : w ∈ ball (0 : ℂ) (19 / 8) := by rw [mem_ball_zero_iff]; linarith
    have hbc := Complex.borelCaratheodory_zero hApos hd hmaps (by norm_num) hw' (by simp)
    have hden : 1 / 16 ≤ 19 / 8 - ‖w‖ := by linarith
    calc ‖Φ (c + w) - Φ c‖ ≤ 2 * A * ‖w‖ / (19 / 8 - ‖w‖) := hbc
      _ ≤ 2 * A * (37 / 16) / (1 / 16) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
      _ = 74 * A := by ring
  have hderivbound : ∀ z ∈ closedBall c (9 / 4), ‖deriv g z / g z‖ ≤ 1184 * A := by
    intro z hz
    have hzc : ‖z - c‖ ≤ 9 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hball : closedBall z (1 / 16) ⊆ ball c (19 / 8) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ < 19 / 8 := by linarith
    have hd : DiffContOnCl ℂ (fun w => Φ w - Φ c) (ball z (1 / 16)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z (by norm_num)]
      intro w hw
      exact ((hΦ w (hball hw)).differentiableAt.sub_const _).differentiableWithinAt
    have hC : ∀ w ∈ sphere z (1 / 16), ‖Φ w - Φ c‖ ≤ 74 * A := by
      intro w hw
      have hw' : ‖w - c‖ ≤ 37 / 16 := by
        rw [mem_sphere, dist_eq_norm] at hw
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
          _ ≤ 37 / 16 := by linarith
      have := hBC (w - c) hw'
      rwa [add_sub_cancel] at this
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hC
    have hder : deriv (fun w => Φ w - Φ c) z = deriv g z / g z := by
      rw [deriv_sub_const]
      exact (hΦ z (hball (mem_closedBall_self (by norm_num)))).deriv
    rw [hder] at h
    calc ‖deriv g z / g z‖ ≤ 74 * A / (1 / 16) := h
      _ = 1184 * A := by ring
  have hZord : ∀ ρ ∈ Z, analyticOrderNatAt f ρ ≠ 0 := by
    intro ρ hρ
    obtain ⟨hρb, h0⟩ := (hZmem ρ).mp hρ
    have h2 : analyticOrderAt f ρ ≠ 0 := fun h =>
      ((hA ρ (hsub1 hρb)).analyticOrderAt_eq_zero.mp h) h0
    rw [← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρb))] at h2
    intro h
    apply h2
    rw [h]
    rfl
  refine ⟨Z, hZmem, hZord, hN, ?_⟩
  intro z hz hfz
  have hzU : z ∈ ball c 3 := hsub1 (closedBall_subset_closedBall (by norm_num) hz)
  have hfeq := hfg z hzU
  have hPz : (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 := fun h =>
    hfz (by rw [hfeq, h, zero_mul])
  have hgz0 : g z ≠ 0 := fun h => hfz (by rw [hfeq, h, mul_zero])
  have hzρ : ∀ ρ ∈ Z, z ≠ ρ := fun ρ hρ hzρ => hfz (hzρ ▸ ((hZmem ρ).mp hρ).2)
  have hev : f =ᶠ[𝓝 z] fun w => (∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) * g w := by
    filter_upwards [isOpen_ball.mem_nhds hzU] with w hw
    exact hfg w hw
  have hlog : logDeriv f z =
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + deriv g z / g z := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_mul (f := fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) z hPz hgz0
        (by fun_prop) ((hg z hzU).differentiableAt),
      logDeriv_prod_pow (analyticOrderNatAt f) hzρ, logDeriv_apply]
  rw [hlog, add_sub_cancel_left]
  refine (hderivbound z hz).trans ?_
  have hNl : (N : ℝ) ≤ ℓ / Real.log (20 / 19) := by
    have e : (N : ℝ) = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) := by
      rw [hNdef]
      push_cast
      rfl
    rw [e]
    exact hN
  have h1 : (N : ℝ) * Real.log 19 ≤ ℓ / Real.log (20 / 19) * Real.log 19 :=
    mul_le_mul_of_nonneg_right hNl hl19
  rw [hAdef]
  linarith


theorem zeta_norm_ge (t : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  have hsq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) =
        fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
      funext n
      push_cast
      ring
    have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
    rw [e2, e1] at h
    exact h
  have hsub : ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
    have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤
        1 / ((n : ℝ) + 2) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    exact tsum_of_norm_bounded hsq hb
  have h1 : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := by
    calc ‖(1 : ℂ)‖ = ‖riemannZeta (2 + t * I) - (riemannZeta (2 + t * I) - 1)‖ := by ring_nf
      _ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := norm_sub_le _ _
  rw [norm_one] at h1
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

noncomputable def KA : ℝ := 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 + Z3

theorem KA_ge : 12 ≤ KA := by
  have hZ := Z3_nonneg
  have h1 : 1 ≤ Real.exp (9 / 4) := Real.one_le_exp (by norm_num)
  have h2 : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
  have h3 : 1 ≤ Real.exp (9 / 4) * (Z3 + 1) := by nlinarith
  have h4 : 1 ≤ Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 := by nlinarith
  unfold KA
  nlinarith

theorem zeta_bound_lin {T : ℝ} (hT : 20 ≤ T) {s : ℂ} (h1 : -1 / 2 ≤ s.re)
    (h3 : |s.im - T| ≤ 4) : ‖riemannZeta s‖ ≤ KA * T := by
  have hZ := Z3_nonneg
  have hT1 : 1 ≤ T := by linarith
  have hpos : 0 ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 := by positivity
  rcases le_or_gt s.re (3 / 2) with h2 | h2
  · have h := zeta_growth_aux hT h1 h2 h3
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    have he : Real.exp ((3 / 4 - s.re / 2) * Real.log T) ≤ T := by
      calc Real.exp ((3 / 4 - s.re / 2) * Real.log T) ≤ Real.exp (Real.log T) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_nonneg (show 0 ≤ 1 - (3 / 4 - s.re / 2) by linarith) hL0]
        _ = T := Real.exp_log (by linarith)
    calc ‖riemannZeta s‖ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 *
          Real.exp ((3 / 4 - s.re / 2) * Real.log T) := h
      _ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 * T := by gcongr
      _ ≤ KA * T := by unfold KA; nlinarith
  · have h := norm_zeta_le_Z3 h2.le
    calc ‖riemannZeta s‖ ≤ Z3 := h
      _ ≤ Z3 * T := by nlinarith
      _ ≤ KA * T := by unfold KA; nlinarith


end LandauPart

end OMA.P386777

namespace OMA.P386777.Hardy
-- Source: proofs/DirichletDivisorProblem.divisor_error_hardy.lean on lefttosolve2/open-math-agents (via LTS Wiki
-- 16059 `norm_Gamma_ge`); ported there by @senamakel from ChironTheCentaur/rh-lab-divisor-problem
-- (HardyOmegaFC, original author Sky, GitHub ChironTheCentaur, Apache-2.0). Copied unchanged.
section

/-!
# Heat-flow D4d-2: an explicit vertical Stirling bound, uniform in the real part

HB (arXiv:2610.12803, main.tex:300-319, eq. (vertical-stirling)): for `v₀ = |Im z| > 1`,

  `Γ(z) = exp((z − 1/2) Log z − z + ½ log(2π) + θ(z))`,   `|θ(z)| < 1/(12(v₀ − 1))`,

uniformly in `Re z`, including its unbounded negative tail. HB get `θ` from fourth-order Euler-Maclaurin
on `Re z > 0` and continue it analytically. Here no continuation is needed:

* `θ(z) := 1/(12z) + Σ_{k≥0} h(z+k)`, where `g(w) = (w + 1/2)(Log(w+1) − Log w) − 1` (Gudermann's term)
  and `h(w) = g(w) − (1/(12w) − 1/(12(w+1))) = −(1/3) ∫₀¹ B₃(u)/(w+u)³ du` (`hT_eq_integral`, by an explicit
  antiderivative), so `θ = Σ g(z+k)` (third-order Euler-Maclaurin, one interval at a time).
* `|B₃| ≤ 1/16` on `[0,1]` and `∫ ((a+u)² + v²)^{−3/2} du` telescopes through `φ_v(s) = s/(v²√(s²+v²))`, so
  `‖θ(z)‖ ≤ 1/(12|v|) + 1/(24v²)` for every `z` with `v = Im z ≠ 0` (`norm_theta_le`), which is
  `< 1/(12(|v| − 1))` once `|v| > 1` (`norm_theta_lt`, HB's displayed bound).
* `Γ(z) = exp(...)` (`Gamma_eq_exp`) for every `z` off the real axis: summation by parts turns Euler's limit
  `Γ(z) = lim n^z n!/∏_{j≤n}(z+j)` (Mathlib `GammaSeq_tendsto_Gamma`) into the partial sums of `θ`, plus
  `log n! − (n+1/2) log n + n → ½ log(2π)` (Mathlib's Stirling) and `(z+n+1/2)(Log(z+n) − log n) → z`.

HB's intermediate display `|θ| ≤ 1/(12v₀) + (1/360 + π/240)/v₀³` (fourth order) is NOT proved here; only the
conclusion `|θ| < 1/(12(v₀ − 1))` that HB carry forward, and the weaker-by-one-order `1/(12|v|) + 1/(24v²)`.
`θ` here is a function (not just an existential), equal to HB's `θ` on the upper half-plane by uniqueness of
the continued `log Γ` branch, but that identification is not stated. `vertical_stirling` is HB's statement.

No hypotheses. Imports Mathlib only.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real Nat

namespace HardyOmegaFC.Vendor.Stirling

/-- The third Bernoulli polynomial `B₃(u) = u³ − 3u²/2 + u/2`. -/
noncomputable def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

/-- Gudermann's term `g(w) = (w + 1/2)(Log(w+1) − Log w) − 1`. -/
noncomputable def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1

/-- `g(w)` minus its telescoping main part `1/(12w) − 1/(12(w+1))`. -/
noncomputable def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 := slitPlane_ne_zero (slit hw u)

/-- An antiderivative of `B₃(u)/(w+u)³` in `t = u`. -/
noncomputable def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

/-- `φ_v(s) = s / (v² √(s² + v²))`, an antiderivative of `(s² + v²)^{-3/2}`. -/
noncomputable def phi (v s : ℝ) : ℝ := s / (v ^ 2 * √(s ^ 2 + v ^ 2))

lemma hasDerivAt_phi {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (phi v) (1 / ((s ^ 2 + v ^ 2) * √(s ^ 2 + v ^ 2))) s := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
  have H := (hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v ^ 2))
    (by positivity)
  have hsq := Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [hsq]; ring
  all_goals simp [phi]

lemma abs_phi_le {v : ℝ} (hv : v ≠ 0) (s : ℝ) : |phi v s| ≤ 1 / v ^ 2 := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hv2 : 0 < v ^ 2 := by positivity
  have habs : |s| ≤ √(s ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi, abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * √(s ^ 2 + v ^ 2)), div_le_div_iff₀
    (by positivity) hv2]
  nlinarith

lemma norm_integrand_le {w : ℂ} (hw : w.im ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
      * √((w.re + u) ^ 2 + w.im ^ 2))) := by
  have hq : 0 < (w.re + u) ^ 2 + w.im ^ 2 := by positivity
  have hn : ‖w + (u : ℂ)‖ = √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcube : ‖w + (u : ℂ)‖ ^ 3 = ((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [hn, pow_succ, Real.sq_sqrt hq.le]
  rw [norm_div, norm_pow, hcube, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact abs_B3_le hu.1 hu.2

/-- The per-term bound `‖h(w)‖ ≤ (φ_v(a+1) − φ_v(a))/48`, `a = Re w`, `v = Im w`. -/
lemma norm_hT_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖hT w‖ ≤ 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
  rw [hT_eq_integral hw, norm_mul]
  have hb : ∀ u : ℝ, 0 < (w.re + u) ^ 2 + w.im ^ 2 := fun u => by positivity
  have hcont : Continuous fun u : ℝ => 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
    have := hb u; positivity
  have hI : ∫ u in (0 : ℝ)..1, 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2))
      = phi w.im (w.re + 1) - phi w.im w.re := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u => phi w.im (w.re + u))
      (fun u _ => ((hasDerivAt_phi hw (w.re + u)).comp u ((hasDerivAt_id u).const_add w.re)).congr_deriv
        (by simp)) (hcont.intervalIntegrable _ _)]
    simp
  calc ‖-(1 / 3 : ℂ)‖ * ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖
      ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ := by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
          * √((w.re + u) ^ 2 + w.im ^ 2))) := by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_integrand hw).norm.intervalIntegrable _ _)
          ((hcont.const_mul _).intervalIntegrable _ _) (fun u hu => norm_integrand_le hw hu)
    _ = 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
        rw [intervalIntegral.integral_const_mul, hI]; ring

lemma norm_hT_add_le {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖hT (z + k)‖ ≤ 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) := by
  have hw : (z + k).im ≠ 0 := by simpa using hz
  have := norm_hT_le hw
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
  push_cast; convert this using 3; ring_nf

lemma sum_norm_hT_le {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) := by
  calc ∑ k ∈ Finset.range n, ‖hT (z + k)‖
      ≤ ∑ k ∈ Finset.range n, 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) :=
        Finset.sum_le_sum fun k _ => norm_hT_add_le hz k
    _ = 1 / 48 * (phi z.im (z.re + n) - phi z.im (z.re + (0 : ℕ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => phi z.im (z.re + k))]
    _ ≤ 1 / 48 * (1 / z.im ^ 2 + 1 / z.im ^ 2) := by
        have h1 := abs_phi_le hz (z.re + n)
        have h2 := abs_phi_le hz (z.re + (0 : ℕ))
        rw [abs_le] at h1 h2
        gcongr; linarith
    _ = 1 / (24 * z.im ^ 2) := by
        have : z.im ^ 2 ≠ 0 := by positivity
        field_simp; ring

lemma summable_hT {z : ℂ} (hz : z.im ≠ 0) : Summable fun k : ℕ => hT (z + k) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

lemma norm_tsum_hT_le {z : ℂ} (hz : z.im ≠ 0) : ‖∑' k : ℕ, hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

/-- The Stirling remainder `θ(z) = 1/(12z) + Σ_{k≥0} h(z+k)` (equal to Gudermann's series `Σ g(z+k)`). -/
noncomputable def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

/-- Explicit bound, every real part: `‖θ(z)‖ ≤ 1/(12|Im z|) + 1/(24 (Im z)²)`. -/
theorem norm_theta_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (24 * z.im ^ 2) := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_hT_le hz))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z

/-- HB main.tex (eq:vertical-stirling): `‖θ(z)‖ < 1/(12(v₀ − 1))` for `v₀ = |Im z| > 1`. -/
theorem norm_theta_lt {z : ℂ} (hz : 1 < |z.im|) : ‖theta z‖ < 1 / (12 * (|z.im| - 1)) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  refine (norm_theta_le hz0).trans_lt ?_
  set v := |z.im| with hv
  have hsq : z.im ^ 2 = v ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hv1 : 0 < v - 1 := by linarith
  have hv0 : 0 < v := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hv0 hv1, mul_pos (mul_pos hv0 hv0) hv1]

/-! ### `Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ(z))` from Euler's limit -/

/-- Summation by parts: `Σ_{j≤n} Log(z+j) = (z+n+1/2) Log(z+n) − (z−1/2) Log z − n − Σ_{k<n} g(z+k)`. -/
lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (n ! : ℕ) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

/-- `log n! − (n + 1/2) log n + n → log(2π)/2` (Mathlib's Stirling). -/
lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * π) / 2)) := by
  have h := ((Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √π + 1 / 2 * Real.log 2 = Real.log (2 * π) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- `(z + n + 1/2)(Log(z+n) − log n) → z`. -/
lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz n
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

/-- The partial Gudermann sums converge to `θ(z)`. -/
lemma tendsto_sum_gT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := ((hf.const_sub (1 / (12 * z))).add hS)
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ))) - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ))))
      + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- **Stirling's formula with the Gudermann remainder**, valid for every `z` off the real axis:
`Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ(z))`. -/
theorem Gamma_eq_exp {z : ℂ} (hz : z.im ≠ 0) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring

/-- HB arXiv:2610.12803 main.tex:300-319, eq. (vertical-stirling), in the form it is used: for
`v₀ = |Im z| > 1` and every real part, `Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ)` with
`|θ| < 1/(12(v₀ − 1))`. -/
theorem vertical_stirling {z : ℂ} (hz : 1 < |z.im|) :
    ∃ θ : ℂ, ‖θ‖ < 1 / (12 * (|z.im| - 1)) ∧
      Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + θ) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  exact ⟨theta z, norm_theta_lt hz, Gamma_eq_exp hz0⟩

end HardyOmegaFC.Vendor.Stirling

end
section

/-!
# Hardy Ω, rung D2: the functional-equation factor `χ` is large left of the critical line

With Mathlib's functional equation `riemannZeta_one_sub` (applied at `1 − s`),

  `ζ(s) = χ(s) ζ(1 − s)`,   `χ(s) = 2 (2π)^{s−1} Γ(1 − s) cos(π(1 − s)/2)`,

and for `0 ≤ σ = Re s ≤ 1/2`, `|t| = |Im s| ≥ 2`:

  `‖χ(s)‖ ≥ |t|^{1/2−σ} / (4π e²)`                                   (`norm_chi_ge`),

so `‖ζ(s)‖ ≥ |t|^{1/2−σ}/(4π e²) · ‖ζ(1 − s)‖` (`norm_zeta_ge`) and, in the shape rung D4 integrates,
`‖ζ(s)²/s‖² ≥ |t|^{−4σ} / (2 (4π e²)⁴) · ‖ζ(1 − s)‖⁴` (`norm_zeta_sq_div_sq_ge`); at `σ = 1/4 + ε` the
exponent is `−1 − 4ε`.

Pieces: `‖Γ(x + iy)‖ ≥ e^{−2} |y|^{x−1/2} e^{−π|y|/2}` for `x ∈ [1/2, 1]`, `|y| ≥ 2` from the vendored explicit
vertical Stirling formula (`HardyOmegaFC.Vendor.Stirling.vertical_stirling`, remainder `< 1/(12(|y| − 1))`), using
only `|y · arg z| ≤ |y| π/2` (so no case split on the sign of `y`); `‖cos w‖ ≥ (e^{|Im w|} − 1)/2` by the reverse
triangle inequality; `‖(2π)^{s−1}‖ = (2π)^{σ−1} ≥ 1/(2π)`. Constants are not sharp. No hypotheses beyond the
stated ranges; Mathlib plus the vendored file only.
-/

open Complex
open scoped Real

namespace DirichletDivisorProblem.HardyD2

/-- The functional-equation factor in Mathlib's normalisation: `ζ(s) = χ(s) ζ(1 − s)` (`zeta_eq_chi_mul`). -/
noncomputable def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Gamma (1 - s) * cos (π * (1 - s) / 2)

/-- `ζ(s) = χ(s) ζ(1 − s)` off the real axis (Mathlib `riemannZeta_one_sub` at `1 − s`). -/
theorem zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this, chi, neg_sub]

/-- Lower bound for `Γ` on vertical lines, real part in `[1/2, 1]`, from the explicit vertical Stirling formula. -/
theorem norm_Gamma_ge {z : ℂ} (hx0 : 1 / 2 ≤ z.re) (hx1 : z.re ≤ 1) (hy : 2 ≤ |z.im|) :
    Real.exp (-2) * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π * |z.im| / 2)) ≤ ‖Gamma z‖ := by
  obtain ⟨θ, hθ, hG⟩ := HardyOmegaFC.Vendor.Stirling.vertical_stirling (z := z) (by linarith)
  have hy0 : 0 < |z.im| := by linarith
  rw [hG, Complex.norm_exp]
  have hre : ((z - 1 / 2) * log z - z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) + θ).re
      = (z.re - 1 / 2) * Real.log ‖z‖ - z.im * arg z - z.re + Real.log (2 * π) / 2 + θ.re := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im]
  rw [hre, Real.rpow_def_of_pos hy0, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- the four estimates
  have hlog : Real.log |z.im| ≤ Real.log ‖z‖ :=
    Real.log_le_log hy0 (Complex.abs_im_le_norm z)
  have harg : z.im * arg z ≤ |z.im| * (π / 2) := by
    have h1 : |arg z| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
    calc z.im * arg z ≤ |z.im * arg z| := le_abs_self _
      _ = |z.im| * |arg z| := abs_mul _ _
      _ ≤ |z.im| * (π / 2) := by gcongr
  have hc : 0 ≤ Real.log (2 * π) / 2 := by
    have : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg this
    linarith
  have hθre : -(1 / 12 : ℝ) ≤ θ.re := by
    have h1 : -‖θ‖ ≤ θ.re := by
      have := Complex.abs_re_le_norm θ
      have := neg_abs_le θ.re
      linarith
    have h2 : 1 / (12 * (|z.im| - 1)) ≤ 1 / 12 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have hmul : (z.re - 1 / 2) * Real.log |z.im| ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  nlinarith

/-- `‖cos w‖ ≥ (e^{|Im w|} − 1)/2`. -/
theorem norm_cos_ge (w : ℂ) : (Real.exp |w.im| - 1) / 2 ≤ ‖cos w‖ := by
  have hcos : cos w = (cexp (w * I) + cexp (-w * I)) / 2 := Complex.cos.eq_1 w
  have ha : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have hb : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  rw [hcos, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h]
    have : ‖cexp (-w * I)‖ - ‖cexp (w * I)‖ ≤ ‖cexp (w * I) + cexp (-w * I)‖ := by
      have := norm_sub_le (cexp (w * I) + cexp (-w * I)) (cexp (w * I))
      simp only [add_sub_cancel_left] at this
      linarith
    have : Real.exp (-w.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [ha, hb] at *
    linarith
  · rw [abs_of_nonpos h]
    have : ‖cexp (w * I)‖ - ‖cexp (-w * I)‖ ≤ ‖cexp (w * I) + cexp (-w * I)‖ := by
      have := norm_sub_le (cexp (w * I) + cexp (-w * I)) (cexp (-w * I))
      simp only [add_sub_cancel_right] at this
      linarith
    have : Real.exp w.im ≤ 1 := Real.exp_le_one_iff.mpr h
    rw [ha, hb] at *
    linarith

/-- The constant of D2: `K = 4π e²`. -/
noncomputable def K : ℝ := 4 * π * Real.exp 2

lemma K_pos : 0 < K := by unfold K; positivity

/-- **D2.** For `0 ≤ σ ≤ 1/2` and `|t| ≥ 2`: `‖χ(σ + it)‖ ≥ |t|^{1/2−σ} / (4π e²)`. -/
theorem norm_chi_ge {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K ≤ ‖chi s‖ := by
  have ht0 : 0 < |s.im| := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  -- the power of `2π`
  have hpow : 1 / π ≤ 2 * ‖((2 * π : ℝ) : ℂ) ^ (s - 1)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h2π]
    have : (2 * π) ^ (-1 : ℝ) ≤ (2 * π) ^ (s - 1).re := by
      apply Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three])
      simp; linarith
    rw [Real.rpow_neg_one] at this
    have hπ : 0 < π := Real.pi_pos
    calc 1 / π = 2 * (2 * π)⁻¹ := by field_simp
      _ ≤ _ := by linarith
  -- Gamma
  have hG := norm_Gamma_ge (z := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simpa [abs_neg] using ht)
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg] at hG
  -- cos
  have hC := norm_cos_ge (π * (1 - s) / 2)
  have him : (π * (1 - s) / 2 : ℂ).im = -(π * s.im / 2) := by simp; ring
  rw [him, abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two] at hC
  have hE : 2 ≤ Real.exp (π * |s.im| / 2) := by
    have := Real.add_one_le_exp (π * |s.im| / 2)
    nlinarith [Real.pi_gt_three]
  have hC' : Real.exp (π * |s.im| / 2) / 4 ≤ ‖cos (π * (1 - s) / 2)‖ := by linarith
  -- assemble
  have hnorm : ‖chi s‖ = 2 * ‖((2 * π : ℝ) : ℂ) ^ (s - 1)‖ * ‖Gamma (1 - s)‖
      * ‖cos (π * (1 - s) / 2)‖ := by
    simp only [chi, norm_mul, Complex.norm_ofNat]
    push_cast
    ring
  rw [hnorm]
  have hrp : 0 ≤ |s.im| ^ (1 - s.re - 1 / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hexp : Real.exp (-(π * |s.im| / 2)) * Real.exp (π * |s.im| / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have he : (1 - s.re - 1 / 2) = 1 / 2 - s.re := by ring
  rw [he] at hG hrp
  calc |s.im| ^ (1 / 2 - s.re) / K
      = 1 / π * (Real.exp (-2) * |s.im| ^ (1 / 2 - s.re) * Real.exp (-(π * |s.im| / 2)))
          * (Real.exp (π * |s.im| / 2) / 4) := by
        unfold K
        have hπ : 0 < π := Real.pi_pos
        rw [Real.exp_neg]
        field_simp
        rw [← Real.exp_add]
        simp
    _ ≤ _ := by
        gcongr

/-- **D2, zeta form.** For `0 ≤ σ ≤ 1/2` and `|t| ≥ 2`: `‖ζ(s)‖ ≥ |t|^{1/2−σ}/(4π e²) · ‖ζ(1 − s)‖`. -/
theorem norm_zeta_ge {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K * ‖riemannZeta (1 - s)‖ ≤ ‖riemannZeta s‖ := by
  have hs : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  rw [zeta_eq_chi_mul hs, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_chi_ge hσ0 hσ1 ht) (norm_nonneg _)

end DirichletDivisorProblem.HardyD2

end

end OMA.P386777.Hardy

namespace OMA.P386777.E940
open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder
-- Source: proofs/Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1.lean on lefttosolve2/open-math-agents
-- (via LTS Wiki 189798 `E940.Siegel.riemannZeta_neg_of_Ioo`). Copied unchanged.
/-- Mean value bound on `((n+1):ℂ)^(-s) - ((n+2):ℂ)^(-s)`. -/
lemma norm_cpow_neg_sub_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hsne : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdiff : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have h1 := hasDerivAt_ofReal_cpow_const (x := t) htpos.ne' (r := -s) hsne
    simpa [f, mul_comm] using h1
  have hbound : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re, neg_re, one_re]
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
    (Set.left_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
  have h1 : f (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [f]
  have h2 : f (n + 2 : ℝ) = ((n + 2 : ℕ) : ℂ) ^ (-s) := by simp [f]
  rw [h1, h2] at hmvt
  have hdist : ‖(n + 1 : ℝ) - (n + 2 : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n + 2 : ℝ) = -1 by ring, norm_neg, norm_one]
  rw [hdist, mul_one] at hmvt
  exact hmvt

/-- Helper: `∑ (n + 1 : ℝ)^(-p)` is summable for `p > 1`. -/
lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

lemma riemannZeta_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ)).re < 0 := by
  let Φ : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
  have hsumΦ : ∑ j : ZMod 2, Φ j = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ : Differentiable ℂ (ZMod.LFunction Φ) := fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel : ∀ s : ℂ, 1 < s.re → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs, ← LSeries_one_eq_riemannZeta hs]
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun k : ℕ => Φ k) s n =
        LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, Φ]
        by_cases h2 : 2 ∣ n
        · have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2, hz]; ring
        · have hz : (n : ZMod 2) ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2, hz]
    have heven_sum : ∑' n : ℕ, (if 2 ∣ n then LSeries.term 1 s n else 0) =
        (2 : ℂ) ^ (-s) * LSeries 1 s := by
      have heq : (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
          ∑' m : ℕ, LSeries.term 1 s (2 * m) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_cases h2 : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2
            have hm : LSeries.term 1 s (2 * m) ≠ 0 := by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m, hm⟩, rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq, LSeries, ← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
        have hcpow : ((2 : ℂ) * (m : ℂ)) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
          have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (m : ℝ)) (by norm_num) (by positivity) (r := s)
          simpa using this
        rw [hcpow, cpow_neg]
        ring
    have hsum_if : Summable (fun n : ℕ => if 2 ∣ n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries, show (fun n => LSeries.term (fun k : ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2), tsum_mul_left, heven_sum]
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), cpow_one]
    rw [h2pow, LSeries]; ring
  have hrel_all : ∀ s : ℂ, s ≠ 1 → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    let U : Set ℂ := {s : ℂ | s ≠ 1}
    have hUopen : IsOpen U := isOpen_ne
    have hUconn : IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hAn1 : AnalyticOnNhd ℂ (ZMod.LFunction Φ) U := hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2 : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2 : ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn : Set.EqOn (ZMod.LFunction Φ) (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2 : ℂ) ≠ 1 by norm_num) ?_
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos : (ZMod.LFunction Φ (x : ℂ)).im = 0 ∧ 0 < (ZMod.LFunction Φ (x : ℂ)).re := by
    let g : ℂ → ℂ := fun z => ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hterm_b : ∀ (m : ℕ) (z : ℂ), 0 < z.re →
        ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
          ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := fun m z hz => by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_cpow_neg_sub_le (2 * m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m ∈ Finset.range N,
        (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))) g atTop V := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ := z₀.re
      have hδ : 0 < δ := hKV hz₀K
      have hMsum : Summable (fun m : ℕ => ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖
          ≤ ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1))) := by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m + 1 : ℝ) ^ (-(z.re + 1)))
                ≤ ((2 * m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
                    (by have hle : z₀.re ≤ z.re := hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg : DifferentiableOn ℂ g V := by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 1 : ℕ) : ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 2 : ℕ) : ℂ)).re))).differentiableWithinAt
    have heq_gt : ∀ z : ℂ, 1 < z.re → ZMod.LFunction Φ z = g z := by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL := ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n : ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id)
      have hsumG : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k =
          ∑ m ∈ Finset.range N, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1) = ((2 * N + 1 : ℕ) : ℂ) ^ (-z) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1 : ((2 * N + 1 : ℕ) : ZMod 2) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1, cpow_neg, one_div]
          have h2 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1 + 1) = -((2 * N + 2 : ℕ) : ℂ) ^ (-z) := by
            rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, LSeries.term_of_ne_zero (by omega)]
            have hz2 : ((2 * N + 2 : ℕ) : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2, cpow_neg, neg_div, one_div]
          rw [h1, h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn : IsPreconnected V := Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV : ZMod.LFunction Φ (x : ℂ) = g (x : ℂ) := by
      have hEqOn := (hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2 : ℂ) ∈ V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x : ℂ) ∈ V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ‖(x : ℂ)‖) ?_
      intro m
      refine (hterm_b m (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) =
        ((((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro m
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity), ← ofReal_sub]
      push_cast; rfl
    have hre_pos_m : ∀ m : ℕ, 0 < ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m, ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re : Summable (fun m : ℕ => ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x))) := by
        have := Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply, hreal_m, ofReal_re] at this
        exact this
      have htsum : (∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))).re) =
          ∑' m : ℕ, ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
        congr 1; ext m; rw [hreal_m, ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq := hrel_all (x : ℂ) hxne
  have hfac : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_sub, ofReal_one]
  have hfac_neg : 1 - (2 : ℝ) ^ (1 - x) < 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq := congrArg Complex.im heq
  have hre_eq := congrArg Complex.re heq
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim : (riemannZeta (x : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre : (riemannZeta (x : ℂ)).re < 0 := by nlinarith [heta_pos.2]
  exact ⟨hzim, hzre⟩

/-!
### Part 2: Estermann's Lemma and Siegel's Theorem
-/

end OMA.P386777.E940


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

/-! ## Gaussian-weighted mean value of finite exponential sums (new, wBW) -/

/-- Gaussian weight centred at `Y/2` of width `Y`. -/
noncomputable def gw (Y y : ℝ) : ℝ := Real.exp (-(y - Y / 2) ^ 2 / Y ^ 2)

theorem gw_pos (Y y : ℝ) : 0 < gw Y y := Real.exp_pos _

theorem gw_ge {Y y : ℝ} (hY : 0 < Y) (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    Real.exp (-(1 / 4)) ≤ gw Y y := by
  unfold gw
  apply Real.exp_le_exp.mpr
  have hY2 : 0 < Y ^ 2 := by positivity
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ hY2]
  nlinarith

theorem gw_cexp_eq (Y u y : ℝ) (hY : 0 < Y) :
    cexp ((u : ℂ) * y * I) * (gw Y y : ℂ) =
      cexp ((-(1 / (Y : ℂ) ^ 2)) * (y : ℂ) ^ 2 + (1 / (Y : ℂ) + u * I) * y + (-(1 / 4))) := by
  unfold gw
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  have hY' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  push_cast
  field_simp
  ring

theorem gw_b_re {Y : ℝ} (hY : 0 < Y) : (-(1 / (Y : ℂ) ^ 2)).re < 0 := by
  have e : (-(1 / (Y : ℂ) ^ 2)) = ((-(1 / Y ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e, ofReal_re]
  have : 0 < 1 / Y ^ 2 := by positivity
  linarith

theorem integrable_gw_cexp (Y u : ℝ) (hY : 0 < Y) :
    Integrable (fun y : ℝ => cexp ((u : ℂ) * y * I) * (gw Y y : ℂ)) := by
  have := integrable_cexp_quadratic' (gw_b_re hY) (1 / (Y : ℂ) + u * I) (-(1 / 4))
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [gw_cexp_eq Y u y hY]

theorem integrable_gw (Y : ℝ) (hY : 0 < Y) : Integrable (fun y : ℝ => gw Y y) := by
  have h := (integrable_gw_cexp Y 0 hY).norm
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_of_pos (gw_pos Y y)

theorem norm_integral_gw_cexp (Y u : ℝ) (hY : 0 < Y) :
    ‖∫ y : ℝ, cexp ((u : ℂ) * y * I) * (gw Y y : ℂ)‖ =
      Y * √π * Real.exp (-(Y ^ 2 * u ^ 2) / 4) := by
  simp_rw [gw_cexp_eq Y u _ hY]
  rw [integral_cexp_quadratic (gw_b_re hY), norm_mul, Complex.norm_exp]
  have hY' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have e1 : (π : ℂ) / -(-(1 / (Y : ℂ) ^ 2)) = ((π * Y ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have e2 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [e2]
  have e3 : (π * Y ^ 2) ^ (1 / 2 : ℝ) = Y * √π := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hY.le]
    ring
  rw [e3]
  congr 2
  have e4 : (1 / (Y : ℂ) + u * I) ^ 2 / (4 * (-(1 / (Y : ℂ) ^ 2))) =
      (1 / (Y : ℂ) + u * I) ^ 2 * ((-(Y ^ 2 / 4) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e4]
  simp only [sub_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sq, add_re,
    add_im, div_re, div_im, one_re, one_im, I_re, I_im, mul_one, zero_mul, normSq_ofReal]
  norm_num
  field_simp
  ring

theorem norm_integral_gw_cexp_le (Y u : ℝ) (hY : 1 ≤ Y) :
    ‖∫ y : ℝ, cexp ((u : ℂ) * y * I) * (gw Y y : ℂ)‖ ≤ Y * √π * Real.exp (-u ^ 2 / 4) := by
  rw [norm_integral_gw_cexp Y u (by linarith)]
  gcongr
  have hY2 : 1 ≤ Y ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hY2 (sq_nonneg u)
  linarith

theorem norm_expsum_le {ι : Type*} (s : Finset ι) (b : ι → ℂ) (γ : ι → ℝ) (y : ℝ) :
    ‖∑ j ∈ s, b j * cexp ((γ j : ℂ) * y * I)‖ ≤ ∑ j ∈ s, ‖b j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, show (γ j : ℂ) * y * I = ((γ j * y : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem expsum_mul_conj {ι : Type*} (s : Finset ι) (b : ι → ℂ) (γ : ι → ℝ) (y : ℝ) :
    (∑ j ∈ s, b j * cexp ((γ j : ℂ) * y * I)) * conj (∑ j ∈ s, b j * cexp ((γ j : ℂ) * y * I)) =
      ∑ j ∈ s, ∑ k ∈ s, b j * conj (b k) * cexp (((γ j - γ k : ℝ) : ℂ) * y * I) := by
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have e : conj ((γ k : ℂ) * y * I) = -((γ k : ℂ) * y * I) := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [e]
  have e2 : (((γ j - γ k : ℝ) : ℂ) * y * I) = (γ j : ℂ) * y * I + -((γ k : ℂ) * y * I) := by
    push_cast; ring
  rw [e2, Complex.exp_add]
  ring

theorem gauss_mean {ι : Type*} (s : Finset ι) (b : ι → ℂ) (γ : ι → ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ y in (0 : ℝ)..Y, ‖∑ j ∈ s, b j * cexp ((γ j : ℂ) * y * I)‖ ^ 2 ≤
      Real.exp (1 / 4) * (Y * √π) *
        ∑ j ∈ s, ∑ k ∈ s, ‖b j‖ * ‖b k‖ * Real.exp (-(γ j - γ k) ^ 2 / 4) := by
  have hY0 : 0 < Y := by linarith
  set S : ℝ → ℂ := fun y => ∑ j ∈ s, b j * cexp ((γ j : ℂ) * y * I) with hS
  have hSc : Continuous S := by
    simp only [hS]
    fun_prop
  set B : ℝ := ∑ j ∈ s, ‖b j‖ with hB
  have hSb : ∀ y, ‖S y‖ ≤ B := fun y => norm_expsum_le s b γ y
  set F : ℝ → ℝ := fun y => ‖S y‖ ^ 2 * gw Y y with hF
  have hgwc : Continuous (fun y => gw Y y) := by unfold gw; fun_prop
  have hFint : Integrable F := by
    refine (integrable_gw Y hY0).bdd_mul (c := B ^ 2) ?_ ?_
    · exact ((hSc.norm.pow 2).aestronglyMeasurable)
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hSb y) 2
  have hF0 : ∀ y, 0 ≤ F y := fun y => mul_nonneg (by positivity) (gw_pos Y y).le
  -- step 1: compare with the weighted integral
  have h1 : ∫ y in (0 : ℝ)..Y, ‖S y‖ ^ 2 ≤ ∫ y in (0 : ℝ)..Y, Real.exp (1 / 4) * F y := by
    apply intervalIntegral.integral_mono_on hY0.le
    · exact (hSc.norm.pow 2).intervalIntegrable _ _
    · exact ((continuous_const.mul ((hSc.norm.pow 2).mul hgwc))).intervalIntegrable _ _
    · intro y hy
      have hg := gw_ge hY0 hy.1 hy.2
      have he : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
        rw [← Real.exp_add]; simp
      have hn : 0 ≤ ‖S y‖ ^ 2 := by positivity
      calc ‖S y‖ ^ 2 = ‖S y‖ ^ 2 * (Real.exp (1 / 4) * Real.exp (-(1 / 4))) := by rw [he, mul_one]
        _ ≤ ‖S y‖ ^ 2 * (Real.exp (1 / 4) * gw Y y) := by gcongr
        _ = Real.exp (1 / 4) * F y := by simp only [hF]; ring
  have h2 : ∫ y in (0 : ℝ)..Y, Real.exp (1 / 4) * F y ≤ Real.exp (1 / 4) * ∫ y, F y := by
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [intervalIntegral.integral_of_le hY0.le]
    exact setIntegral_le_integral hFint (Eventually.of_forall hF0)
  -- step 2: expand the square
  have hterm : ∀ j k : ι, Integrable (fun y : ℝ =>
      b j * conj (b k) * (cexp (((γ j - γ k : ℝ) : ℂ) * y * I) * (gw Y y : ℂ))) :=
    fun j k => (integrable_gw_cexp Y (γ j - γ k) hY0).const_mul _
  have hFc : ∀ y, ((F y : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s,
      b j * conj (b k) * (cexp (((γ j - γ k : ℝ) : ℂ) * y * I) * (gw Y y : ℂ)) := by
    intro y
    have e1 : ((F y : ℝ) : ℂ) = (S y * conj (S y)) * (gw Y y : ℂ) := by
      simp only [hF]
      rw [Complex.mul_conj']
      push_cast
      ring
    rw [e1]
    simp only [hS]
    rw [expsum_mul_conj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 : ((∫ y, F y : ℝ) : ℂ) = ∑ j ∈ s, ∑ k ∈ s,
      b j * conj (b k) * ∫ y : ℝ, cexp (((γ j - γ k : ℝ) : ℂ) * y * I) * (gw Y y : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hFc]
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hterm j k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ (fun k _ => hterm j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  have h4 : ∫ y, F y ≤ Y * √π *
      ∑ j ∈ s, ∑ k ∈ s, ‖b j‖ * ‖b k‖ * Real.exp (-(γ j - γ k) ^ 2 / 4) := by
    have hle : ∫ y, F y ≤ ‖((∫ y, F y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    refine hle.trans ?_
    rw [h3, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := norm_integral_gw_cexp_le Y (γ j - γ k) hY
    calc ‖b j‖ * ‖b k‖ * ‖∫ y : ℝ, cexp (((γ j - γ k : ℝ) : ℂ) * y * I) * (gw Y y : ℂ)‖
        ≤ ‖b j‖ * ‖b k‖ * (Y * √π * Real.exp (-(γ j - γ k) ^ 2 / 4)) := by gcongr
      _ = Y * √π * (‖b j‖ * ‖b k‖ * Real.exp (-(γ j - γ k) ^ 2 / 4)) := by ring
  calc ∫ y in (0 : ℝ)..Y, ‖S y‖ ^ 2 ≤ Real.exp (1 / 4) * ∫ y, F y := h1.trans h2
    _ ≤ Real.exp (1 / 4) * (Y * √π *
        ∑ j ∈ s, ∑ k ∈ s, ‖b j‖ * ‖b k‖ * Real.exp (-(γ j - γ k) ^ 2 / 4)) := by
        gcongr
    _ = _ := by ring

/-- Schur test for a symmetric nonnegative kernel. -/
theorem schur_sym {ι : Type*} (s : Finset ι) (x : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ j k, 0 ≤ K j k) (hsym : ∀ j k, K j k = K k j) :
    ∑ j ∈ s, ∑ k ∈ s, |x j| * |x k| * K j k ≤ ∑ j ∈ s, x j ^ 2 * ∑ k ∈ s, K j k := by
  have h : ∀ j k, |x j| * |x k| * K j k ≤ (x j ^ 2 * K j k + x k ^ 2 * K k j) / 2 := by
    intro j k
    rw [hsym k j]
    have := hK j k
    have h2 : |x j| * |x k| ≤ (x j ^ 2 + x k ^ 2) / 2 := by
      nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)]
    nlinarith
  calc ∑ j ∈ s, ∑ k ∈ s, |x j| * |x k| * K j k
      ≤ ∑ j ∈ s, ∑ k ∈ s, (x j ^ 2 * K j k + x k ^ 2 * K k j) / 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h j k
    _ = (∑ j ∈ s, ∑ k ∈ s, x j ^ 2 * K j k + ∑ j ∈ s, ∑ k ∈ s, x k ^ 2 * K k j) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ j ∈ s, x j ^ 2 * ∑ k ∈ s, K j k := by
        rw [Finset.sum_comm (s := s) (t := s) (f := fun j k => x k ^ 2 * K k j)]
        simp only [Finset.mul_sum]
        ring

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate

/-! ## Log-norm along horizontal segments (new, wBW) -/

theorem norm_eq_mul_exp_integral {f : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {T a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ u ∈ Icc a b, (u : ℂ) + T * I ∈ U) (hne : ∀ u ∈ Icc a b, f (u + T * I) ≠ 0) :
    ‖f (b + T * I)‖ = ‖f (a + T * I)‖ *
      Real.exp (∫ u in a..b, (logDeriv f (u + T * I)).re) := by
  set p : ℝ → ℂ := fun u => (u : ℂ) + T * I with hp
  have hpc : Continuous p := by simp only [hp]; fun_prop
  set V : Set ℝ := p ⁻¹' (U ∩ f ⁻¹' {0}ᶜ) with hV
  have hVo : IsOpen V :=
    (hf.continuousOn.isOpen_inter_preimage hUo isOpen_compl_singleton).preimage hpc
  have hIV : Icc a b ⊆ V := fun u hu => ⟨hseg u hu, hne u hu⟩
  set L : ℝ → ℂ := fun u => logDeriv f (p u) with hL
  have hdf : DifferentiableOn ℂ (deriv f) U := hf.deriv hUo
  have hLc : ContinuousOn L V := by
    intro u hu
    have hu1 : p u ∈ U := hu.1
    have hu2 : f (p u) ≠ 0 := hu.2
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun z => deriv f z / f z) (p u) :=
      ((hdf.differentiableAt (hUo.mem_nhds hu1)).continuousAt).div
        ((hf.differentiableAt (hUo.mem_nhds hu1)).continuousAt) hu2
    have h2 : ContinuousAt p u := hpc.continuousAt
    exact ContinuousAt.comp (x := u) h1 h2
  set Φ : ℝ → ℂ := fun u => ∫ v in a..u, L v with hΦ
  have hΦd : ∀ u ∈ Icc a b, HasDerivAt Φ (L u) u := by
    intro u hu
    have hint : IntervalIntegrable L volume a u := by
      apply ContinuousOn.intervalIntegrable
      refine hLc.mono fun v hv => hIV ?_
      rw [uIcc_of_le hu.1] at hv
      exact ⟨hv.1, hv.2.trans hu.2⟩
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hLc.stronglyMeasurableAtFilter hVo u (hIV hu)) (hLc.continuousAt (hVo.mem_nhds (hIV hu)))
  set g : ℝ → ℂ := fun u => f (p u) * cexp (-Φ u) with hg
  have hgd : ∀ u ∈ Icc a b, HasDerivAt g 0 u := by
    intro u hu
    have hu1 : p u ∈ U := hseg u hu
    have hu2 : f (p u) ≠ 0 := hne u hu
    have hfd : HasDerivAt (fun y : ℝ => f (p y)) (deriv f (p u)) u := by
      have h1 : HasDerivAt (fun w : ℂ => f (w + T * I)) (deriv f (p u)) (u : ℂ) := by
        have := ((hf.differentiableAt (hUo.mem_nhds hu1)).hasDerivAt).comp (u : ℂ)
          ((hasDerivAt_id (u : ℂ)).add_const (T * I))
        rw [mul_one] at this
        exact this
      exact h1.comp_ofReal
    have hed : HasDerivAt (fun y => cexp (-Φ y)) (cexp (-Φ u) * (-L u)) u :=
      ((hΦd u hu).neg).cexp
    have e : L u * f (p u) = deriv f (p u) := by
      show logDeriv f (p u) * f (p u) = _
      rw [logDeriv_apply]
      field_simp
    refine (hfd.mul hed).congr_deriv ?_
    linear_combination (-(cexp (-Φ u))) * e
  have hconst : ‖g b - g a‖ ≤ 0 * (b - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : ℂ))
      (fun x hx => (hgd x hx).hasDerivWithinAt) (fun x _ => by simp) b ⟨hab, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hga : g a = f (p a) := by simp [hg, hΦ]
  rw [hga] at hconst
  have hn := congrArg norm hconst
  simp only [hg, norm_mul, Complex.norm_exp, neg_re] at hn
  have hre : (Φ b).re = ∫ u in a..b, (logDeriv f (u + T * I)).re := by
    have hint : IntervalIntegrable L volume a b :=
      (hLc.mono (by rw [uIcc_of_le hab]; exact hIV)).intervalIntegrable
    have := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at this
    rw [hΦ]
    simp only
    rw [← this]
  have hE : Real.exp (-(Φ b).re) * Real.exp ((Φ b).re) = 1 := by
    rw [← Real.exp_add]; simp
  calc ‖f (b + T * I)‖ = ‖f (p b)‖ * Real.exp (-(Φ b).re) * Real.exp ((Φ b).re) := by
        rw [mul_assoc, hE, mul_one]
    _ = ‖f (a + T * I)‖ * Real.exp (∫ u in a..b, (logDeriv f (u + T * I)).re) := by
        rw [hn, hre]

/-! ## Elementary bounds for the good-height selection (new, wBW) -/

theorem log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ 2 * √x := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have := Real.quadratic_le_exp_of_nonneg (x := 2 * √x) (by positivity)
  have hs : √x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x]

theorem log_one_add_div_sq_le {δ u : ℝ} (hδ : 0 ≤ δ) :
    Real.log (1 + δ ^ 2 / u ^ 2) ≤ 4 * √δ * |u| ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_ne u 0 with hu | hu
  · subst hu
    rw [abs_zero, Real.zero_rpow (by norm_num)]
    simp
  have hu' : 0 < |u| := abs_pos.mpr hu
  set v := δ / |u| with hv
  have hv0 : 0 ≤ v := div_nonneg hδ hu'.le
  have e1 : δ ^ 2 / u ^ 2 = v ^ 2 := by rw [hv, div_pow, sq_abs]
  have h1 : Real.log (1 + v ^ 2) ≤ 2 * Real.log (1 + v) := by
    have e : Real.log ((1 + v) ^ 2) = 2 * Real.log (1 + v) := by
      rw [Real.log_pow]; norm_num
    rw [← e]
    apply Real.log_le_log (by positivity)
    nlinarith
  have h2 := log_one_add_le_two_sqrt hv0
  have e2 : √v = √δ * |u| ^ (-(1 / 2 : ℝ)) := by
    rw [hv, Real.sqrt_div hδ, Real.sqrt_eq_rpow (|u|), Real.rpow_neg hu'.le, div_eq_mul_inv]
  rw [e1]
  rw [e2] at h2
  linarith

theorem intervalIntegrable_abs_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) volume a b := by
  have h0 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) volume 0 c := by
    intro c hc
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) (r := -(1 / 2 : ℝ)) (by norm_num)
    refine h.congr_ae ?_
    rw [uIoc_of_le hc]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    simp [abs_of_pos hu.1]
  have h1 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h0 c hc
    · have h := h0 (-c) (by linarith)
      have h' := (IntervalIntegrable.iff_comp_neg (f := fun u : ℝ => |u| ^ (-(1 / 2 : ℝ)))).mp h
      simpa [abs_neg] using h'
  exact (h1 a).symm.trans (h1 b)

theorem integral_abs_rpow_neg_half {L : ℝ} (hL : 0 ≤ L) :
    ∫ u in (-L)..L, |u| ^ (-(1 / 2 : ℝ)) = 4 * √L := by
  have hpos : ∫ u in (0 : ℝ)..L, |u| ^ (-(1 / 2 : ℝ)) = 2 * √L := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (fun u hu => by
      rw [uIcc_of_le hL] at hu
      simp only [abs_of_nonneg hu.1])]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
    norm_num
    ring
  have hneg : ∫ u in (-L)..0, |u| ^ (-(1 / 2 : ℝ)) = 2 * √L := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := L)
      (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ)))
    simp only [abs_neg, neg_zero] at this
    rw [← this, hpos]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (intervalIntegrable_abs_rpow_neg_half _ _) (intervalIntegrable_abs_rpow_neg_half _ _),
    hneg, hpos]
  ring

/-- The averaged size of the zero term near one zero. -/
theorem integral_log_one_add_le {δ γ k : ℝ} (hδ : 0 ≤ δ) (h1 : γ - 4 ≤ k) (h2 : k + 1 ≤ γ + 4) :
    IntervalIntegrable (fun T : ℝ => Real.log (1 + δ ^ 2 / (T - γ) ^ 2)) volume k (k + 1) ∧
    ∫ T in k..(k + 1), Real.log (1 + δ ^ 2 / (T - γ) ^ 2) ≤ 32 * √δ := by
  have hbint : IntervalIntegrable (fun T : ℝ => 4 * √δ * |T - γ| ^ (-(1 / 2 : ℝ)))
      volume (γ - 4) (γ + 4) := by
    have := (intervalIntegrable_abs_rpow_neg_half (-4) 4).comp_sub_right γ
    simp only [show (-4 : ℝ) + γ = γ - 4 by ring, show (4 : ℝ) + γ = γ + 4 by ring] at this
    exact this.const_mul _
  have hbint' : IntervalIntegrable (fun T : ℝ => 4 * √δ * |T - γ| ^ (-(1 / 2 : ℝ)))
      volume k (k + 1) :=
    hbint.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc h1 h2)
  have hmeas : AEStronglyMeasurable (fun T : ℝ => Real.log (1 + δ ^ 2 / (T - γ) ^ 2))
      (volume.restrict (uIoc k (k + 1))) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hfint : IntervalIntegrable (fun T : ℝ => Real.log (1 + δ ^ 2 / (T - γ) ^ 2))
      volume k (k + 1) := by
    refine hbint'.mono_fun' hmeas (Eventually.of_forall fun T => ?_)
    show ‖Real.log (1 + δ ^ 2 / (T - γ) ^ 2)‖ ≤ 4 * √δ * |T - γ| ^ (-(1 / 2 : ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by
      have : 0 ≤ δ ^ 2 / (T - γ) ^ 2 := by positivity
      linarith))]
    exact log_one_add_div_sq_le hδ
  refine ⟨hfint, ?_⟩
  calc ∫ T in k..(k + 1), Real.log (1 + δ ^ 2 / (T - γ) ^ 2)
      ≤ ∫ T in k..(k + 1), 4 * √δ * |T - γ| ^ (-(1 / 2 : ℝ)) := by
        apply intervalIntegral.integral_mono_on (by linarith) hfint hbint'
        intro T _
        exact log_one_add_div_sq_le hδ
    _ ≤ ∫ T in (γ - 4)..(γ + 4), 4 * √δ * |T - γ| ^ (-(1 / 2 : ℝ)) := by
        apply intervalIntegral.integral_mono_interval h1 (by linarith) h2
        · exact Eventually.of_forall fun T => by positivity
        · exact hbint
    _ = 4 * √δ * ∫ u in (-4 : ℝ)..4, |u| ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have := intervalIntegral.integral_comp_sub_right (a := γ - 4) (b := γ + 4)
          (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) γ
        simp only [show γ - 4 - γ = -4 by ring, show γ + 4 - γ = 4 by ring] at this
        exact this
    _ = 32 * √δ := by
        rw [integral_abs_rpow_neg_half (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

/-- A point below the average, avoiding a finite set. -/
theorem exists_le_of_integral_le {g : ℝ → ℝ} {a M : ℝ} (S : Finset ℝ)
    (hg : IntervalIntegrable g volume a (a + 1)) (hM : ∫ x in a..(a + 1), g x ≤ M) :
    ∃ T, a < T ∧ T < a + 1 ∧ T ∉ S ∧ g T ≤ M + 1 := by
  by_contra hcon
  push_neg at hcon
  have hae : (fun _ : ℝ => M + 1) ≤ᵐ[volume.restrict (Icc a (a + 1))] g := by
    have hnull : volume ((↑(insert a (insert (a + 1) S)) : Set ℝ)) = 0 :=
      (Finset.finite_toSet _).measure_zero _
    have : ∀ᵐ x ∂volume, x ∉ ((insert a (insert (a + 1) S) : Finset ℝ) : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [this] with x hx hxI
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or] at hx
    exact (hcon x (lt_of_le_of_ne hxI.1 (Ne.symm hx.1)) (lt_of_le_of_ne hxI.2 hx.2.1) hx.2.2).le
  have h := intervalIntegral.integral_mono_ae_restrict (by linarith) intervalIntegrable_const hg hae
  simp at h
  linarith

/-- `∫ (u - 1/2)/((u - 1/2)^2 + d^2)` in closed form. -/
theorem integral_re_inv_sub {σ σ₀ d : ℝ} (hd : d ≠ 0) :
    ∫ u in σ..σ₀, (u - 1 / 2) / ((u - 1 / 2) ^ 2 + d ^ 2) =
      (Real.log ((σ₀ - 1 / 2) ^ 2 + d ^ 2) - Real.log ((σ - 1 / 2) ^ 2 + d ^ 2)) / 2 := by
  have hpos : ∀ u : ℝ, 0 < (u - 1 / 2) ^ 2 + d ^ 2 := fun u => by positivity
  have hder : ∀ u ∈ uIcc σ σ₀, HasDerivAt (fun u : ℝ => Real.log ((u - 1 / 2) ^ 2 + d ^ 2) / 2)
      ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + d ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 2 + d ^ 2) (2 * (u - 1 / 2)) u := by
      have := ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).pow 2
      simpa using this.add_const (d ^ 2)
    refine ((h1.log (hpos u).ne').div_const 2).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · ring
  · apply Continuous.intervalIntegrable
    exact Continuous.div (by fun_prop) (by fun_prop) (fun u => (hpos u).ne')

theorem re_inv_sub_of_re {u T : ℝ} {ρ : ℂ} (h : ρ.re = 1 / 2) :
    (((u : ℂ) + T * I - ρ)⁻¹).re = (u - 1 / 2) / ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, add_im, mul_im, zero_add, h]
  ring

end OMA.P386777

namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate

/-! ## Good heights for `1/ζ` under RH (new, wBW) -/

/-- The small parameter of the good-height selection. -/
noncomputable def dlt : ℝ := (1 / 1000000 : ℝ) ^ 2

theorem dlt_pos : 0 < dlt := by unfold dlt; norm_num

theorem sqrt_dlt : √dlt = 1 / 1000000 := by
  unfold dlt; exact Real.sqrt_sq (by norm_num)

theorem log_20_19_ge : 1 / 20 ≤ Real.log (20 / 19) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 19 / 20 by norm_num)
  have e : Real.log (19 / 20) = -Real.log (20 / 19) := by
    rw [← Real.log_inv]; norm_num
  rw [e] at h
  linarith

theorem log_19_le : Real.log 19 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  nlinarith [sq_nonneg (Real.exp 1)]

/-- The arithmetic of the exponent. -/
theorem exponent_bound {ℓ N BL : ℝ} (hℓ : 0 ≤ ℓ) (hN0 : 0 ≤ N)
    (hN : N ≤ ℓ / Real.log (20 / 19))
    (hBL : BL = 1184 * (ℓ + ℓ / Real.log (20 / 19) * Real.log 19 + 1)) :
    dlt * BL + (N * (32 * √dlt) + 1) / 2 ≤ ℓ / 16 + 1 := by
  have hl := log_20_19_ge
  have hl0 : 0 < Real.log (20 / 19) := by linarith
  have h19 := log_19_le
  have h190 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  have hq : ℓ / Real.log (20 / 19) ≤ 20 * ℓ := by
    rw [div_le_iff₀ hl0]; nlinarith
  rw [sqrt_dlt, hBL]
  unfold dlt
  have hq0 : 0 ≤ ℓ / Real.log (20 / 19) := div_nonneg hℓ hl0.le
  have h3 : ℓ / Real.log (20 / 19) * Real.log 19 ≤ 60 * ℓ := by nlinarith
  nlinarith

theorem continuousOn_logDeriv_zeta_line {T : ℝ} (hT : T ≠ 0) {S : Set ℝ}
    (hS : ∀ u ∈ S, riemannZeta ((u : ℂ) + T * I) ≠ 0) :
    ContinuousOn (fun u : ℝ => logDeriv riemannZeta ((u : ℂ) + T * I)) S := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have hne1 : (u : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hT this
  have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hdd : DifferentiableOn ℂ (deriv riemannZeta) {z : ℂ | z ≠ 1} := hd.deriv hU
  have h1 : ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) ((u : ℂ) + T * I) :=
    ((hdd.differentiableAt (hU.mem_nhds hne1)).continuousAt).div
      ((differentiableAt_riemannZeta hne1).continuousAt) (hS u hu)
  have h2 : ContinuousAt (fun u : ℝ => (u : ℂ) + T * I) u := by fun_prop
  exact ContinuousAt.comp (x := u) h1 h2

set_option maxHeartbeats 1600000 in
theorem good_heights (hRH : RiemannHypothesis)
    (hinv : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℂ, 1 / 2 + dlt ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C₁ * (|s.im| + 2) ^ (1 / 16 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 21 ≤ k → ∃ T : ℝ, (k : ℝ) < T ∧ T < k + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ∧
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
        ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C * (T + 2) ^ (1 / 8 : ℝ) := by
  obtain ⟨C₁, hC₁, hC₁b⟩ := hinv
  have hKA := KA_ge
  set a : ℝ := Real.log (3 * KA) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  refine ⟨C₁ * Real.exp (a / 16 + 1), by positivity, fun k hk => ?_⟩
  have hk21 : (21 : ℝ) ≤ k := by exact_mod_cast hk
  set T₀ : ℝ := (k : ℝ) + 1 / 2 with hT₀
  have hT₀20 : 20 ≤ T₀ := by linarith
  have hT₀pos : 0 < T₀ := by linarith
  set c : ℂ := 2 + T₀ * I with hc
  -- Landau's lemma at `c`
  have hball : DifferentiableOn ℂ riemannZeta (ball c 3) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [mem_ball, dist_eq_norm, h] at hz
      have h1 := abs_im_le_norm (1 - c)
      have e : (1 - c).im = -T₀ := by rw [hc]; simp
      rw [e, abs_neg, abs_of_pos hT₀pos] at h1
      linarith
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hcn : 1 / 3 ≤ ‖riemannZeta c‖ := zeta_norm_ge T₀
  have hc0 : riemannZeta c ≠ 0 := by
    intro h; rw [h, norm_zero] at hcn; norm_num at hcn
  have hM : ∀ z ∈ closedBall c (5 / 2), ‖riemannZeta z‖ ≤ KA * T₀ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_re_le_norm (z - c)
    have h2 := abs_im_le_norm (z - c)
    have e1 : (z - c).re = z.re - 2 := by rw [hc]; simp
    have e2 : (z - c).im = z.im - T₀ := by rw [hc]; simp
    rw [e1] at h1
    rw [e2] at h2
    exact zeta_bound_lin hT₀20 (by linarith [neg_abs_le (z.re - 2)]) (by linarith)
  have hM1 : 1 ≤ KA * T₀ := by nlinarith
  obtain ⟨Z, hZiff, hZord, hN, hLd⟩ := landau hball hc0 hM1 hM
  set ℓ := Real.log (KA * T₀ / ‖riemannZeta c‖) with hℓ
  have hcn0 : 0 < ‖riemannZeta c‖ := by linarith
  have hℓa : ℓ ≤ a + Real.log T₀ := by
    rw [hℓ, ha, ← Real.log_mul (by positivity) hT₀pos.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hcn0]
    nlinarith
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    apply Real.log_nonneg
    rw [le_div_iff₀ hcn0, one_mul]
    exact hM c (mem_closedBall_self (by norm_num))
  set m : ℂ → ℝ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) with hm
  have hm0 : ∀ ρ, 0 ≤ m ρ := fun ρ => Nat.cast_nonneg _
  set N : ℝ := ∑ ρ ∈ Z, m ρ with hNdef
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun ρ _ => hm0 ρ
  -- zeros of `Z` lie on the critical line near height `T₀`
  have hZprop : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ |ρ.im - T₀| ≤ 19 / 8 := by
    intro ρ hρ
    obtain ⟨hρb, hρ0⟩ := (hZiff ρ).mp hρ
    rw [mem_closedBall, dist_eq_norm] at hρb
    have h2 := abs_im_le_norm (ρ - c)
    have e2 : (ρ - c).im = ρ.im - T₀ := by rw [hc]; simp
    rw [e2] at h2
    have himpos : 0 < ρ.im := by linarith [neg_abs_le (ρ.im - T₀)]
    refine ⟨hRH ρ hρ0 ?_ ?_, by linarith⟩
    · rintro ⟨n, hn⟩
      have := congrArg Complex.im hn
      simp at this
      linarith
    · intro h; rw [h] at himpos; simp at himpos
  -- the selection
  set g : ℝ → ℝ := fun T => ∑ ρ ∈ Z, m ρ * Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2) with hg
  have hρwin : ∀ ρ ∈ Z, ρ.im - 4 ≤ (k : ℝ) ∧ (k : ℝ) + 1 ≤ ρ.im + 4 := by
    intro ρ hρ
    have := (hZprop ρ hρ).2
    rw [abs_le] at this
    constructor <;> linarith
  have hgint : IntervalIntegrable g volume (k : ℝ) ((k : ℝ) + 1) := by
    have h := IntervalIntegrable.sum Z
      (f := fun ρ (T : ℝ) => m ρ * Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2))
      (fun ρ hρ => ((integral_log_one_add_le dlt_pos.le (hρwin ρ hρ).1 (hρwin ρ hρ).2).1).const_mul _)
    have hgeq : g = ∑ ρ ∈ Z, (fun (T : ℝ) => m ρ * Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2)) := by
      ext T
      simp [hg, Finset.sum_apply]
    rw [hgeq]
    exact h
  have hgle : ∫ T in (k : ℝ)..((k : ℝ) + 1), g T ≤ N * (32 * √dlt) := by
    simp only [hg]
    rw [intervalIntegral.integral_finset_sum (fun ρ hρ =>
      ((integral_log_one_add_le dlt_pos.le (hρwin ρ hρ).1 (hρwin ρ hρ).2).1).const_mul _)]
    rw [hNdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_log_one_add_le dlt_pos.le (hρwin ρ hρ).1 (hρwin ρ hρ).2).2 (hm0 ρ)
  obtain ⟨T, hkT, hTk, hTS, hgT⟩ := exists_le_of_integral_le (Z.image Complex.im) hgint hgle
  have hT20 : 20 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hTT₀ : |T - T₀| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  -- `T` is not an ordinate
  have hnon : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T := by
    intro ρ hρ0 hρT
    have hre : ρ.re = 1 / 2 := by
      refine hRH ρ hρ0 ?_ ?_
      · rintro ⟨n, hn⟩
        have := congrArg Complex.im hn
        simp at this
        linarith
      · intro h; rw [h] at hρT; simp at hρT; linarith
    have hmem : ρ ∈ closedBall c (19 / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (ρ - c).re = ρ.re - 2 := by rw [hc]; simp
      have e2 : (ρ - c).im = ρ.im - T₀ := by rw [hc]; simp
      rw [e1, e2, hre, hρT]
      norm_num
      linarith
    have hρZ : ρ ∈ Z := (hZiff ρ).mpr ⟨hmem, hρ0⟩
    exact hTS (Finset.mem_image.mpr ⟨ρ, hρZ, hρT⟩)
  have hzne : ∀ u : ℝ, riemannZeta ((u : ℂ) + T * I) ≠ 0 := by
    intro u h
    exact hnon _ h (by simp)
  refine ⟨T, hkT, hTk, hnon, fun σ hσ1 hσ2 => ?_⟩
  have hT2 : 1 ≤ T + 2 := by linarith
  have hpow : (T + 2) ^ (1 / 16 : ℝ) ≤ (T + 2) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT2 (by norm_num)
  have hpow0 : 0 ≤ (T + 2) ^ (1 / 16 : ℝ) := by positivity
  have habsT : |((σ : ℂ) + T * I).im| = T := by simp [abs_of_pos hTpos]
  set s₀ : ℝ := 1 / 2 + dlt with hs₀
  rcases le_or_gt s₀ σ with hσs | hσs
  · -- right of `1/2 + δ`: the RH bound directly
    have h := hC₁b ((σ : ℂ) + T * I) (by simpa using hσs) (by simp; linarith)
      (by rw [habsT]; linarith)
    rw [habsT] at h
    calc ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C₁ * (T + 2) ^ (1 / 16 : ℝ) := h
      _ ≤ C₁ * Real.exp (a / 16 + 1) * (T + 2) ^ (1 / 8 : ℝ) := by
        have he : 1 ≤ Real.exp (a / 16 + 1) := Real.one_le_exp (by positivity)
        calc C₁ * (T + 2) ^ (1 / 16 : ℝ) ≤ C₁ * (T + 2) ^ (1 / 8 : ℝ) := by gcongr
          _ ≤ C₁ * Real.exp (a / 16 + 1) * (T + 2) ^ (1 / 8 : ℝ) := by
            have : 0 ≤ C₁ * (T + 2) ^ (1 / 8 : ℝ) := by positivity
            nlinarith
  · -- near the critical line: integrate the logarithmic derivative
    have hσs' : σ ≤ s₀ := hσs.le
    have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
    have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hne1 : ∀ u : ℝ, (u : ℂ) + T * I ∈ {z : ℂ | z ≠ 1} := by
      intro u h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hLN := norm_eq_mul_exp_integral hU hd (T := T) hσs' (fun u _ => hne1 u)
      (fun u _ => hzne u)
    set BL : ℝ := 1184 * (ℓ + ℓ / Real.log (20 / 19) * Real.log 19 + 1) with hBL
    have hBL0 : 0 ≤ BL := by
      have : 0 ≤ ℓ / Real.log (20 / 19) * Real.log 19 :=
        mul_nonneg (div_nonneg hℓ0 (by linarith [log_20_19_ge]))
          (Real.log_nonneg (by norm_num))
      positivity
    -- pointwise bound for the real part of `ζ'/ζ`
    have hpt : ∀ u ∈ Icc σ s₀, (logDeriv riemannZeta ((u : ℂ) + T * I)).re ≤
        BL + ∑ ρ ∈ Z, m ρ * ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) := by
      intro u hu
      have hmem : (u : ℂ) + T * I ∈ closedBall c (9 / 4) := by
        rw [mem_closedBall, dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have e1 : ((u : ℂ) + T * I - c).re = u - 2 := by rw [hc]; simp
        have e2 : ((u : ℂ) + T * I - c).im = T - T₀ := by rw [hc]; simp
        rw [e1, e2]
        have hdl : dlt ≤ 1 := by unfold dlt; norm_num
        have h1 : |u - 2| ≤ 3 / 2 := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        linarith
      have h := hLd _ hmem (hzne u)
      have hre := (Complex.re_le_norm _).trans h
      rw [sub_re, Complex.re_sum] at hre
      have e : ∀ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + T * I - ρ)).re =
          m ρ * ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) := by
        intro ρ hρ
        have ec : ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) = ((m ρ : ℝ) : ℂ) := by simp [hm]
        rw [div_eq_mul_inv, ec, Complex.re_ofReal_mul, re_inv_sub_of_re (hZprop ρ hρ).1]
      rw [Finset.sum_congr rfl e] at hre
      linarith
    have hcont : ContinuousOn (fun u : ℝ => (logDeriv riemannZeta ((u : ℂ) + T * I)).re)
        (uIcc σ s₀) :=
      Complex.continuous_re.comp_continuousOn
        (continuousOn_logDeriv_zeta_line hTpos.ne' (fun u _ => hzne u))
    have hdnz : ∀ ρ ∈ Z, T - ρ.im ≠ 0 := by
      intro ρ hρ h
      exact hTS (Finset.mem_image.mpr ⟨ρ, hρ, by linarith⟩)
    have hcont2 : ContinuousOn (fun u : ℝ =>
        BL + ∑ ρ ∈ Z, m ρ * ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2))) (uIcc σ s₀) := by
      apply Continuous.continuousOn
      refine continuous_const.add (continuous_finset_sum _ fun ρ hρ => ?_)
      refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun u => ?_)
      have := hdnz ρ hρ
      positivity
    have hint : ∫ u in σ..s₀, (logDeriv riemannZeta ((u : ℂ) + T * I)).re ≤
        dlt * BL + g T / 2 := by
      calc ∫ u in σ..s₀, (logDeriv riemannZeta ((u : ℂ) + T * I)).re
          ≤ ∫ u in σ..s₀, (BL + ∑ ρ ∈ Z,
              m ρ * ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2))) :=
            intervalIntegral.integral_mono_on hσs' hcont.intervalIntegrable
              hcont2.intervalIntegrable hpt
        _ = (s₀ - σ) * BL + ∑ ρ ∈ Z, m ρ * ((Real.log ((s₀ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) -
              Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) / 2) := by
            rw [intervalIntegral.integral_add intervalIntegrable_const, intervalIntegral.integral_const,
              smul_eq_mul, intervalIntegral.integral_finset_sum]
            · congr 1
              refine Finset.sum_congr rfl fun ρ hρ => ?_
              rw [intervalIntegral.integral_const_mul, integral_re_inv_sub (hdnz ρ hρ)]
            · intro ρ hρ
              apply Continuous.intervalIntegrable
              refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun u => ?_)
              have := hdnz ρ hρ
              positivity
            · apply Continuous.intervalIntegrable
              refine continuous_finset_sum _ fun ρ hρ => ?_
              refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun u => ?_)
              have := hdnz ρ hρ
              positivity
        _ ≤ dlt * BL + g T / 2 := by
            have h1 : (s₀ - σ) * BL ≤ dlt * BL := by
              apply mul_le_mul_of_nonneg_right _ hBL0
              rw [hs₀]; linarith
            have h2 : ∑ ρ ∈ Z, m ρ * ((Real.log ((s₀ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) -
                Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) / 2) ≤ g T / 2 := by
              simp only [hg]
              rw [Finset.sum_div]
              refine Finset.sum_le_sum fun ρ hρ => ?_
              have hd2 : 0 < (T - ρ.im) ^ 2 := by
                have := hdnz ρ hρ
                positivity
              have e : s₀ - 1 / 2 = dlt := by rw [hs₀]; ring
              rw [e]
              have hlog1 : Real.log ((T - ρ.im) ^ 2) ≤ Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) :=
                Real.log_le_log hd2 (by nlinarith [sq_nonneg (σ - 1 / 2)])
              have hlog2 : Real.log (dlt ^ 2 + (T - ρ.im) ^ 2) - Real.log ((T - ρ.im) ^ 2) =
                  Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2) := by
                rw [← Real.log_div (by positivity) hd2.ne']
                congr 1
                rw [add_div, div_self hd2.ne']
                ring
              have hdiff : (Real.log (dlt ^ 2 + (T - ρ.im) ^ 2) -
                  Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) / 2 ≤
                  Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2) / 2 := by linarith
              calc m ρ * ((Real.log (dlt ^ 2 + (T - ρ.im) ^ 2) -
                  Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) / 2)
                  ≤ m ρ * (Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2) / 2) :=
                    mul_le_mul_of_nonneg_left hdiff (hm0 ρ)
                _ = m ρ * Real.log (1 + dlt ^ 2 / (T - ρ.im) ^ 2) / 2 := by ring
            linarith
    -- assemble
    have hz0 : riemannZeta ((σ : ℂ) + T * I) ≠ 0 := hzne σ
    have hzs0 : riemannZeta ((s₀ : ℂ) + T * I) ≠ 0 := hzne s₀
    have hn0 : 0 < ‖riemannZeta ((σ : ℂ) + T * I)‖ := norm_pos_iff.mpr hz0
    have hns0 : 0 < ‖riemannZeta ((s₀ : ℂ) + T * I)‖ := norm_pos_iff.mpr hzs0
    have hinvσ : ‖(riemannZeta ((σ : ℂ) + T * I))⁻¹‖ = ‖(riemannZeta ((s₀ : ℂ) + T * I))⁻¹‖ *
        Real.exp (∫ u in σ..s₀, (logDeriv riemannZeta ((u : ℂ) + T * I)).re) := by
      rw [norm_inv, norm_inv, hLN]
      field_simp
    have hs₀b : ‖(riemannZeta ((s₀ : ℂ) + T * I))⁻¹‖ ≤ C₁ * (T + 2) ^ (1 / 16 : ℝ) := by
      have h := hC₁b ((s₀ : ℂ) + T * I) (by simp [hs₀]) (by simp [hs₀]; unfold dlt; norm_num)
        (by simp [abs_of_pos hTpos]; linarith)
      have him : |((s₀ : ℂ) + T * I).im| = T := by simp [abs_of_pos hTpos]
      rwa [him] at h
    have hexp : dlt * BL + g T / 2 ≤ (a + Real.log (T + 2)) / 16 + 1 := by
      have hgT' : g T / 2 ≤ (N * (32 * √dlt) + 1) / 2 := by linarith
      have hNle : N ≤ ℓ / Real.log (20 / 19) := by
        have := hN
        simpa [hNdef, hm] using this
      have := exponent_bound hℓ0 hN0 hNle hBL
      have hlT : Real.log T₀ ≤ Real.log (T + 2) := Real.log_le_log hT₀pos (by linarith)
      linarith
    have hE : Real.exp ((a + Real.log (T + 2)) / 16 + 1) =
        Real.exp (a / 16 + 1) * (T + 2) ^ (1 / 16 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      congr 1
      ring
    have hpow2 : (T + 2) ^ (1 / 16 : ℝ) * (T + 2) ^ (1 / 16 : ℝ) = (T + 2) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    calc ‖(riemannZeta (σ + T * I))⁻¹‖
        = ‖(riemannZeta ((s₀ : ℂ) + T * I))⁻¹‖ *
            Real.exp (∫ u in σ..s₀, (logDeriv riemannZeta ((u : ℂ) + T * I)).re) := hinvσ
      _ ≤ (C₁ * (T + 2) ^ (1 / 16 : ℝ)) * Real.exp ((a + Real.log (T + 2)) / 16 + 1) :=
          mul_le_mul hs₀b (Real.exp_le_exp.mpr (hint.trans hexp)) (Real.exp_pos _).le
            (by positivity)
      _ = C₁ * Real.exp (a / 16 + 1) * ((T + 2) ^ (1 / 16 : ℝ) * (T + 2) ^ (1 / 16 : ℝ)) := by
          rw [hE]; ring
      _ = C₁ * Real.exp (a / 16 + 1) * (T + 2) ^ (1 / 8 : ℝ) := by rw [hpow2]

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate

/-! ## The truncated explicit formula for the weighted Möbius sum (new, wBW) -/

/-- The weights `μ(n)/√n`. -/
noncomputable def aμ (n : ℕ) : ℂ := (((ArithmeticFunction.moebius n : ℝ) / Real.sqrt n : ℝ) : ℂ)

theorem aμ_zero : aμ 0 = 0 := by simp [aμ]

theorem norm_aμ_le (n : ℕ) : ‖aμ n‖ ≤ 1 := by
  unfold aμ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast this
    have h2 : 1 ≤ |Real.sqrt n| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    calc |(ArithmeticFunction.moebius n : ℝ)| / |Real.sqrt n| ≤ 1 / 1 :=
          div_le_div₀ zero_le_one h1 zero_lt_one h2
      _ = 1 := by norm_num

theorem LSeries_moebius_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs

theorem summable_one_div_sq_rpow : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ)) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

theorem aμ_mul_cpow_eq {x : ℝ} (hx : 0 < x) (s : ℂ) (k : ℕ) :
    (x : ℂ) ^ s / s * LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 / 2 + s) (k + 1) =
      aμ (k + 1) * ((((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s) / s) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
  have hdiv : ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s =
      (x : ℂ) ^ s / ((k + 1 : ℕ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hkpos).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
        ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (div_pos hx hkpos).le,
        ← Complex.ofReal_log hx.le,
        ← Complex.ofReal_log hkpos.le,
        Real.log_div hx.ne' hkpos.ne',
        Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  have hsplit : ((k + 1 : ℕ) : ℂ) ^ (1 / 2 + s) = ((k + 1 : ℕ) : ℂ) ^ (1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ s :=
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hsq : ((k + 1 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hkpos.le]
    push_cast
    ring_nf
  have hne1 : ((k + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hne2 : ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr hkpos).ne'
  rw [hdiv, hsplit, hsq]
  unfold aμ
  push_cast
  field_simp

theorem perron_swap_mu {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        (riemannZeta (1 / 2 + ((2 : ℂ) + (t : ℂ) * I)))⁻¹) =
    ∑' n : ℕ, aμ n * perronInt (x / (n : ℝ)) 2 T := by
  let f : ℕ → ℝ → ℂ := fun n t =>
    aμ n * ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I))
  have hpoint : ∀ t : ℝ,
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        (riemannZeta (1 / 2 + ((2 : ℂ) + (t : ℂ) * I)))⁻¹ = ∑' n : ℕ, f n t := by
    intro t
    have hre : 1 < (1 / 2 + ((2 : ℂ) + (t : ℂ) * I)).re := by simp; norm_num
    rw [← LSeries_moebius_inv hre, LSeries, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f, aμ_zero]
    | succ k =>
      simp only [f]
      exact aμ_mul_cpow_eq hx _ k
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    cases n with
    | zero =>
      have : f 0 = 0 := by ext t; simp [f, aμ_zero]
      rw [this]; exact aestronglyMeasurable_const
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      have hcont : Continuous (f (k + 1)) := by
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t h => ?_))
        · exact continuous_const.cpow (by fun_prop)
            (fun _ => Or.inl (by rw [Complex.ofReal_re]; exact hdivpos))
        · have := congrArg Complex.re h; simp at this
      exact hcont.aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖f n t‖ ≤ (x ^ (2 : ℝ) / 2) * (1 / (n : ℝ) ^ (2 : ℝ)) := by
    intro n t
    cases n with
    | zero => simp [f, aμ_zero]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      simp only [f]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
      simp only [add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, ofReal_re]
      rw [show ((2 : ℂ)).re = 2 by norm_num, Real.div_rpow hx.le hkpos.le]
      have hden : 2 ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((2 : ℂ) + (t : ℂ) * I)
        simpa using this
      have ha := norm_aμ_le (k + 1)
      have hp : 0 ≤ x ^ (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
      calc ‖aμ (k + 1)‖ * (x ^ (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) / ‖(2 : ℂ) + (t : ℂ) * I‖)
          ≤ 1 * (x ^ (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) / 2) := by gcongr
        _ = (x ^ (2 : ℝ) / 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by ring
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≠ ⊤ := by
    have hle_enn : ∀ n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
        ENNReal.ofReal ((2 * T * (x ^ (2 : ℝ) / 2)) * (1 / (n : ℝ) ^ (2 : ℝ))) := by
      intro n
      have h1 : ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
          ∫⁻ _ in Ioc (-T) T, ENNReal.ofReal ((x ^ (2 : ℝ) / 2) * (1 / (n : ℝ) ^ (2 : ℝ))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hnorm_le n t)
      refine h1.trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hsum_real : Summable (fun n : ℕ =>
        (2 * T * (x ^ (2 : ℝ) / 2)) * (1 / (n : ℝ) ^ (2 : ℝ))) :=
      summable_one_div_sq_rpow.mul_left _
    have hnn : ∀ n : ℕ, 0 ≤ (2 * T * (x ^ (2 : ℝ) / 2)) * (1 / (n : ℝ) ^ (2 : ℝ)) := by
      intro n; positivity
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_enn)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold perronInt
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp only [f, integral_const_mul]
  push_cast
  ring

theorem perron_limit_mu {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => ∑' n : ℕ, aμ n * perronInt (x / (n : ℝ)) 2 T) atTop
      (𝓝 (∑' n : ℕ, aμ n * theta (x / n))) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => 16 * x ^ (2 : ℝ) * (1 / (n : ℝ) ^ (2 : ℝ))) ?_ ?_ ?_
  · exact summable_one_div_sq_rpow.mul_left _
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [aμ_zero]
    · exact (perronInt_tendsto (div_pos hx (by positivity)) two_pos).const_mul _
  · filter_upwards [eventually_ge_atTop 1] with T hT n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [aμ_zero]
    · have hn0 : (0 : ℝ) < n := by positivity
      rw [norm_mul]
      have hb := norm_perronInt_le_two (y := x / n) (div_pos hx hn0) hT
      rw [Real.div_rpow hx.le hn0.le] at hb
      have ha := norm_aμ_le n
      calc ‖aμ n‖ * ‖perronInt (x / (n : ℝ)) 2 T‖
          ≤ 1 * (16 * (x ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ))) :=
            mul_le_mul ha hb (norm_nonneg _) zero_le_one
        _ = 16 * x ^ (2 : ℝ) * (1 / (n : ℝ) ^ (2 : ℝ)) := by ring

theorem tsum_theta_eq {x : ℝ} (hx : 0 < x) (hxn : ∀ n : ℕ, (n : ℝ) ≠ x) :
    ∑' n : ℕ, aμ n * theta (x / n) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / Real.sqrt n : ℝ) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnx : (n : ℝ) < x := lt_of_le_of_ne ((Nat.le_floor_iff hx.le).mp hn.2) (hxn n)
    have h1 : 1 < x / n := (one_lt_div hn0).mpr hnx
    simp [theta, h1, aμ]
  · intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      simp [this, aμ_zero]
    · have hlt : x < n := Nat.lt_of_floor_lt (by omega)
      have hn0 : (0 : ℝ) < n := lt_of_le_of_lt hx.le hlt
      have h1 : x / n < 1 := (div_lt_one hn0).mpr hlt
      simp [theta, not_lt.mpr h1.le, h1.ne]

/-! ### The integrand and the rectangle -/

noncomputable def Fx (x : ℝ) (s : ℂ) : ℂ :=
  cexp (Real.log x * s) * (s - 1 / 2) / (s * zt (1 / 2 + s))

theorem Fx_eq {x : ℝ} {s : ℂ} (hs : s ≠ 1 / 2) :
    Fx x s = cexp (Real.log x * s) / s * (riemannZeta (1 / 2 + s))⁻¹ := by
  have h1 : (1 / 2 + s) ≠ 1 := by
    intro h; apply hs; linear_combination h
  have h2 : s - 1 / 2 ≠ 0 := sub_ne_zero.mpr hs
  unfold Fx
  rw [zt_of_ne h1, show 1 / 2 + s - 1 = s - 1 / 2 by ring]
  generalize riemannZeta (1 / 2 + s) = z
  rw [mul_comm (s - 1 / 2) z, ← mul_assoc, mul_div_mul_right _ _ h2, div_mul_eq_div_div,
    div_eq_mul_inv]

theorem norm_Fx_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs1 : s ≠ 1 / 2) (hre : s.re ≤ 2) :
    ‖Fx x s‖ ≤ x ^ (2 : ℝ) / ‖s‖ * ‖(riemannZeta (1 / 2 + s))⁻¹‖ := by
  rw [Fx_eq hs1, norm_mul, norm_div, Complex.norm_exp]
  have hx0 : 0 < x := by linarith
  have he : Real.exp (Real.log x * s).re ≤ x ^ (2 : ℝ) := by
    have : (Real.log x * s).re = Real.log x * s.re := by simp
    rw [this, Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have := Real.log_nonneg hx
    nlinarith
  gcongr

def CL (T : ℝ) : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T}

theorem CL_finite (T : ℝ) : (CL T).Finite := by
  have hK : IsCompact (Icc (1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  refine hK.inter_riemannZetaZeros_finite.subset ?_
  rintro ρ ⟨hz, hre, hT⟩
  exact ⟨⟨⟨hre.ge, hre.le⟩, abs_le.mp hT⟩, hz⟩

noncomputable def ZS (T : ℝ) : Finset ℂ := (CL_finite T).toFinset

theorem mem_ZS {T : ℝ} {ρ : ℂ} : ρ ∈ ZS T ↔ riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T := by
  unfold ZS; rw [Set.Finite.mem_toFinset]; rfl

theorem RH_re_half (hRH : RiemannHypothesis) {ρ : ℂ} (hz : riemannZeta ρ = 0) (hre : 0 ≤ ρ.re)
    (h1 : ρ ≠ 1) : ρ.re = 1 / 2 := by
  refine hRH ρ hz ?_ h1
  rintro ⟨n, hn⟩
  have := congrArg Complex.re hn
  simp at this
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem deriv_zt_of_zero {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    deriv zt ρ = (ρ - 1) * deriv riemannZeta ρ := by
  rw [(zt_eventuallyEq h1).deriv_eq]
  have h : HasDerivAt (fun z => (z - 1) * riemannZeta z)
      (1 * riemannZeta ρ + (ρ - 1) * deriv riemannZeta ρ) ρ :=
    ((hasDerivAt_id ρ).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt
  rw [h.deriv, hz]
  ring

theorem hasDerivAt_f (s : ℂ) :
    HasDerivAt (fun s : ℂ => s * zt (1 / 2 + s)) (zt (1 / 2 + s) + s * deriv zt (1 / 2 + s)) s := by
  have h1 : HasDerivAt (fun s : ℂ => zt (1 / 2 + s)) (deriv zt (1 / 2 + s)) s :=
    ((differentiable_zt (1 / 2 + s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_add (1 / 2))).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun s : ℂ => s * zt (1 / 2 + s))
      (1 * zt (1 / 2 + s) + s * deriv zt (1 / 2 + s)) s := (hasDerivAt_id s).mul h1
  exact h2.congr_deriv (by rw [one_mul])

theorem rect_explicit (hRH : RiemannHypothesis)
    (hsimple : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → deriv riemannZeta ρ ≠ 0)
    (hhalf : riemannZeta (1 / 2) ≠ 0) {x T : ℝ} (hT : 0 < T)
    (hnon : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    bdry (Fx x) (-1 / 2) 2 (-T) T = 2 * π * I * ((riemannZeta (1 / 2))⁻¹ +
      ∑ ρ ∈ ZS T, cexp (Real.log x * (ρ - 1 / 2)) / ((ρ - 1 / 2) * deriv riemannZeta ρ)) := by
  classical
  set f : ℂ → ℂ := fun s => s * zt (1 / 2 + s) with hfdef
  set h : ℂ → ℂ := fun s => cexp (Real.log x * s) * (s - 1 / 2) with hhdef
  have hFx : Fx x = fun s => h s / f s := by ext s; simp [Fx, hfdef, hhdef]
  have hfd : DifferentiableOn ℂ f univ := fun s _ =>
    (differentiableAt_id.mul ((differentiable_zt (1 / 2 + s)).comp s
      (differentiableAt_id.const_add _))).differentiableWithinAt
  have hhd : DifferentiableOn ℂ h univ := fun s _ => by
    simp only [hhdef]; fun_prop
  have hderf : ∀ s, deriv f s = zt (1 / 2 + s) + s * deriv zt (1 / 2 + s) :=
    fun s => (hasDerivAt_f s).deriv
  have hzt_half : zt (1 / 2) = (1 / 2 - 1) * riemannZeta (1 / 2) := zt_of_ne (by norm_num)
  set Z : Finset ℂ := insert 0 ((ZS T).image (fun ρ => ρ - 1 / 2)) with hZ
  have hρne : ∀ ρ ∈ ZS T, ρ ≠ 1 ∧ ρ - 1 / 2 ≠ 0 ∧ |ρ.im| < T := by
    intro ρ hρ
    obtain ⟨hz, hre, hle⟩ := mem_ZS.mp hρ
    refine ⟨fun h => by rw [h] at hre; norm_num at hre, fun h => ?_, ?_⟩
    · have : ρ = 1 / 2 := by linear_combination h
      exact hhalf (this ▸ hz)
    · have := hnon ρ hz
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        rcases abs_eq hT.le |>.mp heq with h | h
        · exact this.1 h
        · exact this.2 h
  have hZr : ∀ z ∈ rect (-1 / 2) 2 (-T) T, f z = 0 → z ∈ Z := by
    intro z hz hfz
    rw [hZ, Finset.mem_insert]
    rcases mul_eq_zero.mp hfz with h0 | h0
    · exact Or.inl h0
    · right
      obtain ⟨h1, hzz⟩ := zt_eq_zero_iff.mp h0
      have hre : (1 / 2 + z).re = 1 / 2 :=
        RH_re_half hRH hzz (by simp; linarith [hz.1.1]) h1
      refine Finset.mem_image.mpr ⟨1 / 2 + z, mem_ZS.mpr ⟨hzz, hre, ?_⟩, by ring⟩
      have him : (1 / 2 + z).im = z.im := by simp
      rw [him, abs_le]
      exact hz.2
  have hZi : ∀ p ∈ Z, (-1 / 2 < p.re ∧ p.re < 2 ∧ -T < p.im ∧ p.im < T) ∧ f p = 0 ∧
      deriv f p ≠ 0 := by
    intro p hp
    rw [hZ, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · refine ⟨⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩, by simp [hfdef], ?_⟩
      rw [hderf, zero_mul, add_zero, add_zero, hzt_half]
      exact mul_ne_zero (by norm_num) hhalf
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hz, hre, _⟩ := mem_ZS.mp hρ
      obtain ⟨h1, h2, h3⟩ := hρne ρ hρ
      have hztρ : zt ρ = 0 := zt_eq_zero_iff.mpr ⟨h1, hz⟩
      have e : (1 / 2 : ℂ) + (ρ - 1 / 2) = ρ := by ring
      refine ⟨⟨by norm_num [hre], by norm_num [hre], ?_, ?_⟩, ?_, ?_⟩
      · simp; rw [abs_lt] at h3; linarith [h3.1]
      · simp; rw [abs_lt] at h3; linarith [h3.2]
      · simp only [hfdef, e, hztρ, mul_zero]
      · rw [hderf, e, hztρ, zero_add, deriv_zt_of_zero h1 hz]
        exact mul_ne_zero h2 (mul_ne_zero (sub_ne_zero.mpr h1) (hsimple ρ hz hre))
  have hres := bdry_resid_simple isOpen_univ hfd hhd (by norm_num) (by linarith) (subset_univ _)
    Z hZr hZi
  rw [hFx, hres]
  congr 1
  have h0n : (0 : ℂ) ∉ (ZS T).image (fun ρ => ρ - 1 / 2) := by
    intro h0
    obtain ⟨ρ, hρ, he⟩ := Finset.mem_image.mp h0
    exact (hρne ρ hρ).2.1 he
  rw [hZ, Finset.sum_insert h0n, Finset.sum_image (fun a _ b _ hab => by linear_combination hab)]
  congr 1
  · rw [hderf, zero_mul, add_zero, add_zero, hzt_half]
    simp only [hhdef, mul_zero, Complex.exp_zero, one_mul]
    field_simp
    ring
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨hz, hre, _⟩ := mem_ZS.mp hρ
    obtain ⟨h1, h2, _⟩ := hρne ρ hρ
    have e : (1 / 2 : ℂ) + (ρ - 1 / 2) = ρ := by ring
    have hztρ : zt ρ = 0 := zt_eq_zero_iff.mpr ⟨h1, hz⟩
    rw [hderf, e, hztρ, zero_add, deriv_zt_of_zero h1 hz]
    have h3 : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h4 := hsimple ρ hz hre
    simp only [hhdef]
    rw [show ρ - 1 / 2 - 1 / 2 = ρ - 1 by ring]
    field_simp

theorem explicit_identity (hRH : RiemannHypothesis)
    (hsimple : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → deriv riemannZeta ρ ≠ 0)
    (hhalf : riemannZeta (1 / 2) ≠ 0) {x T : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hnon : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∑' n : ℕ, aμ n * perronInt (x / (n : ℝ)) 2 T =
      (riemannZeta (1 / 2))⁻¹ +
      ∑ ρ ∈ ZS T, cexp (Real.log x * (ρ - 1 / 2)) / ((ρ - 1 / 2) * deriv riemannZeta ρ) +
      ((∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + T * I)) -
        (∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + ((-T : ℝ) : ℂ) * I))) / (2 * π * I) +
      (1 / (2 * π)) * ∫ y : ℝ in (-T)..T, Fx x ((-1 / 2 : ℝ) + y * I) := by
  have hR := rect_explicit hRH hsimple hhalf (x := x) hT hnon
  have hswap := perron_swap_mu hx hT
  have hline : ∀ t : ℝ, Fx x ((2 : ℝ) + t * I) =
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        (riemannZeta (1 / 2 + ((2 : ℂ) + (t : ℂ) * I)))⁻¹ := by
    intro t
    have hs : ((2 : ℝ) : ℂ) + t * I ≠ 1 / 2 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [Fx_eq hs, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
    push_cast
    ring_nf
  unfold bdry at hR
  have hRt' : (∫ t : ℝ in (-T)..T, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        (riemannZeta (1 / 2 + ((2 : ℂ) + (t : ℂ) * I)))⁻¹) =
      ∫ y : ℝ in (-T)..T, Fx x ((2 : ℝ) + y * I) :=
    intervalIntegral.integral_congr (fun t _ => (hline t).symm)
  rw [hRt'] at hswap
  rw [← hswap]
  set A := ∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + ((-T : ℝ) : ℂ) * I) with hA
  set Bt := ∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + T * I) with hBt
  set Rt := ∫ y : ℝ in (-T)..T, Fx x ((2 : ℝ) + y * I) with hRtdef
  set Lf := ∫ y : ℝ in (-T)..T, Fx x ((-1 / 2 : ℝ) + y * I) with hLf
  set Res := (riemannZeta (1 / 2))⁻¹ +
      ∑ ρ ∈ ZS T, cexp (Real.log x * (ρ - 1 / 2)) / ((ρ - 1 / 2) * deriv riemannZeta ρ) with hRes
  have hRt : Rt = 2 * π * Res + I * A - I * Bt + Lf := by
    linear_combination (-I) * hR + (Rt - Lf - 2 * π * Res) * I_sq
  rw [hRt, div_eq_mul_inv (Bt - A), mul_inv, Complex.inv_I]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate
open OMA.P386777.Hardy.DirichletDivisorProblem.HardyD2 (K K_pos norm_zeta_ge)

/-! ## Bounds for `1/ζ` on the contour (new, wBW) -/

theorem norm_inv_zeta_le_Z3 {w : ℂ} (hw : 3 / 2 ≤ w.re) : ‖(riemannZeta w)⁻¹‖ ≤ Z3 := by
  have hw1 : 1 < w.re := by linarith
  rw [← LSeries_moebius_inv hw1, LSeries]
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hle : ∀ k : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) w k‖ ≤
      1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    intro k
    rw [LSeries.norm_term_eq]
    split_ifs with hk
    · rw [hk]; simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hμ : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
        rw [show ((ArithmeticFunction.moebius k : ℤ) : ℂ) = (((ArithmeticFunction.moebius k : ℤ) : ℝ) : ℂ)
          by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hpow : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ^ w.re := Real.rpow_le_rpow_of_exponent_le hk1 hw
      have hp0 : 0 < (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      calc ‖(ArithmeticFunction.moebius k : ℂ)‖ / (k : ℝ) ^ w.re ≤ 1 / (k : ℝ) ^ w.re :=
            div_le_div_of_nonneg_right hμ (by positivity)
        _ ≤ 1 / (k : ℝ) ^ (3 / 2 : ℝ) := one_div_le_one_div_of_le hp0 hpow
  have hsn := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

theorem norm_inv_zeta_conj (w : ℂ) : ‖(riemannZeta (conj w))⁻¹‖ = ‖(riemannZeta w)⁻¹‖ := by
  rw [riemannZeta_conj, norm_inv, norm_inv, Complex.norm_conj]

/-- The reflection bound (from `norm_zeta_ge`, copied from the accepted Hardy divisor proof). -/
theorem norm_inv_zeta_reflect {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1 / 2) (h2 : 2 ≤ |w.im|)
    (hz : riemannZeta (1 - w) ≠ 0) :
    ‖(riemannZeta w)⁻¹‖ ≤ K * ‖(riemannZeta (1 - w))⁻¹‖ := by
  have h := norm_zeta_ge h0 h1 h2
  have hK := K_pos
  have hpow : 1 ≤ |w.im| ^ (1 / 2 - w.re) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hn : 0 < ‖riemannZeta (1 - w)‖ := norm_pos_iff.mpr hz
  have h' : ‖riemannZeta (1 - w)‖ / K ≤ ‖riemannZeta w‖ := by
    calc ‖riemannZeta (1 - w)‖ / K ≤ |w.im| ^ (1 / 2 - w.re) / K * ‖riemannZeta (1 - w)‖ := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hK.le
          nlinarith
      _ ≤ ‖riemannZeta w‖ := h
  have hw0 : 0 < ‖riemannZeta w‖ := lt_of_lt_of_le (div_pos hn hK) h'
  rw [norm_inv, norm_inv]
  rw [div_le_iff₀ hK] at h'
  calc ‖riemannZeta w‖⁻¹ ≤ (‖riemannZeta (1 - w)‖ / K)⁻¹ :=
        inv_anti₀ (div_pos hn hK) (by rw [div_le_iff₀ hK]; exact h')
    _ = K * ‖riemannZeta (1 - w)‖⁻¹ := by rw [inv_div]; ring

theorem inv_zeta_line_bound {T C : ℝ} (hT : 2 ≤ T)
    (hGH : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 → ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C)
    (hnz : ∀ w : ℂ, (w.im = T ∨ w.im = -T) → riemannZeta w ≠ 0) :
    ∀ w : ℂ, 0 ≤ w.re → (w.im = T ∨ w.im = -T) → ‖(riemannZeta w)⁻¹‖ ≤ K * C + C + Z3 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hGH 1 (by norm_num) (by norm_num))
  have hK := K_pos
  have hZ3 := Z3_nonneg
  have key : ∀ w : ℂ, 0 ≤ w.re → w.im = T → ‖(riemannZeta w)⁻¹‖ ≤ K * C + C + Z3 := by
    intro w hre him
    have hw : w = (w.re : ℂ) + T * I := by
      apply Complex.ext <;> simp [him]
    rcases le_or_gt (3 / 2) w.re with h32 | h32
    · have := norm_inv_zeta_le_Z3 h32
      nlinarith [mul_nonneg hK.le hC0]
    rcases le_or_gt (1 / 2) w.re with h12 | h12
    · have := hGH w.re h12 h32.le
      rw [← hw] at this
      nlinarith [mul_nonneg hK.le hC0]
    · have hz1 : riemannZeta (1 - w) ≠ 0 := hnz (1 - w) (Or.inr (by simp [him]))
      have hr := norm_inv_zeta_reflect hre h12.le (by rw [him, abs_of_pos (by linarith)]; exact hT)
        hz1
      have hconj : conj (1 - w) = ((1 - w.re : ℝ) : ℂ) + T * I := by
        apply Complex.ext <;> simp [him]
      have h2 := hGH (1 - w.re) (by linarith) (by linarith)
      rw [← hconj, norm_inv_zeta_conj] at h2
      have : ‖(riemannZeta w)⁻¹‖ ≤ K * C := hr.trans (mul_le_mul_of_nonneg_left h2 hK.le)
      linarith
  intro w hre him
  rcases him with him | him
  · exact key w hre him
  · have := key (conj w) (by simpa using hre) (by simp [him])
    rwa [norm_inv_zeta_conj] at this

/-! ### The left line `Re s = -1/2` -/

noncomputable def gL (t : ℝ) : ℂ := (((-1 / 2 : ℂ) + t * I) * riemannZeta (t * I))⁻¹

theorem zeta_ne_zero_imag (hRH : RiemannHypothesis) (t : ℝ) : riemannZeta ((t : ℂ) * I) ≠ 0 := by
  intro h
  have hne : (t : ℂ) * I ≠ 1 := by
    intro h1; have := congrArg Complex.re h1; simp at this
  have := RH_re_half hRH h (by simp) hne
  simp at this

theorem continuous_gL (hRH : RiemannHypothesis) : Continuous gL := by
  have hz : Continuous fun t : ℝ => riemannZeta ((t : ℂ) * I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hne : (t : ℂ) * I ≠ 1 := by
      intro h1; have := congrArg Complex.re h1; simp at this
    exact ContinuousAt.comp (x := t) (g := riemannZeta) (f := fun t : ℝ => (t : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  unfold gL
  refine Continuous.inv₀ ((by fun_prop : Continuous fun t : ℝ => (-1 / 2 : ℂ) + t * I).mul hz)
    (fun t => mul_ne_zero ?_ (zeta_ne_zero_imag hRH t))
  intro h; have := congrArg Complex.re h; simp at this

theorem norm_gL_le (hRH : RiemannHypothesis) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hinv1 : ∀ t : ℝ, 1 ≤ |t| → ‖(riemannZeta (1 + t * I))⁻¹‖ ≤ C₁ * (|t| + 2) ^ (1 / 16 : ℝ))
    {t : ℝ} (ht : 2 ≤ |t|) : ‖gL t‖ ≤ 6 * K * C₁ * (1 + |t|) ^ (-(5 / 4 : ℝ)) := by
  have hK := K_pos
  set a := |t| with ha
  have ha2 : 2 ≤ a := ht
  have ha0 : 0 < a := by linarith
  -- the three factors
  have hlin : a ≤ ‖(-1 / 2 : ℂ) + t * I‖ := by
    have := abs_im_le_norm ((-1 / 2 : ℂ) + t * I)
    simpa [ha] using this
  have hrefl := norm_zeta_ge (s := (t : ℂ) * I) (by simp) (by simp) (by simpa using ht)
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, mul_re,
    sub_zero, zero_sub] at hrefl
  have hconj : conj (1 - (t : ℂ) * I) = 1 + t * I := by
    apply Complex.ext <;> simp
  have hz1 : riemannZeta (1 + t * I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp)
  have hn1 : ‖riemannZeta (1 - (t : ℂ) * I)‖ = ‖riemannZeta (1 + t * I)‖ := by
    rw [← hconj, riemannZeta_conj, Complex.norm_conj]
  have hb := hinv1 t (by linarith)
  rw [norm_inv] at hb
  have hz1n : 0 < ‖riemannZeta (1 + t * I)‖ := norm_pos_iff.mpr hz1
  have hP : 0 < (a + 2) ^ (1 / 16 : ℝ) := by positivity
  have hlow1 : 1 / (C₁ * (a + 2) ^ (1 / 16 : ℝ)) ≤ ‖riemannZeta (1 + t * I)‖ := by
    rw [div_le_iff₀ (by positivity)]
    rw [inv_le_iff_one_le_mul₀ hz1n] at hb
    linarith
  have hsq : 0 < a ^ (1 / 2 : ℝ) := by positivity
  -- lower bound for `‖ζ(it)‖`
  have hlowz : a ^ (1 / 2 : ℝ) / K * (1 / (C₁ * (a + 2) ^ (1 / 16 : ℝ))) ≤
      ‖riemannZeta ((t : ℂ) * I)‖ := by
    calc a ^ (1 / 2 : ℝ) / K * (1 / (C₁ * (a + 2) ^ (1 / 16 : ℝ)))
        ≤ a ^ (1 / 2 : ℝ) / K * ‖riemannZeta (1 - (t : ℂ) * I)‖ := by
          rw [hn1]; gcongr
      _ ≤ _ := by simpa [ha] using hrefl
  have hden : a * (a ^ (1 / 2 : ℝ) / K * (1 / (C₁ * (a + 2) ^ (1 / 16 : ℝ)))) ≤
      ‖((-1 / 2 : ℂ) + t * I) * riemannZeta ((t : ℂ) * I)‖ := by
    rw [norm_mul]
    exact mul_le_mul hlin hlowz (by positivity) (norm_nonneg _)
  have hgL : ‖gL t‖ ≤ K * C₁ * (a + 2) ^ (1 / 16 : ℝ) / (a * a ^ (1 / 2 : ℝ)) := by
    unfold gL
    rw [norm_inv]
    have hpos : 0 < a * (a ^ (1 / 2 : ℝ) / K * (1 / (C₁ * (a + 2) ^ (1 / 16 : ℝ)))) := by
      positivity
    calc ‖((-1 / 2 : ℂ) + t * I) * riemannZeta ((t : ℂ) * I)‖⁻¹
        ≤ (a * (a ^ (1 / 2 : ℝ) / K * (1 / (C₁ * (a + 2) ^ (1 / 16 : ℝ)))))⁻¹ :=
          inv_anti₀ hpos hden
      _ = (a * a ^ (1 / 2 : ℝ) / (K * C₁ * (a + 2) ^ (1 / 16 : ℝ)))⁻¹ := by
          have := hK.ne'; have := hC₁.ne'; have := hP.ne'; have := hsq.ne'
          congr 1
          field_simp
      _ = K * C₁ * (a + 2) ^ (1 / 16 : ℝ) / (a * a ^ (1 / 2 : ℝ)) := inv_div _ _
  -- rpow bookkeeping
  set b := 1 + a with hb'
  have hb3 : 3 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : (a + 2) ^ (1 / 16 : ℝ) ≤ 2 * b ^ (1 / 16 : ℝ) := by
    calc (a + 2) ^ (1 / 16 : ℝ) ≤ (2 * b) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 ^ (1 / 16 : ℝ) * b ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hb0.le
      _ ≤ 2 * b ^ (1 / 16 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h2 : b ^ (3 / 2 : ℝ) ≤ 3 * (a * a ^ (1 / 2 : ℝ)) := by
    have e1 : a * a ^ (1 / 2 : ℝ) = a ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha0, Real.rpow_one]
    rw [e1]
    have hab : b ≤ 2 * a := by linarith
    calc b ^ (3 / 2 : ℝ) ≤ (2 * a) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hb0.le hab (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) ha0.le
      _ ≤ 3 * a ^ (3 / 2 : ℝ) := by
          gcongr
          have hsq2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
  have h3 : b ^ (1 / 16 : ℝ) / b ^ (3 / 2 : ℝ) ≤ b ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_sub hb0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hden0 : 0 < a * a ^ (1 / 2 : ℝ) := by positivity
  have hb32 : 0 < b ^ (3 / 2 : ℝ) := by positivity
  calc ‖gL t‖ ≤ K * C₁ * (a + 2) ^ (1 / 16 : ℝ) / (a * a ^ (1 / 2 : ℝ)) := hgL
    _ ≤ K * C₁ * (2 * b ^ (1 / 16 : ℝ)) / (b ^ (3 / 2 : ℝ) / 3) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
    _ = 6 * K * C₁ * (b ^ (1 / 16 : ℝ) / b ^ (3 / 2 : ℝ)) := by field_simp; ring
    _ ≤ 6 * K * C₁ * b ^ (-(5 / 4 : ℝ)) := by gcongr

theorem integrable_gL (hRH : RiemannHypothesis) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hinv1 : ∀ t : ℝ, 1 ≤ |t| → ‖(riemannZeta (1 + t * I))⁻¹‖ ≤ C₁ * (|t| + 2) ^ (1 / 16 : ℝ)) :
    Integrable gL := by
  have hc := continuous_gL hRH
  have h1 : IntegrableOn gL (Icc (-2) 2) := hc.integrableOn_Icc
  have hbi : Integrable (fun t : ℝ => 6 * K * C₁ * (1 + |t|) ^ (-(5 / 4 : ℝ))) := by
    have := (Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow (r := 5 / 4) (by norm_num) 0).const_mul (6 * K * C₁)
    simpa using this
  have h2 : IntegrableOn gL (Icc (-2) 2)ᶜ := by
    refine hbi.integrableOn.mono' hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (Eventually.of_forall fun t ht => ?_)
    have ht' : 2 ≤ |t| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact norm_gL_le hRH hC₁ hinv1 ht'
  rw [← integrableOn_univ, ← union_compl_self (Icc (-2 : ℝ) 2)]
  exact h1.union h2

theorem Fx_left (x : ℝ) (t : ℝ) :
    Fx x ((-1 / 2 : ℝ) + t * I) = cexp (Real.log x * ((-1 / 2 : ℝ) + t * I)) * gL t := by
  have hs : ((-1 / 2 : ℝ) : ℂ) + t * I ≠ 1 / 2 := by
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  rw [Fx_eq hs, gL]
  have e : (1 / 2 : ℂ) + (((-1 / 2 : ℝ) : ℂ) + t * I) = t * I := by push_cast; ring
  rw [e, mul_inv]
  push_cast
  ring

theorem norm_left_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) (hint : Integrable gL) (T : ℝ) (hT : 0 ≤ T) :
    ‖(1 / (2 * π)) * ∫ y : ℝ in (-T)..T, Fx x ((-1 / 2 : ℝ) + y * I)‖ ≤
      (1 / (2 * π)) * ∫ y : ℝ, ‖gL y‖ := by
  have hx0 : 0 < x := by linarith
  have hpt : ∀ y : ℝ, ‖Fx x ((-1 / 2 : ℝ) + y * I)‖ ≤ ‖gL y‖ := by
    intro y
    rw [Fx_left, norm_mul, Complex.norm_exp]
    have : (Real.log x * (((-1 / 2 : ℝ) : ℂ) + y * I)).re = Real.log x * (-1 / 2) := by simp
    rw [this]
    have hl := Real.log_nonneg hx
    have he : Real.exp (Real.log x * (-1 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (Real.log x * (-1 / 2)) * ‖gL y‖ ≤ 1 * ‖gL y‖ := by gcongr
      _ = ‖gL y‖ := one_mul _
  have hπ : 0 < 2 * π := by positivity
  rw [norm_mul, show ‖(1 / (2 * (π : ℂ)))‖ = 1 / (2 * π) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  gcongr
  calc ‖∫ y : ℝ in (-T)..T, Fx x ((-1 / 2 : ℝ) + y * I)‖
      ≤ ∫ y : ℝ in (-T)..T, ‖Fx x ((-1 / 2 : ℝ) + y * I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ y : ℝ in (-T)..T, ‖gL y‖ := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · have hcF : Continuous fun y : ℝ => Fx x ((-1 / 2 : ℝ) + y * I) := by
            have : (fun y : ℝ => Fx x ((-1 / 2 : ℝ) + y * I)) =
                fun y : ℝ => cexp (Real.log x * ((-1 / 2 : ℝ) + y * I)) * gL y := by
              ext y; exact Fx_left x y
            rw [this]
            exact (by fun_prop : Continuous fun y : ℝ =>
              cexp (Real.log x * ((-1 / 2 : ℝ) + y * I))).mul (continuous_gL hRH)
          exact hcF.norm.intervalIntegrable _ _
        · exact hint.norm.intervalIntegrable
        · intro y _; exact hpt y
    _ ≤ ∫ y : ℝ, ‖gL y‖ := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral hint.norm (Eventually.of_forall fun y => norm_nonneg _)

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate

/-! ## Zero counts in unit windows and the kernel sum (new, wBW) -/

theorem landau_count {t : ℝ} (ht : 20 ≤ t) : ∃ Z : Finset ℂ,
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → |ρ.im - t| ≤ 1 / 2 → ρ ∈ Z) ∧
    (Z.card : ℝ) ≤ 20 * (Real.log (3 * KA) + Real.log t) := by
  have hKA := KA_ge
  have ht0 : 0 < t := by linarith
  set c : ℂ := 2 + t * I with hc
  have hball : DifferentiableOn ℂ riemannZeta (ball c 3) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [mem_ball, dist_eq_norm, h] at hz
      have h1 := abs_im_le_norm (1 - c)
      have e : (1 - c).im = -t := by rw [hc]; simp
      rw [e, abs_neg, abs_of_pos ht0] at h1
      linarith
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hcn : 1 / 3 ≤ ‖riemannZeta c‖ := zeta_norm_ge t
  have hc0 : riemannZeta c ≠ 0 := by
    intro h; rw [h, norm_zero] at hcn; norm_num at hcn
  have hM : ∀ z ∈ closedBall c (5 / 2), ‖riemannZeta z‖ ≤ KA * t := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_re_le_norm (z - c)
    have h2 := abs_im_le_norm (z - c)
    have e1 : (z - c).re = z.re - 2 := by rw [hc]; simp
    have e2 : (z - c).im = z.im - t := by rw [hc]; simp
    rw [e1] at h1
    rw [e2] at h2
    exact zeta_bound_lin ht (by linarith [neg_abs_le (z.re - 2)]) (by linarith)
  have hM1 : 1 ≤ KA * t := by nlinarith
  obtain ⟨Z, hZiff, hZord, hN, _⟩ := landau hball hc0 hM1 hM
  refine ⟨Z, fun ρ hρ hre him => (hZiff ρ).mpr ⟨?_, hρ⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (ρ - c).re = ρ.re - 2 := by rw [hc]; simp
    have e2 : (ρ - c).im = ρ.im - t := by rw [hc]; simp
    rw [e1, e2, hre]
    norm_num
    linarith
  · have hcard : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have := hZord ρ hρ
      have h1 : 1 ≤ analyticOrderNatAt riemannZeta ρ := Nat.one_le_iff_ne_zero.mpr this
      exact_mod_cast h1
    set ℓ := Real.log (KA * t / ‖riemannZeta c‖) with hℓ
    have hcn0 : 0 < ‖riemannZeta c‖ := by linarith
    have hℓa : ℓ ≤ Real.log (3 * KA) + Real.log t := by
      rw [hℓ, ← Real.log_mul (by positivity) ht0.ne']
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hcn0]
      nlinarith
    have hℓ0 : 0 ≤ ℓ := by
      rw [hℓ]
      apply Real.log_nonneg
      rw [le_div_iff₀ hcn0, one_mul]
      exact hM c (mem_closedBall_self (by norm_num))
    have hl := log_20_19_ge
    have hl0 : 0 < Real.log (20 / 19) := by linarith
    have hq : ℓ / Real.log (20 / 19) ≤ 20 * ℓ := by
      rw [div_le_iff₀ hl0]; nlinarith
    linarith

theorem zero_count (hRH : RiemannHypothesis) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ F : Finset ℂ,
    (∀ ρ ∈ F, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2) → ∀ t : ℝ,
      ((F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1)).card : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  classical
  have hKA := KA_ge
  set a := Real.log (3 * KA) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  set N₀ : ℝ := ((ZS 22).card : ℝ) with hN₀
  refine ⟨20 * (a + 1) + N₀, by positivity, fun F hF t => ?_⟩
  have hL1 : 1 ≤ Real.log (|t| + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have := abs_nonneg t
    linarith
  have hfin : ∀ t' : ℝ, 20 ≤ t' → t' ≤ |t| + 1 →
      20 * (a + Real.log t') ≤ 20 * (a + 1) * Real.log (|t| + 3) := by
    intro t' h1 h2
    have : Real.log t' ≤ Real.log (|t| + 3) := Real.log_le_log (by linarith) (by linarith)
    nlinarith
  rcases le_or_gt 21 t with ht | ht
  · -- right windows
    obtain ⟨Z, hZ, hcard⟩ := landau_count (t := t + 1 / 2) (by linarith)
    have hsub : F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1) ⊆ Z := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, hre⟩ := hF ρ hρ.1
      exact hZ ρ hz hre (by rw [abs_le]; constructor <;> linarith [hρ.2.1, hρ.2.2])
    have h1 := Finset.card_le_card hsub
    have h2 := hfin (t + 1 / 2) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    have h3 : (0 : ℝ) ≤ N₀ * Real.log (|t| + 3) := by positivity
    calc ((F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1)).card : ℝ) ≤ Z.card := by exact_mod_cast h1
      _ ≤ _ := by nlinarith
  rcases le_or_gt t (-22) with ht' | ht'
  · -- left windows, by conjugation
    obtain ⟨Z, hZ, hcard⟩ := landau_count (t := -t - 1 / 2) (by linarith)
    have hsub : (F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1)).image (starRingEnd ℂ) ⊆ Z := by
      intro ρ' hρ'
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hρ'
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, hre⟩ := hF ρ hρ.1
      refine hZ _ (by rw [riemannZeta_conj, hz, map_zero]) (by simp [hre]) ?_
      simp only [conj_im]
      rw [abs_le]; constructor <;> linarith [hρ.2.1, hρ.2.2]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (RingHom.injective _)] at h1
    have h2 := hfin (-t - 1 / 2) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
    have h3 : (0 : ℝ) ≤ N₀ * Real.log (|t| + 3) := by positivity
    calc ((F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1)).card : ℝ) ≤ Z.card := by exact_mod_cast h1
      _ ≤ _ := by nlinarith
  · -- middle windows
    have hsub : F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1) ⊆ ZS 22 := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, hre⟩ := hF ρ hρ.1
      exact mem_ZS.mpr ⟨hz, hre, by rw [abs_le]; constructor <;> linarith [hρ.2.1, hρ.2.2]⟩
    have h1 := Finset.card_le_card hsub
    have h3 : (0 : ℝ) ≤ 20 * (a + 1) * Real.log (|t| + 3) := by positivity
    calc ((F.filter (fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + 1)).card : ℝ) ≤ N₀ := by
          rw [hN₀]; exact_mod_cast h1
      _ ≤ N₀ * Real.log (|t| + 3) := le_mul_of_one_le_right (by positivity) hL1
      _ ≤ _ := by nlinarith

theorem summable_shell : Summable (fun n : ℕ => ((n : ℝ) + 2) * Real.exp 1 * Real.exp (-(n : ℝ))) := by
  have hr : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hr; exact hr)
  have h3 := (h1.add (h2.mul_left 2)).mul_left (Real.exp 1)
  refine h3.congr fun n => ?_
  have e : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e]
  simp only [pow_one]
  ring

theorem kernel_sum (hRH : RiemannHypothesis) : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ F : Finset ℂ,
    (∀ ρ ∈ F, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2) → ∀ γ : ℝ,
      ∑ ρ ∈ F, Real.exp (-(γ - ρ.im) ^ 2 / 4) ≤ B₁ * Real.log (|γ| + 3) := by
  classical
  obtain ⟨A₀, hA₀, hcount⟩ := zero_count hRH
  set S := ∑' n : ℕ, ((n : ℝ) + 2) * Real.exp 1 * Real.exp (-(n : ℝ)) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨2 * A₀ * S, by positivity, fun F hF γ => ?_⟩
  set L := Real.log (|γ| + 3) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have := abs_nonneg γ
    linarith
  set sh : ℂ → ℕ := fun ρ => ⌊|ρ.im - γ|⌋₊ with hsh
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image sh) (g := sh)
    (fun ρ hρ => Finset.mem_image_of_mem sh hρ)]
  have hfib : ∀ n : ℕ, ∑ ρ ∈ F.filter (fun ρ => sh ρ = n), Real.exp (-(γ - ρ.im) ^ 2 / 4) ≤
      2 * A₀ * L * (((n : ℝ) + 2) * Real.exp 1 * Real.exp (-(n : ℝ))) := by
    intro n
    have hterm : ∀ ρ ∈ F.filter (fun ρ => sh ρ = n),
        Real.exp (-(γ - ρ.im) ^ 2 / 4) ≤ Real.exp 1 * Real.exp (-(n : ℝ)) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hn : (n : ℝ) ≤ |ρ.im - γ| := by
        rw [← hρ.2]; exact Nat.floor_le (abs_nonneg _)
      have hsq : (n : ℝ) ^ 2 ≤ (γ - ρ.im) ^ 2 := by
        rw [← sq_abs (γ - ρ.im), abs_sub_comm]
        exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    have hsub : F.filter (fun ρ => sh ρ = n) ⊆
        F.filter (fun ρ => γ + n ≤ ρ.im ∧ ρ.im ≤ γ + n + 1) ∪
        F.filter (fun ρ => (γ - n - 1) ≤ ρ.im ∧ ρ.im ≤ (γ - n - 1) + 1) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have h1 : (n : ℝ) ≤ |ρ.im - γ| := by rw [← hρ.2]; exact Nat.floor_le (abs_nonneg _)
      have h2 : |ρ.im - γ| < n + 1 := by rw [← hρ.2]; exact Nat.lt_floor_add_one _
      rcases le_or_gt γ ρ.im with hg | hg
      · rw [abs_of_nonneg (by linarith)] at h1 h2
        left; exact ⟨hρ.1, by linarith, by linarith⟩
      · rw [abs_of_neg (by linarith)] at h1 h2
        right; exact ⟨hρ.1, by linarith, by linarith⟩
    have hc1 := hcount F hF (γ + n)
    have hc2 := hcount F hF (γ - n - 1)
    have hlog : ∀ u : ℝ, |u| ≤ |γ| + n + 1 → Real.log (|u| + 3) ≤ L * ((n : ℝ) + 2) := by
      intro u hu
      have h1 : Real.log (|u| + 3) ≤ Real.log ((|γ| + 3) * ((n : ℝ) + 2)) :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg γ])
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have h2 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 2 by positivity)
        linarith
      nlinarith
    have hl1 := hlog (γ + n) (by
      calc |γ + n| ≤ |γ| + |(n : ℝ)| := abs_add_le _ _
        _ ≤ |γ| + n + 1 := by rw [Nat.abs_cast]; linarith)
    have hl2 := hlog (γ - n - 1) (by
      calc |γ - n - 1| ≤ |γ| + |(n : ℝ) + 1| := by
            rw [show γ - n - 1 = γ - ((n : ℝ) + 1) by ring]; exact abs_sub _ _
        _ = |γ| + n + 1 := by rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]; ring)
    have hcard : ((F.filter (fun ρ => sh ρ = n)).card : ℝ) ≤ 2 * A₀ * L * ((n : ℝ) + 2) := by
      have h := Finset.card_le_card hsub
      have h' := Finset.card_union_le (F.filter (fun ρ => γ + n ≤ ρ.im ∧ ρ.im ≤ γ + n + 1))
        (F.filter (fun ρ => (γ - n - 1) ≤ ρ.im ∧ ρ.im ≤ (γ - n - 1) + 1))
      have h'' : ((F.filter (fun ρ => sh ρ = n)).card : ℝ) ≤
          (F.filter (fun ρ => γ + n ≤ ρ.im ∧ ρ.im ≤ γ + n + 1)).card +
          (F.filter (fun ρ => (γ - n - 1) ≤ ρ.im ∧ ρ.im ≤ (γ - n - 1) + 1)).card := by
        exact_mod_cast h.trans h'
      nlinarith [mul_le_mul_of_nonneg_left hl1 hA₀, mul_le_mul_of_nonneg_left hl2 hA₀]
    calc ∑ ρ ∈ F.filter (fun ρ => sh ρ = n), Real.exp (-(γ - ρ.im) ^ 2 / 4)
        ≤ ∑ ρ ∈ F.filter (fun ρ => sh ρ = n), Real.exp 1 * Real.exp (-(n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((F.filter (fun ρ => sh ρ = n)).card : ℝ) * (Real.exp 1 * Real.exp (-(n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * A₀ * L * ((n : ℝ) + 2)) * (Real.exp 1 * Real.exp (-(n : ℝ))) := by
          gcongr
      _ = 2 * A₀ * L * (((n : ℝ) + 2) * Real.exp 1 * Real.exp (-(n : ℝ))) := by ring
  calc ∑ n ∈ F.image sh, ∑ ρ ∈ F.filter (fun ρ => sh ρ = n), Real.exp (-(γ - ρ.im) ^ 2 / 4)
      ≤ ∑ n ∈ F.image sh, 2 * A₀ * L * (((n : ℝ) + 2) * Real.exp 1 * Real.exp (-(n : ℝ))) :=
        Finset.sum_le_sum fun n _ => hfib n
    _ = 2 * A₀ * L * ∑ n ∈ F.image sh, ((n : ℝ) + 2) * Real.exp 1 * Real.exp (-(n : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * A₀ * L * S := by
        gcongr
        exact summable_shell.sum_le_tsum _ (fun n _ => by positivity)
    _ = 2 * A₀ * S * L := by ring

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate

/-! ## The negative moment hypothesis gives `∑ log(|γ|+3)/(γ² |ζ'(ρ)|²) < ∞` (new, wBW) -/

theorem finite_PZ_le (T : ℝ) :
    {z : OMA.S_mo_386777.PositiveZetaZero | z.val.im ≤ T}.Finite := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-|T|) |T|) := isCompact_Icc.reProdIm isCompact_Icc
  have hfin := hK.inter_riemannZetaZeros_finite
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro z hz
  obtain ⟨hz0, him⟩ := z.2
  have hre0 := zero_re_pos hz0 him.ne'
  have hre1 : z.val.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz0
  have hzT : z.val.im ≤ T := hz
  refine ⟨⟨⟨hre0.le, hre1.le⟩, ?_, ?_⟩, hz0⟩
  · linarith [abs_nonneg T]
  · linarith [le_abs_self T]

theorem summable_IDM (T : ℝ) :
    Summable (fun z : OMA.S_mo_386777.PositiveZetaZero =>
      if z.val.im ≤ T then ‖deriv riemannZeta z.val‖⁻¹ ^ 2 else 0) := by
  apply summable_of_finite_support
  refine (finite_PZ_le T).subset fun z hz => ?_
  by_contra h
  exact hz (if_neg h)

theorem sum_le_IDM {S : Finset ℂ} {T : ℝ}
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T) :
    ∑ ρ ∈ S, ‖deriv riemannZeta ρ‖⁻¹ ^ 2 ≤ OMA.S_mo_386777.inverseDerivativeMoment T := by
  classical
  unfold OMA.S_mo_386777.inverseDerivativeMoment
  let e : {x // x ∈ S} ↪ OMA.S_mo_386777.PositiveZetaZero :=
    ⟨fun x => ⟨x.1, (hS x.1 x.2).1, (hS x.1 x.2).2.1⟩, fun a b h => by
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact this⟩
  have h1 : ∑ ρ ∈ S, ‖deriv riemannZeta ρ‖⁻¹ ^ 2 =
      ∑ z ∈ S.attach.map e,
        (if z.val.im ≤ T then ‖deriv riemannZeta z.val‖⁻¹ ^ 2 else 0) := by
    rw [Finset.sum_map, ← Finset.sum_attach S (fun ρ => ‖deriv riemannZeta ρ‖⁻¹ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = if x.1.im ≤ T then ‖deriv riemannZeta x.1‖⁻¹ ^ 2 else 0
    rw [if_pos (hS x.1 x.2).2.2]
  rw [h1]
  exact (summable_IDM T).sum_le_tsum (S.attach.map e) (fun z _ => by split_ifs <;> positivity)

/-- The weight of a zero in the mean-square bound. -/
noncomputable def wz (ρ : ℂ) : ℝ := Real.log (|ρ.im| + 3) / (ρ.im ^ 2 * ‖deriv riemannZeta ρ‖ ^ 2)

theorem wz_nonneg (ρ : ℂ) : 0 ≤ wz ρ := by
  unfold wz
  apply div_nonneg (Real.log_nonneg (by linarith [abs_nonneg ρ.im])) (by positivity)

theorem wz_conj (ρ : ℂ) : wz (conj ρ) = wz ρ := by
  unfold wz
  rw [deriv_zeta_conj, Complex.norm_conj, conj_im, abs_neg, neg_sq]

theorem mem_ZS_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ ZS T) : conj ρ ∈ ZS T := by
  obtain ⟨hz, hre, hle⟩ := mem_ZS.mp h
  exact mem_ZS.mpr ⟨by rw [riemannZeta_conj, hz, map_zero], by simp [hre], by simpa using hle⟩

theorem summable_dyadic {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 3) * r ^ j) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_geometric_of_lt_one hr0 hr1
  refine (h1.add (h2.mul_left 3)).congr fun j => ?_
  simp only [pow_one]
  ring

theorem J_sum (hJ : ∃ θ C : ℝ, θ < 2 ∧ 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      OMA.S_mo_386777.inverseDerivativeMoment T ≤ C * T ^ θ) :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ T : ℝ, ∑ ρ ∈ ZS T, wz ρ ≤ B₂ := by
  classical
  obtain ⟨θ, C, hθ, hC, hJb⟩ := hJ
  set r : ℝ := (2 : ℝ) ^ θ / 4 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by norm_num)]
    calc (2 : ℝ) ^ θ < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hθ
      _ = 4 := by norm_num
  set D := ∑' j : ℕ, ((j : ℝ) + 3) * r ^ j with hD
  have hD0 : 0 ≤ D := tsum_nonneg fun j => by positivity
  set E₀ := ∑ ρ ∈ (ZS 1).filter (fun ρ => 0 < ρ.im ∧ ρ.im < 1), wz ρ with hE₀
  have hE₀0 : 0 ≤ E₀ := Finset.sum_nonneg fun ρ _ => wz_nonneg ρ
  have h2θ : 0 < (2 : ℝ) ^ θ := by positivity
  -- the positive half
  have hpos : ∀ T : ℝ, ∑ ρ ∈ (ZS T).filter (fun ρ => 0 < ρ.im), wz ρ ≤ E₀ + C * 2 ^ θ * D := by
    intro T
    rw [← Finset.sum_filter_add_sum_filter_not ((ZS T).filter (fun ρ => 0 < ρ.im))
      (fun ρ => ρ.im < 1)]
    gcongr
    · -- small ordinates
      rw [Finset.filter_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ρ hρ
        rw [Finset.mem_filter] at hρ ⊢
        obtain ⟨hz, hre, _⟩ := mem_ZS.mp hρ.1
        refine ⟨mem_ZS.mpr ⟨hz, hre, ?_⟩, hρ.2⟩
        rw [abs_of_pos hρ.2.1]; exact hρ.2.2.le
      · intro ρ _ _; exact wz_nonneg ρ
    · -- dyadic shells
      set G := ((ZS T).filter (fun ρ => 0 < ρ.im)).filter (fun ρ => ¬ ρ.im < 1) with hG
      set sh : ℂ → ℕ := fun ρ => Nat.log 2 ⌊ρ.im⌋₊ with hsh
      rw [← Finset.sum_fiberwise_of_maps_to (s := G) (t := G.image sh) (g := sh)
        (fun ρ hρ => Finset.mem_image_of_mem sh hρ)]
      have hfib : ∀ j : ℕ, ∑ ρ ∈ G.filter (fun ρ => sh ρ = j), wz ρ ≤
          C * 2 ^ θ * (((j : ℝ) + 3) * r ^ j) := by
        intro j
        have hmem : ∀ ρ ∈ G.filter (fun ρ => sh ρ = j), riemannZeta ρ = 0 ∧ 1 ≤ ρ.im ∧
            (2 : ℝ) ^ j ≤ ρ.im ∧ ρ.im < 2 ^ (j + 1) := by
          intro ρ hρ
          simp only [hG, Finset.mem_filter] at hρ
          obtain ⟨⟨⟨hZS, hpos⟩, hge⟩, hj⟩ := hρ
          have h1 : 1 ≤ ρ.im := not_lt.mp hge
          obtain ⟨hz, _, _⟩ := mem_ZS.mp hZS
          have hm1 : 1 ≤ ⌊ρ.im⌋₊ := Nat.one_le_iff_ne_zero.mpr
            (by intro h0; rw [Nat.floor_eq_zero] at h0; linarith)
          have hlo : 2 ^ j ≤ ⌊ρ.im⌋₊ := by
            rw [← hj]; exact Nat.pow_log_le_self 2 (by omega)
          have hhi : ⌊ρ.im⌋₊ < 2 ^ (j + 1) := by
            rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
          refine ⟨hz, h1, ?_, ?_⟩
          · have : ((2 ^ j : ℕ) : ℝ) ≤ ρ.im :=
              le_trans (by exact_mod_cast hlo) (Nat.floor_le (by linarith))
            exact_mod_cast this
          · have h2 : ρ.im < (⌊ρ.im⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h3 : ((⌊ρ.im⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
            push_cast at h3
            linarith
        have hw : ∀ ρ ∈ G.filter (fun ρ => sh ρ = j),
            wz ρ ≤ ((j : ℝ) + 3) / 4 ^ j * ‖deriv riemannZeta ρ‖⁻¹ ^ 2 := by
          intro ρ hρ
          obtain ⟨_, h1, hlo, hhi⟩ := hmem ρ hρ
          have hγ0 : 0 < ρ.im := by linarith
          unfold wz
          rw [abs_of_pos hγ0]
          have hlog : Real.log (ρ.im + 3) ≤ (j : ℝ) + 3 := by
            have hb : ρ.im + 3 ≤ (2 : ℝ) ^ (j + 3) := by
              have : (2 : ℝ) ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
              have h22 : (2 : ℝ) ≤ 2 ^ (j + 1) := by
                calc (2 : ℝ) = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            calc Real.log (ρ.im + 3) ≤ Real.log ((2 : ℝ) ^ (j + 3)) :=
                  Real.log_le_log (by linarith) hb
              _ = ((j + 3 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
              _ ≤ ((j + 3 : ℕ) : ℝ) * 1 := by
                  gcongr
                  have := Real.log_two_lt_d9
                  linarith
              _ = (j : ℝ) + 3 := by push_cast; ring
          have hsq : (4 : ℝ) ^ j ≤ ρ.im ^ 2 := by
            calc (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
              _ ≤ ρ.im ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
          rw [inv_pow]
          have e : Real.log (ρ.im + 3) / (ρ.im ^ 2 * ‖deriv riemannZeta ρ‖ ^ 2) =
              Real.log (ρ.im + 3) / ρ.im ^ 2 * (‖deriv riemannZeta ρ‖ ^ 2)⁻¹ := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]
          rw [e]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hlog (by positivity) hsq) (by positivity)
        have hJj := hJb ((2 : ℝ) ^ (j + 1)) (one_le_pow₀ (by norm_num))
        have hS := sum_le_IDM (S := G.filter (fun ρ => sh ρ = j)) (T := (2 : ℝ) ^ (j + 1))
          (fun ρ hρ => by
            obtain ⟨hz, h1, _, hhi⟩ := hmem ρ hρ
            exact ⟨hz, by linarith, hhi.le⟩)
        have hpow : ((2 : ℝ) ^ (j + 1)) ^ θ = 2 ^ θ * ((2 : ℝ) ^ θ) ^ j := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
        calc ∑ ρ ∈ G.filter (fun ρ => sh ρ = j), wz ρ
            ≤ ∑ ρ ∈ G.filter (fun ρ => sh ρ = j),
                ((j : ℝ) + 3) / 4 ^ j * ‖deriv riemannZeta ρ‖⁻¹ ^ 2 := Finset.sum_le_sum hw
          _ = ((j : ℝ) + 3) / 4 ^ j * ∑ ρ ∈ G.filter (fun ρ => sh ρ = j),
                ‖deriv riemannZeta ρ‖⁻¹ ^ 2 := by rw [Finset.mul_sum]
          _ ≤ ((j : ℝ) + 3) / 4 ^ j * (C * ((2 : ℝ) ^ (j + 1)) ^ θ) := by
              gcongr
              exact hS.trans hJj
          _ = C * 2 ^ θ * (((j : ℝ) + 3) * r ^ j) := by
              rw [hpow, hr, div_pow]
              field_simp
      calc ∑ j ∈ G.image sh, ∑ ρ ∈ G.filter (fun ρ => sh ρ = j), wz ρ
          ≤ ∑ j ∈ G.image sh, C * 2 ^ θ * (((j : ℝ) + 3) * r ^ j) :=
            Finset.sum_le_sum fun j _ => hfib j
        _ = C * 2 ^ θ * ∑ j ∈ G.image sh, ((j : ℝ) + 3) * r ^ j := by rw [Finset.mul_sum]
        _ ≤ C * 2 ^ θ * D := by
            gcongr
            exact (summable_dyadic hr0 hr1).sum_le_tsum _ (fun j _ => by positivity)
  refine ⟨2 * (E₀ + C * 2 ^ θ * D), by positivity, fun T => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not (ZS T) (fun ρ => 0 < ρ.im)]
  have hneg : ∑ ρ ∈ (ZS T).filter (fun ρ => ¬ 0 < ρ.im), wz ρ ≤
      ∑ ρ ∈ (ZS T).filter (fun ρ => 0 < ρ.im), wz ρ := by
    have hsub1 : (ZS T).filter (fun ρ => ρ.im < 0) ⊆ (ZS T).filter (fun ρ => ¬ 0 < ρ.im) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      exact ⟨hρ.1, not_lt.mpr hρ.2.le⟩
    have hzero : ∀ ρ ∈ (ZS T).filter (fun ρ => ¬ 0 < ρ.im),
        ρ ∉ (ZS T).filter (fun ρ => ρ.im < 0) → wz ρ = 0 := by
      intro ρ hρ hρ'
      rw [Finset.mem_filter] at hρ hρ'
      have h0 : ρ.im = 0 := by
        by_contra h
        exact hρ' ⟨hρ.1, lt_of_le_of_ne (not_lt.mp hρ.2) h⟩
      simp [wz, h0]
    have hsplit := (Finset.sum_subset hsub1 hzero).symm
    rw [hsplit]
    apply le_of_eq
    refine Finset.sum_nbij' (starRingEnd ℂ) (starRingEnd ℂ) ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨mem_ZS_conj hρ.1, ?_⟩
      simp only [conj_im]
      linarith [hρ.2]
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨mem_ZS_conj hρ.1, ?_⟩
      simp only [conj_im]
      linarith [hρ.2]
    · intro ρ _; simp
    · intro ρ _; simp
    · intro ρ _; exact (wz_conj ρ).symm
  have := hpos T
  linarith

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set Metric
open scoped Real ComplexConjugate
open OMA.P386777.Hardy.DirichletDivisorProblem.HardyD2 (K K_pos)

/-! ## Assembly: mean square of the weighted Möbius sum (new, wBW) -/

noncomputable def bz (ρ : ℂ) : ℂ := 1 / ((ρ - 1 / 2) * deriv riemannZeta ρ)

noncomputable def Sk (T y : ℝ) : ℂ := ∑ ρ ∈ ZS T, bz ρ * cexp ((ρ.im : ℂ) * y * I)

noncomputable def Lk (T y : ℝ) : ℂ :=
  (1 / (2 * π)) * ∫ t : ℝ in (-T)..T, cexp ((y : ℂ) * ((-1 / 2 : ℝ) + t * I)) * gL t

theorem Sk_eq (T y : ℝ) :
    ∑ ρ ∈ ZS T, cexp (Real.log (Real.exp y) * (ρ - 1 / 2)) / ((ρ - 1 / 2) * deriv riemannZeta ρ) =
      Sk T y := by
  unfold Sk
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hre := (mem_ZS.mp hρ).2.1
  have e : ρ - 1 / 2 = (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hre]
  rw [Real.log_exp, bz, e, div_eq_mul_inv, one_div, mul_comm]
  congr 2
  ring

theorem Lk_eq (T y : ℝ) :
    (1 / (2 * π)) * ∫ t : ℝ in (-T)..T, Fx (Real.exp y) ((-1 / 2 : ℝ) + t * I) = Lk T y := by
  unfold Lk
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Fx_left, Real.log_exp]

theorem continuous_Sk (T : ℝ) : Continuous (Sk T) := by
  unfold Sk; fun_prop

theorem continuous_Lk (hRH : RiemannHypothesis) (T : ℝ) : Continuous (Lk T) := by
  unfold Lk
  refine continuous_const.mul ?_
  have hc : Continuous (fun p : ℝ × ℝ =>
      cexp ((p.1 : ℂ) * ((-1 / 2 : ℝ) + p.2 * I)) * gL p.2) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => cexp ((p.1 : ℂ) * ((-1 / 2 : ℝ) + p.2 * I))).mul
      ((continuous_gL hRH).comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y t : ℝ => cexp ((y : ℂ) * ((-1 / 2 : ℝ) + t * I)) * gL t) hc (-T) T

theorem norm_bz_sq {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖bz ρ‖ ^ 2 * Real.log (|ρ.im| + 3) = wz ρ := by
  have e : ‖ρ - 1 / 2‖ = |ρ.im| := by
    have : ρ - 1 / 2 = (ρ.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
    rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  unfold bz wz
  rw [norm_div, norm_one, norm_mul, e, div_pow, mul_pow, sq_abs]
  ring

theorem mean_Sk (hRH : RiemannHypothesis)
    (hJ : ∃ θ C : ℝ, θ < 2 ∧ 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      OMA.S_mo_386777.inverseDerivativeMoment T ≤ C * T ^ θ) :
    ∃ KS : ℝ, 0 ≤ KS ∧ ∀ T Y : ℝ, 1 ≤ Y → ∫ y in (0 : ℝ)..Y, ‖Sk T y‖ ^ 2 ≤ KS * Y := by
  obtain ⟨B₁, hB₁, hker⟩ := kernel_sum hRH
  obtain ⟨B₂, hB₂, hJs⟩ := J_sum hJ
  refine ⟨Real.exp (1 / 4) * √π * B₁ * B₂, mul_nonneg (mul_nonneg (by positivity) hB₁) hB₂,
    fun T Y hY => ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  have hG := gauss_mean (ZS T) bz (fun ρ => ρ.im) hY
  have hS := schur_sym (ZS T) (fun ρ => ‖bz ρ‖)
    (fun j k => Real.exp (-(j.im - k.im) ^ 2 / 4)) (fun _ _ => (Real.exp_pos _).le)
    (fun j k => by rw [show (j.im - k.im) ^ 2 = (k.im - j.im) ^ 2 by ring])
  simp only [abs_norm] at hS
  have hF : ∀ ρ ∈ ZS T, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 :=
    fun ρ hρ => ⟨(mem_ZS.mp hρ).1, (mem_ZS.mp hρ).2.1⟩
  have hK : ∑ j ∈ ZS T, ‖bz j‖ ^ 2 * ∑ k ∈ ZS T, Real.exp (-(j.im - k.im) ^ 2 / 4) ≤ B₁ * B₂ := by
    calc ∑ j ∈ ZS T, ‖bz j‖ ^ 2 * ∑ k ∈ ZS T, Real.exp (-(j.im - k.im) ^ 2 / 4)
        ≤ ∑ j ∈ ZS T, ‖bz j‖ ^ 2 * (B₁ * Real.log (|j.im| + 3)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          exact hker (ZS T) hF j.im
      _ = B₁ * ∑ j ∈ ZS T, wz j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← norm_bz_sq (hF j hj).2]
          ring
      _ ≤ B₁ * B₂ := mul_le_mul_of_nonneg_left (hJs T) hB₁
  calc ∫ y in (0 : ℝ)..Y, ‖Sk T y‖ ^ 2
      ≤ Real.exp (1 / 4) * (Y * √π) *
          ∑ j ∈ ZS T, ∑ k ∈ ZS T, ‖bz j‖ * ‖bz k‖ * Real.exp (-(j.im - k.im) ^ 2 / 4) := hG
    _ ≤ Real.exp (1 / 4) * (Y * √π) * (B₁ * B₂) :=
        mul_le_mul_of_nonneg_left (hS.trans hK)
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg hY0 (Real.sqrt_nonneg _)))
    _ = Real.exp (1 / 4) * √π * B₁ * B₂ * Y := by ring

theorem mean_Lk (hRH : RiemannHypothesis) (hint : Integrable gL) :
    ∀ T Y : ℝ, 0 ≤ T → 0 ≤ Y →
      ∫ y in (0 : ℝ)..Y, ‖Lk T y‖ ^ 2 ≤ ((1 / (2 * π)) * ∫ t : ℝ, ‖gL t‖) ^ 2 * Y := by
  intro T Y hT hY
  set KL := (1 / (2 * π)) * ∫ t : ℝ, ‖gL t‖ with hKL
  have hpt : ∀ y ∈ Icc (0 : ℝ) Y, ‖Lk T y‖ ^ 2 ≤ KL ^ 2 := by
    intro y hy
    have hx : 1 ≤ Real.exp y := Real.one_le_exp hy.1
    have h := norm_left_le hRH hx hint T hT
    rw [Lk_eq] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  calc ∫ y in (0 : ℝ)..Y, ‖Lk T y‖ ^ 2 ≤ ∫ y in (0 : ℝ)..Y, KL ^ 2 :=
        intervalIntegral.integral_mono_on hY
          (((continuous_Lk hRH T).norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const hpt
    _ = KL ^ 2 * Y := by rw [intervalIntegral.integral_const]; simp; ring

/-- Fatou's lemma in the form used below. -/
theorem fatou_bound {v : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {f : ℝ → ℝ} {Y B : ℝ} (hY : 0 ≤ Y)
    (hv : ∀ k, Continuous (v k)) (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfg : ∀ y, f y ≤ ‖g y‖ ^ 2) (hB : 0 ≤ B)
    (hlim : ∀ᵐ y ∂(volume.restrict (Ioc 0 Y)), Tendsto (fun k => v k y) atTop (𝓝 (g y)))
    (hbd : ∀ k, ∫ y in (0 : ℝ)..Y, ‖v k y‖ ^ 2 ≤ B) :
    ∫ y in (0 : ℝ)..Y, f y ≤ B := by
  set μ := volume.restrict (Ioc (0 : ℝ) Y) with hμ
  rw [intervalIntegral.integral_of_le hY]
  have hmeas : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (‖v k y‖ ^ 2)) μ := fun k =>
    (ENNReal.measurable_ofReal.comp ((hv k).norm.pow 2).measurable).aemeasurable
  have hptw : ∀ᵐ y ∂μ, ENNReal.ofReal (f y) ≤
      liminf (fun k => ENNReal.ofReal (‖v k y‖ ^ 2)) atTop := by
    filter_upwards [hlim] with y hy
    have ht : Tendsto (fun k => ENNReal.ofReal (‖v k y‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖g y‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto _).comp hy |>.pow 2)
    rw [ht.liminf_eq]
    exact ENNReal.ofReal_le_ofReal (hfg y)
  have hk : ∀ k, ∫⁻ y, ENNReal.ofReal (‖v k y‖ ^ 2) ∂μ ≤ ENNReal.ofReal B := by
    intro k
    have hint : Integrable (fun y => ‖v k y‖ ^ 2) μ :=
      ((hv k).norm.pow 2).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := hbd k
    rwa [intervalIntegral.integral_of_le hY] at this
  have hL : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ y, ENNReal.ofReal (f y) ∂μ
        ≤ ∫⁻ y, liminf (fun k => ENNReal.ofReal (‖v k y‖ ^ 2)) atTop ∂μ := lintegral_mono_ae hptw
      _ ≤ liminf (fun k => ∫⁻ y, ENNReal.ofReal (‖v k y‖ ^ 2) ∂μ) atTop := lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal B :=
          Filter.liminf_le_of_frequently_le' (Frequently.of_forall hk)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB hL

theorem measurable_weightedSum_exp :
    Measurable (fun y : ℝ => OMA.S_mo_386777.weightedSum (Real.exp y)) := by
  unfold OMA.S_mo_386777.weightedSum
  have h : Measurable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius n : ℝ) / Real.sqrt (n : ℝ)) := measurable_from_nat
  exact h.comp (Nat.measurable_floor.comp Real.measurable_exp)

theorem ae_not_nat (Y : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) Y)), ∀ n : ℕ, (n : ℝ) ≠ Real.exp y := by
  have hc : (Set.range (fun n : ℕ => Real.log n)).Countable := Set.countable_range _
  have h0 : volume (Set.range (fun n : ℕ => Real.log n)) = 0 := hc.measure_zero _
  have : ∀ᵐ y ∂volume, y ∉ Set.range (fun n : ℕ => Real.log n) :=
    measure_eq_zero_iff_ae_notMem.mp h0
  refine ae_restrict_of_ae ?_
  filter_upwards [this] with y hy n hn
  apply hy
  refine ⟨n, ?_⟩
  show Real.log n = y
  rw [hn, Real.log_exp]

theorem tendsto_rpow_seq {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) :
    Tendsto (fun k => Tk k ^ (-(7 / 8 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp hT

theorem rpow_ratio_le {T : ℝ} (hT : 2 ≤ T) :
    (T + 2) ^ (1 / 8 : ℝ) / T ≤ 2 * T ^ (-(7 / 8 : ℝ)) := by
  have hT0 : 0 < T := by linarith
  have h1 : (T + 2) ^ (1 / 8 : ℝ) ≤ 2 * T ^ (1 / 8 : ℝ) := by
    calc (T + 2) ^ (1 / 8 : ℝ) ≤ (2 * T) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 ^ (1 / 8 : ℝ) * T ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hT0.le
      _ ≤ 2 * T ^ (1 / 8 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h2 : T ^ (1 / 8 : ℝ) / T = T ^ (-(7 / 8 : ℝ)) := by
    rw [← Real.rpow_sub_one hT0.ne']; norm_num
  calc (T + 2) ^ (1 / 8 : ℝ) / T ≤ 2 * T ^ (1 / 8 : ℝ) / T := by gcongr
    _ = 2 * T ^ (-(7 / 8 : ℝ)) := by rw [mul_div_assoc, h2]

theorem norm_hor_le {x T τ B : ℝ} (hx : 1 ≤ x) (hT : 0 < T) (hτ : τ = T ∨ τ = -T)
    (hB : ∀ w : ℂ, 0 ≤ w.re → (w.im = T ∨ w.im = -T) → ‖(riemannZeta w)⁻¹‖ ≤ B) :
    ‖∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + τ * I)‖ ≤ 5 / 2 * (x ^ (2 : ℝ) * B / T) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ((1 : ℂ) + T * I) (by simp) (Or.inl (by simp)))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 2)
    (C := x ^ (2 : ℝ) * B / T) (f := fun u : ℝ => Fx x (u + τ * I)) (fun u hu => ?_)
  · rw [show |(2 : ℝ) - (-1 / 2)| = 5 / 2 by norm_num] at h
    linarith
  · rw [uIoc_of_le (by norm_num)] at hu
    have hτa : |τ| = T := by rcases hτ with h | h <;> rw [h] <;> simp [abs_of_pos hT]
    have hs1 : (u : ℂ) + τ * I ≠ 1 / 2 := by
      intro h; have := congrArg Complex.im h; simp at this
      rw [this] at hτa; simp at hτa; linarith
    have hn := norm_Fx_le hx hs1 (by simp; linarith [hu.2])
    have hsn : T ≤ ‖(u : ℂ) + τ * I‖ := by
      have := abs_im_le_norm ((u : ℂ) + τ * I)
      simpa [hτa] using this
    have hb := hB (1 / 2 + ((u : ℂ) + τ * I)) (by simp; linarith [hu.1])
      (by rcases hτ with h | h <;> simp [h])
    calc ‖Fx x ((u : ℂ) + τ * I)‖ ≤ x ^ (2 : ℝ) / ‖(u : ℂ) + τ * I‖ *
          ‖(riemannZeta (1 / 2 + ((u : ℂ) + τ * I)))⁻¹‖ := hn
      _ ≤ x ^ (2 : ℝ) / T * B := by gcongr
      _ = x ^ (2 : ℝ) * B / T := by ring

theorem conj2_core (hRH : RiemannHypothesis) (hhalf : riemannZeta (1 / 2) ≠ 0)
    (hsimple : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → deriv riemannZeta ρ ≠ 0)
    (hinv : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℂ, 1 / 2 + dlt ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C₁ * (|s.im| + 2) ^ (1 / 16 : ℝ))
    (hJ : ∃ θ C : ℝ, θ < 2 ∧ 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      OMA.S_mo_386777.inverseDerivativeMoment T ≤ C * T ^ θ) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ y in (0 : ℝ)..Y, (OMA.S_mo_386777.weightedSum (Real.exp y) - OMA.S_mo_386777.center) ^ 2)
        ≤ K' * Y := by
  obtain ⟨C₁, hC₁, hC₁b⟩ := hinv
  have hinv1 : ∀ t : ℝ, 1 ≤ |t| → ‖(riemannZeta (1 + t * I))⁻¹‖ ≤ C₁ * (|t| + 2) ^ (1 / 16 : ℝ) := by
    intro t ht
    have h := hC₁b (1 + t * I) (by simp; unfold dlt; norm_num) (by simp) (by simpa using ht)
    simpa using h
  have hint := integrable_gL hRH hC₁ hinv1
  obtain ⟨CG, hCG, hGH⟩ := good_heights hRH ⟨C₁, hC₁, hC₁b⟩
  choose Tk hTk using fun k : ℕ => hGH (k + 21) (by omega)
  have hTk21 : ∀ k, (21 : ℝ) ≤ Tk k := fun k => by
    have := (hTk k).1; push_cast at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hTkpos : ∀ k, 0 < Tk k := fun k => by linarith [hTk21 k]
  have hTtend : Tendsto Tk atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have := (hTk k).1; push_cast at this; linarith
  -- non-ordinates at `±T_k`
  have hnon : ∀ k, ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ Tk k ∧ ρ.im ≠ -Tk k := by
    intro k ρ hρ
    refine ⟨(hTk k).2.2.1 ρ hρ, fun h => ?_⟩
    have := (hTk k).2.2.1 (conj ρ) (by rw [riemannZeta_conj, hρ, map_zero])
    exact this (by simp [h])
  have hnz : ∀ k, ∀ w : ℂ, (w.im = Tk k ∨ w.im = -Tk k) → riemannZeta w ≠ 0 := by
    intro k w hw h0
    rcases hw with h | h
    · exact (hnon k w h0).1 h
    · exact (hnon k w h0).2 h
  set BB : ℝ := K * CG + CG + Z3 with hBB
  have hBB0 : 0 ≤ BB := by
    have h1 := mul_pos K_pos hCG
    have h2 := Z3_nonneg
    rw [hBB]; linarith
  have hline : ∀ k, ∀ w : ℂ, 0 ≤ w.re → (w.im = Tk k ∨ w.im = -Tk k) →
      ‖(riemannZeta w)⁻¹‖ ≤ BB * (Tk k + 2) ^ (1 / 8 : ℝ) := by
    intro k w hw him
    have hP : 1 ≤ (Tk k + 2) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith [hTk21 k]) (by norm_num)
    have h := inv_zeta_line_bound (T := Tk k) (C := CG * (Tk k + 2) ^ (1 / 8 : ℝ))
      (by linarith [hTk21 k]) (fun σ h1 h2 => (hTk k).2.2.2 σ h1 h2) (hnz k) w hw him
    have hZ := Z3_nonneg
    have hK := K_pos
    calc ‖(riemannZeta w)⁻¹‖ ≤ K * (CG * (Tk k + 2) ^ (1 / 8 : ℝ)) +
          CG * (Tk k + 2) ^ (1 / 8 : ℝ) + Z3 := h
      _ ≤ BB * (Tk k + 2) ^ (1 / 8 : ℝ) := by
          rw [hBB]; nlinarith
  obtain ⟨KS, hKS, hmS⟩ := mean_Sk hRH hJ
  set KL := (1 / (2 * π)) * ∫ t : ℝ, ‖gL t‖ with hKL
  refine ⟨2 * KS + 2 * KL ^ 2 + 1, by nlinarith [hKS, sq_nonneg KL], fun Y hY => ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  set v : ℕ → ℝ → ℂ := fun k y => Sk (Tk k) y + Lk (Tk k) y with hv
  set g : ℝ → ℂ := fun y => ((OMA.S_mo_386777.weightedSum (Real.exp y) : ℝ) : ℂ) -
    (riemannZeta (1 / 2))⁻¹ with hg
  -- pointwise limit
  have hlim : ∀ y, 0 < y → (∀ n : ℕ, (n : ℝ) ≠ Real.exp y) →
      Tendsto (fun k => v k y) atTop (𝓝 (g y)) := by
    intro y hy hyn
    set x := Real.exp y with hx
    have hx1 : 1 < x := Real.one_lt_exp_iff.mpr hy
    have hx0 : 0 < x := by linarith
    have hPS := (perron_limit_mu hx0).comp hTtend
    rw [tsum_theta_eq hx0 hyn] at hPS
    set H : ℕ → ℂ := fun k =>
      ((∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + Tk k * I)) -
        (∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + ((-Tk k : ℝ) : ℂ) * I))) / (2 * π * I) with hH
    have hEI : ∀ k, v k y = (∑' n : ℕ, aμ n * perronInt (x / (n : ℝ)) 2 (Tk k)) -
        (riemannZeta (1 / 2))⁻¹ - H k := by
      intro k
      rw [explicit_identity hRH hsimple hhalf hx0 (hTkpos k) (hnon k), Sk_eq, Lk_eq]
      simp only [hv, hH]
      rw [← Sk_eq (Tk k) y, ← Lk_eq (Tk k) y]
      ring
    have hHt : Tendsto H atTop (𝓝 0) := by
      have hbd : ∀ k, ‖H k‖ ≤ (5 / π * x ^ (2 : ℝ) * BB) * (2 * Tk k ^ (-(7 / 8 : ℝ))) := by
        intro k
        have h1 := norm_hor_le hx1.le (hTkpos k) (Or.inl rfl) (hline k)
        have h2 := norm_hor_le hx1.le (hTkpos k) (Or.inr rfl) (hline k)
        have hr := rpow_ratio_le (T := Tk k) (by linarith [hTk21 k])
        have hπ : 0 < π := Real.pi_pos
        have hnorm : ‖(2 * π * I : ℂ)‖ = 2 * π := by
          rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hπ]; ring
        simp only [hH]
        rw [norm_div, hnorm]
        have hx2 : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx0.le _
        have hP0 : 0 ≤ (Tk k + 2) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by linarith [hTk21 k]) _
        have hsum : ‖(∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + Tk k * I)) -
            (∫ u : ℝ in (-1 / 2 : ℝ)..2, Fx x (u + ((-Tk k : ℝ) : ℂ) * I))‖ ≤
            5 * (x ^ (2 : ℝ) * (BB * (Tk k + 2) ^ (1 / 8 : ℝ)) / Tk k) := by
          refine (norm_sub_le _ _).trans ?_
          linarith
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ 5 * (x ^ (2 : ℝ) * (BB * (Tk k + 2) ^ (1 / 8 : ℝ)) / Tk k) := hsum
          _ = 5 * x ^ (2 : ℝ) * BB * ((Tk k + 2) ^ (1 / 8 : ℝ) / Tk k) := by ring
          _ ≤ 5 * x ^ (2 : ℝ) * BB * (2 * Tk k ^ (-(7 / 8 : ℝ))) := by gcongr
          _ = 5 / π * x ^ (2 : ℝ) * BB * (2 * Tk k ^ (-(7 / 8 : ℝ))) * (2 * π) / 2 := by
              field_simp
          _ ≤ (5 / π * x ^ (2 : ℝ) * BB) * (2 * Tk k ^ (-(7 / 8 : ℝ))) * (2 * π) := by
              have : 0 ≤ 5 / π * x ^ (2 : ℝ) * BB * (2 * Tk k ^ (-(7 / 8 : ℝ))) * (2 * π) := by
                have h1 : 0 ≤ 5 / π * x ^ (2 : ℝ) := by positivity
                have h2 : 0 ≤ 2 * Tk k ^ (-(7 / 8 : ℝ)) := by
                  have := (hTkpos k).le
                  exact mul_nonneg (by norm_num) (Real.rpow_nonneg this _)
                exact mul_nonneg (mul_nonneg (mul_nonneg h1 hBB0) h2) (by positivity)
              linarith
      have h0 : Tendsto (fun k => (5 / π * x ^ (2 : ℝ) * BB) * (2 * Tk k ^ (-(7 / 8 : ℝ))))
          atTop (𝓝 0) := by
        have := ((tendsto_rpow_seq hTtend).const_mul 2).const_mul (5 / π * x ^ (2 : ℝ) * BB)
        simpa using this
      exact squeeze_zero_norm hbd h0
    have hfin := (hPS.sub_const ((riemannZeta (1 / 2))⁻¹)).sub hHt
    rw [sub_zero] at hfin
    refine hfin.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp]
    exact (hEI k).symm
  -- uniform mean-square bound
  have hbd : ∀ k, ∫ y in (0 : ℝ)..Y, ‖v k y‖ ^ 2 ≤ (2 * KS + 2 * KL ^ 2) * Y := by
    intro k
    have hS := hmS (Tk k) Y hY
    have hL := mean_Lk hRH hint (Tk k) Y (hTkpos k).le hY0
    have hS0 := continuous_Sk (Tk k)
    have hL0 := continuous_Lk hRH (Tk k)
    have hcS : Continuous (fun y => ‖Sk (Tk k) y‖ ^ 2) := by fun_prop
    have hcL : Continuous (fun y => ‖Lk (Tk k) y‖ ^ 2) := by fun_prop
    have hi1 : IntervalIntegrable (fun y => 2 * ‖Sk (Tk k) y‖ ^ 2) volume 0 Y := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi2 : IntervalIntegrable (fun y => 2 * ‖Lk (Tk k) y‖ ^ 2) volume 0 Y := by
      apply Continuous.intervalIntegrable; fun_prop
    calc ∫ y in (0 : ℝ)..Y, ‖v k y‖ ^ 2
        ≤ ∫ y in (0 : ℝ)..Y, (2 * ‖Sk (Tk k) y‖ ^ 2 + 2 * ‖Lk (Tk k) y‖ ^ 2) := by
          apply intervalIntegral.integral_mono_on hY0
          · exact (((continuous_Sk (Tk k)).add (continuous_Lk hRH (Tk k))).norm.pow 2).intervalIntegrable _ _
          · exact hi1.add hi2
          · intro y _
            have h := norm_add_le (Sk (Tk k) y) (Lk (Tk k) y)
            have h0 := norm_nonneg (Sk (Tk k) y + Lk (Tk k) y)
            simp only [hv]
            nlinarith [sq_nonneg (‖Sk (Tk k) y‖ - ‖Lk (Tk k) y‖)]
      _ = 2 * (∫ y in (0 : ℝ)..Y, ‖Sk (Tk k) y‖ ^ 2) +
            2 * (∫ y in (0 : ℝ)..Y, ‖Lk (Tk k) y‖ ^ 2) := by
          rw [intervalIntegral.integral_add hi1 hi2]
          simp only [intervalIntegral.integral_const_mul]
      _ ≤ (2 * KS + 2 * KL ^ 2) * Y := by
          rw [← hKL] at hL
          refine (add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 2))
            (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
          ring
  -- Fatou
  have hmain := fatou_bound (v := v) (g := g)
    (f := fun y => (OMA.S_mo_386777.weightedSum (Real.exp y) - OMA.S_mo_386777.center) ^ 2)
    (Y := Y) (B := (2 * KS + 2 * KL ^ 2) * Y) hY0
    (fun k => (continuous_Sk (Tk k)).add (continuous_Lk hRH (Tk k)))
    ((measurable_weightedSum_exp.sub_const _).pow_const 2)
    (fun y => sq_nonneg _)
    (fun y => by
      have e : (OMA.S_mo_386777.weightedSum (Real.exp y) - OMA.S_mo_386777.center) = (g y).re := by
        simp [hg, OMA.S_mo_386777.center]
      rw [e, sq, ← Complex.normSq_eq_norm_sq]
      exact Complex.re_sq_le_normSq (g y))
    (mul_nonneg (by nlinarith [hKS, sq_nonneg KL]) hY0)
    (by
      filter_upwards [ae_not_nat Y, ae_restrict_mem measurableSet_Ioc] with y hy hyI
      exact hlim y hyI.1 hy)
    hbd
  calc _ ≤ (2 * KS + 2 * KL ^ 2) * Y := hmain
    _ ≤ (2 * KS + 2 * KL ^ 2 + 1) * Y := by nlinarith

end OMA.P386777


namespace OMA.P386777

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

theorem zeta_half_ne_zero : riemannZeta (1 / 2) ≠ 0 := by
  have h := (OMA.P386777.E940.riemannZeta_neg_of_Ioo (x := 1 / 2) (by norm_num)
    (by norm_num)).2
  intro h0
  have e : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [e, h0] at h
  simp at h

theorem conj2 : RiemannHypothesis →
    (∀ z : OMA.S_mo_386777.PositiveZetaZero, deriv riemannZeta z.val ≠ 0) →
    (∃ θ C : ℝ, 1 ≤ θ ∧ θ < 3 - Real.sqrt 3 ∧ 0 < C ∧
      ∀ T : ℝ, 1 ≤ T → OMA.S_mo_386777.inverseDerivativeMoment T ≤ C * T ^ θ) →
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ y in (0 : ℝ)..Y, (OMA.S_mo_386777.weightedSum (Real.exp y) - OMA.S_mo_386777.center) ^ 2)
        ≤ K * Y := by
  intro hRH hsimp hJ
  have hhalf := zeta_half_ne_zero
  have hsimple : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → deriv riemannZeta ρ ≠ 0 := by
    intro ρ hz hre
    rcases lt_trichotomy ρ.im 0 with h | h | h
    · have hc := hsimp ⟨conj ρ, by rw [riemannZeta_conj, hz, map_zero], by simp; linarith⟩
      simp only at hc
      rw [deriv_zeta_conj] at hc
      intro h0
      exact hc (by rw [h0, map_zero])
    · exfalso
      have : ρ = 1 / 2 := Complex.ext (by simp [hre]) (by simp [h])
      exact hhalf (this ▸ hz)
    · exact hsimp ⟨ρ, hz, h⟩
  have hinv : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℂ, 1 / 2 + dlt ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C₁ * (|s.im| + 2) ^ (1 / 16 : ℝ) := by
    obtain ⟨C, hC, hb⟩ := Mertens.norm_invZ_le hRH (ε := 1 / 16) (δ := dlt) (by norm_num) dlt_pos
      (by unfold dlt; norm_num)
    refine ⟨C, hC, fun s h1 h2 h3 => ?_⟩
    have hs1 : s ≠ 1 := by
      intro h; rw [h] at h3; simp at h3; linarith
    rw [← Mertens.invZ_eq hs1]
    exact hb s h1 h2
  obtain ⟨θ, C, _, hθ2, hC, hJb⟩ := hJ
  have hθ : θ < 2 := by
    have h3 : 1 < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact conj2_core hRH hhalf hsimple hinv ⟨θ, C, hθ, hC, hJb⟩

end OMA.P386777

theorem OMA.solution : type_of% @OMA.S_mo_386777.main :=
  ⟨OMA.MO386777.conj1, OMA.P386777.conj2⟩
