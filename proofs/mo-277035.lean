import OMAStatements.S_mo_277035
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
Proof of the conditional expected triangle area formula for three independent
uniform side lengths on `[1, n]`.
-/

namespace OMA.S_mo_277035_Proof

open OMA.S_mo_277035 MeasureTheory Set Filter Topology intervalIntegral

section Helpers

lemma intervalIntegral_swap_of_integrable {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hf

lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply intervalIntegral_swap_of_integrable hab hcd
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcompact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn (Function.uncurry f) (Icc a b ×ˢ Icc c d) :=
    hf.continuousOn.integrableOn_compact hcompact
  exact hint.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma continuous_intervalIntegral_var {α : Type*} [TopologicalSpace α]
    {f : α → ℝ → ℝ} (hf : Continuous f.uncurry) {lo hi : α → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi) :
    Continuous fun p => ∫ x in lo p..hi p, f p x := by
  have h1 : Continuous fun p => ∫ x in (0 : ℝ)..hi p, f p x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hhi
  have h2 : Continuous fun p => ∫ x in (0 : ℝ)..lo p, f p x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hlo
  have heq : (fun p => ∫ x in lo p..hi p, f p x) =
      (fun p => (∫ x in (0 : ℝ)..hi p, f p x) - ∫ x in (0 : ℝ)..lo p, f p x) := by
    ext p
    have hfp : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
    have hi1 : IntervalIntegrable (f p) volume 0 (lo p) := hfp.intervalIntegrable 0 (lo p)
    have hi2 : IntervalIntegrable (f p) volume (lo p) (hi p) := hfp.intervalIntegrable (lo p) (hi p)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  rw [heq]
  exact h1.sub h2

end Helpers

section TriangleMass

lemma integral_max_sub_pow {p q c : ℝ} (hpq : p ≤ q) (hcq : c ≤ q) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in p..q, (max 0 (c - x)) ^ k = (max 0 (c - p)) ^ (k + 1) / (k + 1) := by
  by_cases hcp : c ≤ p
  · have hzero : EqOn (fun x => (max 0 (c - x)) ^ k) (fun _ => 0) (uIcc p q) := by
      intro x hx
      rw [uIcc_of_le hpq] at hx
      have hle : c - x ≤ 0 := by linarith [hx.1]
      simp [max_eq_left hle, zero_pow hk]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have hle : c - p ≤ 0 := sub_nonpos.mpr hcp
    simp [max_eq_left hle]
  · push Not at hcp
    have hcont : Continuous (fun x => (max 0 (c - x)) ^ k) := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) p c) (hcont.intervalIntegrable (μ := volume) c q)
    rw [← hsplit]
    have h1 : ∫ x in p..c, (max 0 (c - x)) ^ k = ∫ x in p..c, (c - x) ^ k := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hcp.le] at hx
      have hge : 0 ≤ c - x := by linarith [hx.2]
      simp [max_eq_right hge]
    have h2 : ∫ x in c..q, (max 0 (c - x)) ^ k = 0 := by
      rw [← intervalIntegral.integral_zero (a := c) (b := q)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hcq] at hx
      have hle : c - x ≤ 0 := by linarith [hx.1]
      simp [max_eq_left hle, zero_pow hk]
    rw [h1, h2, add_zero]
    rw [intervalIntegral.integral_comp_sub_left (fun y => y ^ k) c]
    simp only [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    have hge : 0 ≤ c - p := sub_nonneg.mpr hcp.le
    rw [max_eq_right hge]

lemma integral_sub_max_pow {p q c : ℝ} (hpq : p ≤ q) (hpc : p ≤ c) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in p..q, (max 0 (x - c)) ^ k = (max 0 (q - c)) ^ (k + 1) / (k + 1) := by
  by_cases hqc : q ≤ c
  · have hzero : EqOn (fun x => (max 0 (x - c)) ^ k) (fun _ => 0) (uIcc p q) := by
      intro x hx
      rw [uIcc_of_le hpq] at hx
      have hle : x - c ≤ 0 := by linarith [hx.2]
      simp [max_eq_left hle, zero_pow hk]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have hle : q - c ≤ 0 := sub_nonpos.mpr hqc
    simp [max_eq_left hle]
  · push Not at hqc
    have hcont : Continuous (fun x => (max 0 (x - c)) ^ k) := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) p c) (hcont.intervalIntegrable (μ := volume) c q)
    rw [← hsplit]
    have h1 : ∫ x in p..c, (max 0 (x - c)) ^ k = 0 := by
      rw [← intervalIntegral.integral_zero (a := p) (b := c)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hpc] at hx
      have hle : x - c ≤ 0 := by linarith [hx.2]
      simp [max_eq_left hle, zero_pow hk]
    have h2 : ∫ x in c..q, (max 0 (x - c)) ^ k = ∫ x in c..q, (x - c) ^ k := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hqc.le] at hx
      have hge : 0 ≤ x - c := by linarith [hx.1]
      simp [max_eq_right hge]
    rw [h1, h2, zero_add]
    rw [intervalIntegral.integral_comp_sub_right (fun y => y ^ k) c]
    simp only [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    have hge : 0 ≤ q - c := sub_nonneg.mpr hqc.le
    rw [max_eq_right hge]

lemma inner_triangleMass_c {n a b : ℝ} (hn : 1 ≤ n) (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) :
    ∫ c in (1 : ℝ)..n, (if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
      min n (a + b) - max 1 |a - b| := by
  rw [intervalIntegral.integral_of_le hn]
  have hind : (fun c => if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
      (Ioo |a - b| (a + b)).indicator (fun _ => (1 : ℝ)) := by
    ext c
    simp only [Set.indicator, Set.mem_Ioo]
    have hiff : (a + b > c ∧ b + c > a ∧ c + a > b) ↔ (|a - b| < c ∧ c < a + b) := by
      rw [abs_lt]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨by linarith, by linarith⟩, by linarith⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    by_cases hc : a + b > c ∧ b + c > a ∧ c + a > b
    · have hc' := hiff.mp hc
      simp [hc, hc']
    · have hc' : ¬ (|a - b| < c ∧ c < a + b) := fun h => hc (hiff.mpr h)
      simp [hc, hc']
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
  set L := max 1 |a - b|
  set U := min n (a + b)
  have hLU : L ≤ U := by
    have h1 : (1 : ℝ) ≤ n := hn
    have h2 : (1 : ℝ) ≤ a + b := by linarith [ha.1, hb.1]
    have h3 : |a - b| ≤ n := abs_le.mpr ⟨by linarith [ha.1, ha.2, hb.1, hb.2], by linarith [ha.1, ha.2, hb.1, hb.2]⟩
    have h4 : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.1, hb.1]⟩
    exact max_le (le_min h1 h2) (le_min h3 h4)
  have hsub1 : Ioo L U ⊆ Ioc 1 n ∩ Ioo |a - b| (a + b) := by
    intro c hc
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_lt (le_max_left 1 |a - b|) hc.1
    · exact le_trans hc.2.le (min_le_left n (a + b))
    · exact lt_of_le_of_lt (le_max_right 1 |a - b|) hc.1
    · exact lt_of_lt_of_le hc.2 (min_le_right n (a + b))
  have hsub2 : Ioc 1 n ∩ Ioo |a - b| (a + b) ⊆ Icc L U := by
    intro c hc
    refine ⟨max_le_iff.mpr ⟨hc.1.1.le, hc.2.1.le⟩, le_min_iff.mpr ⟨hc.1.2, hc.2.2.le⟩⟩
  have hae : ((Ioc (1 : ℝ) n ∩ Ioo |a - b| (a + b) : Set ℝ)) =ᵐ[volume] Ioc L U := by
    have h1 : (Ioo L U : Set ℝ) ≤ᵐ[volume] (Ioc 1 n ∩ Ioo |a - b| (a + b) : Set ℝ) :=
      LE.le.eventuallyLE hsub1
    have h2 : (Ioc 1 n ∩ Ioo |a - b| (a + b) : Set ℝ) ≤ᵐ[volume] Icc L U :=
      LE.le.eventuallyLE hsub2
    exact ((Ioo_ae_eq_Ioc.symm.le.trans h1).antisymm (h2.trans Ioc_ae_eq_Icc.symm.le)).symm
  rw [setIntegral_congr_set hae, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le hLU]

lemma min_sub_max_abs_eq (n a b : ℝ) :
    min n (a + b) - max 1 |a - b| =
      (n - 1) - max 0 (n - a - b) - max 0 (a - 1 - b) - max 0 (b - (a + 1)) := by
  rcases abs_cases (a - b) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    rw [habs] <;>
    simp only [min_def, max_def] <;>
    split_ifs <;>
    linarith

lemma triangleMass_eq_massFormula {n : ℝ} (hn : 1 ≤ n) :
    triangleMass n = massFormula n := by
  unfold triangleMass massFormula
  have hinner_a : ∀ a ∈ uIcc (1 : ℝ) n,
      (∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n,
        if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
      (n - 1) ^ 2 - (max 0 (n - 1 - a)) ^ 2 / 2 - (max 0 (a - 2)) ^ 2 / 2 -
        (max 0 (n - 1 - a)) ^ 2 / 2 := by
    intro a ha
    rw [uIcc_of_le hn] at ha
    have hinner_b : EqOn
        (fun b => ∫ c in (1 : ℝ)..n,
          if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0)
        (fun b => (n - 1) - max 0 ((n - a) - b) - max 0 ((a - 1) - b) -
          max 0 (b - (a + 1))) (uIcc (1 : ℝ) n) := by
      intro b hb
      rw [uIcc_of_le hn] at hb
      dsimp only
      rw [inner_triangleMass_c hn ha hb, min_sub_max_abs_eq]
    rw [intervalIntegral.integral_congr hinner_b]
    have hc0 : IntervalIntegrable (fun _ : ℝ => n - 1) volume 1 n := continuous_const.intervalIntegrable 1 n
    have hc1 : IntervalIntegrable (fun b => max 0 ((n - a) - b)) volume 1 n :=
      Continuous.intervalIntegrable (by fun_prop) 1 n
    have hc2 : IntervalIntegrable (fun b => max 0 ((a - 1) - b)) volume 1 n :=
      Continuous.intervalIntegrable (by fun_prop) 1 n
    have hc3 : IntervalIntegrable (fun b => max 0 (b - (a + 1))) volume 1 n :=
      Continuous.intervalIntegrable (by fun_prop) 1 n
    rw [intervalIntegral.integral_sub ((hc0.sub hc1).sub hc2) hc3,
        intervalIntegral.integral_sub (hc0.sub hc1) hc2,
        intervalIntegral.integral_sub hc0 hc1]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have i1 := integral_max_sub_pow hn (by linarith [ha.1] : n - a ≤ n) (one_ne_zero : (1 : ℕ) ≠ 0)
    have i2 := integral_max_sub_pow hn (by linarith [ha.2] : a - 1 ≤ n) (one_ne_zero : (1 : ℕ) ≠ 0)
    have i3 := integral_sub_max_pow hn (by linarith [ha.1] : (1 : ℝ) ≤ a + 1) (one_ne_zero : (1 : ℕ) ≠ 0)
    simp only [pow_one] at i1 i2 i3
    rw [i1, i2, i3]
    have hring : (n - (1 : ℝ)) * (n - 1) = (n - 1) ^ 2 := by ring
    have heq1 : (max 0 (n - a - 1)) = max 0 (n - 1 - a) := by ring_nf
    have heq2 : (max 0 (a - 1 - 1)) = max 0 (a - 2) := by ring_nf
    have heq3 : (max 0 (n - (a + 1))) = max 0 (n - 1 - a) := by ring_nf
    rw [hring, heq1, heq2, heq3]
    norm_num
  rw [intervalIntegral.integral_congr hinner_a]
  have hd0 : IntervalIntegrable (fun _ : ℝ => (n - 1) ^ 2) volume 1 n :=
    continuous_const.intervalIntegrable 1 n
  have hd1 : IntervalIntegrable (fun a => (max 0 (n - 1 - a)) ^ 2 / 2) volume 1 n :=
    Continuous.intervalIntegrable (by fun_prop) 1 n
  have hd2 : IntervalIntegrable (fun a => (max 0 (a - 2)) ^ 2 / 2) volume 1 n :=
    Continuous.intervalIntegrable (by fun_prop) 1 n
  rw [intervalIntegral.integral_sub ((hd0.sub hd1).sub hd2) hd1,
      intervalIntegral.integral_sub (hd0.sub hd1) hd2,
      intervalIntegral.integral_sub hd0 hd1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
  have j1 := integral_max_sub_pow hn (by linarith : n - 1 ≤ n) (by norm_num : (2 : ℕ) ≠ 0)
  have j2 := integral_sub_max_pow hn (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℕ) ≠ 0)
  rw [j1, j2]
  have h1 : n - 1 - 1 = n - 2 := by ring
  rw [h1]
  norm_num
  ring

end TriangleMass

section FaceFormula

lemma heron_eq_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    heron a b z = Real.sqrt ((a + b) ^ 2 - z ^ 2) * Real.sqrt (z ^ 2 - (a - b) ^ 2) / 4 := by
  unfold heron
  have hpoly : (a + b + z) * (-a + b + z) * (a - b + z) * (a + b - z) =
      ((a + b) ^ 2 - z ^ 2) * (z ^ 2 - (a - b) ^ 2) := by ring
  rw [hpoly]
  have hle : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  by_cases h1 : 0 ≤ (a + b) ^ 2 - z ^ 2
  · rw [Real.sqrt_mul h1]
  · push Not at h1
    have h2 : 0 ≤ z ^ 2 - (a - b) ^ 2 := by linarith
    rw [Real.sqrt_mul' _ h2]

lemma chordPrimitive_neg (z k : ℝ) :
    chordPrimitive z (-k) = - chordPrimitive z k := by
  unfold chordPrimitive
  rw [neg_sq, neg_div, Real.arcsin_neg]
  ring

lemma hasDerivAt_chordPrimitive {z x : ℝ} (hz : 0 < z) (hx : x ∈ Ioo (-z) z) :
    HasDerivAt (fun t => chordPrimitive z t / 2) (Real.sqrt (z ^ 2 - x ^ 2)) x := by
  have hpos : 0 < z ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne : z ^ 2 - x ^ 2 ≠ 0 := hpos.ne'
  have h1 : x / z ≠ -1 := by
    intro h
    have : x = -z := by field_simp [hz.ne'] at h; linarith
    linarith [hx.1]
  have h2 : x / z ≠ 1 := by
    intro h
    have : x = z := by field_simp [hz.ne'] at h; linarith
    linarith [hx.2]
  have d_sub : HasDerivAt (fun t => z ^ 2 - t ^ 2) (- (2 * x)) x := by
    have h := (hasDerivAt_const x (z ^ 2)).fun_sub ((hasDerivAt_id x).pow 2)
    simpa [show (0 : ℝ) - 2 * x ^ (2 - 1) * 1 = -(2 * x) by ring] using h
  have d_sqrt : HasDerivAt (fun t => Real.sqrt (z ^ 2 - t ^ 2))
      ((1 / (2 * Real.sqrt (z ^ 2 - x ^ 2))) * (- (2 * x))) x :=
    (Real.hasDerivAt_sqrt hne).comp x d_sub
  have d_prod : HasDerivAt (fun t => t * Real.sqrt (z ^ 2 - t ^ 2))
      (1 * Real.sqrt (z ^ 2 - x ^ 2) + x * ((1 / (2 * Real.sqrt (z ^ 2 - x ^ 2))) * (- (2 * x)))) x :=
    (hasDerivAt_id x).mul d_sqrt
  have d_div : HasDerivAt (fun t => t / z) (1 / z) x := (hasDerivAt_id x).div_const z
  have d_arcsin : HasDerivAt (fun t => Real.arcsin (t / z))
      ((1 / Real.sqrt (1 - (x / z) ^ 2)) * (1 / z)) x :=
    (HasDerivAt.comp x (Real.hasDerivAt_arcsin h1 h2) d_div).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have d_sum := ((d_prod.add (d_arcsin.const_mul (z ^ 2))).div_const 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)
  have hsqrt_div : Real.sqrt (1 - (x / z) ^ 2) = Real.sqrt (z ^ 2 - x ^ 2) / z := by
    have hrewrite : 1 - (x / z) ^ 2 = (z ^ 2 - x ^ 2) / z ^ 2 := by field_simp [hz.ne']
    rw [hrewrite, Real.sqrt_div hpos.le, Real.sqrt_sq hz.le]
  have hval :
      (1 * Real.sqrt (z ^ 2 - x ^ 2) + x * ((1 / (2 * Real.sqrt (z ^ 2 - x ^ 2))) * (- (2 * x))) +
        z ^ 2 * ((1 / Real.sqrt (1 - (x / z) ^ 2)) * (1 / z))) / 2 =
      Real.sqrt (z ^ 2 - x ^ 2) := by
    rw [hsqrt_div]
    have hsq_pos : 0 < Real.sqrt (z ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq_ne : Real.sqrt (z ^ 2 - x ^ 2) ≠ 0 := hsq_pos.ne'
    have hsq2 : Real.sqrt (z ^ 2 - x ^ 2) ^ 2 = z ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hz.ne', hsq_ne]
    nlinarith [hsq2]
  rw [← hval]
  exact d_sum

lemma integral_sqrt_sq_sub_sq {z k : ℝ} (hz : 0 < z) (hk0 : 0 ≤ k) (hkz : k ≤ z) :
    ∫ d in (-k)..k, Real.sqrt (z ^ 2 - d ^ 2) = chordPrimitive z k := by
  have hcont : ContinuousOn (fun t => chordPrimitive z t / 2) (Icc (-k) k) := by
    unfold chordPrimitive
    fun_prop
  have hderiv : ∀ x ∈ Ioo (-k) k,
      HasDerivAt (fun t => chordPrimitive z t / 2) (Real.sqrt (z ^ 2 - x ^ 2)) x := by
    intro x hx
    exact hasDerivAt_chordPrimitive hz ⟨by linarith [hx.1, hkz], by linarith [hx.2, hkz]⟩
  have hint : IntervalIntegrable (fun d => Real.sqrt (z ^ 2 - d ^ 2)) volume (-k) k :=
    (Continuous.intervalIntegrable (by fun_prop) (-k) k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint]
  rw [chordPrimitive_neg]
  ring

lemma integral_sqrt_sq_sub_sq_truncate {z M : ℝ} (hz : 0 < z) (hM : 0 ≤ M) :
    ∫ d in (-M)..M, Real.sqrt (z ^ 2 - d ^ 2) = chordPrimitive z (min z M) := by
  by_cases hMz : M ≤ z
  · rw [min_eq_right hMz]
    exact integral_sqrt_sq_sub_sq hz hM hMz
  · push Not at hMz
    rw [min_eq_left hMz.le]
    have hcont : Continuous (fun d : ℝ => Real.sqrt (z ^ 2 - d ^ 2)) := by fun_prop
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-M) (-z))
      (hcont.intervalIntegrable (μ := volume) (-z) M)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-z) z)
      (hcont.intervalIntegrable (μ := volume) z M)
    rw [← h1, ← h2]
    have hleft : ∫ d in (-M)..(-z), Real.sqrt (z ^ 2 - d ^ 2) = 0 := by
      rw [← intervalIntegral.integral_zero (a := -M) (b := -z)]
      apply intervalIntegral.integral_congr
      intro d hd
      rw [uIcc_of_le (by linarith)] at hd
      have hle : z ^ 2 - d ^ 2 ≤ 0 := by nlinarith [hd.2, hz]
      simp [Real.sqrt_eq_zero'.mpr hle]
    have hright : ∫ d in z..M, Real.sqrt (z ^ 2 - d ^ 2) = 0 := by
      rw [← intervalIntegral.integral_zero (a := z) (b := M)]
      apply intervalIntegral.integral_congr
      intro d hd
      rw [uIcc_of_le hMz.le] at hd
      have hle : z ^ 2 - d ^ 2 ≤ 0 := by nlinarith [hd.1, hz]
      simp [Real.sqrt_eq_zero'.mpr hle]
    rw [hleft, hright, zero_add, add_zero]
    exact integral_sqrt_sq_sub_sq hz hz.le le_rfl

lemma face_eq_double_integral {n z : ℝ} (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z = face n z := by
  have hn : 1 ≤ n := le_trans hz1 hzn
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  let g : ℝ → ℝ → ℝ := fun a s =>
    Real.sqrt (s ^ 2 - z ^ 2) * Real.sqrt (z ^ 2 - (2 * a - s) ^ 2) / 4
  have hinner_a : EqOn
      (fun a => ∫ b in (1 : ℝ)..n, heron a b z)
      (fun a => ∫ s in (a + 1)..(a + n), g a s) (uIcc (1 : ℝ) n) := by
    intro a ha
    rw [uIcc_of_le hn] at ha
    dsimp only
    have hheron : EqOn (fun b => heron a b z)
        (fun b => Real.sqrt ((a + b) ^ 2 - z ^ 2) * Real.sqrt (z ^ 2 - (a - b) ^ 2) / 4)
        (uIcc (1 : ℝ) n) := by
      intro b hb
      rw [uIcc_of_le hn] at hb
      exact heron_eq_mul (by linarith [ha.1]) (by linarith [hb.1]) z
    rw [intervalIntegral.integral_congr hheron]
    rw [← intervalIntegral.integral_comp_add_left (fun s => g a s) a]
    apply intervalIntegral.integral_congr
    intro b _
    dsimp only [g]
    have hsub : 2 * a - (a + b) = a - b := by ring
    rw [hsub]
  rw [intervalIntegral.integral_congr hinner_a]
  rw [intervalIntegral.integral_of_le hn]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + 1 ≤ p.2 ∧ p.2 ≤ p.1 + n}
  have hS_closed : IsClosed S :=
    (isClosed_le (continuous_fst.add continuous_const) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_fst.add continuous_const))
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hrewrite1 : (∫ a in Ioc (1 : ℝ) n, ∫ s in (a + 1)..(a + n), g a s) =
      ∫ a in Ioc (1 : ℝ) n, ∫ s in Ioc (2 : ℝ) (2 * n), S.indicator (Function.uncurry g) (a, s) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a ha
    dsimp only
    rw [intervalIntegral.integral_of_le (by linarith : a + 1 ≤ a + n)]
    rw [← integral_Icc_eq_integral_Ioc]
    have hind : (fun s => S.indicator (Function.uncurry g) (a, s)) =
        (Icc (a + 1) (a + n)).indicator (fun s => g a s) := by
      ext s
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc, S]
      split_ifs <;> rfl
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hsub : Icc (a + 1) (a + n) ⊆ Ioc 2 (2 * n) := by
      intro s hs
      exact ⟨by linarith [ha.1, hs.1], by linarith [ha.2, hs.2]⟩
    rw [inter_eq_right.mpr hsub]
  rw [hrewrite1]
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (p.2 ^ 2 - z ^ 2) * Real.sqrt (z ^ 2 - (2 * p.1 - p.2) ^ 2) / 4)
    fun_prop
  have hint_prod : Integrable (Function.uncurry (fun a s => S.indicator (Function.uncurry g) (a, s)))
      ((volume.restrict (Ioc 1 n)).prod (volume.restrict (Ioc 2 (2 * n)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hcompact : IsCompact (Icc (1 : ℝ) n ×ˢ Icc (2 : ℝ) (2 * n)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_g : IntegrableOn (Function.uncurry g) (Icc (1 : ℝ) n ×ˢ Icc (2 : ℝ) (2 * n)) :=
      hg_cont.continuousOn.integrableOn_compact hcompact
    have hint_ioc : IntegrableOn (Function.uncurry g) (Ioc (1 : ℝ) n ×ˢ Ioc (2 : ℝ) (2 * n)) :=
      hint_g.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hind_eq : Function.uncurry (fun a s => S.indicator (Function.uncurry g) (a, s)) =
        S.indicator (Function.uncurry g) := rfl
    rw [hind_eq]
    exact hint_ioc.indicator hS_meas
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hrewrite2 : (∫ s in Ioc (2 : ℝ) (2 * n), ∫ a in Ioc (1 : ℝ) n,
        S.indicator (Function.uncurry g) (a, s)) =
      ∫ s in Ioc (2 : ℝ) (2 * n),
        Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs2 : 2 ≤ s := hs.1.le
    have hs2n : s ≤ 2 * n := hs.2
    have hind_a : (fun a => S.indicator (Function.uncurry g) (a, s)) =
        (Icc (s - n) (s - 1)).indicator (fun a => g a s) := by
      ext a
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc, S]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
      · exfalso; exact h1 ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩
      · rfl
    dsimp only
    rw [hind_a, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    set L := max (1 : ℝ) (s - n)
    set U := min n (s - 1)
    have hLU : L ≤ U := by
      refine max_le (le_min hn (by linarith)) (le_min (by linarith) (by linarith))
    have hsub1 : Ioo L U ⊆ Ioc 1 n ∩ Icc (s - n) (s - 1) := by
      intro a ha
      refine ⟨⟨lt_of_le_of_lt (le_max_left 1 (s - n)) ha.1,
        le_trans ha.2.le (min_le_left n (s - 1))⟩,
        ⟨le_trans (le_max_right 1 (s - n)) ha.1.le,
        le_trans ha.2.le (min_le_right n (s - 1))⟩⟩
    have hsub2 : Ioc 1 n ∩ Icc (s - n) (s - 1) ⊆ Icc L U := by
      intro a ha
      exact ⟨max_le_iff.mpr ⟨ha.1.1.le, ha.2.1⟩, le_min_iff.mpr ⟨ha.1.2, ha.2.2⟩⟩
    have hae : (Ioc (1 : ℝ) n ∩ Icc (s - n) (s - 1) : Set ℝ) =ᵐ[volume] Ioc L U := by
      have h1 : (Ioo L U : Set ℝ) ≤ᵐ[volume] (Ioc 1 n ∩ Icc (s - n) (s - 1) : Set ℝ) :=
        LE.le.eventuallyLE hsub1
      have h2 : (Ioc 1 n ∩ Icc (s - n) (s - 1) : Set ℝ) ≤ᵐ[volume] Icc L U :=
        LE.le.eventuallyLE hsub2
      exact ((Ioo_ae_eq_Ioc.symm.le.trans h1).antisymm (h2.trans Ioc_ae_eq_Icc.symm.le)).symm
    rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hLU]
    dsimp only [g]
    simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_sub (fun d => Real.sqrt (z ^ 2 - d ^ 2))
      (by norm_num : (2 : ℝ) ≠ 0) s]
    set M := min (s - 2) (2 * n - s)
    have hM0 : 0 ≤ M := le_min (by linarith) (by linarith)
    have hU : 2 * U - s = M := by
      dsimp only [U, M]
      simp only [min_def]
      split_ifs <;> linarith
    have hL : 2 * L - s = -M := by
      dsimp only [L, M]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    rw [hL, hU, integral_sqrt_sq_sub_sq_truncate hz0 hM0]
    have hspan : min z M = spanAt n z s := by rfl
    rw [hspan, smul_eq_mul]
    ring
  rw [hrewrite2, ← intervalIntegral.integral_of_le (by linarith : (2 : ℝ) ≤ 2 * n)]
  unfold face
  have hcont_f : Continuous (fun s => Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s)) := by
    unfold chordPrimitive spanAt
    fun_prop
  have hm1 : (2 : ℝ) ≤ max z 2 := le_max_right z 2
  have hm2 : max z 2 ≤ 2 * n := max_le (by linarith) (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (μ := volume) 2 (max z 2))
    (hcont_f.intervalIntegrable (μ := volume) (max z 2) (2 * n))
  have hzero : ∫ s in (2 : ℝ)..(max z 2),
      Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) = 0 := by
    by_cases hz2 : z ≤ 2
    · rw [max_eq_right hz2, intervalIntegral.integral_same]
    · push Not at hz2
      rw [max_eq_left hz2.le, ← intervalIntegral.integral_zero (a := 2) (b := z)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hz2.le] at hs
      have hle : s ^ 2 - z ^ 2 ≤ 0 := by nlinarith [hs.1, hs.2]
      simp [Real.sqrt_eq_zero'.mpr hle]
  have hdiv : (∫ s in (2 : ℝ)..(2 * n), Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8) =
      (∫ s in (2 : ℝ)..(2 * n), Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s)) / 8 := by
    rw [intervalIntegral.integral_div]
  rw [hdiv, ← hsplit, hzero, zero_add]

end FaceFormula

section EulerScaling

lemma heron_smul (t a b c : ℝ) :
    heron (t * a) (t * b) (t * c) = t ^ 2 * heron a b c := by
  unfold heron
  have h : (t * a + t * b + t * c) * (-(t * a) + t * b + t * c) *
      (t * a - t * b + t * c) * (t * a + t * b - t * c) =
      (t ^ 2) ^ 2 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

lemma heron_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => heron p.1 p.2.1 p.2.2) := by
  unfold heron
  fun_prop

lemma continuous_heron_comp {β : Type*} [TopologicalSpace β] {f1 f2 f3 : β → ℝ}
    (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun x => heron (f1 x) (f2 x) (f3 x)) := by
  unfold heron
  fun_prop

lemma heron_perm12 (a b c : ℝ) : heron a b c = heron b a c := by
  unfold heron; congr 2; ring

lemma heron_perm13 (a b c : ℝ) : heron a b c = heron c b a := by
  unfold heron; congr 2; ring

lemma heron_perm23 (a b c : ℝ) : heron a b c = heron a c b := by
  unfold heron; congr 2; ring

lemma integral_mul_limits {f : ℝ → ℝ} {t a b : ℝ} (ht : t ≠ 0) :
    ∫ x in (t * a)..(t * b), f x = t * ∫ x in a..b, f (t * x) := by
  rw [intervalIntegral.integral_comp_mul_left f ht, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ ht, one_mul]

lemma integral_mul_limits_one {f : ℝ → ℝ} {t n : ℝ} (ht : t ≠ 0) :
    ∫ x in t..(t * n), f x = t * ∫ x in (1 : ℝ)..n, f (t * x) := by
  have h := integral_mul_limits (f := f) (t := t) (a := 1) (b := n) ht
  simpa only [mul_one] using h

noncomputable def K (n t1 t2 t3 : ℝ) : ℝ :=
  ∫ a in t1..(t1 * n), ∫ b in t2..(t2 * n), ∫ c in t3..(t3 * n), heron a b c

lemma K_scale {n t : ℝ} (ht : 0 < t) :
    K n t t t = t ^ 5 * K n 1 1 1 := by
  unfold K
  rw [integral_mul_limits_one ht.ne']
  have h2 : EqOn (fun a => ∫ b in t..(t * n), ∫ c in t..(t * n), heron (t * a) b c)
      (fun a => t ^ 4 * ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c) (uIcc (1 : ℝ) n) := by
    intro a _
    dsimp only
    rw [integral_mul_limits_one ht.ne']
    have h3 : EqOn (fun b => ∫ c in t..(t * n), heron (t * a) (t * b) c)
        (fun b => t ^ 3 * ∫ c in (1 : ℝ)..n, heron a b c) (uIcc (1 : ℝ) n) := by
      intro b _
      dsimp only
      rw [integral_mul_limits_one ht.ne']
      simp_rw [heron_smul]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_const_mul]
    ring
  rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul]
  ring

lemma tendsto_slope_K_left (n : ℝ) :
    Tendsto (fun t => (t - 1)⁻¹ * (K n t t t - K n 1 1 1)) (𝓝[≠] 1) (𝓝 (5 * K n 1 1 1)) := by
  have hd0 : HasDerivAt (fun t : ℝ => t ^ 5 * K n 1 1 1) (5 * K n 1 1 1) 1 := by
    have h := ((hasDerivAt_id (1 : ℝ)).pow 5).mul_const (K n 1 1 1)
    simpa using h
  have hd : HasDerivAt (fun t => K n t t t) (5 * K n 1 1 1) 1 := by
    apply hd0.congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) (fun t ht => K_scale ht)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hslope_eq : slope (fun t => K n t t t) 1 =
      fun t => (t - 1)⁻¹ * (K n t t t - K n 1 1 1) := by
    ext t
    rw [slope_def_module, smul_eq_mul]
  rwa [hslope_eq] at hslope

lemma tendsto_slope_integral_endpoint {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (c : ℝ) :
    Tendsto (fun t => (t - 1)⁻¹ * ∫ x in c..(t * c), G t x) (𝓝[≠] 1) (𝓝 (c * G 1 c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' := ε / (|c| + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hcont_at : ContinuousAt (Function.uncurry G) (1, c) := hG.continuousAt
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont_at ε' hε'
  let δ₁ := min δ (δ / (|c| + 1))
  have hδ₁ : 0 < δ₁ := lt_min hδ (div_pos hδ (by positivity))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ₁, hδ₁, fun t ht hne => ?_⟩
  have ht_abs : |t - 1| < δ₁ := by simpa [Real.dist_eq] using ht
  have hne' : t - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (t - 1)⁻¹ * (∫ x in c..(t * c), G t x) - c * G 1 c =
      (t - 1)⁻¹ * ∫ x in c..(t * c), (G t x - G 1 c) := by
    have hGt : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub (hGt.intervalIntegrable c (t * c))
      (continuous_const.intervalIntegrable c (t * c))]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hring : t * c - c = (t - 1) * c := by ring
    rw [hring]
    field_simp [hne']
  rw [Real.dist_eq, hsub, abs_mul, abs_inv]
  have hbound : ∀ x ∈ uIoc c (t * c), ‖G t x - G 1 c‖ ≤ ε' := by
    intro x hx
    have hx_ucc : x ∈ uIcc c (t * c) := uIoc_subset_uIcc hx
    have hxc : |x - c| ≤ |t * c - c| := by
      rcases le_total c (t * c) with hle | hle
      · rw [uIcc_of_le hle] at hx_ucc
        rw [abs_of_nonneg (sub_nonneg.mpr hx_ucc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hx_ucc.2]
      · rw [uIcc_of_ge hle] at hx_ucc
        rw [abs_of_nonpos (sub_nonpos.mpr hx_ucc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hx_ucc.1]
    have ht1 : |t - 1| < δ := lt_of_lt_of_le ht_abs (min_le_left _ _)
    have hxc_lt : |x - c| < δ := by
      have h1 : |t - 1| < δ / (|c| + 1) := lt_of_lt_of_le ht_abs (min_le_right _ _)
      have h2 : |t * c - c| = |t - 1| * |c| := by
        rw [show t * c - c = (t - 1) * c by ring, abs_mul]
      calc |x - c| ≤ |t * c - c| := hxc
        _ = |t - 1| * |c| := h2
        _ ≤ (δ / (|c| + 1)) * |c| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg c)
        _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |c| + 1)]
          nlinarith [hδ, abs_nonneg c]
    have hpair : dist (t, x) (1, c) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using ht1, by simpa [Real.dist_eq] using hxc_lt⟩
    exact (hdist hpair).le
  have hint_norm : ‖∫ x in c..(t * c), (G t x - G 1 c)‖ ≤ ε' * |t * c - c| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hint_norm
  calc |t - 1|⁻¹ * |∫ x in c..(t * c), (G t x - G 1 c)|
    _ ≤ |t - 1|⁻¹ * (ε' * |t * c - c|) := by gcongr
    _ = |t - 1|⁻¹ * (ε' * (|t - 1| * |c|)) := by
      rw [show t * c - c = (t - 1) * c by ring, abs_mul]
    _ = ε' * |c| := by
      have hpos : |t - 1| ≠ 0 := abs_ne_zero.mpr hne'
      field_simp [hpos]
    _ < ε := by
      dsimp only [ε']
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |c| + 1)]
      nlinarith [hε, abs_nonneg c]

lemma tendsto_slope_integral_box {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (n : ℝ) :
    Tendsto (fun t => (t - 1)⁻¹ * ((∫ x in t..(t * n), G t x) - ∫ x in (1 : ℝ)..n, G t x))
      (𝓝[≠] 1) (𝓝 (n * G 1 n - 1 * G 1 1)) := by
  have h1 := tendsto_slope_integral_endpoint hG n
  have h2 := tendsto_slope_integral_endpoint hG 1
  have hdiff := h1.sub h2
  apply hdiff.congr'
  filter_upwards [self_mem_nhdsWithin] with t _
  have hGt : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hGt.intervalIntegrable (μ := volume) t 1) (hGt.intervalIntegrable (μ := volume) 1 n)
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hGt.intervalIntegrable (μ := volume) t n) (hGt.intervalIntegrable (μ := volume) n (t * n))
  have hc : ∫ x in (1 : ℝ)..(t * 1), G t x = - ∫ x in t..1, G t x := by
    rw [mul_one, intervalIntegral.integral_symm]
  have hcomb : (∫ x in n..(t * n), G t x) - ∫ x in (1 : ℝ)..(t * 1), G t x =
      (∫ x in t..(t * n), G t x) - ∫ x in (1 : ℝ)..n, G t x := by
    rw [hc]
    linarith
  rw [← mul_sub, hcomb]

lemma heron_triple_integral {n : ℝ} (hn : 1 ≤ n) :
    ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c =
      3 * (n * face n n - face n 1) / 5 := by
  let G1 : ℝ → ℝ → ℝ := fun t a => ∫ b in t..(t * n), ∫ c in t..(t * n), heron a b c
  let G2 : ℝ → ℝ → ℝ := fun t b => ∫ a in (1 : ℝ)..n, ∫ c in t..(t * n), heron a b c
  let G3 : ℝ → ℝ → ℝ := fun t c => ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b c
  have hG1_cont : Continuous (Function.uncurry G1) := by
    have hinner : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ c in p.1.1..(p.1.1 * n), heron p.1.2 p.2 c) := by
      have hf : Continuous (Function.uncurry (fun (p : (ℝ × ℝ) × ℝ) c => heron p.1.2 p.2 c)) :=
        continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
      exact continuous_intervalIntegral_var hf (by fun_prop) (by fun_prop)
    exact continuous_intervalIntegral_var (f := fun (q : ℝ × ℝ) (b : ℝ) =>
      ∫ c in q.1..(q.1 * n), heron q.2 b c) hinner (by fun_prop) (by fun_prop)
  have hG2_cont : Continuous (Function.uncurry G2) := by
    have hinner : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ c in p.1.1..(p.1.1 * n), heron p.2 p.1.2 c) := by
      have hf : Continuous (Function.uncurry (fun (p : (ℝ × ℝ) × ℝ) c => heron p.2 p.1.2 c)) :=
        continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
      exact continuous_intervalIntegral_var hf (by fun_prop) (by fun_prop)
    exact continuous_intervalIntegral_var (f := fun (q : ℝ × ℝ) (a : ℝ) =>
      ∫ c in q.1..(q.1 * n), heron a q.2 c) hinner continuous_const continuous_const
  have hG3_cont : Continuous (Function.uncurry G3) := by
    have hinner : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ b in (1 : ℝ)..n, heron p.2 b p.1.2) := by
      have hf : Continuous (Function.uncurry (fun (p : (ℝ × ℝ) × ℝ) b => heron p.2 b p.1.2)) :=
        continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
      exact continuous_intervalIntegral_var hf continuous_const continuous_const
    exact continuous_intervalIntegral_var (f := fun (q : ℝ × ℝ) (a : ℝ) =>
      ∫ b in (1 : ℝ)..n, heron a b q.2) hinner continuous_const continuous_const
  have hG1_val : ∀ z : ℝ, 1 ≤ z → z ≤ n → G1 1 z = face n z := by
    intro z hz1 hzn
    dsimp only [G1]
    rw [one_mul]
    have hperm : (∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron z b c) =
        ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron b c z := by
      apply intervalIntegral.integral_congr
      intro b _
      apply intervalIntegral.integral_congr
      intro c _
      rw [heron_perm12, heron_perm23]
    rw [hperm]
    exact face_eq_double_integral hz1 hzn
  have hG2_val : ∀ z : ℝ, 1 ≤ z → z ≤ n → G2 1 z = face n z := by
    intro z hz1 hzn
    dsimp only [G2]
    rw [one_mul]
    have hperm : (∫ a in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a z c) =
        ∫ a in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a c z := by
      apply intervalIntegral.integral_congr
      intro a _
      apply intervalIntegral.integral_congr
      intro c _
      exact heron_perm23 a z c
    rw [hperm]
    exact face_eq_double_integral hz1 hzn
  have hG3_val : ∀ z : ℝ, 1 ≤ z → z ≤ n → G3 1 z = face n z := by
    intro z hz1 hzn
    exact face_eq_double_integral hz1 hzn
  have ht1 := tendsto_slope_integral_box hG1_cont n
  have ht2 := tendsto_slope_integral_box hG2_cont n
  have ht3 := tendsto_slope_integral_box hG3_cont n
  rw [hG1_val n hn le_rfl, hG1_val 1 le_rfl hn, one_mul] at ht1
  rw [hG2_val n hn le_rfl, hG2_val 1 le_rfl hn, one_mul] at ht2
  rw [hG3_val n hn le_rfl, hG3_val 1 le_rfl hn, one_mul] at ht3
  have hsum := (ht1.add ht2).add ht3
  have hright : Tendsto (fun t => (t - 1)⁻¹ * (K n t t t - K n 1 1 1))
      (𝓝[≠] 1) (𝓝 (n * face n n - face n 1 + (n * face n n - face n 1) +
        (n * face n n - face n 1))) := by
    apply hsum.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with t ht
    have htn : t ≤ t * n := le_mul_of_one_le_right ht.le hn
    have hk1 : K n t t t - K n 1 t t =
        (∫ x in t..(t * n), G1 t x) - ∫ x in (1 : ℝ)..n, G1 t x := by
      simp only [K, G1, one_mul]
    have hk2 : K n 1 t t - K n 1 1 t =
        (∫ x in t..(t * n), G2 t x) - ∫ x in (1 : ℝ)..n, G2 t x := by
      simp only [K, G2, one_mul]
      have hswap1 : (∫ a in (1 : ℝ)..n, ∫ b in t..(t * n), ∫ c in t..(t * n), heron a b c) =
          ∫ b in t..(t * n), ∫ a in (1 : ℝ)..n, ∫ c in t..(t * n), heron a b c := by
        apply intervalIntegral_swap_continuous hn htn
        have hf : Continuous (Function.uncurry (fun (p : ℝ × ℝ) c => heron p.1 p.2 c)) :=
          continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
        exact continuous_intervalIntegral_var (α := ℝ × ℝ) hf continuous_const continuous_const
      have hswap2 : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in t..(t * n), heron a b c) =
          ∫ b in (1 : ℝ)..n, ∫ a in (1 : ℝ)..n, ∫ c in t..(t * n), heron a b c := by
        apply intervalIntegral_swap_continuous hn hn
        have hf : Continuous (Function.uncurry (fun (p : ℝ × ℝ) c => heron p.1 p.2 c)) :=
          continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
        exact continuous_intervalIntegral_var (α := ℝ × ℝ) hf continuous_const continuous_const
      rw [hswap1, hswap2]
    have hk3 : K n 1 1 t - K n 1 1 1 =
        (∫ x in t..(t * n), G3 t x) - ∫ x in (1 : ℝ)..n, G3 t x := by
      simp only [K, G3, one_mul]
      have hswap_bc : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in t..(t * n), heron a b c) =
          ∫ a in (1 : ℝ)..n, ∫ c in t..(t * n), ∫ b in (1 : ℝ)..n, heron a b c := by
        apply intervalIntegral.integral_congr
        intro a _
        apply intervalIntegral_swap_continuous hn htn
        exact continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
      have hswap_ac : (∫ a in (1 : ℝ)..n, ∫ c in t..(t * n), ∫ b in (1 : ℝ)..n, heron a b c) =
          ∫ c in t..(t * n), ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b c := by
        apply intervalIntegral_swap_continuous hn htn
        have hf : Continuous (Function.uncurry (fun (p : ℝ × ℝ) b => heron p.1 b p.2)) :=
          continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
        exact continuous_intervalIntegral_var (α := ℝ × ℝ) hf continuous_const continuous_const
      have hswap_bc1 : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c) =
          ∫ a in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b c := by
        apply intervalIntegral.integral_congr
        intro a _
        apply intervalIntegral_swap_continuous hn hn
        exact continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
      have hswap_ac1 : (∫ a in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b c) =
          ∫ c in (1 : ℝ)..n, ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b c := by
        apply intervalIntegral_swap_continuous hn hn
        have hf : Continuous (Function.uncurry (fun (p : ℝ × ℝ) b => heron p.1 b p.2)) :=
          continuous_heron_comp (by fun_prop) (by fun_prop) (by fun_prop)
        exact continuous_intervalIntegral_var (α := ℝ × ℝ) hf continuous_const continuous_const
      rw [hswap_bc, hswap_ac, hswap_bc1, hswap_ac1]
    rw [← hk1, ← hk2, ← hk3]
    ring
  have heq := tendsto_nhds_unique (tendsto_slope_K_left n) hright
  have hK1 : K n 1 1 1 = ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c := by
    simp only [K, one_mul]
  rw [← hK1]
  linarith

end EulerScaling

end OMA.S_mo_277035_Proof

theorem OMA.solution : type_of% @OMA.S_mo_277035.main := by
  intro n hn
  by_cases h1 : n = 1
  · subst h1
    simp [OMA.S_mo_277035.expected, OMA.S_mo_277035.answer, OMA.S_mo_277035.heron]
    norm_num
  · simp only [OMA.S_mo_277035.expected, OMA.S_mo_277035.answer, h1, ↓reduceIte]
    rw [OMA.S_mo_277035_Proof.triangleMass_eq_massFormula hn,
      OMA.S_mo_277035_Proof.heron_triple_integral hn, div_div, mul_comm 5]
