import OMAStatements.S_mo_398214
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open MeasureTheory Set
open scoped Interval

namespace OMA.S_mo_398214

private theorem outer_endpoints {B q : ℝ} (hB : 2 ≤ B) (hq : 0 < q)
    (hqB : q ≤ B ^ 2) : 1 / B ^ 4 ≤ 1 / (q * B ^ 2) := by
  have hBpos : 0 < B := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  calc
    q * B ^ 2 ≤ B ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hqB (by positivity)
    _ = B ^ 4 := by ring

/-- The original kernel is not integrable across zero. -/
theorem original_kernel_not_integrable {B p q : ℝ} (hB : 2 ≤ B) (hp : 2 < p)
    (hq : 0 < q) (hqB : q ≤ B ^ 2) :
    ¬ IntegrableOn (fun z : ℝ => (min 1 (|z| * B ^ 4)) ^ (-p))
      (Icc (-1 / (q * B ^ 2)) (1 / (q * B ^ 2))) := by
  have hBpos : 0 < B := by linarith
  have hB4 : 0 < B ^ 4 := by positivity
  have hright : 0 < 1 / (q * B ^ 2) := by positivity
  have hleft : 0 < 1 / B ^ 4 := by positivity
  have hab := outer_endpoints hB hq hqB
  intro h
  have hsmall : IntegrableOn (fun z : ℝ => (min 1 (|z| * B ^ 4)) ^ (-p))
      (Ioo 0 (1 / B ^ 4)) := by
    apply h.mono_set
    intro z hz
    exact ⟨by rw [neg_div]; linarith [hz.1], hz.2.le.trans hab⟩
  have hpow : IntegrableOn (fun z : ℝ => (B ^ 4) ^ (-p) * z ^ (-p))
      (Ioo 0 (1 / B ^ 4)) := by
    refine hsmall.congr_fun ?_ measurableSet_Ioo
    intro z hz
    have hzmul : z * B ^ 4 ≤ 1 := (le_div_iff₀ hB4).mp hz.2.le
    simp only [abs_of_pos hz.1, min_eq_right hzmul, Real.mul_rpow hz.1.le hB4.le,
      mul_comm]
  have hcoef : (B ^ 4) ^ (-p) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hB4 _)
  have hsimple : IntegrableOn (fun z : ℝ => z ^ (-p)) (Ioo 0 (1 / B ^ 4)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hcoef) _).mp hpow
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hleft).mp hsimple
  linarith

/-- The kernel equals one on the positive interval above its cutoff. -/
theorem original_kernel_outer_integral {B p q : ℝ} (hB : 2 ≤ B)
    (hq : 0 < q) (hqB : q ≤ B ^ 2) :
    (∫ z : ℝ in (1 / B ^ 4)..(1 / (q * B ^ 2)), (min 1 (|z| * B ^ 4)) ^ (-p)) =
      1 / (q * B ^ 2) - 1 / B ^ 4 := by
  have hBpos : 0 < B := by linarith
  have hB4 : 0 < B ^ 4 := by positivity
  have hab := outer_endpoints hB hq hqB
  calc
    _ = ∫ _z : ℝ in (1 / B ^ 4)..(1 / (q * B ^ 2)), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hab] at hz
      have hzpos : 0 ≤ z := (by positivity : 0 ≤ 1 / B ^ 4).trans hz.1
      have hzmul : 1 ≤ z * B ^ 4 := (div_le_iff₀ hB4).mp hz.1
      simp [abs_of_nonneg hzpos, min_eq_left hzmul]
    _ = _ := by rw [intervalIntegral.integral_const]; simp

/-- Exact integral of the untruncated power on the positive outer interval. -/
theorem original_outer_power_integral {B p q : ℝ} (hB : 2 ≤ B) (hp : 2 < p)
    (hq : 0 < q) (hqB : q ≤ B ^ 2) :
    (∫ z : ℝ in (1 / B ^ 4)..(1 / (q * B ^ 2)), (|z| * B ^ 4) ^ (-p)) =
      ((B ^ 2 / q) ^ (1 - p) - 1) / ((1 - p) * B ^ 4) := by
  have hBpos : 0 < B := by linarith
  have hB4 : 0 < B ^ 4 := by positivity
  have hab := outer_endpoints hB hq hqB
  have hcutoff : 1 / B ^ 4 * B ^ 4 = 1 := by field_simp
  have hend : 1 / (q * B ^ 2) * B ^ 4 = B ^ 2 / q := by
    field_simp
  have hzero : (0 : ℝ) ∉ [[(1 : ℝ), B ^ 2 / q]] := by
    have hone : 1 ≤ B ^ 2 / q := (le_div_iff₀ hq).mpr (by simpa using hqB)
    rw [uIcc_of_le hone]
    exact fun h => (by norm_num : ¬ (1 : ℝ) ≤ 0) h.1
  calc
    _ = ∫ z : ℝ in (1 / B ^ 4)..(1 / (q * B ^ 2)), (z * B ^ 4) ^ (-p) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hab] at hz
      simp only [abs_of_nonneg ((by positivity : 0 ≤ 1 / B ^ 4).trans hz.1)]
    _ = (B ^ 4)⁻¹ • ∫ z : ℝ in (1 : ℝ)..(B ^ 2 / q), z ^ (-p) := by
      rw [intervalIntegral.integral_comp_mul_right (fun z : ℝ => z ^ (-p)) hB4.ne',
        hcutoff, hend]
    _ = _ := by
      rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), Real.one_rpow,
        show -p + 1 = 1 - p by ring, smul_eq_mul]
      rw [inv_mul_eq_div, div_div]

end OMA.S_mo_398214

namespace OMA.S_mo_398214

private lemma finite_rpow_nat_tail (p : ℝ) (hp : 2 < p) (a : ℕ) (ha : 0 < a)
    (s : Finset ℕ) (hs : ∀ q ∈ s, a < q) :
    (∑ q ∈ s, (q : ℝ) ^ (1 - p)) ≤ (a : ℝ) ^ (2 - p) / (p - 2) := by
  let b : ℕ := s.sup id
  have hsub : s ⊆ Finset.Ico (a + 1) (b + 1) := by
    intro q hq
    exact Finset.mem_Ico.mpr ⟨hs q hq, Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)⟩
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hanti : AntitoneOn (fun x : ℝ => x ^ (1 - p)) (Set.Icc (a : ℝ) (b : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
      (fun _ hx => ha'.trans_le hx.1)
  calc
    _ ≤ ∑ q ∈ Finset.Ico (a + 1) (b + 1), (q : ℝ) ^ (1 - p) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => Real.rpow_nonneg (by positivity) _)
    _ = ∑ q ∈ Finset.Ico a b, ((q + 1 : ℕ) : ℝ) ^ (1 - p) :=
      (Finset.sum_Ico_add' (fun q : ℕ => (q : ℝ) ^ (1 - p)) a b 1).symm
    _ ≤ ∫ x in Set.Ioi (a : ℝ), x ^ (1 - p) :=
      hanti.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt (by linarith) ha')
        (fun x hx => Real.rpow_nonneg (ha'.trans hx).le _)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith : 1 - p < -1) ha',
        show 1 - p + 1 = 2 - p by ring, show 2 - p = -(p - 2) by ring, div_neg, neg_div, neg_neg]

lemma finite_rpow_tail (p : ℝ) (hp : 2 < p) (A : ℝ) (hA : 1 ≤ A)
    (s : Finset ℕ) (hs : ∀ q ∈ s, A < (q : ℝ)) :
    (∑ q ∈ s, (q : ℝ) ^ (1 - p)) ≤ ((1 / 2 : ℝ) ^ (2 - p) / (p - 2)) * A ^ (2 - p) := by
  let a := ⌊A⌋₊
  have ha : 1 ≤ a := (Nat.one_le_floor_iff A).2 hA
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hhalf : A / 2 ≤ (a : ℝ) := by
    have hf := Nat.lt_floor_add_one A
    change A < (a : ℝ) + 1 at hf
    linarith
  calc
    _ ≤ (a : ℝ) ^ (2 - p) / (p - 2) :=
      finite_rpow_nat_tail p hp a ha s (fun q hq =>
        (Nat.floor_lt (by linarith : 0 ≤ A)).2 (hs q hq))
    _ ≤ (A / 2) ^ (2 - p) / (p - 2) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) hhalf (by linarith))
        (by linarith)
    _ = _ := by
      rw [show A / 2 = (1 / 2 : ℝ) * A by ring, Real.mul_rpow (by norm_num) (by linarith)]
      ring

lemma finite_rpow_total (p : ℝ) (hp : 2 < p) (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q) :
    (∑ q ∈ s, (q : ℝ) ^ (1 - p)) ≤ 1 + 1 / (p - 2) := by
  have ht := finite_rpow_nat_tail p hp 1 Nat.one_pos (s.erase 1) (fun q hq =>
    lt_of_le_of_ne (hs q (Finset.mem_of_mem_erase hq)) (Ne.symm (Finset.ne_of_mem_erase hq)))
  simp only [Nat.cast_one, Real.one_rpow] at ht
  by_cases h : 1 ∈ s
  · have hsplit := Finset.sum_erase_add (s := s) (f := fun q : ℕ => (q : ℝ) ^ (1 - p)) h
    simp only [Nat.cast_one, Real.one_rpow] at hsplit
    linarith
  · rw [Finset.erase_eq_of_notMem h] at ht
    linarith

end OMA.S_mo_398214

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_398214

private noncomputable def decayProfile (p x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max 1 |x|) ^ (-p))

private theorem decayProfile_measurable (p : ℝ) : Measurable (decayProfile p) := by
  have hb : Continuous (fun x : ℝ => max 1 |x|) := continuous_const.max continuous_abs
  exact (hb.rpow_const fun x => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).measurable.ennreal_ofReal

private theorem decayProfile_affine (c K p : ℝ) (hK : 0 < K)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in (fun x : ℝ => (x - c) * K) ⁻¹' s,
      ENNReal.ofReal ((max 1 (|x - c| * K)) ^ (-p)) ∂volume) =
      ENNReal.ofReal K⁻¹ * (∫⁻ x in s, decayProfile p x ∂volume) := by
  have ha : MeasurePreserving (fun x : ℝ => x - c) volume volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-c))
  have hm : Measure.map (fun x : ℝ => (x - c) * K) volume =
      ENNReal.ofReal K⁻¹ • (volume : Measure ℝ) := by
    change Measure.map ((· * K) ∘ (· - c)) volume = _
    rw [← Measure.map_map (measurable_mul_const K) ha.measurable, ha.map_eq,
      Real.map_volume_mul_right hK.ne', abs_of_pos (inv_pos.mpr hK)]
  have he := setLIntegral_map (μ := (volume : Measure ℝ)) hs (decayProfile_measurable p)
    (g := fun x : ℝ => (x - c) * K) (by fun_prop)
  rw [hm, setLIntegral_smul_measure] at he
  simpa only [decayProfile, abs_mul, abs_of_pos hK, smul_eq_mul] using he.symm

private theorem decayProfile_Ioi (p T : ℝ) (hp : 2 < p) (hT : 1 ≤ T) :
    (∫⁻ x in Ioi T, decayProfile p x ∂volume) =
      ENNReal.ofReal (T ^ (1 - p) / (p - 1)) := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hp' : -p < -1 := by linarith
  calc
    (∫⁻ x in Ioi T, decayProfile p x ∂volume) =
        (∫⁻ x in Ioi T, ENNReal.ofReal (x ^ (-p)) ∂volume) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : T < x := hx
      rw [decayProfile, abs_of_pos (hTpos.trans hx'),
        max_eq_right (hT.trans hx'.le)]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp' hTpos)
        (ae_restrict_of_forall_mem measurableSet_Ioi
          (fun x hx => Real.rpow_nonneg (hTpos.trans (show T < x from hx)).le _)),
        integral_Ioi_rpow_of_lt hp' hTpos]
      congr 1
      rw [show -p + 1 = 1 - p by ring, neg_div, ← div_neg, show -(1 - p) = p - 1 by ring]

private theorem decayProfile_tail (p T : ℝ) (hp : 2 < p) (hT : 1 ≤ T) :
    (∫⁻ x in {x : ℝ | T < |x|}, decayProfile p x ∂volume) =
      ENNReal.ofReal (2 * (T ^ (1 - p) / (p - 1))) := by
  have hset : {x : ℝ | T < |x|} = Ioi T ∪ Iio (-T) := by
    ext x
    change T < |x| ↔ T < x ∨ x < -T
    rw [abs_eq_max_neg, lt_max_iff, lt_neg]
  have hneg : (∫⁻ x in Iio (-T), decayProfile p x ∂volume) =
      (∫⁻ x in Ioi T, decayProfile p x ∂volume) := by
    have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Ioi T) measurableSet_Ioi (decayProfile_measurable p)
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi T = Iio (-T) := by
      ext x
      change T < -x ↔ x < -T
      rw [lt_neg]
    simpa only [hpre, decayProfile, abs_neg] using he
  have hd : Disjoint (Ioi T) (Iio (-T)) := by
    refine disjoint_left.2 ?_
    intro x hx hy
    have hx' : T < x := hx
    have hy' : x < -T := hy
    linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 ≤ T ^ (1 - p) / (p - 1) :=
    div_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) _) hp1.le
  rw [hset, lintegral_union measurableSet_Iio hd, hneg, decayProfile_Ioi p T hp hT,
    two_mul, ENNReal.ofReal_add hq hq]

private theorem decayProfile_full (p : ℝ) (hp : 2 < p) :
    (∫⁻ x : ℝ, decayProfile p x ∂volume) = ENNReal.ofReal (2 * (1 + 1 / (p - 1))) := by
  have hset : (Icc (-1 : ℝ) 1)ᶜ = {x : ℝ | 1 < |x|} := by
    ext x
    change ¬ ((-1 : ℝ) ≤ x ∧ x ≤ 1) ↔ 1 < |x|
    rw [not_and_or, not_le, not_le, abs_eq_max_neg, lt_max_iff, lt_neg, or_comm]
  have hinner : (∫⁻ x in Icc (-1 : ℝ) 1, decayProfile p x ∂volume) = ENNReal.ofReal 2 := by
    calc
      (∫⁻ x in Icc (-1 : ℝ) 1, decayProfile p x ∂volume) =
          (∫⁻ _ in Icc (-1 : ℝ) 1, 1 ∂volume) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro x hx
        rw [decayProfile, max_eq_left (abs_le.mpr hx), Real.one_rpow, ENNReal.ofReal_one]
      _ = _ := by rw [setLIntegral_one, Real.volume_Icc]; norm_num
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 ≤ 2 * (1 / (p - 1)) := by positivity
  rw [← lintegral_add_compl (μ := volume) (A := Icc (-1 : ℝ) 1)
      (decayProfile p) measurableSet_Icc, hinner, hset, decayProfile_tail p 1 hp le_rfl,
    Real.one_rpow, mul_add, mul_one, ENNReal.ofReal_add (show 0 ≤ (2 : ℝ) by norm_num) hq]

theorem decay_lintegral_le (c K p : ℝ) (hK : 0 < K) (hp : 2 < p) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((max 1 (|x - c| * K)) ^ (-p)) ∂volume) ≤
      ENNReal.ofReal (2 * (1 + 1 / (p - 1)) / K) := by
  have he := decayProfile_affine c K p hK (s := univ) MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at he
  rw [decayProfile_full p hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le),
    mul_comm K⁻¹, ← div_eq_mul_inv] at he
  exact he.le

theorem decay_tail_lintegral_le (c K p T : ℝ) (hK : 0 < K) (hp : 2 < p) (hT : 1 ≤ T) :
    (∫⁻ x in {x : ℝ | T / K < |x - c|}, ENNReal.ofReal ((max 1 (|x - c| * K)) ^ (-p))
      ∂volume) ≤ ENNReal.ofReal (2 * T ^ (1 - p) / ((p - 1) * K)) := by
  have hs : MeasurableSet {x : ℝ | T < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have he := decayProfile_affine c K p hK hs
  have hpre : (fun x : ℝ => (x - c) * K) ⁻¹' {x : ℝ | T < |x|} =
      {x : ℝ | T / K < |x - c|} := by
    ext x
    change T < |(x - c) * K| ↔ T / K < |x - c|
    rw [abs_mul, abs_of_pos hK, div_lt_iff₀ hK]
  rw [hpre, decayProfile_tail p T hp hT,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)] at he
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hp' : p - 1 ≠ 0 := by linarith
  field_simp
  exact le_rfl

end OMA.S_mo_398214

open MeasureTheory Set
open scoped Interval ENNReal

namespace OMA.S_mo_398214

private theorem measurable_minor (B D : ℝ) : MeasurableSet (minor B D) := by
  classical
  unfold minor
  apply measurableSet_Icc.diff
  rw [show {x : ℝ | ∃ q a : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
      (q : ℝ) ≤ B ^ D ∧ |x - center q a| ≤ radius B D} =
    ⋃ q : ℕ, ⋃ a : ℕ, {x : ℝ | 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
      (q : ℝ) ≤ B ^ D ∧ |x - center q a| ≤ radius B D} by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion]
  ]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 0 < q ∧ a ≤ q ∧ a.Coprime q ∧ (q : ℝ) ≤ B ^ D
  · have hcont : Continuous (fun x : ℝ => |x - center q a|) := by fun_prop
    have hs := measurableSet_le hcont.measurable (measurable_const (a := radius B D))
    convert hs using 1
    ext x
    exact ⟨fun hx => hx.2.2.2.2, fun hx => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hx⟩⟩
  · convert MeasurableSet.empty using 1
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hx => h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

private theorem denominator_mem {B : ℝ} {q : ℕ} :
    q ∈ denominators B ↔ 0 < q ∧ (q : ℝ) ≤ B ^ 2 := by
  simp [denominators, Nat.le_floor_iff (sq_nonneg B), Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

private theorem rational_cover {B x : ℝ} (hB : 2 ≤ B) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ denominators B, ∃ a ∈ Finset.range (q+1),
      a.Coprime q ∧ |x - center q a| ≤ width B q := by
  let N := ⌊B ^ 2⌋₊
  have hN : 0 < N := by
    change 1 ≤ ⌊B ^ 2⌋₊
    exact (Nat.le_floor_iff (sq_nonneg B)).mpr (by push_cast; nlinarith)
  obtain ⟨r, hr, hrN⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
  have hden : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hNreal : B ^ 2 ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hr' : |x - (r : ℝ)| ≤ width B r.den :=
    hr.trans (one_div_le_one_div_of_le (by positivity)
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hNreal hden.le))
  have hBsq : (1 : ℝ) < B ^ 2 := by nlinarith
  have hsmall : width B r.den < 1 / (r.den : ℝ) := by
    unfold width
    exact one_div_lt_one_div_of_lt hden (by nlinarith [mul_lt_mul_of_pos_left hBsq hden])
  have hrep : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    have hcast := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den r)
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hcast.symm
  have hnum0 : 0 ≤ r.num := by
    by_contra! h
    have hle : (r.num : ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    have hneg : (r : ℝ) ≤ - (1 / (r.den : ℝ)) := by
      rw [hrep, ← neg_div]
      exact div_le_div_of_nonneg_right hle hden.le
    linarith [(abs_le.mp (hr'.trans hsmall.le)).2,
      (abs_lt.mp (hr'.trans_lt hsmall)).2, hx.1]
  have hnum1 : r.num ≤ (r.den : ℤ) := by
    by_contra! h
    have hle : (r.den : ℝ) + 1 ≤ (r.num : ℝ) := by
      exact_mod_cast (show (r.den : ℤ) + 1 ≤ r.num by omega)
    have hpos : 1 + 1 / (r.den : ℝ) ≤ (r : ℝ) := by
      calc
        _ = ((r.den : ℝ) + 1) / (r.den : ℝ) := by rw [add_div, div_self hden.ne']
        _ ≤ _ := by rw [hrep]; exact div_le_div_of_nonneg_right hle hden.le
    linarith [(abs_lt.mp (hr'.trans_lt hsmall)).1, hx.2]
  have heq : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  refine ⟨r.den, Finset.mem_Icc.mpr ⟨r.pos, hrN⟩, r.num.toNat, ?_, ?_, ?_⟩
  · apply Finset.mem_range.mpr
    omega
  · have hnat : r.num.toNat = r.num.natAbs := by omega
    rw [hnat]
    exact r.reduced
  · have hcast : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast heq
    unfold center
    rwa [hcast, ← hrep]

private theorem finite_integral_cover {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (F : ℝ → ℝ≥0∞) {m : Set ℝ}
    (hm : ∀ x ∈ m, ∃ i ∈ s, x ∈ A i) :
    (∫⁻ x in m, F x) ≤ ∑ i ∈ s, ∫⁻ x in A i, F x := by
  classical
  calc
    _ ≤ ∫⁻ x in (⋃ i : s, A i), F x := lintegral_mono_set (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := hm x hx
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
    _ ≤ ∑' i : s, ∫⁻ x in A i, F x := lintegral_iUnion_le _ _
    _ = _ := Finset.tsum_subtype' s (fun i => ∫⁻ x in A i, F x)

private theorem measurable_posted (B p : ℝ) : Measurable (posted B p) := by
  unfold posted
  have hbase : Continuous (fun z : ℝ => min 1 (|z| * B ^ 4)) := by fun_prop
  exact measurable_const.piecewise (measurableSet_singleton 0)
    (hbase.measurable.pow_const _).ennreal_ofReal

private def approximationArc (B : ℝ) (q a : ℕ) : Set ℝ :=
  if a.Coprime q then (fun x : ℝ => x - center q a) ⁻¹' Icc (-width B q) (width B q) else ∅

private theorem arc_cover {B D : ℝ} (hB : 2 ≤ B) (x : ℝ) (hx : x ∈ minor B D) :
    ∃ q ∈ denominators B, ∃ a ∈ Finset.range (q+1), x ∈ approximationArc B q a := by
  obtain ⟨q, hq, a, ha, haC, hz⟩ := rational_cover hB hx.1
  exact ⟨q, hq, a, ha, by
    unfold approximationArc
    rw [if_pos haC]
    exact abs_le.mp hz⟩

private theorem weak_cover (B D p : ℝ) (F : ℝ → ℝ≥0∞) (hB : 2 ≤ B)
    (h : ∀ q a : ℕ, 0 < q → a ≤ q → a.Coprime q → (q : ℝ) ≤ B ^ 2 →
      ∀ z : ℝ, |z| ≤ 1 / (q : ℝ) ^ 2 →
        F (center q a + z) ≤ ENNReal.ofReal ((q : ℝ) ^ (-p)) * posted B p z) :
    (∫⁻ x in minor B D, F x) ≤ ∑ q ∈ denominators B,
      ENNReal.ofReal ((2 : ℝ) * (q : ℝ) ^ (1-p)) *
        ∫⁻ z in Icc (-width B q) (width B q), posted B p z := by
  classical
  let A (q : ℕ) := ⋃ a : Finset.range (q+1), approximationArc B q a
  have hu : ∀ x ∈ minor B D, ∃ q ∈ denominators B, x ∈ A q := by
    intro x hx
    obtain ⟨q, hq, a, ha, hxa⟩ := arc_cover hB x hx
    exact ⟨q, hq, mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩⟩
  refine (finite_integral_cover _ A F hu).trans (Finset.sum_le_sum fun q hq => ?_)
  obtain ⟨hq0, hqB⟩ := denominator_mem.mp hq
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hwidth : width B q ≤ 1 / (q : ℝ)^2 := by
    unfold width
    exact one_div_le_one_div_of_le (by positivity) (by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hqB hqr.le)
  let W := ∫⁻ z in Icc (-width B q) (width B q), posted B p z
  have htrans (a : ℕ) (ha : a ∈ Finset.range (q+1)) :
      (∫⁻ x in approximationArc B q a, F x) ≤ ENNReal.ofReal ((q : ℝ)^(-p)) * W := by
    by_cases hc : a.Coprime q
    · rw [approximationArc, if_pos hc]
      let g (z : ℝ) := ENNReal.ofReal ((q : ℝ)^(-p)) * posted B p z
      have hg : Measurable g := measurable_const.mul (measurable_posted _ _)
      calc
        _ ≤ ∫⁻ x in (fun x : ℝ => x - center q a) ⁻¹'
          Icc (-width B q) (width B q), g (x - center q a) := by
            apply setLIntegral_mono ((hg.comp (measurable_id.sub measurable_const)))
            intro x hx
            have hz : |x - center q a| ≤ width B q := abs_le.mpr hx
            have hh := h q a hq0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hc hqB
              (x - center q a) (hz.trans hwidth)
            simpa [g, add_comm, sub_add_cancel] using hh
        _ = _ := by
          have hshift : MeasurePreserving (fun x : ℝ => x - center q a) volume volume := by
            simpa only [sub_eq_add_neg] using
              measurePreserving_add_right (volume : Measure ℝ) (-center q a)
          rw [hshift.setLIntegral_comp_preimage measurableSet_Icc hg]
          exact lintegral_const_mul _ (measurable_posted _ _)
    · simp [approximationArc, hc]
  have hs : (∫⁻ x in A q, F x) ≤ ∑ a ∈ Finset.range (q+1),
      ∫⁻ x in approximationArc B q a, F x :=
    finite_integral_cover _ _ _ fun x hx => by
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact ⟨a, a.property, ha⟩
  refine hs.trans ((Finset.sum_le_sum htrans).trans ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcoef : ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((q : ℝ)^(-p)) ≤
      ENNReal.ofReal (2 * (q : ℝ) ^ (1-p)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg, Real.rpow_add hqr, Real.rpow_one]
    have hqq : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast (show q+1 ≤ 2*q by omega)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hqq (Real.rpow_nonneg hqr.le (-p))
  rw [← mul_assoc]
  gcongr

end OMA.S_mo_398214

open MeasureTheory Set
open scoped Interval ENNReal

namespace OMA.S_mo_398214

private theorem weyl_split {B p : ℝ} {q : ℕ} {z : ℝ} (hB : 2 ≤ B) (hp : 2 < p)
    (hq : 0 < q) (hqB : (q : ℝ) ≤ B ^ 2) (hz : |z| ≤ width B q) :
    weyl B p q z ≤ 3 ^ p * (2 * B ^ (-2*p) + (q : ℝ) ^ (-p) * decay B p z) := by
  have hb : 0 < B := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hA : 0 ≤ B ^ (-3 : ℝ) := by positivity
  have hC : 0 ≤ (q : ℝ) * max |z| (1 / B ^ 4) :=
    mul_nonneg hqr.le ((abs_nonneg _).trans (le_max_left _ _))
  have hD : 0 ≤ (((q : ℝ) * max 1 (|z| * B ^ 4))⁻¹) :=
    inv_nonneg.mpr (mul_nonneg hqr.le (zero_le_one.trans (le_max_left _ _)))
  have h23 : B ^ (-3 : ℝ) ≤ B ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmid : (q : ℝ) * max |z| (1 / B ^ 4) ≤ B ^ (-2 : ℝ) := by
    have hbneg : B ^ (-2 : ℝ) = 1 / B ^ 2 := by
      rw [Real.rpow_neg hb.le, Real.rpow_two, one_div]
    rw [hbneg]
    have hleft : (q : ℝ) * |z| ≤ 1 / B ^ 2 := by
      calc
        _ ≤ (q : ℝ) * width B q := mul_le_mul_of_nonneg_left hz hqr.le
        _ = _ := by unfold width; field_simp
    have hright : (q : ℝ) * (1 / B ^ 4) ≤ 1 / B ^ 2 := by
      calc
        _ ≤ B ^ 2 * (1 / B ^ 4) := mul_le_mul_of_nonneg_right hqB (by positivity)
        _ = _ := by field_simp
    rw [mul_max_of_nonneg _ _ hqr.le]
    exact max_le hleft hright
  unfold weyl
  let u := B ^ (-3 : ℝ)
  let v := (q : ℝ) * max |z| (1 / B ^ 4)
  let w := (((q : ℝ) * max 1 (|z| * B ^ 4))⁻¹)
  have h1 : u ^ p ≤ B ^ (-2*p) := by
    rw [Real.rpow_mul hb.le]
    exact Real.rpow_le_rpow hA h23 (by linarith)
  have h2 : v ^ p ≤ B ^ (-2*p) := by
    rw [Real.rpow_mul hb.le]
    exact Real.rpow_le_rpow hC hmid (by linarith)
  have h3 : w ^ p = (q : ℝ) ^ (-p) * decay B p z := by
    unfold w decay
    rw [← Real.rpow_neg_eq_inv_rpow,
      Real.mul_rpow hqr.le (zero_le_one.trans (le_max_left _ _))]
  let m := max u (max v w)
  have hm : 0 ≤ m := hA.trans (le_max_left _ _)
  have hh : u + v + w ≤ 3 * m := by
    linarith [le_max_left u (max v w),
      (le_max_left v w).trans (le_max_right u (max v w)),
      (le_max_right v w).trans (le_max_right u (max v w))]
  change (u+v+w)^p ≤ _
  calc
    _ ≤ (3*m)^p := Real.rpow_le_rpow (by linarith) hh (by linarith)
    _ = 3^p * max (u^p) (max (v^p) (w^p)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hm]
      have hu : 0 ≤ u := hA
      have hv : 0 ≤ v := hC
      have hw : 0 ≤ w := hD
      have hp0 : 0 ≤ p := by linarith
      unfold m
      rw [Real.rpow_max hu (hv.trans (le_max_left v w)) hp0, Real.rpow_max hv hw hp0]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 0 ≤ B ^ (-2*p) := by positivity
      have hs : 0 ≤ w ^ p := Real.rpow_nonneg hD _
      rw [← h3]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))

private theorem strong_cover (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B D : ℝ) (F : ℝ → ℝ≥0∞), 2 ≤ B → 0 < D → D < 1 →
      (∀ q a : ℕ, 0 < q → a ≤ q → a.Coprime q → (q : ℝ) ≤ B ^ 2 →
        ∀ z : ℝ, |z| ≤ width B q → F (center q a + z) ≤ ENNReal.ofReal (weyl B p q z)) →
      (∫⁻ x in minor B D, F x) ≤ ENNReal.ofReal (C * B ^ (-4 - D * (p - 2))) := by
  classical
  let U : ℝ := 1 + 1 / (p-2)
  let V : ℝ := (1/2 : ℝ) ^ (2-p) / (p-2)
  let L : ℝ := 2 * (1 + 1 / (p-1))
  have hp2 : 0 < p-2 := sub_pos.mpr hp
  have hp1 : 0 < p-1 := by linarith
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨3^p * (2 + 2* (V*L + U*(2/(p-1)))), by positivity, ?_⟩
  intro B D F hB hD hD1 h
  have hb : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hB4 : 0 < B ^ 4 := by positivity
  let T := B ^ D
  have hT : 1 ≤ T := Real.one_le_rpow hb1 hD.le
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hrad : radius B D = T / B ^ 4 := by
    unfold radius T
    rw [Real.rpow_add hb, show B ^ (-4 : ℝ) = (B ^ (4 : ℕ))⁻¹ by
      rw [Real.rpow_neg hb.le]; norm_num]
    ring
  let M : ℝ := 3^p * (2 * B^(-2*p))
  let H (x : ℝ) := F x - ENNReal.ofReal M
  let A (q a : ℕ) := minor B D ∩ approximationArc B q a
  let Aq (q : ℕ) := ⋃ a : Finset.range (q+1), A q a
  let g (q : ℕ) (z : ℝ) := ENNReal.ofReal (3^p * (q : ℝ)^(-p)) * ENNReal.ofReal (decay B p z)
  let S := denominators B
  let K (q : ℕ) : ℝ :=
    if T < (q : ℝ) then L / B^4 else 2*T^(1-p)/((p-1)*B^4)
  have hK (q : ℕ) : 0 ≤ K q := by unfold K; split <;> positivity
  have hgm (c : ℝ) : Measurable fun x : ℝ => ENNReal.ofReal (decay B p (x-c)) := by
    unfold decay
    have hbase : Continuous (fun x : ℝ => max 1 (|x-c| * B^4)) := by fun_prop
    exact (hbase.measurable.pow_const _).ennreal_ofReal
  have hlocal (q : ℕ) (hq : q ∈ S) (a : ℕ) (ha : a ∈ Finset.range (q+1)) :
      (∫⁻ x in A q a, H x) ≤ ENNReal.ofReal (3^p * (q : ℝ)^(-p) * K q) := by
    obtain ⟨hq0, hqB⟩ := denominator_mem.mp hq
    have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
    have haz : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hc : a.Coprime q
    · have hm : MeasurableSet (A q a) := by
        simp only [A, approximationArc, if_pos hc]
        exact (measurable_minor B D).inter (measurableSet_Icc.preimage (measurable_id.sub measurable_const))
      have hpoint : ∀ x ∈ A q a, H x ≤ g q (x-center q a) := by
        intro x hx
        have hxarc : |x-center q a| ≤ width B q := by
          apply abs_le.mpr
          have hx' : x ∈ approximationArc B q a := hx.2
          unfold approximationArc at hx'
          rw [if_pos hc] at hx'
          exact hx' 
        have hF := h q a hq0 haz hc hqB _ hxarc
        have hle := weyl_split hB hp hq0 hqB hxarc
        have hnon : 0 ≤ 3^p * (q : ℝ)^(-p) * decay B p (x-center q a) := by
          unfold decay; positivity
        apply tsub_le_iff_right.mpr
        calc
          F x ≤ ENNReal.ofReal (weyl B p q (x-center q a)) := by
            simpa [add_comm, sub_add_cancel] using hF
          _ ≤ ENNReal.ofReal (3^p * (2 * B ^ (-2*p) + (q : ℝ)^(-p) * decay B p (x-center q a))) :=
            ENNReal.ofReal_le_ofReal hle
          _ = _ := by
            have heq : 3^p * (2 * B ^ (-2*p) + (q : ℝ)^(-p) * decay B p (x-center q a)) =
                M + 3^p * (q : ℝ)^(-p) * decay B p (x-center q a) := by dsimp [M]; ring
            rw [heq, ENNReal.ofReal_add (by dsimp [M]; positivity) hnon,
              ENNReal.ofReal_mul (by positivity : 0 ≤ 3^p * (q : ℝ)^(-p)), add_comm]
      have hcomp : (∫⁻ x in A q a, ENNReal.ofReal (decay B p (x-center q a))) ≤
          ENNReal.ofReal (K q) := by
        by_cases ht : T < (q : ℝ)
        · change _ ≤ ENNReal.ofReal (if T < (q : ℝ) then _ else _)
          rw [if_pos ht]
          exact (setLIntegral_le_lintegral _ _).trans
            (decay_lintegral_le (center q a) (B^4) p hB4 hp)
        · change _ ≤ ENNReal.ofReal (if T < (q : ℝ) then _ else _)
          rw [if_neg ht]
          apply le_trans (lintegral_mono_set (t := {x : ℝ | T/B^4 < |x-center q a|}) ?_)
            (decay_tail_lintegral_le (center q a) (B^4) p T hB4 hp hT)
          intro x hx
          rw [← hrad]
          exact lt_of_not_ge fun hh => hx.1.2 ⟨q, a, hq0, haz, hc, le_of_not_gt ht, hh⟩
      refine (setLIntegral_mono' hm hpoint).trans ?_
      change (∫⁻ x in A q a, ENNReal.ofReal (3^p * (q : ℝ)^(-p)) *
        ENNReal.ofReal (decay B p (x-center q a))) ≤ _
      rw [lintegral_const_mul _ (hgm (center q a)),
        ENNReal.ofReal_mul (p := 3^p * (q : ℝ)^(-p)) (q := K q) (by positivity)]
      gcongr
    · simp [A, approximationArc, hc]
  have hsum : (∫⁻ x in minor B D, H x) ≤
      ENNReal.ofReal (3^p * 2 * ∑ q ∈ S, (q : ℝ)^(1-p) * K q) := by
    have hcov : ∀ x ∈ minor B D, ∃ q ∈ S, x ∈ Aq q := by
      intro x hx
      obtain ⟨q, hq, a, ha, hxa⟩ := arc_cover hB x hx
      exact ⟨q, hq, mem_iUnion.mpr ⟨⟨a, ha⟩, hx, hxa⟩⟩
    refine (finite_integral_cover _ Aq _ hcov).trans ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq0, hqB⟩ := denominator_mem.mp hq
    have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
    have hcovq : ∀ x ∈ Aq q, ∃ a ∈ Finset.range (q+1), x ∈ A q a := by
      intro x hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact ⟨a, a.property, ha⟩
    refine (finite_integral_cover _ _ _ hcovq).trans ((Finset.sum_le_sum (hlocal q hq)).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg, Real.rpow_add hqr, Real.rpow_one]
    have hs : ((q+1 : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast (show q+1 ≤ 2*q by omega)
    calc
      _ ≤ 2 * q * (3^p * (q : ℝ)^(-p) * K q) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  have habs : (∫⁻ x in minor B D, F x) ≤
      ENNReal.ofReal (M + 3^p * 2 * ∑ q ∈ S, (q : ℝ)^(1-p) * K q) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    calc
      _ ≤ ∫⁻ x in minor B D, ENNReal.ofReal M + H x := lintegral_mono fun _ => le_add_tsub
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const]
        apply add_le_add _ hsum
        calc
          _ ≤ ∫⁻ _x in Icc (0 : ℝ) 1, ENNReal.ofReal M :=
            lintegral_mono_set sdiff_subset
          _ = _ := by simp
  refine habs.trans (ENNReal.ofReal_le_ofReal ?_)
  let SL := S.filter fun q : ℕ => T < (q : ℝ)
  let SS := S.filter fun q : ℕ => ¬ T < (q : ℝ)
  have hSL : ∑ q ∈ SL, (q : ℝ)^(1-p) ≤ V*T^(2-p) :=
    finite_rpow_tail p hp T hT SL (fun q hq => (Finset.mem_filter.mp hq).2)
  have hSS : ∑ q ∈ SS, (q : ℝ)^(1-p) ≤ U :=
    finite_rpow_total p hp SS (fun q hq => (denominator_mem.mp (Finset.mem_filter.mp hq).1).1)
  let E : ℝ := -4 - D*(p-2)
  have hbase : B^(-2*p) ≤ B^E := by
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have := mul_nonneg (sub_nonneg.mpr hD1.le) (sub_nonneg.mpr hp.le)
    dsimp [E]
    nlinarith
  have he : T^(2-p) / B^4 = B^E := by
    dsimp [T, E]
    rw [← Real.rpow_mul hb.le, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hb.le,
      ← Real.rpow_add hb]
    congr 1
    push_cast
    ring
  have htcomp : T^(1-p) ≤ T^(2-p) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have htail : ∑ q ∈ S, (q : ℝ)^(1-p) * K q ≤ (V*L + U*(2/(p-1))) * B^E := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun q : ℕ => T < (q : ℝ))]
    change (∑ q ∈ SL, _) + (∑ q ∈ SS, _) ≤ _
    have hl : ∑ q ∈ SL, (q : ℝ)^(1-p) * K q ≤ V*L*B^E := by
      calc
        _ = (∑ q ∈ SL, (q : ℝ)^(1-p)) * (L/B^4) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun q hq => by simp [K, (Finset.mem_filter.mp hq).2]
        _ ≤ V*T^(2-p)*(L/B^4) := mul_le_mul_of_nonneg_right hSL (by positivity)
        _ = _ := by rw [← he]; ring
    have hs : ∑ q ∈ SS, (q : ℝ)^(1-p) * K q ≤ U*(2/(p-1))*B^E := by
      calc
        _ = (∑ q ∈ SS, (q : ℝ)^(1-p)) * (2*T^(1-p)/((p-1)*B^4)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun q hq => by simp [K, (Finset.mem_filter.mp hq).2]
        _ ≤ U * (2*T^(1-p)/((p-1)*B^4)) := mul_le_mul_of_nonneg_right hSS (by positivity)
        _ ≤ U * (2*T^(2-p)/((p-1)*B^4)) := by gcongr
        _ = _ := by rw [← he]; field_simp
    rw [add_mul]
    exact add_le_add hl hs
  calc
    _ ≤ 3^p*(2*B^E) + 3^p*2*((V*L+U*(2/(p-1)))*B^E) :=
      add_le_add (by dsimp [M]; gcongr) (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = _ := by ring

private lemma postedSum_eq_top {B p : ℝ} (hB : 2 ≤ B) (hp : 2 < p) :
    postedSum B p = ⊤ := by
  have hb : 0 < B := by linarith
  have h1 : 1 ∈ denominators B := denominator_mem.mpr ⟨by decide, by
    simpa only [Nat.cast_one] using (show (1 : ℝ) ≤ B^2 by nlinarith [sq_nonneg (B-2)])⟩
  have htop : (∫⁻ z in Icc (-width B 1) (width B 1), posted B p z) = ⊤ := by
    by_contra hf
    let f (z : ℝ) := (min 1 (|z| * B^4)) ^ (-p)
    have hm : Measurable f := by
      have hc : Continuous (fun z : ℝ => min 1 (|z| * B^4)) := by fun_prop
      exact hc.measurable.pow_const _
    have hle : ∀ z, ENNReal.ofReal (f z) ≤ posted B p z := by
      intro z
      by_cases hz : z = 0 <;> simp [f, posted, hz]
    have hin : IntegrableOn f (Icc (-width B 1) (width B 1)) :=
      ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (fun z => Real.rpow_nonneg (by positivity) (-p)))).mpr
        ((lintegral_mono hle).trans_lt (lt_top_iff_ne_top.mpr hf))⟩
    apply original_kernel_not_integrable hB hp (by norm_num : (0 : ℝ) < 1)
      (by nlinarith : (1 : ℝ) ≤ B^2)
    simpa [f, width, neg_div] using hin
  apply top_unique
  have hle := Finset.single_le_sum (f := fun q : ℕ =>
      ENNReal.ofReal (2 * (q : ℝ) ^ (1-p)) *
        ∫⁻ z in Icc (-width B q) (width B q), posted B p z) (fun _ _ => zero_le) h1
  simpa [postedSum, htop, ENNReal.mul_top] using hle

/-- Periodicity transfers the estimate at the representative one to zero. -/
private lemma extend_numerator_bound {B : ℝ} {F : ℝ → ℝ≥0∞}
    {W : ℕ → ℝ} {G : ℕ → ℝ → ℝ≥0∞} (hF : Function.Periodic F 1)
    (h : ∀ q a : ℕ, 0 < q → 1 ≤ a → a ≤ q → a.Coprime q → (q : ℝ) ≤ B ^ 2 →
      ∀ z : ℝ, |z| ≤ W q → F (center q a + z) ≤ G q z) :
    ∀ q a : ℕ, 0 < q → a ≤ q → a.Coprime q → (q : ℝ) ≤ B ^ 2 →
      ∀ z : ℝ, |z| ≤ W q → F (center q a + z) ≤ G q z := by
  intro q a hq ha hc hqB z hz
  by_cases ha0 : a = 0
  · subst a
    have hq1 : q = 1 := by simpa using hc
    subst q
    have hh := h 1 1 (by norm_num) le_rfl le_rfl (by decide) hqB z hz
    simpa [center, add_comm (1 : ℝ) z, hF z] using hh
  · exact h q a hq (Nat.pos_of_ne_zero ha0) ha hc hqB z hz

private lemma outerTerm_formula {B p q : ℝ} (hB : 2 ≤ B) (hp : 2 < p)
    (hq : 0 < q) (hqB : q ≤ B^2) :
    outerTerm B p q = (B ^ (2 - 2*p) - q ^ (1-p)) / ((1-p) * B^4) := by
  have hb : 0 < B := by linarith
  unfold outerTerm
  rw [original_outer_power_integral hB hp hq hqB, Real.div_rpow (by positivity) hq.le,
    ← Real.rpow_natCast B 2, ← Real.rpow_mul hb.le]
  norm_num
  rw [show (2 : ℝ) * (1-p) = 2-2*p by ring]
  have hpow : q^(1-p) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  field_simp

private lemma outerSum_bounds (p : ℝ) (hp : 2 < p) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ B : ℝ, 2 ≤ B →
      c / B^4 ≤ outerSum B p ∧ outerSum B p ≤ K / B^4 := by
  have hp1 : 0 < p-1 := by linarith
  have hc : (4 : ℝ) ^ (1-p) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) (by linarith : 1-p < 0)
  refine ⟨(1 - (4 : ℝ)^(1-p))/(p-1), (1 + 1/(p-2))/(p-1),
    div_pos (sub_pos.mpr hc) hp1, by positivity, ?_⟩
  intro B hB
  have hb : 0 < B := by linarith
  have hB2 : 4 ≤ B^2 := by nlinarith
  have hB4 : 0 < B^4 := by positivity
  have he : B ^ (2-2*p) = (B^2) ^ (1-p) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hb.le]
    congr 1
    push_cast
    ring
  have hterm (q : ℕ) (hq : q ∈ denominators B) :
      outerTerm B p (q : ℝ) = ((q : ℝ)^(1-p) - B^(2-2*p)) / ((p-1)*B^4) := by
    obtain ⟨hq0,hqB⟩ := denominator_mem.mp hq
    rw [outerTerm_formula hB hp (Nat.cast_pos.mpr hq0) hqB,
      show (1-p)*B^4 = -((p-1)*B^4) by ring, div_neg, ← neg_div, neg_sub]
  have hnon (q : ℕ) (hq : q ∈ denominators B) : 0 ≤ outerTerm B p (q : ℝ) := by
    obtain ⟨hq0,hqB⟩ := denominator_mem.mp hq
    rw [hterm q hq, he]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hq0)
      hqB (by linarith))) (by positivity)
  have hq1 : 1 ∈ denominators B := denominator_mem.mpr ⟨by decide, by
    simpa only [Nat.cast_one] using (le_trans (by norm_num : (1 : ℝ) ≤ 4) hB2)⟩
  constructor
  · calc
      _ ≤ outerTerm B p ((1 : ℕ) : ℝ) := by
        rw [hterm 1 hq1, Nat.cast_one, Real.one_rpow, he, div_div]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hB2 (by linarith)) 1)
          (by positivity)
      _ ≤ outerSum B p := Finset.single_le_sum (fun q hq => hnon q hq) hq1
  · calc
      _ ≤ ∑ q ∈ denominators B, (q : ℝ)^(1-p) / ((p-1)*B^4) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [hterm q hq]
        exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_div, div_div]
        exact div_le_div_of_nonneg_right (finite_rpow_total p hp _
          (fun _ hq => (denominator_mem.mp hq).1)) (by positivity)

private lemma outerSum_no_saving (p D : ℝ) (hp : 2 < p) (hD : 0 < D) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 2 ≤ B ∧ C * B ^ (-4 - D * (p - 2)) < outerSum B p := by
  obtain ⟨c, K, hc, _, hbounds⟩ := outerSum_bounds p hp
  let t := D*(p-2)
  have ht : 0 < t := mul_pos hD (sub_pos.mpr hp)
  let A := 2 + C/c
  have hA : 0 < A := by dsimp [A]; positivity
  let B := 2 + A^(1/t)
  have hB : 2 ≤ B := le_add_of_nonneg_right (Real.rpow_nonneg hA.le _)
  have hb : 0 < B := by linarith
  have hr : (A^(1/t))^t = A := by
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel ht.ne', Real.rpow_one]
  have hratio : C/c < B^t := by
    calc
      C/c < A := by dsimp [A]; linarith
      _ = (A^(1/t))^t := hr.symm
      _ ≤ B^t := Real.rpow_le_rpow (by positivity) (by dsimp [B]; linarith) ht.le
  have hC' : C < c * B^t := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp hratio
  have he : B ^ (-4 - D*(p-2)) = (B^4)⁻¹ / B^t := by
    rw [Real.rpow_sub hb, Real.rpow_neg hb.le]
    norm_num [t]
  refine ⟨B, hB, lt_of_lt_of_le ?_ (hbounds B hB).1⟩
  rw [he, show C * ((B^4)⁻¹ / B^t) = (C / B^t) / B^4 by ring]
  exact div_lt_div_of_pos_right ((div_lt_iff₀ (Real.rpow_pos_of_pos hb _)).mpr hC') (by positivity)

private lemma exampleInterval_subset {B D : ℝ} (hB : 8 ≤ B) (hD : 0 < D) (hD1 : D < 1) :
    exampleInterval B ⊆ minor B D := by
  have hb : 0 < B := by linarith
  have hB2 : 0 < B^2 := by positivity
  have hnear : 1 / (3 * B^2) < 1 / (2 * B) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ B - 8 by linarith) hb.le]
  have hhalf : 1 / (2 * B) < 1 := by
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hrad : radius B D < 1 / (4 * B^2) := by
    unfold radius
    calc
      _ ≤ B^(-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / B^3 := by rw [Real.rpow_neg hb.le]; norm_num [one_div]
      _ < _ := by
        apply one_div_lt_one_div_of_lt (by positivity)
        simpa [pow_succ, mul_comm] using
          mul_lt_mul_of_pos_right (show (4 : ℝ) < B by linarith) hB2
  have hcut : 1 / (4 * B^2) ≤ 1 / (3 * B^2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  intro x hx
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ 1/(4*B^2)).trans hx.1
  have hxhalf : x < 1/(2*B) := hx.2.trans_lt hnear
  refine ⟨⟨hx0, (hxhalf.trans hhalf).le⟩, ?_⟩
  rintro ⟨q,a,hq,ha,hc,hqD,hdist⟩
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases ha0 : a = 0
  · subst a
    have hd : |x - center q 0| = x := by simp [center, abs_of_nonneg hx0]
    exact (not_lt_of_ge (hd ▸ hdist)) (hrad.trans_le hx.1)
  · have hqB : (q : ℝ) ≤ B := hqD.trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B) hD1.le)
    have hcent : 1/B ≤ center q a := by
      unfold center
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero ha0
      exact (one_div_le_one_div_of_le hqr hqB).trans (div_le_div_of_nonneg_right ha1 hqr.le)
    have hrhalf : radius B D < 1/(2*B) := (hrad.trans_le hcut).trans hnear
    have hxle := (abs_le.mp hdist).1
    have hsplit : 1/(2*B) + 1/(2*B) = 1/B := by ring
    linarith

private lemma periodicExample_bound (B p : ℝ) (hB : 8 ≤ B) (hp : 2 < p) :
    PostedBound B p (periodicExample B) := by
  have hb : 0 < B := by linarith
  intro q a hq ha1 haq hc hqB z hz
  unfold periodicExample
  by_cases hx : Int.fract (center q a + z) ∈ exampleInterval B
  · rw [indicator_of_mem hx]
    by_cases hq1 : q = 1
    · subst q
      simp only [Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
      by_cases hz0 : z = 0
      · simp [posted, hz0]
      · rw [posted, if_neg hz0, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 < min 1 (|z| * B^4) := lt_min zero_lt_one (by positivity)
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos hpos (min_le_left _ _) (by linarith : -p ≤ 0)
    · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
      have hqr : (0 : ℝ) < q := by linarith
      have haq' : a < q := by
        apply lt_of_le_of_ne haq
        intro he
        subst a
        exact hq1 (by simpa using hc)
      have har : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a+1 ≤ q by omega)
      have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have htwo : 1 / (2 * (q : ℝ)) ≤ 1 / (q : ℝ) - 1 / (q : ℝ)^2 := by
        field_simp
        nlinarith
      have hlow : 1 / (2 * B^2) ≤ center q a + z := by
        have hcent : 1/(q : ℝ) ≤ center q a := div_le_div_of_nonneg_right ha1r hqr.le
        calc
          _ ≤ 1 / (2 * (q : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          _ ≤ 1 / (q : ℝ) - 1 / (q : ℝ)^2 := htwo
          _ ≤ center q a + z := by linarith [(abs_le.mp hz).1]
      have hhigh : center q a + z < 1 := by
        have hcent : center q a ≤ 1 - 1/(q : ℝ) := by
          unfold center
          rw [le_sub_iff_add_le, ← add_div]
          exact (div_le_one₀ hqr).mpr har
        have hpos : 0 < 1/(2*(q : ℝ)) := by positivity
        linarith [(abs_le.mp hz).2, htwo]
      rw [Int.fract_eq_self.mpr ⟨(by positivity : 0 ≤ 1/(2*B^2)).trans hlow, hhigh⟩] at hx
      have hsep : 1/(3*B^2) < 1/(2*B^2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith [sq_pos_of_pos hb])
      exact False.elim ((not_lt_of_ge (hlow.trans hx.2)) hsep)
  · rw [indicator_of_notMem hx]
    exact zero_le

private lemma periodicExample_properties (B D p : ℝ) (hB : 8 ≤ B) (hD : 0 < D)
    (hD1 : D < 1) (hp : 2 < p) :
    exampleInterval B ⊆ minor B D ∧ Function.Periodic (periodicExample B) 1 ∧
    Measurable (periodicExample B) ∧ PostedBound B p (periodicExample B) ∧
    (∫⁻ x in minor B D, periodicExample B x) = ENNReal.ofReal (1 / (12 * B^2)) := by
  have hb : 0 < B := by linarith
  have hsub := exampleInterval_subset hB hD hD1
  have hmeas : MeasurableSet (exampleInterval B) := measurableSet_Icc
  have hfun : Measurable (periodicExample B) :=
    (measurable_const.indicator hmeas).comp measurable_fract
  refine ⟨hsub, fun x => by simp [periodicExample, Int.fract_add_one],
    hfun, periodicExample_bound B p hB hp, ?_⟩
  let g : ℝ → ℝ≥0∞ := (exampleInterval B).indicator (fun _ => 1)
  have hpoint : ∀ x ∈ minor B D, periodicExample B x = g x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.1
    have hx1 : x < 1 := by
      apply lt_of_le_of_ne hx.1.2
      intro he
      subst x
      exact hx.2 ⟨1,1,by decide,le_rfl,by decide,
        by simpa using Real.one_le_rpow (by linarith : 1 ≤ B) hD.le,
        by simpa [center, radius] using (Real.rpow_nonneg hb.le (-4+D))⟩
    simp [periodicExample, g, Int.fract_eq_self.mpr ⟨hx0,hx1⟩]
  rw [setLIntegral_congr_fun (measurable_minor B D) hpoint]
  unfold g
  rw [setLIntegral_indicator hmeas, inter_eq_left.mpr hsub, setLIntegral_const, one_mul]
  change volume (Icc (1/(4*B^2)) (1/(3*B^2))) = _
  rw [Real.volume_Icc]
  congr 1
  field_simp; ring

private lemma postedBound_no_saving (p D : ℝ) (hp : 2 < p) (hD : 0 < D) (hD1 : D < 1)
    (C : ℝ) (hC : 0 < C) :
    ∃ (B : ℝ) (F : ℝ → ℝ≥0∞), 8 ≤ B ∧ Function.Periodic F 1 ∧
      Measurable F ∧ PostedBound B p F ∧
      ENNReal.ofReal (C * B ^ (-4 - D * (p - 2))) < ∫⁻ x in minor B D, F x := by
  let B := 8 + 12*C
  have hB : 8 ≤ B := by dsimp [B]; linarith
  have hb : 0 < B := by linarith
  obtain ⟨_, hperiod, hmeas, hpoint, hint⟩ := periodicExample_properties B D p hB hD hD1 hp
  refine ⟨B, periodicExample B, hB, hperiod, hmeas, hpoint, ?_⟩
  rw [hint]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 1/(12*B^2))).mpr
  have hr : B ^ (-4 - D*(p-2)) ≤ 1/B^4 := by
    calc
      _ ≤ B^(-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith [mul_pos hD (sub_pos.mpr hp)])
      _ = _ := by rw [Real.rpow_neg hb.le]; norm_num [one_div]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr hC.le)
  have hCB : 12*C < B := by dsimp [B]; linarith
  have hBB : B < B^2 := by nlinarith
  have hB2 : 0 < B^2 := by positivity
  have hs : C * (1/B^4) = (12*C / B^2) * (1/(12*B^2)) := by field_simp
  rw [hs]
  exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one hB2).mpr (hCB.trans hBB))

/-- The constant inner part of the decaying kernel retains only large denominators. -/
private lemma inner_decay_bound (B D p : ℝ) (hB : 2 ≤ B) (hD : 0 < D) (hp : 2 < p) :
    (∀ (q a : ℕ) (z : ℝ), 0 < q → a ≤ q → a.Coprime q →
      |z| ≤ 1 / B^4 → center q a + z ∈ minor B D →
      B^D < (q : ℝ) ∧ decay B p z = 1) ∧
    (∑ q ∈ (denominators B).filter (fun q : ℕ => B^D < (q : ℝ)),
      (q : ℝ)^(1-p)) / B^4 ≤
        ((1/2 : ℝ)^(2-p) / (p-2)) * B^(-4-D*(p-2)) := by
  have hb : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hB4 : 0 < B^4 := by positivity
  constructor
  · intro q a z hq ha hc hz hx
    have hrad : 1/B^4 ≤ radius B D := by
      have h := Real.rpow_le_rpow_of_exponent_le hb1 (show -4 ≤ -4+D by linarith)
      simpa [radius, Real.rpow_neg (y := 4) hb.le, one_div] using h
    refine ⟨lt_of_not_ge (fun h => hx.2 ⟨q,a,hq,ha,hc,h,by simpa using hz.trans hrad⟩), ?_⟩
    simp [decay, max_eq_left ((le_div_iff₀ hB4).mp hz)]
  · have hscale : (B^D)^(2-p) / B^4 = B^(-4-D*(p-2)) := by
      rw [← Real.rpow_mul hb.le, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hb.le,
        ← Real.rpow_add hb]
      congr 1
      push_cast
      ring
    calc
      _ ≤ (((1/2 : ℝ)^(2-p) / (p-2)) * (B^D)^(2-p)) / B^4 :=
        div_le_div_of_nonneg_right (finite_rpow_tail p hp (B^D) (Real.one_le_rpow hb1 hD.le) _
          (fun _ hq => (Finset.mem_filter.mp hq).2)) hB4.le
      _ = _ := by rw [mul_div_assoc, hscale]

end OMA.S_mo_398214

open OMA.S_mo_398214

theorem OMA.solution : type_of% @OMA.S_mo_398214.main := by
  refine ⟨?_, ?_, outerSum_bounds, ?_, periodicExample_properties, postedBound_no_saving,
    inner_decay_bound, ?_⟩
  · intro B D p F hB _ _ hp hF h
    exact ⟨weak_cover B D p F hB (extend_numerator_bound hF h), postedSum_eq_top hB hp⟩
  · intro B p q hB hp hq hqB
    exact ⟨original_kernel_not_integrable hB hp hq hqB,
      original_kernel_outer_integral hB hq hqB, outerTerm_formula hB hp hq hqB⟩
  · intro p D hp hD _ C hC
    exact outerSum_no_saving p D hp hD C hC
  · intro p hp
    obtain ⟨C, hC, hstrong⟩ := strong_cover p hp
    exact ⟨C, hC, fun B D F hB hD hD1 hF h =>
      hstrong B D F hB hD hD1 (extend_numerator_bound hF h)⟩
