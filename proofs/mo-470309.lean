import OMAStatements.S_mo_470309
import Mathlib

/-! Proof of mo-470309 (own work, lane D132). -/

namespace OMA.S_mo_470309.D132

open MeasureTheory

theorem hconj {p p' : ℝ} (hp : 1 < p) (h : 1 / p + 1 / p' = 1) : p.HolderConjugate p' :=
  Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using h⟩

theorem tsum_holder {q q' : ℝ} (hq : q.HolderConjugate q') (f g : ℤ → ENNReal) :
    ∑' j, f j * g j ≤ (∑' j, f j ^ q) ^ (1 / q) * (∑' j, g j ^ q') ^ (1 / q') := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le (fun t => ?_)
  calc ∑ j ∈ t, f j * g j
      ≤ (∑ j ∈ t, f j ^ q) ^ (1 / q) * (∑ j ∈ t, g j ^ q') ^ (1 / q') :=
        ENNReal.inner_le_Lp_mul_Lq t f g hq
    _ ≤ (∑' j, f j ^ q) ^ (1 / q) * (∑' j, g j ^ q') ^ (1 / q') :=
        mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum t) hq.one_div_nonneg)
          (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum t) hq.symm.one_div_nonneg)

theorem two_rpow_pos (y : ℝ) : 0 < (2 : ℝ) ^ y := Real.rpow_pos_of_pos two_pos y

theorem term_id {α : Type} (F G : ℤ → α → ℝ) (s : ℝ) (d j : ℤ) (x : α) :
    ENNReal.ofReal |F j x * G (j + d) x| =
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) *
          ENNReal.ofReal ((2 : ℝ) ^ (((j + d : ℤ) : ℝ) * -s) * |G (j + d) x|)) := by
  have h2 : (2 : ℝ) ^ ((d : ℝ) * s) * ((2 : ℝ) ^ ((j : ℝ) * s) *
      (2 : ℝ) ^ (((j + d : ℤ) : ℝ) * -s)) = 1 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    convert Real.rpow_zero (2 : ℝ) using 2
    push_cast
    ring
  have n1 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) * |F j x| :=
    mul_nonneg (two_rpow_pos _).le (abs_nonneg _)
  have n0 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) * s) := (two_rpow_pos _).le
  rw [← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul n0]
  congr 1
  rw [abs_mul]
  calc |F j x| * |G (j + d) x|
      = ((2 : ℝ) ^ ((d : ℝ) * s) * ((2 : ℝ) ^ ((j : ℝ) * s) *
          (2 : ℝ) ^ (((j + d : ℤ) : ℝ) * -s))) * (|F j x| * |G (j + d) x|) := by
        rw [h2, one_mul]
    _ = (2 : ℝ) ^ ((d : ℝ) * s) * ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x| *
          ((2 : ℝ) ^ (((j + d : ℤ) : ℝ) * -s) * |G (j + d) x|)) := by ring

theorem pw_shift {α : Type} {q q' : ℝ} (hq : q.HolderConjugate q') (F G : ℤ → α → ℝ)
    (s : ℝ) (d : ℤ) (x : α) :
    ∑' j, ENNReal.ofReal |F j x * G (j + d) x| ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
        (tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x) := by
  set B : ℤ → ENNReal := fun k => ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * -s) * |G k x|) with hB
  have hshift : ∑' j, B (j + d) ^ q' = ∑' k, B k ^ q' :=
    (Equiv.addRight d).tsum_eq (fun k => B k ^ q')
  calc ∑' j, ENNReal.ofReal |F j x * G (j + d) x|
      = ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) * B (j + d)) :=
        tsum_congr (fun j => term_id F G s d j x)
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
          ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) * B (j + d) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
          ((∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q) ^ (1 / q) *
            (∑' j, B (j + d) ^ q') ^ (1 / q')) :=
        mul_le_mul_right (tsum_holder hq _ _) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
        (tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x) := by
        rw [hshift]
        rfl

theorem meas_pw {α : Type} [MeasurableSpace α] (s q : ℝ) (F : ℤ → α → ℝ)
    (hF : ∀ j, Measurable (F j)) : Measurable (tlPointwiseNorm s q F) := by
  unfold tlPointwiseNorm
  refine Measurable.pow_const (Measurable.ennreal_tsum (fun j => ?_)) _
  exact ((measurable_const.mul (continuous_abs.measurable.comp (hF j))).ennreal_ofReal).pow_const _

theorem int_shift {α : Type} [MeasurableSpace α] (μ : Measure α) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (s : ℝ) (F G : ℤ → α → ℝ)
    (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) (d : ℤ) :
    ∫⁻ x, ∑' j, ENNReal.ofReal |F j x * G (j + d) x| ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) * (tlNorm μ s p q F * tlNorm μ (-s) p' q' G) := by
  have m1 := meas_pw s q F hF
  have m2 := meas_pw (-s) q' G hG
  calc ∫⁻ x, ∑' j, ENNReal.ofReal |F j x * G (j + d) x| ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
          (tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x) ∂μ :=
        lintegral_mono (fun x => pw_shift hq F G s d x)
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
          ∫⁻ x, tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x ∂μ :=
        lintegral_const_mul _ (m1.mul m2)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) * (tlNorm μ s p q F * tlNorm μ (-s) p' q' G) :=
        mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp m1.aemeasurable m2.aemeasurable) _

theorem part1a {α : Type} [MeasurableSpace α] (μ : Measure α) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (s : ℝ) (F G : ℤ → α → ℝ)
    (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) :
    lpDiagPairing μ F G ≤ tlNorm μ s p q F * tlNorm μ (-s) p' q' G := by
  have h := int_shift μ hp hq s F G hF hG 0
  simp only [add_zero, Int.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
  exact h

theorem part3 {α : Type} [MeasurableSpace α] (μ : Measure α) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (s : ℝ) (F G : ℤ → α → ℝ)
    (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) :
    lpOverlapPairing μ F G ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
        tlNorm μ s p q F * tlNorm μ (-s) p' q' G := by
  have m1 := meas_pw s q F hF
  have m2 := meas_pw (-s) q' G hG
  have e1 : ∀ j : ℤ, j - 1 = j + (-1 : ℤ) := fun j => sub_eq_add_neg j 1
  have c1 : ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s)) = ENNReal.ofReal ((2 : ℝ) ^ (-s)) := by
    congr 2
    push_cast
    ring
  have c0 : ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℤ) : ℝ) * s)) = 1 := by
    simp
  have c2 : ENNReal.ofReal ((2 : ℝ) ^ (((1 : ℤ) : ℝ) * s)) = ENNReal.ofReal ((2 : ℝ) ^ s) := by
    congr 2
    push_cast
    ring
  have hpt : ∀ x, ∑' j, (ENNReal.ofReal |F j x * G (j - 1) x| + ENNReal.ofReal |F j x * G j x| +
      ENNReal.ofReal |F j x * G (j + 1) x|) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
        (tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x) := by
    intro x
    have a1 := pw_shift hq F G s (-1) x
    have a0 := pw_shift hq F G s 0 x
    have a2 := pw_shift hq F G s 1 x
    rw [c1] at a1
    rw [c0, one_mul] at a0
    rw [c2] at a2
    simp only [add_zero] at a0
    simp only [e1]
    rw [ENNReal.tsum_add, ENNReal.tsum_add,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one, add_mul, add_mul,
      one_mul]
    exact add_le_add (add_le_add a1 a0) a2
  calc lpOverlapPairing μ F G
      ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
          (tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
          ∫⁻ x, tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x ∂μ :=
        lintegral_const_mul _ (m1.mul m2)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
          (tlNorm μ s p q F * tlNorm μ (-s) p' q' G) :=
        mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp m1.aemeasurable m2.aemeasurable) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
          tlNorm μ s p q F * tlNorm μ (-s) p' q' G := (mul_assoc _ _ _).symm

theorem part4 (ψ : ℤ → ℝ) (h0 : ∀ j, 0 ≤ ψ j)
    (hfar : ∀ j k : ℤ, 1 < |j - k| → ψ j * ψ k = 0) (hs : HasSum ψ 1) :
    HasSum (fun j => ψ j ^ 2) (∑' j : ℤ, ψ j ^ 2) ∧
      (1 : ℝ) / 2 ≤ (∑' j : ℤ, ψ j ^ 2) ∧ (∑' j : ℤ, ψ j ^ 2) ≤ 1 := by
  have hle : ∀ j, ψ j ≤ 1 := fun j => le_hasSum hs j (fun k _ => h0 k)
  have hsq : ∀ j, ψ j ^ 2 ≤ ψ j := fun j => pow_le_of_le_one (h0 j) (hle j) two_ne_zero
  have hsum : Summable (fun j => ψ j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hsq hs.summable
  refine ⟨hsum.hasSum, ?_, ?_⟩
  · -- find a positive entry
    have hex : ∃ j0, 0 < ψ j0 := by
      by_contra hne
      push_neg at hne
      have hz : ψ = fun _ => 0 := funext (fun j => le_antisymm (hne j) (h0 j))
      rw [hz] at hs
      exact one_ne_zero (hs.unique hasSum_zero)
    obtain ⟨j0, hj0⟩ := hex
    -- the support lies in two consecutive integers
    obtain ⟨a, ha⟩ : ∃ a : ℤ, ∀ k, k ≠ a → k ≠ a + 1 → ψ k = 0 := by
      by_cases hm : ψ (j0 - 1) = 0
      · refine ⟨j0, fun k hk1 hk2 => ?_⟩
        by_contra hk
        have hkpos : 0 < ψ k := lt_of_le_of_ne (h0 k) (Ne.symm hk)
        by_cases hfk : 1 < |k - j0|
        · have := hfar k j0 hfk
          have : 0 < ψ k * ψ j0 := mul_pos hkpos hj0
          linarith
        · have hk3 : k = j0 - 1 := by
            have := abs_le.mp (not_lt.mp hfk)
            omega
          rw [hk3] at hk
          exact hk hm
      · refine ⟨j0 - 1, fun k hk1 hk2 => ?_⟩
        by_contra hk
        have hkpos : 0 < ψ k := lt_of_le_of_ne (h0 k) (Ne.symm hk)
        by_cases hfk : 1 < |k - j0|
        · have := hfar k j0 hfk
          have : 0 < ψ k * ψ j0 := mul_pos hkpos hj0
          linarith
        · have hk3 : k = j0 + 1 := by
            have := abs_le.mp (not_lt.mp hfk)
            omega
          have hmpos : 0 < ψ (j0 - 1) := lt_of_le_of_ne (h0 _) (Ne.symm hm)
          have h2 : 1 < |k - (j0 - 1)| := by
            rw [hk3, show j0 + 1 - (j0 - 1) = (2 : ℤ) by ring]
            norm_num
          have := hfar k (j0 - 1) h2
          have : 0 < ψ k * ψ (j0 - 1) := mul_pos hkpos hmpos
          linarith
    have hne : a ≠ a + 1 := by omega
    have hsupp : ∀ k ∉ ({a, a + 1} : Finset ℤ), ψ k = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ha k hk.1 hk.2
    have hsupp2 : ∀ k ∉ ({a, a + 1} : Finset ℤ), ψ k ^ 2 = 0 := by
      intro k hk
      rw [hsupp k hk]
      ring
    have h1 : ψ a + ψ (a + 1) = 1 := by
      have := hs.tsum_eq
      rw [tsum_eq_sum hsupp, Finset.sum_pair hne] at this
      exact this
    rw [tsum_eq_sum hsupp2, Finset.sum_pair hne]
    nlinarith [sq_nonneg (ψ a - ψ (a + 1))]
  · calc (∑' j : ℤ, ψ j ^ 2) ≤ ∑' j : ℤ, ψ j := hsum.tsum_le_tsum hsq hs.summable
      _ = 1 := hs.tsum_eq

end OMA.S_mo_470309.D132
namespace OMA.S_mo_470309.D132

open MeasureTheory

/-! ### Part 2: single-band indicator test functions -/

noncomputable def band {α : Type} (E : Set α) (k j : ℤ) (x : α) : ℝ :=
  if j = k then E.indicator (fun _ => (1 : ℝ)) x else 0

theorem band_meas {α : Type} [MeasurableSpace α] {E : Set α} (hE : MeasurableSet E) (k j : ℤ) :
    Measurable (band E k j) := by
  unfold band
  by_cases h : j = k
  · simp only [h, eq_self_iff_true, if_true]
    exact measurable_const.indicator hE
  · simp only [h, if_false]
    exact measurable_const

theorem pw_band {α : Type} (E : Set α) (t r : ℝ) (hr : 0 < r) (k : ℤ) (x : α) :
    tlPointwiseNorm t r (band E k) x =
      E.indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t))) x := by
  unfold tlPointwiseNorm
  rw [tsum_eq_single k (fun j hj => by
    simp [band, hj, ENNReal.zero_rpow_of_pos hr])]
  by_cases hx : x ∈ E
  · simp only [band, eq_self_iff_true, if_true, Set.indicator_of_mem hx, abs_one, mul_one]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  · simp only [band, eq_self_iff_true, if_true, Set.indicator_of_notMem hx, abs_zero, mul_zero,
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]

theorem norm_band {α : Type} [MeasurableSpace α] (μ : Measure α) {E : Set α}
    (hE : MeasurableSet E) (t r r' : ℝ) (hr : 0 < r) (hr' : 0 < r') (k : ℤ) :
    tlNorm μ t r' r (band E k) =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t)) * μ E ^ (1 / r') := by
  unfold tlNorm
  simp only [pw_band E t r hr k]
  have hind : ∀ x, (E.indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t))) x) ^ r' =
      E.indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t)) ^ r') x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr']
  simp only [hind]
  rw [lintegral_indicator_const hE, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr').le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hr'.ne', ENNReal.rpow_one]

theorem pair_band {α : Type} [MeasurableSpace α] (μ : Measure α) {E : Set α}
    (hE : MeasurableSet E) (k : ℤ) :
    lpDiagPairing μ (band E k) (band E k) = μ E := by
  unfold lpDiagPairing
  have hpt : ∀ x, ∑' j, ENNReal.ofReal |band E k j x * band E k j x| =
      E.indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    rw [tsum_eq_single k (fun j hj => by simp [band, hj])]
    by_cases hx : x ∈ E
    · simp [band, Set.indicator_of_mem hx]
    · simp [band, Set.indicator_of_notMem hx]
  simp only [hpt]
  rw [lintegral_indicator_const hE, one_mul]

theorem part2 {α : Type} [MeasurableSpace α] (μ : Measure α) (E : Set α) (hE : MeasurableSet E)
    (hpos : 0 < μ E) (hfin : μ E ≠ ⊤) (s σ p p' q q' : ℝ) (hp : 1 < p) (hp' : 1 < p')
    (hpp : 1 / p + 1 / p' = 1) (hq : 1 < q) (hq' : 1 < q') (_hqq : 1 / q + 1 / q' = 1)
    (hC : ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ (F G : ℤ → α → ℝ), (∀ j, Measurable (F j)) → (∀ j, Measurable (G j)) →
        lpDiagPairing μ F G ≤ C * tlNorm μ s p q F * tlNorm μ σ p' q' G) :
    σ = -s := by
  obtain ⟨C, hCt, hC⟩ := hC
  have key : ∀ k : ℤ, 1 ≤ C * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (s + σ))) := by
    intro k
    have h := hC (band E k) (band E k) (band_meas hE k) (band_meas hE k)
    rw [pair_band μ hE k, norm_band μ hE s q p (by linarith) (by linarith) k,
      norm_band μ hE σ q' p' (by linarith) (by linarith) k] at h
    have h1 : μ E ^ (1 / p) * μ E ^ (1 / p') = μ E := by
      rw [← ENNReal.rpow_add _ _ (ne_of_gt hpos) hfin, hpp, ENNReal.rpow_one]
    have h2 : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * σ)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (s + σ))) := by
      rw [← ENNReal.ofReal_mul (two_rpow_pos _).le, ← Real.rpow_add two_pos, mul_add]
    have e : C * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * μ E ^ (1 / p)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * σ)) * μ E ^ (1 / p')) =
        (C * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (s + σ)))) * μ E := by
      calc C * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * μ E ^ (1 / p)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * σ)) * μ E ^ (1 / p'))
          = C * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * σ))) * (μ E ^ (1 / p) * μ E ^ (1 / p')) := by
            ring
        _ = (C * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (s + σ)))) * μ E := by rw [h1, h2]
    rw [e] at h
    have h' : 1 * μ E ≤ (C * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (s + σ)))) * μ E := by
      rw [one_mul]
      exact h
    exact (ENNReal.mul_le_mul_iff_left (ne_of_gt hpos) hfin).mp h'
  by_contra hne
  have ht : s + σ ≠ 0 := fun h => hne (by linarith)
  have hCc : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCt).symm
  have hc0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hy : (2 : ℝ) ^ (-|s + σ|) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by have := abs_pos.mpr ht; linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C.toReal + 1) by positivity) hy
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) * (s + σ) = -|s + σ| * n := by
    by_cases h0 : 0 < s + σ
    · refine ⟨-(n : ℤ), ?_⟩
      rw [abs_of_pos h0]
      push_cast
      ring
    · refine ⟨(n : ℤ), ?_⟩
      rw [abs_of_nonpos (not_lt.mp h0)]
      push_cast
      ring
  have hpow : (2 : ℝ) ^ ((k : ℝ) * (s + σ)) = ((2 : ℝ) ^ (-|s + σ|)) ^ n := by
    rw [hk, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h1 := key k
  rw [hCc, ← ENNReal.ofReal_mul hc0, ENNReal.one_le_ofReal, hpow] at h1
  have hyn : 0 ≤ ((2 : ℝ) ^ (-|s + σ|)) ^ n := by positivity
  have h2 : ((2 : ℝ) ^ (-|s + σ|)) ^ n * (C.toReal + 1) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hn
  nlinarith

end OMA.S_mo_470309.D132
namespace OMA.S_mo_470309.D132

open MeasureTheory

/-! ### Part 1(b): the extremal dual family -/

section Witness

open Classical

variable {α : Type} [MeasurableSpace α] (μ : Measure α) (s p p' q q' : ℝ) (F : ℤ → α → ℝ)

/-- Weighted band magnitudes `A_j(x) = 2^{js} |F_j(x)|`. -/
noncomputable def wA (j : ℤ) (x : α) : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|)

open Classical in
/-- The extremal `ℓ^{q'}` profile. -/
noncomputable def wB (K : ENNReal) (j : ℤ) (x : α) : ENNReal :=
  if tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤ then
    wA s F j x ^ (q - 1) * tlPointwiseNorm s q F x ^ (p - q) * K ^ (1 - p)
  else 0

/-- The extremal dual family. -/
noncomputable def wG (K : ENNReal) (j : ℤ) (x : α) : ℝ :=
  (if 0 ≤ F j x then 1 else -1) * ((2 : ℝ) ^ ((j : ℝ) * s) * (wB s p q F K j x).toReal)

theorem pw_pow (hq : 0 < q) (x : α) :
    tlPointwiseNorm s q F x ^ q = ∑' j, wA s F j x ^ q := by
  unfold tlPointwiseNorm
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  rfl

theorem norm_pow (hp : 0 < p) :
    tlNorm μ s p q F ^ p = ∫⁻ x, tlPointwiseNorm s q F x ^ p ∂μ := by
  unfold tlNorm
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem wB_ne_top (hq : 1 < q) (K : ENNReal) (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (j : ℤ) (x : α) :
    wB s p q F K j x ≠ ⊤ := by
  unfold wB
  split_ifs with h
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr h.1) h.2
    · exact ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hK0) hKt
  · exact ENNReal.zero_ne_top

theorem wG_abs (K : ENNReal) (j : ℤ) (x : α) :
    |wG s p q F K j x| = (2 : ℝ) ^ ((j : ℝ) * s) * (wB s p q F K j x).toReal := by
  unfold wG
  have h0 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) * (wB s p q F K j x).toReal :=
    mul_nonneg (two_rpow_pos _).le ENNReal.toReal_nonneg
  split_ifs
  · rw [one_mul, abs_of_nonneg h0]
  · rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg h0]

theorem wG_sign (K : ENNReal) (j : ℤ) (x : α) : 0 ≤ F j x * wG s p q F K j x := by
  unfold wG
  have h0 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) * (wB s p q F K j x).toReal :=
    mul_nonneg (two_rpow_pos _).le ENNReal.toReal_nonneg
  split_ifs with h
  · rw [one_mul]
    exact mul_nonneg h h0
  · have : F j x < 0 := lt_of_not_ge h
    nlinarith

theorem wG_band (hq : 1 < q) (K : ENNReal) (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (j : ℤ) (x : α) :
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * -s) * |wG s p q F K j x|) = wB s p q F K j x := by
  rw [wG_abs, ← mul_assoc, ← Real.rpow_add two_pos]
  have : (j : ℝ) * -s + (j : ℝ) * s = 0 := by ring
  rw [this, Real.rpow_zero, one_mul, ENNReal.ofReal_toReal (wB_ne_top s p q F hq K hK0 hKt j x)]

theorem wG_pair (hq : 1 < q) (K : ENNReal) (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (j : ℤ) (x : α) :
    ENNReal.ofReal |F j x * wG s p q F K j x| = wA s F j x * wB s p q F K j x := by
  rw [abs_mul, wG_abs]
  have e : |F j x| * ((2 : ℝ) ^ ((j : ℝ) * s) * (wB s p q F K j x).toReal) =
      ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) * (wB s p q F K j x).toReal := by ring
  rw [e, ENNReal.ofReal_mul (mul_nonneg (two_rpow_pos _).le (abs_nonneg _)),
    ENNReal.ofReal_toReal (wB_ne_top s p q F hq K hK0 hKt j x)]
  rfl

theorem wB_meas (hF : ∀ j, Measurable (F j)) (K : ENNReal) (j : ℤ) :
    Measurable (wB s p q F K j) := by
  have hN := meas_pw s q F hF
  have hA : Measurable (wA s F j) :=
    (measurable_const.mul (continuous_abs.measurable.comp (hF j))).ennreal_ofReal
  have hS : MeasurableSet {x | tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤} :=
    (hN (measurableSet_singleton 0).compl).inter (hN (measurableSet_singleton ⊤).compl)
  unfold wB
  exact Measurable.ite hS (((hA.pow_const _).mul (hN.pow_const _)).mul_const _) measurable_const

theorem wG_meas (hF : ∀ j, Measurable (F j)) (K : ENNReal) (j : ℤ) :
    Measurable (wG s p q F K j) := by
  unfold wG
  refine Measurable.mul ?_ (measurable_const.mul (wB_meas s p q F hF K j).ennreal_toReal)
  exact Measurable.ite (measurableSet_le measurable_const (hF j)) measurable_const measurable_const

/-- Pointwise `ℓ^{q'}` norm of the dual family on the good set. -/
theorem pw_wG (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (K : ENNReal)
    (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (x : α) :
    tlPointwiseNorm (-s) q' (wG s p q F K) x =
      if tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤ then
        tlPointwiseNorm s q F x ^ (p - 1) * K ^ (1 - p)
      else 0 := by
  have hq1 : 1 < q := hq.lt
  have hq'0 : 0 < q' := hq.symm.pos
  unfold tlPointwiseNorm
  simp only [wG_band s p q F hq1 K hK0 hKt]
  split_ifs with h
  · obtain ⟨hn0, hnt⟩ := h
    set n := (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q) ^ (1 / q) with hn
    have hn' : tlPointwiseNorm s q F x = n := rfl
    have hnq : n ^ q = ∑' j, wA s F j x ^ q := by rw [← hn', pw_pow s q F hq.pos x]
    have step1 : ∀ j, wB s p q F K j x ^ q' = wA s F j x ^ q * (n ^ (p - q) * K ^ (1 - p)) ^ q' := by
      intro j
      have hgood : tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤ := ⟨hn0, hnt⟩
      unfold wB
      rw [if_pos hgood, hn', mul_assoc,
        ENNReal.mul_rpow_of_nonneg (wA s F j x ^ (q - 1)) _ hq'0.le,
        ← ENNReal.rpow_mul (wA s F j x), hq.sub_one_mul_conj]
    simp only [step1]
    rw [ENNReal.tsum_mul_right, ← hnq, ENNReal.mul_rpow_of_nonneg _ _ hq.symm.one_div_nonneg,
      ← ENNReal.rpow_mul n q (1 / q'),
      ← ENNReal.rpow_mul (n ^ (p - q) * K ^ (1 - p)) q' (1 / q'),
      mul_one_div_cancel hq'0.ne', ENNReal.rpow_one,
      mul_one_div, hq.div_conj_eq_sub_one, ← mul_assoc]
    rw [← ENNReal.rpow_add _ _ hn0 hnt]
    congr 2
    ring
  · have h' : ¬ (tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤) := h
    have hz : ∀ j, wB s p q F K j x = 0 := by
      intro j
      unfold wB
      rw [if_neg h']
    simp only [hz]
    rw [ENNReal.zero_rpow_of_pos hq'0, tsum_zero, ENNReal.zero_rpow_of_pos hq.symm.one_div_pos]

/-- Pointwise pairing of `F` with the dual family. -/
theorem pair_wG (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (K : ENNReal)
    (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (x : α) :
    ∑' j, ENNReal.ofReal |F j x * wG s p q F K j x| =
      if tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤ then
        tlPointwiseNorm s q F x ^ p * K ^ (1 - p)
      else 0 := by
  have hq1 : 1 < q := hq.lt
  simp only [wG_pair s p q F hq1 K hK0 hKt]
  split_ifs with h
  · obtain ⟨hn0, hnt⟩ := h
    have step : ∀ j, wA s F j x * wB s p q F K j x =
        wA s F j x ^ q * (tlPointwiseNorm s q F x ^ (p - q) * K ^ (1 - p)) := by
      intro j
      have hgood : tlPointwiseNorm s q F x ≠ 0 ∧ tlPointwiseNorm s q F x ≠ ⊤ := ⟨hn0, hnt⟩
      unfold wB
      rw [if_pos hgood]
      have hA : wA s F j x * wA s F j x ^ (q - 1) = wA s F j x ^ q := by
        have h3 := ENNReal.rpow_add_of_nonneg (x := wA s F j x) 1 (q - 1) zero_le_one
          (by linarith)
        rw [ENNReal.rpow_one, show (1 : ℝ) + (q - 1) = q by ring] at h3
        exact h3.symm
      calc wA s F j x * (wA s F j x ^ (q - 1) * tlPointwiseNorm s q F x ^ (p - q) * K ^ (1 - p))
          = (wA s F j x * wA s F j x ^ (q - 1)) *
              (tlPointwiseNorm s q F x ^ (p - q) * K ^ (1 - p)) := by ring
        _ = _ := by rw [hA]
    simp only [step]
    rw [ENNReal.tsum_mul_right, ← pw_pow s q F hq.pos x, ← mul_assoc,
      ← ENNReal.rpow_add _ _ hn0 hnt]
    congr 2
    ring
  · have hz : ∀ j, wA s F j x * wB s p q F K j x = 0 := by
      intro j
      unfold wB
      rw [if_neg h, mul_zero]
    simp only [hz, tsum_zero]

/-- Almost everywhere, the pointwise norm of `F` is finite. -/
theorem ae_fin (hp : 0 < p) (hF : ∀ j, Measurable (F j)) (hKt : tlNorm μ s p q F ≠ ⊤) :
    ∀ᵐ x ∂μ, tlPointwiseNorm s q F x ≠ ⊤ := by
  have hI : ∫⁻ x, tlPointwiseNorm s q F x ^ p ∂μ ≠ ⊤ := by
    rw [← norm_pow μ s p q F hp]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le hKt
  filter_upwards [ae_lt_top ((meas_pw s q F hF).pow_const p) hI] with x hx hxt
  rw [hxt, ENNReal.top_rpow_of_pos hp] at hx
  exact lt_irrefl _ hx

theorem good_ae (hp : 0 < p) (hF : ∀ j, Measurable (F j)) (hKt : tlNorm μ s p q F ≠ ⊤)
    (c : ENNReal) (r : ℝ) (hr : 0 < r) (f : ENNReal → ENNReal) (hf0 : f 0 = 0)
    (hfr : ∀ n, n ≠ 0 → n ≠ ⊤ → f n = n ^ r * c) :
    ∫⁻ x, f (tlPointwiseNorm s q F x) ∂μ = (∫⁻ x, tlPointwiseNorm s q F x ^ r ∂μ) * c := by
  rw [← lintegral_mul_const _ ((meas_pw s q F hF).pow_const r)]
  apply lintegral_congr_ae
  filter_upwards [ae_fin μ s p q F hp hF hKt] with x hx
  by_cases h0 : tlPointwiseNorm s q F x = 0
  · rw [h0, hf0, ENNReal.zero_rpow_of_pos hr, zero_mul]
  · exact hfr _ h0 hx

theorem part1b (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hF : ∀ j, Measurable (F j)) (hK0 : 0 < tlNorm μ s p q F) (hKt : tlNorm μ s p q F ≠ ⊤) :
    ∃ G : ℤ → α → ℝ,
      (∀ j, Measurable (G j)) ∧
      (∀ j x, 0 ≤ F j x * G j x) ∧
      tlNorm μ (-s) p' q' G = 1 ∧
      lpDiagPairing μ F G = tlNorm μ s p q F := by
  set K := tlNorm μ s p q F with hKdef
  have hK0' : K ≠ 0 := ne_of_gt hK0
  have hp0 : 0 < p := hp.pos
  have hp'0 : 0 < p' := hp.symm.pos
  have hKp : K ^ p = ∫⁻ x, tlPointwiseNorm s q F x ^ p ∂μ := norm_pow μ s p q F hp0
  refine ⟨wG s p q F K, wG_meas s p q F hF K, wG_sign s p q F K, ?_, ?_⟩
  · -- the dual norm is one
    unfold tlNorm
    simp only [pw_wG s p p' q q' F hp hq K hK0' hKt]
    have h1 := good_ae μ s p q F hp0 hF hKt ((K ^ (1 - p)) ^ p') p hp0
      (fun n => (if n ≠ 0 ∧ n ≠ ⊤ then n ^ (p - 1) * K ^ (1 - p) else 0) ^ p')
      (by simp [ENNReal.zero_rpow_of_pos hp'0])
      (fun n hn0 hnt => by
        simp only [hn0, hnt, ne_eq, not_false_eq_true, and_self, if_true]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul n, hp.sub_one_mul_conj])
    rw [h1, ← hKp, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hK0' hKt]
    have : p + (1 - p) * p' = 0 := by
      have := hp.sub_one_mul_conj
      linarith
    rw [this, ENNReal.rpow_zero, ENNReal.one_rpow]
  · -- the pairing equals the norm
    unfold lpDiagPairing
    simp only [pair_wG s p p' q q' F hp hq K hK0' hKt]
    have h1 := good_ae μ s p q F hp0 hF hKt (K ^ (1 - p)) p hp0
      (fun n => if n ≠ 0 ∧ n ≠ ⊤ then n ^ p * K ^ (1 - p) else 0)
      (by simp)
      (fun n hn0 hnt => by simp only [hn0, hnt, ne_eq, not_false_eq_true, and_self, if_true])
    rw [h1, ← hKp, ← ENNReal.rpow_add _ _ hK0' hKt]
    have : p + (1 - p) = 1 := by ring
    rw [this, ENNReal.rpow_one]

end Witness

end OMA.S_mo_470309.D132
namespace OMA.S_mo_470309.D132

open MeasureTheory

theorem part1c {α : Type} [MeasurableSpace α] (μ : Measure α) (s p p' q q' : ℝ)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (F : ℤ → α → ℝ)
    (hF : ∀ j, Measurable (F j)) (hKt : tlNorm μ s p q F ≠ ⊤) :
    tlNorm μ s p q F =
      ⨆ (G : ℤ → α → ℝ) (_ : (∀ j, Measurable (G j)) ∧ tlNorm μ (-s) p' q' G ≤ 1),
        lpDiagPairing μ F G := by
  apply le_antisymm
  · by_cases h0 : tlNorm μ s p q F = 0
    · rw [h0]
      exact zero_le
    · obtain ⟨G, hGm, _, hGn, hGp⟩ :=
        part1b μ s p p' q q' F hp hq hF (pos_iff_ne_zero.mpr h0) hKt
      exact le_iSup₂_of_le G ⟨hGm, le_of_eq hGn⟩ (le_of_eq hGp.symm)
  · refine iSup₂_le (fun G hG => ?_)
    calc lpDiagPairing μ F G ≤ tlNorm μ s p q F * tlNorm μ (-s) p' q' G :=
          part1a μ hp hq s F G hF hG.1
      _ ≤ tlNorm μ s p q F * 1 := mul_le_mul_right hG.2 _
      _ = tlNorm μ s p q F := mul_one _

theorem main_proof : type_of% @OMA.S_mo_470309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ μ s p p' q q' hp hp' hpp hq hq' hqq
    have hP := hconj hp hpp
    have hQ := hconj hq hqq
    exact ⟨fun F G hF hG => part1a μ hP hQ s F G hF hG,
      fun F hF h0 ht => part1b μ s p p' q q' F hP hQ hF h0 ht,
      fun F hF ht => part1c μ s p p' q q' hP hQ F hF ht⟩
  · intro α _ μ E hE hpos hfin s σ p p' q q' hp hp' hpp hq hq' hqq hC
    exact part2 μ E hE hpos hfin s σ p p' q q' hp hp' hpp hq hq' hqq hC
  · intro α _ μ s p p' q q' hp hp' hpp hq hq' hqq F G hF hG
    exact part3 μ (hconj hp hpp) (hconj hq hqq) s F G hF hG
  · intro ψ h0 hfar hs
    exact part4 ψ h0 hfar hs

end OMA.S_mo_470309.D132

theorem OMA.solution : type_of% @OMA.S_mo_470309.main := OMA.S_mo_470309.D132.main_proof
