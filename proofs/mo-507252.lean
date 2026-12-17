import OMAStatements.S_mo_507252
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities

-- Problem: Correlation in convex corners (MathOverflow 507252, Rimsky Korsakov)
-- Upstream: statements/mo-507252.lean (declaration OMA.S_mo_507252.main, @OriRune)
-- Credit: @bdolan02 (Antigravity / Gemini)
-- Proof outline:
--   1. Replace K by its compact closure C = closure K using theta * closure K ⊆ K
--      for every theta in (0, 1), preserving full volume and all coordinate-section volumes.
--   2. Prove multiplicative Brunn-Minkowski in R^n via n-dimensional Prekopa-Leindler
--      (proved by induction on n from 1D Brunn-Minkowski and the layer-cake formula).
--   3. Decompose C into slices C(t, s) and normalize gt(t, s) = vol(C(t, s)) / vol(C(0, 0)).
--      Downward closure and Brunn-Minkowski give the level-set sandwich
--        (1/2) * a(y) * b(y) <= vol_2 {gt > y} <= a(y) * b(y)
--      for all y in (0, 1), where a, b are antitone and a(y)/(-log y), b(y)/(-log y)
--      are monotone on (0, 1).
--   4. Three applications of Chebyshev's integral inequality on (0, 1) with weights
--      1 and (-log y) give (∫ a)(∫ b) <= ∫ a*b <= 2 (∫ a)(∫ b), hence 1/2 <= r <= 2.

namespace OMA.P_mo_507252

open OMA.S_mo_507252 MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

/-! ### Part 1: Helper for AntitoneOn measurability, 1D Brunn-Minkowski, Prekopa-Leindler -/

private lemma aestronglyMeasurable_of_antitoneOn_Ioo {f : ℝ → ℝ} {M : ℝ}
    (hf_nn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f y)
    (hf_le : ∀ y ∈ Ioo (0 : ℝ) 1, f y ≤ M)
    (hf_anti : AntitoneOn f (Ioo 0 1)) :
    AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let g : ℝ → ℝ := fun y => if y ≤ 0 then max M 0 else if y < 1 then f y else 0
  have hg_anti : Antitone g := by
    intro x y hxy
    simp only [g]
    by_cases hx0 : x ≤ 0
    · rw [if_pos hx0]
      by_cases hy0 : y ≤ 0
      · rw [if_pos hy0]
      · rw [if_neg hy0]
        by_cases hy1 : y < 1
        · rw [if_pos hy1]
          exact (hf_le y ⟨lt_of_not_ge hy0, hy1⟩).trans (le_max_left _ _)
        · rw [if_neg hy1]; exact le_max_right _ _
    · rw [if_neg hx0]
      have hy0 : ¬y ≤ 0 := fun h => hx0 (hxy.trans h)
      rw [if_neg hy0]
      by_cases hx1 : x < 1
      · rw [if_pos hx1]
        by_cases hy1 : y < 1
        · rw [if_pos hy1]
          exact hf_anti ⟨lt_of_not_ge hx0, hx1⟩ ⟨lt_of_not_ge hy0, hy1⟩ hxy
        · rw [if_neg hy1]; exact hf_nn x ⟨lt_of_not_ge hx0, hx1⟩
      · rw [if_neg hx1]
        have hy1 : ¬y < 1 := fun h => hx1 (lt_of_le_of_lt hxy h)
        rw [if_neg hy1]
  have heq : EqOn g f (Ioo 0 1) := by
    intro y hy
    simp only [g, if_neg (not_le.mpr hy.1), if_pos hy.2]
  exact hg_anti.measurable.aestronglyMeasurable.congr
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy => heq hy))

private lemma volume_image_add_right (U : Set ℝ) (c : ℝ) :
    volume ((fun x => x + c) '' U) = volume U := by
  have h : (fun x => x + c) '' U = (fun x => x + (-c)) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro hx; exact ⟨x + (-c), hx, by ring⟩
  rw [h, measure_preimage_add_right]

private lemma volume_image_add_left (c : ℝ) (V : Set ℝ) :
    volume ((fun y => c + y) '' V) = volume V := by
  have h : (fun y => c + y) '' V = (fun y => (-c) + y) ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using hv
    · intro hx; exact ⟨(-c) + x, hx, by ring⟩
  rw [h, measure_preimage_add]

private lemma brunn_minkowski_1d {U V W : Set ℝ}
    (hV_meas : MeasurableSet V)
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty)
    (hU_bdd : Bornology.IsBounded U) (hV_bdd : Bornology.IsBounded V)
    (hsub : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ W) :
    volume U + volume V ≤ volume W := by
  have hU_bddAbove : BddAbove U := hU_bdd.bddAbove
  have hV_bddBelow : BddBelow V := hV_bdd.bddBelow
  have hU_fin : volume U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  have hV_fin : volume V ≠ ⊤ := hV_bdd.measure_lt_top.ne
  by_cases hW_top : volume W = ⊤
  · rw [hW_top]; exact le_top
  rw [← ENNReal.ofReal_toReal hU_fin, ← ENNReal.ofReal_toReal hV_fin,
    ← ENNReal.ofReal_toReal hW_top, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u₀, hu₀, hlu⟩ := exists_lt_of_lt_csSup hU_ne (by linarith : sSup U - ε / 2 < sSup U)
  obtain ⟨v₀, hv₀, hrv⟩ := exists_lt_of_csInf_lt hV_ne (by linarith : sInf V < sInf V + ε / 2)
  set U' := (fun u => u + v₀) '' U
  set V' := (fun v => u₀ + v) '' V
  have hV'_meas : MeasurableSet V' := by
    have h : V' = (fun x => (-u₀) + x) ⁻¹' V := by
      ext x; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hx; exact ⟨(-u₀) + x, hx, by ring⟩
    rw [h]
    exact hV_meas.preimage (measurable_const_add (-u₀))
  have hU'_sub : U' ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩; exact hsub u hu v₀ hv₀
  have hV'_sub : V' ⊆ W := by
    rintro _ ⟨v, hv, rfl⟩; exact hsub u₀ hu₀ v hv
  have hinter_sub : U' ∩ V' ⊆ Icc (u₀ + sInf V) (sSup U + v₀) := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hxv⟩⟩
    have h1 : sInf V ≤ v := csInf_le hV_bddBelow hv
    have h2 : u ≤ sSup U := le_csSup hU_bddAbove hu
    constructor <;> linarith
  have hvol_U' : volume U' = volume U := volume_image_add_right U v₀
  have hvol_V' : volume V' = volume V := volume_image_add_left u₀ V
  have hvol_inter : volume (U' ∩ V') ≤ ENNReal.ofReal ε := by
    calc volume (U' ∩ V')
        ≤ volume (Icc (u₀ + sInf V) (sSup U + v₀)) := measure_mono hinter_sub
      _ = ENNReal.ofReal ((sSup U + v₀) - (u₀ + sInf V)) := Real.volume_Icc
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : volume U' + volume V' = volume (U' ∪ V') + volume (U' ∩ V') :=
    (measure_union_add_inter U' hV'_meas).symm
  have hle : volume U + volume V ≤ volume W + ENNReal.ofReal ε := by
    rw [← hvol_U', ← hvol_V', hsum]
    exact add_le_add (measure_mono (union_subset hU'_sub hV'_sub)) hvol_inter
  have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_top, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hU_fin hV_fin, ENNReal.toReal_add hW_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hle'
  exact hle'

private lemma prekopa_leindler_1d {lam B : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hB : 0 < B)
    {f g h : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) (hh_nn : ∀ z, 0 ≤ h z)
    (hf_bdd : ∃ M, ∀ x, f x ≤ M) (hg_bdd : ∃ M, ∀ y, g y ≤ M)
    (hf_supp : ∀ x, x ∉ Icc (-B) B → f x = 0) (hg_supp : ∀ y, y ∉ Icc (-B) B → g y = 0)
    (hh_int : Integrable h volume)
    (hcond : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hIcc_int : ∀ c : ℝ, Integrable ((Icc (-B) B).indicator (fun _ => c)) volume := fun c =>
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hf_int : Integrable f volume := by
    obtain ⟨Mf, hMf⟩ := hf_bdd
    refine Integrable.mono' (hIcc_int (max Mf 0)) hf_meas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (hf_nn x)]
    by_cases hx : x ∈ Icc (-B) B
    · rw [indicator_of_mem hx]; exact (hMf x).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, hf_supp x hx]
  have hg_int : Integrable g volume := by
    obtain ⟨Mg, hMg⟩ := hg_bdd
    refine Integrable.mono' (hIcc_int (max Mg 0)) hg_meas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (hg_nn y)]
    by_cases hy : y ∈ Icc (-B) B
    · rw [indicator_of_mem hy]; exact (hMg y).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, hg_supp y hy]
  have hIf_nn : 0 ≤ ∫ x, f x := integral_nonneg hf_nn
  have hIg_nn : 0 ≤ ∫ y, g y := integral_nonneg hg_nn
  have hIh_nn : 0 ≤ ∫ z, h z := integral_nonneg hh_nn
  by_cases hIf0 : ∫ x, f x = 0
  · rw [hIf0, Real.zero_rpow hlam0.ne', zero_mul]; exact hIh_nn
  by_cases hIg0 : ∫ y, g y = 0
  · rw [hIg0, Real.zero_rpow h1lam.ne', mul_zero]; exact hIh_nn
  have hIf_pos : 0 < ∫ x, f x := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
  have hIg_pos : 0 < ∫ y, g y := lt_of_le_of_ne hIg_nn (Ne.symm hIg0)
  set Mf := sSup (range f)
  set Mg := sSup (range g)
  have hf_bddR : BddAbove (range f) := by
    obtain ⟨M, hM⟩ := hf_bdd; exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩
  have hg_bddR : BddAbove (range g) := by
    obtain ⟨M, hM⟩ := hg_bdd; exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩
  have hMf_ge : ∀ x, f x ≤ Mf := fun x => le_csSup hf_bddR ⟨x, rfl⟩
  have hMg_ge : ∀ y, g y ≤ Mg := fun y => le_csSup hg_bddR ⟨y, rfl⟩
  have hMf_pos : 0 < Mf := by
    by_contra hle; push Not at hle
    have h0 : ∀ x, f x = 0 := fun x => le_antisymm ((hMf_ge x).trans hle) (hf_nn x)
    simp [h0] at hIf_pos
  have hMg_pos : 0 < Mg := by
    by_contra hle; push Not at hle
    have h0 : ∀ y, g y = 0 := fun y => le_antisymm ((hMg_ge y).trans hle) (hg_nn y)
    simp [h0] at hIg_pos
  set Mh := Mf ^ lam * Mg ^ (1 - lam)
  have hMh_pos : 0 < Mh := mul_pos (Real.rpow_pos_of_pos hMf_pos _) (Real.rpow_pos_of_pos hMg_pos _)
  set f' := fun x => f x / Mf
  set g' := fun y => g y / Mg
  set h' := fun z => h z / Mh
  have hf'_int : Integrable f' volume := hf_int.div_const Mf
  have hg'_int : Integrable g' volume := hg_int.div_const Mg
  have hh'_int : Integrable h' volume := hh_int.div_const Mh
  have h_ptwise : ∀ t ∈ Ioo (0 : ℝ) 1,
      lam * volume.real {x | t < f' x} + (1 - lam) * volume.real {y | t < g' y} ≤
        volume.real {z | t < h' z} := by
    intro t ⟨ht0, ht1⟩
    set A := {x | t < f' x}
    set Bset := {y | t < g' y}
    set Cset := {z | t < h' z}
    have hA_ne : A.Nonempty := by
      have hlt : t * Mf < Mf := by nlinarith
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) hlt
      exact ⟨x, (lt_div_iff₀ hMf_pos).mpr hx⟩
    have hB_ne : Bset.Nonempty := by
      have hlt : t * Mg < Mg := by nlinarith
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty g) hlt
      exact ⟨y, (lt_div_iff₀ hMg_pos).mpr hy⟩
    have hA_sub : A ⊆ Icc (-B) B := by
      intro x hx
      by_contra hnx
      have hfx : f x = 0 := hf_supp x hnx
      simp only [A, f', mem_ofPred_eq, hfx, zero_div] at hx
      linarith
    have hB_sub : Bset ⊆ Icc (-B) B := by
      intro y hy
      by_contra hny
      have hgy : g y = 0 := hg_supp y hny
      simp only [Bset, g', mem_ofPred_eq, hgy, zero_div] at hy
      linarith
    have hA_bdd : Bornology.IsBounded A := (Metric.isBounded_Icc (-B) B).subset hA_sub
    have hB_bdd : Bornology.IsBounded Bset := (Metric.isBounded_Icc (-B) B).subset hB_sub
    have hB_meas : MeasurableSet Bset := measurableSet_lt measurable_const (hg_meas.div_const Mg)
    have hU_ne : (lam • A).Nonempty := hA_ne.smul_set
    have hV_ne : ((1 - lam) • Bset).Nonempty := hB_ne.smul_set
    have hU_bdd : Bornology.IsBounded (lam • A) := by
      refine (Metric.isBounded_Icc (-(lam * B)) (lam * B)).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxb := hA_sub hx
      simp only [smul_eq_mul, mem_Icc]
      constructor <;> nlinarith [hxb.1, hxb.2]
    have hV_bdd : Bornology.IsBounded ((1 - lam) • Bset) := by
      refine (Metric.isBounded_Icc (-((1 - lam) * B)) ((1 - lam) * B)).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyb := hB_sub hy
      simp only [smul_eq_mul, mem_Icc]
      constructor <;> nlinarith [hyb.1, hyb.2]
    have hV_meas : MeasurableSet ((1 - lam) • Bset) := by
      have h : (1 - lam) • Bset = (fun z => (1 - lam)⁻¹ * z) ⁻¹' Bset := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; simp [smul_eq_mul, h1lam.ne', hy]
        · intro hz; exact ⟨(1 - lam)⁻¹ * z, hz, by simp [smul_eq_mul, h1lam.ne']⟩
      rw [h]
      exact hB_meas.preimage (measurable_const_mul _)
    have hsub : ∀ u ∈ lam • A, ∀ v ∈ (1 - lam) • Bset, u + v ∈ Cset := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [Cset, h', mem_ofPred_eq, smul_eq_mul]
      rw [lt_div_iff₀ hMh_pos]
      have hx' : t * Mf < f x := (lt_div_iff₀ hMf_pos).mp hx
      have hy' : t * Mg < g y := (lt_div_iff₀ hMg_pos).mp hy
      have h1 : (t * Mf) ^ lam < f x ^ lam :=
        Real.rpow_lt_rpow (mul_nonneg ht0.le hMf_pos.le) hx' hlam0
      have h2 : (t * Mg) ^ (1 - lam) < g y ^ (1 - lam) :=
        Real.rpow_lt_rpow (mul_nonneg ht0.le hMg_pos.le) hy' h1lam
      have hprod : (t * Mf) ^ lam * (t * Mg) ^ (1 - lam) < f x ^ lam * g y ^ (1 - lam) :=
        mul_lt_mul'' h1 h2 (Real.rpow_nonneg (mul_nonneg ht0.le hMf_pos.le) _)
          (Real.rpow_nonneg (mul_nonneg ht0.le hMg_pos.le) _)
      have hpow : (t * Mf) ^ lam * (t * Mg) ^ (1 - lam) = t * Mh := by
        rw [Real.mul_rpow ht0.le hMf_pos.le, Real.mul_rpow ht0.le hMg_pos.le]
        have htl : t ^ lam * t ^ (1 - lam) = t := by
          rw [← Real.rpow_add ht0, add_sub_cancel, Real.rpow_one]
        calc t ^ lam * Mf ^ lam * (t ^ (1 - lam) * Mg ^ (1 - lam))
            = (t ^ lam * t ^ (1 - lam)) * (Mf ^ lam * Mg ^ (1 - lam)) := by ring
          _ = t * Mh := by rw [htl]
      rw [hpow] at hprod
      exact hprod.trans_le (hcond x y)
    have hbm := brunn_minkowski_1d hV_meas hU_ne hV_ne hU_bdd hV_bdd hsub
    have hvol_U : volume (lam • A) = ENNReal.ofReal lam * volume A := by
      rw [Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos hlam0]
    have hvol_V : volume ((1 - lam) • Bset) = ENNReal.ofReal (1 - lam) * volume Bset := by
      rw [Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos h1lam]
    have hC_fin : volume Cset ≠ ⊤ := (hh'_int.measure_gt_lt_top ht0).ne
    have hA_fin : volume A ≠ ⊤ := hA_bdd.measure_lt_top.ne
    have hB_fin : volume Bset ≠ ⊤ := hB_bdd.measure_lt_top.ne
    rw [hvol_U, hvol_V] at hbm
    have hbm' := ENNReal.toReal_mono hC_fin hbm
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hlam0.le, ENNReal.toReal_ofReal h1lam.le] at hbm'
    exact hbm'
  have hlayer_f' : ∫ x, f' x = ∫ t in Ioo (0 : ℝ) 1, volume.real {x | t < f' x} := by
    rw [hf'_int.integral_eq_integral_meas_lt (Eventually.of_forall fun x => div_nonneg (hf_nn x) hMf_pos.le)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun t ht => by
        have ht1 : 1 ≤ t := by by_contra hlt; push Not at hlt; exact ht.2 ⟨ht.1, hlt⟩
        have hemp : {x | t < f' x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact ((div_le_one hMf_pos).mpr (hMf_ge x)).trans ht1
        simp [hemp])
  have hlayer_g' : ∫ y, g' y = ∫ t in Ioo (0 : ℝ) 1, volume.real {y | t < g' y} := by
    rw [hg'_int.integral_eq_integral_meas_lt (Eventually.of_forall fun y => div_nonneg (hg_nn y) hMg_pos.le)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun t ht => by
        have ht1 : 1 ≤ t := by by_contra hlt; push Not at hlt; exact ht.2 ⟨ht.1, hlt⟩
        have hemp : {y | t < g' y} = ∅ := by
          ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact ((div_le_one hMg_pos).mpr (hMg_ge y)).trans ht1
        simp [hemp])
  have hA_le2B : ∀ t ∈ Ioo (0 : ℝ) 1, volume.real {x | t < f' x} ≤ 2 * B := by
    intro t ht
    have hsub : {x | t < f' x} ⊆ Icc (-B) B := by
      intro x hx; by_contra hnx
      simp only [mem_ofPred_eq, f', hf_supp x hnx, zero_div] at hx; linarith [ht.1]
    have hm : volume {x | t < f' x} ≤ ENNReal.ofReal (2 * B) := by
      calc volume {x | t < f' x} ≤ volume (Icc (-B) B) := measure_mono hsub
        _ = ENNReal.ofReal (B - (-B)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * B) := by ring_nf
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * B)] at hm'
    exact hm'
  have hB_le2B : ∀ t ∈ Ioo (0 : ℝ) 1, volume.real {y | t < g' y} ≤ 2 * B := by
    intro t ht
    have hsub : {y | t < g' y} ⊆ Icc (-B) B := by
      intro y hy; by_contra hny
      simp only [mem_ofPred_eq, g', hg_supp y hny, zero_div] at hy; linarith [ht.1]
    have hm : volume {y | t < g' y} ≤ ENNReal.ofReal (2 * B) := by
      calc volume {y | t < g' y} ≤ volume (Icc (-B) B) := measure_mono hsub
        _ = ENNReal.ofReal (B - (-B)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * B) := by ring_nf
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * B)] at hm'
    exact hm'
  have hint_A : IntegrableOn (fun t => volume.real {x | t < f' x}) (Ioo (0 : ℝ) 1) volume := by
    have hantiOn : AntitoneOn (fun t : ℝ => volume.real {x | t < f' x}) (Ioo 0 1) := by
      intro t₁ ht₁ t₂ _ hle
      exact ENNReal.toReal_mono (hf'_int.measure_gt_lt_top ht₁.1).ne
        (measure_mono fun x hx => lt_of_le_of_lt hle hx)
    refine Integrable.mono' (g := fun _ => 2 * B) (integrableOn_const (by simp))
      (aestronglyMeasurable_of_antitoneOn_Ioo (fun _ _ => measureReal_nonneg) hA_le2B hantiOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hA_le2B t ht
  have hint_B : IntegrableOn (fun t => volume.real {y | t < g' y}) (Ioo (0 : ℝ) 1) volume := by
    have hantiOn : AntitoneOn (fun t : ℝ => volume.real {y | t < g' y}) (Ioo 0 1) := by
      intro t₁ ht₁ t₂ _ hle
      exact ENNReal.toReal_mono (hg'_int.measure_gt_lt_top ht₁.1).ne
        (measure_mono fun y hy => lt_of_le_of_lt hle hy)
    refine Integrable.mono' (g := fun _ => 2 * B) (integrableOn_const (by simp))
      (aestronglyMeasurable_of_antitoneOn_Ioo (fun _ _ => measureReal_nonneg) hB_le2B hantiOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hB_le2B t ht
  have hint_C_Ioi : IntegrableOn (fun t => volume.real {z | t < h' z}) (Ioi (0 : ℝ)) volume := by
    have hC_meas : AEStronglyMeasurable (fun t : ℝ => volume.real {z | t < h' z})
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hm_enn : Measurable (fun t : ℝ => volume {z | t < h' z}) :=
        (show Antitone (fun t : ℝ => volume {z | t < h' z}) from
          fun t₁ t₂ hle => measure_mono fun z hz => lt_of_le_of_lt hle hz).measurable
      exact hm_enn.ennreal_toReal.aestronglyMeasurable
    refine ⟨hC_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hkey := lintegral_eq_lintegral_meas_lt volume
      (Eventually.of_forall fun z => div_nonneg (hh_nn z) hMh_pos.le) hh'_int.aemeasurable
    have hlt : ∫⁻ t in Ioi (0 : ℝ), volume {z | t < h' z} < ⊤ := by
      rw [← hkey]; exact hh'_int.lintegral_lt_top
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (hh'_int.measure_gt_lt_top ht).ne]
  have hint_C : IntegrableOn (fun t => volume.real {z | t < h' z}) (Ioo (0 : ℝ) 1) volume :=
    hint_C_Ioi.mono_set Ioo_subset_Ioi_self
  have hcomb : lam * (∫ x, f' x) + (1 - lam) * (∫ y, g' y) ≤ ∫ z, h' z := by
    rw [hlayer_f', hlayer_g',
      hh'_int.integral_eq_integral_meas_lt
        (Eventually.of_forall fun z => div_nonneg (hh_nn z) hMh_pos.le)]
    calc lam * (∫ t in Ioo (0 : ℝ) 1, volume.real {x | t < f' x}) +
          (1 - lam) * (∫ t in Ioo (0 : ℝ) 1, volume.real {y | t < g' y})
        = ∫ t in Ioo (0 : ℝ) 1,
            (lam * volume.real {x | t < f' x} + (1 - lam) * volume.real {y | t < g' y}) := by
          rw [integral_add (hint_A.const_mul lam) (hint_B.const_mul (1 - lam)),
            integral_const_mul, integral_const_mul]
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, volume.real {z | t < h' z} := by
          refine setIntegral_mono_on ((hint_A.const_mul lam).add (hint_B.const_mul (1 - lam)))
            hint_C measurableSet_Ioo h_ptwise
      _ ≤ ∫ t in Ioi (0 : ℝ), volume.real {z | t < h' z} := by
          refine setIntegral_mono_set hint_C_Ioi (Eventually.of_forall fun _ => measureReal_nonneg)
            Ioo_subset_Ioi_self.eventuallyLE
  have hamgm : (∫ x, f' x) ^ lam * (∫ y, g' y) ^ (1 - lam) ≤
      lam * (∫ x, f' x) + (1 - lam) * (∫ y, g' y) :=
    Real.geom_mean_le_arith_mean2_weighted hlam0.le h1lam.le
      (integral_nonneg fun x => div_nonneg (hf_nn x) hMf_pos.le)
      (integral_nonneg fun y => div_nonneg (hg_nn y) hMg_pos.le)
      (add_sub_cancel lam 1)
  have hnorm : (∫ x, f' x) ^ lam * (∫ y, g' y) ^ (1 - lam) ≤ ∫ z, h' z :=
    hamgm.trans hcomb
  have hf'_eq : ∫ x, f' x = (∫ x, f x) / Mf := integral_div Mf f
  have hg'_eq : ∫ y, g' y = (∫ y, g y) / Mg := integral_div Mg g
  have hh'_eq : ∫ z, h' z = (∫ z, h z) / Mh := integral_div Mh h
  rw [hf'_eq, hg'_eq, hh'_eq, Real.div_rpow hIf_nn hMf_pos.le,
    Real.div_rpow hIg_nn hMg_pos.le, div_mul_div_comm] at hnorm
  exact (div_le_div_iff_of_pos_right hMh_pos).mp hnorm

private lemma prekopa_leindler_fin :
    ∀ (n : ℕ) {lam B M : ℝ}, 0 < lam → lam < 1 → 0 < B → 0 ≤ M →
      ∀ {f g h : (Fin n → ℝ) → ℝ},
        Measurable f → Measurable g → Measurable h →
        (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → (∀ z, 0 ≤ h z) →
        (∀ x, f x ≤ M) → (∀ y, g y ≤ M) → (∀ z, h z ≤ M) →
        (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → f x = 0) →
        (∀ y, y ∉ Set.pi univ (fun _ => Icc (-B) B) → g y = 0) →
        (∀ z, z ∉ Set.pi univ (fun _ => Icc (-B) B) → h z = 0) →
        (∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)) →
        (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  intro n
  induction n with
  | zero =>
    intro lam B M _ _ _ _ f g h _ _ _ _ _ _ _ _ _ _ _ _ hcond
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default :=
      Measure.volume_pi_eq_dirac default
    rw [hvol, integral_dirac, integral_dirac, integral_dirac]
    have h0 : lam • (default : Fin 0 → ℝ) + (1 - lam) • default = default := Subsingleton.elim _ _
    have hc := hcond default default
    rwa [h0] at hc
  | succ n ih =>
    intro lam B M hlam0 hlam1 hB hM f g h hf_m hg_m hh_m hf_nn hg_nn hh_nn
      hf_le hg_le hh_le hf_s hg_s hh_s hcond
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_symm_mp : MeasurePreserving e.symm (volume.prod volume) volume := he_mp.symm
    have hcons : ∀ t (x' : Fin n → ℝ), e.symm (t, x') = Fin.cons t x' := by
      intro t x'; ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
    have hlin : ∀ t s (x' y' : Fin n → ℝ),
        lam • Fin.cons t x' + (1 - lam) • Fin.cons s y' =
          Fin.cons (lam * t + (1 - lam) * s) (lam • x' + (1 - lam) • y') := by
      intro t s x' y'
      ext k
      refine Fin.cases ?_ ?_ k
      · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · intro j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hbox_meas : MeasurableSet (Set.pi univ (fun _ : Fin n => Icc (-B) B)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hbox_fin : volume (Set.pi univ (fun _ : Fin n => Icc (-B) B)) < ⊤ := by
      rw [volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
    have hbox_int : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
        (∀ x, φ x ≤ M) → (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → φ x = 0) →
        Integrable (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) (volume.prod volume) := by
      intro φ hφm hφnn hφle hφs
      have hprod_fin : (volume.prod volume) (Icc (-B) B ×ˢ Set.pi univ (fun _ : Fin n => Icc (-B) B)) ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Icc_lt_top.ne hbox_fin.ne
      have hdom : Integrable
          ((Icc (-B) B ×ˢ Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M))
          (volume.prod volume) :=
        (integrable_indicator_iff (measurableSet_Icc.prod hbox_meas)).mpr
          (integrableOn_const (hs := hprod_fin))
      have hmeas_c : Measurable (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) := by
        have : (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) = φ ∘ e.symm := by
          funext p; exact congrArg φ (hcons p.1 p.2).symm
        rw [this]; exact hφm.comp e.symm.measurable
      refine Integrable.mono' hdom hmeas_c.aestronglyMeasurable ?_
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (hφnn _)]
      by_cases hp : p ∈ Icc (-B) B ×ˢ Set.pi univ (fun _ => Icc (-B) B)
      · rw [indicator_of_mem hp]; exact hφle _
      · rw [indicator_of_notMem hp]
        have hnc : Fin.cons p.1 p.2 ∉ Set.pi univ (fun _ => Icc (-B) B) := by
          intro hc; apply hp
          exact ⟨by simpa using hc 0 (mem_univ 0), fun j _ => by simpa using hc j.succ (mem_univ _)⟩
        rw [hφs _ hnc]
    have hf_prod_int := hbox_int f hf_m hf_nn hf_le hf_s
    have hg_prod_int := hbox_int g hg_m hg_nn hg_le hg_s
    have hh_prod_int := hbox_int h hh_m hh_nn hh_le hh_s
    set F := fun t : ℝ => ∫ x' : Fin n → ℝ, f (Fin.cons t x')
    set G := fun s : ℝ => ∫ y' : Fin n → ℝ, g (Fin.cons s y')
    set H := fun u : ℝ => ∫ z' : Fin n → ℝ, h (Fin.cons u z')
    have hM_bound : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
        (∀ x, φ x ≤ M) → (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → φ x = 0) →
        ∀ t, ∫ x' : Fin n → ℝ, φ (Fin.cons t x') ≤ M * (2 * B) ^ n := by
      intro φ hφm hφnn hφle hφs t
      have hsub_le : ∀ x', φ (Fin.cons t x') ≤
          (Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M) x' := by
        intro x'
        by_cases hx' : x' ∈ Set.pi univ (fun _ => Icc (-B) B)
        · rw [indicator_of_mem hx']; exact hφle _
        · rw [indicator_of_notMem hx']
          have hnc : Fin.cons t x' ∉ Set.pi univ (fun _ => Icc (-B) B) := by
            intro hc; apply hx'; intro j _; simpa using hc j.succ (mem_univ _)
          rw [hφs _ hnc]
      have hint_ind : Integrable
          ((Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M)) volume :=
        (integrable_indicator_iff hbox_meas).mpr (integrableOn_const (hs := hbox_fin.ne))
      have hmeas_sl : Measurable (fun x' : Fin n → ℝ => φ (Fin.cons t x')) := by
        have : (fun x' : Fin n → ℝ => φ (Fin.cons t x')) =
            (φ ∘ e.symm) ∘ (fun x' => (t, x')) := by
          funext x'; exact congrArg φ (hcons t x').symm
        rw [this]; exact (hφm.comp e.symm.measurable).comp measurable_prodMk_left
      have hint_slice : Integrable (fun x' => φ (Fin.cons t x')) volume :=
        hint_ind.mono' hmeas_sl.aestronglyMeasurable
          (Eventually.of_forall fun x' => by rw [Real.norm_of_nonneg (hφnn _)]; exact hsub_le x')
      calc ∫ x', φ (Fin.cons t x')
          ≤ ∫ x', (Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M) x' :=
            integral_mono hint_slice hint_ind hsub_le
        _ = (volume (Set.pi univ (fun _ : Fin n => Icc (-B) B))).toReal * M := by
            rw [integral_indicator hbox_meas, setIntegral_const, smul_eq_mul, Measure.real]
        _ = M * (2 * B) ^ n := by
            rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul,
              ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * B)]
            ring
    have hsupp_slice : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ),
        (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → φ x = 0) →
        ∀ t, t ∉ Icc (-B) B → ∫ x' : Fin n → ℝ, φ (Fin.cons t x') = 0 := by
      intro φ hφs t ht
      have h0 : ∀ x' : Fin n → ℝ, φ (Fin.cons t x') = 0 := fun x' =>
        hφs _ fun hc => ht (by simpa using hc 0 (mem_univ 0))
      simp [h0]
    have hF_m : Measurable F := by
      have : F = fun t => ∫ x', (f ∘ e.symm) (t, x') := by
        funext t
        exact integral_congr_ae (Eventually.of_forall fun x' => congrArg f (hcons t x').symm)
      rw [this]
      exact (hf_m.comp e.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hG_m : Measurable G := by
      have : G = fun s => ∫ y', (g ∘ e.symm) (s, y') := by
        funext s
        exact integral_congr_ae (Eventually.of_forall fun y' => congrArg g (hcons s y').symm)
      rw [this]
      exact (hg_m.comp e.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hcond1 : ∀ t s, F t ^ lam * G s ^ (1 - lam) ≤ H (lam * t + (1 - lam) * s) := by
      intro t s
      have hm_sl : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Measurable φ →
          ∀ r, Measurable (fun x' : Fin n → ℝ => φ (Fin.cons r x')) := by
        intro φ hφm r
        have : (fun x' : Fin n → ℝ => φ (Fin.cons r x')) =
            (φ ∘ e.symm) ∘ (fun x' => (r, x')) := by
          funext x'; exact congrArg φ (hcons r x').symm
        rw [this]; exact (hφm.comp e.symm.measurable).comp measurable_prodMk_left
      refine ih hlam0 hlam1 hB hM (hm_sl f hf_m t) (hm_sl g hg_m s)
        (hm_sl h hh_m (lam * t + (1 - lam) * s))
        (fun x' => hf_nn _) (fun y' => hg_nn _) (fun z' => hh_nn _)
        (fun x' => hf_le _) (fun y' => hg_le _) (fun z' => hh_le _)
        (fun x' hx' => hf_s _ fun hc => hx' fun j _ => by simpa using hc j.succ (mem_univ _))
        (fun y' hy' => hg_s _ fun hc => hy' fun j _ => by simpa using hc j.succ (mem_univ _))
        (fun z' hz' => hh_s _ fun hc => hz' fun j _ => by simpa using hc j.succ (mem_univ _))
        (fun x' y' => ?_)
      rw [← hlin]
      exact hcond (Fin.cons t x') (Fin.cons s y')
    have h1d := prekopa_leindler_1d hlam0 hlam1 hB hF_m hG_m
      (fun t => integral_nonneg fun x' => hf_nn _)
      (fun s => integral_nonneg fun y' => hg_nn _)
      (fun u => integral_nonneg fun z' => hh_nn _)
      ⟨M * (2 * B) ^ n, hM_bound f hf_m hf_nn hf_le hf_s⟩
      ⟨M * (2 * B) ^ n, hM_bound g hg_m hg_nn hg_le hg_s⟩
      (hsupp_slice f hf_s) (hsupp_slice g hg_s)
      hh_prod_int.integral_prod_left hcond1
    have hIf : ∫ x, f x = ∫ t, F t := by
      rw [← he_symm_mp.integral_comp' (g := f)]
      have hcon : (fun p : ℝ × (Fin n → ℝ) => f (e.symm p)) =
          fun p => f (Fin.cons p.1 p.2) := by
        funext p; exact congrArg f (hcons p.1 p.2)
      rw [hcon, integral_prod _ hf_prod_int]
    have hIg : ∫ y, g y = ∫ s, G s := by
      rw [← he_symm_mp.integral_comp' (g := g)]
      have hcon : (fun p : ℝ × (Fin n → ℝ) => g (e.symm p)) =
          fun p => g (Fin.cons p.1 p.2) := by
        funext p; exact congrArg g (hcons p.1 p.2)
      rw [hcon, integral_prod _ hg_prod_int]
    have hIh : ∫ z, h z = ∫ u, H u := by
      rw [← he_symm_mp.integral_comp' (g := h)]
      have hcon : (fun p : ℝ × (Fin n → ℝ) => h (e.symm p)) =
          fun p => h (Fin.cons p.1 p.2) := by
        funext p; exact congrArg h (hcons p.1 p.2)
      rw [hcon, integral_prod _ hh_prod_int]
    rw [hIf, hIg, hIh]
    exact h1d

private lemma brunn_minkowski_pi {ι : Type*} [Fintype ι] {lam B : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hB : 0 < B)
    {A Bset D : Set (ι → ℝ)}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet Bset) (hD_meas : MeasurableSet D)
    (hA_sub : A ⊆ Set.pi univ (fun _ => Icc (-B) B))
    (hB_sub : Bset ⊆ Set.pi univ (fun _ => Icc (-B) B))
    (hD_sub : D ⊆ Set.pi univ (fun _ => Icc (-B) B))
    (hcond : ∀ x ∈ A, ∀ y ∈ Bset, lam • x + (1 - lam) • y ∈ D) :
    volume.real A ^ lam * volume.real Bset ^ (1 - lam) ≤ volume.real D := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ
  have he_mp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ
  set A' := e ⁻¹' A
  set B' := e ⁻¹' Bset
  set D' := e ⁻¹' D
  have hA'_meas : MeasurableSet A' := hA_meas.preimage e.measurable
  have hB'_meas : MeasurableSet B' := hB_meas.preimage e.measurable
  have hD'_meas : MeasurableSet D' := hD_meas.preimage e.measurable
  have he_lin : ∀ x y : Fin (Fintype.card ι) → ℝ,
      e (lam • x + (1 - lam) • y) = lam • e x + (1 - lam) • e y := by
    intro x y; ext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Pi.add_apply, Pi.smul_apply]
  have hsub' : ∀ (S : Set (ι → ℝ)), S ⊆ Set.pi univ (fun _ => Icc (-B) B) →
      e ⁻¹' S ⊆ Set.pi univ (fun _ => Icc (-B) B) := by
    intro S hS x hx k _
    have := hS hx (σ k) (mem_univ _)
    simpa [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using this
  have hPL := prekopa_leindler_fin (Fintype.card ι) hlam0 hlam1 hB zero_le_one
    (measurable_const.indicator hA'_meas)
    (measurable_const.indicator hB'_meas)
    (measurable_const.indicator hD'_meas)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun y => indicator_nonneg (fun _ _ => zero_le_one) y)
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    (fun y => indicator_le_self' (fun _ _ => zero_le_one) y)
    (fun z => indicator_le_self' (fun _ _ => zero_le_one) z)
    (fun x hx => indicator_of_notMem (fun h => hx (hsub' A hA_sub h)) _)
    (fun y hy => indicator_of_notMem (fun h => hy (hsub' Bset hB_sub h)) _)
    (fun z hz => indicator_of_notMem (fun h => hz (hsub' D hD_sub h)) _)
    (fun x y => by
      by_cases hx : x ∈ A'
      · by_cases hy : y ∈ B'
        · have hmem : lam • x + (1 - lam) • y ∈ D' := by
            show e (lam • x + (1 - lam) • y) ∈ D
            rw [he_lin]; exact hcond (e x) hx (e y) hy
          simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem]
        · rw [indicator_of_notMem hy, Real.zero_rpow (sub_pos.mpr hlam1).ne', mul_zero]
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_notMem hx, Real.zero_rpow hlam0.ne', zero_mul]
        exact indicator_nonneg (fun _ _ => zero_le_one) _)
  have hint_eq : ∀ (S : Set (ι → ℝ)), MeasurableSet S →
      ∫ x, (e ⁻¹' S).indicator (fun _ => (1 : ℝ)) x = volume.real S := by
    intro S hSm
    rw [integral_indicator (hSm.preimage e.measurable), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.real, he_mp.measure_preimage hSm.nullMeasurableSet]
  rw [hint_eq A hA_meas, hint_eq Bset hB_meas, hint_eq D hD_meas] at hPL
  exact hPL

/-! ### Part 2: Closure reduction and compactness of convex corners -/

private lemma volume_coord_zero_eq_zero {d : ℕ} (k : Fin d) :
    volume {x : Fin d → ℝ | x k = 0} = 0 := by
  cases d with
  | zero => exact k.elim0
  | succ m =>
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k
    have hpre : {x : Fin (m + 1) → ℝ | x k = 0} =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k ⁻¹'
          (({(0 : ℝ)} : Set ℝ) ×ˢ univ) := by
      ext x; simp
    rw [hpre, he.measure_preimage ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma exists_pos_mem_of_corner {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCorner K) (hpos : 0 < volume K) :
    ∃ x₀ ∈ K, ∀ k : Fin d, 0 < x₀ k := by
  by_contra hno
  push Not at hno
  have hsub : K ⊆ ⋃ k : Fin d, {x : Fin d → ℝ | x k = 0} := by
    intro x hx
    obtain ⟨k, hk⟩ := hno x hx
    exact mem_iUnion.mpr ⟨k, le_antisymm hk (hK.2.1 x hx k)⟩
  have hvol0 : volume K = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume K ≤ volume (⋃ k : Fin d, {x : Fin d → ℝ | x k = 0}) := measure_mono hsub
      _ ≤ ∑' k : Fin d, volume {x : Fin d → ℝ | x k = 0} := measure_iUnion_le _
      _ = 0 := by simp [volume_coord_zero_eq_zero]
  exact hpos.ne' hvol0

private lemma smul_closure_subset {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCorner K) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ K) (hx₀_pos : ∀ k, 0 < x₀ k)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ • closure K ⊆ K := by
  rintro _ ⟨y, hy, rfl⟩
  have hy_nn : 0 ≤ y := isClosed_Ici.closure_subset_iff.mpr hK.2.1 hy
  set U := ⋂ k : Fin d, {w : Fin d → ℝ | y k - (1 - θ) / θ * x₀ k < w k}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  have hyU : y ∈ U := by
    rw [mem_iInter]
    intro k
    simp only [mem_ofPred_eq]
    have hpos : 0 < (1 - θ) / θ * x₀ k := mul_pos (div_pos (sub_pos.mpr hθ1) hθ0) (hx₀_pos k)
    linarith
  obtain ⟨y', hy'U, hy'K⟩ := mem_closure_iff.mp hy U hU_open hyU
  have hzK : θ • y' + (1 - θ) • x₀ ∈ K :=
    hK.1 hy'K hx₀ hθ0.le (sub_nonneg.mpr hθ1.le) (add_sub_cancel θ 1)
  refine hK.2.2 _ hzK (θ • y) (smul_nonneg hθ0.le hy_nn) ?_
  intro k
  have hk := mem_iInter.mp hy'U k
  simp only [mem_ofPred_eq] at hk
  have hmul := mul_lt_mul_of_pos_left hk hθ0
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hcancel : θ * ((1 - θ) / θ * x₀ k) = (1 - θ) * x₀ k := by
    field_simp [hθ0.ne']
  nlinarith

private lemma isCorner_closure {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCorner K) :
    IsCorner (closure K) := by
  refine ⟨hK.1.closure, isClosed_Ici.closure_subset_iff.mpr hK.2.1, ?_⟩
  intro x hx y hy0 hyx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨x', hx'K, hdist⟩ := hx ε hε
  let y' : Fin d → ℝ := fun k => min (y k) (x' k)
  have hy'K : y' ∈ K :=
    hK.2.2 x' hx'K y' (fun k => le_min (hy0 k) (hK.2.1 x' hx'K k)) (fun k => min_le_right _ _)
  refine ⟨y', hy'K, ?_⟩
  rw [dist_pi_lt_iff hε] at hdist ⊢
  intro k
  have hdk := hdist k
  rw [Real.dist_eq] at hdk ⊢
  have hykxk : y k ≤ x k := hyx k
  simp only [y']
  rcases le_total (y k) (x' k) with hle | hle
  · rw [min_eq_left hle, sub_self, abs_zero]; exact hε
  · rw [min_eq_right hle]
    rw [abs_lt] at hdk ⊢
    constructor <;> linarith

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

private lemma tendsto_ratio_pow_one (m : ℕ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ m) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_two
  rw [sub_zero] at h1
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    refine h1.congr fun n => ?_
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn]; ring
  simpa [one_pow] using h2.pow m

private lemma volume_closure_eq {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCorner K) (hpos : 0 < volume K) (hfin : volume K < ⊤) :
    volume (closure K) = volume K := by
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := exists_pos_mem_of_corner hK hpos
  have hcl_fin : volume (closure K) < ⊤ := by
    have hsub := smul_closure_subset hK hx₀ hx₀_pos (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    have hm : volume ((1 / 2 : ℝ) • closure K) ≤ volume K := measure_mono hsub
    rw [Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d)] at hm
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) d)).ne'] at hm
    exact not_lt_of_ge hm hfin
  refine le_antisymm ?_ (measure_mono subset_closure)
  rw [← ENNReal.ofReal_toReal hcl_fin.ne, ← ENNReal.ofReal_toReal hfin.ne]
  apply ENNReal.ofReal_le_ofReal
  have hle : ∀ n : ℕ, (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d * (volume (closure K)).toReal ≤
      (volume K).toReal := by
    intro n
    set θ : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
    have hm : volume (θ • closure K) ≤ volume K :=
      measure_mono (smul_closure_subset hK hx₀ hx₀_pos hθ0 hθ1)
    rw [Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin,
      abs_of_pos (pow_pos hθ0 d)] at hm
    have hm' := ENNReal.toReal_mono hfin.ne hm
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hθ0.le d)] at hm'
  have htend := (tendsto_ratio_pow_one d).mul_const (volume (closure K)).toReal
  rw [one_mul] at htend
  exact le_of_tendsto' htend hle

private lemma closure_bdd {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCorner K) (hpos : 0 < volume K) (hfin : volume K < ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ closure K, ∀ k : Fin d, x k ≤ B := by
  cases d with
  | zero => exact ⟨1, zero_lt_one, fun _ _ k => k.elim0⟩
  | succ m =>
    obtain ⟨x₀, hx₀, hx₀_pos⟩ := exists_pos_mem_of_corner hK hpos
    have hcl := isCorner_closure hK
    have hvol_eq := volume_closure_eq hK hpos hfin
    set c : ℝ := Finset.univ.inf' Finset.univ_nonempty x₀
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]; intro k _; exact hx₀_pos k
    have hc_le : ∀ k, c ≤ x₀ k := fun k => Finset.inf'_le x₀ (Finset.mem_univ k)
    set B : ℝ := max 1 (2 * (volume K).toReal / (c / 2) ^ m + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨B, hB_pos, fun x hx k => ?_⟩
    have hz : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x ∈ closure K :=
      hcl.1 (subset_closure hx₀) hx (by norm_num) (by norm_num) (by norm_num)
    set box : Set (Fin (m + 1) → ℝ) :=
      Set.pi univ fun ℓ => if ℓ = k then Icc 0 (x k / 2) else Icc 0 (c / 2)
    have hbox_sub : box ⊆ closure K := by
      intro w hw
      refine hcl.2.2 _ hz w (fun ℓ => ?_) (fun ℓ => ?_)
      · have hwl := hw ℓ (mem_univ ℓ)
        dsimp only at hwl
        split_ifs at hwl <;> exact hwl.1
      · have hwl := hw ℓ (mem_univ ℓ)
        dsimp only at hwl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hxnn : 0 ≤ x ℓ := hcl.2.1 x hx ℓ
        have hx0nn : 0 ≤ x₀ ℓ := (hx₀_pos ℓ).le
        split_ifs at hwl with hlk
        · subst hlk; linarith [hwl.2]
        · have := hc_le ℓ; linarith [hwl.2]
    have hvol_box : volume box ≤ volume K := by
      rw [← hvol_eq]; exact measure_mono hbox_sub
    have hbox_calc : volume box =
        ENNReal.ofReal (x k / 2) * ENNReal.ofReal ((c / 2) ^ m) := by
      rw [volume_pi_pi]
      have hprod : ∏ ℓ : Fin (m + 1),
          volume (if ℓ = k then Icc (0 : ℝ) (x k / 2) else Icc 0 (c / 2)) =
          volume (Icc (0 : ℝ) (x k / 2)) *
            ∏ ℓ ∈ Finset.univ.erase k, volume (Icc (0 : ℝ) (c / 2)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
          rw [if_neg (Finset.ne_of_mem_erase hℓ)]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
        ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ c / 2)]
    rw [hbox_calc] at hvol_box
    have hreal := ENNReal.toReal_mono hfin.ne hvol_box
    have hxk_nn : 0 ≤ x k := hcl.2.1 x hx k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by positivity)] at hreal
    have hxk : x k ≤ 2 * (volume K).toReal / (c / 2) ^ m := by
      rw [le_div_iff₀ (pow_pos (by positivity : (0 : ℝ) < c / 2) m)]
      linarith
    exact hxk.trans (le_trans (by linarith) (le_max_right _ _))

private lemma fillZeros_smul {d : ℕ} (I : Finset (Fin d)) (θ : ℝ)
    (x : {k : Fin d // k ∉ I} → ℝ) :
    fillZeros I (θ • x) = θ • fillZeros I x := by
  ext k
  simp only [fillZeros, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma sectionVolume_closure_eq_and_pos {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCorner K) (hpos : 0 < volume K) (hfin : volume K < ⊤) (I : Finset (Fin d)) :
    sectionVolume I K = sectionVolume I (closure K) ∧
      0 < sectionVolume I (closure K) ∧
      volume (coordSection I (closure K)) < ⊤ := by
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := exists_pos_mem_of_corner hK hpos
  have hcl := isCorner_closure hK
  have hsec_sub : coordSection I K ⊆ coordSection I (closure K) :=
    fun _ hx => subset_closure hx
  have hbox_pos : 0 < volume (coordSection I K) := by
    set box : Set ({k : Fin d // k ∉ I} → ℝ) := Set.pi univ fun k => Icc 0 (x₀ k.1)
    have hbox_sub : box ⊆ coordSection I K := by
      intro x hx
      refine hK.2.2 x₀ hx₀ (fillZeros I x) (fun k => ?_) (fun k => ?_)
      · simp only [fillZeros]
        split_ifs with hk
        · exact le_rfl
        · exact (hx ⟨k, hk⟩ (mem_univ _)).1
      · simp only [fillZeros]
        split_ifs with hk
        · exact (hx₀_pos k).le
        · exact (hx ⟨k, hk⟩ (mem_univ _)).2
    have hbox_vol : 0 < volume box := by
      rw [volume_pi_pi]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
      rw [Real.volume_Icc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (hx₀_pos k.1)).ne'
    exact lt_of_lt_of_le hbox_vol (measure_mono hbox_sub)
  have hsec_fin : volume (coordSection I (closure K)) < ⊤ := by
    obtain ⟨B, _, hB_le⟩ := closure_bdd hK hpos hfin
    have hsub : coordSection I (closure K) ⊆ Set.pi univ fun _ => Icc 0 B := by
      intro x hx k _
      exact ⟨by simpa [fillZeros, k.2] using hcl.2.1 _ hx k.1,
        by simpa [fillZeros, k.2] using hB_le _ hx k.1⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
  have hvol_sec_eq : volume (coordSection I (closure K)) = volume (coordSection I K) := by
    refine le_antisymm ?_ (measure_mono hsec_sub)
    have hK_fin : volume (coordSection I K) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsec_sub) hsec_fin
    rw [← ENNReal.ofReal_toReal hsec_fin.ne, ← ENNReal.ofReal_toReal hK_fin.ne]
    apply ENNReal.ofReal_le_ofReal
    set m := Fintype.card {k : Fin d // k ∉ I}
    have hle : ∀ n : ℕ, (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ m *
        (volume (coordSection I (closure K))).toReal ≤ (volume (coordSection I K)).toReal := by
      intro n
      set θ : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
      have hsub : θ • coordSection I (closure K) ⊆ coordSection I K := by
        rintro _ ⟨x, hx, rfl⟩
        show fillZeros I (θ • x) ∈ K
        rw [fillZeros_smul]
        exact smul_closure_subset hK hx₀ hx₀_pos hθ0 hθ1 ⟨fillZeros I x, hx, rfl⟩
      have hm : volume (θ • coordSection I (closure K)) ≤ volume (coordSection I K) :=
        measure_mono hsub
      rw [Measure.addHaar_smul, Module.finrank_pi, abs_of_pos (pow_pos hθ0 m)] at hm
      have hm' := ENNReal.toReal_mono hK_fin.ne hm
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hθ0.le m)] at hm'
    have htend := (tendsto_ratio_pow_one m).mul_const (volume (coordSection I (closure K))).toReal
    rw [one_mul] at htend
    exact le_of_tendsto' htend hle
  refine ⟨by simp [sectionVolume, hvol_sec_eq], ?_, hsec_fin⟩
  simp only [sectionVolume]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hbox_pos (measure_mono hsec_sub)).ne' hsec_fin.ne

/-! ### Part 3: Log integrals and Chebyshev's inequality on (0, 1) -/

private lemma tendsto_x_mul_sq_log_zero :
    Tendsto (fun x : ℝ => x * (Real.log x * Real.log x - 2 * Real.log x + 2)) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ x : ℝ, 0 < x → x ≤ 1 →
      0 ≤ -Real.log x ∧ -Real.log x ≤ 4 * x ^ (-(1 / 4 : ℝ)) := by
    intro x hx0 hx1
    have hnn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
    have hpow_pos : 0 < x ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hlog := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hx0] at hlog
    exact ⟨hnn, by linarith⟩
  have hlim1 : Tendsto (fun x : ℝ => 16 * x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at h
    simpa [mul_zero] using (h.mono_left nhdsWithin_le_nhds).const_mul 16
  have hlim2 : Tendsto (fun x : ℝ => 8 * x ^ (3 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at h
    simpa [mul_zero] using (h.mono_left nhdsWithin_le_nhds).const_mul 8
  have hlim3 : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => 2 * x) := continuous_const.mul continuous_id
    simpa [mul_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_sum : Tendsto (fun x : ℝ => 16 * x ^ (1 / 2 : ℝ) + 8 * x ^ (3 / 4 : ℝ) + 2 * x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim1.add hlim2).add hlim3
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  refine squeeze_zero' ?_ ?_ hlim_sum
  · filter_upwards [hmem] with x hx
    have h1 := (hbound x hx.1 hx.2.le).1
    have hsq : 0 ≤ Real.log x * Real.log x := mul_self_nonneg _
    exact mul_nonneg hx.1.le (by linarith)
  · filter_upwards [hmem] with x hx
    obtain ⟨h1, h2⟩ := hbound x hx.1 hx.2.le
    have hx_half : x * (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (1 / 2 : ℝ) := by
      have hsq : (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
      rw [hsq, ← Real.rpow_one_add' hx.1.le (by norm_num)]; norm_num
    have hx_34 : x * x ^ (-(1 / 4 : ℝ)) = x ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_one_add' hx.1.le (by norm_num)]; norm_num
    have hsq_le : Real.log x * Real.log x ≤ 16 * (x ^ (-(1 / 4 : ℝ))) ^ 2 := by
      have hsq' : (-Real.log x) ^ 2 ≤ (4 * x ^ (-(1 / 4 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      nlinarith
    have hm1 : x * (Real.log x * Real.log x) ≤ 16 * x ^ (1 / 2 : ℝ) := by
      calc x * (Real.log x * Real.log x) ≤ x * (16 * (x ^ (-(1 / 4 : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le hx.1.le
        _ = 16 * (x * (x ^ (-(1 / 4 : ℝ))) ^ 2) := by ring
        _ = 16 * x ^ (1 / 2 : ℝ) := by rw [hx_half]
    have hm2 : x * (-2 * Real.log x) ≤ 8 * x ^ (3 / 4 : ℝ) := by
      calc x * (-2 * Real.log x) = 2 * (x * (-Real.log x)) := by ring
        _ ≤ 2 * (x * (4 * x ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hx.1.le) (by norm_num)
        _ = 8 * (x * x ^ (-(1 / 4 : ℝ))) := by ring
        _ = 8 * x ^ (3 / 4 : ℝ) := by rw [hx_34]
    linarith

private lemma integrableOn_sq_neg_log_Ioo_and_eq :
    IntegrableOn (fun y : ℝ => (-Real.log y) ^ 2) (Ioo 0 1) volume ∧
      ∫ y in Ioo (0 : ℝ) 1, (-Real.log y) ^ 2 = 2 := by
  let F : ℝ → ℝ := fun x => x * (Real.log x * Real.log x - 2 * Real.log x + 2)
  have hI_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ y in Ioc ε 1, (-Real.log y) ^ 2 = 2 - F ε := by
    intro ε hε0 hε1
    rw [← intervalIntegral.integral_of_le hε1.le]
    have hcont : ContinuousOn (fun y : ℝ => (-Real.log y) ^ 2) (uIcc ε 1) := by
      rw [uIcc_of_le hε1.le]
      intro y hy
      exact ((Real.continuousAt_log (lt_of_lt_of_le hε0 hy.1).ne').neg.pow 2).continuousWithinAt
    have hd : ∀ x ∈ uIcc ε 1, HasDerivAt F ((-Real.log x) ^ 2) x := by
      rw [uIcc_of_le hε1.le]
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hε0 hx.1
      have hlog : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
      have hlog2 : HasDerivAt (fun t : ℝ => Real.log t * Real.log t) (2 * Real.log x * x⁻¹) x :=
        (hlog.mul hlog).congr_deriv (by ring)
      have hinner : HasDerivAt (fun t : ℝ => Real.log t * Real.log t - 2 * Real.log t + 2)
          (2 * Real.log x * x⁻¹ - 2 * x⁻¹) x := by
        simpa using (hlog2.sub (hlog.const_mul 2)).add_const 2
      have hmul := (hasDerivAt_id x).mul hinner
      refine hmul.congr_deriv ?_
      have hx0 : x ≠ 0 := hxpos.ne'
      have hcancel : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
      calc 1 * (Real.log x * Real.log x - 2 * Real.log x + 2) +
              x * (2 * Real.log x * x⁻¹ - 2 * x⁻¹)
          = (Real.log x * Real.log x - 2 * Real.log x + 2) +
              (2 * Real.log x - 2) * (x * x⁻¹) := by ring
        _ = (-Real.log x) ^ 2 := by rw [hcancel]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp [F]
  set seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n => by positivity
  have hseq_lt1 : ∀ n, seq n < 1 := fun n => by
    simp only [seq]; rw [div_lt_one (by positivity)]; linarith
  have hseq_tend : Tendsto seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_two (Eventually.of_forall hseq_pos)
  have hmono_sets : Monotone (fun n => Ioo (seq n) 1) := by
    intro m n hmn y hy
    refine ⟨lt_of_le_of_lt ?_ hy.1, hy.2⟩
    simp only [seq]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have hmeas_fn : Measurable (fun y : ℝ => ENNReal.ofReal ((-Real.log y) ^ 2)) :=
    ((Real.measurable_log.neg).pow_const 2).ennreal_ofReal
  have hsup_fn : (Ioo (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal ((-Real.log y) ^ 2)) =
      fun y => ⨆ n : ℕ, (Ioo (seq n) 1).indicator (fun y => ENNReal.ofReal ((-Real.log y) ^ 2)) y := by
    funext y
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hy.1
      have hlt : seq n₀ < y := by
        have hle : seq n₀ ≤ 1 / ((n₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hle.trans_lt hn₀
      refine le_antisymm ?_ ?_
      · exact le_iSup_of_le n₀ (by rw [indicator_of_mem (show y ∈ Ioo (seq n₀) 1 from ⟨hlt, hy.2⟩)])
      · refine iSup_le fun n => ?_
        by_cases hyn : y ∈ Ioo (seq n) 1
        · rw [indicator_of_mem hyn]
        · rw [indicator_of_notMem hyn]; exact bot_le
    · rw [indicator_of_notMem hy]
      symm
      refine le_antisymm (iSup_le fun n => ?_) bot_le
      have hnyn : y ∉ Ioo (seq n) 1 := fun h => hy ⟨(hseq_pos n).trans h.1, h.2⟩
      rw [indicator_of_notMem hnyn]
  have hmono_ind : Monotone (fun n : ℕ =>
      (Ioo (seq n) 1).indicator (fun y => ENNReal.ofReal ((-Real.log y) ^ 2))) := by
    intro m n hmn y
    dsimp only
    by_cases hym : y ∈ Ioo (seq m) 1
    · rw [indicator_of_mem hym, indicator_of_mem (hmono_sets hmn hym)]
    · rw [indicator_of_notMem hym]; exact bot_le
  have hlint_eq : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log y) ^ 2) = ENNReal.ofReal 2 := by
    have hsup : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log y) ^ 2) =
        ⨆ n : ℕ, ∫⁻ y in Ioo (seq n) 1, ENNReal.ofReal ((-Real.log y) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioo, hsup_fn,
        lintegral_iSup (fun n => hmeas_fn.indicator measurableSet_Ioo) hmono_ind]
      congr 1; funext n; exact lintegral_indicator measurableSet_Ioo _
    rw [hsup]
    have hterm : ∀ n : ℕ,
        ∫⁻ y in Ioo (seq n) 1, ENNReal.ofReal ((-Real.log y) ^ 2) = ENNReal.ofReal (2 - F (seq n)) := by
      intro n
      have hcont : ContinuousOn (fun y : ℝ => (-Real.log y) ^ 2) (Icc (seq n) 1) := by
        intro y hy
        exact ((Real.continuousAt_log (lt_of_lt_of_le (hseq_pos n) hy.1).ne').neg.pow 2).continuousWithinAt
      have hint_n : IntegrableOn (fun y : ℝ => (-Real.log y) ^ 2) (Ioc (seq n) 1) volume :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ => sq_nonneg _),
        hI_eps (seq n) (hseq_pos n) (hseq_lt1 n)]
    simp_rw [hterm]
    have htend_e : Tendsto (fun n : ℕ => ENNReal.ofReal (2 - F (seq n))) atTop (𝓝 (ENNReal.ofReal 2)) := by
      have hsub : Tendsto (fun n : ℕ => 2 - F (seq n)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_x_mul_sq_log_zero.comp hseq_tend)
      rw [sub_zero] at hsub
      exact (ENNReal.continuous_ofReal.tendsto 2).comp hsub
    have hmono_e : Monotone (fun n : ℕ => ENNReal.ofReal (2 - F (seq n))) := by
      intro m n hmn
      dsimp only
      rw [← hterm m, ← hterm n]
      exact lintegral_mono_set (hmono_sets hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_e) htend_e
  have hmeas : Measurable (fun y : ℝ => (-Real.log y) ^ 2) :=
    (Real.measurable_log.neg).pow_const 2
  have hint_sq : IntegrableOn (fun y : ℝ => (-Real.log y) ^ 2) (Ioo 0 1) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖(-Real.log y) ^ 2‖ = ENNReal.ofReal 2 := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hlint_eq
    rw [hcongr]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_sq, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hmeas.aestronglyMeasurable, hlint_eq, ENNReal.toReal_ofReal (by norm_num)]

private lemma integrableOn_neg_log_Ioo :
    IntegrableOn (fun y : ℝ => -Real.log y) (Ioo 0 1) volume := by
  have hdom : IntegrableOn (fun y : ℝ => (1 : ℝ) + (-Real.log y) ^ 2) (Ioo 0 1) volume :=
    (integrableOn_const (by simp)).add integrableOn_sq_neg_log_Ioo_and_eq.1
  refine Integrable.mono' hdom (Real.measurable_log.neg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hnn : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)
  rw [Real.norm_of_nonneg hnn]
  nlinarith [sq_nonneg (-Real.log y - 1)]

private lemma integral_neg_log_Ioo :
    ∫ y in Ioo (0 : ℝ) 1, -Real.log y = 1 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, integral_log]
  simp

private lemma chebyshev_Ioo {f g w : ℝ → ℝ}
    (hw_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ w x)
    (hfg : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ (f x - f y) * (g x - g y))
    (hw_int : IntegrableOn w (Ioo 0 1) volume)
    (hfw_int : IntegrableOn (fun x => f x * w x) (Ioo 0 1) volume)
    (hgw_int : IntegrableOn (fun x => g x * w x) (Ioo 0 1) volume)
    (hfgw_int : IntegrableOn (fun x => f x * g x * w x) (Ioo 0 1) volume) :
    (∫ x in Ioo (0 : ℝ) 1, f x * w x) * (∫ y in Ioo (0 : ℝ) 1, g y * w y) ≤
      (∫ x in Ioo (0 : ℝ) 1, w x) * (∫ x in Ioo (0 : ℝ) 1, f x * g x * w x) := by
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F1 : ℝ × ℝ → ℝ := fun p => (f p.1 * g p.1 * w p.1) * w p.2
  let F2 : ℝ × ℝ → ℝ := fun p => (f p.1 * w p.1) * (g p.2 * w p.2)
  let F3 : ℝ × ℝ → ℝ := fun p => (g p.1 * w p.1) * (f p.2 * w p.2)
  let F4 : ℝ × ℝ → ℝ := fun p => w p.1 * (f p.2 * g p.2 * w p.2)
  have h1 : Integrable F1 (μ.prod μ) := Integrable.mul_prod hfgw_int hw_int
  have h2 : Integrable F2 (μ.prod μ) := Integrable.mul_prod hfw_int hgw_int
  have h3 : Integrable F3 (μ.prod μ) := Integrable.mul_prod hgw_int hfw_int
  have h4 : Integrable F4 (μ.prod μ) := Integrable.mul_prod hw_int hfgw_int
  have hnn : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ F1 p - F2 p - F3 p + F4 p := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    have hprod : 0 ≤ (f p.1 - f p.2) * (g p.1 - g p.2) * (w p.1 * w p.2) :=
      mul_nonneg (hfg p.1 hp1 p.2 hp2) (mul_nonneg (hw_nn p.1 hp1) (hw_nn p.2 hp2))
    simp only [F1, F2, F3, F4]; linarith
  have hint_nn : 0 ≤ ∫ p : ℝ × ℝ, (F1 p - F2 p - F3 p + F4 p) ∂(μ.prod μ) :=
    integral_nonneg_of_ae hnn
  have h12 : Integrable (fun p : ℝ × ℝ => F1 p - F2 p) (μ.prod μ) := h1.sub h2
  have h123 : Integrable (fun p : ℝ × ℝ => F1 p - F2 p - F3 p) (μ.prod μ) := h12.sub h3
  have hsplit : ∫ p : ℝ × ℝ, (F1 p - F2 p - F3 p + F4 p) ∂(μ.prod μ) =
      (∫ p, F1 p ∂(μ.prod μ)) - (∫ p, F2 p ∂(μ.prod μ)) -
        (∫ p, F3 p ∂(μ.prod μ)) + (∫ p, F4 p ∂(μ.prod μ)) := by
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]
  rw [hsplit] at hint_nn
  have hI1 : ∫ p, F1 p ∂(μ.prod μ) = (∫ x, f x * g x * w x ∂μ) * (∫ y, w y ∂μ) := by
    dsimp only [F1]; exact integral_prod_mul (fun x => f x * g x * w x) w
  have hI2 : ∫ p, F2 p ∂(μ.prod μ) = (∫ x, f x * w x ∂μ) * (∫ y, g y * w y ∂μ) := by
    dsimp only [F2]; exact integral_prod_mul (fun x => f x * w x) (fun y => g y * w y)
  have hI3 : ∫ p, F3 p ∂(μ.prod μ) = (∫ x, g x * w x ∂μ) * (∫ y, f y * w y ∂μ) := by
    dsimp only [F3]; exact integral_prod_mul (fun x => g x * w x) (fun y => f y * w y)
  have hI4 : ∫ p, F4 p ∂(μ.prod μ) = (∫ x, w x ∂μ) * (∫ y, f y * g y * w y ∂μ) := by
    dsimp only [F4]; exact integral_prod_mul w (fun y => f y * g y * w y)
  rw [hI1, hI2, hI3, hI4] at hint_nn
  linarith

private lemma chebyshev_star_bounds {a b : ℝ → ℝ} {M : ℝ}
    (ha_nn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ a y) (hb_nn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ b y)
    (ha_le : ∀ y ∈ Ioo (0 : ℝ) 1, a y ≤ M) (hb_le : ∀ y ∈ Ioo (0 : ℝ) 1, b y ≤ M)
    (ha_anti : AntitoneOn a (Ioo 0 1)) (hb_anti : AntitoneOn b (Ioo 0 1))
    (ha_star : MonotoneOn (fun y => a y / (-Real.log y)) (Ioo 0 1))
    (hb_star : MonotoneOn (fun y => b y / (-Real.log y)) (Ioo 0 1)) :
    (∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y) ≤
        ∫ y in Ioo (0 : ℝ) 1, a y * b y ∧
      ∫ y in Ioo (0 : ℝ) 1, a y * b y ≤
        2 * ((∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y)) := by
  have hM : 0 ≤ M := by
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    exact (ha_nn _ hhalf).trans (ha_le _ hhalf)
  have ha_m : AEStronglyMeasurable a (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_antitoneOn_Ioo ha_nn ha_le ha_anti
  have hb_m : AEStronglyMeasurable b (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_antitoneOn_Ioo hb_nn hb_le hb_anti
  have ha_int : IntegrableOn a (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ => M) (integrableOn_const (by simp)) ha_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (ha_nn y hy)]; exact ha_le y hy
  have hb_int : IntegrableOn b (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ => M) (integrableOn_const (by simp)) hb_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (hb_nn y hy)]; exact hb_le y hy
  have hab_int : IntegrableOn (fun y => a y * b y) (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ => M * M) (integrableOn_const (by simp)) (ha_m.mul hb_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (ha_nn y hy) (hb_nn y hy))]
    exact mul_le_mul (ha_le y hy) (hb_le y hy) (hb_nn y hy) hM
  have hlog_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < -Real.log y := fun y hy =>
    neg_pos.mpr (Real.log_neg hy.1 hy.2)
  have hblog_int : IntegrableOn (fun y => b y * (-Real.log y)) (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun y => M * (-Real.log y))
      (integrableOn_neg_log_Ioo.const_mul M)
      (hb_m.mul (Real.measurable_log.neg).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hb_nn y hy) (hlog_pos y hy).le)]
    exact mul_le_mul_of_nonneg_right (hb_le y hy) (hlog_pos y hy).le
  have hw1 : ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have hlow : (∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y) ≤
      ∫ y in Ioo (0 : ℝ) 1, a y * b y := by
    have hc := chebyshev_Ioo (f := a) (g := b) (w := fun _ => 1)
      (fun _ _ => zero_le_one)
      (fun x hx y hy => by
        rcases le_total x y with hxy | hyx
        · have h1 := ha_anti hx hy hxy; have h2 := hb_anti hx hy hxy; nlinarith
        · have h1 := ha_anti hy hx hyx; have h2 := hb_anti hy hx hyx; nlinarith)
      (integrableOn_const (by simp))
      (by simpa using ha_int) (by simpa using hb_int) (by simpa using hab_int)
    simpa [hw1] using hc
  have hstep2a : ∫ y in Ioo (0 : ℝ) 1, a y * b y ≤
      (∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y * (-Real.log y)) := by
    have hfw_eq : EqOn (fun y => (a y / (-Real.log y)) * (-Real.log y)) a (Ioo 0 1) :=
      fun y hy => div_mul_cancel₀ (a y) (hlog_pos y hy).ne'
    have hfgw_eq : EqOn (fun y => (a y / (-Real.log y)) * (-b y) * (-Real.log y))
        (fun y => -(a y * b y)) (Ioo 0 1) := fun y hy => by
      have hne : -Real.log y ≠ 0 := (hlog_pos y hy).ne'
      calc (a y / (-Real.log y)) * (-b y) * (-Real.log y)
          = -((a y / (-Real.log y)) * (-Real.log y) * b y) := by ring
        _ = -(a y * b y) := by rw [div_mul_cancel₀ _ hne]
    have hc := chebyshev_Ioo (f := fun y => a y / (-Real.log y)) (g := fun y => -b y)
      (w := fun y => -Real.log y)
      (fun y hy => (hlog_pos y hy).le)
      (fun x hx y hy => by
        rcases le_total x y with hxy | hyx
        · have h1 := ha_star hx hy hxy; have h2 := hb_anti hx hy hxy; nlinarith
        · have h1 := ha_star hy hx hyx; have h2 := hb_anti hy hx hyx; nlinarith)
      integrableOn_neg_log_Ioo
      (ha_int.congr_fun hfw_eq.symm measurableSet_Ioo)
      (by simpa [neg_mul] using hblog_int.neg)
      (hab_int.neg.congr_fun hfgw_eq.symm measurableSet_Ioo)
    rw [setIntegral_congr_fun measurableSet_Ioo hfw_eq,
      setIntegral_congr_fun measurableSet_Ioo hfgw_eq,
      integral_neg_log_Ioo, one_mul, integral_neg] at hc
    have hneg_g : ∫ y in Ioo (0 : ℝ) 1, (-b y) * (-Real.log y) =
        -(∫ y in Ioo (0 : ℝ) 1, b y * (-Real.log y)) := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [hneg_g] at hc
    linarith
  have hstep2b : ∫ y in Ioo (0 : ℝ) 1, b y * (-Real.log y) ≤
      2 * ∫ y in Ioo (0 : ℝ) 1, b y := by
    have hsq := integrableOn_sq_neg_log_Ioo_and_eq
    have hfw_eq : EqOn (fun y => (b y / (-Real.log y)) * (-Real.log y)) b (Ioo 0 1) :=
      fun y hy => div_mul_cancel₀ (b y) (hlog_pos y hy).ne'
    have hgw_eq : EqOn (fun y => Real.log y * (-Real.log y))
        (fun y => -((-Real.log y) ^ 2)) (Ioo 0 1) := fun y _ => by ring
    have hfgw_eq : EqOn (fun y => (b y / (-Real.log y)) * Real.log y * (-Real.log y))
        (fun y => -(b y * (-Real.log y))) (Ioo 0 1) := fun y hy => by
      have hne : -Real.log y ≠ 0 := (hlog_pos y hy).ne'
      calc (b y / (-Real.log y)) * Real.log y * (-Real.log y)
          = -((b y / (-Real.log y)) * (-Real.log y) * (-Real.log y)) := by ring
        _ = -(b y * (-Real.log y)) := by rw [div_mul_cancel₀ _ hne]
    have hc := chebyshev_Ioo (f := fun y => b y / (-Real.log y)) (g := Real.log)
      (w := fun y => -Real.log y)
      (fun y hy => (hlog_pos y hy).le)
      (fun x hx y hy => by
        rcases le_total x y with hxy | hyx
        · have h1 := hb_star hx hy hxy
          have h2 : Real.log x ≤ Real.log y := Real.log_le_log hx.1 hxy
          nlinarith
        · have h1 := hb_star hy hx hyx
          have h2 : Real.log y ≤ Real.log x := Real.log_le_log hy.1 hyx
          nlinarith)
      integrableOn_neg_log_Ioo
      (hb_int.congr_fun hfw_eq.symm measurableSet_Ioo)
      (hsq.1.neg.congr_fun hgw_eq.symm measurableSet_Ioo)
      (hblog_int.neg.congr_fun hfgw_eq.symm measurableSet_Ioo)
    rw [setIntegral_congr_fun measurableSet_Ioo hfw_eq,
      setIntegral_congr_fun measurableSet_Ioo hgw_eq,
      setIntegral_congr_fun measurableSet_Ioo hfgw_eq,
      integral_neg_log_Ioo, one_mul, integral_neg, integral_neg, hsq.2] at hc
    linarith
  refine ⟨hlow, ?_⟩
  have hIa_nn : 0 ≤ ∫ y in Ioo (0 : ℝ) 1, a y :=
    setIntegral_nonneg measurableSet_Ioo ha_nn
  calc ∫ y in Ioo (0 : ℝ) 1, a y * b y
      ≤ (∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y * (-Real.log y)) := hstep2a
    _ ≤ (∫ y in Ioo (0 : ℝ) 1, a y) * (2 * ∫ y in Ioo (0 : ℝ) 1, b y) :=
        mul_le_mul_of_nonneg_left hstep2b hIa_nn
    _ = 2 * ((∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y)) := by ring

/-! ### Part 4: Triangle volume, coordinate splittings, and main theorem for closed corners -/

private lemma volume_open_triangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.real {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / a + p.2 / b < 1} = (1 / 2) * a * b := by
  set T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / a + p.2 / b < 1}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter <|
      (measurableSet_lt measurable_const measurable_snd).inter <|
        measurableSet_lt
          ((measurable_fst.div_const a).add (measurable_snd.div_const b))
          measurable_const
  have hT_vol : volume T = ∫⁻ t : ℝ, volume {s : ℝ | (t, s) ∈ T} :=
    Measure.prod_apply hT_meas
  have hslice : ∀ t : ℝ, volume {s : ℝ | (t, s) ∈ T} =
      if t ∈ Ioo 0 a then ENNReal.ofReal ((1 - t / a) * b) else 0 := by
    intro t
    by_cases ht : t ∈ Ioo 0 a
    · rw [if_pos ht]
      have hset : {s : ℝ | (t, s) ∈ T} = Ioo 0 ((1 - t / a) * b) := by
        ext s; simp only [T, mem_ofPred_eq, mem_Ioo, ht.1, true_and]
        constructor
        · rintro ⟨hs0, hlt⟩
          refine ⟨hs0, ?_⟩
          have : s / b < 1 - t / a := by linarith
          exact (div_lt_iff₀ hb).mp this
        · rintro ⟨hs0, hlt⟩
          refine ⟨hs0, ?_⟩
          have : s / b < 1 - t / a := (div_lt_iff₀ hb).mpr hlt
          linarith
      rw [hset, Real.volume_Ioo, sub_zero]
    · rw [if_neg ht]
      have hemp : {s : ℝ | (t, s) ∈ T} = ∅ := by
        ext s; simp only [T, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro ht0 hs0
        have hta : a ≤ t := by by_contra hlt; push Not at hlt; exact ht ⟨ht0, hlt⟩
        have h1 : 1 ≤ t / a := (one_le_div ha).mpr hta
        have h2 : 0 ≤ s / b := div_nonneg hs0.le hb.le
        linarith
      rw [hemp, measure_empty]
  simp_rw [hslice] at hT_vol
  have hlint : ∫⁻ t : ℝ, (if t ∈ Ioo 0 a then ENNReal.ofReal ((1 - t / a) * b) else 0) =
      ∫⁻ t in Ioo 0 a, ENNReal.ofReal ((1 - t / a) * b) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; funext t; by_cases ht : t ∈ Ioo 0 a <;> simp [ht]
  rw [hlint] at hT_vol
  have hint : IntegrableOn (fun t : ℝ => (1 - t / a) * b) (Ioo 0 a) volume := by
    have hcont : Continuous (fun t : ℝ => (1 - t / a) * b) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : ∀ t ∈ Ioo 0 a, 0 ≤ (1 - t / a) * b := fun t ht =>
    mul_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr ht.2.le)) hb.le
  have hcal : ∫ t in Ioo 0 a, (1 - t / a) * b = (1 / 2) * a * b := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
    have hd : ∀ t ∈ uIcc 0 a, HasDerivAt (fun x => (x - x ^ 2 / (2 * a)) * b)
        ((1 - t / a) * b) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * a)) (1 - 2 * t / (2 * a)) t :=
        (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const (2 * a)).congr_deriv (by ring))
      refine (h1.mul_const b).congr_deriv ?_
      have ha0 : a ≠ 0 := ha.ne'
      field_simp [ha0]
    have hcont : Continuous (fun x : ℝ => (1 - x / a) * b) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 a)]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]; ring
  rw [Measure.real, hT_vol,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
    hcal, ENNReal.toReal_ofReal (by positivity)]

private def insertIJ {d : ℕ} (i j : Fin d) (t s : ℝ)
    (z : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) : Fin d → ℝ :=
  fun k =>
    if hki : k = i then t
    else if hkj : k = j then s
    else z ⟨k, by simp [hki, hkj]⟩

private lemma insertIJ_i {d : ℕ} {i j : Fin d} (t s : ℝ)
    (z : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) :
    insertIJ i j t s z i = t := by
  simp [insertIJ]

private lemma insertIJ_j {d : ℕ} {i j : Fin d} (hij : i ≠ j) (t s : ℝ)
    (z : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) :
    insertIJ i j t s z j = s := by
  simp [insertIJ, hij.symm]

private lemma insertIJ_other {d : ℕ} {i j : Fin d} (t s : ℝ)
    (z : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ)
    (k : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))}) :
    insertIJ i j t s z k.1 = z k := by
  have hk := k.2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [insertIJ, hk.1, hk.2]

private lemma insertIJ_lin {d : ℕ} {i j : Fin d} (hij : i ≠ j) (lam t₁ t₂ s₁ s₂ : ℝ)
    (z₁ z₂ : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) :
    lam • insertIJ i j t₁ s₁ z₁ + (1 - lam) • insertIJ i j t₂ s₂ z₂ =
      insertIJ i j (lam * t₁ + (1 - lam) * t₂) (lam * s₁ + (1 - lam) * s₂)
        (lam • z₁ + (1 - lam) • z₂) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [insertIJ_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · by_cases hkj : k = j
    · subst hkj; simp [insertIJ_j hij, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have hk : k ∉ ({i, j} : Finset (Fin d)) := by simp [hki, hkj]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        insertIJ_other t₁ s₁ z₁ ⟨k, hk⟩, insertIJ_other t₂ s₂ z₂ ⟨k, hk⟩,
        insertIJ_other _ _ _ ⟨k, hk⟩]

private lemma insertIJ_zero_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (z : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) :
    insertIJ i j 0 0 z = fillZeros {i, j} z := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [insertIJ_i, fillZeros]
  · by_cases hkj : k = j
    · subst hkj; simp [insertIJ_j hij, fillZeros]
    · have hk : k ∉ ({i, j} : Finset (Fin d)) := by simp [hki, hkj]
      simp [fillZeros, hk, insertIJ_other 0 0 z ⟨k, hk⟩]

private lemma measurable_insertIJ {d : ℕ} (i j : Fin d) :
    Measurable (fun p : (ℝ × ℝ) × ({k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) =>
      insertIJ i j p.1.1 p.1.2 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  simp only [insertIJ]
  split_ifs
  · exact measurable_fst.comp measurable_fst
  · exact measurable_snd.comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

private lemma volume_eq_lintegral_insertIJ {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {C : Set (Fin d → ℝ)} (hC_meas : MeasurableSet C) :
    volume C = ∫⁻ p : ℝ × ℝ, volume {z | insertIJ i j p.1 p.2 z ∈ C} := by
  let p_ij : Fin d → Prop := fun k => k = i ∨ k = j
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p_ij
  let e_two : Fin 2 ≃ Subtype p_ij :=
    { toFun := fun a => if a = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      invFun := fun k => if k.1 = i then 0 else 1
      left_inv := fun a => by fin_cases a <;> simp [hij.symm]
      right_inv := fun k => by
        ext
        by_cases hki : k.1 = i
        · simp [hki]
        · have hkj : k.1 = j := k.2.resolve_left hki
          simp [hkj, hij.symm] }
  let e_rem : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} ≃ {k : Fin d // ¬p_ij k} :=
    { toFun := fun k => ⟨k.1, by simpa [p_ij] using k.2⟩
      invFun := fun k => ⟨k.1, by simpa [p_ij] using k.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e_pair : (Subtype p_ij → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : Subtype p_ij => ℝ) e_two).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
  let e_rest : ({k : Fin d // ¬p_ij k} → ℝ) ≃ᵐ
      ({k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin d // ¬p_ij k} => ℝ) e_rem).symm
  let e_full : (Fin d → ℝ) ≃ᵐ (ℝ × ℝ) × ({k : Fin d // k ∉ ({i, j} : Finset (Fin d))} → ℝ) :=
    e_split.trans (e_pair.prodCongr e_rest)
  have he_pair_mp : MeasurePreserving e_pair volume (volume.prod volume) := by
    have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Subtype p_ij => ℝ) e_two).symm
    have h2 := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    rw [Measure.volume_eq_prod] at h2
    exact h1.trans h2
  have he_rest_mp : MeasurePreserving e_rest volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : {k : Fin d // ¬p_ij k} => ℝ) e_rem).symm
  have he_full_mp : MeasurePreserving e_full volume ((volume.prod volume).prod volume) := by
    have hsp := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p_ij
    rw [Measure.volume_eq_prod] at hsp
    exact hsp.trans (he_pair_mp.prod he_rest_mp)
  have he_symm_eq : ∀ (p : ℝ × ℝ) z, e_full.symm (p, z) = insertIJ i j p.1 p.2 z := by
    intro p z
    apply e_full.injective
    rw [e_full.apply_symm_apply]
    ext
    · exact (insertIJ_i (i := i) (j := j) p.1 p.2 z).symm
    · exact (insertIJ_j hij p.1 p.2 z).symm
    · rename_i k; exact (insertIJ_other p.1 p.2 z k).symm
  have hpre_meas : MeasurableSet (e_full.symm ⁻¹' C) := hC_meas.preimage e_full.symm.measurable
  rw [← he_full_mp.symm.measure_preimage hC_meas.nullMeasurableSet, Measure.prod_apply hpre_meas]
  refine lintegral_congr fun p => ?_
  congr 1; ext z; simp only [mem_preimage, he_symm_eq]; exact Iff.rfl

private lemma volume_preserving_piUnique_real {ι : Type*} [Fintype ι] [Unique ι] :
    MeasurePreserving (MeasurableEquiv.piUnique (fun _ : ι => ℝ)) volume volume := by
  convert volume_preserving_piUnique (fun _ : ι => ℝ)

private lemma volume_coordSection_eq_lintegral {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {C : Set (Fin d → ℝ)} (hC_closed : IsClosed C) :
    volume (coordSection {i} C) = ∫⁻ s : ℝ, volume {z | insertIJ i j 0 s z ∈ C} ∧
      volume (coordSection {j} C) = ∫⁻ t : ℝ, volume {z | insertIJ i j t 0 z ∈ C} := by
  have hsingle : ∀ (a b : Fin d) (hab : a ≠ b),
      volume (coordSection {a} C) = ∫⁻ r : ℝ,
        volume {z : {k : Fin d // k ∉ ({a, b} : Finset (Fin d))} → ℝ | insertIJ a b 0 r z ∈ C} := by
    intro a b hab
    let Eab := {k : Fin d // k ∉ ({a, b} : Finset (Fin d))} → ℝ
    let p_b : {k : Fin d // k ∉ ({a} : Finset (Fin d))} → Prop := fun k => k.1 = b
    let e1 := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : {k : Fin d // k ∉ ({a} : Finset (Fin d))} => ℝ) p_b
    let instUniq : Unique {k : {k : Fin d // k ∉ ({a} : Finset (Fin d))} // p_b k} :=
      { default := ⟨⟨b, by simp [hab.symm]⟩, rfl⟩
        uniq := fun x => Subtype.ext (Subtype.ext x.2) }
    let e2 : {k : Fin d // k ∉ ({a, b} : Finset (Fin d))} ≃
        {k : {k : Fin d // k ∉ ({a} : Finset (Fin d))} // ¬p_b k} :=
      { toFun := fun k => ⟨⟨k.1, by
            have hk := k.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simpa using hk.1⟩, by
            have hk := k.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact hk.2⟩
        invFun := fun k => ⟨k.1.1, by
          have h1 := k.1.2; have h2 := k.2
          simp only [Finset.mem_singleton] at h1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h1, h2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_a : ({k : Fin d // k ∉ ({a} : Finset (Fin d))} → ℝ) ≃ᵐ ℝ × Eab :=
      e1.trans ((@MeasurableEquiv.piUnique _ _ _ instUniq).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2).symm)
    have he_a_mp : MeasurePreserving e_a volume (volume.prod volume) := by
      have hsp := volume_preserving_piEquivPiSubtypeProd
        (fun _ : {k : Fin d // k ∉ ({a} : Finset (Fin d))} => ℝ) p_b
      rw [Measure.volume_eq_prod] at hsp
      exact hsp.trans ((@volume_preserving_piUnique_real _ _ instUniq).prod
        (volume_measurePreserving_piCongrLeft _ e2).symm)
    have hfill : ∀ r (z : Eab), fillZeros {a} (e_a.symm (r, z)) = insertIJ a b 0 r z := by
      intro r z
      have he_eq : e_a.symm (r, z) =
          fun k : {k : Fin d // k ∉ ({a} : Finset (Fin d))} => insertIJ a b 0 r z k.1 := by
        apply e_a.injective
        rw [e_a.apply_symm_apply]
        ext
        · exact (insertIJ_j hab 0 r z).symm
        · rename_i k; exact (insertIJ_other 0 r z k).symm
      rw [he_eq]
      ext k
      by_cases hka : k = a
      · subst hka; simp [fillZeros, insertIJ_i]
      · have hkn : k ∉ ({a} : Finset (Fin d)) := by simp [hka]
        simp [fillZeros, hkn]
    have hCa_meas : MeasurableSet (coordSection {a} C) := by
      have hcont : Continuous (fillZeros ({a} : Finset (Fin d))) := by
        refine continuous_pi fun k => ?_
        simp only [fillZeros]
        split_ifs
        · exact continuous_const
        · exact continuous_apply _
      exact (hC_closed.preimage hcont).measurableSet
    have hpre : MeasurableSet (e_a.symm ⁻¹' coordSection {a} C) :=
      hCa_meas.preimage e_a.symm.measurable
    rw [← he_a_mp.symm.measure_preimage hCa_meas.nullMeasurableSet, Measure.prod_apply hpre]
    refine lintegral_congr fun r => ?_
    congr 1; ext z
    change fillZeros {a} (e_a.symm (r, z)) ∈ C ↔ insertIJ a b 0 r z ∈ C
    rw [hfill]
  refine ⟨hsingle i j hij, ?_⟩
  rw [hsingle j i hij.symm]
  let e_swap : {k : Fin d // k ∉ ({i, j} : Finset (Fin d))} ≃
      {k : Fin d // k ∉ ({j, i} : Finset (Fin d))} :=
    { toFun := fun k => ⟨k.1, by simpa [Finset.pair_comm] using k.2⟩
      invFun := fun k => ⟨k.1, by simpa [Finset.pair_comm] using k.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : {k : Fin d // k ∉ ({j, i} : Finset (Fin d))} => ℝ) e_swap
  have hmp : MeasurePreserving eqv volume volume :=
    volume_measurePreserving_piCongrLeft _ e_swap
  refine lintegral_congr fun t => ?_
  have hset_meas : MeasurableSet
      {z : {k : Fin d // k ∉ ({j, i} : Finset (Fin d))} → ℝ | insertIJ j i 0 t z ∈ C} := by
    have hm : Measurable (fun z : {k : Fin d // k ∉ ({j, i} : Finset (Fin d))} → ℝ =>
        insertIJ j i 0 t z) :=
      (measurable_insertIJ j i).comp
        ((measurable_const : Measurable fun _ => ((0 : ℝ), t)).prodMk measurable_id)
    exact hC_closed.measurableSet.preimage hm
  rw [← hmp.measure_preimage hset_meas.nullMeasurableSet]
  congr 1; ext z
  have hpt : insertIJ j i 0 t (eqv z) = insertIJ i j t 0 z := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [insertIJ_i, insertIJ_j hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [insertIJ_j hij, insertIJ_i]
      · have hk1 : k ∉ ({i, j} : Finset (Fin d)) := by simp [hki, hkj]
        have hk2 : k ∉ ({j, i} : Finset (Fin d)) := by simp [hki, hkj]
        rw [insertIJ_other 0 t (eqv z) ⟨k, hk2⟩, insertIJ_other t 0 z ⟨k, hk1⟩]
        simp [eqv, e_swap, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp [hpt]

private lemma star_shaped_of_logconc {u : ℝ → ℝ}
    (hu0 : u 0 = 1) (hu_anti : AntitoneOn u (Ici 0))
    (hu_lc : ∀ {lam t}, 0 < lam → lam < 1 → u t ^ lam * u 0 ^ (1 - lam) ≤ u (lam * t))
    (ha_fin : ∀ y ∈ Ioo (0 : ℝ) 1, (volume.restrict (Ici (0 : ℝ))) {t | y < u t} ≠ ⊤) :
    MonotoneOn (fun y => (volume.restrict (Ici (0 : ℝ))).real {t | y < u t} / (-Real.log y)) (Ioo 0 1) := by
  set μ₁ := volume.restrict (Ici (0 : ℝ))
  set a : ℝ → ℝ := fun y => μ₁.real {t | y < u t}
  have hu_gt : ∀ {y t : ℝ}, y ∈ Ioo 0 1 → 0 ≤ t → t < a y → y < u t := by
    intro y t _ ht0 hta
    by_contra hle; push Not at hle
    have hsub : {r : ℝ | y < u r} ∩ Ici 0 ⊆ Icc 0 t := by
      rintro r ⟨hr, hr0⟩
      simp only [mem_ofPred_eq] at hr
      refine ⟨hr0, ?_⟩
      by_contra htr; push Not at htr
      have := hu_anti ht0 hr0 htr.le
      linarith
    have hm : μ₁ {r | y < u r} ≤ ENNReal.ofReal t := by
      rw [Measure.restrict_apply' measurableSet_Ici]
      calc volume ({r | y < u r} ∩ Ici 0) ≤ volume (Icc 0 t) := measure_mono hsub
        _ = ENNReal.ofReal t := by rw [Real.volume_Icc, sub_zero]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal ht0] at htr
    exact not_lt_of_ge htr hta
  intro x hx y hy hxy
  have hlx : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  have hly : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy.1 hy.2)
  rw [div_le_div_iff₀ hlx hly]
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  set lam : ℝ := (-Real.log y) / (-Real.log x)
  have hlam0 : 0 < lam := div_pos hly hlx
  have hlam1 : lam < 1 := by
    rw [div_lt_one hlx]
    exact neg_lt_neg (Real.log_lt_log hx.1 hlt)
  have hsub : Ico 0 (lam * a x) ⊆ {r : ℝ | y < u r} ∩ Ici 0 := by
    rintro r ⟨hr0, hrl⟩
    refine ⟨?_, hr0⟩
    set t := r / lam
    have ht0 : 0 ≤ t := div_nonneg hr0 hlam0.le
    have hta : t < a x := (div_lt_iff₀ hlam0).mpr (by linarith)
    have hut : x < u t := hu_gt hx ht0 hta
    have hlc := hu_lc hlam0 hlam1 (t := t)
    have hrt : lam * t = r := mul_div_cancel₀ r hlam0.ne'
    rw [hu0, Real.one_rpow, mul_one, hrt] at hlc
    have hpow : x ^ lam = y := by
      rw [Real.rpow_def_of_pos hx.1]
      have hlx0 : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
      have hmul : Real.log x * lam = Real.log y := by
        simp only [lam]; field_simp [hlx0]
      rw [hmul, Real.exp_log hy.1]
    calc y = x ^ lam := hpow.symm
      _ < u t ^ lam := Real.rpow_lt_rpow hx.1.le hut hlam0
      _ ≤ u r := hlc
  have hm : ENNReal.ofReal (lam * a x) ≤ μ₁ {r | y < u r} := by
    rw [Measure.restrict_apply' measurableSet_Ici]
    calc ENNReal.ofReal (lam * a x)
        = volume (Ico 0 (lam * a x)) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume ({r | y < u r} ∩ Ici 0) := measure_mono hsub
  have hm' := ENNReal.toReal_mono (ha_fin y hy) hm
  rw [ENNReal.toReal_ofReal (mul_nonneg hlam0.le measureReal_nonneg)] at hm'
  change lam * a x ≤ a y at hm'
  have hmul := (mul_le_mul_iff_of_pos_right hlx).mpr hm'
  have hlx0 : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
  have hcancel : lam * a x * (-Real.log x) = a x * (-Real.log y) := by
    simp only [lam]; field_simp [hlx0]
  linarith

private lemma main_for_closed {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_closed : IsClosed C) (hC : IsCorner C)
    {B : ℝ} (hB_pos : 0 < B) (hB_le : ∀ x ∈ C, ∀ k : Fin d, x k ≤ B)
    (i j : Fin d) (hij : i ≠ j)
    (hsec_pos : ∀ I : Finset (Fin d), 0 < sectionVolume I C)
    (hsec_fin : ∀ I : Finset (Fin d), volume (coordSection I C) < ⊤) :
    let r := (volume C).toReal * sectionVolume {i, j} C /
      (sectionVolume {i} C * sectionVolume {j} C)
    (1 : ℝ) / 2 ≤ r ∧ r ≤ 2 := by
  set Iij : Finset (Fin d) := {i, j}
  set E := {k : Fin d // k ∉ Iij} → ℝ
  set slice : ℝ → ℝ → Set E := fun t s => {z : E | insertIJ i j t s z ∈ C}
  set g : ℝ → ℝ → ℝ := fun t s => volume.real (slice t s)
  have hC_meas : MeasurableSet C := hC_closed.measurableSet
  have hpre_meas : MeasurableSet
      {q : (ℝ × ℝ) × E | insertIJ i j q.1.1 q.1.2 q.2 ∈ C} :=
    hC_meas.preimage (measurable_insertIJ i j)
  have hslice_meas : ∀ t s, MeasurableSet (slice t s) := fun t s =>
    hC_meas.preimage ((measurable_insertIJ i j).comp
      ((measurable_const : Measurable fun _ => (t, s)).prodMk measurable_id))
  have hslice_sub_box : ∀ t s, slice t s ⊆ Set.pi univ (fun _ => Icc (-B) B) := by
    intro t s z hz k _
    have h0 : 0 ≤ insertIJ i j t s z k.1 := hC.2.1 _ hz k.1
    have h1 : insertIJ i j t s z k.1 ≤ B := hB_le _ hz k.1
    rw [insertIJ_other t s z k] at h0 h1
    exact ⟨by linarith, h1⟩
  have hslice_mono : ∀ {t₁ t₂ s₁ s₂}, 0 ≤ t₁ → t₁ ≤ t₂ → 0 ≤ s₁ → s₁ ≤ s₂ →
      slice t₂ s₂ ⊆ slice t₁ s₁ := by
    intro t₁ t₂ s₁ s₂ ht1 ht12 hs1 hs12 z hz
    refine hC.2.2 _ hz (insertIJ i j t₁ s₁ z) (fun k => ?_) (fun k => ?_)
    · by_cases hki : k = i
      · subst hki; rw [insertIJ_i]; exact ht1
      · by_cases hkj : k = j
        · subst hkj; rw [insertIJ_j hij]; exact hs1
        · have hk : k ∉ Iij := by simp [Iij, hki, hkj]
          rw [insertIJ_other t₁ s₁ z ⟨k, hk⟩, ← insertIJ_other t₂ s₂ z ⟨k, hk⟩]
          exact hC.2.1 _ hz k
    · by_cases hki : k = i
      · subst hki; rw [insertIJ_i, insertIJ_i]; exact ht12
      · by_cases hkj : k = j
        · subst hkj; rw [insertIJ_j hij, insertIJ_j hij]; exact hs12
        · have hk : k ∉ Iij := by simp [Iij, hki, hkj]
          rw [insertIJ_other t₁ s₁ z ⟨k, hk⟩, insertIJ_other t₂ s₂ z ⟨k, hk⟩]
  have hslice00_eq : slice 0 0 = coordSection Iij C := by
    ext z; simp only [slice, coordSection, Iij, insertIJ_zero_zero hij]; exact Iff.rfl
  have hg_00 : g 0 0 = sectionVolume Iij C := by
    simp [g, sectionVolume, Measure.real, hslice00_eq]
  have hg00_pos : 0 < g 0 0 := by rw [hg_00]; exact hsec_pos Iij
  have hg_zero_outside : ∀ t s, (t < 0 ∨ B < t ∨ s < 0 ∨ B < s) → g t s = 0 := by
    intro t s hbad
    have hemp : slice t s = ∅ := by
      ext z; simp only [slice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hz
      rcases hbad with ht0 | htB | hs0 | hsB
      · have h0 : 0 ≤ insertIJ i j t s z i := hC.2.1 _ hz i
        rw [insertIJ_i] at h0; linarith
      · have h1 := hB_le _ hz i; rw [insertIJ_i] at h1; linarith
      · have h0 : 0 ≤ insertIJ i j t s z j := hC.2.1 _ hz j
        rw [insertIJ_j hij] at h0; linarith
      · have h1 := hB_le _ hz j; rw [insertIJ_j hij] at h1; linarith
    simp [g, hemp]
  have hslice_fin : ∀ t s, volume (slice t s) ≠ ⊤ := fun t s => by
    by_cases ht : 0 ≤ t
    · by_cases hs : 0 ≤ s
      · refine ne_of_lt (lt_of_le_of_lt (measure_mono (hslice_mono le_rfl ht le_rfl hs)) ?_)
        rw [hslice00_eq]; exact hsec_fin Iij
      · have : slice t s = ∅ := by
          ext z; simp only [slice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hz; have h0 : 0 ≤ insertIJ i j t s z j := hC.2.1 _ hz j
          rw [insertIJ_j hij] at h0; linarith
        simp [this]
    · have : slice t s = ∅ := by
        ext z; simp only [slice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hz; have h0 : 0 ≤ insertIJ i j t s z i := hC.2.1 _ hz i
        rw [insertIJ_i] at h0; linarith
      simp [this]
  have hg_le_00 : ∀ t s, g t s ≤ g 0 0 := by
    intro t s
    by_cases ht : 0 ≤ t
    · by_cases hs : 0 ≤ s
      · exact ENNReal.toReal_mono (by rw [hslice00_eq]; exact (hsec_fin Iij).ne)
          (measure_mono (hslice_mono le_rfl ht le_rfl hs))
      · rw [hg_zero_outside t s (Or.inr (Or.inr (Or.inl (not_le.mp hs))))]; exact hg00_pos.le
    · rw [hg_zero_outside t s (Or.inl (not_le.mp ht))]; exact hg00_pos.le
  have hg_meas : Measurable (fun p : ℝ × ℝ => g p.1 p.2) :=
    (measurable_measure_prodMk_left hpre_meas).ennreal_toReal
  have hvolC_eq : (volume C).toReal = ∫ p in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), g p.1 p.2 := by
    have hvol := volume_eq_lintegral_insertIJ hij hC_meas
    have h1 : (volume C).toReal = ∫ p : ℝ × ℝ, g p.1 p.2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
        hg_meas.aestronglyMeasurable, hvol]
      congr 1; exact lintegral_congr fun p => (ENNReal.ofReal_toReal (hslice_fin p.1 p.2)).symm
    rw [h1]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    have hbad : p.1 < 0 ∨ B < p.1 ∨ p.2 < 0 ∨ B < p.2 := by
      by_contra hok; push Not at hok; exact hp ⟨hok.1, hok.2.2.1⟩
    exact hg_zero_outside p.1 p.2 hbad
  have hsecs := volume_coordSection_eq_lintegral hij hC_closed
  have hsec_i_eq : sectionVolume {i} C = ∫ s in Ici (0 : ℝ), g 0 s := by
    have h1 : sectionVolume {i} C = ∫ s : ℝ, g 0 s := by
      simp only [sectionVolume]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
        (hg_meas.comp measurable_prodMk_left).aestronglyMeasurable, hsecs.1]
      congr 1; exact lintegral_congr fun s => (ENNReal.ofReal_toReal (hslice_fin 0 s)).symm
    rw [h1]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
      hg_zero_outside 0 s (Or.inr (Or.inr (Or.inl (not_le.mp hs))))
  have hsec_j_eq : sectionVolume {j} C = ∫ t in Ici (0 : ℝ), g t 0 := by
    have h1 : sectionVolume {j} C = ∫ t : ℝ, g t 0 := by
      simp only [sectionVolume]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
        (hg_meas.comp measurable_prodMk_right).aestronglyMeasurable, hsecs.2]
      congr 1; exact lintegral_congr fun t => (ENNReal.ofReal_toReal (hslice_fin t 0)).symm
    rw [h1]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      hg_zero_outside t 0 (Or.inl (not_le.mp ht))
  -- Normalized slice volume gt, marginals u, v, and superlevel lengths a, b, c2
  set gt : ℝ → ℝ → ℝ := fun t s => g t s / g 0 0
  set u : ℝ → ℝ := fun t => gt t 0
  set v : ℝ → ℝ := fun s => gt 0 s
  have hgt_nn : ∀ t s, 0 ≤ gt t s := fun t s => div_nonneg measureReal_nonneg hg00_pos.le
  have hgt_le1 : ∀ t s, gt t s ≤ 1 := fun t s => (div_le_one hg00_pos).mpr (hg_le_00 t s)
  have hu0 : u 0 = 1 := div_self hg00_pos.ne'
  have hv0 : v 0 = 1 := div_self hg00_pos.ne'
  have hgt_logconc : ∀ {lam t₁ t₂ s₁ s₂}, 0 < lam → lam < 1 →
      gt t₁ s₁ ^ lam * gt t₂ s₂ ^ (1 - lam) ≤
        gt (lam * t₁ + (1 - lam) * t₂) (lam * s₁ + (1 - lam) * s₂) := by
    intro lam t₁ t₂ s₁ s₂ hlam0 hlam1
    have hbm := brunn_minkowski_pi hlam0 hlam1 hB_pos
      (hslice_meas t₁ s₁) (hslice_meas t₂ s₂)
      (hslice_meas (lam * t₁ + (1 - lam) * t₂) (lam * s₁ + (1 - lam) * s₂))
      (hslice_sub_box t₁ s₁) (hslice_sub_box t₂ s₂) (hslice_sub_box _ _)
      (fun z₁ hz₁ z₂ hz₂ => by
        show insertIJ i j _ _ _ ∈ C
        rw [← insertIJ_lin hij]
        exact hC.1 hz₁ hz₂ hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1))
    simp only [gt]
    rw [Real.div_rpow measureReal_nonneg hg00_pos.le,
      Real.div_rpow measureReal_nonneg hg00_pos.le,
      div_mul_div_comm, ← Real.rpow_add hg00_pos, add_sub_cancel, Real.rpow_one]
    exact div_le_div_of_nonneg_right hbm hg00_pos.le
  have hu_anti : AntitoneOn u (Ici 0) := fun t₁ ht₁ t₂ _ hle =>
    div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hslice_fin t₁ 0) (measure_mono (hslice_mono ht₁ hle le_rfl le_rfl)))
      hg00_pos.le
  have hv_anti : AntitoneOn v (Ici 0) := fun s₁ hs₁ s₂ _ hle =>
    div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hslice_fin 0 s₁) (measure_mono (hslice_mono le_rfl le_rfl hs₁ hle)))
      hg00_pos.le
  set μ₁ := volume.restrict (Ici (0 : ℝ))
  set μ₂ := volume.restrict (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
  set a : ℝ → ℝ := fun y => μ₁.real {t : ℝ | y < u t}
  set b : ℝ → ℝ := fun y => μ₁.real {s : ℝ | y < v s}
  set c2 : ℝ → ℝ := fun y => μ₂.real {p : ℝ × ℝ | y < gt p.1 p.2}
  have hIcc_int1 : Integrable ((Icc 0 B).indicator (fun _ => (1 : ℝ))) μ₁ :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top |>.ne))
  have hIcc_int2 : Integrable ((Icc 0 B ×ˢ Icc 0 B).indicator (fun _ => (1 : ℝ))) μ₂ := by
    have hfin2 : μ₂ (Icc 0 B ×ˢ Icc 0 B) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_const (hs := hfin2))
  have hu_int : Integrable u μ₁ := by
    refine Integrable.mono' hIcc_int1
      ((hg_meas.comp measurable_prodMk_right).div_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hgt_nn t 0)]
    by_cases htB : t ≤ B
    · rw [indicator_of_mem (show t ∈ Icc 0 B from ⟨ht, htB⟩)]; exact hgt_le1 t 0
    · rw [indicator_of_notMem (fun h => htB h.2)]
      simp [gt, hg_zero_outside t 0 (Or.inr (Or.inl (not_le.mp htB)))]
  have hv_int : Integrable v μ₁ := by
    refine Integrable.mono' hIcc_int1
      ((hg_meas.comp measurable_prodMk_left).div_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_of_nonneg (hgt_nn 0 s)]
    by_cases hsB : s ≤ B
    · rw [indicator_of_mem (show s ∈ Icc 0 B from ⟨hs, hsB⟩)]; exact hgt_le1 0 s
    · rw [indicator_of_notMem (fun h => hsB h.2)]
      simp [gt, hg_zero_outside 0 s (Or.inr (Or.inr (Or.inr (not_le.mp hsB))))]
  have hgt_int : Integrable (fun p : ℝ × ℝ => gt p.1 p.2) μ₂ := by
    refine Integrable.mono' hIcc_int2 (hg_meas.div_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)] with p ⟨hp1, hp2⟩
    rw [Real.norm_of_nonneg (hgt_nn p.1 p.2)]
    by_cases hp : p ∈ Icc 0 B ×ˢ Icc 0 B
    · rw [indicator_of_mem hp]; exact hgt_le1 p.1 p.2
    · rw [indicator_of_notMem hp]
      have hbad : B < p.1 ∨ B < p.2 := by
        by_contra hok; push Not at hok; exact hp ⟨⟨hp1, hok.1⟩, ⟨hp2, hok.2⟩⟩
      rcases hbad with h1 | h2
      · simp [gt, hg_zero_outside p.1 p.2 (Or.inr (Or.inl h1))]
      · simp [gt, hg_zero_outside p.1 p.2 (Or.inr (Or.inr (Or.inr h2)))]
  have hIa_eq : sectionVolume {j} C / sectionVolume Iij C = ∫ y in Ioo (0 : ℝ) 1, a y := by
    rw [← hg_00, hsec_j_eq, ← integral_div]
    change ∫ t, u t ∂μ₁ = _
    rw [hu_int.integral_eq_integral_meas_lt (Eventually.of_forall fun t => hgt_nn t 0)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun y hy => by
        have hy1 : 1 ≤ y := by by_contra hlt; push Not at hlt; exact hy.2 ⟨hy.1, hlt⟩
        have hemp : {t | y < u t} = ∅ := by
          ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hgt_le1 t 0).trans hy1
        simp [hemp])
  have hIb_eq : sectionVolume {i} C / sectionVolume Iij C = ∫ y in Ioo (0 : ℝ) 1, b y := by
    rw [← hg_00, hsec_i_eq, ← integral_div]
    change ∫ s, v s ∂μ₁ = _
    rw [hv_int.integral_eq_integral_meas_lt (Eventually.of_forall fun s => hgt_nn 0 s)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun y hy => by
        have hy1 : 1 ≤ y := by by_contra hlt; push Not at hlt; exact hy.2 ⟨hy.1, hlt⟩
        have hemp : {s | y < v s} = ∅ := by
          ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hgt_le1 0 s).trans hy1
        simp [hemp])
  have hIc_eq : (volume C).toReal / sectionVolume Iij C = ∫ y in Ioo (0 : ℝ) 1, c2 y := by
    rw [← hg_00, hvolC_eq, ← integral_div]
    change ∫ p : ℝ × ℝ, gt p.1 p.2 ∂μ₂ = _
    rw [hgt_int.integral_eq_integral_meas_lt (Eventually.of_forall fun p => hgt_nn p.1 p.2)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun y hy => by
        have hy1 : 1 ≤ y := by by_contra hlt; push Not at hlt; exact hy.2 ⟨hy.1, hlt⟩
        have hemp : {p : ℝ × ℝ | y < gt p.1 p.2} = ∅ := by
          ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hgt_le1 p.1 p.2).trans hy1
        simp [hemp])
  have ha_le_B : ∀ y ∈ Ioo (0 : ℝ) 1, a y ≤ B := by
    intro y hy
    have hsub : {t : ℝ | y < u t} ∩ Ici 0 ⊆ Icc 0 B := by
      rintro t ⟨ht, ht0⟩
      refine ⟨ht0, ?_⟩
      by_contra hgtB
      simp only [mem_ofPred_eq, u, gt, hg_zero_outside t 0 (Or.inr (Or.inl (not_le.mp hgtB))),
        zero_div] at ht
      linarith [hy.1]
    have hm : μ₁ {t | y < u t} ≤ ENNReal.ofReal B := by
      rw [Measure.restrict_apply' measurableSet_Ici]
      calc volume ({t | y < u t} ∩ Ici 0) ≤ volume (Icc 0 B) := measure_mono hsub
        _ = ENNReal.ofReal B := by rw [Real.volume_Icc, sub_zero]
    simpa [a, Measure.real, ENNReal.toReal_ofReal hB_pos.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hb_le_B : ∀ y ∈ Ioo (0 : ℝ) 1, b y ≤ B := by
    intro y hy
    have hsub : {s : ℝ | y < v s} ∩ Ici 0 ⊆ Icc 0 B := by
      rintro s ⟨hs, hs0⟩
      refine ⟨hs0, ?_⟩
      by_contra hgtB
      simp only [mem_ofPred_eq, v, gt,
        hg_zero_outside 0 s (Or.inr (Or.inr (Or.inr (not_le.mp hgtB)))), zero_div] at hs
      linarith [hy.1]
    have hm : μ₁ {s | y < v s} ≤ ENNReal.ofReal B := by
      rw [Measure.restrict_apply' measurableSet_Ici]
      calc volume ({s | y < v s} ∩ Ici 0) ≤ volume (Icc 0 B) := measure_mono hsub
        _ = ENNReal.ofReal B := by rw [Real.volume_Icc, sub_zero]
    simpa [b, Measure.real, ENNReal.toReal_ofReal hB_pos.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have ha_fin : ∀ y ∈ Ioo (0 : ℝ) 1, μ₁ {t | y < u t} ≠ ⊤ := fun y hy =>
    (hu_int.measure_gt_lt_top hy.1).ne
  have hb_fin : ∀ y ∈ Ioo (0 : ℝ) 1, μ₁ {s | y < v s} ≠ ⊤ := fun y hy =>
    (hv_int.measure_gt_lt_top hy.1).ne
  have hc_fin : ∀ y ∈ Ioo (0 : ℝ) 1, μ₂ {p | y < gt p.1 p.2} ≠ ⊤ := fun y hy =>
    (hgt_int.measure_gt_lt_top hy.1).ne
  have ha_anti : AntitoneOn a (Ioo 0 1) := fun y₁ hy₁ _ _ hle =>
    ENNReal.toReal_mono (ha_fin y₁ hy₁) (measure_mono fun t ht => lt_of_le_of_lt hle ht)
  have hb_anti : AntitoneOn b (Ioo 0 1) := fun y₁ hy₁ _ _ hle =>
    ENNReal.toReal_mono (hb_fin y₁ hy₁) (measure_mono fun s hs => lt_of_le_of_lt hle hs)
  have hc_anti : AntitoneOn c2 (Ioo 0 1) := fun y₁ hy₁ _ _ hle =>
    ENNReal.toReal_mono (hc_fin y₁ hy₁) (measure_mono fun p hp => lt_of_le_of_lt hle hp)
  have ha_star : MonotoneOn (fun y => a y / (-Real.log y)) (Ioo 0 1) :=
    star_shaped_of_logconc hu0 hu_anti
      (fun {lam t} h0 h1 => by
        have h := hgt_logconc h0 h1 (t₁ := t) (t₂ := 0) (s₁ := 0) (s₂ := 0)
        simpa [u] using h) ha_fin
  have hb_star : MonotoneOn (fun y => b y / (-Real.log y)) (Ioo 0 1) :=
    star_shaped_of_logconc hv0 hv_anti
      (fun {lam s} h0 h1 => by
        have h := hgt_logconc h0 h1 (t₁ := 0) (t₂ := 0) (s₁ := s) (s₂ := 0)
        simpa [v] using h) hb_fin
  have hu_gt_of_lt_a : ∀ {y t : ℝ}, y ∈ Ioo 0 1 → 0 ≤ t → t < a y → y < u t := by
    intro y t _ ht0 hta
    by_contra hle; push Not at hle
    have hsub : {r : ℝ | y < u r} ∩ Ici 0 ⊆ Icc 0 t := by
      rintro r ⟨hr, hr0⟩
      simp only [mem_ofPred_eq] at hr
      refine ⟨hr0, ?_⟩
      by_contra htr; push Not at htr
      have := hu_anti ht0 hr0 htr.le; linarith
    have hm : μ₁ {r | y < u r} ≤ ENNReal.ofReal t := by
      rw [Measure.restrict_apply' measurableSet_Ici]
      calc volume ({r | y < u r} ∩ Ici 0) ≤ volume (Icc 0 t) := measure_mono hsub
        _ = ENNReal.ofReal t := by rw [Real.volume_Icc, sub_zero]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal ht0] at htr
    exact not_lt_of_ge htr hta
  have hv_gt_of_lt_b : ∀ {y s : ℝ}, y ∈ Ioo 0 1 → 0 ≤ s → s < b y → y < v s := by
    intro y s _ hs0 hsb
    by_contra hle; push Not at hle
    have hsub : {r : ℝ | y < v r} ∩ Ici 0 ⊆ Icc 0 s := by
      rintro r ⟨hr, hr0⟩
      simp only [mem_ofPred_eq] at hr
      refine ⟨hr0, ?_⟩
      by_contra hsr; push Not at hsr
      have := hv_anti hs0 hr0 hsr.le; linarith
    have hm : μ₁ {r | y < v r} ≤ ENNReal.ofReal s := by
      rw [Measure.restrict_apply' measurableSet_Ici]
      calc volume ({r | y < v r} ∩ Ici 0) ≤ volume (Icc 0 s) := measure_mono hsub
        _ = ENNReal.ofReal s := by rw [Real.volume_Icc, sub_zero]
    have hsr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal hs0] at hsr
    exact not_lt_of_ge hsr hsb
  have hsand : ∀ y ∈ Ioo (0 : ℝ) 1, (1 / 2) * (a y * b y) ≤ c2 y ∧ c2 y ≤ a y * b y := by
    intro y hy
    constructor
    · by_cases hay : a y = 0
      · rw [hay, zero_mul, mul_zero]; exact measureReal_nonneg
      by_cases hby : b y = 0
      · rw [hby, mul_zero, mul_zero]; exact measureReal_nonneg
      have ha_pos : 0 < a y := lt_of_le_of_ne measureReal_nonneg (Ne.symm hay)
      have hb_pos : 0 < b y := lt_of_le_of_ne measureReal_nonneg (Ne.symm hby)
      set T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / a y + p.2 / b y < 1}
      have hT_sub : T ⊆ {p : ℝ × ℝ | y < gt p.1 p.2} ∩ (Ici 0 ×ˢ Ici 0) := by
        rintro ⟨t, s⟩ ⟨ht0, hs0, hlt⟩
        refine ⟨?_, ⟨ht0.le, hs0.le⟩⟩
        set lam : ℝ := (t / a y + (1 - s / b y)) / 2
        have hta_pos : 0 < t / a y := div_pos ht0 ha_pos
        have hsb_pos : 0 < s / b y := div_pos hs0 hb_pos
        have hlam_gt : t / a y < lam := by simp only [lam]; linarith
        have hlam_lt : lam < 1 - s / b y := by simp only [lam]; linarith
        have hlam0 : 0 < lam := hta_pos.trans hlam_gt
        have hlam1 : lam < 1 := by linarith
        have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
        set t₁ := t / lam
        set s₁ := s / (1 - lam)
        have ht1_lt : t₁ < a y := by
          rw [div_lt_iff₀ hlam0]
          have := mul_lt_mul_of_pos_right hlam_gt ha_pos
          rwa [div_mul_cancel₀ _ ha_pos.ne', mul_comm] at this
        have hs1_lt : s₁ < b y := by
          rw [div_lt_iff₀ h1lam]
          have h1 : s / b y < 1 - lam := by linarith
          have := mul_lt_mul_of_pos_right h1 hb_pos
          rwa [div_mul_cancel₀ _ hb_pos.ne', mul_comm] at this
        have hut₁ : y < u t₁ := hu_gt_of_lt_a hy (div_nonneg ht0.le hlam0.le) ht1_lt
        have hvs₁ : y < v s₁ := hv_gt_of_lt_b hy (div_nonneg hs0.le h1lam.le) hs1_lt
        have hlc := hgt_logconc hlam0 hlam1 (t₁ := t₁) (t₂ := 0) (s₁ := 0) (s₂ := s₁)
        have ht_eq : lam * t₁ + (1 - lam) * 0 = t := by
          simp only [t₁, mul_zero, add_zero, mul_div_cancel₀ _ hlam0.ne']
        have hs_eq : lam * 0 + (1 - lam) * s₁ = s := by
          simp only [s₁, mul_zero, zero_add, mul_div_cancel₀ _ h1lam.ne']
        rw [ht_eq, hs_eq] at hlc
        have h1 : y ^ lam < u t₁ ^ lam := Real.rpow_lt_rpow hy.1.le hut₁ hlam0
        have h2 : y ^ (1 - lam) < v s₁ ^ (1 - lam) := Real.rpow_lt_rpow hy.1.le hvs₁ h1lam
        have hprod : y ^ lam * y ^ (1 - lam) < u t₁ ^ lam * v s₁ ^ (1 - lam) :=
          mul_lt_mul'' h1 h2 (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hy.1.le _)
        rw [← Real.rpow_add hy.1, add_sub_cancel, Real.rpow_one] at hprod
        exact hprod.trans_le hlc
      have hm : volume T ≤ μ₂ {p | y < gt p.1 p.2} := by
        rw [Measure.restrict_apply' (measurableSet_Ici.prod measurableSet_Ici)]
        exact measure_mono hT_sub
      have hm' := ENNReal.toReal_mono (hc_fin y hy) hm
      have hTv := volume_open_triangle ha_pos hb_pos
      change volume.real T ≤ c2 y at hm'
      rw [hTv] at hm'
      linarith
    · have hsub : {p : ℝ × ℝ | y < gt p.1 p.2} ∩ (Ici 0 ×ˢ Ici 0) ⊆
          ({t | y < u t} ∩ Ici 0) ×ˢ ({s | y < v s} ∩ Ici 0) := by
        rintro ⟨t, s⟩ ⟨hgt, ht0, hs0⟩
        have hle_u : gt t s ≤ u t :=
          div_le_div_of_nonneg_right
            (ENNReal.toReal_mono (hslice_fin t 0) (measure_mono (hslice_mono ht0 le_rfl le_rfl hs0)))
            hg00_pos.le
        have hle_v : gt t s ≤ v s :=
          div_le_div_of_nonneg_right
            (ENNReal.toReal_mono (hslice_fin 0 s) (measure_mono (hslice_mono le_rfl ht0 hs0 le_rfl)))
            hg00_pos.le
        exact ⟨⟨lt_of_lt_of_le hgt hle_u, ht0⟩, ⟨lt_of_lt_of_le hgt hle_v, hs0⟩⟩
      have hm : μ₂ {p | y < gt p.1 p.2} ≤ μ₁ {t | y < u t} * μ₁ {s | y < v s} := by
        rw [Measure.restrict_apply' (measurableSet_Ici.prod measurableSet_Ici),
          Measure.restrict_apply' measurableSet_Ici, Measure.restrict_apply' measurableSet_Ici,
          Measure.volume_eq_prod, ← Measure.prod_prod]
        exact measure_mono hsub
      have hm' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ha_fin y hy) (hb_fin y hy)) hm
      rwa [ENNReal.toReal_mul] at hm'
  have ha_m := aestronglyMeasurable_of_antitoneOn_Ioo
    (fun _ _ => measureReal_nonneg) ha_le_B ha_anti
  have hb_m := aestronglyMeasurable_of_antitoneOn_Ioo
    (fun _ _ => measureReal_nonneg) hb_le_B hb_anti
  have hc_m := aestronglyMeasurable_of_antitoneOn_Ioo
    (fun _ _ => measureReal_nonneg)
    (fun y hy => (hsand y hy).2.trans
      (mul_le_mul (ha_le_B y hy) (hb_le_B y hy) measureReal_nonneg hB_pos.le))
    hc_anti
  have hab_int : IntegrableOn (fun y => a y * b y) (Ioo 0 1) volume := by
    refine Integrable.mono' (g := fun _ => B * B) (integrableOn_const (by simp)) (ha_m.mul hb_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    exact mul_le_mul (ha_le_B y hy) (hb_le_B y hy) measureReal_nonneg hB_pos.le
  have hc_int : IntegrableOn c2 (Ioo 0 1) volume := by
    refine Integrable.mono' (g := fun _ => B * B) (integrableOn_const (by simp)) hc_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (hsand y hy).2.trans
      (mul_le_mul (ha_le_B y hy) (hb_le_B y hy) measureReal_nonneg hB_pos.le)
  have hIc_low : (1 / 2) * ∫ y in Ioo (0 : ℝ) 1, a y * b y ≤ ∫ y in Ioo (0 : ℝ) 1, c2 y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hab_int.const_mul _) hc_int measurableSet_Ioo
      (fun y hy => (hsand y hy).1)
  have hIc_high : ∫ y in Ioo (0 : ℝ) 1, c2 y ≤ ∫ y in Ioo (0 : ℝ) 1, a y * b y :=
    setIntegral_mono_on hc_int hab_int measurableSet_Ioo (fun y hy => (hsand y hy).2)
  have hcheb := chebyshev_star_bounds (M := B)
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ha_le_B hb_le_B ha_anti hb_anti ha_star hb_star
  have hcheb1 : (∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y) ≤
      ∫ y in Ioo (0 : ℝ) 1, a y * b y := hcheb.1
  have hcheb2 : ∫ y in Ioo (0 : ℝ) 1, a y * b y ≤
      2 * ((∫ y in Ioo (0 : ℝ) 1, a y) * (∫ y in Ioo (0 : ℝ) 1, b y)) := hcheb.2
  set Vi := sectionVolume {i} C
  set Vj := sectionVolume {j} C
  set Vij := sectionVolume Iij C
  have hVi_pos : 0 < Vi := hsec_pos {i}
  have hVj_pos : 0 < Vj := hsec_pos {j}
  have hVij_pos : 0 < Vij := hsec_pos Iij
  have hr_eq : (volume C).toReal * Vij / (Vi * Vj) =
      ((volume C).toReal / Vij) / ((Vj / Vij) * (Vi / Vij)) := by
    field_simp [hVi_pos.ne', hVj_pos.ne', hVij_pos.ne']
  have hdenom_pos : 0 < (Vj / Vij) * (Vi / Vij) :=
    mul_pos (div_pos hVj_pos hVij_pos) (div_pos hVi_pos hVij_pos)
  change (1 : ℝ) / 2 ≤ (volume C).toReal * Vij / (Vi * Vj) ∧
      (volume C).toReal * Vij / (Vi * Vj) ≤ 2
  rw [hr_eq, hIc_eq, hIa_eq, hIb_eq] at *
  constructor
  · rw [le_div_iff₀ hdenom_pos]
    linarith [hIc_low, hcheb1]
  · rw [div_le_iff₀ hdenom_pos]
    linarith [hIc_high, hcheb2]

end OMA.P_mo_507252

theorem OMA.solution : type_of% @OMA.S_mo_507252.main := by
  intro d K hK hpos hfin i j hij
  have hvol_eq := OMA.P_mo_507252.volume_closure_eq hK hpos hfin
  obtain ⟨B, hB_pos, hB_le⟩ := OMA.P_mo_507252.closure_bdd hK hpos hfin
  have hsec := fun I => OMA.P_mo_507252.sectionVolume_closure_eq_and_pos hK hpos hfin I
  have hmain := OMA.P_mo_507252.main_for_closed isClosed_closure
    (OMA.P_mo_507252.isCorner_closure hK) hB_pos hB_le i j hij
    (fun I => (hsec I).2.1) (fun I => (hsec I).2.2)
  simpa [hvol_eq, (hsec {i, j}).1, (hsec {i}).1, (hsec {j}).1] using hmain
