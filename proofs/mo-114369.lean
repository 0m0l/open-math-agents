import OMAStatements.S_mo_114369

/-!
Qualitative isodiametric stability for an arbitrary finite-dimensional norm.

For bounded compact sets the multiplicative Brunn–Minkowski inequality below uses
Prékopa–Leindler, reusing the checked implementation by @bdolan02 in
proofs/mo-507252.lean (Left to Solve, Apache 2.0).

The halfspace-cut argument obtains the equality case without imposing an inner
product on the given norm. Lower and upper Brunn–Minkowski inequalities bound
the distribution function at a midpoint of two directional quantiles. Reversing
the quantile levels changes this bound by a quadratic error. The inverse of the
middle distribution is Lipschitz away from the endpoints by log concavity, so
subdivision makes the difference of the outer quantiles constant. Their means
identify the translation, and separation identifies the convex body.

An extremal compact set now lies in the ball of half its diameter. Compactness
of the hyperspace and upper semicontinuity of volume give uniform confinement
in slightly enlarged balls. The two missing-volume terms then bound the
symmetric difference and give the requested modulus.
-/

namespace IsoRigidity

open MeasureTheory MeasureTheory.Measure Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Pointwise NNReal Real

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

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma geometric_bm {A B D : Set E} (ha : IsCompact A) (hb : IsCompact B) (hd : IsCompact D)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hmid : ∀ a ∈ A, ∀ b ∈ B, t • a + (1 - t) • b ∈ D) :
    μ.real A ^ t * μ.real B ^ (1 - t) ≤ μ.real D := by
  let e := (Module.finBasis ℝ E).equivFunL
  let ν := Measure.map e μ
  haveI : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c := addHaarScalarFactor ν volume
  have hc : 0 < (c : ℝ) := by exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume
  have hmass (K : Set E) (hk : IsCompact K) : μ.real K = (c : ℝ) * volume.real (e '' K) := by
    have hmap : ν (e '' K) = μ K := by
      rw [Measure.map_apply e.continuous.measurable (hk.image e.continuous).isClosed.measurableSet,
        Set.preimage_image_eq _ e.injective]
    have hh := measure_isAddInvariant_eq_smul_of_isCompact_closure ν volume
      (hk.image e.continuous).closure
    rw [hmap] at hh
    simpa [Measure.real, c, ENNReal.toReal_mul, ENNReal.smul_def] using congrArg ENNReal.toReal hh
  let W := (e '' A) ∪ (e '' B) ∪ (e '' D)
  have hW : IsCompact W := ((ha.image e.continuous).union (hb.image e.continuous)).union (hd.image e.continuous)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hW.isBounded
  let L := max 1 R
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have box : W ⊆ Set.pi univ (fun _ => Icc (-L) L) := by
    intro x hx i _
    have hh : ‖x‖ ≤ L := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_right _ _)
    exact abs_le.1 ((norm_le_pi_norm x i).trans hh)
  have hg := brunn_minkowski_pi ht ht' hL (ha.image e.continuous).isClosed.measurableSet
    (hb.image e.continuous).isClosed.measurableSet (hd.image e.continuous).isClosed.measurableSet
    ((subset_union_left.trans subset_union_left).trans box)
    ((subset_union_right.trans subset_union_left).trans box) (subset_union_right.trans box) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨_, hmid a ha b hb, by simp⟩)
  rw [hmass A ha, hmass B hb, hmass D hd, Real.mul_rpow hc.le measureReal_nonneg,
    Real.mul_rpow hc.le measureReal_nonneg]
  have hpow : (c : ℝ) ^ t * (c : ℝ) ^ (1 - t) = c := by
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  calc
    _ = ((c : ℝ) ^ t * (c : ℝ) ^ (1 - t)) *
        (volume.real (e '' A) ^ t * volume.real (e '' B) ^ (1 - t)) := by ring
    _ ≤ _ := by rw [hpow]; exact mul_le_mul_of_nonneg_left hg hc.le

lemma midpoint_bm {A B D : Set E} (ha : IsCompact A) (hb : IsCompact B) (hd : IsCompact D)
    (hmid : ∀ a ∈ A, ∀ b ∈ B, (1 / 2 : ℝ) • (a + b) ∈ D) :
    Real.sqrt (μ.real A * μ.real B) ≤ μ.real D := by
  rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h := geometric_bm μ ha hb hd (t := 1 / 2) (by norm_num) (by norm_num) (by
    intro a ha b hb
    convert hmid a ha b hb using 1
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, smul_add])
  simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using h

open ProbabilityTheory

private lemma linear_fiber_null (l : E →L[ℝ] ℝ) (hl : l ≠ 0) (t : ℝ) :
    μ (l ⁻¹' ({t} : Set ℝ)) = 0 := by
  have hl' : l.toLinearMap ≠ 0 := by
    intro he
    apply hl
    ext x
    exact congrFun (congrArg (fun f : E →ₗ[ℝ] ℝ => (f : E → ℝ)) he) x
  have hsurj := LinearMap.surjective_of_ne_zero hl'
  obtain ⟨c, _, hc⟩ := l.toLinearMap.exists_map_addHaar_eq_smul_addHaar μ volume hsurj
  change Measure.map (l : E → ℝ) μ = c • volume at hc
  have hh := congrArg (fun ν : Measure ℝ => ν {t}) hc
  simpa only [Measure.map_apply l.continuous.measurable (measurableSet_singleton t),
    Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero] using hh

private lemma continuous_cdf_atomless (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : ∀ t : ℝ, ν {t} = 0) : Continuous (cdf ν : ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hs := (cdf ν).measure_singleton t
  rw [measure_cdf, hn, eq_comm, ENNReal.ofReal_eq_zero] at hs
  have hleft := (cdf ν).mono.leftLim_le (le_refl t)
  have hEq : Function.leftLim (cdf ν) t = cdf ν t := le_antisymm hleft (sub_nonpos.1 hs)
  exact ((cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim).2
    (hEq.trans ((cdf ν).rightLim_eq t).symm)

noncomputable def lowerMass (K : Set E) (l : E →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  μ.real (K ∩ l ⁻¹' Iic t)

private lemma lowerMass_cdf {K : Set E} (hK : IsCompact K) (hvol : μ K = 1)
    (l : E →L[ℝ] ℝ) :
    lowerMass μ K l = cdf ((μ.restrict K).map l) := by
  haveI : IsProbabilityMeasure (μ.restrict K) := ⟨by simpa using hvol⟩
  haveI : IsProbabilityMeasure ((μ.restrict K).map l) := isProbabilityMeasure_map l.continuous.measurable.aemeasurable
  ext t
  rw [cdf_eq_real, lowerMass, Measure.real, Measure.real,
    Measure.map_apply l.continuous.measurable measurableSet_Iic,
    Measure.restrict_apply (l.continuous.measurable measurableSet_Iic), inter_comm]

private lemma lowerMass_continuous {K : Set E} (hK : IsCompact K) (hvol : μ K = 1)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) : Continuous (lowerMass μ K l) := by
  rw [lowerMass_cdf μ hK hvol l]
  haveI : IsProbabilityMeasure (μ.restrict K) := ⟨by simpa using hvol⟩
  haveI : IsProbabilityMeasure ((μ.restrict K).map l) := isProbabilityMeasure_map l.continuous.measurable.aemeasurable
  apply continuous_cdf_atomless
  intro t
  rw [Measure.map_apply l.continuous.measurable (measurableSet_singleton t),
    Measure.restrict_apply (l.continuous.measurable (measurableSet_singleton t))]
  exact measure_mono_null inter_subset_left (linear_fiber_null μ l hl t)

private lemma lowerMass_mono {K : Set E} (hK : IsCompact K) (l : E →L[ℝ] ℝ) :
    Monotone (lowerMass μ K l) := fun _ _ h =>
  measureReal_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 h)))
    (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left))

private lemma upperMass_eq {K : Set E} (hK : IsCompact K) (hvol : μ K = 1)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) (t : ℝ) :
    μ.real (K ∩ l ⁻¹' Ici t) = 1 - lowerMass μ K l t := by
  let S := K ∩ l ⁻¹' Iic t
  let T := K ∩ l ⁻¹' Ici t
  have hU : S ∪ T = K := by ext x; simp [S, T, ← and_or_left]; exact fun _ => le_total _ _
  have hI : μ.real (S ∩ T) = 0 := by
    rw [Measure.real, measure_mono_null _ (linear_fiber_null μ l hl t), ENNReal.toReal_zero]
    intro x hx
    exact le_antisymm hx.1.2 hx.2.2
  have hu := measureReal_union_add_inter (μ := μ)
    (t := T) (s := S) (hK.isClosed.measurableSet.inter (l.continuous.measurable measurableSet_Ici))
    (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left))
  rw [hU, hI, add_zero, Measure.real, hvol, ENNReal.toReal_one] at hu
  exact eq_sub_of_add_eq' hu.symm

private lemma lowerMass_geometric {A B D : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (hd : IsCompact D) (l : E →L[ℝ] ℝ) (x y : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hmid : ∀ a ∈ A, ∀ b ∈ B, t • a + (1 - t) • b ∈ D) :
    (lowerMass μ A l x) ^ t * (lowerMass μ B l y) ^ (1 - t) ≤
      lowerMass μ D l (t * x + (1 - t) * y) := by
  apply geometric_bm μ (ha.inter_right (isClosed_Iic.preimage l.continuous))
    (hb.inter_right (isClosed_Iic.preimage l.continuous))
    (hd.inter_right (isClosed_Iic.preimage l.continuous)) ht ht'
  intro a ha b hb
  refine ⟨hmid a ha.1 b hb.1, ?_⟩
  change l (t • a + (1 - t) • b) ≤ _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha.2 ht.le)
    (mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.2 ht'.le))

private lemma lowerMass_sandwich {A B D : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (hd : IsCompact D) (ha1 : μ A = 1) (hb1 : μ B = 1) (hd1 : μ D = 1)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) (x y : ℝ)
    (hm : ∀ a ∈ A, ∀ b ∈ B, (1 / 2 : ℝ) • (a + b) ∈ D) :
    Real.sqrt (lowerMass μ A l x * lowerMass μ B l y) ≤ lowerMass μ D l ((x + y) / 2) ∧
    lowerMass μ D l ((x + y) / 2) ≤ 1 - Real.sqrt ((1 - lowerMass μ A l x) * (1 - lowerMass μ B l y)) := by
  constructor
  · apply midpoint_bm μ (ha.inter_right (isClosed_Iic.preimage l.continuous))
      (hb.inter_right (isClosed_Iic.preimage l.continuous))
      (hd.inter_right (isClosed_Iic.preimage l.continuous))
    intro a ha b hb
    refine ⟨hm a ha.1 b hb.1, ?_⟩
    change l ((1 / 2 : ℝ) • (a + b)) ≤ _
    have hax : l a ≤ x := ha.2
    have hby : l b ≤ y := hb.2
    simp only [map_smul, map_add, smul_eq_mul]
    linarith
  · have hh := midpoint_bm μ (ha.inter_right (isClosed_Ici.preimage l.continuous))
      (hb.inter_right (isClosed_Ici.preimage l.continuous))
      (hd.inter_right (isClosed_Ici.preimage l.continuous)) (by
        intro a ha b hb
        refine ⟨hm a ha.1 b hb.1, ?_⟩
        change (x + y) / 2 ≤ l ((1 / 2 : ℝ) • (a + b))
        have hax : x ≤ l a := ha.2
        have hby : y ≤ l b := hb.2
        simp only [map_smul, map_add, smul_eq_mul]
        linarith)
    rw [upperMass_eq μ ha ha1 l hl, upperMass_eq μ hb hb1 l hl, upperMass_eq μ hd hd1 l hl] at hh
    linarith

private lemma lowerMass_endpoints {K : Set E} (hK : IsCompact K) (hvol : μ K = 1)
    (l : E →L[ℝ] ℝ) : ∃ a b : ℝ, a ≤ b ∧ lowerMass μ K l a = 0 ∧ lowerMass μ K l b = 1 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 (hK.image l.continuous).isBounded
  let r := max R 1 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right R (1 : ℝ)]
  have hR' : ∀ x ∈ K, ‖l x‖ < r := fun x hx =>
    (by simpa using hR ⟨x, hx, rfl⟩ : ‖l x‖ ≤ R).trans_lt (by dsimp [r]; linarith [le_max_left R (1 : ℝ)])
  refine ⟨-r, r, by linarith, ?_, ?_⟩
  · have he : K ∩ l ⁻¹' Iic (-r) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨hx, hx'⟩
      have h := (abs_lt.1 (hR' x hx)).1
      exact (not_le_of_gt h) hx'
    simp [lowerMass, he]
  · have he : K ∩ l ⁻¹' Iic r = K := inter_eq_left.2 fun x hx =>
      (abs_lt.1 (hR' x hx)).2.le
    simp [lowerMass, he, Measure.real, hvol]

private lemma exists_level {K : Set E} (hK : IsCompact K) (hvol : μ K = 1)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ x, lowerMass μ K l x = s := by
  obtain ⟨a, b, hab, ha, hb⟩ := lowerMass_endpoints μ hK hvol l
  have hs' : s ∈ Icc (lowerMass μ K l a) (lowerMass μ K l b) := by simpa [ha, hb]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab (lowerMass_continuous μ hK hvol l hl).continuousOn hs'
  exact ⟨x, hx⟩

private lemma mass_slope {K : Set E} (hK : IsCompact K) (hKv : Convex ℝ K) (hvol : μ K = 1)
    (l : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ C > (0 : ℝ), ∀ x y, x ≤ y → δ ≤ lowerMass μ K l x →
      lowerMass μ K l y ≤ 1 - δ → y - x ≤ C * (lowerMass μ K l y - lowerMass μ K l x) := by
  obtain ⟨a, b, hab, ha, hb⟩ := lowerMass_endpoints μ hK hvol l
  let F := lowerMass μ K l
  let C := (b - a + 1) / (δ * (-Real.log (1 - δ)))
  have hl : 0 < -Real.log (1 - δ) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have hC : 0 < C := div_pos (by linarith) (mul_pos hδ hl)
  refine ⟨C, hC, ?_⟩
  intro x y hxy hδx hδy
  by_cases h : x = y
  · simp [h]
  have hxy' : x < y := lt_of_le_of_ne hxy h
  have hax : a < x := by
    by_contra! hax
    have h := lowerMass_mono μ hK l hax
    rw [ha] at h
    linarith
  have hyb : y < b := by
    by_contra! hyb
    have h := lowerMass_mono μ hK l hyb
    rw [hb] at h
    linarith
  let t := (b - y) / (b - x)
  have hxpos : 0 < b - x := by linarith
  have ht : 0 < t := div_pos (sub_pos.2 hyb) (by linarith)
  have ht' : t < 1 := (div_lt_one (by linarith : 0 < b - x)).2 (by linarith)
  have hy : t * x + (1 - t) * b = y := by dsimp [t]; field_simp [hxpos.ne']; ring
  have hbm := lowerMass_geometric μ hK hK hK l x b ht ht' (fun u hu v hv =>
    hKv hu hv ht.le (sub_nonneg.2 ht'.le) (by ring))
  rw [hy, hb, Real.one_rpow, mul_one] at hbm
  have hFx : 0 < F x := hδ.trans_le hδx
  have hFy : 0 < F y := hFx.trans_le (lowerMass_mono μ hK l hxy)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hFx _) hbm
  rw [Real.log_rpow hFx] at hlog
  have hFxmax : F x ≤ 1 - δ := (lowerMass_mono μ hK l hxy).trans hδy
  have hLx := Real.log_le_log hFx hFxmax
  have hlogbound : (1 - t) * (-Real.log (1 - δ)) ≤ Real.log (F y) - Real.log (F x) := by
    have hm := mul_le_mul_of_nonneg_left (neg_le_neg hLx) (sub_nonneg.2 ht'.le)
    linarith
  have hLupper := Real.log_le_sub_one_of_pos (div_pos hFy hFx)
  rw [Real.log_div hFy.ne' hFx.ne'] at hLupper
  have hstep : δ * ((1 - t) * (-Real.log (1 - δ))) ≤ F y - F x := by
    calc
      _ ≤ F x * (Real.log (F y) - Real.log (F x)) := by gcongr
      _ ≤ F x * (F y / F x - 1) := mul_le_mul_of_nonneg_left hLupper hFx.le
      _ = _ := by field_simp
  have htval : 1 - t = (y - x) / (b - x) := by dsimp [t]; field_simp [hxpos.ne']; ring
  rw [htval] at hstep
  have hFn : 0 ≤ F y - F x := sub_nonneg.2 (lowerMass_mono μ hK l hxy)
  have hstep' : (y - x) * (δ * (-Real.log (1 - δ))) ≤ (F y - F x) * (b - x) := by
    apply (div_le_iff₀ hxpos).1
    have he : (y - x) * (δ * (-Real.log (1 - δ))) / (b - x) =
        δ * ((y - x) / (b - x) * (-Real.log (1 - δ))) := by ring
    rwa [he]
  change y - x ≤ ((b - a + 1) / (δ * (-Real.log (1 - δ)))) * (F y - F x)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hδ hl)).2
  calc
    _ ≤ (F y - F x) * (b - x) := hstep'
    _ ≤ _ := by nlinarith [mul_nonneg hFn (show 0 ≤ x - a + 1 by linarith)]

private lemma geomMean_gap {δ s t : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (ht : δ ≤ t) :
    (s + t) / 2 - Real.sqrt (s * t) ≤ (s - t) ^ 2 / (4 * δ) := by
  have hr := Real.sq_sqrt (mul_nonneg (hδ.le.trans hs) (hδ.le.trans ht))
  have hpos : 0 ≤ Real.sqrt (s * t) := Real.sqrt_nonneg _
  have havg : 0 ≤ (s + t) / 2 := by linarith
  have hgap : 0 ≤ (s + t) / 2 - Real.sqrt (s * t) := by
    have hsq : (Real.sqrt (s * t)) ^ 2 ≤ ((s + t) / 2) ^ 2 := by nlinarith [sq_nonneg (s - t)]
    exact sub_nonneg.2 (le_of_sq_le_sq hsq havg)
  apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).2
  have hh : ((s + t) / 2 - Real.sqrt (s * t)) * (4 * δ) ≤
      ((s + t) / 2 - Real.sqrt (s * t)) * (4 * ((s + t) / 2 + Real.sqrt (s * t))) :=
    mul_le_mul_of_nonneg_left (by linarith) hgap
  nlinarith

private lemma sqrt_band {δ s t : ℝ} (hδ : 0 < δ)
    (hs : s ∈ Icc δ (1 - δ)) (ht : t ∈ Icc δ (1 - δ)) :
    δ ≤ Real.sqrt (s * t) ∧
    1 - Real.sqrt ((1 - s) * (1 - t)) ≤ 1 - δ ∧
    1 - Real.sqrt ((1 - s) * (1 - t)) - Real.sqrt (s * t) ≤ (s - t)^2 / (2 * δ) := by
  have geom (x y : ℝ) (hx : δ ≤ x) (hy : δ ≤ y) : δ ≤ Real.sqrt (x * y) := by
    have hprod : δ ^ 2 ≤ x * y := by rw [pow_two]; exact mul_le_mul hx hy hδ.le (hδ.le.trans hx)
    simpa only [Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt hprod
  have hcomp := geom (1 - s) (1 - t) (by linarith [hs.2]) (by linarith [ht.2])
  refine ⟨geom s t hs.1 ht.1, by linarith, ?_⟩
  have h := geomMean_gap hδ hs.1 ht.1
  have h' := geomMean_gap hδ (s := 1 - s) (t := 1 - t) (by linarith [hs.2]) (by linarith [ht.2])
  have he : (1 - s - (1 - t)) ^ 2 / (4 * δ) = (s - t)^2 / (4 * δ) := by ring
  rw [he] at h'
  have he' : (s - t)^2 / (4 * δ) + (s - t)^2 / (4 * δ) = (s - t)^2 / (2 * δ) := by ring
  linarith

private lemma const_of_quadratic {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C * (x - y)^2) : f a = f b := by
  by_contra hne
  let d := |f a - f b|
  have hd : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (C * (b - a)^2 / d + 1)
  have hprod : 0 ≤ C * (b - a)^2 / d := by positivity
  have hn' : 0 < (n : ℝ) := by linarith
  let u : ℕ → ℝ := fun i => a + (i : ℝ) / n * (b - a)
  have hu (i : ℕ) (hi : i ≤ n) : u i ∈ Icc a b := by
    have hfrac : (i : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hi)
    have hfrac' : 0 ≤ (i : ℝ) / n := by positivity
    exact ⟨by dsimp [u]; nlinarith, by dsimp [u]; nlinarith⟩
  have hu0 : u 0 = a := by simp [u]
  have hun : u n = b := by simp [u, hn'.ne']
  have hstep (i : ℕ) : u (i + 1) - u i = (b - a) / n := by
    simp only [u, Nat.cast_add, Nat.cast_one]; ring
  have hs : ∀ i : ℕ, i ≤ n → |f (u i) - f a| ≤ (i : ℝ) * (C * ((b - a) / n)^2) := by
    intro i
    induction i with
    | zero => simp [hu0]
    | succ i ih =>
      intro hi
      rw [Nat.cast_succ, add_mul, one_mul]
      have h := hf (u (i + 1)) (hu _ hi) (u i) (hu _ (by omega))
      rw [hstep] at h
      have hh := abs_add_le (f (u (i + 1)) - f (u i)) (f (u i) - f a)
      have hs := ih (by omega)
      rw [show f (u (i + 1)) - f (u i) + (f (u i) - f a) = f (u (i + 1)) - f a by ring] at hh
      linarith
  have h := hs n le_rfl
  rw [hun, abs_sub_comm] at h
  have hh : d ≤ C * (b - a)^2 / n := by
    convert h using 1
    field_simp
  have hnd := (div_lt_iff₀ hd).1 (show C * (b - a)^2 / d < n by linarith)
  exact (not_lt_of_ge ((le_div_iff₀ hn').1 hh)) (by linarith)

private lemma quantile_differences {q p F : ℝ → ℝ}
    (hF : ∀ δ, 0 < δ → δ < 1 / 2 → ∃ C > (0 : ℝ), ∀ x y, x ≤ y → δ ≤ F x →
      F y ≤ 1 - δ → y - x ≤ C * (F y - F x))
    (hb : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (s * t) ≤ F ((q s + p t) / 2) ∧
      F ((q s + p t) / 2) ≤ 1 - Real.sqrt ((1 - s) * (1 - t))) :
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, q x - p x = q y - p y := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · exact (this y hy x hx (le_of_not_ge hxy)).symm
  let δ := min x (1 - y) / 2
  have hδ : 0 < δ := div_pos (lt_min hx.1 (sub_pos.2 hy.2)) (by norm_num)
  have hδ' : δ < 1 / 2 := by dsimp [δ]; linarith [min_le_left x (1 - y), hx.2]
  have hsub : Icc x y ⊆ Icc δ (1 - δ) := by
    refine Icc_subset_Icc ?_ ?_ <;> dsimp [δ]
    · linarith [min_le_left x (1 - y), hx.1]
    · linarith [min_le_right x (1 - y), hy.2]
  obtain ⟨C, hC, hCbound⟩ := hF δ hδ hδ'
  apply const_of_quadratic hxy (show 0 ≤ C / δ by positivity)
  intro s hs t ht
  have hs' := hsub hs
  have ht' := hsub ht
  have hs0 : s ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans_le hs'.1, hs'.2.trans_lt (by linarith)⟩
  have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans_le ht'.1, ht'.2.trans_lt (by linarith)⟩
  let U := (q s + p t) / 2
  let V := (q t + p s) / 2
  let L := Real.sqrt (s * t)
  let R := 1 - Real.sqrt ((1 - s) * (1 - t))
  have hU : F U ∈ Icc L R := hb s hs0 t ht0
  have hV : F V ∈ Icc L R := by simpa [U, V, L, R, mul_comm] using hb t ht0 s hs0
  obtain ⟨hL, hR, hwidth⟩ := sqrt_band hδ hs' ht'
  have hbnd (u v : ℝ) (hu : F u ∈ Icc L R) (hv : F v ∈ Icc L R) (huv : u ≤ v) :
      v - u ≤ C * ((s - t)^2 / (2 * δ)) := by
    refine (hCbound u v huv (hL.trans hu.1) (hv.2.trans hR)).trans ?_
    exact mul_le_mul_of_nonneg_left ((sub_le_sub hv.2 hu.1).trans hwidth) hC.le
  have hUV : |U - V| ≤ C * ((s - t)^2 / (2 * δ)) := by
    rw [abs_le]
    rcases le_total U V with h | h
    · have h' := hbnd U V hU hV h
      constructor <;> linarith
    · have h' := hbnd V U hV hU h
      constructor <;> linarith
  change |(q s - p s) - (q t - p t)| ≤ _
  rw [show (q s - p s) - (q t - p t) = 2 * (U - V) by dsimp [U, V]; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (C * ((s - t)^2 / (2 * δ))) := mul_le_mul_of_nonneg_left hUV (by norm_num)
    _ = _ := by ring

private lemma shift_lowerMass {A B D : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (hd : IsCompact D) (hDv : Convex ℝ D) (ha1 : μ A = 1) (hb1 : μ B = 1) (hd1 : μ D = 1)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0)
    (hm : ∀ a ∈ A, ∀ b ∈ B, (1 / 2 : ℝ) • (a + b) ∈ D) :
    ∃ c : ℝ, ∀ x, lowerMass μ A l x = lowerMass μ B l (x - c) := by
  classical
  let F := lowerMass μ A l
  let G := lowerMass μ B l
  let H := lowerMass μ D l
  let q (s : ℝ) : ℝ := if h : s ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (exists_level μ ha ha1 l hl (Ioo_subset_Icc_self h)) else 0
  let p (s : ℝ) : ℝ := if h : s ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (exists_level μ hb hb1 l hl (Ioo_subset_Icc_self h)) else 0
  have hq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : F (q s) = s := by
    dsimp [q]; rw [dif_pos hs]; exact Classical.choose_spec (exists_level μ ha ha1 l hl (Ioo_subset_Icc_self hs))
  have hp (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : G (p s) = s := by
    dsimp [p]; rw [dif_pos hs]; exact Classical.choose_spec (exists_level μ hb hb1 l hl (Ioo_subset_Icc_self hs))
  have hdiff := quantile_differences (q := q) (p := p) (F := H)
    (fun δ hδ hδ' => mass_slope μ hd hDv hd1 l hδ hδ') (by
      intro s hs t ht
      have h := lowerMass_sandwich μ ha hb hd ha1 hb1 hd1 l hl (q s) (p t) hm
      change Real.sqrt (F (q s) * G (p t)) ≤ H ((q s + p t) / 2) ∧
        H ((q s + p t) / 2) ≤ 1 - Real.sqrt ((1 - F (q s)) * (1 - G (p t))) at h
      rwa [hq s hs, hp t ht] at h)
  let c := q (1 / 2) - p (1 / 2)
  have hc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : q s - p s = c := by
    exact hdiff s hs (1 / 2) (by norm_num)
  refine ⟨c, fun x => ?_⟩
  have hFbounds : ∀ x, F x ∈ Icc (0 : ℝ) 1 := by
    intro x; rw [show F = _ from lowerMass_cdf μ ha ha1 l]
    exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hGbounds : ∀ x, G x ∈ Icc (0 : ℝ) 1 := by
    intro x; rw [show G = _ from lowerMass_cdf μ hb hb1 l]
    exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  apply le_antisymm
  · by_contra! h
    obtain ⟨s, hGs, hsF⟩ := exists_between h
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨(hGbounds _).1.trans_lt hGs, hsF.trans_le (hFbounds _).2⟩
    have h₁ : q s < x := by
      by_contra! hn
      linarith [lowerMass_mono μ ha l hn, hq s hs]
    have h₂ : x - c < p s := by
      by_contra! hn
      linarith [lowerMass_mono μ hb l hn, hp s hs]
    linarith [hc s hs]
  · by_contra! h
    obtain ⟨s, hFs, hsG⟩ := exists_between h
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨(hFbounds _).1.trans_lt hFs, hsG.trans_le (hGbounds _).2⟩
    have h₁ : x < q s := by
      by_contra! hn
      linarith [lowerMass_mono μ ha l hn, hq s hs]
    have h₂ : p s < x - c := by
      by_contra! hn
      linarith [lowerMass_mono μ hb l hn, hp s hs]
    linarith [hc s hs]

private lemma shift_eq_means {A B : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (ha1 : μ A = 1) (hb1 : μ B = 1) (l : E →L[ℝ] ℝ) (c : ℝ)
    (hc : ∀ x, lowerMass μ A l x = lowerMass μ B l (x - c)) :
    c = l ((∫ x in A, x ∂μ) - (∫ x in B, x ∂μ)) := by
  haveI : IsProbabilityMeasure (μ.restrict A) := ⟨by simpa using ha1⟩
  haveI : IsProbabilityMeasure (μ.restrict B) := ⟨by simpa using hb1⟩
  let g : E → ℝ := fun x => l x + c
  have hg : Measurable g := (l.continuous.add continuous_const).measurable
  haveI : IsProbabilityMeasure ((μ.restrict A).map l) :=
    isProbabilityMeasure_map l.continuous.measurable.aemeasurable
  haveI : IsProbabilityMeasure ((μ.restrict B).map g) := isProbabilityMeasure_map hg.aemeasurable
  have he : (μ.restrict A).map l = (μ.restrict B).map g := by
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply l.continuous.measurable measurableSet_Iic,
      Measure.map_apply hg measurableSet_Iic,
      Measure.restrict_apply (l.continuous.measurable measurableSet_Iic),
      Measure.restrict_apply (hg measurableSet_Iic)]
    have hgx : g ⁻¹' Iic x = l ⁻¹' Iic (x - c) := by
      ext z
      change l z + c ≤ x ↔ l z ≤ x - c
      exact le_sub_iff_add_le.symm
    rw [hgx, inter_comm _ A, inter_comm _ B]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top ha.measure_lt_top.ne (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hb.measure_lt_top.ne (measure_mono inter_subset_left))).1
    exact hc x
  have hia : IntegrableOn (fun x : E => x) A μ := continuousOn_id.integrableOn_compact ha
  have hib : IntegrableOn (fun x : E => x) B μ := continuousOn_id.integrableOn_compact hb
  have hil : Integrable (l : E → ℝ) (μ.restrict B) := l.integrable_comp hib
  have hh := congrArg (fun ν : Measure ℝ => ∫ y, y ∂ν) he
  rw [integral_map (f := fun y : ℝ => y) l.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable,
    integral_map (f := fun y : ℝ => y) hg.aemeasurable continuous_id.aestronglyMeasurable] at hh
  change (∫ x, l x ∂μ.restrict A) = ∫ x, l x + c ∂μ.restrict B at hh
  rw [integral_add hil (integrable_const c), integral_const] at hh
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hh
  rw [map_sub, ← l.integral_comp_comm hia, ← l.integral_comp_comm hib]
  linarith

private lemma positive_cap {A : Set E} (ha : IsCompact A) (hAv : Convex ℝ A)
    (ha1 : μ A = 1) (l : E →L[ℝ] ℝ) {y : E} (hy : y ∈ A) {x : ℝ} (hxy : l y < x) :
    0 < lowerMass μ A l x := by
  have hμi : μ (interior A) = μ A := measure_interior_of_null_frontier (hAv.addHaar_frontier μ)
  have hi : (interior A).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, ha1] at hμi
  let U := l ⁻¹' Iio x
  have hU : IsOpen U := isOpen_Iio.preimage l.continuous
  have hycl : y ∈ closure (interior A) := by
    rw [hAv.closure_interior_eq_closure_of_nonempty_interior hi, ha.isClosed.closure_eq]
    exact hy
  have hne : (interior A ∩ U).Nonempty := by
    obtain ⟨z, hz⟩ := mem_closure_iff.1 hycl U hU hxy
    exact ⟨z, hz.2, hz.1⟩
  have hμpos := (isOpen_interior.inter hU).measure_pos μ hne
  have hsub : interior A ∩ U ⊆ A ∩ l ⁻¹' Iic x := by
    rintro z ⟨hz, hz'⟩
    refine ⟨interior_subset hz, ?_⟩
    change l z ≤ x
    exact le_of_lt (show l z < x from hz')
  exact ENNReal.toReal_pos (hμpos.trans_le (measure_mono hsub)).ne'
    (ne_top_of_le_ne_top ha.measure_lt_top.ne (measure_mono inter_subset_left))

lemma normalized_translate_subset {A B D : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (hd : IsCompact D) (hAv : Convex ℝ A) (hBv : Convex ℝ B) (hDv : Convex ℝ D)
    (ha1 : μ A = 1) (hb1 : μ B = 1) (hd1 : μ D = 1)
    (hm : ∀ a ∈ A, ∀ b ∈ B, (1 / 2 : ℝ) • (a + b) ∈ D) :
    ∃ v : E, A ⊆ v +ᵥ B := by
  let v : E := (∫ x in A, x ∂μ) - (∫ x in B, x ∂μ)
  refine ⟨v, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨l, x, hly, hB⟩ := geometric_hahn_banach_point_closed (hBv.vadd v) (hb.vadd v).isClosed hn
  have hBne : B.Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hb1
  have hl : l ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := hBne
    have hh := hB (v +ᵥ z) (vadd_mem_vadd_set hz)
    simp [h] at hly hh
    linarith
  obtain ⟨c, hc⟩ := shift_lowerMass μ ha hb hd hDv ha1 hb1 hd1 l hl hm
  have hcv : c = l v := shift_eq_means μ ha hb ha1 hb1 l c hc
  have hzero : lowerMass μ B l (x - c) = 0 := by
    have he : B ∩ l ⁻¹' Iic (x - c) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro z ⟨hz, hz'⟩
      have hh := hB (v +ᵥ z) (vadd_mem_vadd_set hz)
      change x < l (v + z) at hh
      rw [map_add, ← hcv] at hh
      have hh' : l z ≤ x - c := hz'
      linarith
    simp [lowerMass, he]
  exact (positive_cap μ ha hAv ha1 l hy hly).ne' ((hc x).trans hzero)

lemma compact_isodiametric_rigidity (r : ℝ) (hr : 0 < r) {K : Set E} (hK : IsCompact K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ r)
    (hvol : μ (closedBall 0 (r / 2)) ≤ μ K) : ∃ c, K ⊆ closedBall c (r / 2) := by
  let H := closure (convexHull ℝ K)
  have hHv : Convex ℝ H := (convex_convexHull ℝ K).closure
  have hHc : IsCompact H := (isBounded_convexHull.2 hK.isBounded).isCompact_closure
  have hKH : K ⊆ H := (subset_convexHull ℝ K).trans subset_closure
  have hHd : diam H ≤ r := by
    rw [show H = closure (convexHull ℝ K) from rfl, diam_closure, convexHull_diam]
    exact diam_le_of_forall_dist_le hr.le hdiam
  let D := (1 / 2 : ℝ) • (H + (-H))
  have hDc : IsCompact D := (hHc.add hHc.neg).smul _
  have hDv : Convex ℝ D := (hHv.add hHv.neg).smul _
  have hmid : ∀ x ∈ H, ∀ y ∈ -H, (1 / 2 : ℝ) • (x + y) ∈ D :=
    fun x hx y hy => ⟨x + y, add_mem_add hx hy, rfl⟩
  have hDB : D ⊆ closedBall 0 (r / 2) := by
    rintro z ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hy' : -y ∈ H := hy
    have hxyd := (dist_le_diam_of_mem hHc.isBounded hx hy').trans hHd
    have hn : ‖x + y‖ ≤ r := by simpa [dist_eq_norm, sub_eq_add_neg] using hxyd
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hNeg : μ (-H) = μ H := Measure.measure_neg μ H
  have hHD : μ H ≤ μ D := by
    have hh := midpoint_bm μ hHc hHc.neg hDc hmid
    change Real.sqrt ((μ H).toReal * (μ (-H)).toReal) ≤ (μ D).toReal at hh
    rw [hNeg, ← pow_two, Real.sqrt_sq ENNReal.toReal_nonneg] at hh
    exact (ENNReal.toReal_le_toReal hHc.measure_lt_top.ne hDc.measure_lt_top.ne).1 hh
  have hBH := hvol.trans (measure_mono hKH)
  have hDH := (measure_mono hDB).trans hBH
  have hEq : μ D = μ H := le_antisymm hDH hHD
  have hH0 : μ H ≠ 0 := (lt_of_lt_of_le (measure_closedBall_pos μ (0 : E) (by linarith)) hBH).ne'
  let ν := (μ H)⁻¹ • μ
  haveI : ν.IsAddHaarMeasure := IsAddHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.2 hHc.measure_lt_top.ne) (ENNReal.inv_ne_top.2 hH0)
  have hHν : ν H = 1 := by
    change (μ H)⁻¹ * μ H = 1
    exact ENNReal.inv_mul_cancel hH0 hHc.measure_lt_top.ne
  have hBν : ν (-H) = 1 := by change (μ H)⁻¹ * μ (-H) = 1; rw [hNeg]; exact hHν
  have hDν : ν D = 1 := by change (μ H)⁻¹ * μ D = 1; rw [hEq]; exact hHν
  obtain ⟨v, hv⟩ := normalized_translate_subset ν hHc hHc.neg hDc hHv hHv.neg hDv hHν hBν hDν hmid
  refine ⟨(1 / 2 : ℝ) • v, ?_⟩
  intro x hx
  have hxH := hKH hx
  have hxv := hv hxH
  obtain ⟨y, hy, hxy⟩ := Set.mem_vadd_set.1 hxv
  have hyH : -y ∈ H := hy
  have hxy' : x = v + y := hxy.symm
  have hdist := (dist_le_diam_of_mem hHc.isBounded hxH hyH).trans hHd
  have hvect : x - (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (x - (-y)) := by
    rw [hxy']; module
  rw [mem_closedBall, dist_eq_norm, hvect, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [dist_eq_norm] at hdist
  linarith

end

end IsoRigidity

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology Pointwise

namespace IsoStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def smallDiameter (r : ℝ) (S : Set E) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r

private lemma isClosed_smallDiameter (r : ℝ) :
    IsClosed {K : NonemptyCompacts E | smallDiameter r (K : Set E)} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro K hK
  have hK' : ¬ smallDiameter r (K : Set E) := hK
  unfold smallDiameter at hK'
  push Not at hK'
  obtain ⟨x, hx, y, hy, hxy⟩ := hK'
  let d := (dist x y - r) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  let U := {L : NonemptyCompacts E | ((L : Set E) ∩ ball x d).Nonempty}
  let V := {L : NonemptyCompacts E | ((L : Set E) ∩ ball y d).Nonempty}
  have ho : IsOpen (U ∩ V) :=
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen isOpen_ball).inter
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen isOpen_ball)
  refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨x, hx, mem_ball_self hd⟩,
    ⟨y, hy, mem_ball_self hd⟩⟩) ?_
  rintro L ⟨⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ h
  have hab := h a ha b hb
  have hd₁ : dist a x < d := hax
  have hd₂ : dist b y < d := hby
  have h₁ := dist_triangle x a y
  have h₂ := dist_triangle a b y
  rw [dist_comm x a] at h₁
  dsimp [d] at hd₁ hd₂
  linarith

private lemma measure_usc : UpperSemicontinuous (fun K : NonemptyCompacts E => μ (K : Set E)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro v
  apply isOpen_iff_mem_nhds.2
  intro K hK
  obtain ⟨U, hKU, hUo, hμU⟩ := K.isCompact.exists_isOpen_lt_of_lt v hK
  exact Filter.mem_of_superset ((NonemptyCompacts.isOpen_subsets_of_isOpen hUo).mem_nhds hKU)
    (fun L hL => (measure_mono hL).trans_lt hμU)

def Rigidity (r : ℝ) : Prop :=
  ∀ K : NonemptyCompacts E, smallDiameter r (K : Set E) →
    μ (closedBall 0 (r / 2)) ≤ μ (K : Set E) →
    ∃ c, (K : Set E) ⊆ closedBall c (r / 2)

private lemma gap_confinement (r : ℝ) (hV : 0 < μ (closedBall 0 (r / 2)))
    (hRig : Rigidity μ r) (η : ℝ) (hη : 0 < η) :
    ∃ v < μ (closedBall 0 (r / 2)),
      ∀ K : NonemptyCompacts E, (K : Set E) ⊆ closedBall 0 r →
        smallDiameter r (K : Set E) → v < μ (K : Set E) →
        ∃ c, (K : Set E) ⊆ ball c (r / 2 + η) := by
  classical
  let Good := {K : NonemptyCompacts E | ∃ c, (K : Set E) ⊆ ball c (r / 2 + η)}
  have hGood : IsOpen Good := by
    have hG : Good = ⋃ c : E, {K : NonemptyCompacts E | (K : Set E) ⊆ ball c (r / 2 + η)} := by
      ext K
      simp [Good]
    rw [hG]
    exact isOpen_iUnion (fun c => NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_ball)
  let Bad := {K : NonemptyCompacts E | (K : Set E) ⊆ closedBall 0 r} ∩
    ({K : NonemptyCompacts E | smallDiameter r (K : Set E)} ∩ Goodᶜ)
  have hBad : IsCompact Bad :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : E) r)).inter_right
      ((isClosed_smallDiameter r).inter hGood.isClosed_compl)
  by_cases hn : Bad.Nonempty
  · obtain ⟨K, hKB, hKm⟩ := UpperSemicontinuousOn.exists_isMaxOn hn hBad
      ((measure_usc μ).upperSemicontinuousOn Bad)
    refine ⟨μ (K : Set E), ?_, fun L hL₁ hL₂ hL₃ => ?_⟩
    · apply lt_of_not_ge
      intro hVle
      obtain ⟨c, hc⟩ := hRig K hKB.2.1 hVle
      exact hKB.2.2 ⟨c, hc.trans (closedBall_subset_ball (by linarith))⟩
    by_contra h
    exact (not_lt_of_ge (hKm (show L ∈ Bad from ⟨hL₁, hL₂, h⟩))) hL₃
  · refine ⟨0, hV, fun K hK₁ hK₂ _ => ?_⟩
    by_contra h
    exact hn ⟨K, hK₁, hK₂, h⟩

private lemma confinement (r : ℝ) (hr : 0 < r) (hRig : Rigidity μ r)
    (η : ℝ) (hη : 0 < η) :
    ∃ v < μ (closedBall 0 (r / 2)),
      ∀ S : Set E, smallDiameter r S → v < μ S →
        ∃ c, S ⊆ closedBall c (r / 2 + η) := by
  obtain ⟨v, hv, hconf⟩ := gap_confinement μ r (measure_closedBall_pos μ 0 (by linarith)) hRig η hη
  refine ⟨v, hv, ?_⟩
  intro S hs hvS
  obtain ⟨x, hx⟩ : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he, measure_empty] at hvS
    exact not_lt_zero hvS
  let T := (fun z => x + z) ⁻¹' S
  have hsub : T ⊆ closedBall 0 r := by
    intro z hz
    have hh := hs (x + z) hz x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  have hTdiam : smallDiameter r (closure T) := by
    intro y hy z hz
    have ht := map_mem_closure₂ (u := Iic r) continuous_dist hy hz (fun u hu w hw => by
      change dist u w ≤ r
      simpa using hs (x + u) hu (x + w) hw)
    rwa [isClosed_Iic.closure_eq] at ht
  have hTc : IsCompact (closure T) := (isCompact_closedBall (0 : E) r).of_isClosed_subset
    isClosed_closure (closure_minimal hsub isClosed_closedBall)
  have hTne : (closure T).Nonempty := ⟨0, subset_closure (by simpa [T] using hx)⟩
  let K : NonemptyCompacts E := ⟨⟨closure T, hTc⟩, hTne⟩
  have hTv : μ T = μ S := measure_preimage_add μ x S
  obtain ⟨c, hc⟩ := hconf K (closure_minimal hsub isClosed_closedBall) hTdiam
    (hvS.trans_le (hTv ▸ measure_mono subset_closure))
  refine ⟨x + c, fun z hz => ?_⟩
  have hcancel : x + (z - x) = z := by abel
  have hz' : z - x ∈ T := by change x + (z - x) ∈ S; rwa [hcancel]
  have hd : dist (z - x) c < r / 2 + η := hc (subset_closure hz')
  have hdist : dist (z - x) c = dist z (x + c) := by
    simpa only [hcancel] using (dist_add_left x (z - x) c).symm
  exact (hdist ▸ hd).le

private lemma symmDiff_le_ball (r η : ℝ) (hη : 0 ≤ η) (S : Set E)
    (hS : NullMeasurableSet S μ) {c : E} (hc : S ⊆ closedBall c (r / 2 + η)) :
    μ (symmDiff S (closedBall c (r / 2))) ≤
      (μ (closedBall 0 (r / 2 + η)) - μ S) +
        (μ (closedBall 0 (r / 2 + η)) - μ (closedBall 0 (r / 2))) := by
  let B := closedBall c (r / 2)
  let A := closedBall c (r / 2 + η)
  have hBA : B ⊆ A := closedBall_subset_closedBall (by linarith)
  have hdiff : symmDiff S B ⊆ (A \ S) ∪ (A \ B) := by
    rintro z (h | h)
    · exact Or.inr ⟨hc h.1, h.2⟩
    · exact Or.inl ⟨hBA h.1, h.2⟩
  have hm := (measure_mono (μ := μ) hdiff).trans (measure_union_le (A \ S) (A \ B))
  rw [measure_sdiff hc hS (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hc)),
    measure_sdiff hBA isClosed_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne] at hm
  simpa only [A, B, Measure.addHaar_closedBall_center] using hm

private lemma tendsto_ball (r : ℝ) (hr : 0 < r) :
    Tendsto (fun η => μ (closedBall 0 (r / 2 + η))) (𝓝 0) (𝓝 (μ (closedBall 0 (r / 2)))) := by
  have hp : Tendsto (fun η : ℝ => ENNReal.ofReal ((r / 2 + η) ^ Module.finrank ℝ E) *
      μ (closedBall 0 1)) (𝓝 0) (𝓝 (ENNReal.ofReal ((r / 2) ^ Module.finrank ℝ E) *
        μ (closedBall 0 1))) := by
    have hcont : Continuous fun η : ℝ => ENNReal.ofReal ((r / 2 + η) ^ Module.finrank ℝ E) := by
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using ENNReal.Tendsto.mul_const (hcont.continuousAt (x := (0 : ℝ))).tendsto
      (Or.inr (measure_closedBall_lt_top (μ := μ) (x := (0 : E)) (r := 1)).ne)
  rw [Measure.addHaar_closedBall' μ 0 (by linarith : 0 ≤ r / 2)]
  refine hp.congr' ?_
  filter_upwards [Ioi_mem_nhds (show -(r / 2) < (0 : ℝ) by linarith)] with η hη
  exact (Measure.addHaar_closedBall' μ 0 (by linarith [show -(r / 2) < η from hη])).symm

def Eligible (r ε : ℝ) (S : Set E) : Prop :=
  NullMeasurableSet S μ ∧ smallDiameter r S ∧
    μ S = ENNReal.ofReal (1 - ε) * μ (closedBall 0 (r / 2))

private lemma eventually_small (r : ℝ) (hr : 0 < r) (hRig : Rigidity μ r)
    (t : ℝ≥0∞) (ht : 0 < t) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ S : Set E, Eligible μ r ε S →
      ∃ c, μ (symmDiff S (closedBall c (r / 2))) < t := by
  let V := μ (closedBall 0 (r / 2))
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hmass : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 - ε) * V) (𝓝 0) (𝓝 V) := by
    have hcont : Continuous fun ε : ℝ => ENNReal.ofReal (1 - ε) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using ENNReal.Tendsto.mul_const (hcont.continuousAt (x := (0 : ℝ))).tendsto (Or.inr hV)
  have hsmall : Tendsto (fun η => (μ (closedBall 0 (r / 2 + η)) - V) +
      (μ (closedBall 0 (r / 2 + η)) - V)) (𝓝 0) (𝓝 0) := by
    have hh := ENNReal.Tendsto.sub (tendsto_ball μ r hr) (tendsto_const_nhds (x := V)) (Or.inr hV)
    simpa [V] using hh.add hh
  have hnear := hsmall.eventually_lt_const ht
  obtain ⟨η, hη, hηt⟩ : ∃ η : ℝ, 0 < η ∧
      (μ (closedBall 0 (r / 2 + η)) - V) + (μ (closedBall 0 (r / 2 + η)) - V) < t := by
    have he := hnear.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    exact ((eventually_mem_nhdsWithin.and he).exists)
  obtain ⟨v, hv, hconf⟩ := confinement μ r hr hRig η hη
  have hbound : Tendsto (fun ε : ℝ =>
      (μ (closedBall 0 (r / 2 + η)) - ENNReal.ofReal (1 - ε) * V) +
        (μ (closedBall 0 (r / 2 + η)) - V)) (𝓝 0)
      (𝓝 ((μ (closedBall 0 (r / 2 + η)) - V) + (μ (closedBall 0 (r / 2 + η)) - V))) :=
    (ENNReal.Tendsto.sub tendsto_const_nhds hmass (Or.inr hV)).add tendsto_const_nhds
  filter_upwards [hmass.eventually_const_lt hv, hbound.eventually_lt_const hηt] with ε hεv hεt S hS
  obtain ⟨c, hc⟩ := hconf S hS.2.1 (hS.2.2.symm ▸ hεv)
  refine ⟨c, (symmDiff_le_ball μ r η hη.le S hS.1 hc).trans_lt ?_⟩
  rwa [hS.2.2]

noncomputable def defect (r ε : ℝ) : ℝ≥0∞ :=
  ⨆ S : {S : Set E // Eligible μ r ε S}, ⨅ c : E, μ (symmDiff (S : Set E) (closedBall c (r / 2)))

private lemma defect_ne_top (r ε : ℝ) : defect μ r ε ≠ ⊤ := by
  let V := μ (closedBall 0 (r / 2))
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have H : defect μ r ε ≤ ENNReal.ofReal (1 - ε) * V + V := by
    refine iSup_le (fun S => (iInf_le _ 0).trans ?_)
    have hu := (measure_mono (μ := μ) (Set.symmDiff_subset_union (s := (S : Set E))
      (t := closedBall 0 (r / 2)))).trans (measure_union_le _ _)
    rw [S.property.2.2] at hu
    exact hu
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV, hV⟩) H

lemma conditional_stability (r : ℝ) (hr : 0 < r) (hRig : Rigidity μ r) :
    ∃ f : ℝ → ℝ≥0, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ S : Set E, Eligible μ r ε S →
        ∃ c, μ (symmDiff S (closedBall c (r / 2))) ≤ (f ε : ℝ≥0∞) := by
  have hd : Tendsto (defect μ r) (𝓝 (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
    obtain ⟨b, hb, hba⟩ := exists_between ha
    filter_upwards [eventually_small μ r hr hRig b hb] with ε hε
    refine lt_of_le_of_lt (iSup_le (fun S => ?_)) hba
    obtain ⟨c, hc⟩ := hε S S.property
    exact (iInf_le _ c).trans hc.le
  let f : ℝ → ℝ≥0 := fun ε => (defect μ r ε).toNNReal + Real.toNNReal ε
  refine ⟨f, ?_, ?_⟩
  · have hm := (ENNReal.tendsto_toNNReal (a := 0) ENNReal.zero_ne_top).comp hd
    have he := continuous_real_toNNReal.continuousAt (x := (0 : ℝ)).tendsto
    simpa [f, Function.comp_def] using (hm.add he).mono_left nhdsWithin_le_nhds
  · intro ε hε S hS
    have hf : (f ε : ℝ≥0∞) = defect μ r ε + ENNReal.ofReal ε := by
      simp [f, ENNReal.coe_toNNReal (defect_ne_top μ r ε), ENNReal.ofReal]
    have hlt : defect μ r ε < (f ε : ℝ≥0∞) := by
      rw [hf]
      exact ENNReal.lt_add_right (defect_ne_top μ r ε) (ENNReal.ofReal_pos.2 hε.1).ne'
    refine by_contra (fun hc => ?_)
    push Not at hc
    refine hlt.not_ge (le_trans (le_iInf (fun c => (hc c).le)) ?_)
    exact le_iSup (fun S : {S : Set E // Eligible μ r ε S} =>
      ⨅ c : E, μ (symmDiff (S : Set E) (closedBall c (r / 2)))) ⟨S, hS⟩

end IsoStability

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_114369.main := by
  intro E _ _ _ _ _ μ _ r hr
  have hRigid : IsoStability.Rigidity μ r :=
    fun K hK hV => IsoRigidity.compact_isodiametric_rigidity μ r hr K.isCompact hK hV
  obtain ⟨f, hf, h⟩ := IsoStability.conditional_stability μ r hr hRigid
  exact ⟨f, hf, fun ε hε S hn hd hv => h ε hε S ⟨hn, hd, hv⟩⟩
