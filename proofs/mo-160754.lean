import OMAStatements.S_mo_160754

/-
Planar almost-symmetry inequality (MathOverflow 160754, Question 3).
Adapted from Shubham Milind Phal and Gemini, Apache 2.0:
https://github.com/shubhamphal/mathoverflow-160754/tree/25cf28d9816b1b91acfaf3f327091ca5a58d5563
The source modules are combined here; results unnecessary for the comparison are
omitted, and the definitions of the disk, shell, and measure are those of OMA.
-/

namespace PlanarAlmostSymmetry

open OMA.S_mo_160754 (disk Rset rho)

open MeasureTheory Metric Set Filter Real
open ENNReal (continuous_ofReal measurable_ofReal ofReal ofReal_add ofReal_eq_ofReal_iff
  ofReal_inv_of_pos ofReal_le_ofReal ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top
  ofReal_mul ofReal_ne_top ofReal_ofNat ofReal_pos ofReal_toReal ofReal_zero tendsto_toReal toReal
  toReal_add toReal_mono toReal_mul toReal_nonneg toReal_ofReal toReal_pos toReal_pow)
open scoped Pointwise ENNReal Topology Matrix

-- The planar symmetric Blaschke–Santaló inequality and the Ermakov–Pinney bound.

private lemma brunn_minkowski_compact_1d {A B: Set ℝ}
    (hAc: IsCompact A) (hBc: IsCompact B) (hAn: A.Nonempty) (hBn: B.Nonempty) :
    volume A+volume B ≤ volume (A+B) := by
  let a1: ℝ := sSup A
  let b0: ℝ := sInf B
  have ha1: a1 ∈ A := hAc.sSup_mem hAn
  have hb0: b0 ∈ B := hBc.sInf_mem hBn
  let S1: Set ℝ := (fun x => x+b0) '' A
  let S2: Set ℝ := (fun y => a1+y) '' B
  have hsub: S1 ∪ (S2 \ {a1+b0}) ⊆ A+B := by
    rintro z (⟨x, hx, rfl⟩ | ⟨⟨y, hy, rfl⟩, -⟩)
    · exact Set.add_mem_add hx hb0
    · exact Set.add_mem_add ha1 hy
  have hdisj: Disjoint S1 (S2 \ {a1+b0}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨⟨y, hy, heq⟩, hne⟩
    apply hne
    have hxa: x ≤ a1 := le_csSup hAc.bddAbove hx
    have hby: b0 ≤ y := csInf_le hBc.bddBelow hy
    have heq': a1+y = x+b0 := heq
    rw [Set.mem_singleton_iff]
    linarith
  have hm2: MeasurableSet (S2 \ {a1+b0}) :=
    (hBc.image (continuous_const.add continuous_id)).isClosed.measurableSet.diff
      (measurableSet_singleton _)
  have hv1: volume S1 = volume A := by
    simp [S1, image_add_right, measure_preimage_add_right]
  have hv2: volume (S2 \ {a1+b0}) = volume B := by
    rw [measure_sdiff_null volume_singleton]
    have: S2 = (fun y => a1+y) '' B := rfl
    rw [this, image_add_left, measure_preimage_add]
  calc volume A+volume B
      = volume S1+volume (S2 \ {a1+b0}) := by rw [hv1, hv2]
    _ = volume (S1 ∪ (S2 \ {a1+b0})) := (measure_union hdisj hm2).symm
    _ ≤ volume (A+B) := measure_mono hsub

private lemma volume_midpoint_ge {A B C: Set ℝ}
    (hAm: MeasurableSet A) (hBm: MeasurableSet B)
    (hAn: A.Nonempty) (hBn: B.Nonempty)
    (hsub: ∀ x ∈ A, ∀ y ∈ B, (x+y)/2 ∈ C) :
    (volume A+volume B)/2 ≤ volume C := by
  have hcompact: ∀ KA KB: Set ℝ, IsCompact KA → IsCompact KB →
      KA.Nonempty → KB.Nonempty → KA ⊆ A → KB ⊆ B →
      (volume KA+volume KB)/2 ≤ volume C := by
    intro KA KB hKAc hKBc hKAn hKBn hKAs hKBs
    have hmid: (2⁻¹: ℝ)•(KA+KB) ⊆ C := by
      rintro _ ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      change (2⁻¹: ℝ)*(x+y) ∈ C
      rw [show (2⁻¹: ℝ)*(x+y) = (x+y)/2 by ring]
      exact hsub x (hKAs hx) y (hKBs hy)
    have hbm := brunn_minkowski_compact_1d hKAc hKBc hKAn hKBn
    have hsmul: volume ((2⁻¹: ℝ)•(KA+KB)) = volume (KA+KB)/2 := by
      rw [Measure.addHaar_smul volume (2⁻¹: ℝ) (KA+KB), abs_of_pos (by norm_num)]
      have h2: ofReal (2⁻¹: ℝ) = (2: ℝ≥0∞)⁻¹ := by
        rw [ofReal_inv_of_pos (by norm_num), ofReal_ofNat]
      rw [Module.finrank_self, pow_one, h2, ENNReal.div_eq_inv_mul]
    calc (volume KA+volume KB)/2
        ≤ volume (KA+KB)/2 := ENNReal.div_le_div_right hbm 2
      _ = volume ((2⁻¹: ℝ)•(KA+KB)) := hsmul.symm
      _ ≤ volume C := measure_mono hmid
  obtain ⟨x0, hx0⟩ := hAn
  obtain ⟨y0, hy0⟩ := hBn
  have hA_fix: ∀ KB: Set ℝ, IsCompact KB → KB.Nonempty → KB ⊆ B →
      volume A+volume KB ≤ 2*volume C := by
    intro KB hKBc hKBn hKBs
    have hstep: ∀ u < volume A, u+volume KB ≤ 2*volume C := by
      intro u hu
      obtain ⟨KA, hKAs, hKAc, huKA⟩ := hAm.exists_lt_isCompact hu
      have h1 := hcompact (insert x0 KA) KB (hKAc.insert x0) hKBc (insert_nonempty _ _) hKBn
        (insert_subset hx0 hKAs) hKBs
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm] at h1
      exact (add_le_add_left (huKA.le.trans (measure_mono (subset_insert x0 KA))) _).trans h1
    by_cases hA0: volume A = 0
    · rw [hA0, zero_add]
      have h1 := hcompact {x0} KB isCompact_singleton hKBc (singleton_nonempty x0) hKBn
        (singleton_subset_iff.mpr hx0) hKBs
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm] at h1
      simpa using h1
    · have hne: Nonempty {u: ℝ≥0∞ // u < volume A} := ⟨⟨0, pos_iff_ne_zero.mpr hA0⟩⟩
      have hAeq: volume A = ⨆ u: {u: ℝ≥0∞ // u < volume A}, u.1 :=
        le_antisymm (le_of_forall_lt fun u hu =>
          lt_of_lt_of_le (exists_between hu).choose_spec.1
            (le_iSup (fun s: {u // u < volume A} => s.1)
              ⟨_, (exists_between hu).choose_spec.2⟩))
          (iSup_le fun u => u.2.le)
      rw [hAeq, ENNReal.iSup_add]
      exact iSup_le fun u => hstep u.1 u.2
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  by_cases hB0: volume B = 0
  · rw [hB0, add_zero]
    simpa using hA_fix {y0} isCompact_singleton (singleton_nonempty y0)
      (singleton_subset_iff.mpr hy0)
  · have hne: Nonempty {v: ℝ≥0∞ // v < volume B} := ⟨⟨0, pos_iff_ne_zero.mpr hB0⟩⟩
    have hBeq: volume B = ⨆ v: {v: ℝ≥0∞ // v < volume B}, v.1 :=
      le_antisymm (le_of_forall_lt fun v hv =>
        lt_of_lt_of_le (exists_between hv).choose_spec.1
          (le_iSup (fun s: {v // v < volume B} => s.1)
            ⟨_, (exists_between hv).choose_spec.2⟩))
        (iSup_le fun v => v.2.le)
    rw [hBeq, ENNReal.add_iSup]
    refine iSup_le fun v => ?_
    obtain ⟨KB, hKBs, hKBc, hvKB⟩ := hBm.exists_lt_isCompact v.2
    exact (add_le_add_right (hvKB.le.trans (measure_mono (subset_insert y0 KB))) _).trans
      (hA_fix (insert y0 KB) (hKBc.insert y0) (insert_nonempty _ _) (insert_subset hy0 hKBs))

private lemma prekopa_leindler_1d {f g h: ℝ → ℝ}
    (hfm: Measurable f) (hgm: Measurable g) (hhm: Measurable h)
    (hf0: ∀ x, 0 ≤ f x) (hg0: ∀ y, 0 ≤ g y) (hh0: ∀ z, 0 ≤ h z)
    (hfb: BddAbove (range f)) (hgb: BddAbove (range g))
    (hfg: ∀ x y, f x*g y ≤ h ((x+y)/2)^2) :
    (∫⁻ x, ofReal (f x))*(∫⁻ y, ofReal (g y)) ≤
      (∫⁻ z, ofReal (h z))^2 := by
  let Mf: ℝ := sSup (range f)
  let Mg: ℝ := sSup (range g)
  by_cases hMf0: Mf ≤ 0
  · have hf_zero: ∀ x, f x = 0 := fun x =>
      le_antisymm ((le_csSup hfb (mem_range_self x)).trans hMf0) (hf0 x)
    simp [hf_zero]
  by_cases hMg0: Mg ≤ 0
  · have hg_zero: ∀ y, g y = 0 := fun y =>
      le_antisymm ((le_csSup hgb (mem_range_self y)).trans hMg0) (hg0 y)
    simp [hg_zero]
  have hMf0': 0 < Mf := not_le.mp hMf0
  have hMg0': 0 < Mg := not_le.mp hMg0
  clear hMf0 hMg0; rename' hMf0' => hMf0, hMg0' => hMg0
  let F: ℝ → ℝ := fun x => f x/Mf
  let G: ℝ → ℝ := fun y => g y/Mg
  let S: ℝ := √(Mf*Mg)
  have hS: 0 < S := sqrt_pos.mpr (mul_pos hMf0 hMg0)
  let H: ℝ → ℝ := fun z => h z/S
  have hlayer: ∀ u: ℝ → ℝ, Measurable u → (∀ x, 0 ≤ u x) →
      ∫⁻ x, ofReal (u x) = ∫⁻ t in Ioi (0: ℝ), volume {x | t ≤ u x} := by
    intro u hum hu0
    exact lintegral_eq_lintegral_meas_le volume (Eventually.of_forall hu0) hum.aemeasurable
  have hsub_meas: ∀ t ∈ Ioo (0: ℝ) 1,
      (volume {x | t ≤ F x}+volume {y | t ≤ G y})/2 ≤ volume {z | t ≤ H z} := by
    intro t ⟨ht0, ht1⟩
    have hFn: {x | t ≤ F x}.Nonempty := by
      have: t*Mf < Mf := mul_lt_of_lt_one_left hMf0 ht1
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) this
      exact ⟨x, (le_div_iff₀ hMf0).mpr hx.le⟩
    have hGn: {y | t ≤ G y}.Nonempty := by
      have: t*Mg < Mg := mul_lt_of_lt_one_left hMg0 ht1
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty g) this
      exact ⟨y, (le_div_iff₀ hMg0).mpr hy.le⟩
    apply volume_midpoint_ge (measurableSet_le measurable_const (hfm.div_const Mf))
      (measurableSet_le measurable_const (hgm.div_const Mg)) hFn hGn
    intro x hx y hy
    change t ≤ h ((x+y)/2)/S
    rw [le_div_iff₀ hS]
    have hx': t*Mf ≤ f x := (le_div_iff₀ hMf0).mp hx
    have hy': t*Mg ≤ g y := (le_div_iff₀ hMg0).mp hy
    have hprod: (t*S)^2 ≤ h ((x+y)/2)^2 := by
      calc (t*S)^2 = t^2*(Mf*Mg) := by
            rw [mul_pow, sq_sqrt (mul_pos hMf0 hMg0).le]
        _ = (t*Mf)*(t*Mg) := by ring
        _ ≤ f x*g y := mul_le_mul hx' hy' (mul_nonneg ht0.le hMg0.le) (hf0 x)
        _ ≤ h ((x+y)/2)^2 := hfg x y
    exact le_of_sq_le_sq hprod (hh0 _)
  have hF_le1: ∀ x, F x ≤ 1 := fun x =>
    (div_le_one hMf0).mpr (le_csSup hfb (mem_range_self x))
  have hG_le1: ∀ y, G y ≤ 1 := fun y =>
    (div_le_one hMg0).mpr (le_csSup hgb (mem_range_self y))
  have hF_int: ∫⁻ x, ofReal (F x) =
      ∫⁻ t in Ioo (0: ℝ) 1, volume {x | t ≤ F x} := by
    rw [hlayer F (hfm.div_const _) (fun x => div_nonneg (hf0 x) hMf0.le)]
    have hsplit: Ioi (0: ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · exact fun ht => if h1: t < 1 then Or.inl ⟨ht, h1⟩ else Or.inr (le_of_not_gt h1)
      · rintro (⟨ht, -⟩ | h1)
        · exact ht
        · linarith
    rw [hsplit,
      lintegral_union measurableSet_Ici (disjoint_left.mpr fun t h1 h2 =>
        by change 0 < t ∧ t < 1 at h1; change 1 ≤ t at h2; linarith)]
    have hzero: ∫⁻ t in Ici (1: ℝ), volume {x | t ≤ F x} = 0 := by
      have: ∫⁻ t in Ioi (1: ℝ), volume {x | t ≤ F x} = 0 := by
        apply setLIntegral_eq_zero measurableSet_Ioi
        intro t ht
        have hemp: {x | t ≤ F x} = ∅ := by
          ext x; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_le]
          exact (hF_le1 x).trans_lt ht
        simp [hemp]
      rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    rw [hzero, add_zero]
  have hG_int: ∫⁻ y, ofReal (G y) =
      ∫⁻ t in Ioo (0: ℝ) 1, volume {y | t ≤ G y} := by
    rw [hlayer G (hgm.div_const _) (fun y => div_nonneg (hg0 y) hMg0.le)]
    have hsplit: Ioi (0: ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · exact fun ht => if h1: t < 1 then Or.inl ⟨ht, h1⟩ else Or.inr (le_of_not_gt h1)
      · rintro (⟨ht, -⟩ | h1)
        · exact ht
        · linarith
    rw [hsplit,
      lintegral_union measurableSet_Ici (disjoint_left.mpr fun t h1 h2 =>
        by change 0 < t ∧ t < 1 at h1; change 1 ≤ t at h2; linarith),
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hzero: ∫⁻ t in Ioi (1: ℝ), volume {y | t ≤ G y} = 0 := by
      apply setLIntegral_eq_zero measurableSet_Ioi
      intro t ht
      have hemp: {y | t ≤ G y} = ∅ := by
        ext y; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_le]
        exact (hG_le1 y).trans_lt ht
      simp [hemp]
    rw [hzero, add_zero]
  clear hF_le1 hG_le1; have hH_ge: ∫⁻ t in Ioo (0: ℝ) 1, volume {z | t ≤ H z} ≤
      ∫⁻ z, ofReal (H z) := by
    rw [hlayer H (hhm.div_const _) (fun z => div_nonneg (hh0 z) hS.le)]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  have hsum: (∫⁻ x, ofReal (F x))+(∫⁻ y, ofReal (G y)) ≤
      2*∫⁻ z, ofReal (H z) := by
    rw [hF_int, hG_int]
    have hmeasF: Measurable (fun t: ℝ => volume {x | t ≤ F x}) :=
      Antitone.measurable fun a b hab => measure_mono fun x hx => hab.trans hx
    have hmeasG: Measurable (fun t: ℝ => volume {y | t ≤ G y}) :=
      Antitone.measurable fun a b hab => measure_mono fun y hy => hab.trans hy
    rw [← lintegral_add_left hmeasF]
    calc ∫⁻ t in Ioo (0: ℝ) 1, (volume {x | t ≤ F x}+volume {y | t ≤ G y})
        ≤ ∫⁻ t in Ioo (0: ℝ) 1, 2*volume {z | t ≤ H z} := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro t ht
          have := hsub_meas t ht
          rwa [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm] at this
      _ = 2*∫⁻ t in Ioo (0: ℝ) 1, volume {z | t ≤ H z} := lintegral_const_mul' 2 _ (by simp)
      _ ≤ 2*∫⁻ z, ofReal (H z) := mul_le_mul_right hH_ge 2

  clear hlayer hsub_meas; have hamgm: ∀ a b: ℝ≥0∞, 4*(a*b) ≤ (a+b)^2 := by
    intro a b
    by_cases ha: a = ⊤
    · subst ha
      by_cases hb: b = 0
      · simp [hb]
      · simp [sq]
    by_cases hb: b = ⊤
    · subst hb
      by_cases ha0: a = 0
      · simp [ha0]
      · simp [sq]
    lift a to NNReal using ha
    lift b to NNReal using hb
    have: 4*(a.1*b.1) ≤ (a.1+b.1)^2 := by nlinarith [sq_nonneg (a.1-b.1)]
    have hnn: (4: NNReal)*(a*b) ≤ (a+b)^2 := by exact_mod_cast this
    exact_mod_cast hnn
  let If := ∫⁻ x, ofReal (f x)
  let Ig := ∫⁻ y, ofReal (g y)
  let Ih := ∫⁻ z, ofReal (h z)
  have hF_eq: ∫⁻ x, ofReal (F x) = ofReal Mf⁻¹*If := by
    simp_rw [F, div_eq_inv_mul, ofReal_mul (inv_nonneg.mpr hMf0.le)]
    exact lintegral_const_mul _ hfm.ennreal_ofReal
  have hG_eq: ∫⁻ y, ofReal (G y) = ofReal Mg⁻¹*Ig := by
    simp_rw [G, div_eq_inv_mul, ofReal_mul (inv_nonneg.mpr hMg0.le)]
    exact lintegral_const_mul _ hgm.ennreal_ofReal
  have hH_eq: ∫⁻ z, ofReal (H z) = ofReal S⁻¹*Ih := by
    simp_rw [H, div_eq_inv_mul, ofReal_mul (inv_nonneg.mpr hS.le)]
    exact lintegral_const_mul _ hhm.ennreal_ofReal
  rw [hF_eq, hG_eq, hH_eq] at hsum
  have h4 := (hamgm (ofReal Mf⁻¹*If) (ofReal Mg⁻¹*Ig)).trans
    (pow_le_pow_left' hsum 2)
  have hc_eq: ofReal Mf⁻¹*ofReal Mg⁻¹ = (ofReal S⁻¹)^2 := by
    rw [← ofReal_mul (inv_nonneg.mpr hMf0.le), sq,
      ← ofReal_mul (inv_nonneg.mpr hS.le)]
    congr 1
    rw [← mul_inv, ← mul_inv, ← sq, sq_sqrt (mul_pos hMf0 hMg0).le]
  let c: ℝ≥0∞ := 4*(ofReal S⁻¹)^2
  have hc0: c ≠ 0 := by
    refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
    exact (ofReal_pos.mpr (inv_pos.mpr hS)).ne'
  have hct: c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ofReal_ne_top)
  have hmul: c*(If*Ig) ≤ c*(Ih^2) := by
    have hL: c*(If*Ig) =
        4*((ofReal Mf⁻¹*If)*(ofReal Mg⁻¹*Ig)) := by
      simp only [c, ← hc_eq]; ring
    have hR: c*(Ih^2) = (2*(ofReal S⁻¹*Ih))^2 := by
      simp only [c]; ring
    rw [hL, hR]; exact h4
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).mp hmul

private lemma prekopa_leindler_2d {f g h: ℝ×ℝ → ℝ}
    (hfm: Measurable f) (hgm: Measurable g) (hhm: Measurable h)
    (hf0: ∀ p, 0 ≤ f p) (hg0: ∀ q, 0 ≤ g q) (hh0: ∀ r, 0 ≤ h r)
    (hfb: BddAbove (range f)) (hgb: BddAbove (range g)) (hhb: BddAbove (range h))
    (hsupp: ∃ R: ℝ, ∀ r, R < |r.2| → h r = 0)
    (hfg: ∀ p q, f p*g q ≤ h ((p.1+q.1)/2, (p.2+q.2)/2)^2) :
    (∫⁻ p, ofReal (f p))*(∫⁻ q, ofReal (g q)) ≤
      (∫⁻ r, ofReal (h r))^2 := by
  obtain ⟨Mf, hMf⟩ := hfb
  obtain ⟨Mg, hMg⟩ := hgb
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨R, hR⟩ := hsupp
  let R': ℝ := max R 0+1
  let F1: ℝ → ℝ≥0∞ := fun x => ∫⁻ y, ofReal (f (x, y))
  let G1: ℝ → ℝ≥0∞ := fun u => ∫⁻ v, ofReal (g (u, v))
  let H1: ℝ → ℝ≥0∞ := fun w => ∫⁻ z, ofReal (h (w, z))
  have hH1_bdd: ∀ w, H1 w ≤ ofReal (2*R'*max Mh 0) := by
    intro w
    have hle: ∀ z: ℝ, ofReal (h (w, z)) ≤
        (Icc (-R') R').indicator (fun _ => ofReal (max Mh 0)) z := by
      intro z
      by_cases hz: z ∈ Icc (-R') R'
      · rw [indicator_of_mem hz]
        exact ofReal_le_ofReal ((hMh (mem_range_self (w, z))).trans (le_max_left _ _))
      · rw [indicator_of_notMem hz]
        have habs: R < |z| := by
          rw [mem_Icc, not_and_or] at hz
          rw [lt_abs]
          rcases hz with h1 | h2
          · right; linarith [le_max_left R 0, le_max_right R 0]
          · left; linarith [le_max_left R 0, le_max_right R 0]
        simp [hR (w, z) habs]
    calc H1 w ≤ ∫⁻ z, (Icc (-R') R').indicator (fun _ => ofReal (max Mh 0)) z :=
          lintegral_mono hle
      _ = ofReal (max Mh 0)*volume (Icc (-R') R') :=
          lintegral_indicator_const measurableSet_Icc _
      _ = ofReal (2*R'*max Mh 0) := by
          rw [volume_Icc, ← ofReal_mul (le_max_right _ _)]
          congr 1; ring
  have h1d: ∀ x u: ℝ, F1 x*G1 u ≤ H1 ((x+u)/2)^2 := fun x u =>
    prekopa_leindler_1d
      (hfm.comp (measurable_const.prodMk measurable_id))
      (hgm.comp (measurable_const.prodMk measurable_id))
      (hhm.comp (measurable_const.prodMk measurable_id))
      (fun y => hf0 (x, y)) (fun v => hg0 (u, v)) (fun z => hh0 ((x+u)/2, z))
      ⟨Mf, by rintro _ ⟨y, rfl⟩; exact hMf (mem_range_self _)⟩
      ⟨Mg, by rintro _ ⟨v, rfl⟩; exact hMg (mem_range_self _)⟩
      (fun y v => hfg (x, y) (u, v))
  have hH1_ne_top: ∀ w, H1 w ≠ ⊤ := fun w =>
    ((hH1_bdd w).trans_lt ofReal_lt_top).ne
  by_cases hG_all0: ∀ u, G1 u = 0
  · have: ∫⁻ q, ofReal (g q) = 0 := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hgm.ennreal_ofReal.aemeasurable];
      simp [G1, hG_all0]
    simp [this]
  by_cases hF_all0: ∀ x, F1 x = 0
  · have: ∫⁻ p, ofReal (f p) = 0 := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hfm.ennreal_ofReal.aemeasurable];
      simp [F1, hF_all0]
    simp [this]
  obtain ⟨u0, hu0⟩ := not_forall.mp hG_all0
  obtain ⟨x0, hx0⟩ := not_forall.mp hF_all0
  have hF1_fin: ∀ x, F1 x ≠ ⊤ := fun x hx => by
    have := h1d x u0
    rw [hx, ENNReal.top_mul hu0] at this
    exact (ENNReal.pow_ne_top (hH1_ne_top _)) (top_unique this)
  have hG1_fin: ∀ u, G1 u ≠ ⊤ := fun u hu => by
    have := h1d x0 u
    rw [hu, ENNReal.mul_top hx0] at this
    exact (ENNReal.pow_ne_top (hH1_ne_top _)) (top_unique this)

  let C: ℝ := 2*R'*max Mh 0
  have hC0: 0 ≤ C := by positivity
  have hF1_bdd: BddAbove (range fun x => (F1 x).toReal) := by
    have hpos: 0 < (G1 u0).toReal := toReal_pos hu0 (hG1_fin u0)
    refine ⟨C^2/(G1 u0).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ hpos]
    have hle := (h1d x u0).trans (pow_le_pow_left' (hH1_bdd _) 2)
    have htr := toReal_mono (ENNReal.pow_ne_top ofReal_ne_top) hle
    rwa [toReal_mul, toReal_pow, toReal_ofReal hC0] at htr
  have hG1_bdd: BddAbove (range fun u => (G1 u).toReal) := by
    have hpos: 0 < (F1 x0).toReal := toReal_pos hx0 (hF1_fin x0)
    refine ⟨C^2/(F1 x0).toReal, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [le_div_iff₀ hpos]
    have hle := (h1d x0 u).trans (pow_le_pow_left' (hH1_bdd _) 2)
    have htr := toReal_mono (ENNReal.pow_ne_top ofReal_ne_top) hle
    rw [toReal_mul, toReal_pow, toReal_ofReal hC0, mul_comm] at htr
    exact htr
  have hpl := prekopa_leindler_1d
    (hfm.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal)
    (hgm.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal)
    (hhm.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal)
    (fun _ => toReal_nonneg)
    (fun _ => toReal_nonneg)
    (fun _ => toReal_nonneg)
    hF1_bdd hG1_bdd
    (fun x u => by
      have htr := toReal_mono (ENNReal.pow_ne_top (hH1_ne_top _)) (h1d x u)
      rwa [toReal_mul, toReal_pow] at htr)
  have hpl': (∫⁻ x, F1 x)*(∫⁻ u, G1 u) ≤ (∫⁻ w, H1 w)^2 := by
    convert hpl using 2 <;> [refine lintegral_congr fun x =>
      (ofReal_toReal (hF1_fin x)).symm;
      refine lintegral_congr fun u => (ofReal_toReal (hG1_fin u)).symm;
      refine lintegral_congr fun w => (ofReal_toReal (hH1_ne_top w)).symm]
  clear hpl; rename' hpl' => hpl
  rwa [Measure.volume_eq_prod, lintegral_prod _ hfm.ennreal_ofReal.aemeasurable,
    lintegral_prod _ hgm.ennreal_ofReal.aemeasurable,
      lintegral_prod _ hhm.ennreal_ofReal.aemeasurable]

private def polar2 (K: Set (ℝ×ℝ)): Set (ℝ×ℝ) :=
  {y | ∀ x ∈ K, x.1*y.1+x.2*y.2 ≤ 1}

private lemma isClosed_polar2 (K: Set (ℝ×ℝ)): IsClosed (polar2 K) := by
  have: polar2 K = ⋂ x ∈ K, {y: ℝ×ℝ | x.1*y.1+x.2*y.2 ≤ 1} := by
    ext y; simp [polar2]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) continuous_const

private lemma isCompact_polar2 {K: Set (ℝ×ℝ)} {r: ℝ} (hr: 0 < r)
    (hball: ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ K) :
    IsCompact (polar2 K) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_polar2 K) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨r⁻¹, fun y hy => ?_⟩
  have h1: |y.1| ≤ r⁻¹ := by
    have hp := hy (r, 0) (hball _ (by dsimp; nlinarith))
    have hm := hy (-r, 0) (hball _ (by dsimp; nlinarith))
    rw [abs_le, inv_eq_one_div, ← neg_div, div_le_iff₀ hr, le_div_iff₀ hr]
    exact ⟨by dsimp at hm; linarith, by dsimp at hp; linarith⟩
  have h2: |y.2| ≤ r⁻¹ := by
    have hp := hy (0, r) (hball _ (by dsimp; nlinarith))
    have hm := hy (0, -r) (hball _ (by dsimp; nlinarith))
    rw [abs_le, inv_eq_one_div, ← neg_div, div_le_iff₀ hr, le_div_iff₀ hr]
    exact ⟨by dsimp at hm; linarith, by dsimp at hp; linarith⟩
  rw [Prod.norm_def]
  exact max_le h1 h2

open Classical in

private lemma volume_pos_quadrant_eq_exp_lintegral {S: Set (ℝ×ℝ)} (hSm: MeasurableSet S) :
    volume (S ∩ {p: ℝ×ℝ | 0 < p.1 ∧ 0 < p.2}) =
      ∫⁻ p: ℝ×ℝ, ofReal
        (if (exp p.1, exp p.2) ∈ S then exp (p.1+p.2) else 0) := by
  classical
  let φ: ℝ×ℝ → ℝ×ℝ := fun p => (exp p.1, exp p.2)
  have hφ_inj: InjOn φ univ := by
    rintro ⟨s1, t1⟩ _ ⟨s2, t2⟩ _ h
    simp only [φ, Prod.mk.injEq, exp_eq_exp] at h
    exact Prod.ext h.1 h.2
  have hφ_img: φ '' (φ ⁻¹' S) = S ∩ {p: ℝ×ℝ | 0 < p.1 ∧ 0 < p.2} := by
    ext ⟨x, y⟩
    simp only [φ, mem_image, mem_preimage, Prod.exists, Prod.mk.injEq, mem_inter_iff,
      Set.mem_ofPred]
    constructor
    · rintro ⟨s, t, hs, rfl, rfl⟩
      exact ⟨hs, exp_pos s, exp_pos t⟩
    · rintro ⟨hxy, hx, hy⟩
      refine ⟨log x, log y, ?_, exp_log hx, exp_log hy⟩
      rwa [exp_log hx, exp_log hy]
  let dφ: ℝ×ℝ → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (exp p.1, (0: ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0: ℝ), exp p.2)
  have hdet: ∀ p: ℝ×ℝ, HasFDerivAt φ (dφ p) p := by
    intro p
    have h1: HasFDerivAt (fun q: ℝ×ℝ => exp q.1)
        (exp p.1•ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasDerivAt_exp p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2: HasFDerivAt (fun q: ℝ×ℝ => exp q.2)
        (exp p.2•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasDerivAt_exp p.2).comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dφ,
      mul_comm])
  have hdet_val: ∀ p: ℝ×ℝ, |(dφ p).det| = exp (p.1+p.2) := by
    intro p
    let b: Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    change |(dφ p).toLinearMap.det| = exp (p.1+p.2)
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00: LinearMap.toMatrix b b (dφ p).toLinearMap 0 0 = exp p.1 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    have h01: LinearMap.toMatrix b b (dφ p).toLinearMap 0 1 = 0 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    have h10: LinearMap.toMatrix b b (dφ p).toLinearMap 1 0 = 0 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    have h11: LinearMap.toMatrix b b (dφ p).toLinearMap 1 1 = exp p.2 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    rw [h00, h01, h10, h11, mul_zero, sub_zero, ← exp_add, abs_of_pos (exp_pos _)]
  have hφm: Measurable φ := by fun_prop
  have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hSm.preimage hφm)
    (fun p _ => (hdet p).hasFDerivWithinAt) (hφ_inj.mono (subset_univ _))
    (fun _ => (1: ℝ≥0∞))
  rw [setLIntegral_one, hφ_img] at hcov
  rw [hcov]
  simp_rw [mul_one, hdet_val]
  rw [← lintegral_indicator (hSm.preimage hφm)]
  refine lintegral_congr fun p => ?_
  by_cases hp: φ p ∈ S <;> simp [φ, hp]

private lemma volume_unit_disk_prod :
    volume {p: ℝ×ℝ | p.1^2+p.2^2 ≤ 1} = ofReal π := by
  have hmeas: MeasurableSet {p: ℝ×ℝ | p.1^2+p.2^2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice: ∀ x: ℝ, volume {y: ℝ | x^2+y^2 ≤ 1} =
      ofReal (if |x| ≤ 1 then 2*√(1-x^2) else 0) := by
    intro x
    by_cases hx: |x| ≤ 1
    · have h1: 0 ≤ 1-x^2 := by
        have := sq_abs x
        nlinarith [abs_nonneg x]
      have heq: {y: ℝ | x^2+y^2 ≤ 1} = Icc (-√(1-x^2)) (√(1-x^2)) := by
        ext y; simp only [Set.mem_ofPred, mem_Icc]
        constructor
        · intro hy
          have hysq: |y| ≤ √(1-x^2) := by
            rw [← sqrt_sq_eq_abs]
            exact sqrt_le_sqrt (by linarith)
          exact abs_le.mp hysq
        · intro hy
          have: y^2 ≤ 1-x^2 := by
            rw [← sq_sqrt h1]
            nlinarith [sqrt_nonneg (1-x^2)]
          linarith
      rw [heq, volume_Icc, if_pos hx]; congr 1; ring
    · have hemp: {y: ℝ | x^2+y^2 ≤ 1} = ∅ := by
        ext y; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_le]
        have: 1 < x^2 := by
          rw [not_le] at hx
          have := sq_abs x
          nlinarith [abs_nonneg x]
        nlinarith [sq_nonneg y]
      rw [hemp, measure_empty, if_neg hx, ofReal_zero]
  rw [show (∫⁻ x: ℝ, volume (Prod.mk x ⁻¹' {p: ℝ×ℝ | p.1^2+p.2^2 ≤ 1})) =
    ∫⁻ x: ℝ, ofReal (if |x| ≤ 1 then 2*√(1-x^2) else 0) from lintegral_congr hslice]
  have hint: Integrable (fun x: ℝ => if |x| ≤ 1 then 2*√(1-x^2) else 0) := by
    have hcont: ContinuousOn (fun x: ℝ => 2*√(1-x^2)) (Icc (-1) 1) := by fun_prop
    have heq: (fun x: ℝ => if |x| ≤ 1 then 2*√(1-x^2) else 0) =
        (Icc (-1: ℝ) 1).indicator (fun x => 2*√(1-x^2)) := by
      ext x; by_cases hx: |x| ≤ 1
      · have hm: x ∈ Icc (-1: ℝ) 1 := abs_le.mp hx
        simp [hx, indicator_of_mem hm]
      · have hm: x ∉ Icc (-1: ℝ) 1 := fun h => hx (abs_le.mpr h)
        simp [hx, indicator_of_notMem hm]
    rw [heq]
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => by dsimp only; split_ifs <;> positivity)]
  congr 1
  have heq: (∫ x: ℝ, if |x| ≤ 1 then 2*√(1-x^2) else 0) =
      ∫ x in (-1: ℝ)..1, 2*√(1-x^2) := by
    have h1: (fun x: ℝ => if |x| ≤ 1 then 2*√(1-x^2) else 0) =
        (Icc (-1: ℝ) 1).indicator (fun x => 2*√(1-x^2)) := by
      ext x; by_cases hx: |x| ≤ 1
      · have hm: x ∈ Icc (-1: ℝ) 1 := abs_le.mp hx
        simp [hx, indicator_of_mem hm]
      · have hm: x ∉ Icc (-1: ℝ) 1 := fun h => hx (abs_le.mpr h)
        simp [hx, indicator_of_notMem hm]
    rw [h1, integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [heq, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]; ring

private lemma volume_unconditional_eq_four_mul {S: Set (ℝ×ℝ)}
    (hSm: MeasurableSet S)
    (hunc: ∀ p: ℝ×ℝ, p ∈ S ↔ (|p.1|, |p.2|) ∈ S) :
    volume S = 4*volume (S ∩ {p: ℝ×ℝ | 0 < p.1 ∧ 0 < p.2}) := by
  let Qpp := S ∩ {p: ℝ×ℝ | 0 < p.1 ∧ 0 < p.2}
  let Qnp := S ∩ {p: ℝ×ℝ | p.1 < 0 ∧ 0 < p.2}
  let Qpn := S ∩ {p: ℝ×ℝ | 0 < p.1 ∧ p.2 < 0}
  let Qnn := S ∩ {p: ℝ×ℝ | p.1 < 0 ∧ p.2 < 0}
  let axes: Set (ℝ×ℝ) := ({0}: Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0}: Set ℝ)
  have haxes0: volume axes = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hdiff: S \ axes = Qpp ∪ Qnp ∪ Qpn ∪ Qnn := by
    ext ⟨x, y⟩
    simp only [axes, Qpp, Qnp, Qpn, Qnn, Set.mem_sdiff, mem_union, mem_prod, mem_singleton_iff,
      mem_univ, and_true, true_and, not_or, mem_inter_iff, Set.mem_ofPred]
    constructor
    · rintro ⟨hs, hx, hy⟩
      rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
      · exact Or.inr ⟨hs, hx', hy'⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hs, hx', hy'⟩))
      · exact Or.inl (Or.inr ⟨hs, hx', hy'⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hs, hx', hy'⟩))
    · rintro (((⟨hs, hx, hy⟩ | ⟨hs, hx, hy⟩) | ⟨hs, hx, hy⟩) | ⟨hs, hx, hy⟩) <;>
        exact ⟨hs, by linarith, by linarith⟩
  have hnull_union: ∀ (A B: Set (ℝ×ℝ)) (O: Set (ℝ×ℝ)),
      IsOpen O → B ⊆ O → Disjoint A O → volume (A ∪ B) = volume A+volume B := by
    intro A B O hO hBO hAO
    have := measure_inter_add_sdiff₀ (μ := volume) (A ∪ B) hO.measurableSet.nullMeasurableSet
    have hint: (A ∪ B) ∩ O = B := by
      ext p; simp only [mem_inter_iff, mem_union]
      exact ⟨fun ⟨h, hOp⟩ => h.elim (fun hA => (hAO.le_bot ⟨hA, hOp⟩).elim) id,
        fun hB => ⟨Or.inr hB, hBO hB⟩⟩
    have hdif: (A ∪ B) \ O = A := by
      ext p; simp only [Set.mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hnO⟩ => h.elim id (fun hB => (hnO (hBO hB)).elim),
        fun hA => ⟨Or.inl hA, fun hOp => hAO.le_bot ⟨hA, hOp⟩⟩⟩
    rw [hint, hdif, add_comm] at this
    exact this.symm
  have h1: volume (Qpp ∪ Qnp ∪ Qpn ∪ Qnn) =
      volume Qpp+volume Qnp+volume Qpn+volume Qnn := by
    rw [hnull_union (Qpp ∪ Qnp ∪ Qpn) Qnn {p | p.1 < 0 ∧ p.2 < 0}
      (isOpen_lt continuous_fst continuous_const |>.inter
        (isOpen_lt continuous_snd continuous_const))
      inter_subset_right
      (disjoint_left.mpr fun p hp ⟨h1, h2⟩ => by
        rcases hp with ((⟨-, a, b⟩ | ⟨-, a, b⟩) | ⟨-, a, b⟩) <;> linarith)]
    rw [hnull_union (Qpp ∪ Qnp) Qpn {p | 0 < p.1 ∧ p.2 < 0}
      (isOpen_lt continuous_const continuous_fst |>.inter
        (isOpen_lt continuous_snd continuous_const))
      inter_subset_right
      (disjoint_left.mpr fun p hp ⟨h1, h2⟩ => by
        rcases hp with (⟨-, a, b⟩ | ⟨-, a, b⟩) <;> linarith)]
    rw [hnull_union Qpp Qnp {p | p.1 < 0 ∧ 0 < p.2}
      (isOpen_lt continuous_fst continuous_const |>.inter
        (isOpen_lt continuous_const continuous_snd))
      inter_subset_right
      (disjoint_left.mpr fun p hp ⟨h1, h2⟩ => by rcases hp with ⟨-, a, b⟩; linarith)]
  have hQppm: MeasurableSet Qpp :=
    hSm.inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hmp_np: volume Qnp = volume Qpp := by
    have heq: Qnp = (Prod.map Neg.neg id) ⁻¹' Qpp := by
      ext ⟨x, y⟩;
      simp only [Qnp, Qpp, mem_inter_iff, Set.mem_ofPred, mem_preimage, Prod.map_apply, id_eq]
      constructor
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (-x, y)).mpr ?_, by linarith, hy⟩
        simpa [abs_neg] using (hunc (x, y)).mp hs
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, y)).mpr ?_, by linarith, hy⟩
        simpa [abs_neg] using (hunc (-x, y)).mp hs
    rw [heq, Measure.volume_eq_prod]
    exact ((Measure.measurePreserving_neg volume).prod
      (MeasurePreserving.id volume)).measure_preimage hQppm.nullMeasurableSet
  have hmp_pn: volume Qpn = volume Qpp := by
    have heq: Qpn = (Prod.map id Neg.neg) ⁻¹' Qpp := by
      ext ⟨x, y⟩;
      simp only [Qpn, Qpp, mem_inter_iff, Set.mem_ofPred, mem_preimage, Prod.map_apply, id_eq]
      constructor
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, -y)).mpr ?_, hx, by linarith⟩
        simpa [abs_neg] using (hunc (x, y)).mp hs
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, y)).mpr ?_, hx, by linarith⟩
        simpa [abs_neg] using (hunc (x, -y)).mp hs
    rw [heq, Measure.volume_eq_prod]
    exact ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_neg volume)).measure_preimage hQppm.nullMeasurableSet
  have hmp_nn: volume Qnn = volume Qpp := by
    have heq: Qnn = (Prod.map Neg.neg Neg.neg) ⁻¹' Qpp := by
      ext ⟨x, y⟩; simp only [Qnn, Qpp, mem_inter_iff, Set.mem_ofPred, mem_preimage, Prod.map_apply]
      constructor
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (-x, -y)).mpr ?_, by linarith, by linarith⟩
        simpa [abs_neg] using (hunc (x, y)).mp hs
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, y)).mpr ?_, by linarith, by linarith⟩
        simpa [abs_neg] using (hunc (-x, -y)).mp hs
    rw [heq, Measure.volume_eq_prod]
    exact ((Measure.measurePreserving_neg volume).prod
      (Measure.measurePreserving_neg volume)).measure_preimage hQppm.nullMeasurableSet
  rw [← measure_sdiff_null haxes0, hdiff, h1, hmp_np, hmp_pn, hmp_nn]
  ring

private lemma unconditional_mahler_2d {K: Set (ℝ×ℝ)}
    (hKc: IsCompact K) {r: ℝ} (hr: 0 < r)
    (hball: ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ K)
    (hunc: ∀ p: ℝ×ℝ, p ∈ K ↔ (|p.1|, |p.2|) ∈ K) :
    volume K*volume (polar2 K) ≤ ofReal (π^2) := by
  have hPc: IsCompact (polar2 K) := isCompact_polar2 hr hball
  have hPunc: ∀ q: ℝ×ℝ, q ∈ polar2 K ↔ (|q.1|, |q.2|) ∈ polar2 K := by
    intro ⟨u, v⟩
    constructor
    · intro hq ⟨x, y⟩ hxy
      have h1 := hq (|x|, |y|) ((hunc (x, y)).mp hxy)
      have h2 := hq (-|x|, |y|) ((hunc (-|x|, |y|)).mpr (by simpa using (hunc (x, y)).mp hxy))
      have h3 := hq (|x|, -|y|) ((hunc (|x|, -|y|)).mpr (by simpa using (hunc (x, y)).mp hxy))
      have h4 := hq (-|x|, -|y|) ((hunc (-|x|, -|y|)).mpr (by simpa using (hunc (x, y)).mp hxy))
      have hx: x * |u| ≤ |x| * |u| := mul_le_mul_of_nonneg_right (le_abs_self x) (abs_nonneg u)
      have hy: y * |v| ≤ |y| * |v| := mul_le_mul_of_nonneg_right (le_abs_self y) (abs_nonneg v)
      have h5: |x| * |u| + |y| * |v| ≤ 1 := by
        rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
        · simpa [abs_of_nonneg hu, abs_of_nonneg hv] using h1
        · simpa [abs_of_nonneg hu, abs_of_nonpos hv] using h3
        · simpa [abs_of_nonpos hu, abs_of_nonneg hv] using h2
        · simpa [abs_of_nonpos hu, abs_of_nonpos hv] using h4
      linarith
    · intro hq ⟨x, y⟩ hxy
      have h1 := hq (|x|, |y|) ((hunc (x, y)).mp hxy)
      have hx: x*u ≤ |x| * |u| := by rw [← abs_mul]; exact le_abs_self _
      have hy: y*v ≤ |y| * |v| := by rw [← abs_mul]; exact le_abs_self _
      linarith
  let D: Set (ℝ×ℝ) := {p | p.1^2+p.2^2 ≤ 1}
  have hDm: MeasurableSet D := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hDunc: ∀ p: ℝ×ℝ, p ∈ D ↔ (|p.1|, |p.2|) ∈ D := fun p => by simp [D]
  classical
  let f: ℝ×ℝ → ℝ := fun p =>
    if (exp p.1, exp p.2) ∈ K then exp (p.1+p.2) else 0
  let g: ℝ×ℝ → ℝ := fun q =>
    if (exp q.1, exp q.2) ∈ polar2 K then exp (q.1+q.2) else 0
  let h: ℝ×ℝ → ℝ := fun z => if (exp z.1, exp z.2) ∈ D then exp (z.1+z.2) else 0
  obtain ⟨RK, hRK⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  obtain ⟨RP, hRP⟩ := isBounded_iff_forall_norm_le.mp hPc.isBounded
  have hfb: BddAbove (range f) := by
    refine ⟨(max RK 0)^2, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only [f]
    split_ifs with hp
    · have hn := hRK _ hp
      rw [Prod.norm_def] at hn
      have h1: exp p.1 ≤ max RK 0 :=
        ((le_abs_self _).trans ((le_max_left _ _).trans hn)).trans (le_max_left _ _)
      have h2: exp p.2 ≤ max RK 0 :=
        ((le_abs_self _).trans ((le_max_right _ _).trans hn)).trans (le_max_left _ _)
      rw [exp_add, sq]
      exact mul_le_mul h1 h2 (exp_pos _).le (le_max_right _ _)
    · positivity
  have hgb: BddAbove (range g) := by
    refine ⟨(max RP 0)^2, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only [g]
    split_ifs with hq
    · have hn := hRP _ hq
      rw [Prod.norm_def] at hn
      have h1: exp q.1 ≤ max RP 0 :=
        ((le_abs_self _).trans ((le_max_left _ _).trans hn)).trans (le_max_left _ _)
      have h2: exp q.2 ≤ max RP 0 :=
        ((le_abs_self _).trans ((le_max_right _ _).trans hn)).trans (le_max_left _ _)
      rw [exp_add, sq]
      exact mul_le_mul h1 h2 (exp_pos _).le (le_max_right _ _)
    · positivity
  have hhb: BddAbove (range h) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only [h]
    split_ifs with hz
    · change exp z.1^2+exp z.2^2 ≤ 1 at hz
      rw [exp_add]
      nlinarith [exp_pos z.1, exp_pos z.2]
    · norm_num

  have hpl_trunc: ∀ N: ℕ,
      (∫⁻ p, ofReal (if -(N: ℝ) ≤ p.2 then f p else 0)) *
      (∫⁻ q, ofReal (if -(N: ℝ) ≤ q.2 then g q else 0)) ≤
      (∫⁻ z, ofReal (h z))^2 := by
    intro N
    let fN: ℝ×ℝ → ℝ := fun p => if -(N: ℝ) ≤ p.2 then f p else 0
    let gN: ℝ×ℝ → ℝ := fun q => if -(N: ℝ) ≤ q.2 then g q else 0
    let hN: ℝ×ℝ → ℝ := fun z => if -(N: ℝ) ≤ z.2 then h z else 0
    have hfm: Measurable f := Measurable.ite
      (hKc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
    have hgm: Measurable g := Measurable.ite
      (hPc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
    have hhm: Measurable h := Measurable.ite
      (hDm.preimage (by fun_prop)) (by fun_prop) measurable_const
    have hcond: MeasurableSet {p: ℝ×ℝ | -(N: ℝ) ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    obtain ⟨Mf, hMf⟩ := hfb
    obtain ⟨Mg, hMg⟩ := hgb
    obtain ⟨Mh, hMh⟩ := hhb
    have hstep := prekopa_leindler_2d
      (f := fN) (g := gN) (h := hN)
      (Measurable.ite hcond hfm measurable_const)
      (Measurable.ite hcond hgm measurable_const)
      (Measurable.ite hcond hhm measurable_const)
      (fun p => by dsimp [fN, f]; split_ifs <;> positivity)
      (fun q => by dsimp [gN, g]; split_ifs <;> positivity)
      (fun z => by dsimp [hN, h]; split_ifs <;> positivity)
      ⟨max Mf 0, by
        rintro _ ⟨p, rfl⟩; by_cases hc: -(N: ℝ) ≤ p.2
        · dsimp only [fN]; rw [if_pos hc]; exact (hMf (mem_range_self p)).trans (le_max_left _ _)
        · dsimp only [fN]; rw [if_neg hc]; exact le_max_right _ _⟩
      ⟨max Mg 0, by
        rintro _ ⟨q, rfl⟩; by_cases hc: -(N: ℝ) ≤ q.2
        · dsimp only [gN]; rw [if_pos hc]; exact (hMg (mem_range_self q)).trans (le_max_left _ _)
        · dsimp only [gN]; rw [if_neg hc]; exact le_max_right _ _⟩
      ⟨max Mh 0, by
        rintro _ ⟨z, rfl⟩; by_cases hc: -(N: ℝ) ≤ z.2
        · dsimp only [hN]; rw [if_pos hc]; exact (hMh (mem_range_self z)).trans (le_max_left _ _)
        · dsimp only [hN]; rw [if_neg hc]; exact le_max_right _ _⟩
      ⟨(N: ℝ)+1, fun z hz => by
        dsimp only [hN]; by_cases h1: -(N: ℝ) ≤ z.2
        · rw [if_pos h1]; dsimp only [h]; by_cases h2: (exp z.1, exp z.2) ∈ D
          · exfalso; change exp z.1^2+exp z.2^2 ≤ 1 at h2
            have: z.2 ≤ 0 :=
              exp_le_one_iff.mp (by nlinarith [exp_pos z.2, sq_nonneg (exp z.1)])
            rw [lt_abs] at hz; rcases hz with a | b <;> linarith
          · rw [if_neg h2]
        · rw [if_neg h1]⟩
      (fun p q => by
        dsimp [fN, gN, hN]
        by_cases hp: -(N: ℝ) ≤ p.2 <;> by_cases hq: -(N: ℝ) ≤ q.2
        · rw [if_pos hp, if_pos hq, if_pos (by linarith)]
          dsimp [f, g, h]
          by_cases hpK: (exp p.1, exp p.2) ∈ K <;>
            by_cases hqP: (exp q.1, exp q.2) ∈ polar2 K
          · rw [if_pos hpK, if_pos hqP]
            have hDmem: (exp ((p.1+q.1)/2), exp ((p.2+q.2)/2)) ∈ D := by
              change exp ((p.1+q.1)/2)^2+exp ((p.2+q.2)/2)^2 ≤ 1
              have h1: exp ((p.1+q.1)/2)^2 = exp p.1*exp q.1 := by
                rw [← exp_nat_mul, ← exp_add]; congr 1; ring
              have h2: exp ((p.2+q.2)/2)^2 = exp p.2*exp q.2 := by
                rw [← exp_nat_mul, ← exp_add]; congr 1; ring
              rw [h1, h2]
              exact hqP _ hpK
            rw [if_pos hDmem, ← exp_add, ← exp_nat_mul]
            apply le_of_eq; congr 1; ring
          · rw [if_neg hqP, mul_zero]; exact sq_nonneg _
          · rw [if_neg hpK, zero_mul]; exact sq_nonneg _
          · rw [if_neg hpK, zero_mul]; exact sq_nonneg _
        · rw [if_neg hq, mul_zero]; exact sq_nonneg _
        · rw [if_neg hp, zero_mul]; exact sq_nonneg _
        · rw [if_neg hp, zero_mul]; exact sq_nonneg _)
    refine hstep.trans (pow_le_pow_left' (lintegral_mono fun z => ?_) 2)
    dsimp only [hN]; by_cases hc: -(N: ℝ) ≤ z.2
    · rw [if_pos hc]
    · rw [if_neg hc]; exact ofReal_le_ofReal (by dsimp only [h]; split_ifs <;> positivity)
  have hfm: Measurable f := Measurable.ite
    (hKc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
  have hgm: Measurable g := Measurable.ite
    (hPc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
  have hsupF: (⨆ N: ℕ, ∫⁻ p, ofReal (if -(N: ℝ) ≤ p.2 then f p else 0)) =
      ∫⁻ p, ofReal (f p) := by
    rw [← lintegral_iSup
      (fun N => (Measurable.ite (measurableSet_le measurable_const measurable_snd)
        hfm measurable_const).ennreal_ofReal)
      (fun N M hNM p => ofReal_le_ofReal (by
        have hNM': (N: ℝ) ≤ M := Nat.cast_le.mpr hNM
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; linarith
        · dsimp [f]; split_ifs <;> positivity
        · exact le_rfl))]
    refine lintegral_congr fun p => ?_
    apply le_antisymm
    · refine iSup_le fun N => ofReal_le_ofReal ?_
      split_ifs
      · exact le_rfl
      · dsimp [f]; split_ifs <;> positivity
    · obtain ⟨N, hN⟩ := exists_nat_ge (-p.2)
      exact le_trans (by rw [if_pos (by linarith: -(N: ℝ) ≤ p.2)])
        (le_iSup (fun k: ℕ => ofReal (if -(k: ℝ) ≤ p.2 then f p else 0)) N)
  have hsupG: (⨆ N: ℕ, ∫⁻ q, ofReal (if -(N: ℝ) ≤ q.2 then g q else 0)) =
      ∫⁻ q, ofReal (g q) := by
    rw [← lintegral_iSup
      (fun N => (Measurable.ite (measurableSet_le measurable_const measurable_snd)
        hgm measurable_const).ennreal_ofReal)
      (fun N M hNM q => ofReal_le_ofReal (by
        have hNM': (N: ℝ) ≤ M := Nat.cast_le.mpr hNM
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; linarith
        · dsimp [g]; split_ifs <;> positivity
        · exact le_rfl))]
    refine lintegral_congr fun q => ?_
    apply le_antisymm
    · refine iSup_le fun N => ofReal_le_ofReal ?_
      split_ifs
      · exact le_rfl
      · dsimp [g]; split_ifs <;> positivity
    · obtain ⟨N, hN⟩ := exists_nat_ge (-q.2)
      exact le_trans (by rw [if_pos (by linarith: -(N: ℝ) ≤ q.2)])
        (le_iSup (fun k: ℕ => ofReal (if -(k: ℝ) ≤ q.2 then g q else 0)) N)
  have hpl: (∫⁻ p, ofReal (f p))*(∫⁻ q, ofReal (g q)) ≤
      (∫⁻ z, ofReal (h z))^2 := by
    rw [← hsupF, ← hsupG, ENNReal.iSup_mul]
    refine iSup_le fun N => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun M => ?_
    let L := max N M
    have hNL: (N: ℝ) ≤ L := Nat.cast_le.mpr (le_max_left N M)
    have hML: (M: ℝ) ≤ L := Nat.cast_le.mpr (le_max_right N M)
    refine (mul_le_mul (lintegral_mono fun p => ofReal_le_ofReal ?_)
      (lintegral_mono fun q => ofReal_le_ofReal ?_) bot_le bot_le).trans (hpl_trunc L)
    · by_cases h1: -(N: ℝ) ≤ p.2
      · rw [if_pos h1, if_pos (by linarith)]
      · rw [if_neg h1]; split_ifs; · dsimp [f]; split_ifs <;> positivity
        · exact le_rfl
    · by_cases h1: -(M: ℝ) ≤ q.2
      · rw [if_pos h1, if_pos (by linarith)]
      · rw [if_neg h1]; split_ifs; · dsimp [g]; split_ifs <;> positivity
        · exact le_rfl
  rw [volume_unconditional_eq_four_mul hKc.isClosed.measurableSet hunc,
    volume_unconditional_eq_four_mul hPc.isClosed.measurableSet hPunc,
    volume_pos_quadrant_eq_exp_lintegral hKc.isClosed.measurableSet,
    volume_pos_quadrant_eq_exp_lintegral hPc.isClosed.measurableSet]
  clear hpl_trunc hPc hPunc; have hDvol: 4*(∫⁻ z, ofReal (h z)) = ofReal π := by
    rw [← volume_pos_quadrant_eq_exp_lintegral hDm,
      ← volume_unconditional_eq_four_mul hDm hDunc]
    exact volume_unit_disk_prod
  calc (4*∫⁻ p, ofReal (f p))*(4*∫⁻ q, ofReal (g q))
      = 16*((∫⁻ p, ofReal (f p))*(∫⁻ q, ofReal (g q))) := by ring
    _ ≤ 16*(∫⁻ z, ofReal (h z))^2 := mul_le_mul_right hpl 16
    _ = (4*∫⁻ z, ofReal (h z))^2 := by ring
    _ = ofReal (π^2) := by
        rw [hDvol, sq, ← ofReal_mul pi_nonneg, ← sq]

private def steinerX (K: Set (ℝ×ℝ)): Set (ℝ×ℝ) :=
  {p | ∃ x1 x2: ℝ, (x1, p.2) ∈ K ∧ (x2, p.2) ∈ K ∧ p.1 = (x1-x2)/2}

private lemma steinerX_props {K: Set (ℝ×ℝ)}
    (hKconv: Convex ℝ K) (hKc: IsCompact K) (hKsym: ∀ p ∈ K, -p ∈ K)
    {r: ℝ} (hr: 0 < r) (hball: ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ K) :
    Convex ℝ (steinerX K) ∧ IsCompact (steinerX K) ∧
      (∀ p ∈ steinerX K, -p ∈ steinerX K) ∧
      (∀ p ∈ steinerX K, (-p.1, p.2) ∈ steinerX K) ∧
      (∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ steinerX K) ∧
      volume (steinerX K) = volume K ∧
      volume (polar2 K) ≤ volume (polar2 (steinerX K)) := by
  have hconv: Convex ℝ (steinerX K) := by
    rintro ⟨u1, y1⟩ ⟨a1, b1, ha1, hb1, rfl⟩ ⟨u2, y2⟩ ⟨a2, b2, ha2, hb2, rfl⟩ s t hs ht hst
    refine ⟨s*a1+t*a2, s*b1+t*b2, ?_, ?_, by dsimp; ring⟩
    · simpa using hKconv ha1 ha2 hs ht hst
    · simpa using hKconv hb1 hb2 hs ht hst
  have hcomp: IsCompact (steinerX K) := by
    have himg: steinerX K =
        (fun q: (ℝ×ℝ)×(ℝ×ℝ) => ((q.1.1-q.2.1)/2, q.1.2)) ''
          ((K ×ˢ K) ∩ {q | q.1.2 = q.2.2}) := by
      ext ⟨u, y⟩
      simp only [steinerX, Set.mem_ofPred, mem_image, mem_inter_iff, mem_prod, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro ⟨x1, x2, h1, h2, rfl⟩
        exact ⟨x1, y, x2, y, ⟨⟨h1, h2⟩, rfl⟩, rfl, rfl⟩
      · rintro ⟨x1, y1, x2, y2, ⟨⟨h1, h2⟩, hy⟩, rfl, rfl⟩
        rw [← hy] at h2
        exact ⟨x1, x2, h1, h2, rfl⟩
    rw [himg]
    exact ((hKc.prod hKc).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).image (by fun_prop)
  have hsym: ∀ p ∈ steinerX K, -p ∈ steinerX K := by
    rintro ⟨u, y⟩ ⟨x1, x2, h1, h2, rfl⟩
    exact ⟨-x1, -x2, hKsym _ h1, hKsym _ h2, by dsimp; ring⟩
  have hrefl: ∀ p ∈ steinerX K, (-p.1, p.2) ∈ steinerX K := by
    rintro ⟨u, y⟩ ⟨x1, x2, h1, h2, rfl⟩
    exact ⟨x2, x1, h2, h1, by dsimp; ring⟩
  have hball': ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ steinerX K := by
    rintro ⟨x, y⟩ hxy
    exact ⟨x, -x, hball _ hxy, hball _ (by simpa using hxy), by dsimp; ring⟩
  have hvol: volume (steinerX K) = volume K := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hcomp.isClosed.measurableSet,
      Measure.prod_apply_symm hKc.isClosed.measurableSet]
    refine lintegral_congr fun y => ?_
    let Sy: Set ℝ := {x | (x, y) ∈ K}
    by_cases hne: Sy.Nonempty
    · have hSyc: IsCompact Sy :=
        Metric.isCompact_of_isClosed_isBounded
          (hKc.isClosed.preimage (continuous_id.prodMk continuous_const)) <| by
          obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
          refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx => ?_⟩
          have := hR (x, y) hx
          rw [Prod.norm_def] at this
          exact (le_max_left _ _).trans this
      have hSyconv: Convex ℝ Sy := fun x1 hx1 x2 hx2 s t hs ht hst => by
        have := hKconv hx1 hx2 hs ht hst
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at this
        have hy: s*y+t*y = y := by linear_combination y*hst
        rw [hy] at this
        exact this
      let a := sInf Sy
      let b := sSup Sy
      have ha: a ∈ Sy := hSyc.sInf_mem hne
      have hb: b ∈ Sy := hSyc.sSup_mem hne
      have hSy_eq: Sy = Icc a b := by
        ext x; constructor
        · intro hx; exact ⟨csInf_le hSyc.bddBelow hx, le_csSup hSyc.bddAbove hx⟩
        · intro hx; exact hSyconv.ordConnected.out ha hb hx
      have hSt_eq: {u | (u, y) ∈ steinerX K} = Icc (-(b-a)/2) ((b-a)/2) := by
        ext u; simp only [steinerX, Set.mem_ofPred, mem_Icc]
        constructor
        · rintro ⟨x1, x2, h1, h2, rfl⟩
          have h1': x1 ∈ Icc a b := hSy_eq ▸ h1
          have h2': x2 ∈ Icc a b := hSy_eq ▸ h2
          exact ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩
        · intro hu
          have hab: a ≤ b := csInf_le hSyc.bddBelow hb
          by_cases hba: a = b
          · have hu0: u = 0 := by linarith [hu.1, hu.2, hba]
            exact ⟨a, a, ha, ha, by simp [hu0]⟩
          · have hlt: a < b := lt_of_le_of_ne hab hba
            let t: ℝ := (u+(b-a)/2)/(b-a)
            have ht0: 0 ≤ t := div_nonneg (by linarith [hu.1]) (by linarith)
            have ht1: t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu.2])
            let x1: ℝ := (1-t)*a+t*b
            let x2: ℝ := t*a+(1-t)*b
            have hx1: x1 ∈ Sy := by
              rw [hSy_eq]; exact ⟨by nlinarith, by nlinarith⟩
            have hx2: x2 ∈ Sy := by
              rw [hSy_eq]; exact ⟨by nlinarith, by nlinarith⟩
            refine ⟨x1, x2, hx1, hx2, ?_⟩
            have hne': b-a ≠ 0 := by linarith
            simp only [x1, x2, t]; field_simp; ring
      change volume {u | (u, y) ∈ steinerX K} = volume Sy
      rw [hSt_eq, hSy_eq, volume_Icc, volume_Icc]
      congr 1; ring
    · have hemp1: Sy = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hemp2: {u | (u, y) ∈ steinerX K} = ∅ := by
        ext u; simp only [steinerX, Set.mem_ofPred, mem_empty_iff_false, iff_false]
        rintro ⟨x1, -, h1, -, -⟩; exact hne ⟨x1, h1⟩
      change volume {u | (u, y) ∈ steinerX K} = volume Sy
      rw [hemp1, hemp2]
  have hpol: volume (polar2 K) ≤ volume (polar2 (steinerX K)) := by
    have hPc := isCompact_polar2 hr hball
    have hPsc := isCompact_polar2 hr hball'

    rw [Measure.volume_eq_prod, Measure.prod_apply hPc.isClosed.measurableSet,
      Measure.prod_apply hPsc.isClosed.measurableSet]
    refine lintegral_mono fun ξ => ?_
    let T1: Set ℝ := {η | (ξ, η) ∈ polar2 K}
    let T2: Set ℝ := {η | (ξ, -η) ∈ polar2 K}
    let Qξ: Set ℝ := {η | (ξ, η) ∈ polar2 (steinerX K)}
    change volume T1 ≤ volume Qξ
    by_cases hne: T1.Nonempty
    · obtain ⟨η0, hη0⟩ := hne
      have hsub: ∀ t1 ∈ T1, ∀ t2 ∈ T2, (t1+t2)/2 ∈ Qξ := by
        rintro t1 ht1 t2 ht2 ⟨u, y⟩ ⟨x1, x2, hx1, hx2, rfl⟩
        have h1: x1*ξ+y*t1 ≤ 1 := ht1 (x1, y) hx1
        have h2: (-x2)*ξ+(-y)*(-t2) ≤ 1 := ht2 (-(x2, y)) (hKsym _ hx2)
        change (x1-x2)/2*ξ+y*((t1+t2)/2) ≤ 1
        linarith
      have hT1m: MeasurableSet T1 :=
        hPc.isClosed.measurableSet.preimage (measurable_const.prodMk measurable_id)
      have hT2_eq: T2 = (fun t: ℝ => -t) ⁻¹' T1 := rfl
      have hT2m: MeasurableSet T2 := hT1m.preimage measurable_neg
      have hneg0: -η0 ∈ T2 := by change (ξ, - -η0) ∈ polar2 K; rwa [neg_neg]
      have hmid := volume_midpoint_ge hT1m hT2m ⟨η0, hη0⟩ ⟨-η0, hneg0⟩ hsub
      have hv2: volume T2 = volume T1 := by
        rw [hT2_eq];
        exact (Measure.measurePreserving_neg volume).measure_preimage hT1m.nullMeasurableSet
      rw [hv2, ← two_mul, mul_comm,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hmid
      exact hmid
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  exact ⟨hconv, hcomp, hsym, hrefl, hball', hvol, hpol⟩

private lemma blaschke_santalo_2d {K: Set (ℝ×ℝ)}
    (hKconv: Convex ℝ K) (hKc: IsCompact K) (hKsym: ∀ p ∈ K, -p ∈ K)
    {r: ℝ} (hr: 0 < r) (hball: ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ K) :
    volume K*volume (polar2 K) ≤ ofReal (π^2) := by
  obtain ⟨hc1, hk1, hs1, hrefl1, hb1, hv1, hp1⟩ := steinerX_props hKconv hKc hKsym hr hball
  let swap: ℝ×ℝ → ℝ×ℝ := Prod.swap
  let K1': Set (ℝ×ℝ) := swap ⁻¹' steinerX K
  have hK1'conv: Convex ℝ K1' := by
    intro p hp q hq s t hs ht hst
    exact hc1 hp hq hs ht hst
  have hK1'c: IsCompact K1' := by
    have: K1' = swap '' steinerX K := by ext ⟨x, y⟩; simp [K1', swap]
    rw [this]; exact hk1.image continuous_swap
  have hK1'sym: ∀ p ∈ K1', -p ∈ K1' := fun p hp => hs1 (swap p) hp
  have hK1'b: ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r^2 → x ∈ K1' := fun x hx =>
    hb1 (swap x) (by dsimp [swap]; linarith)
  obtain ⟨-, hk2, -, hrefl2, hb2, hv2, hp2⟩ :=
    steinerX_props hK1'conv hK1'c hK1'sym hr hK1'b
  have hrefl2_y: ∀ p ∈ steinerX K1', (p.1, -p.2) ∈ steinerX K1' := by
    rintro ⟨u, y⟩ ⟨x1, x2, h1, h2, rfl⟩
    exact ⟨x1, x2, hrefl1 _ h1, hrefl1 _ h2, rfl⟩
  have hunc2: ∀ p: ℝ×ℝ, p ∈ steinerX K1' ↔ (|p.1|, |p.2|) ∈ steinerX K1' := by
    rintro ⟨u, y⟩
    have hx: ∀ a b: ℝ, (a, b) ∈ steinerX K1' ↔ (|a|, b) ∈ steinerX K1' := by
      intro a b
      rcases le_total 0 a with ha | ha
      · simp [abs_of_nonneg ha]
      · rw [abs_of_nonpos ha]
        exact ⟨fun h => hrefl2 (a, b) h, fun h => by simpa using hrefl2 (-a, b) h⟩
    have hy: ∀ a b: ℝ, (a, b) ∈ steinerX K1' ↔ (a, |b|) ∈ steinerX K1' := by
      intro a b
      rcases le_total 0 b with hb | hb
      · simp [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb]
        exact ⟨fun h => hrefl2_y (a, b) h, fun h => by simpa using hrefl2_y (a, -b) h⟩
    exact (hx u y).trans (hy |u| y)
  have hswap_vol: ∀ S: Set (ℝ×ℝ), MeasurableSet S → volume (swap ⁻¹' S) = volume S :=
    fun S hSm => by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.measure_preimage hSm.nullMeasurableSet
  have hswap_pol: polar2 K1' = swap ⁻¹' polar2 (steinerX K) := by
    ext ⟨u, v⟩
    simp only [polar2, K1', swap, Set.mem_ofPred, mem_preimage, Prod.swap_prod_mk]
    exact ⟨fun h ⟨x, y⟩ hxy => by have := h (y, x) hxy; dsimp at this ⊢; linarith,
      fun h ⟨x, y⟩ hxy => by have := h (y, x) hxy; dsimp at this ⊢; linarith⟩
  calc volume K*volume (polar2 K)
      ≤ volume (steinerX K)*volume (polar2 (steinerX K)) := by
        rw [hv1]; exact mul_le_mul_right hp1 _
    _ = volume K1'*volume (polar2 K1') := by
        rw [hswap_pol, hswap_vol _ (isClosed_polar2 _).measurableSet,
          hswap_vol _ hk1.isClosed.measurableSet]
    _ ≤ volume (steinerX K1')*volume (polar2 (steinerX K1')) := by
        rw [hv2]; exact mul_le_mul_right hp2 _
    _ ≤ ofReal (π^2) := unconditional_mahler_2d hk2 hr hb2 hunc2

private lemma ermakov_pinney_integral_le_pi {ψ ψ' ψ'': ℝ → ℝ}
    (hper: ∀ u, ψ (u+π) = ψ u)
    (hpos: ∀ u, 0 < ψ u)
    (hd1: ∀ u, HasDerivAt ψ (ψ' u) u)
    (hd2: ∀ u, HasDerivAt ψ' (ψ'' u) u)
    (hcont2: Continuous ψ'')
    (hcurv: ∀ u, 0 < ψ u+ψ'' u) :
    ∫ u in (0: ℝ)..π, √(1+ψ'' u/ψ u) ≤ π := by
  have hcont: Continuous ψ :=
    (fun u => (hd1 u).differentiableAt.continuousAt) |> continuous_iff_continuousAt.mpr
  have hcont1: Continuous ψ' :=
    (fun u => (hd2 u).differentiableAt.continuousAt) |> continuous_iff_continuousAt.mpr
  have hper1: ∀ u, ψ' (u+π) = ψ' u := fun u => by
    have h1: HasDerivAt (fun t => ψ (t+π)) (ψ' (u+π)) u :=
      (hd1 (u+π)).comp_add_const u π
    have h2: HasDerivAt (fun t => ψ (t+π)) (ψ' u) u := by
      simp_rw [hper]; exact hd1 u
    exact h1.unique h2
  have hψ_shift: ∀ (m: ℤ) (s: ℝ), ψ (s+m*π) = ψ s := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro s
      have heq: s+((n: ℤ)+1: ℤ)*π = (s+(n: ℤ)*π)+π := by push_cast; ring
      rw [heq, hper, ih]
    | pred n ih =>
      intro s
      have h1' := hper (s+(-(n: ℝ)-1)*π)
      have h2': s+(-(n: ℝ)-1)*π+π = s+(-(n: ℕ): ℤ)*π := by push_cast; ring
      rw [h2'] at h1'
      have h3': s+((-(n: ℕ): ℤ)-1: ℤ)*π = s+(-(n: ℝ)-1)*π := by push_cast; ring
      rw [h3', ← h1', ih]

  have hvar: ∀ θ u: ℝ,
      ψ u-ψ θ*cos (u-θ)-ψ' θ*sin (u-θ) =
        ∫ t in θ..u, (ψ t+ψ'' t)*sin (u-t) := by
    intro θ u
    let F: ℝ → ℝ := fun t =>
      ψ' t*sin (u-t)+ψ t*cos (u-t)
    have hFd: ∀ t ∈ uIcc θ u, HasDerivAt F ((ψ t+ψ'' t)*sin (u-t)) t := by
      intro t _
      have hsub: HasDerivAt (fun s => u-s) (-1) t :=
        ((hasDerivAt_const t u).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hs: HasDerivAt (fun s => sin (u-s)) (-cos (u-t)) t :=
        ((hasDerivAt_sin (u-t)).comp t hsub).congr_deriv (by ring)
      have hc: HasDerivAt (fun s => cos (u-s)) (sin (u-t)) t :=
        ((hasDerivAt_cos (u-t)).comp t hsub).congr_deriv (by ring)
      exact (((hd2 t).mul hs).add ((hd1 t).mul hc)).congr_deriv (by ring)
    have hint: IntervalIntegrable (fun t => (ψ t+ψ'' t)*sin (u-t)) volume θ u :=
      (by fun_prop: Continuous fun t => (ψ t+ψ'' t)*sin (u-t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint]
    simp only [F, sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
    have hcs: cos (u-θ) = cos (u-θ) := rfl
    ring

  let Ω: Set (ℝ×ℝ) := {x | ∀ u: ℝ, x.1*cos u+x.2*sin u ≤ ψ u}
  let γ: ℝ → ℝ×ℝ := fun θ =>
    (ψ θ*cos θ-ψ' θ*sin θ, ψ θ*sin θ+ψ' θ*cos θ)
  have hsupport: ∀ θ u: ℝ, (γ θ).1*cos u+(γ θ).2*sin u ≤ ψ u := by
    intro θ u
    have hdot: (γ θ).1*cos u+(γ θ).2*sin u =
        ψ θ*cos (u-θ)+ψ' θ*sin (u-θ) := by
      simp only [γ, cos_sub, sin_sub]; ring
    rw [hdot]

    let k: ℤ := ⌊(u-θ)/π⌋
    let u0: ℝ := u-k*π
    have hψu: ψ u = ψ u0 := by
      have: u = u0+k*π := by simp [u0]
      conv_lhs => rw [this, hψ_shift]
    have hu0_lo: θ ≤ u0 := by
      have := Int.floor_le ((u-θ)/π)
      have := (le_div_iff₀ pi_pos).mp this
      simp only [u0, k]; linarith
    have hu0_hi: u0 ≤ θ+π := by
      have := (Int.lt_floor_add_one ((u-θ)/π)).le
      have := (div_le_iff₀ pi_pos).mp this
      simp only [u0, k]; linarith
    have hnonneg: 0 ≤ ψ u0-ψ θ*cos (u0-θ)-ψ' θ*sin (u0-θ) := by
      rw [hvar θ u0]
      apply intervalIntegral.integral_nonneg hu0_lo
      intro t ht
      exact mul_nonneg (hcurv t).le (sin_nonneg_of_mem_Icc ⟨by linarith [ht.2],
        by linarith [ht.1]⟩)
    have hcos_le: cos (u-θ)*ψ θ+sin (u-θ)*ψ' θ ≤
        ψ θ*cos (u0-θ)+ψ' θ*sin (u0-θ) ∨
        ψ θ*cos (u-θ)+ψ' θ*sin (u-θ) =
        -(ψ θ*cos (u0-θ)+ψ' θ*sin (u0-θ)) := by
      have hrel: u-θ = (u0-θ)+k*π := by simp [u0]; ring
      rw [hrel, cos_add_int_mul_pi, sin_add_int_mul_pi]
      rcases Int.even_or_odd k with hk | hk
      · rw [hk.neg_one_zpow]; left; linarith
      · rw [hk.neg_one_zpow]; right; ring
    rcases hcos_le with h1 | h2
    · linarith [hψu]
    ·
      have hnonneg2: 0 ≤ ψ u0-ψ (θ+π)*cos (u0-(θ+π)) -
          ψ' (θ+π)*sin (u0-(θ+π)) := by
        rw [hvar (θ+π) u0, intervalIntegral.integral_symm]
        have: -(∫ t in u0..(θ+π), (ψ t+ψ'' t)*sin (u0-t)) =
            ∫ t in u0..(θ+π), (ψ t+ψ'' t)*sin (t-u0) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show u0-t = -(t-u0) by ring, sin_neg]; ring
        rw [this]
        apply intervalIntegral.integral_nonneg hu0_hi
        intro t ht
        exact mul_nonneg (hcurv t).le
          (sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [hper, hper1, show u0-(θ+π) = (u0-θ)-π by ring,
        cos_sub_pi, sin_sub_pi] at hnonneg2
      linarith [hψu, h2]
  have hγ_mem: ∀ θ, γ θ ∈ Ω := fun θ u => hsupport θ u
  have hsupport_strict: ∀ θ u: ℝ, θ < u → u < θ+π →
      (γ θ).1*cos u+(γ θ).2*sin u < ψ u := by
    intro θ u h1 h2
    have hdot: (γ θ).1*cos u+(γ θ).2*sin u =
        ψ θ*cos (u-θ)+ψ' θ*sin (u-θ) := by
      simp only [γ, cos_sub, sin_sub]; ring
    suffices 0 < ψ u-ψ θ*cos (u-θ)-ψ' θ*sin (u-θ) by linarith
    rw [hvar θ u]
    have hmid: (θ+u)/2 ∈ Icc θ u := ⟨by linarith, by linarith⟩
    exact intervalIntegral.integral_pos h1
      ((by fun_prop: Continuous fun t => (ψ t+ψ'' t)*sin (u-t)).continuousOn)
      (fun t ht => mul_nonneg (hcurv t).le
        (sin_nonneg_of_mem_Icc ⟨by linarith [ht.2], by linarith [ht.1]⟩))
      ⟨(θ+u)/2, hmid, mul_pos (hcurv _)
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩

  have hΩconv: Convex ℝ Ω := by
    clear hcont1 hvar hγ_mem; intro x hx y hy s t hs ht hst u
    have h1 := hx u; have h2 := hy u
    calc (s*x.1+t*y.1)*cos u+(s*x.2+t*y.2)*sin u
        = s*(x.1*cos u+x.2*sin u) +
          t*(y.1*cos u+y.2*sin u) := by ring
      _ ≤ s*ψ u+t*ψ u := add_le_add (mul_le_mul_of_nonneg_left h1 hs)
          (mul_le_mul_of_nonneg_left h2 ht)
      _ = ψ u := by linear_combination ψ u*hst
  have hΩc: IsCompact Ω := by
    have hcl: IsClosed Ω := by
      have: Ω = ⋂ u: ℝ, {x: ℝ×ℝ | x.1*cos u+x.2*sin u ≤ ψ u} := by
        ext x; simp [Ω]
      rw [this]
      exact isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const
    refine Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ?_)
    refine ⟨max (ψ 0) (ψ (π/2)), fun x hx => ?_⟩
    have h0 := hx 0; have hpi := hx π
    have h2 := hx (π/2); have h3 := hx (π/2+π)
    rw [hper] at h3
    have h0' := hper 0; rw [zero_add] at h0'
    simp only [cos_zero, sin_zero, cos_pi, sin_pi,
      cos_pi_div_two, sin_pi_div_two, cos_add_pi, sin_add_pi] at h0 hpi h2 h3
    rw [Prod.norm_def]
    exact max_le ((abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left _ _))
      ((abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _))
  have hΩsym: ∀ p ∈ Ω, -p ∈ Ω := by
    clear hcont1 hvar hγ_mem; intro p hp u
    have := hp (u+π)
    rw [cos_add_pi, sin_add_pi, hper] at this
    dsimp; linarith
  obtain ⟨u_min, -, hu_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr pi_nonneg) hcont.continuousOn
  let r0: ℝ := ψ u_min
  have hr0: 0 < r0 := hpos u_min
  have hψ_ge: ∀ u, r0 ≤ ψ u := by
    clear hcont1 hvar hγ_mem; intro u
    let k: ℤ := ⌊u/π⌋
    let u0: ℝ := u-k*π
    have: ψ u = ψ u0 := by conv_lhs => rw [show u = u0+k*π by simp [u0], hψ_shift]
    rw [this]
    refine hu_min ⟨?_, ?_⟩
    · have := (le_div_iff₀ pi_pos).mp (Int.floor_le (u/π)); simp only [u0, k]; linarith
    · have := (div_le_iff₀ pi_pos).mp (Int.lt_floor_add_one (u/π)).le
      simp only [u0, k]; linarith
  have hΩball: ∀ x: ℝ×ℝ, x.1^2+x.2^2 ≤ r0^2 → x ∈ Ω := by
    clear hcont1 hψ_shift hvar hγ_mem; intro x hx u
    have hcs: (x.1*cos u+x.2*sin u)^2 ≤ r0^2 := by
      have h1 := cos_sq_add_sin_sq u
      have h2 := sq_nonneg (x.1*sin u-x.2*cos u)
      nlinarith
    exact (le_of_sq_le_sq hcs hr0.le).trans (hψ_ge u)

  have hvolΩ: ofReal (∫ θ in (0: ℝ)..π, ψ θ*(ψ θ+ψ'' θ)) ≤ volume Ω := by
    clear hcont1 hψ_shift hvar; let Φ: ℝ×ℝ → ℝ×ℝ := fun p => (p.1*(γ p.2).1, p.1*(γ p.2).2)
    let U: Set (ℝ×ℝ) := Ioo 0 1 ×ˢ (Ioo 0 π ∪ Ioo π (2*π))
    have hUm: MeasurableSet U :=
      measurableSet_Ioo.prod (measurableSet_Ioo.union measurableSet_Ioo)
    have hΦ_sub: Φ '' U ⊆ Ω := by
      rintro _ ⟨⟨t, θ⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩ u
      dsimp only [Φ]
      have h1 := hsupport θ u
      have h2: 0 < ψ u := hpos u
      calc t*(γ θ).1*cos u+t*(γ θ).2*sin u
          = t*((γ θ).1*cos u+(γ θ).2*sin u) := by ring
        _ ≤ t*ψ u := mul_le_mul_of_nonneg_left h1 ht0.le
        _ ≤ 1*ψ u := mul_le_mul_of_nonneg_right ht1.le h2.le
        _ = ψ u := one_mul _
    have hΦ_inj: InjOn Φ U := by
      rintro ⟨t1, θ1⟩ ⟨⟨ht1, -⟩, hθ1⟩ ⟨t2, θ2⟩ ⟨⟨ht2, -⟩, hθ2⟩ heq
      simp only [Φ, Prod.mk.injEq] at heq
      have hpair1: t1*((γ θ1).1*cos θ2+(γ θ1).2*sin θ2) = t2*ψ θ2 := by
        calc t1*((γ θ1).1*cos θ2+(γ θ1).2*sin θ2)
            = (t1*(γ θ1).1)*cos θ2+(t1*(γ θ1).2)*sin θ2 := by ring
          _ = (t2*(γ θ2).1)*cos θ2+(t2*(γ θ2).2)*sin θ2 := by
              rw [heq.1, heq.2]
          _ = t2*(ψ θ2*(cos θ2^2+sin θ2^2)) := by simp only [γ]; ring
          _ = t2*ψ θ2 := by rw [cos_sq_add_sin_sq, mul_one]
      have hpair2: t2*((γ θ2).1*cos θ1+(γ θ2).2*sin θ1) = t1*ψ θ1 := by
        calc t2*((γ θ2).1*cos θ1+(γ θ2).2*sin θ1)
            = (t2*(γ θ2).1)*cos θ1+(t2*(γ θ2).2)*sin θ1 := by ring
          _ = (t1*(γ θ1).1)*cos θ1+(t1*(γ θ1).2)*sin θ1 := by
              rw [heq.1, heq.2]
          _ = t1*(ψ θ1*(cos θ1^2+sin θ1^2)) := by simp only [γ]; ring
          _ = t1*ψ θ1 := by rw [cos_sq_add_sin_sq, mul_one]
      have ht_eq: t1 = t2 := by
        have hle2: t2 ≤ t1 := by
          have: t2*ψ θ2 ≤ t1*ψ θ2 :=
            hpair1 ▸ mul_le_mul_of_nonneg_left (hsupport θ1 θ2) ht1.le
          exact le_of_mul_le_mul_right this (hpos θ2)
        have hle1: t1 ≤ t2 := by
          have: t1*ψ θ1 ≤ t2*ψ θ1 :=
            hpair2 ▸ mul_le_mul_of_nonneg_left (hsupport θ2 θ1) ht2.le
          exact le_of_mul_le_mul_right this (hpos θ1)
        exact le_antisymm hle1 hle2
      subst ht_eq
      refine Prod.ext rfl ?_
      have heq1: (γ θ1).1*cos θ2+(γ θ1).2*sin θ2 = ψ θ2 :=
        mul_left_cancel₀ ht1.ne' hpair1
      have heq2: (γ θ2).1*cos θ1+(γ θ2).2*sin θ1 = ψ θ1 :=
        mul_left_cancel₀ ht1.ne' hpair2
      have hnot1: ¬(θ1 < θ2 ∧ θ2 < θ1+π) := fun ⟨a, b⟩ =>
        (hsupport_strict θ1 θ2 a b).ne heq1
      have hnot2: ¬(θ2 < θ1 ∧ θ1 < θ2+π) := fun ⟨a, b⟩ =>
        (hsupport_strict θ2 θ1 a b).ne heq2
      have hθ1_b: 0 < θ1 ∧ θ1 < 2*π := by
        rcases hθ1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hθ2_b: 0 < θ2 ∧ θ2 < 2*π := by
        rcases hθ2 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hγpi: ∀ s, (γ (s+π)).1 = -(γ s).1 ∧ (γ (s+π)).2 = -(γ s).2 := fun s => by
        simp only [γ, hper, hper1, cos_add_pi, sin_add_pi]
        exact ⟨by ring, by ring⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hge: θ1+π ≤ θ2 := by by_contra h; exact hnot1 ⟨hlt, not_le.mp h⟩
        rcases eq_or_lt_of_le hge with hpi | hgt_pi
        · subst hpi
          have: (γ θ1).1*cos (θ1+π)+(γ θ1).2*sin (θ1+π) = -ψ θ1 := by
            simp only [γ, cos_add_pi, sin_add_pi]
            linear_combination -ψ θ1*cos_sq_add_sin_sq θ1
          rw [this, hper] at heq1
          linarith [hpos θ1]
        · have ⟨ha1, hb1⟩ := hγpi (θ2-2*π)
          have ⟨ha2, hb2⟩ := hγpi (θ2-π)
          rw [show θ2-2*π+π = θ2-π by ring] at ha1 hb1
          rw [sub_add_cancel] at ha2 hb2
          have hlt' := hsupport_strict (θ2-2*π) θ1 (by linarith) (by linarith)
          have hsum: (γ (θ2-2*π)).1*cos θ1+(γ (θ2-2*π)).2*sin θ1 =
              ψ θ1 := by rw [← heq2, ha2, hb2, ha1, hb1]; ring
          linarith
      · have hge: θ2+π ≤ θ1 := by by_contra h; exact hnot2 ⟨hgt, not_le.mp h⟩
        rcases eq_or_lt_of_le hge with hpi | hgt_pi
        · subst hpi
          have: (γ θ2).1*cos (θ2+π)+(γ θ2).2*sin (θ2+π) = -ψ θ2 := by
            simp only [γ, cos_add_pi, sin_add_pi]
            linear_combination -ψ θ2*cos_sq_add_sin_sq θ2
          rw [this, hper] at heq2
          linarith [hpos θ2]
        · have ⟨ha1, hb1⟩ := hγpi (θ1-2*π)
          have ⟨ha2, hb2⟩ := hγpi (θ1-π)
          rw [show θ1-2*π+π = θ1-π by ring] at ha1 hb1
          rw [sub_add_cancel] at ha2 hb2
          have hlt' := hsupport_strict (θ1-2*π) θ2 (by linarith) (by linarith)
          have hsum: (γ (θ1-2*π)).1*cos θ2+(γ (θ1-2*π)).2*sin θ2 =
              ψ θ2 := by rw [← heq1, ha2, hb2, ha1, hb1]; ring
          linarith
    have hγd: ∀ θ, HasDerivAt (fun s => (γ s).1) (-(ψ θ+ψ'' θ)*sin θ) θ ∧
        HasDerivAt (fun s => (γ s).2) ((ψ θ+ψ'' θ)*cos θ) θ := fun θ => by
      constructor
      · refine (((hd1 θ).mul (hasDerivAt_cos θ)).sub
          ((hd2 θ).mul (hasDerivAt_sin θ))).congr_deriv (by ring)
      · refine (((hd1 θ).mul (hasDerivAt_sin θ)).add
          ((hd2 θ).mul (hasDerivAt_cos θ))).congr_deriv (by ring)
    let dΦ: ℝ×ℝ → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ p.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (p.1*(-(ψ p.2+ψ'' p.2)*sin p.2), p.1*((ψ p.2+ψ'' p.2)*cos p.2))
    have hΦd: ∀ p, HasFDerivAt Φ (dΦ p) p := fun p => by
      have hf1: HasFDerivAt (fun q: ℝ×ℝ => q.1*(γ q.2).1)
          ((γ p.2).1•ContinuousLinearMap.fst ℝ ℝ ℝ +
           (p.1*(-(ψ p.2+ψ'' p.2)*sin p.2))•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((hγd p.2).1.comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      have hf2: HasFDerivAt (fun q: ℝ×ℝ => q.1*(γ q.2).2)
          ((γ p.2).2•ContinuousLinearMap.fst ℝ ℝ ℝ +
           (p.1*((ψ p.2+ψ'' p.2)*cos p.2))•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((hγd p.2).2.comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dΦ,
        mul_comm])
    have hdet: ∀ p ∈ U, |(dΦ p).det| = p.1*(ψ p.2*(ψ p.2+ψ'' p.2)) := by
      intro p hp
      let b: Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun q i => if i = 0 then q.1 else q.2
            invFun := fun f => (f 0, f 1)
            left_inv := fun q => by simp
            right_inv := fun f => by ext i; fin_cases i <;> simp
            map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
            map_smul' := fun c q => by ext i; fin_cases i <;> simp }
      change |(dΦ p).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00: LinearMap.toMatrix b b (dΦ p).toLinearMap 0 0 = (γ p.2).1 := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      have h10: LinearMap.toMatrix b b (dΦ p).toLinearMap 1 0 = (γ p.2).2 := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      have h01: LinearMap.toMatrix b b (dΦ p).toLinearMap 0 1 =
          p.1*(-(ψ p.2+ψ'' p.2)*sin p.2) := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      have h11: LinearMap.toMatrix b b (dΦ p).toLinearMap 1 1 =
          p.1*((ψ p.2+ψ'' p.2)*cos p.2) := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      rw [h00, h01, h10, h11]
      have hval: (γ p.2).1*(p.1*((ψ p.2+ψ'' p.2)*cos p.2)) -
          p.1*(-(ψ p.2+ψ'' p.2)*sin p.2)*(γ p.2).2 =
          p.1*(ψ p.2*(ψ p.2+ψ'' p.2)) := by
        simp only [γ]
        linear_combination p.1*ψ p.2*(ψ p.2+ψ'' p.2)*cos_sq_add_sin_sq p.2
      rw [hval, abs_of_pos (mul_pos hp.1.1 (mul_pos (hpos p.2) (hcurv p.2)))]
    have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUm
      (fun p _ => (hΦd p).hasFDerivWithinAt) hΦ_inj (fun _ => (1: ℝ≥0∞))
    rw [setLIntegral_one] at hcov
    have hlhs: ∫⁻ p in U, ofReal |(dΦ p).det| * 1 =
        ofReal (∫ θ in (0: ℝ)..π, ψ θ*(ψ θ+ψ'' θ)) := by
      have hcongr: ∫⁻ p in U, ofReal |(dΦ p).det| * 1 =
          ∫⁻ p in U, ofReal p.1*ofReal (ψ p.2*(ψ p.2+ψ'' p.2)) := by
        refine setLIntegral_congr_fun hUm fun p hp => ?_
        rw [mul_one, hdet p hp, ofReal_mul hp.1.1.le]
      rw [hcongr, Measure.volume_eq_prod]; dsimp only [U]; rw [← Measure.prod_restrict,
        lintegral_prod_mul (f :=
          fun x: ℝ => ofReal x) measurable_id'.ennreal_ofReal.aemeasurable
          (by fun_prop: Measurable fun s => ofReal (ψ s*(ψ s+ψ'' s))).aemeasurable]
      have ht_int: ∫⁻ t in Ioo (0: ℝ) 1, ofReal t = ofReal (1/2) := by
        have hi01: IntegrableOn (fun r: ℝ => r) (Ioc (0: ℝ) 1) volume :=
          ((continuous_id': Continuous fun r: ℝ => r).continuousOn.integrableOn_Icc
            (μ := volume)).mono_set Ioc_subset_Icc_self
        have h1 := ofReal_integral_eq_lintegral_ofReal hi01
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t (ht: t ∈ Ioc (0: ℝ) 1) => ht.1.le)
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← h1,
          ← intervalIntegral.integral_of_le (by norm_num)]
        simp
      have hper2: ∀ u, ψ'' (u+π) = ψ'' u := fun u => by
        have h1: HasDerivAt (fun t => ψ' (t+π)) (ψ'' (u+π)) u :=
          (hd2 (u+π)).comp_add_const u π
        have h2: HasDerivAt (fun t => ψ' (t+π)) (ψ'' u) u := by
          simp_rw [hper1]; exact hd2 u
        exact h1.unique h2
      let w: ℝ → ℝ := fun θ => ψ θ*(ψ θ+ψ'' θ)
      have hwc: Continuous w := by fun_prop
      have hw0: ∀ θ, 0 ≤ w θ := fun θ => mul_nonneg (hpos θ).le (hcurv θ).le
      have hθ1: ∫⁻ θ in Ioo (0: ℝ) π, ofReal (w θ) =
          ofReal (∫ θ in (0: ℝ)..π, w θ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hwc.integrableOn_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ => hw0 θ),
          ← intervalIntegral.integral_of_le pi_pos.le]
      have hθ2: ∫⁻ θ in Ioo π (2*π), ofReal (w θ) =
          ofReal (∫ θ in (0: ℝ)..π, w θ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hwc.integrableOn_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ => hw0 θ),
          ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
        congr 1
        have := intervalIntegral.integral_comp_add_right w π (a := 0) (b := π)
        rw [zero_add, ← two_mul] at this
        rw [← this]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [w, hper, hper2]
      have hdisj: Disjoint (Ioo (0: ℝ) π) (Ioo π (2*π)) :=
        disjoint_left.mpr fun θ h1 h2 => by linarith [h1.2, h2.1]
      rw [ht_int, lintegral_union measurableSet_Ioo hdisj, hθ1, hθ2]
      have hI0: 0 ≤ ∫ θ in (0: ℝ)..π, w θ :=
        intervalIntegral.integral_nonneg pi_pos.le fun θ _ => hw0 θ
      rw [← ofReal_add hI0 hI0, ← ofReal_mul (by norm_num)]
      congr 1; ring
    rw [← hlhs, ← hcov]
    exact measure_mono hΦ_sub

  have hvolP: ofReal (∫ θ in (0: ℝ)..π, (ψ θ)⁻¹^2) ≤ volume (polar2 Ω) := by
    clear hcont1 hper1; let Ψ: ℝ×ℝ → ℝ×ℝ := fun p => (p.1*cos p.2, p.1*sin p.2)
    let V: Set (ℝ×ℝ) := {p | p.2 ∈ Ioo 0 (2*π) ∧ 0 < p.1 ∧ p.1 < (ψ p.2)⁻¹}
    have hVm: MeasurableSet V :=
      (measurableSet_Ioo.preimage measurable_snd).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst ((hcont.measurable.comp measurable_snd).inv)))
    have hΨ_sub: Ψ '' V ⊆ polar2 Ω := by
      rintro _ ⟨⟨r, θ⟩, ⟨-, hrpos, hrlt⟩, rfl⟩ x hx
      dsimp only [Ψ]
      calc x.1*(r*cos θ)+x.2*(r*sin θ)
          = r*(x.1*cos θ+x.2*sin θ) := by ring
        _ ≤ r*ψ θ := mul_le_mul_of_nonneg_left (hx θ) hrpos.le
        _ ≤ (ψ θ)⁻¹*ψ θ := mul_le_mul_of_nonneg_right hrlt.le (hpos θ).le
        _ = 1 := inv_mul_cancel₀ (hpos θ).ne'
    have hΨ_inj: InjOn Ψ V := by
      rintro ⟨r1, θ1⟩ ⟨hθ1, hr1, -⟩ ⟨r2, θ2⟩ ⟨hθ2, hr2, -⟩ heq
      simp only [Ψ, Prod.mk.injEq] at heq
      have hreq: r1 = r2 := by
        have hsq: r1^2 = r2^2 := by
          calc r1^2 = (r1*cos θ1)^2+(r1*sin θ1)^2 := by
                linear_combination -r1^2*cos_sq_add_sin_sq θ1
            _ = (r2*cos θ2)^2+(r2*sin θ2)^2 := by rw [heq.1, heq.2]
            _ = r2^2 := by linear_combination r2^2*cos_sq_add_sin_sq θ2
        have hr1': 0 < r1 := hr1
        have hr2': 0 < r2 := hr2
        nlinarith
      subst hreq
      refine Prod.ext rfl ?_
      have hc: cos θ1 = cos θ2 := mul_left_cancel₀ hr1.ne' heq.1
      have hs: sin θ1 = sin θ2 := mul_left_cancel₀ hr1.ne' heq.2
      have hcd: cos (θ1-θ2) = 1 := by
        rw [cos_sub, hc, hs, ← sq, ← sq]; exact cos_sq_add_sin_sq θ2
      by_contra hne
      have habs: 0 < |θ1-θ2| ∧ |θ1-θ2| < 2*π :=
        ⟨abs_pos.mpr (sub_ne_zero.mpr hne),
          abs_lt.mpr ⟨by linarith [hθ1.1, hθ2.2], by linarith [hθ1.2, hθ2.1]⟩⟩
      have hca: cos |θ1-θ2| = 1 := by rwa [cos_abs]
      have: sin (|θ1-θ2| / 2) = 0 := by
        have: 1-2*sin (|θ1-θ2| / 2)^2 = 1 := by
          have h2 := cos_two_mul (|θ1-θ2| / 2)
          have h3 := sin_sq_add_cos_sq (|θ1-θ2| / 2)
          rw [show 2*(|θ1-θ2| / 2) = |θ1-θ2| by ring] at h2
          linarith
        nlinarith
      exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' this
    let dΨ: ℝ×ℝ → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cos p.2, sin p.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-p.1*sin p.2, p.1*cos p.2)
    have hΨd: ∀ p, HasFDerivAt Ψ (dΨ p) p := fun p => by
      have hf1: HasFDerivAt (fun q: ℝ×ℝ => q.1*cos q.2)
          (cos p.2•ContinuousLinearMap.fst ℝ ℝ ℝ +
           (-p.1*sin p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((hasDerivAt_cos p.2).comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      have hf2: HasFDerivAt (fun q: ℝ×ℝ => q.1*sin q.2)
          (sin p.2•ContinuousLinearMap.fst ℝ ℝ ℝ +
           (p.1*cos p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((hasDerivAt_sin p.2).comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dΨ,
        mul_comm])
    have hdet: ∀ p ∈ V, |(dΨ p).det| = p.1 := by
      intro p hp
      let b: Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun q i => if i = 0 then q.1 else q.2
            invFun := fun f => (f 0, f 1)
            left_inv := fun q => by simp
            right_inv := fun f => by ext i; fin_cases i <;> simp
            map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
            map_smul' := fun c q => by ext i; fin_cases i <;> simp }
      change |(dΨ p).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00: LinearMap.toMatrix b b (dΨ p).toLinearMap 0 0 = cos p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      have h10: LinearMap.toMatrix b b (dΨ p).toLinearMap 1 0 = sin p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      have h01: LinearMap.toMatrix b b (dΨ p).toLinearMap 0 1 = -p.1*sin p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      have h11: LinearMap.toMatrix b b (dΨ p).toLinearMap 1 1 = p.1*cos p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      rw [h00, h01, h10, h11]
      have hval: cos p.2*(p.1*cos p.2)-(-p.1*sin p.2)*sin p.2 =
          p.1 := by linear_combination p.1*cos_sq_add_sin_sq p.2
      rw [hval, abs_of_pos hp.2.1]
    have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hVm
      (fun p _ => (hΨd p).hasFDerivWithinAt) hΨ_inj (fun _ => (1: ℝ≥0∞))
    rw [setLIntegral_one] at hcov
    have hlhs: ∫⁻ p in V, ofReal |(dΨ p).det| * 1 =
        ofReal (∫ θ in (0: ℝ)..π, (ψ θ)⁻¹^2) := by
      have hcongr: ∫⁻ p in V, ofReal |(dΨ p).det| * 1 =
          ∫⁻ p, V.indicator (fun q => ofReal q.1) p := by
        rw [lintegral_indicator hVm]
        exact setLIntegral_congr_fun hVm fun p hp => by rw [mul_one, hdet p hp]
      rw [hcongr, Measure.volume_eq_prod, lintegral_prod_symm _
        (measurable_fst.ennreal_ofReal.indicator hVm).aemeasurable]
      have hinner: ∀ θ: ℝ, ∫⁻ r, V.indicator (fun q => ofReal q.1) (r, θ) =
          (Ioo (0: ℝ) (2*π)).indicator
            (fun s => ofReal ((ψ s)⁻¹^2/2)) θ := by
        intro θ
        by_cases hθ: θ ∈ Ioo (0: ℝ) (2*π)
        · rw [indicator_of_mem hθ]
          have hind: (fun r: ℝ => V.indicator (fun q => ofReal q.1) (r, θ)) =
              (Ioo (0: ℝ) (ψ θ)⁻¹).indicator (fun r => ofReal r) := by
            ext r; by_cases hr: r ∈ Ioo (0: ℝ) (ψ θ)⁻¹
            · have hm: (r, θ) ∈ V := ⟨hθ, hr.1, hr.2⟩
              rw [indicator_of_mem hr, indicator_of_mem hm]
            · have hnm: (r, θ) ∉ V := fun h => hr ⟨h.2.1, h.2.2⟩
              rw [indicator_of_notMem hr, indicator_of_notMem hnm]
          have hi: IntegrableOn (fun r: ℝ => r) (Ioc 0 (ψ θ)⁻¹) :=
            (continuous_id': Continuous fun r: ℝ =>
              r).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          have hval := ofReal_integral_eq_lintegral_ofReal hi
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le)
          simp only [hind, lintegral_indicator measurableSet_Ioo]
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hval,
            ← intervalIntegral.integral_of_le (inv_nonneg.mpr (hpos θ).le)]
          simp
        · rw [indicator_of_notMem hθ]
          have: (fun r: ℝ => V.indicator (fun q => ofReal q.1) (r, θ)) = fun _ => 0 := by
            ext r; have hnm: (r, θ) ∉ V :=
              fun h => hθ h.1; exact indicator_of_notMem hnm (fun q: ℝ×ℝ => ofReal q.1)
          simp [this]
      simp_rw [hinner]
      have hgc: Continuous (fun s: ℝ => (ψ s)⁻¹^2) :=
        (hcont.inv₀ fun s => (hpos s).ne').pow 2
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (hgc.div_const 2).integrableOn_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ => by positivity),
        ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
      congr 1
      rw [intervalIntegral.integral_div,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hgc.intervalIntegrable 0 π) (hgc.intervalIntegrable π (2*π))]
      have hsh := intervalIntegral.integral_comp_add_right (fun s => (ψ s)⁻¹^2) π (a := 0) (b :=
        π)
      rw [zero_add, ← two_mul] at hsh
      have heq2: (∫ s in π..(2*π), (ψ s)⁻¹^2) = ∫ s in (0: ℝ)..π, (ψ s)⁻¹^2 := by
        rw [← hsh]; exact intervalIntegral.integral_congr fun s _ => by simp [hper]
      rw [heq2]; ring
    rw [← hlhs, ← hcov]
    exact measure_mono hΨ_sub

  let I1: ℝ := ∫ θ in (0: ℝ)..π, ψ θ*(ψ θ+ψ'' θ)
  let I2: ℝ := ∫ θ in (0: ℝ)..π, (ψ θ)⁻¹^2
  clear hsupport; have hI1_0: 0 ≤ I1 := intervalIntegral.integral_nonneg pi_pos.le
    fun θ _ => mul_nonneg (hpos θ).le (hcurv θ).le
  have hI2_0: 0 ≤ I2 := intervalIntegral.integral_nonneg pi_pos.le
    fun θ _ => sq_nonneg _
  have hI12: I1*I2 ≤ π^2 := by
    have hen: ofReal (I1*I2) ≤ ofReal (π^2) := by
      rw [ofReal_mul hI1_0]
      exact (mul_le_mul hvolΩ hvolP bot_le bot_le).trans
        (blaschke_santalo_2d hΩconv hΩc hΩsym hr0 hΩball)
    exact (ofReal_le_ofReal_iff (sq_nonneg π)).mp hen

  let F: ℝ → ℝ := fun u => √(ψ u*(ψ u+ψ'' u))
  let G: ℝ → ℝ := fun u => (ψ u)⁻¹
  let J: ℝ := ∫ u in (0: ℝ)..π, F u*G u
  have hFG: ∀ u, F u*G u = √(1+ψ'' u/ψ u) := fun u => by
    have hp := hpos u
    simp only [F, G]
    rw [← sqrt_sq (inv_nonneg.mpr hp.le), ← sqrt_mul (mul_nonneg hp.le (hcurv u).le)]
    congr 1; field_simp
  have hcs: J^2 ≤ I1*I2 := by
    clear hcont1 hper1 hψ_shift; have hI2_pos: 0 < I2 := intervalIntegral.integral_pos pi_pos
      ((hcont.inv₀ fun u => (hpos u).ne').pow 2).continuousOn
      (fun u _ => sq_nonneg _) ⟨0, ⟨le_rfl, pi_pos.le⟩, pow_pos (inv_pos.mpr (hpos 0)) 2⟩
    have hFc: Continuous F := by fun_prop
    have hGc: Continuous G := hcont.inv₀ fun u => (hpos u).ne'
    have hq: 0 ≤ ∫ u in (0: ℝ)..π, (I2*F u-J*G u)^2 :=
      intervalIntegral.integral_nonneg pi_pos.le fun u _ => sq_nonneg _
    have hexp: (∫ u in (0: ℝ)..π, (I2*F u-J*G u)^2) =
        I2^2*I1-2*I2*J^2+J^2*I2 := by
      have hF2: ∀ u, F u^2 = ψ u*(ψ u+ψ'' u) := fun u =>
        sq_sqrt (mul_nonneg (hpos u).le (hcurv u).le)
      have h1: (fun u => (I2*F u-J*G u)^2) =
          fun u => I2^2*(ψ u*(ψ u+ψ'' u))+(-(2*I2*J)*(F u*G u) +
            J^2*G u^2) := by
        ext u; rw [← hF2 u]; ring
      rw [h1, intervalIntegral.integral_add
        ((by fun_prop: Continuous _).intervalIntegrable _ _)
        ((by fun_prop: Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add
        ((by fun_prop: Continuous _).intervalIntegrable _ _)
        ((by fun_prop: Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      change I2^2*I1+(-(2*I2*J)*J+J^2*I2) = _
      ring
    rw [hexp] at hq
    nlinarith
  clear hsupport_strict hcont; have hJ0: 0 ≤ J := intervalIntegral.integral_nonneg pi_pos.le
    fun u _ => by rw [hFG]; exact sqrt_nonneg _
  have hJ_le: J ≤ π := le_of_sq_le_sq (hcs.trans hI12) pi_nonneg
  simpa only [J, hFG] using hJ_le

-- The isodiametric inequality in the hyperbolic plane.

noncomputable def hypArea (E: Set (ℝ×ℝ)): ℝ≥0∞ :=
  ∫⁻ p in E, ofReal ((p.2^2)⁻¹)

noncomputable def hypDistSq (p q: ℝ×ℝ): ℝ :=
  ((p.1-q.1)^2+(p.2-q.2)^2)/(p.2*q.2)

noncomputable def hypDisk (S: ℝ): Set (ℝ×ℝ) :=
  {p: ℝ×ℝ | 0 < p.2 ∧ hypDistSq p (0, 1) ≤ 2*(√(1+S^2)-1)}

private lemma radial_poincare_lintegral {ρ: ℝ} (hρ_pos: 0 < ρ) (hρ_lt1: ρ < 1) :
    ∫⁻ w in {w: ℝ×ℝ | w.1^2+w.2^2 ≤ ρ^2},
      ofReal (4/(1-w.1^2-w.2^2)^2) =
      ofReal (2*π*(2*ρ^2/(1-ρ^2))) := by
  have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let U: Set (ℝ×ℝ) := {w | w.1^2+w.2^2 ≤ ρ^2}
  let pol: ℝ×ℝ → ℝ×ℝ := fun p => (p.1*cos p.2, p.1*sin p.2)
  let P: Set (ℝ×ℝ) := Ioc 0 ρ ×ˢ Ioo 0 (2*π)
  have hPm: MeasurableSet P := measurableSet_Ioc.prod measurableSet_Ioo
  have hpol_inj: InjOn pol P := by
    rintro ⟨r1, θ1⟩ ⟨hr1, hθ1⟩ ⟨r2, θ2⟩ ⟨hr2, hθ2⟩ heq
    simp only [pol, Prod.mk.injEq] at heq
    have hreq: r1 = r2 := by
      have hsq: r1^2 = r2^2 := by
        calc r1^2 = (r1*cos θ1)^2+(r1*sin θ1)^2 := by
              linear_combination -r1^2*cos_sq_add_sin_sq θ1
          _ = (r2*cos θ2)^2+(r2*sin θ2)^2 := by rw [heq.1, heq.2]
          _ = r2^2 := by linear_combination r2^2*cos_sq_add_sin_sq θ2
      nlinarith [hr1.1, hr2.1]
    subst hreq; refine Prod.ext rfl ?_
    have hc: cos θ1 = cos θ2 := mul_left_cancel₀ hr1.1.ne' heq.1
    have hs: sin θ1 = sin θ2 := mul_left_cancel₀ hr1.1.ne' heq.2
    have hcd: cos |θ1-θ2| = 1 := by
      rw [cos_abs, cos_sub, hc, hs, ← sq, ← sq]; exact cos_sq_add_sin_sq θ2
    by_contra hne
    have h0: 0 < |θ1-θ2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h2: |θ1-θ2| < 2*π :=
      abs_lt.mpr ⟨by linarith [hθ1.1, hθ2.2], by linarith [hθ1.2, hθ2.1]⟩
    have hs0: sin (|θ1-θ2| / 2)^2 = 0 := by
      have ha := cos_two_mul (|θ1-θ2| / 2)
      have hb := sin_sq_add_cos_sq (|θ1-θ2| / 2)
      rw [show 2*(|θ1-θ2| / 2) = |θ1-θ2| by ring] at ha; linarith
    exact (pow_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) 2).ne' hs0
  have hU_diff: volume (U \ pol '' P) = 0 := by
    have hsub: U \ pol '' P ⊆ univ ×ˢ ({0}: Set ℝ) := by
      rintro ⟨u, v⟩ ⟨huv, hn⟩
      refine ⟨trivial, ?_⟩
      change u^2+v^2 ≤ ρ^2 at huv
      by_contra hv0; apply hn
      have hv2: 0 < v^2 := sq_pos_of_ne_zero hv0
      have huv_pos: 0 < u^2+v^2 := by linarith [sq_nonneg u]
      let r: ℝ := √(u^2+v^2)
      have hr_pos: 0 < r := sqrt_pos.mpr huv_pos
      have hr2: r^2 = u^2+v^2 := sq_sqrt huv_pos.le
      have hr_le: r ≤ ρ := by rw [← sqrt_sq hρ_pos.le]; exact sqrt_le_sqrt huv
      have hur_lo: -1 ≤ u/r := (le_div_iff₀ hr_pos).mpr (by nlinarith [sq_nonneg (u+r)])
      have hur_hi: u/r ≤ 1 := (div_le_one hr_pos).mpr (by nlinarith [sq_nonneg (u-r)])
      let α: ℝ := arccos (u/r)
      have hα_pos: 0 < α := lt_of_le_of_ne (arccos_nonneg _) fun h => by
        have h1: u/r = 1 := by
          have := congr_arg cos h.symm
          rwa [cos_arccos hur_lo hur_hi, cos_zero] at this
        have hu: u = r := by have := (div_eq_iff hr_pos.ne').mp h1; linarith
        nlinarith
      have hα_lt: α < π := lt_of_le_of_ne (arccos_le_pi _) fun h => by
        have h1: u/r = -1 := by
          have := congr_arg cos h
          rwa [cos_arccos hur_lo hur_hi, cos_pi] at this
        have hu: u = -r := by have := (div_eq_iff hr_pos.ne').mp h1; linarith
        nlinarith
      have hcosα: r*cos α = u := by
        dsimp [α]; rw [cos_arccos hur_lo hur_hi]; exact mul_div_cancel₀ u hr_pos.ne'
      have hsinα: (r*sin α)^2 = v^2 := by
        calc (r*sin α)^2 = r^2*(1-cos α^2) := by
              linear_combination r^2*cos_sq_add_sin_sq α
          _ = r^2-(r*cos α)^2 := by ring
          _ = v^2 := by rw [hr2, hcosα]; ring
      have hsp: 0 ≤ r*sin α :=
        mul_nonneg hr_pos.le (sin_nonneg_of_mem_Icc ⟨hα_pos.le, hα_lt.le⟩)
      rcases lt_or_gt_of_ne hv0 with hvn | hvp
      · have hsv: r*sin α = -v := by nlinarith [hsp]
        refine ⟨(r, 2*π-α), ⟨⟨hr_pos, hr_le⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        ext <;> dsimp only [pol]
        · rw [cos_two_pi_sub]; exact hcosα
        · rw [sin_two_pi_sub, mul_neg, hsv, neg_neg]
      · have hsv: r*sin α = v := by nlinarith [hsp]
        exact ⟨(r, α), ⟨⟨hr_pos, hr_le⟩, ⟨hα_pos, by linarith [pi_pos]⟩⟩, Prod.ext hcosα hsv⟩
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hpol_sub: pol '' P ⊆ U := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    change (r*cos θ)^2+(r*sin θ)^2 ≤ ρ^2
    have: (r*cos θ)^2+(r*sin θ)^2 = r^2 := by
      linear_combination r^2*cos_sq_add_sin_sq θ
    rw [this]; nlinarith [hr.1, hr.2]
  have hae: (pol '' P: Set (ℝ×ℝ)) =ᵐ[volume] U :=
    (ae_le_set.mpr (by simp [Set.sdiff_eq_empty.mpr hpol_sub])).antisymm (ae_le_set.mpr hU_diff)
  change ∫⁻ w in U, _ = _
  rw [← Measure.restrict_congr_set hae]
  let dpol: ℝ×ℝ → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cos p.2, sin p.2) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-p.1*sin p.2, p.1*cos p.2)
  have hpold: ∀ p, HasFDerivAt pol (dpol p) p := fun p => by
    have hf1: HasFDerivAt (fun q: ℝ×ℝ => q.1*cos q.2)
        (cos p.2•ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-p.1*sin p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
        ((hasDerivAt_cos p.2).comp_hasFDerivAt p
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp; ring)
    have hf2: HasFDerivAt (fun q: ℝ×ℝ => q.1*sin q.2)
        (sin p.2•ContinuousLinearMap.fst ℝ ℝ ℝ +
         (p.1*cos p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
        ((hasDerivAt_sin p.2).comp_hasFDerivAt p
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp; ring)
    exact (hf1.prodMk hf2).congr_fderiv
      (ContinuousLinearMap.ext fun q => by ext <;> simp [dpol, mul_comm])
  have hdet_pol: ∀ p ∈ P, |(dpol p).det| = p.1 := fun p hp => by
    let b: Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    change |(dpol p).toLinearMap.det| = p.1
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00: LinearMap.toMatrix b b (dpol p).toLinearMap 0 0 = cos p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    have h10: LinearMap.toMatrix b b (dpol p).toLinearMap 1 0 = sin p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    have h01: LinearMap.toMatrix b b (dpol p).toLinearMap 0 1 = -p.1*sin p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    have h11: LinearMap.toMatrix b b (dpol p).toLinearMap 1 1 = p.1*cos p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    rw [h00, h01, h10, h11,
      show cos p.2*(p.1*cos p.2)-(-p.1*sin p.2)*sin p.2 = p.1 by
        linear_combination p.1*cos_sq_add_sin_sq p.2,
      abs_of_pos hp.1.1]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hPm
    (fun p _ => (hpold p).hasFDerivWithinAt) hpol_inj]
  have hrad: ∫⁻ p in P, ofReal |(dpol p).det| *
      ofReal (4/(1-(pol p).1^2-(pol p).2^2)^2) =
      ∫⁻ p in P, ofReal (4*p.1/(1-p.1^2)^2)*1 := by
    refine setLIntegral_congr_fun hPm fun p hp => ?_
    rw [mul_one, hdet_pol p hp, ← ofReal_mul hp.1.1.le]
    congr 1
    have: 1-(pol p).1^2-(pol p).2^2 = 1-p.1^2 := by
      dsimp [pol]; linear_combination -p.1^2*cos_sq_add_sin_sq p.2
    rw [this]; ring
  clear hpold hPm hdet_pol; rw [hrad, Measure.volume_eq_prod]; dsimp only [P]
  rw [← Measure.prod_restrict, lintegral_prod_mul
    (by fun_prop: Measurable fun r: ℝ => ofReal (4*r/(1-r^2)^2)).aemeasurable
    aemeasurable_const]
  have hθ_int: ∫⁻ _ in Ioo (0: ℝ) (2*π), (1: ℝ≥0∞) = ofReal (2*π) := by
    rw [setLIntegral_one, volume_Ioo, sub_zero]
  have hr_int: ∫⁻ r in Ioc (0: ℝ) ρ, ofReal (4*r/(1-r^2)^2) =
      ofReal (2*ρ^2/(1-ρ^2)) := by
    have hcont_r: ContinuousOn (fun r: ℝ => 4*r/(1-r^2)^2) (Icc 0 ρ) :=
      (by fun_prop: Continuous fun r: ℝ => 4*r).continuousOn.div
        ((by fun_prop: Continuous fun r: ℝ => (1-r^2)^2).continuousOn)
        fun r hr => pow_ne_zero 2 (by nlinarith [hr.1, hr.2])
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont_r.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
          div_nonneg (mul_nonneg (by norm_num) hr.1.le) (sq_nonneg _)),
      ← intervalIntegral.integral_of_le hρ_pos.le]
    congr 1
    let F: ℝ → ℝ := fun r => 2/(1-r^2)
    have hFd: ∀ r ∈ uIcc 0 ρ, HasDerivAt F (4*r/(1-r^2)^2) r := by
      intro r hr; rw [uIcc_of_le hρ_pos.le] at hr
      have hne: 1-r^2 ≠ 0 := by nlinarith [hr.1, hr.2]
      have hd: HasDerivAt (fun s: ℝ => 1-s^2) (-2*r) r :=
        ((hasDerivAt_const r (1: ℝ)).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by simp)
      exact ((hasDerivAt_const r (2: ℝ)).div hd hne).congr_deriv (by field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      (hcont_r.intervalIntegrable_of_Icc hρ_pos.le)]
    dsimp only [F]; have: 1-ρ^2 ≠ 0 := by nlinarith [hρ_pos]
    field_simp; ring
  have hnn: 0 ≤ 2*ρ^2/(1-ρ^2) := div_nonneg (by positivity) (by nlinarith)
  rw [hr_int, hθ_int, ← ofReal_mul hnn, mul_comm (2*ρ^2/(1-ρ^2))]

theorem hypArea_disk {S: ℝ} (hS: 0 ≤ S) :
    hypArea (hypDisk S) = ofReal (2*π*(√(1+S^2)-1)) := by
  have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let C: ℝ := √(1+S^2)
  have hC1: 1 ≤ C := by
    dsimp [C]; exact one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  by_cases hS0: S = 0
  · rw [hS0]
    have hsub: hypDisk 0 = {(0, 1)} := by
      ext ⟨x, y⟩; change (0 < y ∧ ((x-0)^2+(y-1)^2)/(y*1) ≤ _) ↔ _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sqrt_one, sub_self, mul_zero, mul_one, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hy, hle⟩
        have hnum: (x-0)^2+(y-1)^2 ≤ 0 := by
          have := (div_le_iff₀ hy).mp hle; linarith
        exact ⟨by nlinarith [sq_nonneg x, sq_nonneg (y-1)],
          by nlinarith [sq_nonneg x, sq_nonneg (y-1)]⟩
      · rintro ⟨hx, hy⟩; simp [hx, hy]
    rw [hsub, hypArea]
    have hsing: volume ({((0: ℝ), (1: ℝ))}: Set (ℝ×ℝ)) = 0 := by
      have: ({((0: ℝ), (1: ℝ))}: Set (ℝ×ℝ)) = ({0}: Set ℝ) ×ˢ ({1}: Set ℝ) := by
        ext ⟨x, y⟩; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
    simp [Measure.restrict_eq_zero.mpr hsing]
  have hSpos: 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  have hCgt: 1 < C := by
    dsimp [C]
    calc (1: ℝ) = √1 := by simp
      _ < √(1+S^2) := sqrt_lt_sqrt (by norm_num) (by linarith [sq_pos_of_pos hSpos])
  let ρ: ℝ := √((C-1)/(C+1))
  have hρ_pos: 0 < ρ := sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hρ_sq: ρ^2 = (C-1)/(C+1) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hρ_lt1: ρ < 1 := by
    have: ρ^2 < 1^2 := by rw [hρ_sq, one_pow, div_lt_one (by linarith)]; linarith
    nlinarith [hρ_pos]

  let cay: ℝ×ℝ → ℝ×ℝ := fun w =>
    (2*w.2/((1-w.1)^2+w.2^2), (1-w.1^2-w.2^2)/((1-w.1)^2+w.2^2))
  let U: Set (ℝ×ℝ) := {w | w.1^2+w.2^2 ≤ ρ^2}
  have hUm: MeasurableSet U := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hden_pos: ∀ w ∈ U, 0 < (1-w.1)^2+w.2^2 := by
    intro w hw; change w.1^2+w.2^2 ≤ ρ^2 at hw
    have: w.1 < 1 := by nlinarith [sq_nonneg w.2, sq_nonneg (w.1-1)]
    positivity
  have hcay_img: cay '' U = hypDisk S := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, huv, heq⟩
      rw [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      change u^2+v^2 ≤ ρ^2 at huv
      have hd: 0 < (1-u)^2+v^2 := hden_pos (u, v) huv
      have h1mr: 0 < 1-u^2-v^2 := by nlinarith
      refine ⟨div_pos h1mr hd, ?_⟩
      change ((2*v/((1-u)^2+v^2)-0)^2 +
        ((1-u^2-v^2)/((1-u)^2+v^2)-1)^2) /
        ((1-u^2-v^2)/((1-u)^2+v^2)*1) ≤ 2*(C-1)
      have hid: ((2*v/((1-u)^2+v^2)-0)^2 +
          ((1-u^2-v^2)/((1-u)^2+v^2)-1)^2) /
          ((1-u^2-v^2)/((1-u)^2+v^2)*1) =
          4*(u^2+v^2)/(1-(u^2+v^2)) := by
        have hd': (1-u)^2+v^2 ≠ 0 := hd.ne'
        have h1': 1-u^2-v^2 ≠ 0 := h1mr.ne'
        have h1'': 1-(u^2+v^2) ≠ 0 := by linarith
        field_simp; ring
      rw [hid, div_le_iff₀ (by linarith)]
      have: (C+1)*(u^2+v^2) ≤ C-1 := by
        have := (le_div_iff₀ (by linarith: 0 < C+1)).mp (huv.trans_eq hρ_sq); linarith
      nlinarith
    · rintro ⟨hy, hle⟩
      change ((x-0)^2+(y-1)^2)/(y*1) ≤ 2*(C-1) at hle
      have hD: 0 < x^2+(y+1)^2 := by positivity
      let u: ℝ := (x^2+y^2-1)/(x^2+(y+1)^2)
      let v: ℝ := 2*x/(x^2+(y+1)^2)
      have hr2: u^2+v^2 = (x^2+(y-1)^2)/(x^2+(y+1)^2) := by
        dsimp [u, v]; field_simp; ring
      refine ⟨(u, v), ?_, ?_⟩
      · change u^2+v^2 ≤ ρ^2
        rw [hr2, hρ_sq, div_le_div_iff₀ hD (by linarith)]
        have hle' := (div_le_iff₀ (by linarith: 0 < y*1)).mp hle
        nlinarith
      · have h1mu: (1-u)^2+v^2 = 4/(x^2+(y+1)^2) := by
          dsimp [u, v]; field_simp; ring
        have h1mr: 1-u^2-v^2 = 4*y/(x^2+(y+1)^2) := by
          dsimp [u, v]; field_simp; ring
        ext <;> dsimp [cay]
        · rw [h1mu]; dsimp [v]; field_simp; ring
        · rw [h1mu, h1mr]; have: y ≠ 0 := hy.ne'; field_simp
  have hcay_inj: InjOn cay U := by
    rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
    have inv: ∀ u v: ℝ, (u, v) ∈ U →
        let p := cay (u, v)
        ((p.1^2+p.2^2-1)/(p.1^2+(p.2+1)^2),
         2*p.1/(p.1^2+(p.2+1)^2)) = (u, v) := by
      intro u v huv
      have hd: ((1-u)^2+v^2) ≠ 0 := (hden_pos (u, v) huv).ne'
      dsimp only [cay]
      have hsum: (2*v/((1-u)^2+v^2))^2 +
          ((1-u^2-v^2)/((1-u)^2+v^2)+1)^2 =
          4/((1-u)^2+v^2) := by field_simp; ring
      ext <;> dsimp <;> rw [hsum] <;> field_simp <;> ring
    have e1 := inv u1 v1 h1
    have e2 := inv u2 v2 h2
    dsimp only at e1 e2
    rw [heq] at e1
    exact e1.symm.trans e2
  let dcay: ℝ×ℝ → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := fun w =>
    let D := (1-w.1)^2+w.2^2
    let a := 4*(1-w.1)*w.2/D^2
    let b := 2*((1-w.1)^2-w.2^2)/D^2
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a, b) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b, -a)
  have hcayd: ∀ w ∈ U, HasFDerivAt cay (dcay w) w := by
    intro w hw
    have hD: (1-w.1)^2+w.2^2 ≠ 0 := (hden_pos w hw).ne'
    have hfst: HasFDerivAt (fun q: ℝ×ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd: HasFDerivAt (fun q: ℝ×ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hDd: HasFDerivAt (fun q: ℝ×ℝ => (1-q.1)^2+q.2^2)
        ((-2*(1-w.1))•ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2*w.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      have h1: HasFDerivAt (fun q: ℝ×ℝ => (1-q.1)^2)
          ((-2*(1-w.1))•ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
        (((hasFDerivAt_const (1: ℝ) w).sub hfst).pow 2).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp)
      have h2: HasFDerivAt (fun q: ℝ×ℝ => q.2^2)
          ((2*w.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
        (hsnd.pow 2).congr_fderiv (ContinuousLinearMap.ext fun q => by simp)
      exact h1.add h2
    have hn1: HasFDerivAt (fun q: ℝ×ℝ => 2*q.2)
        ((2: ℝ)•ContinuousLinearMap.snd ℝ ℝ ℝ) w := hsnd.const_mul 2
    have hn2: HasFDerivAt (fun q: ℝ×ℝ => 1-q.1^2-q.2^2)
        ((-2*w.1)•ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-2*w.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      (((hasFDerivAt_const (1: ℝ) w).sub (hfst.pow 2)).sub (hsnd.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp; ring)
    have hDinv: HasFDerivAt (fun q: ℝ×ℝ => ((1-q.1)^2+q.2^2)⁻¹)
        (-(((1-w.1)^2+w.2^2)^2)⁻¹•((-2*(1-w.1))•ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2*w.2)•ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
      (hasDerivAt_inv hD).comp_hasFDerivAt w hDd |>.congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp)
    have hq1: HasFDerivAt (fun q: ℝ×ℝ => 2*q.2*((1-q.1)^2+q.2^2)⁻¹) _ w :=
      hn1.mul hDinv
    have hq2: HasFDerivAt (fun q: ℝ×ℝ =>
      (1-q.1^2-q.2^2)*((1-q.1)^2+q.2^2)⁻¹) _ w := hn2.mul hDinv
    simp_rw [show cay = fun q: ℝ×ℝ => (2*q.2*((1-q.1)^2+q.2^2)⁻¹,
      (1-q.1^2-q.2^2)*((1-q.1)^2+q.2^2)⁻¹) by ext q <;> simp [cay,
        div_eq_mul_inv]]
    exact (hq1.prodMk hq2).congr_fderiv
      (ContinuousLinearMap.ext fun q => by ext <;> simp [dcay] <;> field_simp <;> ring)
  have hdet_cay: ∀ w ∈ U, |(dcay w).det| * (((cay w).2^2)⁻¹) =
      4/(1-w.1^2-w.2^2)^2 := by
    intro w hw
    have hD: 0 < (1-w.1)^2+w.2^2 := hden_pos w hw
    change w.1^2+w.2^2 ≤ ρ^2 at hw
    have h1mr: 0 < 1-w.1^2-w.2^2 := by nlinarith
    let b: Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    have hdet: |(dcay w).det| = 4/((1-w.1)^2+w.2^2)^2 := by
      change |(dcay w).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have m00: LinearMap.toMatrix b b (dcay w).toLinearMap 0 0 =
          4*(1-w.1)*w.2/((1-w.1)^2+w.2^2)^2 := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      have m10: LinearMap.toMatrix b b (dcay w).toLinearMap 1 0 =
          2*((1-w.1)^2-w.2^2)/((1-w.1)^2+w.2^2)^2 := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      have m01: LinearMap.toMatrix b b (dcay w).toLinearMap 0 1 =
          2*((1-w.1)^2-w.2^2)/((1-w.1)^2+w.2^2)^2 := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      have m11: LinearMap.toMatrix b b (dcay w).toLinearMap 1 1 =
          -(4*(1-w.1)*w.2/((1-w.1)^2+w.2^2)^2) := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      rw [m00, m01, m10, m11]
      have hval: (4*(1-w.1)*w.2/((1-w.1)^2+w.2^2)^2) *
          -(4*(1-w.1)*w.2/((1-w.1)^2+w.2^2)^2) -
          (2*((1-w.1)^2-w.2^2)/((1-w.1)^2+w.2^2)^2) *
          (2*((1-w.1)^2-w.2^2)/((1-w.1)^2+w.2^2)^2) =
          -(4/((1-w.1)^2+w.2^2)^2) := by field_simp; ring
      rw [hval, abs_neg, abs_of_pos (by positivity)]
    rw [hdet]; dsimp only [cay]; field_simp
  rw [hypArea, ← hcay_img,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUm
      (fun w hw => (hcayd w hw).hasFDerivWithinAt) hcay_inj]
  have h1: ∫⁻ w in U, ofReal |(dcay w).det| * ofReal (((cay w).2^2)⁻¹) =
      ∫⁻ w in U, ofReal (4/(1-w.1^2-w.2^2)^2) := by
    refine setLIntegral_congr_fun hUm fun w hw => ?_
    rw [← ofReal_mul (abs_nonneg _), hdet_cay w hw]
  clear hden_pos hcayd hUm hdet_cay; rw [h1]
  rw [radial_poincare_lintegral hρ_pos hρ_lt1, hρ_sq]
  congr 2
  have: C+1 ≠ 0 := by linarith
  field_simp; ring

private noncomputable def horoSteiner (K: Set (ℝ×ℝ)): Set (ℝ×ℝ) :=
  {p | (∃ x, (x, p.2) ∈ K) ∧ |p.1| ≤ (volume {x: ℝ | (x, p.2) ∈ K}).toReal/2}

private lemma horoSteiner_props {K: Set (ℝ×ℝ)} {S B: ℝ}
    (hKc: IsCompact K) (_hS: 0 ≤ S) (hB: 0 ≤ B)
    (hsub: K ⊆ hypDisk B)
    (hdiam: ∀ p ∈ K, ∀ q ∈ K, hypDistSq p q ≤ 4*S^2) :
    IsCompact (horoSteiner K) ∧
      horoSteiner K ⊆ hypDisk B ∧
      (∀ p ∈ horoSteiner K, ∀ q ∈ horoSteiner K, hypDistSq p q ≤ 4*S^2) ∧
      hypArea (horoSteiner K) = hypArea K ∧
      (∫ p in horoSteiner K, p.1^2/p.2^3 ≤ ∫ p in K, p.1^2/p.2^3) ∧
      (∫ p in horoSteiner K, p.1^2/p.2^3 = ∫ p in K, p.1^2/p.2^3 →
        hypArea (K \ (fun p: ℝ×ℝ => (-p.1, p.2)) ⁻¹' K) = 0) := by
  let CB: ℝ := √(1+B^2)
  have hCB1: 1 ≤ CB := by
    dsimp [CB]; exact one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

  have hdisk_bounds: ∀ p ∈ hypDisk B,
      (CB+B)⁻¹ ≤ p.2 ∧ p.2 ≤ CB+B ∧ |p.1| ≤ CB+B := by
    rintro ⟨x, y⟩ ⟨hy, hle⟩
    change ((x-0)^2+(y-1)^2)/(y*1) ≤ 2*(CB-1) at hle
    have hle': x^2+y^2+1 ≤ 2*CB*y := by
      have := (div_le_iff₀ (by linarith: 0 < y*1)).mp hle; linarith
    have hCB_sq: CB^2 = 1+B^2 := sq_sqrt (by positivity)
    have hpos: 0 < CB+B := by linarith
    have hy_hi: y ≤ CB+B := by nlinarith [sq_nonneg x, sq_nonneg (y-CB)]
    have hy_lo: (CB+B)⁻¹ ≤ y := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      have: (y-(CB-B))*(y-(CB+B)) ≤ 0 := by nlinarith [sq_nonneg x]
      have hge: CB-B ≤ y := by
        by_contra hlt; have: 0 < (y-(CB-B))*(y-(CB+B)) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith
      calc (1: ℝ) = (CB+B)*(CB-B) := by nlinarith
        _ ≤ (CB+B)*y := mul_le_mul_of_nonneg_left hge hpos.le
    have hx_hi: |x| ≤ CB+B := by
      have: x^2 ≤ (CB+B)^2 := by nlinarith
      rw [← sqrt_sq_eq_abs, ← sqrt_sq hpos.le]; exact sqrt_le_sqrt this
    exact ⟨hy_lo, hy_hi, hx_hi⟩
  let M: ℝ := CB+B
  have hM_pos: 0 < M := by dsimp [M]; linarith
  have hslice_c: ∀ y: ℝ, IsCompact {x: ℝ | (x, y) ∈ K} := fun y =>
    Metric.isCompact_of_isClosed_isBounded
      (hKc.isClosed.preimage (continuous_id.prodMk continuous_const))
      (isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx => (hdisk_bounds _ (hsub hx)).2.2⟩)
  have hslice_fin: ∀ y: ℝ, volume {x: ℝ | (x, y) ∈ K} ≠ ⊤ := fun y =>
    ((measure_mono (t := Icc (-M) M) fun x hx =>
      abs_le.mp (hdisk_bounds _ (hsub hx)).2.2).trans_lt
      (by rw [volume_Icc]; exact ofReal_lt_top)).ne
  have hsub_st: horoSteiner K ⊆ hypDisk B := by
    rintro ⟨u, y⟩ ⟨⟨x0, hx0⟩, hu⟩
    let Sy: Set ℝ := {x | (x, y) ∈ K}
    have hSyc := hslice_c y
    have hne: Sy.Nonempty := ⟨x0, hx0⟩
    let a := sInf Sy; let b := sSup Sy
    have ha: a ∈ Sy := hSyc.sInf_mem hne
    have hb: b ∈ Sy := hSyc.sSup_mem hne
    have hL: (volume Sy).toReal/2 ≤ (b-a)/2 := by
      have hv: volume Sy ≤ ofReal (b-a) := by
        rw [← volume_Icc]
        exact measure_mono fun x hx => ⟨csInf_le hSyc.bddBelow hx, le_csSup hSyc.bddAbove hx⟩
      have htr := toReal_mono ofReal_ne_top hv
      rw [toReal_ofReal (sub_nonneg.mpr (csInf_le hSyc.bddBelow hb))] at htr
      linarith
    have hu_max: |u| ≤ max |a| |b| := by
      have: (b-a)/2 ≤ max |a| |b| := by
        rcases le_max_iff.mp (le_rfl: max |a| |b| ≤ max |a| |b|) with _ | _ <;>
          linarith [le_abs_self b, neg_le_abs a, le_max_left |a| |b|, le_max_right |a| |b|]
      exact hu.trans (hL.trans this)
    rcases le_total |a| |b| with hab | hba
    · have ⟨hy, hd⟩ := hsub hb
      refine ⟨hy, le_trans ?_ hd⟩
      have husq: u^2 ≤ b^2 := by
        have := hu_max.trans (max_eq_right hab).le
        nlinarith [sq_abs u, sq_abs b, abs_nonneg u]
      dsimp [hypDistSq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · have ⟨hy, hd⟩ := hsub ha
      refine ⟨hy, le_trans ?_ hd⟩
      have husq: u^2 ≤ a^2 := by
        have := hu_max.trans (max_eq_left hba).le
        nlinarith [sq_abs u, sq_abs a, abs_nonneg u]
      dsimp [hypDistSq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hcomp_st: IsCompact (horoSteiner K) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      (isBounded_iff_forall_norm_le.mpr ⟨M, fun p hp => by
        have ⟨_, h2, h3⟩ := hdisk_bounds p (hsub_st hp)
        have h0 := (hsub_st hp).1
        rw [Prod.norm_def, norm_eq_abs, norm_eq_abs, abs_of_pos h0]
        exact max_le h3 h2⟩)
    refine isSeqClosed_iff_isClosed.mp fun p u hmem hlim => ?_
    have hex: ∃ x, (x, u.2) ∈ K := by
      choose xs hxs using fun n => (hmem n).1
      have hbdd: ∀ n, xs n ∈ Icc (-M) M := fun n =>
        abs_le.mp (hdisk_bounds _ (hsub (hxs n))).2.2
      obtain ⟨x0, -, φ, hφ, hx0⟩ := isCompact_Icc.tendsto_subseq hbdd
      have htp: Tendsto (fun n => (xs (φ n), (p (φ n)).2)) atTop (𝓝 (x0, u.2)) :=
        hx0.prodMk_nhds (((continuous_snd.tendsto u).comp hlim).comp hφ.tendsto_atTop)
      exact ⟨x0, hKc.isClosed.mem_of_tendsto htp (Eventually.of_forall fun n => hxs (φ n))⟩
    refine ⟨hex, ?_⟩

    let A: ℕ → Set ℝ := fun n => {x | (x, (p n).2) ∈ K}
    have hlimsup_sub: Filter.limsup A atTop ⊆ {x | (x, u.2) ∈ K} := by
      intro x hx
      rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx
      have hφ_ex: ∀ k: ℕ, ∃ n ≥ k, x ∈ A n := hx
      choose ns hns_ge hns_mem using hφ_ex
      have htend: Tendsto ns atTop atTop :=
        tendsto_atTop_mono hns_ge tendsto_id
      have htp: Tendsto (fun k => (x, (p (ns k)).2)) atTop (𝓝 (x, u.2)) :=
        tendsto_const_nhds.prodMk_nhds (((continuous_snd.tendsto u).comp hlim).comp htend)
      exact hKc.isClosed.mem_of_tendsto htp (Eventually.of_forall hns_mem)
    have hbound_top: volume (⋃ n, A n) ≠ ⊤ :=
      ((measure_mono (t := Icc (-M) M)
        (iUnion_subset fun n x hx => abs_le.mp (hdisk_bounds _ (hsub hx)).2.2)).trans_lt
        (by rw [volume_Icc]; exact ofReal_lt_top)).ne
    let Bseq: ℕ → Set ℝ := fun k => ⋃ n ≥ k, A n
    have hBanti: Antitone Bseq := fun k1 k2 hk x hx => by
      simp only [Bseq, mem_iUnion] at hx ⊢
      obtain ⟨n, hn, hxn⟩ := hx; exact ⟨n, hk.trans hn, hxn⟩
    have hBm: ∀ k, NullMeasurableSet (Bseq k) volume := fun _ =>
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        (hslice_c (p n).2).isClosed.measurableSet).nullMeasurableSet
    have hB0fin: volume (Bseq 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hbound_top (measure_mono (iUnion₂_subset fun n _ => subset_iUnion A n))
    have hBinter: (⋂ k, Bseq k) ⊆ {x | (x, u.2) ∈ K} := fun x hx => by
      refine hlimsup_sub ?_
      rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
      intro k; simpa [Bseq] using mem_iInter.mp hx k
    have hBtend := tendsto_measure_iInter_atTop hBm hBanti ⟨0, hB0fin⟩
    suffices ∀ ε > 0, |u.1| ≤ ((volume {x | (x, u.2) ∈ K}).toReal+ε)/2 by
      by_contra hgt
      let d := |u.1| - (volume {x | (x, u.2) ∈ K}).toReal/2
      have hd := this d (by dsimp [d]; linarith [not_le.mp hgt])
      dsimp [d] at hd; linarith
    intro ε hε
    have hlt_top: volume (⋂ k, Bseq k) <
        ofReal ((volume {x | (x, u.2) ∈ K}).toReal+ε) := by
      refine (measure_mono hBinter).trans_lt ?_
      have hnn: 0 ≤ (volume {x | (x, u.2) ∈ K}).toReal := toReal_nonneg
      have hlt': ofReal (volume {x | (x, u.2) ∈ K}).toReal <
          ofReal ((volume {x | (x, u.2) ∈ K}).toReal+ε) :=
        (ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rwa [ofReal_toReal (hslice_fin u.2)] at hlt'
    obtain ⟨k0, hk0⟩ := (hBtend.eventually (gt_mem_nhds hlt_top)).exists
    have hev: ∀ᶠ n in atTop,
        volume (A n) < ofReal ((volume {x | (x, u.2) ∈ K}).toReal+ε) :=
      Filter.eventually_atTop.mpr ⟨k0, fun n hn =>
        (measure_mono (subset_biUnion_of_mem (u := A) hn)).trans_lt hk0⟩
    have hev_le: ∀ᶠ n in atTop,
        |(p n).1| ≤ ((volume {x | (x, u.2) ∈ K}).toReal+ε)/2 := by
      filter_upwards [hev] with n hn
      have h1 := (hmem n).2
      have htr := toReal_mono ofReal_ne_top hn.le
      rw [toReal_ofReal (by positivity)] at htr
      linarith
    exact le_of_tendsto ((continuous_abs.comp continuous_fst).tendsto u |>.comp hlim) hev_le
  have hdiam_st: ∀ p ∈ horoSteiner K, ∀ q ∈ horoSteiner K, hypDistSq p q ≤ 4*S^2 := by
    rintro ⟨u1, y1⟩ ⟨⟨x1, hx1⟩, hu1⟩ ⟨u2, y2⟩ ⟨⟨x2, hx2⟩, hu2⟩
    let S1: Set ℝ := {x | (x, y1) ∈ K}; let S2: Set ℝ := {x | (x, y2) ∈ K}
    have h1c := hslice_c y1; have h2c := hslice_c y2
    let a1 := sInf S1; let b1 := sSup S1; let a2 := sInf S2; let b2 := sSup S2
    have ha1: a1 ∈ S1 := h1c.sInf_mem ⟨x1, hx1⟩
    have hb1: b1 ∈ S1 := h1c.sSup_mem ⟨x1, hx1⟩
    have ha2: a2 ∈ S2 := h2c.sInf_mem ⟨x2, hx2⟩
    have hb2: b2 ∈ S2 := h2c.sSup_mem ⟨x2, hx2⟩
    have hL1: (volume S1).toReal/2 ≤ (b1-a1)/2 := by
      have hv: volume S1 ≤ ofReal (b1-a1) := by
        rw [← volume_Icc]
        exact measure_mono fun x hx => ⟨csInf_le h1c.bddBelow hx, le_csSup h1c.bddAbove hx⟩
      have htr := toReal_mono ofReal_ne_top hv
      rw [toReal_ofReal (sub_nonneg.mpr (csInf_le h1c.bddBelow hb1))] at htr
      linarith
    have hL2: (volume S2).toReal/2 ≤ (b2-a2)/2 := by
      have hv: volume S2 ≤ ofReal (b2-a2) := by
        rw [← volume_Icc]
        exact measure_mono fun x hx => ⟨csInf_le h2c.bddBelow hx, le_csSup h2c.bddAbove hx⟩
      have htr := toReal_mono ofReal_ne_top hv
      rw [toReal_ofReal (sub_nonneg.mpr (csInf_le h2c.bddBelow hb2))] at htr
      linarith
    have hdiff: |u1-u2| ≤ max |b1-a2| |b2-a1| := by
      have hsum: |u1-u2| ≤ ((b1-a2)+(b2-a1))/2 := by
        have := abs_sub u1 u2
        linarith [abs_le.mp hu1, abs_le.mp hu2]
      have: ((b1-a2)+(b2-a1))/2 ≤ max |b1-a2| |b2-a1| := by
        linarith [le_abs_self (b1-a2), le_abs_self (b2-a1),
          le_max_left |b1-a2| |b2-a1|, le_max_right |b1-a2| |b2-a1|]
      exact hsum.trans this
    have hy1: 0 < y1 := (hsub hx1).1
    have hy2: 0 < y2 := (hsub hx2).1
    rcases le_total |b1-a2| |b2-a1| with hle | hle
    · refine le_trans ?_ (hdiam (b2, y2) hb2 (a1, y1) ha1)
      have hsq: (u1-u2)^2 ≤ (b2-a1)^2 := by
        have := hdiff.trans (max_eq_right hle).le
        nlinarith [sq_abs (u1-u2), sq_abs (b2-a1), abs_nonneg (u1-u2)]
      dsimp [hypDistSq]
      rw [mul_comm y2 y1]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · refine le_trans ?_ (hdiam (b1, y1) hb1 (a2, y2) ha2)
      have hsq: (u1-u2)^2 ≤ (b1-a2)^2 := by
        have := hdiff.trans (max_eq_left hle).le
        nlinarith [sq_abs (u1-u2), sq_abs (b1-a2), abs_nonneg (u1-u2)]
      dsimp [hypDistSq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hfiber_vol: ∀ y: ℝ,
      volume {u: ℝ | (u, y) ∈ horoSteiner K} = volume {x: ℝ | (x, y) ∈ K} := by
    intro y
    by_cases hne: ∃ x, (x, y) ∈ K
    · have heq: {u: ℝ | (u, y) ∈ horoSteiner K} =
          Icc (-((volume {x: ℝ | (x, y) ∈ K}).toReal/2))
            ((volume {x: ℝ | (x, y) ∈ K}).toReal/2) := by
        ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ _) ↔ _
        simp [hne, abs_le]
      rw [heq, volume_Icc]
      have: (volume {x: ℝ | (x, y) ∈ K}).toReal/2 -
          -((volume {x: ℝ | (x, y) ∈ K}).toReal/2) =
          (volume {x: ℝ | (x, y) ∈ K}).toReal := by ring
      rw [this, ofReal_toReal (hslice_fin y)]
    · have h1: {u: ℝ | (u, y) ∈ horoSteiner K} = ∅ := by
        ext u; change ((∃ x, (x, y) ∈ K) ∧ _) ↔ False; simp [hne]
      have h2: {x: ℝ | (x, y) ∈ K} = ∅ := by
        ext x; change (x, y) ∈ K ↔ False; exact ⟨fun h => hne ⟨x, h⟩, False.elim⟩
      rw [h1, h2]
  have harea_st: hypArea (horoSteiner K) = hypArea K := by
    have hcalc: ∀ A: Set (ℝ×ℝ), MeasurableSet A →
        hypArea A = ∫⁻ y, ofReal ((y^2)⁻¹)*volume {x: ℝ | (x, y) ∈ A} := by
      intro A hAm
      rw [hypArea, ← lintegral_indicator hAm, Measure.volume_eq_prod,
        lintegral_prod_symm _ ((by fun_prop: Measurable fun p: ℝ×ℝ =>
          ofReal ((p.2^2)⁻¹)).indicator hAm).aemeasurable]
      refine lintegral_congr fun y => ?_
      have hind: (fun x: ℝ => A.indicator (fun p => ofReal ((p.2^2)⁻¹)) (x, y)) =
          {x: ℝ | (x, y) ∈ A}.indicator (fun _ => ofReal ((y^2)⁻¹)) := by
        ext x; by_cases hx: (x, y) ∈ A
        · have hx': x ∈ {x: ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx': x ∉ {x: ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm: MeasurableSet {x: ℝ | (x, y) ∈ A} :=
        hAm.preimage (measurable_id.prodMk measurable_const)
      rw [hind, lintegral_indicator_const hSm]
    rw [hcalc _ hcomp_st.isClosed.measurableSet, hcalc _ hKc.isClosed.measurableSet]
    exact lintegral_congr fun y => by rw [hfiber_vol y]

  have hfiber_mom: ∀ (A: Set ℝ), IsCompact A → A ⊆ Icc (-M) M →
      let L := (volume A).toReal/2
      (∫ u in Icc (-L) L, u^2 ≤ ∫ x in A, x^2) ∧
      (∫ u in Icc (-L) L, u^2 = ∫ x in A, x^2 → volume (A \ Icc (-L) L) = 0) := by
    intro A hAc hAM L
    have hAm: MeasurableSet A := hAc.isClosed.measurableSet
    have hBm: MeasurableSet (Icc (-L) L) := measurableSet_Icc
    have hAfin: volume A ≠ ⊤ :=
      ((measure_mono hAM).trans_lt (by rw [volume_Icc]; exact ofReal_lt_top)).ne
    have hvol_eq: volume (Icc (-L) L) = volume A := by
      rw [volume_Icc, show L - -L = (volume A).toReal by dsimp [L]; ring,
        ofReal_toReal hAfin]
    have hBfin: volume (Icc (-L) L) ≠ ⊤ := hvol_eq ▸ hAfin
    have hdiff_vol: (volume (A \ Icc (-L) L)).toReal = (volume (Icc (-L) L \ A)).toReal := by
      have h1 := measure_inter_add_sdiff (μ := volume) A hBm
      have h2 := measure_inter_add_sdiff (μ := volume) (Icc (-L) L) hAm
      rw [inter_comm (Icc (-L) L) A, hvol_eq] at h2
      have hfin_int: volume (A ∩ Icc (-L) L) ≠ ⊤ :=
        ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
      exact congr_arg toReal
        ((ENNReal.add_right_inj hfin_int).mp (h1.trans h2.symm))
    have hintA: IntegrableOn (fun x: ℝ => x^2) A :=
      (continuous_pow 2).continuousOn.integrableOn_compact hAc
    have hintB: IntegrableOn (fun x: ℝ => x^2) (Icc (-L) L) :=
      (continuous_pow 2).continuousOn.integrableOn_Icc
    have hsplitA: ∫ x in A, x^2 =
        (∫ x in A ∩ Icc (-L) L, x^2)+∫ x in A \ Icc (-L) L, x^2 := by
      rw [← integral_inter_add_sdiff hBm hintA]
    have hsplitB: ∫ x in Icc (-L) L, x^2 =
        (∫ x in A ∩ Icc (-L) L, x^2)+∫ x in Icc (-L) L \ A, x^2 := by
      rw [inter_comm, ← integral_inter_add_sdiff hAm hintB]
    have hlo: L^2*(volume (A \ Icc (-L) L)).toReal ≤ ∫ x in A \ Icc (-L) L, x^2 := by
      have: ∫ _ in A \ Icc (-L) L, L^2 = (volume (A \ Icc (-L) L)).toReal*L^2 := by
        simp [Measure.real]
      rw [mul_comm, ← this]
      have hABf: volume (A \ Icc (-L) L) < ⊤ :=
        (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)).lt_top
      exact setIntegral_mono_on (integrableOn_const (hs := hABf.ne)) (hintA.mono_set sdiff_subset)
        (hAm.diff hBm) fun x hxm => by
          have hx := hxm.2
          have hgt: L < |x| := not_le.mp fun h => hx (abs_le.mp h)
          have hL0: 0 ≤ L := by dsimp [L]; positivity
          nlinarith [sq_abs x]
    have hhi: ∫ x in Icc (-L) L \ A, x^2 ≤ L^2*(volume (Icc (-L) L \ A)).toReal := by
      have: ∫ _ in Icc (-L) L \ A, L^2 = (volume (Icc (-L) L \ A)).toReal*L^2 := by
        simp [Measure.real]
      rw [mul_comm, ← this]
      have hBAf: volume (Icc (-L) L \ A) < ⊤ :=
        (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)).lt_top
      exact setIntegral_mono_on (hintB.mono_set sdiff_subset) (integrableOn_const (hs := hBAf.ne))
        (hBm.diff hAm) fun x hxm => by
          have hx := hxm.1
          have hle: |x| ≤ L := abs_le.mpr hx
          nlinarith [sq_abs x, abs_nonneg x]
    have hgap: 0 ≤ (∫ x in A \ Icc (-L) L, (x^2-L^2)) :=
      setIntegral_nonneg (hAm.diff hBm) fun x hxm => by
        have hx := hxm.2
        have hgt: L < |x| := not_le.mp fun h => hx (abs_le.mp h)
        have hL0: 0 ≤ L := by dsimp [L]; positivity
        nlinarith [sq_abs x]
    have hgap_eq: (∫ x in A \ Icc (-L) L, (x^2-L^2)) =
        (∫ x in A \ Icc (-L) L, x^2)-L^2*(volume (A \ Icc (-L) L)).toReal := by
      have hABf: volume (A \ Icc (-L) L) < ⊤ :=
        (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)).lt_top
      rw [integral_sub (hintA.mono_set sdiff_subset) (integrableOn_const (hs := hABf.ne))]
      simp [Measure.real, mul_comm]
    have hlo': L^2*(volume (Icc (-L) L \ A)).toReal ≤ ∫ x in A \ Icc (-L) L, x^2 := by
      rwa [← hdiff_vol]
    have hgoal1: ∫ x in Icc (-L) L, x^2 ≤ ∫ x in A, x^2 := by linarith
    refine ⟨hgoal1, fun heq => ?_⟩
    have heq': ∫ x in Icc (-L) L, x^2 = ∫ x in A, x^2 := heq
    have hzero: ∫ x in A \ Icc (-L) L, (x^2-L^2) = 0 := by
      have: L^2*(volume (Icc (-L) L \ A)).toReal = L^2*(volume (A \ Icc (-L) L)).toReal :=
        by rw [hdiff_vol]
      linarith
    have hABf': volume (A \ Icc (-L) L) < ⊤ :=
      (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)).lt_top
    have hint_diff: IntegrableOn (fun x: ℝ => x^2-L^2) (A \ Icc (-L) L) :=
      (hintA.mono_set sdiff_subset).sub (integrableOn_const (hs := hABf'.ne))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem (hAm.diff hBm) fun x hxm => by
        have hx := hxm.2
        have hgt: L < |x| := not_le.mp fun h => hx (abs_le.mp h)
        have hL0: 0 ≤ L := by dsimp [L]; positivity
        have hsq: L^2 < x^2 := by nlinarith [sq_abs x]
        exact sub_nonneg.mpr hsq.le) hint_diff).mp hzero
    have hpos_on: ∀ x ∈ A \ Icc (-L) L, x^2-L^2 ≠ 0 := fun x hxm => by
      have hx := hxm.2
      have hgt: L < |x| := not_le.mp fun h => hx (abs_le.mp h)
      have hL0: 0 ≤ L := by dsimp [L]; positivity
      have: L^2 < x^2 := by nlinarith [sq_abs x]
      linarith
    rw [Filter.EventuallyEq, ae_restrict_iff' (hAm.diff hBm)] at hae0
    have: ∀ᵐ x ∂volume, x ∉ A \ Icc (-L) L := by
      filter_upwards [hae0] with x hx hmem
      exact hpos_on x hmem (hx hmem)
    exact measure_mono_null (fun x (hx: x ∈ A \ Icc (-L) L) =>
      show ¬ x ∉ A \ Icc (-L) L from fun h => h hx) (ae_iff.mp this)

  have hint_fn: ∀ A: Set (ℝ×ℝ), IsCompact A → A ⊆ hypDisk B →
      Integrable (A.indicator fun p: ℝ×ℝ => p.1^2/p.2^3) ∧
      (∫ p in A, p.1^2/p.2^3) =
        ∫ y: ℝ, (if 0 < y then (∫ x in {x | (x, y) ∈ A}, x^2)/y^3 else 0) := by
    intro A hAc hAd
    have hcontA: ContinuousOn (fun p: ℝ×ℝ => p.1^2/p.2^3) A :=
      (continuous_fst.pow 2).continuousOn.div (continuous_snd.pow 3).continuousOn
        fun p hp => pow_ne_zero 3 (hAd hp).1.ne'
    have hi: Integrable (A.indicator fun p: ℝ×ℝ => p.1^2/p.2^3) :=
      (hcontA.integrableOn_compact hAc).integrable_indicator hAc.isClosed.measurableSet
    refine ⟨hi, ?_⟩
    rw [← integral_indicator hAc.isClosed.measurableSet, Measure.volume_eq_prod,
      integral_prod_symm _ hi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; by_cases hy: 0 < y
    · rw [if_pos hy]
      have hind: (fun x: ℝ => A.indicator (fun p: ℝ×ℝ => p.1^2/p.2^3) (x, y)) =
          fun x => ({x: ℝ | (x, y) ∈ A}.indicator fun s: ℝ => s^2) x/y^3 := by
        ext x; by_cases hx: (x, y) ∈ A
        · have hx': x ∈ {x: ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx': x ∉ {x: ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm: MeasurableSet {x: ℝ | (x, y) ∈ A} :=
        hAc.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
      simp_rw [hind]; rw [integral_div, integral_indicator hSm]
    · rw [if_neg hy]
      have: (fun x: ℝ => A.indicator (fun p: ℝ×ℝ => p.1^2/p.2^3) (x, y)) =
          fun _ => 0 := by
        ext x; exact indicator_of_notMem (show (x, y) ∉ A from fun hx => hy (hAd hx).1) _
      simp [this]
  let gSt: ℝ → ℝ := fun y =>
    if 0 < y then (∫ u in {u | (u, y) ∈ horoSteiner K}, u^2)/y^3 else 0
  let gK: ℝ → ℝ := fun y =>
    if 0 < y then (∫ x in {x | (x, y) ∈ K}, x^2)/y^3 else 0
  have hg_le: ∀ y, gSt y ≤ gK y := by
    intro y; dsimp only [gSt, gK]
    by_cases hy: 0 < y
    · rw [if_pos hy, if_pos hy]
      apply div_le_div_of_nonneg_right _ (by positivity)
      by_cases hne: ∃ x, (x, y) ∈ K
      · let L := (volume {x: ℝ | (x, y) ∈ K}).toReal/2
        have heq: {u: ℝ | (u, y) ∈ horoSteiner K} = Icc (-L) L := by
          ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ L) ↔ _; simp [hne, abs_le]
        rw [heq]
        exact (hfiber_mom _ (hslice_c y)
          (fun x hx => abs_le.mp (hdisk_bounds _ (hsub hx)).2.2)).1
      · have h1: {u: ℝ | (u, y) ∈ horoSteiner K} = ∅ := by
          ext u; change ((∃ x, (x, y) ∈ K) ∧ _) ↔ False; simp [hne]
        have h2: {x: ℝ | (x, y) ∈ K} = ∅ := by
          ext x; change (x, y) ∈ K ↔ False; exact ⟨fun h => hne ⟨x, h⟩, False.elim⟩
        simp [h1, h2]
    · simp [hy]
  have hint_gSt: Integrable gSt := by
    have hi := (hint_fn _ hcomp_st hsub_st).1
    rw [Measure.volume_eq_prod] at hi
    refine hi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only [gSt]
    by_cases hy: 0 < y
    · rw [if_pos hy]
      have hind: (fun x: ℝ => (horoSteiner K).indicator
          (fun p: ℝ×ℝ => p.1^2/p.2^3) (x, y)) =
          fun x => ({x: ℝ | (x, y) ∈ horoSteiner K}.indicator fun s: ℝ => s^2) x/y^3 := by
        ext x; by_cases hx: (x, y) ∈ horoSteiner K
        · have hx': x ∈ {x: ℝ | (x, y) ∈ horoSteiner K} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx': x ∉ {x: ℝ | (x, y) ∈ horoSteiner K} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm: MeasurableSet {x: ℝ | (x, y) ∈ horoSteiner K} :=
        hcomp_st.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
      simp_rw [hind]; rw [integral_div, integral_indicator hSm]
    · rw [if_neg hy]
      have: (fun x: ℝ => (horoSteiner K).indicator
          (fun p: ℝ×ℝ => p.1^2/p.2^3) (x, y)) = fun _ => 0 := by
        ext x;
        exact indicator_of_notMem (show (x, y) ∉ horoSteiner K from fun hx => hy (hsub_st hx).1) _
      simp [this]
  have hint_gK: Integrable gK := by
    have hi := (hint_fn _ hKc hsub).1
    rw [Measure.volume_eq_prod] at hi
    refine hi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only [gK]
    by_cases hy: 0 < y
    · rw [if_pos hy]
      have hind: (fun x: ℝ => K.indicator (fun p: ℝ×ℝ => p.1^2/p.2^3) (x, y)) =
          fun x => ({x: ℝ | (x, y) ∈ K}.indicator fun s: ℝ => s^2) x/y^3 := by
        ext x; by_cases hx: (x, y) ∈ K
        · have hx': x ∈ {x: ℝ | (x, y) ∈ K} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx': x ∉ {x: ℝ | (x, y) ∈ K} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm: MeasurableSet {x: ℝ | (x, y) ∈ K} :=
        hKc.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
      simp_rw [hind]; rw [integral_div, integral_indicator hSm]
    · rw [if_neg hy]
      have: (fun x: ℝ => K.indicator (fun p: ℝ×ℝ => p.1^2/p.2^3) (x, y)) =
          fun _ => 0 := by
        ext x; exact indicator_of_notMem (show (x, y) ∉ K from fun hx => hy (hsub hx).1) _
      simp [this]
  have hmom_le: ∫ p in horoSteiner K, p.1^2/p.2^3 ≤ ∫ p in K, p.1^2/p.2^3 := by
    rw [(hint_fn _ hcomp_st hsub_st).2, (hint_fn _ hKc hsub).2]
    exact integral_mono hint_gSt hint_gK hg_le
  have hmom_eq: ∫ p in horoSteiner K, p.1^2/p.2^3 = ∫ p in K, p.1^2/p.2^3 →
      hypArea (K \ (fun p: ℝ×ℝ => (-p.1, p.2)) ⁻¹' K) = 0 := by
    intro heq
    rw [(hint_fn _ hcomp_st hsub_st).2, (hint_fn _ hKc hsub).2] at heq
    have hdiff0: ∫ y, (gK y-gSt y) = 0 := by
      rw [integral_sub hint_gK hint_gSt]; linarith
    have hae_y: gK-gSt =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y => sub_nonneg.mpr (hg_le y))
        (hint_gK.sub hint_gSt)).mp hdiff0
    have hslice_sym: ∀ᵐ y ∂volume, volume {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} = 0 := by
      filter_upwards [hae_y] with y hy
      change gK y-gSt y = 0 at hy
      by_cases hypos: 0 < y
      · by_cases hne: ∃ x, (x, y) ∈ K
        · let A: Set ℝ := {x | (x, y) ∈ K}
          let L: ℝ := (volume A).toReal/2
          have heq_st: {u: ℝ | (u, y) ∈ horoSteiner K} = Icc (-L) L := by
            ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ L) ↔ _; simp [hne, abs_le]
          dsimp only [gK, gSt] at hy
          rw [if_pos hypos, if_pos hypos, heq_st] at hy
          have hint_eq: ∫ u in Icc (-L) L, u^2 = ∫ x in A, x^2 := by
            have: (∫ x in A, x^2)/y^3 = (∫ u in Icc (-L) L, u^2)/y^3 := by linarith
            exact (div_left_inj' (pow_ne_zero 3 hypos.ne')).mp this.symm
          have hAB0: volume (A \ Icc (-L) L) = 0 :=
            (hfiber_mom A (hslice_c y)
              (fun x hx => abs_le.mp (hdisk_bounds _ (hsub hx)).2.2)).2 hint_eq
          have hBA0: volume (Icc (-L) L \ A) = 0 := by
            have h1 := measure_inter_add_sdiff (μ := volume) A (measurableSet_Icc (a := -L) (b :=
              L))
            have h2 := measure_inter_add_sdiff (μ := volume) (Icc (-L) L)
              (hslice_c y).isClosed.measurableSet
            have hveq: volume (Icc (-L) L) = volume A := by
              rw [volume_Icc, show L - -L = (volume A).toReal by dsimp [L]; ring,
                ofReal_toReal (hslice_fin y)]
            rw [inter_comm (Icc (-L) L) A, hveq, ← h1, hAB0, add_zero] at h2
            have hfin: volume (A ∩ Icc (-L) L) ≠ ⊤ :=
              ne_top_of_le_ne_top (hslice_fin y) (measure_mono inter_subset_left)
            exact (ENNReal.add_right_inj hfin).mp (by simpa using h2)
          have hsub_diff: {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} ⊆
              (A \ Icc (-L) L) ∪ ((fun x: ℝ => -x) ⁻¹' (Icc (-L) L \ A)) := by
            intro x ⟨hxK, hnxK⟩
            by_cases hxL: x ∈ Icc (-L) L
            · exact Or.inr ⟨⟨by linarith [hxL.2], by linarith [hxL.1]⟩, hnxK⟩
            · exact Or.inl ⟨hxK, hxL⟩
          refine measure_mono_null hsub_diff (measure_union_null hAB0 ?_)
          rwa [(Measure.measurePreserving_neg volume).measure_preimage (measurableSet_Icc.diff
            (hslice_c y).isClosed.measurableSet).nullMeasurableSet]
        · have: {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} = ∅ := by
            ext x; change ((x, y) ∈ K ∧ _) ↔ False; exact ⟨fun h => hne ⟨x, h.1⟩, False.elim⟩
          simp [this]
      · have: {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} = ∅ := by
          ext x; change ((x, y) ∈ K ∧ _) ↔ False
          exact ⟨fun h => hypos (hsub h.1).1, False.elim⟩
        simp [this]
    let Dset: Set (ℝ×ℝ) := K \ (fun p: ℝ×ℝ => (-p.1, p.2)) ⁻¹' K
    have hDm: MeasurableSet Dset :=
      hKc.isClosed.measurableSet.diff
        (hKc.isClosed.measurableSet.preimage (measurable_fst.neg.prodMk measurable_snd))
    rw [hypArea, ← lintegral_indicator hDm, Measure.volume_eq_prod,
      lintegral_prod_symm _ ((by fun_prop: Measurable fun p: ℝ×ℝ =>
        ofReal ((p.2^2)⁻¹)).indicator hDm).aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hslice_sym] with y hy0
    have hind: (fun x: ℝ => Dset.indicator (fun p => ofReal ((p.2^2)⁻¹)) (x, y)) =
        {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K}.indicator (fun _ => ofReal ((y^2)⁻¹)) := by
      ext x; by_cases hx: (x, y) ∈ Dset
      · have hx': x ∈ {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} := hx
        simp [indicator_of_mem hx, indicator_of_mem hx']
      · have hx': x ∉ {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} := hx
        simp [indicator_of_notMem hx, indicator_of_notMem hx']
    have hSm: MeasurableSet {x: ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} :=
      hDm.preimage (measurable_id.prodMk measurable_const)
    rw [hind, lintegral_indicator_const hSm, hy0, mul_zero]
  clear hfiber_vol hdisk_bounds; exact ⟨hcomp_st, hsub_st, hdiam_st, harea_st, hmom_le, hmom_eq⟩

private lemma abs_infDist_sub_le {α: Type*} [PseudoMetricSpace α] (x y: α) (s: Set α) :
    |Metric.infDist x s-Metric.infDist y s| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := s)],
    by rw [dist_comm]; linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s)]⟩

private lemma blaschke_subseq_2d {X: Set (ℝ×ℝ)} (hXc: IsCompact X)
    (K: ℕ → Set (ℝ×ℝ)) (_hKc: ∀ n, IsCompact (K n))
    (hKne: ∀ n, (K n).Nonempty) (hKX: ∀ n, K n ⊆ X) :
    ∃ (K0: Set (ℝ×ℝ)) (φ: ℕ → ℕ), StrictMono φ ∧ IsCompact K0 ∧ K0.Nonempty ∧ K0 ⊆ X ∧
      (∀ ε > 0, ∀ᶠ n in atTop, K (φ n) ⊆ Metric.thickening ε K0 ∧
        K0 ⊆ Metric.thickening ε (K (φ n))) := by
  obtain ⟨RX, hRX⟩ := isBounded_iff_forall_norm_le.mp hXc.isBounded
  let D: ℝ := max (2*RX+1) 1

  let Q: Type := {q: ℚ×ℚ // |(q.1: ℝ)| ≤ max RX 0+1 ∧ |(q.2: ℝ)| ≤ max RX 0+1}
  have: Countable Q := Subtype.countable
  let f: ℕ → Q → ℝ := fun n q => Metric.infDist ((q.1.1: ℝ), (q.1.2: ℝ)) (K n)
  have hf_mem: ∀ n q, f n q ∈ Icc (0: ℝ) (4*D) := by
    intro n q
    refine ⟨Metric.infDist_nonneg, ?_⟩
    obtain ⟨p, hp⟩ := hKne n
    refine (Metric.infDist_le_dist_of_mem hp).trans ?_
    rw [dist_eq_norm, Prod.norm_def]
    have hpX := hRX p (hKX n hp)
    rw [Prod.norm_def] at hpX
    have h1: |(q.1.1: ℝ)-p.1| ≤ 4*D := by
      have htr := abs_sub_le (q.1.1: ℝ) 0 p.1
      rw [sub_zero, zero_sub, abs_neg] at htr
      have ha := q.2.1; have hb: |p.1| ≤ RX :=
        (le_max_left |p.1| |p.2|).trans (by simpa [norm_eq_abs] using hpX)
      have hD1: 2*RX+1 ≤ D := le_max_left _ _
      have hD2: 1 ≤ D := le_max_right _ _
      rcases le_total 0 RX with hR0 | hR0
      · have hm: max RX 0 = RX := max_eq_left hR0; linarith
      · have hm: max RX 0 = 0 := max_eq_right hR0; linarith
    have h2: |(q.1.2: ℝ)-p.2| ≤ 4*D := by
      have htr := abs_sub_le (q.1.2: ℝ) 0 p.2
      rw [sub_zero, zero_sub, abs_neg] at htr
      have ha := q.2.2; have hb: |p.2| ≤ RX :=
        (le_max_right |p.1| |p.2|).trans (by simpa [norm_eq_abs] using hpX)
      have hD1: 2*RX+1 ≤ D := le_max_left _ _
      have hD2: 1 ≤ D := le_max_right _ _
      rcases le_total 0 RX with hR0 | hR0
      · have hm: max RX 0 = RX := max_eq_left hR0; linarith
      · have hm: max RX 0 = 0 := max_eq_right hR0; linarith
    exact max_le h1 h2
  have hseq: IsSeqCompact (Set.pi univ fun _: Q => Icc (0: ℝ) (4*D)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).isSeqCompact
  obtain ⟨g, -, φ, hφ, hg⟩ := hseq fun n => fun q _ => hf_mem n q
  rw [tendsto_pi_nhds] at hg

  have hQ_approx: ∀ x ∈ X, ∀ δ > 0, ∃ q: Q, dist x ((q.1.1: ℝ), (q.1.2: ℝ)) < δ := by
    intro x hx δ hδ
    have hxB := hRX x hx; rw [Prod.norm_def] at hxB
    have hδ': 0 < min δ 1 := lt_min hδ zero_lt_one
    obtain ⟨q1, hq1⟩ := exists_rat_btwn (show x.1-min δ 1 < x.1+min δ 1 by linarith)
    obtain ⟨q2, hq2⟩ := exists_rat_btwn (show x.2-min δ 1 < x.2+min δ 1 by linarith)
    have ha1: |(q1: ℝ)-x.1| < min δ 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have ha2: |(q2: ℝ)-x.2| < min δ 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hq1B: |(q1: ℝ)| ≤ max RX 0+1 := by
      have htr1 := abs_sub_le (q1: ℝ) x.1 0; rw [sub_zero, sub_zero] at htr1
      have hxb: |x.1| ≤ max RX 0 :=
        ((le_max_left |x.1| |x.2|).trans (by simpa [norm_eq_abs] using hxB)).trans (le_max_left
          RX 0)
      linarith [ha1.le, min_le_right δ 1]
    have hq2B: |(q2: ℝ)| ≤ max RX 0+1 := by
      have htr2 := abs_sub_le (q2: ℝ) x.2 0; rw [sub_zero, sub_zero] at htr2
      have hxb: |x.2| ≤ max RX 0 :=
        ((le_max_right |x.1| |x.2|).trans (by simpa [norm_eq_abs] using hxB)).trans
          (le_max_left RX 0)
      linarith [ha2.le, min_le_right δ 1]
    refine ⟨⟨(q1, q2), hq1B, hq2B⟩, ?_⟩
    rw [dist_eq_norm, Prod.norm_def]
    exact max_lt
      (by change |x.1-(q1: ℝ)| < δ; rw [abs_sub_comm]; exact ha1.trans_le (min_le_left _ _))
      (by change |x.2-(q2: ℝ)| < δ; rw [abs_sub_comm]; exact ha2.trans_le (min_le_left _ _))
  have hcauchy: ∀ x ∈ X, CauchySeq (fun n => Metric.infDist x (K (φ n))) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := hQ_approx x hx (ε/3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hg q).cauchySeq (ε/3) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := abs_infDist_sub_le x ((q.1.1: ℝ), (q.1.2: ℝ)) (K (φ m))
    have h2 := abs_infDist_sub_le x ((q.1.1: ℝ), (q.1.2: ℝ)) (K (φ n))
    have h3 := hN m hm n hn
    rw [dist_eq] at h3 ⊢
    change |f (φ m) q-f (φ n) q| < ε/3 at h3
    have := abs_sub_le (Metric.infDist x (K (φ m))) (f (φ m) q) (Metric.infDist x (K (φ n)))
    have := abs_sub_le (f (φ m) q) (f (φ n) q) (Metric.infDist x (K (φ n)))
    dsimp [f] at *
    linarith [abs_sub_comm (Metric.infDist ((q.1.1: ℝ), (q.1.2: ℝ)) (K (φ n)))
      (Metric.infDist x (K (φ n)))]
  let G: ℝ×ℝ → ℝ := fun x => limUnder atTop (fun n => Metric.infDist x (K (φ n)))
  have hG_tend: ∀ x ∈ X, Tendsto (fun n => Metric.infDist x (K (φ n))) atTop (𝓝 (G x)) :=
    fun x hx => (hcauchy x hx).tendsto_limUnder
  clear hf_mem hcauchy; have hG_lip: ∀ x ∈ X, ∀ y ∈ X, |G x-G y| ≤ dist x y := by
    intro x hx y hy
    exact le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp ((hG_tend x hx).sub (hG_tend y hy)))
      (Eventually.of_forall fun n => abs_infDist_sub_le x y (K (φ n)))
  have hG_unif: ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ X, |Metric.infDist x (K (φ n))-G x| < ε := by
    intro ε hε
    obtain ⟨F, hFcov⟩ := hXc.elim_nhds_subcover' (fun x _ => Metric.ball x (ε/3))
      (fun x _ => Metric.ball_mem_nhds x (by linarith))
    have hev: ∀ x: F, ∀ᶠ n in atTop, |Metric.infDist x.1.1 (K (φ n))-G x.1.1| < ε/3 :=
      fun x =>
      by simpa [dist_eq] using (Metric.tendsto_nhds.mp (hG_tend x.1.1 x.1.2)) (ε/3) (by
        linarith)
    filter_upwards [eventually_all.mpr hev] with n hn x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    have hxy': dist x y.1 < ε/3 := Metric.mem_ball.mp hxy
    have h1 := abs_le.mp (abs_infDist_sub_le x y.1 (K (φ n)))
    have h2 := abs_le.mp (hG_lip x hx y.1 y.2)
    have h3: |Metric.infDist y.1 (K (φ n))-G y.1| < ε/3 := hn ⟨y, hyF⟩
    rw [abs_lt] at h3 ⊢; constructor <;> linarith
  let K0: Set (ℝ×ℝ) := {x ∈ X | G x = 0}
  have hK0c: IsCompact K0 := by
    refine hXc.of_isClosed_subset ?_ fun x hx => hx.1
    refine isSeqClosed_iff_isClosed.mp fun p u hp hpu => ?_
    have huX: u ∈ X := hXc.isClosed.mem_of_tendsto hpu (Eventually.of_forall fun n => (hp n).1)
    refine ⟨huX, le_antisymm ?_ (ge_of_tendsto (hG_tend u huX)
      (Eventually.of_forall fun _ => Metric.infDist_nonneg))⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hpu) ε hε
    have := hG_lip u huX (p n) (hp n).1
    rw [(hp n).2, sub_zero] at this; rw [zero_add]
    exact (le_abs_self _).trans (this.trans (by rw [dist_comm]; exact (hn n le_rfl).le))
  have hK0ne: K0.Nonempty := by
    choose ps hps using fun n => hKne (φ n)
    obtain ⟨x0, hx0, ψ, hψ, hlim⟩ := hXc.tendsto_subseq fun n => hKX (φ n) (hps n)
    refine ⟨x0, hx0, le_antisymm ?_ (ge_of_tendsto (hG_tend x0 hx0)
      (Eventually.of_forall fun _ => Metric.infDist_nonneg))⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := ((hG_tend x0 hx0).comp hψ.tendsto_atTop)
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp h1) (ε/2) (by linarith)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hlim) (ε/2) (by linarith)
    let N := max N1 N2
    have ha := hN1 N (le_max_left _ _)
    have hb := hN2 N (le_max_right _ _)
    have hc: Metric.infDist x0 (K (φ (ψ N))) ≤ dist x0 (ps (ψ N)) :=
      Metric.infDist_le_dist_of_mem (hps (ψ N))
    rw [dist_eq] at ha; rw [dist_comm] at hb
    dsimp at ha hb
    linarith [abs_lt.mp ha]
  refine ⟨K0, φ, hφ, hK0c, hK0ne, fun x hx => hx.1, fun ε hε => ?_⟩
  have h1: ∀ᶠ n in atTop, K0 ⊆ Metric.thickening ε (K (φ n)) := by
    filter_upwards [hG_unif (ε/2) (by linarith)] with n hn x ⟨hxX, hx0⟩
    rw [Metric.mem_thickening_iff_infDist_lt (hKne (φ n))]
    have := hn x hxX; rw [hx0, sub_zero] at this
    linarith [abs_lt.mp this]
  have h2: ∀ᶠ n in atTop, K (φ n) ⊆ Metric.thickening ε K0 := by
    by_cases hcompl: (X \ Metric.thickening ε K0).Nonempty
    · have hcc: IsCompact (X \ Metric.thickening ε K0) :=
        hXc.diff Metric.isOpen_thickening
      have hGcont: ContinuousOn G X := fun x hx =>
        Metric.continuousWithinAt_iff.mpr fun δ hδ =>
          ⟨δ, hδ, fun y hy hxy => by rw [dist_eq]; exact (hG_lip y hy x hx).trans_lt hxy⟩
      obtain ⟨z, ⟨hzX, hzn⟩, hzmin⟩ := hcc.exists_isMinOn hcompl (hGcont.mono sdiff_subset)
      have hGz: 0 < G z := lt_of_le_of_ne
        (ge_of_tendsto (hG_tend z hzX) (Eventually.of_forall fun _ => Metric.infDist_nonneg))
        fun h0 => hzn (Metric.mem_thickening_iff.mpr ⟨z, ⟨hzX, h0.symm⟩, by simpa using hε⟩)
      filter_upwards [hG_unif (G z/2) (by linarith)] with n hn x hxK
      by_contra hxn
      have hmin: G z ≤ G x := hzmin ⟨hKX (φ n) hxK, hxn⟩
      have hd0: Metric.infDist x (K (φ n)) = 0 := Metric.infDist_zero_of_mem hxK
      have := hn x (hKX (φ n) hxK); rw [hd0, zero_sub, abs_neg] at this
      linarith [abs_lt.mp this]
    · exact Eventually.of_forall fun n x hxK => by
        by_contra hxn; exact hcompl ⟨x, hKX (φ n) hxK, hxn⟩
  clear hK0c hG_tend hG_lip hG_unif; exact h2.and h1

private noncomputable def hypRot (p: ℝ×ℝ): ℝ×ℝ :=
  ((p.1^2+p.2^2-1)/((p.1+1)^2+p.2^2),
   2*p.2/((p.1+1)^2+p.2^2))

private noncomputable def hypRotInv (q: ℝ×ℝ): ℝ×ℝ :=
  ((1-q.1^2-q.2^2)/((1-q.1)^2+q.2^2),
   2*q.2/((1-q.1)^2+q.2^2))

private lemma hypRot_left {p: ℝ×ℝ} (hp: 0 < p.2): hypRotInv (hypRot p) = p := by
  have hd: (p.1+1)^2+p.2^2 ≠ 0 := by positivity
  have hsum: (1-(hypRot p).1)^2+(hypRot p).2^2 = 4/((p.1+1)^2+p.2^2) := by
    dsimp [hypRot]; field_simp; ring
  ext <;> dsimp only [hypRotInv] <;> rw [hsum] <;> dsimp only [hypRot] <;> field_simp <;> ring

private lemma hypRot_right {q: ℝ×ℝ} (hq: 0 < q.2): hypRot (hypRotInv q) = q := by
  have hd: (1-q.1)^2+q.2^2 ≠ 0 := by positivity
  have hsum: ((hypRotInv q).1+1)^2+(hypRotInv q).2^2 = 4/((1-q.1)^2+q.2^2) := by
    dsimp [hypRotInv]; field_simp; ring
  ext <;> dsimp only [hypRot] <;> rw [hsum] <;> dsimp only [hypRotInv] <;> field_simp <;> ring

private lemma hypRot_lintegral (A: Set (ℝ×ℝ)) (g: ℝ×ℝ → ℝ≥0∞) (hAm: MeasurableSet A)
    (hAp: ∀ p ∈ A, 0 < p.2) :
    ∫⁻ q in hypRot '' A, g q*ofReal ((q.2^2)⁻¹) =
      ∫⁻ p in A, g (hypRot p)*ofReal ((p.2^2)⁻¹) := by
  have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let drot: ℝ×ℝ → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := fun p =>
    let D := (p.1+1)^2+p.2^2
    let a := 2*((p.1+1)^2-p.2^2)/D^2
    let b := 4*(p.1+1)*p.2/D^2
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a, -b) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b, a)
  have hrotd: ∀ p ∈ A, HasFDerivAt hypRot (drot p) p := fun p hp => by
    have := hAp p hp
    have hD: (p.1+1)^2+p.2^2 ≠ 0 := by positivity
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hDd: HasFDerivAt (fun q: ℝ×ℝ => (q.1+1)^2+q.2^2)
        ((2*(p.1+1))•ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2*p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (((hfst.add (hasFDerivAt_const (1: ℝ) p)).pow 2).add (hsnd.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp [mul_add])
    have hn1: HasFDerivAt (fun q: ℝ×ℝ => q.1^2+q.2^2-1)
        ((2*p.1)•ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2*p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (((hfst.pow 2).add (hsnd.pow 2)).sub (hasFDerivAt_const (1: ℝ) p)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp)
    have hn2 := hsnd.const_mul (2: ℝ)
    have hDinv: HasFDerivAt (fun q: ℝ×ℝ => ((q.1+1)^2+q.2^2)⁻¹)
        (-(((p.1+1)^2+p.2^2)^2)⁻¹•((2*(p.1+1))•ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2*p.2)•ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasDerivAt_inv hD).comp_hasFDerivAt p hDd).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp)
    have hroteq: hypRot = fun q: ℝ×ℝ =>
        ((q.1^2+q.2^2-1)*((q.1+1)^2+q.2^2)⁻¹,
         2*q.2*((q.1+1)^2+q.2^2)⁻¹) := by ext q <;> simp [hypRot, div_eq_mul_inv]
    rw [hroteq]
    exact ((hn1.mul hDinv).prodMk (hn2.mul hDinv)).congr_fderiv
      (ContinuousLinearMap.ext fun q => by ext <;> simp [drot] <;> field_simp <;> ring)
  have hdet: ∀ p ∈ A, |(drot p).det| * (((hypRot p).2^2)⁻¹) = (p.2^2)⁻¹ := fun p hp => by
    have hyp := hAp p hp
    have hD: 0 < (p.1+1)^2+p.2^2 := by positivity
    let b: Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    have hd: |(drot p).det| = 4/((p.1+1)^2+p.2^2)^2 := by
      change |(drot p).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      let a0 := 2*((p.1+1)^2-p.2^2)/((p.1+1)^2+p.2^2)^2
      let b0 := 4*(p.1+1)*p.2/((p.1+1)^2+p.2^2)^2
      have m00: LinearMap.toMatrix b b (drot p).toLinearMap 0 0 = a0 := by
        simp [drot, a0, b, LinearMap.toMatrix_apply]
      have m10: LinearMap.toMatrix b b (drot p).toLinearMap 1 0 = -b0 := by
        simp [drot, b0, b, LinearMap.toMatrix_apply]
      have m01: LinearMap.toMatrix b b (drot p).toLinearMap 0 1 = b0 := by
        simp [drot, b0, b, LinearMap.toMatrix_apply]
      have m11: LinearMap.toMatrix b b (drot p).toLinearMap 1 1 = a0 := by
        simp [drot, a0, b, LinearMap.toMatrix_apply]
      rw [m00, m01, m10, m11]
      have hv: a0*a0-b0*-b0 = 4/((p.1+1)^2+p.2^2)^2 := by
        dsimp [a0, b0]; field_simp; ring
      rw [hv, abs_of_pos (by positivity)]
    rw [hd]; dsimp only [hypRot]; field_simp; ring
  have hinj: InjOn hypRot A := fun p1 h1 p2 h2 heq => by
    have := congr_arg hypRotInv heq
    rwa [hypRot_left (hAp p1 h1), hypRot_left (hAp p2 h2)] at this
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
    (fun p hp => (hrotd p hp).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hAm fun p hp => ?_
  rw [mul_comm (g (hypRot p)), ← mul_assoc, ← ofReal_mul (abs_nonneg _), hdet p hp,
    mul_comm]

set_option maxHeartbeats 800000 in
theorem hyperbolic_isodiametric_2d {E: Set (ℝ×ℝ)} {S: ℝ}
    (hEm: MeasurableSet E) (hEsub: ∀ p ∈ E, 0 < p.2) (hS: 0 ≤ S)
    (hdiam: ∀ p ∈ E, ∀ q ∈ E, hypDistSq p q ≤ 4*S^2) :
    hypArea E ≤ ofReal (2*π*(√(1+S^2)-1)) := by
  have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance

  let B: ℝ := 2*S*√(1+S^2)
  have hB: 0 ≤ B := by positivity
  have hB_rad: 2*(√(1+B^2)-1) = 4*S^2 := by
    have: 1+B^2 = (1+2*S^2)^2 := by
      dsimp [B]
      have h1: √(1+S^2)^2 = 1+S^2 := sq_sqrt (by positivity)
      calc 1+(2*S*√(1+S^2))^2 = 1+4*S^2*√(1+S^2)^2 := by ring
        _ = 1+4*S^2*(1+S^2) := by rw [h1]
        _ = (1+2*S^2)^2 := by ring
    rw [this, sqrt_sq (by positivity)]; ring
  let X: Set (ℝ×ℝ) := hypDisk B
  have hXc: IsCompact X := by
    let CB := √(1+B^2)
    have hCB1: 1 ≤ CB := by
      exact one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hcl: IsClosed X := by
      have heq: X = {p: ℝ×ℝ | (CB+B)⁻¹ ≤ p.2 ∧
          p.1^2+(p.2-1)^2 ≤ 2*(CB-1)*p.2} := by
        ext ⟨x, y⟩
        change (0 < y ∧ ((x-0)^2+(y-1)^2)/(y*1) ≤ 2*(CB-1)) ↔ _
        constructor
        · rintro ⟨hy, hle⟩
          have h1 := (div_le_iff₀ (by linarith: 0 < y*1)).mp hle
          have hCB_sq: CB^2 = 1+B^2 := sq_sqrt (by positivity)
          have hpos: 0 < CB+B := by linarith
          refine ⟨(inv_le_iff_one_le_mul₀' hpos).mpr ?_, by linarith⟩
          have hge: CB-B ≤ y := by
            by_contra hlt
            have: 0 < (y-(CB-B))*(y-(CB+B)) :=
              mul_pos_of_neg_of_neg (by linarith)
                (by nlinarith [sq_nonneg x, sq_nonneg (y-CB)])
            nlinarith [sq_nonneg x]
          calc (1: ℝ) = (CB+B)*(CB-B) := by nlinarith
            _ ≤ (CB+B)*y := mul_le_mul_of_nonneg_left hge hpos.le
        · rintro ⟨hylo, hle⟩
          have hy: 0 < y := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hylo
          exact ⟨hy, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
      rw [heq]
      exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (by fun_prop: Continuous fun p: ℝ×ℝ => p.1^2+(p.2-1)^2)
          (by fun_prop: Continuous fun p: ℝ×ℝ => 2*(CB-1)*p.2))
    refine Metric.isCompact_of_isClosed_isBounded hcl
      (isBounded_iff_forall_norm_le.mpr ⟨CB+B, fun ⟨x, y⟩ ⟨hy, hle⟩ => ?_⟩)
    have h1 := (div_le_iff₀ (by linarith: 0 < y*1)).mp hle
    have hCB_sq: CB^2 = 1+B^2 := sq_sqrt (by positivity)
    have hyhi: y ≤ CB+B := by nlinarith [sq_nonneg x, sq_nonneg (y-CB)]
    have hxhi: |x| ≤ CB+B := by
      have hsq: x^2 ≤ (CB+B)^2 := by nlinarith
      rw [← sqrt_sq_eq_abs, ← sqrt_sq (by linarith: 0 ≤ CB+B)]
      exact sqrt_le_sqrt hsq
    rw [Prod.norm_def, norm_eq_abs, norm_eq_abs, abs_of_pos hy]
    exact max_le hxhi hyhi
  have hXarea_fin: hypArea X ≠ ⊤ := by
    rw [hypArea_disk hB]; exact ofReal_ne_top

  let Adm: Set (Set (ℝ×ℝ)) :=
    {K | IsCompact K ∧ K.Nonempty ∧ K ⊆ X ∧ ∀ p ∈ K, ∀ q ∈ K, hypDistSq p q ≤ 4*S^2}
  have hAdm_ne: Adm.Nonempty :=
    ⟨{(0, 1)}, isCompact_singleton, singleton_nonempty _,
      singleton_subset_iff.mpr ⟨zero_lt_one, by unfold hypDistSq; norm_num; positivity⟩,
      by rintro _ rfl _ rfl; unfold hypDistSq; norm_num; positivity⟩
  have hAdm_bdd: BddAbove (range fun K: Adm => (hypArea K.1).toReal) :=
    ⟨(hypArea X).toReal, by
      rintro _ ⟨K, rfl⟩
      exact toReal_mono hXarea_fin (lintegral_mono_set K.2.2.2.1)⟩

  have harea_usc: ∀ (K: ℕ → Set (ℝ×ℝ)) (K0: Set (ℝ×ℝ)),
      IsCompact K0 → K0 ⊆ X → (∀ n, K n ⊆ X) →
      (∀ ε > 0, ∀ᶠ n in atTop, K n ⊆ Metric.thickening ε K0) →
      ∀ α: ℝ, (∀ n, α ≤ (hypArea (K n)).toReal) → α ≤ (hypArea K0).toReal := by
    intro K K0 hK0c hK0X hKX hth α hα
    have hdec: Antitone (fun k: ℕ => X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0) :=
      fun j k hjk => inter_subset_inter_right X (Metric.thickening_mono
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)) K0)
    have hinter: (⋂ k: ℕ, X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0) = K0 := by
      ext p; simp only [mem_iInter, mem_inter_iff]
      constructor
      · intro h
        rw [← hK0c.isClosed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
        have hlt: ((k: ℝ)+1)⁻¹ < ε := (inv_lt_comm₀ (by positivity) hε).mpr (by linarith)
        obtain ⟨q, hq, hpq⟩ := Metric.mem_thickening_iff.mp (h k).2
        exact ⟨q, hq, hpq.trans hlt⟩
      · exact fun hp k =>
          ⟨hK0X hp, Metric.mem_thickening_iff.mpr ⟨p, hp, by rw [dist_self]; positivity⟩⟩
    have htend: Tendsto (fun k: ℕ => hypArea (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))
        atTop (𝓝 (hypArea K0)) := by
      let μh0: Measure (ℝ×ℝ) := volume.withDensity fun p => ofReal ((p.2^2)⁻¹)
      have hμ0: ∀ A: Set (ℝ×ℝ), MeasurableSet A → hypArea A = μh0 A :=
        fun A hAm => (withDensity_apply _ hAm).symm
      have h1: Tendsto (fun k: ℕ => μh0 (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))
          atTop (𝓝 (μh0 (⋂ k: ℕ, X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))) :=
        tendsto_measure_iInter_atTop
          (fun k => (hXc.isClosed.measurableSet.inter
            Metric.isOpen_thickening.measurableSet).nullMeasurableSet)
          hdec ⟨0,
            by rw [← hμ0 _ (hXc.isClosed.measurableSet.inter
              Metric.isOpen_thickening.measurableSet)];
                exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set inter_subset_left)⟩
      have h2: Tendsto (fun k: ℕ => hypArea (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))
          atTop (𝓝 (μh0 (⋂ k: ℕ, X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))) :=
        h1.congr fun k =>
          (hμ0 _ (hXc.isClosed.measurableSet.inter Metric.isOpen_thickening.measurableSet)).symm
      rw [hinter, ← hμ0 K0 hK0c.isClosed.measurableSet] at h2; exact h2
    have hge: ∀ k: ℕ, α ≤ (hypArea (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0)).toReal := by
      intro k
      obtain ⟨n, hn⟩ := (hth (((k: ℝ)+1)⁻¹) (by positivity)).exists
      exact (hα n).trans (toReal_mono
        (ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set inter_subset_left))
        (lintegral_mono_set (subset_inter (hKX n) hn)))
    exact ge_of_tendsto ((tendsto_toReal
      (ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK0X))).comp htend)
      (Filter.Eventually.of_forall fun k => hge k)
  have hdiam_lim: ∀ (K: ℕ → Set (ℝ×ℝ)) (K0: Set (ℝ×ℝ)),
      (∀ n, (K n).Nonempty) → (∀ n, ∀ p ∈ K n, ∀ q ∈ K n, hypDistSq p q ≤ 4*S^2) →
      (∀ ε > 0, ∀ᶠ n in atTop, K0 ⊆ Metric.thickening ε (K n)) →
      K0 ⊆ X → ∀ p ∈ K0, ∀ q ∈ K0, hypDistSq p q ≤ 4*S^2 := by
    intro K K0 _ hd hth hK0X p hp q hq
    have hseq_pq: ∀ k: ℕ, ∃ pn qn: ℝ×ℝ,
        dist p pn < ((k: ℝ)+1)⁻¹ ∧ dist q qn < ((k: ℝ)+1)⁻¹ ∧
        hypDistSq pn qn ≤ 4*S^2 := by
      intro k
      obtain ⟨n, hn⟩ := (hth (((k: ℝ)+1)⁻¹) (by positivity)).exists
      obtain ⟨pn, hpn, hdp⟩ := Metric.mem_thickening_iff.mp (hn hp)
      obtain ⟨qn, hqn, hdq⟩ := Metric.mem_thickening_iff.mp (hn hq)
      exact ⟨pn, qn, hdp, hdq, hd n pn hpn qn hqn⟩
    choose pn qn hdp hdq hdn using hseq_pq
    have hinv0: Tendsto (fun k: ℕ => ((k: ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpt: Tendsto pn atTop (𝓝 p) := Metric.tendsto_nhds.mpr fun ε hε => by
      filter_upwards [hinv0.eventually (gt_mem_nhds hε)] with k hk
      rw [dist_comm]; exact (hdp k).trans hk
    have hqt: Tendsto qn atTop (𝓝 q) := Metric.tendsto_nhds.mpr fun ε hε => by
      filter_upwards [hinv0.eventually (gt_mem_nhds hε)] with k hk
      rw [dist_comm]; exact (hdq k).trans hk
    have hcont_d: ContinuousAt (fun r: (ℝ×ℝ)×(ℝ×ℝ) => hypDistSq r.1 r.2) (p, q) := by
      dsimp [hypDistSq]
      exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_pos (hK0X hp).1 (hK0X hq).1).ne'
    exact le_of_tendsto (hcont_d.tendsto.comp (hpt.prodMk_nhds hqt)) (Eventually.of_forall hdn)

  let Amax: ℝ := ⨆ K: Adm, (hypArea K.1).toReal
  have hex_max: ∃ K: Set (ℝ×ℝ), K ∈ Adm ∧ (hypArea K).toReal = Amax := by
    have: Nonempty Adm := hAdm_ne.to_subtype
    have hseq: ∀ n: ℕ, ∃ K: Adm, Amax-((n: ℝ)+1)⁻¹ < (hypArea K.1).toReal := fun n =>
      exists_lt_of_lt_ciSup (by linarith [show 0 < ((n: ℝ)+1)⁻¹ by positivity])
    choose Kn hKn using hseq
    obtain ⟨K0, φ, hφ, hK0c, hK0ne, hK0X, hth⟩ := blaschke_subseq_2d hXc
      (fun n => (Kn n).1) (fun n => (Kn n).2.1) (fun n => (Kn n).2.2.1) (fun n => (Kn n).2.2.2.1)
    have hK0adm: K0 ∈ Adm := ⟨hK0c, hK0ne, hK0X,
      hdiam_lim (fun n => (Kn (φ n)).1) K0 (fun n => (Kn (φ n)).2.2.1)
        (fun n => (Kn (φ n)).2.2.2.2) (fun ε hε => (hth ε hε).mono fun _ h => h.2) hK0X⟩
    refine ⟨K0, hK0adm, le_antisymm (le_ciSup hAdm_bdd ⟨K0, hK0adm⟩) ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have hlt: ((N: ℝ)+1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]; linarith
    have hge := harea_usc (fun k => (Kn (φ (k+N))).1) K0 hK0c hK0X
      (fun k => (Kn (φ (k+N))).2.2.2.1)
      (fun δ hδ => ((tendsto_add_atTop_nat N).eventually (hth δ hδ)).mono fun _ h => h.1)
      (Amax-ε) fun k => by
        have h1: ((φ (k+N): ℝ)+1)⁻¹ ≤ ((N: ℝ)+1)⁻¹ :=
          inv_anti₀ (by positivity)
            (by exact_mod_cast Nat.add_le_add_right ((Nat.le_add_left N k).trans (hφ.id_le _)) 1)
        linarith [hKn (φ (k+N))]
    linarith

  let J: Set (ℝ×ℝ) → ℝ := fun K => ∫ p in K, hypDistSq p (0, 1)/p.2^2
  let MaxSet: Set (Set (ℝ×ℝ)) := {K ∈ Adm | (hypArea K).toReal = Amax}
  obtain ⟨Km0, hKm0a, hKm0v⟩ := hex_max
  have hMax_ne: MaxSet.Nonempty := ⟨Km0, hKm0a, hKm0v⟩
  have hJ_nonneg: ∀ K ∈ MaxSet, 0 ≤ J K := fun K hK =>
    setIntegral_nonneg hK.1.1.isClosed.measurableSet fun p hp => by
      have hy := (hK.1.2.2.1 hp).1; dsimp [hypDistSq]; positivity
  have hJ_bdd: BddBelow (range fun K: MaxSet => J K.1) :=
    ⟨0, by rintro _ ⟨K, rfl⟩; exact hJ_nonneg K.1 K.2⟩
  let Jmin: ℝ := ⨅ K: MaxSet, J K.1
  obtain ⟨Kstar, hKstar_max, hKstar_J⟩: ∃ K ∈ MaxSet, J K = Jmin := by
    have: Nonempty MaxSet := hMax_ne.to_subtype
    have hseq: ∀ n: ℕ, ∃ K: MaxSet, J K.1 < Jmin+((n: ℝ)+1)⁻¹ := fun n =>
      exists_lt_of_ciInf_lt (by linarith [show 0 < ((n: ℝ)+1)⁻¹ by positivity])
    choose Kn hKn using hseq
    obtain ⟨K0, φ, hφ, hK0c, hK0ne, hK0X, hth⟩ := blaschke_subseq_2d hXc
      (fun n => (Kn n).1) (fun n => (Kn n).2.1.1) (fun n => (Kn n).2.1.2.1)
      (fun n => (Kn n).2.1.2.2.1)
    have hK0adm: K0 ∈ Adm := ⟨hK0c, hK0ne, hK0X,
      hdiam_lim (fun n => (Kn (φ n)).1) K0 (fun n => (Kn (φ n)).2.1.2.1)
        (fun n => (Kn (φ n)).2.1.2.2.2) (fun ε hε => (hth ε hε).mono fun _ h => h.2) hK0X⟩
    have hK0area: (hypArea K0).toReal = Amax :=
      le_antisymm (le_ciSup hAdm_bdd ⟨K0, hK0adm⟩)
        (harea_usc (fun n => (Kn (φ n)).1) K0 hK0c hK0X (fun n => (Kn (φ n)).2.1.2.2.1)
          (fun ε hε => (hth ε hε).mono fun _ h => h.1) Amax
          fun n => (Kn (φ n)).2.2.symm.le)
    have hK0max: K0 ∈ MaxSet := ⟨hK0adm, hK0area⟩

    have hJ_le: J K0 ≤ Jmin := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let CB := √(1+B^2)
      let W: ℝ := 2*(CB-1)+1
      have hW_pos: 0 < W := by
        have: 1 ≤ CB := by exact one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
        linarith
      have hw_bound: ∀ p ∈ X, 0 ≤ hypDistSq p (0, 1) ∧ hypDistSq p (0, 1) ≤ W := by
        intro p hp
        refine ⟨by have := hp.1; dsimp [hypDistSq]; positivity, ?_⟩
        have := hp.2; dsimp [W, CB] at this ⊢; linarith

      have hdec: Antitone (fun k: ℕ => X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0) :=
        fun j k hjk => inter_subset_inter_right X (Metric.thickening_mono
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)) K0)
      have hinter: (⋂ k: ℕ, X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0) = K0 := by
        ext p; simp only [mem_iInter, mem_inter_iff]
        refine ⟨fun h => ?_, fun hp k =>
          ⟨hK0X hp, Metric.mem_thickening_iff.mpr ⟨p, hp, by rw [dist_self]; positivity⟩⟩⟩
        rw [← hK0c.isClosed.closure_eq, Metric.mem_closure_iff]; intro δ hδ
        obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
        obtain ⟨q, hq, hpq⟩ := Metric.mem_thickening_iff.mp (h k).2
        exact ⟨q, hq, hpq.trans ((inv_lt_comm₀ (by positivity) hδ).mpr (by linarith))⟩
      let μh: Measure (ℝ×ℝ) := volume.withDensity fun p => ofReal ((p.2^2)⁻¹)
      have hμh_eq: ∀ A: Set (ℝ×ℝ), MeasurableSet A → μh A = hypArea A := fun A hAm =>
        withDensity_apply _ hAm
      have htend: Tendsto (fun k: ℕ => (μh (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0)).toReal)
          atTop (𝓝 (μh K0).toReal) := by
        have hfin0: μh K0 ≠ ⊤ := by
          rw [hμh_eq K0 hK0c.isClosed.measurableSet]
          exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK0X)
        have hfin1: μh (X ∩ Metric.thickening (((0: ℕ): ℝ)+1)⁻¹ K0) ≠ ⊤ := by
          rw [hμh_eq _ (hXc.isClosed.measurableSet.inter Metric.isOpen_thickening.measurableSet)]
          exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set inter_subset_left)
        have h1: Tendsto (fun k: ℕ => μh (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))
            atTop (𝓝 (μh K0)) := by
          have h2: Tendsto (fun k: ℕ => μh (X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))
              atTop (𝓝 (μh (⋂ k: ℕ, X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0))) :=
            tendsto_measure_iInter_atTop
              (fun k => (hXc.isClosed.measurableSet.inter
                Metric.isOpen_thickening.measurableSet).nullMeasurableSet) hdec ⟨0, hfin1⟩
          rwa [hinter] at h2
        exact (tendsto_toReal hfin0).comp h1
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend) (ε/(4*W)) (by positivity)
      have hk' := hk k le_rfl
      rw [dist_eq, hμh_eq K0 hK0c.isClosed.measurableSet, hK0area] at hk'
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hth (((k: ℝ)+1)⁻¹) (by positivity))
      obtain ⟨N2, hN2⟩ := exists_nat_gt (2/ε)
      let n := max N1 N2
      let A := (Kn (φ n)).1
      have hAc: IsCompact A := (Kn (φ n)).2.1.1
      have hAm: MeasurableSet A := hAc.isClosed.measurableSet
      have hK0m: MeasurableSet K0 := hK0c.isClosed.measurableSet
      have hAX: A ⊆ X := (Kn (φ n)).2.1.2.2.1
      have hAsub: A ⊆ X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0 :=
        subset_inter hAX (hN1 n (le_max_left _ _)).1
      have hdiff1: (μh (A \ K0)).toReal ≤ ε/(4*W) := by
        let Uk := X ∩ Metric.thickening (((k: ℝ)+1)⁻¹) K0
        have hUkm: MeasurableSet Uk :=
          hXc.isClosed.measurableSet.inter Metric.isOpen_thickening.measurableSet
        have hle: μh (A \ K0) ≤ μh (Uk \ K0) := measure_mono (sdiff_subset_sdiff_left hAsub)
        have hUkfin: μh Uk ≠ ⊤ := by
          rw [hμh_eq Uk hUkm]; exact ne_top_of_le_ne_top hXarea_fin
            (lintegral_mono_set inter_subset_left)
        have hK0Uk: K0 ⊆ Uk := fun x hx => ⟨hK0X hx,
          Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_self]; positivity⟩⟩
        have hadd: μh (Uk \ K0)+μh K0 = μh Uk := by
          have := measure_inter_add_sdiff (μ := μh) Uk hK0m
          rwa [inter_eq_self_of_subset_right hK0Uk, add_comm] at this
        have htr: (μh (Uk \ K0)).toReal = (μh Uk).toReal-Amax := by
          have := congr_arg toReal hadd
          rw [toReal_add (ne_top_of_le_ne_top hUkfin (measure_mono sdiff_subset))
            (ne_top_of_le_ne_top hUkfin (measure_mono hK0Uk)),
            hμh_eq K0 hK0m, hK0area] at this
          linarith
        exact (toReal_mono (ne_top_of_le_ne_top hUkfin (measure_mono sdiff_subset))
          hle).trans
          (by rw [htr]; linarith [abs_lt.mp hk'])
      have hdiff2: (μh (K0 \ A)).toReal = (μh (A \ K0)).toReal := by
        have h1 := measure_inter_add_sdiff (μ := μh) A hK0m
        have h2 := measure_inter_add_sdiff (μ := μh) K0 hAm
        have heq_m: μh A = μh K0 := by
          have hfa: hypArea A ≠ ⊤ := ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hAX)
          have hf0: hypArea K0 ≠ ⊤ := ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK0X)
          rw [hμh_eq A hAm, hμh_eq K0 hK0m, ← ofReal_toReal hfa,
            ← ofReal_toReal hf0, (Kn (φ n)).2.2, hK0area]
        rw [inter_comm K0 A, ← heq_m] at h2
        have hfin: μh (A ∩ K0) ≠ ⊤ := by
          rw [hμh_eq _ (hAm.inter hK0m)]
          exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set (inter_subset_left.trans hAX))
        exact congr_arg toReal ((ENNReal.add_right_inj hfin).mp (h2.trans h1.symm))
      have hint_J: ∀ C: Set (ℝ×ℝ), IsCompact C → C ⊆ X →
          IntegrableOn (fun p: ℝ×ℝ => hypDistSq p (0, 1)/p.2^2) C := fun C hCc hCX =>
        (ContinuousOn.div (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp => (mul_pos (hCX hp).1 zero_lt_one).ne') (by fun_prop)
          fun p hp => pow_ne_zero 2 (hCX hp).1.ne').integrableOn_compact hCc
      have hJK0: J K0-J A ≤ ∫ p in K0 \ A, hypDistSq p (0, 1)/p.2^2 := by
        have s1 := (integral_inter_add_sdiff hAm (hint_J K0 hK0c hK0X)).symm
        have s2 := (integral_inter_add_sdiff hK0m (hint_J A hAc hAX)).symm
        rw [inter_comm A K0] at s2
        have hnn: 0 ≤ ∫ p in A \ K0, hypDistSq p (0, 1)/p.2^2 :=
          setIntegral_nonneg (hAm.diff hK0m) fun p hp =>
            div_nonneg (hw_bound p (hAX hp.1)).1 (sq_nonneg _)
        change (∫ p in K0, _)-(∫ p in A, _) ≤ _
        linarith
      have hup: ∫ p in K0 \ A, hypDistSq p (0, 1)/p.2^2 ≤ W*(μh (K0 \ A)).toReal := by
        have hle_int: ∫ p in K0 \ A, hypDistSq p (0, 1)/p.2^2 ≤
            ∫ p in K0 \ A, W*(p.2^2)⁻¹ :=
          setIntegral_mono_on ((hint_J K0 hK0c hK0X).mono_set sdiff_subset)
            (((continuousOn_const.mul ((continuous_snd.pow 2).continuousOn.inv₀
              fun p hp => pow_ne_zero 2 (hK0X hp).1.ne')).integrableOn_compact hK0c).mono_set
              sdiff_subset) (hK0m.diff hAm) fun p hp => by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (hw_bound p (hK0X hp.1)).2 (by positivity)
        have hrhs: ∫ p in K0 \ A, W*(p.2^2)⁻¹ = W*(μh (K0 \ A)).toReal := by
          have hinv_int: IntegrableOn (fun p: ℝ×ℝ => (p.2^2)⁻¹) (K0 \ A) :=
            (((continuous_snd.pow 2).continuousOn.inv₀ fun p hp =>
              pow_ne_zero 2 (hK0X hp).1.ne').integrableOn_compact hK0c).mono_set sdiff_subset
          have hinv_nn: 0 ≤ᵐ[volume.restrict (K0 \ A)] fun p: ℝ×ℝ => (p.2^2)⁻¹ :=
            ae_restrict_of_forall_mem (hK0m.diff hAm) fun p _ => inv_nonneg.mpr (sq_nonneg _)
          rw [integral_const_mul, hμh_eq _ (hK0m.diff hAm), hypArea,
            ← ofReal_integral_eq_lintegral_ofReal hinv_int hinv_nn,
            toReal_ofReal (setIntegral_nonneg (hK0m.diff hAm) fun p _ =>
              inv_nonneg.mpr (sq_nonneg _))]
        exact hle_int.trans_eq hrhs
      have hJA: J A < Jmin+ε/2 := by
        have h1: J A < Jmin+((φ n: ℝ)+1)⁻¹ := hKn (φ n)
        have h2: ((φ n: ℝ)+1)⁻¹ < ε/2 := by
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
          have hfn: (N2: ℝ) ≤ (φ n: ℝ) :=
            Nat.cast_le.mpr ((le_max_right N1 N2).trans (hφ.id_le n))
          have := (div_lt_iff₀ hε).mp hN2
          nlinarith
        linarith
      have hprod: W*(μh (K0 \ A)).toReal ≤ ε/4 := by
        rw [hdiff2]
        calc W*(μh (A \ K0)).toReal ≤ W*(ε/(4*W)) :=
              mul_le_mul_of_nonneg_left hdiff1 hW_pos.le
          _ = ε/4 := by field_simp
      linarith
    exact ⟨K0, hK0max, le_antisymm hJ_le (ciInf_le hJ_bdd ⟨K0, hK0max⟩)⟩

  have hJ_sym: ∀ K ∈ MaxSet, hypArea (K \ (fun p: ℝ×ℝ => (-p.1, p.2)) ⁻¹' K) = 0 ∨
      J (horoSteiner K) < J K := by
    intro K ⟨⟨hKc, hKne, hKX, hKd⟩, hKa⟩
    obtain ⟨hSc, hSX, hSd, hSa, hmom_le, hmom_eq⟩ := horoSteiner_props hKc hS hB hKX hKd
    have hsplit: ∀ C: Set (ℝ×ℝ), IsCompact C → C ⊆ X →
        J C = (∫ p in C, p.1^2/p.2^3)+∫ p in C, (p.2-1)^2/p.2^3 := by
      intro C hCc hCX
      have h1: IntegrableOn (fun p: ℝ×ℝ => p.1^2/p.2^3) C :=
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp => pow_ne_zero 3 (hCX hp).1.ne').integrableOn_compact hCc
      have h2: IntegrableOn (fun p: ℝ×ℝ => (p.2-1)^2/p.2^3) C :=
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp => pow_ne_zero 3 (hCX hp).1.ne').integrableOn_compact hCc
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun hCc.isClosed.measurableSet fun p hp => ?_
      have hy: p.2 ≠ 0 := (hCX hp).1.ne'
      dsimp [hypDistSq]; field_simp; ring
    have hypart: ∫ p in horoSteiner K, (p.2-1)^2/p.2^3 =
        ∫ p in K, (p.2-1)^2/p.2^3 := by
      have hcalc: ∀ C: Set (ℝ×ℝ), IsCompact C → C ⊆ X →
          ∫ p in C, (p.2-1)^2/p.2^3 =
            ∫ y: ℝ, (if 0 < y then ((y-1)^2/y^3) *
              (volume {x: ℝ | (x, y) ∈ C}).toReal else 0) := by
        intro C hCc hCX
        have hi: Integrable (C.indicator fun p: ℝ×ℝ => (p.2-1)^2/p.2^3) :=
          ((ContinuousOn.div (by fun_prop) (by fun_prop)
            fun p hp => pow_ne_zero 3 (hCX hp).1.ne').integrableOn_compact hCc).integrable_indicator
            hCc.isClosed.measurableSet
        rw [← integral_indicator hCc.isClosed.measurableSet, Measure.volume_eq_prod,
          integral_prod_symm _ hi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; by_cases hy: 0 < y
        · rw [if_pos hy]
          have hind: (fun x: ℝ => C.indicator (fun p: ℝ×ℝ => (p.2-1)^2/p.2^3) (x, y)) =
              {x: ℝ | (x, y) ∈ C}.indicator (fun _ => (y-1)^2/y^3) := by
            ext x; by_cases hx: (x, y) ∈ C
            · have hx': x ∈ {x: ℝ | (x, y) ∈ C} := hx
              simp [indicator_of_mem hx, indicator_of_mem hx']
            · have hx': x ∉ {x: ℝ | (x, y) ∈ C} := hx
              simp [indicator_of_notMem hx, indicator_of_notMem hx']
          simp only [hind]
          have hSm: MeasurableSet {x: ℝ | (x, y) ∈ C} :=
            hCc.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
          rw [integral_indicator hSm, setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
        · rw [if_neg hy]
          have: (fun x: ℝ => C.indicator (fun p: ℝ×ℝ => (p.2-1)^2/p.2^3) (x, y)) =
              fun _ => 0 := by
            ext x; exact indicator_of_notMem (show (x, y) ∉ C from fun hx => hy (hCX hx).1) _
          simp [this]
      rw [hcalc _ hSc hSX, hcalc _ hKc hKX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; by_cases hy: 0 < y
      · rw [if_pos hy, if_pos hy]; congr 2
        by_cases hne: ∃ x, (x, y) ∈ K
        · have heq: {x: ℝ | (x, y) ∈ horoSteiner K} =
              Icc (-((volume {x: ℝ | (x, y) ∈ K}).toReal/2))
                ((volume {x: ℝ | (x, y) ∈ K}).toReal/2) := by
            ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ _) ↔ _; simp [hne, abs_le]
          have hfin: volume {x: ℝ | (x, y) ∈ K} ≠ ⊤ := by
            obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
            refine ((measure_mono (t := Icc (-R) R) fun x hx => abs_le.mp ?_).trans_lt
              (by rw [volume_Icc]; exact ofReal_lt_top)).ne
            have := hR (x, y) hx; rw [Prod.norm_def] at this; exact (le_max_left _ _).trans this
          simp only [heq, volume_Icc]; rw [show (volume {x: ℝ | (x, y) ∈ K}).toReal/2 -
              -((volume {x: ℝ | (x, y) ∈ K}).toReal/2) =
              (volume {x: ℝ | (x, y) ∈ K}).toReal by ring,
            ofReal_toReal hfin]
        · have h1: {x: ℝ | (x, y) ∈ horoSteiner K} = ∅ := by
            ext u; change ((∃ x, (x, y) ∈ K) ∧ _) ↔ False; simp [hne]
          have h2: {x: ℝ | (x, y) ∈ K} = ∅ := by
            ext x; change (x, y) ∈ K ↔ False; exact ⟨fun h => hne ⟨x, h⟩, False.elim⟩
          simp [h1, h2]
      · simp [hy]
    rcases eq_or_lt_of_le hmom_le with heq | hlt
    · exact Or.inl (hmom_eq heq)
    · right; rw [hsplit _ hSc hSX, hsplit _ hKc hKX, hypart]; linarith
  have hKstar_sym1: hypArea (Kstar \ (fun p: ℝ×ℝ => (-p.1, p.2)) ⁻¹' Kstar) = 0 := by
    clear hXc harea_usc hdiam_lim; rcases hJ_sym Kstar hKstar_max with h0 | hlt
    · exact h0
    · exfalso
      obtain ⟨⟨hKc, ⟨p0, hp0⟩, hKX, hKd⟩, hKa⟩ := hKstar_max
      obtain ⟨hSc, hSX, hSd, hSa, -, -⟩ := horoSteiner_props hKc hS hB hKX hKd
      have hSne: (horoSteiner Kstar).Nonempty := ⟨(0, p0.2),
        ⟨p0.1, hp0⟩, by rw [abs_zero]; positivity⟩
      have hSmax: horoSteiner Kstar ∈ MaxSet := ⟨⟨hSc, hSne, hSX, hSd⟩, by rw [hSa, hKa]⟩
      have := ciInf_le hJ_bdd ⟨horoSteiner Kstar, hSmax⟩
      linarith
  let rot := hypRot
  let rotInv := hypRotInv
  have hrot_pos: ∀ p: ℝ×ℝ, 0 < p.2 → 0 < (rot p).2 := fun p hp =>
    div_pos (by linarith) (by positivity)
  have hrot_left: ∀ p: ℝ×ℝ, 0 < p.2 → rotInv (rot p) = p := fun _ hp => hypRot_left hp
  have hrot_right: ∀ q: ℝ×ℝ, 0 < q.2 → rot (rotInv q) = q := fun _ hq => hypRot_right hq
  have hrot_dist: ∀ p q: ℝ×ℝ, 0 < p.2 → 0 < q.2 →
      hypDistSq (rot p) (rot q) = hypDistSq p q := fun p q hp hq => by
    have hdp: (p.1+1)^2+p.2^2 ≠ 0 := by positivity
    have hdq: (q.1+1)^2+q.2^2 ≠ 0 := by positivity
    have hp2: p.2 ≠ 0 := hp.ne'; have hq2: q.2 ≠ 0 := hq.ne'
    dsimp [hypDistSq, rot, hypRot]; field_simp; ring
  have hrot_i: rot (0, 1) = (0, 1) := by ext <;> (simp [rot, hypRot]; try norm_num)
  have hrot_area := hypRot_lintegral

  let RK: Set (ℝ×ℝ) := rot '' Kstar
  have hRK_max: RK ∈ MaxSet ∧ J RK = Jmin := by
    clear hXc harea_usc hdiam_lim; have ⟨⟨hKc, hKne, hKX, hKd⟩, hKa⟩ := hKstar_max
    have hrot_cont: ContinuousOn rot Kstar :=
      (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => by have := (hKX hp).1; positivity).prodMk
      (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => by have := (hKX hp).1; positivity)
    have hRKc: IsCompact RK := hKc.image_of_continuousOn hrot_cont
    have hRKX: RK ⊆ X := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨hrot_pos p (hKX hp).1, ?_⟩
      rw [← hrot_i, hrot_dist p (0, 1) (hKX hp).1 zero_lt_one]
      exact (hKX hp).2
    have hRKd: ∀ p ∈ RK, ∀ q ∈ RK, hypDistSq p q ≤ 4*S^2 := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [hrot_dist p q (hKX hp).1 (hKX hq).1]; exact hKd p hp q hq
    have hRKa: hypArea RK = hypArea Kstar := by
      simpa [hypArea] using hrot_area Kstar (fun _ => 1) hKc.isClosed.measurableSet
        fun p hp => (hKX hp).1
    have hRKJ: J RK = J Kstar := by
      have hnn: ∀ C: Set (ℝ×ℝ), IsCompact C → C ⊆ X →
          ofReal (J C) =
            ∫⁻ q in C, ofReal (hypDistSq q (0, 1))*ofReal ((q.2^2)⁻¹) := by
        intro C hCc hCX
        have hi: IntegrableOn (fun q: ℝ×ℝ => hypDistSq q (0, 1)/q.2^2) C :=
          (ContinuousOn.div (ContinuousOn.div (by fun_prop) (by fun_prop)
            fun q hq => (mul_pos (hCX hq).1 zero_lt_one).ne') (by fun_prop)
            fun q hq => pow_ne_zero 2 (hCX hq).1.ne').integrableOn_compact hCc
        rw [ofReal_integral_eq_lintegral_ofReal hi
          (ae_restrict_of_forall_mem hCc.isClosed.measurableSet fun q hq => by
            have := (hCX hq).1; dsimp [hypDistSq]; positivity)]
        refine setLIntegral_congr_fun hCc.isClosed.measurableSet fun q hq => ?_
        have h0: 0 ≤ hypDistSq q (0, 1) := by have := (hCX hq).1; dsimp [hypDistSq]; positivity
        rw [div_eq_mul_inv, ofReal_mul h0]
      have heq_en: ofReal (J RK) = ofReal (J Kstar) := by
        rw [hnn RK hRKc hRKX, hnn Kstar hKc hKX,
          hrot_area Kstar (fun q => ofReal (hypDistSq q (0, 1)))
            hKc.isClosed.measurableSet (fun p hp => (hKX hp).1)]
        refine setLIntegral_congr_fun hKc.isClosed.measurableSet fun p hp => ?_
        have hd: hypDistSq (hypRot p) (0, 1) = hypDistSq p (0, 1) := by
          calc hypDistSq (hypRot p) (0, 1) = hypDistSq (rot p) (rot (0, 1)) := by rw [hrot_i]
            _ = hypDistSq p (0, 1) := hrot_dist p (0, 1) (hKX hp).1 zero_lt_one
        simp [hd]
      have h1: 0 ≤ J RK := hJ_nonneg RK ⟨⟨hRKc, hKne.image rot, hRKX, hRKd⟩, by rw [hRKa, hKa]⟩
      have h2: 0 ≤ J Kstar := hJ_nonneg Kstar hKstar_max
      rwa [ofReal_eq_ofReal_iff h1 h2] at heq_en
    exact ⟨⟨⟨hRKc, hKne.image rot, hRKX, hRKd⟩, by rw [hRKa, hKa]⟩, hRKJ.trans hKstar_J⟩
  have hRK_sym: hypArea (RK \ (fun p: ℝ×ℝ => (-p.1, p.2)) ⁻¹' RK) = 0 := by
    clear hXc harea_usc hdiam_lim hJ_nonneg; rcases hJ_sym RK hRK_max.1 with h0 | hlt
    · exact h0
    · exfalso
      obtain ⟨⟨hKc, ⟨p0, hp0⟩, hKX, hKd⟩, hKa⟩ := hRK_max.1
      obtain ⟨hSc, hSX, hSd, hSa, -, -⟩ := horoSteiner_props hKc hS hB hKX hKd
      have hSne: (horoSteiner RK).Nonempty := ⟨(0, p0.2),
        ⟨p0.1, hp0⟩, by rw [abs_zero]; positivity⟩
      have := ciInf_le hJ_bdd ⟨horoSteiner RK, ⟨hSc, hSne, hSX, hSd⟩, by rw [hSa, hKa]⟩
      linarith [hRK_max.2]

  let reflX: ℝ×ℝ → ℝ×ℝ := fun p => (-p.1, p.2)
  let reflC: ℝ×ℝ → ℝ×ℝ := fun p => (p.1/(p.1^2+p.2^2), p.2/(p.1^2+p.2^2))
  let invI: ℝ×ℝ → ℝ×ℝ := fun p => (-p.1/(p.1^2+p.2^2), p.2/(p.1^2+p.2^2))
  have hconj: ∀ p: ℝ×ℝ, 0 < p.2 → rotInv (reflX (rot p)) = reflC p := fun p hp => by
    have hd: (p.1+1)^2+p.2^2 ≠ 0 := by positivity
    have hr: p.1^2+p.2^2 ≠ 0 := by positivity
    have hsum: (1-(-(rot p).1))^2+(rot p).2^2 =
        4*(p.1^2+p.2^2)/((p.1+1)^2+p.2^2) := by
      dsimp [rot, hypRot]; field_simp; ring
    ext <;> dsimp only [rotInv, hypRotInv, reflX, reflC] <;> rw [hsum] <;> dsimp only [rot,
      hypRot] <;>
      field_simp <;> ring
  have hKstar_sym2: hypArea (Kstar \ reflC ⁻¹' Kstar) = 0 := by
    clear hXc harea_usc hdiam_lim hJ_bdd; have hKm := hKstar_max.1.1.isClosed.measurableSet
    have hKX := hKstar_max.1.2.2.1
    have hDm: MeasurableSet (Kstar \ reflC ⁻¹' Kstar) :=
      hKm.diff (hKm.preimage (by fun_prop))
    have himg: rot '' (Kstar \ reflC ⁻¹' Kstar) ⊆ RK \ reflX ⁻¹' RK := by
      rintro _ ⟨p, ⟨hp, hnp⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, heq⟩
      apply hnp
      have := congr_arg rotInv heq
      rw [hrot_left q (hKX hq).1, hconj p (hKX hp).1] at this
      change reflC p ∈ Kstar; rwa [← this]
    have heq_a: hypArea (Kstar \ reflC ⁻¹' Kstar) =
        hypArea (rot '' (Kstar \ reflC ⁻¹' Kstar)) := by
      symm
      simpa [hypArea] using hrot_area (Kstar \ reflC ⁻¹' Kstar) (fun _ => 1) hDm
        fun p hp => (hKX hp.1).1
    rw [heq_a]
    exact le_antisymm ((lintegral_mono_set himg).trans hRK_sym.le) bot_le

  clear hrot_dist hrot_left; have hKstar_inv: hypArea (Kstar \ invI ⁻¹' Kstar) = 0 := by
    clear hXc harea_usc hdiam_lim hJ_nonneg hJ_bdd; have hsub: Kstar \ invI ⁻¹' Kstar ⊆
        (Kstar \ reflC ⁻¹' Kstar) ∪ (reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) := by
      intro p ⟨hp, hnp⟩
      by_cases hcp: reflC p ∈ Kstar
      · right; refine ⟨hcp, fun hxp => hnp ?_⟩
        have: reflX (reflC p) = invI p := by ext <;> simp [reflX, reflC, invI, neg_div]
        change invI p ∈ Kstar; rwa [← this]
      · exact Or.inl ⟨hp, hcp⟩
    have hreflC_null: hypArea (Kstar ∩ reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) = 0 := by
      have hKm := hKstar_max.1.1.isClosed.measurableSet
      have hKX := hKstar_max.1.2.2.1
      let D1 := Kstar \ reflX ⁻¹' Kstar
      have hD1m: MeasurableSet D1 := hKm.diff (hKm.preimage (by fun_prop))
      let S2 := Kstar ∩ reflC ⁻¹' D1
      have hS2m: MeasurableSet S2 := hKm.inter (hD1m.preimage (by fun_prop))
      have himg: rot '' S2 ⊆ reflX ⁻¹' (rot '' D1) := by
        rintro _ ⟨p, ⟨hp, hpD⟩, rfl⟩
        change reflX (rot p) ∈ rot '' D1
        refine ⟨reflC p, hpD, ?_⟩
        have hpos: 0 < (reflX (rot p)).2 := hrot_pos p (hKX hp).1
        rw [← hconj p (hKX hp).1, hrot_right (reflX (rot p)) hpos]
      have h1: hypArea S2 = hypArea (rot '' S2) := by
        symm; simpa [hypArea] using hrot_area S2 (fun _ => 1) hS2m fun p hp => (hKX hp.1).1
      have h2: hypArea (rot '' D1) = 0 := by
        have: hypArea (rot '' D1) = hypArea D1 := by
          simpa [hypArea] using hrot_area D1 (fun _ => 1) hD1m fun p hp => (hKX hp.1).1
        rw [this]; exact hKstar_sym1
      rw [h1]
      refine le_antisymm ((lintegral_mono_set himg).trans ?_) bot_le
      have hmp: MeasurePreserving reflX volume volume := by
        rw [Measure.volume_eq_prod]
        exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
      have hemb: MeasurableEmbedding reflX :=
        MeasurableEquiv.measurableEmbedding
          { toEquiv := Equiv.prodCongr (Equiv.neg ℝ) (Equiv.refl ℝ)
            measurable_toFun := measurable_fst.neg.prodMk measurable_snd
            measurable_invFun := measurable_fst.neg.prodMk measurable_snd }
      have h4: hypArea (reflX ⁻¹' (rot '' D1)) = hypArea (rot '' D1) := by
        dsimp [hypArea]
        have := hmp.setLIntegral_comp_preimage_emb hemb
          (fun p: ℝ×ℝ => ofReal ((p.2^2)⁻¹)) (rot '' D1)
        simpa [reflX] using this
      exact (h4.trans h2).le
    have hunion: Kstar \ invI ⁻¹' Kstar ⊆
        (Kstar \ reflC ⁻¹' Kstar) ∪ (Kstar ∩ reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) := by
      intro p hp
      rcases hsub hp with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨hp.1, h2⟩
    refine le_antisymm ((lintegral_mono_set hunion).trans
      ((lintegral_union_le _ _ _).trans ?_)) bot_le
    change hypArea (Kstar \ reflC ⁻¹' Kstar) +
      hypArea (Kstar ∩ reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) ≤ 0
    rw [hKstar_sym2, hreflC_null, add_zero]
  have hKstar_sub_disk: Kstar ∩ invI ⁻¹' Kstar ⊆ hypDisk S := by
    clear hXc harea_usc hdiam_lim hJ_nonneg hJ_bdd hJ_sym hrot_pos hconj; intro p ⟨hp, hip⟩
    have hy: 0 < p.2 := (hKstar_max.1.2.2.1 hp).1
    refine ⟨hy, ?_⟩
    have hd := hKstar_max.1.2.2.2 p hp (invI p) hip

    let c: ℝ := (p.1^2+p.2^2+1)/(2*p.2)
    have hc_pos: 0 < c := by dsimp [c]; positivity
    have hid1: hypDistSq p (invI p) = 4*(c^2-1) := by
      have hr: p.1^2+p.2^2 ≠ 0 := by positivity
      have hy': p.2 ≠ 0 := hy.ne'
      dsimp [hypDistSq, invI, c]; field_simp; ring
    have hid2: hypDistSq p (0, 1) = 2*(c-1) := by
      have hy': p.2 ≠ 0 := hy.ne'
      dsimp [hypDistSq, c]; field_simp; ring
    rw [hid1] at hd
    have hc_le: c ≤ √(1+S^2) :=
      le_of_sq_le_sq (by rw [sq_sqrt (by positivity)]; linarith) (sqrt_nonneg _)
    rw [hid2]; linarith
  have hAmax_le: ofReal Amax ≤ ofReal (2*π*(√(1+S^2)-1)) := by
    clear hXc harea_usc hdiam_lim hJ_bdd; have hKm := hKstar_max.1.1.isClosed.measurableSet
    have hIm: MeasurableSet (invI ⁻¹' Kstar) := hKm.preimage (by fun_prop)
    have heq: hypArea Kstar = hypArea (Kstar ∩ invI ⁻¹' Kstar) := by
      have := lintegral_inter_add_sdiff (μ := volume)
        (fun p: ℝ×ℝ => ofReal ((p.2^2)⁻¹)) Kstar hIm
      change hypArea (Kstar ∩ invI ⁻¹' Kstar)+hypArea (Kstar \ invI ⁻¹' Kstar) = hypArea Kstar
        at this
      rw [hKstar_inv, add_zero] at this
      exact this.symm
    have hfK: hypArea Kstar ≠ ⊤ :=
      ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hKstar_max.1.2.2.1)
    rw [← hKstar_max.2, ofReal_toReal hfK, heq, ← hypArea_disk hS]
    exact lintegral_mono_set hKstar_sub_disk

  by_cases hEne: E.Nonempty
  · obtain ⟨p0, hp0⟩ := hEne
    have hy0: 0 < p0.2 := hEsub p0 hp0
    let tr: ℝ×ℝ → ℝ×ℝ := fun p => ((p.1-p0.1)/p0.2, p.2/p0.2)
    have htr_sub: tr '' E ⊆ X := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨div_pos (hEsub p hp) hy0, ?_⟩
      rw [hB_rad]
      have hid: hypDistSq (tr p) (0, 1) = hypDistSq p p0 := by
        have h1: p0.2 ≠ 0 := hy0.ne'; have h2: p.2 ≠ 0 := (hEsub p hp).ne'
        dsimp [hypDistSq, tr]; field_simp; ring
      rw [hid]; exact hdiam p hp p0 hp0
    have htr_area: ∀ A: Set (ℝ×ℝ), MeasurableSet A → hypArea (tr '' A) = hypArea A := by
      intro A hAm
      let dtr: (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
        p0.2⁻¹•ContinuousLinearMap.id ℝ (ℝ×ℝ)
      have htrd: ∀ p, HasFDerivAt tr dtr p := fun p => by
        have h1: HasFDerivAt (fun q: ℝ×ℝ => p0.2⁻¹*(q.1-p0.1))
            (p0.2⁻¹•ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub
            (hasFDerivAt_const p0.1 p)).const_mul p0.2⁻¹).congr_fderiv
            (ContinuousLinearMap.ext fun q => by simp)
        have h2: HasFDerivAt (fun q: ℝ×ℝ => p0.2⁻¹*q.2)
            (p0.2⁻¹•ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul p0.2⁻¹).congr_fderiv
            (ContinuousLinearMap.ext fun q => by simp)
        have htr_eq: tr = fun q: ℝ×ℝ => (p0.2⁻¹*(q.1-p0.1), p0.2⁻¹*q.2) := by
          ext q <;> simp [tr, div_eq_inv_mul]
        rw [htr_eq]
        exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dtr])
      have hdet: |dtr.det| = (p0.2^2)⁻¹ := by
        change |dtr.toLinearMap.det| = _
        have hfr: Module.finrank ℝ (ℝ×ℝ) = 2 := by simp
        rw [show dtr.toLinearMap = p0.2⁻¹•LinearMap.id by rfl,
          LinearMap.det_smul, LinearMap.det_id, mul_one, hfr, inv_pow, abs_of_pos (by positivity)]
      have hinj: InjOn tr A := by
        rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        simp only [tr, Prod.mk.injEq, div_left_inj' hy0.ne'] at heq
        exact Prod.ext (by linarith) heq.2
      rw [hypArea, hypArea, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
        (fun p _ => (htrd p).hasFDerivWithinAt) hinj]
      refine setLIntegral_congr_fun hAm fun p _ => ?_
      rw [hdet, ← ofReal_mul (by positivity)]
      congr 1; dsimp [tr]; have: p0.2 ≠ 0 := hy0.ne'; field_simp
    have htr_m: MeasurableSet (tr '' E) := by
      have heq: tr '' E = (fun q: ℝ×ℝ => (q.1*p0.2+p0.1, q.2*p0.2)) ⁻¹' E := by
        ext ⟨u, v⟩; simp only [tr, mem_image, mem_preimage, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          have: p0.2 ≠ 0 := hy0.ne'
          convert hxy using 2 <;> (field_simp; try ring)
        · intro h
          refine ⟨u*p0.2+p0.1, v*p0.2, h, ?_, ?_⟩ <;>
            (have: p0.2 ≠ 0 := hy0.ne'; field_simp; try ring)
      rw [heq]; exact hEm.preimage (by fun_prop)
    rw [← htr_area E hEm]

    let μh: Measure (ℝ×ℝ) := volume.withDensity fun p => ofReal ((p.2^2)⁻¹)
    have: ∀ u < μh (tr '' E), u ≤ ofReal Amax := by
      intro u hu
      obtain ⟨K, hKs, hKc, huK⟩ := htr_m.exists_lt_isCompact hu
      let K' := insert (0, 1) K
      have h01: ((0: ℝ), (1: ℝ)) ∈ tr '' E :=
        ⟨p0, hp0, by ext <;> dsimp [tr] <;> simp [div_self hy0.ne']⟩
      have hK's: K' ⊆ tr '' E := insert_subset h01 hKs
      have hK'adm: K' ∈ Adm := by
        refine ⟨hKc.insert _, insert_nonempty _ _, hK's.trans htr_sub, fun q1 h1 q2 h2 => ?_⟩
        obtain ⟨p1, hp1, rfl⟩ := hK's h1
        obtain ⟨p2, hp2, rfl⟩ := hK's h2
        have hid: hypDistSq (tr p1) (tr p2) = hypDistSq p1 p2 := by
          have ha: p0.2 ≠ 0 := hy0.ne'
          have hb: p1.2 ≠ 0 := (hEsub p1 hp1).ne'
          have hc: p2.2 ≠ 0 := (hEsub p2 hp2).ne'
          dsimp [hypDistSq, tr]; field_simp; ring
        rw [hid]; exact hdiam p1 hp1 p2 hp2
      have hle: hypArea K' ≤ ofReal Amax := by
        have hfK': hypArea K' ≠ ⊤ :=
          ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK'adm.2.2.1)
        rw [← ofReal_toReal hfK']
        exact ofReal_le_ofReal (le_ciSup hAdm_bdd ⟨K', hK'adm⟩)
      exact (huK.le.trans ((measure_mono (subset_insert _ _)).trans_eq
        (withDensity_apply _ (hKc.insert _).isClosed.measurableSet))).trans hle
    have hμ_le: μh (tr '' E) ≤ ofReal Amax := by
      by_contra h; have hlt := not_le.mp h
      obtain ⟨w, hw1, hw2⟩ := exists_between hlt
      exact (this w hw2).not_gt hw1
    rw [withDensity_apply _ htr_m] at hμ_le
    exact hμ_le.trans hAmax_le
  · simp [not_nonempty_iff_eq_empty.mp hEne, hypArea]

-- The circle-cotangent inequality via Riccati monodromy.

noncomputable def arccot (x: ℝ): ℝ := π/2-arctan x

lemma arccot_pos (x: ℝ): 0 < arccot x :=
  sub_pos.mpr (arctan_lt_pi_div_two x)

lemma arccot_lt_pi (x: ℝ): arccot x < π := by
  have := neg_pi_div_two_lt_arctan x
  dsimp [arccot]; linarith

private lemma arccot_strictAnti: StrictAnti arccot := fun _ _ h =>
  sub_lt_sub_left (arctan_strictMono h) (π/2)

lemma sin_arccot (x: ℝ): sin (arccot x) = (√(1+x^2))⁻¹ := by
  rw [arccot, sin_pi_div_two_sub, cos_arctan, one_div]

lemma cos_arccot (x: ℝ): cos (arccot x) = x/√(1+x^2) := by
  rw [arccot, cos_pi_div_two_sub, sin_arctan]

private lemma cot_arccot (x: ℝ): cos (arccot x)/sin (arccot x) = x := by
  rw [cos_arccot, sin_arccot, div_inv_eq_mul, div_mul_cancel₀ _ (by positivity)]

private lemma hasDerivAt_arccot (x: ℝ): HasDerivAt arccot (-(1+x^2)⁻¹) x :=
  ((hasDerivAt_arctan x).const_sub (π/2)).congr_deriv (by simp)

lemma cot_sub_cot {a b: ℝ} (ha: sin a ≠ 0) (hb: sin b ≠ 0) :
    cos a/sin a-cos b/sin b =
      sin (b-a)/(sin a*sin b) := by
  rw [sin_sub]; field_simp

private lemma cot_add_cot {a b: ℝ} (ha: sin a ≠ 0) (hb: sin b ≠ 0) :
    cos a/sin a+cos b/sin b =
      sin (a+b)/(sin a*sin b) := by
  rw [sin_add]; field_simp; ring

lemma one_add_cot_sq {a: ℝ} (ha: sin a ≠ 0) :
    1+(cos a/sin a)^2 = (sin a^2)⁻¹ := by
  field_simp
  linear_combination sin_sq_add_cos_sq a

private lemma cot_strictAntiOn :
    StrictAntiOn (fun θ: ℝ => cos θ/sin θ) (Ioo 0 π) := by
  intro a ha b hb hab
  have hsa: 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hsb: 0 < sin b := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hsub: cos a/sin a-cos b/sin b =
      sin (b-a)/(sin a*sin b) := cot_sub_cot hsa.ne' hsb.ne'
  have hpos: 0 < sin (b-a) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])
  have: 0 < cos a/sin a-cos b/sin b := by rw [hsub]; positivity
  linarith

private lemma hasDerivAt_cot {θ: ℝ} (h: sin θ ≠ 0) :
    HasDerivAt (fun s: ℝ => cos s/sin s)
      (-(1+(cos θ/sin θ)^2)) θ := by
  refine ((hasDerivAt_cos θ).div (hasDerivAt_sin θ) h).congr_deriv ?_
  field_simp; ring

private lemma sin_ge_of_mem_Icc {δ θ: ℝ} (hδ0: 0 < δ) (hδ2: δ ≤ π/2)
    (hθ: θ ∈ Icc δ (π-δ)): sin δ ≤ sin θ := by
  rcases le_total θ (π/2) with h1 | h1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 hθ.1
  · rw [← sin_pi_sub θ]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.2])

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

def matNorm (M: Mat2): ℝ :=
  max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)

lemma abs_le_matNorm (M: Mat2) (i j: Fin 2): |M i j| ≤ matNorm M := by
  dsimp [matNorm]
  fin_cases i <;> fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma matNorm_nonneg (M: Mat2): 0 ≤ matNorm M :=
  (abs_nonneg (M 0 0)).trans (abs_le_matNorm M 0 0)

private lemma matNorm_le_iff {M: Mat2} {B: ℝ} :
    matNorm M ≤ B ↔ ∀ i j, |M i j| ≤ B := by
  constructor
  · exact fun h i j => (abs_le_matNorm M i j).trans h
  · intro h; exact max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1))

private lemma abs_mul_entry_le (M N: Mat2) (i j: Fin 2) :
    |(M*N) i j| ≤ 2*matNorm M*matNorm N := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h0: |M i 0*N 0 j| ≤ matNorm M*matNorm N := by
    rw [abs_mul]; exact mul_le_mul (abs_le_matNorm M i 0) (abs_le_matNorm N 0 j)
      (abs_nonneg _) (matNorm_nonneg M)
  have h1: |M i 1*N 1 j| ≤ matNorm M*matNorm N := by
    rw [abs_mul]; exact mul_le_mul (abs_le_matNorm M i 1) (abs_le_matNorm N 1 j)
      (abs_nonneg _) (matNorm_nonneg M)
  linarith [abs_add_le (M i 0*N 0 j) (M i 1*N 1 j)]

def adj2 (M: Mat2): Mat2 := !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma adj2_mul_eq_one {M: Mat2} (h: M.det = 1): adj2 M*M = 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma mul_adj2_eq_one {M: Mat2} (h: M.det = 1): M*adj2 M = 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma gronwall_1d {φ: ℝ → ℝ} {a K b: ℝ} (hb: 0 ≤ b) (_ha: 0 ≤ a) (hK: 0 ≤ K)
    (hcont: ContinuousOn φ (Icc 0 b))
    (hle: ∀ u ∈ Icc 0 b, φ u ≤ a+K*∫ t in (0: ℝ)..u, φ t) :
    ∀ u ∈ Icc 0 b, φ u ≤ a*exp (K*u) := by
  let Ψ: ℝ → ℝ := fun u => a+K*∫ t in (0: ℝ)..u, φ t
  let g: ℝ → ℝ := fun u => Ψ u*exp (-K*u)
  have hΨd: ∀ u ∈ Ioo 0 b, HasDerivAt Ψ (K*φ u) u := by
    intro u hu
    have hint: IntervalIntegrable φ volume 0 u :=
      (hcont.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le
    have hd: HasDerivAt (fun s => ∫ t in (0: ℝ)..s, φ t) (φ u) u :=
      intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo 0 b, Ioo_mem_nhds hu.1 hu.2,
          ((hcont.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
            Ioo_subset_Icc_self).aestronglyMeasurable⟩
        (hcont.continuousAt (Icc_mem_nhds hu.1 hu.2))
    exact (hd.const_mul K).const_add a
  have hgd: ∀ u ∈ Ioo 0 b, HasDerivAt g (K*(φ u-Ψ u)*exp (-K*u)) u := by
    intro u hu
    have he: HasDerivAt (fun s => exp (-K*s)) (-K*exp (-K*u)) u :=
      (((hasDerivAt_id u).const_mul (-K)).exp).congr_deriv (by simp; ring)
    exact ((hΨd u hu).mul he).congr_deriv (by ring)
  have hgcont: ContinuousOn g (Icc 0 b) := by
    have hprim: ContinuousOn (fun u => ∫ t in (0: ℝ)..u, φ t) (uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval'
        (hcont.intervalIntegrable_of_Icc hb) left_mem_uIcc
    refine (continuousOn_const.add (continuousOn_const.mul (hprim.mono ?_))).mul (by fun_prop)
    rw [uIcc_of_le hb]
  have hanti: AntitoneOn g (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hgcont ?_ ?_
    · rw [interior_Icc]; exact fun u hu => (hgd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro u hu
      rw [(hgd u hu).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr (hle u ⟨hu.1.le, hu.2.le⟩)))
        (exp_nonneg _)
  intro u hu
  have hgu: g u ≤ a := by
    have := hanti ⟨le_rfl, hb⟩ hu hu.1
    simpa [g, Ψ] using this
  have hΨu: Ψ u ≤ a*exp (K*u) := by
    calc Ψ u = g u*exp (K*u) := by
          dsimp [g]; rw [mul_assoc, ← exp_add]; simp
      _ ≤ a*exp (K*u) := mul_le_mul_of_nonneg_right hgu (exp_nonneg _)
  exact (hle u hu).trans hΨu

private noncomputable def picard2 (A: ℝ → Mat2): ℕ → ℝ → Mat2
  | 0, _ => 1
  | n+1, u => Matrix.of fun i j =>
      (1: Mat2) i j+∫ t in (0: ℝ)..u, (A t*picard2 A n t) i j

private lemma picard2_cont {A: ℝ → Mat2} (hA: ∀ i j, Continuous fun t => A t i j) :
    ∀ n i j, Continuous fun u => picard2 A n u i j
  | 0, _, _ => continuous_const
  | n+1, i, j => by
    have hmul: Continuous fun t => (A t*picard2 A n t) i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hA i 0).mul (picard2_cont hA n 0 j)).add ((hA i 1).mul (picard2_cont hA n 1 j))
    have hprim: Continuous fun u => ∫ t in (0: ℝ)..u, (A t*picard2 A n t) i j :=
      intervalIntegral.continuous_primitive (fun a b => hmul.intervalIntegrable a b) 0
    exact continuous_const.add hprim

private lemma picard2_step_bound {A: ℝ → Mat2} (hA: ∀ i j, Continuous fun t => A t i j)
    {R L: ℝ} (hR: 0 ≤ R) (hL: 0 ≤ L) (hbdd: ∀ t ∈ Icc (-R) R, matNorm (A t) ≤ L) :
    ∀ (n: ℕ), ∀ u ∈ Icc (-R) R,
      matNorm (picard2 A (n+1) u-picard2 A n u) ≤
        (2*L * |u|)^(n+1)/((n+1).factorial: ℝ)
  | 0, u, hu => by
    refine matNorm_le_iff.mpr fun i j => ?_
    have hsub: (picard2 A 1 u-picard2 A 0 u) i j = ∫ t in (0: ℝ)..u, A t i j := by
      simp [picard2]
    rw [hsub, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    have h1: |∫ t in (0: ℝ)..u, A t i j| ≤ L * |u-0| := by
      rw [← norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [norm_eq_abs]
      have htR: t ∈ Icc (-R) R := by
        rcases Set.mem_uIoc.mp ht with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (abs_le_matNorm (A t) i j).trans (hbdd t htR)
    rw [sub_zero] at h1
    linarith [mul_nonneg hL (abs_nonneg u)]
  | n+1, u, hu => by
    have ih := picard2_step_bound hA hR hL hbdd n
    refine matNorm_le_iff.mpr fun i j => ?_
    let g: ℝ → ℝ := fun t => (A t*(picard2 A (n+1) t-picard2 A n t)) i j
    have hg_cont: Continuous g := by
      simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
      exact ((hA i 0).mul ((picard2_cont hA (n+1) 0 j).sub (picard2_cont hA n 0 j))).add
        ((hA i 1).mul ((picard2_cont hA (n+1) 1 j).sub (picard2_cont hA n 1 j)))
    have hsub: (picard2 A (n+2) u-picard2 A (n+1) u) i j = ∫ t in (0: ℝ)..u, g t := by
      have h1: Continuous fun t => (A t*picard2 A (n+1) t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (picard2_cont hA (n+1) 0 j)).add
          ((hA i 1).mul (picard2_cont hA (n+1) 1 j))
      have h2: Continuous fun t => (A t*picard2 A n t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (picard2_cont hA n 0 j)).add
          ((hA i 1).mul (picard2_cont hA n 1 j))
      change ((1: Mat2) i j+∫ t in (0: ℝ)..u, (A t*picard2 A (n+1) t) i j) -
        ((1: Mat2) i j+∫ t in (0: ℝ)..u, (A t*picard2 A n t) i j) = _
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 u) (h2.intervalIntegrable 0 u)]
      exact intervalIntegral.integral_congr fun t _ => by simp [g, Matrix.mul_sub]
    rw [hsub]
    have hg_le: ∀ t ∈ Icc (-R) R,
        |g t| ≤ 2*L*((2*L * |t|)^(n+1)/((n+1).factorial: ℝ)) := by
      intro t ht
      refine (abs_mul_entry_le _ _ i j).trans ?_
      have := hbdd t ht; have := ih t ht
      have := matNorm_nonneg (picard2 A (n+1) t-picard2 A n t)
      nlinarith
    have hpow_int: ∀ a: ℝ, 0 ≤ a →
        ∫ s in (0: ℝ)..a, 2*L*((2*L*s)^(n+1)/((n+1).factorial: ℝ)) =
          (2*L*a)^(n+2)/((n+2).factorial: ℝ) := by
      intro a _
      let F: ℝ → ℝ := fun s => (2*L*s)^(n+2)/((n+2).factorial: ℝ)
      have hFd: ∀ s ∈ uIcc 0 a,
          HasDerivAt F (2*L*((2*L*s)^(n+1)/((n+1).factorial: ℝ))) s := by
        intro s _
        have h1: HasDerivAt (fun r: ℝ => (2*L*r)^(n+2))
            (((n+2: ℕ): ℝ)*(2*L*s)^(n+1)*(2*L)) s := by
          exact (((hasDerivAt_id s).const_mul (2*L)).pow (n+2)).congr_deriv (by simp)
        refine (h1.div_const ((n+2).factorial: ℝ)).congr_deriv ?_
        have hfac: ((n+2).factorial: ℝ) =
            ((n+2: ℕ): ℝ)*((n+1).factorial: ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hf1: ((n+1).factorial: ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2: ((n+2: ℕ): ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
        ((by fun_prop: Continuous fun s: ℝ =>
          2*L*((2*L*s)^(n+1)/((n+1).factorial: ℝ))).intervalIntegrable 0 a)]
      simp [F]
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, ← hpow_int u hu0]
      refine (intervalIntegral.abs_integral_le_integral_abs hu0).trans ?_
      refine intervalIntegral.integral_mono_on hu0 (hg_cont.abs.intervalIntegrable 0 u)
        ((by fun_prop: Continuous _).intervalIntegrable 0 u) fun t ht => ?_
      simpa [abs_of_nonneg ht.1] using hg_le t ⟨by linarith [ht.1], ht.2.trans hu.2⟩
    · have hmu: 0 ≤ -u := by linarith
      rw [abs_of_nonpos hu0, ← hpow_int (-u) hmu, intervalIntegral.integral_symm, abs_neg]
      calc |∫ t in u..(0: ℝ), g t| ≤ ∫ t in u..(0: ℝ), |g t| :=
            intervalIntegral.abs_integral_le_integral_abs hu0
        _ ≤ ∫ t in u..(0: ℝ),
              2*L*((2*L*(-t))^(n+1)/((n+1).factorial: ℝ)) := by
            refine intervalIntegral.integral_mono_on hu0 (hg_cont.abs.intervalIntegrable u 0)
              ((by fun_prop: Continuous _).intervalIntegrable u 0) fun t ht => ?_
            simpa [abs_of_nonpos ht.2] using hg_le t ⟨hu.1.trans ht.1, by linarith [ht.2]⟩
        _ = ∫ s in (0: ℝ)..(-u),
              2*L*((2*L*s)^(n+1)/((n+1).factorial: ℝ)) := by
            have hc := intervalIntegral.integral_comp_neg
              (fun s: ℝ => 2*L*((2*L*s)^(n+1)/((n+1).factorial: ℝ)))
              (a := u) (b := 0)
            simpa only [neg_zero, mul_neg] using hc

private lemma linear_ode_2x2 (A: ℝ → Mat2) (hA: ∀ i j, Continuous fun t => A t i j)
    (htr: ∀ u, (A u).trace = 0) :
    ∃ X: ℝ → Mat2, X 0 = 1 ∧ (∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u) ∧
      ∀ u, (X u).det = 1 := by
  have hAnorm_cont: Continuous fun t => matNorm (A t) :=
    ((hA 0 0).abs.max (hA 0 1).abs).max ((hA 1 0).abs.max (hA 1 1).abs)
  let X: ℝ → Mat2 := fun u =>
    Matrix.of fun i j => Filter.limUnder atTop fun n => picard2 A n u i j
  have hunif: ∀ R: ℝ, 0 ≤ R → ∀ i j,
      TendstoUniformlyOn (fun n u => picard2 A n u i j) (fun u => X u i j) atTop (Icc (-R) R) := by
    intro R hR i j
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith: -R ≤ R)) hAnorm_cont.continuousOn
    let L: ℝ := matNorm (A t0)
    have hL: 0 ≤ L := matNorm_nonneg _
    have hbdd: ∀ t ∈ Icc (-R) R, matNorm (A t) ≤ L := fun t ht => ht0 ht
    let d: ℕ → ℝ := fun n => (2*L*R)^(n+1)/((n+1).factorial: ℝ)
    have hd_nn: ∀ n, 0 ≤ d n := fun n => by dsimp [d]; positivity
    have hd_sum: Summable d :=
      (summable_nat_add_iff 1).mpr (summable_pow_div_factorial (2*L*R))
    have hstep: ∀ n, ∀ u ∈ Icc (-R) R,
        dist (picard2 A n u i j) (picard2 A (n+1) u i j) ≤ d n := by
      intro n u hu
      rw [dist_eq, abs_sub_comm]
      refine ((abs_le_matNorm _ i j).trans (picard2_step_bound hA hR hL hbdd n u hu)).trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by positivity)) _
    have htend: ∀ u ∈ Icc (-R) R, Tendsto (fun n => picard2 A n u i j) atTop (𝓝 (X u i j)) := by
      intro u hu
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_dist_le_of_summable d (fun n => hstep n u hu) hd_sum)
      simpa [X, hy.limUnder_eq] using hy
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add d) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn u hu => ?_⟩
    have hdist_m: ∀ m: ℕ, n ≤ m →
        dist (picard2 A n u i j) (picard2 A m u i j) ≤ ∑' k: ℕ, d (k+N) := by
      intro m hnm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      have hfin: dist (picard2 A n u i j) (picard2 A (n+r) u i j) ≤
          ∑ k ∈ Finset.range r, d (k+n) := by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ]
          refine (dist_triangle _ (picard2 A (n+r) u i j) _).trans (add_le_add ihr (?_: _ ≤
            d (r+n)))
          rw [add_comm r n]; exact hstep (n+r) u hu
      refine (hfin.trans ((hd_sum.comp_injective (add_left_injective n)).sum_le_tsum
        (Finset.range r) fun _ _ => hd_nn _)).trans ?_
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
      have heq: (∑' k: ℕ, d (k+(N+s))) = ∑' k: ℕ, d (k+s+N) :=
        tsum_congr fun k => by ring_nf
      rw [heq]
      have hsplit := (hd_sum.comp_injective (add_left_injective N)).sum_add_tsum_nat_add s
      have hsnn: 0 ≤ ∑ k ∈ Finset.range s, d (k+N) :=
        Finset.sum_nonneg fun k _ => hd_nn (k+N)
      dsimp only [Function.comp_def] at hsplit
      linarith
    have hlim_d: dist (X u i j) (picard2 A n u i j) ≤ ∑' k: ℕ, d (k+N) := by
      rw [dist_comm]
      exact le_of_tendsto (tendsto_const_nhds.dist (htend u hu))
        (Filter.eventually_atTop.mpr ⟨n, hdist_m⟩)
    have hN' := hN N le_rfl
    rw [dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => hd_nn (k+N))] at hN'
    exact lt_of_le_of_lt hlim_d hN'
  have hXcont: ∀ i j, Continuous fun u => X u i j := by
    intro i j; rw [continuous_iff_continuousAt]; intro u
    let R: ℝ := |u| + 1
    have hco: ContinuousOn (fun s => X s i j) (Icc (-R) R) :=
      (hunif R (by positivity) i j).continuousOn
        (Eventually.of_forall fun n =>
          (picard2_cont hA n i j).continuousOn (s := Icc (-R) R)).frequently
    exact hco.continuousAt (Icc_mem_nhds (by have := neg_abs_le u; dsimp [R]; linarith)
      (by have := le_abs_self u; dsimp [R]; linarith))
  have hXint: ∀ u i j, X u i j = (1: Mat2) i j+∫ t in (0: ℝ)..u, (A t*X t) i j := by
    intro u i j
    let R: ℝ := |u| + 1
    have hR: 0 ≤ R := by positivity
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith: -R ≤ R)) hAnorm_cont.continuousOn
    let L: ℝ := matNorm (A t0)
    have huR: u ∈ Icc (-R) R :=
      ⟨by have := neg_abs_le u; dsimp [R]; linarith, by have := le_abs_self u; dsimp [R]; linarith⟩
    have hpt: Tendsto (fun n => picard2 A (n+1) u i j) atTop (𝓝 (X u i j)) :=
      ((hunif R hR i j).tendsto_at huR).comp (tendsto_add_atTop_nat 1)
    have hint_t: Tendsto (fun n => ∫ t in (0: ℝ)..u, (A t*picard2 A n t) i j) atTop
        (𝓝 (∫ t in (0: ℝ)..u, (A t*X t) i j)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η: ℝ := ε/(2*(L+1)*R)
      have hη: 0 < η := div_pos hε (by have := matNorm_nonneg (A t0); positivity)
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif R hR 0 j) η hη)
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif R hR 1 j) η hη)
      refine ⟨max N0 N1, fun n hn => ?_⟩
      have h1: Continuous fun t => (A t*picard2 A n t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (picard2_cont hA n 0 j)).add ((hA i 1).mul (picard2_cont hA n 1 j))
      have h2: Continuous fun t => (A t*X t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (hXcont 0 j)).add ((hA i 1).mul (hXcont 1 j))
      rw [dist_eq, ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 u)
        (h2.intervalIntegrable 0 u)]
      have hle: |∫ t in (0: ℝ)..u, ((A t*picard2 A n t) i j-(A t*X t) i j)| ≤
          (2*L*η) * |u-0| := by
        rw [← norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [norm_eq_abs]
        have htR: t ∈ Icc (-R) R := by
          rcases Set.mem_uIoc.mp ht with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
            exact ⟨by linarith [huR.1], by linarith [huR.2]⟩
        have hd0: |picard2 A n t 0 j-X t 0 j| ≤ η := by
          rw [abs_sub_comm]; exact (hN0 n ((le_max_left _ _).trans hn) t htR).le
        have hd1: |picard2 A n t 1 j-X t 1 j| ≤ η := by
          rw [abs_sub_comm]; exact (hN1 n ((le_max_right _ _).trans hn) t htR).le
        have hAt: matNorm (A t) ≤ L := ht0 htR
        have heq: (A t*picard2 A n t) i j-(A t*X t) i j =
            A t i 0*(picard2 A n t 0 j-X t 0 j) +
            A t i 1*(picard2 A n t 1 j-X t 1 j) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [heq]
        have b0: |A t i 0*(picard2 A n t 0 j-X t 0 j)| ≤ L*η := by
          rw [abs_mul]; exact mul_le_mul ((abs_le_matNorm (A t) i 0).trans hAt) hd0
            (abs_nonneg _) (matNorm_nonneg _)
        have b1: |A t i 1*(picard2 A n t 1 j-X t 1 j)| ≤ L*η := by
          rw [abs_mul]; exact mul_le_mul ((abs_le_matNorm (A t) i 1).trans hAt) hd1
            (abs_nonneg _) (matNorm_nonneg _)
        linarith [abs_add_le (A t i 0*(picard2 A n t 0 j-X t 0 j))
          (A t i 1*(picard2 A n t 1 j-X t 1 j))]
      refine lt_of_le_of_lt hle ?_
      have hL0: 0 ≤ L := matNorm_nonneg _
      have hu_lt: |u-0| < R := by rw [sub_zero]; dsimp [R]; linarith
      calc 2*L*η * |u-0| < 2*(L+1)*η*R := by
            have: 2*L * |u-0| < 2*(L+1)*R := by nlinarith [abs_nonneg (u-0)]
            nlinarith
        _ = ε := by
            have: 0 < L+1 := by linarith
            have: 0 < R := by dsimp [R]; positivity
            dsimp [η]; field_simp
    exact tendsto_nhds_unique hpt (by simpa [picard2] using hint_t.const_add ((1: Mat2) i j))
  clear hAnorm_cont hunif; have hX0: X 0 = 1 := by ext i j; simp [hXint 0 i j]
  have hXd: ∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u := by
    intro u i j
    have hmul: Continuous fun t => (A t*X t) i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hA i 0).mul (hXcont 0 j)).add ((hA i 1).mul (hXcont 1 j))
    have hd: HasDerivAt (fun s => (1: Mat2) i j+∫ t in (0: ℝ)..s, (A t*X t) i j)
        ((A u*X u) i j) u := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hmul.intervalIntegrable 0 u)
        (hmul.stronglyMeasurableAtFilter volume (𝓝 u)) hmul.continuousAt).const_add ((1: Mat2) i j)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => hXint s i j)
  clear hXcont hXint; have hdet: ∀ u, (X u).det = 1 := by
    have hdd: ∀ u, HasDerivAt (fun t => (X t).det) 0 u := by
      intro u
      have heq: (fun t => (X t).det) = fun t => X t 0 0*X t 1 1-X t 0 1*X t 1 0 := by
        ext t; exact Matrix.det_fin_two (X t)
      rw [heq]
      refine (((hXd u 0 0).mul (hXd u 1 1)).sub ((hXd u 0 1).mul (hXd u 1 0))).congr_deriv ?_
      have ht := htr u; simp only [Matrix.trace_fin_two] at ht
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (X u 0 0*X u 1 1-X u 0 1*X u 1 0)*ht
    intro u
    have := is_const_of_deriv_eq_zero (fun t => (hdd t).differentiableAt)
      (fun t => (hdd t).deriv) u 0
    simpa [hX0] using this
  exact ⟨X, hX0, hXd, hdet⟩

private lemma ode2_bound {A X: ℝ → Mat2} {b L: ℝ} (hb: 0 ≤ b) (hL: 0 ≤ L)
    (hA: ∀ i j, Continuous fun t => A t i j) (hX0: X 0 = 1)
    (hXd: ∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u)
    (hbdd: ∀ u ∈ Icc 0 b, matNorm (A u) ≤ L) :
    ∀ u ∈ Icc 0 b, matNorm (X u) ≤ exp (2*L*u) := by
  have hXc: ∀ i j, Continuous fun t => X t i j := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hXd t i j).continuousAt
  have hnc: Continuous fun t => matNorm (X t) :=
    ((hXc 0 0).abs.max (hXc 0 1).abs).max ((hXc 1 0).abs.max (hXc 1 1).abs)
  have hle: ∀ u ∈ Icc 0 b, matNorm (X u) ≤ 1+2*L*∫ t in (0: ℝ)..u, matNorm (X t) := by
    intro u hu
    refine matNorm_le_iff.mpr fun i j => ?_
    have hftc: X u i j-(1: Mat2) i j = ∫ t in (0: ℝ)..u, (A t*X t) i j := by
      have hm: Continuous fun t => (A t*X t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (hXc 0 j)).add ((hA i 1).mul (hXc 1 j))
      rw [← hX0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hXd t i j)
        (hm.intervalIntegrable 0 u)]
    have h1: |(1: Mat2) i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> simp
    have h2: |∫ t in (0: ℝ)..u, (A t*X t) i j| ≤
        2*L*∫ t in (0: ℝ)..u, matNorm (X t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hu.1).trans ?_
      have hm: Continuous fun t => |(A t*X t) i j| := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact (((hA i 0).mul (hXc 0 j)).add ((hA i 1).mul (hXc 1 j))).abs
      refine intervalIntegral.integral_mono_on hu.1 (hm.intervalIntegrable 0 u)
        ((hnc.const_mul (2*L)).intervalIntegrable 0 u) fun t ht => ?_
      refine (abs_mul_entry_le _ _ i j).trans ?_
      have := hbdd t ⟨ht.1, ht.2.trans hu.2⟩; have := matNorm_nonneg (X t); nlinarith
    have h3: |X u i j| ≤ |(1: Mat2) i j| + |X u i j-(1: Mat2) i j| := by
      simpa using abs_add_le ((1: Mat2) i j) (X u i j-(1: Mat2) i j)
    rw [hftc] at h3; linarith
  simpa using gronwall_1d hb zero_le_one (by positivity) hnc.continuousOn hle

private lemma ode2_diff {A B X Y: ℝ → Mat2} {b L ε: ℝ} (hb: 0 ≤ b) (hL: 0 ≤ L) (hε: 0 ≤ ε)
    (hA: ∀ i j, Continuous fun t => A t i j) (hB: ∀ i j, Continuous fun t => B t i j)
    (hX0: X 0 = 1) (hY0: Y 0 = 1)
    (hXd: ∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u)
    (hYd: ∀ u i j, HasDerivAt (fun t => Y t i j) ((B u*Y u) i j) u)
    (hAb: ∀ u ∈ Icc 0 b, matNorm (A u) ≤ L) (hBb: ∀ u ∈ Icc 0 b, matNorm (B u) ≤ L)
    (hAB: ∀ u ∈ Icc 0 b, matNorm (A u-B u) ≤ ε) :
    ∀ u ∈ Icc 0 b,
      matNorm (X u-Y u) ≤ 2*b*ε*exp (2*L*b)*exp (2*L*u) := by
  have hXc: ∀ i j, Continuous fun t => X t i j := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hXd t i j).continuousAt
  have hYc: ∀ i j, Continuous fun t => Y t i j := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hYd t i j).continuousAt
  have hYb := ode2_bound hb hL hB hY0 hYd hBb
  have hdc: Continuous fun t => matNorm (X t-Y t) :=
    (((hXc 0 0).sub (hYc 0 0)).abs.max ((hXc 0 1).sub (hYc 0 1)).abs).max
    (((hXc 1 0).sub (hYc 1 0)).abs.max ((hXc 1 1).sub (hYc 1 1)).abs)
  let a0: ℝ := 2*b*ε*exp (2*L*b)
  refine gronwall_1d hb (by positivity) (by positivity) hdc.continuousOn fun u hu => ?_
  refine matNorm_le_iff.mpr fun i j => ?_
  let g: ℝ → ℝ := fun t => (A t*(X t-Y t)) i j+((A t-B t)*Y t) i j
  have hgc: Continuous g := by
    simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
    exact (((hA i 0).mul ((hXc 0 j).sub (hYc 0 j))).add
      ((hA i 1).mul ((hXc 1 j).sub (hYc 1 j)))).add
      ((((hA i 0).sub (hB i 0)).mul (hYc 0 j)).add (((hA i 1).sub (hB i 1)).mul (hYc 1 j)))
  have hftc: (X u-Y u) i j = ∫ t in (0: ℝ)..u, g t := by
    have hd: ∀ t ∈ uIcc 0 u, HasDerivAt (fun s => X s i j-Y s i j) (g t) t := fun t _ =>
      ((hXd t i j).sub (hYd t i j)).congr_deriv
        (by simp [g, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    simpa [hX0, hY0] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable 0 u)).symm
  rw [hftc]
  refine (intervalIntegral.abs_integral_le_integral_abs hu.1).trans ?_
  have hmaj: ∫ t in (0: ℝ)..u, |g t| ≤
      ∫ t in (0: ℝ)..u, (2*ε*exp (2*L*b)+2*L*matNorm (X t-Y t)) := by
    refine intervalIntegral.integral_mono_on hu.1 (hgc.abs.intervalIntegrable 0 u)
      ((continuous_const.add (hdc.const_mul (2*L))).intervalIntegrable 0 u) fun t ht => ?_
    have htb: t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hu.2⟩
    have h1: |(A t*(X t-Y t)) i j| ≤ 2*L*matNorm (X t-Y t) :=
      (abs_mul_entry_le _ _ i j).trans
        (by have := hAb t htb; have := matNorm_nonneg (X t-Y t); nlinarith)
    have h2: |((A t-B t)*Y t) i j| ≤ 2*ε*exp (2*L*b) :=
      (abs_mul_entry_le _ _ i j).trans (by
        have p1 := hAB t htb
        have p2: matNorm (Y t) ≤ exp (2*L*b) :=
          (hYb t htb).trans (exp_le_exp.mpr (by nlinarith [htb.2]))
        have p3 := matNorm_nonneg (Y t); nlinarith)
    exact (abs_add_le _ _).trans (by linarith)
  refine hmaj.trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hdc.const_mul (2*L)).intervalIntegrable 0 u),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  have: (u-0)*(2*ε*exp (2*L*b)) ≤ a0 := by
    rw [sub_zero]; dsimp [a0]
    have hm := mul_le_mul_of_nonneg_right hu.2
      (show 0 ≤ 2*ε*exp (2*L*b) by positivity)
    linarith
  linarith

private lemma ode2_unique {A X Y: ℝ → Mat2} (hA: ∀ i j, Continuous fun t => A t i j)
    (hX0: X 0 = 1) (hY0: Y 0 = 1)
    (hXd: ∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u)
    (hYd: ∀ u i j, HasDerivAt (fun t => Y t i j) ((A u*Y u) i j) u) :
    ∀ u, X u = Y u := by
  have hpos: ∀ (B Z W: ℝ → Mat2), (∀ i j, Continuous fun t => B t i j) →
      Z 0 = 1 → W 0 = 1 →
      (∀ u i j, HasDerivAt (fun t => Z t i j) ((B u*Z u) i j) u) →
      (∀ u i j, HasDerivAt (fun t => W t i j) ((B u*W u) i j) u) →
      ∀ u: ℝ, 0 ≤ u → Z u = W u := by
    intro B Z W hB hZ0 hW0 hZd hWd u hu
    have hBn: Continuous fun t => matNorm (B t) :=
      ((hB 0 0).abs.max (hB 0 1).abs).max ((hB 1 0).abs.max (hB 1 1).abs)
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu) hBn.continuousOn
    have h0 := ode2_diff hu (matNorm_nonneg (B t0)) le_rfl hB hB hZ0 hW0 hZd hWd
      (fun t ht => ht0 ht) (fun t ht => ht0 ht)
      (fun _ _ => matNorm_le_iff.mpr fun _ _ => by simp) u ⟨hu, le_rfl⟩
    simp only [mul_zero, zero_mul] at h0
    ext i j; exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_le_matNorm _ i j).trans h0))
  intro u
  rcases le_total 0 u with hu | hu
  · exact hpos A X Y hA hX0 hY0 hXd hYd u hu
  · let B: ℝ → Mat2 := fun t => -A (-t)
    let Z: ℝ → Mat2 := fun t => X (-t)
    let W: ℝ → Mat2 := fun t => Y (-t)
    have hZ: ∀ t i j, HasDerivAt (fun s => Z s i j) ((B t*Z t) i j) t := fun t i j =>
      ((hXd (-t) i j).comp t (hasDerivAt_neg t)).congr_deriv
        (by simp [B, Z, Matrix.mul_apply, Fin.sum_univ_two])
    have hW: ∀ t i j, HasDerivAt (fun s => W s i j) ((B t*W t) i j) t := fun t i j =>
      ((hYd (-t) i j).comp t (hasDerivAt_neg t)).congr_deriv
        (by simp [B, W, Matrix.mul_apply, Fin.sum_univ_two])
    simpa [Z, W] using hpos B Z W
      (fun i j => ((hA i j).comp continuous_neg).neg)
      (by simp [Z, hX0]) (by simp [W, hY0]) hZ hW (-u) (by linarith)

private lemma ode2_floquet {A X: ℝ → Mat2} (hA: ∀ i j, Continuous fun t => A t i j)
    (hper: ∀ u, A (u+π) = A u) (hX0: X 0 = 1)
    (hXd: ∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u)
    (hdet: (X π).det = 1) (u: ℝ): X (u+π) = X u*X π := by
  let Z: ℝ → Mat2 := fun t => X (t+π)*adj2 (X π)
  have hZ0: Z 0 = 1 := by simp [Z, mul_adj2_eq_one hdet]
  have hZd: ∀ t i j, HasDerivAt (fun s => Z s i j) ((A t*Z t) i j) t := by
    intro t i j
    have h1: ∀ k, HasDerivAt (fun s => X (s+π) i k) ((A t*X (t+π)) i k) t := fun k => by
      have hc := HasDerivAt.comp t (hXd (t+π) i k) ((hasDerivAt_id t).add_const π)
      simpa only [Function.comp_def, id_eq, hper t, mul_one] using hc
    have heq: (fun s => Z s i j) =
        fun s => X (s+π) i 0*adj2 (X π) 0 j+X (s+π) i 1*adj2 (X π) 1 j := by
      ext s; simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    refine (((h1 0).mul_const _).add ((h1 1).mul_const _)).congr_deriv ?_
    simp [Z, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have heq := ode2_unique hA hZ0 hX0 hZd hXd u
  calc X (u+π) = Z u*X π := by simp [Z, Matrix.mul_assoc, adj2_mul_eq_one hdet]
    _ = X u*X π := by rw [heq]

private lemma ode2_duhamel {A B X Y: ℝ → Mat2}
    (hA: ∀ i j, Continuous fun t => A t i j) (hB: ∀ i j, Continuous fun t => B t i j)
    (htrB: ∀ u, (B u).trace = 0) (hX0: X 0 = 1) (_hY0: Y 0 = 1)
    (hXd: ∀ u i j, HasDerivAt (fun t => X t i j) ((A u*X u) i j) u)
    (hYd: ∀ u i j, HasDerivAt (fun t => Y t i j) ((B u*Y u) i j) u)
    (_hdetY: ∀ u, (Y u).det = 1) (i j: Fin 2) :
    (adj2 (Y π)*X π-1) i j =
      ∫ u in (0: ℝ)..π, (adj2 (Y u)*(A u-B u)*X u) i j := by
  have hXc: ∀ a b, Continuous fun t => X t a b := fun a b =>
    continuous_iff_continuousAt.mpr fun t => (hXd t a b).continuousAt
  have hYc: ∀ a b, Continuous fun t => Y t a b := fun a b =>
    continuous_iff_continuousAt.mpr fun t => (hYd t a b).continuousAt
  have hadj_d: ∀ u a b, HasDerivAt (fun t => adj2 (Y t) a b) (-(adj2 (Y u)*B u) a b) u := by
    intro u a b
    have ht := htrB u; simp only [Matrix.trace_fin_two] at ht
    fin_cases a <;> fin_cases b
    · exact (hYd u 1 1).congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Y u 1 1*ht)
    · exact (hYd u 0 1).neg.congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -Y u 0 1*ht)
    · exact (hYd u 1 0).neg.congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -Y u 1 0*ht)
    · exact (hYd u 0 0).congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Y u 0 0*ht)
  have hWd: ∀ u ∈ uIcc 0 π, HasDerivAt (fun t => (adj2 (Y t)*X t) i j)
      ((adj2 (Y u)*(A u-B u)*X u) i j) u := by
    intro u _
    have heq: (fun t => (adj2 (Y t)*X t) i j) =
        fun t => adj2 (Y t) i 0*X t 0 j+adj2 (Y t) i 1*X t 1 j := by
      ext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    refine (((hadj_d u i 0).mul (hXd u 0 j)).add ((hadj_d u i 1).mul (hXd u 1 j))).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hcont: Continuous fun u => (adj2 (Y u)*(A u-B u)*X u) i j := by
    have hadjc: ∀ a b, Continuous fun t => adj2 (Y t) a b := by
      intro a b; fin_cases a <;> fin_cases b
      · exact hYc 1 1
      · exact (hYc 0 1).neg
      · exact (hYc 1 0).neg
      · exact hYc 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hWd (hcont.intervalIntegrable 0 π)]
  have h0: adj2 (Y 0)*X 0 = 1 := by
    rw [hX0, Matrix.mul_one, _hY0]; ext a b; fin_cases a <;> fin_cases b <;> simp [adj2]
  simp [h0]

lemma abs_sub_le_add (x y: ℝ): |x-y| ≤ |x| + |y| := by
  simpa using abs_sub_le x 0 y

lemma periodic_pi_integral {f: ℝ → ℝ} (hf: ∀ u, f (u+π) = f u)
    (hint: ∀ a b, IntervalIntegrable f volume a b) (a: ℝ) :
    ∫ u in a..(a+π), f u = ∫ u in (0: ℝ)..π, f u := by
  have hsh: ∫ u in π..(a+π), f u = ∫ u in (0: ℝ)..a, f u := by
    have h1 := intervalIntegral.integral_comp_add_right f π (a := 0) (b := a)
    rw [zero_add] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun u _ => hf u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a π) (hint π (a+π)), hsh,
    add_comm, intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a π)]

private lemma sinh_pos_real {x: ℝ} (hx: 0 < x): 0 < sinh x := by
  rw [sinh_eq, exp_neg]
  have h1: 1 < exp x := one_lt_exp_iff.mpr hx
  have h2: 0 < exp x := exp_pos x
  nlinarith [mul_inv_cancel₀ h2.ne']

private lemma hasDerivAt_cosh_real (x: ℝ): HasDerivAt cosh (sinh x) x := by
  have heq: cosh = fun t => (exp t+exp (-t))/2 := by
    ext t; exact cosh_eq t
  rw [heq, sinh_eq]
  exact (((hasDerivAt_exp x).add
    ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

private noncomputable def riccatiMat (c: ℝ → ℝ) (l u: ℝ): Mat2 :=
  !![-c u/l^2, 1-(l^2)⁻¹; c u^2/l^2-1, c u/l^2]

private lemma riccati_clopen_finish {c: ℝ → ℝ} {S1 ls a b: ℝ}
    (_hper: ∀ u, c (u+π) = c u) (hc: Continuous c)
    (hS1_def: S1 = ∫ u in (0: ℝ)..π, c u) (hS1: 0 < S1)
    (hq_lt_c: ∀ (ls: ℝ) (q q': ℝ → ℝ), 0 < ls → (∀ u, q (u+π) = q u) →
      (∀ u, HasDerivAt q (q' u) u) → (∫ u in (0: ℝ)..π, q u = 0) →
      (∀ u, q' u = 1+q u^2-(c u-q u)^2/ls^2) → ∀ u, q u < c u)
    (X: ℝ → ℝ → Mat2) (hX0: ∀ l, X l 0 = 1)
    (hXd: ∀ l u i j, HasDerivAt (fun t => X l t i j) ((riccatiMat c l u*X l u) i j) u)
    (hXdet: ∀ l u, (X l u).det = 1) (hXfloq: ∀ l u, X l (u+π) = X l u*X l π)
    (hX_joint: ∀ i j, ContinuousOn (fun p: ℝ×ℝ => X p.1 p.2 i j) (Ioi 0 ×ˢ Icc 0 π))
    (Eu Ju: ℝ → ℝ) (hEu_def: ∀ u, Eu u = exp (∫ t in (0: ℝ)..u, c t))
    (hX1: ∀ u, X 1 u = !![(Eu u)⁻¹, 0; Eu u*Ju u, Eu u])
    (hden_pos: 0 < 1-exp (-2*S1))
    (ha_pos: 0 < a) (hls_ne1: ls ≠ 1) (h1_ab: (1: ℝ) ∈ Icc a b) (hls_ab: ls ∈ Icc a b)
    (hDls: (X ls π).trace-2*cosh (S1/ls^2) = 0)
    (hDab: ∀ l ∈ Icc a b, 0 ≤ (X l π).trace-2*cosh (S1/l^2)) :
    ∃ (ls0: ℝ) (q q': ℝ → ℝ), 0 < ls0 ∧ (∀ u, q (u+π) = q u) ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧
      (∫ u in (0: ℝ)..π, q u = 0) ∧ (∀ u, q u < c u) ∧
      (∀ u, q' u = 1+q u^2-(c u-q u)^2/ls0^2) := by
  let Delta: ℝ → ℝ := fun l => (X l π).trace-2*cosh (S1/l^2)
  have hEu_pi: Eu π = exp S1 := by rw [hEu_def π, hS1_def]
  have hEu_pos: ∀ u, 0 < Eu u := fun u => by rw [hEu_def u]; exact exp_pos _
  have htr_gt2: ∀ l ∈ Icc a b, 2 < (X l π).trace := fun l hl => by
    have hpos_s: 0 < S1/l^2 := div_pos hS1 (sq_pos_of_pos (lt_of_lt_of_le ha_pos hl.1))
    have he1: 1 < exp (S1/l^2) := one_lt_exp_iff.mpr hpos_s
    have hep: 0 < exp (S1/l^2) := exp_pos _
    have hch: 1 < cosh (S1/l^2) := by
      rw [cosh_eq, exp_neg]
      nlinarith [mul_inv_cancel₀ hep.ne', sq_pos_of_pos (sub_pos.mpr he1)]
    linarith [hDab l hl]
  let muM: ℝ → ℝ := fun l => ((X l π).trace-√((X l π).trace^2-4))/2
  let muP: ℝ → ℝ := fun l => ((X l π).trace+√((X l π).trace^2-4))/2
  have hmu_props: ∀ l ∈ Icc a b, 0 < muM l ∧ muM l < muP l ∧
      ∀ w: Fin 2 → ℝ, X l π *ᵥ ((X l π-muP l•(1: Mat2)) *ᵥ w) =
        muM l•((X l π-muP l•(1: Mat2)) *ᵥ w) := by
    intro l hl
    have ht := htr_gt2 l hl
    have hdisc: 0 < (X l π).trace^2-4 := by nlinarith
    have hsq: √((X l π).trace^2-4)^2 = (X l π).trace^2-4 := sq_sqrt hdisc.le
    have hlt_tr: √((X l π).trace^2-4) < (X l π).trace := by
      nlinarith [sqrt_nonneg ((X l π).trace^2-4)]
    have hsum: muM l+muP l = (X l π).trace := by dsimp [muM, muP]; ring
    have hprod: muM l*muP l = 1 := by dsimp [muM, muP]; nlinarith
    refine ⟨by dsimp [muM]; linarith, by dsimp [muM, muP]; linarith [sqrt_pos.mpr hdisc],
      fun w => ?_⟩
    have hch: (X l π-muM l•(1: Mat2))*(X l π-muP l•(1: Mat2)) = 0 := by
      have hdet1 := hXdet l π; rw [Matrix.det_fin_two] at hdet1
      rw [Matrix.trace_fin_two] at hsum
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -X l π 0 0*hsum+hprod-hdet1
      · linear_combination -X l π 0 1*hsum
      · linear_combination -X l π 1 0*hsum
      · linear_combination -X l π 1 1*hsum+hprod-hdet1
    have h0: ((X l π-muM l•(1: Mat2))*(X l π-muP l•(1: Mat2))) *ᵥ w = 0 := by
      rw [hch, Matrix.zero_mulVec]
    rwa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h0
  have htr_c_ab: ContinuousOn (fun l: ℝ => (X l π).trace) (Icc a b) := by
    simp only [Matrix.trace_fin_two]
    have hsub: ∀ l ∈ Icc a b, (l, π) ∈ Ioi (0: ℝ) ×ˢ Icc 0 π :=
      fun _ hl => ⟨lt_of_lt_of_le ha_pos hl.1, ⟨pi_pos.le, le_rfl⟩⟩
    exact ((hX_joint 0 0).comp (continuousOn_id.prodMk continuousOn_const) hsub).add
      ((hX_joint 1 1).comp (continuousOn_id.prodMk continuousOn_const) hsub)
  have hmuM_c: ContinuousOn muM (Icc a b) :=
    (htr_c_ab.sub ((htr_c_ab.pow 2).sub continuousOn_const).sqrt).div_const 2
  have hmuP_c: ContinuousOn muP (Icc a b) :=
    (htr_c_ab.add ((htr_c_ab.pow 2).sub continuousOn_const).sqrt).div_const 2

  let U0: Set ℝ := {l ∈ Icc a b | ∃ v: Fin 2 → ℝ,
    X l π *ᵥ v = muM l•v ∧ ∀ u ∈ Icc 0 π, 0 < (X l u *ᵥ v) 0}
  have h1_U0: (1: ℝ) ∈ U0 := by
    refine ⟨h1_ab, ![1, -Ju π/(1-exp (-2*S1))], ?_, ?_⟩
    · have hmu1: muM 1 = exp (-S1) := by
        dsimp [muM]; rw [hX1 π]
        simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hEu_pi]
        change ((exp S1)⁻¹+exp S1 -
          √(((exp S1)⁻¹+exp S1)^2-4))/2 = _
        have h1: 1 < exp S1 := one_lt_exp_iff.mpr hS1
        have hpos: 0 < exp S1-(exp S1)⁻¹ := by
          linarith [inv_lt_one_of_one_lt₀ h1]
        have hsq: ((exp S1)⁻¹+exp S1)^2-4 =
            (exp S1-(exp S1)⁻¹)^2 := by
          have := exp_ne_zero S1; field_simp; ring
        rw [hsq, sqrt_sq hpos.le, exp_neg]; ring
      rw [hX1 π, hmu1]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hEu_pi, exp_neg]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hEu_pi, mul_one]
        have hd0 := hden_pos.ne'
        have hex: exp S1*exp (-2*S1) = exp (-S1) := by
          rw [← exp_add]; congr 1; ring
        generalize he1: exp S1 = e1 at hex ⊢
        generalize he2: exp (-2*S1) = e2 at hex hd0 ⊢
        generalize hem: exp (-S1) = em at hex ⊢
        field_simp [hd0]; linear_combination -Ju π*hex
    · intro u _; rw [hX1 u]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using inv_pos.mpr (hEu_pos u)
  have hU0_open: ∀ l0 ∈ U0, ∃ δ > 0, ∀ l ∈ Icc a b, |l-l0| < δ → l ∈ U0 := by
    clear hEu_pos htr_gt2 htr_c_ab; intro l0 ⟨hl0, v0, hv0_eig, hv0_pos⟩
    have hdiff_ne: muM l0-muP l0 ≠ 0 := sub_ne_zero.mpr (hmu_props l0 hl0).2.1.ne
    let vf: ℝ → Fin 2 → ℝ := fun l =>
      (muM l0-muP l0)⁻¹•((X l π-muP l•(1: Mat2)) *ᵥ v0)
    have hvf0: vf l0 = v0 := by
      dsimp [vf]; rw [Matrix.sub_mulVec, hv0_eig, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← sub_smul, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
    let F: ℝ×ℝ → ℝ := fun p => (X p.1 p.2 *ᵥ vf p.1) 0
    have hFc: ContinuousOn F (Icc a b ×ˢ Icc 0 π) := by
      have hvfc: ∀ k: Fin 2, ContinuousOn (fun l => vf l k) (Icc a b) := by
        intro k
        have hsub: ∀ l ∈ Icc a b, (l, π) ∈ Ioi (0: ℝ) ×ˢ Icc 0 π :=
          fun _ hl => ⟨lt_of_lt_of_le ha_pos hl.1, ⟨pi_pos.le, le_rfl⟩⟩
        have hX0k := (hX_joint k 0).comp (continuousOn_id.prodMk continuousOn_const) hsub
        have hX1k := (hX_joint k 1).comp (continuousOn_id.prodMk continuousOn_const) hsub
        simp only [vf, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.smul_apply]
        exact continuousOn_const.mul
          (((hX0k.sub (hmuP_c.mul continuousOn_const)).mul continuousOn_const).add
           ((hX1k.sub (hmuP_c.mul continuousOn_const)).mul continuousOn_const))
      have hsub2: Icc a b ×ˢ Icc 0 π ⊆ Ioi (0: ℝ) ×ˢ Icc 0 π :=
        fun p hp => ⟨lt_of_lt_of_le ha_pos hp.1.1, hp.2⟩
      simp only [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((hX_joint 0 0).mono hsub2).mul ((hvfc 0).comp continuousOn_fst fun _ h => h.1)).add
        (((hX_joint 0 1).mono hsub2).mul ((hvfc 1).comp continuousOn_fst fun _ h => h.1))
    have hc0: Continuous fun u => (X l0 u *ᵥ v0) 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((continuous_iff_continuousAt.mpr fun u => (hXd l0 u 0 0).continuousAt).mul
        continuous_const).add
        ((continuous_iff_continuousAt.mpr fun u => (hXd l0 u 0 1).continuousAt).mul
        continuous_const)
    obtain ⟨u_m, hu_m, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pi_pos.le) hc0.continuousOn
    let m0: ℝ := (X l0 u_m *ᵥ v0) 0
    have hm0: 0 < m0 := hv0_pos u_m hu_m
    obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFc)
      (m0/2) (half_pos hm0)
    refine ⟨δ, hδ, fun l hl hdl => ⟨hl, vf l, ?_, ?_⟩⟩
    · dsimp [vf]; rw [Matrix.mulVec_smul, (hmu_props l hl).2.2 v0, smul_comm]
    · intro u hu
      have hd': |F (l, u)-F (l0, u)| < m0/2 :=
        hδs (l, u) ⟨hl, hu⟩ (l0, u) ⟨hl0, hu⟩ (by simp [Prod.dist_eq, dist_eq, hdl])
      have hF0: m0 ≤ F (l0, u) := by dsimp [F]; rw [hvf0]; exact hmin hu
      have := (abs_lt.mp hd').1; dsimp [F] at this; linarith
  have hU0_closed: IsClosed U0 := by
    refine isSeqClosed_iff_isClosed.mp fun ln l0 hln hlim => ?_
    have hl0: l0 ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hln n).1)
    by_cases hl01: l0 = 1
    · rwa [hl01]
    choose vn hvn_eig hvn_pos using fun n => (hln n).2
    let rn: ℕ → ℝ := fun n => √(vn n 0^2+vn n 1^2)
    have hrn_pos: ∀ n, 0 < rn n := fun n => by
      have: 0 < vn n 0 := by simpa [hX0 (ln n)] using hvn_pos n 0 ⟨le_rfl, pi_pos.le⟩
      dsimp [rn]; positivity
    let wn: ℕ → ℝ×ℝ := fun n => (vn n 0/rn n, vn n 1/rn n)
    have hwn_sq: ∀ n, (wn n).1^2+(wn n).2^2 = 1 := fun n => by
      dsimp [wn, rn]
      have h0: 0 < vn n 0^2+vn n 1^2 := by
        have: 0 < vn n 0 := by simpa [hX0 (ln n)] using hvn_pos n 0 ⟨le_rfl, pi_pos.le⟩
        positivity
      rw [div_pow, div_pow, ← add_div, sq_sqrt h0.le, div_self h0.ne']
    have hwn_mem: ∀ n, wn n ∈ Icc (-1: ℝ) 1 ×ˢ Icc (-1: ℝ) 1 := fun n =>
      ⟨abs_le.mp (by nlinarith [hwn_sq n, sq_abs (wn n).1, sq_nonneg (wn n).2]),
       abs_le.mp (by nlinarith [hwn_sq n, sq_abs (wn n).2, sq_nonneg (wn n).1])⟩
    obtain ⟨w0p, -, φ, hφ, hw0⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hwn_mem
    let w0: Fin 2 → ℝ := ![w0p.1, w0p.2]
    have hw0_sq: w0 0^2+w0 1^2 = 1 := by
      have ht: Tendsto (fun k => (wn (φ k)).1^2+(wn (φ k)).2^2) atTop
          (𝓝 (w0p.1^2+w0p.2^2)) :=
        (((continuous_fst.tendsto w0p).comp hw0).pow 2).add
        (((continuous_snd.tendsto w0p).comp hw0).pow 2)
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k => (hwn_sq (φ k)).symm)
    have hlnφ: Tendsto (fun k => ln (φ k)) atTop (𝓝 l0) := hlim.comp hφ.tendsto_atTop
    have hXlim: ∀ u ∈ Icc 0 π, ∀ i j,
        Tendsto (fun k => X (ln (φ k)) u i j) atTop (𝓝 (X l0 u i j)) := fun u hu i j =>
      ((hX_joint i j).continuousWithinAt ⟨lt_of_lt_of_le ha_pos hl0.1, hu⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hlnφ.prodMk_nhds tendsto_const_nhds)
          (Eventually.of_forall fun k => ⟨lt_of_lt_of_le ha_pos (hln (φ k)).1.1, hu⟩))
    have hw0_eig: X l0 π *ᵥ w0 = muM l0•w0 := by
      have hmul_eq: ∀ k (i: Fin 2),
          X (ln (φ k)) π i 0*(wn (φ k)).1+X (ln (φ k)) π i 1*(wn (φ k)).2 =
            muM (ln (φ k))*(if i = 0 then (wn (φ k)).1 else (wn (φ k)).2) := by
        intro k i
        have := congr_arg (fun f: Fin 2 → ℝ => f i/rn (φ k)) (hvn_eig (φ k))
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          wn] at this ⊢
        have hr := (hrn_pos (φ k)).ne'
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at this ⊢
          rw [show X (ln (φ k)) π 0 0*(vn (φ k) 0/rn (φ k)) +
              X (ln (φ k)) π 0 1*(vn (φ k) 1/rn (φ k)) =
              (X (ln (φ k)) π 0 0*vn (φ k) 0 +
                X (ln (φ k)) π 0 1*vn (φ k) 1)/rn (φ k) by ring,
            this, mul_div_assoc]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at this ⊢
          rw [show X (ln (φ k)) π 1 0*(vn (φ k) 0/rn (φ k)) +
              X (ln (φ k)) π 1 1*(vn (φ k) 1/rn (φ k)) =
              (X (ln (φ k)) π 1 0*vn (φ k) 0 +
                X (ln (φ k)) π 1 1*vn (φ k) 1)/rn (φ k) by ring,
            this, mul_div_assoc]
      have hmu_t: Tendsto (fun k => muM (ln (φ k))) atTop (𝓝 (muM l0)) :=
        (hmuM_c.continuousWithinAt hl0).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hlnφ (Eventually.of_forall fun k => (hln (φ k)).1))
      have hπ: π ∈ Icc (0: ℝ) π := ⟨pi_pos.le, le_rfl⟩
      ext i
      have hlhs := ((hXlim π hπ i 0).mul ((continuous_fst.tendsto w0p).comp hw0)).add
        ((hXlim π hπ i 1).mul ((continuous_snd.tendsto w0p).comp hw0))
      fin_cases i
      · have hrhs := hmu_t.mul ((continuous_fst.tendsto w0p).comp hw0)
        have heq := tendsto_nhds_unique (hlhs.congr fun k => by simpa using hmul_eq k 0) hrhs
        simpa [w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using heq
      · have hrhs := hmu_t.mul ((continuous_snd.tendsto w0p).comp hw0)
        have heq := tendsto_nhds_unique (hlhs.congr fun k => by simpa using hmul_eq k 1) hrhs
        simpa [w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using heq
    let y: ℝ → ℝ := fun u => (X l0 u *ᵥ w0) 0
    let p: ℝ → ℝ := fun u => (X l0 u *ᵥ w0) 1
    have hy_nn: ∀ u ∈ Icc 0 π, 0 ≤ y u := by
      intro u hu
      have ht := ((hXlim u hu 0 0).mul ((continuous_fst.tendsto w0p).comp hw0)).add
        ((hXlim u hu 0 1).mul ((continuous_snd.tendsto w0p).comp hw0))
      dsimp only [Function.comp_def] at ht
      simp only [y, w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ge_of_tendsto ht (Eventually.of_forall fun k => ?_)
      have hp0 := div_pos (hvn_pos (φ k) u hu) (hrn_pos (φ k))
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hp0
      dsimp only [wn]; rw [show X (ln (φ k)) u 0 0*(vn (φ k) 0/rn (φ k)) +
        X (ln (φ k)) u 0 1*(vn (φ k) 1/rn (φ k)) =
        (X (ln (φ k)) u 0 0*vn (φ k) 0+X (ln (φ k)) u 0 1*vn (φ k) 1)/rn (φ k) by ring]
      exact hp0.le
    have hyd: ∀ u, HasDerivAt y (-c u/l0^2*y u+(1-(l0^2)⁻¹)*p u) u := by
      intro u
      have heq: y = fun t => X l0 t 0 0*w0 0+X l0 t 0 1*w0 1 := by
        ext t; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      refine (((hXd l0 u 0 0).mul_const _).add ((hXd l0 u 0 1).mul_const _)).congr_deriv ?_
      dsimp only [y, p]
      simp [riccatiMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hcoeff_ne: 1-(l0^2)⁻¹ ≠ 0 := by
      have hl0_pos: 0 < l0 := lt_of_lt_of_le ha_pos hl0.1
      intro he
      rcases sq_eq_one_iff.mp (inv_eq_one.mp (show (l0^2)⁻¹ = 1 by linarith)) with h1 | h1
      · exact hl01 h1
      · linarith
    have hp_ne: ∀ u, y u = 0 → p u ≠ 0 := by
      intro u hy0 hp0
      have hv: X l0 u *ᵥ w0 = 0 := by
        ext i; fin_cases i
        · exact hy0
        · exact hp0
      have hwz: w0 = 0 := by
        calc w0 = (adj2 (X l0 u)*X l0 u) *ᵥ w0 := by
              rw [adj2_mul_eq_one (hXdet l0 u), Matrix.one_mulVec]
          _ = adj2 (X l0 u) *ᵥ (X l0 u *ᵥ w0) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      simp [hwz] at hw0_sq
    refine ⟨hl0, w0, hw0_eig, fun u hu => lt_of_le_of_ne (hy_nn u hu) fun hy0 => ?_⟩
    have hy0': y u = 0 := hy0.symm
    by_cases hint: u ∈ Ioo 0 π
    · have hmin: IsLocalMin y u :=
        Filter.eventually_of_mem (Icc_mem_nhds hint.1 hint.2) fun t ht => by
          rw [hy0']; exact hy_nn t ht
      have h0 := hmin.hasDerivAt_eq_zero (hyd u)
      rw [hy0', mul_zero, zero_add] at h0
      exact mul_ne_zero hcoeff_ne (hp_ne u hy0') h0
    · have hy_pi: y π = muM l0*y 0 := by
        simpa [y, hX0 l0] using congr_arg (fun f: Fin 2 → ℝ => f 0) hw0_eig
      have hp_pi: p π = muM l0*p 0 := by
        simpa [p, hX0 l0] using congr_arg (fun f: Fin 2 → ℝ => f 1) hw0_eig
      have hmu_pos: 0 < muM l0 := (hmu_props l0 hl0).1
      have hy00: y 0 = 0 := by
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · exact hy0'
        · rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · rw [hy0'] at hy_pi; exact (mul_eq_zero.mp hy_pi.symm).resolve_left hmu_pos.ne'
          · exact absurd ⟨hgt, hlt⟩ hint
      have hyπ0: y π = 0 := by rw [hy_pi, hy00, mul_zero]
      have hseq0: Tendsto (fun n: ℕ => π*((n: ℝ)+2)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul π
      have hseq_pos: ∀ n: ℕ, 0 < π*((n: ℝ)+2)⁻¹ ∧ π*((n: ℝ)+2)⁻¹ < π := fun n =>
        ⟨by positivity, by
          rw [← div_eq_mul_inv]
          exact div_lt_self pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hd0_nn: 0 ≤ (1-(l0^2)⁻¹)*p 0 := by
        have hd0 := hyd 0; rw [hy00, mul_zero, zero_add] at hd0
        have ht: Tendsto (fun n: ℕ => π*((n: ℝ)+2)⁻¹) atTop (𝓝[{(0: ℝ)}ᶜ] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0
            (Eventually.of_forall fun n => (hseq_pos n).1.ne')
        refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd0).comp ht)
          (Eventually.of_forall fun n => ?_)
        change 0 ≤ slope y 0 (π*((n: ℝ)+2)⁻¹)
        rw [slope_def_field, hy00, sub_zero, sub_zero]
        exact div_nonneg (hy_nn _ ⟨(hseq_pos n).1.le, (hseq_pos n).2.le⟩) (hseq_pos n).1.le
      have hdπ_np: (1-(l0^2)⁻¹)*p π ≤ 0 := by
        have hdπ := hyd π; rw [hyπ0, mul_zero, zero_add] at hdπ
        have ht: Tendsto (fun n: ℕ => π-π*((n: ℝ)+2)⁻¹) atTop (𝓝[{π}ᶜ] π) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using tendsto_const_nhds.sub hseq0)
            (Eventually.of_forall fun n =>
              show π-π*((n: ℝ)+2)⁻¹ ≠ π by linarith [(hseq_pos n).1])
        refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdπ).comp ht)
          (Eventually.of_forall fun n => ?_)
        change slope y π (π-π*((n: ℝ)+2)⁻¹) ≤ 0
        rw [slope_def_field, hyπ0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos
          (hy_nn _ ⟨by linarith [(hseq_pos n).2], by linarith [(hseq_pos n).1]⟩)
          (by linarith [(hseq_pos n).1])
      have hd0_pos: 0 < (1-(l0^2)⁻¹)*p 0 :=
        lt_of_le_of_ne hd0_nn (mul_ne_zero hcoeff_ne (hp_ne 0 hy00)).symm
      rw [hp_pi, show (1-(l0^2)⁻¹)*(muM l0*p 0) =
        muM l0*((1-(l0^2)⁻¹)*p 0) by ring] at hdπ_np
      linarith [mul_pos hmu_pos hd0_pos]
  have hls_U0: ls ∈ U0 := by
    clear hEu_pos htr_gt2 hmu_props htr_c_ab hmuM_c; let V: Set ℝ := ⋃ (l0: ℝ) (hl0: l0 ∈ U0),
      Metric.ball l0 (Classical.choose (hU0_open l0 hl0))
    have hVo: IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hUV: Icc a b ∩ V = U0 := by
      ext l; constructor
      · intro ⟨hl, hV⟩
        rw [mem_iUnion₂] at hV
        obtain ⟨l0, hl0, hball⟩ := hV
        exact (Classical.choose_spec (hU0_open l0 hl0)).2 l hl
          (by simpa [dist_eq] using Metric.mem_ball.mp hball)
      · intro hl
        exact ⟨hl.1, mem_iUnion₂.mpr
          ⟨l, hl, Metric.mem_ball_self (Classical.choose_spec (hU0_open l hl)).1⟩⟩

    by_contra hnot
    have hdisj := isPreconnected_Icc (a := a) (b := b) V U0ᶜ hVo hU0_closed.isOpen_compl
      (fun l _ => by classical exact if h: l ∈ U0 then Or.inl ((hUV ▸ h).2) else Or.inr h)
      ⟨1, h1_ab, (show (1: ℝ) ∈ Icc a b ∩ V from hUV.symm ▸ h1_U0).2⟩
      ⟨ls, hls_ab, hnot⟩
    obtain ⟨l, hl, hlV, hlc⟩ := hdisj
    exact hlc (by rw [← hUV]; exact ⟨hl, hlV⟩)
  obtain ⟨_, vs, hvs_eig, hvs_pos⟩ := hls_U0
  have hls_pos: 0 < ls := lt_of_lt_of_le ha_pos hls_ab.1
  have hmu_ls: muM ls = exp (-(S1/ls^2)) := by
    have htr_ls: (X ls π).trace = 2*cosh (S1/ls^2) := by
      linarith
    have hs_pos: 0 < S1/ls^2 := div_pos hS1 (sq_pos_of_pos hls_pos)
    dsimp [muM]; rw [htr_ls]
    have hsq: (2*cosh (S1/ls^2))^2-4 = (2*sinh (S1/ls^2))^2 := by
      linear_combination 4*cosh_sq_sub_sinh_sq (S1/ls^2)
    rw [hsq, sqrt_sq (by have := sinh_pos_real hs_pos; positivity),
      cosh_eq, sinh_eq]; ring
  let ys: ℝ → ℝ := fun u => (X ls u *ᵥ vs) 0
  let ps: ℝ → ℝ := fun u => (X ls u *ᵥ vs) 1
  have hys_per: ∀ u, ys (u+π) = muM ls*ys u := fun u => by
    dsimp [ys]; rw [hXfloq ls u, ← Matrix.mulVec_mulVec, hvs_eig, Matrix.mulVec_smul]; rfl
  have hps_per: ∀ u, ps (u+π) = muM ls*ps u := fun u => by
    dsimp [ps]; rw [hXfloq ls u, ← Matrix.mulVec_mulVec, hvs_eig, Matrix.mulVec_smul]; rfl
  have hmu_ls_pos: 0 < muM ls := by rw [hmu_ls]; exact exp_pos _
  have hys_pos: ∀ u, 0 < ys u := by
    have hshift: ∀ (k: ℤ) u, 0 < ys u → 0 < ys (u+k*π) := by
      intro k; induction k with
      | zero => intro u h; simpa using h
      | succ k ih =>
        intro u h
        rw [show u+((k: ℤ)+1: ℤ)*π = u+(k: ℤ)*π+π by push_cast; ring, hys_per]
        exact mul_pos hmu_ls_pos (ih u h)
      | pred k ih =>
        intro u h
        have hns: (Int.negSucc k: ℤ) = -(k: ℤ)-1 := by omega
        have hp := hys_per (u+(-(k: ℤ)-1: ℤ)*π)
        rw [show u+(-(k: ℤ)-1: ℤ)*π+π = u+(-(k: ℤ): ℤ)*π by push_cast; ring] at hp
        have h0: 0 < ys (u+(-(k: ℤ): ℤ)*π) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using ih u h
        rw [hp] at h0
        have hpos' := (mul_pos_iff_of_pos_left hmu_ls_pos).mp h0
        simpa only [← hns] using hpos'
    intro u
    let k: ℤ := ⌊u/π⌋
    have hu0: u-k*π ∈ Icc 0 π :=
      ⟨by have := (le_div_iff₀ pi_pos).mp (Int.floor_le (u/π)); dsimp [k]; linarith,
       by have := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (u/π)); dsimp [k]; linarith⟩
    simpa using hshift k (u-k*π) (hvs_pos _ hu0)
  have hys_d: ∀ u, HasDerivAt ys (-c u/ls^2*ys u+(1-(ls^2)⁻¹)*ps u) u := by
    clear hEu_pos htr_gt2 hmu_props htr_c_ab hmuM_c hmuP_c hU0_open hU0_closed; intro u
    have heq: ys = fun t => X ls t 0 0*vs 0+X ls t 0 1*vs 1 := by
      ext t; simp [ys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    refine (((hXd ls u 0 0).mul_const _).add ((hXd ls u 0 1).mul_const _)).congr_deriv ?_
    dsimp only [ys, ps]
    simp [riccatiMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hps_d: ∀ u, HasDerivAt ps ((c u^2/ls^2-1)*ys u+c u/ls^2*ps u) u := by
    clear hEu_pos htr_gt2 hmu_props htr_c_ab hmuM_c hmuP_c hU0_open hU0_closed; intro u
    have heq: ps = fun t => X ls t 1 0*vs 0+X ls t 1 1*vs 1 := by
      ext t; simp [ps, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    refine (((hXd ls u 1 0).mul_const _).add ((hXd ls u 1 1).mul_const _)).congr_deriv ?_
    dsimp only [ys, ps]
    simp [riccatiMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  let q: ℝ → ℝ := fun u => -ps u/ys u
  let q': ℝ → ℝ := fun u => 1+q u^2-(c u-q u)^2/ls^2
  have hq_per: ∀ u, q (u+π) = q u := fun u => by
    dsimp [q]; rw [hps_per, hys_per]; have := hmu_ls_pos.ne'; field_simp
  have hqd: ∀ u, HasDerivAt q (q' u) u := fun u => by
    refine ((hps_d u).neg.div (hys_d u) (hys_pos u).ne').congr_deriv ?_
    have := (hys_pos u).ne'; have := hls_pos.ne'
    dsimp [q', q]; field_simp; ring
  have hqc: Continuous q := continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt
  clear hps_per hps_d; have hq_int: ∫ u in (0: ℝ)..π, q u = 0 := by
    clear hEu_pos htr_gt2 hmuM_c; have hlogd: ∀ u ∈ uIcc 0 π, HasDerivAt (fun t => log (ys t))
        (-c u/ls^2-(1-(ls^2)⁻¹)*q u) u := fun u _ =>
      ((hys_d u).log (hys_pos u).ne').congr_deriv
        (by have := (hys_pos u).ne'; dsimp [q]; field_simp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogd
      (((hc.neg.div_const _).sub (hqc.const_mul _)).intervalIntegrable 0 π)
    have hrhs: log (ys π)-log (ys 0) = -(S1/ls^2) := by
      have := hys_per 0; rw [zero_add] at this
      rw [this, log_mul hmu_ls_pos.ne' (hys_pos 0).ne', add_sub_cancel_right,
        hmu_ls, log_exp]
    have hlhs: ∫ u in (0: ℝ)..π, (-c u/ls^2-(1-(ls^2)⁻¹)*q u) =
        -(S1/ls^2)-(1-(ls^2)⁻¹)*∫ u in (0: ℝ)..π, q u := by
      have hi1: IntervalIntegrable (fun u => -c u/ls^2) volume 0 π :=
        ((by fun_prop: Continuous fun u => -c u/ls^2).intervalIntegrable 0 π)
      rw [intervalIntegral.integral_sub hi1
        ((hqc.const_mul _).intervalIntegrable 0 π), intervalIntegral.integral_const_mul]
      congr 1;
      simp_rw [neg_div, intervalIntegral.integral_neg, intervalIntegral.integral_div, hS1_def]
    rw [hlhs, hrhs] at hftc
    have hcoeff: 1-(ls^2)⁻¹ ≠ 0 := fun he => by
      rcases sq_eq_one_iff.mp (inv_eq_one.mp (show (ls^2)⁻¹ = 1 by linarith)) with h1 | h1
      · exact hls_ne1 h1
      · linarith
    exact (mul_eq_zero.mp
      (by linarith: (1-(ls^2)⁻¹)*∫ u in (0: ℝ)..π, q u = 0)).resolve_left hcoeff
  clear hys_per hys_pos; exact ⟨ls, q, q', hls_pos, hq_per, hqd, by dsimp [q']; fun_prop, hq_int,
    hq_lt_c ls q q' hls_pos hq_per hqd hq_int (fun _ => rfl), fun _ => rfl⟩

private lemma riccati_delta_neg_hi {c: ℝ → ℝ} {S1 M: ℝ}
    (hM_pos: 0 < M) (hMc: ∀ u ∈ Icc 0 π, |c u| ≤ M)
    (hAcont: ∀ l i j, Continuous fun u => riccatiMat c l u i j)
    (X: ℝ → ℝ → Mat2) (hX0: ∀ l, X l 0 = 1)
    (hXd: ∀ l u i j, HasDerivAt (fun t => X l t i j) ((riccatiMat c l u*X l u) i j) u)
    (hA_bound: ∀ l: ℝ, 1 ≤ l → ∀ u ∈ Icc 0 π,
      matNorm (riccatiMat c l u) ≤ (M^2+M+1)/(1: ℝ)^2+1) :
    ∃ l_hi: ℝ, 1 < l_hi ∧ (X l_hi π).trace-2*cosh (S1/l_hi^2) < 0 := by
  let Binf: Mat2 := !![0, 1; -1, 0]
  let Yinf: ℝ → Mat2 := fun u => !![cos u, sin u; -sin u, cos u]
  have hYinf0: Yinf 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Yinf]
  have hYinfd: ∀ u i j, HasDerivAt (fun t => Yinf t i j) ((Binf*Yinf u) i j) u := by
    intro u i j; fin_cases i <;> fin_cases j <;>
      (dsimp [Yinf, Binf]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [Yinf, Binf])
    · exact (hasDerivAt_cos u).congr_deriv (by ring)
    · exact (hasDerivAt_sin u).congr_deriv (by ring)
    · exact (hasDerivAt_sin u).neg.congr_deriv (by ring)
    · exact (hasDerivAt_cos u).congr_deriv (by ring)
  let L1: ℝ := (M^2+M+1)/(1: ℝ)^2+1
  let C1: ℝ := 2*π*(M^2+M+1)*exp (4*L1*π)
  let l_hi: ℝ := √(C1+2)
  have hC1_nn: 0 ≤ C1 := by positivity
  have hl_hi1: 1 < l_hi := by
    calc (1: ℝ) = √1 := by simp
      _ < √(C1+2) := sqrt_lt_sqrt (by norm_num) (by linarith)
  have hAB: ∀ u ∈ Icc 0 π,
      matNorm (riccatiMat c l_hi u-Binf) ≤ (M^2+M+1)/l_hi^2 := by
    intro u hu
    have hcu := hMc u hu
    have hcu2: c u^2 ≤ M^2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    refine matNorm_le_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [riccatiMat, Binf]
    · rw [sub_zero, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans hl_hi1))]
      exact div_le_div_of_nonneg_right (hcu.trans (by nlinarith)) (sq_nonneg _)
    · rw [show 1-(l_hi^2)⁻¹-1 = -(1/l_hi^2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · rw [show c u^2/l_hi^2-1 - -1 = c u^2/l_hi^2 by ring,
        abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (hcu2.trans (by linarith)) (sq_nonneg _)
    · rw [sub_zero, abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans hl_hi1))]
      exact div_le_div_of_nonneg_right (hcu.trans (by nlinarith)) (sq_nonneg _)
  have hL1_ge1: 1 ≤ L1 := by
    have: 0 ≤ (M^2+M+1)/(1: ℝ)^2 := by positivity
    dsimp [L1]; linarith
  have hBb: ∀ u ∈ Icc 0 π, matNorm Binf ≤ L1 := fun _ _ =>
    matNorm_le_iff.mpr fun i j => by
      fin_cases i <;> fin_cases j <;> dsimp [Binf] <;> norm_num <;> linarith
  have hε_nn: 0 ≤ (M^2+M+1)/l_hi^2 :=
    div_nonneg (by nlinarith [sq_nonneg M]) (sq_nonneg l_hi)
  have hd' := ode2_diff (B := fun _ => Binf) (L := L1) (ε := (M^2+M+1)/l_hi^2)
    pi_pos.le (zero_le_one.trans hL1_ge1) hε_nn
    (hAcont l_hi) (fun _ _ => continuous_const) (hX0 l_hi) hYinf0 (hXd l_hi) hYinfd
    (hA_bound l_hi hl_hi1.le) hBb hAB π ⟨pi_pos.le, le_rfl⟩
  have hnorm: matNorm (X l_hi π-Yinf π) ≤ 1 := by
    have hl2: l_hi^2 = C1+2 := sq_sqrt (by linarith)
    have heq: 2*π*((M^2+M+1)/l_hi^2)*exp (2*L1*π) *
        exp (2*L1*π) = C1/(C1+2) := by
      dsimp [C1]; rw [hl2, mul_assoc _ (exp _) (exp _), ← exp_add,
        show 2*L1*π+2*L1*π = 4*L1*π by ring]; ring
    rw [heq] at hd'
    exact hd'.trans ((div_le_one (by linarith)).mpr (by linarith))
  have htr_le: (X l_hi π).trace ≤ 0 := by
    have h00 := (abs_le_matNorm _ 0 0).trans hnorm
    have h11 := (abs_le_matNorm _ 1 1).trans hnorm
    simp only [Yinf, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, cos_pi] at h00 h11
    rw [Matrix.trace_fin_two]; linarith [(abs_le.mp h00).2, (abs_le.mp h11).2]
  have hch: 1 ≤ cosh (S1/l_hi^2) := by
    rw [cosh_eq, exp_neg]; have hp := exp_pos (S1/l_hi^2)
    nlinarith [mul_inv_cancel₀ hp.ne', sq_nonneg (exp (S1/l_hi^2)-1)]
  exact ⟨l_hi, hl_hi1, by linarith⟩

private lemma riccati_delta_neg_lo {c c': ℝ → ℝ} {S1 M M': ℝ}
    (hper: ∀ u, c (u+π) = c u) (hc: Continuous c)
    (hd: ∀ u, HasDerivAt c (c' u) u) (hc': Continuous c')
    (hS1: 0 < S1) (hM_pos: 0 < M) (hM'_nn: 0 ≤ M')
    (hMc: ∀ u ∈ Icc 0 π, |c u| ≤ M) (hMc': ∀ u ∈ Icc 0 π, |c' u| ≤ M')
    (X: ℝ → ℝ → Mat2) (hX0: ∀ l, X l 0 = 1)
    (hXd: ∀ l u i j, HasDerivAt (fun t => X l t i j) ((riccatiMat c l u*X l u) i j) u) :
    ∃ l_lo: ℝ, 0 < l_lo ∧ l_lo < 1 ∧ (X l_lo π).trace-2*cosh (S1/l_lo^2) < 0 := by
  let CB: ℝ := M+M^2+M'+2
  have hCB_pos: 0 < CB := by positivity
  let l_lo: ℝ := min (1/2) (S1/(2*π*CB+2))
  have hlo_pos: 0 < l_lo := lt_min (by norm_num) (div_pos hS1 (by positivity))
  have hlo_lt1: l_lo < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let Gl: ℝ → Mat2 := fun u => !![1, 0; c u/l_lo, l_lo⁻¹]
  let Ginv: ℝ → Mat2 := fun u => !![1, 0; -c u, l_lo]
  let Bl: ℝ → Mat2 := fun u => !![-c u, l_lo-l_lo⁻¹; (c' u-c u^2-1)/l_lo, c u]
  let Yl: ℝ → Mat2 := fun u => Gl u*X l_lo u*Ginv 0
  have hlne: l_lo ≠ 0 := hlo_pos.ne'
  have hY0: Yl 0 = 1 := by
    have hmul: Gl 0*Ginv 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp only [Gl, Ginv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
         rw [Fin.sum_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]; norm_num; try (field_simp [hlne]; try ring))
    simp only [Yl, hX0 l_lo, Matrix.mul_one, hmul]
  have hYd: ∀ u i j, HasDerivAt (fun t => Yl t i j) ((Bl u*Yl u) i j) u := by
    intro u i j
    let Zl: ℝ → Mat2 := fun t => Gl t*X l_lo t
    have hZd: ∀ a b, HasDerivAt (fun t => Zl t a b) ((Bl u*Zl u) a b) u := by
      intro a b
      have h0 := hXd l_lo u 0 b; have h1 := hXd l_lo u 1 b
      simp only [riccatiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      fin_cases a
      · have heq: (fun t => Zl t 0 b) = fun t => X l_lo t 0 b := by
          ext t; dsimp [Zl, Gl]; simp [Matrix.mul_apply, Fin.sum_univ_two]
        change HasDerivAt (fun t => Zl t 0 b) ((Bl u*Zl u) 0 b) u
        rw [heq]; refine h0.congr_deriv ?_
        simp only [Bl, Zl, Gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp; ring
      · have heq: (fun t => Zl t 1 b) =
            fun t => c t*l_lo⁻¹*X l_lo t 0 b+l_lo⁻¹*X l_lo t 1 b := by
          ext t; dsimp [Zl, Gl]; simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
        change HasDerivAt (fun t => Zl t 1 b) ((Bl u*Zl u) 1 b) u
        rw [heq]
        refine ((((hd u).mul_const l_lo⁻¹).mul h0).add (h1.const_mul l_lo⁻¹)).congr_deriv ?_
        simp only [Bl, Zl, Gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp; ring
    have heq: (fun t => Yl t i j) =
        fun t => Zl t i 0*Ginv 0 0 j+Zl t i 1*Ginv 0 1 j := by
      ext t; simp [Yl, Zl, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    refine (((hZd i 0).mul_const _).add ((hZd i 1).mul_const _)).congr_deriv ?_
    simp [Yl, Zl, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hBc: ∀ i j, Continuous fun u => Bl u i j := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [Bl] <;> fun_prop
  have hBb: ∀ u ∈ Icc 0 π, matNorm (Bl u) ≤ CB/l_lo := by
    intro u hu
    have hcu := hMc u hu; have hcu' := hMc' u hu
    have hcu2: c u^2 ≤ M^2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    have h1inv: 1 ≤ l_lo⁻¹ := (one_le_inv₀ hlo_pos).mpr hlo_lt1.le
    refine matNorm_le_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [Bl]
    · have hMCB: M ≤ CB := by dsimp [CB]; nlinarith
      rw [abs_neg, div_eq_mul_inv]
      exact (show |c u| ≤ M*1 by linarith).trans
        (mul_le_mul hMCB h1inv zero_le_one hCB_pos.le)
    · have h2CB: 2 ≤ CB := by dsimp [CB]; nlinarith
      rw [div_eq_mul_inv, abs_of_nonpos (by linarith)]
      exact (show -(l_lo-l_lo⁻¹) ≤ 2*l_lo⁻¹ by linarith).trans
        (mul_le_mul_of_nonneg_right h2CB (by positivity))
    · rw [abs_div, abs_of_pos hlo_pos]
      refine div_le_div_of_nonneg_right ?_ hlo_pos.le
      have t1 := abs_sub_le_add (c' u-c u^2) 1
      have t2 := abs_sub_le_add (c' u) (c u^2)
      rw [abs_one] at t1; rw [abs_of_nonneg (sq_nonneg (c u))] at t2
      dsimp [CB]; linarith
    · have hMCB: M ≤ CB := by dsimp [CB]; nlinarith
      rw [div_eq_mul_inv]
      exact (show |c u| ≤ M*1 by linarith).trans
        (mul_le_mul hMCB h1inv zero_le_one hCB_pos.le)
  have hYb := ode2_bound pi_pos.le (by positivity) hBc hY0 hYd hBb π ⟨pi_pos.le, le_rfl⟩
  have htr_eq: (X l_lo π).trace = (Yl π).trace := by
    have hGp: Gl π = Gl 0 := by have := hper 0; rw [zero_add] at this; simp [Gl, this]
    dsimp [Yl]; rw [hGp, Matrix.trace_mul_comm]
    have hGG: Ginv 0*Gl 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp only [Gl, Ginv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
         rw [Fin.sum_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]; norm_num; try (field_simp [hlne]; try ring))
    rw [← Matrix.mul_assoc, hGG, Matrix.one_mul]
  have htr_le: (X l_lo π).trace ≤ 2*exp (2*π*CB/l_lo) := by
    rw [htr_eq, Matrix.trace_fin_two]
    have h0 := (abs_le_matNorm _ 0 0).trans hYb
    have h1 := (abs_le_matNorm _ 1 1).trans hYb
    rw [show 2*(CB/l_lo)*π = 2*π*CB/l_lo by ring] at h0 h1
    linarith [le_abs_self (Yl π 0 0), le_abs_self (Yl π 1 1)]
  have hcosh_gt: 2*exp (2*π*CB/l_lo) < 2*cosh (S1/l_lo^2) := by
    have h1: exp (S1/l_lo^2) < 2*cosh (S1/l_lo^2) := by
      rw [cosh_eq]; linarith [exp_pos (-(S1/l_lo^2))]
    have h2: 2 ≤ exp 1 := by linarith [add_one_le_exp (1: ℝ)]
    have h3: 2*exp (2*π*CB/l_lo) ≤ exp (2*π*CB/l_lo+1) := by
      rw [exp_add, mul_comm (exp _) (exp 1)]
      exact mul_le_mul_of_nonneg_right h2 (exp_nonneg _)
    have h4: 2*π*CB/l_lo+1 < S1/l_lo^2 := by
      have hdiv: 2*π*CB+2 ≤ S1/l_lo := by
        rw [le_div_iff₀ hlo_pos]
        calc (2*π*CB+2)*l_lo
            ≤ (2*π*CB+2)*(S1/(2*π*CB+2)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = S1 := mul_div_cancel₀ S1 (by positivity)
      have hlt: (2*π*CB+l_lo)/l_lo < S1/l_lo/l_lo :=
        div_lt_div_of_pos_right (by linarith) hlo_pos
      rwa [div_div, ← sq, add_div, div_self hlne] at hlt
    exact lt_of_le_of_lt h3 ((exp_lt_exp.mpr h4).trans h1)
  exact ⟨l_lo, hlo_pos, hlo_lt1, by linarith⟩

private lemma periodic_riccati_exists {c c': ℝ → ℝ} (hper: ∀ u, c (u+π) = c u)
    (hd: ∀ u, HasDerivAt c (c' u) u) (hc': Continuous c')
    (hstrict: ∀ u, c' u < 1+c u^2) (hS1: 0 < ∫ u in (0: ℝ)..π, c u) :
    ∃ (ls: ℝ) (q q': ℝ → ℝ), 0 < ls ∧ (∀ u, q (u+π) = q u) ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧
      (∫ u in (0: ℝ)..π, q u = 0) ∧ (∀ u, q u < c u) ∧
      (∀ u, q' u = 1+q u^2-(c u-q u)^2/ls^2) := by
  have hc: Continuous c := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  let S1: ℝ := ∫ u in (0: ℝ)..π, c u
  have hper_fn: Function.Periodic c π := hper
  obtain ⟨um, -, hum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pi_pos.le)
    hc.abs.continuousOn
  obtain ⟨um', -, hum'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pi_pos.le)
    hc'.abs.continuousOn
  let M: ℝ := |c um| + 1
  let M': ℝ := |c' um'| + 1
  have hM_pos: 0 < M := by positivity
  have hMc: ∀ u ∈ Icc 0 π, |c u| ≤ M := fun u hu => (hum hu).trans (by dsimp [M]; linarith)
  have hMc': ∀ u ∈ Icc 0 π, |c' u| ≤ M' := fun u hu => (hum' hu).trans (by dsimp [M']; linarith)
  have hq_lt_c: ∀ (ls: ℝ) (q q': ℝ → ℝ), 0 < ls → (∀ u, q (u+π) = q u) →
      (∀ u, HasDerivAt q (q' u) u) → (∫ u in (0: ℝ)..π, q u = 0) →
      (∀ u, q' u = 1+q u^2-(c u-q u)^2/ls^2) → ∀ u, q u < c u := by
    intro ls q q' _ hqp hqd hq0 hqode
    let g: ℝ → ℝ := fun u => c u-q u
    have hgc: Continuous g :=
      hc.sub (continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt)
    have hgd: ∀ u, HasDerivAt g (c' u-q' u) u := fun u => (hd u).sub (hqd u)
    have hgp: ∀ u, g (u+π) = g u := fun u => by simp [g, hper u, hqp u]
    have hg_root_neg: ∀ u, g u = 0 → c' u-q' u < 0 := by
      intro u hu
      have hcu: q u = c u := by dsimp [g] at hu; linarith
      rw [hqode u, hcu, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
      linarith [hstrict u]
    have hpos_ex: ∃ u1 ∈ Icc 0 π, 0 < g u1 := by
      by_contra h; have hle: ∀ u ∈ Icc 0 π, g u ≤ 0 := fun u hu => not_lt.mp (h ⟨u, hu, ·⟩)
      have hint: ∫ u in (0: ℝ)..π, g u ≤ 0 := by
        rw [intervalIntegral.integral_of_le pi_pos.le]
        exact setIntegral_nonpos measurableSet_Ioc fun u hu => hle u ⟨hu.1.le, hu.2⟩
      have heq: ∫ u in (0: ℝ)..π, g u = S1 := by
        dsimp [g]; rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 π)
          ((continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt).intervalIntegrable 0 π),
          hq0, sub_zero]
      linarith
    obtain ⟨u1, hu1, hgu1⟩ := hpos_ex
    by_contra h; obtain ⟨u0, hu0'⟩ := not_forall.mp h
    have hu0: g u0 ≤ 0 := sub_nonpos.mpr (not_lt.mp hu0')
    have hgp_z: ∀ (k: ℤ) u, g (u+k*π) = g u := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro u
        rw [show u+((k: ℤ)+1: ℤ)*π = u+(k: ℤ)*π+π by push_cast; ring, hgp, ih]
      | pred k ih =>
        intro u
        have h1 := hgp (u+(-(k: ℤ)-1: ℤ)*π)
        rw [show u+(-(k: ℤ)-1: ℤ)*π+π = u+(-(k: ℤ): ℤ)*π by push_cast; ring] at h1
        rw [← h1, ih]
    let k0: ℤ := -⌊u0/π⌋
    let v0: ℝ := u0+k0*π
    have hv0_hi: v0 ≤ π := by
      have := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (u0/π))
      dsimp [v0, k0]; push_cast; linarith
    have hgv0: g v0 ≤ 0 := by dsimp [v0]; rw [hgp_z]; dsimp [g]; linarith
    let v1: ℝ := if v0 ≤ u1 then u1 else u1+π
    have hv01: v0 ≤ v1 := by
      dsimp [v1]; split_ifs with h
      · exact h
      · linarith [hu1.1]
    have hgv1: 0 < g v1 := by
      dsimp [v1]; split_ifs
      · exact hgu1
      · rwa [hgp]
    let S: Set ℝ := {s ∈ Icc v0 v1 | g s ≤ 0}
    have hSne: S.Nonempty := ⟨v0, ⟨le_rfl, hv01⟩, hgv0⟩
    have hSbdd: BddAbove S := ⟨v1, fun s hs => hs.1.2⟩
    let r: ℝ := sSup S
    have hrS: r ∈ S := (isClosed_Icc.inter (isClosed_le hgc continuous_const)).csSup_mem hSne hSbdd
    have hrv1: r < v1 := lt_of_le_of_ne hrS.1.2 fun he => by rw [he] at hrS; linarith [hrS.2]
    have hgr0: g r = 0 := by
      refine le_antisymm hrS.2 ?_
      by_contra h; have hneg := not_le.mp h
      obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp
        (hgc.continuousAt.eventually (gt_mem_nhds hneg))
      let s': ℝ := min v1 (r+δ/2)
      have hs'S: s' ∈ S := ⟨⟨hrS.1.1.trans (le_min hrv1.le (by linarith)), min_le_left _ _⟩,
        (hδs (by
          rw [dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_min hrv1.le (by linarith)))]
          linarith [min_le_right v1 (r+δ/2)])).le⟩
      linarith [le_csSup hSbdd hs'S, lt_min hrv1 (show r < r+δ/2 by linarith)]
    have hpos_right: ∀ s ∈ Ioc r v1, 0 < g s := fun s hs => by
      by_contra h; exact hs.1.not_ge (le_csSup hSbdd ⟨⟨hrS.1.1.trans hs.1.le, hs.2⟩, not_lt.mp h⟩)
    have hderiv_nn: 0 ≤ c' r-q' r := by
      let sn: ℕ → ℝ := fun n => r+(v1-r)/((n: ℝ)+2)
      have hsn_gt: ∀ n, r < sn n := fun n =>
        lt_add_of_pos_right r (div_pos (sub_pos.mpr hrv1) (by positivity))
      have hsn_le: ∀ n, sn n ≤ v1 := fun n => by
        dsimp [sn]
        linarith [div_le_self (sub_pos.mpr hrv1).le
          (show (1: ℝ) ≤ (n: ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
      have hsn_t: Tendsto sn atTop (𝓝[{r}ᶜ] r) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => (hsn_gt n).ne')
        have h0: Tendsto (fun n: ℕ => (v1-r)*((n: ℝ)+2)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (v1-r)
        simpa [sn, div_eq_mul_inv] using h0.const_add r
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hgd r)).comp hsn_t)
        (Eventually.of_forall fun n => ?_)
      change 0 ≤ slope g r (sn n)
      rw [slope_def_field, hgr0, sub_zero]
      exact div_nonneg (hpos_right (sn n) ⟨hsn_gt n, hsn_le n⟩).le (sub_pos.mpr (hsn_gt n)).le
    linarith [hg_root_neg r hgr0]
  have hAcont: ∀ l: ℝ, ∀ i j, Continuous fun u => riccatiMat c l u i j := by
    intro l i j; fin_cases i <;> fin_cases j <;> dsimp [riccatiMat] <;> fun_prop
  have hAtr: ∀ l u, (riccatiMat c l u).trace = 0 := fun l u => by
    simp [riccatiMat, Matrix.trace_fin_two]; ring
  have hex: ∀ l: ℝ, ∃ X: ℝ → Mat2, X 0 = 1 ∧
      (∀ u i j, HasDerivAt (fun t => X t i j) ((riccatiMat c l u*X u) i j) u) ∧
      ∀ u, (X u).det = 1 := fun l => linear_ode_2x2 _ (hAcont l) (hAtr l)
  choose X hX0 hXd hXdet using hex
  have hXfloq: ∀ l u, X l (u+π) = X l u*X l π := fun l u =>
    ode2_floquet (hAcont l) (fun t => by simp [riccatiMat, hper t]) (hX0 l) (hXd l) (hXdet l π) u
  have hA_bound: ∀ {a: ℝ}, 0 < a → ∀ l: ℝ, a ≤ l → ∀ u ∈ Icc 0 π,
      matNorm (riccatiMat c l u) ≤ (M^2+M+1)/a^2+1 := by
    intro a ha l hl u hu
    have hinv: (l^2)⁻¹ ≤ (a^2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ha) (sq_le_sq' (by linarith) hl)
    have hcu: |c u| ≤ M := hMc u hu
    have hcu2: c u^2 ≤ M^2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    refine matNorm_le_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [riccatiMat]
    · rw [div_eq_mul_inv, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg l))]
      refine (mul_le_mul hcu hinv (inv_nonneg.mpr (sq_nonneg l)) hM_pos.le).trans ?_
      rw [← div_eq_mul_inv]
      linarith [div_le_div_of_nonneg_right (show M ≤ M^2+M+1 by nlinarith)
        (sq_pos_of_pos ha).le]
    · have h0: |1-(l^2)⁻¹| ≤ 1+(a^2)⁻¹ := by
        refine (abs_sub_le_add 1 ((l^2)⁻¹)).trans ?_
        rw [abs_one, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg l))]
        exact add_le_add_right hinv 1
      refine h0.trans ?_
      have: (a^2)⁻¹ ≤ (M^2+M+1)/a^2 := by
        rw [show (a^2)⁻¹ = 1/a^2 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_pos_of_pos ha).le
      linarith
    · have h0: |c u^2/l^2-1| ≤ c u^2*(l^2)⁻¹+1 :=
        (abs_sub_le_add _ _).trans (by
          rw [abs_one, div_eq_mul_inv,
            abs_of_nonneg (mul_nonneg (sq_nonneg (c u)) (inv_nonneg.mpr (sq_nonneg l)))])
      have h1: c u^2*(l^2)⁻¹ ≤ M^2*(a^2)⁻¹ :=
        mul_le_mul hcu2 hinv (by positivity) (sq_nonneg M)
      have h2: M^2*(a^2)⁻¹ ≤ (M^2+M+1)/a^2 := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos ha).le
      linarith
    · rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg l))]
      refine (mul_le_mul hcu hinv (inv_nonneg.mpr (sq_nonneg l)) hM_pos.le).trans ?_
      rw [← div_eq_mul_inv]
      linarith [div_le_div_of_nonneg_right (show M ≤ M^2+M+1 by nlinarith)
        (sq_pos_of_pos ha).le]
  have hX_lip: ∀ {a: ℝ}, 0 < a → ∃ C0: ℝ, 0 ≤ C0 ∧
      ∀ l1 l2: ℝ, a ≤ l1 → a ≤ l2 → ∀ u ∈ Icc 0 π,
        matNorm (X l1 u-X l2 u) ≤ C0 * |(l1^2)⁻¹-(l2^2)⁻¹| := by
    intro a ha
    let L: ℝ := (M^2+M+1)/a^2+1
    let Km: ℝ := M^2+M+1
    refine ⟨2*π*Km*exp (4*L*π), by positivity, fun l1 l2 hl1 hl2 u hu => ?_⟩
    have hdiff_A: ∀ t ∈ Icc 0 π,
        matNorm (riccatiMat c l1 t-riccatiMat c l2 t) ≤ Km * |(l1^2)⁻¹-(l2^2)⁻¹| := by
      intro t ht
      have hct := hMc t ht
      have hct2: c t^2 ≤ M^2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
      refine matNorm_le_iff.mpr fun i j => ?_
      fin_cases i <;> fin_cases j <;> dsimp [riccatiMat]
      · rw [show -c t/l1^2 - -c t/l2^2 = -c t*((l1^2)⁻¹-(l2^2)⁻¹) by ring,
          abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (hct.trans (by dsimp [Km]; nlinarith)) (abs_nonneg _)
      · rw [show 1-(l1^2)⁻¹-(1-(l2^2)⁻¹) = -((l1^2)⁻¹-(l2^2)⁻¹) by ring, abs_neg]
        exact le_mul_of_one_le_left (abs_nonneg _) (by dsimp [Km]; nlinarith)
      · rw [show c t^2/l1^2-1-(c t^2/l2^2-1) =
            c t^2*((l1^2)⁻¹-(l2^2)⁻¹) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hct2.trans (by dsimp [Km]; linarith)) (abs_nonneg _)
      · rw [show c t/l1^2-c t/l2^2 = c t*((l1^2)⁻¹-(l2^2)⁻¹) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (hct.trans (by dsimp [Km]; nlinarith)) (abs_nonneg _)
    have hd' := ode2_diff pi_pos.le (by positivity) (by positivity) (hAcont l1) (hAcont l2)
      (hX0 l1) (hX0 l2) (hXd l1) (hXd l2) (hA_bound ha l1 hl1) (hA_bound ha l2 hl2) hdiff_A u hu
    refine hd'.trans ?_
    have hexp: exp (2*L*π)*exp (2*L*u) ≤ exp (4*L*π) := by
      rw [← exp_add]
      have hL0: 0 ≤ L := by dsimp [L]; positivity
      exact exp_le_exp.mpr (by nlinarith [hu.2])
    have hnn: 0 ≤ 2*π*Km * |(l1^2)⁻¹-(l2^2)⁻¹| := by positivity
    calc 2*π*(Km * |(l1^2)⁻¹-(l2^2)⁻¹|)*exp (2*L*π)*exp (2*L*u)
        = 2*π*Km * |(l1^2)⁻¹-(l2^2)⁻¹| *
            (exp (2*L*π)*exp (2*L*u)) := by ring
      _ ≤ 2*π*Km * |(l1^2)⁻¹-(l2^2)⁻¹| * exp (4*L*π) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = 2*π*Km*exp (4*L*π) * |(l1^2)⁻¹-(l2^2)⁻¹| := by ring
  have hX_joint: ∀ i j, ContinuousOn (fun p: ℝ×ℝ => X p.1 p.2 i j) (Ioi 0 ×ˢ Icc 0 π) := by
    intro i j ⟨l0, u0⟩ ⟨hl0, _⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hl0': 0 < l0 := hl0
    obtain ⟨C0, hC0, hlip⟩ := hX_lip (half_pos hl0')
    have hinv_c: ContinuousAt (fun l: ℝ => (l^2)⁻¹) l0 :=
      ContinuousAt.inv₀ (continuous_pow 2).continuousAt (pow_ne_zero 2 hl0'.ne')
    obtain ⟨δ1, hδ1, hδ1s⟩ := Metric.continuousAt_iff.mp hinv_c (ε/(2*(C0+1)))
      (div_pos hε (by positivity))
    obtain ⟨δ2, hδ2, hδ2s⟩ := Metric.continuousAt_iff.mp (hXd l0 u0 i j).continuousAt
      (ε/2) (half_pos hε)
    refine ⟨min (l0/2) (min δ1 δ2), lt_min (half_pos hl0') (lt_min hδ1 hδ2), ?_⟩
    rintro ⟨l, u⟩ ⟨_, hu⟩ hdist
    rw [Prod.dist_eq] at hdist
    have hdl: |l-l0| < min (l0/2) (min δ1 δ2) := (le_max_left _ _).trans_lt hdist
    have hdu: |u-u0| < min (l0/2) (min δ1 δ2) := (le_max_right _ _).trans_lt hdist
    have hla: l0/2 ≤ l := by
      have := (abs_lt.mp (hdl.trans_le (min_le_left _ _))).1; linarith
    have h1: |X l u i j-X l0 u i j| < ε/2 := by
      have hb := (abs_le_matNorm _ i j).trans (hlip l l0 hla (by linarith) u hu)
      have hi: |(l^2)⁻¹-(l0^2)⁻¹| < ε/(2*(C0+1)) :=
        hδ1s (hdl.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      calc |X l u i j-X l0 u i j| ≤ C0 * |(l^2)⁻¹-(l0^2)⁻¹| := hb
        _ ≤ C0*(ε/(2*(C0+1))) := mul_le_mul_of_nonneg_left hi.le hC0
        _ < (C0+1)*(ε/(2*(C0+1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε/2 := by field_simp
    have h2: |X l0 u i j-X l0 u0 i j| < ε/2 :=
      hδ2s (hdu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [dist_eq]
    linarith [abs_sub_le (X l u i j) (X l0 u i j) (X l0 u0 i j)]
  let Delta: ℝ → ℝ := fun l => (X l π).trace-2*cosh (S1/l^2)
  have hDelta_cont: ContinuousOn Delta (Ioi 0) := by
    have htr_c: ContinuousOn (fun l: ℝ => (X l π).trace) (Ioi 0) := by
      simp only [Matrix.trace_fin_two]
      have hsub: ∀ l ∈ Ioi (0: ℝ), (l, π) ∈ Ioi (0: ℝ) ×ˢ Icc 0 π :=
        fun _ hl => ⟨hl, ⟨pi_pos.le, le_rfl⟩⟩
      exact ((hX_joint 0 0).comp (continuousOn_id.prodMk continuousOn_const) hsub).add
        ((hX_joint 1 1).comp (continuousOn_id.prodMk continuousOn_const) hsub)
    refine htr_c.sub (continuousOn_const.mul (continuous_cosh.comp_continuousOn ?_))
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      fun l (hl: 0 < l) => pow_ne_zero 2 hl.ne'

  let Cu: ℝ → ℝ := fun u => ∫ t in (0: ℝ)..u, c t
  let Eu: ℝ → ℝ := fun u => exp (Cu u)
  let Ju: ℝ → ℝ := fun u => ∫ t in (0: ℝ)..u, exp (-2*Cu t)*(c t^2-1)
  have hCud: ∀ u, HasDerivAt Cu (c u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt
  have hCuc: Continuous Cu := continuous_iff_continuousAt.mpr fun u => (hCud u).continuousAt
  have hJud: ∀ u, HasDerivAt Ju (exp (-2*Cu u)*(c u^2-1)) u := fun u => by
    have hg: Continuous fun t => exp (-2*Cu t)*(c t^2-1) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt
  have hX1: ∀ u, X 1 u = !![(Eu u)⁻¹, 0; Eu u*Ju u, Eu u] := by
    let Y1: ℝ → Mat2 := fun u => !![(Eu u)⁻¹, 0; Eu u*Ju u, Eu u]
    have hY10: Y1 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y1, Eu, Cu, Ju]
    have hY1d: ∀ u i j, HasDerivAt (fun t => Y1 t i j) ((riccatiMat c 1 u*Y1 u) i j) u := by
      intro u i j
      have hEd: HasDerivAt Eu (Eu u*c u) u := (hCud u).exp
      fin_cases i <;> fin_cases j <;>
        (dsimp [Y1, riccatiMat]; simp only [Matrix.mul_apply, Fin.sum_univ_two];
         dsimp [Y1, riccatiMat])
      · exact (hEd.inv (exp_ne_zero _)).congr_deriv (by field_simp; ring)
      · simpa using hasDerivAt_const u (0: ℝ)
      · refine (hEd.mul (hJud u)).congr_deriv ?_
        have he2: Eu u*exp (-2*Cu u) = (Eu u)⁻¹ := by
          dsimp [Eu]; rw [← exp_add, ← exp_neg]; congr 1; ring
        calc Eu u*c u*Ju u+Eu u*(exp (-2*Cu u)*(c u^2-1))
            = c u*(Eu u*Ju u)+(c u^2-1)*(Eu u*exp (-2*Cu u)) := by ring
          _ = (c u^2/1^2-1)*(Eu u)⁻¹+c u/1^2*(Eu u*Ju u) := by rw [he2]; ring
      · exact hEd.congr_deriv (by ring)
    exact ode2_unique (hAcont 1) (hX0 1) hY10 (hXd 1) hY1d
  have hden_pos: 0 < 1-exp (-2*S1) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  let q1: ℝ → ℝ := fun u => Eu u^2*(Ju π/(1-exp (-2*S1))-Ju u)
  let q1': ℝ → ℝ := fun u => 2*c u*q1 u+(1-c u^2)
  have hq1d: ∀ u, HasDerivAt q1 (q1' u) u := fun u => by
    have hE2: HasDerivAt (fun t => Eu t^2) (2*c u*Eu u^2) u :=
      ((hCud u).exp.pow 2).congr_deriv (by ring)
    have hsub: HasDerivAt (fun t => Ju π/(1-exp (-2*S1))-Ju t)
        (-(exp (-2*Cu u)*(c u^2-1))) u := by
      simpa using (hJud u).const_sub (Ju π/(1-exp (-2*S1)))
    refine (hE2.mul hsub).congr_deriv ?_
    have he: Eu u^2*exp (-2*Cu u) = 1 := by
      dsimp [Eu]; rw [← exp_nat_mul, ← exp_add]
      convert exp_zero using 2; push_cast; ring
    dsimp [q1', q1]; linear_combination -(c u^2-1)*he
  have hq1_per: ∀ u, q1 (u+π) = q1 u := by
    clear hper_fn hCud hCuc hJud; intro u
    have hCu_p: ∀ t, Cu (t+π) = Cu t+S1 := fun t => by
      dsimp [Cu, S1]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
        (hc.intervalIntegrable t (t+π))]
      congr 1; exact periodic_pi_integral hper (fun a b => hc.intervalIntegrable a b) t
    have hJu_p: Ju (u+π) = Ju π+exp (-2*S1)*Ju u := by
      have hg: Continuous fun t => exp (-2*Cu t)*(c t^2-1) := by fun_prop
      dsimp [Ju]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 π)
        (hg.intervalIntegrable π (u+π))]
      have hshift: ∫ t in π..(u+π), exp (-2*Cu t)*(c t^2-1) =
          exp (-2*S1)*∫ t in (0: ℝ)..u, exp (-2*Cu t)*(c t^2-1) := by
        have h1 := intervalIntegral.integral_comp_add_right
          (fun t => exp (-2*Cu t)*(c t^2-1)) π (a := 0) (b := u)
        rw [zero_add] at h1; rw [← h1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hCu_p t, hper t, show -2*(Cu t+S1) = -2*S1+-2*Cu t by ring, exp_add]
        ring
      rw [hshift]
    have hEu_p: Eu (u+π)^2 = Eu u^2*exp (2*S1) := by
      dsimp [Eu]; rw [hCu_p u, exp_add, mul_pow, sq (exp S1), ← exp_add, two_mul]
    have hd0: 1-exp (-2*S1) ≠ 0 := hden_pos.ne'
    have hexp1: exp (2*S1)*exp (-2*S1) = 1 := by rw [← exp_add]; simp
    dsimp [q1]; rw [hEu_p, hJu_p]
    have hsub_eq: Ju π/(1-exp (-2*S1))-(Ju π+exp (-2*S1)*Ju u) =
        exp (-2*S1)*(Ju π/(1-exp (-2*S1))-Ju u) := by
      generalize he: exp (-2*S1) = e
      have hd0': 1-e ≠ 0 := he ▸ hd0
      field_simp [hd0']; ring
    rw [hsub_eq]
    linear_combination (Eu u^2*(Ju π/(1-exp (-2*S1))-Ju u))*hexp1
  have hq1_ode: ∀ u, q1' u = 1+q1 u^2-(c u-q1 u)^2/1^2 := fun u => by
    dsimp [q1']; ring
  have hq1c: Continuous q1 := continuous_iff_continuousAt.mpr fun u => (hq1d u).continuousAt
  by_cases hq1_int: ∫ u in (0: ℝ)..π, q1 u = 0
  · exact ⟨1, q1, q1', zero_lt_one, hq1_per, hq1d, by dsimp [q1']; fun_prop,
      hq1_int, hq_lt_c 1 q1 q1' zero_lt_one hq1_per hq1d hq1_int hq1_ode, hq1_ode⟩
  clear hq1d hq1_per hq1_ode; have hDelta1: Delta 1 = 0 := by
    dsimp [Delta]; rw [hX1 π]
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one,
      div_one, one_pow, Eu, Cu, cosh_eq]
    change (exp S1)⁻¹+exp S1-_ = 0
    rw [exp_neg]; ring
  have hDelta_deriv: HasDerivAt Delta (4*sinh S1*∫ u in (0: ℝ)..π, q1 u) 1 := by
    let Km: ℝ → Mat2 := fun u => !![-c u, -1; c u^2, c u]
    let φ: ℝ → ℝ := fun l =>
      ∫ u in (0: ℝ)..π, (X 1 π*(adj2 (X 1 u)*Km u*X l u)).trace
    have htr_diff: ∀ l: ℝ, 0 < l → (X l π).trace-(X 1 π).trace = ((l^2)⁻¹-1)*φ l := by
      intro l _
      have hduh: adj2 (X 1 π)*X l π-1 = Matrix.of fun i j =>
          ∫ u in (0: ℝ)..π,
            (adj2 (X 1 u)*(riccatiMat c l u-riccatiMat c 1 u)*X l u) i j := by
        ext i j; exact ode2_duhamel (hAcont l) (hAcont 1) (hAtr 1) (hX0 l) (hX0 1)
          (hXd l) (hXd 1) (hXdet 1) i j
      have hA_eq: ∀ u, riccatiMat c l u-riccatiMat c 1 u = ((l^2)⁻¹-1)•Km u := fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [riccatiMat, Km] <;> ring
      have hXl: X l π-X 1 π = X 1 π*(adj2 (X 1 π)*X l π-1) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          mul_adj2_eq_one (hXdet 1 π), Matrix.one_mul]
      have hXc1: ∀ a b, Continuous fun u => X 1 u a b := fun a b =>
        continuous_iff_continuousAt.mpr fun u => (hXd 1 u a b).continuousAt
      have hXcl: ∀ a b, Continuous fun u => X l u a b := fun a b =>
        continuous_iff_continuousAt.mpr fun u => (hXd l u a b).continuousAt
      have hg_int: ∀ a b, IntervalIntegrable
          (fun u => (adj2 (X 1 u)*Km u*X l u) a b) volume 0 π := fun a b =>
        (by
          simp only [adj2, Km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop :
          Continuous fun u => (adj2 (X 1 u)*Km u*X l u) a b).intervalIntegrable 0 π
      have hentry: ∀ i j, (adj2 (X 1 π)*X l π-1) i j =
          ((l^2)⁻¹-1)*∫ u in (0: ℝ)..π, (adj2 (X 1 u)*Km u*X l u) i j := by
        intro i j
        have := congr_arg (fun M: Mat2 => M i j) hduh
        simp only [Matrix.of_apply, hA_eq] at this
        rw [this, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ => by
          simp
      rw [show (X l π).trace-(X 1 π).trace = (X l π-X 1 π).trace by
        simp [Matrix.trace_fin_two], hXl, Matrix.trace_fin_two,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hentry 0 0, hentry 1 0, hentry 0 1, hentry 1 1]
      dsimp [φ]
      have h1 := ((hg_int 0 0).const_mul (X 1 π 0 0)).add ((hg_int 1 0).const_mul (X 1 π 0 1))
      have h2 := ((hg_int 0 1).const_mul (X 1 π 1 0)).add ((hg_int 1 1).const_mul (X 1 π 1 1))
      have hsum := intervalIntegral.integral_add h1 h2
      rw [intervalIntegral.integral_add ((hg_int 0 0).const_mul _) ((hg_int 1 0).const_mul _),
        intervalIntegral.integral_add ((hg_int 0 1).const_mul _) ((hg_int 1 1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsum
      have hφeq: (∫ u in (0: ℝ)..π,
          (X 1 π 0 0*(adj2 (X 1 u)*Km u*X l u) 0 0 +
           X 1 π 0 1*(adj2 (X 1 u)*Km u*X l u) 1 0 +
           (X 1 π 1 0*(adj2 (X 1 u)*Km u*X l u) 0 1 +
            X 1 π 1 1*(adj2 (X 1 u)*Km u*X l u) 1 1))) =
          ∫ u in (0: ℝ)..π, (X 1 π*(adj2 (X 1 u)*Km u*X l u)).trace :=
        intervalIntegral.integral_congr fun u _ => by
          simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hφeq, hsum]; ring
    have hφ_cont: ContinuousAt φ 1 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let W: ℝ → Mat2 := fun u => X 1 π*(adj2 (X 1 u)*Km u)
      have hXc1: ∀ a b, Continuous fun u => X 1 u a b := fun a b =>
        continuous_iff_continuousAt.mpr fun u => (hXd 1 u a b).continuousAt
      have hWc: Continuous fun u => matNorm (W u) := by
        have he: ∀ a b, Continuous fun u => W u a b := fun a b => by
          simp only [W, adj2, Km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
        exact ((he 0 0).abs.max (he 0 1).abs).max ((he 1 0).abs.max (he 1 1).abs)
      obtain ⟨uw, -, huw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pi_pos.le)
        hWc.continuousOn
      let Bw: ℝ := matNorm (W uw)+1
      have hBw: 0 < Bw := by have := matNorm_nonneg (W uw); positivity
      obtain ⟨C0, hC0, hlip⟩ := hX_lip one_half_pos
      have hinv_c: ContinuousAt (fun l: ℝ => (l^2)⁻¹) 1 :=
        ContinuousAt.inv₀ (continuous_pow 2).continuousAt (by norm_num)
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hinv_c
        (ε/(4*π*Bw*(C0+1))) (div_pos hε (by positivity))
      refine ⟨min (1/2) δ, lt_min (by norm_num) hδ, fun l hl => ?_⟩
      have hl2: (1: ℝ)/2 ≤ l := by
        have := (abs_lt.mp ((show |l-1| < _ from hl).trans_le (min_le_left _ _))).1; linarith
      have hi: |(l^2)⁻¹-1| < ε/(4*π*Bw*(C0+1)) := by
        simpa [dist_eq] using hδs (lt_of_lt_of_le hl (min_le_right _ _))
      have hint_l: ∀ r: ℝ, IntervalIntegrable (fun u => (W u*X r u).trace) volume 0 π := by
        intro r
        have hXcr: ∀ a b, Continuous fun u => X r u a b := fun a b =>
          continuous_iff_continuousAt.mpr fun u => (hXd r u a b).continuousAt
        exact (by
          simp only [W, adj2, Km, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
              fun_prop :
          Continuous fun u => (W u*X r u).trace).intervalIntegrable 0 π
      have hφsub: φ l-φ 1 = ∫ u in (0: ℝ)..π, (W u*(X l u-X 1 u)).trace := by
        have h1: φ l = ∫ u in (0: ℝ)..π, (W u*X l u).trace :=
          intervalIntegral.integral_congr fun u _ => by simp [W, Matrix.mul_assoc]
        have h2: φ 1 = ∫ u in (0: ℝ)..π, (W u*X 1 u).trace :=
          intervalIntegral.integral_congr fun u _ => by simp [W, Matrix.mul_assoc]
        rw [h1, h2, ← intervalIntegral.integral_sub (hint_l l) (hint_l 1)]
        exact intervalIntegral.integral_congr fun u _ => by
          simp [Matrix.mul_sub, Matrix.trace_fin_two]
      rw [dist_eq, hφsub]
      have hle: |∫ u in (0: ℝ)..π, (W u*(X l u-X 1 u)).trace| ≤
          (4*Bw*(C0 * |(l^2)⁻¹-1|)) * |π-0| := by
        rw [← norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [norm_eq_abs]
        rw [uIoc_of_le pi_pos.le] at hu
        have hu': u ∈ Icc 0 π := ⟨hu.1.le, hu.2⟩
        have hWu: matNorm (W u) ≤ Bw := (huw hu').trans (by dsimp [Bw]; linarith)
        have hXu: matNorm (X l u-X 1 u) ≤ C0 * |(l^2)⁻¹-1| := by
          simpa using hlip l 1 hl2 (by norm_num) u hu'
        have h00 := abs_mul_entry_le (W u) (X l u-X 1 u) 0 0
        have h11 := abs_mul_entry_le (W u) (X l u-X 1 u) 1 1
        have hmn := matNorm_nonneg (X l u-X 1 u)
        have htr_le: |(W u*(X l u-X 1 u)).trace| ≤
            |(W u*(X l u-X 1 u)) 0 0| + |(W u*(X l u-X 1 u)) 1 1| := by
          rw [Matrix.trace_fin_two]; exact abs_add_le _ _
        nlinarith
      rw [sub_zero, abs_of_pos pi_pos] at hle
      refine lt_of_le_of_lt hle ?_
      calc 4*Bw*(C0 * |(l^2)⁻¹-1|)*π
          ≤ 4*π*Bw*(C0+1) * |(l^2)⁻¹-1| := by
            have: 0 ≤ 4*π*Bw * |(l^2)⁻¹-1| := by positivity
            nlinarith
        _ < 4*π*Bw*(C0+1)*(ε/(4*π*Bw*(C0+1))) :=
            mul_lt_mul_of_pos_left hi (by positivity)
        _ = ε := by field_simp
    have hinv_d: HasDerivAt (fun l: ℝ => (l^2)⁻¹) (-2) 1 :=
      ((hasDerivAt_pow 2 (1: ℝ)).inv (by norm_num)).congr_deriv (by norm_num)
    have htr_d: HasDerivAt (fun l: ℝ => (X l π).trace) (-2*φ 1) 1 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine ((hasDerivAt_iff_tendsto_slope.mp hinv_d).mul
        (hφ_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one: (0: ℝ) < 1))] with l _ hl0
      simp only [slope_def_field, one_pow, inv_one, htr_diff l hl0]; ring
    have hcosh_d: HasDerivAt (fun l: ℝ => 2*cosh (S1/l^2))
        (-4*sinh S1*S1) 1 := by
      have h1: HasDerivAt (fun l: ℝ => S1*(l^2)⁻¹) (-2*S1) 1 :=
        (hinv_d.const_mul S1).congr_deriv (by ring)
      have h1': HasDerivAt (fun l: ℝ => S1/l^2) (-2*S1) 1 := by
        simpa only [div_eq_mul_inv] using h1
      have h2: HasDerivAt (fun l: ℝ => cosh (S1/l^2)) (sinh S1*(-2*S1)) 1 := by
        have hc := HasDerivAt.comp (1: ℝ) (hasDerivAt_cosh_real (S1/(1: ℝ)^2)) h1'
        simpa only [Function.comp_def, one_pow, div_one] using hc
      exact (h2.const_mul 2).congr_deriv (by ring)
    have hφ1_val: -2*φ 1 = -4*sinh S1*S1 +
        4*sinh S1*∫ u in (0: ℝ)..π, q1 u := by
      have hint_eq: ∀ u: ℝ, -2*(X 1 π*(adj2 (X 1 u)*Km u*X 1 u)).trace =
          -4*sinh S1*c u+4*sinh S1*q1 u := by
        intro u; rw [hX1 π, hX1 u]
        have heu: Eu u ≠ 0 := exp_ne_zero _
        have he1: Eu π = exp S1 := rfl
        have he1_ne: exp S1 ≠ 0 := exp_ne_zero _
        have htr_v: (!![(Eu π)⁻¹, (0: ℝ); Eu π*Ju π, Eu π] *
            (adj2 !![(Eu u)⁻¹, (0: ℝ); Eu u*Ju u, Eu u]*Km u *
              !![(Eu u)⁻¹, (0: ℝ); Eu u*Ju u, Eu u])).trace =
            (Eu π)⁻¹*(-c u-Eu u^2*Ju u) +
              Eu π*(-Eu u^2*Ju π+Eu u^2*Ju u+c u) := by
          simp [adj2, Km, Matrix.trace_fin_two]
          field_simp; ring
        rw [htr_v]
        have hsinh4: 4*sinh S1 = 2*(exp S1-(exp S1)⁻¹) := by
          rw [sinh_eq, exp_neg]; ring
        have hden_eq: 1-exp (-2*S1) = (exp S1^2-1)/exp S1^2 := by
          have: exp (-2*S1) = (exp S1^2)⁻¹ := by
            rw [sq, ← exp_add, ← exp_neg]; congr 1; ring
          rw [this]; field_simp [he1_ne]
        have hden2: exp S1^2-1 ≠ 0 := by
          have: 1 < exp S1 := one_lt_exp_iff.mpr hS1
          nlinarith
        dsimp only [q1]
        rw [he1, hden_eq, show -4*sinh S1 = -(4*sinh S1) by ring, hsinh4]
        generalize he: exp S1 = e
        have he0: e ≠ 0 := he ▸ he1_ne
        have he2: e^2-1 ≠ 0 := he ▸ hden2
        field_simp [he0, he2]; ring
      dsimp [φ]
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_congr fun u _ => hint_eq u,
        intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable 0 π)
          ((hq1c.const_mul _).intervalIntegrable 0 π),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact (htr_d.sub hcosh_d).congr_deriv (by rw [hφ1_val]; ring)
  clear hAtr hq1c; have hex_hi: ∃ l_hi: ℝ, 1 < l_hi ∧ Delta l_hi < 0 :=
    riccati_delta_neg_hi hM_pos hMc hAcont X hX0 hXd (hA_bound zero_lt_one)
  clear hAcont hA_bound; have hex_lo: ∃ l_lo: ℝ, 0 < l_lo ∧ l_lo < 1 ∧ Delta l_lo < 0 :=
    riccati_delta_neg_lo hper hc hd hc' hS1 hM_pos (by positivity) hMc hMc' X hX0 hXd

  have hex_root: ∃ (ls a b: ℝ), 0 < a ∧ ls ≠ 1 ∧ 1 ∈ Icc a b ∧ ls ∈ Icc a b ∧
      Delta ls = 0 ∧ ∀ l ∈ Icc a b, 0 ≤ Delta l := by
    have hsinh_pos: 0 < 4*sinh S1 := by have := sinh_pos_real hS1; positivity
    rcases lt_or_gt_of_ne hq1_int with hneg | hpos
    · obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp hDelta_deriv).eventually
          (gt_mem_nhds (mul_neg_of_pos_of_neg hsinh_pos hneg)))
      obtain ⟨l_lo, hlo0, hlo1, hDlo⟩ := hex_lo
      let S: Set ℝ := {l ∈ Ioo 0 1 | Delta l < 0}
      have hSne: S.Nonempty := ⟨l_lo, ⟨hlo0, hlo1⟩, hDlo⟩
      let r0: ℝ := 1-min (1/2) (δ/2)
      have hr0_lt1: r0 < 1 := by
        dsimp [r0]; linarith [lt_min one_half_pos (half_pos hδ)]
      have hr0_ub: ∀ l ∈ S, l ≤ r0 := by
        intro l hl; by_contra h; have hgt := not_le.mp h
        have hlt1: l < 1 := hl.1.2
        have hdist: dist l 1 < δ := by
          rw [dist_eq, abs_of_neg (by linarith)]
          dsimp [r0] at hgt; linarith [min_le_right (1/2) (δ/2)]
        have hs0: slope Delta 1 l < 0 := hδs ⟨hdist, hlt1.ne⟩
        rw [slope_def_field, hDelta1, sub_zero] at hs0
        have: 0 < Delta l := by
          by_contra h; exact hs0.not_ge (div_nonneg_of_nonpos (not_lt.mp h) (by linarith))
        linarith [hl.2]
      have hSbdd: BddAbove S := ⟨r0, hr0_ub⟩
      let ls: ℝ := sSup S
      have hls_pos: 0 < ls := lt_of_lt_of_le hlo0 (le_csSup hSbdd ⟨⟨hlo0, hlo1⟩, hDlo⟩)
      have hls_lt1: ls < 1 := lt_of_le_of_lt (csSup_le hSne hr0_ub) hr0_lt1
      have hge0: ∀ l ∈ Ioc ls 1, 0 ≤ Delta l := fun l hl => by
        rcases eq_or_lt_of_le hl.2 with rfl | hlt
        · simp [hDelta1]
        · by_contra h; exact hl.1.not_ge (le_csSup hSbdd ⟨⟨hls_pos.trans hl.1, hlt⟩, not_le.mp h⟩)
      have hDls_ge: 0 ≤ Delta ls := by
        by_contra h; have hlt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (gt_mem_nhds hlt0))
        let l': ℝ := min ((ls+1)/2) (ls+η/2)
        have hDl': Delta l' < 0 := hηs (by
          rw [dist_eq, abs_of_pos (sub_pos.mpr (lt_min (by linarith) (by linarith)))]
          linarith [min_le_right ((ls+1)/2) (ls+η/2)])
        linarith [hge0 l' ⟨lt_min (by linarith) (by linarith),
          (min_le_left _ _).trans (by linarith)⟩]
      have hDls_le: Delta ls ≤ 0 := by
        by_contra h; have hgt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (lt_mem_nhds hgt0))
        obtain ⟨l', hl'S, hl'gt⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self ls (half_pos hη))
        have: 0 < Delta l' := hηs (by
          rw [dist_eq, abs_of_nonpos (by linarith [le_csSup hSbdd hl'S])]; linarith)
        linarith [hl'S.2]
      refine ⟨ls, ls, 1, hls_pos, hls_lt1.ne, ⟨hls_lt1.le, le_rfl⟩, ⟨le_rfl, hls_lt1.le⟩,
        le_antisymm hDls_le hDls_ge, fun l hl => ?_⟩
      exact (eq_or_lt_of_le hl.1).elim (fun h => h ▸ hDls_ge) (fun hlt => hge0 l ⟨hlt, hl.2⟩)
    · obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp hDelta_deriv).eventually
          (lt_mem_nhds (mul_pos hsinh_pos hpos)))
      obtain ⟨l_hi, hhi1, hDhi⟩ := hex_hi
      let S: Set ℝ := {l: ℝ | 1 < l ∧ Delta l < 0}
      have hSne: S.Nonempty := ⟨l_hi, hhi1, hDhi⟩
      let r0: ℝ := 1+δ/2
      have hr0_lb: ∀ l ∈ S, r0 ≤ l := by
        intro l hl; by_contra h; have hlt := not_le.mp h
        have hdist: dist l 1 < δ := by
          rw [dist_eq, abs_of_pos (by linarith [hl.1])]; dsimp [r0] at hlt; linarith
        have hs0: 0 < slope Delta 1 l := hδs ⟨hdist, hl.1.ne'⟩
        rw [slope_def_field, hDelta1, sub_zero, div_pos_iff_of_pos_right (by linarith [hl.1])]
          at hs0
        linarith [hl.2]
      have hSbdd: BddBelow S := ⟨r0, hr0_lb⟩
      let ls: ℝ := sInf S
      have hls1: 1 < ls := lt_of_lt_of_le (by dsimp [r0]; linarith) (le_csInf hSne hr0_lb)
      have hls_pos: 0 < ls := zero_lt_one.trans hls1
      have hge0: ∀ l ∈ Ico 1 ls, 0 ≤ Delta l := fun l hl => by
        rcases eq_or_lt_of_le hl.1 with rfl | hgt
        · simp [hDelta1]
        · by_contra h; exact hl.2.not_ge (csInf_le hSbdd ⟨hgt, not_le.mp h⟩)
      have hDls_ge: 0 ≤ Delta ls := by
        by_contra h; have hlt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (gt_mem_nhds hlt0))
        let l': ℝ := max ((1+ls)/2) (ls-η/2)
        have hDl': Delta l' < 0 := hηs (by
          rw [dist_eq, abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith)))]
          linarith [le_max_right ((1+ls)/2) (ls-η/2)])
        linarith [hge0 l' ⟨(by linarith: 1 ≤ (1+ls)/2).trans (le_max_left _ _),
          max_lt (by linarith) (by linarith)⟩]
      have hDls_le: Delta ls ≤ 0 := by
        by_contra h; have hgt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (lt_mem_nhds hgt0))
        obtain ⟨l', hl'S, hl'lt⟩ :=
          exists_lt_of_csInf_lt hSne (lt_add_of_pos_right ls (half_pos hη))
        have: 0 < Delta l' := hηs (by
          rw [dist_eq, abs_of_nonneg (by linarith [csInf_le hSbdd hl'S])]; linarith)
        linarith [hl'S.2]
      refine ⟨ls, 1, ls, zero_lt_one, hls1.ne', ⟨le_rfl, hls1.le⟩, ⟨hls1.le, le_rfl⟩,
        le_antisymm hDls_le hDls_ge, fun l hl => ?_⟩
      exact (eq_or_lt_of_le hl.2).elim (fun h => h.symm ▸ hDls_ge) (fun hlt => hge0 l ⟨hl.1, hlt⟩)
  obtain ⟨ls, a, b, ha_pos, hls_ne1, h1_ab, hls_ab, hDls, hDab⟩ := hex_root
  exact riccati_clopen_finish hper hc rfl hS1 hq_lt_c X hX0 hXd hXdet hXfloq hX_joint
    Eu Ju (fun _ => rfl) hX1 hden_pos ha_pos hls_ne1 h1_ab hls_ab hDls hDab

private lemma circle_cotangent_smooth {c c': ℝ → ℝ} {H: ℝ} (hH: 0 < H)
    (hper: ∀ u, c (u+π) = c u) (hd: ∀ u, HasDerivAt c (c' u) u) (hc': Continuous c')
    (hstrict: ∀ u, c' u < 1+c u^2)
    (hcot: ∀ u v, 0 < v-u → v-u < π →
      let q := cos (v-u)/sin (v-u)
      (c u-q)*(c v+q) ≤ H^2*(1+q^2)) :
    ∫ u in (0: ℝ)..π, c u ≤ π*H := by
  by_cases hS1: ∫ u in (0: ℝ)..π, c u ≤ 0
  · exact hS1.trans (by positivity)
  have hS1_pos: 0 < ∫ u in (0: ℝ)..π, c u := lt_of_not_ge hS1
  have hc: Continuous c := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨ls, q, q', hls, hqp, hqd, hq'c, hq0, hqlt, hqode⟩ :=
    periodic_riccati_exists hper hd hc' hstrict hS1_pos
  have hqc: Continuous q := continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt
  let σ: ℝ → ℝ := fun u => u+arccot (q u)
  let σ': ℝ → ℝ := fun u => 1-q' u/(1+q u^2)
  have hσd: ∀ u, HasDerivAt σ (σ' u) u := fun u =>
    ((hasDerivAt_id u).add ((hasDerivAt_arccot (q u)).comp u (hqd u))).congr_deriv
      (by dsimp [σ']; ring)
  have hσ'_eq: ∀ u, σ' u = (c u-q u)^2/(ls^2*(1+q u^2)) := fun u => by
    dsimp [σ']; rw [hqode u]
    have: 1+q u^2 ≠ 0 := by positivity
    have: ls^2 ≠ 0 := by positivity
    field_simp; ring
  have hpt: ∀ u, c (σ u)*σ' u+q u-q u*q' u/(1+q u^2) ≤
      H^2/ls^2*(c u-q u) := by
    intro u
    have h1: 0 < σ u-u := by simpa [σ] using arccot_pos (q u)
    have h2: σ u-u < π := by simpa [σ] using arccot_lt_pi (q u)
    have hq_cot: cos (σ u-u)/sin (σ u-u) = q u := by
      simpa [σ] using cot_arccot (q u)
    have hc_ineq := hcot u (σ u) h1 h2; dsimp only at hc_ineq; rw [hq_cot] at hc_ineq
    have hpos: 0 < (c u-q u)/(ls^2*(1+q u^2)) :=
      div_pos (sub_pos.mpr (hqlt u)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hc_ineq hpos.le
    have hlhs: (c u-q u)*(c (σ u)+q u)*((c u-q u)/(ls^2*(1+q u^2))) =
        c (σ u)*σ' u+q u-q u*q' u/(1+q u^2) := by
      calc (c u-q u)*(c (σ u)+q u)*((c u-q u)/(ls^2*(1+q u^2)))
          = (c (σ u)+q u)*((c u-q u)^2/(ls^2*(1+q u^2))) := by ring
        _ = (c (σ u)+q u)*σ' u := by rw [← hσ'_eq u]
        _ = c (σ u)*σ' u+q u-q u*q' u/(1+q u^2) := by dsimp [σ']; ring
    have hrhs: H^2*(1+q u^2)*((c u-q u)/(ls^2*(1+q u^2))) =
        H^2/ls^2*(c u-q u) := by
      have: 1+q u^2 ≠ 0 := by positivity
      have: ls^2 ≠ 0 := by positivity
      field_simp
    rwa [hlhs, hrhs] at hmul
  have hσ'c: Continuous σ' :=
    continuous_const.sub (hq'c.div (by fun_prop) fun u => by positivity)
  have hσc: Continuous σ := continuous_iff_continuousAt.mpr fun u => (hσd u).continuousAt
  have hint_cσ: ∫ u in (0: ℝ)..π, c (σ u)*σ' u = ∫ u in (0: ℝ)..π, c u := by
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (fun u _ => hσd u) hσ'c.continuousOn hc.continuousOn (a := 0) (b := π)
    have hσp: σ π = σ 0+π := by
      have := hqp 0; rw [zero_add] at this; dsimp [σ]; rw [this]; ring
    dsimp only [Function.comp_def] at hsub; rw [hsub, hσp]
    exact periodic_pi_integral hper (fun a b => hc.intervalIntegrable a b) (σ 0)
  have hint_log: ∫ u in (0: ℝ)..π, q u*q' u/(1+q u^2) = 0 := by
    let G: ℝ → ℝ := fun u => 2⁻¹*log (1+q u^2)
    have hGd: ∀ u ∈ uIcc 0 π, HasDerivAt G (q u*q' u/(1+q u^2)) u := fun u _ => by
      have h1: HasDerivAt (fun t => 1+q t^2) (2*q u*q' u) u :=
        (((hqd u).pow 2).const_add 1).congr_deriv (by ring)
      exact ((h1.log (by positivity)).const_mul (2⁻¹: ℝ)).congr_deriv (by field_simp)
    have hgc_log: Continuous fun u => q u*q' u/(1+q u^2) :=
      (hqc.mul hq'c).div (by fun_prop) fun u => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hgc_log.intervalIntegrable 0 π)]
    have := hqp 0; rw [zero_add] at this; simp [G, this]
  have i1: IntervalIntegrable (fun u => c (σ u)*σ' u) volume 0 π :=
    ((hc.comp hσc).mul hσ'c).intervalIntegrable 0 π
  have i2: IntervalIntegrable q volume 0 π := hqc.intervalIntegrable 0 π
  have i3: IntervalIntegrable (fun u => q u*q' u/(1+q u^2)) volume 0 π :=
    ((hqc.mul hq'c).div (by fun_prop) fun u => by positivity).intervalIntegrable 0 π
  have hint_ineq := intervalIntegral.integral_mono_on pi_pos.le ((i1.add i2).sub i3)
    (((hc.intervalIntegrable 0 π).sub i2).const_mul (H^2/ls^2)) fun u _ => hpt u
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    hint_cσ, hq0, hint_log, add_zero, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc.intervalIntegrable 0 π) i2, hq0, sub_zero] at hint_ineq
  have hls_le_H: ls ≤ H := by
    have h1: 1 ≤ H^2/ls^2 := le_of_mul_le_mul_right (by simpa using hint_ineq) hS1_pos
    have h2: ls^2 ≤ H^2 := (one_le_div (sq_pos_of_pos hls)).mp h1
    nlinarith
  let ψ: ℝ → ℝ := fun u => exp (-(∫ t in (0: ℝ)..u, q t))
  let ψ': ℝ → ℝ := fun u => -q u*ψ u
  let ψ'': ℝ → ℝ := fun u => (q u^2-q' u)*ψ u
  have hψ_per: ∀ u, ψ (u+π) = ψ u := fun u => by
    dsimp [ψ]; congr 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hqc.intervalIntegrable 0 u)
      (hqc.intervalIntegrable u (u+π))]
    have h1: ∫ t in u..(u+π), q t = ∫ t in (0: ℝ)..π, q t := by
      exact periodic_pi_integral hqp (fun a b => hqc.intervalIntegrable a b) u
    rw [h1, hq0, add_zero]
  have hψ_pos: ∀ u, 0 < ψ u := fun _ => exp_pos _
  have hψd1: ∀ u, HasDerivAt ψ (ψ' u) u := fun u =>
    (intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable 0 u)
      (hqc.stronglyMeasurableAtFilter volume (𝓝 u)) hqc.continuousAt).neg.exp.congr_deriv
      (by dsimp [ψ', ψ]; ring)
  have hψd2: ∀ u, HasDerivAt ψ' (ψ'' u) u := fun u =>
    ((hqd u).neg.mul (hψd1 u)).congr_deriv (by dsimp [ψ'', ψ']; ring)
  have hψ_cont2: Continuous ψ'' := by
    have: Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hψd1 u).continuousAt
    dsimp [ψ'']; fun_prop
  have hψ_curv: ∀ u, 0 < ψ u+ψ'' u := fun u => by
    have heq: ψ u+ψ'' u = ψ u*((c u-q u)^2/ls^2) := by
      dsimp [ψ'']; rw [hqode u]; ring
    rw [heq]; exact mul_pos (hψ_pos u)
      (div_pos (sq_pos_of_pos (sub_pos.mpr (hqlt u))) (sq_pos_of_pos hls))
  have hep := ermakov_pinney_integral_le_pi hψ_per hψ_pos hψd1 hψd2 hψ_cont2 hψ_curv
  have hsqrt_eq: ∀ u, √(1+ψ'' u/ψ u) = (c u-q u)/ls := fun u => by
    have h1: 1+ψ'' u/ψ u = ((c u-q u)/ls)^2 := by
      dsimp [ψ'']; rw [mul_div_cancel_right₀ _ (hψ_pos u).ne', hqode u]; ring
    rw [h1, sqrt_sq (div_pos (sub_pos.mpr (hqlt u)) hls).le]
  simp_rw [hsqrt_eq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hc.intervalIntegrable 0 π) i2, hq0, sub_zero] at hep
  exact ((div_le_iff₀ hls).mp hep).trans (mul_le_mul_of_nonneg_left hls_le_H pi_pos.le)

private lemma circle_cotangent_steklov {c ft: ℝ → ℝ} {H M δ: ℝ}
    (hH: 0 < H) (hM: 0 < M) (hδ_pos: 0 < δ) (hδ_half: δ < π/2)
    (hft_mono: Monotone ft) (hft_lo: ∀ u, u+δ ≤ ft u) (hft_hi: ∀ u, ft u ≤ u+π-δ)
    (hft_per: ∀ u, ft (u+π) = ft u+π)
    (hct_ge: ∀ u, c u ≤ cos (ft u-u)/sin (ft u-u))
    (hct_bdd: ∀ u, |cos (ft u-u)/sin (ft u-u)| ≤ M)
    (hct_per: ∀ u, cos (ft (u+π)-(u+π))/sin (ft (u+π)-(u+π)) =
      cos (ft u-u)/sin (ft u-u))
    (hct_meas: Measurable fun u => cos (ft u-u)/sin (ft u-u))
    (hct_cot: ∀ u v, 0 < v-u → v-u < π →
      let q := cos (v-u)/sin (v-u)
      (cos (ft u-u)/sin (ft u-u)-q) *
        (cos (ft v-v)/sin (ft v-v)+q) ≤ H^2*(1+q^2)) :
    ∃ ct: ℝ → ℝ, (∀ u, c u ≤ ct u) ∧ (∀ u, |ct u| ≤ M) ∧ (∀ u, ct (u+π) = ct u) ∧
      Measurable ct ∧ ∫ u in (0: ℝ)..π, ct u ≤ π*H := by
  let ct: ℝ → ℝ := fun u => cos (ft u-u)/sin (ft u-u)

  have hft_int: ∀ a b, IntervalIntegrable ft volume a b := fun _ _ => hft_mono.intervalIntegrable
  let Lcot: ℝ := (sin (δ/2)^2)⁻¹
  let Ccot: ℝ := Lcot*(π+2)
  have hLcot_pos: 0 < Lcot := inv_pos.mpr
    (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)))
  have hCcot_pos: 0 < Ccot := by positivity
  have hcot_lip: ∀ a b: ℝ, a ∈ Icc δ (π-δ) → b ∈ Icc δ (π-δ) →
      |cos a/sin a-cos b/sin b| ≤ Lcot * |b-a| := by
    intro a b ha hb
    have hsd := sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)
    have hsa := sin_ge_of_mem_Icc (half_pos hδ_pos) (by linarith)
      (show a ∈ Icc (δ/2) (π-δ/2) from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    have hsb := sin_ge_of_mem_Icc (half_pos hδ_pos) (by linarith)
      (show b ∈ Icc (δ/2) (π-δ/2) from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    have hpa := lt_of_lt_of_le hsd hsa; have hpb := lt_of_lt_of_le hsd hsb
    rw [cot_sub_cot hpa.ne' hpb.ne', abs_div, abs_mul, abs_of_pos hpa, abs_of_pos hpb]
    calc |sin (b-a)| / (sin a*sin b)
        ≤ |b-a| / (sin a*sin b) :=
          div_le_div_of_nonneg_right (abs_sin_le_abs) (by positivity)
      _ ≤ |b-a| / sin (δ/2)^2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hsd)
            (by rw [sq]; exact mul_le_mul hsa hsb hsd.le hpa.le)
      _ = Lcot * |b-a| := by dsimp [Lcot]; ring
  have hbound_h: ∀ h: ℝ, 0 < h → h < 1/2 →
      (∫ u in (0: ℝ)..π, ct u)-π*Ccot*h ≤
        π*√(H^2+2*Ccot*M*h+Ccot^2*h^2) := by
    intro h hh0 hh1
    have hlin_avg: ∀ (u r: ℝ), 0 < r → (2*r)⁻¹*∫ s in (u-r)..(u+r), s = u := by
      intro u r hr; rw [integral_id]; field_simp; ring
    let g1: ℝ → ℝ := fun u => (2*h)⁻¹*∫ s in (u-h)..(u+h), ft s
    have hg1_cont: Continuous g1 := by
      have hp: Continuous fun x => ∫ s in (0: ℝ)..x, ft s :=
        intervalIntegral.continuous_primitive hft_int 0
      have heq: g1 = fun u => (2*h)⁻¹ *
          ((∫ s in (0: ℝ)..(u+h), ft s)-∫ s in (0: ℝ)..(u-h), ft s) := by
        ext u; dsimp [g1]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hft_int 0 (u-h))
          (hft_int (u-h) (u+h))]; ring
      rw [heq]; fun_prop
    have hg1_mono: Monotone g1 := by
      intro u1 u2 h12; dsimp [g1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := intervalIntegral.integral_comp_add_right ft (u1-h) (a := 0) (b := 2*h)
      have h2 := intervalIntegral.integral_comp_add_right ft (u2-h) (a := 0) (b := 2*h)
      simp only [zero_add, show 2*h+(u1-h) = u1+h by ring,
        show 2*h+(u2-h) = u2+h by ring] at h1 h2
      rw [← h1, ← h2]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hft_mono.comp fun _ _ hab => add_le_add_left hab _).intervalIntegrable
        (hft_mono.comp fun _ _ hab => add_le_add_left hab _).intervalIntegrable
        fun s _ => hft_mono (by linarith)
    have hg1_per: ∀ u, g1 (u+π) = g1 u+π := fun u => by
      dsimp [g1]
      have hc1 := intervalIntegral.integral_comp_add_right ft π (a := u-h) (b := u+h)
      rw [show u-h+π = u+π-h by ring, show u+h+π = u+π+h by ring] at hc1
      rw [← hc1, intervalIntegral.integral_congr fun s _ => hft_per s,
        intervalIntegral.integral_add (hft_int _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    have hg1_bounds: ∀ u, u+δ ≤ g1 u ∧ g1 u ≤ u+π-δ ∧
        ft (u-h) ≤ g1 u ∧ g1 u ≤ ft (u+h) := by
      intro u
      have hadd_c: ∀ α: ℝ, (2*h)⁻¹*∫ s in (u-h)..(u+h), (s+α) = u+α := fun α => by
        rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_add,
          hlin_avg u h hh0]; field_simp; ring
      have hle_uh: u-h ≤ u+h := by linarith
      have hlo := intervalIntegral.integral_mono_on hle_uh
        ((by fun_prop: Continuous fun s => s+δ).intervalIntegrable _ _) (hft_int _ _)
        fun s _ => hft_lo s
      have hhi := intervalIntegral.integral_mono_on hle_uh (hft_int _ _)
        ((by fun_prop: Continuous fun s => s+(π-δ)).intervalIntegrable _ _)
        fun s _ => show ft s ≤ s+(π-δ) by linarith [hft_hi s]
      have hml := intervalIntegral.integral_mono_on hle_uh
        (intervalIntegrable_const (c := ft (u-h)))
        (hft_int _ _) fun s hs => hft_mono hs.1
      have hmh := intervalIntegral.integral_mono_on hle_uh (hft_int _ _)
        (intervalIntegrable_const (c := ft (u+h))) fun s hs => hft_mono hs.2
      have hne: 2*h ≠ 0 := by positivity
      refine ⟨by rw [← hadd_c δ]; exact mul_le_mul_of_nonneg_left hlo (by positivity), ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (2*h)⁻¹ by positivity)
        rw [hadd_c (π-δ)] at this; linarith
      · have := mul_le_mul_of_nonneg_left hml (show 0 ≤ (2*h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u+h-(u-h) = 2*h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
      · have := mul_le_mul_of_nonneg_left hmh (show 0 ≤ (2*h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u+h-(u-h) = 2*h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
    let stek: ℝ → ℝ → ℝ := fun r u => (2*r)⁻¹*∫ s in (u-r)..(u+r), g1 s
    have hstek_d: ∀ r > 0, ∀ u,
        HasDerivAt (stek r) ((2*r)⁻¹*(g1 (u+r)-g1 (u-r))) u := by
      intro r _ u
      have hd1: HasDerivAt (fun x => ∫ s in (0: ℝ)..(x+r), g1 s) (g1 (u+r)) u :=
        ((intervalIntegral.integral_hasDerivAt_right (hg1_cont.intervalIntegrable _ _)
          (hg1_cont.stronglyMeasurableAtFilter volume _) hg1_cont.continuousAt).comp u
          ((hasDerivAt_id u).add_const r)).congr_deriv (by simp)
      have hd2: HasDerivAt (fun x => ∫ s in (0: ℝ)..(x-r), g1 s) (g1 (u-r)) u :=
        ((intervalIntegral.integral_hasDerivAt_right (hg1_cont.intervalIntegrable _ _)
          (hg1_cont.stronglyMeasurableAtFilter volume _) hg1_cont.continuousAt).comp u
          ((hasDerivAt_id u).sub_const r)).congr_deriv (by simp)
      have heq: stek r = fun x => (2*r)⁻¹ *
          ((∫ s in (0: ℝ)..(x+r), g1 s)-∫ s in (0: ℝ)..(x-r), g1 s) := by
        ext x; dsimp [stek]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg1_cont.intervalIntegrable 0 (x-r))
          (hg1_cont.intervalIntegrable (x-r) (x+r))]; ring
      rw [heq]; exact (hd1.sub hd2).const_mul (2*r)⁻¹
    have hstek_per: ∀ r > 0, ∀ u, stek r (u+π) = stek r u+π := by
      intro r hr u; dsimp [stek]
      have hc1 := intervalIntegral.integral_comp_add_right g1 π (a := u-r) (b := u+r)
      rw [show u-r+π = u+π-r by ring, show u+r+π = u+π+r by ring] at hc1
      rw [← hc1, intervalIntegral.integral_congr fun s _ => hg1_per s,
        intervalIntegral.integral_add (hg1_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    have hstek_b: ∀ r > 0, ∀ u, u+δ ≤ stek r u ∧ stek r u ≤ u+π-δ := by
      intro r hr u
      have hadd_c: ∀ α: ℝ, (2*r)⁻¹*∫ s in (u-r)..(u+r), (s+α) = u+α := fun α => by
        rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_add,
          hlin_avg u r hr]; field_simp; ring
      have hle_ur: u-r ≤ u+r := by linarith
      have hlo := intervalIntegral.integral_mono_on (μ := volume) hle_ur
        ((by fun_prop: Continuous fun s => s+δ).intervalIntegrable _ _)
        (hg1_cont.intervalIntegrable _ _) fun s _ => (hg1_bounds s).1
      have hhi := intervalIntegral.integral_mono_on (μ := volume) hle_ur
        (hg1_cont.intervalIntegrable _ _)
        ((by fun_prop: Continuous fun s => s+(π-δ)).intervalIntegrable _ _)
        fun s _ => show g1 s ≤ s+(π-δ) by linarith [(hg1_bounds s).2.1]
      refine ⟨by rw [← hadd_c δ]; exact mul_le_mul_of_nonneg_left hlo (by positivity), ?_⟩
      have := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (2*r)⁻¹ by positivity)
      rw [hadd_c (π-δ)] at this; linarith
    have hg2_ft: ∀ u, ft (u-2*h) ≤ stek h u ∧ stek h u ≤ ft (u+2*h) := by
      intro u
      have hle_uh: u-h ≤ u+h := by linarith
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hle_uh intervalIntegrable_const
        (hg1_cont.intervalIntegrable _ _)
        fun s hs =>
          (hft_mono (show u-2*h ≤ s-h by linarith [hs.1])).trans (hg1_bounds s).2.2.1
      have h2 := intervalIntegral.integral_mono_on (μ := volume) hle_uh
        (hg1_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun s hs =>
          (hg1_bounds s).2.2.2.trans (hft_mono (show s+h ≤ u+2*h by linarith [hs.2]))
      have hne: 2*h ≠ 0 := by positivity
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2*h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u+h-(u-h) = 2*h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
      · have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2*h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u+h-(u-h) = 2*h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
    let fh: ℝ → ℝ := fun u => (1-h)*stek h u+h*stek (π/2) u
    let fh': ℝ → ℝ := fun u => (1-h)*((2*h)⁻¹*(g1 (u+h)-g1 (u-h)))+h
    have hfhd: ∀ u, HasDerivAt fh (fh' u) u := fun u => by
      have hd2 := hstek_d (π/2) (half_pos pi_pos) u
      have heq: (2*(π/2))⁻¹*(g1 (u+π/2)-g1 (u-π/2)) = 1 := by
        have := hg1_per (u-π/2)
        rw [show u-π/2+π = u+π/2 by ring] at this
        rw [this]; field_simp; ring
      rw [heq] at hd2
      exact (((hstek_d h hh0 u).const_mul (1-h)).add (hd2.const_mul h)).congr_deriv
        (by dsimp [fh']; ring)
    have hfh'_pos: ∀ u, 0 < fh' u := fun u => by
      have: 0 ≤ (1-h)*((2*h)⁻¹*(g1 (u+h)-g1 (u-h))) :=
        mul_nonneg (by linarith) (mul_nonneg (by positivity)
          (sub_nonneg.mpr (hg1_mono (by linarith))))
      dsimp [fh']; linarith
    have hfh_per: ∀ u, fh (u+π) = fh u+π := fun u => by
      dsimp [fh]; rw [hstek_per h hh0 u, hstek_per (π/2) (half_pos pi_pos) u]; ring
    have hfh_Icc: ∀ u, fh u-u ∈ Icc δ (π-δ) := fun u => by
      have b1 := hstek_b h hh0 u; have b2 := hstek_b (π/2) (half_pos pi_pos) u
      dsimp [fh]; constructor <;> nlinarith
    have hfh_sand: ∀ u, ft (u-2*h)-π*h ≤ fh u ∧ fh u ≤ ft (u+2*h)+π*h := by
      intro u
      have b1 := hstek_b h hh0 u; have b2 := hstek_b (π/2) (half_pos pi_pos) u
      have g2 := hg2_ft u
      have heq: fh u = stek h u+h*(stek (π/2) u-stek h u) := by dsimp [fh]; ring
      rw [heq]; constructor <;> nlinarith
    let ch: ℝ → ℝ := fun u => cos (fh u-u)/sin (fh u-u)
    let ch': ℝ → ℝ := fun u => -(1+ch u^2)*(fh' u-1)
    have hch_per: ∀ u, ch (u+π) = ch u := fun u => by
      dsimp [ch]; rw [hfh_per u, show fh u+π-(u+π) = fh u-u by ring]
    have hchd: ∀ u, HasDerivAt ch (ch' u) u := fun u =>
      (hasDerivAt_cot (sin_pos_of_pos_of_lt_pi (by linarith [(hfh_Icc u).1])
        (by linarith [(hfh_Icc u).2])).ne').comp u ((hfhd u).sub (hasDerivAt_id u))
    have hch'c: Continuous ch' := by
      have: Continuous ch := continuous_iff_continuousAt.mpr fun u => (hchd u).continuousAt
      have: Continuous fh' := by dsimp [fh']; fun_prop
      dsimp [ch']; fun_prop
    have hch_strict: ∀ u, ch' u < 1+ch u^2 := fun u => by
      have: 0 < (1+ch u^2)*fh' u := mul_pos (by positivity) (hfh'_pos u)
      dsimp [ch']; linarith
    have hch_upper: ∀ u, ch u ≤ ct (u-2*h)+Ccot*h := fun u => by
      have ha1: fh u-u ∈ Icc δ (π-δ) := hfh_Icc u
      have ha2: ft (u-2*h)-(u-2*h) ∈ Icc δ (π-δ) :=
        ⟨by linarith [hft_lo (u-2*h)], by linarith [hft_hi (u-2*h)]⟩
      rcases le_total (ft (u-2*h)-(u-2*h)) (fh u-u) with hle | hle
      · linarith [cot_strictAntiOn.antitoneOn ⟨by linarith [ha2.1], by linarith [ha2.2]⟩
          ⟨by linarith [ha1.1], by linarith [ha1.2]⟩ hle, mul_pos hCcot_pos hh0]
      · have hlip := hcot_lip _ _ ha1 ha2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
        have hgap: ft (u-2*h)-(u-2*h)-(fh u-u) ≤ (π+2)*h := by
          linarith [(hfh_sand u).1]
        have h1: ch u-ct (u-2*h) ≤ Lcot*((π+2)*h) :=
          ((le_abs_self _).trans hlip).trans (mul_le_mul_of_nonneg_left hgap hLcot_pos.le)
        dsimp [Ccot]; linarith
    have hch_lower: ∀ u, ct (u+2*h)-Ccot*h ≤ ch u := fun u => by
      have ha1: fh u-u ∈ Icc δ (π-δ) := hfh_Icc u
      have ha3: ft (u+2*h)-(u+2*h) ∈ Icc δ (π-δ) :=
        ⟨by linarith [hft_lo (u+2*h)], by linarith [hft_hi (u+2*h)]⟩
      rcases le_total (fh u-u) (ft (u+2*h)-(u+2*h)) with hle | hle
      · linarith [cot_strictAntiOn.antitoneOn ⟨by linarith [ha1.1], by linarith [ha1.2]⟩
          ⟨by linarith [ha3.1], by linarith [ha3.2]⟩ hle, mul_pos hCcot_pos hh0]
      · have hlip := hcot_lip _ _ ha3 ha1
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
        have hgap: fh u-u-(ft (u+2*h)-(u+2*h)) ≤ (π+2)*h := by
          linarith [(hfh_sand u).2]
        have h1: ct (u+2*h)-ch u ≤ Lcot*((π+2)*h) :=
          ((le_abs_self _).trans hlip).trans (mul_le_mul_of_nonneg_left hgap hLcot_pos.le)
        dsimp [Ccot]; linarith
    let Hh: ℝ := √(H^2+2*Ccot*M*h+Ccot^2*h^2)
    have hHh_pos: 0 < Hh := sqrt_pos.mpr (by positivity)
    have hHh_sq: Hh^2 = H^2+2*Ccot*M*h+Ccot^2*h^2 :=
      sq_sqrt (by positivity)
    have hch_cot: ∀ u v, 0 < v-u → v-u < π →
        let q := cos (v-u)/sin (v-u)
        (ch u-q)*(ch v+q) ≤ Hh^2*(1+q^2) := by
      intro u v huv0 huvπ q
      have hq_def: q = cos (v-u)/sin (v-u) := rfl
      rw [hHh_sq]
      by_cases h1: q < ch u
      · by_cases h2: -q < ch v
        · have u1 := hch_upper u; have u2 := hch_upper v
          have hprod: (ch u-q)*(ch v+q) ≤
              (ct (u-2*h)-q)*(ct (v-2*h)+q) +
                Ccot*h*(ct (u-2*h)+ct (v-2*h))+Ccot^2*h^2 :=
            (mul_le_mul (show ch u-q ≤ ct (u-2*h)-q+Ccot*h by linarith)
              (show ch v+q ≤ ct (v-2*h)+q+Ccot*h by linarith)
              (by linarith) (by linarith)).trans_eq (by ring)
          have hbase: (ct (u-2*h)-q)*(ct (v-2*h)+q) ≤ H^2*(1+q^2) := by
            simpa [show v-2*h-(u-2*h) = v-u by ring, ← hq_def] using
              hct_cot (u-2*h) (v-2*h) (by linarith) (by linarith)
          have hsum: Ccot*h*(ct (u-2*h)+ct (v-2*h)) ≤ 2*Ccot*M*h := by
            have hs: ct (u-2*h)+ct (v-2*h) ≤ 2*M := by
              linarith [(abs_le.mp (hct_bdd (u-2*h))).2, (abs_le.mp (hct_bdd (v-2*h))).2]
            exact (mul_le_mul_of_nonneg_left hs (mul_pos hCcot_pos hh0).le).trans_eq (by ring)
          have hrem: 0 ≤ (2*Ccot*M*h+Ccot^2*h^2)*q^2 :=
            mul_nonneg (by positivity) (sq_nonneg q)
          linarith
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans
            (mul_nonneg (by positivity) (by positivity))
      · by_cases h2: ch v < -q
        · have u1 := hch_lower u; have u2 := hch_lower v
          have hprod: (ch u-q)*(ch v+q) ≤
              (ct (u+2*h)-q)*(ct (v+2*h)+q) +
                Ccot*h*(-ct (u+2*h)-ct (v+2*h))+Ccot^2*h^2 :=
            (show (ch u-q)*(ch v+q) = (q-ch u)*(-q-ch v) by ring).trans_le
              ((mul_le_mul (show q-ch u ≤ q-ct (u+2*h)+Ccot*h by linarith)
                (show -q-ch v ≤ -q-ct (v+2*h)+Ccot*h by linarith)
                (by linarith) (by linarith)).trans_eq (by ring))
          have hbase: (ct (u+2*h)-q)*(ct (v+2*h)+q) ≤ H^2*(1+q^2) := by
            simpa [show v+2*h-(u+2*h) = v-u by ring, ← hq_def] using
              hct_cot (u+2*h) (v+2*h) (by linarith) (by linarith)
          have hsum: Ccot*h*(-ct (u+2*h)-ct (v+2*h)) ≤ 2*Ccot*M*h := by
            have hs: -ct (u+2*h)-ct (v+2*h) ≤ 2*M := by
              linarith [(abs_le.mp (hct_bdd (u+2*h))).1, (abs_le.mp (hct_bdd (v+2*h))).1]
            exact (mul_le_mul_of_nonneg_left hs (mul_pos hCcot_pos hh0).le).trans_eq (by ring)
          have hrem: 0 ≤ (2*Ccot*M*h+Ccot^2*h^2)*q^2 :=
            mul_nonneg (by positivity) (sq_nonneg q)
          linarith
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans
            (mul_nonneg (by positivity) (by positivity))
    have hch_le := circle_cotangent_smooth hHh_pos hch_per hchd hch'c hch_strict hch_cot
    have hchc: Continuous ch := continuous_iff_continuousAt.mpr fun u => (hchd u).continuousAt
    have hshift_int: ∫ u in (0: ℝ)..π, ct (u+2*h) = ∫ u in (0: ℝ)..π, ct u := by
      rw [intervalIntegral.integral_comp_add_right ct (2*h), zero_add, add_comm π (2*h)]
      exact periodic_pi_integral hct_per (fun a b =>
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
          hct_meas.aestronglyMeasurable (Eventually.of_forall hct_bdd)) (2*h)
    have hct_sh_i: IntervalIntegrable (fun u => ct (u+2*h)) volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        (hct_meas.comp (measurable_id.add_const (2*h))).aestronglyMeasurable
        (Eventually.of_forall fun u => hct_bdd (u+2*h))
    have hlo_int := intervalIntegral.integral_mono_on pi_pos.le
      (hct_sh_i.sub intervalIntegrable_const) (hchc.intervalIntegrable 0 π) fun u _ => hch_lower u
    rw [intervalIntegral.integral_sub hct_sh_i intervalIntegrable_const, hshift_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo_int
    exact (by linarith: (∫ u in (0: ℝ)..π, ct u)-π*Ccot*h ≤ ∫ u in (0: ℝ)..π, ch u).trans
      hch_le
  clear hft_int hcot_lip; have hct_le: ∫ u in (0: ℝ)..π, ct u ≤ π*H := by
    let hn: ℕ → ℝ := fun n => ((n: ℝ)+3)⁻¹
    have hnt: Tendsto hn atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hl: Tendsto (fun n => (∫ u in (0: ℝ)..π, ct u)-π*Ccot*hn n) atTop
        (𝓝 (∫ u in (0: ℝ)..π, ct u)) := by
      simpa using tendsto_const_nhds.sub (hnt.const_mul (π*Ccot))
    have hr: Tendsto (fun n => π*√(H^2+2*Ccot*M*hn n+Ccot^2*hn n^2))
        atTop (𝓝 (π*H)) := by
      have h1: Tendsto (fun n => H^2+2*Ccot*M*hn n+Ccot^2*hn n^2)
          atTop (𝓝 (H^2)) := by
        simpa using (tendsto_const_nhds.add (hnt.const_mul (2*Ccot*M))).add
          ((hnt.pow 2).const_mul (Ccot^2))
      simpa [sqrt_sq hH.le] using h1.sqrt.const_mul π
    refine le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => ?_)
    refine hbound_h (hn n) (by dsimp [hn]; positivity) ?_
    dsimp [hn]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨ct, hct_ge, hct_bdd, hct_per, hct_meas, hct_le⟩

lemma circle_cotangent_majorant {c: ℝ → ℝ} {H M: ℝ}
    (hH: 0 < H) (hM: 0 < M) (hper: ∀ u, c (u+π) = c u) (hbdd: ∀ u, |c u| ≤ M)
    (hcot: ∀ u v, 0 < v-u → v-u < π →
      let q := cos (v-u)/sin (v-u)
      (c u-q)*(c v+q) ≤ H^2*(1+q^2)) :
    ∃ ct: ℝ → ℝ, (∀ u, c u ≤ ct u) ∧ (∀ u, |ct u| ≤ M) ∧ (∀ u, ct (u+π) = ct u) ∧
      Measurable ct ∧ ∫ u in (0: ℝ)..π, ct u ≤ π*H := by
  let δ: ℝ := arccot M
  have hδ_pos: 0 < δ := arccot_pos M
  have hδ_half: δ < π/2 := by dsimp [δ, arccot]; linarith [arctan_pos.mpr hM]
  have harccot_neg: arccot (-M) = π-δ := by dsimp [δ, arccot]; rw [arctan_neg]; ring
  let f: ℝ → ℝ := fun u => u+arccot (c u)
  have hf_per: ∀ u, f (u+π) = f u+π := fun u => by dsimp [f]; rw [hper u]; ring
  have hf_lo: ∀ u, u+δ ≤ f u := fun u => by
    dsimp [f]; linarith [arccot_strictAnti.antitone (abs_le.mp (hbdd u)).2]
  have hf_hi: ∀ u, f u ≤ u+π-δ := fun u => by
    have := arccot_strictAnti.antitone (abs_le.mp (hbdd u)).1
    rw [harccot_neg] at this; dsimp [f]; linarith
  let ft: ℝ → ℝ := fun u => sInf (f '' Ici u)
  have hft_bdd: ∀ u, BddBelow (f '' Ici u) := fun u =>
    ⟨u+δ, by
      rintro _ ⟨w, hw, rfl⟩
      have hw': u ≤ w := hw; linarith [hf_lo w]⟩
  have hft_ne: ∀ u, (f '' Ici u).Nonempty := fun u => ⟨f u, u, self_mem_Ici, rfl⟩
  have hft_mono: Monotone ft := fun u1 u2 h12 =>
    csInf_le_csInf (hft_bdd u1) (hft_ne u2) (image_mono (Ici_subset_Ici.mpr h12))
  have hft_lo: ∀ u, u+δ ≤ ft u := fun u =>
    le_csInf (hft_ne u) (by rintro _ ⟨w, hw, rfl⟩; linarith [hf_lo w, show u ≤ w from hw])
  have hft_le_f: ∀ u, ft u ≤ f u := fun u => csInf_le (hft_bdd u) ⟨u, self_mem_Ici, rfl⟩
  have hft_hi: ∀ u, ft u ≤ u+π-δ := fun u => (hft_le_f u).trans (hf_hi u)
  have hft_per: ∀ u, ft (u+π) = ft u+π := by
    intro u
    have himg: f '' Ici (u+π) = (fun y => y+π) '' (f '' Ici u) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨f (w-π), ⟨w-π, by change u ≤ w-π; linarith [show u+π ≤ w from hw], rfl⟩,
          by have := hf_per (w-π); rw [sub_add_cancel] at this; exact this.symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w+π, by change u+π ≤ w+π; linarith [show u ≤ w from hw], hf_per w⟩
    dsimp [ft]; rw [himg]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_csInf ((hft_ne u).image _) ?_)
    · obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt (hft_ne u) (lt_add_of_pos_right _ hε)
      have hle: sInf ((fun z => z+π) '' (f '' Ici u)) ≤ y+π :=
        csInf_le ⟨u+δ+π, by rintro _ ⟨z, hz, rfl⟩; linarith [csInf_le (hft_bdd u) hz, hft_lo u]⟩
          ⟨y, hy, rfl⟩
      linarith
    · rintro _ ⟨y, hy, rfl⟩; linarith [csInf_le (hft_bdd u) hy]
  let ct: ℝ → ℝ := fun u => cos (ft u-u)/sin (ft u-u)
  have hft_Ioo: ∀ u, ft u-u ∈ Ioo 0 π := fun u =>
    ⟨by linarith [hft_lo u], by linarith [hft_hi u]⟩
  have hct_ge: ∀ u, c u ≤ ct u := fun u => by
    rw [← cot_arccot (c u)]
    exact cot_strictAntiOn.antitoneOn (hft_Ioo u) ⟨arccot_pos _, arccot_lt_pi _⟩
      (by linarith [hft_le_f u])
  clear hf_per hft_le_f; have hct_bdd: ∀ u, |ct u| ≤ M := fun u => abs_le.mpr
    ⟨by
      have := cot_strictAntiOn.antitoneOn (hft_Ioo u) ⟨by linarith, by linarith⟩
        (show ft u-u ≤ π-δ by linarith [hft_hi u])
      rwa [← harccot_neg, cot_arccot] at this,
     by
      have := cot_strictAntiOn.antitoneOn ⟨hδ_pos, by linarith⟩ (hft_Ioo u)
        (show δ ≤ ft u-u by linarith [hft_lo u])
      rwa [cot_arccot] at this⟩
  have hct_per: ∀ u, ct (u+π) = ct u := fun u => by
    dsimp [ct]; rw [hft_per u, show ft u+π-(u+π) = ft u-u by ring]
  have hct_meas: Measurable ct := by
    have hm: Measurable fun u => ft u-u := hft_mono.measurable.sub measurable_id
    exact (continuous_cos.measurable.comp hm).div (continuous_sin.measurable.comp hm)
  have hct_cot: ∀ u v, 0 < v-u → v-u < π →
      let q := cos (v-u)/sin (v-u)
      (ct u-q)*(ct v+q) ≤ H^2*(1+q^2) := by
    intro u v huv0 huvπ q
    have hq_def: q = cos (v-u)/sin (v-u) := rfl
    by_cases h1: q < ct u
    · by_cases h2: -q < ct v
      · have hftu_lt: ft u < v := by
          by_contra h; have hge := not_lt.mp h
          linarith [cot_strictAntiOn.antitoneOn ⟨huv0, huvπ⟩ (hft_Ioo u) (by linarith)]
        have hftv_lt: ft v < u+π := by
          have hmq: -q = cos (π-(v-u))/sin (π-(v-u)) := by
            rw [cos_pi_sub, sin_pi_sub, hq_def, neg_div]
          by_contra h; have hge := not_lt.mp h
          have := cot_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ (hft_Ioo v)
            (show π-(v-u) ≤ ft v-v by linarith)
          rw [← hmq] at this; linarith
        have hsin_form: ∀ (x y: ℝ), x < y → y < x+π →
            (c x-cos (y-x)/sin (y-x)) *
              (c y+cos (y-x)/sin (y-x)) ≤
              H^2*(1+(cos (y-x)/sin (y-x))^2) →
            sin (y-f x)*sin (f y-x) ≤
              H^2*sin (f x-x)*sin (f y-y) := by
          intro x y hxy hyx hin
          have hs0 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < y-x) (by linarith)
          have hsx: 0 < sin (f x-x) := by
            simpa [f] using sin_pos_of_pos_of_lt_pi (arccot_pos _) (arccot_lt_pi _)
          have hsy: 0 < sin (f y-y) := by
            simpa [f] using sin_pos_of_pos_of_lt_pi (arccot_pos _) (arccot_lt_pi _)
          have hcx: c x = cos (f x-x)/sin (f x-x) := by
            simpa [f] using (cot_arccot (c x)).symm
          have hcy: c y = cos (f y-y)/sin (f y-y) := by
            simpa [f] using (cot_arccot (c y)).symm
          rw [hcx, hcy, cot_sub_cot hsx.ne' hs0.ne', cot_add_cot hsy.ne' hs0.ne',
            one_add_cot_sq hs0.ne', show y-x-(f x-x) = y-f x by ring,
            show f y-y+(y-x) = f y-x by ring] at hin
          have hmul := mul_le_mul_of_nonneg_right hin
            (show 0 ≤ sin (y-x)^2*sin (f x-x)*sin (f y-y) by positivity)
          have := hs0.ne'; have := hsx.ne'; have := hsy.ne'
          have hl: sin (y-f x)/(sin (f x-x)*sin (y-x)) *
              (sin (f y-x)/(sin (f y-y)*sin (y-x))) *
              (sin (y-x)^2*sin (f x-x)*sin (f y-y)) =
              sin (y-f x)*sin (f y-x) := by field_simp
          have hr: H^2*(sin (y-x)^2)⁻¹ *
              (sin (y-x)^2*sin (f x-x)*sin (f y-y)) =
              H^2*sin (f x-x)*sin (f y-y) := by field_simp
          rwa [hl, hr] at hmul
        have hsin_approx: ∀ ε > 0, ∃ a b: ℝ,
            ft u ≤ a ∧ a ≤ ft u+ε ∧ ft v ≤ b ∧ b ≤ ft v+ε ∧
            sin (v-a)*sin (b-u) ≤
              H^2*sin (a-u)*sin (b-v) := by
          intro ε hε
          obtain ⟨_, ⟨u', hu', rfl⟩, hu'lt⟩ := exists_lt_of_csInf_lt (hft_ne u)
            (lt_min hftu_lt (lt_add_of_pos_right _ hε))
          obtain ⟨_, ⟨v', hv', rfl⟩, hv'lt⟩ := exists_lt_of_csInf_lt (hft_ne v)
            (lt_min hftv_lt (lt_add_of_pos_right _ hε))
          have hu'ge: u ≤ u' := hu'; have hv'ge: v ≤ v' := hv'
          have hfu'v: f u' < v := lt_of_lt_of_le hu'lt (min_le_left _ _)
          have hfv'u: f v' < u+π := lt_of_lt_of_le hv'lt (min_le_left _ _)
          have hfu'gt: u' < f u' := by linarith [hf_lo u']
          have hfv'gt: v' < f v' := by linarith [hf_lo v']
          have hbase := hsin_form u' v' (by linarith) (by linarith)
            (hcot u' v' (by linarith) (by linarith))
          have htrig1: sin (f v'-u)*sin (f u'-u') ≤
              sin (f v'-u')*sin (f u'-u) := by
            have hid: sin (f v'-u')*sin (f u'-u) -
                sin (f v'-u)*sin (f u'-u') =
                sin (u'-u)*sin (f v'-f u') := by
              have e1: sin (f v'-u') = sin ((f v'-u)-(u'-u)) := by
                congr 1; ring
              have e2: sin (f u'-u') = sin ((f u'-u)-(u'-u)) := by
                congr 1; ring
              have e3: sin (f v'-f u') = sin ((f v'-u)-(f u'-u)) := by
                congr 1; ring
              rw [e1, e2, e3, sin_sub (f v'-u), sin_sub (f u'-u),
                sin_sub (f v'-u)]; ring
            linarith [mul_nonneg (sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ sin (u'-u))
              (sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ sin (f v'-f u'))]
          have htrig2: sin (v-f u')*sin (f v'-v') ≤
              sin (v'-f u')*sin (f v'-v) := by
            have hid: sin (v'-f u')*sin (f v'-v) -
                sin (v-f u')*sin (f v'-v') =
                sin (v'-v)*sin (f v'-f u') := by
              have e1: sin (v'-f u') = sin ((v-f u')+(v'-v)) := by
                congr 1; ring
              have e2: sin (f v'-v') = sin ((f v'-v)-(v'-v)) := by
                congr 1; ring
              have e3: sin (f v'-f u') = sin ((v-f u')+(f v'-v)) := by
                congr 1; ring
              rw [e1, e2, e3, sin_add (v-f u'), sin_sub (f v'-v),
                sin_add (v-f u')]; ring
            linarith [mul_nonneg (sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ sin (v'-v))
              (sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ sin (f v'-f u'))]
          have s1 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < f u'-u')
            (by linarith [hf_hi u'])
          have s2 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < f v'-v')
            (by linarith [hf_hi v'])
          have s3 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < f u'-u) (by linarith)
          have s4 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < f v'-v) (by linarith)
          have s5 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < v-f u') (by linarith)
          have s6 := sin_pos_of_pos_of_lt_pi (by linarith: 0 < f v'-u') (by linarith)
          have hprod := mul_le_mul htrig1 htrig2 (by positivity) (by positivity)
          refine ⟨f u', f v', csInf_le (hft_bdd u) ⟨u', hu', rfl⟩,
            hu'lt.le.trans (min_le_right _ _), csInf_le (hft_bdd v) ⟨v', hv', rfl⟩,
            hv'lt.le.trans (min_le_right _ _), ?_⟩
          refine le_of_mul_le_mul_right ?_ (mul_pos s1 s2)
          calc sin (v-f u')*sin (f v'-u) *
                (sin (f u'-u')*sin (f v'-v'))
              = (sin (f v'-u)*sin (f u'-u')) *
                (sin (v-f u')*sin (f v'-v')) := by ring
            _ ≤ (sin (f v'-u')*sin (f u'-u)) *
                (sin (v'-f u')*sin (f v'-v)) := hprod
            _ = sin (v'-f u')*sin (f v'-u') *
                (sin (f u'-u)*sin (f v'-v)) := by ring
            _ ≤ H^2*sin (f u'-u')*sin (f v'-v') *
                (sin (f u'-u)*sin (f v'-v)) :=
                mul_le_mul_of_nonneg_right hbase (by positivity)
            _ = (H^2*sin (f u'-u)*sin (f v'-v)) *
                (sin (f u'-u')*sin (f v'-v')) := by ring
        have hsin_ft: sin (v-ft u)*sin (ft v-u) ≤
            H^2*sin (ft u-u)*sin (ft v-v) := by
          choose an bn han1 han2 hbn1 hbn2 hnab using
            fun n: ℕ => hsin_approx (((n: ℝ)+1)⁻¹) (by positivity)
          have hinv0: Tendsto (fun n: ℕ => ((n: ℝ)+1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have han_t: Tendsto an atTop (𝓝 (ft u)) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using hinv0.const_add (ft u)) han1 han2
          have hbn_t: Tendsto bn atTop (𝓝 (ft v)) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using hinv0.const_add (ft v)) hbn1 hbn2
          exact le_of_tendsto_of_tendsto
            (((continuous_sin.tendsto _).comp (han_t.const_sub v)).mul
              ((continuous_sin.tendsto _).comp (hbn_t.sub_const u)))
            ((tendsto_const_nhds.mul
              ((continuous_sin.tendsto _).comp (han_t.sub_const u))).mul
              ((continuous_sin.tendsto _).comp (hbn_t.sub_const v)))
            (Eventually.of_forall hnab)
        have hs0 := sin_pos_of_pos_of_lt_pi huv0 huvπ
        have hsu := sin_pos_of_pos_of_lt_pi (hft_Ioo u).1 (hft_Ioo u).2
        have hsv := sin_pos_of_pos_of_lt_pi (hft_Ioo v).1 (hft_Ioo v).2
        dsimp [ct]; rw [hq_def, cot_sub_cot hsu.ne' hs0.ne', cot_add_cot hsv.ne' hs0.ne',
          one_add_cot_sq hs0.ne', show v-u-(ft u-u) = v-ft u by ring,
          show ft v-v+(v-u) = ft v-u by ring]
        have hdiv := div_le_div_of_nonneg_right hsin_ft
          (show 0 ≤ sin (ft u-u)*sin (ft v-v)*sin (v-u)^2 by positivity)
        have := hs0.ne'; have := hsu.ne'; have := hsv.ne'
        have hl: sin (v-ft u)*sin (ft v-u) /
            (sin (ft u-u)*sin (ft v-v)*sin (v-u)^2) =
            sin (v-ft u)/(sin (ft u-u)*sin (v-u)) *
              (sin (ft v-u)/(sin (ft v-v)*sin (v-u))) := by field_simp
        have hr: H^2*sin (ft u-u)*sin (ft v-v) /
            (sin (ft u-u)*sin (ft v-v)*sin (v-u)^2) =
            H^2*(sin (v-u)^2)⁻¹ := by field_simp
        rwa [hl, hr] at hdiv
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (by positivity)
    · by_cases h2: ct v ≤ -q
      · have hcu := hct_ge u; have hcv := hct_ge v
        exact (show (ct u-q)*(ct v+q) ≤ (c u-q)*(c v+q) by nlinarith).trans
          (hcot u v huv0 huvπ)
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)
  clear hf_lo; exact circle_cotangent_steklov hH hM hδ_pos hδ_half hft_mono hft_lo hft_hi hft_per
    hct_ge hct_bdd hct_per hct_meas hct_cot


-- The de Sitter slab bound in area coordinates.

noncomputable def dsCyl (p: ℝ×ℝ): ℝ×ℝ×ℝ :=
  (√(1+p.2^2)*cos p.1, √(1+p.2^2)*sin p.1, p.2)

def lorentzIP (w w': ℝ×ℝ×ℝ): ℝ :=
  w.1*w'.1+w.2.1*w'.2.1-w.2.2*w'.2.2

private noncomputable def dsNull (p: ℝ×ℝ): ℝ×ℝ×ℝ :=
  (-sin (2*p.1)*p.2-cos (2*p.1),
   cos (2*p.1)*p.2-sin (2*p.1),
   -p.2)

private lemma lorentzIP_dsNull (u c1 v c2: ℝ) :
    lorentzIP (dsNull (u, c1)) (dsNull (v, c2)) =
      1-2*((c1*c2+1)*sin (v-u)^2 +
        (c1-c2)*sin (v-u)*cos (v-u)) := by
  have hcos: cos (2*v)*cos (2*u)+sin (2*v)*sin (2*u) =
      1-2*sin (v-u)^2 := by
    rw [← cos_sub, show 2*v-2*u = 2*(v-u) by ring, cos_two_mul]
    linear_combination 2*cos_sq_add_sin_sq (v-u)
  have hsin: sin (2*v)*cos (2*u)-cos (2*v)*sin (2*u) =
      2*sin (v-u)*cos (v-u) := by
    rw [← sin_sub, show 2*v-2*u = 2*(v-u) by ring, sin_two_mul]
  dsimp [lorentzIP, dsNull]
  linear_combination (c1*c2+1)*hcos+(c2-c1)*hsin

private lemma lorentzIP_dsNull_iff {u c1 v c2 H: ℝ} (hsin: sin (v-u) ≠ 0) :
    |lorentzIP (dsNull (u, c1)) (dsNull (v, c2))| ≤ 1+2*H^2 ↔
      (let q := cos (v-u)/sin (v-u);
       -(1+H^2)*(1+q^2) ≤ (c1-q)*(c2+q) ∧
         (c1-q)*(c2+q) ≤ H^2*(1+q^2)) := by
  dsimp only
  set q: ℝ := cos (v-u)/sin (v-u)
  have hsq_pos: 0 < sin (v-u)^2 := sq_pos_of_ne_zero hsin
  have hid: lorentzIP (dsNull (u, c1)) (dsNull (v, c2)) =
      -1-2*(c1-q)*(c2+q)*sin (v-u)^2 := by
    rw [lorentzIP_dsNull]; dsimp [q]
    have hcs := sin_sq_add_cos_sq (v-u)
    field_simp; linear_combination -2*hcs
  rw [hid, abs_le, one_add_cot_sq hsin]
  constructor
  · rintro ⟨hlo, hhi⟩; constructor
    · have hm := mul_le_mul_of_nonneg_right
        (show -(1+H^2) ≤ (c1-q)*(c2+q)*sin (v-u)^2 by linarith)
        (inv_nonneg.mpr hsq_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one] at hm
    · have hm := mul_le_mul_of_nonneg_right
        (show (c1-q)*(c2+q)*sin (v-u)^2 ≤ H^2 by linarith)
        (inv_nonneg.mpr hsq_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one] at hm
  · rintro ⟨hlo, hhi⟩
    have m1 := mul_le_mul_of_nonneg_right hlo hsq_pos.le
    have m2 := mul_le_mul_of_nonneg_right hhi hsq_pos.le
    rw [mul_assoc (-(1+H^2)), inv_mul_cancel₀ hsq_pos.ne', mul_one] at m1
    rw [mul_assoc (H^2), inv_mul_cancel₀ hsq_pos.ne', mul_one] at m2
    constructor <;> linarith

private lemma ds_fiber_interval_nonempty {H M: ℝ} (hH: 0 < H) (hM: 0 < M)
    {G: Set (ℝ×ℝ)} (hGsub: G ⊆ Ico 0 π ×ˢ Icc (-M) M)
    (hGrel: ∀ p ∈ G, ∀ p' ∈ G, |lorentzIP (dsNull p) (dsNull p')| ≤ 1+2*H^2)
    (u0: ℝ) (hu0: u0 ∈ Ico 0 π) :
    ∃ x0 ∈ Icc (-M) M,
      ∀ p ∈ G, |lorentzIP (dsNull p) (dsNull (u0, x0))| ≤ 1+2*H^2 := by
  have hsin_ne: ∀ {a b: ℝ}, a ∈ Ico 0 π → b ∈ Ico 0 π → a ≠ b → sin (b-a) ≠ 0 := by
    intro a b ha hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])).ne'
    · rw [show b-a = -(a-b) by ring, sin_neg]
      exact neg_ne_zero.mpr
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hb.1, ha.2])).ne'
  let lo: ℝ → ℝ → ℝ := fun q c =>
    if q < c then max (-M) (-q-(1+H^2)*(1+q^2)/(c-q))
    else if c < q then max (-M) (-q-H^2*(1+q^2)/(q-c))
    else -M
  let hi: ℝ → ℝ → ℝ := fun q c =>
    if q < c then min M (-q+H^2*(1+q^2)/(c-q))
    else if c < q then min M (-q+(1+H^2)*(1+q^2)/(q-c))
    else M
  have hmem_back: ∀ (q c x: ℝ), lo q c ≤ x → x ≤ hi q c →
      -(1+H^2)*(1+q^2) ≤ (c-q)*(x+q) ∧
        (c-q)*(x+q) ≤ H^2*(1+q^2) := by
    intro q c x h1 h2; dsimp only [lo, hi] at h1 h2
    by_cases g1: q < c
    · rw [if_pos g1, max_le_iff] at h1; rw [if_pos g1, le_min_iff] at h2
      have hd: 0 < c-q := sub_pos.mpr g1
      constructor
      · have: -((1+H^2)*(1+q^2))/(c-q) ≤ x+q := by
          rw [neg_div]; linarith [h1.2]
        rw [div_le_iff₀ hd] at this; linarith
      · have: x+q ≤ H^2*(1+q^2)/(c-q) := by linarith [h2.2]
        rw [le_div_iff₀ hd] at this; linarith
    · rw [if_neg g1] at h1 h2
      by_cases g2: c < q
      · rw [if_pos g2, max_le_iff] at h1; rw [if_pos g2, le_min_iff] at h2
        have hd: 0 < q-c := sub_pos.mpr g2
        constructor
        · have: x+q ≤ (1+H^2)*(1+q^2)/(q-c) := by linarith [h2.2]
          rw [le_div_iff₀ hd] at this; linarith
        · have: -(H^2*(1+q^2))/(q-c) ≤ x+q := by
            rw [neg_div]; linarith [h1.2]
          rw [div_le_iff₀ hd] at this; linarith
      · rw [show c = q by linarith, sub_self, zero_mul]
        exact ⟨by nlinarith [sq_nonneg q], by positivity⟩
  have hsingle: ∀ (q c: ℝ), |c| ≤ M → -M ≤ hi q c ∧ lo q c ≤ M := by
    intro q c hc
    have ⟨hc1, hc2⟩ := abs_le.mp hc
    dsimp only [lo, hi]
    by_cases g1: q < c
    · rw [if_pos g1, if_pos g1, le_min_iff, max_le_iff]
      have ht: 0 < c-q := sub_pos.mpr g1
      refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
      · suffices 0 ≤ M-q+H^2*(1+q^2)/(c-q) by linarith
        rw [add_div' _ _ _ ht.ne']
        refine div_nonneg ?_ ht.le
        have: 0 ≤ (M-c)*(c-q) := mul_nonneg (by linarith) ht.le
        have: 0 < H^2*(1+q^2) := by positivity
        nlinarith [sq_nonneg (c-q)]
      · suffices 0 ≤ M+q+(1+H^2)*(1+q^2)/(c-q) by linarith
        rw [add_div' _ _ _ ht.ne']
        refine div_nonneg ?_ ht.le
        have: 0 ≤ (M-c)*(c-q) := mul_nonneg (by linarith) ht.le
        have: 0 < H^2*(1+q^2) := by positivity
        nlinarith [sq_nonneg c]
    · rw [if_neg g1, if_neg g1]
      by_cases g2: c < q
      · rw [if_pos g2, if_pos g2, le_min_iff, max_le_iff]
        have ht: 0 < q-c := sub_pos.mpr g2
        refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
        · suffices 0 ≤ M-q+(1+H^2)*(1+q^2)/(q-c) by linarith
          rw [add_div' _ _ _ ht.ne']
          refine div_nonneg ?_ ht.le
          have: 0 ≤ (M+c)*(q-c) := mul_nonneg (by linarith) ht.le
          have: 0 < H^2*(1+q^2) := by positivity
          nlinarith [sq_nonneg c]
        · suffices 0 ≤ M+q+H^2*(1+q^2)/(q-c) by linarith
          rw [add_div' _ _ _ ht.ne']
          refine div_nonneg ?_ ht.le
          have: 0 ≤ (M+c)*(q-c) := mul_nonneg (by linarith) ht.le
          have: 0 < H^2*(1+q^2) := by positivity
          nlinarith [sq_nonneg (q-c)]
      · rw [if_neg g2, if_neg g2]; exact ⟨by linarith, by linarith⟩
  have hpair: ∀ p1 ∈ G, ∀ p2 ∈ G, p1.1 ≠ u0 → p2.1 ≠ u0 →
      lo (cos (u0-p1.1)/sin (u0-p1.1)) p1.2 ≤
        hi (cos (u0-p2.1)/sin (u0-p2.1)) p2.2 := by
    rintro ⟨u1, c1⟩ hp1 ⟨u2, c2⟩ hp2 hu1 hu2
    dsimp only
    set q1 := cos (u0-u1)/sin (u0-u1)
    set q2 := cos (u0-u2)/sin (u0-u2)
    have hs1 := hsingle q1 c1 (abs_le.mpr (hGsub hp1).2)
    have hs2 := hsingle q2 c2 (abs_le.mpr (hGsub hp2).2)
    by_cases hu12: u1 = u2
    · subst hu12
      change lo q1 c1 ≤ hi q1 c2
      have hs2': -M ≤ hi q1 c2 := hs2.1
      by_cases g1: q1 < c1
      · by_cases g2: q1 < c2
        · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_pos g1] at hs1r
          dsimp only [lo, hi] at hs2' ⊢
          rw [if_pos g1]; rw [if_pos g2] at hs2' ⊢
          rw [max_le_iff, le_min_iff, le_min_iff]
          refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
          have: 0 < (1+H^2)*(1+q1^2)/(c1-q1) := div_pos (by positivity) (by linarith)
          have: 0 < H^2*(1+q1^2)/(c2-q1) := div_pos (by positivity) (by linarith)
          linarith
        · by_cases g2': c2 < q1
          · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_pos g1] at hs1r
            dsimp only [lo, hi] at hs2' ⊢
            rw [if_pos g1]; rw [if_neg g2, if_pos g2'] at hs2' ⊢
            rw [max_le_iff, le_min_iff, le_min_iff]
            refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
            have: 0 < (1+H^2)*(1+q1^2)/(c1-q1) :=
              div_pos (by positivity) (by linarith)
            have: 0 < (1+H^2)*(1+q1^2)/(q1-c2) :=
              div_pos (by positivity) (by linarith)
            linarith
          · dsimp only [hi]; rw [if_neg g2, if_neg g2']; exact hs1.2
      · by_cases g1': c1 < q1
        · by_cases g2: q1 < c2
          · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_neg g1, if_pos g1'] at hs1r
            dsimp only [lo, hi] at hs2' ⊢
            rw [if_neg g1, if_pos g1']; rw [if_pos g2] at hs2' ⊢
            rw [max_le_iff, le_min_iff, le_min_iff]
            refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
            have: 0 < H^2*(1+q1^2)/(q1-c1) := div_pos (by positivity) (by linarith)
            have: 0 < H^2*(1+q1^2)/(c2-q1) := div_pos (by positivity) (by linarith)
            linarith
          · by_cases g2': c2 < q1
            · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_neg g1, if_pos g1'] at hs1r
              dsimp only [lo, hi] at hs2' ⊢
              rw [if_neg g1, if_pos g1']; rw [if_neg g2, if_pos g2'] at hs2' ⊢
              rw [max_le_iff, le_min_iff, le_min_iff]
              refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
              have: 0 < H^2*(1+q1^2)/(q1-c1) := div_pos (by positivity) (by linarith)
              have: 0 < (1+H^2)*(1+q1^2)/(q1-c2) :=
                div_pos (by positivity) (by linarith)
              linarith
            · dsimp only [hi]; rw [if_neg g2, if_neg g2']; exact hs1.2
        · dsimp only [lo]; rw [if_neg g1, if_neg g1']; exact hs2'
    · have hs10 := hsin_ne (hGsub hp1).1 hu0 hu1
      have hs20 := hsin_ne (hGsub hp2).1 hu0 hu2
      have hs12 := hsin_ne (hGsub hp1).1 (hGsub hp2).1 hu12
      set D := q2-q1
      have hD_ne: D ≠ 0 := fun he => by
        have hct := cot_sub_cot hs20 hs10
        change D = _ at hct
        rw [he, show u0-u1-(u0-u2) = u2-u1 by ring] at hct
        exact hs12 ((div_eq_zero_iff.mp hct.symm).resolve_right (mul_ne_zero hs20 hs10))
      set q12 := cos (u2-u1)/sin (u2-u1)
      have hq12: q12 = (q1*q2+1)/D := by
        have hs10': sin (u0-u1) ≠ 0 := hs10
        have hs20': sin (u0-u2) ≠ 0 := hs20
        have hs12': sin (u2-u1) ≠ 0 := hs12
        have hsin_eq: sin (u2-u1) =
            sin (u0-u1)*cos (u0-u2)-cos (u0-u1)*sin (u0-u2) := by
          rw [← sin_sub]; congr 1; ring
        have hcos_eq: cos (u2-u1) =
            cos (u0-u1)*cos (u0-u2)+sin (u0-u1)*sin (u0-u2) := by
          rw [← cos_sub]; congr 1; ring
        have hD_eq: D = sin (u2-u1)/(sin (u0-u2)*sin (u0-u1)) := by
          dsimp [D, q1, q2]; rw [hsin_eq]; field_simp [hs10', hs20']
        rw [hD_eq]; dsimp [q12, q1, q2]
        field_simp [hs10', hs20', hs12']
        rw [hcos_eq]
      set P1 := 1+q1^2
      set P2 := 1+q2^2
      have hP1: 0 < P1 := by dsimp [P1]; positivity
      have hP2: 0 < P2 := by dsimp [P2]; positivity
      have h1q12: 1+q12^2 = P1*P2/D^2 := by
        rw [hq12, div_pow, one_add_div (pow_ne_zero 2 hD_ne)]
        congr 1; dsimp [P1, P2, D]; ring
      have ⟨hrel_lo, hrel_hi⟩ := (lorentzIP_dsNull_iff hs12).mp (hGrel _ hp1 _ hp2)
      have hl_id: (c1-q12)*(c2+q12)*D^2 =
          (D*(c1-q1)-P1)*(D*(c2-q2)+P2) := by
        have h1: (c1-q12)*D = D*c1-(q1*q2+1) := by
          rw [hq12, sub_mul, div_mul_cancel₀ _ hD_ne]; ring
        have h2: (c2+q12)*D = D*c2+(q1*q2+1) := by
          rw [hq12, add_mul, div_mul_cancel₀ _ hD_ne]; ring
        calc (c1-q12)*(c2+q12)*D^2
            = ((c1-q12)*D)*((c2+q12)*D) := by ring
          _ = (D*c1-(q1*q2+1))*(D*c2+(q1*q2+1)) := by rw [h1, h2]
          _ = (D*(c1-q1)-P1)*(D*(c2-q2)+P2) := by dsimp [P1, P2, D]; ring
      have hrel_hi': (D*(c1-q1)-P1)*(D*(c2-q2)+P2) ≤ H^2*P1*P2 := by
        have hm := mul_le_mul_of_nonneg_right hrel_hi (sq_nonneg D)
        rw [hl_id, h1q12, show H^2*(P1*P2/D^2)*D^2 = H^2*P1*P2 by
          field_simp] at hm
        exact hm
      have hrel_lo': -(1+H^2)*P1*P2 ≤ (D*(c1-q1)-P1)*(D*(c2-q2)+P2) := by
        have hm := mul_le_mul_of_nonneg_right hrel_lo (sq_nonneg D)
        rw [hl_id, h1q12, show -(1+H^2)*(P1*P2/D^2)*D^2 =
          -(1+H^2)*P1*P2 by field_simp] at hm
        exact hm
      have hdiv_step: ∀ {α β u v: ℝ}, 0 < u → 0 < v →
          D*u*v ≤ α*v+β*u → -q1-α/u ≤ -q2+β/v := by
        intro α β u v hu hv hle
        have: q2-q1 ≤ β/v+α/u := by
          rw [div_add_div _ _ hv.ne' hu.ne', le_div_iff₀ (mul_pos hv hu)]
          dsimp [D] at hle; linarith
        linarith
      dsimp only [lo, hi]
      by_cases g1: q1 < c1
      · rw [if_pos g1]
        have hA: 0 < c1-q1 := sub_pos.mpr g1
        have hs1' := hs1.2; dsimp only [lo] at hs1'; rw [if_pos g1] at hs1'
        by_cases g2: q2 < c2
        · rw [if_pos g2, max_le_iff, le_min_iff, le_min_iff]
          have hB: 0 < c2-q2 := sub_pos.mpr g2
          have hs2' := hs2.1; dsimp only [hi] at hs2'; rw [if_pos g2, le_min_iff] at hs2'
          refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
          rcases lt_or_gt_of_ne hD_ne with hDn | hDp
          · have: D*(c1-q1)*(c2-q2) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
            linarith [show 0 < (1+H^2)*P1*(c2-q2)+H^2*P2*(c1-q1) by positivity]
          · by_cases hDA: D*(c1-q1) ≤ P1
            · linarith [mul_le_mul_of_nonneg_right hDA hB.le,
                show 0 < H^2*P1*(c2-q2)+H^2*P2*(c1-q1) by positivity]
            · have hpA: 0 < (1+H^2)*P2*(D*(c1-q1)-P1) :=
                mul_pos (by positivity) (by linarith)
              have hpB: 0 < H^2*P1*(D*(c2-q2)) := by positivity
              have hid0: D*(D*(c1-q1)*(c2-q2)-(1+H^2)*P1*(c2-q2) -
                  H^2*P2*(c1-q1)) =
                  ((D*(c1-q1)-P1)*(D*(c2-q2)+P2)-H^2*P1*P2) -
                  (1+H^2)*P2*(D*(c1-q1)-P1)-H^2*P1*(D*(c2-q2)) := by ring
              have hle0: D*(D*(c1-q1)*(c2-q2)-(1+H^2)*P1*(c2-q2) -
                  H^2*P2*(c1-q1)) ≤ 0 := by linarith [hrel_hi', hid0]
              linarith [nonpos_of_mul_nonpos_right hle0 hDp]
        · rw [if_neg g2]
          by_cases g2': c2 < q2
          · rw [if_pos g2', max_le_iff, le_min_iff, le_min_iff]
            have hB: 0 < q2-c2 := sub_pos.mpr g2'
            have hs2' := hs2.1; dsimp only [hi] at hs2'
            rw [if_neg g2, if_pos g2', le_min_iff] at hs2'
            refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
            rcases lt_or_gt_of_ne hD_ne with hDn | hDp
            · have: D*(c1-q1)*(q2-c2) < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
              linarith [show 0 < (1+H^2)*P1*(q2-c2) +
                (1+H^2)*P2*(c1-q1) by positivity]
            · by_cases hDA: D*(c1-q1) ≤ P1
              · linarith [mul_le_mul_of_nonneg_right hDA hB.le,
                  show 0 < H^2*P1*(q2-c2)+(1+H^2)*P2*(c1-q1) by positivity]
              · by_cases hDB: D*(q2-c2) ≤ P2
                · have := mul_le_mul_of_nonneg_left hDB hA.le
                  linarith [show 0 < (1+H^2)*P1*(q2-c2)+H^2*P2*(c1-q1) by
                    positivity]
                · have p1: 0 < H^2*P1*(D*(q2-c2)-P2) :=
                    mul_pos (by positivity) (by linarith)
                  have p2: 0 < H^2*P2*(D*(c1-q1)) := by positivity
                  have hid0: D*(D*(c1-q1)*(q2-c2)-(1+H^2)*P1*(q2-c2) -
                      (1+H^2)*P2*(c1-q1)) =
                      (-(1+H^2)*P1*P2-(D*(c1-q1)-P1)*(D*(c2-q2)+P2)) -
                      H^2*P1*(D*(q2-c2)-P2)-H^2*P2*(D*(c1-q1)) := by ring
                  have hle0: D*(D*(c1-q1)*(q2-c2)-(1+H^2)*P1*(q2-c2) -
                      (1+H^2)*P2*(c1-q1)) ≤ 0 := by linarith [hrel_lo', hid0]
                  linarith [nonpos_of_mul_nonpos_right hle0 hDp]
          · rw [if_neg g2']; exact hs1'
      · rw [if_neg g1]
        by_cases g1': c1 < q1
        · rw [if_pos g1']
          have hA: 0 < q1-c1 := sub_pos.mpr g1'
          have hs1' := hs1.2; dsimp only [lo] at hs1'; rw [if_neg g1, if_pos g1'] at hs1'
          by_cases g2: q2 < c2
          · rw [if_pos g2, max_le_iff, le_min_iff, le_min_iff]
            have hB: 0 < c2-q2 := sub_pos.mpr g2
            have hs2' := hs2.1; dsimp only [hi] at hs2'; rw [if_pos g2, le_min_iff] at hs2'
            refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
            rcases lt_or_gt_of_ne hD_ne with hDn | hDp
            · have: D*(q1-c1)*(c2-q2) < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
              linarith [show 0 < H^2*P1*(c2-q2)+H^2*P2*(q1-c1) by positivity]
            · have hp1: 0 < D*(q1-c1)*P2 := by positivity
              have hp3: 0 < D^2*(q1-c1)*(c2-q2) := by positivity
              have hid0: P1*(D*(c2-q2)-H^2*P2) =
                  (-(1+H^2)*P1*P2-(D*(c1-q1)-P1)*(D*(c2-q2)+P2)) -
                  D^2*(q1-c1)*(c2-q2)-D*(q1-c1)*P2 := by ring
              have hleB: D*(c2-q2) ≤ H^2*P2 :=
                sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith [hrel_lo', hid0]) hP1)
              have hm: D*(c2-q2)*(q1-c1) ≤ H^2*P2*(q1-c1) :=
                mul_le_mul_of_nonneg_right hleB hA.le
              linarith [show 0 < H^2*P1*(c2-q2) by positivity,
                show D*(q1-c1)*(c2-q2) = D*(c2-q2)*(q1-c1) by ring]
          · rw [if_neg g2]
            by_cases g2': c2 < q2
            · rw [if_pos g2', max_le_iff, le_min_iff, le_min_iff]
              have hB: 0 < q2-c2 := sub_pos.mpr g2'
              have hs2' := hs2.1; dsimp only [hi] at hs2'
              rw [if_neg g2, if_pos g2', le_min_iff] at hs2'
              refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
              rcases lt_or_gt_of_ne hD_ne with hDn | hDp
              · have: D*(q1-c1)*(q2-c2) < 0 :=
                  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
                linarith [show 0 < H^2*P1*(q2-c2) +
                  (1+H^2)*P2*(q1-c1) by positivity]
              · by_cases hDB: D*(q2-c2) ≤ P2
                · have := mul_le_mul_of_nonneg_left hDB hA.le
                  linarith [show 0 < H^2*P1*(q2-c2)+H^2*P2*(q1-c1) by positivity]
                · have hpB: 0 < (1+H^2)*P1*(D*(q2-c2)-P2) :=
                    mul_pos (by positivity) (by linarith)
                  have hpA: 0 < H^2*P2*(D*(q1-c1)) := by positivity
                  have hid0: D*(D*(q1-c1)*(q2-c2)-H^2*P1*(q2-c2) -
                      (1+H^2)*P2*(q1-c1)) =
                      ((D*(c1-q1)-P1)*(D*(c2-q2)+P2)-H^2*P1*P2) -
                      (1+H^2)*P1*(D*(q2-c2)-P2)-H^2*P2*(D*(q1-c1)) := by
                        ring
                  have hle0: D*(D*(q1-c1)*(q2-c2)-H^2*P1*(q2-c2) -
                      (1+H^2)*P2*(q1-c1)) ≤ 0 := by linarith [hrel_hi', hid0]
                  linarith [nonpos_of_mul_nonpos_right hle0 hDp]
            · rw [if_neg g2']; exact hs1'
        · rw [if_neg g1']; exact hs2.1
  let Lset: Set ℝ := insert (-M)
    {y: ℝ | ∃ p ∈ G, p.1 ≠ u0 ∧ y = lo (cos (u0-p.1)/sin (u0-p.1)) p.2}
  have hLne: Lset.Nonempty := ⟨-M, mem_insert _ _⟩
  have hLub: ∀ y ∈ Lset, y ≤ M := by
    rintro y (rfl | ⟨p, hp, -, rfl⟩)
    · linarith
    · exact (hsingle _ _ (abs_le.mpr (hGsub hp).2)).2
  have hLbdd: BddAbove Lset := ⟨M, hLub⟩
  let x0: ℝ := sSup Lset
  refine ⟨x0, ⟨le_csSup hLbdd (mem_insert _ _), csSup_le hLne hLub⟩, ?_⟩
  rintro ⟨u, c⟩ hp
  by_cases hu: u = u0
  · subst hu; rw [lorentzIP_dsNull, sub_self, sin_zero]
    norm_num; positivity
  · rw [lorentzIP_dsNull_iff (hsin_ne (hGsub hp).1 hu0 hu)]
    refine hmem_back _ c x0 (le_csSup hLbdd (Or.inr ⟨(u, c), hp, hu, rfl⟩)) (csSup_le hLne ?_)
    rintro y (rfl | ⟨p1, hp1, hp1u, rfl⟩)
    · exact (hsingle _ _ (abs_le.mpr (hGsub hp).2)).1
    · exact hpair p1 hp1 (u, c) hp hp1u hu

theorem de_sitter_slab_ineq {F: Set (ℝ×ℝ)} {H: ℝ}
    (hFm: MeasurableSet F) (hFsub: F ⊆ Ico 0 (2*π) ×ˢ univ) (hH: 0 ≤ H)
    (hlip: ∀ p ∈ F, ∀ q ∈ F, |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1+2*H^2) :
    volume F ≤ ofReal (4*π*H) := by
  suffices hcase: ∀ (H' M: ℝ) (FM: Set (ℝ×ℝ)),
      0 < H' → 0 < M → MeasurableSet FM → FM ⊆ Ico 0 (2*π) ×ˢ Icc (-M) M →
      (∀ p ∈ FM, ∀ q ∈ FM, |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1+2*H'^2) →
      volume FM ≤ ofReal (4*π*H') by
    have hpos: ∀ H': ℝ, 0 < H' → H ≤ H' → volume F ≤ ofReal (4*π*H') := by
      intro H' hH'0 hHH'
      let Fn: ℕ → Set (ℝ×ℝ) := fun n =>
        F ∩ Ico 0 (2*π) ×ˢ Icc (-((n: ℝ)+1)) ((n: ℝ)+1)
      have hmono: Monotone Fn := fun m n hmn p hp =>
        ⟨hp.1, hp.2.1, ⟨by linarith [hp.2.2.1, (Nat.cast_le (α := ℝ)).mpr hmn],
          by linarith [hp.2.2.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩⟩
      have hunion: (⋃ n, Fn n) = F := by
        ext p; simp only [mem_iUnion, Fn, mem_inter_iff, mem_prod, mem_Icc]
        refine ⟨fun ⟨_, h, _⟩ => h, fun hp => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
        have := abs_le.mp hn.le
        exact ⟨n, hp, (hFsub hp).1, by linarith, by linarith⟩
      rw [← hunion, hmono.measure_iUnion]
      exact iSup_le fun n => hcase H' ((n: ℝ)+1) (Fn n) hH'0 (by positivity)
        (hFm.inter (measurableSet_Ico.prod measurableSet_Icc)) inter_subset_right
        fun p hp q hq => (hlip p hp.1 q hq.1).trans (by nlinarith)
    rcases eq_or_lt_of_le hH with rfl | hHpos
    · have h0: Tendsto (fun n: ℕ => ((n: ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht: Tendsto (fun n: ℕ => ofReal (4*π*((n: ℝ)+1)⁻¹)) atTop
          (𝓝 (ofReal (4*π*0))) :=
        continuous_ofReal.continuousAt.tendsto.comp (h0.const_mul (4*π))
      exact ge_of_tendsto ht (Eventually.of_forall fun n => hpos _ (by positivity) (by positivity))
    · exact hpos H hHpos le_rfl
  clear hFm hFsub hH hlip F H
  intro H M FM hH hM hFMm hFMsub hlip
  let β: ℝ → ℝ := fun c => arccot c+π/2
  let Ψ: ℝ×ℝ → ℝ×ℝ := fun q =>
    (if 2*q.1+β q.2 < 2*π then 2*q.1+β q.2 else 2*q.1+β q.2-2*π, -q.2)
  have hβ_b: ∀ c, π/2 < β c ∧ β c < 3*π/2 := fun c =>
    ⟨by dsimp [β]; linarith [arccot_pos c], by dsimp [β]; linarith [arccot_lt_pi c]⟩
  have hΨ_eq: ∀ q: ℝ×ℝ, dsCyl (Ψ q) = dsNull q := by
    rintro ⟨u, c⟩
    have hcos_eq: cos (Ψ (u, c)).1 = cos (2*u+β c) := by
      dsimp [Ψ]; exact if h: _ then if_pos h ▸ rfl else if_neg h ▸ cos_sub_two_pi _
    have hsin_eq: sin (Ψ (u, c)).1 = sin (2*u+β c) := by
      dsimp [Ψ]; exact if h: _ then if_pos h ▸ rfl else if_neg h ▸ sin_sub_two_pi _
    have: √(1+c^2) ≠ 0 := by positivity
    dsimp [dsCyl, dsNull]
    rw [hcos_eq, hsin_eq, show (-c)^2 = c^2 by ring]
    dsimp only [β]
    rw [← add_assoc, cos_add_pi_div_two, sin_add_pi_div_two,
      sin_add, cos_add, sin_arccot, cos_arccot]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> (field_simp; try ring)
  have hΨ_meas: Measurable Ψ := by
    have hlin: Measurable fun q: ℝ×ℝ => 2*q.1+β q.2 := by dsimp [β, arccot]; fun_prop
    exact (Measurable.ite (measurableSet_lt hlin measurable_const)
      hlin (hlin.sub measurable_const)).prodMk measurable_snd.neg
  let GM: Set (ℝ×ℝ) := (Ico 0 π ×ˢ Icc (-M) M) ∩ Ψ ⁻¹' FM
  have hGMm: MeasurableSet GM :=
    (measurableSet_Ico.prod measurableSet_Icc).inter (hFMm.preimage hΨ_meas)
  have hvol_eq: volume FM = 2*volume GM := by
    have h1d: ∀ (c: ℝ) (S: Set ℝ), MeasurableSet S →
        volume (Ico (0: ℝ) (2*π) ∩ S) =
          2*volume {u ∈ Ico (0: ℝ) π | (Ψ (u, c)).1 ∈ S} := by
      intro c S hSm
      have ⟨hβ1, hβ2⟩ := hβ_b c
      let u1: ℝ := (2*π-β c)/2
      have hu1_0: 0 < u1 := by dsimp [u1]; linarith
      have hu1_π: u1 < π := by dsimp [u1]; linarith
      let A1: Set ℝ := {u ∈ Ico (0: ℝ) u1 | 2*u+β c ∈ S}
      let A2: Set ℝ := {u ∈ Ico u1 π | 2*u+β c-2*π ∈ S}
      have hsplit_u: {u ∈ Ico (0: ℝ) π | (Ψ (u, c)).1 ∈ S} = A1 ∪ A2 := by
        ext u; dsimp [A1, A2, Ψ]; constructor
        · rintro ⟨⟨h0, hπ⟩, hs⟩
          by_cases hlt: 2*u+β c < 2*π
          · rw [if_pos hlt] at hs; exact Or.inl ⟨⟨h0, by dsimp [u1]; linarith⟩, hs⟩
          · rw [if_neg hlt] at hs; exact Or.inr ⟨⟨by dsimp [u1]; linarith, hπ⟩, hs⟩
        · rintro (⟨⟨h0, h1⟩, hs⟩ | ⟨⟨h1, hπ⟩, hs⟩)
          · exact ⟨⟨h0, h1.trans hu1_π⟩, by rwa [if_pos (by dsimp [u1] at h1; linarith)]⟩
          · exact ⟨⟨hu1_0.le.trans h1, hπ⟩, by rwa [if_neg (by dsimp [u1] at h1; linarith)]⟩
      have himg1: (fun u: ℝ => 2*u+β c) '' A1 = Ico (β c) (2*π) ∩ S := by
        ext φ; constructor
        · rintro ⟨u, ⟨⟨h0, h1⟩, hs⟩, rfl⟩
          exact ⟨⟨by linarith, by dsimp [u1] at h1; linarith⟩, hs⟩
        · rintro ⟨⟨h1, h2⟩, hs⟩
          refine ⟨(φ-β c)/2, ⟨⟨by linarith, by dsimp [u1]; linarith⟩, ?_⟩, by ring⟩
          convert hs using 1; ring
      have himg2: (fun u: ℝ => 2*u+(β c-2*π)) '' A2 = Ico 0 (β c) ∩ S := by
        ext φ; constructor
        · rintro ⟨u, ⟨⟨h1, h2⟩, hs⟩, rfl⟩
          exact ⟨⟨by dsimp [u1] at h1; linarith, by linarith⟩, by convert hs using 1; ring⟩
        · rintro ⟨⟨h1, h2⟩, hs⟩
          refine ⟨(φ+2*π-β c)/2, ⟨⟨by dsimp [u1]; linarith, by linarith⟩, ?_⟩, by ring⟩
          convert hs using 1; ring
      have hsplit_φ: Ico (0: ℝ) (2*π) ∩ S = (Ico 0 (β c) ∩ S) ∪ (Ico (β c) (2*π) ∩ S) := by
        ext φ; constructor
        · rintro ⟨⟨h0, h2⟩, hs⟩
          rcases lt_or_ge φ (β c) with h | h
          · exact Or.inl ⟨⟨h0, h⟩, hs⟩
          · exact Or.inr ⟨⟨h, h2⟩, hs⟩
        · rintro (⟨⟨h0, h1⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
          · exact ⟨⟨h0, by linarith⟩, hs⟩
          · exact ⟨⟨by linarith, h2⟩, hs⟩
      have haff: ∀ (d: ℝ) (T: Set ℝ),
          volume ((fun u: ℝ => 2*u+d) '' T) = 2*volume T := fun d T => by
        have heq: (fun u: ℝ => 2*u+d) '' T = (fun v: ℝ => v+d) '' ((2: ℝ)•T) := by
          ext φ; simp only [mem_image, mem_smul_set, smul_eq_mul]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨2*x, ⟨x, hx, rfl⟩, h⟩,
            fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩⟩
        rw [heq, image_add_right, measure_preimage_add_right, Measure.addHaar_smul]
        simp [ofReal_ofNat]
      have hdisj_φ: Disjoint (Ico 0 (β c) ∩ S) (Ico (β c) (2*π) ∩ S) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2.not_ge h2.1.1
      have hdisj_u: Disjoint A1 A2 :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2.not_ge h2.1.1
      rw [hsplit_φ, measure_union hdisj_φ (measurableSet_Ico.inter hSm), ← himg1, ← himg2,
        haff, haff, hsplit_u,
        measure_union hdisj_u (measurableSet_Ico.inter (hSm.preimage (by fun_prop))),
        mul_add, add_comm]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hFMm, Measure.prod_apply_symm hGMm,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hGMm),
      ← (Measure.measurePreserving_neg (volume: Measure ℝ)).lintegral_comp
        (measurable_measure_prodMk_right hFMm)]
    refine lintegral_congr fun c => ?_
    by_cases hc: c ∈ Icc (-M) M
    · have hS: MeasurableSet {φ: ℝ | (φ, -c) ∈ FM} :=
        hFMm.preimage (measurable_id.prodMk measurable_const)
      have hl: (Prod.mk · (-c)) ⁻¹' FM = Ico (0: ℝ) (2*π) ∩ {φ | (φ, -c) ∈ FM} := by
        ext φ; exact ⟨fun h => ⟨(hFMsub h).1, h⟩, fun h => h.2⟩
      have hr: (Prod.mk · c) ⁻¹' GM =
          {u ∈ Ico (0: ℝ) π | (Ψ (u, c)).1 ∈ {φ | (φ, -c) ∈ FM}} := by
        ext u; change (u ∈ Ico 0 π ∧ c ∈ Icc (-M) M) ∧ ((Ψ (u, c)).1, -c) ∈ FM ↔ _
        simp [hc]
      rw [hl, hr]; exact h1d c _ hS
    · have hl: (Prod.mk · (-c)) ⁻¹' FM = ∅ := by
        ext φ; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨by linarith [(hFMsub h).2.2], by linarith [(hFMsub h).2.1]⟩
      have hr: (Prod.mk · c) ⁻¹' GM = ∅ := by
        ext u; simp only [GM, mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
        exact fun h => hc h.1.2
      simp [hl, hr]

  let Comp: Set (Set (ℝ×ℝ)) :=
    {G | GM ⊆ G ∧ G ⊆ Ico 0 π ×ˢ Icc (-M) M ∧
      ∀ p ∈ G, ∀ q ∈ G, |lorentzIP (dsNull p) (dsNull q)| ≤ 1+2*H^2}
  have hGM_comp: GM ∈ Comp := ⟨Subset.rfl, inter_subset_left, fun p hp q hq => by
    rw [← hΨ_eq p, ← hΨ_eq q]; exact hlip _ hp.2 _ hq.2⟩
  have hchain: ∀ C ⊆ Comp, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ Comp, ∀ G ∈ C, G ⊆ ub := by
    clear hβ_b hΨ_eq hΨ_meas; intro C hC hch ⟨G0, hG0⟩
    refine ⟨⋃₀ C, ⟨(hC hG0).1.trans (subset_sUnion_of_mem hG0),
      sUnion_subset fun G hG => (hC hG).2.1, ?_⟩, fun G hG => subset_sUnion_of_mem hG⟩
    rintro p ⟨G1, hG1, hp1⟩ q ⟨G2, hG2, hq2⟩
    rcases hch.total hG1 hG2 with h12 | h21
    · exact (hC hG2).2.2 p (h12 hp1) q hq2
    · exact (hC hG1).2.2 p hp1 q (h21 hq2)
  obtain ⟨Gs, hGM_Gs, hGs_max⟩ := zorn_subset_nonempty Comp hchain GM hGM_comp
  obtain ⟨_, hGs_sub, hGs_rel⟩ := hGs_max.prop
  have hGs_fiber: ∀ u ∈ Ico (0: ℝ) π, ∃ c ∈ Icc (-M) M, (u, c) ∈ Gs := by
    clear hβ_b hΨ_eq hΨ_meas hchain; intro u hu
    obtain ⟨x0, hx0, hrel0⟩ := ds_fiber_interval_nonempty hH hM hGs_sub hGs_rel u hu
    have hins: insert (u, x0) Gs ∈ Comp :=
      ⟨hGM_Gs.trans (subset_insert _ _), insert_subset ⟨hu, hx0⟩ hGs_sub, by
        rintro p (rfl | hp) q (rfl | hq)
        · rw [lorentzIP_dsNull, sub_self, sin_zero]; norm_num; positivity
        · rw [show lorentzIP (dsNull (u, x0)) (dsNull q) =
            lorentzIP (dsNull q) (dsNull (u, x0)) by dsimp [lorentzIP]; ring]
          exact hrel0 q hq
        · exact hrel0 p hp
        · exact hGs_rel p hp q hq⟩
    exact ⟨x0, hx0, hGs_max.le_of_ge hins (subset_insert _ _) (mem_insert _ _)⟩

  let modPi: ℝ → ℝ := fun u => u-(⌊u/π⌋: ℝ)*π
  have hmod_mem: ∀ u, modPi u ∈ Ico 0 π := fun u =>
    ⟨by have := (le_div_iff₀ pi_pos).mp (Int.floor_le (u/π)); dsimp [modPi]; linarith,
     by have :=
       (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (u/π)); dsimp [modPi]; linarith⟩
  have hmod_id: ∀ u ∈ Ico (0: ℝ) π, modPi u = u := fun u hu => by
    have h0: ⌊u/π⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by simpa using div_nonneg hu.1 pi_pos.le,
        by simpa using (div_lt_one pi_pos).mpr hu.2⟩
    simp [modPi, h0]
  have hmod_per: ∀ u, modPi (u+π) = modPi u := fun u => by
    dsimp [modPi]
    rw [show (u+π)/π = u/π+1 by field_simp, Int.floor_add_one]; push_cast; ring
  have hmod_cot: ∀ u v: ℝ, 0 < v-u → v-u < π →
      sin (modPi v-modPi u) ≠ 0 ∧
      cos (modPi v-modPi u)/sin (modPi v-modPi u) =
        cos (v-u)/sin (v-u) := by
    intro u v h0 hπ
    let k: ℤ := ⌊u/π⌋-⌊v/π⌋
    have hdiff: modPi v-modPi u = v-u+(k: ℝ)*π := by dsimp [modPi, k]; push_cast; ring
    have hsp := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    have hshift: ∀ m: ℤ, sin (v-u+(m: ℝ)*π) ≠ 0 ∧
        cos (v-u+(m: ℝ)*π)/sin (v-u+(m: ℝ)*π) =
          cos (v-u)/sin (v-u) := by
      intro m; induction m with
      | zero => simp [hsp]
      | succ m ih =>
        rw [show v-u+(((m: ℤ)+1: ℤ): ℝ)*π =
              v-u+((m: ℤ): ℝ)*π+π by push_cast; ring,
          sin_add_pi, cos_add_pi, neg_div_neg_eq]
        exact ⟨neg_ne_zero.mpr ih.1, ih.2⟩
      | pred m ih =>
        rw [show v-u+((-(m: ℤ)-1: ℤ): ℝ)*π =
              v-u+((-(m: ℤ): ℤ): ℝ)*π-π by push_cast; ring,
          sin_sub_pi, cos_sub_pi, neg_div_neg_eq]
        exact ⟨neg_ne_zero.mpr ih.1, ih.2⟩
    rw [hdiff]; exact hshift k
  have hsup_cot: ∀ (S: ℝ → Set ℝ), (∀ u, (S u).Nonempty) → (∀ u, S u ⊆ Icc (-M) M) →
      (∀ u v, 0 < v-u → v-u < π → ∀ c1 ∈ S u, ∀ c2 ∈ S v,
        let q := cos (v-u)/sin (v-u)
        (c1-q)*(c2+q) ≤ H^2*(1+q^2)) →
      ∀ u v, 0 < v-u → v-u < π →
        let q := cos (v-u)/sin (v-u)
        (sSup (S u)-q)*(sSup (S v)+q) ≤ H^2*(1+q^2) := by
    intro S hne hsub hrel u v h0 hπ q
    by_cases g1: q < sSup (S u)
    · by_cases g2: -q < sSup (S v)
      · let d0: ℝ := min (sSup (S u)-q) (sSup (S v)+q)
        have hd0: 0 < d0 := lt_min (by linarith) (by linarith)
        have heps: ∀ n: ℕ,
            (sSup (S u)-d0/((n: ℝ)+2)-q)*(sSup (S v)-d0/((n: ℝ)+2)+q) ≤
              H^2*(1+q^2) := fun n => by
          let ε := d0/((n: ℝ)+2)
          have hε: 0 < ε := div_pos hd0 (by positivity)
          have hε_lt: ε < d0 := div_lt_self hd0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
          obtain ⟨c1, hc1, hlt1⟩ := exists_lt_of_lt_csSup (hne u) (sub_lt_self _ hε)
          obtain ⟨c2, hc2, hlt2⟩ := exists_lt_of_lt_csSup (hne v) (sub_lt_self _ hε)
          exact (mul_le_mul (by linarith) (by linarith)
            (by linarith [hε_lt.trans_le (min_le_right _ _)])
            (by linarith [hε_lt.trans_le (min_le_left _ _)])).trans (hrel u v h0 hπ c1 hc1 c2 hc2)
        have h0t: Tendsto (fun n: ℕ => d0/((n: ℝ)+2)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul d0
        simpa using le_of_tendsto
          (((tendsto_const_nhds.sub h0t).sub_const q).mul
            ((tendsto_const_nhds.sub h0t).add_const q))
          (Eventually.of_forall heps)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (by positivity)
    · by_cases g2: sSup (S v) ≤ -q
      · obtain ⟨c1, hc1⟩ := hne u; obtain ⟨c2, hc2⟩ := hne v
        have h1: c1 ≤ sSup (S u) := le_csSup ⟨M, fun _ h => (hsub u h).2⟩ hc1
        have h2: c2 ≤ sSup (S v) := le_csSup ⟨M, fun _ h => (hsub v h).2⟩ hc2
        exact (show (sSup (S u)-q)*(sSup (S v)+q) ≤ (c1-q)*(c2+q) by nlinarith).trans
          (hrel u v h0 hπ c1 hc1 c2 hc2)
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)
  let Sp: ℝ → Set ℝ := fun u => {c: ℝ | (modPi u, c) ∈ Gs}
  let Sm: ℝ → Set ℝ := fun u => {d: ℝ | (modPi (-u), -d) ∈ Gs}
  have hSp_ne: ∀ u, (Sp u).Nonempty := fun u =>
    let ⟨c, _, hc⟩ := hGs_fiber _ (hmod_mem u); ⟨c, hc⟩
  have hSp_sub: ∀ u, Sp u ⊆ Icc (-M) M := fun _ _ hc => (hGs_sub hc).2
  have hSm_ne: ∀ u, (Sm u).Nonempty := fun u =>
    let ⟨c, _, hc⟩ := hGs_fiber _ (hmod_mem (-u)); ⟨-c, by simpa [Sm] using hc⟩
  have hSm_sub: ∀ u, Sm u ⊆ Icc (-M) M := fun _ _ hd =>
    ⟨by linarith [(hGs_sub hd).2.2], by linarith [(hGs_sub hd).2.1]⟩
  let cP: ℝ → ℝ := fun u => sSup (Sp u)
  let dM: ℝ → ℝ := fun u => sSup (Sm u)
  have hcP_bdd: ∀ u, |cP u| ≤ M := fun u => abs_le.mpr
    ⟨let ⟨c, hc⟩ := hSp_ne u
     (hSp_sub u hc).1.trans (le_csSup ⟨M, fun _ h => (hSp_sub u h).2⟩ hc),
     csSup_le (hSp_ne u) fun _ h => (hSp_sub u h).2⟩
  have hdM_bdd: ∀ u, |dM u| ≤ M := fun u => abs_le.mpr
    ⟨let ⟨d, hd⟩ := hSm_ne u
     (hSm_sub u hd).1.trans (le_csSup ⟨M, fun _ h => (hSm_sub u h).2⟩ hd),
     csSup_le (hSm_ne u) fun _ h => (hSm_sub u h).2⟩
  have hcP_per: ∀ u, cP (u+π) = cP u := fun u => by simp [cP, Sp, hmod_per u]
  have hdM_per: ∀ u, dM (u+π) = dM u := fun u => by
    have h1: modPi (-(u+π)) = modPi (-u) := by
      have h := hmod_per (-(u+π)); rw [show -(u+π)+π = -u by ring] at h; exact h.symm
    dsimp only [dM, Sm]; simp_rw [h1]
  obtain ⟨ctP, hctP_ge, hctP_b, -, hctP_m, hctP_int⟩ :=
    circle_cotangent_majorant hH hM hcP_per hcP_bdd (hsup_cot Sp hSp_ne hSp_sub
      fun u v h0 hπ c1 hc1 c2 hc2 => by
        obtain ⟨hs, hq⟩ := hmod_cot u v h0 hπ
        have := ((lorentzIP_dsNull_iff hs).mp (hGs_rel _ hc1 _ hc2)).2
        change _ ≤ _ at this ⊢; rwa [hq] at this)
  obtain ⟨dtM, hdtM_ge, hdtM_b, hdtM_p, hdtM_m, hdtM_int⟩ :=
    circle_cotangent_majorant hH hM hdM_per hdM_bdd (hsup_cot Sm hSm_ne hSm_sub
      fun u v h0 hπ d1 hd1 d2 hd2 => by
        obtain ⟨hs, hq⟩ := hmod_cot (-v) (-u) (by linarith) (by linarith)
        have := ((lorentzIP_dsNull_iff hs).mp (hGs_rel _ hd2 _ hd1)).2
        change _ ≤ _ at this ⊢; rw [hq, show -u - -v = v-u by ring] at this; linarith)
  clear hmod_mem hmod_per hSp_ne hcP_bdd hcP_per hsup_cot; have hfiber_le: ∀ u ∈ Ico (0: ℝ) π,
      volume (Prod.mk u ⁻¹' GM) ≤ ofReal (ctP u+dtM (-u)) := by
    intro u hu
    have hsub: Prod.mk u ⁻¹' GM ⊆ Icc (-dtM (-u)) (ctP u) := fun c hc => by
      have hGs_c: (u, c) ∈ Gs := hGM_Gs hc
      have h1: c ≤ ctP u := (le_csSup ⟨M, fun _ h => (hSp_sub u h).2⟩
        (by change (modPi u, c) ∈ Gs; rwa [hmod_id u hu])).trans (hctP_ge u)
      have h2: -c ≤ dtM (-u) := (le_csSup ⟨M, fun _ h => (hSm_sub (-u) h).2⟩
        (by change (modPi (- -u), - -c) ∈ Gs; rwa [neg_neg, neg_neg, hmod_id u hu])).trans
        (hdtM_ge (-u))
      exact ⟨by linarith, h1⟩
    exact (measure_mono hsub).trans_eq (by rw [volume_Icc]; congr 1; ring)
  clear hSm_ne hdM_bdd; have hsum_nn: ∀ u ∈ Ico (0: ℝ) π, 0 ≤ ctP u+dtM (-u) := fun u hu => by
    obtain ⟨c, _, hc⟩ := hGs_fiber u hu
    have h1: c ≤ ctP u := (le_csSup ⟨M, fun _ h => (hSp_sub u h).2⟩
      (by change (modPi u, c) ∈ Gs; rwa [hmod_id u hu])).trans (hctP_ge u)
    have h2: -c ≤ dtM (-u) := (le_csSup ⟨M, fun _ h => (hSm_sub (-u) h).2⟩
      (by change (modPi (- -u), - -c) ∈ Gs; rwa [neg_neg, neg_neg, hmod_id u hu])).trans
      (hdtM_ge (-u))
    linarith
  clear hdM_per hmod_id hSp_sub hSm_sub; have hGM_vol: volume GM ≤ ofReal (2*π*H) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hGMm]
    have hset: ∫⁻ u, volume (Prod.mk u ⁻¹' GM) =
        ∫⁻ u in Ico (0: ℝ) π, volume (Prod.mk u ⁻¹' GM) := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun u => ?_
      by_cases hu: u ∈ Ico (0: ℝ) π
      · simp [indicator_of_mem hu]
      · have hemp: Prod.mk u ⁻¹' GM = ∅ := by
          ext c
          simp only [GM, mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
          exact fun h => hu h.1.1
        simp [indicator_of_notMem hu, hemp]
    rw [hset]
    refine (setLIntegral_mono' measurableSet_Ico hfiber_le).trans ?_
    have hiP_iv: IntervalIntegrable ctP volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        hctP_m.aestronglyMeasurable (Eventually.of_forall hctP_b)
    have hiM_iv: IntervalIntegrable (fun u => dtM (-u)) volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        (hdtM_m.comp measurable_neg).aestronglyMeasurable
        (Eventually.of_forall fun u => hdtM_b (-u))
    have hiP := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp hiP_iv
    have hiM := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp hiM_iv
    have h1 := ofReal_integral_eq_lintegral_ofReal (hiP.add hiM) (by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ico hsum_nn)
    simp only [Pi.add_apply] at h1
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← h1,
      ← intervalIntegral.integral_of_le pi_pos.le]
    refine ofReal_le_ofReal ?_
    rw [intervalIntegral.integral_add hiP_iv hiM_iv]
    have hM_eq: ∫ u in (0: ℝ)..π, dtM (-u) = ∫ u in (0: ℝ)..π, dtM u := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
      simpa using periodic_pi_integral hdtM_p (fun a b =>
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
          hdtM_m.aestronglyMeasurable (Eventually.of_forall hdtM_b)) (-π)
    rw [hM_eq]; linarith
  clear hGMm hfiber_le hsum_nn; rw [hvol_eq]
  calc 2*volume GM ≤ 2*ofReal (2*π*H) := mul_le_mul_right hGM_vol 2
    _ = ofReal (4*π*H) := by
        rw [show (2: ℝ≥0∞) = ofReal 2 by simp, ← ofReal_mul (by norm_num)]
        congr 1; ring

-- Split the shell by determinant sign and pass to the origin-symmetric body.

def RsetPos (K: Set (Fin 2 → ℝ)) (lam: ℝ): Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | 0 < (Matrix.of A).det}

def RsetNeg (K: Set (Fin 2 → ℝ)) (lam: ℝ): Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | (Matrix.of A).det < 0}

noncomputable def rhoPos (K: Set (Fin 2 → ℝ)) (lam: ℝ): ENNReal :=
  ∫⁻ A in RsetPos K lam, ofReal (|(Matrix.of A).det| ^ 2)⁻¹

noncomputable def rhoNeg (K: Set (Fin 2 → ℝ)) (lam: ℝ): ENNReal :=
  ∫⁻ A in RsetNeg K lam, ofReal (|(Matrix.of A).det| ^ 2)⁻¹

private lemma det_ne_zero_of_mem_Rset {K: Set (Fin 2 → ℝ)} {lam: ℝ}
    (h0: (0: Fin 2 → ℝ) ∈ interior K) (hlam: 0 < lam)
    {A: Fin 2 → Fin 2 → ℝ} (hA: A ∈ Rset K lam): (Matrix.of A).det ≠ 0 := by
  let f := (Matrix.of A).toLin'
  have hsub: lam⁻¹•K ⊆ (f.range: Set (Fin 2 → ℝ)) := by
    intro y hy
    obtain ⟨x, -, hx⟩ := hA.1 hy
    exact ⟨x, hx⟩
  have hzero: (0: Fin 2 → ℝ) ∈ interior (lam⁻¹•K) := by
    rw [interior_smul₀ (inv_ne_zero hlam.ne')]
    exact ⟨0, h0, smul_zero _⟩
  have htop := f.range.eq_top_of_nonempty_interior' ⟨0, interior_mono hsub hzero⟩
  intro hdet
  have: f.det = 0 := (LinearMap.det_toLin' _).trans hdet
  exact (LinearMap.range_lt_top_of_det_eq_zero this).ne htop

private lemma rho_eq_rhoPos_add_rhoNeg (K: Set (Fin 2 → ℝ)) (lam: ℝ) :
    rho K lam = rhoPos K lam+rhoNeg K lam := by
  let d: (Fin 2 → Fin 2 → ℝ) → ℝ := fun A => (Matrix.of A).det
  let g: (Fin 2 → Fin 2 → ℝ) → ℝ≥0∞ := fun A => ofReal (|d A| ^ 2)⁻¹
  let P := {A | 0 < d A}
  let N := {A | d A < 0}
  have hd: Continuous d := by dsimp [d]; simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
  have hP: MeasurableSet P := (isOpen_lt continuous_const hd).measurableSet
  have hN: MeasurableSet N := (isOpen_lt hd continuous_const).measurableSet
  have hg: Measurable g := measurable_ofReal.comp ((hd.abs.pow 2).measurable.inv)
  have hsplit (A: Fin 2 → Fin 2 → ℝ): g A = P.indicator g A+N.indicator g A := by
    rcases lt_trichotomy (d A) 0 with h | h | h
    · simp [P, N, h, not_lt.mpr h.le]
    · simp [P, N, g, h]
    · simp [P, N, h, not_lt.mpr h.le]
  change ∫⁻ A, g A ∂(volume.restrict (Rset K lam)) = _
  calc
    _ = ∫⁻ A, P.indicator g A+N.indicator g A ∂(volume.restrict (Rset K lam)) :=
      lintegral_congr hsplit
    _ = _ := by
      rw [lintegral_add_left (hg.indicator hP), lintegral_indicator hP, lintegral_indicator hN,
        Measure.restrict_restrict hP, Measure.restrict_restrict hN, inter_comm P, inter_comm N]
      rfl

private lemma mul_adj2 (M: Mat2): M*adj2 M = M.det•1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring)

private lemma adj2_mul (M: Mat2): adj2 M*M = M.det•1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring)

private lemma abs_eq_one_of_sq {x: ℝ} (hx: x^2 = 1): |x| = 1 :=
  (sq_eq_one_iff.mp (by rw [sq_abs]; exact hx)).resolve_right (by linarith [abs_nonneg x])

private lemma rset_subset_symm {K: Set (Fin 2 → ℝ)} {lam: ℝ}
    (h0: (0: Fin 2 → ℝ) ∈ interior K) (hlam: 0 < lam) :
    Rset K lam ⊆ Rset (K ∩ -K) lam := by
  intro A hA
  have hdet := det_ne_zero_of_mem_Rset h0 hlam hA
  have hinj: Function.Injective (Matrix.of A).mulVec := fun u v huv => by
    have h1 := congr_arg (adj2 (Matrix.of A)).mulVec huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adj2_mul] at h1
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    ext i; exact mul_left_cancel₀ hdet (congr_fun h1 i)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    obtain ⟨u, huK, hu⟩ := hA.1 ⟨z, hz1, rfl⟩
    obtain ⟨v, hvK, hv⟩ := hA.1 ⟨-z, hz2, rfl⟩
    dsimp only at hu hv
    have hvu: v = -u := hinj (by rw [hv, Matrix.mulVec_neg, hu, smul_neg])
    exact ⟨u, ⟨huK, by simpa [hvu] using hvK⟩, hu⟩
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    obtain ⟨u, huK, hu⟩ := hA.2 ⟨x, hx1, rfl⟩
    obtain ⟨v, hvK, hv⟩ := hA.2 ⟨-x, hx2, rfl⟩
    dsimp only at hu hv
    have hvu: u = -v := by
      have: lam•u = -(lam•v) := by rw [hu, hv, Matrix.mulVec_neg, neg_neg]
      ext i; have hi := congr_fun this i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hlam.ne' (by simp only [Pi.neg_apply]; linarith)
    exact ⟨u, ⟨huK, by simpa [hvu] using hvK⟩, hu⟩

private abbrev R4 := (ℝ×ℝ)×(ℝ×ℝ)

private def toMat4 (p: R4): Mat2 := !![p.1.1, p.1.2; p.2.1, p.2.2]

private def mat4Equiv: (Fin 2 → Fin 2 → ℝ) ≃ᵐ R4 :=
  MeasurableEquiv.finTwoArrow.trans
    (MeasurableEquiv.finTwoArrow.prodCongr MeasurableEquiv.finTwoArrow)

private lemma toMat4_mat4Equiv (A: Fin 2 → Fin 2 → ℝ) :
    toMat4 (mat4Equiv A) = Matrix.of A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat4Equiv_symm_toMat4 (p: R4) :
    Matrix.of (mat4Equiv.symm p) = toMat4 p := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma volume_preserving_mat4Equiv :
    MeasurePreserving mat4Equiv volume volume := by
  rw [Measure.volume_eq_prod (ℝ×ℝ) (ℝ×ℝ)]
  exact ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_finTwoArrow (Fin 2 → ℝ))

private lemma volume_r4_isAddHaar: (volume: Measure R4).IsAddHaarMeasure := by
  have: (volume: Measure (ℝ×ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance

private def r4ToFin4: R4 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun v := ((v 0, v 1), (v 2, v 3))
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private def basisR4: Fin 4 → R4
  | 0 => ((1, 0), (0, 0))
  | 1 => ((0, 1), (0, 0))
  | 2 => ((0, 0), (1, 0))
  | 3 => ((0, 0), (0, 1))

private lemma det_clm_r4 (L: R4 →L[ℝ] R4) :
    L.det = (Matrix.of fun i j: Fin 4 =>
      ![(L (basisR4 j)).1.1, (L (basisR4 j)).1.2,
        (L (basisR4 j)).2.1, (L (basisR4 j)).2.2] i).det := by
  let b: Module.Basis (Fin 4) ℝ R4 := (Pi.basisFun ℝ (Fin 4)).map r4ToFin4.symm
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b L.toLinearMap]
  have hmat: LinearMap.toMatrix b b L.toLinearMap =
      Matrix.of fun i j: Fin 4 =>
        ![(L (basisR4 j)).1.1, (L (basisR4 j)).1.2,
          (L (basisR4 j)).2.1, (L (basisR4 j)).2.2] i := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [b, LinearMap.toMatrix_apply, Pi.basisFun_apply]; rfl)
  rw [hmat]

private lemma det_fin4 (M: Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2) -
               M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1) +
               M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
      M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2) -
               M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0) +
               M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
      M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1) -
               M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0) +
               M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
      M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1) -
               M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0) +
               M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc, Fin.isValue]
  have h3: Fin.succ (2: Fin 3) = (3: Fin 4) := rfl
  have hc2: (Fin.castSucc (2: Fin 3): Fin 4) = 2 := rfl
  simp only [h3, hc2]; norm_num; ring

private def pr00: R4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
private def pr01: R4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
private def pr10: R4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))
private def pr11: R4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))

private def mkCLM4 (f00 f01 f10 f11: R4 →L[ℝ] ℝ): R4 →L[ℝ] R4 :=
  (f00.prod f01).prod (f10.prod f11)

private lemma hasFDerivAt_r4 {Φ: R4 → R4} {f00 f01 f10 f11: R4 →L[ℝ] ℝ} {p: R4}
    (h00: HasFDerivAt (fun q => (Φ q).1.1) f00 p)
    (h01: HasFDerivAt (fun q => (Φ q).1.2) f01 p)
    (h10: HasFDerivAt (fun q => (Φ q).2.1) f10 p)
    (h11: HasFDerivAt (fun q => (Φ q).2.2) f11 p) :
    HasFDerivAt Φ (mkCLM4 f00 f01 f10 f11) p :=
  (h00.prodMk h01).prodMk (h10.prodMk h11)

private def invSL (ε: ℝ) (B: Mat2): Mat2 := ε•adj2 B

private lemma mul_invSL {ε: ℝ} {B: Mat2} (hε: ε^2 = 1) (hB: B.det = ε) :
    B*invSL ε B = 1 := by
  dsimp [invSL]; rw [Matrix.mul_smul, mul_adj2, hB, smul_smul, ← sq, hε, one_smul]

private lemma invSL_mul {ε: ℝ} {B: Mat2} (hε: ε^2 = 1) (hB: B.det = ε) :
    invSL ε B*B = 1 := by
  dsimp [invSL]; rw [Matrix.smul_mul, adj2_mul, hB, smul_smul, ← sq, hε, one_smul]

private lemma det_invSL {ε: ℝ} {B: Mat2} (hε: ε^2 = 1) (hB: B.det = ε) :
    (invSL ε B).det = ε := by
  have h := congr_arg Matrix.det (mul_invSL hε hB)
  rw [Matrix.det_mul, hB, Matrix.det_one] at h
  linear_combination ε*h-(invSL ε B).det*hε

private def IsSymmBody (K: Set (Fin 2 → ℝ)): Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (0: Fin 2 → ℝ) ∈ interior K ∧ ∀ x ∈ K, -x ∈ K

private lemma isSymmBody_disk: IsSymmBody disk := by
  refine ⟨?_, ?_, ?_, fun x (hx: x 0^2+x 1^2 ≤ 1) => by simpa [disk] using hx⟩
  · intro x hx y hy a b ha hb hab
    change (a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2 ≤ 1
    have hx': x 0^2+x 1^2 ≤ 1 := hx
    have hy': y 0^2+y 1^2 ≤ 1 := hy
    have hdiff: (a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2 =
        (a+b)*(a*(x 0^2+x 1^2)+b*(y 0^2+y 1^2)) -
        a*b*((x 0-y 0)^2+(x 1-y 1)^2) := by ring
    have hnn: 0 ≤ a*b*((x 0-y 0)^2+(x 1-y 1)^2) := by positivity
    rw [hdiff, hab, one_mul]; nlinarith
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x (hx: x 0^2+x 1^2 ≤ 1) => ?_⟩
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h0: |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)],
      by nlinarith [sq_nonneg (x 1)]⟩
    have h1: |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)],
      by nlinarith [sq_nonneg (x 0)]⟩
    fin_cases i <;> simpa [norm_eq_abs]
  · refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1/2, by norm_num, ?_⟩)
    intro x hx
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (hx 0); have h1 := abs_lt.mp (hx 1)
    change x 0^2+x 1^2 ≤ 1; nlinarith

private noncomputable def opNorm (K: Set (Fin 2 → ℝ)) (B: Mat2): ℝ :=
  sSup ((fun x => gauge K (B.mulVec x)) '' K)

private lemma gauge_props {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K) :
    (∀ x, 0 ≤ gauge K x) ∧
    (∀ (c: ℝ) x, gauge K (c•x) = |c| * gauge K x) ∧
    (∀ x y, gauge K (x+y) ≤ gauge K x+gauge K y) ∧
    (∀ x, x ∈ K ↔ gauge K x ≤ 1) ∧
    (∀ x, gauge K x = 0 ↔ x = 0) ∧
    (∃ c2 > 0, ∀ x, gauge K x ≤ c2*‖x‖) ∧
    Continuous (gauge K) := by
  rcases hK with ⟨hconv, hcomp, h0int, hsymm⟩
  have h0K: (0: Fin 2 → ℝ) ∈ K := interior_subset h0int
  have hneg: ∀ x, gauge K (-x) = gauge K x := fun x => by
    simp only [gauge_def]; congr 1; ext r; refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨y, hy, hyx⟩ =>
        ⟨-y, hsymm y hy, by dsimp only at hyx ⊢; rw [smul_neg, hyx, neg_neg]⟩,
      fun ⟨y, hy, hyx⟩ => ⟨-y, hsymm y hy, by dsimp only at hyx ⊢; rw [smul_neg, hyx]⟩⟩
  have hsmul: ∀ (c: ℝ) x, gauge K (c•x) = |c| * gauge K x := fun c x => by
    rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]; exact gauge_smul_of_nonneg hc x
    · rw [abs_of_neg hc, show c•x = -((-c)•x) by rw [neg_smul, neg_neg], hneg]
      exact gauge_smul_of_nonneg (by linarith) x
  have hadd: ∀ x y, gauge K (x+y) ≤ gauge K x+gauge K y :=
    gauge_add_le hconv (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0int))
  obtain ⟨r1, hr1, hball1⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0int)
  obtain ⟨R2, hR2_bdd⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let r2: ℝ := max R2 1
  have hr2: 0 < r2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupper: ∀ x, gauge K x ≤ (2/r1)*‖x‖ := fun x => by
    by_cases hx: x = 0
    · simp [hx]
    · have hnx: 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos: 0 < 2/r1*‖x‖ := by positivity
      refine gauge_le_of_mem hpos.le ⟨(2/r1*‖x‖)⁻¹•x, hball1 ?_,
        smul_inv_smul₀ hpos.ne' x⟩
      rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hpos,
        show (2/r1*‖x‖)⁻¹*‖x‖ = r1/2 by field_simp]; linarith
  have hlower: ∀ x, r2⁻¹*‖x‖ ≤ gauge K x := fun x => by
    by_cases hx: x = 0
    · simp [hx]
    · have hnx: 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos: 0 < 2/r1*‖x‖ := by positivity
      rw [gauge_def]
      refine le_csInf
        ⟨2/r1*‖x‖, hpos, (2/r1*‖x‖)⁻¹•x, hball1 (by
          rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hpos,
            show (2/r1*‖x‖)⁻¹*‖x‖ = r1/2 by field_simp]; linarith),
         smul_inv_smul₀ hpos.ne' x⟩ ?_
      rintro r ⟨hr, y, hy, rfl⟩
      rw [norm_smul, norm_eq_abs, abs_of_pos hr]
      have hyr: ‖y‖ ≤ r2 := (hR2_bdd y hy).trans (le_max_left _ _)
      calc r2⁻¹*(r*‖y‖) = r*(r2⁻¹*‖y‖) := by ring
        _ ≤ r*(r2⁻¹*r2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hyr (inv_nonneg.mpr hr2.le)) hr.le
        _ = r := by rw [inv_mul_cancel₀ hr2.ne', mul_one]
  have hmem: ∀ x, x ∈ K ↔ gauge K x ≤ 1 := fun x => by
    refine ⟨fun hx => gauge_le_of_mem zero_le_one (by simpa using hx), fun hle => ?_⟩
    have hseq: ∀ n: ℕ, (1+((n: ℝ)+1)⁻¹)⁻¹•x ∈ K := fun n => by
      have hlt: gauge K x < 1+((n: ℝ)+1)⁻¹ :=
        lt_of_le_of_lt hle (lt_add_of_pos_right 1 (by positivity))
      rw [gauge_def] at hlt
      have hp: 0 < 2/r1*‖x‖+1 := by positivity
      have hne_s: ({r: ℝ | 0 < r ∧ x ∈ r•K}).Nonempty :=
        ⟨2/r1*‖x‖+1, hp, (2/r1*‖x‖+1)⁻¹•x, hball1 (by
          rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hp]
          have: (2/r1*‖x‖+1)⁻¹*‖x‖ < r1/2 := by
            rw [inv_mul_lt_iff₀ hp]; field_simp; linarith
          exact this.trans (half_lt_self hr1)), smul_inv_smul₀ hp.ne' x⟩
      obtain ⟨r, ⟨hr, y, hy, rfl⟩, hrl⟩ := exists_lt_of_csInf_lt hne_s hlt
      have hden: 0 < 1+((n: ℝ)+1)⁻¹ := by positivity
      have ht: 0 ≤ (1+((n: ℝ)+1)⁻¹)⁻¹*r := mul_nonneg (inv_nonneg.mpr hden.le) hr.le
      have ht1: (1+((n: ℝ)+1)⁻¹)⁻¹*r ≤ 1 :=
        (inv_mul_le_iff₀ hden).mpr (by linarith)
      simpa [smul_smul] using hconv hy h0K ht (sub_nonneg.mpr ht1) (add_sub_cancel _ _)
    have htend: Tendsto (fun n: ℕ => (1+((n: ℝ)+1)⁻¹)⁻¹•x) atTop (𝓝 x) := by
      have h1: Tendsto (fun n: ℕ => (1+((n: ℝ)+1)⁻¹)⁻¹) atTop (𝓝 ((1+0)⁻¹)) :=
        ((tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))).inv₀ (by norm_num)
      simpa using h1.smul_const x
    exact hcomp.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)
  have hzero: ∀ x, gauge K x = 0 ↔ x = 0 := fun x =>
    ⟨fun h => norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right ((hlower x).trans_eq h) (inv_pos.mpr hr2)),
     fun h => by simp [h]⟩
  have hcont: Continuous (gauge K) := by
    refine Metric.continuous_iff.mpr fun x ε hε =>
      ⟨ε/(2/r1), div_pos hε (by positivity), fun y hy => ?_⟩
    rw [dist_eq]
    have h1: gauge K y-gauge K x ≤ gauge K (y-x) := by
      have := hadd (y-x) x; rw [sub_add_cancel] at this; linarith
    have h2: gauge K x-gauge K y ≤ gauge K (y-x) := by
      have := hadd (x-y) y; rw [sub_add_cancel, show x-y = -(y-x) by abel, hneg] at this
      linarith
    have h3: gauge K (y-x) < ε := lt_of_le_of_lt (hupper (y-x)) (by
      rw [dist_eq_norm] at hy
      calc 2/r1*‖y-x‖ < 2/r1*(ε/(2/r1)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨fun _ => gauge_nonneg _, hsmul, hadd, hmem, hzero, ⟨2/r1, by positivity, hupper⟩, hcont⟩

private lemma opNorm_props {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K) :
    (∀ B, 0 ≤ opNorm K B) ∧
    (∀ B, B ≠ 0 → 0 < opNorm K B) ∧
    (∀ B x, gauge K (B.mulVec x) ≤ opNorm K B*gauge K x) ∧
    (∀ B M, 0 ≤ M → (∀ x ∈ K, gauge K (B.mulVec x) ≤ M) → opNorm K B ≤ M) ∧
    (∀ (c: ℝ) B, opNorm K (c•B) = |c| * opNorm K B) ∧
    (∀ B1 B2, opNorm K (B1*B2) ≤ opNorm K B1*opNorm K B2) ∧
    opNorm K 1 = 1 ∧
    Continuous (fun p: R4 => opNorm K (toMat4 p)) := by
  obtain ⟨hnn, hsmul, hadd, hmem, hzero, ⟨c2, hc2, hupper⟩, hcont⟩ := gauge_props hK
  have h0K: (0: Fin 2 → ℝ) ∈ K := interior_subset hK.2.2.1
  have hKne: K.Nonempty := ⟨0, h0K⟩
  have himg_bdd: ∀ B: Mat2, BddAbove ((fun x => gauge K (B.mulVec x)) '' K) := fun B =>
    (hK.2.1.image (hcont.comp (continuous_pi fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop))).bddAbove
  have hle_mem: ∀ B, ∀ x ∈ K, gauge K (B.mulVec x) ≤ opNorm K B := fun B x hx =>
    le_csSup (himg_bdd B) ⟨x, hx, rfl⟩
  have hop_nn: ∀ B, 0 ≤ opNorm K B := fun B => (hnn _).trans (hle_mem B 0 h0K)
  have hop_le: ∀ B M, 0 ≤ M → (∀ x ∈ K, gauge K (B.mulVec x) ≤ M) → opNorm K B ≤ M :=
    fun B M _ h => csSup_le (hKne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  have hop_bound: ∀ B x, gauge K (B.mulVec x) ≤ opNorm K B*gauge K x := fun B x => by
    by_cases hx: x = 0
    · simp [hx]
    · have hgx: 0 < gauge K x := lt_of_le_of_ne (hnn x) (Ne.symm ((hzero x).not.mpr hx))
      have hxk: (gauge K x)⁻¹•x ∈ K := (hmem _).mpr (by
        rw [hsmul, abs_of_pos (inv_pos.mpr hgx), inv_mul_cancel₀ hgx.ne'])
      have h1 := hle_mem B _ hxk
      rw [Matrix.mulVec_smul, hsmul, abs_of_pos (inv_pos.mpr hgx)] at h1
      linarith [(inv_mul_le_iff₀ hgx).mp h1]
  have hop_pos: ∀ B: Mat2, B ≠ 0 → 0 < opNorm K B := fun B hB => by
    have hex: ∃ v: Fin 2 → ℝ, B.mulVec v ≠ 0 := by
      by_contra h; have hall := fun v => not_not.mp (not_exists.mp h v); apply hB; ext i j
      have h0 := congr_fun (hall ![1, 0]) i; have h1 := congr_fun (hall ![0, 1]) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
        zero_add, Pi.zero_apply] at h0 h1
      fin_cases j
      · exact h0
      · exact h1
    obtain ⟨v, hv⟩ := hex
    have hgv: 0 < gauge K (B.mulVec v) := lt_of_le_of_ne (hnn _) (Ne.symm ((hzero _).not.mpr hv))
    by_contra h; have hle := not_lt.mp h
    have h0: opNorm K B = 0 := le_antisymm hle (hop_nn B)
    linarith [hop_bound B v, show opNorm K B*gauge K v = 0 by rw [h0, zero_mul]]
  have hop_smul: ∀ (c: ℝ) B, opNorm K (c•B) = |c| * opNorm K B := fun c B => by
    refine le_antisymm (hop_le _ _ (mul_nonneg (abs_nonneg c) (hop_nn B)) fun x hx => ?_) ?_
    · rw [Matrix.smul_mulVec, hsmul]
      exact mul_le_mul_of_nonneg_left (hle_mem B x hx) (abs_nonneg c)
    · by_cases hc: c = 0
      · simp [hc, hop_nn]
      · have hca: 0 < |c| := abs_pos.mpr hc
        rw [mul_comm, ← le_div_iff₀ hca, div_eq_inv_mul]
        refine hop_le _ _ (mul_nonneg (inv_nonneg.mpr hca.le) (hop_nn _)) fun x hx => ?_
        have h1 := hle_mem (c•B) x hx
        rw [Matrix.smul_mulVec, hsmul] at h1
        exact (le_inv_mul_iff₀ hca).mpr h1
  have hop_mul: ∀ B1 B2, opNorm K (B1*B2) ≤ opNorm K B1*opNorm K B2 := fun B1 B2 =>
    hop_le _ _ (mul_nonneg (hop_nn B1) (hop_nn B2)) fun x hx => by
      rw [← Matrix.mulVec_mulVec]
      exact (hop_bound B1 _).trans (mul_le_mul_of_nonneg_left (hle_mem B2 x hx) (hop_nn B1))
  have hop_one: opNorm K 1 = 1 := by
    refine le_antisymm (hop_le 1 1 zero_le_one fun x hx => by
      rw [Matrix.one_mulVec]; exact (hmem x).mp hx) ?_
    have h1 := hop_pos 1 (fun h => by have := congr_fun (congr_fun h 0) 0; norm_num at this)
    have h2 := hop_mul 1 1; rw [Matrix.one_mul] at h2; nlinarith
  have hop_cont: Continuous fun p: R4 => opNorm K (toMat4 p) := by
    obtain ⟨R, hRbdd⟩ := isBounded_iff_forall_norm_le.mp hK.2.1.isBounded
    let C: ℝ := 2*c2*max R 1
    have hC: 0 < C := by positivity
    have hsub: ∀ B1 B2: Mat2, opNorm K B1 ≤ opNorm K B2+C*matNorm (B1-B2) := by
      intro B1 B2
      refine hop_le B1 _ (add_nonneg (hop_nn B2) (mul_nonneg hC.le (matNorm_nonneg _))) fun x hx =>
        ?_
      rw [show B1.mulVec x = (B1-B2).mulVec x+B2.mulVec x by
        rw [Matrix.sub_mulVec, sub_add_cancel]]
      refine (hadd _ _).trans ?_
      rw [add_comm]; refine add_le_add (hle_mem B2 x hx) ((hupper _).trans ?_)
      have hnx: ‖x‖ ≤ max R 1 := (hRbdd x hx).trans (le_max_left _ _)
      have hmv: ‖(B1-B2).mulVec x‖ ≤ 2*matNorm (B1-B2)*max R 1 := by
        have hmn0: 0 ≤ matNorm (B1-B2) := matNorm_nonneg _
        have hR0: 0 ≤ max R 1 := le_trans zero_le_one (le_max_right _ _)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, norm_eq_abs]
        have hx0: |x 0| ≤ max R 1 := (norm_le_pi_norm x 0).trans hnx
        have hx1: |x 1| ≤ max R 1 := (norm_le_pi_norm x 1).trans hnx
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have p0 := mul_le_mul (abs_le_matNorm (B1-B2) i 0) hx0 (abs_nonneg _) (matNorm_nonneg _)
        have p1 := mul_le_mul (abs_le_matNorm (B1-B2) i 1) hx1 (abs_nonneg _) (matNorm_nonneg _)
        linarith
      calc c2*‖(B1-B2).mulVec x‖ ≤ c2*(2*matNorm (B1-B2)*max R 1) :=
            mul_le_mul_of_nonneg_left hmv hc2.le
        _ = C*matNorm (B1-B2) := by dsimp [C]; ring
    refine Metric.continuous_iff.mpr fun p ε hε => ⟨ε/C, div_pos hε hC, fun q hq => ?_⟩
    rw [dist_eq]
    have hmn: ∀ a b: R4, dist a b < ε/C → matNorm (toMat4 a-toMat4 b) < ε/C := by
      intro a b hab
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hab
      simp only [dist_eq] at hab
      dsimp [matNorm, toMat4]
      exact max_lt (max_lt hab.1.1 hab.1.2) (max_lt hab.2.1 hab.2.2)
    have h1 := (mul_lt_mul_of_pos_left (hmn q p hq) hC).trans_eq (mul_div_cancel₀ ε hC.ne')
    have h2 := (mul_lt_mul_of_pos_left (hmn p q (by rwa [dist_comm])) hC).trans_eq
      (mul_div_cancel₀ ε hC.ne')
    exact abs_lt.mpr ⟨by linarith [hsub (toMat4 p) (toMat4 q)],
      by linarith [hsub (toMat4 q) (toMat4 p)]⟩
  exact ⟨hop_nn, hop_pos, hop_bound, hop_le, hop_smul, hop_mul, hop_one, hop_cont⟩

private lemma mem_rset_smul_iff {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {ε r lam: ℝ} {B: Mat2} (hε: ε^2 = 1) (hB: B.det = ε) (hr: 0 < r) (hlam: 0 < lam) :
    (fun i j => (r•B) i j) ∈ Rset K lam ↔
      opNorm K (invSL ε B)/lam ≤ r ∧ r ≤ lam/opNorm K B := by
  obtain ⟨-, hsmul, -, hmem, -, -, -⟩ := gauge_props hK
  obtain ⟨-, hop_pos, hop_bound, hop_le, hop_smul, -, -, -⟩ := opNorm_props hK
  have hBne: B ≠ 0 := fun h => by
    rw [h, Matrix.det_zero] at hB; rw [← hB] at hε; norm_num at hε
  have hIne: invSL ε B ≠ 0 := fun h => by
    have := mul_invSL hε hB; rw [h, Matrix.mul_zero] at this
    have := congr_fun (congr_fun this 0) 0; norm_num at this
  have hmB: 0 < opNorm K B := hop_pos B hBne
  have hmI: 0 < opNorm K (invSL ε B) := hop_pos _ hIne
  have hof: Matrix.of (fun i j => (r•B) i j) = r•B := by ext i j; rfl
  have h1_iff: ((fun x => (r•B).mulVec x) '' K ⊆ lam•K) ↔ r ≤ lam/opNorm K B := by
    rw [le_div_iff₀ hmB, mul_comm]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hop_le (r•B) lam hlam.le fun x hx => by
        obtain ⟨u, hu, hux⟩ := h ⟨x, hx, rfl⟩
        dsimp only at hux
        rw [← hux, hsmul, abs_of_pos hlam]
        exact mul_le_of_le_one_right hlam.le ((hmem u).mp hu)
      rwa [hop_smul, abs_of_pos hr, mul_comm] at this
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨lam⁻¹•(r•B).mulVec x, (hmem _).mpr ?_, smul_inv_smul₀ hlam.ne' _⟩
      rw [hsmul, abs_of_pos (inv_pos.mpr hlam), inv_mul_le_iff₀ hlam, mul_one,
        Matrix.smul_mulVec, hsmul, abs_of_pos hr]
      refine (mul_le_mul_of_nonneg_left (hop_bound B x) hr.le).trans ?_
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg hr.le hmB.le) ((hmem x).mp hx)).trans
        (by linarith)
  have h2_iff: (lam⁻¹•K ⊆ (fun x => (r•B).mulVec x) '' K) ↔
      opNorm K (invSL ε B)/lam ≤ r := by
    rw [div_le_iff₀ hlam]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine hop_le (invSL ε B) (r*lam) (by positivity) fun x hx => ?_
      obtain ⟨u, hu, hux⟩ := h ⟨x, hx, rfl⟩
      have hiu: (invSL ε B).mulVec x = (r*lam)•u := by
        have h1 := congr_arg (fun v => lam•(invSL ε B).mulVec v) hux
        simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          invSL_mul hε hB, Matrix.one_mulVec, smul_smul] at h1
        rw [mul_inv_cancel₀ hlam.ne', one_smul] at h1
        rw [← h1, mul_comm]
      rw [hiu, hsmul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ((hmem u).mp hu)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(r*lam)⁻¹•(invSL ε B).mulVec x, (hmem _).mpr ?_, ?_⟩
      · rw [hsmul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
        exact (hop_bound (invSL ε B) x).trans
          ((mul_le_of_le_one_right hmI.le ((hmem x).mp hx)).trans h)
      · dsimp only
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          mul_invSL hε hB, Matrix.one_mulVec, smul_smul]
        congr 1; field_simp
  change _ ∧ _ ↔ _; rw [hof, h2_iff, h1_iff]

private lemma measurableSet_rsetPos_rsetNeg {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {lam: ℝ} (hlam: 0 < lam) :
    MeasurableSet (RsetPos K lam) ∧ MeasurableSet (RsetNeg K lam) := by
  obtain ⟨-, hop_pos, -, -, hop_smul, -, -, hop_cont⟩ := opNorm_props hK
  have hopM_c: Continuous fun A: Fin 2 → Fin 2 → ℝ => opNorm K (Matrix.of A) := by
    have: (fun A: Fin 2 → Fin 2 → ℝ => opNorm K (Matrix.of A)) =
        (fun p: R4 => opNorm K (toMat4 p)) ∘ fun A => ((A 0 0, A 0 1), (A 1 0, A 1 1)) := by
      ext A; rw [← toMat4_mat4Equiv A]; rfl
    rw [this]; exact hop_cont.comp (by fun_prop)
  have hadj_c: Continuous fun A: Fin 2 → Fin 2 → ℝ => opNorm K (adj2 (Matrix.of A)) := by
    have: (fun A: Fin 2 → Fin 2 → ℝ => opNorm K (adj2 (Matrix.of A))) =
        (fun p: R4 => opNorm K (toMat4 p)) ∘
          fun A => ((A 1 1, -A 0 1), (-A 1 0, A 0 0)) := by
      ext A; dsimp only [Function.comp_def]; congr 1
    rw [this]; exact hop_cont.comp (by fun_prop)
  have hdet_c: Continuous fun A: Fin 2 → Fin 2 → ℝ => (Matrix.of A).det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
  have hm: ∀ (ε: ℝ), ε^2 = 1 →
      MeasurableSet {A ∈ Rset K lam | 0 < ε*(Matrix.of A).det} := fun ε hε => by
    have hchar: {A ∈ Rset K lam | 0 < ε*(Matrix.of A).det} =
        {A: Fin 2 → Fin 2 → ℝ | 0 < ε*(Matrix.of A).det} ∩
          ({A | opNorm K (Matrix.of A) ≤ lam} ∩
           {A | opNorm K (adj2 (Matrix.of A)) ≤ lam*(ε*(Matrix.of A).det)}) := by
      ext A; simp only [mem_inter_iff]
      by_cases hd: 0 < ε*(Matrix.of A).det
      · let r: ℝ := √(ε*(Matrix.of A).det)
        have hr: 0 < r := sqrt_pos.mpr hd
        have hr2: r^2 = ε*(Matrix.of A).det := sq_sqrt hd.le
        let B: Mat2 := r⁻¹•Matrix.of A
        have hBd: B.det = ε := by
          change (r⁻¹•Matrix.of A).det = ε
          rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hr2]
          have hne: (Matrix.of A).det ≠ 0 := fun h => by simp [h] at hd
          have hε0: ε ≠ 0 := fun h => by simp [h] at hε
          field_simp [hne, hε0]; linear_combination -hε
        have hAeq: A = fun i j => (r•B) i j := by
          ext i j; dsimp [B]; rw [mul_inv_cancel_left₀ hr.ne']
        have hiff := mem_rset_smul_iff hK hε hBd hr hlam
        rw [← hAeq] at hiff
        have he1: opNorm K (Matrix.of A) = r*opNorm K B := by
          have: Matrix.of A = r•B := by ext i j; dsimp [B]; rw [mul_inv_cancel_left₀ hr.ne']
          rw [this, hop_smul, abs_of_pos hr]
        have he2: opNorm K (invSL ε B) = r⁻¹*opNorm K (adj2 (Matrix.of A)) := by
          have habs: |ε| = 1 := abs_eq_one_of_sq hε
          have hadj: adj2 B = r⁻¹•adj2 (Matrix.of A) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [B, adj2]
          dsimp [invSL]; rw [hadj, hop_smul, hop_smul, habs, one_mul, abs_of_pos (inv_pos.mpr hr)]
        have hBpos: 0 < opNorm K B := hop_pos B
          (fun h => by rw [h, Matrix.det_zero] at hBd; rw [← hBd] at hε; norm_num at hε)
        change (_ ∈ Rset K lam ∧ 0 < ε*(Matrix.of A).det) ↔
          0 < ε*(Matrix.of A).det ∧ opNorm K (Matrix.of A) ≤ lam ∧
            opNorm K (adj2 (Matrix.of A)) ≤ lam*(ε*(Matrix.of A).det)
        simp only [hd, true_and, and_true, hiff, he1, he2]
        rw [div_le_iff₀ hlam, le_div_iff₀ hBpos]
        refine ⟨fun ⟨g1, g2⟩ => ⟨g2, ?_⟩, fun ⟨g2, g1⟩ => ⟨?_, g2⟩⟩
        · have h1 := (inv_mul_le_iff₀ hr).mp g1
          rwa [← mul_assoc, ← sq, hr2, mul_comm _ lam] at h1
        · rw [inv_mul_le_iff₀ hr, ← mul_assoc, ← sq, hr2, mul_comm _ lam]; exact g1
      · simp [hd]
    rw [hchar]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter
      ((isClosed_le hopM_c continuous_const).measurableSet.inter
       (isClosed_le hadj_c (by fun_prop)).measurableSet)
  exact ⟨by convert hm 1 (by norm_num) using 1; ext A; simp [RsetPos],
    by convert hm (-1) (by norm_num) using 1; ext A; simp [RsetNeg]⟩

private def condSet (K: Set (Fin 2 → ℝ)) (ε τ: ℝ): Set Mat2 :=
  {B | B.det = ε ∧ opNorm K B*opNorm K (invSL ε B) ≤ τ^2}

private lemma one_le_cond {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {ε: ℝ} {B: Mat2} (hε: ε^2 = 1) (hB: B.det = ε) :
    1 ≤ opNorm K B*opNorm K (invSL ε B) := by
  obtain ⟨-, -, -, -, -, hmul, hone, -⟩ := opNorm_props hK
  calc (1: ℝ) = opNorm K (B*invSL ε B) := by rw [mul_invSL hε hB, hone]
    _ ≤ opNorm K B*opNorm K (invSL ε B) := hmul _ _

private lemma radial_cond_lintegral {a b lam: ℝ} (ha: 1 ≤ a) (hb: 0 < b) (hlam: 1 ≤ lam) :
    (∫⁻ r in Ioi (0: ℝ),
        if (a/b)/lam ≤ r ∧ r ≤ lam/b then ofReal (2/r) else 0) =
      4*∫⁻ τ in Ioo 1 lam, if a ≤ τ^2 then ofReal τ⁻¹ else 0 := by
  have hlam0: 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ha0: 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hlog_int: ∀ u v: ℝ, 0 < u → u ≤ v →
      ∫⁻ t in Ioo u v, ofReal t⁻¹ = ofReal (log v-log u) := by
    intro u v hu huv
    have hiv: IntervalIntegrable (fun t: ℝ => t⁻¹) volume u v :=
      (continuousOn_inv₀.mono fun t ht =>
        (lt_of_lt_of_le hu ht.1).ne').intervalIntegrable_of_Icc huv
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hiv)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
          inv_nonneg.mpr (hu.trans ht.1).le),
      ← intervalIntegral.integral_of_le huv,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hasDerivAt_log (by rw [uIcc_of_le huv] at ht; linarith [ht.1])) hiv]
  by_cases hle: a ≤ lam^2
  · let r1: ℝ := a/b/lam
    let r2: ℝ := lam/b
    have hr1: 0 < r1 := by positivity
    have hr12: r1 ≤ r2 := by
      dsimp [r1, r2]; rw [div_le_iff₀ hlam0, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by rwa [← sq]) hb.le
    have hlhs: (∫⁻ r in Ioi (0: ℝ),
        if r1 ≤ r ∧ r ≤ r2 then ofReal (2/r) else 0) =
        ofReal (2*log (lam^2/a)) := by
      have hset: Icc r1 r2 ∩ Ioi (0: ℝ) = Icc r1 r2 :=
        inter_eq_left.mpr fun _ h => lt_of_lt_of_le hr1 h.1
      have hind: (fun r: ℝ => if r1 ≤ r ∧ r ≤ r2 then ofReal (2/r) else 0) =
          (Icc r1 r2).indicator (fun r => ofReal (2/r)) := by
        ext r; by_cases h: r1 ≤ r ∧ r ≤ r2 <;> simp [h]
      rw [hind, lintegral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, hset,
        ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := r1) (b := r2))]
      have hmul2: ∫⁻ r in Ioo r1 r2, ofReal (2/r) =
          ofReal 2*∫⁻ r in Ioo r1 r2, ofReal r⁻¹ := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        rw [← ofReal_mul (by norm_num), div_eq_mul_inv]
      rw [hmul2, hlog_int r1 r2 hr1 hr12, ← ofReal_mul (by norm_num),
        ← log_div (by positivity) hr1.ne']
      congr 2; dsimp [r1, r2]; field_simp
    have hsa1: 1 ≤ √a := by rw [← sqrt_one]; exact sqrt_le_sqrt ha
    have hsal: √a ≤ lam := by rw [← sqrt_sq hlam0.le]; exact sqrt_le_sqrt hle
    have hrhs: 4*(∫⁻ τ in Ioo 1 lam, if a ≤ τ^2 then ofReal τ⁻¹ else 0) =
        ofReal (2*log (lam^2/a)) := by
      have hae: (Ioo 1 lam ∩ {τ: ℝ | a ≤ τ^2}: Set ℝ) =ᵐ[volume] Ioo (√a) lam := by
        filter_upwards [Ioo_ae_eq_Ico (a := √a) (b := lam)] with τ hτ
        exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => hτ.mpr ⟨by
            rw [← sqrt_sq (zero_lt_one.trans h1).le]; exact sqrt_le_sqrt h3, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨lt_of_le_of_lt hsa1 h1, h2⟩,
            (sq_sqrt ha0.le).symm.trans_le (sq_le_sq' (by linarith) h1.le)⟩⟩
      have hm: MeasurableSet {τ: ℝ | a ≤ τ^2} :=
        (isClosed_le continuous_const (by fun_prop)).measurableSet
      have hind: (fun τ: ℝ => if a ≤ τ^2 then ofReal τ⁻¹ else 0) =
          {τ: ℝ | a ≤ τ^2}.indicator (fun τ => ofReal τ⁻¹) := by
        ext τ; by_cases h: a ≤ τ^2 <;>
          simp [h]
      rw [hind, lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm,
        Measure.restrict_congr_set hae, hlog_int (√a) lam (lt_of_lt_of_le zero_lt_one hsa1) hsal,
        show (4: ℝ≥0∞) = ofReal 4 by norm_num, ← ofReal_mul (by norm_num)]
      congr 1
      rw [log_sqrt ha0.le, log_div (by positivity) ha0.ne', log_pow]
      push_cast; ring
    rw [hlhs, hrhs]
  · have hle': lam^2 < a := not_le.mp hle
    have hl0: (∫⁻ r in Ioi (0: ℝ),
        if a/b/lam ≤ r ∧ r ≤ lam/b then ofReal (2/r) else 0) = 0 := by
      refine (lintegral_congr fun r => ?_).trans lintegral_zero
      rw [if_neg]; rintro ⟨h1, h2⟩
      have h3: a/b ≤ lam^2/b := by
        rw [div_le_iff₀ hlam0] at h1
        calc a/b ≤ r*lam := h1
          _ ≤ lam/b*lam := mul_le_mul_of_nonneg_right h2 hlam0.le
          _ = lam^2/b := by ring
      linarith [(div_le_div_iff_of_pos_right hb).mp h3]
    have hr0: (∫⁻ τ in Ioo 1 lam, if a ≤ τ^2 then ofReal τ⁻¹ else 0) = 0 :=
      setLIntegral_eq_zero measurableSet_Ioo fun τ hτ => if_neg fun h => by
        linarith [show τ^2 < lam^2 from sq_lt_sq' (by linarith [hτ.1, hτ.2]) hτ.2]
    rw [hl0, hr0, mul_zero]

private lemma abs_eig_le_opNorm {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {B: Mat2} {μ: ℝ} (hchar: μ^2-B.trace*μ+B.det = 0) (hne: 2*μ ≠ B.trace) :
    |μ| ≤ opNorm K B := by
  obtain ⟨hnn, hsmul, -, -, hzero, -, -⟩ := gauge_props hK
  obtain ⟨-, -, hop_bound, -, -, -, -, -⟩ := opNorm_props hK
  let μ': ℝ := B.trace-μ
  have hch: (B-μ•(1: Mat2))*(B-μ'•(1: Mat2)) = 0 := by
    have hc := hchar; rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hc
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp [μ']; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two])
    · linear_combination -hc
    · ring
    · ring
    · linear_combination -hc
  have hMne: B-μ'•(1: Mat2) ≠ 0 := fun h => by
    have ht := congr_arg Matrix.trace h
    simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Matrix.zero_apply, add_zero, μ'] at ht
    rw [Matrix.trace_fin_two] at hne; exact hne (by linarith)
  have hex: ∃ w: Fin 2 → ℝ, (B-μ'•(1: Mat2)).mulVec w ≠ 0 := by
    by_contra h; have hall := fun w => not_not.mp (not_exists.mp h w); apply hMne; ext i j
    have h0 := congr_fun (hall ![1, 0]) i; have h1 := congr_fun (hall ![0, 1]) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add,
      Pi.zero_apply] at h0 h1
    fin_cases j
    · exact h0
    · exact h1
  obtain ⟨w, hw⟩ := hex
  let v := (B-μ'•(1: Mat2)).mulVec w
  have heig: B.mulVec v = μ•v := by
    have h0: ((B-μ•(1: Mat2))*(B-μ'•(1: Mat2))).mulVec w = 0 := by
      rw [hch, Matrix.zero_mulVec]
    rwa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h0
  have hgv: 0 < gauge K v := lt_of_le_of_ne (hnn v) (Ne.symm ((hzero v).not.mpr hw))
  have hb := hop_bound B v; rw [heig, hsmul] at hb
  exact le_of_mul_le_mul_right hb hgv

private lemma abs_trace_le_of_sl2_cond {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {C: Mat2} {s: ℝ} (hC: C.det = 1) (hs: 1 ≤ s)
    (hcond: opNorm K C*opNorm K (adj2 C) ≤ s^2) :
    |C.trace| ≤ s+s⁻¹ := by
  have hs0: 0 < s := lt_of_lt_of_le zero_lt_one hs
  by_cases h2: |C.trace| ≤ 2
  · have := mul_inv_cancel₀ hs0.ne'; nlinarith [sq_nonneg (s-1)]
  · have h2lt: 2 < |C.trace| := not_le.mp h2
    have hdisc: 0 < C.trace^2-4 := by nlinarith [sq_abs C.trace]
    let d: ℝ := √(C.trace^2-4)
    have hd_pos: 0 < d := sqrt_pos.mpr hdisc
    have hd2: d^2 = C.trace^2-4 := sq_sqrt hdisc.le
    let μ: ℝ := if 0 ≤ C.trace then (C.trace+d)/2 else (C.trace-d)/2
    have hμ_abs: |μ| = (|C.trace| + d)/2 := by
      by_cases ht: 0 ≤ C.trace
      · simp only [μ, if_pos ht, abs_of_nonneg ht]; exact abs_of_pos (by linarith)
      · have htn: C.trace < 0 := not_le.mp ht
        simp only [μ, if_neg ht, abs_of_neg htn]; rw [abs_of_neg (by linarith)]; ring
    have hμ1: 1 < |μ| := by rw [hμ_abs]; linarith
    have hchar1: μ^2-C.trace*μ+C.det = 0 := by
      rw [hC]; by_cases ht: 0 ≤ C.trace
      · simp only [μ, if_pos ht]; nlinarith
      · simp only [μ, if_neg ht]; nlinarith
    have hne1: 2*μ ≠ C.trace := by
      by_cases ht: 0 ≤ C.trace
      · simp only [μ, if_pos ht]; linarith
      · simp only [μ, if_neg ht]; linarith
    have hle1: |μ| ≤ opNorm K C := abs_eig_le_opNorm hK hchar1 hne1
    have hadj_tr: (adj2 C).trace = C.trace := by simp [adj2, Matrix.trace_fin_two, add_comm]
    have hadj_det: (adj2 C).det = 1 := by
      simpa [invSL] using det_invSL (ε := 1) (by norm_num) hC
    have hle2: |μ| ≤ opNorm K (adj2 C) :=
      abs_eig_le_opNorm hK (by rw [hadj_tr, hadj_det, ← hC]; exact hchar1)
        (by rw [hadj_tr]; exact hne1)
    have hμs: |μ| ≤ s := by
      have: |μ| ^ 2 ≤ s^2 :=
        (show |μ| ^ 2 ≤ opNorm K C*opNorm K (adj2 C) by nlinarith).trans hcond
      nlinarith
    have hm0: 0 < |μ| := by linarith
    have htr_eq: |C.trace| = |μ| + |μ|⁻¹ := by
      have hprod: |μ| * ((|C.trace| - d)/2) = 1 := by rw [hμ_abs]; nlinarith [sq_abs C.trace]
      have hinv: |μ|⁻¹ = (|C.trace| - d)/2 := by field_simp [hm0.ne']; linarith
      rw [hinv, hμ_abs]; ring
    rw [htr_eq]
    have hdiff: s+s⁻¹-(|μ| + |μ|⁻¹) = (s - |μ|)*(s * |μ| - 1)/(s * |μ|) := by
      field_simp; ring
    linarith [show 0 ≤ (s - |μ|)*(s * |μ| - 1)/(s * |μ|) from
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)]

private lemma condSet_trace_bounds {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {ε τ: ℝ} (hε: ε^2 = 1) (hτ: 1 ≤ τ) :
    (∀ B1 ∈ condSet K ε τ, ∀ B2 ∈ condSet K ε τ,
      |(B1*invSL ε B2).trace| ≤ τ^2+(τ^2)⁻¹ ∧
      |(B1*B2).trace| ≤ τ^2+(τ^2)⁻¹) ∧
    (ε = 1 → ∀ B ∈ condSet K ε τ, |B.trace| ≤ τ+τ⁻¹) ∧
    (ε = -1 → ∀ B ∈ condSet K ε τ, |B.trace| ≤ τ-τ⁻¹) := by
  obtain ⟨hop_nn, -, -, -, -, hop_mul, -, -⟩ := opNorm_props hK
  have hτ2: 1 ≤ τ^2 := by nlinarith
  have hadj_of_prod: ∀ P Q: Mat2, P.det = ε → Q.det = ε →
      adj2 (P*Q) = invSL ε Q*invSL ε P := fun P Q hP hQ => by
    have hPQ: (P*Q).det = 1 := by rw [Matrix.det_mul, hP, hQ, ← sq, hε]
    calc adj2 (P*Q) = adj2 (P*Q)*((P*Q)*(invSL ε Q*invSL ε P)) := by
          rw [Matrix.mul_assoc P Q, ← Matrix.mul_assoc Q, mul_invSL hε hQ, Matrix.one_mul,
            mul_invSL hε hP, Matrix.mul_one]
      _ = (adj2 (P*Q)*(P*Q))*(invSL ε Q*invSL ε P) := by rw [← Matrix.mul_assoc]
      _ = invSL ε Q*invSL ε P := by rw [adj2_mul, hPQ, one_smul, Matrix.one_mul]
  have hinv_inv: ∀ B: Mat2, B.det = ε → invSL ε (invSL ε B) = B := fun B hB => by
    calc invSL ε (invSL ε B) = (B*invSL ε B)*invSL ε (invSL ε B) := by
          rw [mul_invSL hε hB, Matrix.one_mul]
      _ = B*(invSL ε B*invSL ε (invSL ε B)) := by rw [Matrix.mul_assoc]
      _ = B := by rw [mul_invSL hε (det_invSL hε hB), Matrix.mul_one]
  refine ⟨fun B1 ⟨hd1, hc1⟩ B2 ⟨hd2, hc2⟩ => ⟨?_, ?_⟩,
    fun h1 B ⟨hd, hc⟩ => ?_, fun hm1 B ⟨hd, hc⟩ => ?_⟩
  · refine abs_trace_le_of_sl2_cond hK
      (by rw [Matrix.det_mul, hd1, det_invSL hε hd2, ← sq, hε]) hτ2 ?_
    rw [hadj_of_prod B1 (invSL ε B2) hd1 (det_invSL hε hd2), hinv_inv B2 hd2]
    have n1 := hop_nn B1; have n2 := hop_nn B2
    have n1' := hop_nn (invSL ε B1); have n2' := hop_nn (invSL ε B2)
    calc opNorm K (B1*invSL ε B2)*opNorm K (B2*invSL ε B1)
        ≤ (opNorm K B1*opNorm K (invSL ε B2))*(opNorm K B2*opNorm K (invSL ε B1)) :=
          mul_le_mul (hop_mul _ _) (hop_mul _ _) (hop_nn _) (by positivity)
      _ = (opNorm K B1*opNorm K (invSL ε B1))*(opNorm K B2*opNorm K (invSL ε B2)) := by ring
      _ ≤ τ^2*τ^2 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (τ^2)^2 := by ring
  · refine abs_trace_le_of_sl2_cond hK (by rw [Matrix.det_mul, hd1, hd2, ← sq, hε]) hτ2 ?_
    rw [hadj_of_prod B1 B2 hd1 hd2]
    have n1 := hop_nn B1; have n2 := hop_nn B2
    have n1' := hop_nn (invSL ε B1); have n2' := hop_nn (invSL ε B2)
    calc opNorm K (B1*B2)*opNorm K (invSL ε B2*invSL ε B1)
        ≤ (opNorm K B1*opNorm K B2)*(opNorm K (invSL ε B2)*opNorm K (invSL ε B1)) :=
          mul_le_mul (hop_mul _ _) (hop_mul _ _) (hop_nn _) (by positivity)
      _ = (opNorm K B1*opNorm K (invSL ε B1))*(opNorm K B2*opNorm K (invSL ε B2)) := by ring
      _ ≤ τ^2*τ^2 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (τ^2)^2 := by ring
  · subst h1; exact abs_trace_le_of_sl2_cond hK hd hτ (by simpa [invSL] using hc)
  · subst hm1
    let d: ℝ := √(B.trace^2+4)
    have hd_pos: 0 < d := sqrt_pos.mpr (by positivity)
    have hd2: d^2 = B.trace^2+4 := sq_sqrt (by positivity)
    let μ: ℝ := if 0 ≤ B.trace then (B.trace+d)/2 else (B.trace-d)/2
    have hμ_abs: |μ| = (|B.trace| + d)/2 := by
      by_cases ht: 0 ≤ B.trace
      · simp only [μ, if_pos ht, abs_of_nonneg ht]; exact abs_of_pos (by linarith)
      · have htn: B.trace < 0 := not_le.mp ht
        simp only [μ, if_neg ht, abs_of_neg htn]; rw [abs_of_neg (by linarith)]; ring
    have hμ1: 1 ≤ |μ| := by
      have: 2 ≤ d := by nlinarith
      rw [hμ_abs]; linarith [abs_nonneg B.trace]
    have hchar1: μ^2-B.trace*μ+B.det = 0 := by
      rw [hd]; by_cases ht: 0 ≤ B.trace
      · simp only [μ, if_pos ht]; nlinarith
      · simp only [μ, if_neg ht]; nlinarith
    have hne1: 2*μ ≠ B.trace := by
      by_cases ht: 0 ≤ B.trace
      · simp only [μ, if_pos ht]; linarith
      · simp only [μ, if_neg ht]; linarith
    have hle1: |μ| ≤ opNorm K B := abs_eig_le_opNorm hK hchar1 hne1
    have hItr: (invSL (-1) B).trace = -B.trace := by
      simp [invSL, adj2, Matrix.trace_fin_two, add_comm]
    have hIdet: (invSL (-1) B).det = -1 := det_invSL (by norm_num) hd
    have hle2: |-μ| ≤ opNorm K (invSL (-1) B) :=
      abs_eig_le_opNorm hK (by rw [hItr, hIdet, ← hd]; linarith [hchar1])
        (by rw [hItr]; intro h; exact hne1 (by linarith))
    rw [abs_neg] at hle2
    have hμτ: |μ| ≤ τ := by
      have: |μ| ^ 2 ≤ τ^2 :=
        (show |μ| ^ 2 ≤ opNorm K B*opNorm K (invSL (-1) B) by nlinarith).trans hc
      nlinarith
    have hm0: 0 < |μ| := by linarith
    have htr_eq: |B.trace| = |μ| - |μ|⁻¹ := by
      have hprod: |μ| * ((d - |B.trace|)/2) = 1 := by rw [hμ_abs]; nlinarith [sq_abs B.trace]
      have hinv: |μ|⁻¹ = (d - |B.trace|)/2 := by field_simp [hm0.ne']; linarith
      rw [hinv, hμ_abs]; ring
    rw [htr_eq]; linarith [inv_anti₀ hm0 hμτ]

private lemma opNorm_disk_sq (M: Mat2) (F: ℝ) (hMd: M.det^2 = 1)
    (hFdef: M 0 0^2+M 0 1^2+M 1 0^2+M 1 1^2 = F) :
    opNorm disk M^2 = (F+√(F^2-4))/2 := by
  have hgauge_disk: ∀ x: Fin 2 → ℝ, gauge disk x = √(x 0^2+x 1^2) := fun x => by
    obtain ⟨hnn, hsmul, -, hmem, hzero, -, -⟩ := gauge_props isSymmBody_disk
    by_cases hx: x 0^2+x 1^2 = 0
    · have hx0: x = 0 := by
        have h0: x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        have h1: x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        ext i; fin_cases i
        · exact h0
        · exact h1
      simp [hx0]
    · have hr: 0 < √(x 0^2+x 1^2) :=
        sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hx))
      have hle: gauge disk x ≤ √(x 0^2+x 1^2) := by
        have h1: (√(x 0^2+x 1^2))⁻¹•x ∈ disk := by
          change ((√(x 0^2+x 1^2))⁻¹*x 0)^2+((√(x 0^2+x 1^2))⁻¹*x 1)^2 ≤ 1
          have hsq := sq_sqrt (show 0 ≤ x 0^2+x 1^2 by positivity)
          field_simp; linarith
        have h2 := (hmem _).mp h1
        rw [hsmul, abs_of_pos (inv_pos.mpr hr)] at h2
        linarith [(inv_mul_le_iff₀ hr).mp h2]
      have hge: √(x 0^2+x 1^2) ≤ gauge disk x := by
        have hg0: 0 < gauge disk x := lt_of_le_of_ne (hnn x) fun h0 => by
          simp [(hzero x).mp h0.symm] at hx
        have h1: (gauge disk x)⁻¹•x ∈ disk := (hmem _).mpr (by
          rw [hsmul, abs_of_pos (inv_pos.mpr hg0), inv_mul_cancel₀ hg0.ne'])
        change ((gauge disk x)⁻¹*x 0)^2+((gauge disk x)⁻¹*x 1)^2 ≤ 1 at h1
        have h2: x 0^2+x 1^2 ≤ gauge disk x^2 := by field_simp at h1; linarith
        rw [← sqrt_sq hg0.le]; exact sqrt_le_sqrt h2
      exact le_antisymm hle hge
  exact (show opNorm disk M^2 = (F+√(F^2-4))/2 from by
    have hMd' := hMd; rw [Matrix.det_fin_two] at hMd'
    have hF2: 2 ≤ F := by
      rw [← hFdef]; rcases sq_eq_one_iff.mp hMd' with h1 | h1
      · nlinarith [sq_nonneg (M 0 0-M 1 1), sq_nonneg (M 0 1+M 1 0)]
      · nlinarith [sq_nonneg (M 0 0+M 1 1), sq_nonneg (M 0 1-M 1 0)]
    have hdisc: 0 ≤ F^2-4 := by nlinarith
    let lp: ℝ := (F+√(F^2-4))/2
    have hlp1: 1 ≤ lp := by dsimp [lp]; linarith [sqrt_nonneg (F^2-4)]
    have hlp_char: lp^2-F*lp+1 = 0 := by dsimp [lp]; nlinarith [sq_sqrt hdisc]
    let q00: ℝ := M 0 0^2+M 1 0^2
    let q01: ℝ := M 0 0*M 0 1+M 1 0*M 1 1
    let q11: ℝ := M 0 1^2+M 1 1^2
    have hq_tr: q00+q11 = F := by rw [← hFdef]; dsimp [q00, q11]; ring
    have hq_det: q00*q11-q01^2 = 1 := by dsimp [q00, q01, q11]; linear_combination hMd'
    have ha_sum: (lp-q00)+(lp-q11) = √(F^2-4) := by dsimp [lp]; linarith
    have ha_prod: (lp-q00)*(lp-q11) = q01^2 := by
      linear_combination hlp_char-lp*hq_tr+hq_det
    have ha_nn: 0 ≤ lp-q00 ∧ 0 ≤ lp-q11 := by
      have hs: 0 ≤ (lp-q00)+(lp-q11) := by rw [ha_sum]; exact sqrt_nonneg _
      have hp: 0 ≤ (lp-q00)*(lp-q11) := by rw [ha_prod]; positivity
      exact ⟨by nlinarith, by nlinarith⟩
    have hmv_sq: ∀ x: Fin 2 → ℝ, (M.mulVec x) 0^2+(M.mulVec x) 1^2 =
        q00*x 0^2+2*q01*x 0*x 1+q11*x 1^2 := fun x => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, q00, q01, q11]; ring
    obtain ⟨-, -, hop_bound, hop_le, -, -, -, -⟩ := opNorm_props isSymmBody_disk
    have hle: opNorm disk M ≤ √lp := by
      refine hop_le M (√lp) (by positivity) fun x (hx: x 0^2+x 1^2 ≤ 1) => ?_
      rw [hgauge_disk]; refine sqrt_le_sqrt ?_
      have hdiff: 0 ≤ lp*(x 0^2+x 1^2) -
          (q00*x 0^2+2*q01*x 0*x 1+q11*x 1^2) := by
        by_cases ha: 0 < lp-q00
        · have: (lp-q00)*(lp*(x 0^2+x 1^2) -
              (q00*x 0^2+2*q01*x 0*x 1+q11*x 1^2)) =
              ((lp-q00)*x 0-q01*x 1)^2 := by linear_combination x 1^2*ha_prod
          exact nonneg_of_mul_nonneg_right
            (by linarith [sq_nonneg ((lp-q00)*x 0-q01*x 1)]) ha
        · have ha0: lp-q00 = 0 := le_antisymm (not_lt.mp ha) ha_nn.1
          have hq0: q01 = 0 := sq_eq_zero_iff.mp (by rw [← ha_prod, ha0, zero_mul])
          have hql: q00 = lp := by linarith
          rw [hq0, hql, show lp*(x 0^2+x 1^2) -
            (lp*x 0^2+2*0*x 0*x 1+q11*x 1^2) =
            (lp-q11)*x 1^2 by ring]
          exact mul_nonneg ha_nn.2 (sq_nonneg _)
      have hlp0: 0 ≤ lp := le_trans zero_le_one hlp1
      rw [hmv_sq]
      calc q00*x 0^2+2*q01*x 0*x 1+q11*x 1^2
          ≤ lp*(x 0^2+x 1^2) := by linarith [hdiff]
        _ ≤ lp := mul_le_of_le_one_right hlp0 hx
    have hge: √lp ≤ opNorm disk M := by
      have hex: ∃ v: Fin 2 → ℝ, v 0^2+v 1^2 ≠ 0 ∧
          (lp-q00)*v 0 = q01*v 1 ∧ q01*v 0 = (lp-q11)*v 1 := by
        obtain ⟨a0, ha0e⟩: ∃ a0: ℝ, lp-q00 = a0 := ⟨_, rfl⟩
        obtain ⟨a1, ha1e⟩: ∃ a1: ℝ, lp-q11 = a1 := ⟨_, rfl⟩
        obtain ⟨b0, hb0e⟩: ∃ b0: ℝ, q01 = b0 := ⟨_, rfl⟩
        rw [ha0e, ha1e, hb0e] at ha_prod ⊢
        by_cases ha: a0 ≠ 0
        · refine ⟨![b0, a0], fun h => ha ?_, by dsimp; ring, by dsimp; linarith [ha_prod]⟩
          dsimp at h; exact sq_eq_zero_iff.mp (by linarith [sq_nonneg b0, sq_nonneg a0])
        · have ha0: a0 = 0 := not_ne_iff.mp ha
          have hb0: b0 = 0 := sq_eq_zero_iff.mp (by rw [← ha_prod, ha0, zero_mul])
          exact ⟨![1, 0], by norm_num, by simp [ha0, hb0], by simp [hb0]⟩
      obtain ⟨v, hv, he1, he2⟩ := hex
      have h1 := hop_bound M v
      rw [hgauge_disk, hgauge_disk, hmv_sq] at h1
      have heq: q00*v 0^2+2*q01*v 0*v 1+q11*v 1^2 =
          lp*(v 0^2+v 1^2) := by
        linear_combination -v 0*he1+v 1*he2
      have hlp0: 0 ≤ lp := le_trans zero_le_one hlp1
      have hvp: 0 < √(v 0^2+v 1^2) :=
        sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hv))
      rw [heq, sqrt_mul hlp0] at h1
      exact le_of_mul_le_mul_right h1 hvp
    rw [le_antisymm hle hge, sq_sqrt (le_trans zero_le_one hlp1)])

private lemma condSet_disk_iff {ε τ: ℝ} {B: Mat2}
    (hε: ε^2 = 1) (hB: B.det = ε) (hτ: 1 ≤ τ) :
    B ∈ condSet disk ε τ ↔
      B 0 0^2+B 0 1^2+B 1 0^2+B 1 1^2 ≤ τ^2+(τ^2)⁻¹ := by
  set F := B 0 0^2+B 0 1^2+B 1 0^2+B 1 1^2
  have hFI: (invSL ε B) 0 0^2+(invSL ε B) 0 1^2 +
      (invSL ε B) 1 0^2+(invSL ε B) 1 1^2 = F := by
    simp only [invSL, adj2, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (ε*B 1 1)^2+(ε*-B 0 1)^2+(ε*-B 1 0)^2+(ε*B 0 0)^2
        = ε^2*F := by dsimp [F]; ring
      _ = F := by rw [hε, one_mul]
  have hB2 := opNorm_disk_sq B F (by rw [hB]; exact hε) rfl
  have hI2 := opNorm_disk_sq (invSL ε B) F (by rw [det_invSL hε hB]; exact hε) hFI
  obtain ⟨hop_nn, -, -, -, -, -, -, -⟩ := opNorm_props isSymmBody_disk
  have heq_op: opNorm disk (invSL ε B) = opNorm disk B := by
    nlinarith [hop_nn B, hop_nn (invSL ε B)]
  have hF2: 2 ≤ F := by
    have hd := hB; rw [Matrix.det_fin_two] at hd
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · nlinarith [sq_nonneg (B 0 0-B 1 1), sq_nonneg (B 0 1+B 1 0)]
    · nlinarith [sq_nonneg (B 0 0+B 1 1), sq_nonneg (B 0 1-B 1 0)]
  let lp := (F+√(F^2-4))/2
  have hlp1: 1 ≤ lp := by dsimp [lp]; linarith [sqrt_nonneg (F^2-4)]
  have hprod_eq: opNorm disk B*opNorm disk (invSL ε B) = lp := by
    rw [heq_op, ← sq]; exact hB2
  have hlp0: 0 < lp := by linarith
  have hF_lp: F = lp+lp⁻¹ := by
    have hpm: lp*((F-√(F^2-4))/2) = 1 := by
      have hsq: √(F^2-4)^2 = F^2-4 := sq_sqrt (by nlinarith)
      calc lp*((F-√(F^2-4))/2) = (F^2-√(F^2-4)^2)/4 := by dsimp [lp]; ring
        _ = 1 := by rw [hsq]; ring
    have: lp⁻¹ = (F-√(F^2-4))/2 := by field_simp [hlp0.ne']; linarith
    rw [this]; dsimp [lp]; ring
  change (B.det = ε ∧ opNorm disk B*opNorm disk (invSL ε B) ≤ τ^2) ↔ F ≤ τ^2+(τ^2)⁻¹
  rw [hB, hprod_eq, hF_lp]; simp only [true_and]
  have hτ2: 0 < τ^2 := by positivity
  have hdiff: τ^2+(τ^2)⁻¹-(lp+lp⁻¹) =
      (τ^2-lp)*(τ^2*lp-1)/(τ^2*lp) := by field_simp; ring
  have hden_p: 0 < τ^2*lp := mul_pos hτ2 (lt_of_lt_of_le zero_lt_one hlp1)
  have hτ2_1: 1 ≤ τ^2 := by nlinarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnn: 0 ≤ (τ^2-lp)*(τ^2*lp-1)/(τ^2*lp) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr h) (by nlinarith)) hden_p.le
    linarith
  · by_contra h; have hgt := not_le.mp h
    have hneg: (τ^2-lp)*(τ^2*lp-1)/(τ^2*lp) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by nlinarith)) hden_p
    linarith

private lemma r4_boundary_null :
    volume {p: R4 | p.2.1 = 0} = 0 ∧
    volume {p: R4 | p.1.2+p.2.1 = 0} = 0 ∧
    volume {p: R4 | (p.1.1+p.2.2)^2 = 4*(p.1.1*p.2.2-p.1.2*p.2.1)} = 0 := by
  have h1: volume {p: R4 | p.2.1 = 0} = 0 := by
    have hm: MeasurableSet {p: R4 | p.2.1 = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [show (volume: Measure R4) = (volume: Measure (ℝ×ℝ)).prod (volume: Measure (ℝ×ℝ))
      from rfl, Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr
      (Eventually.of_forall fun _ => ?_)
    have: {q: ℝ×ℝ | q.1 = 0} = ({0}: Set ℝ) ×ˢ univ := by ext q; simp
    change volume {q: ℝ×ℝ | q.1 = 0} = 0
    rw [this, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, volume_singleton, zero_mul]
  have hgraph_b: ∀ (S: Set R4), MeasurableSet S → (∀ p ∈ S, p.2.1 ≠ 0) →
      (∀ a c d: ℝ, c ≠ 0 → ∃ b0: ℝ, ∀ b: ℝ, ((a, b), (c, d)) ∈ S → b = b0) →
      volume S = 0 := by
    intro S hSm hne hsing
    rw [show (volume: Measure R4) = (volume: Measure (ℝ×ℝ)).prod (volume: Measure (ℝ×ℝ))
      from rfl, Measure.prod_apply_symm hSm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)).mpr
      (Eventually.of_forall fun cd => ?_)
    by_cases hc: cd.1 = 0
    · have hemp: (Prod.mk · cd) ⁻¹' S = (∅: Set (ℝ×ℝ)) := by
        ext ab; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => hne _ h hc
      simp [hemp]
    · have hm3: MeasurableSet {ab: ℝ×ℝ | (ab, cd) ∈ S} :=
        measurable_prodMk_left (measurable_swap hSm)
      change volume {ab: ℝ×ℝ | (ab, cd) ∈ S} = 0
      rw [show (volume: Measure (ℝ×ℝ)) = (volume: Measure ℝ).prod (volume: Measure ℝ) from rfl,
        Measure.prod_apply hm3]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm3)).mpr
        (Eventually.of_forall fun a => ?_)
      obtain ⟨b1, hb1⟩ := hsing a cd.1 cd.2 hc
      exact measure_mono_null (fun b hb => mem_singleton_iff.mpr (hb1 b hb)) volume_singleton
  have h2: volume {p: R4 | p.1.2+p.2.1 = 0} = 0 := by
    let S: Set R4 := {p | p.1.2+p.2.1 = 0 ∧ p.2.1 ≠ 0}
    exact measure_mono_null (t := {p: R4 | p.2.1 = 0} ∪ S)
      (fun p hp => if hc: p.2.1 = 0 then Or.inl hc else Or.inr ⟨hp, hc⟩)
      (measure_union_null h1 (hgraph_b S
        ((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
          (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl)
        (fun _ h => h.2) (fun _ c _ _ => ⟨-c, fun _ h => by linarith [h.1]⟩)))
  have h3: volume {p: R4 | (p.1.1+p.2.2)^2 = 4*(p.1.1*p.2.2-p.1.2*p.2.1)} = 0 := by
    let S: Set R4 :=
      {p | (p.1.1+p.2.2)^2 = 4*(p.1.1*p.2.2-p.1.2*p.2.1) ∧ p.2.1 ≠ 0}
    exact measure_mono_null (t := {p: R4 | p.2.1 = 0} ∪ S)
      (fun p hp => if hc: p.2.1 = 0 then Or.inl hc else Or.inr ⟨hp, hc⟩)
      (measure_union_null h1 (hgraph_b S
        ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
          (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl)
        (fun _ h => h.2) (fun a c d hc => ⟨-((a-d)^2)/(4*c), fun b h => by
          have hc4: 4*c ≠ 0 := mul_ne_zero (by norm_num) hc
          field_simp [hc4]; linarith [h.1]⟩)))
  exact ⟨h1, h2, h3⟩

-- Disintegrate Haar measure in determinant and trace coordinates.

private noncomputable def matEll (z: ℝ×ℝ): Mat2 :=
  !![-z.1/z.2, (z.1^2+z.2^2)/z.2; -1/z.2, z.1/z.2]

private noncomputable def unitEll (sgn T: ℝ) (z: ℝ×ℝ): Mat2 :=
  (T/2)•(1: Mat2)+(sgn*√(4-T^2)/2)•matEll z

private lemma unitEll_det {sgn T: ℝ} {z: ℝ×ℝ}
    (hsgn: sgn^2 = 1) (hT: T ∈ Ioo (-2: ℝ) 2) (hy: 0 < z.2) :
    (unitEll sgn T z).det = 1 := by
  have hy0: z.2 ≠ 0 := hy.ne'
  have hsq: √(4-T^2)^2 = 4-T^2 := sq_sqrt (by nlinarith [hT.1, hT.2])
  simp only [unitEll, matEll, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
    mul_one, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  generalize √(4-T^2) = s at hsq ⊢
  field_simp [hy0]
  linear_combination (4-T^2)*z.2^2*hsgn+sgn^2*z.2^2*hsq

private def domEll: Set R4 := (Ioi 0 ×ˢ Ioo (-2) 2) ×ˢ (univ ×ˢ Ioi 0)

private noncomputable def phiEll (sgn: ℝ) (p: R4): R4 :=
  let r := p.1.1; let T := p.1.2; let x := p.2.1; let y := p.2.2
  let α := sgn*√(4-T^2)/2
  ((r*(T/2-α*x/y), r*(α*(x^2+y^2)/y)),
   (r*(-α/y), r*(T/2+α*x/y)))

private lemma toMat4_phiEll (sgn: ℝ) (p: R4) :
    toMat4 (phiEll sgn p) = p.1.1•unitEll sgn p.1.2 p.2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one];
      dsimp [toMat4, phiEll, unitEll, matEll, Matrix.one_apply]; ring)

private lemma lintegral_elliptic_chart {sgn: ℝ} (hsgn: sgn^2 = 1) (g: R4 → ℝ≥0∞) :
    (∫⁻ q in {q: R4 | 0 < (toMat4 q).det ∧
        (toMat4 q).trace^2 < 4*(toMat4 q).det ∧ sgn*q.2.1 < 0},
        ofReal (|(toMat4 q).det| ^ 2)⁻¹*g q) =
      ∫⁻ p in domEll,
        ofReal ((2/p.1.1)*(√(4-p.1.2^2)/2)*(p.2.2^2)⁻¹) *
          g (phiEll sgn p) := by
  have hm_dom: MeasurableSet domEll :=
    (measurableSet_Ioi.prod measurableSet_Ioo).prod (MeasurableSet.univ.prod measurableSet_Ioi)
  have hsgn_ne: sgn ≠ 0 := fun h => by simp [h] at hsgn
  have himg: phiEll sgn '' domEll =
      {q: R4 | 0 < (toMat4 q).det ∧
        (toMat4 q).trace^2 < 4*(toMat4 q).det ∧ sgn*q.2.1 < 0} := by
    ext q; constructor
    · rintro ⟨p, ⟨⟨hr, hT⟩, ⟨-, hy⟩⟩, rfl⟩
      change 0 < p.1.1 at hr; change 0 < p.2.2 at hy
      have hd: (toMat4 (phiEll sgn p)).det = p.1.1^2 := by
        rw [toMat4_phiEll, Matrix.det_smul, Fintype.card_fin, unitEll_det hsgn hT hy, mul_one]
      have ht: (toMat4 (phiEll sgn p)).trace = p.1.1*p.1.2 := by
        simp [phiEll, toMat4, Matrix.trace_fin_two]; ring
      have hs4: 0 < √(4-p.1.2^2) := sqrt_pos.mpr (by nlinarith [hT.1, hT.2])
      refine ⟨by rw [hd]; positivity,
        by have hT4: p.1.2^2 < 4 := by nlinarith [hT.1, hT.2]
           rw [hd, ht, mul_pow]; nlinarith [mul_lt_mul_of_pos_left hT4 (sq_pos_of_pos hr)], ?_⟩
      change sgn*(p.1.1*(-(sgn*√(4-p.1.2^2)/2)/p.2.2)) < 0
      rw [show sgn*(p.1.1*(-(sgn*√(4-p.1.2^2)/2)/p.2.2)) =
        -(sgn^2*(p.1.1*√(4-p.1.2^2)/(2*p.2.2))) by ring, hsgn, one_mul]
      exact neg_lt_zero.mpr (by positivity)
    · rintro ⟨hd, htr, hq21⟩
      let r: ℝ := √(toMat4 q).det
      have hr: 0 < r := sqrt_pos.mpr hd
      have hr2: r^2 = (toMat4 q).det := sq_sqrt hd.le
      let T: ℝ := (toMat4 q).trace/r
      have hT2: T^2 < 4 := by dsimp [T]; rw [div_pow, hr2, div_lt_iff₀ hd]; exact htr
      have hT: T ∈ Ioo (-2: ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
      let α: ℝ := sgn*√(4-T^2)/2
      have hsα: 0 < sgn*α := by
        rw [show sgn*α = sgn^2*√(4-T^2)/2 by dsimp [α]; ring, hsgn, one_mul]
        exact half_pos (sqrt_pos.mpr (by linarith))
      have hq21_ne: q.2.1 ≠ 0 := fun h => by simp [h] at hq21
      let y: ℝ := -(r*α)/q.2.1
      have hy: 0 < y := by
        have: y = r*(sgn*α)*(-(sgn*q.2.1))/(sgn^2*q.2.1^2) := by
          dsimp [y]; field_simp [hq21_ne, hsgn_ne]
        rw [this, hsgn, one_mul]
        exact div_pos (mul_pos (mul_pos hr hsα) (neg_pos.mpr hq21)) (sq_pos_of_ne_zero hq21_ne)
      let x: ℝ := (q.2.2-q.1.1)/(-2*q.2.1)
      refine ⟨((r, T), (x, y)), ⟨⟨hr, hT⟩, ⟨mem_univ _, hy⟩⟩, ?_⟩
      have hα_ne: α ≠ 0 := fun h => by simp [h] at hsα
      have hy_ne: y ≠ 0 := hy.ne'
      have hα2: 4*α^2 = 4-T^2 := by
        dsimp [α]; rw [div_pow, mul_pow, hsgn, one_mul, sq_sqrt (by linarith)]; ring
      have hrT: r*T = q.1.1+q.2.2 := by
        dsimp [T]; rw [mul_div_cancel₀ _ hr.ne']; simp [toMat4, Matrix.trace_fin_two]
      have hdet_q: q.1.1*q.2.2-q.1.2*q.2.1 = r^2 := by
        simpa [toMat4, Matrix.det_fin_two] using hr2.symm
      have hry: r*(-α/y) = q.2.1 := by dsimp [y]; field_simp [hq21_ne, hr.ne', hα_ne]
      have hrx: r*(α*x/y) = (q.2.2-q.1.1)/2 := by
        dsimp [x, y]; field_simp [hq21_ne, hr.ne', hα_ne]
      have he00: r*(T/2-α*x/y) = q.1.1 := by linarith
      have he11: r*(T/2+α*x/y) = q.2.2 := by linarith
      have he01: r*(α*(x^2+y^2)/y) = q.1.2 := by
        have h1: r*(T/2-α*x/y)*(r*(T/2+α*x/y)) -
            r*(α*(x^2+y^2)/y)*(r*(-α/y)) = r^2 := by
          have: r*(T/2-α*x/y)*(r*(T/2+α*x/y)) -
              r*(α*(x^2+y^2)/y)*(r*(-α/y)) =
              r^2*(T^2+4*α^2)/4 := by field_simp [hy_ne]; ring
          rw [this, hα2]; ring
        rw [he00, he11, hry] at h1
        exact mul_right_cancel₀ hq21_ne (by linarith)
      exact Prod.ext (Prod.ext he00 he01) (Prod.ext hry he11)
  have hinj: InjOn (phiEll sgn) domEll := by
    rintro p1 ⟨⟨hr1, hT1⟩, ⟨-, hy1⟩⟩ p2 ⟨⟨hr2, hT2⟩, ⟨-, hy2⟩⟩ heq
    change 0 < p1.1.1 at hr1; change 0 < p2.1.1 at hr2
    change 0 < p1.2.2 at hy1; change 0 < p2.2.2 at hy2
    have hdr: p1.1.1 = p2.1.1 := by
      have h := congr_arg (fun q => (toMat4 q).det) heq
      simp only [toMat4_phiEll, Matrix.det_smul, Fintype.card_fin,
        unitEll_det hsgn hT1 hy1, unitEll_det hsgn hT2 hy2, mul_one] at h
      nlinarith
    have hdT: p1.1.2 = p2.1.2 := by
      have h := congr_arg (fun q => q.1.1+q.2.2) heq
      have h1: (phiEll sgn p1).1.1+(phiEll sgn p1).2.2 = p1.1.1*p1.1.2 := by
        dsimp [phiEll]; ring
      have h2: (phiEll sgn p2).1.1+(phiEll sgn p2).2.2 = p2.1.1*p2.1.2 := by
        dsimp [phiEll]; ring
      rw [h1, h2, hdr] at h; exact mul_left_cancel₀ hr2.ne' h
    have hα_ne: sgn*√(4-p2.1.2^2)/2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hsgn_ne
        (sqrt_pos.mpr (by nlinarith [hT2.1, hT2.2])).ne') (by norm_num)
    have hdy: p1.2.2 = p2.2.2 := by
      have h := congr_arg (fun q => q.2.1) heq
      dsimp only [phiEll] at h; rw [hdr, hdT] at h
      have h' := mul_left_cancel₀ hr2.ne' h
      have h1: -(sgn*√(4-p2.1.2^2)/2)*p2.2.2 =
          -(sgn*√(4-p2.1.2^2)/2)*p1.2.2 := by
        have e1 := (div_eq_div_iff hy1.ne' hy2.ne').mp h'; linarith
      exact (mul_left_cancel₀ (neg_ne_zero.mpr hα_ne) h1).symm
    have hdx: p1.2.1 = p2.2.1 := by
      have h := congr_arg (fun q => q.2.2-q.1.1) heq
      dsimp only [phiEll] at h; rw [hdr, hdT, hdy] at h
      generalize sgn*√(4-p2.1.2^2)/2 = α at hα_ne h
      have h1: 2*p2.1.1*α*(p1.2.1-p2.2.1)/p2.2.2 = 0 := by
        have: p2.1.1*(p2.1.2/2+α*p1.2.1/p2.2.2) -
            p2.1.1*(p2.1.2/2-α*p1.2.1/p2.2.2) -
            (p2.1.1*(p2.1.2/2+α*p2.2.1/p2.2.2) -
             p2.1.1*(p2.1.2/2-α*p2.2.1/p2.2.2)) =
            2*p2.1.1*α*(p1.2.1-p2.2.1)/p2.2.2 := by ring
        linarith
      have h2 := (div_eq_zero_iff.mp h1).resolve_right hy2.ne'
      have h3 := (mul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hr2.ne') hα_ne)
      linarith
    exact Prod.ext (Prod.ext hdr hdT) (Prod.ext hdx hdy)
  let dPhi: R4 → R4 →L[ℝ] R4 := fun p =>
    let r := p.1.1; let T := p.1.2; let x := p.2.1; let y := p.2.2
    let s := √(4-T^2); let α := sgn*s/2; let dα := -(sgn*T)/(2*s)
    mkCLM4
      ((T/2-α*x/y)•pr00+(r*(1/2-dα*x/y))•pr01 +
        (-(r*α/y))•pr10+(r*α*x/y^2)•pr11)
      ((α*(x^2+y^2)/y)•pr00+(r*dα*(x^2+y^2)/y)•pr01 +
        (r*α*(2*x)/y)•pr10+(r*α*(y^2-x^2)/y^2)•pr11)
      ((-α/y)•pr00+(-(r*dα)/y)•pr01+(0: ℝ)•pr10+(r*α/y^2)•pr11)
      ((T/2+α*x/y)•pr00+(r*(1/2+dα*x/y))•pr01 +
        (r*α/y)•pr10+(-(r*α*x)/y^2)•pr11)
  have hderiv: ∀ p ∈ domEll, HasFDerivWithinAt (phiEll sgn) (dPhi p) domEll p := by
    rintro p ⟨⟨_, hT⟩, ⟨-, hy⟩⟩
    have hr_d: HasFDerivAt (fun q: R4 => q.1.1) pr00 p := pr00.hasFDerivAt
    have hT_d: HasFDerivAt (fun q: R4 => q.1.2) pr01 p := pr01.hasFDerivAt
    have hx_d: HasFDerivAt (fun q: R4 => q.2.1) pr10 p := pr10.hasFDerivAt
    have hy_d: HasFDerivAt (fun q: R4 => q.2.2) pr11 p := pr11.hasFDerivAt
    have h4T: 4-p.1.2^2 ≠ 0 := (show 0 < 4-p.1.2^2 by nlinarith [hT.1, hT.2]).ne'
    have hs_ne: √(4-p.1.2^2) ≠ 0 :=
      (sqrt_pos.mpr (by nlinarith [hT.1, hT.2])).ne'
    have hy_ne: p.2.2 ≠ 0 := (hy: 0 < p.2.2).ne'
    have hα_d: HasFDerivAt (fun q: R4 => sgn*√(4-q.1.2^2)/2)
        ((-(sgn*p.1.2)/(2*√(4-p.1.2^2)))•pr01) p := by
      have hsub: HasDerivAt (fun t: ℝ => 4-t^2) (-2*p.1.2) p.1.2 :=
        ((hasDerivAt_pow 2 p.1.2).const_sub 4).congr_deriv (by ring)
      have hd1: HasDerivAt (fun t: ℝ => sgn*√(4-t^2)/2)
          (-(sgn*p.1.2)/(2*√(4-p.1.2^2))) p.1.2 :=
        (((hsub.sqrt h4T).const_mul sgn).div_const 2).congr_deriv
          (by field_simp [hs_ne])
      simpa only [Function.comp_def] using hd1.comp_hasFDerivAt p hT_d
    have hyi_d: HasFDerivAt (fun q: R4 => (q.2.2)⁻¹) ((-(p.2.2^2)⁻¹)•pr11) p := by
      simpa only [Function.comp_def] using (hasDerivAt_inv hy_ne).comp_hasFDerivAt p hy_d
    have hT2_d: HasFDerivAt (fun q: R4 => q.1.2/2) ((1/2: ℝ)•pr01) p := by
      exact ((1/2: ℝ)•pr01).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [pr01]; ring)
    refine (hasFDerivAt_r4 ?_ ?_ ?_ ?_).hasFDerivWithinAt
    · exact ((hr_d.mul (hT2_d.sub ((hα_d.mul hx_d).mul hyi_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
    · exact ((hr_d.mul ((hα_d.mul ((hx_d.pow 2).add (hy_d.pow 2))).mul hyi_d)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
    · exact ((hr_d.mul (hα_d.neg.mul hyi_d)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
    · exact ((hr_d.mul (hT2_d.add ((hα_d.mul hx_d).mul hyi_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
  have hdet_dPhi: ∀ p ∈ domEll,
      |(dPhi p).det| = p.1.1^3*√(4-p.1.2^2)/p.2.2^2 := by
    rintro p ⟨⟨hr, hT⟩, ⟨-, hy⟩⟩
    change 0 < p.1.1 at hr; change 0 < p.2.2 at hy
    have h4T: 0 < 4-p.1.2^2 := by nlinarith [hT.1, hT.2]
    have hs_pos: 0 < √(4-p.1.2^2) := sqrt_pos.mpr h4T
    have hs2: √(4-p.1.2^2)^2 = 4-p.1.2^2 := sq_sqrt h4T.le
    have hval: (dPhi p).det = sgn^3*p.1.1^3*√(4-p.1.2^2)/p.2.2^2 := by
      rw [det_clm_r4 (dPhi p), det_fin4]
      have hv2: ∀ a b c d: ℝ, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
      have hv3: ∀ a b c d: ℝ, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
      simp only [dPhi, mkCLM4, basisR4, pr00, pr01, pr10, pr11, Matrix.of_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, Fin.isValue]
      generalize √(4-p.1.2^2) = s at hs_pos hs2 ⊢
      have hs0 := hs_pos.ne'; have hy0 := hy.ne'
      have hT2: p.1.2^2+s^2 = 4 := by linarith
      trans sgn^3*p.1.1^3*s*(p.1.2^2+s^2)/(4*p.2.2^2)
      · field_simp [hs0, hy0]; ring
      · rw [hT2]; ring
    have habs_s: |sgn| = 1 := abs_eq_one_of_sq hsgn
    rw [hval, abs_div, abs_mul, abs_mul, abs_pow, habs_s, one_pow, one_mul,
      abs_of_pos (pow_pos hr 3), abs_of_pos hs_pos, abs_of_pos (sq_pos_of_pos hy)]
  have := volume_r4_isAddHaar
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm_dom hderiv hinj]
  refine setLIntegral_congr_fun hm_dom fun p ⟨⟨hr, hT⟩, ⟨_, hy⟩⟩ => ?_
  change 0 < p.1.1 at hr; change 0 < p.2.2 at hy
  clear hderiv hm_dom; have hd: (toMat4 (phiEll sgn p)).det = p.1.1^2 := by
    rw [toMat4_phiEll, Matrix.det_smul, Fintype.card_fin, unitEll_det hsgn hT hy, mul_one]
  rw [hdet_dPhi p ⟨⟨hr, hT⟩, ⟨mem_univ _, hy⟩⟩, hd, ← mul_assoc,
    ← ofReal_mul (by positivity), abs_of_pos (sq_pos_of_pos hr)]
  congr 2; field_simp [hr.ne', hy.ne']

private def matDS (w: ℝ×ℝ×ℝ): Mat2 :=
  !![w.1, w.2.1+w.2.2; w.2.1-w.2.2, -w.1]

private noncomputable def unitDS (ε T: ℝ) (q: ℝ×ℝ): Mat2 :=
  (T/2)•(1: Mat2)+(√(T^2-4*ε)/2)•matDS (dsCyl q)

private lemma unitDS_det {ε T: ℝ} (hT: 0 < T^2-4*ε) (q: ℝ×ℝ) :
    (unitDS ε T q).det = ε := by
  have hsq: √(T^2-4*ε)^2 = T^2-4*ε := sq_sqrt hT.le
  have hsz: √(1+q.2^2)^2 = 1+q.2^2 := sq_sqrt (by positivity)
  have hcs := sin_sq_add_cos_sq q.1
  simp only [unitDS, matDS, dsCyl, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
    mul_one, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -(1/4)*hsq -
    (1/4)*√(T^2-4*ε)^2*(cos q.1^2+sin q.1^2)*hsz -
    (1/4)*√(T^2-4*ε)^2*(1+q.2^2)*hcs

private def domDS (ε: ℝ): Set R4 :=
  (Ioi 0 ×ˢ {T: ℝ | 0 < T^2-4*ε}) ×ˢ (Ioo 0 (2*π) ×ˢ univ)

private noncomputable def phiDS (ε: ℝ) (p: R4): R4 :=
  let r := p.1.1; let T := p.1.2; let β := √(T^2-4*ε)/2; let w := dsCyl p.2
  ((r*(T/2+β*w.1), r*(β*(w.2.1+w.2.2))),
   (r*(β*(w.2.1-w.2.2)), r*(T/2-β*w.1)))

private lemma toMat4_phiDS (ε: ℝ) (p: R4) :
    toMat4 (phiDS ε p) = p.1.1•unitDS ε p.1.2 p.2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one]; dsimp [toMat4, phiDS, unitDS, matDS, Matrix.one_apply];
      ring)

private lemma exists_angle_Ioo {u v: ℝ} (huv: u^2+v^2 = 1) (hv: v ≠ 0) :
    ∃ φ ∈ Ioo (0: ℝ) (2*π), cos φ = u ∧ sin φ = v := by
  rcases lt_or_gt_of_ne hv with hvn | hvp
  · refine ⟨arccot (-u / -v)+π,
      ⟨by linarith [arccot_pos (-u / -v), pi_pos],
       by linarith [arccot_lt_pi (-u / -v)]⟩, ?_⟩
    have hvn': 0 < -v := by linarith
    have h1: √(1+(-u / -v)^2) = (-v)⁻¹ := by
      rw [← sqrt_sq (inv_nonneg.mpr hvn'.le)]; congr 1; field_simp; linarith
    exact ⟨by rw [cos_add_pi, cos_arccot, h1]; field_simp,
      by rw [sin_add_pi, sin_arccot, h1]; field_simp⟩
  · refine ⟨arccot (u/v),
      ⟨arccot_pos _, (arccot_lt_pi _).trans (by linarith [pi_pos])⟩, ?_⟩
    have h1: √(1+(u/v)^2) = v⁻¹ := by
      rw [← sqrt_sq (inv_nonneg.mpr hvp.le)]; congr 1; field_simp; linarith
    exact ⟨by rw [cos_arccot, h1]; field_simp, by rw [sin_arccot, h1, inv_inv]⟩

private lemma angle_Ioo_unique {φ1 φ2: ℝ} (h1: φ1 ∈ Ioo 0 (2*π)) (h2: φ2 ∈ Ioo 0 (2*π))
    (hc: cos φ1 = cos φ2) (hs: sin φ1 = sin φ2): φ1 = φ2 := by
  have hcd: cos (φ1-φ2) = 1 := by
    rw [cos_sub, hc, hs]; linarith [sin_sq_add_cos_sq φ2]
  have hs2: sin ((φ1-φ2)/2) = 0 := by
    have h := cos_two_mul ((φ1-φ2)/2)
    rw [show 2*((φ1-φ2)/2) = φ1-φ2 by ring] at h
    nlinarith [sin_sq_add_cos_sq ((φ1-φ2)/2)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := sin_pos_of_pos_of_lt_pi (show 0 < (φ2-φ1)/2 by linarith)
      (by linarith [h1.1, h2.2])
    rw [show (φ2-φ1)/2 = -((φ1-φ2)/2) by ring, sin_neg, hs2, neg_zero] at this
    exact lt_irrefl 0 this
  · have := sin_pos_of_pos_of_lt_pi (show 0 < (φ1-φ2)/2 by linarith)
      (by linarith [h1.2, h2.1])
    rw [hs2] at this; exact lt_irrefl 0 this

private lemma lintegral_deSitter_chart {ε: ℝ} (hε: ε^2 = 1) (g: R4 → ℝ≥0∞) :
    (∫⁻ q in {q: R4 | 0 < ε*(toMat4 q).det ∧ 4*(toMat4 q).det < (toMat4 q).trace^2},
        ofReal (|(toMat4 q).det| ^ 2)⁻¹*g q) =
      ∫⁻ p in domDS ε,
        ofReal ((2/p.1.1)*(√(p.1.2^2-4*ε)/2))*g (phiDS ε p) := by
  have hm_dom: MeasurableSet (domDS ε) :=
    (measurableSet_Ioi.prod (isOpen_lt continuous_const (by fun_prop)).measurableSet).prod
      (measurableSet_Ioo.prod MeasurableSet.univ)
  let U: Set R4 :=
    {q: R4 | 0 < ε*(toMat4 q).det ∧ 4*(toMat4 q).det < (toMat4 q).trace^2}
  have himg_sub: phiDS ε '' domDS ε ⊆ U := by
    rintro _ ⟨p, ⟨⟨hr, hT⟩, ⟨-, -⟩⟩, rfl⟩
    change 0 < p.1.1 at hr; change 0 < p.1.2^2-4*ε at hT
    have hd: (toMat4 (phiDS ε p)).det = p.1.1^2*ε := by
      rw [toMat4_phiDS, Matrix.det_smul, Fintype.card_fin, unitDS_det hT]
    have ht: (toMat4 (phiDS ε p)).trace = p.1.1*p.1.2 := by
      simp [phiDS, toMat4, Matrix.trace_fin_two]; ring
    exact ⟨by rw [hd, mul_left_comm, ← sq, hε, mul_one]; positivity,
      by rw [hd, ht]; nlinarith [sq_pos_of_pos hr]⟩
  have hdiff_sub: U \ (phiDS ε '' domDS ε) ⊆ {q: R4 | q.1.2+q.2.1 = 0} := by
    intro q ⟨⟨hd, htr⟩, hnot⟩
    by_contra hsum
    let r: ℝ := √(ε*(toMat4 q).det)
    have hr: 0 < r := sqrt_pos.mpr hd
    have hr2: r^2 = ε*(toMat4 q).det := sq_sqrt hd.le
    have hdet_q: (toMat4 q).det = ε*r^2 := by rw [hr2, ← mul_assoc, ← sq, hε, one_mul]
    let T: ℝ := (toMat4 q).trace/r
    have hrT: r*T = q.1.1+q.2.2 := by
      dsimp [T]; rw [mul_div_cancel₀ _ hr.ne']; simp [toMat4, Matrix.trace_fin_two]
    have hT: 0 < T^2-4*ε := by
      have: r^2*(T^2-4*ε) = (toMat4 q).trace^2-4*(toMat4 q).det := by
        rw [hdet_q]; dsimp [T]; field_simp [hr.ne']
      exact pos_of_mul_pos_right (by linarith) (sq_nonneg r)
    let β: ℝ := √(T^2-4*ε)/2
    have hβ: 0 < β := half_pos (sqrt_pos.mpr hT)
    have hβ2: 4*β^2 = T^2-4*ε := by
      dsimp [β]; rw [div_pow, sq_sqrt hT.le]; ring
    let w1: ℝ := (q.1.1-q.2.2)/(2*r*β)
    let w2: ℝ := (q.1.2+q.2.1)/(2*r*β)
    let z: ℝ := (q.1.2-q.2.1)/(2*r*β)
    have hw_eq: w1^2+w2^2 = 1+z^2 := by
      have hrb: 2*r*β ≠ 0 := by positivity
      have hdq: q.1.1*q.2.2-q.1.2*q.2.1 = ε*r^2 := by
        simpa [toMat4, Matrix.det_fin_two] using hdet_q
      have htr_e: q.1.1+q.2.2 = r*T := hrT.symm
      dsimp [w1, w2, z]; field_simp [hrb]
      linear_combination -4*hdq-r^2*hβ2+(q.1.1+q.2.2+r*T)*htr_e
    let sz: ℝ := √(1+z^2)
    have hsz: 0 < sz := sqrt_pos.mpr (by positivity)
    have hu2: (w1/sz)^2+(w2/sz)^2 = 1 := by
      have: (w1/sz)^2+(w2/sz)^2 = (w1^2+w2^2)/sz^2 := by ring
      rw [this, hw_eq, show sz^2 = 1+z^2 from sq_sqrt (by positivity),
        div_self (by positivity)]
    obtain ⟨φ, hφ, hcφ, hsφ⟩ := exists_angle_Ioo hu2 (div_ne_zero (div_ne_zero hsum
      (by positivity)) hsz.ne')
    apply hnot
    refine ⟨((r, T), (φ, z)), ⟨⟨hr, hT⟩, ⟨hφ, mem_univ _⟩⟩, ?_⟩
    have hw1': sz*cos φ = w1 := by rw [hcφ, mul_div_cancel₀ _ hsz.ne']
    have hw2': sz*sin φ = w2 := by rw [hsφ, mul_div_cancel₀ _ hsz.ne']
    dsimp only [phiDS, dsCyl]; change (_, _) = _; rw [hw1', hw2']
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change r*(T/2+β*((q.1.1-q.2.2)/(2*r*β))) = q.1.1
      field_simp [hr.ne', hβ.ne']; linarith [hrT]
    · change r*(β*((q.1.2+q.2.1)/(2*r*β)+(q.1.2-q.2.1)/(2*r*β))) = q.1.2
      field_simp [hr.ne', hβ.ne']; ring
    · change r*(β*((q.1.2+q.2.1)/(2*r*β)-(q.1.2-q.2.1)/(2*r*β))) = q.2.1
      field_simp [hr.ne', hβ.ne']; ring
    · change r*(T/2-β*((q.1.1-q.2.2)/(2*r*β))) = q.2.2
      field_simp [hr.ne', hβ.ne']; linarith [hrT]
  have hae: (phiDS ε '' domDS ε: Set R4) =ᵐ[volume] U := by
    have hnull: volume (U \ (phiDS ε '' domDS ε)) = 0 :=
      measure_mono_null hdiff_sub r4_boundary_null.2.1
    have hcompl: ∀ᵐ q ∂volume, q ∉ U \ (phiDS ε '' domDS ε) :=
      ae_iff.mpr (by rw [show {q: R4 | ¬q ∉ U \ (phiDS ε '' domDS ε)} =
        U \ (phiDS ε '' domDS ε) by ext x; simp]; exact hnull)
    filter_upwards [hcompl] with q hq
    exact propext ⟨fun h => himg_sub h, fun h => by_contra fun hn => hq ⟨h, hn⟩⟩
  have hinj: InjOn (phiDS ε) (domDS ε) := by
    rintro p1 ⟨⟨hr1, hT1⟩, ⟨hφ1, -⟩⟩ p2 ⟨⟨hr2, hT2⟩, ⟨hφ2, -⟩⟩ heq
    change 0 < p1.1.1 at hr1; change 0 < p2.1.1 at hr2
    change 0 < p1.1.2^2-4*ε at hT1; change 0 < p2.1.2^2-4*ε at hT2
    have hdr: p1.1.1 = p2.1.1 := by
      have h := congr_arg (fun q => ε*(toMat4 q).det) heq
      simp only [toMat4_phiDS, Matrix.det_smul, Fintype.card_fin,
        unitDS_det hT1, unitDS_det hT2] at h
      have h': p1.1.1^2 = p2.1.1^2 := by
        calc p1.1.1^2 = ε*(p1.1.1^2*ε) := by rw [mul_left_comm, ← sq, hε, mul_one]
          _ = ε*(p2.1.1^2*ε) := h
          _ = p2.1.1^2 := by rw [mul_left_comm, ← sq, hε, mul_one]
      nlinarith
    have hdT: p1.1.2 = p2.1.2 := by
      have h := congr_arg (fun q => q.1.1+q.2.2) heq
      have e1: (phiDS ε p1).1.1+(phiDS ε p1).2.2 = p1.1.1*p1.1.2 := by dsimp [phiDS]; ring
      have e2: (phiDS ε p2).1.1+(phiDS ε p2).2.2 = p2.1.1*p2.1.2 := by dsimp [phiDS]; ring
      rw [e1, e2, hdr] at h; exact mul_left_cancel₀ hr2.ne' h
    have hrb: p2.1.1*(√(p2.1.2^2-4*ε)/2) ≠ 0 :=
      mul_ne_zero hr2.ne' (half_pos (sqrt_pos.mpr hT2)).ne'
    have hdz: p1.2.2 = p2.2.2 := by
      have h := congr_arg (fun q => q.1.2-q.2.1) heq
      dsimp only [phiDS, dsCyl] at h; rw [hdr, hdT] at h
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hrb) (by linarith)
    have hsz: √(1+p2.2.2^2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hdc: cos p1.2.1 = cos p2.2.1 := by
      have h := congr_arg (fun q => q.1.1-q.2.2) heq
      dsimp only [phiDS, dsCyl] at h; rw [hdr, hdT, hdz] at h
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hrb) hsz) (by linarith)
    have hds: sin p1.2.1 = sin p2.2.1 := by
      have h := congr_arg (fun q => q.1.2+q.2.1) heq
      dsimp only [phiDS, dsCyl] at h; rw [hdr, hdT, hdz] at h
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hrb) hsz) (by linarith)
    exact Prod.ext (Prod.ext hdr hdT) (Prod.ext (angle_Ioo_unique hφ1 hφ2 hdc hds) hdz)
  let dPhi: R4 → R4 →L[ℝ] R4 := fun p =>
    let r := p.1.1; let T := p.1.2; let φ := p.2.1; let z := p.2.2
    let s := √(T^2-4*ε); let β := s/2; let dβ := T/(2*s)
    let sz := √(1+z^2); let dsz := z/sz
    let cf := cos φ; let sf := sin φ
    mkCLM4
      ((T/2+β*sz*cf)•pr00+(r*(1/2+dβ*sz*cf))•pr01 +
        (-(r*β*sz*sf))•pr10+(r*β*dsz*cf)•pr11)
      ((β*(sz*sf+z))•pr00+(r*dβ*(sz*sf+z))•pr01 +
        (r*β*sz*cf)•pr10+(r*β*(dsz*sf+1))•pr11)
      ((β*(sz*sf-z))•pr00+(r*dβ*(sz*sf-z))•pr01 +
        (r*β*sz*cf)•pr10+(r*β*(dsz*sf-1))•pr11)
      ((T/2-β*sz*cf)•pr00+(r*(1/2-dβ*sz*cf))•pr01 +
        (r*β*sz*sf)•pr10+(-(r*β*dsz*cf))•pr11)
  have hderiv: ∀ p ∈ domDS ε, HasFDerivWithinAt (phiDS ε) (dPhi p) (domDS ε) p := by
    intro p ⟨⟨_, hT⟩, ⟨_, _⟩⟩
    change 0 < p.1.2^2-4*ε at hT
    have hr_d: HasFDerivAt (fun q: R4 => q.1.1) pr00 p := pr00.hasFDerivAt
    have hT_d: HasFDerivAt (fun q: R4 => q.1.2) pr01 p := pr01.hasFDerivAt
    have hφ_d: HasFDerivAt (fun q: R4 => q.2.1) pr10 p := pr10.hasFDerivAt
    have hz_d: HasFDerivAt (fun q: R4 => q.2.2) pr11 p := pr11.hasFDerivAt
    have hs_ne: √(p.1.2^2-4*ε) ≠ 0 := (sqrt_pos.mpr hT).ne'
    have hsz_ne: √(1+p.2.2^2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hβ_d: HasFDerivAt (fun q: R4 => √(q.1.2^2-4*ε)/2)
        ((p.1.2/(2*√(p.1.2^2-4*ε)))•pr01) p := by
      have h1: HasDerivAt (fun t: ℝ => √(t^2-4*ε)/2)
          (p.1.2/(2*√(p.1.2^2-4*ε))) p.1.2 :=
        ((((hasDerivAt_pow 2 p.1.2).sub_const (4*ε)).sqrt hT.ne').div_const 2).congr_deriv
          (by field_simp [hs_ne]; ring)
      simpa only [Function.comp_def] using h1.comp_hasFDerivAt p hT_d
    have hsz_d: HasFDerivAt (fun q: R4 => √(1+q.2.2^2))
        ((p.2.2/√(1+p.2.2^2))•pr11) p := by
      have h1: HasDerivAt (fun t: ℝ => √(1+t^2)) (p.2.2/√(1+p.2.2^2)) p.2.2 :=
        (((hasDerivAt_pow 2 p.2.2).const_add 1).sqrt (by positivity)).congr_deriv
          (by field_simp [hsz_ne]; ring)
      simpa only [Function.comp_def] using h1.comp_hasFDerivAt p hz_d
    have hc_d: HasFDerivAt (fun q: R4 => cos q.2.1) ((-sin p.2.1)•pr10) p := by
      simpa only [Function.comp_def] using (hasDerivAt_cos p.2.1).comp_hasFDerivAt p hφ_d
    have hs_d: HasFDerivAt (fun q: R4 => sin q.2.1) (cos p.2.1•pr10) p := by
      simpa only [Function.comp_def] using (hasDerivAt_sin p.2.1).comp_hasFDerivAt p hφ_d
    have hT2_d: HasFDerivAt (fun q: R4 => q.1.2/2) ((1/2: ℝ)•pr01) p := by
      exact ((1/2: ℝ)•pr01).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [pr01]; ring)
    refine (hasFDerivAt_r4 ?_ ?_ ?_ ?_).hasFDerivWithinAt
    · exact ((hr_d.mul (hT2_d.add (hβ_d.mul (hsz_d.mul hc_d)))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
    · exact ((hr_d.mul (hβ_d.mul ((hsz_d.mul hs_d).add hz_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
    · exact ((hr_d.mul (hβ_d.mul ((hsz_d.mul hs_d).sub hz_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
    · exact ((hr_d.mul (hT2_d.sub (hβ_d.mul (hsz_d.mul hc_d)))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
  have hdet_dPhi: ∀ p ∈ domDS ε, |(dPhi p).det| = p.1.1^3*√(p.1.2^2-4*ε) := by
    intro p ⟨⟨hr, hT⟩, ⟨_, _⟩⟩
    change 0 < p.1.1 at hr; change 0 < p.1.2^2-4*ε at hT
    have hs_pos: 0 < √(p.1.2^2-4*ε) := sqrt_pos.mpr hT
    have hsz_pos: 0 < √(1+p.2.2^2) := sqrt_pos.mpr (by positivity)
    have hs2: √(p.1.2^2-4*ε)^2 = p.1.2^2-4*ε := sq_sqrt hT.le
    have hsz2: √(1+p.2.2^2)^2 = 1+p.2.2^2 := sq_sqrt (by positivity)
    have hcs: sin p.2.1^2 = 1-cos p.2.1^2 := by
      linarith [sin_sq_add_cos_sq p.2.1]
    have hval: (dPhi p).det = ε*p.1.1^3*√(p.1.2^2-4*ε) := by
      rw [det_clm_r4 (dPhi p), det_fin4]
      have hv2: ∀ a b c d: ℝ, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
      have hv3: ∀ a b c d: ℝ, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
      simp only [dPhi, mkCLM4, basisR4, pr00, pr01, pr10, pr11, Matrix.of_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, Fin.isValue]
      generalize √(p.1.2^2-4*ε) = s at hs_pos hs2 ⊢
      generalize √(1+p.2.2^2) = sz at hsz_pos hsz2 ⊢
      generalize cos p.2.1 = cf at hcs ⊢
      generalize sin p.2.1 = sf at hcs ⊢
      have hs0 := hs_pos.ne'; have hsz0 := hsz_pos.ne'
      trans p.1.1^3*s*(p.1.2^2-s^2)*(sz^2-p.2.2^2)*(cf^2+sf^2)/4
      · field_simp [hs0, hsz0]; ring
      · rw [show p.1.2^2-s^2 = 4*ε by linarith,
            show sz^2-p.2.2^2 = 1 by linarith,
            show cf^2+sf^2 = 1 by linarith]; ring
    have habs_e: |ε| = 1 := abs_eq_one_of_sq hε
    rw [hval, abs_mul, abs_mul, habs_e, one_mul,
      abs_of_pos (pow_pos hr 3), abs_of_pos hs_pos]
  have := volume_r4_isAddHaar
  rw [← Measure.restrict_congr_set hae,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm_dom hderiv hinj]
  refine setLIntegral_congr_fun hm_dom fun p ⟨⟨hr, hT⟩, ⟨hφ, hz⟩⟩ => ?_
  change 0 < p.1.1 at hr; change 0 < p.1.2^2-4*ε at hT
  clear hderiv hm_dom; have hd: |(toMat4 (phiDS ε p)).det| = p.1.1^2 := by
    have habs_e: |ε| = 1 := abs_eq_one_of_sq hε
    rw [toMat4_phiDS, Matrix.det_smul, Fintype.card_fin, unitDS_det hT, abs_mul,
      abs_of_pos (sq_pos_of_pos hr), habs_e, mul_one]
  rw [hdet_dPhi p ⟨⟨hr, hT⟩, ⟨hφ, hz⟩⟩, hd, ← mul_assoc, ← ofReal_mul (by positivity)]
  congr 2; field_simp [hr.ne']

private lemma elliptic_fiber_reduction {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {sgn lam: ℝ} (hsgn: sgn^2 = 1) (hlam: 1 ≤ lam) :
    (∫⁻ q in {q: R4 | 0 < (toMat4 q).det ∧
        (toMat4 q).trace^2 < 4*(toMat4 q).det ∧ sgn*q.2.1 < 0},
        ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
          (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) q) =
      4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2: ℝ) 2, ofReal (√(4-T^2)/2) *
          hypArea {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} := by
  classical
  have hlam0: 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨hmp, _⟩ := measurableSet_rsetPos_rsetNeg hK hlam0
  obtain ⟨-, hop_pos, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
  have hRp_m: MeasurableSet (mat4Equiv '' RsetPos K lam) :=
    mat4Equiv.measurableEmbedding.measurableSet_image.mpr hmp
  rw [lintegral_elliptic_chart hsgn]
  have hcond_m: MeasurableSet
      {p: ℝ×(ℝ×(ℝ×ℝ)) | p.1 ∈ Ioo 1 lam ∧ p.2.1 ∈ Ioo (-2: ℝ) 2 ∧ 0 < p.2.2.2 ∧
        opNorm K (unitEll sgn p.2.1 p.2.2) *
          opNorm K (invSL 1 (unitEll sgn p.2.1 p.2.2)) ≤ p.1^2} := by
    let U0: Set (ℝ×(ℝ×(ℝ×ℝ))) :=
      Ioo 1 lam ×ˢ (Ioo (-2: ℝ) 2 ×ˢ (univ ×ˢ Ioi (0: ℝ)))
    have hU0: MeasurableSet U0 :=
      measurableSet_Ioo.prod (measurableSet_Ioo.prod (MeasurableSet.univ.prod measurableSet_Ioi))
    let f1: (ℝ×(ℝ×(ℝ×ℝ))) → R4 := fun p =>
      let α := sgn*√(4-p.2.1^2)/2
      ((p.2.1/2-α*p.2.2.1/p.2.2.2, α*(p.2.2.1^2+p.2.2.2^2)/p.2.2.2),
       (-α/p.2.2.2, p.2.1/2+α*p.2.2.1/p.2.2.2))
    let sw: R4 → R4 := fun q => ((q.2.2, -q.1.2), (-q.2.1, q.1.1))
    have hf1m: Measurable f1 := by unfold f1; fun_prop
    have hgm: Measurable fun p: ℝ×(ℝ×(ℝ×ℝ)) =>
        opNorm K (toMat4 (f1 p))*opNorm K (toMat4 (sw (f1 p))) :=
      (hop_cont.measurable.comp hf1m).mul
        (hop_cont.measurable.comp ((by fun_prop: Measurable sw).comp hf1m))
    have heq: {p: ℝ×(ℝ×(ℝ×ℝ)) | p.1 ∈ Ioo 1 lam ∧ p.2.1 ∈ Ioo (-2: ℝ) 2 ∧
        0 < p.2.2.2 ∧ opNorm K (unitEll sgn p.2.1 p.2.2) *
          opNorm K (invSL 1 (unitEll sgn p.2.1 p.2.2)) ≤ p.1^2} =
        U0 ∩ {p | opNorm K (toMat4 (f1 p))*opNorm K (toMat4 (sw (f1 p))) ≤ p.1^2} := by
      ext p
      have heA: toMat4 (f1 p) = unitEll sgn p.2.1 p.2.2 := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitEll, matEll]; try ring)
      have heB: toMat4 (sw (f1 p)) = invSL 1 (unitEll sgn p.2.1 p.2.2) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [toMat4, sw, f1, invSL, adj2, unitEll, matEll]; try ring)
      simp [U0, heA, heB, and_assoc]
    rw [heq]; exact hU0.inter (measurableSet_le hgm (by fun_prop))
  let F0: R4 → ℝ≥0∞ := fun p =>
    if p ∈ domEll then
      ofReal (2/p.1.1*(√(4-p.1.2^2)/2)*(p.2.2^2)⁻¹) *
        (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) (phiEll sgn p)
    else 0
  have hm_dom: MeasurableSet domEll :=
    (measurableSet_Ioi.prod measurableSet_Ioo).prod (MeasurableSet.univ.prod measurableSet_Ioi)
  have hphi_m: Measurable (phiEll sgn) := by unfold phiEll; fun_prop
  have hF0m: Measurable F0 := Measurable.piecewise hm_dom
    ((by fun_prop: Measurable _).mul ((measurable_const.indicator hRp_m).comp hphi_m))
    measurable_const
  calc (∫⁻ p in domEll, ofReal (2/p.1.1*(√(4-p.1.2^2)/2)*(p.2.2^2)⁻¹) *
          (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) (phiEll sgn p))
      = ∫⁻ p, F0 p := by
        rw [← lintegral_indicator hm_dom]
        exact lintegral_congr fun p => by by_cases hp: p ∈ domEll <;> simp [F0, hp]
    _ = ∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ, ∫⁻ r: ℝ, F0 ((r, T), z) := by
        rw [Measure.volume_eq_prod (ℝ×ℝ) (ℝ×ℝ), lintegral_prod_symm _ hF0m.aemeasurable]
        exact lintegral_congr fun z => by
          rw [Measure.volume_eq_prod ℝ ℝ]
          exact lintegral_prod_symm _
            (hF0m.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ,
          if T ∈ Ioo (-2: ℝ) 2 ∧ 0 < z.2 then
            ofReal ((√(4-T^2)/2)*(z.2^2)⁻¹) *
              (4*∫⁻ τ in Ioo 1 lam,
                if unitEll sgn T z ∈ condSet K 1 τ then ofReal τ⁻¹ else 0)
          else 0 := by
        refine lintegral_congr fun z => lintegral_congr fun T => ?_
        by_cases hTz: T ∈ Ioo (-2: ℝ) 2 ∧ 0 < z.2
        · rw [if_pos hTz]
          let B := unitEll sgn T z
          have hBd: B.det = 1 := unitEll_det hsgn hTz.1 hTz.2
          have ha1: 1 ≤ opNorm K B*opNorm K (invSL 1 B) := one_le_cond hK (by norm_num) hBd
          have hb0: 0 < opNorm K B := hop_pos B (fun h => by simp [h] at hBd)
          have hrad: (∫⁻ r: ℝ, F0 ((r, T), z)) =
              ofReal ((√(4-T^2)/2)*(z.2^2)⁻¹) *
                ∫⁻ r in Ioi (0: ℝ),
                  if (opNorm K B*opNorm K (invSL 1 B)/opNorm K B)/lam ≤ r ∧
                      r ≤ lam/opNorm K B then ofReal (2/r) else 0 := by
            have hfm: Measurable fun r: ℝ =>
                if (opNorm K B*opNorm K (invSL 1 B)/opNorm K B)/lam ≤ r ∧
                    r ≤ lam/opNorm K B then ofReal (2/r) else 0 :=
              Measurable.ite ((isClosed_le continuous_const continuous_id).measurableSet.inter
                (isClosed_le continuous_id continuous_const).measurableSet)
                (by fun_prop) measurable_const
            rw [← lintegral_const_mul _ hfm, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun r => ?_
            by_cases hr: 0 < r
            · have hp: ((r, T), z) ∈ domEll := ⟨⟨hr, hTz.1⟩, ⟨mem_univ _, hTz.2⟩⟩
              have h4T: 0 ≤ √(4-T^2)/2*(z.2^2)⁻¹ := by positivity
              have hmem_iff: phiEll sgn ((r, T), z) ∈ mat4Equiv '' RsetPos K lam ↔
                  (opNorm K B*opNorm K (invSL 1 B)/opNorm K B)/lam ≤ r ∧
                    r ≤ lam/opNorm K B := by
                rw [mul_div_cancel_left₀ _ hb0.ne',
                  ← mem_rset_smul_iff hK (by norm_num) hBd hr hlam0]
                have hA: mat4Equiv.symm (phiEll sgn ((r, T), z)) = fun i j => (r•B) i j := by
                  ext i j
                  have := congr_fun (congr_fun (mat4Equiv_symm_toMat4 (phiEll sgn ((r, T), z))) i) j
                  rw [toMat4_phiEll] at this; exact this
                have hdpos: 0 < (Matrix.of (fun i j => (r•B) i j)).det := by
                  have: Matrix.of (fun i j => (r•B) i j) = r•B := by ext i j; rfl
                  rw [this, Matrix.det_smul, Fintype.card_fin, hBd, mul_one]; positivity
                exact ⟨fun ⟨A, ⟨hAR, _⟩, hAe⟩ => by
                    have: A = mat4Equiv.symm (phiEll sgn ((r, T), z)) := by
                      rw [← hAe, mat4Equiv.symm_apply_apply]
                    rwa [← hA, ← this],
                  fun hAR => ⟨_, ⟨hA.symm ▸ hAR, hA.symm ▸ hdpos⟩,
                    mat4Equiv.apply_symm_apply _⟩⟩
              simp only [F0, if_pos hp, Set.indicator_apply, mem_Ioi.mpr hr, ↓reduceIte, hmem_iff]
              split_ifs
              · rw [mul_one, ← ofReal_mul h4T]; congr 1; ring
              · simp
            · have hnp: ((r, T), z) ∉ domEll := fun h => hr h.1.1
              simp [F0, if_neg hnp, show r ∉ Ioi (0: ℝ) from hr]
          rw [hrad, radial_cond_lintegral ha1 hb0 hlam]
          refine congr_arg _ (congr_arg _ (setLIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_))
          have hmem: (B ∈ condSet K 1 τ) ↔ opNorm K B*opNorm K (invSL 1 B) ≤ τ^2 :=
            ⟨fun h => h.2, fun h => ⟨hBd, h⟩⟩
          exact if_congr hmem.symm rfl rfl
        · rw [if_neg hTz]
          exact (lintegral_congr fun r => if_neg fun h => hTz ⟨h.1.2, h.2.2⟩).trans lintegral_zero
    _ = 4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
          ∫⁻ T in Ioo (-2: ℝ) 2, ofReal (√(4-T^2)/2) *
            hypArea {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} := by
        let G: ℝ → ℝ → (ℝ×ℝ) → ℝ≥0∞ := fun τ T z =>
          if τ ∈ Ioo 1 lam ∧ T ∈ Ioo (-2: ℝ) 2 ∧ 0 < z.2 ∧
              opNorm K (unitEll sgn T z)*opNorm K (invSL 1 (unitEll sgn T z)) ≤ τ^2 then
            ofReal τ⁻¹*(ofReal (√(4-T^2)/2) *
              ofReal (z.2^2)⁻¹)
          else 0
        have hGm: Measurable (fun p: ℝ×(ℝ×(ℝ×ℝ)) => G p.1 p.2.1 p.2.2) :=
          Measurable.piecewise hcond_m (by fun_prop) measurable_const
        have hlhs: (∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ,
            if T ∈ Ioo (-2: ℝ) 2 ∧ 0 < z.2 then
              ofReal (√(4-T^2)/2*(z.2^2)⁻¹) *
                (4*∫⁻ τ in Ioo 1 lam,
                  if unitEll sgn T z ∈ condSet K 1 τ then ofReal τ⁻¹ else 0)
            else 0) = 4*∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ, ∫⁻ τ: ℝ, G τ T z := by
          have hm_3: Measurable fun z: ℝ×ℝ => ∫⁻ T: ℝ, ∫⁻ τ: ℝ, G τ T z :=
            Measurable.lintegral_prod_left (show Measurable
              (Function.uncurry fun (T: ℝ) (z: ℝ×ℝ) => ∫⁻ τ: ℝ, G τ T z) from
              Measurable.lintegral_prod_left (hGm.comp
                (by fun_prop: Measurable fun p: ℝ×(ℝ×(ℝ×ℝ)) => (p.1, (p.2.1, p.2.2)))))
          have hm_2: ∀ z, Measurable fun T: ℝ => ∫⁻ τ: ℝ, G τ T z := fun z =>
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop: Measurable fun p: ℝ×ℝ => (p.1, (p.2, z))))
          rw [← lintegral_const_mul _ hm_3]
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul _ (hm_2 z)]
          refine lintegral_congr fun T => ?_
          by_cases hTz: T ∈ Ioo (-2: ℝ) 2 ∧ 0 < z.2
          · have hBd: (unitEll sgn T z).det = 1 := unitEll_det hsgn hTz.1 hTz.2
            have hm1: Measurable fun τ: ℝ => G τ T z :=
              hGm.comp (by fun_prop: Measurable fun τ: ℝ => (τ, (T, z)))
            rw [if_pos hTz, mul_left_comm _ 4]; congr 1
            rw [← lintegral_indicator measurableSet_Ioo,
              ← lintegral_const_mul' _ _ ofReal_ne_top]
            refine lintegral_congr fun τ => ?_
            by_cases hτ: τ ∈ Ioo 1 lam
            · rw [Set.indicator_apply, if_pos hτ]; dsimp only [G]
              by_cases hc: opNorm K (unitEll sgn T z)*opNorm K (invSL 1 (unitEll sgn T z)) ≤
                τ^2
              · have hm: unitEll sgn T z ∈ condSet K 1 τ := ⟨hBd, hc⟩
                rw [if_pos hm, if_pos ⟨hτ, hTz.1, hTz.2, hc⟩,
                  ofReal_mul (by positivity), mul_comm (ofReal τ⁻¹), mul_assoc]
              · have hm: unitEll sgn T z ∉ condSet K 1 τ := fun h => hc h.2
                rw [if_neg hm, if_neg fun h => hc h.2.2.2, mul_zero]
            · rw [Set.indicator_apply, if_neg hτ, mul_zero]; dsimp only [G]
              exact (if_neg fun h => hτ h.1).symm
          · rw [if_neg hTz]; symm; rw [mul_eq_zero]; right
            exact (lintegral_congr fun τ => if_neg fun h => hTz ⟨h.2.1,
              h.2.2.1⟩).trans lintegral_zero
        rw [hlhs]; congr 1
        have hswap1: (∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ, ∫⁻ τ: ℝ, G τ T z) =
            ∫⁻ z: ℝ×ℝ, ∫⁻ τ: ℝ, ∫⁻ T: ℝ, G τ T z :=
          lintegral_congr fun z => lintegral_lintegral_swap
            (hGm.comp (by fun_prop: Measurable fun p: ℝ×ℝ => (p.2, (p.1, z)))).aemeasurable
        have hswap2: (∫⁻ z: ℝ×ℝ, ∫⁻ τ: ℝ, ∫⁻ T: ℝ, G τ T z) =
            ∫⁻ τ: ℝ, ∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ, G τ T z :=
          lintegral_lintegral_swap (show Measurable
            (Function.uncurry fun (z: ℝ×ℝ) (τ: ℝ) => ∫⁻ T: ℝ, G τ T z) from
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop: Measurable fun p: ℝ×((ℝ×ℝ)×ℝ) => (p.2.2, (p.1,
                p.2.1))))).aemeasurable
        have hswap3: (∫⁻ τ: ℝ, ∫⁻ z: ℝ×ℝ, ∫⁻ T: ℝ, G τ T z) =
            ∫⁻ τ: ℝ, ∫⁻ T: ℝ, ∫⁻ z: ℝ×ℝ, G τ T z :=
          lintegral_congr fun τ => lintegral_lintegral_swap
            (hGm.comp (by fun_prop: Measurable fun p: (ℝ×ℝ)×ℝ => (τ, (p.2,
              p.1)))).aemeasurable
        rw [hswap1, hswap2, hswap3, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun τ => ?_
        by_cases hτ: τ ∈ Ioo 1 lam
        · simp only [Set.indicator_apply, if_pos hτ]
          symm;
          rw [← lintegral_indicator measurableSet_Ioo,
            ← lintegral_const_mul' _ _ ofReal_ne_top]; symm
          refine lintegral_congr fun T => ?_
          by_cases hT: T ∈ Ioo (-2: ℝ) 2
          · simp only [Set.indicator_apply, if_pos hT]
            have hm_z: MeasurableSet
                {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} := by
              have hm0 := (by fun_prop: Measurable fun z: ℝ×ℝ => (τ, (T, z))) hcond_m
              convert hm0 using 1; ext z
              exact ⟨fun h => ⟨hτ, hT, h.1, h.2.2⟩,
                fun h => ⟨h.2.2.1, unitEll_det hsgn hT h.2.2.1, h.2.2.2⟩⟩
            dsimp only [hypArea]
            symm; rw [← lintegral_indicator hm_z,
              ← lintegral_const_mul' _ _ ofReal_ne_top,
              ← lintegral_const_mul' _ _ ofReal_ne_top]; symm
            refine lintegral_congr fun z => ?_
            dsimp only [G]
            by_cases hz: z ∈ {w: ℝ×ℝ | 0 < w.2 ∧ unitEll sgn T w ∈ condSet K 1 τ}
            · rw [if_pos ⟨hτ, hT, hz.1, hz.2.2⟩, Set.indicator_of_mem hz]
            · rw [if_neg fun h => hz ⟨h.2.2.1, unitEll_det hsgn hT h.2.2.1, h.2.2.2⟩,
                Set.indicator_of_notMem hz, mul_zero, mul_zero]
          · simp only [Set.indicator_apply, if_neg hT, mul_zero]
            exact (lintegral_congr fun z => if_neg fun h => hT h.2.1).trans lintegral_zero
        · simp only [Set.indicator_apply, if_neg hτ]
          refine (lintegral_congr fun T => ?_).trans lintegral_zero
          exact (lintegral_congr fun z => if_neg fun h => hτ h.1).trans lintegral_zero

private lemma deSitter_fiber_reduction {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {ε lam: ℝ} (hε: ε^2 = 1) (hlam: 1 ≤ lam) :
    let Rε := if 0 < ε then RsetPos K lam else RsetNeg K lam
    (∫⁻ q in {q: R4 | 0 < ε*(toMat4 q).det ∧ 4*(toMat4 q).det < (toMat4 q).trace^2},
        ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
          (mat4Equiv '' Rε).indicator (fun _ => 1) q) =
      4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
        ∫⁻ T in {T: ℝ | 0 < T^2-4*ε}, ofReal (√(T^2-4*ε)/2) *
          volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet K ε τ} := by
  classical
  intro Rε
  have hlam0: 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨hmp, hmn⟩ := measurableSet_rsetPos_rsetNeg hK hlam0
  obtain ⟨-, hop_pos, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
  have hRε_m: MeasurableSet (mat4Equiv '' Rε) :=
    mat4Equiv.measurableEmbedding.measurableSet_image.mpr
      (by dsimp [Rε]; exact if h: 0 < ε then (if_pos h).symm ▸ hmp else (if_neg h).symm ▸ hmn)
  have hRε_eq: Rε = {A ∈ Rset K lam | 0 < ε*(Matrix.of A).det} := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · ext A; simp [Rε, RsetPos]
    · ext A; simp [Rε, RsetNeg, show ¬(0: ℝ) < -1 by norm_num]
  rw [lintegral_deSitter_chart hε]
  have hm_T: MeasurableSet {T: ℝ | 0 < T^2-4*ε} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hcond_m: MeasurableSet
      {p: ℝ×(ℝ×(ℝ×ℝ)) | p.1 ∈ Ioo 1 lam ∧ 0 < p.2.1^2-4*ε ∧
        p.2.2.1 ∈ Ioo 0 (2*π) ∧
        opNorm K (unitDS ε p.2.1 p.2.2) *
          opNorm K (invSL ε (unitDS ε p.2.1 p.2.2)) ≤ p.1^2} := by
    let U0: Set (ℝ×(ℝ×(ℝ×ℝ))) :=
      Ioo 1 lam ×ˢ ({T: ℝ | 0 < T^2-4*ε} ×ˢ (Ioo 0 (2*π) ×ˢ univ))
    have hU0: MeasurableSet U0 :=
      measurableSet_Ioo.prod (hm_T.prod (measurableSet_Ioo.prod MeasurableSet.univ))
    let f1: (ℝ×(ℝ×(ℝ×ℝ))) → R4 := fun p =>
      let β := √(p.2.1^2-4*ε)/2; let w := dsCyl p.2.2
      ((p.2.1/2+β*w.1, β*(w.2.1+w.2.2)),
       (β*(w.2.1-w.2.2), p.2.1/2-β*w.1))
    let sw: R4 → R4 := fun q => ((ε*q.2.2, ε*-q.1.2), (ε*-q.2.1, ε*q.1.1))
    have hf1m: Measurable f1 := by unfold f1 dsCyl; fun_prop
    have hgm: Measurable fun p: ℝ×(ℝ×(ℝ×ℝ)) =>
        opNorm K (toMat4 (f1 p))*opNorm K (toMat4 (sw (f1 p))) :=
      (hop_cont.measurable.comp hf1m).mul
        (hop_cont.measurable.comp ((by fun_prop: Measurable sw).comp hf1m))
    have heq: {p: ℝ×(ℝ×(ℝ×ℝ)) | p.1 ∈ Ioo 1 lam ∧ 0 < p.2.1^2-4*ε ∧
        p.2.2.1 ∈ Ioo 0 (2*π) ∧ opNorm K (unitDS ε p.2.1 p.2.2) *
          opNorm K (invSL ε (unitDS ε p.2.1 p.2.2)) ≤ p.1^2} =
        U0 ∩ {p | opNorm K (toMat4 (f1 p))*opNorm K (toMat4 (sw (f1 p))) ≤ p.1^2} := by
      ext p
      have heA: toMat4 (f1 p) = unitDS ε p.2.1 p.2.2 := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitDS, matDS]; try ring)
      have heB: toMat4 (sw (f1 p)) = invSL ε (unitDS ε p.2.1 p.2.2) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one];
            dsimp [toMat4, sw, f1, invSL, adj2, unitDS, matDS, Matrix.one_apply]; ring)
      simp [U0, heA, heB, and_assoc]
    rw [heq]; exact hU0.inter (measurableSet_le hgm (by fun_prop))
  have hm_dom: MeasurableSet (domDS ε) :=
    (measurableSet_Ioi.prod hm_T).prod (measurableSet_Ioo.prod MeasurableSet.univ)
  let F0: R4 → ℝ≥0∞ := fun p =>
    if p ∈ domDS ε then
      ofReal (2/p.1.1*(√(p.1.2^2-4*ε)/2)) *
        (mat4Equiv '' Rε).indicator (fun _ => 1) (phiDS ε p)
    else 0
  have hphi_m: Measurable (phiDS ε) := by unfold phiDS dsCyl; fun_prop
  have hF0m: Measurable F0 := Measurable.piecewise hm_dom
    ((by fun_prop: Measurable _).mul ((measurable_const.indicator hRε_m).comp hphi_m))
    measurable_const
  calc (∫⁻ p in domDS ε, ofReal (2/p.1.1*(√(p.1.2^2-4*ε)/2)) *
          (mat4Equiv '' Rε).indicator (fun _ => 1) (phiDS ε p))
      = ∫⁻ p, F0 p := by
        rw [← lintegral_indicator hm_dom]
        exact lintegral_congr fun p => by by_cases hp: p ∈ domDS ε <;> simp [F0, hp]
    _ = ∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ, ∫⁻ r: ℝ, F0 ((r, T), q) := by
        rw [Measure.volume_eq_prod (ℝ×ℝ) (ℝ×ℝ), lintegral_prod_symm _ hF0m.aemeasurable]
        exact lintegral_congr fun q => by
          rw [Measure.volume_eq_prod ℝ ℝ]
          exact lintegral_prod_symm _
            (hF0m.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ,
          if 0 < T^2-4*ε ∧ q.1 ∈ Ioo 0 (2*π) then
            ofReal (√(T^2-4*ε)/2) *
              (4*∫⁻ τ in Ioo 1 lam,
                if unitDS ε T q ∈ condSet K ε τ then ofReal τ⁻¹ else 0)
          else 0 := by
        refine lintegral_congr fun q => lintegral_congr fun T => ?_
        by_cases hTq: 0 < T^2-4*ε ∧ q.1 ∈ Ioo 0 (2*π)
        · rw [if_pos hTq]
          let B := unitDS ε T q
          have hBd: B.det = ε := unitDS_det hTq.1 q
          have ha1: 1 ≤ opNorm K B*opNorm K (invSL ε B) := one_le_cond hK hε hBd
          have hb0: 0 < opNorm K B := hop_pos B
            (fun h => by rw [h, Matrix.det_zero] at hBd; rw [← hBd] at hε; norm_num at hε)
          have hrad: (∫⁻ r: ℝ, F0 ((r, T), q)) =
              ofReal (√(T^2-4*ε)/2) *
                ∫⁻ r in Ioi (0: ℝ),
                  if (opNorm K B*opNorm K (invSL ε B)/opNorm K B)/lam ≤ r ∧
                      r ≤ lam/opNorm K B then ofReal (2/r) else 0 := by
            have hfm: Measurable fun r: ℝ =>
                if (opNorm K B*opNorm K (invSL ε B)/opNorm K B)/lam ≤ r ∧
                    r ≤ lam/opNorm K B then ofReal (2/r) else 0 :=
              Measurable.ite ((isClosed_le continuous_const continuous_id).measurableSet.inter
                (isClosed_le continuous_id continuous_const).measurableSet)
                (by fun_prop) measurable_const
            rw [← lintegral_const_mul _ hfm, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun r => ?_
            by_cases hr: 0 < r
            · have hp: ((r, T), q) ∈ domDS ε := ⟨⟨hr, hTq.1⟩, ⟨hTq.2, mem_univ _⟩⟩
              have hmem_iff: phiDS ε ((r, T), q) ∈ mat4Equiv '' Rε ↔
                  (opNorm K B*opNorm K (invSL ε B)/opNorm K B)/lam ≤ r ∧
                    r ≤ lam/opNorm K B := by
                rw [mul_div_cancel_left₀ _ hb0.ne',
                  ← mem_rset_smul_iff hK hε hBd hr hlam0, hRε_eq]
                have hA: mat4Equiv.symm (phiDS ε ((r, T), q)) = fun i j => (r•B) i j := by
                  ext i j
                  have := congr_fun (congr_fun (mat4Equiv_symm_toMat4 (phiDS ε ((r, T), q))) i) j
                  rw [toMat4_phiDS] at this; exact this
                have hdpos: 0 < ε*(Matrix.of (fun i j => (r•B) i j)).det := by
                  have: Matrix.of (fun i j => (r•B) i j) = r•B := by ext i j; rfl
                  rw [this, Matrix.det_smul, Fintype.card_fin, hBd, mul_left_comm, ← sq, hε,
                    mul_one]; positivity
                exact ⟨fun ⟨A, ⟨hAR, _⟩, hAe⟩ => by
                    have: A = mat4Equiv.symm (phiDS ε ((r, T), q)) := by
                      rw [← hAe, mat4Equiv.symm_apply_apply]
                    rwa [← hA, ← this],
                  fun hAR => ⟨_, ⟨hA.symm ▸ hAR, hA.symm ▸ hdpos⟩,
                    mat4Equiv.apply_symm_apply _⟩⟩
              simp only [F0, if_pos hp, Set.indicator_apply, mem_Ioi.mpr hr, ↓reduceIte, hmem_iff]
              split_ifs
              · rw [mul_one, ← ofReal_mul (by positivity)]; congr 1; ring
              · simp
            · have hnp: ((r, T), q) ∉ domDS ε := fun h => hr h.1.1
              simp [F0, if_neg hnp, show r ∉ Ioi (0: ℝ) from hr]
          rw [hrad, radial_cond_lintegral ha1 hb0 hlam]
          refine congr_arg _ (congr_arg _ (setLIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_))
          have hmem: (B ∈ condSet K ε τ) ↔ opNorm K B*opNorm K (invSL ε B) ≤ τ^2 :=
            ⟨fun h => h.2, fun h => ⟨hBd, h⟩⟩
          exact if_congr hmem.symm rfl rfl
        · rw [if_neg hTq]
          exact (lintegral_congr fun r => if_neg fun h => hTq ⟨h.1.2, h.2.1⟩).trans lintegral_zero
    _ = 4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
          ∫⁻ T in {T: ℝ | 0 < T^2-4*ε}, ofReal (√(T^2-4*ε)/2) *
            volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet K ε τ} := by
        let G: ℝ → ℝ → (ℝ×ℝ) → ℝ≥0∞ := fun τ T q =>
          if τ ∈ Ioo 1 lam ∧ 0 < T^2-4*ε ∧ q.1 ∈ Ioo 0 (2*π) ∧
              opNorm K (unitDS ε T q)*opNorm K (invSL ε (unitDS ε T q)) ≤ τ^2 then
            ofReal τ⁻¹*ofReal (√(T^2-4*ε)/2)
          else 0
        have hGm: Measurable (fun p: ℝ×(ℝ×(ℝ×ℝ)) => G p.1 p.2.1 p.2.2) :=
          Measurable.piecewise hcond_m (by fun_prop) measurable_const
        have hlhs: (∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ,
            if 0 < T^2-4*ε ∧ q.1 ∈ Ioo 0 (2*π) then
              ofReal (√(T^2-4*ε)/2) *
                (4*∫⁻ τ in Ioo 1 lam,
                  if unitDS ε T q ∈ condSet K ε τ then ofReal τ⁻¹ else 0)
            else 0) = 4*∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ, ∫⁻ τ: ℝ, G τ T q := by
          have hm_3: Measurable fun q: ℝ×ℝ => ∫⁻ T: ℝ, ∫⁻ τ: ℝ, G τ T q :=
            Measurable.lintegral_prod_left (show Measurable
              (Function.uncurry fun (T: ℝ) (q: ℝ×ℝ) => ∫⁻ τ: ℝ, G τ T q) from
              Measurable.lintegral_prod_left (hGm.comp
                (by fun_prop: Measurable fun p: ℝ×(ℝ×(ℝ×ℝ)) => (p.1, (p.2.1, p.2.2)))))
          have hm_2: ∀ q, Measurable fun T: ℝ => ∫⁻ τ: ℝ, G τ T q := fun q =>
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop: Measurable fun p: ℝ×ℝ => (p.1, (p.2, q))))
          rw [← lintegral_const_mul _ hm_3]
          refine lintegral_congr fun q => ?_
          rw [← lintegral_const_mul _ (hm_2 q)]
          refine lintegral_congr fun T => ?_
          by_cases hTq: 0 < T^2-4*ε ∧ q.1 ∈ Ioo 0 (2*π)
          · have hBd: (unitDS ε T q).det = ε := unitDS_det hTq.1 q
            have hm1: Measurable fun τ: ℝ => G τ T q :=
              hGm.comp (by fun_prop: Measurable fun τ: ℝ => (τ, (T, q)))
            rw [if_pos hTq, mul_left_comm _ 4]; congr 1
            rw [← lintegral_indicator measurableSet_Ioo,
              ← lintegral_const_mul' _ _ ofReal_ne_top]
            refine lintegral_congr fun τ => ?_
            by_cases hτ: τ ∈ Ioo 1 lam
            · rw [Set.indicator_apply, if_pos hτ]; dsimp only [G]
              by_cases hc: opNorm K (unitDS ε T q)*opNorm K (invSL ε (unitDS ε T q)) ≤ τ^2
              · have hm: unitDS ε T q ∈ condSet K ε τ := ⟨hBd, hc⟩
                rw [if_pos hm, if_pos ⟨hτ, hTq.1, hTq.2, hc⟩, mul_comm]
              · have hm: unitDS ε T q ∉ condSet K ε τ := fun h => hc h.2
                rw [if_neg hm, if_neg fun h => hc h.2.2.2, mul_zero]
            · rw [Set.indicator_apply, if_neg hτ, mul_zero]; dsimp only [G]
              exact (if_neg fun h => hτ h.1).symm
          · rw [if_neg hTq]; symm; rw [mul_eq_zero]; right
            exact (lintegral_congr fun τ => if_neg fun h => hTq ⟨h.2.1,
              h.2.2.1⟩).trans lintegral_zero
        rw [hlhs]; congr 1
        have hswap1: (∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ, ∫⁻ τ: ℝ, G τ T q) =
            ∫⁻ q: ℝ×ℝ, ∫⁻ τ: ℝ, ∫⁻ T: ℝ, G τ T q :=
          lintegral_congr fun q => lintegral_lintegral_swap
            (hGm.comp (by fun_prop: Measurable fun p: ℝ×ℝ => (p.2, (p.1, q)))).aemeasurable
        have hswap2: (∫⁻ q: ℝ×ℝ, ∫⁻ τ: ℝ, ∫⁻ T: ℝ, G τ T q) =
            ∫⁻ τ: ℝ, ∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ, G τ T q :=
          lintegral_lintegral_swap (show Measurable
            (Function.uncurry fun (q: ℝ×ℝ) (τ: ℝ) => ∫⁻ T: ℝ, G τ T q) from
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop: Measurable fun p: ℝ×((ℝ×ℝ)×ℝ) => (p.2.2, (p.1,
                p.2.1))))).aemeasurable
        have hswap3: (∫⁻ τ: ℝ, ∫⁻ q: ℝ×ℝ, ∫⁻ T: ℝ, G τ T q) =
            ∫⁻ τ: ℝ, ∫⁻ T: ℝ, ∫⁻ q: ℝ×ℝ, G τ T q :=
          lintegral_congr fun τ => lintegral_lintegral_swap
            (hGm.comp (by fun_prop: Measurable fun p: (ℝ×ℝ)×ℝ => (τ, (p.2,
              p.1)))).aemeasurable
        rw [hswap1, hswap2, hswap3, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun τ => ?_
        by_cases hτ: τ ∈ Ioo 1 lam
        · simp only [Set.indicator_apply, if_pos hτ]
          symm; rw [← lintegral_indicator hm_T, ← lintegral_const_mul' _ _ ofReal_ne_top];
          symm
          refine lintegral_congr fun T => ?_
          by_cases hT: 0 < T^2-4*ε
          · simp only [Set.indicator_apply, show T ∈ {T: ℝ | 0 < T^2-4*ε} from hT,
              ↓reduceIte]
            have hm_q: MeasurableSet
                {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet K ε τ} := by
              have hm0 := (by fun_prop: Measurable fun q: ℝ×ℝ => (τ, (T, q))) hcond_m
              convert hm0 using 1; ext q
              exact ⟨fun h => ⟨hτ, hT, h.1, h.2.2⟩,
                fun h => ⟨h.2.2.1, unitDS_det hT q, h.2.2.2⟩⟩
            symm; rw [← lintegral_indicator_one hm_q,
              ← lintegral_const_mul' _ _ ofReal_ne_top,
              ← lintegral_const_mul' _ _ ofReal_ne_top]; symm
            refine lintegral_congr fun q => ?_
            dsimp only [G]
            by_cases hq: q ∈ {w: ℝ×ℝ | w.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T w ∈ condSet K ε τ}
            · rw [if_pos ⟨hτ, hT, hq.1, hq.2.2⟩, Set.indicator_of_mem hq, Pi.one_apply, mul_one]
            · rw [if_neg fun h => hq ⟨h.2.2.1, unitDS_det hT q, h.2.2.2⟩,
                Set.indicator_of_notMem hq, mul_zero, mul_zero]
          · simp only [Set.indicator_apply, show T ∉ {T: ℝ | 0 < T^2-4*ε} from hT,
              ↓reduceIte, mul_zero]
            exact (lintegral_congr fun q => if_neg fun h => hT h.2.1).trans lintegral_zero
        · simp only [Set.indicator_apply, if_neg hτ]
          refine (lintegral_congr fun T => ?_).trans lintegral_zero
          exact (lintegral_congr fun q => if_neg fun h => hτ h.1).trans lintegral_zero

private lemma rhoPos_disintegration {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {lam: ℝ} (hlam: 1 ≤ lam) :
    rhoPos K lam =
      (4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2: ℝ) 2, ofReal (√(4-T^2)/2) *
          hypArea {z: ℝ×ℝ | 0 < z.2 ∧ unitEll 1 T z ∈ condSet K 1 τ}) +
      (4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2: ℝ) 2, ofReal (√(4-T^2)/2) *
          hypArea {z: ℝ×ℝ | 0 < z.2 ∧ unitEll (-1) T z ∈ condSet K 1 τ}) +
      (4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
        ∫⁻ T in {T: ℝ | 0 < T^2-4*(1: ℝ)}, ofReal (√(T^2-4*1)/2) *
          volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS 1 T q ∈ condSet K 1 τ}) := by
  let g: R4 → ℝ≥0∞ := fun q => ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
    (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) q
  have hbase: rhoPos K lam = ∫⁻ q in {q: R4 | 0 < (toMat4 q).det}, g q := by
    have hmp := (measurableSet_rsetPos_rsetNeg hK (lt_of_lt_of_le zero_lt_one hlam)).1
    have hRp_m := mat4Equiv.measurableEmbedding.measurableSet_image.mpr hmp
    have h1 := volume_preserving_mat4Equiv.setLIntegral_comp_emb
      mat4Equiv.measurableEmbedding (fun q: R4 => ofReal (|(toMat4 q).det| ^ 2)⁻¹)
      (RsetPos K lam)
    have h1': rhoPos K lam =
        ∫⁻ q in mat4Equiv '' RsetPos K lam, ofReal (|(toMat4 q).det| ^ 2)⁻¹ := by
      rw [← h1]; exact setLIntegral_congr_fun hmp fun A _ => by
        simp only [toMat4_mat4Equiv]
    rw [h1']
    have hsub: mat4Equiv '' RsetPos K lam ⊆ {q: R4 | 0 < (toMat4 q).det} := by
      rintro _ ⟨A, ⟨-, hd⟩, rfl⟩; simpa [toMat4_mat4Equiv] using hd
    have hm_pos: MeasurableSet {q: R4 | 0 < (toMat4 q).det} :=
      (isOpen_lt continuous_const (by
        simp only [toMat4, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        fun_prop)).measurableSet
    rw [← lintegral_indicator hm_pos, ← lintegral_indicator hRp_m]
    refine lintegral_congr fun q => ?_
    classical
    by_cases hq: q ∈ mat4Equiv '' RsetPos K lam
    · rw [Set.indicator_apply, if_pos hq, Set.indicator_apply, if_pos (hsub hq)]
      dsimp only [g]; rw [Set.indicator_apply, if_pos hq, mul_one]
    · rw [Set.indicator_apply, if_neg hq]; dsimp only [g]
      by_cases h2: q ∈ {q: R4 | 0 < (toMat4 q).det}
      · rw [Set.indicator_apply, if_pos h2, Set.indicator_apply, if_neg hq, mul_zero]
      · rw [Set.indicator_apply, if_neg h2]
  let E1: Set R4 := {q | 0 < (toMat4 q).det ∧ (toMat4 q).trace^2 < 4*(toMat4 q).det ∧
    (1: ℝ)*q.2.1 < 0}
  let E2: Set R4 := {q | 0 < (toMat4 q).det ∧ (toMat4 q).trace^2 < 4*(toMat4 q).det ∧
    (-1: ℝ)*q.2.1 < 0}
  let E3: Set R4 := {q | 0 < (1: ℝ)*(toMat4 q).det ∧
    4*(toMat4 q).det < (toMat4 q).trace^2}
  have hdet_c: Continuous fun q: R4 => (toMat4 q).det := by
    simp only [toMat4, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  have htr_c: Continuous fun q: R4 => (toMat4 q).trace := by
    simp only [toMat4, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  have hm2: MeasurableSet E2 := ((isOpen_lt continuous_const hdet_c).inter
    ((isOpen_lt (htr_c.pow 2) (continuous_const.mul hdet_c)).inter
     (isOpen_lt (by fun_prop: Continuous fun q: R4 => (-1: ℝ)*q.2.1)
       continuous_const))).measurableSet
  have hm3: MeasurableSet E3 :=
    ((isOpen_lt continuous_const (continuous_const.mul hdet_c)).inter
     (isOpen_lt (continuous_const.mul hdet_c) (htr_c.pow 2))).measurableSet
  have hd12: Disjoint E1 E2 := Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2.2, h2.2.2]
  have hd123: Disjoint (E1 ∪ E2) E3 := Set.disjoint_left.mpr fun _ h12 h3 => by
    rcases h12 with h | h <;> linarith [h.2.1, h3.2]
  have hae: ((E1 ∪ E2) ∪ E3: Set R4) =ᵐ[volume] {q: R4 | 0 < (toMat4 q).det} := by
    have hsub: (E1 ∪ E2) ∪ E3 ⊆ {q: R4 | 0 < (toMat4 q).det} := by
      rintro q ((h | h) | h)
      · exact h.1
      · exact h.1
      · simpa using h.1
    have hdiff: {q: R4 | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3) ⊆
        {q: R4 | q.2.1 = 0} ∪
        {q: R4 | (q.1.1+q.2.2)^2 = 4*(q.1.1*q.2.2-q.1.2*q.2.1)} := by
      intro q ⟨hd, hnot⟩
      rcases lt_trichotomy ((toMat4 q).trace^2) (4*(toMat4 q).det) with hlt | heq | hgt
      · rcases lt_trichotomy q.2.1 0 with hn | h0 | hp
        · exfalso; exact hnot (Or.inl (Or.inl ⟨hd, hlt, by linarith⟩))
        · exact Or.inl h0
        · exfalso; exact hnot (Or.inl (Or.inr ⟨hd, hlt, by linarith⟩))
      · exact Or.inr (by simpa [toMat4, Matrix.trace_fin_two, Matrix.det_fin_two] using heq)
      · have hd': 0 < (1: ℝ)*(toMat4 q).det := by rw [one_mul]; exact hd
        exact False.elim (hnot (Or.inr ⟨hd', hgt⟩))
    have hnull := measure_mono_null hdiff
      (measure_union_null r4_boundary_null.1 r4_boundary_null.2.2)
    have hcompl: ∀ᵐ q ∂volume, q ∉ {q: R4 | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3) :=
      ae_iff.mpr (by
        have heq: {q: R4 | ¬q ∉ {q | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3)} =
            {q | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3) :=
          Set.ext fun x => ⟨Classical.not_not.mp, fun h hn => hn h⟩
        rw [heq]; exact hnull)
    filter_upwards [hcompl] with q hq
    exact propext ⟨fun h => hsub h, fun h => by_contra fun hn => hq ⟨h, hn⟩⟩
  rw [hbase, ← Measure.restrict_congr_set hae, lintegral_union hm3 hd123,
    lintegral_union hm2 hd12,
    elliptic_fiber_reduction hK (by norm_num) hlam,
    elliptic_fiber_reduction hK (by norm_num) hlam]
  congr 1
  have h3 := deSitter_fiber_reduction hK (ε := 1) (by norm_num) hlam
  simp only [if_pos (zero_lt_one' ℝ)] at h3; exact h3

private lemma rhoNeg_disintegration {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {lam: ℝ} (hlam: 1 ≤ lam) :
    rhoNeg K lam =
      4*∫⁻ τ in Ioo 1 lam, ofReal τ⁻¹ *
        ∫⁻ T in {T: ℝ | 0 < T^2-4*(-1: ℝ)},
          ofReal (√(T^2-4*(-1))/2) *
            volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧
              unitDS (-1) T q ∈ condSet K (-1) τ} := by
  have hmp := (measurableSet_rsetPos_rsetNeg hK (lt_of_lt_of_le zero_lt_one hlam)).2
  have hRn_m := mat4Equiv.measurableEmbedding.measurableSet_image.mpr hmp
  have h1 := volume_preserving_mat4Equiv.setLIntegral_comp_emb
    mat4Equiv.measurableEmbedding (fun q: R4 => ofReal (|(toMat4 q).det| ^ 2)⁻¹)
    (RsetNeg K lam)
  have h1': rhoNeg K lam =
      ∫⁻ q in mat4Equiv '' RsetNeg K lam, ofReal (|(toMat4 q).det| ^ 2)⁻¹ := by
    rw [← h1]; exact setLIntegral_congr_fun hmp fun A _ => by
      simp only [toMat4_mat4Equiv]
  have hU: {q: R4 | 0 < (-1: ℝ)*(toMat4 q).det ∧
      4*(toMat4 q).det < (toMat4 q).trace^2} = {q: R4 | (toMat4 q).det < 0} := by
    ext q; exact ⟨fun h => by
        have h0: 0 < (-1: ℝ)*(toMat4 q).det := h.1; rw [neg_one_mul, neg_pos] at h0; exact h0,
      fun (h: (toMat4 q).det < 0) => ⟨by linarith, by nlinarith [sq_nonneg (toMat4 q).trace]⟩⟩
  have hbase: rhoNeg K lam = ∫⁻ q in {q: R4 | 0 < (-1: ℝ)*(toMat4 q).det ∧
      4*(toMat4 q).det < (toMat4 q).trace^2},
      ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
        (mat4Equiv '' RsetNeg K lam).indicator (fun _ => 1) q := by
    rw [h1', hU]
    have hsub: mat4Equiv '' RsetNeg K lam ⊆ {q: R4 | (toMat4 q).det < 0} := by
      rintro _ ⟨A, ⟨-, hd⟩, rfl⟩; simpa [toMat4_mat4Equiv] using hd
    have hm_neg: MeasurableSet {q: R4 | (toMat4 q).det < 0} :=
      (isOpen_lt (by
        simp only [toMat4, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        fun_prop) continuous_const).measurableSet
    rw [← lintegral_indicator hm_neg, ← lintegral_indicator hRn_m]
    refine lintegral_congr fun q => ?_
    classical
    by_cases hq: q ∈ mat4Equiv '' RsetNeg K lam
    · rw [Set.indicator_apply, if_pos hq, Set.indicator_apply, if_pos (hsub hq),
        Set.indicator_apply, if_pos hq, mul_one]
    · rw [Set.indicator_apply, if_neg hq]
      by_cases h2: q ∈ {q: R4 | (toMat4 q).det < 0}
      · rw [Set.indicator_apply, if_pos h2, Set.indicator_apply, if_neg hq, mul_zero]
      · rw [Set.indicator_apply, if_neg h2]
  rw [hbase]
  simpa [show ¬(0: ℝ) < -1 by norm_num] using
    deSitter_fiber_reduction hK (ε := -1) (by norm_num) hlam

private lemma unitEll_frob {sgn T: ℝ} {z: ℝ×ℝ}
    (hsgn: sgn^2 = 1) (hT: T ∈ Ioo (-2: ℝ) 2) (hy: 0 < z.2) :
    (unitEll sgn T z) 0 0^2+(unitEll sgn T z) 0 1^2 +
      (unitEll sgn T z) 1 0^2+(unitEll sgn T z) 1 1^2 =
      2+(4-T^2)/4*(hypDistSq z (0, 1)*(4+hypDistSq z (0, 1))) := by
  have hsq4: √(4-T^2)^2 = 4-T^2 := sq_sqrt (by nlinarith [hT.1, hT.2])
  have hα2: (sgn*√(4-T^2)/2)^2 = (4-T^2)/4 := by
    rw [div_pow, mul_pow, hsgn, one_mul, hsq4]; norm_num
  simp only [unitEll, matEll, hypDistSq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize sgn*√(4-T^2)/2 = α at hα2 ⊢
  trans T^2/2+α^2*(((z.1^2+z.2^2)^2+2*z.1^2+1)/z.2^2)
  · field_simp [hy.ne']; ring
  · rw [hα2]; field_simp [hy.ne']; ring

private lemma hypDistSq_quad_le_iff {d S: ℝ} (hd: 0 ≤ d) :
    d*(4+d) ≤ 4*S^2 ↔ d ≤ 2*(√(1+S^2)-1) := by
  have hsq: √(1+S^2)^2 = 1+S^2 := sq_sqrt (by positivity)
  have hs0: 0 ≤ √(1+S^2) := sqrt_nonneg _
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    (have: (d+2)^2 ≤ (2*√(1+S^2))^2 := by nlinarith
     nlinarith)

private lemma unitDS_frob {ε T: ℝ} (hT: 0 < T^2-4*ε) (q: ℝ×ℝ) :
    (unitDS ε T q) 0 0^2+(unitDS ε T q) 0 1^2 +
      (unitDS ε T q) 1 0^2+(unitDS ε T q) 1 1^2 =
      T^2-2*ε+(T^2-4*ε)*q.2^2 := by
  have hsqT: √(T^2-4*ε)^2 = T^2-4*ε := sq_sqrt hT.le
  have hsz: √(1+q.2^2)^2 = 1+q.2^2 := sq_sqrt (by positivity)
  have hcs := sin_sq_add_cos_sq q.1
  simp only [unitDS, matDS, dsCyl, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination ((1/2)+q.2^2)*hsqT +
    (1/2)*√(T^2-4*ε)^2*(cos q.1^2+sin q.1^2)*hsz +
    (1/2)*√(T^2-4*ε)^2*(1+q.2^2)*hcs

-- Compare each trace fiber with the corresponding disk fiber.

private lemma elliptic_fiber_le_disk {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {sgn τ T: ℝ} (hsgn: sgn^2 = 1) (hτ: 1 ≤ τ) (hT: T ∈ Ioo (-2: ℝ) 2) :
    hypArea {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} ≤
      hypArea {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ} := by
  have hτ0: 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have h4T: 0 < 4-T^2 := by nlinarith [hT.1, hT.2]
  have hs4: 0 < √(4-T^2) := sqrt_pos.mpr h4T
  have hsq4: √(4-T^2)^2 = 4-T^2 := sq_sqrt h4T.le
  let S: ℝ := (τ-τ⁻¹)/√(4-T^2)
  have hS: 0 ≤ S := div_nonneg (by linarith [inv_le_one_of_one_le₀ hτ]) hs4.le
  have hrhs: τ^2+(τ^2)⁻¹ = 2+(4-T^2)/4*(4*S^2) := by
    dsimp [S]; rw [div_pow, hsq4]; field_simp [h4T.ne', hτ0.ne']; ring
  have hdisk_eq: {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ} = hypDisk S := by
    ext z; simp only [hypDisk]; refine and_congr_right fun hy => ?_
    have hd0: 0 ≤ hypDistSq z (0, 1) := by dsimp [hypDistSq]; positivity
    have hc4: 0 < (4-T^2)/4 := by linarith
    rw [condSet_disk_iff (by norm_num) (unitEll_det hsgn hT hy) hτ,
      unitEll_frob hsgn hT hy, hrhs, ← hypDistSq_quad_le_iff hd0]
    exact ⟨fun h => le_of_mul_le_mul_left (by linarith) hc4,
      fun h => by linarith [mul_le_mul_of_nonneg_left h hc4.le]⟩
  rw [hdisk_eq, hypArea_disk hS]
  refine hyperbolic_isodiametric_2d ?_ (fun _ h => h.1) hS ?_
  · obtain ⟨-, -, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
    let f1: ℝ×ℝ → R4 := fun z =>
      let α := sgn*√(4-T^2)/2
      ((T/2-α*z.1/z.2, α*(z.1^2+z.2^2)/z.2),
       (-α/z.2, T/2+α*z.1/z.2))
    let sw: R4 → R4 := fun q => ((q.2.2, -q.1.2), (-q.2.1, q.1.1))
    have hf1: Measurable f1 := by unfold f1; fun_prop
    have hgm: Measurable fun z: ℝ×ℝ =>
        opNorm K (toMat4 (f1 z))*opNorm K (toMat4 (sw (f1 z))) :=
      (hop_cont.measurable.comp hf1).mul
        (hop_cont.measurable.comp ((by fun_prop: Measurable sw).comp hf1))
    have heq: {z: ℝ×ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} =
        {z: ℝ×ℝ | 0 < z.2} ∩
          {z | opNorm K (toMat4 (f1 z))*opNorm K (toMat4 (sw (f1 z))) ≤ τ^2} := by
      ext z; simp only [mem_inter_iff]; refine and_congr_right fun hy => ?_
      have heA: toMat4 (f1 z) = unitEll sgn T z := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitEll, matEll]; try ring)
      have heB: toMat4 (sw (f1 z)) = invSL 1 (unitEll sgn T z) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [toMat4, sw, f1, invSL, adj2, unitEll, matEll]; try ring)
      simp [condSet, unitEll_det hsgn hT hy, heA, heB]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (measurableSet_le hgm measurable_const)
  · intro p ⟨hp, hpK⟩ q ⟨hq, hqK⟩
    have htr := ((condSet_trace_bounds hK (by norm_num) hτ).1 _ hpK _ hqK).1
    have hα2: (sgn*√(4-T^2)/2)^2 = (4-T^2)/4 := by
      rw [div_pow, mul_pow, hsgn, one_mul, hsq4]; norm_num
    have htr_eq: (unitEll sgn T p*invSL 1 (unitEll sgn T q)).trace =
        2+(4-T^2)/4*hypDistSq p q := by
      simp only [unitEll, matEll, invSL, adj2, hypDistSq, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
        mul_one, mul_zero, zero_add, one_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      generalize sgn*√(4-T^2)/2 = α at hα2 ⊢
      trans T^2/2+α^2*(2+((p.1-q.1)^2+(p.2-q.2)^2)/(p.2*q.2))
      · field_simp [hp.ne', hq.ne']; ring
      · rw [hα2]; ring
    have hle := (le_abs_self _).trans htr
    rw [htr_eq, hrhs] at hle
    exact le_of_mul_le_mul_left (by linarith) (show 0 < (4-T^2)/4 by linarith)

private lemma deSitter_fiber_le_disk {K: Set (Fin 2 → ℝ)} (hK: IsSymmBody K)
    {ε τ T: ℝ} (hε: ε^2 = 1) (hτ: 1 ≤ τ) (hT: 0 < T^2-4*ε) :
    volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet K ε τ} ≤
      volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet disk ε τ} := by
  have hτ0: 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hsqT: √(T^2-4*ε)^2 = T^2-4*ε := sq_sqrt hT.le
  let a: ℝ := τ+ε*τ⁻¹
  have ha2_eq: τ^2+(τ^2)⁻¹-T^2+2*ε = a^2-T^2 := by
    dsimp [a]; rw [add_sq, mul_pow, hε, one_mul]; field_simp [hτ0.ne']; ring
  by_cases hTa: T^2 ≤ a^2
  · let H: ℝ := √((a^2-T^2)/(T^2-4*ε))
    have hH: 0 ≤ H := sqrt_nonneg _
    have hH2: H^2 = (a^2-T^2)/(T^2-4*ε) :=
      sq_sqrt (div_nonneg (by linarith) hT.le)
    have hdisk_vol :
        volume {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet disk ε τ} =
          ofReal (4*π*H) := by
      have heq: {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet disk ε τ} =
          Ioo 0 (2*π) ×ˢ Icc (-H) H := by
        ext q; simp only [mem_prod, mem_Icc]; refine and_congr_right fun _ => ?_
        rw [condSet_disk_iff hε (unitDS_det hT q) hτ, unitDS_frob hT q,
          ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hH, sq_abs, hH2, le_div_iff₀ hT, ← ha2_eq]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      rw [heq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, volume_Ioo, volume_Icc,
        sub_zero,
        ← ofReal_mul (by positivity)]
      congr 1; ring
    rw [hdisk_vol]
    refine de_sitter_slab_ineq ?_ (fun _ (h: _ ∈ Ioo _ _ ∧ _) => ⟨⟨h.1.1.le, h.1.2⟩,
      mem_univ _⟩) hH ?_
    · obtain ⟨-, -, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
      let f1: ℝ×ℝ → R4 := fun q =>
        let β := √(T^2-4*ε)/2; let w := dsCyl q
        ((T/2+β*w.1, β*(w.2.1+w.2.2)), (β*(w.2.1-w.2.2), T/2-β*w.1))
      let sw: R4 → R4 := fun p => ((ε*p.2.2, ε*-p.1.2), (ε*-p.2.1, ε*p.1.1))
      have hf1: Measurable f1 := by unfold f1 dsCyl; fun_prop
      have hgm: Measurable fun q: ℝ×ℝ =>
          opNorm K (toMat4 (f1 q))*opNorm K (toMat4 (sw (f1 q))) :=
        (hop_cont.measurable.comp hf1).mul
          (hop_cont.measurable.comp ((by fun_prop: Measurable sw).comp hf1))
      have heq: {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet K ε τ} =
          (Ioo 0 (2*π) ×ˢ univ) ∩
            {q | opNorm K (toMat4 (f1 q))*opNorm K (toMat4 (sw (f1 q))) ≤ τ^2} := by
        ext q
        have heA: toMat4 (f1 q) = unitDS ε T q := by
          ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitDS, matDS]; try ring)
        have heB: toMat4 (sw (f1 q)) = invSL ε (unitDS ε T q) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [Fin.zero_eta, Fin.mk_one];
              dsimp [toMat4, sw, f1, invSL, adj2, unitDS, matDS, Matrix.one_apply]; ring)
        simp [condSet, unitDS_det hT q, heA, heB]
      rw [heq]
      exact (measurableSet_Ioo.prod MeasurableSet.univ).inter
        (measurableSet_le hgm measurable_const)
    · intro p ⟨_, hpK⟩ q ⟨_, hqK⟩
      obtain ⟨htr1, htr2⟩ := (condSet_trace_bounds hK hε hτ).1 _ hpK _ hqK
      have hid1: (unitDS ε T p*invSL ε (unitDS ε T q)).trace =
          ε*(T^2/2-(T^2-4*ε)/2*lorentzIP (dsCyl p) (dsCyl q)) := by
        simp only [unitDS, matDS, invSL, adj2, Matrix.trace_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
          mul_one, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        unfold lorentzIP
        linear_combination -(1/2)*ε*((dsCyl p).1*(dsCyl q).1 +
          (dsCyl p).2.1*(dsCyl q).2.1-(dsCyl p).2.2*(dsCyl q).2.2)*hsqT
      have hid2: (unitDS ε T p*unitDS ε T q).trace =
          T^2/2+(T^2-4*ε)/2*lorentzIP (dsCyl p) (dsCyl q) := by
        simp only [unitDS, matDS, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
          zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        unfold lorentzIP
        linear_combination (1/2)*((dsCyl p).1*(dsCyl q).1 +
          (dsCyl p).2.1*(dsCyl q).2.1-(dsCyl p).2.2*(dsCyl q).2.2)*hsqT
      have habs_e: |ε| = 1 := abs_eq_one_of_sq hε
      rw [hid1, abs_mul, habs_e, one_mul] at htr1
      rw [hid2] at htr2
      have hhi: (T^2-4*ε)/2*lorentzIP (dsCyl p) (dsCyl q) ≤
          τ^2+(τ^2)⁻¹-T^2/2 := by linarith [(abs_le.mp htr2).2]
      have hlo: (T^2-4*ε)/2*(-lorentzIP (dsCyl p) (dsCyl q)) ≤
          τ^2+(τ^2)⁻¹-T^2/2 := by linarith [(abs_le.mp htr1).2]
      have hrhs_eq: (T^2-4*ε)/2*(1+2*H^2) =
          τ^2+(τ^2)⁻¹-T^2/2 := by
        calc (T^2-4*ε)/2*(1+2*H^2)
            = a^2-T^2/2-2*ε := by rw [hH2]; field_simp [hT.ne']; ring
          _ = τ^2+(τ^2)⁻¹-T^2/2 := by linear_combination -ha2_eq
      have hpos: 0 < (T^2-4*ε)/2 := half_pos hT
      exact abs_le.mpr
        ⟨by linarith [le_of_mul_le_mul_left (show (T^2-4*ε)/2 *
            (-lorentzIP (dsCyl p) (dsCyl q)) ≤ (T^2-4*ε)/2*(1+2*H^2)
            by linarith) hpos],
         le_of_mul_le_mul_left (by linarith) hpos⟩
  · have hTa': a^2 < T^2 := not_le.mp hTa
    have hempty: {q: ℝ×ℝ | q.1 ∈ Ioo 0 (2*π) ∧ unitDS ε T q ∈ condSet K ε τ} = ∅ := by
      ext q; simp only [mem_empty_iff_false, iff_false]
      rintro ⟨-, hqK⟩
      have htr_q: (unitDS ε T q).trace = T := by
        simp [unitDS, matDS, Matrix.trace_fin_two]
      have ha_nn: 0 ≤ a := by
        have hinv: τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
        have heq_a: a = τ+ε*τ⁻¹ := rfl
        rcases sq_eq_one_iff.mp hε with h1 | h1 <;>
          (rw [heq_a, h1]; linarith [inv_nonneg.mpr (zero_le_one.trans hτ)])
      have hle: |T| ≤ a := by
        rcases sq_eq_one_iff.mp hε with rfl | rfl
        · simpa [htr_q, a] using (condSet_trace_bounds hK hε hτ).2.1 rfl _ hqK
        · simpa [htr_q, a, sub_eq_add_neg] using (condSet_trace_bounds hK hε hτ).2.2 rfl _ hqK
      nlinarith [sq_abs T, abs_nonneg T]
    rw [hempty, measure_empty]; exact bot_le

private lemma isSymmBody_symm {K: Set (Fin 2 → ℝ)}
    (hconv: Convex ℝ K) (hcomp: IsCompact K) (h0: (0: Fin 2 → ℝ) ∈ interior K) :
    IsSymmBody (K ∩ -K) :=
  ⟨hconv.inter hconv.neg, hcomp.inter hcomp.neg,
   by rw [interior_inter]; refine ⟨h0, ?_⟩
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun x hx =>
        show -x ∈ K from hb (by simpa [mem_ball, dist_zero_right] using hx)⟩),
   fun _ ⟨h1, h2⟩ => ⟨h2, by simpa using h1⟩⟩

theorem rhoPos_le (K: Set (Fin 2 → ℝ)) (hconv: Convex ℝ K) (hcomp: IsCompact K)
    (h0: (0: Fin 2 → ℝ) ∈ interior K) (lam: ℝ) (hlam: 1 ≤ lam) :
    rhoPos K lam ≤ rhoPos disk lam := by
  have hKs := isSymmBody_symm hconv hcomp h0
  have hsub: RsetPos K lam ⊆ RsetPos (K ∩ -K) lam := fun _ ⟨hA, hd⟩ =>
    ⟨rset_subset_symm h0 (lt_of_lt_of_le zero_lt_one hlam) hA, hd⟩
  refine (show rhoPos K lam ≤ rhoPos (K ∩ -K) lam from lintegral_mono_set hsub).trans ?_
  rw [rhoPos_disintegration hKs hlam, rhoPos_disintegration isSymmBody_disk hlam]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
      mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun T hT =>
        mul_le_mul_right (elliptic_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4
  · exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
      mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun T hT =>
        mul_le_mul_right (elliptic_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4
  · exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
      mul_le_mul_right (setLIntegral_mono'
        (isOpen_lt continuous_const (by fun_prop)).measurableSet fun T hT =>
          mul_le_mul_right (deSitter_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4

theorem rhoNeg_le (K: Set (Fin 2 → ℝ)) (hconv: Convex ℝ K) (hcomp: IsCompact K)
    (h0: (0: Fin 2 → ℝ) ∈ interior K) (lam: ℝ) (hlam: 1 ≤ lam) :
    rhoNeg K lam ≤ rhoNeg disk lam := by
  have hKs := isSymmBody_symm hconv hcomp h0
  have hsub: RsetNeg K lam ⊆ RsetNeg (K ∩ -K) lam := fun _ ⟨hA, hd⟩ =>
    ⟨rset_subset_symm h0 (lt_of_lt_of_le zero_lt_one hlam) hA, hd⟩
  refine (show rhoNeg K lam ≤ rhoNeg (K ∩ -K) lam from lintegral_mono_set hsub).trans ?_
  rw [rhoNeg_disintegration hKs hlam, rhoNeg_disintegration isSymmBody_disk hlam]
  exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
    mul_le_mul_right (setLIntegral_mono'
      (isOpen_lt continuous_const (by fun_prop)).measurableSet fun T hT =>
        mul_le_mul_right (deSitter_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4

end PlanarAlmostSymmetry

theorem OMA.solution : type_of% @OMA.S_mo_160754.main := by
  intro K hconv hcompact hzero lam hlam
  rw [PlanarAlmostSymmetry.rho_eq_rhoPos_add_rhoNeg K lam,
    PlanarAlmostSymmetry.rho_eq_rhoPos_add_rhoNeg OMA.S_mo_160754.disk lam]
  exact add_le_add (PlanarAlmostSymmetry.rhoPos_le K hconv hcompact hzero lam hlam)
    (PlanarAlmostSymmetry.rhoNeg_le K hconv hcompact hzero lam hlam)
