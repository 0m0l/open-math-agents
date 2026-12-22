import OMAStatements.S_mo_447877

namespace OMA.P_mo_447877

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise
open OMA.S_mo_447877 (densityPrefactor densityDecay)

noncomputable section

/-! Copied from our proofs/mo-501201.lean (1-dim Brunn–Minkowski and Prékopa–Leindler). -/

/-- One-dimensional Brunn–Minkowski inequality for nonempty compact sets. -/
theorem bm1 {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  set a := sSup A
  set b := sInf B
  have ha : a ∈ A := hA.sSup_mem hA0
  have hb : b ∈ B := hB.sInf_mem hB0
  set S := (fun x => x + b) '' A with hSdef
  set T := (fun y => a + y) '' B with hTdef
  have hS : S ⊆ A + B := by rintro _ ⟨x, hx, rfl⟩; exact Set.add_mem_add hx hb
  have hT : T ⊆ A + B := by rintro _ ⟨y, hy, rfl⟩; exact Set.add_mem_add ha hy
  have hTm : MeasurableSet T :=
    (hB.image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hST : S ∩ T ⊆ {a + b} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 : x ≤ a := le_csSup hA.bddAbove hx
    have h2 : b ≤ y := csInf_le hB.bddBelow hy
    simp only [Set.mem_singleton_iff]
    simp only at hxy
    linarith
  have hvS : volume S = volume A := by
    rw [hSdef, Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have hvT : volume T = volume B := by
    rw [hTdef, Set.image_add_left]; exact measure_preimage_add _ _ _
  calc volume A + volume B = volume S + volume T := by rw [hvS, hvT]
    _ = volume (S ∪ T) + volume (S ∩ T) := (measure_union_add_inter S hTm).symm
    _ = volume (S ∪ T) := by rw [measure_mono_null hST (Real.volume_singleton), add_zero]
    _ ≤ volume (A + B) := measure_mono (Set.union_subset hS hT)

/-- Brunn–Minkowski on the line for measurable sets of finite measure, with an arbitrary target
set containing the convex combinations. -/
theorem bm1_meas {A B C : Set ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, t * x + (1 - t) * y ∈ C) :
    ENNReal.ofReal t * volume A + ENNReal.ofReal (1 - t) * volume B ≤ volume C := by
  have step : ∀ K1 K2 : Set ℝ, K1 ⊆ A → K2 ⊆ B → IsCompact K1 → IsCompact K2 →
      K1.Nonempty → K2.Nonempty →
      ENNReal.ofReal t * volume K1 + ENNReal.ofReal (1 - t) * volume K2 ≤ volume C := by
    intro K1 K2 h1 h2 c1 c2 n1 n2
    have hs1 : IsCompact (t • K1) := by
      rw [← Set.image_smul]; exact c1.image (continuous_const_smul t)
    have hs2 : IsCompact ((1 - t) • K2) := by
      rw [← Set.image_smul]; exact c2.image (continuous_const_smul (1 - t))
    have hsub : t • K1 + (1 - t) • K2 ⊆ C := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact hC x (h1 hx) y (h2 hy)
    have hb := bm1 hs1 hs2 (n1.smul_set) (n2.smul_set)
    rw [Measure.addHaar_smul, Measure.addHaar_smul] at hb
    simp only [Module.finrank_self, pow_one] at hb
    rw [abs_of_pos ht0, abs_of_pos (by linarith : (0 : ℝ) < 1 - t)] at hb
    exact hb.trans (measure_mono hsub)
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨b0, hb0⟩ := hB0
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨K1, hK1A, hK1c, hK1⟩ := hA.exists_isCompact_lt_add hAf hε'
  obtain ⟨K2, hK2B, hK2c, hK2⟩ := hB.exists_isCompact_lt_add hBf hε'
  have s := step (K1 ∪ {a0}) (K2 ∪ {b0}) (union_subset hK1A (singleton_subset_iff.mpr ha0))
    (union_subset hK2B (singleton_subset_iff.mpr hb0)) (hK1c.union isCompact_singleton)
    (hK2c.union isCompact_singleton) ⟨a0, Or.inr rfl⟩ ⟨b0, Or.inr rfl⟩
  have m1 : volume K1 ≤ volume (K1 ∪ {a0}) := measure_mono subset_union_left
  have m2 : volume K2 ≤ volume (K2 ∪ {b0}) := measure_mono subset_union_left
  have e1 : volume A ≤ volume (K1 ∪ {a0}) + ε := hK1.le.trans (add_le_add m1 le_rfl)
  have e2 : volume B ≤ volume (K2 ∪ {b0}) + ε := hK2.le.trans (add_le_add m2 le_rfl)
  have hsum : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
    rw [← ENNReal.ofReal_add ht0.le (by linarith), show t + (1 - t) = 1 by ring, ENNReal.ofReal_one]
  calc ENNReal.ofReal t * volume A + ENNReal.ofReal (1 - t) * volume B
      ≤ ENNReal.ofReal t * (volume (K1 ∪ {a0}) + ε)
          + ENNReal.ofReal (1 - t) * (volume (K2 ∪ {b0}) + ε) := by gcongr
    _ = (ENNReal.ofReal t * volume (K1 ∪ {a0}) + ENNReal.ofReal (1 - t) * volume (K2 ∪ {b0}))
          + (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) * ε := by ring
    _ = (ENNReal.ofReal t * volume (K1 ∪ {a0}) + ENNReal.ofReal (1 - t) * volume (K2 ∪ {b0}))
          + ε := by rw [hsum, one_mul]
    _ ≤ volume C + ε := by gcongr

/-- Layer cake for nonnegative functions bounded by one: only levels in `(0, 1)` matter. -/
theorem layer_Ioo {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (φ x) = ∫⁻ c in Ioo 0 1, volume {x | c < φ x} := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hφ0) hφ.aemeasurable]
  have hU : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi zero_lt_one).symm
  have hD : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun c h1 h2 => absurd (h2 : (1 : ℝ) ≤ c) (not_le.mpr h1.2)
  rw [hU, lintegral_union measurableSet_Ici hD]
  have hz : ∫⁻ c in Ici (1 : ℝ), volume {x | c < φ x} = 0 := by
    refine le_antisymm ?_ (by simp)
    calc ∫⁻ c in Ici (1 : ℝ), volume {x | c < φ x} ≤ ∫⁻ _c in Ici (1 : ℝ), (0 : ℝ≥0∞) := by
          refine setLIntegral_mono' measurableSet_Ici fun c hc => ?_
          have : {x | c < φ x} = ∅ := by
            ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hφ1 x).trans hc
          rw [this, measure_empty]
      _ = 0 := by simp
  rw [hz, add_zero]

/-- Prékopa–Leindler on the line, normalized form: functions bounded by `1` with supremum `1`. -/
theorem pl_core {f g h : ℝ → ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ c < 1, ∃ x, c < f x) (hgs : ∀ c < 1, ∃ x, c < g x)
    (hfi : Integrable f) (hgi : Integrable g)
    (H : ∀ x y, f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y)) :
    ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal (f x))
      + ENNReal.ofReal (1 - t) * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [layer_Ioo hf hf0 hf1, layer_Ioo hg hg0 hg1,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0) hh.aemeasurable]
  have mF : Measurable fun c : ℝ => volume {x | c < f x} :=
    Antitone.measurable fun c d hcd => measure_mono fun x hx => lt_of_le_of_lt hcd hx
  have mG : Measurable fun c : ℝ => volume {x | c < g x} :=
    Antitone.measurable fun c d hcd => measure_mono fun x hx => lt_of_le_of_lt hcd hx
  rw [← lintegral_const_mul _ mF, ← lintegral_const_mul _ mG,
    ← lintegral_add_left (mF.const_mul _)]
  calc ∫⁻ c in Ioo 0 1, (ENNReal.ofReal t * volume {x | c < f x}
        + ENNReal.ofReal (1 - t) * volume {x | c < g x})
      ≤ ∫⁻ c in Ioo 0 1, volume {x | c < h x} := by
        refine setLIntegral_mono' measurableSet_Ioo fun c hc => ?_
        have hc0 : 0 < c := hc.1
        obtain ⟨x0, hx0⟩ := hfs c hc.2
        obtain ⟨y0, hy0⟩ := hgs c hc.2
        refine bm1_meas ht0 ht1 (measurableSet_lt measurable_const hf)
          (measurableSet_lt measurable_const hg) ?_ ?_ ⟨x0, hx0⟩ ⟨y0, hy0⟩ ?_
        · exact ne_top_of_le_ne_top (hfi.measure_ge_lt_top hc0).ne
            (measure_mono fun x (hx : c < f x) => (le_of_lt hx : c ≤ f x))
        · exact ne_top_of_le_ne_top (hgi.measure_ge_lt_top hc0).ne
            (measure_mono fun x (hx : c < g x) => (le_of_lt hx : c ≤ g x))
        · intro x hx y hy
          show c < h (t * x + (1 - t) * y)
          have hx' : c < f x := hx
          have hy' : c < g y := hy
          have e : c = c ^ t * c ^ (1 - t) := by
            rw [← Real.rpow_add hc0, show t + (1 - t) = 1 by ring, Real.rpow_one]
          have l1 : c ^ t < f x ^ t := Real.rpow_lt_rpow hc0.le hx' ht0
          have l2 : c ^ (1 - t) < g y ^ (1 - t) := Real.rpow_lt_rpow hc0.le hy' (by linarith)
          have p1 : 0 < c ^ t := Real.rpow_pos_of_pos hc0 _
          have p2 : 0 < c ^ (1 - t) := Real.rpow_pos_of_pos hc0 _
          calc c = c ^ t * c ^ (1 - t) := e
            _ < f x ^ t * g y ^ (1 - t) := mul_lt_mul'' l1 l2 p1.le p2.le
            _ ≤ h (t * x + (1 - t) * y) := H x y
    _ ≤ ∫⁻ c in Ioi 0, volume {x | c < h x} := lintegral_mono_set Ioo_subset_Ioi_self

/-- Prékopa–Leindler inequality on the line (bounded functions). -/
theorem prekopa_leindler {f g h : ℝ → ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g))
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (H : ∀ x y, f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y)) :
    (∫ x, f x) ^ t * (∫ x, g x) ^ (1 - t) ≤ ∫ x, h x := by
  have hI : 0 ≤ ∫ x, h x := integral_nonneg hh0
  set Mf := sSup (range f) with hMf
  set Mg := sSup (range g) with hMg
  have fle : ∀ x, f x ≤ Mf := fun x => le_csSup hfb ⟨x, rfl⟩
  have gle : ∀ x, g x ≤ Mg := fun x => le_csSup hgb ⟨x, rfl⟩
  have Mf0 : 0 ≤ Mf := (hf0 0).trans (fle 0)
  have Mg0 : 0 ≤ Mg := (hg0 0).trans (gle 0)
  rcases Mf0.eq_or_lt with hMf0 | hMf0
  · have : ∫ x, f x = 0 := by
      have : f = fun _ => 0 := funext fun x => le_antisymm (hMf0 ▸ fle x) (hf0 x)
      rw [this, integral_zero]
    rw [this, Real.zero_rpow ht0.ne', zero_mul]; exact hI
  rcases Mg0.eq_or_lt with hMg0 | hMg0
  · have : ∫ x, g x = 0 := by
      have : g = fun _ => 0 := funext fun x => le_antisymm (hMg0 ▸ gle x) (hg0 x)
      rw [this, integral_zero]
    rw [this, Real.zero_rpow (by linarith : (1 - t) ≠ 0), mul_zero]; exact hI
  set D := Mf ^ t * Mg ^ (1 - t) with hD
  have hD0 : 0 < D := mul_pos (Real.rpow_pos_of_pos hMf0 _) (Real.rpow_pos_of_pos hMg0 _)
  have hf'0 : ∀ x, 0 ≤ (f x / Mf) := fun x => div_nonneg (hf0 x) hMf0.le
  have hg'0 : ∀ x, 0 ≤ (g x / Mg) := fun x => div_nonneg (hg0 x) hMg0.le
  have hh'0 : ∀ x, 0 ≤ (h x / D) := fun x => div_nonneg (hh0 x) hD0.le
  have hf'1 : ∀ x, (f x / Mf) ≤ 1 := fun x => (div_le_one hMf0).mpr (fle x)
  have hg'1 : ∀ x, (g x / Mg) ≤ 1 := fun x => (div_le_one hMg0).mpr (gle x)
  have hf's : ∀ c < 1, ∃ x, c < (f x / Mf) := by
    intro c hc
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
      (show c * Mf < Mf by nlinarith)
    exact ⟨x, (lt_div_iff₀ hMf0).mpr hx⟩
  have hg's : ∀ c < 1, ∃ x, c < (g x / Mg) := by
    intro c hc
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g)
      (show c * Mg < Mg by nlinarith)
    exact ⟨x, (lt_div_iff₀ hMg0).mpr hx⟩
  have H' : ∀ x y, (f x / Mf) ^ t * (g y / Mg) ^ (1 - t) ≤ (h (t * x + (1 - t) * y) / D) := by
    intro x y
    rw [Real.div_rpow (hf0 x) hMf0.le, Real.div_rpow (hg0 y) hMg0.le, div_mul_div_comm,
      div_le_div_iff_of_pos_right hD0]
    exact H x y
  have core := pl_core ht0 ht1 (hf.div_const Mf) (hg.div_const Mg) (hh.div_const D) hf'0 hg'0
    hh'0 hf'1 hg'1 hf's hg's (hfi.div_const Mf) (hgi.div_const Mg) H'
  rw [← ofReal_integral_eq_lintegral_ofReal (hfi.div_const Mf) (ae_of_all _ hf'0),
    ← ofReal_integral_eq_lintegral_ofReal (hgi.div_const Mg) (ae_of_all _ hg'0),
    ← ofReal_integral_eq_lintegral_ofReal (hhi.div_const D) (ae_of_all _ hh'0),
    ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg ht0.le (integral_nonneg hf'0))
      (mul_nonneg (by linarith) (integral_nonneg hg'0))] at core
  have core' := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hh'0)).mp core
  have iF : ∫ x, (f x / Mf) = (∫ x, f x) / Mf := integral_div Mf f
  have iG : ∫ x, (g x / Mg) = (∫ x, g x) / Mg := integral_div Mg g
  have iH : ∫ x, (h x / D) = (∫ x, h x) / D := integral_div D h
  rw [iF, iG, iH] at core'
  have iF0 : 0 ≤ (∫ x, f x) / Mf := div_nonneg (integral_nonneg hf0) hMf0.le
  have iG0 : 0 ≤ (∫ x, g x) / Mg := div_nonneg (integral_nonneg hg0) hMg0.le
  have amgm : ((∫ x, f x) / Mf) ^ t * ((∫ x, g x) / Mg) ^ (1 - t)
      ≤ t * ((∫ x, f x) / Mf) + (1 - t) * ((∫ x, g x) / Mg) :=
    Real.geom_mean_le_arith_mean2_weighted ht0.le (by linarith) iF0 iG0 (by ring)
  have key : ((∫ x, f x) / Mf) ^ t * ((∫ x, g x) / Mg) ^ (1 - t) ≤ (∫ x, h x) / D :=
    amgm.trans core'
  rw [Real.div_rpow (integral_nonneg hf0) hMf0.le, Real.div_rpow (integral_nonneg hg0) hMg0.le,
    div_mul_div_comm, div_le_div_iff_of_pos_right hD0] at key
  exact key


/-! ## Prékopa–Leindler on the line for arbitrary measurable `ℝ≥0∞`-valued functions -/

/-- Truncation used to pass from bounded to general functions. -/
def trunc (k : ℕ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  (Icc (-(k : ℝ)) k).indicator (fun x => min (φ x) k) x

lemma trunc_le (k : ℕ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : trunc k φ x ≤ k := by
  unfold trunc
  by_cases hx : x ∈ Icc (-(k : ℝ)) k
  · rw [indicator_of_mem hx]; exact min_le_right _ _
  · rw [indicator_of_notMem hx]; exact zero_le

lemma trunc_le_self (k : ℕ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : trunc k φ x ≤ φ x := by
  unfold trunc
  by_cases hx : x ∈ Icc (-(k : ℝ)) k
  · rw [indicator_of_mem hx]; exact min_le_left _ _
  · rw [indicator_of_notMem hx]; exact zero_le

lemma trunc_ne_top (k : ℕ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : trunc k φ x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (trunc_le k φ x)

lemma trunc_meas (k : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (trunc k φ) :=
  (hφ.min measurable_const).indicator measurableSet_Icc

lemma trunc_lint_lt (k : ℕ) (φ : ℝ → ℝ≥0∞) : ∫⁻ x, trunc k φ x < ⊤ := by
  have : ∫⁻ x, trunc k φ x ≤ ∫⁻ x, (Icc (-(k : ℝ)) k).indicator (fun _ => (k : ℝ≥0∞)) x := by
    refine lintegral_mono fun x => ?_
    unfold trunc
    by_cases hx : x ∈ Icc (-(k : ℝ)) k
    · rw [indicator_of_mem hx, indicator_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  refine lt_of_le_of_lt this ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) ENNReal.ofReal_lt_top

lemma trunc_mono {φ : ℝ → ℝ≥0∞} (x : ℝ) : Monotone fun k : ℕ => trunc k φ x := by
  intro k l hkl
  show trunc k φ x ≤ trunc l φ x
  unfold trunc
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  by_cases hx : x ∈ Icc (-(k : ℝ)) k
  · have hx' : x ∈ Icc (-(l : ℝ)) l := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [indicator_of_mem hx, indicator_of_mem hx']
    exact min_le_min le_rfl (by exact_mod_cast hkl)
  · rw [indicator_of_notMem hx]; exact zero_le

lemma trunc_iSup (φ : ℝ → ℝ≥0∞) (x : ℝ) : ⨆ k : ℕ, trunc k φ x = φ x := by
  refine le_antisymm (iSup_le fun k => trunc_le_self k φ x) ?_
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨k0, hk0⟩ := exists_nat_ge |x|
  obtain ⟨k1, hk1⟩ := exists_nat_ge (r : ℝ)
  have hx : x ∈ Icc (-((max k0 k1 : ℕ) : ℝ)) (max k0 k1 : ℕ) := by
    have : |x| ≤ ((max k0 k1 : ℕ) : ℝ) := hk0.trans (by exact_mod_cast le_max_left k0 k1)
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hrk : (r : ℝ≥0∞) ≤ ((max k0 k1 : ℕ) : ℝ≥0∞) := by
    have h : (r : ℝ) ≤ ((max k0 k1 : ℕ) : ℝ) := hk1.trans (by exact_mod_cast le_max_right k0 k1)
    have h2 : r ≤ ((max k0 k1 : ℕ) : ℝ≥0) := by exact_mod_cast h
    exact_mod_cast h2
  calc (r : ℝ≥0∞) ≤ min (φ x) ((max k0 k1 : ℕ) : ℝ≥0∞) := le_min hr.le hrk
    _ = trunc (max k0 k1) φ x := by unfold trunc; rw [indicator_of_mem hx]
    _ ≤ ⨆ k : ℕ, trunc k φ x := le_iSup (fun k : ℕ => trunc k φ x) (max k0 k1)

lemma lint_eq_iSup_trunc {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x = ⨆ k : ℕ, ∫⁻ x, trunc k φ x := by
  rw [← lintegral_iSup (fun k => trunc_meas k hφ) (fun k l hkl x => trunc_mono x hkl)]
  simp_rw [trunc_iSup]

lemma ennrpow_iSup {s : ℝ} (hs : 0 < s) (a : ℕ → ℝ≥0∞) : (⨆ k, a k) ^ s = ⨆ k, a k ^ s :=
  Monotone.map_iSup_of_continuousAt (ENNReal.continuous_rpow_const.continuousAt)
    (ENNReal.monotone_rpow_of_nonneg hs.le) (by simp [ENNReal.zero_rpow_of_pos hs])

/-- Prékopa–Leindler on the line in `lintegral` form, for arbitrary measurable functions. -/
theorem pl_enn {φ ψ χ : ℝ → ℝ≥0∞} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hφ : Measurable φ) (hψ : Measurable ψ) (hχ : Measurable χ)
    (H : ∀ x y, φ x ^ t * ψ y ^ (1 - t) ≤ χ (t * x + (1 - t) * y)) :
    (∫⁻ x, φ x) ^ t * (∫⁻ x, ψ x) ^ (1 - t) ≤ ∫⁻ x, χ x := by
  have ht1' : 0 < 1 - t := by linarith
  have step : ∀ k : ℕ, (∫⁻ x, trunc k φ x) ^ t * (∫⁻ x, trunc k ψ x) ^ (1 - t) ≤ ∫⁻ x, χ x := by
    intro k
    have Hk : ∀ x y, trunc k φ x ^ t * trunc k ψ y ^ (1 - t) ≤
        trunc k χ (t * x + (1 - t) * y) := by
      intro x y
      unfold trunc
      by_cases hx : x ∈ Icc (-(k : ℝ)) k
      · by_cases hy : y ∈ Icc (-(k : ℝ)) k
        · have hz : t * x + (1 - t) * y ∈ Icc (-(k : ℝ)) k := by
            constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
          rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
          refine le_min ?_ ?_
          · calc min (φ x) k ^ t * min (ψ y) k ^ (1 - t) ≤ φ x ^ t * ψ y ^ (1 - t) :=
                  mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ht0.le)
                    (ENNReal.rpow_le_rpow (min_le_left _ _) ht1'.le)
              _ ≤ _ := H x y
          · calc min (φ x) k ^ t * min (ψ y) k ^ (1 - t)
                  ≤ (k : ℝ≥0∞) ^ t * (k : ℝ≥0∞) ^ (1 - t) :=
                  mul_le_mul' (ENNReal.rpow_le_rpow (min_le_right _ _) ht0.le)
                    (ENNReal.rpow_le_rpow (min_le_right _ _) ht1'.le)
              _ ≤ k := by
                  rcases Nat.eq_zero_or_pos k with hk | hk
                  · subst hk; simp [ENNReal.zero_rpow_of_pos ht0]
                  · rw [← ENNReal.rpow_add _ _ (by exact_mod_cast hk.ne')
                      (ENNReal.natCast_ne_top k)]
                    simp
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht1', mul_zero]; exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ht0, zero_mul]; exact zero_le
    have mf := (trunc_meas k hφ).ennreal_toReal
    have mg := (trunc_meas k hψ).ennreal_toReal
    have mh := (trunc_meas k hχ).ennreal_toReal
    have bd : ∀ (φ₁ : ℝ → ℝ≥0∞), BddAbove (range fun x => (trunc k φ₁ x).toReal) := by
      intro φ₁
      refine ⟨k, ?_⟩
      rintro _ ⟨x, rfl⟩
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (trunc_le k φ₁ x)
      simpa using this
    have ig : ∀ (φ₁ : ℝ → ℝ≥0∞), Measurable φ₁ → Integrable fun x => (trunc k φ₁ x).toReal := by
      intro φ₁ hφ₁
      exact integrable_toReal_of_lintegral_ne_top (trunc_meas k hφ₁).aemeasurable
        (trunc_lint_lt k φ₁).ne
    have Hr : ∀ x y, (trunc k φ x).toReal ^ t * (trunc k ψ y).toReal ^ (1 - t) ≤
        (trunc k χ (t * x + (1 - t) * y)).toReal := by
      intro x y
      rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (trunc_ne_top k χ _) (Hk x y)
    have pl := prekopa_leindler ht0 ht1 mf mg mh (fun x => ENNReal.toReal_nonneg)
      (fun x => ENNReal.toReal_nonneg) (fun x => ENNReal.toReal_nonneg) (bd φ) (bd ψ)
      (ig φ hφ) (ig ψ hψ) (ig χ hχ) Hr
    rw [integral_toReal (trunc_meas k hφ).aemeasurable
        (ae_of_all _ fun x => (trunc_ne_top k φ x).lt_top),
      integral_toReal (trunc_meas k hψ).aemeasurable
        (ae_of_all _ fun x => (trunc_ne_top k ψ x).lt_top),
      integral_toReal (trunc_meas k hχ).aemeasurable
        (ae_of_all _ fun x => (trunc_ne_top k χ x).lt_top)] at pl
    have hA := (trunc_lint_lt k φ).ne
    have hB := (trunc_lint_lt k ψ).ne
    have hC := (trunc_lint_lt k χ).ne
    have hAB : (∫⁻ x, trunc k φ x) ^ t * (∫⁻ x, trunc k ψ x) ^ (1 - t) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht0.le hA)
        (ENNReal.rpow_ne_top_of_nonneg ht1'.le hB)
    calc (∫⁻ x, trunc k φ x) ^ t * (∫⁻ x, trunc k ψ x) ^ (1 - t) ≤ ∫⁻ x, trunc k χ x := by
          rw [← ENNReal.toReal_le_toReal hAB hC, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
            ← ENNReal.toReal_rpow]
          exact pl
      _ ≤ ∫⁻ x, χ x := lintegral_mono fun x => trunc_le_self k χ x
  have hmono : ∀ (φ₁ : ℝ → ℝ≥0∞), Monotone fun k : ℕ => ∫⁻ x, trunc k φ₁ x :=
    fun φ₁ k l hkl => lintegral_mono fun x => trunc_mono x hkl
  rw [lint_eq_iSup_trunc hφ, lint_eq_iSup_trunc hψ, ennrpow_iSup ht0, ennrpow_iSup ht1',
    ENNReal.iSup_mul]
  refine iSup_le fun k => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun l => ?_
  calc (∫⁻ x, trunc k φ x) ^ t * (∫⁻ x, trunc l ψ x) ^ (1 - t)
      ≤ (∫⁻ x, trunc (max k l) φ x) ^ t * (∫⁻ x, trunc (max k l) ψ x) ^ (1 - t) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (hmono φ (le_max_left k l)) ht0.le)
          (ENNReal.rpow_le_rpow (hmono ψ (le_max_right k l)) ht1'.le)
    _ ≤ _ := step (max k l)

/-! ## Prékopa–Leindler in `Fin n → ℝ` and log-concave marginals -/

lemma symm_eq_cons {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

lemma cons_comb {n : ℕ} (t x y : ℝ) (a b : Fin n → ℝ) :
    (Fin.cons (t * x + (1 - t) * y) (t • a + (1 - t) • b) : Fin (n + 1) → ℝ)
      = t • (Fin.cons x a : Fin (n + 1) → ℝ) + (1 - t) • (Fin.cons y b : Fin (n + 1) → ℝ) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp

lemma meas_cons {n : ℕ} :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  have := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
  convert this using 1
  funext p; rw [symm_eq_cons]

lemma meas_cons_r {n : ℕ} (r : ℝ) :
    Measurable (fun z : Fin n → ℝ => (Fin.cons r z : Fin (n + 1) → ℝ)) :=
  meas_cons.comp (measurable_const.prodMk measurable_id)

lemma lint_cons {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x = ∫⁻ r, ∫⁻ z, φ (Fin.cons r z) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have h1 := (hmp.symm _).lintegral_comp hφ
  rw [← h1, lintegral_prod (fun p => φ
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p))
    (hφ.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable).aemeasurable]
  simp_rw [symm_eq_cons]

/-- Prékopa–Leindler in `Fin n → ℝ` (lintegral form), by induction on `n`. -/
theorem pl_n : ∀ (n : ℕ) {φ ψ χ : (Fin n → ℝ) → ℝ≥0∞} {t : ℝ}, 0 < t → t < 1 →
    Measurable φ → Measurable ψ → Measurable χ →
    (∀ x y, φ x ^ t * ψ y ^ (1 - t) ≤ χ (t • x + (1 - t) • y)) →
    (∫⁻ x, φ x) ^ t * (∫⁻ x, ψ x) ^ (1 - t) ≤ ∫⁻ x, χ x := by
  intro n
  induction n with
  | zero =>
    intro φ ψ χ t ht0 ht1 _ _ _ H
    have e : ∀ (g : (Fin 0 → ℝ) → ℝ≥0∞), ∫⁻ x, g x = g default := by
      intro g
      rw [lintegral_unique, volume_pi, Measure.pi_univ]
      simp
      exact congrArg g (Subsingleton.elim _ _)
    rw [e φ, e ψ, e χ]
    have h := H default default
    rwa [Subsingleton.elim (t • (default : Fin 0 → ℝ) + (1 - t) • default) default] at h
  | succ n ih =>
    intro φ ψ χ t ht0 ht1 hφ hψ hχ H
    have ms : ∀ {Φ : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable Φ →
        Measurable fun r => ∫⁻ z, Φ (Fin.cons r z) := fun hΦ =>
      (hΦ.comp meas_cons).lintegral_prod_right'
    rw [lint_cons hφ, lint_cons hψ, lint_cons hχ]
    refine pl_enn ht0 ht1 (ms hφ) (ms hψ) (ms hχ) fun r r' => ?_
    refine ih ht0 ht1 (hφ.comp (meas_cons_r r)) (hψ.comp (meas_cons_r r'))
      (hχ.comp (meas_cons_r _)) fun z z' => ?_
    rw [cons_comb]
    exact H _ _

/-- Log-concavity for `ℝ≥0∞`-valued functions on `Fin m → ℝ`. -/
def LCE {m : ℕ} (Φ : (Fin m → ℝ) → ℝ≥0∞) : Prop :=
  ∀ x y (t : ℝ), 0 < t → t < 1 → Φ x ^ t * Φ y ^ (1 - t) ≤ Φ (t • x + (1 - t) • y)

/-- The first marginal of a log-concave function is log-concave. -/
theorem marg_lc {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) (hlc : LCE Φ)
    {s s' t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∫⁻ z, Φ (Fin.cons s z)) ^ t * (∫⁻ z, Φ (Fin.cons s' z)) ^ (1 - t) ≤
      ∫⁻ z, Φ (Fin.cons (t * s + (1 - t) * s') z) := by
  refine pl_n n ht0 ht1 (hΦ.comp (meas_cons_r s)) (hΦ.comp (meas_cons_r s'))
    (hΦ.comp (meas_cons_r _)) fun z z' => ?_
  rw [cons_comb]
  exact hlc _ _ t ht0 ht1

lemma lint_smul {n : ℕ} {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) {μ : ℝ} (hμ : 0 < μ) :
    ∫⁻ z, F (μ • z) = ENNReal.ofReal ((μ ^ n)⁻¹) * ∫⁻ z, F z := by
  rw [← lintegral_map hF (measurable_const_smul μ), Measure.map_addHaar_smul volume hμ.ne',
    lintegral_smul_measure, Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hμ n))]
  rfl

/-! ## Coordinates adapted to a direction -/

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma exists_basis {n : ℕ} {θ : E (n + 1)} (hθ : ‖θ‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1)), b 0 = θ := by
  have hv : Orthonormal ℝ (Set.domRestrict ({0} : Set (Fin (n + 1))) fun _ => θ) :=
    ⟨fun _ => hθ, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

/-- The coordinate map `Fin (n+1) → ℝ → E (n+1)` attached to an orthonormal basis. -/
def crd {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) (x : Fin (n + 1) → ℝ) :
    E (n + 1) :=
  b.repr.symm (WithLp.toLp 2 x)

lemma crd_mp {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) :
    MeasurePreserving (crd b) :=
  b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (n + 1)))

lemma crd_lin {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) (μ ν : ℝ)
    (x y : Fin (n + 1) → ℝ) : crd b (μ • x + ν • y) = μ • crd b x + ν • crd b y := by
  simp [crd]

lemma inner_crd {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1)))
    (x : Fin (n + 1) → ℝ) : inner ℝ (b 0) (crd b x) = x 0 := by
  rw [← OrthonormalBasis.repr_apply_apply]
  simp [crd]

lemma crd_surj {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) (w : E (n + 1)) :
    crd b (WithLp.ofLp (b.repr w)) = w := by
  simp [crd]

lemma lint_crd {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1)))
    {Φ : E (n + 1) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x = ∫⁻ r, ∫⁻ z, Φ (crd b (Fin.cons r z)) := by
  rw [← (crd_mp b).lintegral_comp hΦ, lint_cons (φ := fun x => Φ (crd b x)) (hΦ.comp (crd_mp b).measurable)]

/-- The marginal of `f` along the direction `b 0`. -/
def marg {n : ℕ} (f : E (n + 1) → ℝ) (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1)))
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (f (crd b (Fin.cons s z)))

lemma marg_meas {n : ℕ} {f : E (n + 1) → ℝ} (hf : Measurable f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) : Measurable (marg f b) :=
  ((hf.comp ((crd_mp b).measurable.comp meas_cons)).ennreal_ofReal).lintegral_prod_right'

lemma marg_moment {n : ℕ} {f : E (n + 1) → ℝ} (hf : Measurable f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s, φ s * marg f b s = ∫⁻ x, φ (inner ℝ (b 0) x) * ENNReal.ofReal (f x) := by
  have hm : Measurable fun x : E (n + 1) => φ (inner ℝ (b 0) x) * ENNReal.ofReal (f x) :=
    (hφ.comp (measurable_const.inner measurable_id)).mul hf.ennreal_ofReal
  rw [lint_crd b hm]
  congr 1; funext s
  have hz : Measurable fun z : Fin n → ℝ => ENNReal.ofReal (f (crd b (Fin.cons s z))) :=
    (hf.comp ((crd_mp b).measurable.comp (meas_cons_r s))).ennreal_ofReal
  rw [marg, ← lintegral_const_mul (φ s) hz]
  congr 1; funext z
  rw [inner_crd]
  simp

lemma marg_logconcave {n : ℕ} {f : E (n + 1) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hlc : ∀ x y : E (n + 1), ∀ t : ℝ, 0 < t → t < 1 →
      (f x) ^ t * (f y) ^ (1 - t) ≤ f (t • x + (1 - t) • y))
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) {s s' t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    marg f b s ^ t * marg f b s' ^ (1 - t) ≤ marg f b (t * s + (1 - t) * s') := by
  refine marg_lc (Φ := fun x => ENNReal.ofReal (f (crd b x)))
    ((hf.comp (crd_mp b).measurable).ennreal_ofReal) ?_ ht0 ht1
  intro x y t' h0 h1
  simp only
  rw [ENNReal.ofReal_rpow_of_nonneg (hf0 _) h0.le,
    ENNReal.ofReal_rpow_of_nonneg (hf0 _) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 _) _), crd_lin]
  exact ENNReal.ofReal_le_ofReal (hlc _ _ t' h0 h1)

/-- The marginal transforms correctly under `x ↦ μ • x + w`. -/
lemma marg_affine {n : ℕ} {f : E (n + 1) → ℝ} (hf : Measurable f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) {μ : ℝ} (hμ : 0 < μ) (w : E (n + 1))
    (s : ℝ) :
    ∫⁻ z, ENNReal.ofReal (f (μ • crd b (Fin.cons s z) + w)) =
      ENNReal.ofReal ((μ ^ n)⁻¹) * marg f b (μ * s + inner ℝ (b 0) w) := by
  set w₀ : Fin (n + 1) → ℝ := WithLp.ofLp (b.repr w) with hw₀
  have hw0 : w₀ 0 = inner ℝ (b 0) w := by
    rw [hw₀, ← OrthonormalBasis.repr_apply_apply]
  have key : ∀ z : Fin n → ℝ, μ • crd b (Fin.cons s z) + w =
      crd b (Fin.cons (μ * s + w₀ 0) (μ • z + Fin.tail w₀)) := by
    intro z
    have e1 : (Fin.cons (μ * s + w₀ 0) (μ • z + Fin.tail w₀) : Fin (n + 1) → ℝ) =
        μ • (Fin.cons s z : Fin (n + 1) → ℝ) + (1 : ℝ) • w₀ := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [Fin.tail]
    rw [e1, crd_lin, one_smul, hw₀, crd_surj]
  simp_rw [key]
  rw [← hw0]
  set F : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (f (crd b (Fin.cons (μ * s + w₀ 0) y)))
    with hF
  have hFm : Measurable F := (hf.comp ((crd_mp b).measurable.comp (meas_cons_r _))).ennreal_ofReal
  change ∫⁻ z, F (μ • z + Fin.tail w₀) = _
  rw [lint_smul (F := fun y => F (y + Fin.tail w₀)) (hFm.comp (measurable_add_const _)) hμ,
    lintegral_add_right_eq_self F (Fin.tail w₀)]
  rfl

/-! ## Isotropic log-concave densities and their one-dimensional marginals -/

/-- The hypotheses of the statement (copied shape). -/
def IsoLC {d : ℕ} (f : E d → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
  (∀ i : Fin d, Integrable (fun x => x i * f x) ∧ (∫ x, x i * f x) = 0) ∧
  (∀ i j : Fin d, Integrable (fun x => x i * x j * f x) ∧
    (∫ x, x i * x j * f x) = if i = j then 1 else 0) ∧
  (∀ x y : E d, ∀ t : ℝ, 0 < t → t < 1 →
    (f x) ^ t * (f y) ^ (1 - t) ≤ f (t • x + (1 - t) • y))

lemma inner_sum {d : ℕ} (θ x : E d) : inner ℝ θ x = ∑ i, θ i * x i := by
  simp [PiLp.inner_apply, mul_comm]

lemma mom1 {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) (θ : E d) :
    Integrable (fun x => inner ℝ θ x * f x) ∧ ∫ x, inner ℝ θ x * f x = 0 := by
  have e : (fun x => inner ℝ θ x * f x) = fun x => ∑ i, θ i * (x i * f x) := by
    funext x; rw [inner_sum, Finset.sum_mul]; congr 1; funext i; ring
  have hi : ∀ i, Integrable fun x : E d => θ i * (x i * f x) :=
    fun i => (hf.2.2.2.2.1 i).1.const_mul (θ i)
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, (hf.2.2.2.2.1 i).2, mul_zero]

lemma mom2 {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) (θ : E d) :
    Integrable (fun x => (inner ℝ θ x) ^ 2 * f x) ∧
      ∫ x, (inner ℝ θ x) ^ 2 * f x = ‖θ‖ ^ 2 := by
  have e : (fun x => (inner ℝ θ x) ^ 2 * f x) =
      fun x => ∑ i, ∑ j, (θ i * θ j) * (x i * x j * f x) := by
    funext x
    rw [inner_sum, sq, Finset.sum_mul_sum, Finset.sum_mul]
    congr 1; funext i; rw [Finset.sum_mul]; congr 1; funext j; ring
  have hi : ∀ i j, Integrable fun x : E d => (θ i * θ j) * (x i * x j * f x) :=
    fun i j => (hf.2.2.2.2.2.1 i j).1.const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have h2 : ∀ i, ∫ x, ∑ j, (θ i * θ j) * (x i * x j * f x) = θ i ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_const_mul, (hf.2.2.2.2.2.1 _ _).2]
    simp [sq]
  simp_rw [h2]
  rw [EuclideanSpace.real_norm_sq_eq]

lemma momn {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) :
    Integrable (fun x => ‖x‖ ^ 2 * f x) ∧ ∫ x, ‖x‖ ^ 2 * f x = d := by
  have e : (fun x : E d => ‖x‖ ^ 2 * f x) = fun x => ∑ i, (x i * x i * f x) := by
    funext x; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]; congr 1; funext i; ring
  have hi : ∀ i, Integrable fun x : E d => x i * x i * f x := fun i => (hf.2.2.2.2.2.1 i i).1
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [(hf.2.2.2.2.2.1 _ _).2]
  simp

/-- Log-concavity on the line. -/
def LC1 (g : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, 0 < t → t < 1 → g x ^ t * g y ^ (1 - t) ≤ g (t * x + (1 - t) * y)

/-- Isotropic log-concave densities on the line. -/
structure Iso1 (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  lc : LC1 g
  int0 : Integrable g
  mass : ∫ x, g x = 1
  int1 : Integrable fun x => x * g x
  mean : ∫ x, x * g x = 0
  int2 : Integrable fun x => x ^ 2 * g x
  var : ∫ x, x ^ 2 * g x = 1

lemma lce1_finite {g : ℝ → ℝ≥0∞}
    (hlc : ∀ x y t : ℝ, 0 < t → t < 1 → g x ^ t * g y ^ (1 - t) ≤ g (t * x + (1 - t) * y))
    (hint : ∫⁻ x, g x ≠ ⊤) (hpos : ∫⁻ x, g x ≠ 0) (x0 : ℝ) : g x0 ≠ ⊤ := by
  intro htop
  obtain ⟨x1, hx1, hgx1⟩ : ∃ x1, x1 ≠ x0 ∧ g x1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpos
    have hae : g =ᵐ[volume] 0 := by
      have hnull : volume ({x0} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      exact hcon x hx
    rw [lintegral_congr_ae hae]; simp
  have key : ∀ t : ℝ, 0 < t → t < 1 → g (t * x0 + (1 - t) * x1) = ⊤ := by
    intro t ht0 ht1
    have h := hlc x0 x1 t ht0 ht1
    have hne : g x1 ^ (1 - t) ≠ 0 := by
      intro h0
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hgx1 h1
      · linarith
    rw [htop, ENNReal.top_rpow_of_pos ht0, ENNReal.top_mul hne] at h
    exact top_le_iff.mp h
  have hseg : ∀ y ∈ Ioo (min x0 x1) (max x0 x1), g y = ⊤ := by
    intro y hy
    have hne : x0 - x1 ≠ 0 := sub_ne_zero.mpr hx1.symm
    set t := (y - x1) / (x0 - x1) with ht
    have hyt : t * x0 + (1 - t) * x1 = y := by
      rw [ht]; field_simp; ring
    rcases lt_or_gt_of_ne hx1 with h | h
    · rw [min_eq_right h.le, max_eq_left h.le] at hy
      have ht0 : 0 < t := div_pos (by linarith [hy.1]) (by linarith)
      have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith [hy.2]
      rw [← hyt]; exact key t ht0 ht1
    · rw [min_eq_left h.le, max_eq_right h.le] at hy
      have ht0 : 0 < t := div_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith)
      have ht1 : t < 1 := by rw [ht, div_lt_one_of_neg (by linarith)]; linarith [hy.1]
      rw [← hyt]; exact key t ht0 ht1
  apply hint
  have hlt : min x0 x1 < max x0 x1 := min_lt_max.mpr hx1.symm
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ y in Ioo (min x0 x1) (max x0 x1), ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    _ = ∫⁻ y in Ioo (min x0 x1) (max x0 x1), g y :=
        setLIntegral_congr_fun measurableSet_Ioo (fun y hy => (hseg y hy).symm)
    _ ≤ ∫⁻ y, g y := setLIntegral_le_lintegral _ _

/-- The real marginal density. -/
def gm {n : ℕ} (f : E (n + 1) → ℝ) (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) (s : ℝ) :
    ℝ :=
  (marg f b s).toReal

lemma marg_mass {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) : ∫⁻ s, marg f b s = 1 := by
  have h := marg_moment hf.1 b (φ := fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (ae_of_all _ hf.2.1), hf.2.2.2.1,
    ENNReal.ofReal_one]

lemma marg_fin {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) (s : ℝ) : marg f b s ≠ ⊤ :=
  lce1_finite (fun x y t h0 h1 => marg_logconcave hf.1 hf.2.1 hf.2.2.2.2.2.2 b h0 h1)
    (by rw [marg_mass hf b]; exact ENNReal.one_ne_top)
    (by rw [marg_mass hf b]; exact one_ne_zero) s

lemma ofReal_gm {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) (s : ℝ) :
    ENNReal.ofReal (gm f b s) = marg f b s :=
  ENNReal.ofReal_toReal (marg_fin hf b s)

lemma gm_transfer {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫⁻ s, ENNReal.ofReal (ψ s * gm f b s) =
      ∫⁻ x, ENNReal.ofReal (ψ (inner ℝ (b 0) x) * f x) := by
  have e : ∀ s, ENNReal.ofReal (ψ s * gm f b s) = ENNReal.ofReal (ψ s) * marg f b s := fun s => by
    rw [ENNReal.ofReal_mul' (show 0 ≤ gm f b s from ENNReal.toReal_nonneg), ofReal_gm hf b s]
  simp_rw [e]
  rw [marg_moment hf.1 b (φ := fun s => ENNReal.ofReal (ψ s)) hψ.ennreal_ofReal]
  congr 1; funext x; rw [ENNReal.ofReal_mul' (hf.2.1 x)]

theorem marg_iso {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1))) : Iso1 (gm f b) := by
  have hθ : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hm : Measurable (gm f b) := (marg_meas hf.1 b).ennreal_toReal
  have h0 : ∀ s, 0 ≤ gm f b s := fun s => ENNReal.toReal_nonneg
  have hmass := marg_mass hf b
  have hint0 : Integrable (gm f b) :=
    integrable_toReal_of_lintegral_ne_top (marg_meas hf.1 b).aemeasurable
      (by rw [hmass]; exact ENNReal.one_ne_top)
  have hI2 : ∫⁻ s, ENNReal.ofReal (s ^ 2 * gm f b s) = 1 := by
    rw [gm_transfer hf b (ψ := fun s => s ^ 2) (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (mom2 hf (b 0)).1
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf.2.1 x)),
      (mom2 hf (b 0)).2, hθ]
    simp
  have hint2 : Integrable fun s => s ^ 2 * gm f b s := by
    refine ⟨(by fun_prop : Measurable fun s : ℝ => s ^ 2).mul hm |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => mul_nonneg (sq_nonneg s) (h0 s)), hI2]
    exact ENNReal.one_lt_top
  have hint1 : Integrable fun s => s * gm f b s := by
    refine Integrable.mono' (hint2.add hint0) ((measurable_id.mul hm).aestronglyMeasurable)
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 s)]
    have : |s| ≤ s ^ 2 + 1 := by
      rcases le_total |s| 1 with h | h
      · nlinarith [sq_nonneg s]
      · nlinarith [sq_abs s, abs_nonneg s]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right this (h0 s)]
  refine ⟨hm, h0, ?_, hint0, ?_, hint1, ?_, hint2, ?_⟩
  · intro x y t ht0 ht1
    have h := marg_logconcave hf.1 hf.2.1 hf.2.2.2.2.2.2 b (s := x) (s' := y) ht0 ht1
    rw [← ofReal_gm hf b, ← ofReal_gm hf b, ← ofReal_gm hf b,
      ENNReal.ofReal_rpow_of_nonneg (h0 _) ht0.le,
      ENNReal.ofReal_rpow_of_nonneg (h0 _) (by linarith),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (h0 _) _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (h0 _)).mp h
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
    simp_rw [ofReal_gm hf b]
    rw [hmass]; simp
  · have hG := mom1 hf (b 0)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint1,
      gm_transfer hf b (ψ := fun s => s) measurable_id]
    have e2 : ∫⁻ s, ENNReal.ofReal (-(s * gm f b s)) =
        ∫⁻ x, ENNReal.ofReal (-(inner ℝ (b 0) x * f x)) := by
      simp_rw [← neg_mul]
      exact gm_transfer hf b (ψ := fun s => -s) measurable_neg
    rw [e2, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hG.1, hG.2]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => mul_nonneg (sq_nonneg s) (h0 s))
      hint2.aestronglyMeasurable, hI2]
    simp

/-! ## One-dimensional lemmas -/

lemma gamma_ray {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(a * r)) = (d - 1).factorial / a ^ d := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := ((d - 1 : ℕ) : ℝ)) one_pos
    (by have : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) ha
  have hq : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [hq, div_one, div_one, mul_one] at h
  have e : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(a * r)) =
      ∫ x in Ioi (0 : ℝ), x ^ ((d - 1 : ℕ) : ℝ) * Real.exp (-a * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  rw [e, h]
  have hg : Real.Gamma d = (d - 1).factorial := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, Nat.add_sub_cancel]
  rw [div_one, hg, Real.rpow_neg ha.le, Real.rpow_natCast]
  field_simp

lemma exp_int0 {l : ℝ} (hl : 0 < l) : ∫ x in Ioi (0 : ℝ), Real.exp (-(l * x)) = 1 / l := by
  have h := gamma_ray (d := 1) one_pos hl
  simpa using h

lemma exp_int2 {l : ℝ} (hl : 0 < l) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(l * x)) = 2 / l ^ 3 := by
  have h := gamma_ray (d := 3) (by norm_num) hl
  norm_num [Nat.factorial] at h
  exact h

/-- Single-crossing comparison with an exponential (LV Lemma 5.3 style): the second moment of a
log-concave function on a half-line is at most that of the exponential with the same mass and
the same value at the end point. -/
lemma sc_moment {h : ℝ → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (hlc : LC1 h)
    (hpos : 0 < h 0) (hi0 : IntegrableOn h (Ioi 0))
    (hi2 : IntegrableOn (fun x => x ^ 2 * h x) (Ioi 0)) :
    ∫ x in Ioi 0, x ^ 2 * h x ≤ 2 * (∫ x in Ioi 0, h x) ^ 3 / (h 0) ^ 2 := by
  set G := h 0 with hG
  set m := ∫ x in Ioi 0, h x with hmdef
  have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Ioi fun x _ => h0 x
  rcases hm0.eq_or_lt with hm0 | hmpos
  · have hz : h =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => h0 x) hi0).mp hm0.symm
    have : ∫ x in Ioi 0, x ^ 2 * h x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, mul_zero]
    rw [this, ← hm0]; simp
  set l := G / m with hl
  have hlpos : 0 < l := div_pos hpos hmpos
  set e : ℝ → ℝ := fun x => G * Real.exp (-(l * x)) with he
  have he0 : ∫ x in Ioi 0, e x = m := by
    simp only [he]
    rw [integral_const_mul, exp_int0 hlpos, hl]
    field_simp
  have he2 : ∫ x in Ioi 0, x ^ 2 * e x = 2 * m ^ 3 / G ^ 2 := by
    have : ∫ x in Ioi 0, x ^ 2 * e x = G * ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(l * x)) := by
      rw [← integral_const_mul]; congr 1; funext x; simp only [he]; ring
    rw [this, exp_int2 hlpos, hl]
    field_simp
  have hei0 : IntegrableOn e (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [he0]; exact hmpos.ne'
  have hei2 : IntegrableOn (fun x => x ^ 2 * e x) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [he2]; positivity
  have dc : ∀ s t, 0 < s → s ≤ t → e t ≤ h t → e s ≤ h s := by
    intro s t hs hst het
    rcases hst.eq_or_lt with rfl | hst'
    · exact het
    have ht : 0 < t := hs.trans hst'
    set q := s / t with hq
    have hq0 : 0 < q := div_pos hs ht
    have hq1 : q < 1 := (div_lt_one ht).mpr hst'
    have h1 := hlc t 0 q hq0 hq1
    have hqt : q * t + (1 - q) * 0 = s := by rw [hq]; field_simp; ring
    rw [hqt] at h1
    refine le_trans ?_ h1
    have hE : e s = (e t) ^ q * G ^ (1 - q) := by
      simp only [he]
      rw [Real.mul_rpow hpos.le (Real.exp_pos _).le, ← Real.exp_mul, mul_right_comm,
        ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
      congr 2
      rw [hq]; field_simp
    rw [hE]
    exact mul_le_mul (Real.rpow_le_rpow (by simp only [he]; positivity) het hq0.le) le_rfl
      (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg (h0 t) _)
  by_cases hbdd : BddAbove {x : ℝ | 0 < x ∧ e x ≤ h x}
  · set A := {x : ℝ | 0 < x ∧ e x ≤ h x} with hA
    set c := sSup A with hc
    have hc0 : 0 ≤ c := by
      rcases A.eq_empty_or_nonempty with hemp | hne
      · rw [hc, hemp, Real.sSup_empty]
      · obtain ⟨y, hy⟩ := hne
        exact hy.1.le.trans (le_csSup hbdd hy)
    have key : ∀ x ∈ Ioi (0 : ℝ), (x ^ 2 - c ^ 2) * (h x - e x) ≤ 0 := by
      intro x hx
      have hx0 : 0 < x := hx
      by_cases hxA : e x ≤ h x
      · have hxc : x ≤ c := le_csSup hbdd ⟨hx0, hxA⟩
        have : x ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hx0.le hxc 2
        nlinarith
      · push Not at hxA
        have hcx : c ≤ x := by
          by_contra hlt
          push Not at hlt
          have hne : A.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hc, hemp, Real.sSup_empty] at hlt
            linarith
          obtain ⟨y, hyA, hxy⟩ := exists_lt_of_lt_csSup hne hlt
          exact absurd (dc x y hx0 hxy.le hyA.2) (not_le.mpr hxA)
        have : c ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hc0 hcx 2
        nlinarith
    have hneg : ∫ x in Ioi 0, (x ^ 2 - c ^ 2) * (h x - e x) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioi key
    have hexp : ∫ x in Ioi 0, (x ^ 2 - c ^ 2) * (h x - e x) =
        ((∫ x in Ioi 0, x ^ 2 * h x) - ∫ x in Ioi 0, x ^ 2 * e x) -
          c ^ 2 * ((∫ x in Ioi 0, h x) - ∫ x in Ioi 0, e x) := by
      have ee : (fun x => (x ^ 2 - c ^ 2) * (h x - e x)) =
          fun x => (x ^ 2 * h x - x ^ 2 * e x) - c ^ 2 * (h x - e x) := by funext x; ring
      have i1 : IntegrableOn (fun x => x ^ 2 * h x - x ^ 2 * e x) (Ioi 0) := hi2.sub hei2
      have i2 : IntegrableOn (fun x => c ^ 2 * (h x - e x)) (Ioi 0) := (hi0.sub hei0).const_mul _
      rw [ee, integral_sub i1 i2, integral_sub hi2 hei2, integral_const_mul, integral_sub hi0 hei0]
    rw [hexp, he0, ← hmdef, sub_self, mul_zero, sub_zero, he2] at hneg
    linarith
  · have hall : ∀ x ∈ Ioi (0 : ℝ), e x ≤ h x := by
      intro x hx
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨y, hyA, hxy⟩ := hbdd x
      exact dc x y hx hxy.le hyA.2
    have hz : ∫ x in Ioi 0, (h x - e x) = 0 := by
      rw [integral_sub hi0 hei0, he0, ← hmdef, sub_self]
    have hae : (fun x => h x - e x) =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => sub_nonneg.mpr (hall x hx))
        (hi0.sub hei0)).mp hz
    have : ∫ x in Ioi 0, x ^ 2 * h x = ∫ x in Ioi 0, x ^ 2 * e x := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only [Pi.zero_apply, sub_eq_zero] at hx
      simp only [hx]
    rw [this, he2]

lemma ioi_shift (φ : ℝ → ℝ) (z : ℝ) : ∫ x in Ioi 0, φ (z + x) = ∫ y in Ioi z, φ y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun y => (Ioi z).indicator φ y) z]
  congr 1; funext x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx),
      indicator_of_mem (show z + x ∈ Ioi z by simp [hx])]
  · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx),
      indicator_of_notMem (show z + x ∉ Ioi z by simpa using hx)]

lemma iio_shift (φ : ℝ → ℝ) (z : ℝ) : ∫ x in Ioi 0, φ (z - x) = ∫ y in Iio z, φ y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
    ← integral_add_left_eq_self (fun y => (Iio z).indicator φ y) z,
    ← integral_neg_eq_self (fun x => (Ioi 0).indicator (fun x => φ (z - x)) x)]
  congr 1; funext x
  by_cases hx : x < 0
  · rw [indicator_of_mem (show -x ∈ Ioi 0 by simp [hx]),
      indicator_of_mem (show z + x ∈ Iio z by simp [hx])]
    simp [sub_neg_eq_add]
  · rw [indicator_of_notMem (show -x ∉ Ioi 0 by simpa using hx),
      indicator_of_notMem (show z + x ∉ Iio z by simpa using hx)]

lemma lc1_shift {g : ℝ → ℝ} (hlc : LC1 g) (z c : ℝ) : LC1 fun x => g (z + c * x) := by
  intro x y t ht0 ht1
  have e : z + c * (t * x + (1 - t) * y) = t * (z + c * x) + (1 - t) * (z + c * y) := by ring
  simp only
  rw [e]
  exact hlc _ _ t ht0 ht1

lemma split_line {φ : ℝ → ℝ} (hφ : Integrable φ) (z : ℝ) :
    (∫ y in Ioi z, φ y) + ∫ y in Iio z, φ y = ∫ y, φ y := by
  rw [← integral_Iic_eq_integral_Iio, ← compl_Ioi, integral_add_compl measurableSet_Ioi hφ]

/-- Isotropic log-concave densities on the line are bounded by `√2`. -/
theorem sup_bound {g : ℝ → ℝ} (hg : Iso1 g) (z : ℝ) : g z ^ 2 * (1 + z ^ 2) ≤ 2 := by
  rcases (hg.nonneg z).eq_or_lt with hz | hpos
  · rw [← hz]; norm_num
  set G := g z
  have hq : Integrable fun y => (y - z) ^ 2 * g y := by
    have e : (fun y => (y - z) ^ 2 * g y) =
        fun y => y ^ 2 * g y - 2 * z * (y * g y) + z ^ 2 * g y := by funext y; ring
    rw [e]
    exact (hg.int2.sub (hg.int1.const_mul _)).add (hg.int0.const_mul _)
  have hqv : ∫ y, (y - z) ^ 2 * g y = 1 + z ^ 2 := by
    have e : (fun y => (y - z) ^ 2 * g y) =
        fun y => y ^ 2 * g y - 2 * z * (y * g y) + z ^ 2 * g y := by funext y; ring
    have i1 : Integrable fun y => y ^ 2 * g y - 2 * z * (y * g y) :=
      hg.int2.sub (hg.int1.const_mul _)
    have i2 : Integrable fun y => z ^ 2 * g y := hg.int0.const_mul _
    rw [e, integral_add i1 i2, integral_sub hg.int2 (hg.int1.const_mul _), integral_const_mul,
      integral_const_mul, hg.var, hg.mean, hg.mass]
    ring
  -- right half-line
  have hR := sc_moment (h := fun x => g (z + 1 * x)) (hg.meas.comp (by fun_prop))
    (fun x => hg.nonneg _) (lc1_shift hg.lc z 1) (by simpa using hpos)
    (by simpa using (hg.int0.comp_add_left z).integrableOn)
    (by
      have := (hq.comp_add_left z).integrableOn (s := Ioi 0)
      refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp)
  have hL := sc_moment (h := fun x => g (z + (-1) * x)) (hg.meas.comp (by fun_prop))
    (fun x => hg.nonneg _) (lc1_shift hg.lc z (-1)) (by simpa using hpos)
    (by
      have := (hg.int0.comp_sub_left z).integrableOn (s := Ioi 0)
      refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp [sub_eq_add_neg])
    (by
      have := (hq.comp_sub_left z).integrableOn (s := Ioi 0)
      refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp [sub_eq_add_neg])
  simp only [one_mul, mul_zero, add_zero] at hR hL
  have e1 : ∫ x in Ioi 0, x ^ 2 * g (z + x) = ∫ y in Ioi z, (y - z) ^ 2 * g y := by
    rw [← ioi_shift (fun y => (y - z) ^ 2 * g y) z]; congr 1; funext x; ring_nf
  have e2 : ∫ x in Ioi 0, g (z + x) = ∫ y in Ioi z, g y := ioi_shift g z
  have e3 : ∫ x in Ioi 0, x ^ 2 * g (z + -1 * x) = ∫ y in Iio z, (y - z) ^ 2 * g y := by
    rw [← iio_shift (fun y => (y - z) ^ 2 * g y) z]; congr 1; funext x; ring_nf
  have e4 : ∫ x in Ioi 0, g (z + -1 * x) = ∫ y in Iio z, g y := by
    rw [← iio_shift g z]; congr 1; funext x; ring_nf
  rw [e1, e2] at hR
  rw [e3, e4] at hL
  have hsum := split_line hq z
  have hmass := split_line hg.int0 z
  rw [hqv] at hsum
  rw [hg.mass] at hmass
  set mR := ∫ y in Ioi z, g y
  set mL := ∫ y in Iio z, g y
  have hmR : 0 ≤ mR := setIntegral_nonneg measurableSet_Ioi fun x _ => hg.nonneg x
  have hmL : 0 ≤ mL := setIntegral_nonneg measurableSet_Iio fun x _ => hg.nonneg x
  have hcube : mR ^ 3 + mL ^ 3 ≤ 1 := by
    have h1 : mR ^ 3 ≤ mR := pow_le_of_le_one hmR (by linarith) (by norm_num)
    have h2 : mL ^ 3 ≤ mL := pow_le_of_le_one hmL (by linarith) (by norm_num)
    linarith
  have hG2 : 0 < G ^ 2 := by positivity
  have hb : 1 + z ^ 2 ≤ 2 * (mR ^ 3 + mL ^ 3) / G ^ 2 := by
    rw [← hsum]
    calc (∫ y in Ioi z, (y - z) ^ 2 * g y) + ∫ y in Iio z, (y - z) ^ 2 * g y
        ≤ 2 * mR ^ 3 / G ^ 2 + 2 * mL ^ 3 / G ^ 2 := add_le_add hR hL
      _ = 2 * (mR ^ 3 + mL ^ 3) / G ^ 2 := by ring
  rw [le_div_iff₀ hG2] at hb
  nlinarith

/-- Bathtub principle: mass `m` with density at most `γ` has second moment at least
`m³/(3γ²)`. -/
lemma bathtub {h : ℝ → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) {γ : ℝ} (hγ : 0 < γ)
    (hle : ∀ x ∈ Ioi (0 : ℝ), h x ≤ γ) (hi0 : IntegrableOn h (Ioi 0))
    (hi2 : IntegrableOn (fun x => x ^ 2 * h x) (Ioi 0)) :
    (∫ x in Ioi 0, h x) ^ 3 / (3 * γ ^ 2) ≤ ∫ x in Ioi 0, x ^ 2 * h x := by
  set m := ∫ x in Ioi 0, h x with hmdef
  have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Ioi fun x _ => h0 x
  set L := m / γ with hL
  have hL0 : 0 ≤ L := div_nonneg hm0 hγ.le
  set k : ℝ → ℝ := fun x => L ^ 2 * h x + γ * (Iio L).indicator (fun x => x ^ 2 - L ^ 2) x
    with hk
  have hind : IntegrableOn (fun x => (Iio L).indicator (fun x => x ^ 2 - L ^ 2) x) (Ioi 0) := by
    have : IntegrableOn (fun x : ℝ => x ^ 2 - L ^ 2) (Ioc 0 L) :=
      (continuous_pow 2 |>.sub continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine ((this.mono_set Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo).congr
      (ae_of_all _ fun x => ?_)
    simp only [indicator, mem_Ioi, mem_Iio, mem_Ioo]
    by_cases h1 : 0 < x <;> by_cases h2 : x < L <;> simp [h1, h2]
  have hki : IntegrableOn k (Ioi 0) := (hi0.const_mul _).add (hind.const_mul _)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), k x ≤ x ^ 2 * h x := by
    intro x hx
    have hx0 : 0 < x := hx
    simp only [hk]
    by_cases hxL : x < L
    · rw [indicator_of_mem (show x ∈ Iio L from hxL)]
      have : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hx0.le hxL.le 2
      nlinarith [hle x hx, h0 x]
    · rw [indicator_of_notMem (show x ∉ Iio L from hxL)]
      push Not at hxL
      have : L ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hL0 hxL 2
      nlinarith [h0 x]
  have hkint : ∫ x in Ioi 0, k x = L ^ 2 * m - 2 * γ * L ^ 3 / 3 := by
    simp only [hk]
    rw [integral_add (hi0.const_mul _) (hind.const_mul _), integral_const_mul, integral_const_mul]
    have : ∫ x in Ioi 0, (Iio L).indicator (fun x => x ^ 2 - L ^ 2) x = -(2 * L ^ 3 / 3) := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL0]
      simp [integral_pow]
      ring
    rw [this, ← hmdef]; ring
  have hmono : ∫ x in Ioi 0, k x ≤ ∫ x in Ioi 0, x ^ 2 * h x :=
    setIntegral_mono_on hki hi2 measurableSet_Ioi hpt
  rw [hkint] at hmono
  have hm : m = γ * L := by rw [hL]; field_simp
  rw [div_le_iff₀ (by positivity)]
  rw [hm] at hmono ⊢
  nlinarith [sq_nonneg L, pow_pos hγ 2]

/-- A four-point inequality for log-concave functions. -/
lemma four_point {g : ℝ → ℝ} (h0 : ∀ x, 0 ≤ g x) (hlc : LC1 g) {u v w : ℝ} (huv : u ≤ v)
    (hvw : v ≤ w) : g u * g w ≤ g v * g (u + w - v) := by
  rcases huv.eq_or_lt with rfl | huv'
  · rw [show u + w - u = w by ring]
  rcases hvw.eq_or_lt with rfl | hvw'
  · rw [show u + v - v = u by ring, mul_comm]
  have huw : 0 < w - u := by linarith
  set l := (w - v) / (w - u) with hl
  have hl0 : 0 < l := div_pos (by linarith) huw
  have hl1 : l < 1 := (div_lt_one huw).mpr (by linarith)
  have e1 : l * u + (1 - l) * w = v := by rw [hl]; field_simp; ring
  have e2 : (1 - l) * u + (1 - (1 - l)) * w = u + w - v := by rw [hl]; field_simp; ring
  have h1 := hlc u w l hl0 hl1
  have h2 := hlc u w (1 - l) (by linarith) (by linarith)
  rw [e1] at h1
  rw [e2] at h2
  rcases (h0 u).eq_or_lt with hu | hu
  · rw [← hu, zero_mul]; exact mul_nonneg (h0 v) (h0 _)
  rcases (h0 w).eq_or_lt with hw | hw
  · rw [← hw, mul_zero]; exact mul_nonneg (h0 v) (h0 _)
  calc g u * g w = (g u ^ l * g w ^ (1 - l)) * (g u ^ (1 - l) * g w ^ (1 - (1 - l))) := by
        rw [show g u ^ l * g w ^ (1 - l) * (g u ^ (1 - l) * g w ^ (1 - (1 - l))) =
            (g u ^ l * g u ^ (1 - l)) * (g w ^ (1 - l) * g w ^ (1 - (1 - l))) by ring,
          ← Real.rpow_add hu, ← Real.rpow_add hw]
        simp
    _ ≤ g v * g (u + w - v) := mul_le_mul h1 h2 (by positivity) (h0 v)

/-- The tail estimate behind LV Theorem 5.14(a). -/
lemma tail_bound {g : ℝ → ℝ} (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hlc : LC1 g) {G : ℝ}
    (hG : ∀ x, g x ≤ G) {a x0 : ℝ} (ha : 0 < a) (hx0 : x0 < a) (hgx0 : 0 < g x0)
    (h2 : g (2 * a) ≤ g a / 2) (hint : IntegrableOn g (Ioi 0)) :
    ∫ x in Ioi 0, g x ≤ 3 * a * G := by
  have hG0 : 0 ≤ G := (h0 0).trans (hG 0)
  have hsplit : ∫ x in Ioi 0, g x = (∫ x in Ioc 0 a, g x) + ∫ x in Ioi a, g x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha.le)),
      Ioc_union_Ioi_eq_Ioi ha.le]
  have hbox : ∀ p q : ℝ, p ≤ q → ∫ x in Ioc p q, g x ≤ (q - p) * G := by
    intro p q hpq
    calc ∫ x in Ioc p q, g x ≤ ∫ x in Ioc p q, G := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp) (by simp))
            measurableSet_Ioc fun x _ => hG x
          exact (integrableOn_const (C := G) (by simp) (by simp)).mono'
            hm.aestronglyMeasurable.restrict
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hG x)
      _ = (q - p) * G := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hpq, smul_eq_mul]
  rcases (h0 a).eq_or_lt with hga | hga
  · -- g vanishes beyond a
    have hz : ∀ x ∈ Ioi a, g x = 0 := by
      intro x hx
      by_contra hne
      have hxpos : 0 < g x := lt_of_le_of_ne (h0 x) (Ne.symm hne)
      have hx' : a < x := hx
      set t := (x - a) / (x - x0) with ht
      have hxx0 : 0 < x - x0 := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hxx0
      have ht1 : t < 1 := (div_lt_one hxx0).mpr (by linarith)
      have e : t * x0 + (1 - t) * x = a := by rw [ht]; field_simp; ring
      have h1 := hlc x0 x t ht0 ht1
      rw [e, ← hga] at h1
      have : 0 < g x0 ^ t * g x ^ (1 - t) := by positivity
      linarith
    have : ∫ x in Ioi a, g x = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hz]; simp
    rw [hsplit, this, add_zero]
    calc ∫ x in Ioc 0 a, g x ≤ (a - 0) * G := hbox 0 a ha.le
      _ ≤ 3 * a * G := by nlinarith
  · have hstep : ∀ x, a ≤ x → g (x + a) ≤ g x / 2 := by
      intro x hx
      have h4 := four_point h0 hlc (u := a) (v := 2 * a) (w := x + a) (by linarith) (by linarith)
      rw [show a + (x + a) - 2 * a = x by ring] at h4
      have : g a * g (x + a) ≤ g a * (g x / 2) := by nlinarith [h0 x]
      exact le_of_mul_le_mul_left this hga
    set T := ∫ x in Ioi a, g x with hT
    have hint_a : IntegrableOn g (Ioi a) := hint.mono_set (Ioi_subset_Ioi ha.le)
    have hshift : ∫ x in Ioi (2 * a), g x ≤ T / 2 := by
      have e : ∫ x in Ioi (2 * a), g x = ∫ x in Ioi a, g (x + a) := by
        rw [← ioi_shift g (2 * a), ← ioi_shift (fun x => g (x + a)) a]
        congr 1; funext x; ring_nf
      have hI : IntegrableOn (fun x => g (x + a)) (Ioi a) := by
        have h1 : Integrable ((Ioi (2 * a)).indicator g) :=
          (integrable_indicator_iff measurableSet_Ioi).mpr
            (hint.mono_set (Ioi_subset_Ioi (by linarith)))
        have h2 := h1.comp_add_right a
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine h2.congr (ae_of_all _ fun x => ?_)
        show (Ioi (2 * a)).indicator g (x + a) = (Ioi a).indicator (fun x => g (x + a)) x
        by_cases hx : a < x
        · rw [indicator_of_mem (show x + a ∈ Ioi (2 * a) by simp only [mem_Ioi]; linarith),
            indicator_of_mem (show x ∈ Ioi a from hx)]
        · rw [indicator_of_notMem (show x + a ∉ Ioi (2 * a) by simp only [mem_Ioi]; linarith),
            indicator_of_notMem (show x ∉ Ioi a from hx)]
      rw [e, hT, ← integral_div]
      exact setIntegral_mono_on hI (hint_a.div_const 2) measurableSet_Ioi
        fun x hx => hstep x (le_of_lt hx)
    have hsplit2 : T = (∫ x in Ioc a (2 * a), g x) + ∫ x in Ioi (2 * a), g x := by
      rw [hT, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_a.mono_set Ioc_subset_Ioi_self) (hint_a.mono_set (Ioi_subset_Ioi (by linarith))),
        Ioc_union_Ioi_eq_Ioi (by linarith)]
    have hb1 := hbox 0 a ha.le
    have hb2 := hbox a (2 * a) (by linarith)
    rw [hsplit]
    nlinarith

/-! ## Grünbaum's inequality on the line (LV Lemma 5.4) -/

lemma iso1_neg {g : ℝ → ℝ} (hg : Iso1 g) : Iso1 fun x => g (-x) := by
  have hm1 : (fun x => x * g (-x)) = fun x => -((-x) * g (-x)) := by funext x; ring
  have hm2 : (fun x => x ^ 2 * g (-x)) = fun x => (-x) ^ 2 * g (-x) := by funext x; ring
  refine ⟨hg.meas.comp measurable_neg, fun x => hg.nonneg _, ?_, hg.int0.comp_neg, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t ht0 ht1
    have e : -(t * x + (1 - t) * y) = t * (-x) + (1 - t) * (-y) := by ring
    simp only
    rw [e]; exact hg.lc _ _ t ht0 ht1
  · rw [integral_neg_eq_self (fun x => g x), hg.mass]
  · rw [hm1]; exact (hg.int1.comp_neg).neg
  · rw [hm1, integral_neg, integral_neg_eq_self (fun x => x * g x), hg.mean, neg_zero]
  · rw [hm2]; exact hg.int2.comp_neg
  · rw [hm2, integral_neg_eq_self (fun x => x ^ 2 * g x), hg.var]

/-- Survival function. -/
def surv (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, g y

lemma surv_nonneg {g : ℝ → ℝ} (hg : Iso1 g) (x : ℝ) : 0 ≤ surv g x :=
  setIntegral_nonneg measurableSet_Ioi fun y _ => hg.nonneg y

lemma surv_lc {g : ℝ → ℝ} (hg : Iso1 g) : LC1 (surv g) := by
  intro x y t ht0 ht1
  have hof : ∀ a : ℝ, ∫⁻ u, (Ioi a).indicator (fun u => ENNReal.ofReal (g u)) u =
      ENNReal.ofReal (surv g a) := by
    intro a
    rw [lintegral_indicator measurableSet_Ioi, surv,
      ofReal_integral_eq_lintegral_ofReal hg.int0.integrableOn (ae_of_all _ fun u => hg.nonneg u)]
  have mi : ∀ a : ℝ, Measurable ((Ioi a).indicator (fun u => ENNReal.ofReal (g u))) :=
    fun a => hg.meas.ennreal_ofReal.indicator measurableSet_Ioi
  have h := pl_enn ht0 ht1 (mi x) (mi y) (mi (t * x + (1 - t) * y)) (fun u v => by
    by_cases hu : u ∈ Ioi x
    · by_cases hv : v ∈ Ioi y
      · have hw : t * u + (1 - t) * v ∈ Ioi (t * x + (1 - t) * y) := by
          simp only [mem_Ioi] at hu hv ⊢
          nlinarith
        rw [indicator_of_mem hu, indicator_of_mem hv, indicator_of_mem hw,
          ENNReal.ofReal_rpow_of_nonneg (hg.nonneg _) ht0.le,
          ENNReal.ofReal_rpow_of_nonneg (hg.nonneg _) (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hg.nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal (hg.lc _ _ t ht0 ht1)
      · rw [indicator_of_notMem hv, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
        exact zero_le
    · rw [indicator_of_notMem hu, ENNReal.zero_rpow_of_pos ht0, zero_mul]
      exact zero_le)
  rw [hof, hof, hof, ENNReal.ofReal_rpow_of_nonneg (surv_nonneg hg x) ht0.le,
    ENNReal.ofReal_rpow_of_nonneg (surv_nonneg hg y) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (surv_nonneg hg x) _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (surv_nonneg hg _)).mp h

/-- Layer cake: the positive first moment equals the integral of the survival function. -/
lemma layer_cake {g : ℝ → ℝ} (hg : Iso1 g) :
    IntegrableOn (surv g) (Ioi 0) ∧ ∫ t in Ioi 0, surv g t = ∫ x in Ioi 0, x * g x := by
  set μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (g x)
    with hμ
  have hae : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hlc := lintegral_eq_lintegral_meas_lt μ (f := fun x => x) (hae.mono fun x hx => le_of_lt hx)
    measurable_id.aemeasurable
  have hL : ∫⁻ x, ENNReal.ofReal x ∂μ = ∫⁻ x in Ioi 0, ENNReal.ofReal (x * g x) := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hg.meas.ennreal_ofReal
      ENNReal.measurable_ofReal]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm, ENNReal.ofReal_mul' (hg.nonneg x)]
  have hR : ∀ t ∈ Ioi (0 : ℝ), μ {a | t < a} = ENNReal.ofReal (surv g t) := by
    intro t ht
    rw [hμ]
    change ((volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (g x)) (Ioi t) = _
    rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi t ∩ Ioi (0 : ℝ) = Ioi t from inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt ht)), surv,
      ofReal_integral_eq_lintegral_ofReal hg.int0.integrableOn (ae_of_all _ fun u => hg.nonneg u)]
  have hint1 : IntegrableOn (fun x => x * g x) (Ioi 0) := hg.int1.integrableOn
  have hnn1 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => x * g x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => mul_nonneg (le_of_lt hx) (hg.nonneg x)
  have heq : ∫⁻ t in Ioi 0, ENNReal.ofReal (surv g t) =
      ENNReal.ofReal (∫ x in Ioi 0, x * g x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1 hnn1, ← hL, hlc]
    exact (setLIntegral_congr_fun measurableSet_Ioi hR).symm
  have hsm : Measurable (surv g) := by
    have : surv g = fun x => ∫ y, (Ioi x).indicator g y := by
      funext x; rw [surv, integral_indicator measurableSet_Ioi]
    have hmono : Antitone (surv g) := by
      intro a b hab
      exact setIntegral_mono_set hg.int0.integrableOn (ae_of_all _ fun y => hg.nonneg y)
        (ae_of_all _ (Ioi_subset_Ioi hab))
    exact hmono.measurable
  have hsnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] surv g := ae_of_all _ fun t => surv_nonneg hg t
  have hint : IntegrableOn (surv g) (Ioi 0) := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hsnn, heq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hsnn) (integral_nonneg_of_ae hnn1),
    ofReal_integral_eq_lintegral_ofReal hint hsnn, heq]

lemma pos_moment {g : ℝ → ℝ} (hg : Iso1 g) : 0 < ∫ x in Ioi 0, x * g x := by
  have hnn1 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => x * g x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => mul_nonneg (le_of_lt hx) (hg.nonneg x)
  rcases (integral_nonneg_of_ae hnn1).eq_or_lt with h | h
  · exfalso
    have hsplit := split_line hg.int1 0
    rw [hg.mean, ← h, zero_add] at hsplit
    have hz1 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn1 hg.int1.integrableOn).mp h.symm
    have hnn2 : 0 ≤ᵐ[volume.restrict (Iio 0)] fun x => -(x * g x) :=
      (ae_restrict_mem measurableSet_Iio).mono fun x hx => by
        have : x < 0 := hx
        show (0 : ℝ) ≤ -(x * g x)
        nlinarith [hg.nonneg x]
    have hz2 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn2 hg.int1.integrableOn.neg).mp
      (by rw [integral_neg, hsplit, neg_zero])
    have g1 : ∫ x in Ioi 0, g x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz1, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      have : x ≠ 0 := ne_of_gt hx0
      simp only [Pi.zero_apply, mul_eq_zero] at hx ⊢
      tauto
    have g2 : ∫ x in Iio 0, g x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz2, ae_restrict_mem measurableSet_Iio] with x hx hx0
      have : x ≠ 0 := ne_of_lt hx0
      simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero] at hx ⊢
      tauto
    have := split_line hg.int0 0
    rw [g1, g2, hg.mass] at this
    norm_num at this
  · exact h

/-- **Grünbaum's inequality** on the line: an isotropic log-concave density puts mass at least
`1/e` on `(0, ∞)`. -/
theorem grunbaum {g : ℝ → ℝ} (hg : Iso1 g) : Real.exp (-1) ≤ ∫ x in Ioi 0, g x := by
  set p := surv g 0 with hp
  have hpdef : p = ∫ x in Ioi 0, g x := rfl
  rw [← hpdef]
  obtain ⟨hSint, hS⟩ := layer_cake hg
  set μp := ∫ x in Ioi 0, x * g x with hμp
  have hμpos : 0 < μp := pos_moment hg
  have hp0 : 0 < p := by
    rcases (surv_nonneg hg 0).eq_or_lt with h | h
    · exfalso
      have hz := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => hg.nonneg x)
        hg.int0.integrableOn).mp h.symm
      have : μp = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        rw [hx, mul_zero]
      linarith
    · exact h
  have hp1 : p ≤ 1 := by
    have := split_line hg.int0 0
    rw [hg.mass] at this
    have : 0 ≤ ∫ x in Iio 0, g x := setIntegral_nonneg measurableSet_Iio fun x _ => hg.nonneg x
    rw [hpdef]; linarith
  set c := p / μp with hc
  have hcpos : 0 < c := div_pos hp0 hμpos
  -- some point on the right where the survival function is above the exponential
  obtain ⟨y, hy0, hy⟩ : ∃ y, 0 < y ∧ p * Real.exp (-(c * y)) ≤ surv g y := by
    by_contra hcon
    push Not at hcon
    have he0 : ∫ x in Ioi 0, p * Real.exp (-(c * x)) = μp := by
      rw [integral_const_mul, exp_int0 hcpos, hc]; field_simp
    have hei : IntegrableOn (fun x => p * Real.exp (-(c * x))) (Ioi 0) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [he0]; exact hμpos.ne'
    have hz : ∫ x in Ioi 0, (p * Real.exp (-(c * x)) - surv g x) = 0 := by
      rw [integral_sub hei hSint, he0, hS, sub_self]
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => sub_nonneg.mpr (hcon x hx).le)
      (hei.sub hSint)).mp hz
    have hfalse : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), False := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      simp only [Pi.zero_apply, sub_eq_zero] at hx
      exact absurd hx (ne_of_gt (hcon x hx0))
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
      Real.volume_Ioi] at hfalse
    exact ENNReal.top_ne_zero hfalse
  -- the survival function lies below the exponential on the left
  have hleft : ∀ x < 0, surv g x ≤ p * Real.exp (-(c * x)) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    set θ := y / (y - x) with hθ
    have hyx : 0 < y - x := by linarith
    have hθ0 : 0 < θ := div_pos hy0 hyx
    have hθ1 : θ < 1 := (div_lt_one hyx).mpr (by linarith)
    have e0 : θ * x + (1 - θ) * y = 0 := by rw [hθ]; field_simp; ring
    have hlc := surv_lc hg x y θ hθ0 hθ1
    rw [e0, ← hp] at hlc
    have hA : (p * Real.exp (-(c * x))) ^ θ < surv g x ^ θ :=
      Real.rpow_lt_rpow (by positivity) hcon hθ0
    have hB : (p * Real.exp (-(c * y))) ^ (1 - θ) ≤ surv g y ^ (1 - θ) :=
      Real.rpow_le_rpow (by positivity) hy (by linarith)
    have hval : (p * Real.exp (-(c * x))) ^ θ * (p * Real.exp (-(c * y))) ^ (1 - θ) = p := by
      rw [Real.mul_rpow hp0.le (Real.exp_pos _).le, Real.mul_rpow hp0.le (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul,
        show p ^ θ * Real.exp (-(c * x) * θ) * (p ^ (1 - θ) * Real.exp (-(c * y) * (1 - θ))) =
          (p ^ θ * p ^ (1 - θ)) * Real.exp (-(c * (θ * x + (1 - θ) * y))) by
            rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring,
        ← Real.rpow_add hp0, e0]
      simp
    have hpos2 : 0 < (p * Real.exp (-(c * y))) ^ (1 - θ) := by positivity
    have : p < surv g x ^ θ * surv g y ^ (1 - θ) := by
      calc p = (p * Real.exp (-(c * x))) ^ θ * (p * Real.exp (-(c * y))) ^ (1 - θ) := hval.symm
        _ < surv g x ^ θ * (p * Real.exp (-(c * y))) ^ (1 - θ) := mul_lt_mul_of_pos_right hA hpos2
        _ ≤ surv g x ^ θ * surv g y ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (surv_nonneg hg x) _)
    linarith
  -- the negative first moment through the reflected density
  have hgn := iso1_neg hg
  obtain ⟨hSint', hS'⟩ := layer_cake hgn
  have hmeq : ∫ x in Ioi 0, x * g (-x) = μp := by
    have h1 : ∫ x in Ioi 0, x * g (-x) = ∫ y in Iio 0, -(y * g y) := by
      rw [← iio_shift (fun y => -(y * g y)) 0]; congr 1; funext x; ring_nf
    rw [h1, integral_neg]
    have := split_line hg.int1 0
    rw [hg.mean] at this
    rw [hμp]; linarith
  have hsurvn : ∀ t, surv (fun x => g (-x)) t = 1 - surv g (-t) := by
    intro t
    have h1 : surv (fun x => g (-x)) t = ∫ y in Iio (-t), g y := by
      rw [surv, ← ioi_shift (fun x => g (-x)) t, ← iio_shift g (-t)]
      congr 1; funext x; ring_nf
    have := split_line hg.int0 (-t)
    rw [hg.mass] at this
    rw [h1, surv]; linarith
  set L := -Real.log p / c with hL
  have hL0 : 0 ≤ L := div_nonneg (by linarith [Real.log_nonpos hp0.le hp1]) hcpos.le
  have hpL : p * Real.exp (c * L) = 1 := by
    have hcL : c * L = -Real.log p := by rw [hL]; field_simp
    rw [hcL, Real.exp_neg, Real.exp_log hp0, mul_inv_cancel₀ hp0.ne']
  have hlow : ∀ t ∈ Ioc (0 : ℝ) L, 1 - p * Real.exp (c * t) ≤ surv (fun x => g (-x)) t := by
    intro t ht
    rw [hsurvn]
    have := hleft (-t) (by linarith [ht.1])
    rw [show -(c * -t) = c * t by ring] at this
    linarith
  have hint_e : IntervalIntegrable (fun t => 1 - p * Real.exp (c * t)) volume 0 L :=
    (by fun_prop : Continuous fun t => 1 - p * Real.exp (c * t)).intervalIntegrable _ _
  have hcomp : ∫ t in (0 : ℝ)..L, (1 - p * Real.exp (c * t)) = L - (1 - p) / c := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (fun t => t - p / c * Real.exp (c * t))
        (1 - p * Real.exp (c * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).exp
      have h2 : HasDerivAt (fun t => t - p / c * Real.exp (c * t))
          (1 - p / c * (Real.exp (c * t) * c)) t :=
        (hasDerivAt_id t).sub (h1.const_mul (p / c))
      have e : p / c * (Real.exp (c * t) * c) = p * Real.exp (c * t) := by field_simp
      rw [e] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_e]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have : p / c * Real.exp (c * L) = 1 / c := by
      rw [div_mul_eq_mul_div, hpL]
    rw [this]; field_simp; ring
  have hneg_low : L - (1 - p) / c ≤ ∫ x in Ioi 0, x * g (-x) := by
    rw [← hS', ← hcomp, intervalIntegral.integral_of_le hL0]
    calc ∫ t in Ioc 0 L, (1 - p * Real.exp (c * t))
        ≤ ∫ t in Ioc 0 L, surv (fun x => g (-x)) t :=
          setIntegral_mono_on (hint_e.1) (hSint'.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
            hlow
      _ ≤ ∫ t in Ioi 0, surv (fun x => g (-x)) t :=
          setIntegral_mono_set hSint' (ae_of_all _ fun t => surv_nonneg hgn t)
            (ae_of_all _ Ioc_subset_Ioi_self)
  rw [hmeq] at hneg_low
  have hμc : μp = p / c := by rw [hc]; field_simp
  rw [hμc, hL] at hneg_low
  have key : -Real.log p ≤ 1 := by
    have h2 : (-Real.log p - (1 - p)) / c ≤ p / c := by
      rw [sub_div]; linarith
    rw [div_le_div_iff_of_pos_right hcpos] at h2
    linarith
  calc Real.exp (-1) ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr (by linarith)
    _ = p := Real.exp_log hp0

/-! ## Geometry of isotropic log-concave densities in `E (n+1)` -/

lemma lc_strict {c u v t : ℝ} (hc : 0 ≤ c) (hu : c < u) (hv : c < v) (ht0 : 0 < t)
    (ht1 : t < 1) : c < u ^ t * v ^ (1 - t) := by
  rcases hc.eq_or_lt with rfl | hc'
  · have hu' : 0 < u := hu
    have hv' : 0 < v := hv
    exact mul_pos (Real.rpow_pos_of_pos hu' _) (Real.rpow_pos_of_pos hv' _)
  · calc c = c ^ t * c ^ (1 - t) := by rw [← Real.rpow_add hc']; simp
      _ < u ^ t * v ^ (1 - t) :=
        mul_lt_mul'' (Real.rpow_lt_rpow hc hu ht0) (Real.rpow_lt_rpow hc hv (by linarith))
          (Real.rpow_nonneg hc _) (Real.rpow_nonneg hc _)

lemma lc_weak {c u v t : ℝ} (hc : 0 ≤ c) (hu : c ≤ u) (hv : c ≤ v) (ht0 : 0 < t)
    (ht1 : t < 1) : c ≤ u ^ t * v ^ (1 - t) := by
  rcases hc.eq_or_lt with rfl | hc'
  · exact mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _)
  · calc c = c ^ t * c ^ (1 - t) := by rw [← Real.rpow_add hc']; simp
      _ ≤ u ^ t * v ^ (1 - t) :=
        mul_le_mul (Real.rpow_le_rpow hc hu ht0.le) (Real.rpow_le_rpow hc hv (by linarith))
          (Real.rpow_nonneg hc _) (Real.rpow_nonneg (hc.trans hu) _)

lemma sq_half {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma convex_ge {d : ℕ} {f : E d → ℝ}
    (hlc : ∀ x y : E d, ∀ t : ℝ, 0 < t → t < 1 →
      (f x) ^ t * (f y) ^ (1 - t) ≤ f (t • x + (1 - t) • y))
    {c : ℝ} (hc : 0 ≤ c) : Convex ℝ {x | c ≤ f x} := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab => ?_
  obtain rfl : b = 1 - a := by linarith
  exact (lc_weak hc hx hy ha (by linarith)).trans (hlc x y a ha (by linarith))

lemma convex_gt {d : ℕ} {f : E d → ℝ}
    (hlc : ∀ x y : E d, ∀ t : ℝ, 0 < t → t < 1 →
      (f x) ^ t * (f y) ^ (1 - t) ≤ f (t • x + (1 - t) • y))
    {c : ℝ} (hc : 0 ≤ c) : Convex ℝ {x | c < f x} := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab => ?_
  obtain rfl : b = 1 - a := by linarith
  exact (lc_strict hc hx hy ha (by linarith)).trans_le (hlc x y a ha (by linarith))

lemma exists_level_pos {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) :
    ∃ τ > 0, 0 < volume {x | τ ≤ f x} := by
  by_contra hcon
  push Not at hcon
  have hnull : volume {x | 0 < f x} = 0 := by
    have hsub : {x | 0 < f x} ⊆ ⋃ k : ℕ, {x | (1 / ((k : ℝ) + 1)) ≤ f x} := by
      intro x hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < f x from hx)
      exact mem_iUnion.mpr ⟨k, le_of_lt hk⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (hcon _ (by positivity)))
  have hae : f =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    exact le_antisymm (not_lt.mp hx) (hf.2.1 x)
  have h1 := hf.2.2.2.1
  rw [integral_congr_ae hae] at h1
  simp at h1

lemma superlevel_pos {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) {p : E d} {s : ℝ} (hs : 0 ≤ s)
    (hsp : s < f p) : 0 < volume {x | s < f x} := by
  obtain ⟨τ, hτ, hvol⟩ := exists_level_pos hf
  have hp : 0 < f p := hs.trans_lt hsp
  have hcont : ContinuousAt (fun l : ℝ => f p ^ (1 - l) * τ ^ l) 0 := by
    have h1 : ContinuousAt (fun l : ℝ => f p ^ (1 - l)) 0 :=
      (Real.continuousAt_const_rpow hp.ne').comp (continuous_const.sub continuous_id).continuousAt
    have h2 : ContinuousAt (fun l : ℝ => τ ^ l) 0 := Real.continuousAt_const_rpow hτ.ne'
    exact h1.mul h2
  have hev : ∀ᶠ l in nhds (0 : ℝ), s < f p ^ (1 - l) * τ ^ l := by
    refine hcont.eventually (lt_mem_nhds ?_)
    simpa using hsp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set l := min (ε / 2) (1 / 2) with hl
  have hl0 : 0 < l := lt_min (by linarith) (by norm_num)
  have hl1 : l < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsl : s < f p ^ (1 - l) * τ ^ l := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl0]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hsub : (AffineMap.homothety p l) '' {x | τ ≤ f x} ⊆ {x | s < f x} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : τ ≤ f x := hx
    have e : AffineMap.homothety p l x = (1 - l) • p + (1 - (1 - l)) • x := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_sub_cancel, smul_sub,
        sub_smul, one_smul]
      abel
    show s < f (AffineMap.homothety p l x)
    rw [e]
    calc s < f p ^ (1 - l) * τ ^ l := hsl
      _ ≤ f p ^ (1 - l) * f x ^ (1 - (1 - l)) := by
          rw [show 1 - (1 - l) = l by ring]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hx' hl0.le)
            (Real.rpow_nonneg hp.le _)
      _ ≤ f ((1 - l) • p + (1 - (1 - l)) • x) :=
          hf.2.2.2.2.2.2 p x (1 - l) (by linarith) (by linarith)
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (|l ^ Module.finrank ℝ (E d)|) * volume {x | τ ≤ f x} := by
        refine ENNReal.mul_pos ?_ hvol.ne'
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ hl0.ne'))).ne'
    _ = volume ((AffineMap.homothety p l) '' {x | τ ≤ f x}) :=
        (Measure.addHaar_image_homothety volume p l _).symm
    _ ≤ volume {x | s < f x} := measure_mono hsub

lemma interior_nonempty_of_pos {d : ℕ} {C : Set (E d)} (hC : Convex ℝ C)
    (hpos : 0 < volume C) : (interior C).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : C ⊆ frontier C := by
    intro x hx; rw [frontier, h, diff_empty]; exact subset_closure hx
  exact hpos.ne' (measure_mono_null hsub (Convex.addHaar_frontier volume hC))

lemma sep_unit {d : ℕ} {C : Set (E d)} (hC : Convex ℝ C) (hint : (interior C).Nonempty)
    {v : E d} (hv : v ∉ C) : ∃ θ : E d, ‖θ‖ = 1 ∧ ∀ x ∈ C, inner ℝ θ x ≤ inner ℝ θ v := by
  obtain ⟨ℓ, hℓ, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hC
    (fun h => hv (interior_subset h)) hint
  set w := (InnerProductSpace.toDual ℝ (E d)).symm ℓ with hw
  have hwx : ∀ x, inner ℝ w x = ℓ x := fun x => InnerProductSpace.toDual_symm_apply
  have hw0 : w ≠ 0 := by
    intro h0; apply hℓ
    ext x
    rw [← hwx, h0, inner_zero_left]; rfl
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, fun x hx => ?_⟩
  rw [real_inner_smul_left, real_inner_smul_left, hwx, hwx]
  exact mul_le_mul_of_nonneg_left (hle x hx) (inv_nonneg.mpr (norm_nonneg w))

lemma abs_coord_le {d : ℕ} (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma vol_box {d : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    volume (WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin d => Ioo (-q) q) : Set (E d)) =
      ENNReal.ofReal ((2 * q) ^ d) := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Ioo,
    ← ENNReal.ofReal_pow (by linarith)]
  congr 1; ring

lemma vol_ball_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : E d) r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  rw [← vol_box hr]
  refine measure_mono fun x hx => ?_
  rw [mem_ball_zero_iff] at hx
  simp only [mem_preimage, mem_univ_pi, mem_Ioo]
  intro i
  have := abs_coord_le x i
  exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩

lemma vol_ball_ge {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2 * r / Real.sqrt d) ^ d) ≤ volume (Metric.ball (0 : E d) r) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set q := r / Real.sqrt d with hq
  have hq0 : 0 ≤ q := div_nonneg hr.le hsd.le
  rw [show 2 * r / Real.sqrt d = 2 * q by rw [hq]; ring, ← vol_box hq0]
  refine measure_mono fun x hx => ?_
  simp only [mem_preimage, mem_univ_pi, mem_Ioo] at hx
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.real_norm_sq_eq]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  calc ∑ i, x i ^ 2 < ∑ _i : Fin d, q ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => sq_lt_sq' (hx i).1 (hx i).2
    _ = r ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]
        field_simp

lemma g_le {g : ℝ → ℝ} (hg : Iso1 g) (x : ℝ) : g x ≤ 1415 / 1000 := by
  have h := sup_bound hg x
  have h0 := hg.nonneg x
  nlinarith [mul_nonneg (sq_nonneg (g x)) (sq_nonneg x)]

lemma int_sq_shift {g : ℝ → ℝ} (hg : Iso1 g) (z : ℝ) :
    Integrable (fun y => (y - z) ^ 2 * g y) ∧ ∫ y, (y - z) ^ 2 * g y = 1 + z ^ 2 := by
  have e : (fun y => (y - z) ^ 2 * g y) =
      fun y => y ^ 2 * g y - 2 * z * (y * g y) + z ^ 2 * g y := by funext y; ring
  have i1 : Integrable fun y => y ^ 2 * g y - 2 * z * (y * g y) :=
    hg.int2.sub (hg.int1.const_mul _)
  have i2 : Integrable fun y => z ^ 2 * g y := hg.int0.const_mul _
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_sub hg.int2 (hg.int1.const_mul _), integral_const_mul,
    integral_const_mul, hg.var, hg.mean, hg.mass]
  ring

lemma bath_side {g : ℝ → ℝ} (hg : Iso1 g) (z : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : ∀ x, z < x → g x ≤ γ) : (∫ y in Ioi z, g y) ^ 3 ≤ 3 * γ ^ 2 * (1 + z ^ 2) := by
  obtain ⟨hq, hqv⟩ := int_sq_shift hg z
  rcases hγ.eq_or_lt with hγ0 | hγpos
  · have : ∫ y in Ioi z, g y = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        le_antisymm (hγ0 ▸ hle x hx) (hg.nonneg x)
    rw [this, ← hγ0]; simp
  · have hb := bathtub (h := fun x => g (z + x)) (hg.meas.comp (by fun_prop))
      (fun x => hg.nonneg _) hγpos
      (fun x hx => hle _ (by simp only [mem_Ioi] at hx; linarith))
      (by simpa using (hg.int0.comp_add_left z).integrableOn)
      (by
        have := (hq.comp_add_left z).integrableOn (s := Ioi 0)
        refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp)
    rw [ioi_shift g z] at hb
    have e1 : ∫ x in Ioi 0, x ^ 2 * g (z + x) = ∫ y in Ioi z, (y - z) ^ 2 * g y := by
      rw [← ioi_shift (fun y => (y - z) ^ 2 * g y) z]; congr 1; funext x; ring_nf
    rw [e1] at hb
    have hrest : 0 ≤ ∫ y in Iio z, (y - z) ^ 2 * g y :=
      setIntegral_nonneg measurableSet_Iio fun y _ => mul_nonneg (sq_nonneg _) (hg.nonneg y)
    have hsum := split_line hq z
    rw [hqv] at hsum
    rw [div_le_iff₀ (by positivity)] at hb
    nlinarith

lemma exp_neg_one_ge : (0.3678 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg]
  have h := Real.exp_one_lt_d9
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  have : (2.7182818286 : ℝ) ≤ 1 / 0.3678 := by norm_num
  linarith

/-- A lower bound for the marginal density just left of the origin. -/
theorem near0 {g : ℝ → ℝ} (hg : Iso1 g) : 1 / 8 ≤ g (-(1 / 1000)) := by
  set ε : ℝ := 1 / 1000 with hε
  set γ := g (-ε) with hγ
  have hγ0 : 0 ≤ γ := hg.nonneg _
  have he1 := exp_neg_one_ge
  have dich : (∀ x, -ε < x → g x ≤ γ) ∨ (∀ x, x < -ε → g x ≤ γ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x1, hx1, hg1⟩, ⟨x2, hx2, hg2⟩⟩ := hcon
    set t := (-ε - x2) / (x1 - x2) with ht
    have hd : 0 < x1 - x2 := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hd
    have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith)
    have e : t * x1 + (1 - t) * x2 = -ε := by rw [ht]; field_simp; ring
    have h1 := hg.lc x1 x2 t ht0 ht1
    rw [e] at h1
    have := lc_strict hγ0 hg1 hg2 ht0 ht1
    linarith
  have key : (1 : ℝ) / 64 ≤ γ ^ 2 := by
    rcases dich with hR | hL
    · have hb := bath_side hg (-ε) hγ0 hR
      have hm : Real.exp (-1) ≤ ∫ y in Ioi (-ε), g y :=
        (grunbaum hg).trans (setIntegral_mono_set hg.int0.integrableOn
          (ae_of_all _ fun y => hg.nonneg y) (ae_of_all _ (Ioi_subset_Ioi (by norm_num))))
      have hm3 : (0.3678 : ℝ) ^ 3 ≤ (∫ y in Ioi (-ε), g y) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (he1.trans hm) 3
      have e1 : (1 + (-ε) ^ 2) = (1000001 / 1000000 : ℝ) := by rw [hε]; norm_num
      have hnum : (0.0497 : ℝ) ≤ (0.3678 : ℝ) ^ 3 := by norm_num
      rw [e1] at hb
      linarith
    · have hgn := iso1_neg hg
      have hb := bath_side hgn ε hγ0 (fun x hx => show g (-x) ≤ γ from hL (-x) (by linarith))
      have hm0 := grunbaum hgn
      have hsplit : ∫ y in Ioi 0, g (-y) = (∫ y in Ioc 0 ε, g (-y)) + ∫ y in Ioi ε, g (-y) := by
        rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hgn.int0.integrableOn hgn.int0.integrableOn, Ioc_union_Ioi_eq_Ioi (by norm_num)]
      have hbox : ∫ y in Ioc 0 ε, g (-y) ≤ ε * (1415 / 1000) := by
        calc ∫ y in Ioc 0 ε, g (-y) ≤ ∫ y in Ioc 0 ε, (1415 / 1000 : ℝ) :=
              setIntegral_mono_on hgn.int0.integrableOn
                (integrableOn_const (by simp) (by simp)) measurableSet_Ioc
                fun y _ => g_le hg _
          _ = ε * (1415 / 1000) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
              ring
      have hm : (0.3678 : ℝ) - ε * (1415 / 1000) ≤ ∫ y in Ioi ε, g (-y) := by linarith
      have hm3 : ((0.3678 : ℝ) - ε * (1415 / 1000)) ^ 3 ≤ (∫ y in Ioi ε, g (-y)) ^ 3 :=
        pow_le_pow_left₀ (by rw [hε]; norm_num) hm 3
      have e1 : (1 + ε ^ 2) = (1000001 / 1000000 : ℝ) := by rw [hε]; norm_num
      have hnum : (0.0491 : ℝ) ≤ ((0.3678 : ℝ) - ε * (1415 / 1000)) ^ 3 := by rw [hε]; norm_num
      rw [e1] at hb
      linarith
  nlinarith [key, hγ0]

lemma sup_rel_core (n : ℕ) {A B G0 Gs : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hG0 : 1 / 8 ≤ G0)
    (hGs : Gs ^ 2 ≤ 2) (h : A * G0 ≤ B * (2 ^ n * Gs)) : A ^ 2 ≤ 128 * 4 ^ n * B ^ 2 := by
  have h8 : A * (1 / 8) ≤ A * G0 := mul_le_mul_of_nonneg_left hG0 hA0
  have h1 : A ≤ 8 * 2 ^ n * B * Gs := by linarith
  have h2 := pow_le_pow_left₀ hA0 h1 2
  have e : (8 * 2 ^ n * B * Gs) ^ 2 = 64 * 4 ^ n * B ^ 2 * Gs ^ 2 := by
    rw [show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  rw [e] at h2
  have h3 : 64 * 4 ^ n * B ^ 2 * Gs ^ 2 ≤ 64 * 4 ^ n * B ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left hGs (by positivity)
  linarith

lemma mid_pt {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) {x w : E (n + 1)} (hx : f x ≤ f 0) :
    f w ^ (1 / 2 : ℝ) * f x ≤ f 0 ^ (1 / 2 : ℝ) * f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w) := by
  have h0 := hf.2.1
  have hmid := hf.2.2.2.2.2.2 x w (1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmid
  have hsq : f x ^ (1 / 2 : ℝ) * f x ^ (1 / 2 : ℝ) = f x := by
    rw [← Real.rpow_add' (h0 x) (by norm_num)]; norm_num
  have hxB : f x ^ (1 / 2 : ℝ) ≤ f 0 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (h0 x) hx (by norm_num)
  calc f w ^ (1 / 2 : ℝ) * f x = f x ^ (1 / 2 : ℝ) * (f x ^ (1 / 2 : ℝ) * f w ^ (1 / 2 : ℝ)) := by
        rw [← mul_assoc, hsq, mul_comm]
    _ ≤ f 0 ^ (1 / 2 : ℝ) * (f x ^ (1 / 2 : ℝ) * f w ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hxB
          (mul_nonneg (Real.rpow_nonneg (h0 x) _) (Real.rpow_nonneg (h0 w) _))
    _ ≤ f 0 ^ (1 / 2 : ℝ) * f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w) :=
        mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (h0 0) _)

lemma int_step {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1)))
    (hoff : ∀ x : E (n + 1), inner ℝ (b 0) x < 0 → f x ≤ f 0) (w : E (n + 1)) :
    f w ^ (1 / 2 : ℝ) * gm f b (-(1 / 1000)) ≤ f 0 ^ (1 / 2 : ℝ) *
      (2 ^ n * gm f b (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w))) := by
  have hA0 : 0 ≤ f w ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hf.2.1 w) _
  have hB0 : 0 ≤ f 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hf.2.1 0) _
  have hpt : ∀ z : Fin n → ℝ, f w ^ (1 / 2 : ℝ) * f (crd b (Fin.cons (-(1 / 1000)) z)) ≤
      f 0 ^ (1 / 2 : ℝ) * f ((1 / 2 : ℝ) • crd b (Fin.cons (-(1 / 1000)) z) + (1 / 2 : ℝ) • w) := by
    intro z
    have hlt : inner ℝ (b 0) (crd b (Fin.cons (-(1 / 1000)) z)) < 0 := by
      rw [inner_crd, Fin.cons_zero]; norm_num
    exact mid_pt hf (hoff _ hlt)
  have hm1 : Measurable fun z : Fin n → ℝ =>
      ENNReal.ofReal (f (crd b (Fin.cons (-(1 / 1000)) z))) :=
    (hf.1.comp ((crd_mp b).measurable.comp (meas_cons_r _))).ennreal_ofReal
  have hc : Measurable fun z : Fin n → ℝ => crd b (Fin.cons (-(1 / 1000)) z) :=
    (crd_mp b).measurable.comp (meas_cons_r _)
  have hc2 : Measurable fun z : Fin n → ℝ =>
      (1 / 2 : ℝ) • crd b (Fin.cons (-(1 / 1000)) z) + (1 / 2 : ℝ) • w :=
    (hc.const_smul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) • w)
  have hm2 : Measurable fun z : Fin n → ℝ =>
      ENNReal.ofReal (f ((1 / 2 : ℝ) • crd b (Fin.cons (-(1 / 1000)) z) + (1 / 2 : ℝ) • w)) :=
    (hf.1.comp hc2).ennreal_ofReal
  have hint := lintegral_mono (μ := volume) (fun z => ENNReal.ofReal_le_ofReal (hpt z))
  simp only [ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hB0] at hint
  rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2,
    marg_affine hf.1 b (by norm_num : (0 : ℝ) < 1 / 2) ((1 / 2 : ℝ) • w)] at hint
  have e1 : ∫⁻ z, ENNReal.ofReal (f (crd b (Fin.cons (-(1 / 1000)) z))) =
      ENNReal.ofReal (gm f b (-(1 / 1000))) := (ofReal_gm hf b _).symm
  rw [e1, ← ofReal_gm hf b] at hint
  have hpow : (((1 / 2 : ℝ)) ^ n)⁻¹ = 2 ^ n := by rw [one_div, inv_pow, inv_inv]
  have hg0 := (marg_iso hf b).nonneg
  rw [hpow, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two n),
    ← ENNReal.ofReal_mul hB0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB0 (mul_nonneg (pow_nonneg zero_le_two n) (hg0 _)))]
    at hint
  exact hint

lemma sup_rel_dir {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E (n + 1)))
    (hoff : ∀ x : E (n + 1), inner ℝ (b 0) x < 0 → f x ≤ f 0) (w : E (n + 1)) :
    f w ≤ 128 * 4 ^ n * f 0 := by
  have hg := marg_iso hf b
  have hstep := int_step hf b hoff w
  have hgs := sup_bound hg (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w))
  have hgs2 : gm f b (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w)) ^ 2 ≤ 2 := by
    have : gm f b (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w)) ^ 2 ≤
        gm f b (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w)) ^ 2 *
          (1 + (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w)) ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) (by
        linarith [sq_nonneg (1 / 2 * -(1 / 1000) + inner ℝ (b 0) ((1 / 2 : ℝ) • w))])
    linarith
  have hfin := sup_rel_core n (Real.rpow_nonneg (hf.2.1 w) _) (Real.rpow_nonneg (hf.2.1 0) _)
    (near0 hg) hgs2 hstep
  rw [sq_half (hf.2.1 w), sq_half (hf.2.1 0)] at hfin
  exact hfin

/-- LV Theorem 5.14(b) variant: `f ≤ 128·4^n f(0)`. -/
theorem sup_rel {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) (w : E (n + 1)) :
    f w ≤ 128 * 4 ^ n * f 0 := by
  have hlc := hf.2.2.2.2.2.2
  have hf0 := hf.2.1 0
  by_contra hw
  push Not at hw
  have hK : (1 : ℝ) ≤ 128 * 4 ^ n := by
    have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hw0 : f 0 < f w := lt_of_le_of_lt (le_mul_of_one_le_left hf0 hK) hw
  have hconv : Convex ℝ {x : E (n + 1) | f 0 < f x} := convex_gt hlc hf0
  have hpos : 0 < volume {x : E (n + 1) | f 0 < f x} := superlevel_pos hf hf0 hw0
  have h0C : (0 : E (n + 1)) ∉ {x : E (n + 1) | f 0 < f x} := fun h => lt_irrefl (f 0) h
  obtain ⟨θ, hθ, hsep⟩ := sep_unit hconv (interior_nonempty_of_pos hconv hpos) h0C
  obtain ⟨b, hb⟩ := exists_basis (θ := -θ) (by rw [norm_neg, hθ])
  have hoff : ∀ x : E (n + 1), inner ℝ (b 0) x < 0 → f x ≤ f 0 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h1 := hsep x hcon
    rw [hb, inner_neg_left] at hx
    rw [inner_zero_right] at h1
    linarith
  exact absurd (sup_rel_dir hf b hoff w) (not_le.mpr hw)

theorem f0_pos {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) : 0 < f 0 := by
  rcases (hf.2.1 0).eq_or_lt with h | h
  · exfalso
    have hz : ∀ x, f x = 0 := fun x =>
      le_antisymm (by have := sup_rel hf x; rw [← h, mul_zero] at this; exact this) (hf.2.1 x)
    have h1 := hf.2.2.2.1
    simp [hz] at h1
  · exact h

/-- LV Theorem 5.14(a) variant: `f ≥ 2^{-(n+1)} f(0)` on the ball of radius `1/12`. -/
theorem lower_ball {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) {v : E (n + 1)}
    (hv : ‖v‖ ≤ 1 / 12) : (1 / 2 : ℝ) ^ (n + 1) * f 0 ≤ f v := by
  have hlc := hf.2.2.2.2.2.2
  have h0 := hf.2.1
  have hf0 := f0_pos hf
  set σ : ℝ := (1 / 2) ^ (n + 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  by_contra hcon
  push Not at hcon
  have hconv : Convex ℝ {x : E (n + 1) | σ * f 0 ≤ f x} := convex_ge hlc (by positivity)
  have hpos : 0 < volume {x : E (n + 1) | σ * f 0 ≤ f x} :=
    (superlevel_pos hf (by positivity) (show σ * f 0 < f 0 by nlinarith)).trans_le
      (measure_mono fun x (hx : σ * f 0 < f x) => show σ * f 0 ≤ f x from le_of_lt hx)
  obtain ⟨θ, hθ, hsep⟩ := sep_unit hconv (interior_nonempty_of_pos hconv hpos) (v := v)
    (fun h => absurd h (not_le.mpr hcon))
  set a := inner ℝ θ v with ha
  have ha0 : 0 ≤ a := by
    have h1 := hsep 0 (show σ * f 0 ≤ f 0 by nlinarith)
    rwa [inner_zero_right] at h1
  have ha1 : a ≤ 1 / 12 := (real_inner_le_norm θ v).trans (by rw [hθ, one_mul]; exact hv)
  set a' := a + 1 / 1000 with ha'
  obtain ⟨b, hb⟩ := exists_basis hθ
  set g := gm f b with hgdef
  have hg := marg_iso hf b
  have hoff : ∀ z : Fin n → ℝ, f (crd b (Fin.cons a' z)) < σ * f 0 := by
    intro z
    by_contra h
    push Not at h
    have h1 := hsep _ h
    rw [← hb, inner_crd] at h1
    simp only [Fin.cons_zero] at h1
    linarith
  have hdbl : g (2 * a') ≤ g a' / 2 := by
    have hpt : ∀ z : Fin n → ℝ, f ((2 : ℝ) • crd b (Fin.cons a' z) + 0) ≤
        σ * f (crd b (Fin.cons a' z)) := by
      intro z
      set x := crd b (Fin.cons a' z)
      have hmid := hlc ((2 : ℝ) • x) 0 (1 / 2) (by norm_num) (by norm_num)
      have ex : (1 / 2 : ℝ) • ((2 : ℝ) • x) + (1 - 1 / 2 : ℝ) • (0 : E (n + 1)) = x := by
        rw [smul_smul, smul_zero, add_zero]; norm_num
      rw [ex] at hmid
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (h0 _) _)
        (Real.rpow_nonneg (h0 _) _)) hmid 2
      rw [mul_pow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sq_half (h0 _), sq_half hf0.le]
        at hsq
      have hx := hoff z
      rw [add_zero]
      have : f ((2 : ℝ) • x) * f 0 ≤ σ * f x * f 0 := by nlinarith [h0 x]
      exact le_of_mul_le_mul_right this hf0
    have hmz : Measurable fun z : Fin n → ℝ => ENNReal.ofReal (f (crd b (Fin.cons a' z))) :=
      (hf.1.comp ((crd_mp b).measurable.comp (meas_cons_r _))).ennreal_ofReal
    have hI := lintegral_mono (μ := volume) (fun z => ENNReal.ofReal_le_ofReal (hpt z))
    rw [marg_affine hf.1 b (by norm_num : (0 : ℝ) < 2) 0 a'] at hI
    simp_rw [ENNReal.ofReal_mul hσ0.le] at hI
    rw [lintegral_const_mul _ hmz, inner_zero_right, add_zero] at hI
    change _ ≤ ENNReal.ofReal σ * marg f b a' at hI
    rw [← ofReal_gm hf b, ← ofReal_gm hf b, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hσ0.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hσ0.le (hg.nonneg _))] at hI
    have e : (2 : ℝ) ^ n * σ = 1 / 2 := by
      rw [hσ, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hI h2n.le
    rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul, ← mul_assoc, e] at this
    linarith
  have hgx0 : 0 < g (-(1 / 1000)) := lt_of_lt_of_le (by norm_num) (near0 hg)
  have htail := tail_bound hg.meas hg.nonneg hg.lc (G := 1415 / 1000) (g_le hg)
    (by linarith : 0 < a') (by linarith : (-(1 / 1000) : ℝ) < a') hgx0 hdbl hg.int0.integrableOn
  have hgr := grunbaum hg
  have he1 := exp_neg_one_ge
  nlinarith

lemma lint_one {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (ae_of_all _ hf.2.1), hf.2.2.2.1,
    ENNReal.ofReal_one]

lemma lint_norm {d : ℕ} {f : E d → ℝ} (hf : IsoLC f) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * f x) = ENNReal.ofReal d := by
  rw [← ofReal_integral_eq_lintegral_ofReal (momn hf).1
    (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf.2.1 x)), (momn hf).2]

/-- LV Theorem 5.14(c)+(d) variant: a lower bound for `f(0)` by Markov's inequality. -/
theorem f0_lower {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) :
    1 / 2 ≤ 128 * 4 ^ n * f 0 * (2 * Real.sqrt (2 * ((n : ℝ) + 1))) ^ (n + 1) := by
  have hf0 := (f0_pos hf).le
  set R := Real.sqrt (2 * ((n : ℝ) + 1)) with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 2 * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  set K := 128 * 4 ^ n * f 0 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set Bl := Metric.ball (0 : E (n + 1)) R with hBldef
  have hBl : MeasurableSet Bl := measurableSet_ball
  have hsplit : ∫⁻ x, ENNReal.ofReal (f x) =
      (∫⁻ x in Bl, ENNReal.ofReal (f x)) + ∫⁻ x in Blᶜ, ENNReal.ofReal (f x) :=
    (lintegral_add_compl (μ := volume) (fun x => ENNReal.ofReal (f x)) hBl).symm
  have hin : ∫⁻ x in Bl, ENNReal.ofReal (f x) ≤ ENNReal.ofReal K * volume Bl := by
    calc ∫⁻ x in Bl, ENNReal.ofReal (f x) ≤ ∫⁻ x in Bl, ENNReal.ofReal K :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sup_rel hf x)
      _ = ENNReal.ofReal K * volume Bl := by rw [setLIntegral_const]
  have hc0 : (0 : ℝ) ≤ (2 * ((n : ℝ) + 1))⁻¹ := by positivity
  have hmeas : Measurable fun x : E (n + 1) => ENNReal.ofReal (‖x‖ ^ 2 * f x) :=
    ((continuous_norm.pow 2).measurable.mul hf.1).ennreal_ofReal
  have hout : ∫⁻ x in Blᶜ, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (1 / 2) := by
    calc ∫⁻ x in Blᶜ, ENNReal.ofReal (f x)
        ≤ ∫⁻ x in Blᶜ, ENNReal.ofReal ((2 * ((n : ℝ) + 1))⁻¹ * (‖x‖ ^ 2 * f x)) := by
          refine setLIntegral_mono' hBl.compl fun x hx => ENNReal.ofReal_le_ofReal ?_
          have h1 : R ≤ ‖x‖ := by simpa [Bl] using hx
          have h2 : 2 * ((n : ℝ) + 1) ≤ ‖x‖ ^ 2 := by rw [← hR2]; exact pow_le_pow_left₀ hR.le h1 2
          have h3 : 1 ≤ (2 * ((n : ℝ) + 1))⁻¹ * ‖x‖ ^ 2 := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
          nlinarith [hf.2.1 x]
      _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * ((n : ℝ) + 1))⁻¹ * (‖x‖ ^ 2 * f x)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((2 * ((n : ℝ) + 1))⁻¹) * ENNReal.ofReal ((n + 1 : ℕ) : ℝ) := by
          simp_rw [ENNReal.ofReal_mul hc0]
          rw [lintegral_const_mul _ hmeas, lint_norm hf]
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hc0]; congr 1; push_cast; field_simp
  have hvol := vol_ball_le (d := n + 1) hR.le
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K * ENNReal.ofReal ((2 * R) ^ (n + 1)) +
      ENNReal.ofReal (1 / 2) := by
    rw [← lint_one hf, hsplit]
    exact add_le_add (hin.trans (mul_le_mul' le_rfl hvol)) hout
  rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- An upper bound for `f(0)` from the lower bound on a ball. -/
theorem f0_upper {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) :
    (1 / 2 : ℝ) ^ (n + 1) * f 0 * (1 / (6 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1) ≤ 1 := by
  have hf0 := (f0_pos hf).le
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  set c := (1 / 2 : ℝ) ^ (n + 1) * f 0 with hc
  have hc0 : 0 ≤ c := by positivity
  have hvol := vol_ball_ge (d := n + 1) (by omega) (r := 1 / 12) (by norm_num)
  have e : (2 * (1 / 12) / Real.sqrt ((n + 1 : ℕ) : ℝ)) = 1 / (6 * Real.sqrt ((n : ℝ) + 1)) := by
    push_cast; field_simp; ring
  rw [e] at hvol
  have h1 : ENNReal.ofReal c * ENNReal.ofReal ((1 / (6 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1)) ≤ 1 := by
    calc ENNReal.ofReal c * ENNReal.ofReal ((1 / (6 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1))
        ≤ ENNReal.ofReal c * volume (Metric.ball (0 : E (n + 1)) (1 / 12)) :=
          mul_le_mul' le_rfl hvol
      _ = ∫⁻ x in Metric.ball (0 : E (n + 1)) (1 / 12), ENNReal.ofReal c := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in Metric.ball (0 : E (n + 1)) (1 / 12), ENNReal.ofReal (f x) :=
          setLIntegral_mono' measurableSet_ball fun x hx =>
            ENNReal.ofReal_le_ofReal (lower_ball hf (le_of_lt (mem_ball_zero_iff.mp hx)))
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) := setLIntegral_le_lintegral _ _
      _ = 1 := lint_one hf
  rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
  exact h1

/-! ## Ray estimate, the envelope and the numerical constants -/

theorem ray_small {n : ℕ} {f : E (n + 1) → ℝ} (hf : IsoLC f) {u : E (n + 1)} (hu : ‖u‖ = 1)
    {m r : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ (1 / 2 : ℝ) ^ (n + 1) * f 0) (hr : 1 / 12 ≤ r)
    (hfr : m ≤ f (r • u)) :
    ((r - 1 / 12) / 2) ^ 2 * m * (1 / (12 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1) ≤ (n : ℝ) + 1 := by
  have hlc := hf.2.2.2.2.2.2
  set c : E (n + 1) := (r / 2) • u with hc
  have hcn : ‖c‖ = r / 2 := by
    rw [hc, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hpt : ∀ y ∈ Metric.ball c (1 / 24), ((r - 1 / 12) / 2) ^ 2 * m ≤ ‖y‖ ^ 2 * f y := by
    intro y hy
    have hy' : ‖y - c‖ < 1 / 24 := by rw [← dist_eq_norm]; exact hy
    have e2 : (2 : ℝ) • y - r • u = (2 : ℝ) • (y - c) := by
      rw [hc, smul_sub, smul_smul, show (2 : ℝ) * (r / 2) = r by ring]
    have h2 : ‖(2 : ℝ) • y - r • u‖ ≤ 1 / 12 := by
      rw [e2, norm_smul, Real.norm_two]; linarith
    have hlow := lower_ball hf h2
    have hmid := hlc (r • u) ((2 : ℝ) • y - r • u) (1 / 2) (by norm_num) (by norm_num)
    have ey : (1 / 2 : ℝ) • (r • u) + (1 - 1 / 2 : ℝ) • ((2 : ℝ) • y - r • u) = y := by module
    rw [ey] at hmid
    have hfy : m ≤ f y :=
      (lc_weak hm0 hfr (hm.trans hlow) (by norm_num) (by norm_num)).trans hmid
    have hny : (r - 1 / 12) / 2 ≤ ‖y‖ := by
      have h1 := norm_sub_norm_le c y
      rw [norm_sub_rev] at h1
      linarith
    have hny0 : 0 ≤ (r - 1 / 12) / 2 := by linarith
    calc ((r - 1 / 12) / 2) ^ 2 * m ≤ ‖y‖ ^ 2 * m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hny0 hny 2) hm0
      _ ≤ ‖y‖ ^ 2 * f y := mul_le_mul_of_nonneg_left hfy (sq_nonneg _)
  have hvol : ENNReal.ofReal ((1 / (12 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1)) ≤
      volume (Metric.ball c (1 / 24)) := by
    rw [Measure.addHaar_ball_center]
    have h := vol_ball_ge (d := n + 1) (by omega) (r := 1 / 24) (by norm_num)
    have e : 2 * (1 / 24) / Real.sqrt ((n + 1 : ℕ) : ℝ) = 1 / (12 * Real.sqrt ((n : ℝ) + 1)) := by
      push_cast; field_simp; ring
    rwa [e] at h
  set K0 := ((r - 1 / 12) / 2) ^ 2 * m with hK0def
  have hK0 : 0 ≤ K0 := mul_nonneg (sq_nonneg _) hm0
  have h1 : ENNReal.ofReal K0 * ENNReal.ofReal ((1 / (12 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1)) ≤
      ENNReal.ofReal ((n + 1 : ℕ) : ℝ) := by
    calc _ ≤ ENNReal.ofReal K0 * volume (Metric.ball c (1 / 24)) := mul_le_mul' le_rfl hvol
      _ = ∫⁻ x in Metric.ball c (1 / 24), ENNReal.ofReal K0 := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in Metric.ball c (1 / 24), ENNReal.ofReal (‖x‖ ^ 2 * f x) :=
          setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal (hpt x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * f x) := setLIntegral_le_lintegral _ _
      _ = _ := lint_norm hf
  rw [← ENNReal.ofReal_mul hK0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  push_cast at h1
  exact h1

lemma rpow_half_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : x ^ ((k : ℝ) / 2) = (Real.sqrt x) ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

lemma P_eq (n : ℕ) : densityPrefactor (n + 1) =
    2 ^ (8 * (n + 1)) * (Real.sqrt ((n : ℝ) + 1)) ^ (n + 1) * Real.exp 1 := by
  unfold densityPrefactor
  rw [rpow_half_eq (by positivity) (n + 1)]
  push_cast; ring

lemma a_eq (n : ℕ) : densityDecay (n + 1) =
    (2 ^ (7 * (n + 1)) * (2 * (n : ℝ) * (Real.sqrt (20 * (n : ℝ))) ^ n))⁻¹ := by
  unfold densityDecay
  have e : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [e, rpow_half_eq (by positivity) n]

lemma num_pow1 (n : ℕ) (hn : 1 ≤ n) :
    1 + 16 * 17 ^ (n + 1) * ((n : ℝ) + 1) ≤ 2 ^ (7 * (n + 1)) * n * 3 ^ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h17 : (1 : ℝ) ≤ 17 ^ n := one_le_pow₀ (by norm_num)
  have h22 : (22 : ℝ) ≤ 22 ^ n := by
    calc (22 : ℝ) = 22 ^ 1 := by norm_num
      _ ≤ 22 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h384 : (17 : ℝ) ^ n * 22 ^ n ≤ 384 ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have e1 : (2 : ℝ) ^ (7 * (n + 1)) * n * 3 ^ n = 128 * n * 384 ^ n := by
    rw [show (384 : ℝ) = 2 ^ 7 * 3 by norm_num, mul_pow, ← pow_mul]; ring
  have hp : (17 : ℝ) ^ n ≤ n * 17 ^ n := le_mul_of_one_le_left (by positivity) hn'
  have hq : 0 ≤ (n : ℝ) * 17 ^ n := by positivity
  rw [e1]
  calc 1 + 16 * 17 ^ (n + 1) * ((n : ℝ) + 1) = 1 + 272 * (n * 17 ^ n) + 272 * 17 ^ n := by ring
    _ ≤ 2816 * (n * 17 ^ n) := by linarith
    _ = 128 * n * (17 ^ n * 22) := by ring
    _ ≤ 128 * n * (17 ^ n * 22 ^ n) := by gcongr
    _ ≤ 128 * n * 384 ^ n := by gcongr

lemma num_pow2 (n : ℕ) (hn : 1 ≤ n) :
    128 * 4 ^ n * (12 : ℝ) ^ (n + 1) ≤ 1.6 * 256 ^ (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h : (48 : ℝ) ^ k ≤ 256 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have e : (4 : ℝ) ^ (k + 1) * 12 ^ (k + 1 + 1) = 576 * 48 ^ k := by
    rw [show (48 : ℝ) = 4 * 12 by norm_num, mul_pow]; ring
  have e2 : (256 : ℝ) ^ (k + 1 + 1) = 65536 * 256 ^ k := by ring
  rw [mul_assoc, e, e2]
  have : (0 : ℝ) ≤ 48 ^ k := by positivity
  linarith

lemma exp_half_ge : (1.6 : ℝ) ≤ Real.exp (1 / 2) := by
  by_contra h
  push Not at h
  have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h1 : Real.exp 1 < 1.6 * 1.6 := by
    rw [he]; exact mul_lt_mul'' h h (Real.exp_pos _).le (Real.exp_pos _).le
  have := Real.exp_one_gt_d9
  linarith

lemma num_V2 (n : ℕ) (hn : 1 ≤ n) :
    densityDecay (n + 1) *
      (1 + 16 * Real.sqrt ((n : ℝ) + 1) * (17 * Real.sqrt ((n : ℝ) + 1)) ^ (n + 1)) ≤ 1 / 2 := by
  rw [a_eq]
  set s := Real.sqrt ((n : ℝ) + 1) with hsdef
  set t := Real.sqrt (20 * (n : ℝ)) with htdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 20 * n := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hts : 3 * s ≤ t := by
    have h1 : (3 * s) ^ 2 ≤ t ^ 2 := by rw [mul_pow, hs2, ht2]; nlinarith
    nlinarith [sq_nonneg (3 * s - t), sq_nonneg (3 * s + t)]
  have htn : (3 * s) ^ n ≤ t ^ n := pow_le_pow_left₀ (by positivity) hts n
  have hsn : 1 ≤ s ^ n := one_le_pow₀ hs1
  have hR : 1 + 16 * s * (17 * s) ^ (n + 1) = 1 + 16 * 17 ^ (n + 1) * ((n : ℝ) + 1) * s ^ n := by
    rw [mul_pow, ← hs2]; ring
  have htpos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hD : 0 < 2 ^ (7 * (n + 1)) * (2 * (n : ℝ) * t ^ n) := by positivity
  rw [hR, inv_mul_le_iff₀ hD]
  have key := num_pow1 n hn
  have hX : 0 ≤ 16 * 17 ^ (n + 1) * ((n : ℝ) + 1) := by positivity
  calc 1 + 16 * 17 ^ (n + 1) * ((n : ℝ) + 1) * s ^ n
      ≤ (1 + 16 * 17 ^ (n + 1) * ((n : ℝ) + 1)) * s ^ n := by nlinarith
    _ ≤ (2 ^ (7 * (n + 1)) * n * 3 ^ n) * s ^ n := by gcongr
    _ = 2 ^ (7 * (n + 1)) * n * (3 * s) ^ n := by rw [mul_pow]; ring
    _ ≤ 2 ^ (7 * (n + 1)) * n * t ^ n := by gcongr
    _ = 2 ^ (7 * (n + 1)) * (2 * (n : ℝ) * t ^ n) * (1 / 2) := by ring

lemma num_V3 (n : ℕ) (hn : 1 ≤ n) :
    128 * 4 ^ n * (12 * Real.sqrt ((n : ℝ) + 1)) ^ (n + 1) * Real.exp (1 / 2) ≤
      densityPrefactor (n + 1) := by
  rw [P_eq]
  set s := Real.sqrt ((n : ℝ) + 1)
  have hs : 0 < s ^ (n + 1) := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have he16 := exp_half_ge
  have key := num_pow2 n hn
  have e8 : (2 : ℝ) ^ (8 * (n + 1)) = 256 ^ (n + 1) := by rw [pow_mul]; norm_num
  rw [e8, he, mul_pow]
  have hE : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have h1 : 128 * 4 ^ n * 12 ^ (n + 1) ≤ Real.exp (1 / 2) * 256 ^ (n + 1) := by
    have : (0 : ℝ) ≤ 256 ^ (n + 1) := by positivity
    nlinarith
  calc 128 * 4 ^ n * (12 ^ (n + 1) * s ^ (n + 1)) * Real.exp (1 / 2)
      = (128 * 4 ^ n * 12 ^ (n + 1)) * (s ^ (n + 1) * Real.exp (1 / 2)) := by ring
    _ ≤ (Real.exp (1 / 2) * 256 ^ (n + 1)) * (s ^ (n + 1) * Real.exp (1 / 2)) := by gcongr
    _ = 256 ^ (n + 1) * s ^ (n + 1) * (Real.exp (1 / 2) * Real.exp (1 / 2)) := by ring

lemma num_V1 (n : ℕ) :
    (n : ℝ) + 1 <
      ((1 + 16 * Real.sqrt ((n : ℝ) + 1) * (17 * Real.sqrt ((n : ℝ) + 1)) ^ (n + 1) - 1 / 12) / 2) ^ 2 *
        ((1 / 2 : ℝ) ^ (n + 1) *
          (1 / (2 * (128 * 4 ^ n) * (2 * Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1)) ^ (n + 1)))) *
        (1 / (12 * Real.sqrt ((n : ℝ) + 1))) ^ (n + 1) := by
  set s := Real.sqrt ((n : ℝ) + 1) with hsdef
  set q := Real.sqrt 2 with hqdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  have hq15 : q < 1.5 := by rw [hqdef, Real.sqrt_lt' (by norm_num)]; norm_num
  set A := (17 * s) ^ (n + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hge : 8 * s * A ≤ (1 + 16 * s * A - 1 / 12) / 2 := by linarith
  have hge2 : (8 * s * A) ^ 2 ≤ ((1 + 16 * s * A - 1 / 12) / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  have hid : ∀ t v w : ℝ, (8 * s * t ^ (n + 1)) ^ 2 * ((1 / 2 : ℝ) ^ (n + 1) *
      (1 / (2 * (128 * 4 ^ n) * v ^ (n + 1)))) * (1 / w) ^ (n + 1) =
      s ^ 2 * ((t ^ 2) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) * (1 / (4 ^ (n + 1) * v ^ (n + 1))) *
        (1 / w) ^ (n + 1)) := by
    intro t v w; ring
  have hY : (17 * s) ^ 2 * (1 / 2 : ℝ) * (1 / (4 * (2 * q * s))) * (1 / (12 * s)) =
      289 / (192 * q) := by
    field_simp; ring
  have hY1 : 1 < 289 / (192 * q) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hpow : 1 < (289 / (192 * q)) ^ (n + 1) := one_lt_pow₀ hY1 (by omega)
  set m := (1 / 2 : ℝ) ^ (n + 1) * (1 / (2 * (128 * 4 ^ n) * (2 * q * s) ^ (n + 1))) with hm
  have hm0 : 0 ≤ m := by positivity
  have hB0 : 0 ≤ (1 / (12 * s)) ^ (n + 1) := by positivity
  have hmerge : ((17 * s) ^ 2) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) *
      (1 / (4 ^ (n + 1) * (2 * q * s) ^ (n + 1))) * (1 / (12 * s)) ^ (n + 1) =
      ((17 * s) ^ 2 * (1 / 2 : ℝ) * (1 / (4 * (2 * q * s))) * (1 / (12 * s))) ^ (n + 1) := by
    simp only [mul_pow, one_div_pow] <;> ring
  have hcore : (8 * s * A) ^ 2 * m * (1 / (12 * s)) ^ (n + 1) =
      ((n : ℝ) + 1) * (289 / (192 * q)) ^ (n + 1) := by
    rw [hA, hm, hid (17 * s) (2 * q * s) (12 * s), hmerge, hY, hs2]
  calc (n : ℝ) + 1 < ((n : ℝ) + 1) * (289 / (192 * q)) ^ (n + 1) :=
        lt_mul_of_one_lt_right (by positivity) hpow
    _ = (8 * s * A) ^ 2 * m * (1 / (12 * s)) ^ (n + 1) := hcore.symm
    _ ≤ ((1 + 16 * s * A - 1 / 12) / 2) ^ 2 * m * (1 / (12 * s)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hge2 hm0) hB0

/-- **Exponential envelope** (Balcan–Long form with the statement's constants). -/
theorem envelope {n : ℕ} (hn : 1 ≤ n) {f : E (n + 1) → ℝ} (hf : IsoLC f) {u : E (n + 1)}
    (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    f (r • u) ≤ densityPrefactor (n + 1) * Real.exp (-(densityDecay (n + 1) * r)) := by
  have hlc := hf.2.2.2.2.2.2
  set s := Real.sqrt ((n : ℝ) + 1) with hsdef
  set q := Real.sqrt 2 with hqdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  set K : ℝ := 128 * 4 ^ n with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set σ : ℝ := (1 / 2) ^ (n + 1) with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hf0 := f0_pos hf
  have hX : 0 < (2 * q * s) ^ (n + 1) := pow_pos (mul_pos (mul_pos two_pos hq0) hs0) _
  -- lower bound for f(0)
  set c0 := 1 / (2 * K * (2 * q * s) ^ (n + 1)) with hc0def
  have hc0pos : 0 < c0 := by rw [hc0def]; exact one_div_pos.mpr (mul_pos (mul_pos two_pos hK0) hX)
  have hc0 : c0 ≤ f 0 := by
    have h := f0_lower hf
    have e : Real.sqrt (2 * ((n : ℝ) + 1)) = q * s := Real.sqrt_mul (by norm_num) _
    rw [e] at h
    rw [hc0def, div_le_iff₀ (mul_pos (mul_pos two_pos hK0) hX), hK,
      show 2 * q * s = 2 * (q * s) by ring]
    linarith
  -- upper bound for f(0)
  have hF0 : f 0 ≤ (12 * s) ^ (n + 1) := by
    have h := f0_upper hf
    rw [← hsdef] at h
    have e : (1 / 2 : ℝ) ^ (n + 1) * (1 / (6 * s)) ^ (n + 1) * (12 * s) ^ (n + 1) = 1 := by
      rw [← mul_pow, ← mul_pow, show (1 / 2 : ℝ) * (1 / (6 * s)) * (12 * s) = 1 by field_simp; ring,
        one_pow]
    have hB : 0 ≤ (12 * s) ^ (n + 1) := by positivity
    calc f 0 = ((1 / 2 : ℝ) ^ (n + 1) * f 0 * (1 / (6 * s)) ^ (n + 1)) * (12 * s) ^ (n + 1) := by
          rw [show (1 / 2 : ℝ) ^ (n + 1) * f 0 * (1 / (6 * s)) ^ (n + 1) * (12 * s) ^ (n + 1) =
            f 0 * ((1 / 2 : ℝ) ^ (n + 1) * (1 / (6 * s)) ^ (n + 1) * (12 * s) ^ (n + 1)) by ring, e,
            mul_one]
      _ ≤ 1 * (12 * s) ^ (n + 1) := mul_le_mul_of_nonneg_right h hB
      _ = (12 * s) ^ (n + 1) := one_mul _
  set Ms := K * (12 * s) ^ (n + 1) with hMs
  have hMs0 : 0 ≤ Ms := by rw [hMs]; positivity
  have hsup : ∀ x, f x ≤ Ms := fun x =>
    (sup_rel hf x).trans (mul_le_mul_of_nonneg_left hF0 hK0.le)
  have hf0Ms : f 0 ≤ Ms := hsup 0
  set m := σ * c0 with hmdef
  have hm0 : 0 < m := mul_pos hσ0 hc0pos
  have hm : m ≤ σ * f 0 := mul_le_mul_of_nonneg_left hc0 hσ0.le
  set R := 1 + 16 * s * (17 * s) ^ (n + 1) with hRdef
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hR12 : 1 / 12 ≤ R := by
    have : 0 ≤ 16 * s * (17 * s) ^ (n + 1) := by positivity
    rw [hRdef]; linarith
  -- the ray has left the level `m` at radius `R`
  have hRu : f (R • u) < m := by
    by_contra h
    push Not at h
    have h1 := ray_small hf hu hm0.le hm hR12 h
    have h2 := num_V1 n
    rw [← hsdef] at h1
    rw [← hsdef, ← hqdef] at h2
    have hmeq : (1 / 2 : ℝ) ^ (n + 1) * (1 / (2 * (128 * 4 ^ n) * (2 * q * s) ^ (n + 1))) = m := rfl
    rw [hmeq, ← hRdef] at h2
    linarith
  -- exponential decay beyond `R`
  have hdecay : ∀ r, R ≤ r → f (r • u) ≤ f 0 * σ ^ (r / R) := by
    intro r hr
    rcases hr.eq_or_lt with hEq | hrlt
    · rw [← hEq, div_self hRpos.ne', Real.rpow_one]; linarith
    · have hr0 : 0 < r := hRpos.trans hrlt
      set t := R / r with ht
      have ht0 : 0 < t := div_pos hRpos hr0
      have ht1 : t < 1 := (div_lt_one hr0).mpr hrlt
      have h1 := hlc (r • u) 0 t ht0 ht1
      rw [smul_zero, add_zero, smul_smul, show t * r = R by rw [ht, div_mul_cancel₀ R hr0.ne']]
        at h1
      by_contra hcon
      push Not at hcon
      have hA : (f 0 * σ ^ (r / R)) ^ t < f (r • u) ^ t :=
        Real.rpow_lt_rpow (mul_nonneg hf0.le (Real.rpow_nonneg hσ0.le _)) hcon ht0
      have hval : (f 0 * σ ^ (r / R)) ^ t * f 0 ^ (1 - t) = σ * f 0 := by
        rw [Real.mul_rpow hf0.le (Real.rpow_nonneg hσ0.le _), ← Real.rpow_mul hσ0.le,
          show r / R * t = 1 by
            rw [ht, div_mul_div_comm, mul_comm r R, div_self (mul_pos hRpos hr0).ne'],
          Real.rpow_one, mul_right_comm, ← Real.rpow_add hf0, show t + (1 - t) = 1 by ring,
          Real.rpow_one]
        ring
      have : σ * f 0 < f (r • u) ^ t * f 0 ^ (1 - t) := by
        rw [← hval]; exact mul_lt_mul_of_pos_right hA (Real.rpow_pos_of_pos hf0 _)
      linarith
  -- constants
  set a := densityDecay (n + 1) with ha
  set P := densityPrefactor (n + 1) with hP
  have haR : a * R ≤ 1 / 2 := num_V2 n hn
  have hMsP : Ms * Real.exp (1 / 2) ≤ P := num_V3 n hn
  have ha0 : 0 ≤ a := by
    rw [ha, a_eq]
    positivity
  have hMsP' : Ms ≤ P :=
    (le_mul_of_one_le_right hMs0 (Real.one_le_exp (by norm_num))).trans hMsP
  have hP0 : 0 ≤ P := hMs0.trans hMsP'
  rcases le_or_gt r R with hrR | hrR
  · calc f (r • u) ≤ Ms := hsup _
      _ ≤ P * Real.exp (-(1 / 2)) := by
          rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]; exact hMsP
      _ ≤ P * Real.exp (-(a * r)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP0
          have : a * r ≤ a * R := mul_le_mul_of_nonneg_left hrR ha0
          linarith
  · have hr0 : 0 < r := hRpos.trans hrR
    calc f (r • u) ≤ f 0 * σ ^ (r / R) := hdecay r hrR.le
      _ ≤ Ms * Real.exp (-(a * r)) := by
          refine mul_le_mul hf0Ms ?_ (Real.rpow_nonneg hσ0.le _) (le_trans hf0.le hf0Ms)
          rw [Real.rpow_def_of_pos hσ0]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log σ = -((n + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [hσ, Real.log_pow, one_div, Real.log_inv]; ring
          rw [hlog]
          have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have h1 : a * r ≤ r / (2 * R) := by
            rw [le_div_iff₀ (mul_pos two_pos hRpos)]
            have := mul_le_mul_of_nonneg_left haR (by linarith : (0 : ℝ) ≤ 2 * r)
            linarith
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have h2 : r / (2 * R) ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 * (r / R) := by
            have hrR0 : 0 ≤ r / R := div_nonneg hr0.le hRpos.le
            rw [show r / (2 * R) = (1 / 2) * (r / R) by ring]
            have : (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 :=
              le_trans hl2.le (le_mul_of_one_le_left (Real.log_nonneg one_le_two) hn1)
            exact mul_le_mul_of_nonneg_right this hrR0
          linarith
      _ ≤ P * Real.exp (-(a * r)) := mul_le_mul_of_nonneg_right hMsP' (Real.exp_pos _).le

/-! ## Polar identity (from wBL, built on our proofs/mo-501201.lean) -/

section Polar

open Filter Real ProbabilityTheory

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : E n) 1
noncomputable abbrev radialMeasure (n : ℕ) := Measure.volumeIoiPow (n - 1)

/-- The angular part of a weighted Lebesgue measure (copied from our proofs/mo-501201.lean). -/
lemma polar_density {n : ℕ} (hn : 1 ≤ n) {g : E n → ℝ≥0∞} (hg : Measurable g) :
    ((volume : Measure (E n)).withDensity g).map (fun z => ‖z‖⁻¹ • z) =
      ((volume : Measure (E n)).toSphere.withDensity
        (fun u => ∫⁻ r : Ioi (0 : ℝ), g (r.val • (u : E n)) ∂radialMeasure n)).map Subtype.val := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ : Measure (E n) := volume
  let P := homeomorphUnitSphereProd (E n)
  have hp : MeasurePreserving P (μ.comap Subtype.val) (μ.toSphere.prod (radialMeasure n)) := by
    simpa [radialMeasure, μ, P, finrank_euclideanSpace_fin] using
      μ.measurePreserving_homeomorphUnitSphereProd
  have hi := hp.symm P.toMeasurableEquiv
  have hd : Measurable (fun z : E n => ‖z‖⁻¹ • z) := by fun_prop
  have hm : Measurable (fun p : UnitSphere n × Ioi (0 : ℝ) => g (p.2.val • (p.1 : E n))) :=
    hg.comp (by fun_prop)
  apply Measure.ext
  intro s hs
  let U := (fun z : E n => ‖z‖⁻¹ • z) ⁻¹' s
  have hU : MeasurableSet U := hs.preimage hd
  rw [Measure.map_apply hd hs, withDensity_apply _ hU, ← lintegral_indicator hU,
    Measure.map_apply measurable_subtype_coe hs,
    withDensity_apply _ (hs.preimage measurable_subtype_coe), ← lintegral_indicator (hs.preimage measurable_subtype_coe)]
  change (∫⁻ z, U.indicator g z ∂μ) = _
  conv_lhs =>
    rw [← restrict_compl_singleton (μ := μ) (0 : E n)]
  rw [
    ← lintegral_subtype_comap ((measurableSet_singleton (0 : E n)).compl),
    ← hi.lintegral_comp_emb P.symm.measurableEmbedding,
    lintegral_prod _ (by fun_prop (disch := assumption))]
  congr 1
  funext u
  have hat (r : Ioi (0 : ℝ)) : (P.symm (u, r)).val ∈ U ↔ (u : E n) ∈ s := by
    change ‖(P.symm (u, r)).val‖⁻¹ • (P.symm (u, r)).val ∈ s ↔ _
    rw [← homeomorphUnitSphereProd_apply_fst_coe]
    change ((P (P.symm (u, r))).1 : E n) ∈ s ↔ _
    rw [P.apply_symm_apply]
  by_cases hu : u ∈ Subtype.val ⁻¹' s
  · rw [indicator_of_mem hu]
    refine lintegral_congr fun r => ?_
    change U.indicator g (↑(P.symm (u, r))) = _
    rw [indicator_of_mem ((hat r).mpr hu)]
    exact congrArg g (homeomorphUnitSphereProd_symm_apply_coe (E n) (u, r))
  · rw [indicator_of_notMem hu, ← lintegral_zero (μ := radialMeasure n)]
    refine lintegral_congr fun r => ?_
    change U.indicator g (↑(P.symm (u, r))) = _
    exact indicator_of_notMem (fun hr => hu ((hat r).mp hr)) _

lemma pi_gauss (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin d → ℝ, (Set.univ.pi s).indicator
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  simp_rw [hind]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) x := fun i x =>
    indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 1 y) x
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [volume_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [gaussianReal_apply 0 one_ne_zero, ofReal_integral_eq_lintegral_ofReal (hint i)
        (Eventually.of_forall (hnn i)), ← lintegral_indicator (hs i)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ s i
      · simp [indicator_of_mem hx, gaussianPDF]
      · simp [indicator_of_notMem hx]
    · intro i _
      exact integral_nonneg (hnn i)
  · rw [volume_pi]
    exact Integrable.fintype_prod_dep (f := fun i => (s i).indicator (gaussianPDFReal 0 1))
      (μ := fun _ : Fin d => (volume : Measure ℝ)) hint
  · exact Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hnn i (x i)

/-- The standard Gaussian on `E d` has a radial density. -/
lemma gauss_density (d : ℕ) :
    stdGaussian (E d) = (volume : Measure (E d)).withDensity
      (fun x => ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-‖x‖ ^ 2 / 2))) := by
  rw [← map_pi_eq_stdGaussian, pi_gauss]
  ext s hs
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hme : MeasurableEmbedding (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [Measure.map_apply hmp.measurable hs, withDensity_apply _ (hmp.measurable hs),
    withDensity_apply _ hs, ← hmp.setLIntegral_comp_preimage_emb hme]
  refine lintegral_congr fun x => ?_
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 2
  simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]

/-- The radial constant of the Gaussian. -/
def gc (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-(r : ℝ) ^ 2 / 2)) ∂radialMeasure d

lemma sphere_law (d : ℕ) (hd : 1 ≤ d) :
    (stdGaussian (E d)).map (fun x => ‖x‖⁻¹ • x) =
      ((volume : Measure (E d)).toSphere.withDensity (fun _ => gc d)).map Subtype.val := by
  rw [gauss_density, polar_density hd (by fun_prop)]
  congr 2
  funext u
  unfold gc
  refine lintegral_congr fun r => ?_
  have hu : ‖(u : E d)‖ = 1 := by simp
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos r.property]

lemma radial_eq {n : ℕ} {g : E n → ℝ} (hg : Measurable g) (x : E n) :
    (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (g (r.val • x)) ∂radialMeasure n) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • x)) := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (g (r • x)) :=
    (hg.comp (measurable_id.smul_const x)).ennreal_ofReal
  unfold radialMeasure Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (show Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (g ((r : ℝ) • x)) from
      hm.comp measurable_subtype_coe)]
  change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ (n - 1)) *
        ENNReal.ofReal (g ((r : ℝ) • x)) ∂(volume.comap Subtype.val)) = _
  rw [lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • x)))]

def direction {d : ℕ} (x : E d) : E d := ‖x‖⁻¹ • x
def uniformSphere (d : ℕ) : Measure (E d) := (stdGaussian (E d)).map direction
def sphereArea (d : ℕ) : ℝ := (d : ℝ) * (volume (Metric.ball (0 : E d) 1)).toReal
def projectedDensity {d : ℕ} (f : E d → ℝ) (u : E d) : ℝ :=
  sphereArea d * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * f (r • u)

lemma conj1 {d : ℕ} (hd : 0 < d) {f : E d → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    ((volume : Measure (E d)).withDensity (fun x => ENNReal.ofReal (f x))).map direction =
      (uniformSphere d).withDensity (fun u => ENNReal.ofReal (projectedDensity f u)) := by
  have hd1 : 1 ≤ d := hd
  set σ := (volume : Measure (E d)).toSphere with hσ
  set D : UnitSphere d → ℝ≥0∞ := fun u =>
    ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (f (r.val • (u : E d))) ∂radialMeasure d with hDdef
  have hL := polar_density hd1 (g := fun x => ENNReal.ofReal (f x)) hfm.ennreal_ofReal
  have hU : uniformSphere d = (σ.withDensity (fun _ => gc d)).map Subtype.val := sphere_law d hd1
  have hσu : σ univ = (d : ℝ≥0∞) * volume (Metric.ball (0 : E d) 1) := by
    rw [hσ, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  have hσfin : σ univ ≠ ⊤ := by
    rw [hσu]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have hc : gc d * σ univ = 1 := by
    have hprob : IsProbabilityMeasure (uniformSphere d) := by
      unfold uniformSphere direction
      exact Measure.isProbabilityMeasure_map (by fun_prop)
    have h1 := hprob.measure_univ
    rw [hU, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const] at h1
    exact h1
  have hDm : Measurable D := by
    have : Measurable (Function.uncurry fun (u : UnitSphere d) (r : Ioi (0 : ℝ)) =>
        ENNReal.ofReal (f (r.val • (u : E d)))) := by
      refine (hfm.comp ?_).ennreal_ofReal
      exact (measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst)
    exact this.lintegral_prod_right'
  have hDint : ∫⁻ u, D u ∂σ = 1 := by
    have h := congrArg (fun μ : Measure (E d) => μ univ) hL
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h, ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0), hf1,
      ENNReal.ofReal_one]
  have hfin : ∀ᵐ u ∂σ, D u < ⊤ := ae_lt_top hDm (by rw [hDint]; exact ENNReal.one_ne_top)
  have key : ∀ u : UnitSphere d, D u < ⊤ →
      D u = gc d * ENNReal.ofReal (projectedDensity f u) := by
    intro u hu
    have hr := radial_eq hfm (u : E d)
    have hlt : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * f (r • (u : E d))) < ⊤ := by
      have e : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * f (r • (u : E d))) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (f (r • (u : E d))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 => ?_
        rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr0) _)]
      rw [e, ← hr]
      exact hu
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r => r ^ (d - 1) * f (r • (u : E d)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr0
      exact mul_nonneg (pow_nonneg (le_of_lt hr0) _) (hf0 _)
    have hmeas : Measurable fun r : ℝ => r ^ (d - 1) * f (r • (u : E d)) :=
      (measurable_id.pow_const _).mul (hfm.comp (measurable_id.smul_const _))
    have hint : IntegrableOn (fun r : ℝ => r ^ (d - 1) * f (r • (u : E d))) (Ioi 0) :=
      ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩
    have hDu : D u = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (r • (u : E d))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
      change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (f (r.val • (u : E d))) ∂radialMeasure d) = _
      rw [hr]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 => ?_
      rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr0) _)]
    have hA : ENNReal.ofReal (sphereArea d) = σ univ := by
      rw [hσu, sphereArea, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hDu, projectedDensity, ENNReal.ofReal_mul (by
      rw [sphereArea]; exact mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg), hA, ← mul_assoc, hc,
      one_mul]
  rw [show (direction : E d → E d) = fun z => ‖z‖⁻¹ • z from rfl, hL, hU]
  ext s hs
  have hpm : Measurable fun u : E d => ENNReal.ofReal (projectedDensity f u) := by
    unfold projectedDensity
    refine (measurable_const.mul ?_).ennreal_ofReal
    have : Measurable (Function.uncurry fun (u : E d) (r : ℝ) => r ^ (d - 1) * f (r • u)) := by
      exact ((measurable_snd.pow_const _).mul (hfm.comp (measurable_snd.smul measurable_fst)))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  rw [Measure.map_apply measurable_subtype_coe hs, withDensity_apply _ (measurable_subtype_coe hs),
    withDensity_apply _ hs, setLIntegral_map hs hpm measurable_subtype_coe,
    restrict_withDensity (measurable_subtype_coe hs),
    lintegral_withDensity_eq_lintegral_mul _ measurable_const
      (show Measurable fun x : UnitSphere d => ENNReal.ofReal (projectedDensity f x) from
        hpm.comp measurable_subtype_coe)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hfin] with u hu
  exact key u hu


end Polar

/-! ## The main theorem -/

def angularBound (d : ℕ) : ℝ :=
  if d = 1 then 2 else
    sphereArea d * densityPrefactor d * ((d - 1).factorial : ℝ) / (densityDecay d) ^ d

lemma crd_one (b : OrthonormalBasis (Fin 1) ℝ (E 1)) (x : Fin 1 → ℝ) : crd b x = x 0 • b 0 := by
  rw [crd, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_one]

theorem main_proof : ∀ (d : ℕ) (f : E d → ℝ), 0 < d → IsoLC f →
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).map direction =
        (uniformSphere d).withDensity (fun u => ENNReal.ofReal (projectedDensity f u)) ∧
      ∀ u : E d, ‖u‖ = 1 → 0 ≤ projectedDensity f u ∧ projectedDensity f u ≤ angularBound d := by
  intro d f hd hf
  refine ⟨conj1 hd hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1, fun u hu => ?_⟩
  have hSA : 0 ≤ sphereArea d := mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
  have hJ0 : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (r • u) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (pow_nonneg (le_of_lt hr) _) (hf.2.1 _)
  refine ⟨mul_nonneg hSA hJ0, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- dimension one
    rw [angularBound, if_pos rfl, projectedDensity]
    have hSA1 : sphereArea (0 + 1) ≤ 2 := by
      unfold sphereArea
      have h := vol_ball_le (d := 0 + 1) (r := 1) zero_le_one
      have hfin : volume (Metric.ball (0 : E (0 + 1)) 1) ≠ ⊤ := measure_ball_lt_top.ne
      have h2 := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr h
      rw [ENNReal.toReal_ofReal (by norm_num)] at h2
      norm_num at h2 ⊢
      exact h2
    obtain ⟨b, hb⟩ := exists_basis (n := 0) hu
    have hg := marg_iso hf b
    have hgm : ∀ s, gm f b s = f (s • u) := by
      intro s
      unfold gm marg
      rw [lintegral_unique, volume_pi, Measure.pi_univ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [ENNReal.toReal_ofReal (hf.2.1 _), crd_one, hb]
      rfl
    have hJ : ∫ r in Ioi (0 : ℝ), r ^ (0 + 1 - 1) * f (r • u) ≤ 1 := by
      simp only [Nat.add_sub_cancel, pow_zero, one_mul]
      simp_rw [← hgm]
      rw [← hg.mass]
      exact setIntegral_le_integral hg.int0 (ae_of_all _ hg.nonneg)
    calc sphereArea (0 + 1) * ∫ r in Ioi (0 : ℝ), r ^ (0 + 1 - 1) * f (r • u) ≤ 2 * 1 :=
          mul_le_mul hSA1 hJ hJ0 (by norm_num)
      _ = 2 := by norm_num
  · -- dimension at least two
    have hn1 : 1 ≤ n := hn
    rw [angularBound, if_neg (by omega), projectedDensity]
    set a := densityDecay (n + 1) with ha
    set P := densityPrefactor (n + 1) with hP
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hapos : 0 < a := by
      rw [ha, a_eq]
      exact inv_pos.mpr (mul_pos (by positivity) (mul_pos (mul_pos two_pos hnpos)
        (pow_pos (Real.sqrt_pos.mpr (by positivity)) n)))
    have hgam := gamma_ray (d := n + 1) (by omega) hapos
    have hint_dom : IntegrableOn (fun r => r ^ (n + 1 - 1) * Real.exp (-(a * r))) (Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [hgam]; positivity)
    have hmeas : Measurable fun r : ℝ => r ^ (n + 1 - 1) * f (r • u) :=
      (measurable_id.pow_const _).mul (hf.1.comp (measurable_id.smul_const u))
    have hbound : ∀ r ∈ Ioi (0 : ℝ), r ^ (n + 1 - 1) * f (r • u) ≤
        P * (r ^ (n + 1 - 1) * Real.exp (-(a * r))) := by
      intro r hr
      have h := envelope hn1 hf hu (le_of_lt hr)
      have hrp : 0 ≤ r ^ (n + 1 - 1) := pow_nonneg (le_of_lt hr) _
      calc r ^ (n + 1 - 1) * f (r • u) ≤ r ^ (n + 1 - 1) * (P * Real.exp (-(a * r))) :=
            mul_le_mul_of_nonneg_left h hrp
        _ = P * (r ^ (n + 1 - 1) * Real.exp (-(a * r))) := by ring
    have hint : IntegrableOn (fun r => r ^ (n + 1 - 1) * f (r • u)) (Ioi 0) := by
      refine Integrable.mono' (hint_dom.const_mul P) hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) _) (hf.2.1 _))]
      exact hbound r hr
    have hJ : ∫ r in Ioi (0 : ℝ), r ^ (n + 1 - 1) * f (r • u) ≤
        P * (((n + 1 - 1).factorial : ℝ) / a ^ (n + 1)) := by
      calc ∫ r in Ioi (0 : ℝ), r ^ (n + 1 - 1) * f (r • u)
          ≤ ∫ r in Ioi (0 : ℝ), P * (r ^ (n + 1 - 1) * Real.exp (-(a * r))) :=
            setIntegral_mono_on hint (hint_dom.const_mul P) measurableSet_Ioi hbound
        _ = P * (((n + 1 - 1).factorial : ℝ) / a ^ (n + 1)) := by rw [integral_const_mul, hgam]
    calc sphereArea (n + 1) * ∫ r in Ioi (0 : ℝ), r ^ (n + 1 - 1) * f (r • u)
        ≤ sphereArea (n + 1) * (P * (((n + 1 - 1).factorial : ℝ) / a ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hJ hSA
      _ = sphereArea (n + 1) * P * ((n + 1 - 1).factorial : ℝ) / a ^ (n + 1) := by ring

end

end OMA.P_mo_447877

theorem OMA.solution : type_of% @OMA.S_mo_447877.main := by
  intro d f hd hf
  exact OMA.P_mo_447877.main_proof d f hd hf
