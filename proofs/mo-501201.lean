import OMAStatements.S_mo_501201


namespace OMA.P_mo_501201

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

noncomputable section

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


/-! ## Multiplicative Brunn–Minkowski in `Fin n → ℝ` -/

/-- Slice of a set in `Fin (n+1) → ℝ` at first coordinate `s`. -/
def slice {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) (s : ℝ) : Set (Fin n → ℝ) :=
  {y | (Fin.cons s y : Fin (n + 1) → ℝ) ∈ S}

lemma symm_eq_cons {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

lemma slice_eq {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) (s : ℝ) :
    slice S s = Prod.mk s ⁻¹'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' S) := by
  ext y; simp only [slice, mem_setOf_eq, mem_preimage, symm_eq_cons]

lemma measurable_slice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    Measurable fun s => volume (slice S s) := by
  simp_rw [slice_eq]
  exact measurable_measure_prodMk_left
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable hS)

lemma vol_eq_lintegral_slice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ s, volume (slice S s) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hT : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  have h1 : volume S = (volume.prod volume) (e.symm ⁻¹' S) := by
    rw [← hmp.measure_preimage hT.nullMeasurableSet]
    congr 1; ext x; simp
  rw [h1, Measure.prod_apply hT]
  congr 1; funext s; rw [slice_eq]

lemma cons_comb {n : ℕ} (t x y : ℝ) (a b : Fin n → ℝ) :
    (Fin.cons (t * x + (1 - t) * y) (t • a + (1 - t) • b) : Fin (n + 1) → ℝ)
      = t • (Fin.cons x a : Fin (n + 1) → ℝ) + (1 - t) • (Fin.cons y b : Fin (n + 1) → ℝ) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp

lemma isCompact_smul_set {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsCompact A) (t : ℝ) :
    IsCompact (t • A) := by
  rw [← Set.image_smul]; exact hA.image (continuous_const_smul t)

lemma slice_subset_tail {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) (s : ℝ) :
    slice S s ⊆ Fin.tail '' S := fun y hy => ⟨_, hy, Fin.tail_cons _ _⟩

lemma continuous_tail' {n : ℕ} : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
  continuous_pi fun i => continuous_apply _

lemma isCompact_slice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (s : ℝ) :
    IsCompact (slice S s) := by
  have hcl : IsClosed (slice S s) :=
    hS.isClosed.preimage (continuous_const.finCons continuous_id)
  exact (hS.image continuous_tail').of_isClosed_subset hcl (slice_subset_tail S s)

theorem bm_mult : ∀ (n : ℕ) {A B : Set (Fin n → ℝ)}, IsCompact A → IsCompact B →
    ∀ {t : ℝ}, 0 < t → t < 1 →
    (volume A).toReal ^ t * (volume B).toReal ^ (1 - t)
      ≤ (volume (t • A + (1 - t) • B)).toReal := by
  intro n
  induction n with
  | zero =>
    intro A B hA hB t ht0 ht1
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp [Real.zero_rpow ht0.ne']
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp [Real.zero_rpow (by linarith : (1 - t) ≠ 0)]
    have hCne : (t • A + (1 - t) • B).Nonempty := hAne.smul_set.add hBne.smul_set
    rw [hCne.eq_univ, hAne.eq_univ, hBne.eq_univ]
    simp [MeasureTheory.volume_pi, Measure.pi_univ]
  | succ n ih =>
    intro A B hA hB t ht0 ht1
    have hC : IsCompact (t • A + (1 - t) • B) :=
      (isCompact_smul_set hA t).add (isCompact_smul_set hB (1 - t))
    set C := t • A + (1 - t) • B with hCdef
    have mA := hA.isClosed.measurableSet
    have mB := hB.isClosed.measurableSet
    have mC := hC.isClosed.measurableSet
    have bnd : ∀ {S : Set (Fin (n + 1) → ℝ)}, IsCompact S →
        BddAbove (range fun s => (volume (slice S s)).toReal) := by
      intro S hS
      refine ⟨(volume (Fin.tail '' S)).toReal, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact ENNReal.toReal_mono (hS.image continuous_tail').measure_lt_top.ne
        (measure_mono (slice_subset_tail S s))
    have integ : ∀ {S : Set (Fin (n + 1) → ℝ)}, IsCompact S →
        Integrable fun s => (volume (slice S s)).toReal := by
      intro S hS
      refine integrable_toReal_of_lintegral_ne_top
        (measurable_slice hS.isClosed.measurableSet).aemeasurable ?_
      rw [← vol_eq_lintegral_slice hS.isClosed.measurableSet]
      exact hS.measure_lt_top.ne
    have intEq : ∀ {S : Set (Fin (n + 1) → ℝ)}, IsCompact S →
        ∫ s, (volume (slice S s)).toReal = (volume S).toReal := by
      intro S hS
      rw [integral_toReal (measurable_slice hS.isClosed.measurableSet).aemeasurable
        (ae_of_all _ fun s => (isCompact_slice hS s).measure_lt_top),
        ← vol_eq_lintegral_slice hS.isClosed.measurableSet]
    have H : ∀ x y, (volume (slice A x)).toReal ^ t * (volume (slice B y)).toReal ^ (1 - t)
        ≤ (volume (slice C (t * x + (1 - t) * y))).toReal := by
      intro x y
      refine (ih (isCompact_slice hA x) (isCompact_slice hB y) ht0 ht1).trans ?_
      refine ENNReal.toReal_mono (isCompact_slice hC _).measure_lt_top.ne (measure_mono ?_)
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      show (Fin.cons (t * x + (1 - t) * y) (t • a + (1 - t) • b) : Fin (n + 1) → ℝ) ∈ C
      rw [cons_comb]
      exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)
    have pl := prekopa_leindler ht0 ht1 (measurable_slice mA).ennreal_toReal
      (measurable_slice mB).ennreal_toReal (measurable_slice mC).ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) (bnd hA) (bnd hB) (integ hA) (integ hB) (integ hC) H
    rw [intEq hA, intEq hB, intEq hC] at pl
    exact pl

end

end OMA.P_mo_501201


namespace OMA.P_mo_501201

open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Overlap

variable {n : ℕ}

/-- The possible second points in a pair whose difference is z. -/
def overlap (K : Set (E n)) (z : E n) : Set (E n) :=
  K ∩ (fun y => z + y) ⁻¹' K

noncomputable def covariogram (K : Set (E n)) (z : E n) : ℝ :=
  (volume (overlap K z)).toReal

lemma overlap_compact {K : Set (E n)} (hK : IsCompact K) (z : E n) :
    IsCompact (overlap K z) :=
  hK.inter_right (hK.isClosed.preimage (continuous_const.add continuous_id))

lemma covariogram_nonneg (K : Set (E n)) (z : E n) : 0 ≤ covariogram K z :=
  ENNReal.toReal_nonneg

lemma covariogram_continuous {K : Set (E n)} (hK : IsCompact K) (hC : Convex ℝ K) :
    Continuous (covariogram K) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have hnull : volume ((fun y : E n => z + y) ⁻¹' frontier K) = 0 := by
    rw [(measurePreserving_add_left (volume : Measure (E n)) z).measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet]
    exact hC.addHaar_frontier volume
  have ha : ∀ᵐ y ∂(volume : Measure (E n)), z + y ∉ frontier K :=
    ae_iff.mpr (by
      have hs : {y : E n | ¬ (z + y ∉ frontier K)} =
          (fun y : E n => z + y) ⁻¹' frontier K := by ext y; simp
      rwa [hs])
  have he : ∀ᵐ y ∂(volume : Measure (E n)), ∀ᶠ z' in 𝓝 z,
      y ∈ overlap K z' ↔ y ∈ overlap K z := by
    filter_upwards [ha] with y hy
    have hc : Continuous (fun z' : E n => z' + y) := continuous_id.add continuous_const
    by_cases hz : z + y ∈ interior K
    · have hp := hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds hz)
      filter_upwards [hp] with z' hz'
      simp only [overlap, mem_inter_iff, mem_preimage, interior_subset hz, interior_subset hz',
        and_true]
    · have hm : z + y ∉ K := by
        intro hk
        exact hy ⟨subset_closure hk, hz⟩
      have hp := hc.continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds hm)
      filter_upwards [hp] with z' hz'
      change z' + y ∉ K at hz'
      simp [overlap, hm, hz']
  apply (ENNReal.tendsto_toReal (overlap_compact hK z).measure_lt_top.ne).comp
  exact tendsto_measure_of_ae_tendsto_indicator (𝓝 z)
    (overlap_compact hK z).measurableSet (fun z' => (overlap_compact hK z').measurableSet)
    hK.measurableSet hK.measure_lt_top.ne
    (Eventually.of_forall fun _ => inter_subset_left) he

lemma bm_mult_euclidean {A B : Set (E n)} (hA : IsCompact A) (hB : IsCompact B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (volume A).toReal ^ t * (volume B).toReal ^ (1 - t) ≤
      (volume (t • A + (1 - t) • B)).toReal := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have hvol (S : Set (E n)) (hS : IsCompact S) : volume (e '' S) = volume S := by
    rw [← he.measure_preimage (hS.image e.continuous).measurableSet.nullMeasurableSet,
      e.injective.preimage_image]
  have hC : IsCompact (t • A + (1 - t) • B) := by
    rw [← Set.image_smul, ← Set.image_smul]
    exact (hA.image (continuous_const_smul t)).add (hB.image (continuous_const_smul (1 - t)))
  have heC : e '' (t • A + (1 - t) • B) =
      t • (e '' A) + (1 - t) • (e '' B) := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      rw [map_add, map_smul, map_smul]
      exact add_mem_add (smul_mem_smul_set (mem_image_of_mem e ha))
        (smul_mem_smul_set (mem_image_of_mem e hb))
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t • a + (1 - t) • b, add_mem_add (smul_mem_smul_set ha) (smul_mem_smul_set hb),
        by rw [map_add, map_smul, map_smul]⟩
  have hb := bm_mult n (hA.image e.continuous) (hB.image e.continuous) ht0 ht1
  rwa [← heC, hvol _ hC, hvol _ hA, hvol _ hB] at hb

lemma covariogram_logConcave {K : Set (E n)} (hK : IsCompact K) (hC : Convex ℝ K)
    (x y : E n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    covariogram K x ^ t * covariogram K y ^ (1 - t) ≤
      covariogram K (t • x + (1 - t) • y) := by
  refine (bm_mult_euclidean (overlap_compact hK x) (overlap_compact hK y) ht0 ht1).trans ?_
  apply ENNReal.toReal_mono (overlap_compact hK _).measure_lt_top.ne
  apply measure_mono
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨hC ha.1 hb.1 ht0.le (sub_nonneg.mpr ht1.le) (by ring), ?_⟩
  change (t • x + (1 - t) • y) + (t • a + (1 - t) • b) ∈ K
  rw [add_add_add_comm, ← smul_add, ← smul_add]
  exact hC ha.2 hb.2 ht0.le (sub_nonneg.mpr ht1.le) (by ring)

lemma covariogram_even (K : Set (E n)) (hK : MeasurableSet K) (z : E n) :
    covariogram K (-z) = covariogram K z := by
  have hS : MeasurableSet (overlap K (-z)) := hK.inter (hK.preimage (by fun_prop))
  have hs : (fun y => z + y) ⁻¹' overlap K (-z) = overlap K z := by
    ext y
    simp [overlap, and_comm]
  unfold covariogram
  rw [← hs, (measurePreserving_add_left (volume : Measure (E n)) z).measure_preimage hS.nullMeasurableSet]

end Overlap

end OMA.P_mo_501201




namespace OMA.P_mo_501201

open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : E n) 1

section Difference

variable {n : ℕ}

lemma difference_law (K : Set (E n)) (hK : MeasurableSet K) :
    ((ProbabilityTheory.cond volume K).prod (ProbabilityTheory.cond volume K)).map
        (fun p : E n × E n => p.1 - p.2) =
      (volume : Measure (E n)).withDensity
        (fun z => (volume K)⁻¹ * (volume K)⁻¹ * volume (overlap K z)) := by
  let μ : Measure (E n) := volume
  let D : Set (E n × E n) := {p | p.2 ∈ K ∧ p.1 + p.2 ∈ K}
  have hD : MeasurableSet D :=
    (hK.preimage measurable_snd).inter (hK.preimage (by fun_prop))
  have hsnd : ∀ z : E n, Prod.mk z ⁻¹' D = overlap K z := fun _ => rfl
  have hvol : Measurable (fun z => μ (overlap K z)) := by
    simpa only [hsnd] using measurable_measure_prodMk_left (ν := μ) hD
  have hsub : Measurable (fun p : E n × E n => p.1 - p.2) := by fun_prop
  have hmp := measurePreserving_sub_prod μ μ
  apply Measure.ext
  intro s hs
  have hDs : MeasurableSet (D ∩ Prod.fst ⁻¹' s) := hD.inter (hs.preimage measurable_fst)
  have heq : (fun p : E n × E n => p.1 - p.2) ⁻¹' s ∩ K ×ˢ K =
      (fun p : E n × E n => (p.1 - p.2, p.2)) ⁻¹' (D ∩ Prod.fst ⁻¹' s) := by
    ext p
    simp [D, and_comm, and_left_comm, and_assoc]
  have hslice : ∀ z : E n, μ (Prod.mk z ⁻¹' (D ∩ Prod.fst ⁻¹' s)) =
      s.indicator (fun z => μ (overlap K z)) z := by
    intro z
    by_cases hz : z ∈ s
    · simp [Set.preimage_inter, show Prod.mk z ⁻¹' (Prod.fst ⁻¹' s) = univ by ext; simp [hz],
        hsnd, hz]
    · simp [Set.preimage_inter, show Prod.mk z ⁻¹' (Prod.fst ⁻¹' s) = ∅ by ext; simp [hz],
        hz]
  rw [Measure.map_apply hsub hs, ProbabilityTheory.cond, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply, Measure.prod_restrict,
    Measure.restrict_apply (hs.preimage hsub), heq, hmp.measure_preimage hDs.nullMeasurableSet,
    Measure.prod_apply hDs]
  simp_rw [hslice]
  rw [lintegral_indicator hs, withDensity_apply _ hs, lintegral_const_mul _ hvol,
    smul_eq_mul, smul_eq_mul, mul_assoc]

end Difference

section Polar

variable {n : ℕ}

noncomputable abbrev radialMeasure (n : ℕ) :=
  Measure.volumeIoiPow (n - 1)

/-- The distribution of the angular coordinate of a weighted Lebesgue measure. -/
lemma polar_density (hn : 1 ≤ n) {g : E n → ℝ≥0∞} (hg : Measurable g) :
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
lemma continuous_density_unique {K : Set (E n)} {f g : UnitSphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfK : OMA.S_mo_501201.IsDirDensity K f) (hgK : OMA.S_mo_501201.IsDirDensity K g) :
    f = g := by
  let μ := (volume : Measure (E n)).toSphere
  have hi := (MeasurableEmbedding.subtype_coe
    ((Metric.isClosed_sphere (x := (0 : E n)) (ε := 1)).measurableSet)).map_injective
  have he : μ.withDensity (fun u => ENNReal.ofReal (f u)) =
      μ.withDensity (fun u => ENNReal.ofReal (g u)) :=
    hi (hfK.2.symm.trans hgK.2)
  have hae : (fun u => ENNReal.ofReal (f u)) =ᵐ[μ] (fun u => ENNReal.ofReal (g u)) :=
    (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
      hg.measurable.ennreal_ofReal.aemeasurable).mp he
  refine Measure.eq_of_ae_eq (μ := μ) ?_ hf hg
  filter_upwards [hae] with u hu
  exact ENNReal.ofReal_eq_ofReal_iff (hfK.1 u) (hgK.1 u) |>.mp hu

end Polar
end OMA.P_mo_501201





namespace OMA.P_mo_501201

open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

variable {n : ℕ}

noncomputable def rayMass (g : E n → ℝ) (x : E n) :=
  ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * g (r • x)

lemma ray_cutoff {g : E n → ℝ} {x : E n} {R : ℝ}
    (hR : 0 ≤ R) (hzero : ∀ r, R < r → g (r • x) = 0) :
    (Ioi (0 : ℝ)).indicator (fun r => r ^ (n - 1) * g (r • x)) =
      (Ioc (0 : ℝ) R).indicator (fun r => r ^ (n - 1) * g (r • x)) := by
  funext r
  by_cases hr : 0 < r
  · rcases le_or_gt r R with h | h
    · simp [hr, h]
    · simp [hr, not_le.mpr h, hzero _ h]
  · simp [hr]

lemma ray_integrable {g : E n → ℝ} (hg : Continuous g) {x : E n}
    (hzero : ∃ R : ℝ, 0 ≤ R ∧ ∀ r, R < r → g (r • x) = 0) :
    IntegrableOn (fun r : ℝ => r ^ (n - 1) * g (r • x)) (Ioi 0) := by
  obtain ⟨R, hR, hzero⟩ := hzero
  rw [← integrable_indicator_iff measurableSet_Ioi, ray_cutoff hR hzero,
    integrable_indicator_iff measurableSet_Ioc]
  have hc : Continuous (fun r : ℝ => r ^ (n - 1) * g (r • x)) := by fun_prop
  exact (hc.intervalIntegrable (μ := volume) 0 R).1

lemma ray_mass_sphere_continuous {g : E n → ℝ} (hg : Continuous g)
    {R : ℝ} (hR : 0 ≤ R) (hzero : ∀ x, R < ‖x‖ → g x = 0) :
    Continuous (fun u : UnitSphere n => rayMass g (u : E n)) := by
  have he (u : UnitSphere n) : rayMass g (u : E n) =
      ∫ r in Icc (0 : ℝ) R, r ^ (n - 1) * g (r • (u : E n)) := by
    have hu : ‖(u : E n)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
    unfold rayMass
    rw [← integral_indicator measurableSet_Ioi,
      ray_cutoff hR (fun r hr => hzero _ (by simpa [norm_smul, hu, abs_of_nonneg (hR.trans hr.le)])),
      integral_indicator measurableSet_Ioc, setIntegral_congr_set Ioc_ae_eq_Icc]
  simp_rw [he]
  refine continuous_parametric_integral_of_continuous (μ := volume) (f := fun (u : UnitSphere n) (r : ℝ) => r ^ (n - 1) * g (r • (u : E n)))
    ?_ isCompact_Icc
  change Continuous (fun p : UnitSphere n × ℝ => p.2 ^ (n - 1) * g (p.2 • (p.1 : E n)))
  fun_prop

lemma radial_lintegral_eq {g : E n → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    {x : E n} (hint : IntegrableOn (fun r : ℝ => r ^ (n - 1) * g (r • x)) (Ioi 0)) :
    (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (g (r.val • x)) ∂radialMeasure n) =
      ENNReal.ofReal (rayMass g x) := by
  unfold radialMeasure Measure.volumeIoiPow rayMass
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ (n - 1)) *
        ENNReal.ofReal (g ((r : ℝ) • x)) ∂(volume.comap Subtype.val)) = _
  rw [lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • x))),
    ofReal_integral_eq_lintegral_ofReal hint]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    rw [ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le _) (h0 _)

lemma covariogram_cutoff {K : Set (E n)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, R < ‖z‖ → covariogram K z = 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E n)
  refine ⟨2 * max R 0, by positivity, ?_⟩
  intro z hz
  have h : overlap K z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hy1 : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hy.1
    have hy2 : ‖z + y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hy.2
    have h := norm_sub_le (z + y) y
    rw [add_sub_cancel_right] at h
    have := le_max_left R 0
    linarith
  simp [covariogram, h]

noncomputable def directionWeight (K : Set (E n)) (z : E n) : ℝ :=
  ((volume K)⁻¹ * (volume K)⁻¹).toReal * covariogram K z

lemma ray_mass_dirDensity (hn : 1 ≤ n) {K : Set (E n)} (hK : IsCompact K)
    (hC : Convex ℝ K) (hi : (interior K).Nonempty) :
    let f := fun u : UnitSphere n => rayMass (directionWeight K) (u : E n)
    Continuous f ∧ OMA.S_mo_501201.IsDirDensity K f := by
  let c : ℝ≥0∞ := (volume K)⁻¹ * (volume K)⁻¹
  have hK0 : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (isOpen_interior.measure_ne_zero _ hi))
      (measure_mono interior_subset))
  have hct : c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hK0) (ENNReal.inv_ne_top.mpr hK0)
  let g : E n → ℝ := directionWeight K
  have hg : Continuous g := continuous_const.mul (covariogram_continuous hK hC)
  have hg0 (z : E n) : 0 ≤ g z := mul_nonneg ENNReal.toReal_nonneg (covariogram_nonneg K z)
  obtain ⟨R, hR, hzero⟩ := covariogram_cutoff hK
  have hgz (z : E n) (hz : R < ‖z‖) : g z = 0 := by simp [g, directionWeight, hzero z hz]
  refine ⟨ray_mass_sphere_continuous hg hR hgz, ?_, ?_⟩
  · intro u
    exact integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.le _) (hg0 _))
  have hD (z : E n) : ENNReal.ofReal (g z) = c * volume (overlap K z) := by
    rw [show g z = c.toReal * (volume (overlap K z)).toReal from rfl, ENNReal.ofReal_mul
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct,
      ENNReal.ofReal_toReal (overlap_compact hK z).measure_lt_top.ne]
  unfold OMA.S_mo_501201.dirLaw
  rw [show (fun p : E n × E n => ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) =
      (fun z : E n => ‖z‖⁻¹ • z) ∘ (fun p : E n × E n => p.1 - p.2) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), difference_law K hK.measurableSet,
    show (fun z => (volume K)⁻¹ * (volume K)⁻¹ * volume (overlap K z)) =
      (fun z => ENNReal.ofReal (g z)) from funext (fun z => (hD z).symm),
    polar_density hn hg.measurable.ennreal_ofReal]
  congr 2
  funext u
  have hu : ‖(u : E n)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
  refine radial_lintegral_eq hg hg0 (ray_integrable hg ⟨R, hR, fun r hr => hgz _ ?_⟩)
  simpa [norm_smul, hu, abs_of_nonneg (hR.trans hr.le)]

end OMA.P_mo_501201




namespace OMA.P_mo_501201

open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- The inverse of a cumulative integral on a compact interval with positive continuous weight. -/
lemma positive_quantile {q : ℝ → ℝ} (hq : Continuous q) {a b : ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Icc a b, 0 < q x) :
    ∃ r : ℝ → ℝ, Continuous r ∧ StrictMono r ∧ r 0 = a ∧ r 1 = b ∧ 0 < (∫ x in a..b, q x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt r ((∫ x in a..b, q x) / q (r t)) t := by
  let Q : ℝ → ℝ := fun x => q (max a (min b x))
  have hQ : Continuous Q := hq.comp (continuous_const.max (continuous_const.min continuous_id))
  have hQpos (x : ℝ) : 0 < Q x := hpos _ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hQeq : EqOn Q q (Icc a b) := fun x hx => by
    dsimp [Q]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let F : ℝ → ℝ := fun x => ∫ t in a..x, Q t
  have hF (x : ℝ) : HasDerivAt F (Q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable a x)
      hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  have hFm : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(hF x).deriv]
    exact hQpos x
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = ∫ x in a..b, q x := by
    exact intervalIntegral.integral_congr (by simpa [uIcc_of_le hab.le] using hQeq)
  have hA : 0 < F b := hFa ▸ hFm hab
  have hl (x : ℝ) (hx : x ≤ a) : F x = (x - a) * q a := by
    unfold F
    rw [intervalIntegral.integral_congr (g := fun _ => q a), intervalIntegral.integral_const]
    · rfl
    · intro t ht
      rw [uIcc_of_ge hx] at ht
      simp [Q, min_eq_right (ht.2.trans hab.le), max_eq_left ht.2]
  have hr (x : ℝ) (hx : b ≤ x) : F x = F b + (x - b) * q b := by
    have hqb : (∫ t in b..x, Q t) = (x - b) * q b := by
      rw [intervalIntegral.integral_congr (g := fun _ => q b), intervalIntegral.integral_const]
      · rfl
      · intro t ht
        rw [uIcc_of_le hx] at ht
        simp [Q, min_eq_left ht.1, max_eq_right hab.le]
    rw [← hqb]
    exact (intervalIntegral.integral_add_adjacent_intervals (hQ.intervalIntegrable a b)
      (hQ.intervalIntegrable b x)).symm
  have hFs : Function.Surjective F := by
    intro y
    have hqa := hpos a ⟨le_rfl, hab.le⟩
    have hqb := hpos b ⟨hab.le, le_rfl⟩
    rcases lt_or_ge y 0 with hy | hy
    · refine ⟨a + y / q a, ?_⟩
      rw [hl _ (by have := div_neg_of_neg_of_pos hy hqa; linarith)]
      field_simp
      <;> ring
    rcases le_or_gt y (F b) with hy' | hy'
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab.le
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (show y ∈ Icc (F a) (F b) from ⟨hFa ▸ hy, hy'⟩)
      exact ⟨x, hx⟩
    · refine ⟨b + (y - F b) / q b, ?_⟩
      rw [hr _ (by have := div_pos (sub_pos.mpr hy') hqb; linarith)]
      field_simp
      <;> ring
  let G := hFm.orderIsoOfSurjective F hFs
  have hG (x : ℝ) : F (G.symm x) = x := hFm.orderIsoOfSurjective_self_symm_apply F hFs x
  let r : ℝ → ℝ := fun t => G.symm (F b * t)
  have hr0 : r 0 = a := by
    dsimp [r]
    rw [mul_zero, ← hFa]
    exact G.symm_apply_apply a
  have hr1 : r 1 = b := by
    change G.symm (F b * 1) = b
    rw [mul_one]
    exact G.symm_apply_apply b
  have hrm : StrictMono r :=
    G.symm.strictMono.comp (fun _ _ h => mul_lt_mul_of_pos_left h hA)
  refine ⟨r, G.symm.continuous.comp (continuous_const.mul continuous_id), hrm, hr0, hr1, hFb ▸ hA, ?_⟩
  intro t ht
  have ht' : r t ∈ Icc a b :=
    ⟨hr0 ▸ hrm.monotone ht.1, hr1 ▸ hrm.monotone ht.2⟩
  have hInv : HasDerivAt (G.symm : ℝ → ℝ) (Q (r t))⁻¹ (F b * t) :=
    HasDerivAt.of_local_left_inverse G.symm.continuous.continuousAt (hF (r t))
      (hQpos _).ne' (Eventually.of_forall hG)
  have hScale : HasDerivAt (fun y : ℝ => F b * y) (F b) t := by
    simpa using (hasDerivAt_id t).const_mul (F b)
  have hh : HasDerivAt r ((Q (r t))⁻¹ * F b) t := hInv.comp t hScale
  rw [hQeq ht', mul_comm, ← div_eq_mul_inv, hFb] at hh
  exact hh

lemma ball_arithmetic (k : ℕ) {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hu : 0 < u) (hv : 0 < v)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t + s = 1) :
    1 ≤ (u ^ a * v ^ b) *
      (a * ((a / t) ^ (k + 1) / u) + b * ((b / s) ^ (k + 1) / v)) := by
  have hA : 0 < a / t := by positivity
  have hB : 0 < b / s := by positivity
  have hx : 0 < (a / t) ^ (k + 1) / u := by positivity
  have hy : 0 < (b / s) ^ (k + 1) / v := by positivity
  have h₁ := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx.le hy.le hab
  have h₂ := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (inv_nonneg.mpr hA.le) (inv_nonneg.mpr hB.le) hab
  have hsum : a * (a / t)⁻¹ + b * (b / s)⁻¹ = 1 := by
    calc
      _ = t + s := by field_simp <;> ring
      _ = 1 := hts
  rw [hsum, Real.inv_rpow hA.le, Real.inv_rpow hB.le, ← mul_inv] at h₂
  have hprod : 1 ≤ (a / t) ^ a * (b / s) ^ b :=
    (inv_le_one₀ (by positivity)).mp h₂
  have hcancel :
      (u ^ a * v ^ b) * (((a / t) ^ (k + 1) / u) ^ a * ((b / s) ^ (k + 1) / v) ^ b) =
        ((a / t) ^ a * (b / s) ^ b) ^ (k + 1) := by
    rw [Real.div_rpow (by positivity) hu.le, Real.div_rpow (by positivity) hv.le]
    rw [← Real.rpow_natCast_mul hA.le, ← Real.rpow_natCast_mul hB.le,
      mul_comm ((k + 1 : ℕ) : ℝ) a, mul_comm ((k + 1 : ℕ) : ℝ) b,
      Real.rpow_mul_natCast hA.le, Real.rpow_mul_natCast hB.le, mul_pow]
    have hua : 0 < u ^ a := Real.rpow_pos_of_pos hu _
    have hvb : 0 < v ^ b := Real.rpow_pos_of_pos hv _
    field_simp
    <;> ring
  calc
    1 ≤ ((a / t) ^ a * (b / s) ^ b) ^ (k + 1) := one_le_pow₀ hprod
    _ ≤ _ := hcancel ▸ mul_le_mul_of_nonneg_left h₁ (by positivity)


/-- Ball's change of variables, first on two compact subintervals of positive rays. -/
lemma ball_interval (k : ℕ) {g h m : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hm : Continuous m) (hm0 : ∀ r > 0, 0 ≤ m r)
    (hmi : IntegrableOn (fun r : ℝ => r ^ k * m r) (Ioi 0))
    {a b c d t : ℝ} (ha : 0 < a) (hc : 0 < c) (hab : a < b) (hcd : c < d)
    (hgp : ∀ r ∈ Icc a b, 0 < g r) (hhp : ∀ r ∈ Icc c d, 0 < h r)
    (ht : 0 < t) (ht' : t < 1)
    (hlog : ∀ r s : ℝ, 0 < r → 0 < s →
      g r ^ (t * (t / r + (1 - t) / s)⁻¹ / r) *
        h s ^ ((1 - t) * (t / r + (1 - t) / s)⁻¹ / s) ≤ m ((t / r + (1 - t) / s)⁻¹)) :
    min (∫ r in a..b, r ^ k * g r) (∫ r in c..d, r ^ k * h r) ≤
      ∫ r in Ioi (0 : ℝ), r ^ k * m r := by
  let G : ℝ → ℝ := fun r => r ^ k * g r
  let H : ℝ → ℝ := fun r => r ^ k * h r
  let M : ℝ → ℝ := fun r => r ^ k * m r
  let A := ∫ r in a..b, G r
  let B := ∫ r in c..d, H r
  have hGp (x : ℝ) (hx : x ∈ Icc a b) : 0 < G x :=
    mul_pos (pow_pos (ha.trans_le hx.1) _) (hgp _ hx)
  have hHp (x : ℝ) (hx : x ∈ Icc c d) : 0 < H x :=
    mul_pos (pow_pos (hc.trans_le hx.1) _) (hhp _ hx)
  obtain ⟨r, hr, hrm, hr0, hr1, hA, hr'⟩ :=
    positive_quantile (show Continuous G by unfold G; fun_prop) hab hGp
  obtain ⟨s, hs, hsm, hs0, hs1, hB, hs'⟩ :=
    positive_quantile (show Continuous H by unfold H; fun_prop) hcd hHp
  let W : ℝ → ℝ := fun u => (t / r u + (1 - t) / s u)⁻¹
  let D : ℝ → ℝ := fun u => W u ^ 2 *
    (t * (A / G (r u)) / (r u)^2 + (1 - t) * (B / H (s u)) / (s u)^2)
  have ht1 : 0 < 1 - t := sub_pos.mpr ht'
  have rmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : r u ∈ Icc a b :=
    ⟨hr0 ▸ hrm.monotone hu.1, hr1 ▸ hrm.monotone hu.2⟩
  have smem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : s u ∈ Icc c d :=
    ⟨hs0 ▸ hsm.monotone hu.1, hs1 ▸ hsm.monotone hu.2⟩
  have rp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) := ha.trans_le (rmem u hu).1
  have sp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) := hc.trans_le (smem u hu).1
  have den (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < t / r u + (1 - t) / s u :=
    add_pos (div_pos ht (rp u hu)) (div_pos ht1 (sp u hu))
  have wp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < W u := inv_pos.mpr (den u hu)
  have dp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < D u := by
    have := hGp _ (rmem u hu)
    have := hHp _ (smem u hu)
    have := wp u hu
    have := rp u hu
    have := sp u hu
    unfold D
    positivity
  have hW (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt W (D u) u := by
    have hd₁ := (hasDerivAt_const u t).div (hr' u hu) (rp u hu).ne'
    have hd₂ := (hasDerivAt_const u (1 - t)).div (hs' u hu) (sp u hu).ne'
    have hd := (hd₁.add hd₂).inv (den u hu).ne'
    change HasDerivAt W (-((0 * r u - t * (A / G (r u))) / (r u)^2 +
      (0 * s u - (1 - t) * (B / H (s u))) / (s u)^2) /
      (t / r u + (1 - t) / s u)^2) u at hd
    have hD : -((0 * r u - t * (A / G (r u))) / (r u)^2 +
        (0 * s u - (1 - t) * (B / H (s u))) / (s u)^2) /
        (t / r u + (1 - t) / s u)^2 = D u := by
      simp only [D, W, div_eq_mul_inv, inv_pow]
      ring
    rwa [hD] at hd
  have hWc : ContinuousOn W (Icc 0 1) :=
    fun u hu => (hW u hu).continuousAt.continuousWithinAt
  have hWm : StrictMonoOn W (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hWc
    intro u hu
    have hin : u ∈ Icc (0 : ℝ) 1 := interior_subset hu
    rw [(hW u hin).deriv]
    exact dp u hin
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hw01 : W 0 ≤ W 1 := (hWm ⟨le_rfl, h01⟩ ⟨h01, le_rfl⟩ zero_lt_one).le
  have hdcont : ContinuousOn D (Icc 0 1) := by
    have hGc : Continuous (G ∘ r) := (show Continuous G by unfold G; fun_prop).comp hr
    have hHc : Continuous (H ∘ s) := (show Continuous H by unfold H; fun_prop).comp hs
    apply (hWc.pow 2).mul
    exact ((continuousOn_const.mul
      (continuousOn_const.div hGc.continuousOn (fun u hu => (hGp _ (rmem u hu)).ne'))).div
      (hr.pow 2).continuousOn (fun u hu => pow_ne_zero _ (rp u hu).ne')).add
      ((continuousOn_const.mul
        (continuousOn_const.div hHc.continuousOn (fun u hu => (hHp _ (smem u hu)).ne'))).div
        (hs.pow 2).continuousOn (fun u hu => pow_ne_zero _ (sp u hu).ne'))
  have hM : Continuous M := by unfold M; fun_prop
  have hsub :
      (∫ u in (0 : ℝ)..1, M (W u) * D u) = ∫ z in W 0..W 1, M z :=
    intervalIntegral.integral_comp_mul_deriv
      (by simpa only [uIcc_of_le h01] using hW)
      (by simpa only [uIcc_of_le h01] using hdcont) hM
  have hpoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : min A B ≤ M (W u) * D u := by
    let x := r u
    let y := s u
    let w := W u
    let α := t * w / x
    let β := (1 - t) * w / y
    have hx : 0 < x := rp u hu
    have hy : 0 < y := sp u hu
    have hw : 0 < w := wp u hu
    have hα : 0 < α := by dsimp [α]; positivity
    have hβ : 0 < β := by dsimp [β]; positivity
    have hαβ : α + β = 1 := by
      have hh : t / x + (1 - t) / y ≠ 0 := (den u hu).ne'
      change t * (t / x + (1 - t) / y)⁻¹ / x +
        (1 - t) * (t / x + (1 - t) / y)⁻¹ / y = 1
      field_simp
      <;> ring
    have hgx : 0 < g x := hgp _ (rmem u hu)
    have hhy : 0 < h y := hhp _ (smem u hu)
    have he (v z p C : ℝ) (hv : 0 < v) (hz : 0 < z) :
        w ^ k * (w ^ 2 * (p * (C / (v ^ k * z)) / v ^ 2)) =
          C * ((p * w / v) * ((w / v) ^ (k + 1) / z)) := by
      rw [pow_succ (w / v) k, div_pow]
      field_simp
      <;> ring
    have hα' : α / t = w / x := by dsimp [α]; field_simp
    have hβ' : β / (1 - t) = w / y := by dsimp [β]; field_simp
    let P := α * ((w / x) ^ (k + 1) / g x)
    let Q := β * ((w / y) ^ (k + 1) / h y)
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hbound := ball_arithmetic k hα hβ hαβ hgx hhy ht ht1 (by ring)
    rw [hα', hβ'] at hbound
    have hml : g x ^ α * h y ^ β ≤ m w := hlog x y hx hy
    calc
      min A B = min A B * 1 := (mul_one _).symm
      _ ≤ min A B * ((g x ^ α * h y ^ β) * (P + Q)) :=
        mul_le_mul_of_nonneg_left hbound (le_min hA.le hB.le)
      _ = (g x ^ α * h y ^ β) * (min A B * P + min A B * Q) := by ring
      _ ≤ m w * (A * P + B * Q) := by
        exact mul_le_mul hml
          (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hP)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ))
          (by positivity) (hm0 _ hw)
      _ = M (W u) * D u := by
        have h1 := he x (g x) t A hx hgx
        have h2 := he y (h y) (1 - t) B hy hhy
        change m w * (A * P + B * Q) =
          w ^ k * m w * (w ^ 2 *
            (t * (A / (x ^ k * g x)) / x^2 + (1 - t) * (B / (y ^ k * h y)) / y^2))
        rw [show A * P = _ from h1.symm, show B * Q = _ from h2.symm]
        ring
  calc
    min A B = ∫ _ in (0 : ℝ)..1, min A B := by rw [intervalIntegral.integral_const]; simp
    _ ≤ ∫ u in (0 : ℝ)..1, M (W u) * D u :=
      intervalIntegral.integral_mono_on h01
        (continuous_const.intervalIntegrable _ _)
        ((hM.continuousOn.comp hWc (mapsTo_univ _ _)).mul hdcont |>.intervalIntegrable_of_Icc h01)
        hpoint
    _ = ∫ z in Ioc (W 0) (W 1), M z := by rw [hsub, intervalIntegral.integral_of_le hw01]
    _ ≤ ∫ z in Ioi (0 : ℝ), M z := by
      refine setIntegral_mono_set hmi ?_ (ae_of_all _ fun z hz => ?_)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
        exact mul_nonneg (pow_nonneg hz.le _) (hm0 z hz)
      · exact (wp 0 ⟨le_rfl, h01⟩).trans hz.1
end OMA.P_mo_501201






namespace OMA.P_mo_501201

open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

/-- A positive ray can be integrated to any strict mass target inside its positive support. -/
lemma positive_ray_interval (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0)
    (hn : ∀ r ≥ 0, 0 ≤ g r) (hz : ∃ R : ℝ, ∀ r > R, g r = 0)
    (hp : ∀ r s : ℝ, 0 < r → r < s → 0 < g s → 0 < g r)
    {M : ℝ} (hM : M < ∫ r in Ioi (0 : ℝ), r ^ k * g r) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ r ∈ Icc a b, 0 < g r) ∧
      M < ∫ r in a..b, r ^ k * g r := by
  let S := {r : ℝ | 0 ≤ r ∧ 0 < g r}
  let R := sSup S
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, h0⟩
  have hS : S.Nonempty := ⟨0, hS0⟩
  have hbd : BddAbove S := by
    obtain ⟨B, hB⟩ := hz
    refine ⟨B, fun r hr => le_of_not_gt (fun h => ?_)⟩
    exact hr.2.ne' (hB r h)
  have hR : 0 < R := by
    have H : IsOpen {r : ℝ | 0 < g r} := isOpen_lt continuous_const hg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp H 0 h0
    have hd : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    exact (by positivity : 0 < ε / 2).trans_le (le_csSup hbd ⟨by positivity, hball hd⟩)
  have hRpos (r : ℝ) (hr : 0 < r) (hr' : r < R) : 0 < g r := by
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hS hr'
    exact hp r s hr hrs hs.2
  have hRzero (r : ℝ) (hr : R < r) : g r = 0 := by
    refine le_antisymm (le_of_not_gt (fun h => ?_)) (hn r (hR.trans hr).le)
    exact (not_le_of_gt hr) (le_csSup hbd ⟨(hR.trans hr).le, h⟩)
  let F : ℝ → ℝ := fun x => ∫ r in 0..x, r ^ k * g r
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hw : Continuous (fun r : ℝ => r ^ k * g r) := by fun_prop
  have hF : Continuous F :=
    continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 x)
        hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).continuousAt
  have hFR : F R = ∫ r in Ioi (0 : ℝ), r ^ k * g r := by
    have he : (Ioc (0 : ℝ) R).indicator (fun r => r ^ k * g r) =
        (Ioi (0 : ℝ)).indicator (fun r => r ^ k * g r) := by
      funext r
      by_cases hr : 0 < r
      · rcases le_or_gt r R with h | h <;> simp [hr, h, hRzero]
      · simp [hr]
    change (∫ r in 0..R, r ^ k * g r) = _
    rw [intervalIntegral.integral_of_le hR.le, ← integral_indicator measurableSet_Ioc,
      he, integral_indicator measurableSet_Ioi]
  have hOpen : IsOpen {t : ℝ | M < F (R - t) - F t} :=
    isOpen_lt continuous_const ((hF.comp (continuous_const.sub continuous_id)).sub hF)
  have hin : (0 : ℝ) ∈ {t : ℝ | M < F (R - t) - F t} := by
    simpa [hF0, hFR] using hM
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hOpen 0 hin
  let δ := min (ε / 2) (R / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ ≤ R / 4 := min_le_right _ _
  have hδe : δ ≤ ε / 2 := min_le_left _ _
  have hh : M < F (R - δ) - F δ := he <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith
  refine ⟨δ, R - δ, hδ, by linarith, fun r hr => hRpos r (hδ.trans_le hr.1) (by linarith [hr.2]), ?_⟩
  rwa [show F (R - δ) - F δ = ∫ r in δ..R-δ, r ^ k * g r from
    intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 (R - δ))
      (hw.intervalIntegrable 0 δ)] at hh

section Rays

variable {n : ℕ}

lemma ray_mass_nonneg {g : E n → ℝ} (hg : ∀ x, 0 ≤ g x) (x : E n) :
    0 ≤ rayMass g x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  exact mul_nonneg (pow_nonneg hr.le _) (hg _)

lemma ray_mass_smul (hn : 1 ≤ n) (g : E n → ℝ) (x : E n) {a : ℝ} (ha : 0 < a) :
    rayMass g (a • x) = (a ^ n)⁻¹ * rayMass g x := by
  have he : n - 1 + 1 = n := Nat.sub_add_cancel hn
  unfold rayMass
  calc
    (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * g (r • a • x)) =
        (a ^ (n - 1))⁻¹ * ∫ r in Ioi (0 : ℝ), (r * a) ^ (n - 1) * g ((r * a) • x) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      change r ^ (n - 1) * g (r • a • x) =
        (a ^ (n - 1))⁻¹ * ((r * a) ^ (n - 1) * g ((r * a) • x))
      rw [smul_smul, mul_pow]
      field_simp
    _ = _ := by
      rw [integral_comp_mul_right_Ioi (fun r : ℝ => r ^ (n - 1) * g (r • x)) 0 ha,
        zero_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, ← pow_succ, he]

lemma ray_mass_min {g : E n → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hgpos : 0 < g 0) {R : ℝ} (hR : 0 ≤ R) (hzero : ∀ x, R < ‖x‖ → g x = 0)
    (hlog : ∀ x y : E n, ∀ t : ℝ, 0 < t → t < 1 →
      g x ^ t * g y ^ (1 - t) ≤ g (t • x + (1 - t) • y))
    {x y : E n} (hx : x ≠ 0) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hz : t • x + (1 - t) • y ≠ 0) :
    min (rayMass g x) (rayMass g y) ≤ rayMass g (t • x + (1 - t) • y) := by
  let z := t • x + (1 - t) • y
  have hc (v : E n) (hv : v ≠ 0) : ∀ r > R / ‖v‖, g (r • v) = 0 := by
    intro r hr
    have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hr0 := (div_nonneg hR hb.le).trans hr.le
    refine hzero _ ?_
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0] using (div_lt_iff₀ hb).mp hr
  have hp (v : E n) (r s : ℝ) (hr : 0 < r) (hrs : r < s) (hgs : 0 < g (s • v)) :
      0 < g (r • v) := by
    have hs := hr.trans hrs
    have h := hlog (s • v) 0 (r / s) (div_pos hr hs) ((div_lt_one hs).mpr hrs)
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hs.ne'] at h
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hgs _) (Real.rpow_pos_of_pos hgpos _)) h
  by_contra! h
  obtain ⟨a, b, ha, hab, hgp, hA⟩ := positive_ray_interval (n - 1)
    (show Continuous (fun r : ℝ => g (r • x)) by fun_prop)
    (by simpa using hgpos) (fun r _ => hg0 _) ⟨R / ‖x‖, hc x hx⟩ (hp x) (h.trans_le (min_le_left _ _))
  obtain ⟨c, d, hc0, hcd, hhp, hB⟩ := positive_ray_interval (n - 1)
    (show Continuous (fun r : ℝ => g (r • y)) by fun_prop)
    (by simpa using hgpos) (fun r _ => hg0 _) ⟨R / ‖y‖, hc y hy⟩ (hp y) (h.trans_le (min_le_right _ _))
  refine (not_le_of_gt (lt_min hA hB)) (ball_interval (n - 1)
    (g := fun r => g (r • x)) (h := fun r => g (r • y)) (m := fun r => g (r • z))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun r _ => hg0 _)
    (ray_integrable hg ⟨R / ‖z‖, div_nonneg hR (norm_nonneg _), hc z hz⟩)
    ha hc0 hab hcd hgp hhp ht ht' ?_)
  intro r s hr hs
  let w := (t / r + (1 - t) / s)⁻¹
  let a' := t * w / r
  let b' := (1 - t) * w / s
  have hd : 0 < t / r + (1 - t) / s :=
    add_pos (div_pos ht hr) (div_pos (sub_pos.mpr ht') hs)
  have hw : 0 < w := inv_pos.mpr hd
  have ha' : 0 < a' := by dsimp [a']; positivity
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hab' : a' + b' = 1 := by
    calc
      a' + b' = (t / r + (1 - t) / s) * w := by unfold a' b'; ring
      _ = 1 := mul_inv_cancel₀ hd.ne'
  have hb'e : 1 - a' = b' := by linarith
  have hv := hlog (r • x) (s • y) a' ha' (by linarith)
  rw [hb'e, smul_smul, smul_smul, show a' * r = w * t by unfold a'; field_simp <;> ring,
    show b' * s = w * (1 - t) by unfold b'; field_simp <;> ring,
    ← smul_smul, ← smul_smul, ← smul_add] at hv
  exact hv

lemma convex_radial_body (hn : 1 ≤ n) {g : E n → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hgpos : 0 < g 0) (heven : ∀ x, g (-x) = g x) {R : ℝ} (hR : 0 ≤ R)
    (hzero : ∀ x, R < ‖x‖ → g x = 0)
    (hlog : ∀ x y : E n, ∀ t : ℝ, 0 < t → t < 1 →
      g x ^ t * g y ^ (1 - t) ≤ g (t • x + (1 - t) • y)) :
    Convex ℝ (OMA.S_mo_501201.T (fun u : UnitSphere n => rayMass g (u : E n))) := by
  let T := OMA.S_mo_501201.T (fun u : UnitSphere n => rayMass g (u : E n))
  have hsphere (u : UnitSphere n) : ‖(u : E n)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using u.property
  have hneg (x : E n) : rayMass g (-x) = rayMass g x := by
    unfold rayMass
    simp only [smul_neg, heven]
  have hpown (r v : ℝ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
      r ≤ v ^ ((1 : ℝ) / n) ↔ r ^ n ≤ v := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    simpa only [one_div, Real.rpow_natCast] using Real.le_rpow_inv_iff_of_pos hr hv hn'
  have hz : (0 : E n) ∈ T := by
    let i : Fin n := ⟨0, hn⟩
    let e := EuclideanSpace.single i (1 : ℝ)
    have he : e ∈ Metric.sphere (0 : E n) 1 := by simp [e, Metric.mem_sphere, dist_zero_right]
    refine ⟨⟨e, he⟩, 0, ?_, by simp⟩
    simp only [abs_zero]
    exact Real.rpow_nonneg (ray_mass_nonneg hg0 _) _
  have hmem {x : E n} (hx : x ≠ 0) : x ∈ T ↔ 1 ≤ rayMass g x := by
    constructor
    · rintro ⟨u, r, hr, rfl⟩
      have nr : r ≠ 0 := fun h => hx (by simp [h])
      have h := (hpown _ _ (abs_nonneg r) (ray_mass_nonneg hg0 _)).mp hr
      have hpow : 0 < |r| ^ n := pow_pos (abs_pos.mpr nr) _
      have hmass : rayMass g (r • (u : E n)) = (|r| ^ n)⁻¹ * rayMass g (u : E n) := by
        rcases lt_or_gt_of_ne nr with hnr | hp
        · rw [abs_of_neg hnr, show r • (u : E n) = (-r) • (-(u : E n)) by simp,
            ray_mass_smul hn g _ (neg_pos.mpr hnr), hneg]
        · rw [abs_of_pos hp, ray_mass_smul hn g _ hp]
      rw [hmass, ← div_eq_inv_mul, le_div_iff₀ hpow, one_mul]
      exact h
    · intro h
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : UnitSphere n := ⟨‖x‖⁻¹ • x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']⟩
      have hx' : x = ‖x‖ • (u : E n) := by simp [u, smul_smul, hx0.ne']
      have hm : rayMass g x = (‖x‖ ^ n)⁻¹ * rayMass g (u : E n) := by
        calc
          rayMass g x = rayMass g (‖x‖ • (u : E n)) := congrArg _ hx'
          _ = _ := ray_mass_smul hn g _ hx0
      rw [hm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hx0 _), one_mul] at h
      exact ⟨u, ‖x‖, by simpa [abs_of_pos hx0] using
        (hpown _ _ hx0.le (ray_mass_nonneg hg0 _)).mpr h, hx'⟩
  have hstar {x : E n} (hx : x ∈ T) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : a • x ∈ T := by
    obtain ⟨u, r, hr, rfl⟩ := hx
    refine ⟨u, a * r, ?_, smul_smul _ _ _⟩
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hr
  change Convex ℝ T
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hy
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa [hb0, ha1] using hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hstar hy hb (by linarith)
  by_cases hy0 : y = 0
  · simpa [hy0] using hstar hx ha (by linarith)
  by_cases hxy : a • x + b • y = 0
  · simpa [hxy] using hz
  have hb' : b = 1 - a := by linarith
  subst b
  apply (hmem hxy).mpr
  exact (le_min ((hmem hx0).mp hx) ((hmem hy0).mp hy)).trans
    (ray_mass_min hg hg0 hgpos hR hzero hlog hx0 hy0 (lt_of_le_of_ne ha (Ne.symm ha0))
      (sub_pos.mp (lt_of_le_of_ne hb (Ne.symm hb0))) hxy)

end Rays
end OMA.P_mo_501201



namespace OMA.P_mo_501201

open Set MeasureTheory
open scoped ENNReal Pointwise

lemma normalized_covariogram {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    (hC : Convex ℝ K) (hi : (interior K).Nonempty) :
    let g := directionWeight K
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧ 0 < g 0 ∧ (∀ x, g (-x) = g x) ∧
      (∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < ‖x‖ → g x = 0) ∧
      (∀ x y : E n, ∀ t : ℝ, 0 < t → t < 1 →
        g x ^ t * g y ^ (1 - t) ≤ g (t • x + (1 - t) • y)) := by
  let c : ℝ≥0∞ := (volume K)⁻¹ * (volume K)⁻¹
  have hc : ∀ x : E n, directionWeight K x = c.toReal * covariogram K x := fun _ => rfl
  have hK0 : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (isOpen_interior.measure_ne_zero _ hi))
      (measure_mono interior_subset))
  have hct : c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hK0) (ENNReal.inv_ne_top.mpr hK0)
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hK.measure_lt_top.ne)
    (ENNReal.inv_ne_zero.mpr hK.measure_lt_top.ne)
  have hcp : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  refine ⟨continuous_const.mul (covariogram_continuous hK hC),
    fun _ => mul_nonneg hcp.le (covariogram_nonneg K _), ?_, ?_, ?_, ?_⟩
  · rw [hc, covariogram, show overlap K 0 = K by ext x; simp [overlap]]
    exact mul_pos hcp (ENNReal.toReal_pos hK0 hK.measure_lt_top.ne)
  · intro x
    rw [hc, hc, covariogram_even K hK.measurableSet]
  · obtain ⟨R, hR, hzero⟩ := covariogram_cutoff hK
    refine ⟨R, hR, fun x hx => ?_⟩
    rw [hc, hzero _ hx, mul_zero]
  · intro x y t ht ht'
    rw [hc, hc, hc, Real.mul_rpow hcp.le (covariogram_nonneg K _),
      Real.mul_rpow hcp.le (covariogram_nonneg K _), mul_mul_mul_comm,
      ← Real.rpow_add hcp, show t + (1 - t) = 1 by ring, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (covariogram_logConcave hK hC x y ht ht') hcp.le

end OMA.P_mo_501201

open OMA.P_mo_501201

theorem OMA.solution : type_of% @OMA.S_mo_501201.main := by
  intro n hn K hK hC hi
  let g := directionWeight K
  let f : UnitSphere n → ℝ := fun u => rayMass g (u : E n)
  obtain ⟨hfc, hf⟩ := ray_mass_dirDensity hn hK hC hi
  obtain ⟨hg, hg0, hgpos, hge, ⟨R, hR, hzero⟩, hlog⟩ := normalized_covariogram hK hC hi
  refine ⟨⟨f, hfc, hf⟩, ?_⟩
  intro F hFc hF
  have he : F = f := continuous_density_unique hFc hfc hF hf
  rw [he]
  exact convex_radial_body hn hg hg0 hgpos hge hR hzero hlog

