import OMAStatements.S_mo_413303

namespace OMA.S_mo_413303

open Set MeasureTheory
open scoped ENNReal

private theorem rat_mul_sub (r : ℚ) (x : ℝ) :
    |(r.den : ℝ) * x - (r.num : ℝ)| = (r.den : ℝ) * |x - (r : ℝ)| := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
  congr 1
  rw [Rat.cast_def]
  field_simp

private theorem singular (p B η : ℝ) (hp : 2 < p) (hB : 0 < B) (hη : 0 < η) :
    ¬ IntegrableOn (fun z : ℝ => (min 1 (|z| * B ^ 4)) ^ (-p)) (Ioo (-η) η) := by
  intro h
  let t : ℝ := min η (B ^ 4)⁻¹
  have ht : 0 < t := lt_min hη (by positivity)
  have htη : t ≤ η := min_le_left _ _
  have htB : t ≤ (B ^ 4)⁻¹ := min_le_right _ _
  have hm : IntegrableOn (fun z : ℝ => (min 1 (|z| * B ^ 4)) ^ (-p)) (Ioo 0 t) :=
    h.mono_set (Ioo_subset_Ioo (by linarith) htη)
  have hs : IntegrableOn (fun z : ℝ => (B ^ 4) ^ p * (min 1 (|z| * B ^ 4)) ^ (-p))
      (Ioo 0 t) := hm.const_mul _
  have hi : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioo 0 t) := by
    apply hs.congr_fun _ measurableSet_Ioo
    intro x hx
    have hx₀ : 0 < x := hx.1
    have hb4 : 0 < B ^ 4 := by positivity
    have hx₁ : x * B ^ 4 ≤ 1 := by
      apply (le_div_iff₀ hb4).mp
      simpa [one_div] using hx.2.le.trans htB
    simp only [abs_of_pos hx₀, min_eq_right hx₁]
    rw [Real.mul_rpow hx₀.le hb4.le, Real.rpow_neg hb4.le]
    have hn : (B ^ 4) ^ p ≠ 0 := (Real.rpow_pos_of_pos hb4 _).ne'
    field_simp
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp hi
  linarith

/-- Distinct reduced fractions are separated by the reciprocal of the product
of their denominators. -/
private theorem rat_separation {r s : ℚ} (hrs : r ≠ s) :
    1 / ((r.den : ℝ) * (s.den : ℝ)) ≤ |(r : ℝ) - (s : ℝ)| := by
  let k : ℤ := r.num * (s.den : ℤ) - s.num * (r.den : ℤ)
  have hrd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hsd : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hcross : (r : ℝ) - (s : ℝ) =
      (k : ℝ) / ((r.den : ℝ) * (s.den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    dsimp [k]
    push_cast
    field_simp
  have hk : k ≠ 0 := by
    intro hz
    have heq : (r : ℝ) = (s : ℝ) := by simpa [hz, sub_eq_zero] using hcross
    exact hrs (by exact_mod_cast heq)
  have habs : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [abs_of_neg h]
      omega
    · rw [abs_of_pos h]
      omega
  rw [hcross, abs_div, abs_of_pos (mul_pos hrd hsd)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast habs) (by positivity)

/-- A reduced centre beyond the major-arc denominator cutoff has a whole
Dirichlet neighborhood contained in the minor arcs. -/
private theorem minor_window {B T : ℝ} (hB : 2 ≤ B) (hT : 1 ≤ T) (hTB : T ≤ B) :
    ∃ r : ℚ, r.num = 1 ∧ r.den = ⌊T⌋₊ + 1 ∧
      T < (r.den : ℝ) ∧ (r.den : ℝ) ≤ B ^ 2 ∧
      ∃ η : ℝ, 0 < η ∧ Ioo (-η) η ⊆ minorOffsets B T r := by
  let q : ℕ := ⌊T⌋₊ + 1
  let r : ℚ := ⟨1, q, by dsimp [q]; omega, by simp⟩
  have hT₀ : 0 < T := by linarith
  have hB₀ : 0 < B := by linarith
  have hqlo : T < (q : ℝ) := by
    simpa [q] using Nat.lt_floor_add_one T
  have hqhi : (q : ℝ) ≤ T + 1 := by
    dsimp [q]
    push_cast
    linarith [Nat.floor_le hT₀.le]
  have hBsq : B + 1 < B ^ 2 := by
    nlinarith [mul_nonneg hB₀.le (show 0 ≤ B - 2 by linarith)]
  have hqB : (r.den : ℝ) < B ^ 2 := by
    change (q : ℝ) < B ^ 2
    linarith
  have hrd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  let c : ℝ := (r : ℝ)
  have hc : c = 1 / (q : ℝ) := by
    dsimp only [c]
    rw [Rat.cast_def]
    simp [r]
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hc₁ : c < 1 := by
    rw [hc]
    exact (div_lt_one hrd).2 (hT.trans_lt hqlo)
  have hgap : T / B ^ 4 < 1 / ((r.den : ℝ) * T) := by
    apply (div_lt_div_iff₀ (by positivity) (mul_pos hrd hT₀)).2
    calc
      T * ((r.den : ℝ) * T) = (r.den : ℝ) * T ^ 2 := by ring
      _ < B ^ 2 * T ^ 2 := mul_lt_mul_of_pos_right hqB (by positivity)
      _ ≤ B ^ 2 * B ^ 2 := by gcongr
      _ = 1 * B ^ 4 := by ring
  let η : ℝ := min (1 / ((r.den : ℝ) * B ^ 2))
    (min (min c (1 - c)) (1 / ((r.den : ℝ) * T) - T / B ^ 4))
  have hη : 0 < η := by
    exact lt_min (by positivity) (lt_min (lt_min hc₀ (by linarith)) (sub_pos.mpr hgap))
  refine ⟨r, rfl, rfl, hqlo, hqB.le, η, hη, ?_⟩
  intro z hz
  have hzabs : |z| < η := abs_lt.mpr hz
  have hzb := (lt_min_iff.mp hzabs).1
  have ⟨hzc, hzg⟩ := lt_min_iff.mp (lt_min_iff.mp hzabs).2
  have ⟨hz₀, hz₁⟩ := lt_min_iff.mp hzc
  refine ⟨hzb.le, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change 0 ≤ c + z
    linarith [(abs_lt.mp hz₀).1]
  · change c + z ≤ 1
    linarith [(abs_lt.mp hz₁).2]
  · rintro ⟨s, hs, hsx⟩
    have hsd : (0 : ℝ) < s.den := by exact_mod_cast s.pos
    have hrs : r ≠ s := by
      intro heq
      rw [← heq] at hs
      exact (not_le_of_gt hqlo) hs
    have hsep : 1 / ((r.den : ℝ) * T) ≤ |c - (s : ℝ)| :=
      (one_div_le_one_div_of_le (mul_pos hrd hsd)
        (mul_le_mul_of_nonneg_left hs hrd.le)).trans (rat_separation hrs)
    have htri : |c - (s : ℝ)| ≤ |z| + |c + z - (s : ℝ)| := by
      have hz' := abs_le.mp (le_rfl : |z| ≤ |z|)
      have hx' := abs_le.mp (le_rfl : |c + z - (s : ℝ)| ≤ |c + z - (s : ℝ)|)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |c + z - (s : ℝ)| ≤ T / B ^ 4 at hsx
    linarith

private theorem singular_on_minor {p B T : ℝ} {r : ℚ}
    (hp : 2 < p) (hB : 0 < B) {η : ℝ} (hη : 0 < η)
    (hsub : Ioo (-η) η ⊆ minorOffsets B T r) :
    (∫⁻ z in minorOffsets B T r, ENNReal.ofReal ((min 1 (|z| * B ^ 4)) ^ (-p))) = ⊤ := by
  let f : ℝ → ℝ := fun z => (min 1 (|z| * B ^ 4)) ^ (-p)
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hf₀ (z : ℝ) : 0 ≤ f z :=
    Real.rpow_nonneg (le_min (by norm_num) (by positivity)) _
  by_contra h
  have hfinite : (∫⁻ z in minorOffsets B T r, ENNReal.ofReal (f z)) < ⊤ :=
    lt_top_iff_ne_top.mpr h
  have hi : IntegrableOn f (minorOffsets B T r) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)] using hfinite
  exact singular p B η hp hB hη (hi.mono_set hsub)

private def approx (B : ℝ) (r : ℚ) (x : ℝ) : Prop :=
  (r.den : ℝ) ≤ B ^ 2 ∧ |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * B ^ 2) ∧
    0 ≤ r.num ∧ r.num ≤ (r.den : ℤ)

private theorem approx_exists (B x : ℝ) (hB : 2 ≤ B) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ r : ℚ, approx B r x := by
  have hb2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith
  have hN : 0 < ⌊B ^ 2⌋₊ :=
    Nat.le_floor (n := 1) (by simpa only [Nat.cast_one] using (show (1 : ℝ) ≤ B ^ 2 by linarith))
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hq : (r.den : ℝ) ≤ B ^ 2 :=
    (Nat.cast_le.mpr hden).trans (Nat.floor_le (by positivity))
  have ha : |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * B ^ 2) := by
    refine hr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [mul_comm (r.den : ℝ)]
    gcongr
    exact (Nat.lt_floor_add_one (B ^ 2)).le
  have he : |(r.den : ℝ) * x - (r.num : ℝ)| < 1 := by
    rw [rat_mul_sub]
    calc
      (r.den : ℝ) * |x - (r : ℝ)| ≤ (r.den : ℝ) * (1 / ((r.den : ℝ) * B ^ 2)) :=
        mul_le_mul_of_nonneg_left ha hd.le
      _ = 1 / B ^ 2 := by field_simp
      _ < 1 := (div_lt_one (by positivity : 0 < B ^ 2)).mpr (by linarith)
  have hx₀ := hx.1
  have hx₁ := hx.2
  refine ⟨r, hq, ha, ?_, ?_⟩
  · by_contra! hn
    have hn' : (r.num : ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    have hp := mul_nonneg hd.le hx₀
    linarith [(abs_lt.mp he).2]
  · by_contra! hn
    have hn' : (r.den : ℝ) + 1 ≤ (r.num : ℝ) := by
      exact_mod_cast (show (r.den : ℤ) + 1 ≤ r.num by omega)
    have h := mul_le_mul_of_nonneg_left hx₁ hd.le
    linarith [(abs_lt.mp he).1]

private theorem height_bounds {B x : ℝ} {r : ℚ} (hB : 2 ≤ B) (h : approx B r x) :
    0 < height B r x ∧ height B r x ≤ B ^ 2 ∧ weyl B r x ≤ 3 / height B r x := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hb2 : 0 < B ^ 2 := by positivity
  have hb3 : 0 < B ^ 3 := by positivity
  have hb4 : 0 < B ^ 4 := by positivity
  have hx : (r.den : ℝ) * |x - (r : ℝ)| ≤ (B ^ 2)⁻¹ := by
    calc
      _ ≤ (r.den : ℝ) * (1 / ((r.den : ℝ) * B ^ 2)) :=
        mul_le_mul_of_nonneg_left h.2.1 hd.le
      _ = _ := by field_simp
  have hh₀ : 0 < height B r x := hd.trans_le (le_max_left _ _)
  have hh₁ : height B r x ≤ B ^ 2 := by
    apply max_le h.1
    rw [rat_mul_sub]
    calc
      _ ≤ B ^ 4 * (B ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hx hb4.le
      _ = _ := by field_simp
  have hi : (B ^ 2)⁻¹ ≤ (height B r x)⁻¹ := inv_anti₀ hh₀ hh₁
  have hi3 : (B ^ 3)⁻¹ ≤ (B ^ 2)⁻¹ := by
    apply inv_anti₀ hb2
    calc
      B ^ 2 = B ^ 2 * 1 := by ring
      _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left (by linarith) hb2.le
      _ = B ^ 3 := by ring
  have hi4 : (r.den : ℝ) / B ^ 4 ≤ (B ^ 2)⁻¹ := by
    apply (div_le_iff₀ hb4).mpr
    calc
      _ ≤ B ^ 2 := h.1
      _ = _ := by field_simp
  refine ⟨hh₀, hh₁, ?_⟩
  unfold weyl
  rw [show 3 / height B r x = 3 * (height B r x)⁻¹ by rfl]
  linarith [hi3.trans hi, (max_le hx hi4).trans hi]

private def band (B L U : ℝ) : Set ℝ :=
  ⋃ r : ℚ, {x | approx B r x ∧ L ≤ height B r x ∧ height B r x ≤ U}

/-- For denominator at most U there are at most q+1 centres of denominator q.
Their covering intervals have length 2U/(q B^4). -/
private theorem band_volume {B L U : ℝ} (hB : 2 ≤ B) (hU : 0 ≤ U) :
    volume (band B L U) ≤ ENNReal.ofReal (4 * U ^ 2 / B ^ 4) := by
  have hb4 : 0 < B ^ 4 := by positivity
  let width (q : ℕ) : ℝ := U / (((q + 1 : ℕ) : ℝ) * B ^ 4)
  let interval (q a : ℕ) := Icc
    ((a : ℝ) / ((q + 1 : ℕ) : ℝ) - width q)
    ((a : ℝ) / ((q + 1 : ℕ) : ℝ) + width q)
  let s (q : ℕ) := ⋃ a ∈ Finset.range (q + 2), interval q a
  have hsub : band B L U ⊆ ⋃ q ∈ Finset.range ⌊U⌋₊, s q := by
    intro x hx
    obtain ⟨r, hr, _, hu⟩ := mem_iUnion.mp hx
    have hq : r.den ≤ ⌊U⌋₊ := Nat.le_floor ((le_max_left _ _).trans hu)
    obtain ⟨q, hq'⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
    change r.den = q + 1 at hq'
    have ha : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hr.2.2.1
    have ha' : r.num.toNat ≤ r.den := by
      exact_mod_cast (show (r.num.toNat : ℤ) ≤ (r.den : ℤ) by rw [ha]; exact hr.2.2.2)
    have hw : |x - (r : ℝ)| ≤ width q := by
      have hl := (le_max_right (r.den : ℝ) (B ^ 4 * |(r.den : ℝ) * x - (r.num : ℝ)|)).trans hu
      rw [rat_mul_sub] at hl
      unfold width
      rw [le_div_iff₀ (by positivity), ← hq']
      nlinarith only [hl]
    have hcenter : (r : ℝ) = (r.num.toNat : ℝ) / ((q + 1 : ℕ) : ℝ) := by
      have haR : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast ha
      rw [Rat.cast_def, haR, hq']
    rw [hcenter] at hw
    have hh := abs_le.mp hw
    apply mem_iUnion.mpr
    refine ⟨q, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact mem_iUnion.mpr ⟨r.num.toNat, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩⟩
  have hsa (q a : ℕ) :
      volume (interval q a) = ENNReal.ofReal (2 * width q) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hsq (q : ℕ) : volume (s q) ≤ ENNReal.ofReal (4 * U / B ^ 4) := by
    apply (measure_biUnion_finset_le _ _).trans
    simp only [hsa, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [width]
    push_cast
    have hq : 0 < (q : ℝ) + 1 := by positivity
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hU]
  have hs : volume (⋃ q ∈ Finset.range ⌊U⌋₊, s q) ≤
      ENNReal.ofReal (4 * U ^ 2 / B ^ 4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun q _ => hsq q).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ U * (4 * U / B ^ 4) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hU) (by positivity)
      _ = _ := by ring
  exact (measure_mono hsub).trans hs

private theorem minor_covered {B T : ℝ} (hB : 2 ≤ B) (hT : 0 < T) :
    minor B T ⊆ ⋃ k : ℕ, band B (T * 2 ^ k) (T * 2 ^ (k + 1)) := by
  intro x hx
  obtain ⟨r, hr⟩ := approx_exists B x hB hx.1
  have hheight : T < height B r x := by
    by_contra! h
    apply hx.2
    refine ⟨r, (le_max_left _ _).trans h, ?_⟩
    have hh := (le_max_right (r.den : ℝ) (B ^ 4 * |(r.den : ℝ) * x - (r.num : ℝ)|)).trans h
    rw [rat_mul_sub] at hh
    have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have h₁ : |x - (r : ℝ)| ≤ (r.den : ℝ) * |x - (r : ℝ)| := by
      simpa using mul_le_mul_of_nonneg_right hd (abs_nonneg (x - (r : ℝ)))
    exact (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [hh, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B ^ 4)])
  have hlevel : 1 ≤ height B r x / T := (le_div_iff₀ hT).mpr (by simpa using hheight.le)
  obtain ⟨k, hkl, hku⟩ := exists_nat_pow_near hlevel (by norm_num : (1 : ℝ) < 2)
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr
    ⟨r, hr, by simpa [mul_comm] using (le_div_iff₀ hT).mp hkl,
      by simpa [mul_comm] using ((div_lt_iff₀ hT).mp hku).le⟩⟩

private theorem band_integral {p B T A : ℝ} {S : ℝ → ℂ}
    (hp : 2 < p) (hB : 2 ≤ B) (hT : 0 < T) (hA : 0 ≤ A)
    (hS : ∀ (r : ℚ) (x : ℝ), approx B r x → ‖S x‖ ≤ A * (weyl B r x) ^ p)
    (k : ℕ) :
    (∫⁻ x in band B (T * 2 ^ k) (T * 2 ^ (k + 1)), ENNReal.ofReal ‖S x‖) ≤
      ENNReal.ofReal (16 * (3 : ℝ) ^ p * A * B ^ (-4 : ℝ) * T ^ (2 - p) *
        ((2 : ℝ) ^ (2 - p)) ^ k) := by
  let L : ℝ := T * 2 ^ k
  let U : ℝ := T * 2 ^ (k + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hU' : U = 2 * L := by dsimp [L, U]; rw [pow_succ]; ring
  have hpoint (x : ℝ) (h : x ∈ band B L U) : ‖S x‖ ≤ A * (3 / L) ^ p := by
    obtain ⟨r, hr, hl, _⟩ := mem_iUnion.mp h
    have hnonneg : 0 ≤ weyl B r x := by
      unfold weyl
      exact add_nonneg (add_nonneg (by positivity) ((by positivity : 0 ≤
        (r.den : ℝ) * |x - (r : ℝ)|).trans (le_max_left _ _)))
        (inv_nonneg.mpr (height_bounds hB hr).1.le)
    have hupper : weyl B r x ≤ 3 / L :=
      (height_bounds hB hr).2.2.trans
        (div_le_div_of_nonneg_left (by norm_num) hL hl)
    exact (hS r x hr).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hupper (by linarith)) hA)
  calc
    _ ≤ ∫⁻ _ in band B L U, ENNReal.ofReal (A * (3 / L) ^ p) :=
      setLIntegral_mono measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (hpoint x hx))
    _ ≤ ENNReal.ofReal (A * (3 / L) ^ p) * ENNReal.ofReal (4 * U ^ 2 / B ^ 4) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact band_volume hB hU
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfactor : L ^ (2 - p) = T ^ (2 - p) * ((2 : ℝ) ^ (2 - p)) ^ k := by
        dsimp [L]
        rw [Real.mul_rpow hT.le (by positivity), ← Real.rpow_natCast 2 k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (k : ℝ),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hU', Real.div_rpow (by norm_num) hL.le, Real.rpow_neg (by positivity : 0 ≤ B)]
      rw [mul_assoc (16 * (3 : ℝ) ^ p * A * (B ^ (4 : ℝ))⁻¹), ← hfactor, Real.rpow_sub hL]
      norm_num
      ring

private theorem repair (p B Δ A : ℝ) (S : ℝ → ℂ)
    (hp : 2 < p) (hB : 2 ≤ B) (hA : 0 ≤ A)
    (hS : ∀ (r : ℚ) (x : ℝ), approx B r x → ‖S x‖ ≤ A * (weyl B r x) ^ p) :
    (∫⁻ x in minor B (B ^ Δ), ENNReal.ofReal ‖S x‖) ≤
      ENNReal.ofReal ((16 * (3 : ℝ) ^ p / (1 - (2 : ℝ) ^ (2 - p))) * A *
        B ^ (-4 - Δ * (p - 2))) := by
  let T : ℝ := B ^ Δ
  let ρ : ℝ := (2 : ℝ) ^ (2 - p)
  let C : ℝ := 16 * (3 : ℝ) ^ p * A * B ^ (-4 : ℝ) * T ^ (2 - p)
  have hT : 0 < T := by dsimp [T]; positivity
  have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : Summable (fun k : ℕ => C * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ₀ hρ₁).mul_left _
  calc
    _ ≤ ∫⁻ x in ⋃ k : ℕ, band B (T * 2 ^ k) (T * 2 ^ (k + 1)), ENNReal.ofReal ‖S x‖ :=
      lintegral_mono' (Measure.restrict_mono (minor_covered hB hT) le_rfl) le_rfl
    _ ≤ ∑' k : ℕ, ∫⁻ x in band B (T * 2 ^ k) (T * 2 ^ (k + 1)), ENNReal.ofReal ‖S x‖ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * ρ ^ k) :=
      ENNReal.tsum_le_tsum (band_integral hp hB hT hA hS)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
        tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁]
      congr 1
      dsimp [C, T, ρ]
      rw [← Real.rpow_mul (by positivity : 0 ≤ B),
        show -4 - Δ * (p - 2) = -4 + Δ * (2 - p) by ring,
        Real.rpow_add (by positivity : 0 < B)]
      ring

end OMA.S_mo_413303

open OMA.S_mo_413303 in
theorem OMA.solution : type_of% @OMA.S_mo_413303.main := by
  intro n hn
  dsimp only
  have hp : 2 < (n : ℝ) / 24 := by
    have h : (48 : ℝ) < n := by exact_mod_cast hn
    linarith
  refine ⟨fun B η hB hη => singular _ B η hp hB hη, ?_, ?_⟩
  · intro B Δ hB hΔ hΔ₁
    have hB₁ : 1 ≤ B := by linarith
    have hT : 1 ≤ B ^ Δ := Real.one_le_rpow hB₁ hΔ.le
    have hTB : B ^ Δ ≤ B := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB₁ hΔ₁.le
    obtain ⟨r, hnum, hden, hlarge, hsmall, η, hη, hsub⟩ := minor_window hB hT hTB
    exact ⟨r, hnum, hden, hlarge, hsmall, ⟨η, hη, hsub⟩,
      singular_on_minor hp (by positivity) hη hsub⟩
  · intro B Δ ε K S hB _ hK hS
    have h := repair ((n : ℝ) / 24) B Δ (K * B ^ ((n : ℝ) + ε)) S hp hB
      (by positivity) (fun r x hr => hS r x hr.1 hr.2.1)
    refine h.trans_eq ?_
    congr 1
    have heq : B ^ ((n : ℝ) - 4 - Δ * ((n : ℝ) / 24 - 2) + ε) =
        B ^ ((n : ℝ) + ε) * B ^ (-4 - Δ * ((n : ℝ) / 24 - 2)) := by
      rw [show (n : ℝ) - 4 - Δ * ((n : ℝ) / 24 - 2) + ε =
        ((n : ℝ) + ε) + (-4 - Δ * ((n : ℝ) / 24 - 2)) by ring]
      exact Real.rpow_add (by positivity : 0 < B) _ _
    rw [heq]
    ring
