import OMAStatements.S_mo_188376

open OMA.S_mo_188376
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace OMA.P_mo_188376

noncomputable def D : Cube 1 := ⟨0, 1 / 4, by norm_num⟩
noncomputable def Q0 : Cube 1 := ⟨0, 1, by norm_num⟩
noncomputable def b : Point 1 → ℂ := D.carrier.indicator (fun _ => 1)

lemma mCube (Q : Cube 1) : volume Q.carrier = ENNReal.ofReal Q.side := by
  simp [Cube.carrier, Real.volume_Icc_pi, Fin.prod_univ_one]

lemma mpos (Q : Cube 1) : volume Q.carrier ≠ 0 := by
  rw [mCube]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr Q.side_pos)

lemma mfin (Q : Cube 1) : volume Q.carrier ≠ ∞ := by
  simp [mCube]

lemma ms (Q : Cube 1) : MeasurableSet Q.carrier := measurableSet_Icc

lemma mean_eq (Q : Cube 1) :
    cubeMean Q b = (((volume (D.carrier ∩ Q.carrier)).toReal /
      (volume Q.carrier).toReal : ℝ) : ℂ) := by
  rw [cubeMean, b, integral_indicator_const _ (ms D), MeasureTheory.measureReal_restrict_apply (ms D)]
  simp [measureReal_def, div_eq_mul_inv, mul_comm]

lemma b_mem : LocallyIntegrable b volume ∧ oscillationNorm 1 b < ∞ := by
  refine ⟨(locallyIntegrable_const (1 : ℂ)).indicator (ms D), ?_⟩
  apply lt_of_le_of_lt ?_ (by simp : (1 : ℝ≥0∞) < ∞)
  unfold oscillationNorm
  apply iSup_le
  intro Q
  rw [mean_eq]
  simp only [ENNReal.rpow_one, div_one]
  let r := (volume (D.carrier ∩ Q.carrier)).toReal / (volume Q.carrier).toReal
  have hr : 0 ≤ r := by positivity
  have hr' : r ≤ 1 := by
    apply div_le_one_of_le₀
    · exact ENNReal.toReal_mono (mfin Q) (measure_mono inter_subset_right)
    · exact ENNReal.toReal_nonneg
  have hb (x : Point 1) : ‖b x - (r : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ D.carrier
    · simp [b, hx, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        abs_of_nonneg (sub_nonneg.mpr hr')]
      linarith
    · simp [b, hx, Complex.norm_real, abs_of_nonneg hr, hr']
  change (volume Q.carrier)⁻¹ * (∫⁻ x in Q.carrier, ‖b x - (r : ℂ)‖ₑ ∂volume) ≤ 1
  calc
    _ ≤ (volume Q.carrier)⁻¹ * (∫⁻ _ in Q.carrier, (1 : ℝ≥0∞) ∂volume) :=
      mul_le_mul_right (lintegral_mono hb) _
    _ = 1 := by simp [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel, mpos, mfin]

lemma atom_enorm {a : IntegrableClass 1} (ha : IsAtom (4 / 3) a) :
    eLpNorm a 1 volume ≤ 1 := by
  obtain ⟨Q, hs, hp, hz⟩ := ha
  have he : Q.carrier.indicator (fun x => a x) =ᵐ[volume] (fun x => a x) := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ Q.carrier <;> simp [h, hx]
  have hEq (p : ℝ≥0∞) : eLpNorm a p (volume.restrict Q.carrier) = eLpNorm a p volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (ms Q), eLpNorm_congr_ae he]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := ENNReal.ofReal (4 / 3))
    (by norm_num [← ENNReal.ofReal_one]) ((Lp.aestronglyMeasurable a).restrict (s := Q.carrier))
  rw [hEq, hEq, Measure.restrict_apply_univ] at h
  have hcalc : (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (4 / 3)).toReal) = 1 / 4 := by norm_num
  rw [hcalc] at h
  have hp' : eLpNorm a (ENNReal.ofReal (4 / 3)) volume ≤ (volume Q.carrier) ^ (-1 / 4 : ℝ) := by
    convert hp using 2 <;> norm_num
  refine h.trans ((mul_le_mul_left hp' _).trans_eq ?_)
  rw [← ENNReal.rpow_add _ _ (mpos Q) (mfin Q)]
  norm_num

lemma pairing_bound {a : IntegrableClass 1} (ha : IsAtom (4 / 3) a) :
    ‖∫ x, b x * a x ∂volume‖ ≤ 1 / 2 := by
  have hi : Integrable (fun x => a x) volume := memLp_one_iff_integrable.mp (Lp.memLp a)
  have hbi : (fun x => b x * a x) = D.carrier.indicator (fun x => a x) := by
    funext x
    by_cases hx : x ∈ D.carrier <;> simp [b, hx]
  have hj : Integrable (fun x => b x * a x) volume := hbi ▸ hi.indicator (ms D)
  have hz := ha.choose_spec.2.2
  have he : (∫ x, (b x - 1 / 2) * a x ∂volume) = ∫ x, b x * a x ∂volume := by
    simp_rw [sub_mul]
    rw [integral_sub hj (hi.const_mul _), integral_const_mul, hz, mul_zero, sub_zero]
  rw [← he, ← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2), ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hnorm (x : Point 1) : ‖b x - (1 / 2 : ℂ)‖ₑ = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_norm]
    congr 1
    by_cases hx : x ∈ D.carrier
    · rw [show b x = 1 by simp [b, hx], show (1 - 1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num [Real.norm_eq_abs]
    · simp [b, hx, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  simp_rw [enorm_mul, hnorm]
  rw [lintegral_const_mul'' _ (Lp.aestronglyMeasurable a).enorm, ← eLpNorm_one_eq_lintegral_enorm]
  simpa using mul_le_mul_right (atom_enorm ha) (ENNReal.ofReal (1 / 2))

noncomputable def asHardy {a : IntegrableClass 1} (ha : IsAtom (4 / 3) a) : Hardy 1 (4 / 3) :=
  ⟨a, fun j => if j = 0 then 1 else 0, fun _ => a, by
    refine ⟨?_, fun _ => ha, ?_⟩
    · simpa [apply_ite] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
    · simpa [apply_ite] using hasSum_ite_eq (0 : ℕ) a⟩

lemma F_bound (F : HardyDual 1 (4 / 3))
    (hF : ∀ a : Hardy 1 (4 / 3), IsAtom (4 / 3) a.val → ‖F.val a‖ ≤ 1 / 2)
    (f : Hardy 1 (4 / 3)) : ‖F.val f‖ ≤ (1 / 2) * hardyNorm f := by
  classical
  obtain ⟨C, hC, hbound⟩ := F.property.2
  have hcost (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
      (h : AtomicExpansion (4 / 3) f.val c a) : ‖F.val f‖ ≤ (1 / 2) * ∑' j, ‖c j‖ := by
    obtain ⟨hs, ha, hsum⟩ := h
    let t (k : ℕ) : Hardy 1 (4 / 3) :=
      ⟨f.val - ∑ i ∈ Finset.range k, c i • a i, fun j => c (j+k), fun j => a (j+k),
      (summable_nat_add_iff k).2 hs, fun j => ha _, (hasSum_nat_add_iff' k).2 hsum⟩
    have hc (k : ℕ) : hardyNorm (t k) ≤ ∑' j, ‖c (j+k)‖ := by
      apply csInf_le
      · exact ⟨0, fun r ⟨cc, aa, hh, hr⟩ => by rw [hr]; exact tsum_nonneg fun _ => norm_nonneg _⟩
      · exact ⟨fun j => c (j+k), fun j => a (j+k),
          ⟨(summable_nat_add_iff k).2 hs, fun j => ha _, (hasSum_nat_add_iff' k).2 hsum⟩, rfl⟩
    have hrec (k : ℕ) : F.val (t k) = c k * F.val (asHardy (ha k)) + F.val (t (k+1)) := by
      apply F.property.1
      change f.val - _ = c k • a k + (f.val - _)
      rw [Finset.sum_range_succ]
      abel
    have hineq (k : ℕ) :
        ‖F.val f‖ ≤ (1 / 2) * (∑ j ∈ Finset.range k, ‖c j‖) + ‖F.val (t k)‖ := by
      induction k with
      | zero =>
        have heq : t 0 = f := Subtype.ext (by simp [t])
        simp [heq]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have ht := norm_add_le (c k * F.val (asHardy (ha k))) (F.val (t (k+1)))
        rw [← hrec, norm_mul] at ht
        have hh := mul_le_mul_of_nonneg_left (hF (asHardy (ha k)) (ha k)) (norm_nonneg (c k))
        linarith
    have hlim := (hs.hasSum.tendsto_sum_nat.const_mul (1 / 2 : ℝ)).add
      ((tendsto_sum_nat_add (fun j => ‖c j‖)).const_mul C)
    apply ge_of_tendsto' (by simpa only [mul_zero, add_zero] using hlim)
    intro k
    exact (hineq k).trans (add_le_add_right ((hbound _).trans (mul_le_mul_of_nonneg_left (hc k) hC)) _)
  have hne : {cost : ℝ | ∃ coeff atoms, AtomicExpansion (4 / 3) f.val coeff atoms ∧
        cost = ∑' j, ‖coeff j‖}.Nonempty := by
    obtain ⟨c,a,h⟩ := f.property
    exact ⟨_, c,a,h,rfl⟩
  have hh : 2 * ‖F.val f‖ ≤ hardyNorm f := by
    apply le_csInf hne
    rintro r ⟨c,a,h,rfl⟩
    linarith [hcost c a h]
  linarith

lemma osc_large : ENNReal.ofReal (1 / 2) < oscillationNorm 4 b := by
  have hsub : D.carrier ⊆ Q0.carrier := by
    intro x hx
    exact ⟨hx.1, fun i => by have h := hx.2 i; simp [D] at h; simp [Q0]; linarith⟩
  have hmean : cubeMean Q0 b = (1 / 4 : ℂ) := by
    rw [mean_eq, inter_eq_left.mpr hsub, mCube, mCube]
    norm_num [D, Q0]
  have hlower : ENNReal.ofReal (81 / 1024) ≤
      ∫⁻ x in Q0.carrier, ‖b x - cubeMean Q0 b‖ₑ ^ (4 : ℝ) ∂volume := by
    apply le_trans _ (lintegral_mono_set hsub)
    have he : (∫⁻ x in D.carrier, ‖b x - cubeMean Q0 b‖ₑ ^ (4 : ℝ) ∂volume) =
        ∫⁻ _ in D.carrier, ENNReal.ofReal (81 / 256) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (ms D)] with x hx
      rw [hmean, b, indicator_of_mem hx, ← ofReal_norm]
      rw [show (1 - 1 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
      norm_num [Real.rpow_ofNat]
    rw [he, lintegral_const, Measure.restrict_apply_univ, mCube, D]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 81 / 256)]
    norm_num
  apply lt_of_lt_of_le _ (le_iSup _ Q0)
  rw [mCube]
  change ENNReal.ofReal (1 / 2) < ((ENNReal.ofReal 1)⁻¹ * _) ^ (1 / 4 : ℝ)
  simp only [ENNReal.ofReal_one, inv_one, one_mul]
  apply lt_of_lt_of_le _ (ENNReal.rpow_le_rpow hlower (by norm_num))
  rw [one_div, ← ENNReal.rpow_lt_rpow_iff (z := 4) (by norm_num), ← ENNReal.rpow_mul]
  rw [show (1 / 4 * 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  norm_num [Real.rpow_ofNat, ENNReal.ofReal_lt_ofReal_iff]

end OMA.P_mo_188376

open OMA.P_mo_188376

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188376.main) := by
  intro h
  obtain ⟨T, _, _, _, hp, hi⟩ := h 1 (by decide) (4 / 3) (by norm_num)
  let B : BMO 1 := ⟨b, b_mem⟩
  have ha (a : Hardy 1 (4 / 3)) (ha : IsAtom (4 / 3) a.val) :
      ‖(T B).val a‖ ≤ 1 / 2 := by
    rw [hp B a ha]
    exact pairing_bound ha
  have hnorm : dualNorm (T B) ≤ 1 / 2 := by
    unfold dualNorm
    by_cases hn : {r : ℝ | ∃ f : Hardy 1 (4 / 3), hardyNorm f ≤ 1 ∧ r = ‖(T B).val f‖}.Nonempty
    · apply csSup_le hn
      rintro r ⟨f,hf,rfl⟩
      linarith [F_bound (T B) ha f]
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
      norm_num
  have his := hi B
  norm_num at his
  exact (not_lt_of_ge ((le_of_eq his.symm).trans (ENNReal.ofReal_le_ofReal hnorm))) osc_large
