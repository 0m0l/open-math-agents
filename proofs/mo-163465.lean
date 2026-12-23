import OMAStatements.S_mo_163465

open MeasureTheory
open OMA.S_mo_163465 (mean secondAbout tailShare)

theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ h_nonneg h_first h_second h_mean t ht
  -- Integrate the pointwise comparison on the chosen side of the threshold.
  have h_bound {s : Set ℝ} (hs : MeasurableSet s) (c k : ℝ) (hk : 0 < k)
      (h_pointwise : ∀ x ∈ s, x * k ≤ t * (x - c) ^ 2) :
      (∫ x in s, x ∂P) / mean P ≤ t * secondAbout P c / (k * mean P) := by
    have h_centered : Integrable (fun x : ℝ => (x - c) ^ 2) P :=
      ((h_second.sub (h_first.const_mul (2 * c))).add (integrable_const (c ^ 2))).congr
        (Filter.Eventually.of_forall fun x => by
          simp only [Pi.add_apply, Pi.sub_apply]
          ring)
    have h_comparison : (∫ x in s, x * k ∂P) ≤ ∫ x in s, t * (x - c) ^ 2 ∂P :=
      setIntegral_mono_on (h_first.mul_const k).integrableOn (h_centered.const_mul t).integrableOn
        hs h_pointwise
    rw [integral_mul_const, integral_const_mul] at h_comparison
    have h_moment : (∫ x in s, (x - c) ^ 2 ∂P) ≤ secondAbout P c :=
      setIntegral_le_integral h_centered (Filter.Eventually.of_forall fun x => sq_nonneg (x - c))
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      ((le_div_iff₀ hk).2 (h_comparison.trans (mul_le_mul_of_nonneg_left h_moment ht))) h_mean.le

  unfold tailShare
  refine ⟨⟨div_nonneg (setIntegral_nonneg_of_ae h_nonneg) h_mean.le,
    (div_le_one h_mean).2 (setIntegral_le_integral h_first h_nonneg)⟩, ?_, ?_⟩
  · intro a ha0 ha
    refine h_bound measurableSet_Ici a ((t - a) ^ 2) (sq_pos_of_pos (sub_pos.mpr ha)) ?_
    intro x hx
    have htx : t ≤ x := Set.mem_Ici.mp hx
    have h_sq : a ^ 2 ≤ t * x := by
      rw [pow_two]
      exact mul_le_mul ha.le (ha.le.trans htx) ha0 ht
    rw [← sub_nonneg]
    calc
      0 ≤ (x - t) * (t * x - a ^ 2) := mul_nonneg (sub_nonneg.mpr htx) (sub_nonneg.mpr h_sq)
      _ = t * (x - a) ^ 2 - x * (t - a) ^ 2 := by ring
  · intro b hb
    have h_complement : (∫ x in Set.Iio t, x ∂P) / mean P =
        1 - (∫ x in Set.Ici t, x ∂P) / mean P := by
      have h_integral : (∫ x in Set.Iio t, x ∂P) = mean P - (∫ x in Set.Ici t, x ∂P) := by
        simpa only [Set.compl_Ici, mean] using
          setIntegral_compl (s := Set.Ici t) measurableSet_Ici h_first
      rw [h_integral, sub_div, div_self h_mean.ne']
    rw [sub_le_comm, ← h_complement]
    refine h_bound measurableSet_Iio b ((b - t) ^ 2) (sq_pos_of_pos (sub_pos.mpr hb)) ?_
    intro x hx
    have hxt : x ≤ t := (Set.mem_Iio.mp hx).le
    have h_sq : (b - t) ^ 2 ≤ (x - b) ^ 2 := by
      rw [← neg_sub b x, neg_sq]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_sub_left hxt b) 2
    exact (mul_le_mul_of_nonneg_right hxt (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h_sq ht)
