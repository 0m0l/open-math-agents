import OMAStatements.S_mo_486481

open OMA.S_mo_486481
open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.P_mo_486481

def refl (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (-x)

lemma neg_mp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
  Measure.measurePreserving_neg volume

lemma dec_refl {f u v : ℝ → ℝ} (h : Decomposition f u v) :
    Decomposition (refl f) (refl u) (refl v) := by
  refine ⟨h.1.comp_measurePreserving neg_mp, h.2.1.comp_measurePreserving neg_mp, ?_⟩
  exact neg_mp.quasiMeasurePreserving.ae_eq_comp h.2.2

lemma K_le (t : ℝ) (f : ℝ → ℝ) :
    peetreK t (refl f) ≤ peetreK t f := by
  unfold peetreK
  apply le_sInf
  rintro c ⟨u, v, huv, rfl⟩
  apply sInf_le
  refine ⟨refl u, refl v, dec_refl huv, ?_⟩
  have hu := eLpNorm_comp_measurePreserving huv.1.aestronglyMeasurable neg_mp (p := 2)
  have hv := eLpNorm_comp_measurePreserving huv.2.1.aestronglyMeasurable neg_mp (p := 4)
  change eLpNorm u 2 volume + ENNReal.ofReal t * eLpNorm v 4 volume =
    eLpNorm (u ∘ fun x : ℝ => -x) 2 volume +
      ENNReal.ofReal t * eLpNorm (v ∘ fun x : ℝ => -x) 4 volume
  rw [hu, hv]

lemma K_eq (t : ℝ) (f : ℝ → ℝ) : peetreK t (refl f) = peetreK t f := by
  apply le_antisymm (K_le t f)
  have h := K_le t (refl f)
  have hh : refl (refl f) = f := by
    funext x
    change f (- -x) = f x
    rw [neg_neg]
  rw [hh] at h
  exact h

lemma interp_refl {ρ a f} (h : InRealInterpolation ρ a f) :
    InRealInterpolation ρ a (refl f) := by
  obtain ⟨⟨u, v, huv⟩, hm⟩ := h
  refine ⟨⟨refl u, refl v, dec_refl huv⟩, ?_⟩
  simpa only [K_eq] using hm

noncomputable def test : ℝ → ℝ :=
  (Ioi (1 : ℝ)).indicator (fun x => x ^ (-(1/2) : ℝ))

lemma test_good : InMusielakOrlicz test := by
  refine ⟨?_, 1, by norm_num, ?_⟩
  · apply Measurable.aemeasurable
    unfold test
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have h : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  apply ((integrable_indicator_iff measurableSet_Ioi).2 h).congr
  filter_upwards [] with x
  by_cases hx : 1 < x
  · have hp : 0 < x := by linarith
    simp only [test, indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx),
      young, if_pos hp, div_one, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  · simp [test, indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from hx), young]

lemma test_bad : ¬ InMusielakOrlicz (refl test) := by
  rintro ⟨_, c, hc, h⟩
  have h' := neg_mp.integrable_comp_of_integrable h
  have h'' := (h'.const_mul (c^2)).integrableOn (s := Ioi (1 : ℝ))
  have hi : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi 1) := by
    apply h''.congr_fun _ measurableSet_Ioi
    intro x hx
    have hp : 0 < x := by linarith [mem_Ioi.mp hx]
    change c^2 * young (-x) (|test (- -x)| / c) = _
    simp only [neg_neg, young, if_neg (show ¬ 0 < -x by linarith), test,
      indicator_of_mem hx, abs_of_nonneg (Real.rpow_nonneg hp.le _), div_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hc.ne'), ← Real.rpow_mul_natCast hp.le]
    norm_num
  have := (integrableOn_Ioi_rpow_iff (s := -1) (t := 1) (by norm_num)).mp hi
  linarith

end OMA.P_mo_486481

open OMA.P_mo_486481

theorem OMA.solution : type_of% @OMA.S_mo_486481.main := by
  intro ρ a h H
  exact test_bad ((H (refl test)).mp (interp_refl ((H test).mpr test_good)))
