import OMAStatements.S_arxiv_2310_09288
import Mathlib

namespace OMA_H_O
open MeasureTheory Real

lemma nrm {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : AEStronglyMeasurable f μ) (r : ℝ) (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r) := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (f := f) (p := ENNReal.ofReal r)
    (by simpa using hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  exact h

lemma nrm2 {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := nrm μ f hf 2 (by norm_num)
  rw [show ENNReal.ofReal 2 = 2 by simp] at h
  rw [h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma alg (N W G P : ENNReal) (e M C θ u : ℝ) (hM : 0 ≤ M) (hC : 0 < C) (hu : 0 < u)
    (h0 : 0 < θ) (h1 : θ < 1) (hN : N ≠ ⊤)
    (hsm : u ^ 2 + M * (C * u ^ θ) ^ 2 < e)
    (hP : P ≤ ENNReal.ofReal C * N ^ (1 - θ) * G ^ θ)
    (h : ENNReal.ofReal e * N ^ 2 ≤ W ^ 2 + ENNReal.ofReal M * P ^ 2) :
    N ≤ ENNReal.ofReal u⁻¹ * (W + G) := by
  by_contra hcon
  rw [not_le] at hcon
  have hX : W + G ≤ ENNReal.ofReal u * N := by
    calc W + G = ENNReal.ofReal u * (ENNReal.ofReal u⁻¹ * (W + G)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le, mul_inv_cancel₀ hu.ne']; simp
      _ ≤ _ := by gcongr
  have hW : W ≤ ENNReal.ofReal u * N := le_self_add.trans hX
  have hG : G ≤ ENNReal.ofReal u * N := le_add_self.trans hX
  have hNpos : 0 < N := lt_of_le_of_lt zero_le hcon
  have hP2 : P ≤ ENNReal.ofReal (C * u ^ θ) * N := by
    calc P ≤ ENNReal.ofReal C * N ^ (1 - θ) * (ENNReal.ofReal u * N) ^ θ := by
          refine hP.trans ?_
          gcongr
      _ = ENNReal.ofReal C * ENNReal.ofReal u ^ θ * (N ^ (1 - θ) * N ^ θ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le]; ring
      _ = _ := by
          rw [← ENNReal.rpow_add _ _ hNpos.ne' hN, ENNReal.ofReal_rpow_of_pos hu,
            ← ENNReal.ofReal_mul hC.le]
          simp
  have h3 : ENNReal.ofReal e * N ^ 2 ≤ ENNReal.ofReal (u ^ 2 + M * (C * u ^ θ) ^ 2) * N ^ 2 := by
    have hk : 0 ≤ C * u ^ θ := by positivity
    calc _ ≤ (ENNReal.ofReal u * N) ^ 2 + ENNReal.ofReal M * (ENNReal.ofReal (C * u ^ θ) * N) ^ 2 := by
          refine h.trans ?_
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hM,
            ENNReal.ofReal_pow hu.le, ENNReal.ofReal_pow hk]
          ring
  have h4 := (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hNpos.ne') (ENNReal.pow_ne_top hN)).1 h3
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  linarith

lemma ex (e M C θ : ℝ) (he : 0 < e) (h0 : 0 < θ) :
    ∃ u : ℝ, 0 < u ∧ u ^ 2 + M * (C * u ^ θ) ^ 2 < e := by
  have hc : Continuous (fun u : ℝ => u ^ 2 + M * (C * u ^ θ) ^ 2) := by
    have := Real.continuous_rpow_const h0.le
    fun_prop
  have hev : ∀ᶠ u in nhds (0:ℝ), u ^ 2 + M * (C * u ^ θ) ^ 2 < e := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa [Real.zero_rpow h0.ne'] using he
  obtain ⟨u, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  exact ⟨u, h2, h1⟩

lemma sqz (a z : ℝ) (ha : 0 ≤ a) : ‖√a * z‖ₑ ^ 2 = ENNReal.ofReal a * ‖z‖ₑ ^ 2 := by
  rw [enorm_mul, mul_pow, Real.enorm_of_nonneg (Real.sqrt_nonneg a),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt ha]

end OMA_H_O

open MeasureTheory Real OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09288.main := by
  constructor
  · intro d hd p e C M hp he hC hM
    have hd2 : (2:ℝ) ≤ d := by rcases hd with h | h <;> subst h <;> norm_num
    have hp1 : 1 < p := by linarith
    have h0 : 0 < (d:ℝ) / (2 * p) := by positivity
    have h1 : (d:ℝ) / (2 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
    obtain ⟨u, hu, hsm⟩ := ex e M C _ he h0
    refine ⟨u⁻¹, by positivity, ?_⟩
    intro α _ μ η z G hη hz hnn hc2 hfin hGN
    have hηm := hη.aemeasurable
    have hzm := hz.aemeasurable
    refine alg _ _ _ _ e M C _ u hM hC hu h0 h1 hfin hsm hGN ?_
    have hq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
    have hpm : 0 < p - 1 := by linarith
    have hqpos : 0 < p / (p - 1) := by positivity
    have hsz : AEStronglyMeasurable (fun x => √(η x) * z x) μ :=
      AEMeasurable.aestronglyMeasurable (by fun_prop)
    have hmm : AEStronglyMeasurable (fun x => max (e - η x) 0) μ :=
      AEMeasurable.aestronglyMeasurable (by fun_prop)
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq
      (f := fun x => ‖max (e - η x) 0‖ₑ) (g := fun x => ‖z x‖ₑ ^ 2) (by fun_prop) (by fun_prop)
    rw [← nrm μ _ hmm p (by linarith)] at hH
    have hzz : (∫⁻ x, (‖z x‖ₑ ^ 2) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1)))
        = eLpNorm z (ENNReal.ofReal (2 * p / (p - 1))) μ ^ 2 := by
      rw [nrm μ z hz _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      · refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        push_cast
        ring
      · push_cast
        field_simp
    rw [hzz] at hH
    rw [nrm2 μ z hz, nrm2 μ _ hsz, ← lintegral_const_mul'' _ (by fun_prop)]
    calc _ ≤ ∫⁻ x, (‖√(η x) * z x‖ₑ ^ 2 + ‖max (e - η x) 0‖ₑ * ‖z x‖ₑ ^ 2) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hnn] with x hx
          rw [sqz _ _ hx, Real.enorm_of_nonneg (le_max_right _ _), ← add_mul,
            ← ENNReal.ofReal_add hx (le_max_right _ _)]
          gcongr
          linarith [le_max_left (e - η x) 0]
      _ = _ := lintegral_add_left' (by fun_prop) _
      _ ≤ _ := by
          gcongr
          refine le_trans hH ?_
          gcongr
  · intro δ C M hδ hC hM
    refine ⟨C * (√M + 1 / √δ + 1), by positivity, ?_⟩
    intro α _ μ η z G hη hz hnn hpos hc1 hLe
    have hηm := hη.aemeasurable
    have hzm := hz.aemeasurable
    have hsd : 0 < √δ := Real.sqrt_pos.2 hδ
    have hsz : AEStronglyMeasurable (fun x => √(η x) * z x) μ :=
      AEMeasurable.aestronglyMeasurable (by fun_prop)
    have hA : eLpNorm (fun x => if η x ≥ δ then z x else 0) 2 μ ≤
            ENNReal.ofReal (1 / √δ) * eLpNorm (fun x => √(η x) * z x) 2 μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      refine Filter.Eventually.of_forall fun x => ?_
      split_ifs with h
      · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
        have : 1 ≤ 1 / √δ * √(η x) := by
          rw [one_div, ← div_eq_inv_mul, one_le_div hsd]
          exact Real.sqrt_le_sqrt h
        nlinarith [norm_nonneg (z x)]
      · rw [norm_zero]; positivity
    have hB : eLpNorm (fun x => if η x < δ then z x else 0) 1 μ ≤
            eLpNorm (fun x => √(η x) * z x) 2 μ * ENNReal.ofReal √M := by
      rw [eLpNorm_one_eq_lintegral_enorm] at hc1 ⊢
      have hset : NullMeasurableSet {x | η x < δ} μ := nullMeasurableSet_lt hηm aemeasurable_const
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (f := fun x => ‖√(η x) * z x‖ₑ) (g := fun x => ENNReal.ofReal √(if η x < δ then (η x)⁻¹ else 0))
        (by fun_prop) (by
          have : AEMeasurable (fun x => if η x < δ then (η x)⁻¹ else 0) μ :=
            (Measurable.ite measurableSet_Iio measurable_inv measurable_const :
              Measurable (fun t : ℝ => if t < δ then t⁻¹ else 0)).comp_aemeasurable hηm
          fun_prop)
      have h2 := nrm μ _ hsz 2 (by norm_num)
      rw [show ENNReal.ofReal 2 = 2 by simp] at h2
      rw [← h2] at hH
      refine le_trans ?_ (hH.trans ?_)
      · apply lintegral_mono_ae
        filter_upwards [hpos] with x hx
        simp only [Pi.mul_apply]
        split_ifs with h
        · have hx := hx h
          have hs := Real.sqrt_pos.2 hx
          rw [← Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← enorm_mul, Real.sqrt_inv]
          apply le_of_eq
          congr 1
          field_simp
        · simp
      · gcongr
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)]
        gcongr
        refine le_trans (lintegral_mono_ae ?_) hc1
        filter_upwards [hnn] with x hx
        have hi : 0 ≤ (if η x < δ then (η x)⁻¹ else 0) := by split_ifs <;> positivity
        rw [Real.enorm_of_nonneg hi, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_two, Real.sq_sqrt hi]
    refine ⟨hA, hB, hLe.trans ?_⟩
    rw [ENNReal.ofReal_mul hC.le, mul_assoc]
    gcongr
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_one]
    set W := eLpNorm (fun x => √(η x) * z x) 2 μ
    calc _ ≤ W * ENNReal.ofReal √M + ENNReal.ofReal (1 / √δ) * W + G := by gcongr
      _ ≤ (W * ENNReal.ofReal √M + ENNReal.ofReal (1 / √δ) * W + G) +
          (W + (ENNReal.ofReal √M + ENNReal.ofReal (1 / √δ)) * G) := le_self_add
      _ = _ := by ring
