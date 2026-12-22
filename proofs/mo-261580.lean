import OMAStatements.S_mo_261580
open OMA.S_mo_261580
open MeasureTheory ProbabilityTheory
namespace OMAAux_S_mo_261580
open MeasureTheory ProbabilityTheory Set
theorem main_aux : ¬ (∀ (a b : List ℝ), 0 < b.length → b.length < a.length →
    (∀ r ∈ a, 0 < r) → (∀ r ∈ b, 0 < r) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y X' Y' : Ω → ℝ),
    Measurable X → Measurable Y → Measurable X' → Measurable Y' →
    μ.map X = hypoexp a → μ.map Y = hypoexp b →
    μ.map X' = hypoexp a → μ.map Y' = hypoexp b →
    (∀ ω, Y ω < X ω) → (∀ ω, Y' ω < X' ω) →
    μ.map (fun ω => X ω - Y ω) = μ.map (fun ω => X' ω - Y' ω)) := by
  intro H
  let E : Measure ℝ := expMeasure 1
  haveI hE : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos
  have hIic : ∀ x : ℝ, 0 ≤ x → E.real (Iic x) = 1 - Real.exp (-x) := by
    intro x hx
    show (expMeasure 1).real (Iic x) = _
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos hx, one_mul]
  have hIoi : ∀ x : ℝ, 0 ≤ x → E.real (Ioi x) = Real.exp (-x) := by
    intro x hx
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hIic x hx]
    ring
  have hneg : E (Iic 0) = 0 := by
    have h1 := hIic 0 le_rfl
    simp only [neg_zero, Real.exp_zero, sub_self] at h1
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h1
  have hpos : ∀ᵐ x ∂E, 0 < x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext; simp
    rw [this]
    exact hneg
  let M : Measure (ℝ × ℝ) := E.prod E
  haveI : IsProbabilityMeasure M := by infer_instance
  have h2pos : ∀ᵐ z ∂M, 0 < z.1 ∧ 0 < z.2 := by
    have a1 : ∀ᵐ z ∂M, 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae hpos
    have a2 : ∀ᵐ z ∂M, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae hpos
    exact a1.and a2
  let S : ℝ × ℝ → ℝ := fun z => z.1 + z.2
  have hS : Measurable S := measurable_fst.add measurable_snd
  let G : Measure ℝ := M.map S
  haveI : IsProbabilityMeasure G := Measure.isProbabilityMeasure_map hS.aemeasurable
  have hGpos : ∀ᵐ s ∂G, 0 < s := by
    rw [ae_map_iff hS.aemeasurable (show MeasurableSet {s : ℝ | 0 < s} from measurableSet_Ioi)]
    filter_upwards [h2pos] with z hz
    exact add_pos hz.1 hz.2
  have hGtail : ∀ x : ℝ, 0 ≤ x → G (Ioi x) = ENNReal.ofReal ((1 + x) * Real.exp (-x)) := by
    intro x hx
    show M.map S (Ioi x) = _
    rw [Measure.map_apply hS measurableSet_Ioi]
    show (E.prod E) (S ⁻¹' Ioi x) = _
    rw [Measure.prod_apply (hS measurableSet_Ioi)]
    have hin : ∀ u : ℝ, Prod.mk u ⁻¹' (S ⁻¹' Ioi x) = Ioi (x - u) := by
      intro u
      ext v
      simp only [S, mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    simp only [hin]
    have hE1 : ∀ y : ℝ, y ≤ 0 → E (Ioi y) = 1 := by
      intro y hy
      refine le_antisymm prob_le_one ?_
      have h0 : E (Ioi 0) = 1 := by
        rw [← ofReal_measureReal (measure_ne_top _ _), hIoi 0 le_rfl]
        simp
      rw [← h0]
      exact measure_mono (Ioi_subset_Ioi hy)
    have hE2 : ∀ y : ℝ, 0 ≤ y → E (Ioi y) = ENNReal.ofReal (Real.exp (-y)) := by
      intro y hy
      rw [← ofReal_measureReal (measure_ne_top _ _), hIoi y hy]
    rw [← lintegral_add_compl (μ := E) _ (measurableSet_Iic (a := x))]
    have p2 : ∫⁻ u in (Iic x)ᶜ, E (Ioi (x - u)) ∂E = ENNReal.ofReal (Real.exp (-x)) := by
      have : ∫⁻ u in (Iic x)ᶜ, E (Ioi (x - u)) ∂E = ∫⁻ _ in (Iic x)ᶜ, 1 ∂E := by
        apply setLIntegral_congr_fun measurableSet_Iic.compl
        intro u hu
        simp only [mem_compl_iff, mem_Iic, not_le] at hu
        exact hE1 _ (by linarith)
      rw [this, setLIntegral_one, compl_Iic, hE2 x hx]
    have p1 : ∫⁻ u in Iic x, E (Ioi (x - u)) ∂E = ENNReal.ofReal (x * Real.exp (-x)) := by
      have e1 : ∫⁻ u in Iic x, E (Ioi (x - u)) ∂E
          = ∫⁻ u in Iic x, ENNReal.ofReal (Real.exp (-(x - u))) ∂E := by
        apply setLIntegral_congr_fun measurableSet_Iic
        intro u hu
        simp only [mem_Iic] at hu
        exact hE2 _ (by linarith)
      have hEd : E = volume.withDensity (exponentialPDF 1) := by
        show expMeasure 1 = _
        unfold expMeasure gammaMeasure exponentialPDF exponentialPDFReal
        rfl
      have hmeas : Measurable (exponentialPDF 1) :=
        (measurable_exponentialPDFReal 1).ennreal_ofReal
      rw [e1, hEd, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas (by fun_prop) measurableSet_Iic]
      have e2 : ∫⁻ u in Iic x, (exponentialPDF 1 * fun u => ENNReal.ofReal (Real.exp (-(x - u)))) u
          = ∫⁻ u in Iic x, (Ici (0:ℝ)).indicator (fun _ => ENNReal.ofReal (Real.exp (-x))) u := by
        apply setLIntegral_congr_fun measurableSet_Iic
        intro u _
        simp only [Pi.mul_apply, exponentialPDF_eq]
        by_cases h : 0 ≤ u
        · rw [if_pos h, indicator_of_mem (show u ∈ Ici (0:ℝ) from h),
            ← ENNReal.ofReal_mul (by positivity), one_mul, one_mul, ← Real.exp_add]
          congr 2; ring
        · rw [if_neg h, indicator_of_notMem (show u ∉ Ici (0:ℝ) from h)]
          simp
      rw [e2, setLIntegral_indicator measurableSet_Ici, Ici_inter_Iic, setLIntegral_const,
        Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rw [p1, p2, ← ENNReal.ofReal_add (mul_nonneg hx (Real.exp_pos _).le) (Real.exp_pos _).le]
    congr 1
    ring
  let φ : ℝ → ℝ := fun s => if 0 < s then s - Real.log (1 + s) else s - 1
  have hφm : Measurable φ :=
    Measurable.ite measurableSet_Ioi
      (measurable_id.sub (Real.measurable_log.comp (measurable_const.add measurable_id)))
      (measurable_id.sub measurable_const)
  have hφlt : ∀ s, φ s < s := by
    intro s
    simp only [φ]
    split_ifs with h
    · have : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
      linarith
    · linarith
  let ψ : ℝ → ℝ := fun s => s - Real.log (1 + s)
  have hψmono : StrictMonoOn ψ (Ici 0) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    simp only [ψ]
    have h1 : Real.log (1 + b) - Real.log (1 + a) = Real.log ((1 + b) / (1 + a)) := by
      rw [Real.log_div (by linarith) (by linarith)]
    have h2 : Real.log ((1 + b) / (1 + a)) ≤ (1 + b) / (1 + a) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h3 : (1 + b) / (1 + a) - 1 ≤ b - a := by
      rw [div_sub_one (by linarith : (1:ℝ) + a ≠ 0), div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : Real.log ((1 + b) / (1 + a)) < b - a := by
      have hne : (1 + b) / (1 + a) ≠ 1 := by
        rw [Ne, div_eq_one_iff_eq (by linarith : (1:ℝ) + a ≠ 0)]
        intro h
        linarith
      have := Real.log_lt_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 + b)
        (by linarith : (0:ℝ) < 1 + a)) hne
      linarith
    linarith
  have hψsurj : ∀ y : ℝ, 0 ≤ y → ∃ s, 0 ≤ s ∧ ψ s = y := by
    intro y hy
    have hbig : y ≤ ψ (4 * y + 4) := by
      simp only [ψ]
      have h1 : Real.log (1 + (4 * y + 4)) ≤ 2 * y + 3 := by
        have h2 : 1 + (4 * y + 4) ≤ Real.exp (2 * y + 3) := by
          have h3 := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 * y + 3 by linarith)
          nlinarith
        calc Real.log (1 + (4 * y + 4)) ≤ Real.log (Real.exp (2 * y + 3)) :=
              Real.log_le_log (by linarith) h2
          _ = 2 * y + 3 := Real.log_exp _
      linarith
    have hc : ContinuousOn ψ (Icc 0 (4 * y + 4)) := by
      apply continuousOn_id.sub
      apply ContinuousOn.log (continuousOn_const.add continuousOn_id)
      intro s hs
      have : 0 ≤ s := hs.1
      simp only [Pi.add_apply, id_eq]
      intro h
      linarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 4 * y + 4 by linarith) hc
      ⟨by rw [h0]; exact hy, hbig⟩
    exact ⟨s, hs.1, hse⟩
  have hφlaw : G.map φ = E := by
    haveI : IsProbabilityMeasure (G.map φ) := Measure.isProbabilityMeasure_map hφm.aemeasurable
    apply Measure.ext_of_Iic
    intro y
    rw [Measure.map_apply hφm measurableSet_Iic]
    have hae : ∀ᵐ s ∂G, (s ∈ φ ⁻¹' Iic y ↔ s ∈ {s | 0 < s ∧ ψ s ≤ y}) := by
      filter_upwards [hGpos] with s hs
      simp only [mem_preimage, mem_Iic, mem_setOf_eq]
      simp only [φ, ψ]
      rw [if_pos hs]
      exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
    rw [measure_congr (Filter.eventuallyEq_set.mpr hae)]
    by_cases hy : 0 ≤ y
    · obtain ⟨s0, hs0, hse⟩ := hψsurj y hy
      have : {s | 0 < s ∧ ψ s ≤ y} = Ioi 0 \ Ioi s0 := by
        ext s
        simp only [mem_setOf_eq, mem_diff, mem_Ioi, not_lt]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [← hse] at h2
          exact (hψmono.le_iff_le h1.le hs0).mp h2
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [← hse]
          exact (hψmono.le_iff_le h1.le hs0).mpr h2
      rw [this, measure_diff (Ioi_subset_Ioi hs0) measurableSet_Ioi.nullMeasurableSet
        (measure_ne_top _ _), hGtail 0 le_rfl, hGtail s0 hs0,
        ← ofReal_measureReal (measure_ne_top E (Iic y)), hIic y hy,
        ← ENNReal.ofReal_sub _ (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      congr 1
      have key : (1 + s0) * Real.exp (-s0) = Real.exp (-y) := by
        rw [← hse]
        simp only [ψ]
        rw [neg_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_neg, div_eq_mul_inv]
      rw [key]
      simp
    · have : {s | 0 < s ∧ ψ s ≤ y} = ∅ := by
        ext s
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hs
        have h0 : ψ 0 = 0 := by simp [ψ]
        have := hψmono (show (0:ℝ) ∈ Ici (0:ℝ) from le_refl (0:ℝ)) (le_of_lt hs) hs
        rw [h0] at this
        linarith
      rw [this, measure_empty]
      symm
      exact measure_mono_null (Iic_subset_Iic.mpr (le_of_lt (not_le.mp hy))) hneg
  let adj : ℝ → ℝ := fun v => if 0 < v then v else 1
  have hadj : Measurable adj := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  let X : ℝ × ℝ → ℝ := S
  let Y : ℝ × ℝ → ℝ := fun z => φ (S z)
  let X' : ℝ × ℝ → ℝ := fun z => z.1 + adj z.2
  let Y' : ℝ × ℝ → ℝ := fun z => z.1
  have hX' : Measurable X' := measurable_fst.add (hadj.comp measurable_snd)
  have hyp2 : hypoexp [1, 1] = G := by
    simp only [hypoexp]
    rfl
  have hyp1 : hypoexp [1] = E := by simp only [hypoexp]; rfl
  have mX : M.map X = hypoexp [1, 1] := by rw [hyp2]
  have mY : M.map Y = hypoexp [1] := by
    rw [hyp1, ← hφlaw]
    exact (Measure.map_map hφm hS).symm
  have mX' : M.map X' = hypoexp [1, 1] := by
    rw [hyp2]
    apply Measure.map_congr
    filter_upwards [h2pos] with z hz
    simp [X', adj, S, hz.2]
  have mY' : M.map Y' = hypoexp [1] := by
    rw [hyp1]
    show M.map Prod.fst = E
    exact measurePreserving_fst.map_eq
  have lt1 : ∀ z, Y z < X z := fun z => hφlt _
  have lt2 : ∀ z, Y' z < X' z := by
    intro z
    simp only [X', Y', adj]
    split_ifs with h <;> linarith
  have hr : ∀ r ∈ ([1, 1] : List ℝ), 0 < r := by simp
  have hr' : ∀ r ∈ ([1] : List ℝ), 0 < r := by simp
  have key := H [1, 1] [1] (by simp) (by simp) hr hr' (ℝ × ℝ) M X Y X' Y' hS (hφm.comp hS) hX'
    measurable_fst mX mY mX' mY' lt1 lt2
  have d2 : M.map (fun z => X' z - Y' z) = E := by
    have : M.map (fun z => X' z - Y' z) = M.map Prod.snd := by
      apply Measure.map_congr
      filter_upwards [h2pos] with z hz
      simp [X', Y', adj, hz.2]
    rw [this]
    exact measurePreserving_snd.map_eq
  have d1 : M.map (fun z => X z - Y z) = G.map (fun s => s - φ s) := by
    exact (Measure.map_map (measurable_id.sub hφm) hS).symm
  rw [d1, d2] at key
  have h1 := congrArg (fun m : Measure ℝ => m (Ioi 1)) key
  have hm2 : Measurable (fun s => s - φ s) := measurable_id.sub hφm
  rw [Measure.map_apply hm2 measurableSet_Ioi] at h1
  have he : (0:ℝ) ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hae : ∀ᵐ s ∂G, (s ∈ (fun s => s - φ s) ⁻¹' Ioi 1 ↔ s ∈ Ioi (Real.exp 1 - 1)) := by
    filter_upwards [hGpos] with s hs
    simp only [mem_preimage, mem_Ioi]
    simp only [φ]
    rw [if_pos hs, sub_sub_cancel]
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    constructor <;> intro h <;> linarith
  have h2 : G ((fun s => s - φ s) ⁻¹' Ioi 1) = G (Ioi (Real.exp 1 - 1)) :=
    measure_congr (Filter.eventuallyEq_set.mpr hae)
  rw [h2, hGtail _ he, ← ofReal_measureReal (measure_ne_top E (Ioi 1)), hIoi 1 zero_le_one] at h1
  have h3 := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by linarith) (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp h1
  rw [add_sub_cancel, ← Real.exp_add] at h3
  have h4 := Real.exp_injective h3
  have h5 : Real.exp 1 = 3 := by linarith
  have h6 := Real.exp_one_lt_d9
  linarith
end OMAAux_S_mo_261580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by exact @OMAAux_S_mo_261580.main_aux
