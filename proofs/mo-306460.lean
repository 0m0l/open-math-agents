import OMAStatements.S_mo_306460

open OMA.S_mo_306460

namespace OMA.P_mo_306460

open MeasureTheory ProbabilityTheory Set

instance nsc : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

instance stdLaw_prob (n : ℕ) : IsProbabilityMeasure (stdLaw n) := by
  unfold stdLaw; infer_instance

lemma cdf_eq (t : ℝ) : gaussianReal 0 1 (Iic t) = ENNReal.ofReal (cdf t) := by
  unfold cdf; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma cdf_mono : Monotone cdf := fun a b h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 h))

lemma cdf_nonneg (t : ℝ) : 0 ≤ cdf t := ENNReal.toReal_nonneg

lemma cdf_le_one (t : ℝ) : cdf t ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma prod_erase_succ {M : Type*} [CommMonoid M] {m : ℕ} (i : Fin (m + 1)) (h : Fin (m + 1) → M) :
    ∏ j ∈ Finset.univ.erase i, h j = ∏ j : Fin m, h (i.succAbove j) := by
  calc ∏ j ∈ Finset.univ.erase i, h j
      = ∏ j ∈ Finset.univ.erase i, Function.update h i 1 j :=
        Finset.prod_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    _ = ∏ j, Function.update h i 1 j := Finset.prod_erase _ (by simp)
    _ = ∏ j : Fin m, h (i.succAbove j) := by
        rw [Fin.prod_univ_succAbove _ i]; simp [Fin.succAbove_ne]

noncomputable def cc (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (z : Fin r → ℝ)
    (i j : Fin n) (x : ℝ) : ℝ :=
  (meanAt n r mu B z i + s i * x - meanAt n r mu B z j) / s j

def E (R : ℝ → ℝ → Prop) (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    Set ((Fin r → ℝ) × (Fin n → ℝ)) :=
  {x | ∀ j, j ≠ i → R (coord n r mu s B x.1 x.2 j) (coord n r mu s B x.1 x.2 i)}

lemma coord_meas (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (j : Fin n) :
    Measurable fun x : (Fin r → ℝ) × (Fin n → ℝ) => coord n r mu s B x.1 x.2 j := by
  unfold coord meanAt; fun_prop

lemma E_meas (R : ℝ → ℝ → Prop) (hR : MeasurableSet {p : ℝ × ℝ | R p.1 p.2}) (n r : ℕ)
    (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    MeasurableSet (E R n r mu s B i) := by
  unfold E; simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    hR.preimage ((coord_meas n r mu s B j).prodMk (coord_meas n r mu s B i))

lemma key (m : ℕ) (i : Fin (m + 1)) (c : Fin (m + 1) → ℝ → ℝ) (hc : ∀ j, Measurable (c j))
    (R : ℝ → ℝ → Prop) (hR : MeasurableSet {p : ℝ × ℝ | R p.1 p.2})
    (hG : ∀ t, gaussianReal 0 1 {y | R y t} = gaussianReal 0 1 (Iic t)) :
    stdLaw (m + 1) {e | ∀ j, j ≠ i → R (e j) (c j (e i))} =
      ∫⁻ x, ∏ j : Fin m, gaussianReal 0 1 (Iic (c (i.succAbove j) x)) ∂(gaussianReal 0 1) := by
  have hS : MeasurableSet {e : Fin (m + 1) → ℝ | ∀ j, j ≠ i → R (e j) (c j (e i))} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      hR.preimage (((measurable_pi_apply j).prodMk ((hc j).comp (measurable_pi_apply i)) :
        Measurable fun e : Fin (m + 1) → ℝ => (e j, c j (e i))))
  have hmp := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) i)
  unfold stdLaw
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage hmp.measurable)]
  refine lintegral_congr fun x => ?_
  have : Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm ⁻¹'
      {e : Fin (m + 1) → ℝ | ∀ j, j ≠ i → R (e j) (c j (e i))}) =
      Set.pi univ (fun j => {y | R y (c (i.succAbove j) x)}) := by
    ext y
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.forall_iff_succAbove i,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [this, Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ => hG _

lemma prodlevel (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (hs : ∀ i, 0 < s i) (i : Fin (m + 1)) (R : ℝ → ℝ → Prop)
    (hR : MeasurableSet {p : ℝ × ℝ | R p.1 p.2})
    (hG : ∀ t, gaussianReal 0 1 {y | R y t} = gaussianReal 0 1 (Iic t))
    (htr : ∀ u v w σ : ℝ, 0 < σ → (R (u + σ * w) v ↔ R w ((v - u) / σ))) :
    (stdLaw r).prod (stdLaw (m + 1)) (E R (m + 1) r mu s B i) =
      ∫⁻ z, ∫⁻ x, ∏ j : Fin m, gaussianReal 0 1 (Iic (cc (m + 1) r mu s B z i (i.succAbove j) x))
        ∂(gaussianReal 0 1) ∂(stdLaw r) := by
  rw [Measure.prod_apply (E_meas R hR _ _ _ _ _ _)]
  refine lintegral_congr fun z => ?_
  rw [← key m i (cc (m + 1) r mu s B z i) (fun j => by unfold cc; fun_prop) R hR hG]
  congr 1
  ext e
  simp only [E, mem_preimage, mem_setOf_eq, coord, cc]
  exact forall_congr' fun j => imp_congr_right fun _ => htr _ _ _ _ (hs j)

lemma lint (m : ℕ) (i : Fin (m + 1)) (c : Fin (m + 1) → ℝ → ℝ) (hc : ∀ j, Measurable (c j)) :
    ∫⁻ x, ∏ j : Fin m, gaussianReal 0 1 (Iic (c (i.succAbove j) x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (∫ x, ∏ j ∈ Finset.univ.erase i, cdf (c j x) ∂(gaussianReal 0 1)) := by
  have hf : ∀ x, 0 ≤ ∏ j ∈ Finset.univ.erase i, cdf (c j x) := fun x =>
    Finset.prod_nonneg fun j _ => cdf_nonneg _
  have hm : Measurable fun x => ∏ j ∈ Finset.univ.erase i, cdf (c j x) :=
    Finset.measurable_fun_prod _ fun j _ => cdf_mono.measurable.comp (hc j)
  have hint : Integrable (fun x => ∏ j ∈ Finset.univ.erase i, cdf (c j x)) (gaussianReal 0 1) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hf x)]
      exact Finset.prod_le_one (fun j _ => cdf_nonneg _) fun j _ => cdf_le_one _)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => cdf_nonneg _), prod_erase_succ]
  · simp only [cdf_eq]

lemma lt_tr : ∀ u v w σ : ℝ, 0 < σ → (u + σ * w < v ↔ w < (v - u) / σ) := by
  intro u v w σ h; rw [lt_div_iff₀ h]; constructor <;> intro <;> linarith

lemma le_tr : ∀ u v w σ : ℝ, 0 < σ → (u + σ * w ≤ v ↔ w ≤ (v - u) / σ) := by
  intro u v w σ h; rw [le_div_iff₀ h]; constructor <;> intro <;> linarith

lemma hRlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd

lemma hRle : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd

lemma hGlt (t : ℝ) : gaussianReal 0 1 {y | y < t} = gaussianReal 0 1 (Iic t) :=
  measure_congr Iio_ae_eq_Iic

lemma hGle (t : ℝ) : gaussianReal 0 1 {y | y ≤ t} = gaussianReal 0 1 (Iic t) := rfl

end OMA.P_mo_306460

open OMA.P_mo_306460 MeasureTheory ProbabilityTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_306460.main := by
  intro n r mu s B hn hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hwin : ∀ i, win (m + 1) r mu s B i = reduced (m + 1) r mu s B i := by
    intro i
    rw [show win (m + 1) r mu s B i = ((stdLaw r).prod (stdLaw (m + 1))
        (E (fun a b => a < b) (m + 1) r mu s B i)).toReal from rfl,
      prodlevel m r mu s B hs i (fun a b => a < b) hRlt hGlt lt_tr]
    rw [lintegral_congr fun z => lint m i (cc (m + 1) r mu s B z i) (fun j => by unfold cc; fun_prop)]
    have hjm : Measurable fun p : (Fin r → ℝ) × ℝ =>
        ∏ j ∈ Finset.univ.erase i, cdf (cc (m + 1) r mu s B p.1 i j p.2) :=
      Finset.measurable_fun_prod _ fun j _ => cdf_mono.measurable.comp (by unfold cc meanAt; fun_prop)
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => integral_nonneg fun x =>
        Finset.prod_nonneg fun j _ => cdf_nonneg _)
      hjm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
    rfl
  have hsum : Finset.univ.sum (win (m + 1) r mu s B) = 1 := by
    have : IsProbabilityMeasure ((stdLaw r).prod (stdLaw (m + 1))) := inferInstance
    set P := (stdLaw r).prod (stdLaw (m + 1))
    have hW : ∀ i, MeasurableSet (E (fun a b => a < b) (m + 1) r mu s B i) :=
      fun i => E_meas _ hRlt _ _ _ _ _ i
    have hV : ∀ i, MeasurableSet (E (fun a b => a ≤ b) (m + 1) r mu s B i) :=
      fun i => E_meas _ hRle _ _ _ _ _ i
    have hWV : ∀ i, P (E (fun a b => a < b) (m + 1) r mu s B i) =
        P (E (fun a b => a ≤ b) (m + 1) r mu s B i) := fun i => by
      rw [prodlevel m r mu s B hs i (fun a b => a < b) hRlt hGlt lt_tr,
        prodlevel m r mu s B hs i (fun a b => a ≤ b) hRle hGle le_tr]
    have hdisj : Pairwise (Function.onFun Disjoint (E (fun a b => a < b) (m + 1) r mu s B)) := by
      intro i k hik
      rw [Function.onFun, Set.disjoint_left]
      intro x hi hk
      exact lt_asymm (hi k (Ne.symm hik)) (hk i hik)
    have hcov : (⋃ i, E (fun a b => a < b) (m + 1) r mu s B i)ᶜ ⊆
        ⋃ i, (E (fun a b => a ≤ b) (m + 1) r mu s B i \ E (fun a b => a < b) (m + 1) r mu s B i) := by
      intro x hx
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
        (fun i => coord (m + 1) r mu s B x.1 x.2 i) Finset.univ_nonempty
      refine mem_iUnion.2 ⟨i, fun j _ => hi j (Finset.mem_univ j), fun h => hx (mem_iUnion.2 ⟨i, h⟩)⟩
    have hnull : P (⋃ i, E (fun a b => a < b) (m + 1) r mu s B i)ᶜ = 0 := by
      refine measure_mono_null hcov (measure_iUnion_null fun i => ?_)
      have hsub : E (fun a b => a < b) (m + 1) r mu s B i ⊆ E (fun a b => a ≤ b) (m + 1) r mu s B i :=
        fun x hx j hj => le_of_lt (hx j hj)
      rw [measure_sdiff hsub (hW i).nullMeasurableSet (measure_ne_top _ _), hWV i, tsub_self]
    rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion hW), measure_iUnion hdisj hW, tsum_fintype]
      at hnull
    have : ∀ i, win (m + 1) r mu s B i = (P (E (fun a b => a < b) (m + 1) r mu s B i)).toReal :=
      fun i => rfl
    simp only [this]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), hnull, ENNReal.toReal_one]
  refine ⟨hwin, ?_, fun k => Finset.sum_congr rfl fun i _ => by rw [hwin i]⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun i _ => (hwin i).symm
