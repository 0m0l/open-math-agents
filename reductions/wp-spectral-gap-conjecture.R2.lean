import OMAStatements.S_wp_spectral_gap_conjecture

open MeasureTheory Set OMA.S_wp_spectral_gap_conjecture

namespace OMA.R_wp_spectral_gap_conjecture_R2

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : SecondCountableTopology SU2 := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  change SecondCountableTopology (↥(Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)))
  infer_instance

/-- The signed square treats the two sides of zero simultaneously. -/
private theorem lower (a b : ℝ) :
    (a - b)^2 ≤ 2 * abs (a * |a| - b * |b|) := by
  have hp := le_abs_self (a * |a| - b * |b|)
  have hm := neg_le_abs (a * |a| - b * |b|)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at hp hm ⊢
    rcases le_total a b with h | h
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb] at hp ⊢
    nlinarith [sq_nonneg (a + b)]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb] at hm ⊢
    nlinarith [sq_nonneg (a + b)]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at hp hm ⊢
    rcases le_total a b with h | h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr h)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr h)]

private theorem upper (a b t : ℝ) (ht : 0 < t) :
    2*t * abs (a * |a| - b * |b|) ≤ (a-b)^2 + 2*t^2 * (a^2 + b^2) := by
  have h : abs (a * |a| - b * |b|) ≤ |a-b| * (|a| + |b|) := by
    calc
      _ = |(a-b) * |a| + b * (|a| - |b|)| := by ring_nf
      _ ≤ abs ((a-b) * |a|) + |b * (|a| - |b|)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_abs, abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (abs_nonneg b)]
  have hsq : (|a| + |b|)^2 ≤ 2 * (a^2 + b^2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith [mul_le_mul_of_nonneg_left h ht.le, sq_nonneg (|a-b| - t*(|a|+|b|)),
    mul_le_mul_of_nonneg_left hsq (sq_nonneg t), sq_abs (a-b)]

private theorem cint {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem pair_lower [CompactSpace SU2] (μ : Measure SU2) [IsProbabilityMeasure μ]
    (f : C(SU2, ℝ)) (hf : ∫ x, f x ∂μ = 0) :
    (∫ x, (f x)^2 ∂μ) ≤
      ∫ p, abs (f p.1 * |f p.1| - f p.2 * |f p.2|) ∂μ.prod μ := by
  have hvar : (∫ p, (f p.1 - f p.2)^2 ∂μ.prod μ) = 2 * ∫ x, (f x)^2 ∂μ := by
    rw [integral_prod _ (cint (by fun_prop))]
    have hrow (x : SU2) : (∫ y, (f x - f y)^2 ∂μ) =
        (f x)^2 + ∫ y, (f y)^2 ∂μ := by
      simp_rw [sub_sq]
      rw [integral_add (cint (by fun_prop)) (cint (by fun_prop)),
        integral_sub (integrable_const _) (cint (by fun_prop)), integral_const_mul, hf]
      simp
    simp_rw [hrow]
    rw [integral_add (cint (by fun_prop)) (integrable_const _)]
    simp [two_mul]
  have hi := integral_mono (μ := μ.prod μ)
    (f := fun p => (f p.1 - f p.2)^2)
    (g := fun p => 2 * abs (f p.1 * |f p.1| - f p.2 * |f p.2|))
    (cint (by fun_prop)) (cint (by fun_prop)) (fun p => lower _ _)
  rw [hvar, integral_const_mul] at hi
  exact le_of_mul_le_mul_left hi (by norm_num)

private theorem shift_upper [CompactSpace SU2] (μ : Measure SU2)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : C(SU2, ℝ)) (u : SU2)
    (t : ℝ) (ht : 0 < t) :
    2*t * (∫ x, abs (f (u*x) * |f (u*x)| - f x * |f x|) ∂μ) ≤
      (∫ x, (f (u*x) - f x)^2 ∂μ) + 4*t^2 * (∫ x, (f x)^2 ∂μ) := by
  have hi := integral_mono (μ := μ)
    (f := fun x => 2*t * abs (f (u*x) * |f (u*x)| - f x * |f x|))
    (g := fun x => (f (u*x) - f x)^2 + 2*t^2 * ((f (u*x))^2 + (f x)^2))
    (cint (by fun_prop)) (cint (by fun_prop)) (fun x => upper _ _ t ht)
  rw [integral_const_mul, integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    integral_const_mul, integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    integral_mul_left_eq_self (fun x => (f x)^2) u] at hi
  linarith

/-- Integrate the same disagreement set in the two possible orders.
At a fixed point its section is a half-open interval of thresholds. -/
private theorem layer {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (ia : Integrable a ν) (ib : Integrable b ν) :
    let d := fun r : ℝ => ν.real {x | ¬ (r < a x ↔ r < b x)}
    Integrable d volume ∧ (∫ r, d r) = ∫ x, |a x - b x| ∂ν := by
  let S := {p : ℝ × X | ¬ (p.1 < a p.2 ↔ p.1 < b p.2)}
  have hs : MeasurableSet S :=
    ((measurableSet_lt measurable_fst (ha.comp measurable_snd)).iff
      (measurableSet_lt measurable_fst (hb.comp measurable_snd))).compl
  let D := fun r : ℝ => ν (Prod.mk r ⁻¹' S)
  have hm : Measurable D := measurable_measure_prodMk_left hs
  have he : (∫⁻ r, D r) = ENNReal.ofReal (∫ x, |a x - b x| ∂ν) := by
    unfold D
    rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs,
      ofReal_integral_eq_lintegral_ofReal (f := fun x => |a x - b x|) (ia.sub ib).abs (ae_of_all _ fun x => abs_nonneg _)]
    refine lintegral_congr fun x => ?_
    have hsection : (fun r => (r,x)) ⁻¹' S = Ico (min (a x) (b x)) (max (a x) (b x)) := by
      ext r
      simp only [mem_preimage, S, mem_ofPred_eq, mem_Ico, min_le_iff, lt_max_iff]
      grind
    rw [hsection, Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm (b x) (a x)]
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (he.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hi, ?_⟩
  change (∫ r, (D r).toReal) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => ENNReal.toReal_nonneg)
    hi.aestronglyMeasurable]
  have hD : ∀ r, ENNReal.ofReal (D r).toReal = D r :=
    fun r => ENNReal.ofReal_toReal (measure_ne_top ν _)
  simp_rw [hD]
  rw [he, ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]

/-- Compactness and normalized invariant measure on the matrix group. -/
def H1 : Prop :=
  CompactSpace SU2 ∧ ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ

/-- For each open cut compare the crossing probability of independent
points to the sum of the crossing probabilities of the generator edges. -/
def H2 : Prop :=
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    ∀ n : ℕ, 2 ≤ n → ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => μ)),
      ∃ c : ℝ, 0 < c ∧ ∀ A : Set SU2, IsOpen A →
        c * (μ.prod μ).real {p | ¬ (p.1 ∈ A ↔ p.2 ∈ A)} ≤
          ∑ j, μ.real {x | ¬ (U j * x ∈ A ↔ x ∈ A)}

theorem main : H1 → H2 → type_of% @OMA.S_wp_spectral_gap_conjecture.main := by
  rintro ⟨hcompact, μ, hm, hp⟩ hexpand
  refine ⟨μ, hm, hp, ?_⟩
  intro n hn
  filter_upwards [hexpand μ hm hp n hn] with U hU
  obtain ⟨c, hc, hcut⟩ := hU
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t := c / (4 * n)
  have ht : 0 < t := by unfold t; positivity
  have he : 4*t*n = c := by unfold t; field_simp
  refine ⟨t*c, mul_pos ht hc, ?_⟩
  intro f hf
  let g := fun x : SU2 => f x * |f x|
  have hg : Continuous g := by unfold g; fun_prop
  let D := fun r : ℝ => (μ.prod μ).real {p | ¬ (r < g p.1 ↔ r < g p.2)}
  let B := fun (j : Fin n) (r : ℝ) => μ.real {x | ¬ (r < g (U j * x) ↔ r < g x)}
  obtain ⟨hD, hDeq⟩ := layer (μ.prod μ) (fun p => g p.1) (fun p => g p.2)
    (hg.comp continuous_fst).measurable (hg.comp continuous_snd).measurable
    (cint (hg.comp continuous_fst)) (cint (hg.comp continuous_snd))
  have hb (j : Fin n) := layer μ (fun x => g (U j * x)) g
    (by fun_prop) hg.measurable (cint (by fun_prop)) (cint hg)
  have hcomp : c * (∫ r, D r) ≤ ∑ j, ∫ r, B j r := by
    rw [← integral_const_mul, ← integral_finsetSum _ (fun j _ => (hb j).1)]
    exact integral_mono (hD.const_mul c) (integrable_finsetSum _ fun j _ => (hb j).1)
      fun r => hcut {x | r < g x} (isOpen_lt continuous_const hg)
  have hlow : (∫ x, (f x)^2 ∂μ) ≤ ∫ r, D r := by
    exact (pair_lower μ f hf).trans_eq hDeq.symm
  have hhigh (j : Fin n) : 2*t * (∫ r, B j r) ≤
      (∫ x, (f (U j*x) - f x)^2 ∂μ) + 4*t^2 * (∫ x, (f x)^2 ∂μ) := by
    unfold B
    rw [(hb j).2]
    exact shift_upper μ f (U j) t ht
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hhigh j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hfinal := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hlow hc.le).trans hcomp) (show 0 ≤ 2*t by positivity)).trans hsum
  linarith only [hfinal, congrArg (fun a : ℝ => t * a * (∫ x, (f x)^2 ∂μ)) he]

end

end OMA.R_wp_spectral_gap_conjecture_R2
