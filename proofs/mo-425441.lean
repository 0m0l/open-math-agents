import OMAStatements.S_mo_425441
import Mathlib

-- Problem: mo-425441
-- Upstream: https://mathoverflow.net/questions/425441
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set
open scoped ENNReal InnerProductSpace


namespace OMA.Aux_mo_425441
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def TestField {n : ℕ} (φ : Fin n → Fin n → Space n → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i j) ∧ HasCompactSupport (φ i j)) ∧
  ∀ x, (∑ i, ∑ j, φ i j x ^ 2) ≤ 1

def totalVariation {n : ℕ} (g : Space n → Space n) : ℝ≥0∞ :=
  ⨆ φ : {φ : Fin n → Fin n → Space n → ℝ // TestField φ},
    ENNReal.ofReal
      (∫ x, ∑ i, g x i * ∑ j, fderiv ℝ (φ.val i j) x (PiLp.single 2 j 1))

def IsBV {n : ℕ} (g : Space n → Space n) : Prop :=
  Integrable g ∧ totalVariation g < ∞

def kernel {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (ε : ℝ) (x y : Space n) : ℝ :=
  if ε ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1 / 2 then
    f x * f y * ⟪g x - g y, x - y⟫_ℝ / ‖x - y‖ ^ (n + 2)
  else 0

def truncatedIntegral {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (ε : ℝ) : ℝ :=
  ∫ x, ∫ y, kernel f g ε x y

def E : ℝ ≃ₗᵢ[ℝ] Space 1 where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toLinearEquiv
  norm_map' x := by
    have h : (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm x =
        PiLp.single 2 0 x := by
      ext i
      fin_cases i
      simp
    change ‖(PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm x‖ = _
    rw [h, PiLp.norm_single]

lemma coord (x : ℝ) : E x 0 = x := rfl

def F (z : Space 1) : ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (E.symm z)
def G (z : Space 1) : Space 1 := (Ioc (0 : ℝ) 1).indicator (fun _ => E 1) (E.symm z)

lemma bv : IsBV G := by
  constructor
  · rw [← E.measurePreserving.integrable_comp_emb E.toHomeomorph.measurableEmbedding]
    simp only [Function.comp_def, G, E.symm_apply_apply]
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  apply lt_of_le_of_lt (b := ENNReal.ofReal 2) _ ENNReal.ofReal_lt_top
  apply iSup_le
  intro φ
  apply ENNReal.ofReal_le_ofReal
  rw [← E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding]
  let u := φ.val 0 0
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := (φ.property.1 0 0).1
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ E) := hu.comp E.toContinuousLinearEquiv.contDiff
  have hd (x : ℝ) : deriv (u ∘ E) x = fderiv ℝ u (E x) (PiLp.single 2 0 1) := by
    have he : E 1 = PiLp.single 2 0 1 := by
      ext i
      fin_cases i
      simp [coord]
    rw [← he]
    exact (((hu.differentiable (by simp) (E x)).hasFDerivAt).comp_hasDerivAt x
      (show HasDerivAt E (E 1) x from E.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt)).deriv
  have hb (x : ℝ) : (u (E x)) ^ 2 ≤ 1 := by
    simpa [Fin.sum_univ_one, u] using φ.property.2 (E x)
  refine le_trans (b := ∫ x in (0 : ℝ)..1, deriv (u ∘ E) x) (le_of_eq ?_) ?_
  · rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Fin.sum_univ_one, G, E.symm_apply_apply]
    by_cases h : x ∈ Ioc (0 : ℝ) 1 <;> simp [h, coord, hd]
    rfl
  · rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hc.differentiable (by simp) x)
        ((hc.continuous_deriv (by simp)).intervalIntegrable _ _)]
    simp only [Function.comp_apply]
    nlinarith [hb 0, hb 1, sq_nonneg (u (E 0) + 1), sq_nonneg (u (E 1) - 1)]

def D (a x y : ℝ) : Prop :=
  x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 ∧ a ≤ |x-y| ∧ |x-y| ≤ 1/2 ∧
  ((0 < x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 < y))

open Classical in
def K (a x y : ℝ) : ℝ := if D a x y then 1 / (x-y)^2 else 0

lemma kn (a x y : ℝ) : 0 ≤ K a x y := by
  unfold K
  split <;> positivity

lemma ke (a x y : ℝ) : kernel F G a (E x) (E y) = K a x y := by
  simp only [kernel, F, G, E.symm_apply_apply, ← map_sub, E.norm_map, Real.norm_eq_abs]
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · by_cases h : a ≤ |x-y| ∧ |x-y| ≤ 1/2
      · rw [if_pos h]
        have ix : x ∈ Ioc (0 : ℝ) 1 ↔ 0 < x := and_iff_left hx.2
        have iy : y ∈ Ioc (0 : ℝ) 1 ↔ 0 < y := and_iff_left hy.2
        have e1 (t : ℝ) : ⟪E 1, E t⟫_ℝ = t := by rw [E.inner_map_map]; simp
        simp only [Set.indicator, ite_true, ix, iy, K, D, hx, hy, h.1, h.2,
          true_and, one_mul]
        split_ifs <;> try grind
        all_goals simp only [sub_zero, zero_sub, inner_neg_left, e1, sub_self, inner_zero_left, zero_div]
        all_goals have hn : x-y ≠ 0 := by grind
        all_goals first | rw [abs_of_pos (by grind : 0 < x-y)] | rw [abs_of_neg (by grind : x-y < 0)]
        all_goals try rw [neg_pow]
        all_goals field_simp <;> ring
      · have hd : ¬ D a x y := fun d => h ⟨d.2.2.1,d.2.2.2.1⟩
        rw [if_neg h, K, if_neg hd]
    · simp [hy, K, D]
  · simp [hx, K, D]

lemma ki {a : ℝ} (ha : 0 < a) {α : Type} [MeasurableSpace α] {μ : Measure α}
    {X Y : α → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {s : Set α} (hs : MeasurableSet s) (hm : μ s ≠ ∞)
    (hs' : ∀ z, D a (X z) (Y z) → z ∈ s) :
    Integrable (fun z => K a (X z) (Y z)) μ := by
  have hi : IntegrableOn (fun _ : α => 1/a^2) s μ := integrableOn_const hm
  refine ((integrable_indicator_iff hs).mpr hi).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    have hd : MeasurableSet {z | D a (X z) (Y z)} := by
      unfold D
      simp only [Set.ofPred_and, Set.ofPred_or]
      exact (hx measurableSet_Icc).inter ((hy measurableSet_Icc).inter
        ((measurableSet_le measurable_const (hx.sub hy).abs).inter
        ((measurableSet_le (hx.sub hy).abs measurable_const).inter
        (((measurableSet_lt measurable_const hx).inter (measurableSet_le hy measurable_const)).union
        ((measurableSet_le hx measurable_const).inter (measurableSet_lt measurable_const hy))))))
    exact Measurable.ite hd (measurable_const.div ((hx.sub hy).pow_const 2)) measurable_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (kn _ _ _)]
    unfold K
    split
    next h =>
      rw [Set.indicator_of_mem (hs' z h)]
      apply one_div_le_one_div_of_le (by positivity)
      simpa using pow_le_pow_left₀ ha.le h.2.2.1 2
    next => exact Set.indicator_nonneg (fun _ _ => by positivity) _

lemma lower {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    (1/4) * Real.log ((1/4)/a) ≤ truncatedIntegral F G a := by
  have hp : Integrable (fun z : ℝ × ℝ => K a z.1 z.2) (volume.prod volume) :=
    ki ha measurable_fst measurable_snd (measurableSet_Icc.prod measurableSet_Icc)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
      (fun z h => ⟨h.1,h.2.1⟩)
  have hi (x : ℝ) : Integrable (K a x) :=
    ki ha measurable_const measurable_id measurableSet_Icc measure_Icc_lt_top.ne
      (fun _ h => h.2.1)
  have hz : (0 : ℝ) ∉ uIcc a (1/4) := by rw [uIcc_of_le ha']; simp [ha]
  unfold truncatedIntegral
  rw [← E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding]
  have eq (x : ℝ) : (∫ y, kernel F G a (E x) y) = ∫ y, K a x y := by
    rw [← E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding]
    simp_rw [ke]
  simp_rw [eq]
  rw [← integral_inv hz, intervalIntegral.integral_of_le ha', ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc a (1/4)) hp.integral_prod_left
    (Filter.Eventually.of_forall fun x => integral_nonneg (kn a x)))
  apply setIntegral_mono_on _ hp.integral_prod_left.integrableOn measurableSet_Ioc
  · intro x hx
    obtain ⟨hx,hx'⟩ := hx
    have xp := ha.trans hx
    refine le_trans ?_ (setIntegral_le_integral (s := Ioc (-x) 0) (hi x)
      (Filter.Eventually.of_forall (kn a x)))
    refine le_trans (b := ∫ _y in Ioc (-x) 0, 1/(2*x)^2) ?_ ?_
    · rw [setIntegral_const, Real.volume_real_Ioc, zero_sub, neg_neg, max_eq_left xp.le,
        smul_eq_mul]
      exact le_of_eq (by field_simp; ring)
    · apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hi x).integrableOn measurableSet_Ioc
      intro y hy
      obtain ⟨hy,hy'⟩ := hy
      have hd : D a x y := by
        unfold D
        rw [abs_of_pos (by linarith : 0 < x-y)]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith, Or.inl ⟨xp,hy'⟩⟩
      rw [K, if_pos hd]
      exact one_div_le_one_div_of_le (by exact sq_pos_of_pos (by linarith))
        (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => ne_of_gt (ha.trans_le hx.1)))


lemma ki2 {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : Space 1 × Space 1 => kernel F G a p.1 p.2) (volume.prod volume) := by
  have hp : Integrable (fun z : ℝ × ℝ => K a z.1 z.2) (volume.prod volume) :=
    ki ha measurable_fst measurable_snd (measurableSet_Icc.prod measurableSet_Icc)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
      (fun z h => ⟨h.1,h.2.1⟩)
  rw [← (E.measurePreserving.prod E.measurePreserving).integrable_comp_emb
    (E.toHomeomorph.measurableEmbedding.prodMap E.toHomeomorph.measurableEmbedding)]
  refine hp.congr (Filter.Eventually.of_forall fun z => ?_)
  exact (ke a z.1 z.2).symm

lemma same {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_425441.truncatedIntegral a F G = truncatedIntegral F G a := by
  unfold OMA.S_mo_425441.truncatedIntegral truncatedIntegral
  rw [← integral_prod (fun p : Space 1 × Space 1 => kernel F G a p.1 p.2) (ki2 ha)]
  have hm : MeasurableSet {p : Space 1 × Space 1 | a ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ 1 / 2} :=
    (measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm).inter
      (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Set.indicator, Set.mem_ofPred_eq, kernel, mul_div_assoc]

lemma tvle : OMA.S_mo_425441.totalVariation G ≤ totalVariation G := by
  apply sSup_le
  rintro v ⟨φ, h1, h2, rfl⟩
  have ht : TestField (fun i j x => φ i x j) := by
    refine ⟨fun i j => ⟨?_, ?_⟩, fun x => ?_⟩
    · have h := ((h1 i).1.of_le le_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
      exact (contDiff_piLp 2).mp h j
    · exact (h1 i).2.comp_left (g := fun z : Space 1 => z j) rfl
    · refine le_trans (le_of_eq ?_) (h2 x)
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.norm_sq_eq]
      simp
  refine le_trans (le_of_eq ?_) (le_iSup (fun φ : {φ : Fin 1 → Fin 1 → Space 1 → ℝ // TestField φ} =>
    ENNReal.ofReal (∫ x, ∑ i, G x i * ∑ j, fderiv ℝ (φ.val i j) x (PiLp.single 2 j 1))) ⟨_, ht⟩)
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hd : DifferentiableAt ℝ (φ i) x := ((h1 i).1.differentiable (by simp)) x
  have := ((EuclideanSpace.proj j : Space 1 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have e : (fun y => φ i y j) = (EuclideanSpace.proj j : Space 1 →L[ℝ] ℝ) ∘ φ i := rfl
  rw [e, this]
  rfl

theorem result : ¬ (type_of% @OMA.S_mo_425441.main) := by
  intro H
  have hf : Measurable F := (measurable_const.indicator measurableSet_Icc).comp
    E.symm.continuous.measurable
  have hs : HasCompactSupport F := by
    apply HasCompactSupport.intro (isCompact_Icc.image E.continuous :
      IsCompact (E '' Icc (-1 : ℝ) 1))
    intro z hz
    exact Set.indicator_of_notMem (fun h => hz ⟨_, h, E.apply_symm_apply z⟩) _
  obtain ⟨C,hC,h⟩ := H 1 zero_lt_one
  have hF : ∀ᵐ x ∂(volume : Measure (Space 1)), |F x| ≤ 1 := by
    filter_upwards with x
    unfold F
    by_cases h : E.symm x ∈ Icc (-1 : ℝ) 1 <;> simp [h]
  have hG := tvle.trans_lt bv.2
  let B := C * (OMA.S_mo_425441.totalVariation G).toReal
  have hb : 0 ≤ B := mul_nonneg hC.le ENNReal.toReal_nonneg
  let a := (1/4) / Real.exp (4*B+1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/4 := div_le_self (by norm_num) (Real.one_le_exp_iff.mpr (by linarith))
  have h1 := (le_abs_self _).trans (h F G hf hs hF bv.1 hG a ha (by linarith))
  rw [same ha] at h1
  have hl : 1/4 * Real.log ((1/4)/a) ≤ B := (lower ha ha').trans h1
  rw [show (1/4)/a = Real.exp (4*B+1) by unfold a; field_simp, Real.log_exp] at hl
  linarith

end
end OMA.Aux_mo_425441

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425441.main) := OMA.Aux_mo_425441.result
