import OMAStatements.S_mo_393198

open Set Filter MeasureTheory
open scoped ENNReal Topology MeasureTheory Pointwise BigOperators

namespace OMA.S_mo_393198

private abbrev Circle := UnitAddCircle
private abbrev Torus := Circle × Circle

private def wrap (p : ℝ × ℝ) : Torus := (p.1, p.2)

private lemma wrap_preserving :
    MeasurePreserving wrap (volume.restrict unitSquare) volume := by
  have h : MeasurePreserving ((↑) : ℝ → Circle) (volume.restrict (Icc 0 1)) volume := by
    simpa [restrict_Ioc_eq_restrict_Icc] using UnitAddCircle.measurePreserving_mk 0
  change MeasurePreserving wrap (volume.restrict (Icc 0 1 ×ˢ Icc 0 1)) volume
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
    Measure.volume_eq_prod (α := Circle) (β := Circle)]
  exact h.prod h

private lemma circle_nsmul_preserving {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun x : Circle => n • x) volume volume := by
  let f : Circle →+ Circle := nsmulAddMonoidHom n
  apply AddMonoidHom.measurePreserving (f := f) (continuous_nsmul n) _ rfl
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((y / n : ℝ) : Circle), ?_⟩
  change n • ((y / n : ℝ) : Circle) = (y : Circle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]

private lemma torus_nsmul_preserving {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun x : Torus => n • x) volume volume :=
  (circle_nsmul_preserving hn).prod (circle_nsmul_preserving hn)

private lemma wrap_error (p : ℝ × ℝ) (n : ℕ) :
    errorProd p n = ‖(n • wrap p).1‖ * ‖(n • wrap p).2‖ := by
  change _ = ‖n • (p.1 : Circle)‖ * ‖n • (p.2 : Circle)‖
  simp only [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq,
    errorProd, nearestIntDist]

private def trial (s : ℝ) : Set Torus := {x | 2 * ‖x.1‖ * (2 * ‖x.2‖) < s}

private lemma measurable_trial (s : ℝ) : MeasurableSet (trial s) :=
  measurableSet_lt ((continuous_const.mul continuous_fst.norm).mul
    (continuous_const.mul continuous_snd.norm)).measurable measurable_const

-- Folding the circle at its antipode makes twice the distance to zero uniform on [0, 1].
private lemma double_norm_preserving :
    MeasurePreserving (fun x : Circle => 2 * ‖x‖) volume (volume.restrict (Icc 0 1)) := by
  have hm : Measurable (fun x : Circle => 2 * ‖x‖) :=
    (continuous_const.mul continuous_norm).measurable
  refine ⟨hm, Measure.ext_of_Iic _ _ fun a => ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases ha : 0 ≤ a
  · have hpre : (fun x : Circle => 2 * ‖x‖) ⁻¹' Iic a = Metric.closedBall 0 (a / 2) := by
      ext x
      simp only [mem_preimage, Set.mem_Iic, Metric.mem_closedBall, dist_zero_right]
      change 2 * ‖x‖ ≤ a ↔ ‖x‖ ≤ a / 2
      constructor <;> intro hx <;> linarith
    have hint : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 (min 1 a) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [hpre, hint, AddCircle.volume_closedBall, Real.volume_Icc]
    congr 1
    ring_nf
  · have hpre : (fun x : Circle => 2 * ‖x‖) ⁻¹' Iic a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact ha (le_trans (by positivity) hx)
    have hint : Iic a ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact ha (hx.2.1.trans hx.1)
    simp [hpre, hint]

private noncomputable abbrev μ : Measure ℝ := volume.restrict (Icc 0 1)

-- A vertical section of the unit-square region xy < s has length min(1, s/x).
private lemma trial_as_integral (s : ℝ) :
    volume (trial s) = ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (min 1 (s / x)) := by
  let A : Set (ℝ × ℝ) := {p | p.1 * p.2 < s}
  have hA : MeasurableSet A := measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  have h := double_norm_preserving.prod double_norm_preserving
  change MeasurePreserving (fun p : Torus => (2 * ‖p.1‖, 2 * ‖p.2‖)) volume (μ.prod μ) at h
  change volume ((fun p : Torus => (2 * ‖p.1‖, 2 * ‖p.2‖)) ⁻¹' A) = _
  rw [h.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
  apply lintegral_congr_ae
  change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), _
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) 1)
    measurableSet_Ioc] with x hx
  have hx' : 0 < x := hx.1
  have hpre : Prod.mk x ⁻¹' A = Iio (s / x) := by
    ext y
    change x * y < s ↔ y < s / x
    rw [lt_div_iff₀ hx', mul_comm]
  rw [hpre, Measure.restrict_apply measurableSet_Iio]
  have hi : (Iio (s / x) ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      (Icc 0 (min 1 (s / x)) : Set ℝ) := by
    have hh := (Iio_ae_eq_Iic (μ := (volume : Measure ℝ)) (a := s / x)).inter
      (Filter.EventuallyEq.rfl (f := Icc (0 : ℝ) 1))
    have he : Iic (s / x) ∩ Icc (0 : ℝ) 1 = Icc 0 (min 1 (s / x)) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    simpa only [he] using hh
  rw [measure_congr hi, Real.volume_Icc, sub_zero]

private lemma trial_volume {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    (volume (trial s)).toReal = s * (1 - Real.log s) := by
  let f : ℝ → ℝ := fun x => min 1 (s / x)
  have hf : Measurable f := measurable_const.min (measurable_const.div measurable_id)
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) 1)
      measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (div_nonneg hs.le hx.1))]
    exact min_le_left _ _
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1 hb
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) 1)
      measurableSet_Icc] with x hx
    exact le_min zero_le_one (div_nonneg hs.le hx.1)
  rw [trial_as_integral]
  change (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal = _
  rw [← integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
  have hi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      restrict_Ioc_eq_restrict_Icc]
    exact hfi
  have h₀ : IntervalIntegrable f volume 0 s :=
    hi.mono_set (by rw [uIcc_of_le hs.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs₁)
  have h₁ : IntervalIntegrable f volume s 1 :=
    hi.mono_set (by rw [uIcc_of_le hs₁, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.le)
  change (∫ x in Icc (0 : ℝ) 1, f x) = _
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁]
  have he₀ : (∫ x in (0 : ℝ)..s, f x) = ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact min_eq_left ((le_div_iff₀ hx.1).2 (by simpa using hx.2))
  have he₁ : (∫ x in s..1, f x) = ∫ x in s..1, s * x⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs₁] at hx
    have hx₀ := hs.trans_le hx.1
    change min 1 (s / x) = _
    rw [min_eq_right ((div_le_iff₀ hx₀).2 (by simpa using hx.1)), div_eq_mul_inv]
  rw [he₀, he₁, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs zero_lt_one, Real.log_div one_ne_zero hs.ne']
  simp
  ring

private lemma single_trial (n : ℕ) (t : ℝ) (hn : 0 < n) (ht : 0 < t)
    (ht₁ : t ≤ 1 / 4) :
    ((volume.restrict unitSquare) {p | errorProd p n < t}).toReal =
      4 * t * (1 - Real.log (4 * t)) := by
  have hp := (torus_nsmul_preserving hn).comp wrap_preserving
  rw [← trial_volume (s := 4 * t) (by linarith) (by linarith),
    ← hp.measure_preimage (measurable_trial _).nullMeasurableSet]
  congr 2
  ext p
  change errorProd p n < t ↔ 2 * ‖(n • wrap p).1‖ * (2 * ‖(n • wrap p).2‖) < 4 * t
  rw [wrap_error]
  constructor <;> intro h <;> nlinarith only [h]

-- A half-open square of side 1/b represents the cosets of the b-torsion subgroup.
private abbrev torsion (b : ℕ) : AddSubgroup Torus := (nsmulAddMonoidHom b).ker

private lemma torsion_finite {b : ℕ} (hb : 0 < b) : Finite (torsion b) := by
  apply Set.Finite.to_subtype
  change {x : Torus | b • x = 0}.Finite
  have hf : {x : Circle | b • x = 0}.Finite := AddCircle.finite_torsion (1 : ℝ) hb
  apply (hf.prod hf).subset
  intro x hx
  exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩

private noncomputable def lift (x : Circle) : ℝ :=
  (AddCircle.equivIoc 1 0 x : ℝ)

private lemma lift_mem (x : Circle) : lift x ∈ Ioc 0 1 := by
  simpa [lift] using (AddCircle.equivIoc 1 0 x).property

private lemma lift_coe (x : Circle) : (lift x : Circle) = x := AddCircle.coe_equivIoc

private lemma measurable_lift : Measurable lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

private def small (b : ℕ) : Set Torus :=
  {x | lift x.1 ≤ (b : ℝ)⁻¹ ∧ lift x.2 ≤ (b : ℝ)⁻¹}

private lemma small_measurable (b : ℕ) : MeasurableSet (small b) :=
  (measurableSet_le (measurable_lift.comp measurable_fst) measurable_const).inter
    (measurableSet_le (measurable_lift.comp measurable_snd) measurable_const)

private lemma nsmul_injOn_small {b : ℕ} (hb : 0 < b) :
    Set.InjOn (fun x : Torus => b • x) (small b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have mul_mem (x : Circle) (hx : lift x ≤ (b : ℝ)⁻¹) :
      (b : ℝ) * lift x ∈ Ioc 0 (0 + 1) := by
    refine ⟨mul_pos hb' (lift_mem x).1, ?_⟩
    rw [zero_add, mul_comm, ← le_div_iff₀ hb', one_div]
    exact hx
  have aux (x y : Circle) (hx : lift x ≤ (b : ℝ)⁻¹)
      (hy : lift y ≤ (b : ℝ)⁻¹) (hxy : b • x = b • y) : x = y := by
    have hc : ((b * lift x : ℝ) : Circle) = ((b * lift y : ℝ) : Circle) := by
      simpa only [← nsmul_eq_mul, AddCircle.coe_nsmul, lift_coe] using hxy
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (mul_mem x hx) (mul_mem y hy)).1 hc
    exact (lift_coe x).symm.trans ((congrArg (fun r : ℝ => (r : Circle))
      (mul_left_cancel₀ hb'.ne' he)).trans (lift_coe y))
  intro x hx y hy hxy
  exact Prod.ext (aux _ _ hx.1 hy.1 (congrArg Prod.fst hxy))
    (aux _ _ hx.2 hy.2 (congrArg Prod.snd hxy))

private lemma nsmul_surj_small {b : ℕ} (hb : 0 < b) (x : Torus) :
    ∃ y ∈ small b, b • y = x := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hl (x : Circle) : lift x / b ∈ Ioc 0 (0 + 1 : ℝ) := by
    refine ⟨div_pos (lift_mem x).1 hb', ?_⟩
    rw [zero_add, div_le_iff₀ hb', one_mul]
    exact (lift_mem x).2.trans (by exact_mod_cast hb)
  have he (x : Circle) : lift ((lift x / b : ℝ) : Circle) ≤ (b : ℝ)⁻¹ := by
    change (AddCircle.equivIoc 1 0 ((lift x / b : ℝ) : Circle) : ℝ) ≤ _
    rw [AddCircle.equivIoc_coe_of_mem (hl x), ← one_div, div_le_div_iff_of_pos_right hb']
    exact (lift_mem x).2
  have hm (x : Circle) : b • ((lift x / b : ℝ) : Circle) = x := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hb'.ne', lift_coe]
  exact ⟨(((lift x.1 / b : ℝ) : Circle), ((lift x.2 / b : ℝ) : Circle)),
    ⟨he _, he _⟩, Prod.ext (hm _) (hm _)⟩

private lemma small_fundamental {b : ℕ} (hb : 0 < b) :
    IsAddFundamentalDomain (torsion b) (small b) (volume : Measure Torus) := by
  apply IsAddFundamentalDomain.mk' (small_measurable b).nullMeasurableSet
  intro x
  obtain ⟨y, hy, he⟩ := nsmul_surj_small hb (b • x)
  have hk : y - x ∈ torsion b := by
    change b • (y - x) = 0
    rw [nsmul_sub, he, sub_self]
  refine ⟨⟨y - x, hk⟩, ?_, ?_⟩
  · change y - x + x ∈ small b
    simpa using hy
  · intro j hj
    change (j : Torus) + x ∈ small b at hj
    have hj0 : b • (j : Torus) = 0 := j.property
    have hjy := nsmul_injOn_small hb hj hy (by
      change b • ((j : Torus) + x) = b • y
      rw [nsmul_add, hj0, zero_add, he])
    apply Subtype.ext
    change (j : Torus) = y - x
    exact eq_sub_of_add_eq hjy

private lemma torsion_shuffle {a b : ℕ} (hc : a.Coprime b) (hb : 0 < b) :
    ∃ e : torsion b ≃ torsion b, ∀ k : torsion b, (e k : Torus) = a • (k : Torus) := by
  classical
  have : Finite (torsion b) := torsion_finite hb
  let f (k : torsion b) : torsion b := ⟨a • (k : Torus), by
    change b • (a • (k : Torus)) = 0
    rw [smul_comm b a, show b • (k : Torus) = 0 from k.property, nsmul_zero]⟩
  have hf : Function.Injective f := by
    intro x y he
    have h₁ : a • ((x : Torus) - (y : Torus)) = 0 := by
      rw [nsmul_sub, show a • (x : Torus) = a • (y : Torus) from congrArg Subtype.val he, sub_self]
    have h₂ : b • ((x : Torus) - (y : Torus)) = 0 := by
      rw [nsmul_sub, show b • (x : Torus) = 0 from x.property,
        show b • (y : Torus) = 0 from y.property, sub_self]
    have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₁)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₂)
    rw [hc.gcd_eq_one] at hd
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    exact Subtype.ext (sub_eq_zero.mp (by simpa only [one_nsmul] using hz))
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, fun _ => rfl⟩

private def expanded (s δ : ℝ) : Set Torus :=
  {x | max 0 (2 * ‖x.1‖ - δ) * max 0 (2 * ‖x.2‖ - δ) < s}

private lemma measurable_expanded (s δ : ℝ) : MeasurableSet (expanded s δ) :=
  measurableSet_lt (show Measurable (fun x : Torus =>
    max 0 (2 * ‖x.1‖ - δ) * max 0 (2 * ‖x.2‖ - δ)) by fun_prop) measurable_const

-- Translating the enlarged region back into the original region loses at most two strips.
private lemma expanded_volume (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (expanded s δ) ≤ volume (trial s) + ENNReal.ofReal (2 * δ) := by
  let f : Torus → ℝ × ℝ := fun x => (2 * ‖x.1‖, 2 * ‖x.2‖)
  let A : Set (ℝ × ℝ) := {x | x.1 * x.2 < s}
  let B : Set (ℝ × ℝ) := {x | max 0 (x.1 - δ) * max 0 (x.2 - δ) < s}
  have hA : MeasurableSet A := measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  have hB : MeasurableSet B := measurableSet_lt (show Measurable (fun x : ℝ × ℝ =>
    max 0 (x.1 - δ) * max 0 (x.2 - δ)) by fun_prop) measurable_const
  have hf : MeasurePreserving f volume (volume.restrict (Icc 0 1 ×ˢ Icc 0 1)) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict]
    exact double_norm_preserving.prod double_norm_preserving
  change volume (f ⁻¹' B) ≤ volume (f ⁻¹' A) + _
  rw [hf.measure_preimage hB.nullMeasurableSet, hf.measure_preimage hA.nullMeasurableSet,
    Measure.restrict_apply hB, Measure.restrict_apply hA]
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let L : Set (ℝ × ℝ) := Icc 0 δ ×ˢ Icc 0 1
  let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 δ
  let T : Set (ℝ × ℝ) := (δ, δ) +ᵥ (A ∩ S)
  change volume (B ∩ S) ≤ volume (A ∩ S) + _
  have hs : B ∩ S ⊆ T ∪ L ∪ R := by
    rintro ⟨x, y⟩ ⟨hB, ⟨hx, hy⟩⟩
    by_cases h₁ : x ≤ δ
    · exact Or.inl (Or.inr ⟨⟨hx.1, h₁⟩, hy⟩)
    by_cases h₂ : y ≤ δ
    · exact Or.inr ⟨hx, ⟨hy.1, h₂⟩⟩
    refine Or.inl (Or.inl ⟨(x - δ, y - δ), ⟨?_, ?_⟩, ?_⟩)
    · change (x - δ) * (y - δ) < s
      change max 0 (x - δ) * max 0 (y - δ) < s at hB
      simpa only [max_eq_right (sub_nonneg.mpr (le_of_not_ge h₁)),
        max_eq_right (sub_nonneg.mpr (le_of_not_ge h₂))] using hB
    · exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith, by linarith [hy.2]⟩⟩
    · change (δ + (x - δ), δ + (y - δ)) = (x, y)
      congr 1 <;> ring
  have hT : volume T = volume (A ∩ S) := measure_vadd _ _ _
  have hL : volume L = ENNReal.ofReal δ := by
    change volume (Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) = _
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), Measure.prod_prod]
    simp [Real.volume_Icc]
  have hR : volume R = ENNReal.ofReal δ := by
    change volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) δ) = _
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), Measure.prod_prod]
    simp [Real.volume_Icc]
  calc
    volume (B ∩ S) ≤ volume (T ∪ L ∪ R) := measure_mono hs
    _ ≤ (volume T + volume L) + volume R :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = _ := by rw [hT, hL, hR, add_assoc, ← ENNReal.ofReal_add hδ hδ, ← two_mul]

private lemma shift_mem_expanded {b : ℕ} {u x : Torus} {s : ℝ}
    (hu : u ∈ small b) (hx : x ∈ trial s) :
    x + u ∈ expanded s (2 / b) := by
  have norm_bound (z : Circle) : ‖z‖ ≤ lift z := by
    conv_lhs => rw [← lift_coe z, UnitAddCircle.norm_eq]
    exact (round_le _ 0).trans_eq (by simp [abs_of_pos (lift_mem z).1])
  have h₁ : 2 * ‖u.1‖ ≤ 2 / b :=
    (mul_le_mul_of_nonneg_left ((norm_bound _).trans hu.1) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by rw [div_eq_mul_inv])
  have h₂ : 2 * ‖u.2‖ ≤ 2 / b :=
    (mul_le_mul_of_nonneg_left ((norm_bound _).trans hu.2) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by rw [div_eq_mul_inv])
  have aux (p q : Circle) (h : 2 * ‖q‖ ≤ 2 / b) :
      max 0 (2 * ‖p + q‖ - 2 / b) ≤ 2 * ‖p‖ :=
    max_le (by positivity) (by linarith [norm_add_le p q])
  exact (mul_le_mul (aux _ _ h₁) (aux _ _ h₂) (le_max_left _ _) (by positivity)).trans_lt hx

private noncomputable def ind (A : Set Torus) : Torus → ℝ≥0∞ :=
  A.indicator (fun _ => 1)

private lemma ind_measurable {A : Set Torus} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

private lemma integral_ind {A : Set Torus} (hA : MeasurableSet A) :
    (∫⁻ x, ind A x) = volume A :=
  lintegral_indicator_one hA

-- For coprime a and b, multiplication by a permutes the b-torsion grid.
-- Averaging each grid point over its cell bounds the joint measure by the enlarged area.
set_option maxHeartbeats 1000000 in
private lemma pair_coprime {a b : ℕ} (hc : a.Coprime b) (hb : 0 < b) (s : ℝ)
    {B : Set Torus} (hB : MeasurableSet B) :
    volume ((fun x : Torus => a • x) ⁻¹' trial s ∩ (fun x : Torus => b • x) ⁻¹' B) ≤
      (volume (trial s) + ENNReal.ofReal (4 / b)) * volume ((fun x : Torus => b • x) ⁻¹' B) := by
  classical
  have : Fintype (torsion b) := @Fintype.ofFinite _ (torsion_finite hb)
  let c : ℝ≥0∞ := Fintype.card (torsion b)
  let F := small b
  let A := trial s
  let A' := expanded s (2 / b)
  let g (x : Torus) := ind B (b • x)
  let q (k : torsion b) (x : Torus) := ind A (a • (k : Torus) + a • x)
  have hF := small_fundamental hb
  have hgm : Measurable g := (ind_measurable hB).comp (continuous_nsmul b).measurable
  have hqm (k : torsion b) : Measurable (q k) := by
    exact (ind_measurable (measurable_trial s)).comp
      (continuous_const.add (continuous_nsmul a)).measurable
  have htrans (p : Torus) : MeasurePreserving (fun x : Torus => p + x) volume volume := by
    rw [Measure.volume_eq_prod (α := Circle) (β := Circle)]
    exact (measurePreserving_add_left (volume : Measure Circle) p.1).prod
      (measurePreserving_add_left (volume : Measure Circle) p.2)
  have : VAddInvariantMeasure (torsion b) Torus (volume : Measure Torus) := by
    constructor
    intro k s hs
    exact (htrans k).measure_preimage hs.nullMeasurableSet
  have decomp (f : Torus → ℝ≥0∞) :
      (∫⁻ x, f x) = ∑ k : torsion b, ∫⁻ x in F, f ((k : Torus) + x) := by
    rw [hF.lintegral_eq_tsum'' f, tsum_fintype]
    rfl
  have hmass : volume F * c = 1 := by
    have h := decomp (fun _ => 1)
    have hv : volume (univ : Set Torus) = 1 := by
      rw [Measure.volume_eq_prod (α := Circle) (β := Circle), ← univ_prod_univ,
        Measure.prod_prod, UnitAddCircle.measure_univ, one_mul]
    simpa [c, hv, nsmul_eq_mul, mul_comm] using h.symm
  have hg (k : torsion b) (x : Torus) : g ((k : Torus) + x) = g x := by
    simp only [g, nsmul_add, show b • (k : Torus) = 0 from k.property, zero_add]
  have hB' : MeasurableSet ((fun x : Torus => b • x) ⁻¹' B) :=
    hB.preimage (continuous_nsmul b).measurable
  have hA' : MeasurableSet ((fun x : Torus => a • x) ⁻¹' A) :=
    (measurable_trial s).preimage (continuous_nsmul a).measurable
  have hgint : volume ((fun x : Torus => b • x) ⁻¹' B) = (∫⁻ x in F, g x) * c := by
    rw [← integral_ind hB']
    have hh : ind ((fun x : Torus => b • x) ⁻¹' B) = g := by
      ext x
      simp only [ind, g, indicator_apply, mem_preimage]
    rw [hh, decomp]
    simp only [hg, Finset.sum_const, nsmul_eq_mul, c, Finset.card_univ, mul_comm]
  obtain ⟨e, he⟩ := torsion_shuffle hc hb
  have hgrid (x : Torus) : ∑ k : torsion b, q k x ≤ volume A' * c := by
    have hV : (∑ k : torsion b, q k x) * volume F ≤ volume A' := calc
      _ = ∑ k : torsion b, ∫⁻ u in F, q k x := by simp [Finset.sum_mul]
      _ ≤ ∑ k : torsion b, ∫⁻ u in F,
          ind A' ((e k : Torus) + u + a • x) := by
        apply Finset.sum_le_sum
        intro k _
        apply setLIntegral_mono' (small_measurable b)
        intro u hu
        by_cases hx : a • (k : Torus) + a • x ∈ A
        · have hh : (e k : Torus) + u + a • x ∈ A' := by
            rw [he, add_right_comm]
            exact shift_mem_expanded hu hx
          simp [q, ind, hx, hh]
        · simp [q, ind, hx]
      _ = ∑ k : torsion b, ∫⁻ u in F, ind A' ((k : Torus) + u + a • x) :=
        e.sum_comp (fun j => ∫⁻ u in F, ind A' ((j : Torus) + u + a • x))
      _ = ∫⁻ y, ind A' (y + a • x) :=
        (decomp (fun y => ind A' (y + a • x))).symm
      _ = volume A' := by
        simp_rw [add_comm _ (a • x)]
        exact ((htrans (a • x)).lintegral_comp (ind_measurable (measurable_expanded _ _))).trans
          (integral_ind (measurable_expanded _ _))
    calc
      _ = ((∑ k : torsion b, q k x) * volume F) * c := by rw [mul_assoc, hmass, mul_one]
      _ ≤ _ := by gcongr
  calc
    _ = ∫⁻ x, ind ((fun x : Torus => a • x) ⁻¹' A ∩ (fun x : Torus => b • x) ⁻¹' B) x :=
      (integral_ind (hA'.inter hB')).symm
    _ = ∑ k : torsion b, ∫⁻ x in F, q k x * g x := by
      rw [decomp]
      apply Finset.sum_congr rfl
      intro k _
      apply lintegral_congr
      intro x
      have hk : b • (k : Torus) = 0 := k.property
      simp only [ind, q, g, Set.indicator_apply, mem_preimage, mem_inter_iff,
        nsmul_add, hk, zero_add]
      split_ifs <;> simp_all
    _ = ∫⁻ x in F, (∑ k : torsion b, q k x) * g x := by
      simp_rw [Finset.sum_mul]
      exact (lintegral_finsetSum _ (fun k _ => (hqm k).mul hgm)).symm
    _ ≤ ∫⁻ x in F, g x * (volume A' * c) := by
      apply lintegral_mono
      intro x
      change (∑ k : torsion b, q k x) * g x ≤ g x * (volume A' * c)
      rw [mul_comm (g x)]
      exact mul_le_mul_left (hgrid x) _
    _ = volume A' * volume ((fun x : Torus => b • x) ⁻¹' B) := by
      rw [lintegral_mul_const _ hgm, hgint]
      ac_rfl
    _ ≤ _ := by
      gcongr
      have h := expanded_volume s (δ := 2 / b) (by positivity)
      rwa [show 2 * (2 / (b : ℝ)) = 4 / b by ring] at h

private noncomputable def H (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹
private noncomputable def W (N : ℕ) : ℝ := 1 + Real.log N

private lemma H_le_W (N : ℕ) : H N ≤ W N := by
  have he : H N = (harmonic N : ℝ) := by
    simp [H, harmonic_eq_sum_Icc]
  rw [he]
  exact harmonic_le_one_add_log N

private lemma W_nonneg (N : ℕ) : 0 ≤ W N := by
  cases N with
  | zero => simp [W]
  | succ n => exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast n.succ_pos))

private lemma W_mono {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) : W m ≤ W N := by
  unfold W
  gcongr

-- Grouping by gcd bounds the normalized sum by the number of divisors.
private lemma gcd_sum_le (m : ℕ) (hm : 0 < m) :
    ∑ n ∈ Finset.Icc 1 m, ((n.gcd m : ℕ) : ℝ) / m ≤ m.divisors.card := by
  classical
  have hmap (n : ℕ) (_ : n ∈ Finset.Icc 1 m) : n.gcd m ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n m, hm.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ d ∈ m.divisors, ∑ _n ∈ (Finset.Icc 1 m).filter (fun n => d ∣ n), (d : ℝ) / m := by
      apply Finset.sum_le_sum
      intro d hd
      calc
        _ = ∑ _n ∈ (Finset.Icc 1 m).filter (fun n => n.gcd m = d), (d : ℝ) / m := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [(Finset.mem_filter.mp hn).2]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => by
            obtain ⟨hin, hg⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr ⟨hin, hg ▸ Nat.gcd_dvd_left n m⟩)
          (by intros; positivity)
    _ = _ := by
      have hI : Finset.Icc 1 m = Finset.Ioc 0 m := by
        ext n
        simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
      simp only [Finset.sum_const, nsmul_eq_mul, hI, Nat.Ioc_filter_dvd_card_eq_div]
      calc
        _ = ∑ _ ∈ m.divisors, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdvd := Nat.dvd_of_mem_divisors hd
          rw [← mul_div_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd, div_self (by positivity)]
        _ = _ := by simp

private lemma divisors_sum_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) / m ≤ (H N) ^ 2 := by
  classical
  let S := Finset.Ioc 0 N
  have hI : Finset.Icc 1 N = S := by
    ext n
    simp [S, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [hI, H, hI, sq, Finset.sum_mul_sum, ← Finset.sum_product S S (fun p : ℕ × ℕ => (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹)]
  let T := (S ×ˢ S).filter fun p => p.1 * p.2 ≤ N
  have hmap (p : ℕ × ℕ) (hp : p ∈ T) : p.1 * p.2 ∈ S := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h₁
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos (Finset.mem_Ioc.mp hx).1 (Finset.mem_Ioc.mp hy).1, h₂⟩
  calc
    _ = ∑ p ∈ T, (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hm
      have hf : T.filter (fun p => p.1 * p.2 = m) = m.divisorsAntidiagonal := by
        rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hpos.ne' hle]
        ext p
        simp only [T, Finset.mem_filter]
        exact ⟨fun ⟨⟨hs, _⟩, he⟩ => ⟨hs, he⟩,
          fun ⟨hs, he⟩ => ⟨⟨hs, he ▸ hle⟩, he⟩⟩
      rw [hf]
      have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
        exact (congrArg Finset.card (Nat.map_div_right_divisors (n := m))).symm.trans
          (Finset.card_map _)
      rw [← hcard, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← mul_inv, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (by intros; positivity)

open ProbabilityTheory

private lemma torus_volume_univ : volume (univ : Set Torus) = 1 := by
  rw [Measure.volume_eq_prod (α := Circle) (β := Circle), ← univ_prod_univ,
    Measure.prod_prod, UnitAddCircle.measure_univ, one_mul]

private instance : IsProbabilityMeasure (volume : Measure Torus) := ⟨torus_volume_univ⟩

private def event (ε : ℝ) (n : ℕ) : Set Torus :=
  (fun x : Torus => n • x) ⁻¹' trial (4 * ε / n)

private lemma event_measurable (ε : ℝ) (n : ℕ) : MeasurableSet (event ε n) :=
  (measurable_trial _).preimage (continuous_nsmul n).measurable

private noncomputable def prob (ε : ℝ) (n : ℕ) : ℝ := (volume (event ε n)).toReal
private noncomputable def obs (ε : ℝ) (n : ℕ) : Torus → ℝ := (event ε n).indicator 1
private noncomputable def counts (ε : ℝ) (N : ℕ) (x : Torus) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, obs ε n x
private noncomputable def expected (ε : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, prob ε n

private lemma obs_memLp (ε : ℝ) (n : ℕ) : MemLp (obs ε n) 2 (volume : Measure Torus) := by
  unfold obs
  apply MemLp.of_bound ((measurable_const.indicator (event_measurable ε n)).aestronglyMeasurable) 1
  apply ae_of_all
  intro x
  by_cases hx : x ∈ event ε n
  · rw [indicator_of_mem hx]
    change ‖(1 : ℝ)‖ ≤ 1
    simp
  · simp [hx]

private lemma counts_memLp (ε : ℝ) (N : ℕ) :
    MemLp (counts ε N) 2 (volume : Measure Torus) :=
  memLp_finsetSum _ (fun n _ => obs_memLp ε n)

private lemma integral_counts (ε : ℝ) (N : ℕ) :
    (∫ x, counts ε N x) = expected ε N := by
  change (∫ x, ∑ n ∈ Finset.Icc 1 N, obs ε n x) = _
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => integral_indicator_one (event_measurable ε n)
  · intro n hn
    exact (obs_memLp ε n).integrable (by norm_num)

private lemma prob_formula {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (h : 4 * ε ≤ n) :
    prob ε n = 4 * ε * (1 - Real.log (4 * ε) + Real.log n) / n := by
  unfold prob event
  rw [(torus_nsmul_preserving hn).measure_preimage (measurable_trial _).nullMeasurableSet,
    trial_volume (by positivity) ((div_le_one (by positivity)).2 h),
    Real.log_div (by positivity) (by positivity)]
  ring

private noncomputable def constant (ε : ℝ) : ℝ := 4 * ε * (1 + |Real.log (4 * ε)|)

private lemma constant_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ constant ε := by
  unfold constant
  positivity

private lemma prob_bound {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    prob ε n ≤ constant ε * W n / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hc : 0 ≤ |Real.log (4 * ε)| := abs_nonneg _
  by_cases h : 4 * ε ≤ n
  · rw [prob_formula hε hn h, constant, W]
    apply (div_le_div_iff_of_pos_right hn').2
    rw [mul_assoc (4 * ε)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [neg_abs_le (Real.log (4 * ε)), mul_nonneg hc hl]
  · have hp : prob ε n ≤ 1 := by
      unfold prob
      have hv : volume (event ε n) ≤ 1 := (measure_mono (subset_univ _)).trans_eq torus_volume_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv
    apply hp.trans
    rw [le_div_iff₀ hn', one_mul, constant, W]
    calc
      (n : ℝ) ≤ 4 * ε := le_of_not_ge h
      _ = 4 * ε * (1 * 1) := by ring
      _ ≤ _ := by
        rw [mul_assoc (4 * ε)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (show (1 : ℝ) ≤ 1 + |Real.log (4 * ε)| by linarith)
          (show (1 : ℝ) ≤ 1 + Real.log (n : ℝ) by linarith) zero_le_one (by linarith))
          (show 0 ≤ 4 * ε by positivity)

private lemma pair_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (ε : ℝ) :
    volume (event ε n ∩ event ε m) ≤
      (volume (event ε n) + ENNReal.ofReal (4 * (n.gcd m : ℝ) / m)) * volume (event ε m) := by
  let d := n.gcd m
  let a := n / d
  let b := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have ha : a * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hb : b * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have ha' : 0 < a := by
    by_contra! h
    exact hn.ne' (ha.symm.trans (by simp [Nat.eq_zero_of_le_zero h]))
  have hb' : 0 < b := by
    by_contra! h
    exact hm.ne' (hb.symm.trans (by simp [Nat.eq_zero_of_le_zero h]))
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  let A := trial (4 * ε / n)
  let B := trial (4 * ε / m)
  let E := (fun x : Torus => a • x) ⁻¹' A
  let F := (fun x : Torus => b • x) ⁻¹' B
  have hE : MeasurableSet E := (measurable_trial _).preimage (continuous_nsmul a).measurable
  have hF : MeasurableSet F := (measurable_trial _).preimage (continuous_nsmul b).measurable
  have hen : event ε n = (fun x : Torus => d • x) ⁻¹' E := by
    ext x
    change n • x ∈ A ↔ a • (d • x) ∈ A
    rw [← mul_smul, ha]
  have hem : event ε m = (fun x : Torus => d • x) ⁻¹' F := by
    ext x
    change m • x ∈ B ↔ b • (d • x) ∈ B
    rw [← mul_smul, hb]
  have hcoe : (4 : ℝ) / b = 4 * (d : ℝ) / m := by
    have hr : (b : ℝ) * (d : ℝ) = (m : ℝ) := by exact_mod_cast hb
    rw [← hr, mul_div_mul_right _ _ (by positivity)]
  have hp := torus_nsmul_preserving hd
  rw [hen, hem, ← preimage_inter, hp.measure_preimage (hE.inter hF).nullMeasurableSet,
    hp.measure_preimage hE.nullMeasurableSet, hp.measure_preimage hF.nullMeasurableSet,
    (torus_nsmul_preserving ha').measure_preimage (measurable_trial _).nullMeasurableSet, ← hcoe]
  exact pair_coprime hc hb' _ (measurable_trial _)

private lemma covariance_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (ε : ℝ) :
    cov[obs ε n, obs ε m; (volume : Measure Torus)] ≤
      4 * (n.gcd m : ℝ) / m * prob ε m := by
  rw [covariance_eq_sub (obs_memLp ε n) (obs_memLp ε m)]
  have hp : obs ε n * obs ε m = (event ε n ∩ event ε m).indicator 1 := by
    ext x
    by_cases h₁ : x ∈ event ε n <;> by_cases h₂ : x ∈ event ε m <;>
      simp [obs, h₁, h₂]
  rw [hp, integral_indicator_one ((event_measurable ε n).inter (event_measurable ε m))]
  have he (k : ℕ) : (∫ x, obs ε k x) = prob ε k :=
    integral_indicator_one (event_measurable ε k)
  rw [he, he]
  have h := ENNReal.toReal_mono
    (show (volume (event ε n) + ENNReal.ofReal (4 * (n.gcd m : ℝ) / m)) *
      volume (event ε m) ≠ ⊤ by finiteness)
    (pair_bound hn hm ε)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h
  change _ ≤ (prob ε n + 4 * (n.gcd m : ℝ) / m) * prob ε m at h
  change (volume (event ε n ∩ event ε m)).toReal - prob ε n * prob ε m ≤ _
  linarith

private lemma var_bound {ε : ℝ} (hε : 0 < ε) {N : ℕ} :
    Var[counts ε N; (volume : Measure Torus)] ≤ 8 * constant ε * W N ^ 3 := by
  classical
  let S := Finset.Icc 1 N
  let w (n m : ℕ) : ℝ := 4 * (n.gcd m : ℝ) / m * prob ε m
  let z (n m : ℕ) : ℝ := if n ≤ m then w n m else 0
  have hw (n m : ℕ) : 0 ≤ w n m := by unfold w prob; positivity
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n := (Finset.mem_Icc.mp hn).1
  change Var[fun x => ∑ n ∈ Finset.Icc 1 N, obs ε n x; (volume : Measure Torus)] ≤ _
  rw [variance_fun_sum' (fun n _ => obs_memLp ε n)]
  change ∑ n ∈ S, ∑ m ∈ S, cov[obs ε n, obs ε m; (volume : Measure Torus)] ≤ _
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, (z n m + z m n) := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      by_cases h : n ≤ m
      · have hz : 0 ≤ z m n := by
          unfold z
          split <;> simp [hw]
        exact (covariance_bound (hpos _ hn) (hpos _ hm) ε).trans
          (by simpa only [z, if_pos h] using le_add_of_nonneg_right (a := w n m) hz)
      · simpa only [z, if_neg h, if_pos (le_of_not_ge h), zero_add, covariance_comm] using
          covariance_bound (hpos _ hm) (hpos _ hn) ε
    _ = 2 * ∑ m ∈ S, ∑ n ∈ Finset.Icc 1 m, w n m := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := z)]
      rw [← two_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [show (∑ n ∈ S, z n m) = ∑ n ∈ S with n ≤ m, w n m by simp [z, Finset.sum_filter]]
      congr 1
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Finset.mem_Icc.mp hm).2⟩, h.2⟩⟩
    _ ≤ 2 * ∑ m ∈ S, 4 * prob ε m * m.divisors.card := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro m hm
      calc
        _ = 4 * prob ε m * ∑ n ∈ Finset.Icc 1 m, (n.gcd m : ℝ) / m := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          dsimp [w]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gcd_sum_le m (hpos _ hm))
          (by unfold prob; positivity)
    _ ≤ 2 * ∑ m ∈ S, 4 * constant ε * W N * (m.divisors.card / (m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro m hm
      have hb := prob_bound hε (hpos _ hm)
      have hW := W_mono (hpos _ hm) (Finset.mem_Icc.mp hm).2
      have hc := constant_nonneg hε
      calc
        4 * prob ε m * (m.divisors.card : ℝ)
            ≤ 4 * (constant ε * W N / m) * m.divisors.card := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact hb.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hW hc) (by positivity))
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
      have hH : (H N) ^ 2 ≤ W N ^ 2 := by
        gcongr
        · unfold H
          positivity
        · exact H_le_W N
      have hs := (divisors_sum_le N).trans hH
      change 2 * (4 * constant ε) * W N * (∑ m ∈ Finset.Icc 1 N, _) ≤ _
      calc
        _ ≤ 2 * (4 * constant ε) * W N * W N ^ 2 :=
          mul_le_mul_of_nonneg_left hs (by positivity [constant_nonneg hε, W_nonneg N])
        _ = _ := by ring
private noncomputable def scale (n : ℕ) : ℝ := (Real.log n) ^ 2

private lemma log_nat_tendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp log_nat_tendsto

private lemma scale_pos {n : ℕ} (hn : 1 < n) : 0 < scale n := by
  exact sq_pos_of_pos (Real.log_pos (by exact_mod_cast hn))

private lemma scale_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : scale m ≤ scale n := by
  unfold scale
  have h : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  gcongr

private noncomputable def density (ε x : ℝ) : ℝ :=
  4 * ε * (1 - Real.log (4 * ε) + Real.log x) / x

private noncomputable def primitive (ε x : ℝ) : ℝ :=
  2 * ε * (Real.log x) ^ 2 + 4 * ε * (1 - Real.log (4 * ε)) * Real.log x

private lemma hasDerivAt_primitive (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive ε) (density ε x) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  unfold primitive density
  convert! ((hl.pow 2).const_mul (2 * ε)).add
    (hl.const_mul (4 * ε * (1 - Real.log (4 * ε)))) using 1
  ring

private lemma density_antitone {ε : ℝ} (hε : 0 < ε) : AntitoneOn (density ε) (Ici (4 * ε)) := by
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt (density ε) (4 * ε * (Real.log (4 * ε) - Real.log x) / x ^ 2) x := by
    have hl := Real.hasDerivAt_log hx.ne'
    unfold density
    convert! (((hl.const_add (1 - Real.log (4 * ε))).const_mul (4 * ε)).div
      (hasDerivAt_id x) hx.ne') using 1
    simp only [id_eq]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    exact (hd ((show 0 < 4 * ε by positivity).trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := (show 0 < 4 * ε by positivity).trans_le (interior_subset hx)
    exact (hd hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 4 * ε ≤ x := interior_subset hx
    have hl := Real.log_le_log (show 0 < 4 * ε by positivity) hx'
    rw [(hd ((show 0 < 4 * ε by positivity).trans_le hx')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)) (sq_nonneg _)

-- Integral comparison gives the mean up to a bounded error from the primitive.
private lemma expected_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => expected ε N / scale N) atTop (𝓝 (2 * ε)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (4 * ε))
  have hK₁ : 1 ≤ K := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hK).le
  have hKε : 4 * ε ≤ (K : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hK).le
  have hKpos : 0 < (K : ℝ) := (show 0 < 4 * ε by positivity).trans_le hKε
  let L := expected ε (K - 1) - primitive ε K
  let U := expected ε K - primitive ε K
  have bounds {N : ℕ} (hKN : K ≤ N) :
      primitive ε N + L ≤ expected ε N ∧ expected ε N ≤ primitive ε N + U := by
    have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
    have hant : AntitoneOn (density ε) (Icc (K : ℝ) N) :=
      (density_antitone hε).mono (fun x hx => hKε.trans hx.1)
    have hInt : (∫ x in (K : ℝ)..(N : ℝ), density ε x) = primitive ε N - primitive ε K := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        rw [uIcc_of_le hKN'] at hx
        exact hasDerivAt_primitive ε (hKpos.trans_le hx.1)
      · apply AntitoneOn.intervalIntegrable
        rwa [uIcc_of_le hKN']
    have hlo := hant.integral_le_sum_Ico hKN
    have huv := hant.sum_le_integral_Ico hKN
    rw [hInt] at hlo huv
    have he (n : ℕ) (hn : K ≤ n) : prob ε n = density ε n :=
      prob_formula hε (by omega) (hKε.trans (by exact_mod_cast hn))
    have hlo' : (∑ n ∈ Finset.Ico K N, density ε n) ≤
        ∑ n ∈ Finset.Ico K (N + 1), prob ε n := by
      calc
        _ = ∑ n ∈ Finset.Ico K N, prob ε n := Finset.sum_congr rfl fun n hn =>
          (he n (Finset.mem_Ico.mp hn).1).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => by
            obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
            exact Finset.mem_Ico.mpr ⟨hl, by omega⟩)
          (by intros; unfold prob; positivity)
    have huv' : (∑ n ∈ Finset.Ico K (N + 1), prob ε n) ≤
        prob ε K + (primitive ε N - primitive ε K) := by
      have hsum : (∑ n ∈ Finset.Ico (K + 1) (N + 1), prob ε n) =
          ∑ n ∈ Finset.Ico K N, density ε (n + 1 : ℕ) := by
        symm
        apply Finset.sum_bij (fun n _ => n + 1)
        · intro n hn
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hn
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intros
          omega
        · intro n hn
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hn
          exact ⟨n - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          exact (he _ (by have := (Finset.mem_Ico.mp hn).1; omega)).symm
      rw [← hsum] at huv
      have hsplit := Finset.sum_Ico_consecutive (prob ε) (Nat.le_succ K)
        (Nat.succ_le_succ hKN)
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at hsplit
      linarith
    have hsplit := Finset.sum_Ico_consecutive (prob ε) hK₁ (show K ≤ N + 1 by omega)
    have hI (M : ℕ) : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hsplit' : expected ε (K - 1) + (∑ n ∈ Finset.Ico K (N + 1), prob ε n) =
        expected ε N := by
      unfold expected
      rw [hI, hI, show K - 1 + 1 = K by omega]
      exact hsplit
    have hlast : expected ε K = expected ε (K - 1) + prob ε K := by
      unfold expected
      rw [hI, hI, show K - 1 + 1 = K by omega,
        ← Finset.sum_Ico_consecutive (prob ε) hK₁ (Nat.le_succ K),
        Nat.Ico_succ_singleton, Finset.sum_singleton]
    dsimp [L, U]
    constructor <;> linarith
  have main_term (c : ℝ) :
      Tendsto (fun N : ℕ => (primitive ε N + c) / scale N) atTop (𝓝 (2 * ε)) := by
    have h := (tendsto_const_nhds (x := 2 * ε)).add
      ((log_nat_tendsto.const_div_atTop (4 * ε * (1 - Real.log (4 * ε)))).add
        (scale_tendsto.const_div_atTop c))
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hp : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast
      (show 1 < N by omega))).ne'
    unfold scale primitive
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (main_term L) (main_term U)
  · filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (2 : ℕ)] with N h₁ h₂
    exact div_le_div_of_nonneg_right (bounds h₁).1 (scale_pos (by omega)).le
  · filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (2 : ℕ)] with N h₁ h₂
    exact div_le_div_of_nonneg_right (bounds h₁).2 (scale_pos (by omega)).le
private def cut (k : ℕ) : ℕ := 2 ^ (k + 1) ^ 2

private lemma cut_ge (k : ℕ) : k + 1 < cut k := by
  apply lt_of_le_of_lt (b := (k + 1) ^ 2)
  · nlinarith
  · exact Nat.lt_two_pow_self

private lemma cut_pos (k : ℕ) : 1 < cut k := by
  have := cut_ge k
  omega

private lemma cut_tendsto : Tendsto cut atTop atTop :=
  tendsto_atTop_mono (fun k => (cut_ge k).le.trans' (Nat.le_succ k)) tendsto_id

private lemma log_cut (k : ℕ) :
    Real.log (cut k : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 := by
  rw [cut, Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  norm_num

private lemma counts_nonneg (ε : ℝ) (N : ℕ) (x : Torus) : 0 ≤ counts ε N x := by
  apply Finset.sum_nonneg
  intro n hn
  by_cases hx : x ∈ event ε n <;> simp [obs, hx]

private lemma counts_mono_length (ε : ℝ) (x : Torus) : Monotone (fun N => counts ε N x) := by
  intro m n h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl h
  · intro j _ _
    by_cases hx : x ∈ event ε j <;> simp [obs, hx]

-- The variance bound makes the Chebyshev probabilities summable along the chosen subsequence.
private lemma a_e_subsequence {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure Torus),
      Tendsto (fun k => counts ε (cut k) x / scale (cut k)) atTop (𝓝 (2 * ε)) := by
  let D (j k : ℕ) : Set Torus :=
    {x | (1 / ((j : ℝ) + 1)) * scale (cut k) ≤
      |counts ε (cut k) x - expected ε (cut k)|}
  have log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have summable_bad (j : ℕ) : ∑' k, volume (D j k) ≠ ⊤ := by
    let δ : ℝ := 1 / ((j : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let K := 8 * constant ε * (1 + 1 / Real.log 2) ^ 3 / (δ ^ 2 * Real.log 2)
    have hs : Summable (fun k : ℕ => K * (1 / (((k + 1 : ℕ) : ℝ) ^ 2))) :=
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide))).mul_left _
    apply ne_top_of_le_ne_top hs.tsum_ofReal_lt_top.ne
    apply ENNReal.tsum_le_tsum
    intro k
    have hc := meas_ge_le_variance_div_sq (counts_memLp ε (cut k))
      (mul_pos hδ (scale_pos (cut_pos k)))
    rw [integral_counts] at hc
    refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
    let l := Real.log (cut k : ℝ)
    have hl : 0 < l := Real.log_pos (by exact_mod_cast cut_pos k)
    have hl₂ : Real.log 2 ≤ l := by
      change _ ≤ Real.log (cut k : ℝ)
      rw [log_cut]
      exact le_mul_of_one_le_left log2_pos.le (by
        have h : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
        nlinarith)
    have hW : W (cut k) ≤ (1 + 1 / Real.log 2) * l := by
      change 1 + l ≤ _
      have h : (1 : ℝ) ≤ l / Real.log 2 := (le_div_iff₀ log2_pos).2 (by simpa using hl₂)
      linarith [show (1 + 1 / Real.log 2) * l = l + l / Real.log 2 by ring]
    have hvar : Var[counts ε (cut k); (volume : Measure Torus)] ≤
        8 * constant ε * ((1 + 1 / Real.log 2) * l) ^ 3 :=
      (var_bound hε).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (W_nonneg _) hW _) (by positivity [constant_nonneg hε]))
    calc
      _ ≤ (8 * constant ε * ((1 + 1 / Real.log 2) * l) ^ 3) / (δ * l ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = K * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
        have he : l = ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 := log_cut k
        rw [he]
        dsimp [K]
        have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hk, log2_pos.ne', hδ.ne']
  have ha : ∀ᵐ x ∂(volume : Measure Torus), ∀ j : ℕ, ∀ᶠ k in atTop, x ∉ D j k :=
    ae_all_iff.2 (fun j => ae_eventually_notMem (summable_bad j))
  filter_upwards [ha] with x hx
  have hd : Tendsto
      (fun k => (counts ε (cut k) x - expected ε (cut k)) / scale (cut k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
    filter_upwards [hx j] with k hk
    have hscale := scale_pos (cut_pos k)
    change ¬ (1 / ((j : ℝ) + 1)) * scale (cut k) ≤
      |counts ε (cut k) x - expected ε (cut k)| at hk
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hscale]
    exact ((div_lt_iff₀ hscale).2 (lt_of_not_ge hk)).trans hj
  have h := hd.add ((expected_tendsto hε).comp cut_tendsto)
  simp only [zero_add] at h
  apply h.congr
  intro k
  change (_ - _) / scale (cut k) + _ / scale (cut k) = _
  ring

private lemma cut_ratio :
    Tendsto (fun k => scale (cut k) / scale (cut (k + 1))) atTop (𝓝 1) := by
  have ha : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (ha.const_div_atTop 1)
  simp only [sub_zero] at hb
  have hc := hb.pow 4
  simp only [one_pow] at hc
  apply hc.congr
  intro k
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [scale, log_cut, Nat.cast_add, Nat.cast_one]
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk, h₂]
  ring

-- Consecutive subsequence terms have asymptotically equal logarithmic scales.
private lemma interpolate {f : ℕ → ℝ} {a : ℝ} (hm : Monotone f) (hn : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun k => f (cut k) / scale (cut k)) atTop (𝓝 a)) :
    Tendsto (fun N => f N / scale N) atTop (𝓝 a) := by
  let j (N : ℕ) := Nat.findGreatest (fun k => cut k ≤ N) N
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (cut k)] with N hN
    exact Nat.le_findGreatest (by have := cut_ge k; omega) hN
  have lower : Tendsto (fun k => f (cut k) / scale (cut (k + 1))) atTop (𝓝 a) := by
    have hh := h.mul cut_ratio
    simp only [mul_one] at hh
    apply hh.congr
    intro k
    field_simp [(scale_pos (cut_pos k)).ne']
  have upper : Tendsto (fun k => f (cut (k + 1)) / scale (cut k)) atTop (𝓝 a) := by
    have hh := (h.comp (tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id)).div cut_ratio one_ne_zero
    simp only [div_one] at hh
    apply hh.congr
    intro k
    change (f (cut (k + 1)) / scale (cut (k + 1))) /
      (scale (cut k) / scale (cut (k + 1))) = _
    field_simp [(scale_pos (cut_pos (k + 1))).ne', (scale_pos (cut_pos k)).ne']
  have hb {N : ℕ} (hN : 2 ≤ N) : cut (j N) ≤ N ∧ N ≤ cut (j N + 1) := by
    refine ⟨Nat.findGreatest_spec (P := fun k => cut k ≤ N) (Nat.zero_le _)
      (by simpa [cut] using hN), ?_⟩
    by_cases hle : j N + 1 ≤ N
    · exact (lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k => cut k ≤ N)
        (Nat.lt_succ_self (j N)) hle)).le
    · have hp := cut_ge (j N + 1)
      omega
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower.comp hj) (upper.comp hj)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hp : 0 < scale N := scale_pos (by omega)
    have hlow := hm (hb hN).1
    have hden := scale_mono (by omega) (hb hN).2
    exact (div_le_div_of_nonneg_left (hn _) hp hden).trans
      (div_le_div_of_nonneg_right hlow hp.le)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hp : 0 < scale (cut (j N)) := scale_pos (cut_pos _)
    have hupper := hm (hb hN).2
    have hden := scale_mono (Nat.le_of_lt (cut_pos _)) (hb hN).1
    exact (div_le_div_of_nonneg_right hupper (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (hn _) hp hden)

private lemma a_e_fixed {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure Torus),
      Tendsto (fun N => counts ε N x / scale N) atTop (𝓝 (2 * ε)) := by
  filter_upwards [a_e_subsequence hε] with x hx
  exact interpolate (counts_mono_length ε x) (fun n => counts_nonneg ε n x) hx

private lemma counts_mono_error (N : ℕ) (x : Torus) : Monotone (fun ε => counts ε N x) := by
  intro ε η he
  apply Finset.sum_le_sum
  intro n hn
  have hsub : event ε n ⊆ event η n := by
    intro y hy
    change 2 * ‖(n • y).1‖ * (2 * ‖(n • y).2‖) < 4 * η / n
    exact (show 2 * ‖(n • y).1‖ * (2 * ‖(n • y).2‖) < 4 * ε / n from hy).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity))
  by_cases hx : x ∈ event ε n
  · simp [obs, hx, hsub hx]
  · simp only [obs, indicator_of_notMem hx]
    by_cases h : x ∈ event η n <;> simp [h]

-- On the common full-measure set for rational thresholds, monotonicity gives all real thresholds.
private lemma a_e_all :
    ∀ᵐ x ∂(volume : Measure Torus), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => counts ε N x / scale N) atTop (𝓝 (2 * ε)) := by
  have ha : ∀ᵐ x ∂(volume : Measure Torus), ∀ q : ℚ, 0 < (q : ℝ) →
      Tendsto (fun N => counts (q : ℝ) N x / scale N) atTop (𝓝 (2 * (q : ℝ))) := by
    apply ae_all_iff.2
    intro q
    by_cases hq : 0 < (q : ℝ)
    · exact (a_e_fixed hq).mono (fun x hx _ => hx)
    · exact ae_of_all _ (fun x h => (hq h).elim)
  filter_upwards [ha] with x hx
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show max 0 (ε - r / 4) < ε from
    max_lt hε (by linarith))
  obtain ⟨s, hs₁, hs₂⟩ := exists_rat_btwn (show ε < ε + r / 4 by linarith)
  have hlo := Metric.tendsto_nhds.1 (hx q ((le_max_left _ _).trans_lt hq₁)) (r / 2) (by positivity)
  have hhi := Metric.tendsto_nhds.1 (hx s (hε.trans hs₁)) (r / 2) (by positivity)
  filter_upwards [hlo, hhi] with N h₁ h₂
  rw [Real.dist_eq, abs_lt] at h₁ h₂ ⊢
  have hb₁ := div_le_div_of_nonneg_right (counts_mono_error N x hq₂.le) (sq_nonneg (Real.log (N : ℝ)))
  have hb₂ := div_le_div_of_nonneg_right (counts_mono_error N x hs₁.le) (sq_nonneg (Real.log (N : ℝ)))
  have hq₀ := (le_max_right 0 (ε - r / 4)).trans_lt hq₁
  change _ / scale N ≤ _ / scale N at hb₁ hb₂
  exact ⟨by linarith [h₁.1], by linarith [h₂.2]⟩

private lemma counts_wrap (p : ℝ × ℝ) (ε : ℝ) (N : ℕ) :
    (approximationCount p ε N : ℝ) = counts ε N (wrap p) := by
  classical
  have he (n : ℕ) : errorProd p n < ε / n ↔ wrap p ∈ event ε n := by
    change errorProd p n < ε / n ↔
      2 * ‖(n • wrap p).1‖ * (2 * ‖(n • wrap p).2‖) < 4 * ε / n
    rw [wrap_error]
    rw [mul_div_assoc]
    constructor <;> intro h <;> nlinarith only [h]
  unfold approximationCount counts
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : errorProd p n < ε / n
  · simp [obs, h, (he n).mp h]
  · simp [obs, h, mt (he n).mpr h]

private lemma counting_law :
    ∀ᵐ p ∂(volume.restrict unitSquare), ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun N : ℕ => (approximationCount p ε N : ℝ) / (2 * ε * (Real.log N) ^ 2))
        atTop (𝓝 1) := by
  filter_upwards [wrap_preserving.quasiMeasurePreserving.ae a_e_all] with p hp
  intro ε hε
  have hne : 2 * ε ≠ 0 := by positivity
  have h := (hp ε hε).div_const (2 * ε)
  rw [div_self hne] at h
  apply h.congr
  intro N
  rw [counts_wrap, div_div, mul_comm (scale N)]
  rfl
end OMA.S_mo_393198

open OMA.S_mo_393198

theorem OMA.solution : type_of% @OMA.S_mo_393198.main :=
  ⟨single_trial, counting_law⟩
