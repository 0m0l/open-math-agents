import OMAStatements.S_mo_330529

-- Adapted from #170262 and the distributional argument at MathOverflow 330529.
-- Center in one coordinate, then use the same one-dimensional lemma for both.

open Set MeasureTheory Filter Function
open scoped Topology ContDiff

namespace OMA.S_mo_330529

private def Test (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo a b

private theorem Test.compact {a b : ℝ} {f : ℝ → ℝ} (hf : Test a b f) :
    HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (hf.2.trans Ioo_subset_Icc_self)

private theorem Test.integrable {a b : ℝ} {f : ℝ → ℝ} (hf : Test a b f)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : Integrable f μ :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.compact

private theorem Test.integral_volume {a b : ℝ} {f : ℝ → ℝ} (hf : Test a b f) :
    (∫ x, f x ∂intervalMeasure a b) = ∫ x, f x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact notMem_support.mp (fun hs => hx (hf.2 (subset_tsupport _ hs)))

private theorem Test.sub_mul {a b : ℝ} {f g : ℝ → ℝ} (hf : Test a b f) (hg : Test a b g)
    (c : ℝ) : Test a b (fun x => f x - c * g x) := by
  exact ⟨hf.1.sub (contDiff_const.mul hg.1),
    (tsupport_sub f (fun x => c * g x)).trans
      (union_subset hf.2 (tsupport_mul_subset_right.trans hg.2))⟩

private theorem normalized_test {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, Test a b f ∧ (∫ x, f x ∂intervalMeasure a b) = 1 := by
  let B : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hf : Test a b (B.normed volume) := by
    refine ⟨B.contDiff_normed, ?_⟩
    rw [B.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -( (b - a) / 4 ) ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 4 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨_, hf, hf.integral_volume.trans B.integral_normed⟩

private theorem test_primitive {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Test a b f)
    (hzero : (∫ x, f x ∂intervalMeasure a b) = 0) :
    ∃ F : ℝ → ℝ, Test a b F ∧ ∀ x, HasDerivAt F (f x) x := by
  let F := fun x => ∫ y in a..x, f y
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hf.1.continuous.intervalIntegrable _ _) hf.1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.1.continuous.continuousAt
  have hsmooth : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr
      ⟨fun x => (hd x).differentiableAt, (funext fun x => (hd x).deriv) ▸ hf.1⟩
  let S := tsupport f ∪ {(a + b) / 2}
  have hS : IsCompact S := hf.compact.union isCompact_singleton
  have hSne : S.Nonempty := ⟨_, Or.inr rfl⟩
  have hSS : S ⊆ Ioo a b := union_subset hf.2 (by simp; constructor <;> linarith)
  obtain ⟨s, hs, hmin⟩ := hS.exists_isLeast hSne
  obtain ⟨t, ht, hmax⟩ := hS.exists_isGreatest hSne
  have has := (hSS hs).1
  have htb := (hSS ht).2
  have hsupp : tsupport F ⊆ Icc s t := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra! hx'
    rcases lt_or_ge x s with hxs | hsx
    · apply hx
      dsimp [F]
      calc
        (∫ y in a..x, f y) = ∫ _y in a..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          have hys : y < s := hy.2.trans_lt (max_lt has hxs)
          exact notMem_support.mp fun h => hys.not_ge (hmin (Or.inl (subset_tsupport _ h)))
        _ = 0 := by simp
    · have htx : t < x := lt_of_not_ge (fun h => hx' ⟨hsx, h⟩)
      apply hx
      dsimp [F]
      rw [intervalIntegral.integral_eq_integral_of_support_subset]
      · rw [← hf.integral_volume, hzero]
      · intro y hy
        have hy' := subset_tsupport f hy
        exact ⟨(hf.2 hy').1, (hmax (Or.inl hy')).trans htx.le⟩
  exact ⟨F, ⟨hsmooth, hsupp.trans (fun _ h => ⟨has.trans_le h.1, h.2.trans_lt htb⟩)⟩, hd⟩

private theorem product_test_support {a b : ℝ} {F G : ℝ → ℝ} (hF : Test a b F) (hG : Test a b G) :
    HasCompactSupport (fun z : ℝ × ℝ => F z.1 * G z.2) ∧
    tsupport (fun z : ℝ × ℝ => F z.1 * G z.2) ⊆ Ioo a b ×ˢ Ioo a b := by
  have h : tsupport (fun z : ℝ × ℝ => F z.1 * G z.2) ⊆ tsupport F ×ˢ tsupport G := by
    apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
    intro z hz
    have hh : F z.1 * G z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hh), subset_tsupport _ (right_ne_zero_of_mul hh)⟩
  exact ⟨(hF.compact.prod hG.compact).of_isClosed_subset isClosed_closure h,
    h.trans (Set.prod_mono hF.2 hG.2)⟩

private theorem test_orthogonal {a b : ℝ} (hab : a < b) (g : ℝ × ℝ → ℝ)
    (h : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ioo a b →
      (∫ z, g z * mixedPartial φ z ∂((intervalMeasure a b).prod (intervalMeasure a b))) = 0)
    {u v : ℝ → ℝ} (hu : Test a b u) (hv : Test a b v)
    (hu0 : (∫ x, u x ∂intervalMeasure a b) = 0)
    (hv0 : (∫ x, v x ∂intervalMeasure a b) = 0) :
    (∫ z, g z * (u z.1 * v z.2) ∂((intervalMeasure a b).prod (intervalMeasure a b))) = 0 := by
  obtain ⟨F, hF, dF⟩ := test_primitive hab hu hu0
  obtain ⟨G, hG, dG⟩ := test_primitive hab hv hv0
  let φ : ℝ × ℝ → ℝ := fun z => F z.1 * G z.2
  have hsmooth : ContDiff ℝ ∞ φ :=
    (hF.1.comp contDiff_fst).mul (hG.1.comp contDiff_snd)
  obtain ⟨hc, hs⟩ := product_test_support hF hG
  have he (z : ℝ × ℝ) : mixedPartial φ z = u z.1 * v z.2 := by
    unfold mixedPartial
    have hy (x : ℝ) : deriv (fun y => φ (x, y)) z.2 = F x * v z.2 :=
      ((dG z.2).const_mul (F x)).deriv
    simp_rw [hy]
    exact ((dF z.1).mul_const (v z.2)).deriv
  simpa only [he] using h φ hsmooth hc hs

private theorem Test.mul_integrable {a b : ℝ} {t : ℝ → ℝ} (ht : Test a b t)
    {X : Type*} [MeasurableSpace X] {m : Measure X} {e : X → ℝ} (he : Measurable e)
    {f : X → ℝ} (hf : Integrable f m) : Integrable (fun x => t (e x) * f x) m := by
  obtain ⟨C, hC⟩ := ht.compact.exists_bound_of_continuous ht.1.continuous
  exact hf.bdd_mul (ht.1.continuous.measurable.comp he).aestronglyMeasurable
    (Eventually.of_forall fun x => hC (e x))

private theorem Test.mul_integrable_self {a b : ℝ} {t f : ℝ → ℝ} (ht : Test a b t)
    {m : Measure ℝ} (hf : Integrable f m) : Integrable (fun x => t x * f x) m :=
  ht.mul_integrable (e := id) measurable_id hf

private instance intervalMeasureFinite (a b : ℝ) : IsFiniteMeasure (intervalMeasure a b) := by
  unfold intervalMeasure
  infer_instance

private theorem test_zero_of_integrals {a b : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (intervalMeasure a b))
    (h : ∀ t, Test a b t → (∫ x, t x * f x ∂intervalMeasure a b) = 0) :
    ∀ᵐ x ∂intervalMeasure a b, f x = 0 := by
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrable.locallyIntegrableOn (Ioo a b))
    (fun t ht _ hs => by simpa only [smul_eq_mul] using h t ⟨ht, hs⟩)
  filter_upwards [hae, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx hmem
  exact hx hmem

private theorem const_of_zero_mean_tests {a b : ℝ} {ρ f : ℝ → ℝ}
    (hρ : Test a b ρ) (hρ1 : (∫ x, ρ x ∂intervalMeasure a b) = 1)
    (hf : Integrable f (intervalMeasure a b))
    (h : ∀ t, Test a b t → (∫ x, t x ∂intervalMeasure a b) = 0 →
      (∫ x, t x * f x ∂intervalMeasure a b) = 0) :
    ∀ᵐ x ∂intervalMeasure a b, f x = ∫ y, ρ y * f y ∂intervalMeasure a b := by
  let m := intervalMeasure a b
  change Integrable f m at hf
  let c := ∫ y, ρ y * f y ∂m
  have h0 : ∀ᵐ x ∂m, f x - c = 0 := by
    apply test_zero_of_integrals (hf.sub (integrable_const c))
    intro t ht
    let d := ∫ y, t y ∂m
    have hρi := hρ.integrable m
    have hti := ht.integrable m
    have hz : (∫ x, (t x - d * ρ x) ∂m) = 0 := by
      rw [integral_sub hti (hρi.const_mul d), integral_const_mul, hρ1, mul_one, sub_self]
    have hh := h _ (ht.sub_mul hρ d) hz
    have htr := ht.mul_integrable_self hf
    simp_rw [sub_mul, mul_assoc] at hh
    rw [integral_sub htr ((hρ.mul_integrable_self hf).const_mul d), integral_const_mul] at hh
    change (∫ x, t x * (f x - c) ∂m) = 0
    simp_rw [mul_sub]
    rw [integral_sub htr (hti.mul_const c), integral_mul_const]
    exact hh
  exact h0.mono fun x hx => sub_eq_zero.mp hx

private theorem separate_test_integrals {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ((intervalMeasure a b).prod (intervalMeasure a b)))
    {u v : ℝ → ℝ} (hu : Test a b u) (hv : Test a b v) :
    (∫ x, u x * (∫ y, v y * f (x, y) ∂intervalMeasure a b) ∂intervalMeasure a b) =
      ∫ y, v y * (∫ x, u x * f (x, y) ∂intervalMeasure a b) ∂intervalMeasure a b := by
  have hF := hu.mul_integrable measurable_fst (hv.mul_integrable measurable_snd hf)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hF]
  simp_rw [mul_left_comm (u _) (v _)]

-- Restrict the dense family to tests of integral zero. This ensures that a single
-- set of full measure works for all such tests before invoking the 1D lemma.
private theorem fiber_const {a b : ℝ} {f : ℝ × ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ : Test a b ρ) (hρ1 : (∫ x, ρ x ∂intervalMeasure a b) = 1)
    (hf : Integrable f ((intervalMeasure a b).prod (intervalMeasure a b)))
    (h : ∀ t, Test a b t → (∫ y, t y ∂intervalMeasure a b) = 0 → ∀ᵐ x ∂intervalMeasure a b,
      (∫ y, t y * f (x, y) ∂intervalMeasure a b) = 0) :
    ∀ᵐ z ∂(intervalMeasure a b).prod (intervalMeasure a b),
      f z = ∫ y, ρ y * f (z.1, y) ∂intervalMeasure a b := by
  let m := intervalMeasure a b
  let p := fun x => ∫ y, ρ y * f (x, y) ∂m
  let K := Set.Icc a b
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let restr (t : ℝ → ℝ) (ht : Test a b t) : C(K, ℝ) :=
    ⟨t ∘ Subtype.val, ht.1.continuous.comp continuous_subtype_val⟩
  let S : Set C(K, ℝ) := {v | ∃ (t : ℝ → ℝ) (ht : Test a b t), (∫ y, t y ∂m) = 0 ∧ restr t ht = v}
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense S
  have : Countable D := hDc.to_subtype
  have hD (d : D) : ∃ (t : ℝ → ℝ) (ht : Test a b t), (∫ y, t y ∂m) = 0 ∧ restr t ht = d.val.val := d.val.property
  choose u hu hz heq using hD
  have he : ∀ᵐ x ∂m, ∀ d : D, (∫ y, u d y * f (x, y) ∂m) = 0 :=
    ae_all_iff.mpr fun d => h (u d) (hu d) (hz d)
  have hs : ∀ᵐ x ∂m, ∀ᵐ y ∂m, f (x, y) = p x := by
    filter_upwards [hf.prod_right_ae, he] with x hfx hx
    apply const_of_zero_mean_tests hρ hρ1 hfx
    intro t ht ht0
    let J := ∫ y, t y * f (x, y) ∂m
    let C := ∫ y, ‖f (x, y)‖ ∂m
    have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
    by_contra hn
    have hJ : 0 < ‖J‖ := norm_pos_iff.mpr hn
    let ε := ‖J‖ / (C + 1)
    have hε : 0 < ε := div_pos hJ (by linarith)
    let tS : S := ⟨restr t ht, ⟨t, ht, ht0, rfl⟩⟩
    obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hDd tS) ε hε
    let dD : D := ⟨d, hd⟩
    have hj : (∫ y, (t y - u dD y) * f (x, y) ∂m) = J := by
      simp_rw [sub_mul]
      rw [integral_sub (ht.mul_integrable_self hfx)
        ((hu dD).mul_integrable_self hfx), hx dD, sub_zero]
    have hb : ‖(∫ y, (t y - u dD y) * f (x, y) ∂m)‖ ≤
        ∫ y, ε * ‖f (x, y)‖ ∂m := by
      apply norm_integral_le_of_norm_le (hfx.norm.const_mul ε)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      let yK : K := ⟨y, Ioo_subset_Icc_self hy⟩
      have hpoint := ContinuousMap.dist_apply_le_dist
        (f := restr t ht) (g := restr (u dD) (hu dD)) yK
      have hsmall : dist (restr t ht) (restr (u dD) (hu dD)) < ε := by
        rw [heq dD]
        exact hdist
      change dist (t y) (u dD y) ≤ _ at hpoint
      rw [dist_eq_norm] at hpoint
      exact hpoint.trans hsmall.le
    rw [hj, integral_const_mul] at hb
    have hlt : ε * C < ‖J‖ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C + 1)]
      exact mul_lt_mul_of_pos_left (by linarith : C < C + 1) hJ
    exact hlt.not_ge hb
  -- Use a measurable representative to pass from iterated a.e. to product a.e.
  have hp : Integrable p m := (hρ.mul_integrable measurable_snd hf).integral_prod_left
  let r := fun z : ℝ × ℝ => f z - p z.1
  have hr : AEMeasurable r (m.prod m) := (hf.sub (hp.comp_fst m)).aemeasurable
  have h0 : ∀ᵐ z ∂m.prod m, hr.mk r z = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hr.measurable_mk measurable_const)).2
    filter_upwards [hs, Measure.ae_ae_of_ae_prod hr.ae_eq_mk] with x h₁ h₂
    filter_upwards [h₁, h₂] with y hy he
    exact he.symm.trans (sub_eq_zero.mpr hy)
  filter_upwards [h0, hr.ae_eq_mk] with z hz he
  exact sub_eq_zero.mp (he.trans hz)

end OMA.S_mo_330529

open OMA.S_mo_330529

theorem OMA.solution : type_of% @OMA.S_mo_330529.main := by
  intro a b hab g hg h
  let m := intervalMeasure a b
  obtain ⟨ρ, hρ, hρ1⟩ := normalized_test hab
  let q := fun y => ∫ x, ρ x * g (x, y) ∂m
  let f := fun z : ℝ × ℝ => g z - q z.2
  have hq : Integrable q m := (hρ.mul_integrable measurable_fst hg).integral_prod_right
  have hf : Integrable f (m.prod m) := hg.sub (hq.comp_snd m)
  refine ⟨fun x => ∫ y, ρ y * f (x, y) ∂m, q, 1, 1, 0, ?_⟩
  simp only [one_mul, add_zero, ← sub_eq_iff_eq_add]
  apply fiber_const hρ hρ1 hf
  intro v hv hv0
  let k := fun x => ∫ y, v y * g (x, y) ∂m
  have hki : Integrable k m := (hv.mul_integrable measurable_snd hg).integral_prod_left
  have hk : ∀ᵐ x ∂m, k x = ∫ y, v y * q y ∂m := by
    rw [← separate_test_integrals hg hρ hv]
    apply const_of_zero_mean_tests hρ hρ1 hki
    intro u hu hu0
    have h0 := test_orthogonal hab g h hu hv hu0 hv0
    have he : (fun z : ℝ × ℝ => g z * (u z.1 * v z.2)) =
        fun z => u z.1 * (v z.2 * g z) := by funext z; ring
    rw [he, integral_prod _ (hu.mul_integrable measurable_fst
      (hv.mul_integrable measurable_snd hg))] at h0
    simpa only [integral_const_mul] using h0
  filter_upwards [hg.prod_right_ae, hk] with x hgi hx
  simp_rw [f, mul_sub]
  rw [integral_sub (hv.mul_integrable_self hgi) (hv.mul_integrable_self hq)]
  exact sub_eq_zero.mpr hx
