import OMAStatements.S_mo_433768

open MeasureTheory Filter Set
open scoped BigOperators Topology BoundedContinuousFunction

namespace OMA.Mo433768
open S_mo_433768

noncomputable section

abbrev B (d : ℕ) := Space d →ᵇ ℝ
abbrev J (d k : ℕ) := PartialIndex d k → B d

private theorem index_le {d k} (i : PartialIndex d k) : (i.1 : ℕ) ≤ k :=
  Nat.le_of_lt_succ i.1.isLt

private theorem cont_partial {d k : ℕ} {f : Space d → ℝ} (hf : ContDiff ℝ k f)
    (i : PartialIndex d k) : Continuous (partialDerivative i f) :=
  (hf.continuous_iteratedFDeriv (by exact_mod_cast index_le i)).eval continuous_const

private theorem support_partial {d k} {f : Space d → ℝ} (hf : HasCompactSupport f)
    (i : PartialIndex d k) : HasCompactSupport (partialDerivative i f) := by
  apply hf.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) (i.1 : ℕ)
  contrapose! hx
  simp [partialDerivative, Function.notMem_support.mp hx]

private def smooth (d k : ℕ) : Submodule ℝ (Space d → ℝ) where
  carrier := {f | ContDiff ℝ k f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' a _ hf := ⟨hf.1.const_smul a, hf.2.smul_left⟩

private theorem smooth_spec {d k} (f : smooth d k) :
    ContDiff ℝ k f.val ∧ HasCompactSupport f.val := f.property

private def compactJet {d k} (f : smooth d k) (i : PartialIndex d k) :
    CompactlySupportedContinuousMap (Space d) ℝ :=
  ⟨⟨partialDerivative i f.val, cont_partial (smooth_spec f).1 i⟩, support_partial (smooth_spec f).2 i⟩

private def jets {d k} : smooth d k →ₗ[ℝ] J d k where
  toFun f i := (compactJet f i).toBoundedContinuousFunction
  map_add' f g := by
    ext i x
    change partialDerivative i (f.val + g.val) x = _
    unfold partialDerivative
    rw [iteratedFDeriv_add_apply
      ((smooth_spec f).1.contDiffAt.of_le (by exact_mod_cast index_le i))
      ((smooth_spec g).1.contDiffAt.of_le (by exact_mod_cast index_le i))]
    rfl
  map_smul' a f := by
    ext i x
    change partialDerivative i (a • f.val) x = _
    unfold partialDerivative
    rw [iteratedFDeriv_const_smul_apply (a := a)
      ((smooth_spec f).1.contDiffAt.of_le (by exact_mod_cast index_le i))]
    rfl

private theorem jet_bound {d k} (f : smooth d k) (i : PartialIndex d k) (x : Space d) :
    |partialDerivative i f.val x| ≤ ‖jets f‖ := by
  exact (BoundedContinuousFunction.norm_le (f := jets f i) (norm_nonneg (jets f))).mp
    (norm_le_pi_norm (jets f) i) x

private def toTest {d k} (f : smooth d k) : Test d k :=
  ⟨f.val, (smooth_spec f).1, ‖jets f‖, norm_nonneg _, jet_bound f⟩

private theorem testNorm_le {d k} (f : Test d k) {C : ℝ} (h : ∀ (i : PartialIndex d k) x,
    |partialDerivative i f.val x| ≤ C) : testNorm f ≤ C := by
  apply csSup_le
  · exact ⟨_, ⟨⟨0, Fin.elim0⟩, 0, rfl⟩⟩
  · rintro _ ⟨i, x, rfl⟩
    exact h i x

private theorem testNorm_nonneg {d k} (f : Test d k) : 0 ≤ testNorm f := by
  obtain ⟨M, _, hb⟩ := f.property.2
  have hne : BddAbove {y : ℝ | ∃ (i : PartialIndex d k) (x : Space d), y = |partialDerivative i f.val x|} :=
    ⟨M, by rintro _ ⟨i, x, rfl⟩; exact hb i x⟩
  exact le_trans (abs_nonneg _) (le_csSup hne ⟨⟨0, Fin.elim0⟩, 0, rfl⟩)

private theorem compact_norm {d k} (f : smooth d k) : testNorm (toTest f) ≤ ‖jets f‖ :=
  testNorm_le _ (jet_bound f)

private theorem extend_along {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : V →ₗ[ℝ] E) (l : V →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ v, ‖l v‖ ≤ C * ‖T v‖) :
    ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ C ∧ ∀ v, L (T v) = l v := by
  obtain ⟨S, hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (v : V) : l (S (T.rangeRestrict v)) = l v := by
    have hz : T (S (T.rangeRestrict v)) = T v := congrArg Subtype.val (LinearMap.congr_fun hS (T.rangeRestrict v))
    have hb := bound (S (T.rangeRestrict v) - v)
    rwa [map_sub, map_sub, hz, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
  let l' : T.range →L[ℝ] ℝ := (l.comp S).mkContinuous C (by
    intro w
    have hw : T (S w) = w.val := congrArg Subtype.val (LinearMap.congr_fun hS w)
    simpa [hw] using bound (S w))
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq T.range l'
  exact ⟨L, hn ▸ (show ‖l'‖ ≤ C from LinearMap.mkContinuous_norm_le _ hC _),
    fun v => (hL (T.rangeRestrict v)).trans (he v)⟩

private theorem int_bounded {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] (f : B d) :
    Integrable f μ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => f.norm_coe_le_norm x))

private def intMap {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] : B d →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (int_bounded μ f) (int_bounded μ g)
  map_smul' a f := integral_smul a (f : Space d → ℝ)

private def repMap {d k} (p q : PartialIndex d k → Measure (Space d))
    [∀ i, IsFiniteMeasure (p i)] [∀ i, IsFiniteMeasure (q i)] : J d k →ₗ[ℝ] ℝ :=
  ∑ i, (intMap (p i) - intMap (q i)).comp (LinearMap.proj i)

private theorem repMap_eval {d k} (p q : PartialIndex d k → Measure (Space d))
    [∀ i, IsFiniteMeasure (p i)] [∀ i, IsFiniteMeasure (q i)] (z : J d k) :
    repMap p q z = ∑ i, ((∫ x, z i x ∂(p i)) - ∫ x, z i x ∂(q i)) := by
  simp [repMap, intMap]

private theorem repMap_bound {d k} (p q : PartialIndex d k → Measure (Space d))
    [∀ i, IsFiniteMeasure (p i)] [∀ i, IsFiniteMeasure (q i)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖repMap p q z‖ ≤ C * ‖z‖ := by
  let c := fun i => (p i).real univ + (q i).real univ
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun _ _ => by dsimp [c]; positivity), fun z => ?_⟩
  rw [repMap_eval, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans ?_)
  rw [add_mul]
  have hz x : ‖z i x‖ ≤ ‖z‖ := ((z i).norm_coe_le_norm x).trans (norm_le_pi_norm z i)
  simp_rw [mul_comm (_ : ℝ) ‖z‖]
  exact add_le_add (norm_integral_le_of_norm_le_const (Eventually.of_forall hz))
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hz))

private theorem represented_compact {d k} {σ : Test d k → ℝ} (h : HasRepresentation σ) :
    ∃ L : J d k →ₗ[ℝ] ℝ, (∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖L z‖ ≤ C * ‖z‖) ∧
      ∀ f : smooth d k, L (jets f) = σ (toTest f) := by
  obtain ⟨p, q, hf, he⟩ := h
  let (i : PartialIndex d k) : IsFiniteMeasure (p i) := (hf i).1
  let (i : PartialIndex d k) : IsFiniteMeasure (q i) := (hf i).2
  exact ⟨repMap p q, repMap_bound p q, fun f => (repMap_eval p q (jets f)).trans (he (toTest f)).symm⟩

private def err (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

private theorem err_lim : Tendsto err atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem approx_lim {d k} {ρ : Test d k → ℝ} {σ : ℕ → Test d k → ℝ}
    (h : ∀ n f, |σ n f - ρ f| ≤ err n * testNorm f) (f : Test d k) :
    Tendsto (fun n => σ n f) atTop (𝓝 (ρ f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (h · f)
  simpa using err_lim.mul_const (testNorm f)

private theorem extend_compact {d k} (ρ : Test d k → ℝ)
    (σ : ℕ → Test d k → ℝ) (hr : ∀ n, HasRepresentation (σ n))
    (ha : ∀ n f, |σ n f - ρ f| ≤ err n * testNorm f) :
    ∃ L : J d k →L[ℝ] ℝ, ∀ f : smooth d k, L (jets f) = ρ (toTest f) := by
  choose L hb he using fun n => represented_compact (hr n)
  have ht (f : smooth d k) : Tendsto (fun n => L n (jets f)) atTop (𝓝 (ρ (toTest f))) := by
    simpa only [he] using approx_lim ha (toTest f)
  let l : smooth d k →ₗ[ℝ] ℝ :=
    { toFun := fun f => ρ (toTest f)
      map_add' := fun f g => tendsto_nhds_unique
        (by simpa only [map_add] using ht (f + g)) ((ht f).add (ht g))
      map_smul' := fun a f => tendsto_nhds_unique
        (by simpa only [map_smul, RingHom.id_apply] using ht (a • f)) (tendsto_const_nhds.smul (ht f)) }
  obtain ⟨C, hC, hbound⟩ := hb 0
  have hh (f : smooth d k) : ‖l f‖ ≤ (C + err 0) * ‖jets f‖ := by
    have hd : ‖L 0 (jets f) - l f‖ ≤ err 0 * testNorm (toTest f) := by
      simpa only [Real.norm_eq_abs, he, l, LinearMap.coe_mk, AddHom.coe_mk] using ha 0 (toTest f)
    have hdiff := hd.trans (mul_le_mul_of_nonneg_left (compact_norm f) (err_pos 0).le)
    calc
      ‖l f‖ = ‖L 0 (jets f) - (L 0 (jets f) - l f)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖L 0 (jets f)‖ + ‖L 0 (jets f) - l f‖ := norm_sub_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add (hbound _) hdiff
  obtain ⟨L', _, hL'⟩ := extend_along jets l _ (add_nonneg hC (err_pos 0).le) hh
  exact ⟨L', hL'⟩

private theorem signed_parts {d : ℕ} (L : B d →L[ℝ] ℝ) :
    ∃ P N : B d →L[ℝ] ℝ, (∀ g, (∀ x, 0 ≤ g x) → 0 ≤ P g) ∧
      (∀ g, (∀ x, 0 ≤ g x) → 0 ≤ N g) ∧ ∀ g, L g = P g - N g := by
  let c : ℝ →ₗ[ℝ] B d := LinearMap.smulRight LinearMap.id (1 : B d)
  let A : B d × ℝ →ₗ[ℝ] B d := LinearMap.fst ℝ _ _
  let D : B d × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
  let T := (A + c.comp D).prod (-A + c.comp D)
  let l := L.toLinearMap.comp A + ‖L‖ • D
  have hc (t : ℝ) (x : Space d) : c t x = t := by simp [c]
  have hT (g : B d) (t : ℝ) : T (g,t) = (g + c t, -g + c t) := rfl
  have hl (g : B d) (t : ℝ) : l (g,t) = L g + ‖L‖ * t := rfl
  obtain ⟨F, hF, he⟩ := extend_along T l ‖L‖ (norm_nonneg L) (by
    rintro ⟨g,t⟩
    rw [hl, hT]
    have hb (x : Space d) : |g x| + |t| ≤ ‖(g + c t, -g + c t)‖ := by
      have h₁ := (g + c t).norm_coe_le_norm x
      have h₂ := (-g + c t).norm_coe_le_norm x
      have h₁' := h₁.trans (le_max_left _ ‖-g + c t‖)
      have h₂' := h₂.trans (le_max_right ‖g + c t‖ _)
      simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.neg_apply,
        hc, Real.norm_eq_abs] at h₁' h₂'
      rw [Prod.norm_def]
      obtain hg | hg := le_total 0 (g x) <;> obtain ht | ht := le_total 0 t
      · rw [abs_of_nonneg hg, abs_of_nonneg ht]
        exact (le_abs_self _).trans h₁'
      · rw [abs_of_nonneg hg, abs_of_nonpos ht]
        linarith [(neg_le_abs _).trans h₂']
      · rw [abs_of_nonpos hg, abs_of_nonneg ht]
        linarith [(le_abs_self _).trans h₂']
      · rw [abs_of_nonpos hg, abs_of_nonpos ht]
        linarith [(neg_le_abs _).trans h₁']
    have hnorm : ‖g‖ + |t| ≤ ‖(g + c t, -g + c t)‖ := by
      have h0 := hb 0
      have hC : 0 ≤ ‖(g + c t, -g + c t)‖ - |t| := by linarith [abs_nonneg (g 0)]
      have hh := (BoundedContinuousFunction.norm_le hC).mpr
        (fun x => by rw [Real.norm_eq_abs]; linarith [hb x])
      linarith
    calc
      ‖L g + ‖L‖ * t‖ ≤ ‖L g‖ + ‖‖L‖ * t‖ := norm_add_le _ _
      _ ≤ ‖L‖ * (‖g‖ + |t|) := by
        rw [mul_add, norm_mul, Real.norm_of_nonneg (norm_nonneg L)]
        exact add_le_add (L.le_opNorm g) (le_refl _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg L))
  have hone : F (1,1) = ‖L‖ := by
    simpa [hT, hl, c] using he (0,1)
  have hpos (z : B d × B d) (hz₁ : ∀ x, 0 ≤ z.1 x) (hz₂ : ∀ x, 0 ≤ z.2 x) :
      0 ≤ F z := by
    let r := ‖z‖
    have hr : 0 ≤ r := norm_nonneg z
    have hnorm : ‖r • (1,1) - z‖ ≤ r := by
      rw [Prod.norm_def, max_le_iff]
      constructor
      · apply (BoundedContinuousFunction.norm_le hr).mpr
        intro x
        change |r * 1 - z.1 x| ≤ r
        rw [mul_one]
        have h := (z.1.norm_coe_le_norm x).trans (le_max_left _ ‖z.2‖)
        rw [Real.norm_eq_abs, abs_of_nonneg (hz₁ x)] at h
        change _ ≤ r at h
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hz₁ x]
      · apply (BoundedContinuousFunction.norm_le hr).mpr
        intro x
        change |r * 1 - z.2 x| ≤ r
        rw [mul_one]
        have h := (z.2.norm_coe_le_norm x).trans (le_max_right ‖z.1‖ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (hz₂ x)] at h
        change _ ≤ r at h
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hz₂ x]
    have h := F.le_opNorm (r • (1,1) - z)
    rw [map_sub, map_smul, hone, smul_eq_mul] at h
    have hb : ‖F‖ * ‖r • (1,1) - z‖ ≤ ‖L‖ * r :=
      mul_le_mul hF hnorm (norm_nonneg _) (norm_nonneg L)
    rw [Real.norm_eq_abs] at h
    have hh := (le_abs_self _).trans (h.trans hb)
    linarith
  refine ⟨F.comp (ContinuousLinearMap.inl ℝ (B d) (B d)),
    F.comp (ContinuousLinearMap.inr ℝ (B d) (B d)),
    fun g hg => hpos (g,0) hg (by simp), fun g hg => hpos (0,g) (by simp) hg, fun g => ?_⟩
  have h : F (g,-g) = L g := by simpa [hT, hl] using he (g,0)
  rw [← h]
  change F (g,-g) = F (g,0) - F (0,g)
  rw [← map_sub]
  simp [Prod.sub_def]

private theorem positive_riesz {d : ℕ} (L : B d →L[ℝ] ℝ)
    (hL : ∀ g, (∀ x, 0 ≤ g x) → 0 ≤ L g) :
    ∃ μ : Measure (Space d), IsFiniteMeasure μ ∧ ∀ g : CompactlySupportedContinuousMap (Space d) ℝ,
      L g.toBoundedContinuousFunction = ∫ x, g x ∂μ := by
  let Λ : CompactlySupportedContinuousMap (Space d) ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g => L g.toBoundedContinuousFunction
      map_add' := fun g h => L.map_add g.toBoundedContinuousFunction h.toBoundedContinuousFunction
      map_smul' := fun a g => L.map_smul a g.toBoundedContinuousFunction
      monotone' := by
        intro f g h
        apply sub_nonneg.mp
        rw [← map_sub]
        exact hL _ (fun x => sub_nonneg.mpr (h x)) }
  let μ := RealRMK.rieszMeasure Λ
  refine ⟨μ, ⟨?_⟩, fun g => (RealRMK.integral_rieszMeasure Λ g).symm⟩
  have hball (n : ℕ) : μ (Metric.closedBall 0 (n : ℝ)) ≤ ENNReal.ofReal ‖L‖ := by
    let b : ContDiffBump (0 : Space d) :=
      ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
    let g : CompactlySupportedContinuousMap (Space d) ℝ :=
      ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (f := g) (fun _ => b.nonneg)
      (isCompact_closedBall _ _) (fun x hx => b.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (by dsimp [b]; linarith) hx))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hg : ‖g.toBoundedContinuousFunction‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr (fun x => by
        change |b x| ≤ 1
        rw [abs_of_nonneg b.nonneg]
        exact b.le_one)
    change L g.toBoundedContinuousFunction ≤ ‖L‖
    calc
      _ ≤ ‖L g.toBoundedContinuousFunction‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖g.toBoundedContinuousFunction‖ := L.le_opNorm _
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg L) hg
  have hm : Monotone (fun n : ℕ => Metric.closedBall (0 : Space d) (n : ℝ)) :=
    fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  rw [← Metric.iUnion_closedBall_nat (0 : Space d), hm.directed_le.measure_iUnion]
  exact (iSup_le hball).trans_lt ENNReal.ofReal_lt_top

private theorem signed_riesz {d : ℕ} (L : B d →L[ℝ] ℝ) :
    ∃ p q : Measure (Space d), IsFiniteMeasure p ∧ IsFiniteMeasure q ∧
      ∀ g : CompactlySupportedContinuousMap (Space d) ℝ,
        L g.toBoundedContinuousFunction = (∫ x, g x ∂p) - ∫ x, g x ∂q := by
  obtain ⟨P, N, hp, hn, he⟩ := signed_parts L
  obtain ⟨p, hp', ep⟩ := positive_riesz P hp
  obtain ⟨q, hq', eq⟩ := positive_riesz N hn
  exact ⟨p, q, hp', hq', fun g => by rw [he, ep, eq]⟩

private theorem order_bound {d k : ℕ} (f : Test d k) (m : ℕ) (hm : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m f.val x‖ ≤ C := by
  classical
  obtain ⟨M, hM, hb⟩ := f.property.2
  refine ⟨(Fintype.card (Fin m → Fin d) : ℝ) * M, by positivity, fun x => ?_⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let F := iteratedFDeriv ℝ m f.val x
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have he : F v = ∑ r : Fin m → Fin d, (∏ j, b.repr (v j) (r j)) *
      F (fun j => b (r j)) := by
    conv_lhs => rw [show v = fun j => ∑ i, b.repr (v j) i • b i by
      funext j
      exact (b.sum_repr (v j)).symm]
    change F.toMultilinearMap (fun j => ∑ i, b.repr (v j) i • b i) = _
    rw [MultilinearMap.map_sum_finset]
    simp [Fintype.piFinset_univ, MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r : Fin m → Fin d, (∏ j, ‖v j‖) * M := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul, norm_prod]
      apply mul_le_mul
      · apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro j _
        rw [b.repr_apply_apply]
        simpa [b.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (b (r j)) (v j)
      · have hh := hb ⟨⟨m, Nat.lt_succ_of_le hm⟩, r⟩ x
        simpa only [Real.norm_eq_abs, partialDerivative, EuclideanSpace.basisFun_apply, b, F] using hh
      · exact norm_nonneg _
      · positivity
    _ = _ := by simp; ring

private theorem uniform_orders {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {k : ℕ}
    (h : ∀ m ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  choose C hC hb using fun i : Fin (k+1) => h i.val (Nat.le_of_lt_succ i.isLt)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun m hm x => ?_⟩
  let i : Fin (k+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  exact (hb i x).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

private def bump (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def truncated {d k : ℕ} (f : Test d k) (n : ℕ) : smooth d k := by
  refine ⟨fun x => bump d (err n • x) * f.val x, ?_⟩
  change ContDiff ℝ k _ ∧ HasCompactSupport _
  exact ⟨((bump d).contDiff.comp (contDiff_id.const_smul (err n))).mul f.property.1,
    ((bump d).hasCompactSupport.comp_smul (err_pos n).ne').mul_right⟩

private theorem truncate_bound {d k : ℕ} (f : Test d k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (i : PartialIndex d k) x,
      |partialDerivative i (truncated f n).val x| ≤ C := by
  obtain ⟨M, hM, hF⟩ := uniform_orders (order_bound f)
  have hc : ContDiff ℝ (k : ℕ) (bump d : Space d → ℝ) := (bump d).contDiff
  obtain ⟨D, hD, hB⟩ := uniform_orders (f := (bump d : Space d → ℝ)) (k := k) (by
    intro m hm
    let g := iteratedFDeriv ℝ m (bump d : Space d → ℝ)
    let G : CompactlySupportedContinuousMap (Space d) _ :=
      ⟨⟨g, hc.continuous_iteratedFDeriv (by exact_mod_cast hm)⟩,
        (bump d).hasCompactSupport.iteratedFDeriv m⟩
    exact ⟨‖G.toBoundedContinuousFunction‖, norm_nonneg _, G.toBoundedContinuousFunction.norm_coe_le_norm⟩)
  have hscale (n m : ℕ) (hm : m ≤ k) (x : Space d) :
      ‖iteratedFDeriv ℝ m (fun y => bump d (err n • y)) x‖ ≤ D := by
    have h₁ : err n ≤ 1 := by
      unfold err
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    rw [iteratedFDeriv_comp_const_smul _ (hc.of_le (by exact_mod_cast hm)), norm_smul]
    have h₂ : ‖err n ^ m‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (err_pos n).le _)]
      exact pow_le_one₀ (err_pos n).le h₁
    exact mul_le_of_le_one_left hD h₂ |>.trans' (mul_le_mul_of_nonneg_left (hB m hm _) (norm_nonneg _))
  let C : Fin (k+1) → ℝ := fun m => ∑ j ∈ Finset.range (m.val + 1),
    (m.val.choose j : ℝ) * D * M
  have hC (m : Fin (k+1)) : 0 ≤ C m := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨∑ m, C m, Finset.sum_nonneg (fun m _ => hC m), fun n i x => ?_⟩
  let v : Fin i.1.val → Space d := fun j => EuclideanSpace.single (i.2 j) 1
  have hv : ∏ j, ‖v j‖ = 1 := by simp [v, EuclideanSpace.single]
  change ‖iteratedFDeriv ℝ i.1.val (fun y => bump d (err n • y) * f.val y) x v‖ ≤ _
  refine ((ContinuousMultilinearMap.le_opNorm _ v).trans (by rw [hv, mul_one])).trans ?_
  refine (le_trans (norm_iteratedFDeriv_mul_le
    (hc.comp (contDiff_id.const_smul (err n))) f.property.1 x (by exact_mod_cast index_le i))
    (show _ ≤ C i.1 from ?_)).trans
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i.1))
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ i.1.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hscale n j (hj'.trans (index_le i)) x) (by positivity))
    (hF _ ((Nat.sub_le _ _).trans (index_le i)) x) (norm_nonneg _) (by positivity)

private theorem scaled_mem_ball {d : ℕ} (t : ℝ) (x : Space d)
    (ht : 0 ≤ t) (hx : t * ‖x‖ < 1) :
    t • x ∈ Metric.ball (0 : Space d) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht]
  exact hx

private theorem truncated_locally {d k : ℕ} (f : Test d k) (n : ℕ) (x : Space d)
    (hx : err n • x ∈ Metric.ball (0 : Space d) 1) :
    (truncated f n).val =ᶠ[𝓝 x] f.val := by
  have hcont : Continuous (fun y : Space d => err n • y) :=
    (show Continuous (fun _ : Space d => err n) from continuous_const).smul
      (show Continuous (fun y : Space d => y) from continuous_id)
  have hU : IsOpen {y : Space d | err n • y ∈ Metric.ball (0 : Space d) 1} :=
    Metric.isOpen_ball.preimage hcont
  have hnear : ∀ᶠ y : Space d in 𝓝 x, err n • y ∈ Metric.ball (0 : Space d) 1 :=
    hU.mem_nhds hx
  refine hnear.mono ?_
  intro y hy
  have h1 : bump d (err n • y) = 1 :=
    (bump d).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  change bump d (err n • y) * f.val y = f.val y
  rw [h1, one_mul]

private theorem partial_locally {d k : ℕ} (i : PartialIndex d k) {f g : Space d → ℝ}
    {x : Space d} (heq : f =ᶠ[𝓝 x] g) :
    partialDerivative i f x = partialDerivative i g x := by
  have hderiv := (heq.iteratedFDeriv ℝ (i.1 : ℕ)).eq_of_nhds
  exact congrArg (fun A => A (fun j => EuclideanSpace.single (i.2 j) 1)) hderiv

private theorem truncate_eventual {d k : ℕ} (f : Test d k) (i : PartialIndex d k) (x : Space d) :
    (fun n => partialDerivative i (truncated f n).val x) =ᶠ[atTop]
      (fun _ => partialDerivative i f.val x) := by
  have hlim : Tendsto (fun n => err n * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using err_lim.mul_const ‖x‖
  have hsmall : ∀ᶠ n : ℕ in atTop, err n * ‖x‖ < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  exact hsmall.mono fun n hn =>
    partial_locally i (truncated_locally f n x (scaled_mem_ball (err n) x (err_pos n).le hn))

private theorem truncate_integral_tendsto {d k : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (f : Test d k) (i : PartialIndex d k) :
    Tendsto (fun n => ∫ x, partialDerivative i (truncated f n).val x ∂μ) atTop
      (𝓝 (∫ x, partialDerivative i f.val x ∂μ)) := by
  obtain ⟨C, _, hC⟩ := truncate_bound f
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (cont_partial (smooth_spec (truncated f n)).1 i).aestronglyMeasurable)
    (integrable_const C)
    (fun n => Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs] using hC n i x))
    (Eventually.of_forall (fun x => tendsto_const_nhds.congr' (truncate_eventual f i x).symm))

private theorem represented_truncate_tendsto {d k : ℕ} {σ : Test d k → ℝ}
    (hσ : HasRepresentation σ) (f : Test d k) :
    Tendsto (fun n => σ (toTest (truncated f n))) atTop (𝓝 (σ f)) := by
  obtain ⟨p, q, hf, he⟩ := hσ
  have he' (n : ℕ) : σ (toTest (truncated f n)) =
      ∑ i, ((∫ x, partialDerivative i (truncated f n).val x ∂(p i)) -
        ∫ x, partialDerivative i (truncated f n).val x ∂(q i)) :=
    he (toTest (truncated f n))
  simp_rw [he', he f]
  refine tendsto_finsetSum _ fun i _ => ?_
  let (j : PartialIndex d k) : IsFiniteMeasure (p j) := (hf j).1
  let (j : PartialIndex d k) : IsFiniteMeasure (q j) := (hf j).2
  exact (truncate_integral_tendsto (p i) f i).sub (truncate_integral_tendsto (q i) f i)

private theorem approx_truncate_tendsto {d k : ℕ} (ρ : Test d k → ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ σ : Test d k → ℝ, HasRepresentation σ ∧
      ∀ g, |σ g - ρ g| ≤ ε * testNorm g)
    (f : Test d k) :
    Tendsto (fun n => ρ (toTest (truncated f n))) atTop (𝓝 (ρ f)) := by
  obtain ⟨C, hC, hb⟩ := truncate_bound f
  have hnorm_trunc (n : ℕ) : testNorm (toTest (truncated f n)) ≤ C :=
    testNorm_le _ (fun i x => hb n i x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M := testNorm f + C + 1
  have hM : 0 < M := by linarith [testNorm_nonneg f]
  let δ := (ε / 2) / M
  have hδ : 0 < δ := by positivity
  obtain ⟨τ, hτrep, hτbound⟩ := happrox δ hδ
  have ht := (Metric.tendsto_atTop.mp (represented_truncate_tendsto hτrep f)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := ht
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 : |ρ (toTest (truncated f n)) - τ (toTest (truncated f n))| ≤ δ * C := by
    rw [abs_sub_comm]
    exact (hτbound _).trans (mul_le_mul_of_nonneg_left (hnorm_trunc n) hδ.le)
  have h2 : |τ (toTest (truncated f n)) - τ f| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have h3 : |τ f - ρ f| ≤ δ * testNorm f := hτbound f
  have hsum : δ * C + δ * testNorm f < ε / 2 := by
    have : δ * (C + testNorm f) < δ * M := by
      apply mul_lt_mul_of_pos_left _ hδ
      linarith
    calc
      δ * C + δ * testNorm f = δ * (C + testNorm f) := by ring
      _ < δ * M := this
      _ = ε / 2 := div_mul_cancel₀ _ hM.ne'
  calc
    |ρ (toTest (truncated f n)) - ρ f|
      ≤ |ρ (toTest (truncated f n)) - τ (toTest (truncated f n))| +
        |τ (toTest (truncated f n)) - ρ f| := abs_sub_le _ _ _
    _ ≤ |ρ (toTest (truncated f n)) - τ (toTest (truncated f n))| +
        (|τ (toTest (truncated f n)) - τ f| + |τ f - ρ f|) :=
      add_le_add (le_refl _) (abs_sub_le _ _ _)
    _ < δ * C + (ε / 2 + δ * testNorm f) := by linarith
    _ = (δ * C + δ * testNorm f) + ε / 2 := by ring
    _ < ε / 2 + ε / 2 := by linarith only [hsum]
    _ = ε := add_halves ε

private theorem main_proof : ∀ (d k : ℕ), 0 < d → 0 < k → ∀ ρ : Test d k → ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ σ : Test d k → ℝ, HasRepresentation σ ∧
      ∀ f, |σ f - ρ f| ≤ ε * testNorm f) → HasRepresentation ρ := by
  intro d k _ _ ρ happrox
  choose σ hr ha using fun n => happrox (err n) (err_pos n)
  obtain ⟨L, hL⟩ := extend_compact ρ σ hr ha
  let comp (i : PartialIndex d k) : B d →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.single ℝ (fun _ : PartialIndex d k => B d) i)
  choose p q hp hq hrep using fun i => signed_riesz (comp i)
  refine ⟨p, q, fun i => ⟨hp i, hq i⟩, fun f => ?_⟩
  have hcompact (g : smooth d k) :
      ρ (toTest g) = ∑ i, ((∫ x, partialDerivative i g.val x ∂(p i)) -
        ∫ x, partialDerivative i g.val x ∂(q i)) := by
    rw [← hL g]
    have hsplit : jets g = ∑ i, ContinuousLinearMap.single ℝ (fun _ : PartialIndex d k => B d) i (jets g i) := by
      ext i x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsplit, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hrep i (compactJet g i)
  have ht1 : Tendsto (fun n => ρ (toTest (truncated f n))) atTop
      (𝓝 (∑ i, ((∫ x, partialDerivative i f.val x ∂(p i)) -
        ∫ x, partialDerivative i f.val x ∂(q i)))) := by
    simp_rw [hcompact (truncated f _)]
    refine tendsto_finsetSum _ fun i _ => ?_
    let (j : PartialIndex d k) : IsFiniteMeasure (p j) := hp j
    let (j : PartialIndex d k) : IsFiniteMeasure (q j) := hq j
    exact (truncate_integral_tendsto (p i) f i).sub (truncate_integral_tendsto (q i) f i)
  have ht2 := approx_truncate_tendsto ρ happrox f
  exact tendsto_nhds_unique ht2 ht1

end
end OMA.Mo433768

theorem OMA.solution : type_of% @OMA.S_mo_433768.main :=
  OMA.Mo433768.main_proof
